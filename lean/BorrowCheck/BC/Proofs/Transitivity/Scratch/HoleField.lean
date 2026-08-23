import BorrowCheck.BC.Proofs.Transitivity.Scratch.HoleCompare

/-! # §1 — `HOLE 12`'s field discharger (`FieldResidual`), CLASSIFIED AND CLOSED

⚠⚠ **What `FieldResidual` (`Assembly.lean`) actually asks.**  `ViewFires`' fourth
disjunct is `(c.asAdtField? hD ctor).isSome = true`, and `GenChain.asAdtField?`'s
`cons` arm (`Step/Fields.lean:2297`) is a **UNIFORM WALK**:

```
match g.asAdtField? hD ctor, GenChain.asAdtField? hD ctor c with
  | some w, some v => some ⟨…⟩ | _, _ => none
```

so the chain fires disjunct 4 only when **every element** fires it — the head
included.  `FieldResidual` supplies only the **tail**'s field view and an
arbitrary head `g`, so disjunct 4 has **no discharger across `cons`**: this is
`GlobalCoverage`'s "defect 1", and the residual is **FALSE as literally stated**
(a head comparison need not be `asAdtField?`-able).

✅ **The true form the caller supplies.**  In `viewFiresA`'s `cons` branch the
head is a **comparison** — `hc : Gen.IsCmp g hnr.1` is in scope (see the
`hole12` call site) — and that is exactly the missing ingredient.  With it the
residual is **TRUE**, but it fires **disjunct 3 (`asAdtHeader?`), not disjunct
4**:

* the tail's field view pins the shared value `m` to an **ADT** value
  (`AdtFieldsChain.ha : m.HasAdtFields …`, i.e. `m = .adt …` or `m = .cons …`);
* a comparison `g` whose right endpoint is an ADT value must read it as an
  **ADT header** (`cmp_view_agree_adtHeader`), because the six other `IsCmp`
  views pin `m` to a non-ADT constructor;
* `asAdtField?` is a **strict refinement** of `asAdtHeader?` at every `Gen`
  constructor (base / subst / declSub all fire `asAdtField?` only under a
  `ctor`-specific condition that entails the `ctor`-agnostic
  `asAdtHeader?`/`adtArgs?`), so the tail's field walk **is** a header walk;
* `uniform_cons_adtHeader` glues the two header views into
  `(cons g t).asAdtHeader?`.

Hence the head never needs to be `asAdtField?`-able: the discharger routes the
whole chain through the **ADT-header** disjunct, which *does* have a `cons`
combinator.  The `cons → adt` counterexample class (a head that is
`asAdtHeader?`-able but not `asAdtField?`-able) is precisely why disjunct 4 has
no discharger and disjunct 3 does. -/

namespace BorrowCheck.BC
namespace HoleField

open GlobalCoverage HoleWalk HoleCompare

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}

/-! ## §2 — `asAdtField?` is a refinement of `asAdtHeader?` -/

/-- **At the `SubtypeT` level: a field view entails a header view.**
    `adtFields?` fires on `.cons`/`.consAdt`/`.adtStruct`; `adtHeader?` fires on
    those three *and* `.adt`. -/
theorem subtypeT_adtFields?_imp_adtHeader? {a b : Value}
    (h : SubtypeT D Δ Γ a b) :
    (h.adtFields?).isSome = true → (h.adtHeader?).isSome = true := by
  cases h <;> simp [SubtypeT.adtFields?, SubtypeT.adtHeader?]

/-- **The header T agrees with the field T.**  `adtFieldsAt?` and `adtArgs?`
    read the same head declaration off the value. -/
theorem adtFieldsAt?_adtArgs?_fst (ctor : Nat) (v : Value)
    (wc : (T : String) ×' (βs : List (Option Lifetime)) ×' (σs : List Value) ×'
      (fs : List Value) ×' PLift (v.HasAdtFields D T βs σs ctor fs))
    (h : Value.adtFieldsAt? D ctor v = some wc) :
    ∃ ac, v.adtArgs? = some ac ∧ ac.1 = wc.1 := by
  cases v with
  | adt U βs σs =>
      simp only [Value.adtFieldsAt?, Option.some.injEq] at h
      subst h; exact ⟨_, rfl, rfl⟩
  | cons U n βs σs υs =>
      simp only [Value.adtFieldsAt?] at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; exact ⟨_, rfl, rfl⟩
      · exact absurd h (by simp)
  | _ => simp only [Value.adtFieldsAt?] at h; exact absurd h (by simp)

/-- **The element-level refinement.**  Whenever a `Gen` element fires the
    `asAdtField?` view at `ctor`, it fires the `asAdtHeader?` view. -/
theorem gen_asAdtField?_imp_asAdtHeader? {a b : Value} (hD : D.WellFormed)
    (ctor : Nat) (g : Gen D Δ Γ p a b) :
    (g.asAdtField? hD ctor).isSome = true → g.asAdtHeader?.isSome = true := by
  induction g with
  | base h =>
      intro hf
      simp only [Gen.asAdtField?] at hf
      simp only [Gen.asAdtHeader?]
      cases h with
      | covariant h₀ =>
          cases h₀ <;>
            simp_all [Gen.baseAdtFields?, SubtypeVT.adtFields?, SubtypeVT.adtHeader?,
              SubtypeT.adtFields?, SubtypeT.adtHeader?, Gen.adtBlockFields?]
      | contravariant h₀ =>
          cases h₀ <;>
            simp_all [Gen.baseAdtFields?, SubtypeVT.adtFields?, SubtypeVT.adtHeader?,
              SubtypeT.adtFields?, SubtypeT.adtHeader?, Gen.adtBlockFields?]
      | invariant h₀ h₁ =>
          cases h₀ <;> cases h₁ <;>
            simp_all [Gen.baseAdtFields?, SubtypeVT.adtFields?, SubtypeVT.adtHeader?,
              SubtypeT.adtFields?, SubtypeT.adtHeader?, Gen.adtBlockFields?]
  | subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      intro hf
      simp only [Gen.asAdtField?] at hf
      simp only [Gen.asAdtHeader?]
      split at hf <;> simp_all [Value.adtArgs?]
  | declSub T_d σ_c σ_p Γ_d αs τs hD' hsub hok har_c har_p hwf_c hwf_p =>
      intro hf
      simp only [Gen.asAdtField?, Gen.declSubAdtFields?] at hf
      simp only [Gen.asAdtHeader?]
      split at hf
      · rename_i wc wp heqc heqp
        have hT : wc.fst = wp.fst := by
          by_contra hne
          rw [dif_neg hne] at hf
          cases hf
        obtain ⟨ac, hac, hac1⟩ := adtFieldsAt?_adtArgs?_fst ctor σ_c wc heqc
        obtain ⟨ap, hap, hap1⟩ := adtFieldsAt?_adtArgs?_fst ctor σ_p wp heqp
        simp only [hac, hap]
        rw [dif_pos (hac1.trans (hT.trans hap1.symm))]; rfl
      · cases hf
  | flip g ih =>
      intro hf
      simp only [Gen.asAdtField?, Option.isSome_map] at hf
      have hh := ih hf
      simp only [Gen.asAdtHeader?]
      rw [Option.isSome_iff_exists] at hh
      obtain ⟨w, hw⟩ := hh
      rw [hw]; rfl
  | both g g' ihg ihg' =>
      intro hf
      simp only [Gen.asAdtHeader?]
      cases hg : g.asAdtField? hD ctor with
      | none => simp only [Gen.asAdtField?, hg] at hf; exact absurd hf (by simp)
      | some w =>
          cases hg' : g'.asAdtField? hD ctor with
          | none =>
              simp only [Gen.asAdtField?, hg, hg'] at hf; exact absurd hf (by simp)
          | some v =>
              have h1 := ihg (by rw [hg]; rfl)
              have h2 := ihg' (by rw [hg']; rfl)
              rw [Option.isSome_iff_exists] at h1 h2
              obtain ⟨w1, hw1⟩ := h1
              obtain ⟨v1, hv1⟩ := h2
              rw [hw1, hv1]; rfl

/-! ## §3 — the chain refinement -/

/-- **The chain-level refinement.**  Both `asAdtField?` and `asAdtHeader?` are
    uniform walks, so an ADT-field chain is an ADT-header chain. -/
theorem genChain_asAdtField?_imp_asAdtHeader? {a b : Value} (hD : D.WellFormed)
    (ctor : Nat) (c : GenChain D Δ Γ p a b) :
    (c.asAdtField? hD ctor).isSome = true → c.asAdtHeader?.isSome = true := by
  induction c with
  | single g =>
      intro hf
      simp only [GenChain.asAdtHeader?]
      cases hg : g.asAdtField? hD ctor with
      | none => simp only [GenChain.asAdtField?, hg] at hf; exact absurd hf (by simp)
      | some w =>
          have hh := gen_asAdtField?_imp_asAdtHeader? hD ctor g (by rw [hg]; rfl)
          rw [Option.isSome_iff_exists] at hh
          obtain ⟨v, hv⟩ := hh
          rw [hv]; rfl
  | cons g c ih =>
      intro hf
      simp only [GenChain.asAdtHeader?]
      cases hg : g.asAdtField? hD ctor with
      | none => simp only [GenChain.asAdtField?, hg] at hf; exact absurd hf (by simp)
      | some w =>
          cases hc : c.asAdtField? hD ctor with
          | none =>
              simp only [GenChain.asAdtField?, hg, hc] at hf; exact absurd hf (by simp)
          | some v =>
              have h1 := gen_asAdtField?_imp_asAdtHeader? hD ctor g (by rw [hg]; rfl)
              have h2 := ih (by rw [hc]; rfl)
              rw [Option.isSome_iff_exists] at h1 h2
              obtain ⟨w1, hw1⟩ := h1
              obtain ⟨v1, hv1⟩ := h2
              rw [hw1, hv1]; rfl

/-! ## §4 — `FieldResidual`, refuted as stated and discharged in its true form -/

/-- ✅✅ **`HOLE 12`'s field discharger, in the form the caller can supply.**

    This is `FieldResidual` (`Assembly.lean`) **plus** the head comparison marker
    `hc : Gen.IsCmp g hnr.1`, which `viewFiresA`'s `cons` branch has in scope.
    Without `hc` the statement is FALSE — a `Gen` whose right endpoint is an ADT
    value need not be `asAdtField?`-able, so `(cons g t).asAdtField?` (disjunct 4)
    can be `none` while `t.asAdtField?` is `some`.

    With `hc` it holds, but fires **disjunct 3 (`asAdtHeader?`)**: the tail's
    field walk is a header walk (`genChain_asAdtField?_imp_asAdtHeader?`), the
    head comparison must read the shared ADT value as a header
    (`cmp_view_agree_adtHeader`), and `uniform_cons_adtHeader` glues them. -/
theorem fieldResidual (g : Gen D Δ Γ p a m) (t : GenChain D Δ Γ p m b)
    (hD : D.WellFormed) (ctor : Nat) (hnr : (GenChain.cons g t).NoRefl)
    (hc : Gen.IsCmp g hnr.1)
    (h : (t.asAdtField? hD ctor).isSome = true) :
    (GenChain.cons g t).ViewFires hnr hD ctor := by
  have hth : t.asAdtHeader?.isSome = true :=
    genChain_asAdtField?_imp_asAdtHeader? hD ctor t h
  have hgh : g.asAdtHeader?.isSome = true :=
    cmp_view_agree_adtHeader g t hnr.1 hc hth
  exact vf_adtHeader (uniform_cons_adtHeader g t hgh hth)

/-- ✅✅ **SUPPLIABILITY — `fieldResidual` fills `hole12`'s field slot with only
    what the caller has in scope.**

    `HoleCompare.hole12` (the sole consumer of `FieldResidual`) takes its field
    argument as `(t.asAdtField? hD ctor).isSome = true → (cons g t).ViewFires`,
    and calls it from a branch where `hc : Gen.IsCmp g hnr.1` is already in scope
    (`viewFiresA`'s `cons`/comparison arm, via `elem_quadrichotomy`).  This
    theorem discharges `hole12` **with no `FieldResidual` hypothesis at all** —
    the `Hfield` slot is filled by `fieldResidual g t hD ctor hnr hc`.  So the
    open residual A is not merely *proved in a stronger form*; the stronger form
    is *exactly what the consumer can hand it*.

    ⚠ The literal `Assembly.FieldResidual` (no `hc`) is therefore the wrong
    obligation: it is unprovable, and `viewFiresA` should thread `hc` into its
    `hole12` call rather than carry it as a hypothesis. -/
theorem fieldResidual_supplies_hole12 (g : Gen D Δ Γ p a m)
    (t : GenChain D Δ Γ p m b) (hD : D.WellFormed) (ctor : Nat)
    (hnr : (GenChain.cons g t).NoRefl) (hc : Gen.IsCmp g hnr.1)
    (hIH : t.ViewFires hnr.2 hD ctor)
    (Hgated : p ≠ .covariant → t.gatedAtClaimedEnd →
      (GenChain.cons g t).ViewFires hnr hD ctor)
    (Hpair : t.headIsElim → GenChain.headMoves g t) :
    (GenChain.cons g t).ViewFires hnr hD ctor :=
  hole12 g t hD ctor hnr hc hIH (fieldResidual g t hD ctor hnr hc) Hgated Hpair

section Audit
#print axioms subtypeT_adtFields?_imp_adtHeader?
#print axioms adtFieldsAt?_adtArgs?_fst
#print axioms gen_asAdtField?_imp_asAdtHeader?
#print axioms genChain_asAdtField?_imp_asAdtHeader?
#print axioms fieldResidual
#print axioms fieldResidual_supplies_hole12
end Audit

end HoleField
end BorrowCheck.BC
