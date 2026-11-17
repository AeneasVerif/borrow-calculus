module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesOpen

@[expose] public section

/-! # Rewrites of a folded field asked at the actual loan set — the class (round m111C, A2a)

Proof-only. Round m109C's `Env.FoldFieldRewriteAt_m109C` and its congruences, moved here
unchanged from `HidingShapesAct109.lean` (round m111C, plan item A2a of `reports/bc3-wC-m109.md`)
so that the restricted step classes `Env.RealStepClass_m75D` (`HidingShapesRoundTrip.lean`) can
carry it as the constructor `rewriteAt`: a rewrite of a node of a current-frame folded field whose
LLBCα subtyping `N ≤ u` is asked at the actual loan set `Ω.loanSet` only (so that
Subtype-SharedLoan-Right, with its freshness premises, is a legal step of the pass). Every
`Env.FoldFieldRewrite` is one (`Env.FoldFieldRewrite.toAt_m109C`).

* `Subtype.write_spine_at_m109C`, `Value.WellFormed.replaceFoldedField_at_m109C`,
  `Subtype.congr_of_toBC_eq_at_m109C`: the three congruences with the leaf at one loan set;
* `Env.foldFieldRewrite_reorg_at_m109C`: the rewrite is a `Reorg-Subtype` with the same bundle;
* `Env.FoldFieldRewriteAt_m109C`: `Env.FoldFieldRewrite` with the leaf at `Ω.loanSet`, with
  `reorg`, `realStep`, `keepsEC_of_reorg`, `keepsEC`. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-- **`Subtype.write_spine` with the leaf at one loan set** (round m109C): the subtyping of the
    written node is only asked at `Λ`. The congruences that insert a loan identifier (mutable
    borrow, shared loan, reserved loan) insert a loan of the source, already in `Λ`. -/
theorem Subtype.write_spine_at_m109C (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {act : Bool} :
    ∀ (P : PathElems) {source old new target : Value} {Α : BC.LftSet} {ad : Bool}
      {Λ : Finset LoanId},
      source.LoanSpineAlong act P →
      (act = true → ∀ Α', BC.SubtypeTF D Δ.toBC Γ Α' new.toBC old.toBC) →
      source.WellFormed D Δ Γ Α ad → Read source P old →
      Write source P new target → source.loanSet ⊆ Λ →
      Subtype D Δ Γ (Value.alphaAt Γ Α source P) Λ old new →
      Subtype D Δ Γ Α Λ source target
  | [], source, old, new, target, Α, ad, Λ, _, _, _, hr, hw, _, hleaf => by
      obtain rfl : old = source := hr.det (.base rfl rfl)
      cases hw with
      | base hp ho => subst ho; simpa [Value.alphaAt] using hleaf
      | _ => simp_all
  | e :: P, source, old, new, target, Α, ad, Λ, hP, hbc, hwf, hr, hw, hΛ, hleaf => by
      cases source with
      | box v =>
          cases e with
          | deref =>
              cases hw with
              | derefBox hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                  exact .box rfl rfl (Subtype.write_spine_at_m109C hD P (ad := ad) hP hbc hwf hrc
                    hin
                    ((Read.loanSet_subset (P := [.deref])
                      (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)).trans hΛ)
                    (by simpa [Value.alphaAt] using hleaf))
              | _ => simp_all
          | _ => exact hP.elim
      | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
          cases e with
          | deref =>
              have hℓ : ℓ ∈ Λ := hΛ (by simp [Value.loanSet, Value.loans])
              have hins : insert ℓ Λ = Λ := Finset.insert_eq_of_mem hℓ
              cases hw with
              | derefMutBorrow hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                  refine .mutBorrow rfl rfl (BC.LftLe.reflOld rfl) (.reflOld rfl) ?_
                  rw [hins]
                  exact Subtype.write_spine_at_m109C hD P hP hbc hwf.2.2.2.1 hrc hin
                    ((Read.loanSet_subset (P := [.deref])
                      (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)).trans hΛ)
                    (by simpa [Value.alphaAt] using hleaf)
              | _ => simp_all
          | _ => exact hP.elim
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨v, hv, hPv⟩ := hP
              cases hw with
              | fieldTuple hvs hget hp ho hin =>
                  cases hvs; cases hp; subst ho
                  rw [hv] at hget; cases hget
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, hv, Option.some.injEq] at hc; subst hc
                  have hrv : Read (.tuple vs) [.field i] v :=
                    Read.cons_iff.mpr ⟨v, by simp [Value.childAt, hv], .base rfl rfl⟩
                  have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hv).1
                  have hwfv : v.WellFormed D Δ Γ Α ad := by
                    have h := Values.WellFormed.get hwf i hi
                    rwa [(List.getElem?_eq_some_iff.mp hv).2] at h
                  have hsub := Subtype.write_spine_at_m109C hD P (Α := Α) (Λ := Λ) hPv hbc hwfv
                    hrc hin ((Read.loanSet_subset hrv).trans hΛ)
                    (by simpa [Value.alphaAt, hv] using hleaf)
                  exact .tuple rfl rfl (by simp)
                    (fun j hj => subtype_set_fields hv hΛ hsub j hj)
              | _ => simp_all
          | _ => exact hP.elim
      | adt T n cons αs? τs vs ηs ζ φ =>
          cases cons with
          | false =>
              cases e with
              | _ => exact hP.elim
          | true =>
              cases e with
              | field i =>
                  obtain ⟨v, hv, hPv⟩ := hP
                  obtain ⟨-, -, hiff, -, -, -, hcf, -, -, -, -, hvsw, -⟩ := hwf
                  obtain ⟨rfl, rfl, rfl⟩ := hcf rfl
                  have hαs : αs? = none := hiff.mp rfl
                  subst hαs
                  cases hw with
                  | fieldAdt hvs hget hp ho hin =>
                      cases hvs; cases hp; subst ho
                      rw [hv] at hget; cases hget
                      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                      simp only [Value.childAt, hv, Option.some.injEq] at hc; subst hc
                      have hrv : Read (.adt T n true none τs vs [] none false) [.field i] v :=
                        Read.cons_iff.mpr ⟨v, by simp [Value.childAt, hv], .base rfl rfl⟩
                      have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hv).1
                      have hwfv : v.WellFormed D Δ Γ Α ad := by
                        have h := Values.WellFormed.get hvsw i hi
                        rwa [(List.getElem?_eq_some_iff.mp hv).2] at h
                      have hsub := Subtype.write_spine_at_m109C hD P (Α := Α) (Λ := Λ) hPv hbc
                        hwfv hrc hin ((Read.loanSet_subset hrv).trans hΛ)
                        (by simpa [Value.alphaAt, hv] using hleaf)
                      have hΛt : (Value.tuple vs).loanSet ⊆ Λ := by
                        simpa [Value.loanSet, Value.loans] using hΛ
                      exact .adt rfl rfl hiff hiff rfl (fun _ _ => .reflOld rfl)
                        (fun _ _ _ _ h => by cases h) (fun h => (h rfl).elim) (by simp)
                        (by simp) (fun h => (h rfl).elim) (by simp)
                        (fun j hj => subtype_set_fields hv hΛt hsub j hj) (fun h => by cases h)
                  | _ => simp_all
              | _ => exact hP.elim
      | fakeMutLoan α v =>
          cases e with
          | loan =>
              cases hw with
              | fakeMutLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                  exact .fakeMutLoan rfl rfl (BC.LftLe.reflOld rfl)
                    (Subtype.write_spine_at_m109C hD P hP hbc hwf hrc hin
                      ((Read.loanSet_subset (P := [.loan])
                        (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)).trans hΛ)
                      (by simpa [Value.alphaAt] using hleaf))
              | _ => simp_all
          | _ => exact hP.elim
      | shrLoan vis ℓ α v =>
          cases e with
          | loan =>
              have hℓ : ℓ ∈ Λ := hΛ (by simp [Value.loanSet, Value.loans])
              have hins : insert ℓ Λ = Λ := Finset.insert_eq_of_mem hℓ
              cases hw with
              | shrLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                  obtain ⟨hside, hwfc⟩ := hwf
                  have hsub := Subtype.write_spine_at_m109C hD P hP hbc hwfc hrc hin
                    ((Read.loanSet_subset (P := [.loan])
                      (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)).trans hΛ)
                    (by simpa [Value.alphaAt] using hleaf)
                  refine .shrLoan rfl rfl (BC.LftLe.reflOld rfl) (fun hvis => ?_) ?_
                  · rcases hside hvis with ⟨-, hd⟩ | ⟨γ, hγ, hle, -⟩
                    · exact .inl hd
                    · exact .inr ⟨γ, hγ, hle⟩
                  · rw [hins]
                    exact hsub
              | _ => simp_all
          | _ => exact hP.elim
      | resLoan res ℓ α₀ α τ_p v vis β₀ β τ_f τs =>
          cases res with
          | true =>
              cases e with
              | loan =>
                  have hℓ : ℓ ∈ Λ := hΛ (by simp [Value.loanSet, Value.loans])
                  have hins : insert ℓ Λ = Λ := Finset.insert_eq_of_mem hℓ
                  cases hw with
                  | resLoan hv hp ho hin =>
                      cases hv; cases hp; subst ho
                      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                      simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                      have hsubΛ := (Read.loanSet_subset (P := [.loan])
                        (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)).trans hΛ
                      obtain ⟨-, -, -, hwfc, -, -, hseq, -, hvis, -⟩ := hwf
                      have hsub := Subtype.write_spine_at_m109C hD P hP hbc hwfc hrc hin hsubΛ
                        (by simpa [Value.alphaAt] using hleaf)
                      refine .resLoan rfl rfl (BC.LftLe.reflOld rfl) (BC.LftLe.reflOld rfl)
                        (.reflOld rfl) ?_ (List.prefix_refl _) hseq (fun h => by cases h)
                        (fun h => by cases h) (fun h => by cases h) hvis
                      rw [hins]
                      exact hsub
                  | _ => simp_all
              | _ => exact hP.elim
          | false =>
              cases e with
              | _ => exact hP.elim
      | ifThenElse s b v τ_i_0 τ =>
          cases e with
          | ifThenElse =>
              cases hw with
              | ifThenElse hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                  exact .ifThenElse rfl rfl
                    (Subtype.write_spine_at_m109C hD P hP hbc hwf.1 hrc hin
                      ((Read.loanSet_subset (P := [.ifThenElse])
                        (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)).trans hΛ)
                      (by simpa [Value.alphaAt] using hleaf))
                    (.reflOld rfl)
              | _ => simp_all
          | _ => exact hP.elim
      | activatedResBorrow α τ_p β τ_f v =>
          cases e with
          | loan =>
              obtain ⟨hact, hPv⟩ := hP
              cases hw with
              | activatedResBorrow hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                  obtain ⟨-, hwfb, hty⟩ := hwf
                  have hre : BC.Subtype D Δ.toBC Γ Α _ _ :=
                    (BC.SubtypeTF.replaceIn_le (Write.toBC_replaceIn P hPv hrc hin)
                      (hwfb.weak hD).toBCWF (hbc hact)).toSubtype
                  exact .activatedResBorrow rfl rfl (.reflOld rfl)
                    (Subtype.write_spine_at_m109C hD P hPv hbc hwfb hrc hin
                      ((Read.loanSet_subset (P := [.loan])
                        (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)).trans hΛ)
                      (by simpa [Value.alphaAt] using hleaf))
                    (BC.Subtype.trans hre hty)
              | _ => simp_all
          | _ => exact hP.elim
      | activatedResLoan α τ_p τ_c β τ_f v =>
          cases e with
          | loan =>
              obtain ⟨hact, hPv⟩ := hP
              cases hw with
              | activatedResLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                  obtain ⟨hdα, -, hwfl, hty⟩ := hwf
                  have hre : BC.Subtype D Δ.toBC Γ Α _ _ :=
                    (BC.SubtypeTF.replaceIn_le (Write.toBC_replaceIn P hPv hrc hin)
                      (hwfl.weak hD).toBCWF (hbc hact)).toSubtype
                  exact .activatedResLoan rfl rfl (.reflOld rfl) hdα
                    (Subtype.write_spine_at_m109C hD P hPv hbc hwfl hrc hin
                      ((Read.loanSet_subset (P := [.loan])
                        (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)).trans hΛ)
                      (by simpa [Value.alphaAt] using hleaf))
                    (BC.Subtype.trans hre hty)
              | _ => simp_all
          | _ => exact hP.elim
      | _ =>
          cases e with
          | _ => exact hP.elim

/-- **`Value.WellFormed.replaceFoldedField` with the field subtyping at one loan set** (round
    m109C): the loans of the folded value being in `Λ`, the loan set at which Subtype-Adt asks
    the field `k` (`Λ` with the loans of the other fields and of the new prefix) is `Λ`. -/
theorem Value.WellFormed.replaceFoldedField_at_m109C {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {ad : Bool} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} {f' : Value}
    (hwf : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ Γ Α ad)
    (hk : k < vs.length)
    (hfty : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Compat D f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
        BC.Subtype D Δ.toBC (Γ.killOpt ζ) Α f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hwff : f'.WellFormed D Δ Γ Α ad)
    (hΛ : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).loanSet ⊆ Λ)
    (hsub : Subtype D Δ Γ Α Λ vs[k] f') :
    (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).WellFormed D Δ Γ Α ad ∧
      Subtype D Δ Γ Α Λ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
        (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) := by
  have hΛt : (Value.tuple vs).loanSet ⊆ Λ := by
    simpa [Value.loanSet, Value.loans] using hΛ
  obtain ⟨T_d, hT, hcons, hhdr, hτs, hn, hc1, hc2, hlen, hcompat, hty, hvs, hτwf⟩ := hwf
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hcompat hty
  have hfold := hc2 rfl
  have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
  obtain ⟨hbc, hbs⟩ := hfty T_d hT hk'
  have hnew : ∀ j (hj : j < (vs.set k f').length)
      (hj' : j < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
      CompatType D (vs.set k f')[j] (T_d.fieldTypesExists n αs τs (ηs.map some))[j] ∧
      HasType D Δ (Γ.killOpt ζ) Α (vs.set k f')[j] (T_d.fieldTypesExists n αs τs (ηs.map some))[j] := by
    intro j hj hj'
    by_cases hjk : j = k
    · subst hjk
      simp only [List.getElem_set_self]
      exact ⟨hbc, hbs⟩
    · simp only [List.getElem_set_ne (Ne.symm hjk)]
      have hj₀ : j < vs.length := by simpa using hj
      exact ⟨hcompat j hj₀ hj', hty trivial j hj₀ hj'⟩
  refine ⟨⟨T_d, hT, hcons, hhdr, hτs, hn, hc1, hc2, ?_, ?_, ?_, Values.WellFormed.set hvs hk hwff,
    hτwf⟩, ?_⟩
  · simpa using hlen
  · simpa using fun j hj hj' => (hnew j hj hj').1
  · simpa using fun j hj hj' => (hnew j hj hj').2
  · refine .adt rfl rfl (by simp) (by simp) rfl (fun j _ => BC.Compat.reflOld rfl)
      (fun _ _ _ _ h h' => ?_) (fun _ => ⟨rfl, rfl⟩) (by simp) (by simp) (fun h => absurd rfl h)
      (by simp) (fun j hj => subtype_set_fields (List.getElem?_eq_getElem hk) hΛt hsub j hj)
      (fun _ => ⟨T_d, αs, θ₀, rfl, by simp, hT, (hhdr αs θ₀ rfl).1, hn, hfold.1,
        fieldsσ_of_fieldTypesExists fun τf hτf j hj hj' => by
          subst hτf; exact (hnew j hj hj').2⟩)
    cases h; cases h'
    exact ⟨rfl, .reflOld rfl⟩

/-- **`Subtype.congr_of_toBC_eq` with the leaf at one loan set** (round m109C): the loans of the
    source being in `Λ`, every loan set at which the congruences ask the leaf is `Λ`. -/
theorem Subtype.congr_of_toBC_eq_at_m109C (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    ∀ (P : PathElems) {source old new target : Value} {Α : BC.LftSet} {Λ : Finset LoanId},
      source.FoldedSpineAlong P → Read source P old → Write source P new target →
      new.toBC = old.toBC → source.WellFormed D Δ Γ Α true → source.loanSet ⊆ Λ →
      Subtype D Δ Γ (Value.alphaAt Γ Α source P) Λ old new →
      Subtype D Δ Γ Α Λ source target
  | [], source, old, new, target, Α, Λ, _, hr, hw, _, _, _, hleaf => by
      obtain rfl : old = source := hr.det (.base rfl rfl)
      cases hw with
      | base hp ho => subst ho; simpa [Value.alphaAt] using hleaf
      | _ => simp_all
  | e :: P, source, old, new, target, Α, Λ, hP, hr, hw, hto, hwf, hΛ, hleaf => by
      cases source with
      | box v =>
          cases e with
          | deref =>
              simp only [Value.FoldedSpineAlong] at hP
              cases hw with
              | derefBox hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                  have hwfc := hwf.read_at (P := [.deref])
                    (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
                  simp only [Value.alphaAt] at hwfc
                  exact .box rfl rfl (Subtype.congr_of_toBC_eq_at_m109C hD P hP hrc hin hto hwfc
                    ((Read.loanSet_subset (P := [.deref])
                      (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)).trans hΛ)
                    (by simpa [Value.alphaAt] using hleaf))
              | _ => simp_all
          | _ => simp [Value.FoldedSpineAlong] at hP
      | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
          cases e with
          | deref =>
              have hℓ : ℓ ∈ Λ := hΛ (by simp [Value.loanSet, Value.loans])
              have hins : insert ℓ Λ = Λ := Finset.insert_eq_of_mem hℓ
              simp only [Value.FoldedSpineAlong] at hP
              cases hw with
              | derefMutBorrow hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                  have hwfc := hwf.read_at (P := [.deref])
                    (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
                  simp only [Value.alphaAt] at hwfc
                  have ih := Subtype.congr_of_toBC_eq_at_m109C hD P hP hrc hin hto hwfc
                    ((Read.loanSet_subset (P := [.deref])
                      (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)).trans hΛ)
                    (by simpa [Value.alphaAt] using hleaf)
                  refine .mutBorrow rfl rfl (BC.LftLe.reflOld rfl) (.reflOld rfl) ?_
                  rw [hins]
                  exact ih
              | _ => simp_all
          | _ => simp [Value.FoldedSpineAlong] at hP
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨v, hv, hPv⟩ := hP
              cases hw with
              | fieldTuple hvs hget hp ho hin =>
                  cases hvs; cases hp; subst ho
                  rw [hv] at hget; cases hget
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, hv, Option.some.injEq] at hc; subst hc
                  have hrv : Read (.tuple vs) [.field i] v :=
                    Read.cons_iff.mpr ⟨v, by simp [Value.childAt, hv], .base rfl rfl⟩
                  have hwfc := hwf.read_at hrv
                  simp only [Value.alphaAt, hv] at hwfc
                  have ih := Subtype.congr_of_toBC_eq_at_m109C hD P hPv hrc hin hto hwfc
                    ((Read.loanSet_subset hrv).trans hΛ)
                    (by simpa [Value.alphaAt, hv] using hleaf)
                  exact .tuple rfl rfl (by simp) (fun j hj => subtype_set_fields hv hΛ ih j hj)
              | _ => simp_all
          | _ => simp [Value.FoldedSpineAlong] at hP
      | adt T n cons αs? τs vs ηs ζ φ =>
          cases e with
          | field i =>
              obtain ⟨v, hv, hPv⟩ := hP
              cases hw with
              | fieldAdt hvs hget hp ho hin =>
                  cases hvs; cases hp; subst ho
                  rw [hv] at hget; cases hget
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, hv, Option.some.injEq] at hc; subst hc
                  have hrv : Read (.adt T n cons αs? τs vs ηs ζ φ) [.field i] v :=
                    Read.cons_iff.mpr ⟨v, by simp [Value.childAt, hv], .base rfl rfl⟩
                  have hwfc := hwf.read_at hrv
                  simp only [Value.alphaAt, hv] at hwfc
                  have ih := Subtype.congr_of_toBC_eq_at_m109C hD P hPv hrc hin hto hwfc
                    ((Read.loanSet_subset hrv).trans hΛ)
                    (by simpa [Value.alphaAt, hv] using hleaf)
                  have hto' := hin.toBC_congr hrc hto
                  have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hv).1
                  have hvi : vs[i] = v := (List.getElem?_eq_some_iff.mp hv).2
                  have hΛt : (Value.tuple vs).loanSet ⊆ Λ := by
                    simpa [Value.loanSet, Value.loans] using hΛ
                  have hfields := subtype_set_fields hv hΛt ih
                  obtain ⟨T_d, hT, hcons, hhdr, -, hn, hc1, hc2, -, -, hty, -, -⟩ := hwf
                  cases cons with
                  | true =>
                      obtain ⟨rfl, rfl, rfl⟩ := hc1 rfl
                      refine .adt rfl rfl hcons hcons rfl (fun j _ => BC.Compat.reflOld rfl)
                        (fun _ _ _ _ h => ?_) (fun h => absurd rfl h) (by simp) (by simp)
                        (fun h => absurd rfl h) (by simp) hfields (fun h => absurd h (by simp))
                      cases (hcons.mp rfl).symm.trans h
                  | false =>
                      cases αs? with
                      | none => simp at hcons
                      | some hdr =>
                      obtain ⟨αs, θ₀⟩ := hdr
                      refine .adt rfl rfl hcons hcons rfl (fun j _ => BC.Compat.reflOld rfl)
                        (fun _ _ _ _ h h' => ?_) (fun _ => ⟨rfl, rfl⟩) (by simp) (by simp)
                        (fun h => absurd rfl h) (by simp) hfields
                        (fun _ => ⟨T_d, αs, θ₀, rfl, by simp, hT, (hhdr αs θ₀ rfl).1, hn,
                          (hc2 rfl).1, fieldsσ_of_fieldTypesExists fun τf hτf j hj hj' => ?_⟩)
                      · cases h; cases h'
                        exact ⟨rfl, .reflOld rfl⟩
                      · subst hτf
                        simp only [Bool.false_eq_true, if_false, Option.map_some,
                          Option.getD_some] at hty
                        have hj₀ : j < vs.length := by simpa using hj
                        by_cases hji : j = i
                        · subst hji
                          simp only [List.getElem_set_self, hto']
                          have h := hty trivial j hj₀ hj'
                          rw [hvi] at h
                          exact h
                        · simp only [List.getElem_set_ne (Ne.symm hji)]
                          exact hty trivial j hj₀ hj'
              | _ => simp_all
          | _ => simp [Value.FoldedSpineAlong] at hP
      | fakeMutLoan a v =>
          cases e with
          | loan =>
              simp only [Value.FoldedSpineAlong] at hP
              cases hw with
              | fakeMutLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                  have hwfc := hwf.read_at (P := [.loan])
                    (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
                  simp only [Value.alphaAt] at hwfc
                  exact .fakeMutLoan rfl rfl (BC.LftLe.reflOld rfl)
                    (Subtype.congr_of_toBC_eq_at_m109C hD P hP hrc hin hto hwfc
                      ((Read.loanSet_subset (P := [.loan])
                        (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)).trans hΛ)
                      (by simpa [Value.alphaAt] using hleaf))
              | _ => simp_all
          | _ => simp [Value.FoldedSpineAlong] at hP
      | shrLoan vis ℓ a v =>
          cases e with
          | loan =>
              have hℓ : ℓ ∈ Λ := hΛ (by simp [Value.loanSet, Value.loans])
              have hins : insert ℓ Λ = Λ := Finset.insert_eq_of_mem hℓ
              simp only [Value.FoldedSpineAlong] at hP
              cases hw with
              | shrLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                  have hwfc := hwf.read_at (P := [.loan])
                    (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
                  simp only [Value.alphaAt] at hwfc
                  have ih := Subtype.congr_of_toBC_eq_at_m109C hD P hP hrc hin hto hwfc
                    ((Read.loanSet_subset (P := [.loan])
                      (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)).trans hΛ)
                    (by simpa [Value.alphaAt] using hleaf)
                  refine .shrLoan rfl rfl (BC.LftLe.reflOld rfl)
                    (fun h => (hwf.1 h).imp (fun h' => h'.2) fun ⟨γ, hγ, hle, _⟩ => ⟨γ, hγ, hle⟩)
                    ?_
                  rw [hins]
                  exact ih
              | _ => simp_all
          | _ => simp [Value.FoldedSpineAlong] at hP
      | resLoan res ℓ α₀ a τ_p v vis β₀ β τ_f τs =>
          cases res with
          | false =>
              cases e with
              | loan => simp [Value.FoldedSpineAlong] at hP
              | _ => simp [Value.FoldedSpineAlong] at hP
          | true =>
              cases e with
              | loan =>
                  have hℓ : ℓ ∈ Λ := hΛ (by simp [Value.loanSet, Value.loans])
                  have hins : insert ℓ Λ = Λ := Finset.insert_eq_of_mem hℓ
                  simp only [Value.FoldedSpineAlong] at hP
                  cases hw with
                  | resLoan hv hp ho hin =>
                      cases hv; cases hp; subst ho
                      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                      simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                      have hwfc := hwf.read_at (P := [.loan])
                        (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
                      simp only [Value.alphaAt] at hwfc
                      have ih := Subtype.congr_of_toBC_eq_at_m109C hD P hP hrc hin hto hwfc
                        ((Read.loanSet_subset (P := [.loan])
                          (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)).trans hΛ)
                        (by simpa [Value.alphaAt] using hleaf)
                      obtain ⟨-, -, -, -, -, -, hseq, -, hvis, -⟩ := hwf
                      refine .resLoan rfl rfl (BC.LftLe.reflOld rfl) (BC.LftLe.reflOld rfl)
                        (.reflOld rfl) ?_ (List.prefix_refl _) hseq
                        (fun h => absurd h (by simp)) (fun h => absurd h (by simp))
                        (fun h => absurd h (by simp)) hvis
                      rw [hins]
                      exact ih
                  | _ => simp_all
              | _ => simp [Value.FoldedSpineAlong] at hP
      | activatedResLoan a τ_p τ_c β τ_f v =>
          cases e with
          | loan =>
              simp only [Value.FoldedSpineAlong] at hP
              cases hw with
              | activatedResLoan hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                  have hwfc := hwf.read_at (P := [.loan])
                    (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
                  simp only [Value.alphaAt] at hwfc
                  have ih := Subtype.congr_of_toBC_eq_at_m109C hD P hP hrc hin hto hwfc
                    ((Read.loanSet_subset (P := [.loan])
                      (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)).trans hΛ)
                    (by simpa [Value.alphaAt] using hleaf)
                  obtain ⟨hdead, -, -, hty⟩ := hwf
                  refine .activatedResLoan rfl rfl (.reflOld rfl) hdead ih ?_
                  rw [hin.toBC_congr hrc hto]
                  exact hty
              | _ => simp_all
          | _ => simp [Value.FoldedSpineAlong] at hP
      | activatedResBorrow a τ_p β τ_f v =>
          cases e with
          | loan =>
              simp only [Value.FoldedSpineAlong] at hP
              cases hw with
              | activatedResBorrow hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                  have hwfc := hwf.read_at (P := [.loan])
                    (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
                  simp only [Value.alphaAt] at hwfc
                  have ih := Subtype.congr_of_toBC_eq_at_m109C hD P hP hrc hin hto hwfc
                    ((Read.loanSet_subset (P := [.loan])
                      (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)).trans hΛ)
                    (by simpa [Value.alphaAt] using hleaf)
                  obtain ⟨-, -, hty⟩ := hwf
                  refine .activatedResBorrow rfl rfl (.reflOld rfl) ih ?_
                  rw [hin.toBC_congr hrc hto]
                  exact hty
              | _ => simp_all
          | _ => simp [Value.FoldedSpineAlong] at hP
      | ifThenElse sy b v τ_i_0 τ =>
          cases e with
          | ifThenElse =>
              simp only [Value.FoldedSpineAlong] at hP
              cases hw with
              | ifThenElse hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hc; subst hc
                  have hwfc := hwf.read_at (P := [.ifThenElse])
                    (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
                  simp only [Value.alphaAt] at hwfc
                  exact .ifThenElse rfl rfl
                    (Subtype.congr_of_toBC_eq_at_m109C hD P hP hrc hin hto hwfc
                      ((Read.loanSet_subset (P := [.ifThenElse])
                        (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)).trans hΛ)
                      (by simpa [Value.alphaAt] using hleaf))
                    (.reflOld rfl)
              | _ => simp_all
          | _ => simp [Value.FoldedSpineAlong] at hP
      | _ => simp [Value.FoldedSpineAlong] at hP

/-- **`Env.foldFieldRewrite_reorg` with the leaf at the actual loan set** (round m109C): the
    subtyping `N ≤ u` is only asked at `Ω.loanSet` (so Subtype-SharedLoan-Right, with its
    freshness premises, may be used). Same conclusion. -/
theorem Env.foldFieldRewrite_reorg_at_m109C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hcc : Ω.ClosedCycles) {i : Nat} {x : String} {root out : Value} {Q : PathElems}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    (hk : k < vs.length) {P : PathElems} {N u f' : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hP : vs[k].LoanSpineAlong false P) (hrN : Read vs[k] P N) (hwP : Write vs[k] P u f')
    (hleaf : Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) Ω.loanSet N u)
    (hxwf : u.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P))
    (hxal : u.AllValidLifetimes (Env.hctx Γ Ω))
    (hanc : (∀ Γa : BC.LftCtx, N.AnchorsDead Γa) → ∀ {Γa : BC.LftCtx},
      (N.AnchorsDead Γa → u.AnchorsDead Γa) ∧ (N.AnchorsContained Γa → u.AnchorsContained Γa))
    (hre : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    Reorg D Δ Γ Ω Γ (Ω.update i out) ∧ Env.WellFormedAndLive D Δ Γ (Ω.update i out) ∧
      (Ω.update i out).BorrowDepAcyclic ∧ (Ω.update i out).ClosedCycles ∧
      (Ω.update i out).toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings (Ω.update i out).bindings ∧
      (Ω.update i out).hidden = Ω.hidden ∧ (Ω.update i out).anchors = Ω.anchors := by
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hwfRoot := hwf.bindingsWf _ hmem
  have halRoot : root.AllValidLifetimes Γh := hwf.allLive_read_hctx hrootRead
  have hHL : root.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
  have hKRead : EnvRead Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) :=
    EnvRead.base (π := ⟨i, Q⟩) hl hrK
  have hrf : EnvRead Ω ⟨i, Q ++ [.field k]⟩ vs[k] :=
    EnvRead.append hKRead
      (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  have hHLf : vs[k].HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  obtain ⟨hwff, hfield⟩ := hwfK.foldedField hk
  -- the field: the LLBCα subtyping lifted along the loan spine, at `Ω.loanSet`
  have hsubf : Subtype D Δ Γh ΑK Ω.loanSet vs[k] f' :=
    Subtype.write_spine_at_m109C hD P hP (fun h => by cases h) hwff hrN hwP hrf.loanSet_subset
      hleaf
  have hwff' : f'.WellFormed D Δ Γh ΑK :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD hsubf) hxwf
  have hfty : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Compat D f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
        BC.Subtype D Δ.toBC (Γh.killOpt ζ) ΑK f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] :=
    fun T_d hT hk' => ⟨.trans (BC.Compat.symm
      (Subtype.weak_compat hsubf hD (hwff.weak hD)).2) (hfield T_d hT hk').1,
      hre T_d hT hk'⟩
  obtain ⟨hwfK', hsK⟩ := Value.WellFormed.replaceFoldedField_at_m109C hwfK hk hfty hwff'
    hKRead.loanSet_subset hsubf
  -- the root
  have hto : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).toBC =
      (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).toBC := Value.toBC_wrapFoldedField k _
  have hs : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq_at_m109C hD Q hQ hrK hwK hto hwfRoot.to_allowDead
      hrootRead.loanSet_subset hsK
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs) hwfK'
  have halK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).AllValidLifetimes Γh :=
    halRoot.read hrK
  obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₅⟩ := halK
  have half : vs[k].AllValidLifetimes Γh := Values.AllValidLifetimes.getElem_wvs ha₅ k hk
  have half' : f'.AllValidLifetimes Γh := half.write hwP hxal
  have halOut := halRoot.write hwK
    (show (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).AllValidLifetimes Γh from
      ⟨ha₁, ha₂, ha₃, ha₄, Values.AllValidLifetimes.set_wvs half' ha₅ k⟩)
  -- linkage: from the LLBCα subtyping of the binding itself (`Subtype.linked`; round m117C,
  -- moved here in round m121D: no side condition on the borrows of the new node)
  obtain ⟨hmbOut, hsbOut⟩ := hs.linked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead)
    (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead)
  have hbot : PathElem.bot ∉ Q ++ .field k :: P := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.2, (Value.LoanSpineAlong.foldedSpine P hP).var_bot_not_mem.2⟩
  have hAD : ∀ Γa : BC.LftCtx, N.AnchorsDead Γa := fun _ =>
    Read.anchorsDead_of_binding hhw hmem
      (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)) hbot
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs halOut hwfOut hmbOut hsbOut
    (Value.ACKept.of_anchors (hwK.anchors_of_anchors hrK
      (Value.anchors_setField hk (hwP.anchors_of_anchors hrN (hanc hAD)))))
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  exact ⟨Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive),
    hwf', hb.borrowDepAcyclic hD hwf.toWellFormed hwf'.toWellFormed hacyc,
    hcc.update_subtype hl hs, Env.toBC_update_of_toBC hl (hwK.toBC_congr hrK hto),
    hb, hb.hidden_eq, hb.anchors_eq⟩

/-- Proof-only (round m109C): **a rewrite of a node of a folded field, the subtyping asked at the
    actual loan set**: `Env.FoldFieldRewrite` with the leaf `N ≤ u` at `Ω.loanSet` instead of at
    every loan set. -/
def Env.FoldFieldRewriteAt_m109C (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (N u : Value)
    (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length) (P : PathElems) (f' : Value),
    i < Ω.curFrame.bindings.length ∧ Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out ∧
    vs[k].LoanSpineAlong false P ∧ Read vs[k] P N ∧ Write vs[k] P u f' ∧
    Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P)
      Ω.loanSet N u ∧
    u.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    u.AllValidLifetimes (Env.hctx Γ Ω) ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    Ω' = Ω.update i out

/-- Every `Env.FoldFieldRewrite` is an `Env.FoldFieldRewriteAt_m109C` (its leaf at every loan
    set gives it at `Ω.loanSet`). -/
theorem Env.FoldFieldRewrite.toAt_m109C {Δ : TyVarCtx} {Γ : BC.LftCtx} {N u : Value}
    {Ω Ω' : Env} (h : Env.FoldFieldRewrite D Δ Γ N u Ω Ω') :
    Env.FoldFieldRewriteAt_m109C D Δ Γ N u Ω Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', hcur, hget, hQ, hrK, hwK,
    hP, hrN, hwP, hleaf, hxwf, hxal, hre, hΩ⟩ := h
  exact ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', hcur, hget, hQ, hrK, hwK,
    hP, hrN, hwP, hleaf _, hxwf, hxal, hre, hΩ⟩

/-- **`Env.FoldFieldRewrite.reorg` for the rewrites with the leaf at the actual loan set**
    (`Env.foldFieldRewrite_reorg_at_m109C`), under the same side conditions. -/
theorem Env.FoldFieldRewriteAt_m109C.reorg {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {N u : Value} {Ω Ω' : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles)
    (h : Env.FoldFieldRewriteAt_m109C D Δ Γ N u Ω Ω')
    (hanc : ∀ {Γa : BC.LftCtx},
      (N.AnchorsDead Γa → u.AnchorsDead Γa) ∧ (N.AnchorsContained Γa → u.AnchorsContained Γa)) :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', -, hget, hQ, hrK, hwK,
    hP, hrN, hwP, hleaf, hxwf, hxal, hre, rfl⟩ := h
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  exact Env.foldFieldRewrite_reorg_at_m109C hwf hhw hacyc hcc hk hget hQ hrK hwK
    (Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ) hP hrN hwP hleaf hxwf hxal
    (fun _ => hanc) hre

/-- **`Env.FoldFieldRewrite.realStep_m68D` for the rewrites with the leaf at the actual loan
    set**: given its `Reorg` bundle and that it keeps the unreserved loans of the node, the
    rewrite is a REAL step. -/
theorem Env.FoldFieldRewriteAt_m109C.realStep {Δ : TyVarCtx} {Γ : BC.LftCtx} {N u : Value}
    {Ω Ω' : Env} (hs : Env.RealState_m68D D Δ Γ Ω)
    (h : Env.FoldFieldRewriteAt_m109C D Δ Γ N u Ω Ω')
    (hre : Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors)
    (hkept : N.ResKept u) :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.RealState_m68D D Δ Γ Ω' ∧ Env.RealRel_m68D Ω Ω' := by
  obtain ⟨-, hhw, -, -, horc, hLL, hPL⟩ := hs
  obtain ⟨hreorg, hwf', hacyc', hcc', hto, hb, hhid, hanc⟩ := hre
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', hcur, hget, hQ, hrK, hwK,
    -, hrN, hwP, -, -, -, -, rfl⟩ := h
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) u out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hres : root.ResKept out := Write.resKept_of_kept hwAll hrAll hkept
  have hf := Env.RetargetFacts.updateCur hhw horc hget hcur hb hhid
    (hwK.toBC_congr hrK (Value.toBC_wrapFoldedField k _)) hres
  have hout : (Ω.update i out).outFrames = Ω.outFrames := Env.outFrames_update_of_lt Ω i out hcur
  have hlen : (Ω.update i out).curFrame.bindings.length = Ω.curFrame.bindings.length :=
    Env.curFrame_bindings_length_update Ω i out
  have houtB : ∀ j, Ω.curFrame.bindings.length ≤ j →
      (Ω.update i out).bindings[j]? = Ω.bindings[j]? := fun j hj =>
    Env.update_rest hget out j (by omega)
  obtain ⟨hLL', hPL'⟩ := Env.landingHS_of_outer_eq_m68D hwf'.toWellFormed hf.hiddenWf hlen houtB
    hhid hanc hLL hPL
  exact ⟨hreorg, ⟨hwf', hf.hiddenWf, hacyc', hcc', hf.orc, hLL', hPL'⟩, ⟨hto, hhid, hanc, hout⟩⟩

/-- **`Env.FoldFieldRewrite.keepsEC_of_reorg_m75D` for the rewrites with the leaf at the actual
    loan set**: with its `Reorg` bundle, the rewrite keeps the EC `sim_inv`, given
    `fks_view_all` of the target. -/
theorem Env.FoldFieldRewriteAt_m109C.keepsEC_of_reorg {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {N u : Value} {Ω Ω' : Env} (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω)
    (h : Env.FoldFieldRewriteAt_m109C D Δ Γ N u Ω Ω')
    (hre : Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors)
    (hkept : N.ResKept u) (hfva : Env.FksViewHidUnprot_m112D D Δ Γ Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω' := by
  have hs := hI.realState_m68D
  obtain ⟨hr, hs', hrel⟩ := h.realStep hs hre hkept
  obtain ⟨-, -, -, -, -, hb, hhid, hancEq⟩ := hre
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', hcur, hget, hQ, hrK, hwK,
    -, hrN, hwP, -, -, -, -, rfl⟩ := h
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) u out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hres : root.ResKept out := Write.resKept_of_kept hwAll hrAll hkept
  have hf := Env.RetargetFacts.updateCur hs.2.1 hs.2.2.2.2.1 hget hcur hb hhid
    (hwK.toBC_congr hrK (Value.toBC_wrapFoldedField k _)) hres
  have hrest : ∀ j, j ≠ i → (Ω.update i out).bindings[j]? = Ω.bindings[j]? := fun j hj => by
    rw [Env.bindings_update Ω i out hget]
    exact List.getElem?_set_ne (Ne.symm hj)
  have hlen : (Ω.update i out).curFrame.bindings.length = Ω.curFrame.bindings.length :=
    Env.curFrame_bindings_length_update Ω i out
  have hc : ∀ E : Env, Env.consAnonList [] E = E := Env.consAnonList_nil
  have hno : Env.SimInvariantNoP3 D Δ Γ [] Ω :=
    ⟨hI.core, hI.closedCycles, hI.borrowDepAcyclic, hI.hiddenWf, hI.hiddenPinned, hI.pinnedLinks,
      hI.frozenKillSteps, hI.outerRevealedCovered, hI.anchorsContained, hI.varFrozen,
      hI.hiddenPinned2, hI.anchorsAcyclic, hI.frozenKillSteps2, hI.pmbAnchorsHidden,
      hI.phiFoldExists, hI.outerProtForms, hI.frozenKillStepsRef, hI.hiddenWfHeld⟩
  have hno' := hf.simInvariantKeptNoP3 hno hrest (fun _ => False)
    (fun π' ℓ α₀ α τ_p_0 τ_p w' hpos _ hout _ _ => by
      have h1 : (Ω.update i out).curFrame.bindings.length ≤ π'.pos := hout
      rw [hlen, hpos] at h1
      exact absurd h1 (by omega))
    (fun hle => absurd hcur (by omega))
  have hout : ∀ j, Ω.curFrame.bindings.length ≤ j →
      (Ω.update i out).bindings[j]? = Ω.bindings[j]? := fun j hj => hrest j (by omega)
  have hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hhid]
  have hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors := fun p => by rw [hancEq]
  have hk1 : Env.OuterProtKillForms D Δ Γ Ω := by simpa only [hc] using hI.outerProtKillForms
  have hk2 : Env.FksViewKillProt D Δ Γ Ω := by simpa only [hc] using hI.fksViewKillProt
  refine ⟨hr, ⟨hno'.core, hno'.closedCycles, hno'.borrowDepAcyclic, hno'.hiddenWf,
    hno'.hiddenPinned, hno'.pinnedLinks, hno'.frozenKillSteps, hno'.outerRevealedCovered,
    hno'.anchorsContained, hno'.varFrozen, hno'.hiddenPinned2, hno'.anchorsAcyclic,
    hno'.frozenKillSteps2, hno'.pmbAnchorsHidden, hno'.phiFoldExists, hno'.outerProtForms,
    hno'.frozenKillStepsRef, hno'.hiddenWfHeld, ?_, ?_, ?_, ?_,
    Env.HeldLoansLandedHS_m65D.nil D Γ _,
    (fun _ _ _ _ _ _ _ _ _ _ _ hk => by simp at hk), ?_⟩, hrel⟩
  · rw [hc]
    exact hs'.2.2.2.2.2.2
  · rw [hc]
    exact hs'.2.2.2.2.2.1
  · rw [hc]
    exact hk1.of_outerSame hlen hout hH hA
  · rw [hc]
    exact hk2.of_outerSame hlen hout hH hA
  · rw [hc]
    exact hfva

/-- `Env.FoldFieldRewriteAt_m109C.keepsEC_of_reorg` under
    `Env.FoldFieldRewriteAt_m109C.reorg`'s side conditions. -/
theorem Env.FoldFieldRewriteAt_m109C.keepsEC {Δ : TyVarCtx} {Γ : BC.LftCtx} {N u : Value}
    {Ω Ω' : Env} (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω)
    (h : Env.FoldFieldRewriteAt_m109C D Δ Γ N u Ω Ω')
    (hanc : ∀ {Γa : BC.LftCtx},
      (N.AnchorsDead Γa → u.AnchorsDead Γa) ∧ (N.AnchorsContained Γa → u.AnchorsContained Γa))
    (hkept : N.ResKept u) (hfva : Env.FksViewHidUnprot_m112D D Δ Γ Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω' :=
  have hs := hI.realState_m68D
  h.keepsEC_of_reorg hI (h.reorg hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hanc) hkept hfva

end BorrowCheck.LLBCA

end
