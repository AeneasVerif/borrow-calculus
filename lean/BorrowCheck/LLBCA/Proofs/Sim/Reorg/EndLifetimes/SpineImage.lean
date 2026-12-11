module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SpineTarget

/-!
# The path-image target condition (R0′ item 2)

`BC.ImgOK D Bad u u' L σ σ' τ`: for the replacement `σ ↦ σ'` along a spine path with leaf
`u ↦ u'`, the target `τ` satisfies, **only along the image of the changed path**: the leaf
condition `L` at the leaf's image; no `Bad` region at a target shared loan entered by
Subtype-SharedLoan-Right (F1's index); and the same, recursively, for the targets read by the
target-side rules and the congruences. Off the image (unchanged nodes, `σ = σ'`) it asks nothing.
It is a `BC.SpineTgt` (`BC.ImgOK.spineTgt`), so `SubtypeTF.spinePathT` applies.

For NORM (`L := BC.NormLeafOK`: the target's region at `M`'s image is not bad) this is
`BC.SubtypeTF.normPathImg`: the crossing needs only the region at `M`'s image and the shared-loan
regions on the image, not the whole crossed promise. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.BC

theorem Ty.sizeOf_pos' (v : Ty) : 0 < sizeOf v := by
  cases v with
  | lit | var | mutBorrow | mutLoan | shrBorrow | shrLoan | resBorrow | resLoan | box | tuple | adt
    | cons | bot | fnPtr | symbolic | ifThenElse | variants =>
    simp only [Ty.lit.sizeOf_spec, Ty.var.sizeOf_spec, Ty.tuple.sizeOf_spec,
      Ty.mutBorrow.sizeOf_spec, Ty.mutLoan.sizeOf_spec, Ty.shrBorrow.sizeOf_spec,
      Ty.shrLoan.sizeOf_spec, Ty.resBorrow.sizeOf_spec, Ty.resLoan.sizeOf_spec,
      Ty.box.sizeOf_spec, Ty.adt.sizeOf_spec, Ty.cons.sizeOf_spec, Ty.bot.sizeOf_spec,
      Ty.fnPtr.sizeOf_spec, Ty.symbolic.sizeOf_spec, Ty.ifThenElse.sizeOf_spec,
      Ty.variants.sizeOf_spec]; omega

/-- **The path-image target condition** (see the module docstring). -/
def ImgOK (D : DeclCtx) (Bad : Option Lifetime → Prop) (u u' : Ty) (L : Ty → Prop) :
    Ty → Ty → Ty → Prop
  | σ, σ', τ => σ ≠ σ' →
      (σ = u → σ' = u' → L τ) ∧
      (∀ α τ', τ = .mutLoan α τ' → ImgOK D Bad u u' L σ σ' τ') ∧
      (∀ α τ', τ = .shrLoan α τ' → ¬ Bad (LftVar.toFree? α) ∧ ImgOK D Bad u u' L σ σ' τ') ∧
      (∀ α τ_p τ_c β τ_f, τ = .resLoan α τ_p τ_c β τ_f → ImgOK D Bad u u' L σ σ' (.mutLoan β τ_f)) ∧
      (∀ α τ_p β τ_f, τ = .resBorrow α τ_p β τ_f →
        ImgOK D Bad u u' L σ σ' (.mutBorrow β τ_f τ_p)) ∧
      (∀ β β' σ₀ σ₀', σ = .shrLoan β σ₀ → σ' = .shrLoan β' σ₀' → ImgOK D Bad u u' L σ₀ σ₀' τ) ∧
      (∀ β β' σ₀ σ₀', σ = .mutLoan β σ₀ → σ' = .mutLoan β' σ₀' → ImgOK D Bad u u' L σ₀ σ₀' τ) ∧
      (∀ σ₀ σ₀' τ', σ = .box σ₀ → σ' = .box σ₀' → τ = .box τ' → ImgOK D Bad u u' L σ₀ σ₀' τ') ∧
      (∀ β p σ₀ β₁ p₁ σ₀' β₂ p₂ τ_c, σ = .mutBorrow β p σ₀ → σ' = .mutBorrow β₁ p₁ σ₀' →
        τ = .mutBorrow β₂ p₂ τ_c → ImgOK D Bad u u' L σ₀ σ₀' τ_c) ∧
      (∀ σs σs' τs, σ = .tuple σs → σ' = .tuple σs' → τ = .tuple τs →
        ∀ j (h₁ : j < σs.length) (h₂ : j < σs'.length) (h₃ : j < τs.length),
          ImgOK D Bad u u' L σs[j] σs'[j] τs[j]) ∧
      (∀ T n τs υs T₁ n₁ τs₁ υs' T₂ n₂ τs₂ ws, σ = .cons T n τs υs → σ' = .cons T₁ n₁ τs₁ υs' →
        τ = .cons T₂ n₂ τs₂ ws →
        ∀ j (h₁ : j < υs.length) (h₂ : j < υs'.length) (h₃ : j < ws.length),
          ImgOK D Bad u u' L υs[j] υs'[j] ws[j]) ∧
      (∀ T n τs υs T₁ n₁ τs₁ υs' Tn αs τs', σ = .cons T n τs υs → σ' = .cons T₁ n₁ τs₁ υs' →
        τ = .adt Tn αs τs' →
        ∀ (T_d : TypeDecl) (αs' : List (Option Lifetime)) (τf : List Ty),
          D.HasTypeDecl Tn T_d → αs = αs'.map LftVar.ofOpt → T_d.fieldTypes n αs' τs' = τf →
          ∀ j (h₁ : j < υs.length) (h₂ : j < υs'.length) (h₃ : j < τf.length),
            ImgOK D Bad u u' L υs[j] υs'[j] τf[j]) ∧
      (∀ α τ_p σ₀ β τ_f α₁ τ_p₁ σ₀' β₁ τ_f₁ α₂ τ_p₂ τ_c β₂ τ_f₂,
        σ = .resLoan α τ_p σ₀ β τ_f → σ' = .resLoan α₁ τ_p₁ σ₀' β₁ τ_f₁ →
        τ = .resLoan α₂ τ_p₂ τ_c β₂ τ_f₂ → ImgOK D Bad u u' L σ₀ σ₀' τ_c) ∧
      (∀ s σ₀ σ₁ s₁ σ₀' σ₁' s₂ τ₀ τ₁, σ = .ifThenElse s σ₀ σ₁ → σ' = .ifThenElse s₁ σ₀' σ₁' →
        τ = .ifThenElse s₂ τ₀ τ₁ → ImgOK D Bad u u' L σ₀ σ₀' τ₀ ∧ ImgOK D Bad u u' L σ₁ σ₁' τ₁) ∧
      (∀ T n τs υs T₁ n₁ τs₁ υs' T₂ τs₂ W ws, σ = .cons T n τs υs → σ' = .cons T₁ n₁ τs₁ υs' →
        τ = .variants T₂ τs₂ W → Variants.lookup W n = some ws →
        ∀ j (h₁ : j < υs.length) (h₂ : j < υs'.length) (h₃ : j < ws.length),
          ImgOK D Bad u u' L υs[j] υs'[j] ws[j]) ∧
      (∀ T τs V T₁ τs₁ V' n υs υs' k τ₀, σ = .variants T τs V → σ' = .variants T₁ τs₁ V' →
        Variants.lookup V n = some υs → Variants.lookup V' n = some υs' →
        ∀ (h₁ : k < υs.length) (h₂ : k < υs'.length), Ty.VariantsFieldStep_m638 D T n k τ τ₀ →
          ImgOK D Bad u u' L υs[k] υs'[k] τ₀)
termination_by σ _ τ => (sizeOf σ, sizeOf τ)
decreasing_by
  · subst_vars
    exact Prod.Lex.right _ (by simp only [Ty.mutLoan.sizeOf_spec]; omega)
  · subst_vars
    exact Prod.Lex.right _ (by simp only [Ty.shrLoan.sizeOf_spec]; omega)
  · subst_vars
    exact Prod.Lex.right _ (by
      have := Ty.sizeOf_pos' τ_c
      simp only [Ty.mutLoan.sizeOf_spec, Ty.resLoan.sizeOf_spec]
      omega)
  · subst_vars
    exact Prod.Lex.right _ (by
      have := sizeOf_optLftVar_pos' α
      simp only [Ty.mutBorrow.sizeOf_spec, Ty.resBorrow.sizeOf_spec]
      omega)
  · subst_vars
    exact Prod.Lex.left _ _ (by simp only [Ty.shrLoan.sizeOf_spec]; omega)
  · subst_vars
    exact Prod.Lex.left _ _ (by simp only [Ty.mutLoan.sizeOf_spec]; omega)
  · subst_vars
    exact Prod.Lex.left _ _ (by simp only [Ty.box.sizeOf_spec]; omega)
  · subst_vars
    exact Prod.Lex.left _ _ (by simp only [Ty.mutBorrow.sizeOf_spec]; omega)
  · subst_vars
    exact Prod.Lex.left _ _ (by
      have := List.sizeOf_lt_of_mem (List.getElem_mem h₁)
      simp only [Ty.tuple.sizeOf_spec]
      omega)
  · subst_vars
    exact Prod.Lex.left _ _ (by
      have := List.sizeOf_lt_of_mem (List.getElem_mem h₁)
      simp only [Ty.cons.sizeOf_spec]
      omega)
  · subst_vars
    exact Prod.Lex.left _ _ (by
      have := List.sizeOf_lt_of_mem (List.getElem_mem h₁)
      simp only [Ty.cons.sizeOf_spec]
      omega)
  · subst_vars
    exact Prod.Lex.left _ _ (by simp only [Ty.resLoan.sizeOf_spec]; omega)
  · subst_vars
    exact Prod.Lex.left _ _ (by simp only [Ty.ifThenElse.sizeOf_spec]; omega)
  · subst_vars
    exact Prod.Lex.left _ _ (by simp only [Ty.ifThenElse.sizeOf_spec]; omega)
  · subst_vars
    exact Prod.Lex.left _ _ (by
      have := List.sizeOf_lt_of_mem (List.getElem_mem h₁)
      simp only [Ty.cons.sizeOf_spec]
      omega)
  · subst_vars
    exact Prod.Lex.left _ _ (by
      have h₃ := List.sizeOf_lt_of_mem (List.getElem_mem h₁)
      have h₄ := List.sizeOf_lt_of_mem (Variants.lookup_mem (V := V) (υs := υs) (by assumption))
      simp only [Option.some.sizeOf_spec] at h₄
      simp only [Ty.variants.sizeOf_spec]
      omega)

section ImgOK

variable {D : DeclCtx} {Bad : Option Lifetime → Prop} {u u' : Ty} {L : Ty → Prop}

theorem ImgOK.unfold {σ σ' τ : Ty} (h : ImgOK D Bad u u' L σ σ' τ) (hne : σ ≠ σ') :
    (σ = u → σ' = u' → L τ) ∧
      (∀ α τ', τ = .mutLoan α τ' → ImgOK D Bad u u' L σ σ' τ') ∧
      (∀ α τ', τ = .shrLoan α τ' → ¬ Bad (LftVar.toFree? α) ∧ ImgOK D Bad u u' L σ σ' τ') ∧
      (∀ α τ_p τ_c β τ_f, τ = .resLoan α τ_p τ_c β τ_f →
        ImgOK D Bad u u' L σ σ' (.mutLoan β τ_f)) ∧
      (∀ α τ_p β τ_f, τ = .resBorrow α τ_p β τ_f →
        ImgOK D Bad u u' L σ σ' (.mutBorrow β τ_f τ_p)) ∧
      (∀ β β' σ₀ σ₀', σ = .shrLoan β σ₀ → σ' = .shrLoan β' σ₀' → ImgOK D Bad u u' L σ₀ σ₀' τ) ∧
      (∀ β β' σ₀ σ₀', σ = .mutLoan β σ₀ → σ' = .mutLoan β' σ₀' → ImgOK D Bad u u' L σ₀ σ₀' τ) ∧
      (∀ σ₀ σ₀' τ', σ = .box σ₀ → σ' = .box σ₀' → τ = .box τ' → ImgOK D Bad u u' L σ₀ σ₀' τ') ∧
      (∀ β p σ₀ β₁ p₁ σ₀' β₂ p₂ τ_c, σ = .mutBorrow β p σ₀ → σ' = .mutBorrow β₁ p₁ σ₀' →
        τ = .mutBorrow β₂ p₂ τ_c → ImgOK D Bad u u' L σ₀ σ₀' τ_c) ∧
      (∀ σs σs' τs, σ = .tuple σs → σ' = .tuple σs' → τ = .tuple τs →
        ∀ j (h₁ : j < σs.length) (h₂ : j < σs'.length) (h₃ : j < τs.length),
          ImgOK D Bad u u' L σs[j] σs'[j] τs[j]) ∧
      (∀ T n τs υs T₁ n₁ τs₁ υs' T₂ n₂ τs₂ ws, σ = .cons T n τs υs → σ' = .cons T₁ n₁ τs₁ υs' →
        τ = .cons T₂ n₂ τs₂ ws →
        ∀ j (h₁ : j < υs.length) (h₂ : j < υs'.length) (h₃ : j < ws.length),
          ImgOK D Bad u u' L υs[j] υs'[j] ws[j]) ∧
      (∀ T n τs υs T₁ n₁ τs₁ υs' Tn αs τs', σ = .cons T n τs υs → σ' = .cons T₁ n₁ τs₁ υs' →
        τ = .adt Tn αs τs' →
        ∀ (T_d : TypeDecl) (αs' : List (Option Lifetime)) (τf : List Ty),
          D.HasTypeDecl Tn T_d → αs = αs'.map LftVar.ofOpt → T_d.fieldTypes n αs' τs' = τf →
          ∀ j (h₁ : j < υs.length) (h₂ : j < υs'.length) (h₃ : j < τf.length),
            ImgOK D Bad u u' L υs[j] υs'[j] τf[j]) ∧
      (∀ α τ_p σ₀ β τ_f α₁ τ_p₁ σ₀' β₁ τ_f₁ α₂ τ_p₂ τ_c β₂ τ_f₂,
        σ = .resLoan α τ_p σ₀ β τ_f → σ' = .resLoan α₁ τ_p₁ σ₀' β₁ τ_f₁ →
        τ = .resLoan α₂ τ_p₂ τ_c β₂ τ_f₂ → ImgOK D Bad u u' L σ₀ σ₀' τ_c) ∧
      (∀ s σ₀ σ₁ s₁ σ₀' σ₁' s₂ τ₀ τ₁, σ = .ifThenElse s σ₀ σ₁ → σ' = .ifThenElse s₁ σ₀' σ₁' →
        τ = .ifThenElse s₂ τ₀ τ₁ → ImgOK D Bad u u' L σ₀ σ₀' τ₀ ∧ ImgOK D Bad u u' L σ₁ σ₁' τ₁) ∧
      (∀ T n τs υs T₁ n₁ τs₁ υs' T₂ τs₂ W ws, σ = .cons T n τs υs → σ' = .cons T₁ n₁ τs₁ υs' →
        τ = .variants T₂ τs₂ W → Variants.lookup W n = some ws →
        ∀ j (h₁ : j < υs.length) (h₂ : j < υs'.length) (h₃ : j < ws.length),
          ImgOK D Bad u u' L υs[j] υs'[j] ws[j]) ∧
      (∀ T τs V T₁ τs₁ V' n υs υs' k τ₀, σ = .variants T τs V → σ' = .variants T₁ τs₁ V' →
        Variants.lookup V n = some υs → Variants.lookup V' n = some υs' →
        ∀ (h₁ : k < υs.length) (h₂ : k < υs'.length), Ty.VariantsFieldStep_m638 D T n k τ τ₀ →
          ImgOK D Bad u u' L υs[k] υs'[k] τ₀) := by
  rw [ImgOK] at h
  exact h hne

/-- At the leaf, the leaf condition. -/
theorem ImgOK.leaf {τ : Ty} (h : ImgOK D Bad u u' L u u' τ) (hne : u ≠ u') : L τ :=
  (h.unfold hne).1 rfl rfl

/-- `ImgOK` is closed along the changed path: it is a target condition of the crossing. -/
theorem ImgOK.spineTgt : SpineTgt D Bad (ImgOK D Bad u u' L) where
  wMutLoan hne h := (h.unfold hne).2.1 _ _ rfl
  wShrLoan hne h := ((h.unfold hne).2.2.1 _ _ rfl).2
  shrRegion hne h := by
    have h' := ((h.unfold hne).2.2.1 _ _ rfl).1
    simpa [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] using h'
  wResLoan hne h := (h.unfold hne).2.2.2.1 _ _ _ _ _ rfl
  wResBorrow hne h := (h.unfold hne).2.2.2.2.1 _ _ _ _ rfl
  box hc h := (h.unfold (fun he => hc (by cases he; rfl))).2.2.2.2.2.2.2.1 _ _ _ rfl rfl rfl
  mutBorrow hc h :=
    (h.unfold (fun he => hc (by cases he; rfl))).2.2.2.2.2.2.2.2.1 _ _ _ _ _ _ _ _ _ rfl rfl rfl
  tuple := by
    intro τs τs' i σ₀ σ₀' τ' hget hget' hc h
    obtain ⟨hi, e₀⟩ := List.getElem?_eq_some_iff.mp hget
    obtain ⟨hi', e₀'⟩ := List.getElem?_eq_some_iff.mp hget'
    have hne : Ty.tuple τs ≠ .tuple (τs.set i σ₀') := fun he => hc (by
      have h' := congrArg (·[i]?) (Ty.tuple.inj he)
      simp only [List.getElem?_set_self hi, hget, Option.some.injEq] at h'
      exact h')
    have h₁ := (h.unfold hne).2.2.2.2.2.2.2.2.2.1 _ _ _ rfl rfl rfl i hi (by simpa using hi) hi'
    simp only [List.getElem_set_self] at h₁
    rw [e₀, e₀'] at h₁
    exact h₁
  cons := by
    intro Tn n τs υs τs₂ υs₂ k σ₀ σ₀' τ' hget hget' hc h
    obtain ⟨hk, e₀⟩ := List.getElem?_eq_some_iff.mp hget
    obtain ⟨hk', e₀'⟩ := List.getElem?_eq_some_iff.mp hget'
    have hne : Ty.cons Tn n τs υs ≠ .cons Tn n τs (υs.set k σ₀') := fun he => hc (by
      have h' := congrArg (·[k]?) (Ty.cons.inj he).2.2.2
      simp only [List.getElem?_set_self hk, hget, Option.some.injEq] at h'
      exact h')
    have h₁ := (h.unfold hne).2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl k hk
      (by simpa using hk) hk'
    simp only [List.getElem_set_self] at h₁
    rw [e₀, e₀'] at h₁
    exact h₁
  consAdt := by
    intro Tn n τs υs τs' τf k σ₀ σ₀' τ T_d αs' hget hc hT h hτf hk'
    obtain ⟨hk, e₀⟩ := List.getElem?_eq_some_iff.mp hget
    obtain ⟨hkf, e₀'⟩ := List.getElem?_eq_some_iff.mp hk'
    have hne : Ty.cons Tn n τs υs ≠ .cons Tn n τs (υs.set k σ₀') := fun he => hc (by
      have h' := congrArg (·[k]?) (Ty.cons.inj he).2.2.2
      simp only [List.getElem?_set_self hk, hget, Option.some.injEq] at h'
      exact h')
    have h₁ := (h.unfold hne).2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl T_d αs' τf
      hT rfl hτf k hk (by simpa using hk) hkf
    simp only [List.getElem_set_self] at h₁
    rw [e₀, e₀'] at h₁
    exact h₁
  mutLoan hc h := by
    have h₀ := (h.unfold (fun he => hc (by cases he; rfl))).2.2.2.2.2.2.1 _ _ _ _ rfl rfl
    exact (h₀.unfold hc).2.1 _ _ rfl
  mutStrip hc h := (h.unfold (fun he => hc (by cases he; rfl))).2.2.2.2.2.2.1 _ _ _ _ rfl rfl
  shrLoan hc h := by
    have h₀ := (h.unfold (fun he => hc (by cases he; rfl))).2.2.2.2.2.1 _ _ _ _ rfl rfl
    exact ((h₀.unfold hc).2.2.1 _ _ rfl).2
  shrStrip hc h := (h.unfold (fun he => hc (by cases he; rfl))).2.2.2.2.2.1 _ _ _ _ rfl rfl
  resLoan hc h :=
    (h.unfold (fun he => hc (by cases he; rfl))).2.2.2.2.2.2.2.2.2.2.2.2.1
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl
  iteLeft hc h :=
    ((h.unfold (fun he => hc (by cases he; rfl))).2.2.2.2.2.2.2.2.2.2.2.2.2.1
      _ _ _ _ _ _ _ _ _ rfl rfl rfl).1
  iteRight hc h :=
    ((h.unfold (fun he => hc (by cases he; rfl))).2.2.2.2.2.2.2.2.2.2.2.2.2.1
      _ _ _ _ _ _ _ _ _ rfl rfl rfl).2
  consVariants := by
    intro Tn n τs υs τs₂ W υs₂ k σ₀ σ₀' τ' hget hl hget' hc h
    obtain ⟨hk, e₀⟩ := List.getElem?_eq_some_iff.mp hget
    obtain ⟨hk', e₀'⟩ := List.getElem?_eq_some_iff.mp hget'
    have hne : Ty.cons Tn n τs υs ≠ .cons Tn n τs (υs.set k σ₀') := fun he => hc (by
      have h' := congrArg (·[k]?) (Ty.cons.inj he).2.2.2
      simp only [List.getElem?_set_self hk, hget, Option.some.injEq] at h'
      exact h')
    have h₁ := (h.unfold hne).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl hl
      k hk (by simpa using hk) hk'
    simp only [List.getElem_set_self] at h₁
    rw [e₀, e₀'] at h₁
    exact h₁
  variants := by
    intro Tn τs W n υs k σ₀ σ₀' τ τ₀ hl hget hc h hvs
    obtain ⟨hk, e₀⟩ := List.getElem?_eq_some_iff.mp hget
    have hnW : n < W.length := Variants.lt_length_of_lookup hl
    have hl' : Variants.lookup (W.set n (some (υs.set k σ₀'))) n = some (υs.set k σ₀') :=
      Variants.lookup_set_self hnW
    have hne : Ty.variants Tn τs W ≠ .variants Tn τs (W.set n (some (υs.set k σ₀'))) :=
      fun he => hc (by
        have hW := (Ty.variants.inj he).2.2
        rw [← hW, hl, Option.some.injEq] at hl'
        have h' := congrArg (·[k]?) hl'
        simp only [List.getElem?_set_self hk, hget, Option.some.injEq] at h'
        exact h')
    have h₁ := (h.unfold hne).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ _ _ _ n υs (υs.set k σ₀') k τ₀
      rfl rfl hl hl' hk (by simpa using hk) hvs
    simp only [List.getElem_set_self] at h₁
    rw [e₀] at h₁
    exact h₁

end ImgOK

section NormImg

variable {D : DeclCtx} {Δ : TyVarCtx} {Θ₀ : LftCtx} {a : Lifetime}

/-- `NormBad` is upward closed from live lifetimes. -/
theorem NormBad.badUp (Θ₀ : LftCtx) (a : Lifetime) : BadUp Θ₀ (NormBad Θ₀ a) where
  notNone := NormBad.not_none
  up := fun _ _ _ ⟨γ, hγ, hγa, hγν⟩ hνδ => ⟨γ, hγ, hγa, .trans hγν hνδ⟩

/-- **The NORM leaf condition**: at `M`'s image, a target mutable-borrow type has a region that
    is not bad (`&∅ mut ≤ &x mut` needs `x` dead). -/
def NormLeafOK (Θ₀ : LftCtx) (a : Lifetime) (τ : Ty) : Prop :=
  ∀ (β : Option Lifetime) (p c : Ty), τ = .mutBorrow β p c → ¬ NormBad Θ₀ a β

/-- The path-image target condition of a NORM of `&a mut (τp | τc)`. -/
abbrev NormImgOK (D : DeclCtx) (Θ₀ : LftCtx) (a : Lifetime) (τp τc : Ty) :
    Ty → Ty → Ty → Prop :=
  ImgOK D (NormBad Θ₀ a) (.mutBorrow (some a : Option Lifetime) τp τc)
    (.mutBorrow (none : Option Lifetime) τp τc) (NormLeafOK Θ₀ a)

theorem NormImg.leaf_ne {τp τc : Ty} :
    Ty.mutBorrow (some a : Option Lifetime) τp τc ≠ .mutBorrow (none : Option Lifetime) τp τc :=
  fun he => by simp at he

/-- The leaf of a changing spine path is well formed when the path's root is. -/
theorem Ty.SpinePath.wf_leaf {S : Ty → Ty → Ty → Prop} {R : Option Lifetime → Prop}
    {E : Ty → Ty → Ty → Prop} {u u' σ σ' : Ty} {D : DeclCtx} {Δ : TyVarCtx}
    (h : Ty.SpinePath S R E u u' σ σ') : σ ≠ σ' → σ.WellFormed D Δ → u.WellFormed D Δ := by
  induction h with
  | here => exact fun _ hw => hw
  | keep => exact fun hne => absurd rfl hne
  | @box σ₀ σ₀' _ ih =>
      exact fun hne hw => ih (fun he => hne (by rw [he])) (Ty.WellFormed.box_iff.mp hw)
  | @mutBorrow β p σ₀ σ₀' _ _ ih =>
      exact fun hne hw => ih (fun he => hne (by rw [he]))
        (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1
  | @tuple τs i σ₀ σ₀' hget _ ih =>
      intro hne hw
      refine ih (fun he => hne ?_) (Ty.WellFormed.tuple_iff.mp hw σ₀ (List.mem_of_getElem? hget))
      subst he
      obtain ⟨hi, e₀⟩ := List.getElem?_eq_some_iff.mp hget
      rw [← e₀, List.set_getElem_self]
  | @cons Tn n τs υs k σ₀ σ₀' hget _ ih =>
      intro hne hw
      refine ih (fun he => hne ?_) ((Ty.WellFormed.cons_iff.mp hw).2.2 σ₀ (List.mem_of_getElem? hget))
      subst he
      obtain ⟨hk, e₀⟩ := List.getElem?_eq_some_iff.mp hget
      rw [← e₀, List.set_getElem_self]
  | @mutLoan β σ₀ σ₀' _ ih =>
      exact fun hne hw => ih (fun he => hne (by rw [he])) (Ty.WellFormed.mutLoan_iff.mp hw).1
  | @shrLoan β σ₀ σ₀' _ _ ih =>
      exact fun hne hw => ih (fun he => hne (by rw [he])) (Ty.WellFormed.shrLoan_iff.mp hw).1
  | @resLoan α β τ_p σ₀ σ₀' τ_f _ _ _ ih =>
      exact fun hne hw => ih (fun he => hne (by rw [he]))
        (Ty.WellFormed.resLoan_iff.mp hw).2.2.2.1
  | @iteLeft s σ₀ σ₀' τ₁ _ ih =>
      exact fun hne hw => ih (fun he => hne (by rw [he]))
        (Ty.WellFormed.ifThenElse_iff.mp hw).2.1
  | @iteRight s τ₀ σ₀ σ₀' _ ih =>
      exact fun hne hw => ih (fun he => hne (by rw [he]))
        (Ty.WellFormed.ifThenElse_iff.mp hw).2.2
  | @variants Tn τs W n υs k σ₀ σ₀' hl hget _ ih =>
      intro hne hw
      obtain ⟨hk, e₀⟩ := List.getElem?_eq_some_iff.mp hget
      refine ih (fun he => hne ?_) (by rw [← e₀]; exact (Ty.WellFormed.variants_inv hw).2 _ _ hl _ hk)
      subst he
      rw [← e₀, List.set_getElem_self, Variants.set_lookup_self_m639 hl]

/-- **The NORM crossing with the path-image target condition** (R0′ item 2): as
    `BC.SubtypeTF.normPath`, but the target need only satisfy `BC.NormImgOK` (the region at
    `M`'s image and the shared-loan regions on the image are not bad), and the crossed borrows'
    promises likewise relative to their own contents. -/
theorem SubtypeTF.normPathImg (hD : D.WellFormed) {τp τc : Ty}
    (hfull : Subtype D Δ Θ₀ ∅ τc τp) (hτp : τp.WellFormed D Δ)
    {σ σ' : Ty}
    (hp : Ty.SpinePath (fun σ σ' p => NormImgOK D Θ₀ a τp τc σ σ' p) (fun β => ¬ NormBad Θ₀ a β)
      (fun _ _ _ => False) (.mutBorrow (some a : Option Lifetime) τp τc)
      (.mutBorrow (none : Option Lifetime) τp τc) σ σ')
    (hwf : σ.WellFormed D Δ) {Θ : LftCtx} {Α : LftSet} {τ : Ty} (hΘ : CtxBelow Θ₀ Θ)
    (hΑ : SpineIdxOK (NormBad Θ₀ a) Α) (hτ : σ ≠ σ' → NormImgOK D Θ₀ a τp τc σ σ' τ)
    (h : SubtypeTF D Δ Θ Α σ τ) : SubtypeTF D Δ Θ Α σ' τ := by
  by_cases hσ : σ = σ'
  · exact hσ ▸ h
  have hwu := hp.wf_leaf hσ hwf
  have hTg : SpineTgt D (NormBad Θ₀ a) (NormImgOK D Θ₀ a τp τc) := ImgOK.spineTgt
  have hcu : Compat D (.mutBorrow (some a : Option Lifetime) τp τc)
      (.mutBorrow (none : Option Lifetime) τp τc) := .mutBorrow rfl rfl (.reflOld rfl) (.reflOld rfl)
  have hdead : ∀ Θ', CtxBelow Θ₀ Θ' → ¬ NormBad Θ₀ a (some a) → LftDead Θ' (some a) := by
    intro Θ' hΘ' hn
    by_cases ha : a ∈ Θ'.live
    · exact absurd ⟨a, hΘ'.live a ha, .reflOld rfl, .reflOld rfl⟩ hn
    · exact .dead rfl ha
  have hrefl : ∀ Θ', CtxBelow Θ₀ Θ' → NormImgOK D Θ₀ a τp τc (.mutBorrow (some a : Option Lifetime) τp τc)
      (.mutBorrow (none : Option Lifetime) τp τc) (.mutBorrow (some a : Option Lifetime) τp τc) →
      ∀ Α', SubtypeTF D Δ Θ' Α' (.mutBorrow (none : Option Lifetime) τp τc)
        (.mutBorrow (some a : Option Lifetime) τp τc) := fun Θ' hΘ' hu _ =>
    SubtypeTF.mutBorrow_none_le_dead (hdead Θ' hΘ' (hu.leaf NormImg.leaf_ne _ _ _ rfl)) hτp
  have hB : SpineRecB D Δ Θ₀ (NormBad Θ₀ a) (.mutBorrow (some a : Option Lifetime) τp τc)
      (.mutBorrow (none : Option Lifetime) τp τc) := by
    intro Θ' Α' inside hΘ' hΑ' hf
    obtain ⟨-, hfc⟩ := hf.mutBorrow_inv hD hwu
    exact .mutBorrow rfl (hfull.mono hΘ'.le)
      (hfc.change_alpha fun γ hγ => .inl (NormIdxOK.filterLe_a hΘ' hΑ' γ hγ))
  have hleafA : ∀ (Θ' : LftCtx) (Α' : LftSet) (τ' : Ty),
      SpineRecAT D Δ Θ₀ (NormBad Θ₀ a) (NormImgOK D Θ₀ a τp τc)
        (.mutBorrow (some a : Option Lifetime) τp τc) (.mutBorrow (none : Option Lifetime) τp τc)
        (sizeOf τ') →
      CtxBelow Θ₀ Θ' → SpineIdxOK (NormBad Θ₀ a) Α' →
      Ty.mutBorrow (some a : Option Lifetime) τp τc ≠ .mutBorrow (none : Option Lifetime) τp τc →
      NormImgOK D Θ₀ a τp τc (.mutBorrow (some a : Option Lifetime) τp τc)
        (.mutBorrow (none : Option Lifetime) τp τc) τ' →
      SubtypeTF D Δ Θ' Α' (.mutBorrow (some a : Option Lifetime) τp τc) τ' →
      SubtypeTF D Δ Θ' Α' (.mutBorrow (none : Option Lifetime) τp τc) τ' := by
    intro Θ' Α' τ' hrec hΘ' hΑ' hne hτ' h'
    cases h' with
    | refl he =>
        subst he
        exact hrefl Θ' hΘ' hτ' Α'
    | mutBorrow h0 h1 hge hp' hc hwfp =>
        simp only [Ty.mutBorrow.injEq] at h0
        obtain ⟨e0, rfl, rfl⟩ := h0
        have e0' := congrArg LftVar.toFree? e0
        simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e0'
        subst e0' h1
        have hL := hτ'.leaf hne _ _ _ rfl
        have hb := hΘ'.dead_of_tgt hge (fun x hx => by subst hx; exact hL)
        exact .mutBorrow rfl rfl (.deadLe hb) hp'
          (hc.retarget_alpha fun γ hγ => .inl (NormIdxOK.filterLe_a hΘ' hΑ' γ hγ)) hwfp
    | mutLoanRight h0 h1 hsub =>
        subst h0 h1
        exact SubtypeTF.spineT_mutLoanRight hTg hrec hΘ' hΑ' hne hτ' hsub
    | mutLoanRightForget h0 h1 hsub hf =>
        subst h0 h1
        exact SubtypeTF.spineT_mutLoanRightForget hTg hrec hB hΘ' hΑ' hne hτ' hsub hf
    | shrLoanRight h0 h1 hsub =>
        subst h0 h1
        exact SubtypeTF.spineT_shrLoanRight hTg hrec hΘ' hΑ' hne hτ' hsub
    | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
        subst h1
        exact SubtypeTF.spineT_resLoanRight hTg hrec hΘ' hΑ' hne hτ' hd hc₁ hc₂ hsub hw₁ hw₂
    | resBorrowRight h1 hsub hw =>
        subst h1
        exact SubtypeTF.spineT_resBorrowRight hTg hrec hΘ' hΑ' hne hτ' hsub hw
    | bot h0 h1 hf hc hw =>
        subst h0 h1
        exact SubtypeTF.spine_bot hB hcu hΘ' hΑ' hf hc hw
    | mutBorrowDeadRight h1 hd hf hpc hc =>
        exact SubtypeTF.spine_mutBorrowDeadRight hB hcu hΘ' hΑ' h1 hd hf hpc hc
    | shrBorrowDeadRight h1 hd hf hc =>
        exact SubtypeTF.spine_shrBorrowDeadRight hB hcu hΘ' hΑ' h1 hd hf hc
    | _ => simp only [reduceCtorEq] at *
  exact SubtypeTF.spinePathT hD (NormBad.badUp Θ₀ a) hTg hcu hrefl hB hleafA
    (fun _ _ _ h => h.elim) hp hwf hΘ hΑ hτ h

/-- **`SubtypeTF.normPathImg` with reserved loans with a current on the path** (R27.8.2), given
    the re-choice `hE` of Subtype-ReservedLoan-Left's intermediate at each such node: as
    `BC.SubtypeTF.normPath`, but the target need only satisfy `BC.NormImgOK` (the region at
    `M`'s image and the shared-loan regions on the image are not bad), and the crossed borrows'
    promises likewise relative to their own contents. -/
theorem SubtypeTF.normPathImgE (hD : D.WellFormed) {τp τc : Ty}
    (hfull : Subtype D Δ Θ₀ ∅ τc τp) (hτp : τp.WellFormed D Δ)
    {E : Ty → Ty → Ty → Prop}
    (hE : ∀ τ_p σ₀ σ₀', E τ_p σ₀ σ₀' → SpineResRechoiceT D Δ Θ₀ (NormImgOK D Θ₀ a τp τc) τ_p σ₀ σ₀')
    {σ σ' : Ty}
    (hp : Ty.SpinePath (fun σ σ' p => NormImgOK D Θ₀ a τp τc σ σ' p) (fun β => ¬ NormBad Θ₀ a β)
      E (.mutBorrow (some a : Option Lifetime) τp τc)
      (.mutBorrow (none : Option Lifetime) τp τc) σ σ')
    (hwf : σ.WellFormed D Δ) {Θ : LftCtx} {Α : LftSet} {τ : Ty} (hΘ : CtxBelow Θ₀ Θ)
    (hΑ : SpineIdxOK (NormBad Θ₀ a) Α) (hτ : σ ≠ σ' → NormImgOK D Θ₀ a τp τc σ σ' τ)
    (h : SubtypeTF D Δ Θ Α σ τ) : SubtypeTF D Δ Θ Α σ' τ := by
  by_cases hσ : σ = σ'
  · exact hσ ▸ h
  have hwu := hp.wf_leaf hσ hwf
  have hTg : SpineTgt D (NormBad Θ₀ a) (NormImgOK D Θ₀ a τp τc) := ImgOK.spineTgt
  have hcu : Compat D (.mutBorrow (some a : Option Lifetime) τp τc)
      (.mutBorrow (none : Option Lifetime) τp τc) := .mutBorrow rfl rfl (.reflOld rfl) (.reflOld rfl)
  have hdead : ∀ Θ', CtxBelow Θ₀ Θ' → ¬ NormBad Θ₀ a (some a) → LftDead Θ' (some a) := by
    intro Θ' hΘ' hn
    by_cases ha : a ∈ Θ'.live
    · exact absurd ⟨a, hΘ'.live a ha, .reflOld rfl, .reflOld rfl⟩ hn
    · exact .dead rfl ha
  have hrefl : ∀ Θ', CtxBelow Θ₀ Θ' → NormImgOK D Θ₀ a τp τc (.mutBorrow (some a : Option Lifetime) τp τc)
      (.mutBorrow (none : Option Lifetime) τp τc) (.mutBorrow (some a : Option Lifetime) τp τc) →
      ∀ Α', SubtypeTF D Δ Θ' Α' (.mutBorrow (none : Option Lifetime) τp τc)
        (.mutBorrow (some a : Option Lifetime) τp τc) := fun Θ' hΘ' hu _ =>
    SubtypeTF.mutBorrow_none_le_dead (hdead Θ' hΘ' (hu.leaf NormImg.leaf_ne _ _ _ rfl)) hτp
  have hB : SpineRecB D Δ Θ₀ (NormBad Θ₀ a) (.mutBorrow (some a : Option Lifetime) τp τc)
      (.mutBorrow (none : Option Lifetime) τp τc) := by
    intro Θ' Α' inside hΘ' hΑ' hf
    obtain ⟨-, hfc⟩ := hf.mutBorrow_inv hD hwu
    exact .mutBorrow rfl (hfull.mono hΘ'.le)
      (hfc.change_alpha fun γ hγ => .inl (NormIdxOK.filterLe_a hΘ' hΑ' γ hγ))
  have hleafA : ∀ (Θ' : LftCtx) (Α' : LftSet) (τ' : Ty),
      SpineRecAT D Δ Θ₀ (NormBad Θ₀ a) (NormImgOK D Θ₀ a τp τc)
        (.mutBorrow (some a : Option Lifetime) τp τc) (.mutBorrow (none : Option Lifetime) τp τc)
        (sizeOf τ') →
      CtxBelow Θ₀ Θ' → SpineIdxOK (NormBad Θ₀ a) Α' →
      Ty.mutBorrow (some a : Option Lifetime) τp τc ≠ .mutBorrow (none : Option Lifetime) τp τc →
      NormImgOK D Θ₀ a τp τc (.mutBorrow (some a : Option Lifetime) τp τc)
        (.mutBorrow (none : Option Lifetime) τp τc) τ' →
      SubtypeTF D Δ Θ' Α' (.mutBorrow (some a : Option Lifetime) τp τc) τ' →
      SubtypeTF D Δ Θ' Α' (.mutBorrow (none : Option Lifetime) τp τc) τ' := by
    intro Θ' Α' τ' hrec hΘ' hΑ' hne hτ' h'
    cases h' with
    | refl he =>
        subst he
        exact hrefl Θ' hΘ' hτ' Α'
    | mutBorrow h0 h1 hge hp' hc hwfp =>
        simp only [Ty.mutBorrow.injEq] at h0
        obtain ⟨e0, rfl, rfl⟩ := h0
        have e0' := congrArg LftVar.toFree? e0
        simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e0'
        subst e0' h1
        have hL := hτ'.leaf hne _ _ _ rfl
        have hb := hΘ'.dead_of_tgt hge (fun x hx => by subst hx; exact hL)
        exact .mutBorrow rfl rfl (.deadLe hb) hp'
          (hc.retarget_alpha fun γ hγ => .inl (NormIdxOK.filterLe_a hΘ' hΑ' γ hγ)) hwfp
    | mutLoanRight h0 h1 hsub =>
        subst h0 h1
        exact SubtypeTF.spineT_mutLoanRight hTg hrec hΘ' hΑ' hne hτ' hsub
    | mutLoanRightForget h0 h1 hsub hf =>
        subst h0 h1
        exact SubtypeTF.spineT_mutLoanRightForget hTg hrec hB hΘ' hΑ' hne hτ' hsub hf
    | shrLoanRight h0 h1 hsub =>
        subst h0 h1
        exact SubtypeTF.spineT_shrLoanRight hTg hrec hΘ' hΑ' hne hτ' hsub
    | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
        subst h1
        exact SubtypeTF.spineT_resLoanRight hTg hrec hΘ' hΑ' hne hτ' hd hc₁ hc₂ hsub hw₁ hw₂
    | resBorrowRight h1 hsub hw =>
        subst h1
        exact SubtypeTF.spineT_resBorrowRight hTg hrec hΘ' hΑ' hne hτ' hsub hw
    | bot h0 h1 hf hc hw =>
        subst h0 h1
        exact SubtypeTF.spine_bot hB hcu hΘ' hΑ' hf hc hw
    | mutBorrowDeadRight h1 hd hf hpc hc =>
        exact SubtypeTF.spine_mutBorrowDeadRight hB hcu hΘ' hΑ' h1 hd hf hpc hc
    | shrBorrowDeadRight h1 hd hf hc =>
        exact SubtypeTF.spine_shrBorrowDeadRight hB hcu hΘ' hΑ' h1 hd hf hc
    | _ => simp only [reduceCtorEq] at *
  exact SubtypeTF.spinePathT hD (NormBad.badUp Θ₀ a) hTg hcu hrefl hB hleafA
    hE hp hwf hΘ hΑ hτ h

end NormImg

end BorrowCheck.BC

end
