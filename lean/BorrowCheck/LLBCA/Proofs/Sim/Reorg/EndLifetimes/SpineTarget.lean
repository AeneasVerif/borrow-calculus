module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SpineCross

/-!
# The spine crossing with a target condition restricted to the path image (R0′ item 2)

`SpineCross.lean`'s crossing asks the target `τ` to name no bad lifetime at all (`SpineTgtOK`).
The proof reads the target only along the image of the changed path: the image of each changed
node (congruences), the targets of the target-side rules (loan and reserved wrappers, whose
shared-loan regions enter the index, F1), and the leaf. This file abstracts the target condition
into any `T σ σ' τ` (`σ`, `σ'`: the source node before and after, `τ`: the target) closed under
those projections (`BC.SpineTgt`), and re-proves the crossing for it
(`Value.SpinePath.crossingT`, `SubtypeTF.spinePathT`). Every projection is asked only when the
node changes (`σ ≠ σ'`). `BC.ImgOK` is the least such condition: it constrains the target only
along the image (`BC.ImgOK.spineTgt`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.BC

section Target

variable {D : DeclCtx} {Δ : TyVarCtx} {Θ₀ : LftCtx} {Bad : Option Lifetime → Prop}
  {T : Ty → Ty → Ty → Prop} {E : Ty → Ty → Ty → Prop}

/-- **The closure of a target condition** `T σ σ' τ` along the changed path (source `σ ↦ σ'`,
    target `τ`): what the crossing reads, each only when the node changes. -/
structure SpineTgt (D : DeclCtx) (Bad : Option Lifetime → Prop)
    (T : Ty → Ty → Ty → Prop) : Prop where
  /-- Subtype-MutableLoan-Right / -RightForget. -/
  wMutLoan : ∀ {σ σ' τ' : Ty} {α : Option Lifetime}, σ ≠ σ' → T σ σ' (.mutLoan α τ') →
    T σ σ' τ'
  /-- Subtype-SharedLoan-Right (content). -/
  wShrLoan : ∀ {σ σ' τ' : Ty} {α : Option Lifetime}, σ ≠ σ' → T σ σ' (.shrLoan α τ') →
    T σ σ' τ'
  /-- A target shared loan's region enters the index (F1). -/
  shrRegion : ∀ {σ σ' τ' : Ty} {α : Option Lifetime}, σ ≠ σ' → T σ σ' (.shrLoan α τ') →
    ¬ Bad α
  /-- Subtype-ReservedLoan-Right. -/
  wResLoan : ∀ {σ σ' τ_p τ_c τ_f : Ty} {α β : Option Lifetime}, σ ≠ σ' →
    T σ σ' (.resLoan α τ_p τ_c β τ_f) → T σ σ' (.mutLoan β τ_f)
  /-- Subtype-ReservedBorrow-Right. -/
  wResBorrow : ∀ {σ σ' τ_p τ_f : Ty} {α β : Option Lifetime}, σ ≠ σ' →
    T σ σ' (.resBorrow α τ_p β τ_f) → T σ σ' (.mutBorrow β τ_f τ_p)
  box : ∀ {σ₀ σ₀' τ' : Ty}, σ₀ ≠ σ₀' → T (.box σ₀) (.box σ₀') (.box τ') → T σ₀ σ₀' τ'
  mutBorrow : ∀ {σ₀ σ₀' p p' τ_c : Ty} {β β' : Option Lifetime}, σ₀ ≠ σ₀' →
    T (.mutBorrow β p σ₀) (.mutBorrow β p σ₀') (.mutBorrow β' p' τ_c) → T σ₀ σ₀' τ_c
  tuple : ∀ {τs τs' : List Ty} {i : Nat} {σ₀ σ₀' τ' : Ty}, τs[i]? = some σ₀ →
    τs'[i]? = some τ' → σ₀ ≠ σ₀' → T (.tuple τs) (.tuple (τs.set i σ₀')) (.tuple τs') →
    T σ₀ σ₀' τ'
  cons : ∀ {Tn : String} {n : Nat} {τs υs τs₂ υs₂ : List Ty} {k : Nat} {σ₀ σ₀' τ' : Ty},
    υs[k]? = some σ₀ → υs₂[k]? = some τ' → σ₀ ≠ σ₀' →
    T (.cons Tn n τs υs) (.cons Tn n τs (υs.set k σ₀')) (.cons Tn n τs₂ υs₂) → T σ₀ σ₀' τ'
  consAdt : ∀ {Tn : String} {n : Nat} {τs υs τs' τf : List Ty} {k : Nat} {σ₀ σ₀' τ : Ty}
    {T_d : TypeDecl} {αs' : List (Option Lifetime)}, υs[k]? = some σ₀ → σ₀ ≠ σ₀' →
    D.HasTypeDecl Tn T_d →
    T (.cons Tn n τs υs) (.cons Tn n τs (υs.set k σ₀')) (.adt Tn (αs'.map LftVar.ofOpt) τs') →
    T_d.fieldTypes n αs' τs' = τf → τf[k]? = some τ → T σ₀ σ₀' τ
  mutLoan : ∀ {σ₀ σ₀' τ' : Ty} {β β' : Option Lifetime}, σ₀ ≠ σ₀' →
    T (.mutLoan β σ₀) (.mutLoan β σ₀') (.mutLoan β' τ') → T σ₀ σ₀' τ'
  /-- Subtype-MutableLoan-Dead-Left. -/
  mutStrip : ∀ {σ₀ σ₀' τ : Ty} {β : Option Lifetime}, σ₀ ≠ σ₀' →
    T (.mutLoan β σ₀) (.mutLoan β σ₀') τ → T σ₀ σ₀' τ
  shrLoan : ∀ {σ₀ σ₀' τ' : Ty} {β β' : Option Lifetime}, σ₀ ≠ σ₀' →
    T (.shrLoan β σ₀) (.shrLoan β σ₀') (.shrLoan β' τ') → T σ₀ σ₀' τ'
  /-- Subtype-SharedLoan-Subsumed / -Dead-Left. -/
  shrStrip : ∀ {σ₀ σ₀' τ : Ty} {β : Option Lifetime}, σ₀ ≠ σ₀' →
    T (.shrLoan β σ₀) (.shrLoan β σ₀') τ → T σ₀ σ₀' τ
  resLoan : ∀ {σ₀ σ₀' τ_p τ_f τ'_p τ'_c τ'_f : Ty} {α β α' β' : Option Lifetime}, σ₀ ≠ σ₀' →
    T (.resLoan α τ_p σ₀ β τ_f) (.resLoan α τ_p σ₀' β τ_f) (.resLoan α' τ'_p τ'_c β' τ'_f) →
    T σ₀ σ₀' τ'_c
  iteLeft : ∀ {s : SymbolicId} {σ₀ σ₀' τ₁ τ'₀ τ'₁ : Ty}, σ₀ ≠ σ₀' →
    T (.ifThenElse s σ₀ τ₁) (.ifThenElse s σ₀' τ₁) (.ifThenElse s τ'₀ τ'₁) → T σ₀ σ₀' τ'₀
  iteRight : ∀ {s : SymbolicId} {τ₀ σ₀ σ₀' τ'₀ τ'₁ : Ty}, σ₀ ≠ σ₀' →
    T (.ifThenElse s τ₀ σ₀) (.ifThenElse s τ₀ σ₀') (.ifThenElse s τ'₀ τ'₁) → T σ₀ σ₀' τ'₁
  /-- Round m639A: Subtype-Cons-Variants (a field of the constructor's variant). -/
  consVariants : ∀ {Tn : String} {n : Nat} {τs υs τs₂ : List Ty} {W : List (Option (List Ty))}
    {υs₂ : List Ty} {k : Nat} {σ₀ σ₀' τ' : Ty}, υs[k]? = some σ₀ →
    Variants.lookup W n = some υs₂ → υs₂[k]? = some τ' → σ₀ ≠ σ₀' →
    T (.cons Tn n τs υs) (.cons Tn n τs (υs.set k σ₀')) (.variants Tn τs₂ W) → T σ₀ σ₀' τ'
  /-- Round m639A: a field of a present variant of a source set of variants, at its target node
      in a structural target (`Ty.VariantsFieldStep_m638`). -/
  variants : ∀ {Tn : String} {τs : List Ty} {W : List (Option (List Ty))} {n : Nat}
    {υs : List Ty} {k : Nat} {σ₀ σ₀' τ τ₀ : Ty}, Variants.lookup W n = some υs →
    υs[k]? = some σ₀ → σ₀ ≠ σ₀' →
    T (.variants Tn τs W) (.variants Tn τs (W.set n (some (υs.set k σ₀')))) τ →
    Ty.VariantsFieldStep_m638 D Tn n k τ τ₀ → T σ₀ σ₀' τ₀

/-- The subtyping half of the crossing at a changed node, for targets smaller than `m`. -/
def SpineRecAT (D : DeclCtx) (Δ : TyVarCtx) (Θ₀ : LftCtx) (Bad : Option Lifetime → Prop)
    (T : Ty → Ty → Ty → Prop) (σ σ' : Ty) (m : Nat) : Prop :=
  ∀ (Θ : LftCtx) (Α : LftSet) (τ : Ty), sizeOf τ < m → CtxBelow Θ₀ Θ →
    SpineIdxOK Bad Α → σ ≠ σ' → T σ σ' τ → SubtypeTF D Δ Θ Α σ τ → SubtypeTF D Δ Θ Α σ' τ

/-- A child crossing: trivial when the child does not change. -/
theorem SpineRecAT.app {σ₀ σ₀' : Ty} (ih : ∀ m, SpineRecAT D Δ Θ₀ Bad T σ₀ σ₀' m)
    {Θ : LftCtx} {Α : LftSet} {τ : Ty} (hΘ : CtxBelow Θ₀ Θ) (hΑ : SpineIdxOK Bad Α)
    (hτ : σ₀ ≠ σ₀' → T σ₀ σ₀' τ) (h : SubtypeTF D Δ Θ Α σ₀ τ) : SubtypeTF D Δ Θ Α σ₀' τ := by
  by_cases hc : σ₀ = σ₀'
  · exact hc ▸ h
  · exact ih (sizeOf τ + 1) Θ Α τ (Nat.lt_succ_self _) hΘ hΑ hc (hτ hc) h

/-- `SpineResRechoice` for a target condition. -/
def SpineResRechoiceT (D : DeclCtx) (Δ : TyVarCtx) (Θ₀ : LftCtx)
    (T : Ty → Ty → Ty → Prop) (τ_p σ₀ σ₀' : Ty) : Prop :=
  ∀ (Θ : LftCtx) (Α : LftSet) (e : Ty), CtxBelow Θ₀ Θ → Subtype D Δ Θ Α σ₀ e →
    Compat D σ₀ e → Forgettable D Δ Θ ∅ false (.mutBorrow none τ_p e) →
    ∃ e', T σ₀ σ₀' e' ∧ Subtype D Δ Θ Α σ₀ e' ∧ Compat D σ₀ e' ∧
      Forgettable D Δ Θ ∅ false (.mutBorrow none τ_p e')

/-- The re-choice `e := τ_p` (`SpineResRechoice.of_promise`) for a target condition. -/
theorem SpineResRechoiceT.of_promise (hD : D.WellFormed) {τ_p σ₀ σ₀' : Ty}
    (hwp : τ_p.WellFormed D Δ) (hpc : Compat D τ_p σ₀) (hτp : T σ₀ σ₀' τ_p)
    (hF : ∀ Θ, CtxBelow Θ₀ Θ → Forgettable D Δ Θ ∅ false (.mutBorrow none τ_p τ_p)) :
    SpineResRechoiceT D Δ Θ₀ T τ_p σ₀ σ₀' := by
  intro Θ Α e hΘ hsub hce hf
  have hpe : Compat D τ_p e := .trans hpc hce
  have hwm : (Ty.mutBorrow none τ_p e).WellFormed D Δ :=
    Ty.WellFormed.mutBorrow_iff.mpr ⟨hpe, hwp, hpe.wf_fwd hD hwp, by simp [LftVar.ClosedIn]⟩
  obtain ⟨hep, -⟩ := Forgettable.mutBorrow_inv (β := none) hD hwm hf
  exact ⟨τ_p, hτp, hsub.trans (hep.mono_alpha (Finset.empty_subset _)), .symm hpc, hF Θ hΘ⟩

/-- The path of a crossing for a target condition: the crossed promises satisfy `T`. -/
abbrev SpineTgtPath (Bad : Option Lifetime → Prop) (T : Ty → Ty → Ty → Prop)
    (E : Ty → Ty → Ty → Prop) (u u' : Ty) : Ty → Ty → Prop :=
  Ty.SpinePath (fun σ σ' p => T σ σ' p) (fun β => ¬ Bad β) E u u'

/-! The target-side rules, for a target condition. -/

theorem SubtypeTF.spineT_mutLoanRight (hT : SpineTgt D Bad T) {σ σ' τ' : Ty}
    {α : Option Lifetime} {Θ : LftCtx} {Α : LftSet}
    (hrec : SpineRecAT D Δ Θ₀ Bad T σ σ' (sizeOf (Ty.mutLoan α τ')))
    (hΘ : CtxBelow Θ₀ Θ) (hΑ : SpineIdxOK Bad Α) (hne : σ ≠ σ') (hτ : T σ σ' (.mutLoan α τ'))
    (h : SubtypeTF D Δ Θ Α σ τ') : SubtypeTF D Δ Θ Α σ' (.mutLoan α τ') :=
  .mutLoanRight rfl rfl (hrec Θ Α τ' (by simp only [Ty.mutLoan.sizeOf_spec]; omega) hΘ hΑ hne
    (hT.wMutLoan hne hτ) h)

theorem SubtypeTF.spineT_mutLoanRightForget (hT : SpineTgt D Bad T) {σ σ' τ' : Ty}
    {α : Option Lifetime} {Θ : LftCtx} {Α : LftSet}
    (hrec : SpineRecAT D Δ Θ₀ Bad T σ σ' (sizeOf (Ty.mutLoan α τ')))
    (hB : SpineRecB D Δ Θ₀ Bad σ σ') (hΘ : CtxBelow Θ₀ Θ) (hΑ : SpineIdxOK Bad Α) (hne : σ ≠ σ')
    (hτ : T σ σ' (.mutLoan α τ')) (h : SubtypeTF D Δ (Θ.killOpt α) Α σ τ')
    (hf : Forgettable D Δ Θ Α true σ) : SubtypeTF D Δ Θ Α σ' (.mutLoan α τ') :=
  .mutLoanRightForget rfl rfl
    (hrec (Θ.killOpt α) Α τ' (by simp only [Ty.mutLoan.sizeOf_spec]; omega) (hΘ.kill α) hΑ hne
      (hT.wMutLoan hne hτ) h)
    (hB Θ Α true hΘ hΑ hf)

theorem SubtypeTF.spineT_shrLoanRight (hT : SpineTgt D Bad T) {σ σ' τ' : Ty}
    {α : Option Lifetime} {Θ : LftCtx} {Α : LftSet}
    (hrec : SpineRecAT D Δ Θ₀ Bad T σ σ' (sizeOf (Ty.shrLoan α τ')))
    (hΘ : CtxBelow Θ₀ Θ) (hΑ : SpineIdxOK Bad Α) (hne : σ ≠ σ') (hτ : T σ σ' (.shrLoan α τ'))
    (h : SubtypeTF D Δ Θ (insert α Α) σ τ') : SubtypeTF D Δ Θ Α σ' (.shrLoan α τ') :=
  .shrLoanRight rfl rfl (hrec Θ (insert α Α) τ' (by simp only [Ty.shrLoan.sizeOf_spec]; omega)
    hΘ (hΑ.insert (hT.shrRegion hne hτ)) hne (hT.wShrLoan hne hτ) h)

theorem SubtypeTF.spineT_resLoanRight (hT : SpineTgt D Bad T) {σ σ' τ_p τ_c τ_f : Ty}
    {α β : Option Lifetime} {Θ : LftCtx} {Α : LftSet}
    (hrec : SpineRecAT D Δ Θ₀ Bad T σ σ' (sizeOf (Ty.resLoan α τ_p τ_c β τ_f)))
    (hΘ : CtxBelow Θ₀ Θ) (hΑ : SpineIdxOK Bad Α) (hne : σ ≠ σ')
    (hτ : T σ σ' (.resLoan α τ_p τ_c β τ_f)) (hd : LftDead Θ α)
    (hc₁ : Compat D τ_p τ_c) (hc₂ : Compat D τ_c τ_f)
    (h : SubtypeTF D Δ Θ Α σ (.mutLoan β τ_f)) (hw₁ : τ_p.WellFormed D Δ)
    (hw₂ : τ_c.WellFormed D Δ) : SubtypeTF D Δ Θ Α σ' (.resLoan α τ_p τ_c β τ_f) :=
  .resLoanRight rfl hd hc₁ hc₂ (hrec Θ Α _
    (by
      have := sizeOf_optLftVar_pos' (α : Option LftVar)
      simp only [Ty.resLoan.sizeOf_spec, Ty.mutLoan.sizeOf_spec]; omega) hΘ hΑ hne
    (hT.wResLoan hne hτ) h) hw₁ hw₂

theorem SubtypeTF.spineT_resBorrowRight (hT : SpineTgt D Bad T) {σ σ' τ_p τ_f : Ty}
    {α β : Option Lifetime} {Θ : LftCtx} {Α : LftSet}
    (hrec : SpineRecAT D Δ Θ₀ Bad T σ σ' (sizeOf (Ty.resBorrow α τ_p β τ_f)))
    (hΘ : CtxBelow Θ₀ Θ) (hΑ : SpineIdxOK Bad Α) (hne : σ ≠ σ')
    (hτ : T σ σ' (.resBorrow α τ_p β τ_f))
    (h : SubtypeTF D Δ Θ Α σ (.mutBorrow β τ_f τ_p)) (hw : τ_f.WellFormed D Δ) :
    SubtypeTF D Δ Θ Α σ' (.resBorrow α τ_p β τ_f) := by
  have hs : sizeOf (Ty.mutBorrow (β : Option LftVar) τ_f τ_p) <
      sizeOf (Ty.resBorrow (α : Option LftVar) τ_p β τ_f) := by
    simp only [Ty.resBorrow.sizeOf_spec, Ty.mutBorrow.sizeOf_spec]
    have := sizeOf_optLftVar_pos' (α : Option LftVar)
    omega
  exact .resBorrowRight rfl (hrec Θ Α _ hs hΘ hΑ hne (hT.wResBorrow hne hτ) h) hw

section Path

variable {R : Option Lifetime → Prop} {u u' : Ty}

/-- **The `Refl` target condition descends to the leaf.** -/
theorem Ty.SpinePath.tgt_refl (hT : SpineTgt D Bad T) {σ σ' : Ty}
    (h : Ty.SpinePath (fun σ σ' p => T σ σ' p) R E u u' σ σ') :
    σ ≠ σ' → T σ σ' σ → T u u' u := by
  induction h with
  | here => exact fun _ h => h
  | keep => exact fun hne => absurd rfl hne
  | @box σ₀ σ₀' _ ih =>
      intro hne hτ
      have hc : σ₀ ≠ σ₀' := fun he => hne (by rw [he])
      exact ih hc (hT.box hc hτ)
  | @mutBorrow β p σ₀ σ₀' _ _ ih =>
      intro hne hτ
      have hc : σ₀ ≠ σ₀' := fun he => hne (by rw [he])
      exact ih hc (hT.mutBorrow hc hτ)
  | @tuple τs i σ₀ σ₀' hget _ ih =>
      intro hne hτ
      have hc : σ₀ ≠ σ₀' := fun he => hne (by
        subst he
        obtain ⟨hi, e₀⟩ := List.getElem?_eq_some_iff.mp hget
        rw [← e₀, List.set_getElem_self])
      exact ih hc (hT.tuple hget hget hc hτ)
  | @cons Tn n τs υs k σ₀ σ₀' hget _ ih =>
      intro hne hτ
      have hc : σ₀ ≠ σ₀' := fun he => hne (by
        subst he
        obtain ⟨hk, e₀⟩ := List.getElem?_eq_some_iff.mp hget
        rw [← e₀, List.set_getElem_self])
      exact ih hc (hT.cons hget hget hc hτ)
  | @mutLoan β σ₀ σ₀' _ ih =>
      intro hne hτ
      have hc : σ₀ ≠ σ₀' := fun he => hne (by rw [he])
      exact ih hc (hT.mutLoan hc hτ)
  | @shrLoan β σ₀ σ₀' _ _ ih =>
      intro hne hτ
      have hc : σ₀ ≠ σ₀' := fun he => hne (by rw [he])
      exact ih hc (hT.shrLoan hc hτ)
  | @resLoan α β τ_p σ₀ σ₀' τ_f _ _ _ ih =>
      intro hne hτ
      have hc : σ₀ ≠ σ₀' := fun he => hne (by rw [he])
      exact ih hc (hT.resLoan hc hτ)
  | @iteLeft s σ₀ σ₀' τ₁ _ ih =>
      intro hne hτ
      have hc : σ₀ ≠ σ₀' := fun he => hne (by rw [he])
      exact ih hc (hT.iteLeft hc hτ)
  | @iteRight s τ₀ σ₀ σ₀' _ ih =>
      intro hne hτ
      have hc : σ₀ ≠ σ₀' := fun he => hne (by rw [he])
      exact ih hc (hT.iteRight hc hτ)
  | @variants Tn τs W n υs k σ₀ σ₀' hl hget _ ih =>
      intro hne hτ
      have hc : σ₀ ≠ σ₀' := fun he => hne (by
        subst he
        obtain ⟨hk, e₀⟩ := List.getElem?_eq_some_iff.mp hget
        rw [← e₀, List.set_getElem_self, Variants.set_lookup_self_m639 hl])
      exact ih hc (hT.variants hl hget hc hτ (.inl ⟨_, _, _, rfl, hl, hget⟩))

/-- **The `Refl` case**, for a target condition. -/
theorem Ty.SpinePath.refl_caseT (hT : SpineTgt D Bad T) {Θ : LftCtx}
    (hrefl : ∀ Θ, CtxBelow Θ₀ Θ → T u u' u → ∀ Α, SubtypeTF D Δ Θ Α u' u)
    {σ σ' : Ty} (h : Ty.SpinePath (fun σ σ' p => T σ σ' p) R E u u' σ σ')
    (hwf : σ.WellFormed D Δ) (hΘ : CtxBelow Θ₀ Θ) (hne : σ ≠ σ') (hok : T σ σ' σ) {Α : LftSet} :
    SubtypeTF D Δ Θ Α σ' σ :=
  SubtypeTF.replaceIn_le h.replaceIn hwf (hrefl Θ hΘ (h.tgt_refl hT hne hok))

end Path

/-- **The crossing at a reserved loan with a current** (node lemma). -/
theorem SubtypeTF.spineT_resLoanNode (hD : D.WellFormed) (hBad : BadUp Θ₀ Bad) (hT : SpineTgt D Bad T)
    {α β : Option Lifetime} {τ_p τ_f σ₀ σ₀' : Ty}
    (hwf : (Ty.resLoan α τ_p σ₀ β τ_f).WellFormed D Δ)
    (ihA : ∀ m, SpineRecAT D Δ Θ₀ Bad T σ₀ σ₀' m) (ihB : SpineRecB D Δ Θ₀ Bad σ₀ σ₀')
    (hcomp₀ : Compat D σ₀ σ₀')
    (hcomp : Compat D (.resLoan α τ_p σ₀ β τ_f) (.resLoan α τ_p σ₀' β τ_f))
    (hrefl : ∀ Θ Α, CtxBelow Θ₀ Θ →
      Ty.resLoan α τ_p σ₀ β τ_f ≠ Ty.resLoan α τ_p σ₀' β τ_f →
      T (.resLoan α τ_p σ₀ β τ_f) (.resLoan α τ_p σ₀' β τ_f) (.resLoan α τ_p σ₀ β τ_f) →
      SubtypeTF D Δ Θ Α (.resLoan α τ_p σ₀' β τ_f) (.resLoan α τ_p σ₀ β τ_f))
    (hτp : T σ₀ σ₀' τ_p) (hE : SpineResRechoiceT D Δ Θ₀ T τ_p σ₀ σ₀') :
    (∀ m, SpineRecAT D Δ Θ₀ Bad T (.resLoan α τ_p σ₀ β τ_f) (.resLoan α τ_p σ₀' β τ_f) m) ∧
      SpineRecB D Δ Θ₀ Bad (.resLoan α τ_p σ₀ β τ_f) (.resLoan α τ_p σ₀' β τ_f) := by
  obtain ⟨-, -, -, hw₀, -⟩ := Ty.WellFormed.resLoan_iff.mp hwf
  have hB : SpineRecB D Δ Θ₀ Bad (.resLoan α τ_p σ₀ β τ_f) (.resLoan α τ_p σ₀' β τ_f) := by
    intro Θ Α inside hΘ hΑ hf
    have hh := hf.forgetHead hD hwf
    simp only [ForgetHead, LftVar.toFree?_bind_free] at hh
    obtain ⟨⟨hsub, hfc⟩, hcond, hff, -⟩ := hh
    exact .resLoan rfl
      (.mutBorrow rfl
        (SpineRecAT.app ihA (hΘ.kill α) .empty (fun _ => hτp)
          (hsub.toTransFree hD hw₀)).toSubtype
        (ihB _ _ true hΘ (SpineIdxOK.filterLe hBad hΘ hΑ α) hfc))
      (.mutLoan rfl hff hcond)
  refine ⟨fun m => ?_, hB⟩
  induction m with
  | zero => intro _ _ _ hlt; omega
  | succ m ihm =>
    intro Θ Α τ hlt hΘ hΑ hne hτ h
    have hrec : SpineRecAT D Δ Θ₀ Bad T (.resLoan α τ_p σ₀ β τ_f) (.resLoan α τ_p σ₀' β τ_f)
        (sizeOf τ) :=
      fun Θ' Α' τ' hlt' => ihm Θ' Α' τ' (by omega)
    cases h with
    | refl he =>
        subst he
        exact hrefl Θ Α hΘ hne hτ
    | resLoan h0 h1 hge hle hp hc hf hwp =>
        simp only [Ty.resLoan.injEq] at h0
        obtain ⟨e0, rfl, rfl, e1, rfl⟩ := h0
        have e0' := congrArg LftVar.toFree? e0
        have e1' := congrArg LftVar.toFree? e1
        simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e0' e1'
        subst e0' e1' h1
        exact .resLoan rfl rfl hge hle hp
          (SpineRecAT.app ihA hΘ (SpineIdxOK.filterLe hBad hΘ hΑ _)
            (fun hc' => hT.resLoan hc' hτ) hc) hf hwp
    | resLoanLeft h0 hc₁ hc₂ hsub hce hforg hml hwp =>
        simp only [Ty.resLoan.injEq] at h0
        obtain ⟨e0, rfl, rfl, e1, rfl⟩ := h0
        have e0' := congrArg LftVar.toFree? e0
        have e1' := congrArg LftVar.toFree? e1
        simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e0' e1'
        subst e0' e1'
        rename_i e
        obtain ⟨e', he', hsub', hce', hforg'⟩ := hE Θ _ e hΘ hsub hce hforg
        exact .resLoanLeft rfl (.trans hc₁ hcomp₀) (.trans (.symm hcomp₀) hc₂)
          (SpineRecAT.app ihA hΘ (SpineIdxOK.filterLe hBad hΘ hΑ _)
            (fun _ => he') (hsub'.toTransFree hD hw₀)).toSubtype
          (.trans (.symm hcomp₀) hce') hforg' hml hwp
    | mutLoanRight h0 h1 hsub =>
        subst h0 h1
        exact SubtypeTF.spineT_mutLoanRight hT hrec hΘ hΑ hne hτ hsub
    | mutLoanRightForget h0 h1 hsub hf =>
        subst h0 h1
        exact SubtypeTF.spineT_mutLoanRightForget hT hrec hB hΘ hΑ hne hτ hsub hf
    | shrLoanRight h0 h1 hsub =>
        subst h0 h1
        exact SubtypeTF.spineT_shrLoanRight hT hrec hΘ hΑ hne hτ hsub
    | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
        subst h1
        exact SubtypeTF.spineT_resLoanRight hT hrec hΘ hΑ hne hτ hd hc₁ hc₂ hsub hw₁ hw₂
    | resBorrowRight h1 hsub hw =>
        subst h1
        exact SubtypeTF.spineT_resBorrowRight hT hrec hΘ hΑ hne hτ hsub hw
    | bot h0 h1 hf hc hw =>
        subst h0 h1
        exact SubtypeTF.spine_bot hB hcomp hΘ hΑ hf hc hw
    | mutBorrowDeadRight h1 hd hf hpc hc =>
        exact SubtypeTF.spine_mutBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hpc hc
    | shrBorrowDeadRight h1 hd hf hc =>
        exact SubtypeTF.spine_shrBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hc
    | _ => simp only [reduceCtorEq] at *

/-- **The crossing, both halves, by induction on the path**, for a generic leaf. -/
theorem Ty.SpinePath.crossingT (hD : D.WellFormed) (hBad : BadUp Θ₀ Bad)
    (hT : SpineTgt D Bad T) {u u' : Ty} (hcu : Compat D u u')
    (hrefl : ∀ Θ, CtxBelow Θ₀ Θ → T u u' u → ∀ Α, SubtypeTF D Δ Θ Α u' u)
    (hleafB : SpineRecB D Δ Θ₀ Bad u u')
    (hleafA : ∀ (Θ : LftCtx) (Α : LftSet) (τ : Ty), SpineRecAT D Δ Θ₀ Bad T u u' (sizeOf τ) →
      CtxBelow Θ₀ Θ → SpineIdxOK Bad Α → u ≠ u' → T u u' τ → SubtypeTF D Δ Θ Α u τ →
      SubtypeTF D Δ Θ Α u' τ)
    (hE : ∀ τ_p σ₀ σ₀', E τ_p σ₀ σ₀' → SpineResRechoiceT D Δ Θ₀ T τ_p σ₀ σ₀')
    {σ σ' : Ty} (hp : SpineTgtPath Bad T E u u' σ σ') :
    σ.WellFormed D Δ → (∀ m, SpineRecAT D Δ Θ₀ Bad T σ σ' m) ∧ SpineRecB D Δ Θ₀ Bad σ σ' := by
  induction hp with
  | keep => exact fun _ => ⟨fun _ _ _ _ _ _ _ hne => (hne rfl).elim, fun _ _ _ _ _ h => h⟩
  | here =>
      intro _
      refine ⟨fun m => ?_, hleafB⟩
      induction m with
      | zero => intro _ _ _ hlt; omega
      | succ m ihm =>
        intro Θ Α τ hlt hΘ hΑ hne hτ h
        exact hleafA Θ Α τ (fun Θ' Α' τ' hlt' => ihm Θ' Α' τ' (by omega)) hΘ hΑ hne hτ h
  | @box σ₀ σ₀' hp₀ ih =>
      intro hwf
      have hw₀ := Ty.WellFormed.box_iff.mp hwf
      obtain ⟨ihA, ihB⟩ := ih hw₀
      have hcomp := (Ty.SpinePath.box hp₀).compat hcu hwf
      have hB : SpineRecB D Δ Θ₀ Bad (.box σ₀) (.box σ₀') := by
        intro Θ Α inside hΘ hΑ hf
        have hh := hf.forgetHead hD hwf
        simp only [ForgetHead] at hh
        exact .box rfl (ihB Θ Α true hΘ hΑ hh)
      refine ⟨fun m => ?_, hB⟩
      induction m with
      | zero => intro _ _ _ hlt; omega
      | succ m ihm =>
        intro Θ Α τ hlt hΘ hΑ hne hτ h
        have hrec : SpineRecAT D Δ Θ₀ Bad T (.box σ₀) (.box σ₀') (sizeOf τ) :=
          fun Θ' Α' τ' hlt' => ihm Θ' Α' τ' (by omega)
        cases h with
        | refl he =>
            subst he
            exact Ty.SpinePath.refl_caseT hT hrefl (.box hp₀) hwf hΘ hne hτ
        | box h0 h1 hsub =>
            cases h0
            subst h1
            exact .box rfl rfl (SpineRecAT.app ihA hΘ hΑ (fun hc => hT.box hc hτ) hsub)
        | mutLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.spineT_mutLoanRight hT hrec hΘ hΑ hne hτ hsub
        | mutLoanRightForget h0 h1 hsub hf =>
            subst h0 h1
            exact SubtypeTF.spineT_mutLoanRightForget hT hrec hB hΘ hΑ hne hτ hsub hf
        | shrLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.spineT_shrLoanRight hT hrec hΘ hΑ hne hτ hsub
        | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
            subst h1
            exact SubtypeTF.spineT_resLoanRight hT hrec hΘ hΑ hne hτ hd hc₁ hc₂ hsub hw₁ hw₂
        | resBorrowRight h1 hsub hw =>
            subst h1
            exact SubtypeTF.spineT_resBorrowRight hT hrec hΘ hΑ hne hτ hsub hw
        | bot h0 h1 hf hc hw =>
            subst h0 h1
            exact SubtypeTF.spine_bot hB hcomp hΘ hΑ hf hc hw
        | mutBorrowDeadRight h1 hd hf hpc hc =>
            exact SubtypeTF.spine_mutBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hpc hc
        | shrBorrowDeadRight h1 hd hf hc =>
            exact SubtypeTF.spine_shrBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hc
        | _ => simp only [reduceCtorEq] at *
  | @mutBorrow β p σ₀ σ₀' hS hp₀ ih =>
      intro hwf
      obtain ⟨-, -, hw₀, -⟩ := Ty.WellFormed.mutBorrow_iff.mp hwf
      obtain ⟨ihA, ihB⟩ := ih hw₀
      have hcomp := (Ty.SpinePath.mutBorrow hS hp₀).compat hcu hwf
      have hB : SpineRecB D Δ Θ₀ Bad (.mutBorrow β p σ₀) (.mutBorrow β p σ₀') := by
        intro Θ Α inside hΘ hΑ hf
        obtain ⟨hsub, hfc⟩ := hf.mutBorrow_inv hD hwf
        exact .mutBorrow rfl
          (SpineRecAT.app ihA (hΘ.kill β) .empty (fun _ => hS)
            (hsub.toTransFree hD hw₀)).toSubtype
          (ihB _ _ true hΘ (SpineIdxOK.filterLe hBad hΘ hΑ β) hfc)
      refine ⟨fun m => ?_, hB⟩
      induction m with
      | zero => intro _ _ _ hlt; omega
      | succ m ihm =>
        intro Θ Α τ hlt hΘ hΑ hne hτ h
        have hrec : SpineRecAT D Δ Θ₀ Bad T (.mutBorrow β p σ₀) (.mutBorrow β p σ₀') (sizeOf τ) :=
          fun Θ' Α' τ' hlt' => ihm Θ' Α' τ' (by omega)
        cases h with
        | refl he =>
            subst he
            exact Ty.SpinePath.refl_caseT hT hrefl (.mutBorrow hS hp₀) hwf hΘ hne hτ
        | mutBorrow h0 h1 hge hp' hc hwfp =>
            simp only [Ty.mutBorrow.injEq] at h0
            obtain ⟨e0, rfl, rfl⟩ := h0
            have e0' := congrArg LftVar.toFree? e0
            simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e0'
            subst e0' h1
            exact .mutBorrow rfl rfl hge hp'
              (SpineRecAT.app ihA hΘ (SpineIdxOK.filterLe hBad hΘ hΑ _)
                (fun hc' => hT.mutBorrow hc' hτ) hc) hwfp
        | mutLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.spineT_mutLoanRight hT hrec hΘ hΑ hne hτ hsub
        | mutLoanRightForget h0 h1 hsub hf =>
            subst h0 h1
            exact SubtypeTF.spineT_mutLoanRightForget hT hrec hB hΘ hΑ hne hτ hsub hf
        | shrLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.spineT_shrLoanRight hT hrec hΘ hΑ hne hτ hsub
        | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
            subst h1
            exact SubtypeTF.spineT_resLoanRight hT hrec hΘ hΑ hne hτ hd hc₁ hc₂ hsub hw₁ hw₂
        | resBorrowRight h1 hsub hw =>
            subst h1
            exact SubtypeTF.spineT_resBorrowRight hT hrec hΘ hΑ hne hτ hsub hw
        | bot h0 h1 hf hc hw =>
            subst h0 h1
            exact SubtypeTF.spine_bot hB hcomp hΘ hΑ hf hc hw
        | mutBorrowDeadRight h1 hd hf hpc hc =>
            exact SubtypeTF.spine_mutBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hpc hc
        | shrBorrowDeadRight h1 hd hf hc =>
            exact SubtypeTF.spine_shrBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hc
        | _ => simp only [reduceCtorEq] at *
  | @tuple τs i σ₀ σ₀' hget hp₀ ih =>
      intro hwf
      have hw₀ := Ty.WellFormed.tuple_iff.mp hwf σ₀ (List.mem_of_getElem? hget)
      obtain ⟨ihA, ihB⟩ := ih hw₀
      have hcomp := (Ty.SpinePath.tuple hget hp₀).compat hcu hwf
      have hi : i < τs.length := (List.getElem?_eq_some_iff.mp hget).1
      have e₀ : τs[i] = σ₀ := (List.getElem?_eq_some_iff.mp hget).2
      have hB : SpineRecB D Δ Θ₀ Bad (.tuple τs) (.tuple (τs.set i σ₀')) := by
        intro Θ Α inside hΘ hΑ hf
        have hh := hf.forgetHead hD hwf
        simp only [ForgetHead] at hh
        refine .tuple rfl fun j hj => ?_
        have hj' : j < τs.length := by simpa using hj
        by_cases hji : j = i
        · subst hji
          simp only [List.getElem_set_self]
          exact ihB Θ Α inside hΘ hΑ (hh σ₀ (List.mem_of_getElem? hget))
        · simp only [List.getElem_set_ne (Ne.symm hji)]
          exact hh _ (List.getElem_mem hj')
      refine ⟨fun m => ?_, hB⟩
      induction m with
      | zero => intro _ _ _ hlt; omega
      | succ m ihm =>
        intro Θ Α τ hlt hΘ hΑ hne hτ h
        have hrec : SpineRecAT D Δ Θ₀ Bad T (.tuple τs) (.tuple (τs.set i σ₀')) (sizeOf τ) :=
          fun Θ' Α' τ' hlt' => ihm Θ' Α' τ' (by omega)
        cases h with
        | refl he =>
            subst he
            exact Ty.SpinePath.refl_caseT hT hrefl (.tuple hget hp₀) hwf hΘ hne hτ
        | @tuple _ _ _ _ _ τs' h0 h1 hlen hall =>
            cases h0
            subst h1
            refine .tuple rfl rfl (by simpa using hlen) fun j hj => ?_
            have hj' : j < τs.length := by simpa using hj
            by_cases hji : j = i
            · subst hji
              simp only [List.getElem_set_self]
              have h₁ := hall j hj'
              rw [e₀] at h₁
              exact SpineRecAT.app ihA hΘ hΑ
                (fun hc => hT.tuple hget (List.getElem?_eq_getElem _) hc hτ) h₁
            · simp only [List.getElem_set_ne (Ne.symm hji)]
              exact hall j hj'
        | mutLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.spineT_mutLoanRight hT hrec hΘ hΑ hne hτ hsub
        | mutLoanRightForget h0 h1 hsub hf =>
            subst h0 h1
            exact SubtypeTF.spineT_mutLoanRightForget hT hrec hB hΘ hΑ hne hτ hsub hf
        | shrLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.spineT_shrLoanRight hT hrec hΘ hΑ hne hτ hsub
        | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
            subst h1
            exact SubtypeTF.spineT_resLoanRight hT hrec hΘ hΑ hne hτ hd hc₁ hc₂ hsub hw₁ hw₂
        | resBorrowRight h1 hsub hw =>
            subst h1
            exact SubtypeTF.spineT_resBorrowRight hT hrec hΘ hΑ hne hτ hsub hw
        | bot h0 h1 hf hc hw =>
            subst h0 h1
            exact SubtypeTF.spine_bot hB hcomp hΘ hΑ hf hc hw
        | mutBorrowDeadRight h1 hd hf hpc hc =>
            exact SubtypeTF.spine_mutBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hpc hc
        | shrBorrowDeadRight h1 hd hf hc =>
            exact SubtypeTF.spine_shrBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hc
        | _ => simp only [reduceCtorEq] at *
  | @cons Tn n τs υs k σ₀ σ₀' hget hp₀ ih =>
      intro hwf
      obtain ⟨-, ⟨T_d, hTd, hτd, hn, hlenυd, -⟩, hwfυs⟩ := Ty.WellFormed.cons_iff.mp hwf
      have hw₀ := hwfυs σ₀ (List.mem_of_getElem? hget)
      obtain ⟨ihA, ihB⟩ := ih hw₀
      have hcomp := (Ty.SpinePath.cons hget hp₀).compat hcu hwf
      have hk : k < υs.length := (List.getElem?_eq_some_iff.mp hget).1
      have e₀ : υs[k] = σ₀ := (List.getElem?_eq_some_iff.mp hget).2
      have hB : SpineRecB D Δ Θ₀ Bad (.cons Tn n τs υs) (.cons Tn n τs (υs.set k σ₀')) := by
        intro Θ Α inside hΘ hΑ hf
        have hh := hf.forgetHead hD hwf
        simp only [ForgetHead] at hh
        have hlenυ' : υs.length = (T_d.ctor n).fields.length := by
          simpa [TypeDecl.fieldTypes_eq_substDecl, TypeDecl.fieldTypesExists_eq_substDecl, Constructor.types] using hlenυd.symm
        refine .cons rfl hTd hτd hn (by simpa using hlenυ') fun j hj => ?_
        have hj' : j < υs.length := by simpa using hj
        by_cases hjk : j = k
        · subst hjk
          simp only [List.getElem_set_self]
          exact ihB Θ Α inside hΘ hΑ (hh σ₀ (List.mem_of_getElem? hget))
        · simp only [List.getElem_set_ne (Ne.symm hjk)]
          exact hh _ (List.getElem_mem hj')
      refine ⟨fun m => ?_, hB⟩
      induction m with
      | zero => intro _ _ _ hlt; omega
      | succ m ihm =>
        intro Θ Α τ hlt hΘ hΑ hne hτ h
        have hrec : SpineRecAT D Δ Θ₀ Bad T (.cons Tn n τs υs) (.cons Tn n τs (υs.set k σ₀')) (sizeOf τ) :=
          fun Θ' Α' τ' hlt' => ihm Θ' Α' τ' (by omega)
        cases h with
        | refl he =>
            subst he
            exact Ty.SpinePath.refl_caseT hT hrefl (.cons hget hp₀) hwf hΘ hne hτ
        | cons h0 h1 hlenτ hc' hlenυ hall hw =>
            simp only [Ty.cons.injEq] at h0
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
            subst h1
            rename_i τs' υs'
            refine .cons rfl rfl hlenτ hc' (by simpa using hlenυ) (fun j hj => ?_) hw
            have hj' : j < υs.length := by simpa using hj
            by_cases hjk : j = k
            · subst hjk
              simp only [List.getElem_set_self]
              have h₁ := hall j hj'
              rw [e₀] at h₁
              exact SpineRecAT.app ihA hΘ hΑ
                (fun hc => hT.cons hget (List.getElem?_eq_getElem _) hc hτ) h₁
            · simp only [List.getElem_set_ne (Ne.symm hjk)]
              exact hall j hj'
        | consAdt hlτ h0 h1 hT' hlα hlenτ hcomp' hwτ hn' hex hτf hlenυ hall =>
            simp only [Ty.cons.injEq] at h0
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
            subst h1
            refine .consAdt hlτ rfl rfl hT' hlα hlenτ hcomp' hwτ hn' hex hτf (by simpa using hlenυ)
              fun j hj => ?_
            have hj' : j < υs.length := by simpa using hj
            by_cases hjk : j = k
            · subst hjk
              simp only [List.getElem_set_self]
              have h₁ := hall j hj'
              rw [e₀] at h₁
              exact SpineRecAT.app ihA hΘ hΑ
                (fun hc => hT.consAdt hget hc hT' hτ hτf (List.getElem?_eq_getElem _)) h₁
            · simp only [List.getElem_set_ne (Ne.symm hjk)]
              exact hall j hj'
        | @consVariants _ _ _ _ _ _ _ τs' _ υs' V' h0 h1 hcore hlk hlenυ hall =>
            /- round m639A: Subtype-Cons-Variants (as Subtype-Cons) -/
            simp only [Ty.cons.injEq] at h0
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
            subst h1
            have hfld : ∀ j (hj : j < (υs.set k σ₀').length) (hj' : j < υs'.length),
                SubtypeTF D Δ Θ Α (υs.set k σ₀')[j] υs'[j] := by
              intro j hj hj'
              have hj₀ : j < υs.length := by simpa using hj
              by_cases hjk : j = k
              · subst hjk
                simp only [List.getElem_set_self]
                have h₁ := hall j hj₀
                rw [e₀] at h₁
                exact SpineRecAT.app ihA hΘ hΑ
                  (fun hc => hT.consVariants hget hlk (List.getElem?_eq_getElem hj') hc hτ) h₁
              · simp only [List.getElem_set_ne (Ne.symm hjk)]
                exact hall j hj₀
            have hlen' : (υs.set k σ₀').length = υs'.length := by simpa using hlenυ
            exact .consVariants rfl rfl
              (Subtype.cons_variants_fields hD hcore hwf hlk hlen'
                fun j hj hj' => (hfld j hj hj').toSubtype)
              hlk hlen' fun j hj => hfld j hj (hlen' ▸ hj)
        | mutLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.spineT_mutLoanRight hT hrec hΘ hΑ hne hτ hsub
        | mutLoanRightForget h0 h1 hsub hf =>
            subst h0 h1
            exact SubtypeTF.spineT_mutLoanRightForget hT hrec hB hΘ hΑ hne hτ hsub hf
        | shrLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.spineT_shrLoanRight hT hrec hΘ hΑ hne hτ hsub
        | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
            subst h1
            exact SubtypeTF.spineT_resLoanRight hT hrec hΘ hΑ hne hτ hd hc₁ hc₂ hsub hw₁ hw₂
        | resBorrowRight h1 hsub hw =>
            subst h1
            exact SubtypeTF.spineT_resBorrowRight hT hrec hΘ hΑ hne hτ hsub hw
        | bot h0 h1 hf hc hw =>
            subst h0 h1
            exact SubtypeTF.spine_bot hB hcomp hΘ hΑ hf hc hw
        | mutBorrowDeadRight h1 hd hf hpc hc =>
            exact SubtypeTF.spine_mutBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hpc hc
        | shrBorrowDeadRight h1 hd hf hc =>
            exact SubtypeTF.spine_shrBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hc
        | _ => simp only [reduceCtorEq] at *
  | @mutLoan β σ₀ σ₀' hp₀ ih =>
      intro hwf
      have hw₀ := (Ty.WellFormed.mutLoan_iff.mp hwf).1
      obtain ⟨ihA, ihB⟩ := ih hw₀
      have hcomp := (Ty.SpinePath.mutLoan (β := β) hp₀).compat hcu hwf
      have hB : SpineRecB D Δ Θ₀ Bad (.mutLoan β σ₀) (.mutLoan β σ₀') := by
        intro Θ Α inside hΘ hΑ hf
        have hh := hf.forgetHead hD hwf
        simp only [ForgetHead, LftVar.toFree?_bind_free] at hh
        obtain ⟨hcond, hfc, -⟩ := hh
        exact .mutLoan rfl (ihB Θ Α inside hΘ hΑ hfc) hcond
      refine ⟨fun m => ?_, hB⟩
      induction m with
      | zero => intro _ _ _ hlt; omega
      | succ m ihm =>
        intro Θ Α τ hlt hΘ hΑ hne hτ h
        have hrec : SpineRecAT D Δ Θ₀ Bad T (.mutLoan β σ₀) (.mutLoan β σ₀') (sizeOf τ) :=
          fun Θ' Α' τ' hlt' => ihm Θ' Α' τ' (by omega)
        cases h with
        | refl he =>
            subst he
            exact Ty.SpinePath.refl_caseT hT hrefl (.mutLoan hp₀) hwf hΘ hne hτ
        | mutLoan h0 h1 hle hsub =>
            simp only [Ty.mutLoan.injEq] at h0
            obtain ⟨e0, rfl⟩ := h0
            have e0' := congrArg LftVar.toFree? e0
            simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e0'
            subst e0' h1
            exact .mutLoan rfl rfl hle (SpineRecAT.app ihA hΘ hΑ (fun hc => hT.mutLoan hc hτ) hsub)
        | mutLoanDeadLeft h0 h1 hd hsub =>
            simp only [Ty.mutLoan.injEq] at h0
            obtain ⟨e0, rfl⟩ := h0
            have e0' := congrArg LftVar.toFree? e0
            simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e0'
            subst e0' h1
            exact .mutLoanDeadLeft rfl rfl hd
              (SpineRecAT.app ihA hΘ hΑ (fun hc => hT.mutStrip hc hτ) hsub)
        | mutLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.spineT_mutLoanRight hT hrec hΘ hΑ hne hτ hsub
        | mutLoanRightForget h0 h1 hsub hf =>
            subst h0 h1
            exact SubtypeTF.spineT_mutLoanRightForget hT hrec hB hΘ hΑ hne hτ hsub hf
        | shrLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.spineT_shrLoanRight hT hrec hΘ hΑ hne hτ hsub
        | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
            subst h1
            exact SubtypeTF.spineT_resLoanRight hT hrec hΘ hΑ hne hτ hd hc₁ hc₂ hsub hw₁ hw₂
        | resBorrowRight h1 hsub hw =>
            subst h1
            exact SubtypeTF.spineT_resBorrowRight hT hrec hΘ hΑ hne hτ hsub hw
        | bot h0 h1 hf hc hw =>
            subst h0 h1
            exact SubtypeTF.spine_bot hB hcomp hΘ hΑ hf hc hw
        | mutBorrowDeadRight h1 hd hf hpc hc =>
            exact SubtypeTF.spine_mutBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hpc hc
        | shrBorrowDeadRight h1 hd hf hc =>
            exact SubtypeTF.spine_shrBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hc
        | _ => simp only [reduceCtorEq] at *
  | @shrLoan β σ₀ σ₀' hR hp₀ ih =>
      intro hwf
      have hw₀ := (Ty.WellFormed.shrLoan_iff.mp hwf).1
      obtain ⟨ihA, ihB⟩ := ih hw₀
      have hcomp := (Ty.SpinePath.shrLoan hR hp₀).compat hcu hwf
      have hB : SpineRecB D Δ Θ₀ Bad (.shrLoan β σ₀) (.shrLoan β σ₀') := by
        intro Θ Α inside hΘ hΑ hf
        have hh := hf.forgetHead hD hwf
        simp only [ForgetHead, LftVar.toFree?_bind_free] at hh
        obtain ⟨hcond, hfc, -⟩ := hh
        exact .shrLoan rfl (by
          have h := ihB Θ _ inside hΘ (hΑ.insert hR) hfc
          rwa [Finset.insert_eq, Finset.union_comm] at h) hcond
      refine ⟨fun m => ?_, hB⟩
      induction m with
      | zero => intro _ _ _ hlt; omega
      | succ m ihm =>
        intro Θ Α τ hlt hΘ hΑ hne hτ h
        have hrec : SpineRecAT D Δ Θ₀ Bad T (.shrLoan β σ₀) (.shrLoan β σ₀') (sizeOf τ) :=
          fun Θ' Α' τ' hlt' => ihm Θ' Α' τ' (by omega)
        cases h with
        | refl he =>
            subst he
            exact Ty.SpinePath.refl_caseT hT hrefl (.shrLoan hR hp₀) hwf hΘ hne hτ
        | shrLoan h0 h1 hle hsub =>
            simp only [Ty.shrLoan.injEq] at h0
            obtain ⟨e0, rfl⟩ := h0
            have e0' := congrArg LftVar.toFree? e0
            simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e0'
            subst e0' h1
            exact .shrLoan rfl rfl hle (SpineRecAT.app ihA hΘ
              (hΑ.insert (hT.shrRegion hne hτ)) (fun hc => hT.shrLoan hc hτ) hsub)
        | shrLoanSubsumed h0 h1 hmem hle hsub =>
            simp only [Ty.shrLoan.injEq] at h0
            obtain ⟨e0, rfl⟩ := h0
            have e0' := congrArg LftVar.toFree? e0
            simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e0'
            subst e0' h1
            exact .shrLoanSubsumed rfl rfl hmem hle
              (SpineRecAT.app ihA hΘ hΑ (fun hc => hT.shrStrip hc hτ) hsub)
        | shrLoanDeadLeft h0 h1 hd hsub =>
            simp only [Ty.shrLoan.injEq] at h0
            obtain ⟨e0, rfl⟩ := h0
            have e0' := congrArg LftVar.toFree? e0
            simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e0'
            subst e0' h1
            exact .shrLoanDeadLeft rfl rfl hd
              (SpineRecAT.app ihA hΘ hΑ (fun hc => hT.shrStrip hc hτ) hsub)
        | mutLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.spineT_mutLoanRight hT hrec hΘ hΑ hne hτ hsub
        | mutLoanRightForget h0 h1 hsub hf =>
            subst h0 h1
            exact SubtypeTF.spineT_mutLoanRightForget hT hrec hB hΘ hΑ hne hτ hsub hf
        | shrLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.spineT_shrLoanRight hT hrec hΘ hΑ hne hτ hsub
        | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
            subst h1
            exact SubtypeTF.spineT_resLoanRight hT hrec hΘ hΑ hne hτ hd hc₁ hc₂ hsub hw₁ hw₂
        | resBorrowRight h1 hsub hw =>
            subst h1
            exact SubtypeTF.spineT_resBorrowRight hT hrec hΘ hΑ hne hτ hsub hw
        | bot h0 h1 hf hc hw =>
            subst h0 h1
            exact SubtypeTF.spine_bot hB hcomp hΘ hΑ hf hc hw
        | mutBorrowDeadRight h1 hd hf hpc hc =>
            exact SubtypeTF.spine_mutBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hpc hc
        | shrBorrowDeadRight h1 hd hf hc =>
            exact SubtypeTF.spine_shrBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hc
        | _ => simp only [reduceCtorEq] at *
  | @resLoan α β τ_p σ₀ σ₀' τ_f hS hE₀ hp₀ ih =>
      intro hwf
      have hw₀ := (Ty.WellFormed.resLoan_iff.mp hwf).2.2.2.1
      obtain ⟨ihA, ihB⟩ := ih hw₀
      exact SubtypeTF.spineT_resLoanNode hD hBad hT hwf ihA ihB (hp₀.compat hcu hw₀)
        ((Ty.SpinePath.resLoan hS hE₀ hp₀).compat hcu hwf)
        (fun Θ _ hΘ hne hτ =>
          Ty.SpinePath.refl_caseT hT hrefl (.resLoan hS hE₀ hp₀) hwf hΘ hne hτ)
        hS (hE τ_p σ₀ σ₀' hE₀)
  | @iteLeft s σ₀ σ₀' τ₁ hp₀ ih =>
      intro hwf
      obtain ⟨-, hw₀, -⟩ := Ty.WellFormed.ifThenElse_iff.mp hwf
      obtain ⟨ihA, ihB⟩ := ih hw₀
      have hcomp := (Ty.SpinePath.iteLeft (s := s) (τ₁ := τ₁) hp₀).compat hcu hwf
      have hB : SpineRecB D Δ Θ₀ Bad (.ifThenElse s σ₀ τ₁) (.ifThenElse s σ₀' τ₁) := by
        intro Θ Α inside hΘ hΑ hf
        have hh := hf.forgetHead hD hwf
        simp only [ForgetHead] at hh
        exact .ifThenElse rfl (ihB Θ Α inside hΘ hΑ hh.1) hh.2
      refine ⟨fun m => ?_, hB⟩
      induction m with
      | zero => intro _ _ _ hlt; omega
      | succ m ihm =>
        intro Θ Α τ hlt hΘ hΑ hne hτ h
        have hrec : SpineRecAT D Δ Θ₀ Bad T (.ifThenElse s σ₀ τ₁) (.ifThenElse s σ₀' τ₁) (sizeOf τ) :=
          fun Θ' Α' τ' hlt' => ihm Θ' Α' τ' (by omega)
        cases h with
        | refl he =>
            subst he
            exact Ty.SpinePath.refl_caseT hT hrefl (.iteLeft hp₀) hwf hΘ hne hτ
        | ifThenElse h0 h1 hs0 hs1 =>
            simp only [Ty.ifThenElse.injEq] at h0
            obtain ⟨rfl, rfl, rfl⟩ := h0
            subst h1
            exact .ifThenElse rfl rfl (SpineRecAT.app ihA hΘ hΑ (fun hc => hT.iteLeft hc hτ) hs0) hs1
        | mutLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.spineT_mutLoanRight hT hrec hΘ hΑ hne hτ hsub
        | mutLoanRightForget h0 h1 hsub hf =>
            subst h0 h1
            exact SubtypeTF.spineT_mutLoanRightForget hT hrec hB hΘ hΑ hne hτ hsub hf
        | shrLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.spineT_shrLoanRight hT hrec hΘ hΑ hne hτ hsub
        | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
            subst h1
            exact SubtypeTF.spineT_resLoanRight hT hrec hΘ hΑ hne hτ hd hc₁ hc₂ hsub hw₁ hw₂
        | resBorrowRight h1 hsub hw =>
            subst h1
            exact SubtypeTF.spineT_resBorrowRight hT hrec hΘ hΑ hne hτ hsub hw
        | bot h0 h1 hf hc hw =>
            subst h0 h1
            exact SubtypeTF.spine_bot hB hcomp hΘ hΑ hf hc hw
        | mutBorrowDeadRight h1 hd hf hpc hc =>
            exact SubtypeTF.spine_mutBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hpc hc
        | shrBorrowDeadRight h1 hd hf hc =>
            exact SubtypeTF.spine_shrBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hc
        | _ => simp only [reduceCtorEq] at *
  | @iteRight s τ₀ σ₀ σ₀' hp₀ ih =>
      intro hwf
      obtain ⟨-, -, hw₀⟩ := Ty.WellFormed.ifThenElse_iff.mp hwf
      obtain ⟨ihA, ihB⟩ := ih hw₀
      have hcomp := (Ty.SpinePath.iteRight (s := s) (τ₀ := τ₀) hp₀).compat hcu hwf
      have hB : SpineRecB D Δ Θ₀ Bad (.ifThenElse s τ₀ σ₀) (.ifThenElse s τ₀ σ₀') := by
        intro Θ Α inside hΘ hΑ hf
        have hh := hf.forgetHead hD hwf
        simp only [ForgetHead] at hh
        exact .ifThenElse rfl hh.1 (ihB Θ Α inside hΘ hΑ hh.2)
      refine ⟨fun m => ?_, hB⟩
      induction m with
      | zero => intro _ _ _ hlt; omega
      | succ m ihm =>
        intro Θ Α τ hlt hΘ hΑ hne hτ h
        have hrec : SpineRecAT D Δ Θ₀ Bad T (.ifThenElse s τ₀ σ₀) (.ifThenElse s τ₀ σ₀') (sizeOf τ) :=
          fun Θ' Α' τ' hlt' => ihm Θ' Α' τ' (by omega)
        cases h with
        | refl he =>
            subst he
            exact Ty.SpinePath.refl_caseT hT hrefl (.iteRight hp₀) hwf hΘ hne hτ
        | ifThenElse h0 h1 hs0 hs1 =>
            simp only [Ty.ifThenElse.injEq] at h0
            obtain ⟨rfl, rfl, rfl⟩ := h0
            subst h1
            exact .ifThenElse rfl rfl hs0 (SpineRecAT.app ihA hΘ hΑ (fun hc => hT.iteRight hc hτ) hs1)
        | mutLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.spineT_mutLoanRight hT hrec hΘ hΑ hne hτ hsub
        | mutLoanRightForget h0 h1 hsub hf =>
            subst h0 h1
            exact SubtypeTF.spineT_mutLoanRightForget hT hrec hB hΘ hΑ hne hτ hsub hf
        | shrLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.spineT_shrLoanRight hT hrec hΘ hΑ hne hτ hsub
        | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
            subst h1
            exact SubtypeTF.spineT_resLoanRight hT hrec hΘ hΑ hne hτ hd hc₁ hc₂ hsub hw₁ hw₂
        | resBorrowRight h1 hsub hw =>
            subst h1
            exact SubtypeTF.spineT_resBorrowRight hT hrec hΘ hΑ hne hτ hsub hw
        | bot h0 h1 hf hc hw =>
            subst h0 h1
            exact SubtypeTF.spine_bot hB hcomp hΘ hΑ hf hc hw
        | mutBorrowDeadRight h1 hd hf hpc hc =>
            exact SubtypeTF.spine_mutBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hpc hc
        | shrBorrowDeadRight h1 hd hf hc =>
            exact SubtypeTF.spine_shrBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hc
        | _ => simp only [reduceCtorEq] at *
  | @variants Tn τs W n υs k σ₀ σ₀' hl hget hp₀ ih =>
      /- round m639A: a field of a present variant of a set of variants -/
      intro hwf
      obtain ⟨hk, e₀⟩ := List.getElem?_eq_some_iff.mp hget
      have hw₀ : σ₀.WellFormed D Δ := by
        rw [← e₀]
        exact (Ty.WellFormed.variants_inv hwf).2 _ _ hl _ hk
      obtain ⟨ihA, ihB⟩ := ih hw₀
      have hcomp := (Ty.SpinePath.variants (T := Tn) (τs := τs) hl hget hp₀).compat hcu hwf
      have hB : SpineRecB D Δ Θ₀ Bad (.variants Tn τs W)
          (.variants Tn τs (W.set n (some (υs.set k σ₀')))) := by
        intro Θ Α inside hΘ hΑ hf
        have hh := hf.forgetHead hD hwf
        simp only [ForgetHead] at hh
        exact Forgettable.variants_setField_m639 hD hwf hl hf
          (ihB Θ Α inside hΘ hΑ (hh υs (Variants.lookup_mem hl) σ₀ (List.mem_of_getElem? hget)))
      refine ⟨fun m => ?_, hB⟩
      induction m with
      | zero => intro _ _ _ hlt; omega
      | succ m ihm =>
        intro Θ Α τ hlt hΘ hΑ hne hτ h
        have hrec : SpineRecAT D Δ Θ₀ Bad T (.variants Tn τs W)
            (.variants Tn τs (W.set n (some (υs.set k σ₀')))) (sizeOf τ) :=
          fun Θ' Α' τ' hlt' => ihm Θ' Α' τ' (by omega)
        have hstep : ((∃ T' τs' V', τ = .variants T' τs' V') ∨
            (∃ T' αs' τs', τ = .adt T' αs' τs') ∨ ∃ T' n' τs' υs', τ = .cons T' n' τs' υs') →
            SubtypeTF D Δ Θ Α (.variants Tn τs (W.set n (some (υs.set k σ₀')))) τ := by
          intro hstr
          obtain ⟨τ₀, hc, -, hvs, hreb⟩ := SubtypeTF.variants_fieldStep_m638 hD hwf h hstr hl hget
          exact hreb _ (SpineRecAT.app ihA hΘ hΑ (fun hc' => hT.variants hl hget hc' hτ hvs) hc)
        cases h with
        | refl he =>
            subst he
            exact Ty.SpinePath.refl_caseT hT hrefl (.variants hl hget hp₀) hwf hΘ hne hτ
        | variants _ h1 => exact hstep (.inl ⟨_, _, _, h1⟩)
        | variantsAdt _ h1 => exact hstep (.inr (.inl ⟨_, _, _, h1⟩))
        | variantsCons _ h1 => exact hstep (.inr (.inr ⟨_, _, _, _, h1⟩))
        | variantsStruct _ h1 => exact hstep (.inr (.inr ⟨_, _, _, _, h1⟩))
        | mutLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.spineT_mutLoanRight hT hrec hΘ hΑ hne hτ hsub
        | mutLoanRightForget h0 h1 hsub hf =>
            subst h0 h1
            exact SubtypeTF.spineT_mutLoanRightForget hT hrec hB hΘ hΑ hne hτ hsub hf
        | shrLoanRight h0 h1 hsub =>
            subst h0 h1
            exact SubtypeTF.spineT_shrLoanRight hT hrec hΘ hΑ hne hτ hsub
        | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
            subst h1
            exact SubtypeTF.spineT_resLoanRight hT hrec hΘ hΑ hne hτ hd hc₁ hc₂ hsub hw₁ hw₂
        | resBorrowRight h1 hsub hw =>
            subst h1
            exact SubtypeTF.spineT_resBorrowRight hT hrec hΘ hΑ hne hτ hsub hw
        | bot h0 h1 hf hc hw =>
            subst h0 h1
            exact SubtypeTF.spine_bot hB hcomp hΘ hΑ hf hc hw
        | mutBorrowDeadRight h1 hd hf hpc hc =>
            exact SubtypeTF.spine_mutBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hpc hc
        | shrBorrowDeadRight h1 hd hf hc =>
            exact SubtypeTF.spine_shrBorrowDeadRight hB hcomp hΘ hΑ h1 hd hf hc
        | _ => simp only [reduceCtorEq] at *




/-- **The crossing for a target condition (trans-free form).** -/
theorem SubtypeTF.spinePathT (hD : D.WellFormed) (hBad : BadUp Θ₀ Bad) (hT : SpineTgt D Bad T)
    {u u' : Ty} (hcu : Compat D u u')
    (hrefl : ∀ Θ, CtxBelow Θ₀ Θ → T u u' u → ∀ Α, SubtypeTF D Δ Θ Α u' u)
    (hleafB : SpineRecB D Δ Θ₀ Bad u u')
    (hleafA : ∀ (Θ : LftCtx) (Α : LftSet) (τ : Ty), SpineRecAT D Δ Θ₀ Bad T u u' (sizeOf τ) →
      CtxBelow Θ₀ Θ → SpineIdxOK Bad Α → u ≠ u' → T u u' τ → SubtypeTF D Δ Θ Α u τ →
      SubtypeTF D Δ Θ Α u' τ)
    (hE : ∀ τ_p σ₀ σ₀', E τ_p σ₀ σ₀' → SpineResRechoiceT D Δ Θ₀ T τ_p σ₀ σ₀')
    {σ σ' : Ty} (hp : SpineTgtPath Bad T E u u' σ σ') (hwf : σ.WellFormed D Δ)
    {Θ : LftCtx} {Α : LftSet} {τ : Ty} (hΘ : CtxBelow Θ₀ Θ) (hΑ : SpineIdxOK Bad Α)
    (hτ : σ ≠ σ' → T σ σ' τ) (h : SubtypeTF D Δ Θ Α σ τ) : SubtypeTF D Δ Θ Α σ' τ :=
  SpineRecAT.app (hp.crossingT hD hBad hT hcu hrefl hleafB hleafA hE hwf).1 hΘ hΑ hτ h

end Target

end BorrowCheck.BC

end
