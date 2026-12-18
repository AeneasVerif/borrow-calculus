module

public import BorrowCheck.BL.Spec.HerSoundEnd
public import BorrowCheck.BL.Spec.HerInvert

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

/-! End-Lifetimes at the owner's order `LeHf` (`hereditary-order-on-paper.md` §4.4). -/

namespace BorrowCheck.BL.Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC Share
open Worlds (dead)

variable [Adts]

section Meanings
variable (W A : Type) [Worlds W A]

/-- The meaning of `Ty.EndLifetimes` in `LeHf`, both directions. -/
def EndLftSemHf (Γ : LftCtx) (τ τ' : Ty) : Prop :=
  ∀ (ι : Interp A) (w : W), ReadsOn ι.args → CodesOk ι w → Models ι.lft Γ w →
    w ⊩ shareIn ι τ ≤ₕ shareIn ι τ' ∧ w ⊩ shareIn ι τ' ≤ₕ shareIn ι τ

end Meanings

variable {W A : Type} [Worlds W A] {D : DeclCtx}

theorem EndLftSemHf.toSem {Γ : LftCtx} {τ τ' : Ty} (h : EndLftSemHf W A Γ τ τ') : EndLftSem W A Γ τ τ' :=
  fun ι w hr hco hm => ⟨leHf_le (h ι w hr hco hm).1, leHf_le (h ι w hr hco hm).2⟩

theorem leafy_shareR_fn {F : Ty} (hfn : ∃ n C τs τ, F = .fnPtr n C τs τ) {lft : Option Lifetime → A}
    {shp : String → Shape} {ck : String → Ty} {ca : String → List A} {ty : String → Sh A}
    {sym : SymbolicId → Literal.Ty → Literal.Val} : (shareR lft shp ck ca ty sym F).Leafy := by
  obtain ⟨n, C, τs, τ, rfl⟩ := hfn
  exact .inr (.inr ⟨_, _, _, rfl⟩)

section EndLft
variable {ι : Interp A} {w : W}

theorem leHf_ptrI {t : Shape} {τ τ' : Ty} (h : w ⊩ shareIn ι τ ≤ₕ shareIn ι τ') :
    w ⊩ .ptr t (shareIn ι τ) ≤ₕ .ptr t (shareIn ι τ') := leHf_ptr h (.inl (pinOf_shareIn _ _))

theorem leHf_ptrL {t : Shape} {π π' : Access A BCLeaf Shape} {a b : A} {σ σ' : Sh A}
    (h : w ⊩ .life π a σ ≤ₕ .life π' b σ') : w ⊩ .ptr t (.life π a σ) ≤ₕ .ptr t (.life π' b σ') :=
  leHf_ptr h (.inl rfl)

theorem endLftHf_lit {Γ : LftCtx} {l : Literal.Ty} : EndLftSemHf W A Γ (.lit l) (.lit l) :=
  fun _ _ _ _ _ => ⟨leHf_refl _ _, leHf_refl _ _⟩

theorem endLftHf_var {Γ : LftCtx} {a : String} : EndLftSemHf W A Γ (.var a) (.var a) :=
  fun _ _ _ _ _ => ⟨leHf_refl _ _, leHf_refl _ _⟩

theorem endLftHf_box {Γ : LftCtx} {τ τ' : Ty} (ih : EndLftSemHf W A Γ τ τ') :
    EndLftSemHf W A Γ (.box τ) (.box τ') := by
  intro ι w hr hco hm
  have s := ih.toSem.shape_eq hm
  have ih := ih ι w hr hco hm
  simp only [shareIn_box, shapeOf_eq s]
  exact ⟨leHf_ptrI ih.1, leHf_ptrI ih.2⟩

theorem endLftHf_mutBorrowDead {Γ : LftCtx} {α : Option Lifetime} {τ_p τ_c τ'_p τ'_c : Ty} (hd : LftDead Γ α)
    (ihp : EndLftSemHf W A Γ τ_p τ'_p) (ihc : EndLftSemHf W A Γ τ_c τ'_c) :
    EndLftSemHf W A Γ (.mutBorrow α τ_p τ_c) (.mutBorrow none τ'_p τ'_c) := by
  intro ι w hr hco hm
  have hn : ∀ v, w ≤ v → dead v (ι.lft none) := fun v hv => Worlds.dead_mono hv (hm.dead (.emptyDead rfl))
  have ha : ∀ v, w ≤ v → dead v (ι.lft α) := fun v hv => Worlds.dead_mono hv (hm.dead hd)
  have sp := ihp.toSem.shape_eq hm; have sc := ihc.toSem.shape_eq hm
  have ihp := ihp ι w hr hco hm; have ihc := ihc ι w hr hco hm
  simp only [shareIn_mutBorrow, toFree?_do, shapeOf_eq sp, shapeOf_eq sc, layoutOf_eq sc]
  exact ⟨leHf_ptrL (leHf_edit ihc.1 ihp.2 fun v hv _ => hn v hv),
    leHf_ptrL (leHf_edit ihc.2 ihp.1 fun v hv _ => ha v hv)⟩

theorem endLftHf_mutBorrowLive {Γ : LftCtx} {α : Option Lifetime} {τ_p τ_c τ'_p τ'_c : Ty}
    (ihp : EndLftSemHf W A Γ τ_p τ'_p) (ihc : EndLftSemHf W A Γ τ_c τ'_c) :
    EndLftSemHf W A Γ (.mutBorrow α τ_p τ_c) (.mutBorrow α τ'_p τ'_c) := by
  intro ι w hr hco hm
  have sp := ihp.toSem.shape_eq hm; have sc := ihc.toSem.shape_eq hm
  have ihp := ihp ι w hr hco hm; have ihc := ihc ι w hr hco hm
  simp only [shareIn_mutBorrow, toFree?_do, shapeOf_eq sp, shapeOf_eq sc, layoutOf_eq sc]
  exact ⟨leHf_ptrL (leHf_edit_same ihc.1 ihp.2), leHf_ptrL (leHf_edit_same ihc.2 ihp.1)⟩

theorem endLftHf_shrBorrowDead {Γ : LftCtx} {α : Option Lifetime} {τ τ' : Ty} (hd : LftDead Γ α)
    (ih : EndLftSemHf W A Γ τ τ') : EndLftSemHf W A Γ (.shrBorrow α τ) (.shrBorrow none τ') := by
  intro ι w hr hco hm
  have hn : ∀ v, w ≤ v → dead v (ι.lft none) := fun v hv => Worlds.dead_mono hv (hm.dead (.emptyDead rfl))
  have ha : ∀ v, w ≤ v → dead v (ι.lft α) := fun v hv => Worlds.dead_mono hv (hm.dead hd)
  have s := ih.toSem.shape_eq hm
  have ih := ih ι w hr hco hm
  simp only [shareIn_shrBorrow', toFree?_do, shapeOf_eq s, layoutOf_eq s]
  exact ⟨leHf_ptr (leHf_read (leHf_leR ih.1) fun v hv _ => hn v hv),
    leHf_ptr (leHf_read (leHf_leR ih.2) fun v hv _ => ha v hv)⟩

theorem endLftHf_shrBorrowLive {Γ : LftCtx} {α : Option Lifetime} {τ τ' : Ty} (ih : EndLftSemHf W A Γ τ τ') :
    EndLftSemHf W A Γ (.shrBorrow α τ) (.shrBorrow α τ') := by
  intro ι w hr hco hm
  have s := ih.toSem.shape_eq hm
  have ih := ih ι w hr hco hm
  simp only [shareIn_shrBorrow', toFree?_do, shapeOf_eq s, layoutOf_eq s]
  exact ⟨leHf_ptr (leHf_read (leHf_leR ih.1) fun _ _ => id), leHf_ptr (leHf_read (leHf_leR ih.2) fun _ _ => id)⟩

theorem endLftHf_resBorrow {Γ : LftCtx} {τ_p τ'_p τ_f τ'_f : Ty} {α β : Option Lifetime}
    (ihp : EndLftSemHf W A Γ τ_p τ'_p) (ihf : EndLftSemHf W A Γ τ_f τ'_f) :
    EndLftSemHf W A Γ (.resBorrow α τ_p β τ_f) (.resBorrow (Γ.endLft α) τ'_p (Γ.endLft β) τ'_f) := by
  intro ι w hr hco hm
  have E := hm.endLft
  have sp := ihp.toSem.shape_eq hm; have sf := ihf.toSem.shape_eq hm
  have ihp := ihp ι w hr hco hm; have ihf := ihf ι w hr hco hm
  simp only [shareIn_resBorrow, toFree?_do, shapeOf_eq sp, shapeOf_eq sf, layoutOf_eq sp]
  exact ⟨leHf_ptrL (leHf_loan_loan (leHf_edit ihp.1 ihf.2 fun v hv h => (E β v hv).2 h) fun v hv h => (E α v hv).1 h),
    leHf_ptrL (leHf_loan_loan (leHf_edit ihp.2 ihf.1 fun v hv h => (E β v hv).1 h) fun v hv h => (E α v hv).2 h)⟩

theorem endLftHf_mutLoanDead {Γ : LftCtx} {α : Option Lifetime} {τ τ' : Ty} (hd : LftDead Γ α)
    (ih : EndLftSemHf W A Γ τ τ') : EndLftSemHf W A Γ (.mutLoan α τ) (.mutLoan none τ') := by
  intro ι w hr hco hm
  have hn : ∀ v, w ≤ v → dead v (ι.lft none) := fun v hv => Worlds.dead_mono hv (hm.dead (.emptyDead rfl))
  have ha : ∀ v, w ≤ v → dead v (ι.lft α) := fun v hv => Worlds.dead_mono hv (hm.dead hd)
  have ih := ih ι w hr hco hm
  simp only [shareIn_mutLoan, toFree?_do]
  exact ⟨leHf_loan_loan ih.1 fun v hv _ => ha v hv, leHf_loan_loan ih.2 fun v hv _ => hn v hv⟩

theorem endLftHf_mutLoanLive {Γ : LftCtx} {α : Option Lifetime} {τ τ' : Ty} (ih : EndLftSemHf W A Γ τ τ') :
    EndLftSemHf W A Γ (.mutLoan α τ) (.mutLoan α τ') := by
  intro ι w hr hco hm
  have ih := ih ι w hr hco hm
  simp only [shareIn_mutLoan, toFree?_do]
  exact ⟨leHf_loan_loan ih.1 fun _ _ => id, leHf_loan_loan ih.2 fun _ _ => id⟩

theorem endLftHf_shrLoanDead {Γ : LftCtx} {α : Option Lifetime} {τ τ' : Ty} (hd : LftDead Γ α)
    (ih : EndLftSemHf W A Γ τ τ') : EndLftSemHf W A Γ (.shrLoan α τ) (.shrLoan none τ') := by
  intro ι w hr hco hm
  have ha := hm.dead hd
  have hn' := hm.dead (.emptyDead rfl)
  have ih := ih ι w hr hco hm
  simp only [shareIn_shrLoan', toFree?_do]
  exact ⟨(show_leHf_dead ha).2 ((leHf_show_dead hn').2 ih.1), (show_leHf_dead hn').2 ((leHf_show_dead ha).2 ih.2)⟩

theorem endLftHf_shrLoanLive {Γ : LftCtx} {α : Option Lifetime} {τ τ' : Ty} (ih : EndLftSemHf W A Γ τ τ') :
    EndLftSemHf W A Γ (.shrLoan α τ) (.shrLoan α τ') := by
  intro ι w hr hco hm
  have ih := ih ι w hr hco hm
  simp only [shareIn_shrLoan', toFree?_do]
  exact ⟨leHf_show_same ih.1, leHf_show_same ih.2⟩

theorem endLftHf_resLoan {Γ : LftCtx} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Ty} {α β : Option Lifetime}
    (ihp : EndLftSemHf W A Γ τ_p τ'_p) (ihc : EndLftSemHf W A Γ τ_c τ'_c) (ihf : EndLftSemHf W A Γ τ_f τ'_f) :
    EndLftSemHf W A Γ (.resLoan α τ_p τ_c β τ_f) (.resLoan (Γ.endLft α) τ'_p τ'_c (Γ.endLft β) τ'_f) := by
  intro ι w hr hco hm
  have E := hm.endLft
  have sc := ihc.toSem.shape_eq hm; have sf := ihf.toSem.shape_eq hm
  have ihp := ihp ι w hr hco hm; have ihc := ihc ι w hr hco hm; have ihf := ihf ι w hr hco hm
  by_cases he : τ_c.shape = τ_f.shape
  · rw [shareIn_resLoan he, shareIn_resLoan (sc.symm.trans (he.trans sf))]
    simp only [toFree?_do]
    exact ⟨leHf_edit_loan ihc.1 ihp.2 ihf.1 (fun v hv h => (E α v hv).2 h) (fun v hv h => (E β v hv).1 h),
      leHf_edit_loan ihc.2 ihp.1 ihf.2 (fun v hv h => (E α v hv).1 h) (fun v hv h => (E β v hv).2 h)⟩
  · have he' : ¬ τ'_c.shape = τ'_f.shape := fun e => he (sc.trans (e.trans sf.symm))
    rw [shareIn_resLoan_ne he, shareIn_resLoan_ne he', layoutOf_eq sc]
    exact ⟨leHf_refl _ _, leHf_refl _ _⟩

theorem endLftHf_bot {Γ : LftCtx} {τ τ' : Ty} (hc : Compat D τ τ') : EndLftSemHf W A Γ (.bot τ) (.bot τ') := by
  intro ι w _ _ _
  rw [shareIn_bot, shareIn_bot, layoutOf_eq hc.toShape]
  exact ⟨leHf_refl _ _, leHf_refl _ _⟩

theorem endLftHf_fnPtr [AdtsDecls D] (hD : D.WellFormed) {Γ : LftCtx} {Γ' : LftCtx} {τ τ' τ'' : Ty} {n : Nat}
    {C C' : List LftVarConstraint} {C_o : List LftOptConstraint} {τs τs' τs'' : List Ty} {βs : List Lifetime}
    (p2 : Fresh n βs (Γ.lifetimes ∪ (Ty.fnPtr n C τs τ).lifetimes)) (p3 : Γ' = Γ.addLives βs)
    (hlen : τs.length = τs'.length) (hlen' : τs'.length = τs''.length)
    (ih6 : ∀ k (hk : k < τs.length), EndLftSemHf W A Γ' (τs[k].open (βs.map some)) τs''[k])
    (p7 : ∀ k (hk : k < τs.length), τs'[k] = τs''[k].close βs) (ih8 : EndLftSemHf W A Γ' (τ.open (βs.map some)) τ'')
    (p9 : τ' = τ''.close βs) (p10 : LftVarConstraint.open (βs.map some) 0 C = C_o.map LftOptConstraint.toVar)
    (p11 : C' = LftOptConstraint.close βs (endConstraints Γ' C_o))
    (hend : Ty.EndLifetimes D Γ (.fnPtr n C τs τ) (.fnPtr n C' τs' τ'))
    (hex : ∃ Δ : TyVarCtx, Δ.names.Finite ∧ (Ty.fnPtr n C τs τ).WellFormed D Δ) :
    EndLftSemHf W A Γ (.fnPtr n C τs τ) (.fnPtr n C' τs' τ') := by
  intro ι w hr hco hm
  have H := endLft_fnPtr (W := W) hD rfl rfl p2 p3 hlen hlen' (fun k hk => (ih6 k hk).toSem) p7 ih8.toSem p9 p10 p11
    hend hex ι w hr hco hm
  rw [shareIn_fnPtr', shareIn_fnPtr'] at H ⊢
  exact ⟨leHf_of_le_leafy H.1 (.inr (.inr ⟨_, _, _, rfl⟩)) (.inr (.inr ⟨_, _, _, rfl⟩)),
    leHf_of_le_leafy H.2 (.inr (.inr ⟨_, _, _, rfl⟩)) (.inr (.inr ⟨_, _, _, rfl⟩))⟩

theorem endLftHf_tuple {Γ : LftCtx} {τs τs' : List Ty} (hlen : τs.length = τs'.length)
    (ih : ∀ i (hi : i < τs.length), EndLftSemHf W A Γ τs[i] τs'[i]) : EndLftSemHf W A Γ (.tuple τs) (.tuple τs') := by
  intro ι w hr hco hm
  simp only [shareIn_tuple]
  exact ⟨leHf_tuple (forall₂_of_getElem (by simpa using hlen) fun i h₁ h₂ => by
      simpa using (ih i (by simpa using h₁) ι w hr hco hm).1),
    leHf_tuple (forall₂_of_getElem (by simpa using hlen.symm) fun i h₁ h₂ => by
      simpa using (ih i (by simpa using h₂) ι w hr hco hm).2)⟩

theorem endLftHf_cons {Γ : LftCtx} {T : String} {n : Nat} {τs τs' υs υs' : List Ty} (hlenτ : τs.length = τs'.length)
    (hc : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) (hlenυ : υs.length = υs'.length)
    (ih : ∀ k (hk : k < υs.length), EndLftSemHf W A Γ υs[k] υs'[k]) :
    EndLftSemHf W A Γ (.cons T n τs υs) (.cons T n τs' υs') := by
  intro ι w hr hco hm
  have hs' := shapes_ofI (ι := ι) (P := fun _ => True) hlenτ hc
  simp only [shareIn_cons, hs']
  exact ⟨leHf_con (forall₂_of_getElem (by simpa using hlenυ) fun i h₁ h₂ => by
      simpa using (ih i (by simpa using h₁) ι w hr hco hm).1),
    leHf_con (forall₂_of_getElem (by simpa using hlenυ.symm) fun i h₁ h₂ => by
      simpa using (ih i (by simpa using h₂) ι w hr hco hm).2)⟩

theorem endLftHf_variants {Γ : LftCtx} {T : String} {τs τs' : List Ty} {V V' : List (Option (List Ty))}
    (hlenτ : τs.length = τs'.length) (hc : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hnone : ∀ m, Variants.lookup V m = Option.none ↔ Variants.lookup V' m = Option.none)
    (hlenυ : ∀ m υs υs', Variants.lookup V m = some υs ∧ Variants.lookup V' m = some υs' → υs.length = υs'.length)
    (ih : ∀ m υs υs', Variants.lookup V m = some υs ∧ Variants.lookup V' m = some υs' →
      ∀ k (hk : k < υs.length) (hk' : k < υs'.length), EndLftSemHf W A Γ υs[k] υs'[k]) :
    EndLftSemHf W A Γ (.variants T τs V) (.variants T τs' V') := by
  intro ι w hr hco hm
  have hs' := shapes_ofI (ι := ι) (P := fun _ => True) hlenτ hc
  simp only [shareIn_variants, hs']
  refine ⟨leHf_variant fun a ha => ?_, leHf_variant fun a ha => ?_⟩
  · obtain ⟨υs, hlu, heq⟩ := mem_shareVariants_iff.mp ha
    change a.2 = υs.map (shareIn ι) at heq
    have hne : Variants.lookup V' a.1 ≠ Option.none := fun h0 => by rw [(hnone a.1).mpr h0] at hlu; cases hlu
    obtain ⟨υs', hlu'⟩ := Option.ne_none_iff_exists'.mp hne
    refine ⟨(a.1, υs'.map (shareIn ι)), mem_shareVariants_iff.mpr ⟨υs', hlu', rfl⟩, rfl, ?_⟩
    rw [heq]
    refine forall₂_of_getElem (by simpa using hlenυ a.1 υs υs' ⟨hlu, hlu'⟩) fun k hk₁ hk₂ => ?_
    have hk : k < υs.length := by simpa using hk₁
    have hk' : k < υs'.length := by simpa using hk₂
    simp only [List.getElem_map]
    exact (ih a.1 υs υs' ⟨hlu, hlu'⟩ k hk hk' ι w hr hco hm).1
  · obtain ⟨υs', hlu', heq⟩ := mem_shareVariants_iff.mp ha
    change a.2 = υs'.map (shareIn ι) at heq
    have hne : Variants.lookup V a.1 ≠ Option.none := fun h0 => by rw [(hnone a.1).mp h0] at hlu'; cases hlu'
    obtain ⟨υs, hlu⟩ := Option.ne_none_iff_exists'.mp hne
    refine ⟨(a.1, υs.map (shareIn ι)), mem_shareVariants_iff.mpr ⟨υs, hlu, rfl⟩, rfl, ?_⟩
    rw [heq]
    refine forall₂_of_getElem (by simpa using (hlenυ a.1 υs υs' ⟨hlu, hlu'⟩).symm) fun k hk₁ hk₂ => ?_
    have hk' : k < υs'.length := by simpa using hk₁
    have hk : k < υs.length := by simpa using hk₂
    simp only [List.getElem_map]
    exact (ih a.1 υs υs' ⟨hlu, hlu'⟩ k hk hk' ι w hr hco hm).2

theorem endLftHf_symbolic {Γ : LftCtx} {s : SymbolicId} {l : Literal.Ty} :
    EndLftSemHf W A Γ (.symbolic s l) (.symbolic s l) := fun _ _ _ _ _ => ⟨leHf_refl _ _, leHf_refl _ _⟩

theorem endLftHf_ifThenElse {Γ : LftCtx} {τ₀ τ₁ τ'₀ τ'₁ : Ty} {s : SymbolicId} (h₀ : EndLftSemHf W A Γ τ₀ τ'₀)
    (h₁ : EndLftSemHf W A Γ τ₁ τ'₁) : EndLftSemHf W A Γ (.ifThenElse s τ₀ τ₁) (.ifThenElse s τ'₀ τ'₁) := by
  intro ι w hr hco hm
  have s₀ := h₀.toSem.shape_eq hm; have s₁ := h₁.toSem.shape_eq hm
  have ih₀ := h₀ ι w hr hco hm; have ih₁ := h₁ ι w hr hco hm
  rw [shareIn_ifThenElse, shareIn_ifThenElse]
  by_cases he : τ₀.shape = τ₁.shape
  · rw [if_pos he, if_pos (s₀.symm.trans (he.trans s₁))]
    split
    · exact ih₀
    · exact ih₁
  · rw [if_neg he, if_neg fun e => he (s₀.trans (e.trans s₁.symm)), layoutOf_eq s₀]
    exact ⟨leHf_refl _ _, leHf_refl _ _⟩

theorem endLftHf_adt [AdtsDecls D] (hD : D.WellFormed) {Γ : LftCtx} {T : String} {αs αs' : List (Option Lifetime)}
    {τs τs' : List Ty} (hlenα : αs.length = αs'.length) (hα : ∀ i (hi : i < αs.length), αs'[i] = Γ.endLft αs[i])
    (hlen : τs.length = τs'.length) (ht : ∀ j (hj : j < τs.length), EndLftSemHf W A Γ τs[j] τs'[j])
    (hE : ∀ j (hj : j < τs.length), Ty.EndLifetimes D Γ τs[j] τs'[j])
    (hex : ∃ Δ : TyVarCtx, Δ.names.Finite ∧ (Ty.adt T (αs.map LftVar.ofOpt) τs).WellFormed D Δ) :
    EndLftSemHf W A Γ (.adt T (αs.map LftVar.ofOpt) τs) (.adt T (αs'.map LftVar.ofOpt) τs') := by
  obtain ⟨Δ₀, hfin, hw⟩ := hex
  intro ι w hr hco hm
  have hs : τs.map ι.shapeOf = τs'.map ι.shapeOf := List.ext_getElem (by simp [hlen]) fun j h₁ h₂ => by
    simpa using shapeOf_of_leR (leHf_leR ((ht j (by simpa using h₁)) ι w hr hco hm).1)
  rw [shareIn_adt', shareIn_adt', hs]
  have hp : ∀ {τs : List Ty}, ∀ σ ∈ τs.map (shareIn ι), σ.pinOf = Option.none := fun σ hσ => by
    obtain ⟨τ, -, rfl⟩ := List.mem_map.1 hσ
    exact pinOf_shareIn ι τ
  have he : ∀ i (h₁ : i < (αs.map ι.lft).length) (h₂ : i < (αs'.map ι.lft).length) u, w ≤ u →
      (dead u (αs.map ι.lft)[i] ↔ dead u (αs'.map ι.lft)[i]) := fun i h₁ h₂ u hu => by
    simp only [List.getElem_map]
    rw [hα i (by simpa using h₁)]
    exact (hm.endLft _ u hu).symm
  have hf : ∀ j (h₁ : j < (τs.map (shareIn ι)).length) (h₂ : j < (τs'.map (shareIn ι)).length),
      w ⊩ (τs.map (shareIn ι))[j] ≤ₕ (τs'.map (shareIn ι))[j] := fun j h₁ h₂ => by
    simpa using ((ht j (by simpa using h₁)) ι w hr hco hm).1
  have hb : ∀ j (h₁ : j < (τs.map (shareIn ι)).length) (h₂ : j < (τs'.map (shareIn ι)).length),
      w ⊩ (τs'.map (shareIn ι))[j] ≤ₕ (τs.map (shareIn ι))[j] := fun j h₁ h₂ => by
    simpa using ((ht j (by simpa using h₁)) ι w hr hco hm).2
  have N := declLfts_app (l := αs.map ι.lft) (argAtoms_length ι τs)
  have N' := declLfts_app (l := αs'.map ι.lft) (argAtoms_length ι τs')
  have hlα : (declLfts (BCLeaf.args (ι.argSks τs)).argSks (αs.map ι.lft ++ ι.argAtoms τs)).length =
      (declLfts (BCLeaf.args (ι.argSks τs')).argSks (αs'.map ι.lft ++ ι.argAtoms τs')).length := by
    simp only [BCLeaf.argSks]; rw [N.1, N'.1]; simp [hlenα]
  have he' : ∀ i (h₁ : i < (declLfts (BCLeaf.args (ι.argSks τs)).argSks (αs.map ι.lft ++ ι.argAtoms τs)).length)
      (h₂ : i < (declLfts (BCLeaf.args (ι.argSks τs')).argSks (αs'.map ι.lft ++ ι.argAtoms τs')).length) u, w ≤ u →
      (dead u (declLfts (BCLeaf.args (ι.argSks τs)).argSks (αs.map ι.lft ++ ι.argAtoms τs))[i] ↔
        dead u (declLfts (BCLeaf.args (ι.argSks τs')).argSks (αs'.map ι.lft ++ ι.argAtoms τs'))[i]) := by
    simp only [BCLeaf.argSks, N.1, N'.1]; exact he
  cases hdecl : Adts.decl T with
  | none =>
    have e : ∀ (k : BCLeaf) (as : List A) (σs : List (Sh A)),
        Leaf.unfoldEx (Shape.adt T (τs'.map ι.shapeOf)) k (ι.lft none :: as) σs = [] := fun _ _ _ => by
      show nomUnfoldEx _ _ _ _ = []
      simp [nomUnfoldEx, hdecl]
    exact ⟨cg_leHf hD (.nil (e _ _ _) (e _ _ _)), cg_leHf hD (.nil (e _ _ _) (e _ _ _))⟩
  | some T_d =>
    have hU : D.HasTypeDecl T T_d := (AdtsDecls.decl_eq T).symm.trans hdecl
    have hlenτd : τs.length = T_d.typeVars.length := by
      obtain ⟨⟨T_d₁, hd₁, -, h⟩, -⟩ := Ty.WellFormed.adt_iff.mp hw
      obtain rfl := hU.unique hd₁; exact h.symm
    have hlenτd' : τs'.length = T_d.typeVars.length := hlen ▸ hlenτd
    have eL : ∀ {q : Variance} {F : Ty}, WfDeclTy D q T_d F →
        shareR (declLft T_d (ι.lft none) (declLfts (ι.argSks τs) (αs.map ι.lft ++ ι.argAtoms τs)))
          (declShp T_d (τs'.map ι.shapeOf)) (declCk T_d (ι.argSks τs)) (declCa T_d (ι.argSks τs) (αs.map ι.lft ++ ι.argAtoms τs))
          (declTy T_d (τs'.map ι.shapeOf) (τs.map (shareIn ι))) (fun _ _ => default) F =
        shareIn ι (F.subst (T_d.substParams αs τs)) := fun hF => by
      rw [← hs]; exact declTemplate_eq hlenτd hF.wf hF.variance.symbolicIds_eq_empty
    have eR : ∀ {q : Variance} {F : Ty}, WfDeclTy D q T_d F →
        shareR (declLft T_d (ι.lft none) (declLfts (ι.argSks τs') (αs'.map ι.lft ++ ι.argAtoms τs')))
          (declShp T_d (τs'.map ι.shapeOf)) (declCk T_d (ι.argSks τs')) (declCa T_d (ι.argSks τs') (αs'.map ι.lft ++ ι.argAtoms τs'))
          (declTy T_d (τs'.map ι.shapeOf) (τs'.map (shareIn ι))) (fun _ _ => default) F =
        shareIn ι (F.subst (T_d.substParams αs' τs')) := fun hF =>
      declTemplate_eq hlenτd' hF.wf hF.variance.symbolicIds_eq_empty
    have hfI := fun {q : Variance} {F : Ty} (hF : WfDeclTy D q T_d F) (hfn : ∃ n C τs τ, F = .fnPtr n C τs τ) =>
      fnInst_end (ι := ι) (w := w) hD hU hlenα hα hlen (fun j hj => hE j hj) hw hF hfn hfin hr hm
    have F₁ := fun {q : Variance} {F : Ty} (hF : WfDeclTy D q T_d F) (hfn : ∃ n C τs τ, F = .fnPtr n C τs τ) =>
      leHf_of_le_leafy ((congrArg₂ (fun x y => w ⊩ x ≤ y) (eL hF) (eR hF)).mpr ((hfI hF hfn).1 w le_rfl))
        (leafy_shareR_fn hfn) (leafy_shareR_fn hfn)
    have F₂ := fun {q : Variance} {F : Ty} (hF : WfDeclTy D q T_d F) (hfn : ∃ n C τs τ, F = .fnPtr n C τs τ) =>
      leHf_of_le_leafy ((congrArg₂ (fun x y => w ⊩ x ≤ y) (eR hF) (eL hF)).mpr ((hfI hF hfn).2 w le_rfl))
        (leafy_shareR_fn hfn) (leafy_shareR_fn hfn)
    exact ⟨nom_leHf_nom_equiv hD hU N.2 N'.2 hlα (by simp [hlen]) he' hf hb hp hp (fun q F hF hfn => F₁ hF hfn)
        (fun q F hF hfn => F₂ hF hfn),
      nom_leHf_nom_equiv hD hU N'.2 N.2 hlα.symm (by simp [hlen]) (fun i h₁ h₂ u hu => (he' i h₂ h₁ u hu).symm)
        (fun j h₁ h₂ => hb j h₂ h₁) (fun j h₁ h₂ => hf j h₂ h₁) hp hp (fun q F hF hfn => F₂ hF hfn)
        (fun q F hF hfn => F₁ hF hfn)⟩

/-- Splits the well-formedness of a type built by a constructor into its components. -/
local macro "wf_split" : tactic => `(tactic| (try subst_vars) <;> (try simp only [Ty.WellFormed.tuple_iff,
  Ty.WellFormed.mutBorrow_iff, Ty.WellFormed.shrBorrow_iff, Ty.WellFormed.mutLoan_iff, Ty.WellFormed.shrLoan_iff,
  Ty.WellFormed.box_iff, Ty.WellFormed.resLoan_iff, Ty.WellFormed.resBorrow_iff, Ty.WellFormed.bot_iff,
  Ty.WellFormed.ifThenElse_iff, Ty.WellFormed.adt_iff, Ty.WellFormed.cons_iff] at *) <;> (try casesm* _ ∧ _, ∃ _, _))

/-- An induction hypothesis at the components. -/
local macro "wf_ih" : tactic => `(tactic| solve_by_elim (maxDepth := 10) [List.getElem_mem, Compat.symm])

theorem endLft_soundHf [AdtsDecls D] (hD : D.WellFormed) {Δ : TyVarCtx} (hfin : Δ.names.Finite) {Γ : LftCtx}
    {τ τ' : Ty} (h : Ty.EndLifetimes D Γ τ τ') (hw : τ.WellFormed D Δ) : EndLftSemHf W A Γ τ τ' := by
  refine Ty.EndLifetimes.rec (motive := fun Γ a b _ => a.WellFormed D Δ → EndLftSemHf W A Γ a b) ?l_lit ?l_var ?l_box ?l_mutBorrowDead ?l_mutBorrowLive ?l_shrBorrowDead ?l_shrBorrowLive ?l_resBorrow ?l_mutLoanDead ?l_mutLoanLive ?l_shrLoanDead ?l_shrLoanLive ?l_resLoan ?l_bot ?l_fnPtr ?l_tuple ?l_adt ?l_cons ?l_symbolic ?l_ifThenElse ?l_variants h hw
  case l_fnPtr =>
    intro Γ Γ' v v' τ τ' τ'' n C C' C_o τs τs' τs'' βs p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 ih6 ih8 ha
    have A := Ty.WellFormed.fnPtr_at hD (p0 ▸ ha) p2.1
    subst p0 p1
    exact endLftHf_fnPtr hD p2 p3 p4 p5 (fun k hk => ih6 k hk (A.2.1 _ (List.getElem_mem _))) p7 (ih8 A.2.2) p9 p10 p11
      (.fnPtr rfl rfl p2 p3 p4 p5 p6 p7 p8 p9 p10 p11) ⟨Δ, hfin, ha⟩
  case l_adt =>
    intro Γ v v' T αs αs' τs τs' p0 p1 p2 p3 p4 p5 ih5 ha
    have h' := (Ty.WellFormed.adt_iff.1 (p0 ▸ ha)).2.1
    subst p0 p1
    exact endLftHf_adt hD p2 p3 p4 (fun j hj => ih5 j hj (h' _ (List.getElem_mem _))) p5 ⟨Δ, hfin, ha⟩
  case l_variants =>
    intro Γ v v' T τs τs' V V' p0 p1 hlenτ hcompτ _ hnone hlenυ _ ih ha
    subst p0 p1
    have hwV : ∀ m υs, Variants.lookup V m = some υs → ∀ k (hk : k < υs.length), υs[k].WellFormed D Δ := by
      cases ha with | variants hv _ _ _ _ _ _ _ h => cases hv; exact h | _ => cases ‹_›
    exact endLftHf_variants hlenτ hcompτ hnone hlenυ fun m υs υs' ⟨hlu, hlu'⟩ k hk hk' =>
      ih m υs υs' ⟨hlu, hlu'⟩ k hk hk' (hwV m υs hlu k hk)
  all_goals intros
  all_goals (try wf_split)
  case l_lit => exact endLftHf_lit
  case l_var => exact endLftHf_var
  case l_box => apply endLftHf_box <;> first | assumption | wf_ih
  case l_mutBorrowDead => apply endLftHf_mutBorrowDead <;> first | assumption | wf_ih
  case l_mutBorrowLive => apply endLftHf_mutBorrowLive <;> first | assumption | wf_ih
  case l_shrBorrowDead => apply endLftHf_shrBorrowDead <;> first | assumption | wf_ih
  case l_shrBorrowLive => apply endLftHf_shrBorrowLive <;> first | assumption | wf_ih
  case l_resBorrow => apply endLftHf_resBorrow <;> first | assumption | wf_ih
  case l_mutLoanDead => apply endLftHf_mutLoanDead <;> first | assumption | wf_ih
  case l_mutLoanLive => apply endLftHf_mutLoanLive <;> first | assumption | wf_ih
  case l_shrLoanDead => apply endLftHf_shrLoanDead <;> first | assumption | wf_ih
  case l_shrLoanLive => apply endLftHf_shrLoanLive <;> first | assumption | wf_ih
  case l_resLoan => apply endLftHf_resLoan <;> first | assumption | wf_ih
  case l_bot => apply endLftHf_bot <;> first | assumption | wf_ih
  case l_tuple => apply endLftHf_tuple <;> first | assumption | wf_ih
  case l_cons => apply endLftHf_cons <;> first | assumption | wf_ih
  case l_symbolic => exact endLftHf_symbolic
  case l_ifThenElse => apply endLftHf_ifThenElse <;> first | assumption | wf_ih

end EndLft

end BorrowCheck.BL.Sound
