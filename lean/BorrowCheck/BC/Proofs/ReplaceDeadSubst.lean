/-
  BorrowCheck.BC.Proofs.ReplaceDeadSubst — `replace_dead(Γ, γ, ·)` (`LftCtx.substDead`)
  into the context `Γ.freshBelow γ` of the function-pointer rules, and the commutation of
  a lifetime map with the instantiation of a declared type.

  * `LftLe.replaceDead`: an ordering of `Γ` maps to an ordering of `Γ.freshBelow γ`
    between the replaced lifetimes (a dead lifetime becomes `γ`, below every live one);
  * `LftCtx.substDead_freshBelow_idem`: a replaced lifetime is live in `Γ.freshBelow γ`,
    so a second replacement leaves it unchanged;
  * `Ty.substDecl_mapOpt`: mapping the lifetimes of an instantiation is the
    instantiation at mapped arguments, possibly of another declaration with the same type
    variables (proof-only).
-/
module

public import BorrowCheck.BC.Proofs.SubstDead
public import BorrowCheck.BC.Proofs.HR.OpenPrelude
public import BorrowCheck.BC.Proofs.HR.DeclExtend
public import BorrowCheck.BC.Proofs.OpenClose

@[expose] public section

namespace BorrowCheck.BC

/-! ### Replacing the dead lifetimes, into `Γ.freshBelow γ` -/

theorem LftCtx.substDead_of_dead {Γ : LftCtx} {γ : Lifetime} {a : Option Lifetime}
    (h : LftDead Γ a) : Γ.replaceDead γ a = some γ := by
  simp [LftCtx.replaceDead, h]

theorem LftCtx.substDead_of_not_dead {Γ : LftCtx} {γ : Lifetime} {a : Option Lifetime}
    (h : ¬ LftDead Γ a) : Γ.replaceDead γ a = a := by
  simp [LftCtx.replaceDead, h]

/-- A replaced lifetime is a live lifetime of `Γ.freshBelow γ`. -/
theorem LftCtx.substDead_live_freshBelow (Γ : LftCtx) (γ : Lifetime) (a : Option Lifetime) :
    ∃ l, Γ.replaceDead γ a = some l ∧ l ∈ (Γ.freshBelow γ).live := by
  by_cases h : LftDead Γ a
  · exact ⟨γ, LftCtx.substDead_of_dead h, Finset.mem_insert_self _ _⟩
  · rw [LftCtx.substDead_of_not_dead h]
    rcases a with _ | l
    · exact absurd (.emptyDead rfl) h
    · refine ⟨l, rfl, Finset.mem_insert_of_mem ?_⟩
      by_contra hl
      exact h (.dead rfl hl)

/-- Replacing again, in `Γ.freshBelow γ`, leaves a replaced lifetime unchanged. -/
theorem LftCtx.substDead_freshBelow_idem (Γ : LftCtx) (γ γ₂ : Lifetime) (a : Option Lifetime) :
    (Γ.freshBelow γ).replaceDead γ₂ (Γ.replaceDead γ a) = Γ.replaceDead γ a := by
  obtain ⟨l, hl, hlive⟩ := Γ.substDead_live_freshBelow γ a
  rw [hl]
  refine LftCtx.substDead_of_not_dead fun hd => ?_
  cases hd with
  | emptyDead hdeq => cases hdeq
  | dead hdeq hn =>
      cases hdeq
      exact hn hlive

/-- The replaced form of a replaced type is itself. -/
theorem Ty.replaceDead_freshBelow_idem (Γ : LftCtx) (γ γ₂ : Lifetime) (τ : Ty) :
    (τ.mapOptLifetimes (Γ.replaceDead γ)).mapOptLifetimes ((Γ.freshBelow γ).replaceDead γ₂) =
      τ.mapOptLifetimes (Γ.replaceDead γ) := by
  rw [Ty.mapOptLifetimes_comp]
  exact congrArg (fun g => τ.mapOptLifetimes g)
    (funext fun a => Γ.substDead_freshBelow_idem γ γ₂ a)

/-- **Orderings along `replace_dead`.** A dead lifetime becomes `γ`, which lies below every
    live lifetime of `Γ` in `Γ.freshBelow γ` and below itself. -/
theorem LftLe.replaceDead {Γ : LftCtx} {a b : Option Lifetime} (h : LftLe Γ a b) (γ : Lifetime) :
    LftLe (Γ.freshBelow γ) (Γ.replaceDead γ a) (Γ.replaceDead γ b) := by
  induction h with
  | refl he => exact .reflOld (congrArg _ he)
  | @assum x y hc =>
      have hx : ¬ LftDead Γ (some x) := fun hd => by
        exact LftDead.not_live hd (Γ.liveValid _ hc).1
      have hy : ¬ LftDead Γ (some y) := fun hd => by
        exact LftDead.not_live hd (Γ.liveValid _ hc).2
      rw [LftCtx.substDead_of_not_dead hx, LftCtx.substDead_of_not_dead hy]
      exact .assum (Finset.mem_union_left _ hc)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | @deadLe x y hd =>
      rw [LftCtx.substDead_of_dead hd]
      by_cases hy : LftDead Γ y
      · rw [LftCtx.substDead_of_dead hy]
        exact .refl
      · rw [LftCtx.substDead_of_not_dead hy]
        rcases y with _ | l
        · exact absurd (.emptyDead rfl) hy
        · have hl : l ∈ Γ.live := by
            by_contra hl
            exact hy (.dead rfl hl)
          exact .assum (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l, hl, rfl⟩))

/-- Variance comparisons along `replace_dead`. -/
theorem LftComp.replaceDead {Γ : LftCtx} {p : Variance} {a b : Option Lifetime}
    (h : LftComp Γ p a b) (γ : Lifetime) :
    LftComp (Γ.freshBelow γ) p (Γ.replaceDead γ a) (Γ.replaceDead γ b) := by
  cases p with
  | covariant => exact LftLe.replaceDead h γ
  | contravariant => exact LftLe.replaceDead h γ
  | invariant => exact ⟨LftLe.replaceDead h.1 γ, LftLe.replaceDead h.2 γ⟩

/-! ### Instantiation commutes with lifetime maps -/

private theorem LftVar.mapFree_substLftVar {T_d T₁ : TypeDecl} {g : Option Lifetime → Option Lifetime}
    {S : Finset Lifetime} {αs αs₁ : List (Option LftVar)}
    (hα : ∀ x ∈ S, LftVar.mapFree g (T_d.lftArg αs x) = T₁.lftArg αs₁ x)
    (a : Option LftVar) (ha : a ≠ none) (hb : LftVar.freeLifetimes a ⊆ S) :
    LftVar.mapFree g (T_d.substLftVar αs a) = T₁.substLftVar αs₁ a := by
  rcases a with _ | (x | b)
  · exact absurd rfl ha
  · exact hα x (hb (by simp [LftVar.freeLifetimes, LftVar.toFree?]))
  · rfl

private theorem lftArg_shift_mapFree {T_d T₁ : TypeDecl} {g : Option Lifetime → Option Lifetime}
    {S : Finset Lifetime} {αs αs₁ : List (Option LftVar)}
    (hα : ∀ x ∈ S, LftVar.mapFree g (T_d.lftArg αs x) = T₁.lftArg αs₁ x) :
    ∀ x ∈ S, LftVar.mapFree g (T_d.lftArg (αs.map (·.map (LftVar.shift 0))) x) =
      T₁.lftArg (αs₁.map (·.map (LftVar.shift 0))) x := by
  intro x hx
  rw [← TypeDecl.lftArg_map (f := (·.map (LftVar.shift 0))) rfl,
    ← TypeDecl.lftArg_map (f := (·.map (LftVar.shift 0))) rfl, LftVar.mapFree_map_shift, hα x hx]

private theorem tyArg_shift_mapOpt {T_d T₁ : TypeDecl} {g : Option Lifetime → Option Lifetime}
    {τs τs₁ : List Ty}
    (hτ : ∀ a, ((T_d.tyArg τs a).getD (.var a)).mapOptLifetimes g = (T₁.tyArg τs₁ a).getD (.var a)) :
    ∀ a, ((T_d.tyArg (τs.map (Ty.shiftLft 0)) a).getD (.var a)).mapOptLifetimes g =
      (T₁.tyArg (τs₁.map (Ty.shiftLft 0)) a).getD (.var a) := by
  intro a
  have h := hτ a
  rw [TypeDecl.tyArg_map_ext, TypeDecl.tyArg_map_ext]
  cases h₀ : T_d.tyArg τs a with
  | none =>
      cases h₁ : T₁.tyArg τs₁ a with
      | none => simp [Ty.mapOptLifetimes]
      | some v =>
          rw [h₀, h₁] at h
          simp only [Option.getD_none, Option.getD_some, Ty.mapOptLifetimes] at h
          subst h
          simp [Ty.shiftLft, Ty.mapOptLifetimes]
  | some u =>
      cases h₁ : T₁.tyArg τs₁ a with
      | none =>
          rw [h₀, h₁] at h
          simp only [Option.getD_none, Option.getD_some] at h
          simp only [Option.map_some, Option.map_none, Option.getD_some, Option.getD_none,
            Ty.mapOptLifetimes_shiftLft, h]
          simp [Ty.shiftLft]
      | some v =>
          rw [h₀, h₁] at h
          simp only [Option.getD_some] at h
          simp only [Option.map_some, Option.getD_some, Ty.mapOptLifetimes_shiftLft, h]

/-- **Instantiation commutes with lifetime maps** (proof-only). Mapping the lifetimes of
    `σ(τ)` by `g` is the instantiation of `τ` at the mapped arguments, possibly through
    another declaration `T₁`: the lifetime arguments agree at the free lifetimes of `τ` up to
    `g`, the type arguments up to `g` (`τ` has no `∅`, which `g` might rewrite while
    instantiation keeps it). -/
theorem Ty.substDecl_mapOpt {T_d T₁ : TypeDecl} (g : Option Lifetime → Option Lifetime) :
    ∀ τ : Ty, τ.noEmptyLifetime → ∀ {S : Finset Lifetime}, τ.fullLifetimes ⊆ S →
      ∀ {αs αs₁ : List (Option LftVar)} {τs τs₁ : List Ty},
      (∀ x ∈ S, LftVar.mapFree g (T_d.lftArg αs x) = T₁.lftArg αs₁ x) →
      (∀ a, ((T_d.tyArg τs a).getD (.var a)).mapOptLifetimes g = (T₁.tyArg τs₁ a).getD (.var a)) →
      (τ.substDecl T_d αs τs).mapOptLifetimes g = τ.substDecl T₁ αs₁ τs₁ := by
  have hsub : ∀ {s t S : Finset Lifetime}, s ∪ t ⊆ S → s ⊆ S ∧ t ⊆ S := fun h =>
    ⟨fun x hx => h (Finset.mem_union_left _ hx), fun x hx => h (Finset.mem_union_right _ hx)⟩
  have hlist : ∀ {ts : List Ty} {t : Ty} {S : Finset Lifetime}, t ∈ ts →
      ts.foldl (fun acc τ => acc ∪ τ.fullLifetimes) ∅ ⊆ S → t.fullLifetimes ⊆ S :=
    fun hm h x hx => h (Tys.mem_foldl_fullLifetimes hm hx)
  intro τ
  induction τ using Ty.induct with
  | lit | symbolic => intros; simp [Ty.mapOptLifetimes, Ty.substDecl]
  | var a => intro _ _ _ _ _ _ _ _ hτ; simp only [Ty.substDecl]; exact hτ a
  | tuple ts ih =>
      intro hn S hb αs αs₁ τs τs₁ hα hτ
      simp only [Ty.noEmptyLifetime] at hn
      simp only [Ty.fullLifetimes] at hb
      simp only [Ty.substDecl, Ty.mapOptLifetimes, List.map_map]
      congr 1
      exact List.map_congr_left (fun t ht => by
        simpa only [Function.comp_apply] using ih t ht (hn t ht) (hlist ht hb) hα hτ)
  | mutBorrow α p c ihp ihc =>
      intro hn S hb αs αs₁ τs τs₁ hα hτ
      simp only [Ty.noEmptyLifetime] at hn
      simp only [Ty.fullLifetimes] at hb
      obtain ⟨hb₁, hbc⟩ := hsub hb
      obtain ⟨hbα, hbp⟩ := hsub hb₁
      simp only [Ty.substDecl, Ty.mapOptLifetimes, ihp hn.2.1 hbp hα hτ,
        ihc hn.2.2 hbc hα hτ, LftVar.mapFree_substLftVar hα α hn.1 hbα]
  | shrBorrow α t ih | mutLoan α t ih | shrLoan α t ih =>
      intro hn S hb αs αs₁ τs τs₁ hα hτ
      simp only [Ty.noEmptyLifetime] at hn
      simp only [Ty.fullLifetimes] at hb
      obtain ⟨hbα, hbt⟩ := hsub hb
      simp only [Ty.substDecl, Ty.mapOptLifetimes, ih hn.2 hbt hα hτ,
        LftVar.mapFree_substLftVar hα α hn.1 hbα]
  | resBorrow α p β f ihp ihf =>
      intro hn S hb αs αs₁ τs τs₁ hα hτ
      simp only [Ty.noEmptyLifetime] at hn
      simp only [Ty.fullLifetimes] at hb
      obtain ⟨hb₁, hbf⟩ := hsub hb
      obtain ⟨hb₂, hbβ⟩ := hsub hb₁
      obtain ⟨hbα, hbp⟩ := hsub hb₂
      simp only [Ty.substDecl, Ty.mapOptLifetimes, ihp hn.2.2.1 hbp hα hτ,
        ihf hn.2.2.2 hbf hα hτ, LftVar.mapFree_substLftVar hα α hn.1 hbα,
        LftVar.mapFree_substLftVar hα β hn.2.1 hbβ]
  | resLoan α p c β f ihp ihc ihf =>
      intro hn S hb αs αs₁ τs τs₁ hα hτ
      simp only [Ty.noEmptyLifetime] at hn
      simp only [Ty.fullLifetimes] at hb
      obtain ⟨hb₁, hbf⟩ := hsub hb
      obtain ⟨hb₂, hbβ⟩ := hsub hb₁
      obtain ⟨hb₃, hbc⟩ := hsub hb₂
      obtain ⟨hbα, hbp⟩ := hsub hb₃
      simp only [Ty.substDecl, Ty.mapOptLifetimes, ihp hn.2.2.1 hbp hα hτ,
        ihc hn.2.2.2.1 hbc hα hτ, ihf hn.2.2.2.2 hbf hα hτ,
        LftVar.mapFree_substLftVar hα α hn.1 hbα, LftVar.mapFree_substLftVar hα β hn.2.1 hbβ]
  | box t ih | bot t ih =>
      intro hn S hb αs αs₁ τs τs₁ hα hτ
      simp only [Ty.noEmptyLifetime] at hn
      simp only [Ty.fullLifetimes] at hb
      simp only [Ty.substDecl, Ty.mapOptLifetimes, ih hn hb hα hτ]
  | adt U βs ts ih =>
      intro hn S hb αs αs₁ τs τs₁ hα hτ
      simp only [Ty.noEmptyLifetime] at hn
      simp only [Ty.fullLifetimes] at hb
      obtain ⟨hbβ, hbt⟩ := hsub hb
      simp only [Ty.substDecl, Ty.mapOptLifetimes, List.map_map]
      congr 1
      · refine List.map_congr_left (fun β hβ => ?_)
        refine LftVar.mapFree_substLftVar hα β (hn.1 β hβ) (fun x hx => hbβ ?_)
        simp only [List.mem_toFinset, List.mem_flatMap]
        exact ⟨β, hβ, by simpa [LftVar.freeLifetimes] using hx⟩
      · exact List.map_congr_left (fun t ht => by
          simpa only [Function.comp_apply] using ih t ht (hn.2 t ht) (hlist ht hbt) hα hτ)
  | cons U n ts us iht ihu =>
      intro hn S hb αs αs₁ τs τs₁ hα hτ
      simp only [Ty.noEmptyLifetime] at hn
      simp only [Ty.fullLifetimes] at hb
      obtain ⟨hbt, hbu⟩ := hsub hb
      simp only [Ty.substDecl, Ty.mapOptLifetimes, List.map_map]
      congr 1
      · exact List.map_congr_left (fun t ht => by
          simpa only [Function.comp_apply] using iht t ht (hn.1 t ht) (hlist ht hbt) hα hτ)
      · exact List.map_congr_left (fun t ht => by
          simpa only [Function.comp_apply] using ihu t ht (hn.2 t ht) (hlist ht hbu) hα hτ)
  | fnPtr n C ts t ihs ih =>
      intro hn S hb αs αs₁ τs τs₁ hα hτ
      simp only [Ty.noEmptyLifetime] at hn
      simp only [Ty.fullLifetimes] at hb
      obtain ⟨hb₁, hbt⟩ := hsub hb
      obtain ⟨hbC, hbs⟩ := hsub hb₁
      have hα' := lftArg_shift_mapFree hα
      have hτ' := tyArg_shift_mapOpt hτ
      simp only [Ty.substDecl, Ty.mapOptLifetimes, ih hn.2.2 hbt hα' hτ']
      congr 1
      · simp only [LftVarConstraint.mapFree, TypeDecl.substConstraints]
        rw [List.map_map]
        refine List.map_congr_left (fun c hc => ?_)
        have hfr : ∀ x, x ∈ LftVar.freeLifetimes c.shorter ∨ x ∈ LftVar.freeLifetimes c.longer →
            x ∈ S := fun x hx =>
          hbC (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, hx⟩)
        simp only [Function.comp_apply,
          LftVar.mapFree_substLftVar hα' c.shorter (hn.1 c hc).1 (fun x hx => hfr x (Or.inl hx)),
          LftVar.mapFree_substLftVar hα' c.longer (hn.1 c hc).2 (fun x hx => hfr x (Or.inr hx))]
      · rw [List.map_map]
        exact List.map_congr_left (fun t' ht' => by
          simpa only [Function.comp_apply] using
            ihs t' ht' (hn.2.1 t' ht') (hlist ht' hbs) hα' hτ')
  | ifThenElse s t₀ t₁ ih₀ ih₁ =>
      intro hn S hb αs αs₁ τs τs₁ hα hτ
      simp only [Ty.noEmptyLifetime] at hn
      simp only [Ty.fullLifetimes] at hb
      obtain ⟨hb₀, hb₁⟩ := hsub hb
      simp only [Ty.substDecl, Ty.mapOptLifetimes, ih₀ hn.1 hb₀ hα hτ, ih₁ hn.2 hb₁ hα hτ]
  | variants U ts V iht ihV =>
      intro hn S hb αs αs₁ τs τs₁ hα hτ
      simp only [Ty.noEmptyLifetime] at hn
      rw [Ty.substDecl_variants, Ty.mapOptLifetimes_variants, Ty.substDecl_variants, List.map_map,
        Variants.map_optMap_map]
      congr 1
      · exact List.map_congr_left (fun t ht => by
          simpa only [Function.comp_apply] using iht t ht (hn.1 t ht)
            (fun x hx => hb (Ty.mem_fullLifetimes_variants.mpr
              (Or.inl (Tys.mem_foldl_fullLifetimes ht hx)))) hα hτ)
      · exact Variants.map_optMap_congr fun υs hυs => List.map_congr_left (fun t ht => by
          simpa only [Function.comp_apply] using ihV υs hυs t ht (hn.2 υs hυs t ht)
            (fun x hx => hb (Ty.mem_fullLifetimes_variants.mpr
              (Or.inr ⟨υs, hυs, t, ht, hx⟩))) hα hτ)

end BorrowCheck.BC

end
