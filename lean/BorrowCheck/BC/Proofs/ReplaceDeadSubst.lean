/-
  BorrowCheck.BC.Proofs.ReplaceDeadSubst — `replace_dead(Γ, γ, ·)` (`LftCtx.substDead`)
  into the context `Γ.freshBelow γ` of the function-pointer rules, and the commutation of
  a lifetime map with the instantiation of a declared type.

  * `LftLe.replaceDead`: an ordering of `Γ` maps to an ordering of `Γ.freshBelow γ`
    between the replaced lifetimes (a dead lifetime becomes `γ`, below every live one);
  * `LftCtx.substDead_freshBelow_idem`: a replaced lifetime is live in `Γ.freshBelow γ`,
    so a second replacement leaves it unchanged;
  * `Value.substDecl_mapOpt`: mapping the lifetimes of an instantiation is the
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
    (h : LftDead Γ a) : Γ.substDead γ a = some γ := by
  simp [LftCtx.substDead, h]

theorem LftCtx.substDead_of_not_dead {Γ : LftCtx} {γ : Lifetime} {a : Option Lifetime}
    (h : ¬ LftDead Γ a) : Γ.substDead γ a = a := by
  simp [LftCtx.substDead, h]

/-- A replaced lifetime is a live lifetime of `Γ.freshBelow γ`. -/
theorem LftCtx.substDead_live_freshBelow (Γ : LftCtx) (γ : Lifetime) (a : Option Lifetime) :
    ∃ l, Γ.substDead γ a = some l ∧ l ∈ (Γ.freshBelow γ).live := by
  by_cases h : LftDead Γ a
  · exact ⟨γ, LftCtx.substDead_of_dead h, Finset.mem_insert_self _ _⟩
  · rw [LftCtx.substDead_of_not_dead h]
    rcases a with _ | l
    · exact absurd .empty h
    · refine ⟨l, rfl, Finset.mem_insert_of_mem ?_⟩
      by_contra hl
      exact h (.mem hl)

/-- Replacing again, in `Γ.freshBelow γ`, leaves a replaced lifetime unchanged. -/
theorem LftCtx.substDead_freshBelow_idem (Γ : LftCtx) (γ γ₂ : Lifetime) (a : Option Lifetime) :
    (Γ.freshBelow γ).substDead γ₂ (Γ.substDead γ a) = Γ.substDead γ a := by
  obtain ⟨l, hl, hlive⟩ := Γ.substDead_live_freshBelow γ a
  rw [hl]
  refine LftCtx.substDead_of_not_dead fun hd => ?_
  cases hd with
  | mem hn => exact hn hlive

/-- The replaced form of a replaced type is itself. -/
theorem Value.replaceDead_freshBelow_idem (Γ : LftCtx) (γ γ₂ : Lifetime) (τ : Value) :
    (τ.mapOptLifetimes (Γ.substDead γ)).mapOptLifetimes ((Γ.freshBelow γ).substDead γ₂) =
      τ.mapOptLifetimes (Γ.substDead γ) := by
  rw [Value.mapOptLifetimes_comp]
  exact congrArg (fun g => τ.mapOptLifetimes g)
    (funext fun a => Γ.substDead_freshBelow_idem γ γ₂ a)

/-- **Orderings along `replace_dead`.** A dead lifetime becomes `γ`, which lies below every
    live lifetime of `Γ` in `Γ.freshBelow γ` and below itself. -/
theorem LftLe.replaceDead {Γ : LftCtx} {a b : Option Lifetime} (h : LftLe Γ a b) (γ : Lifetime) :
    LftLe (Γ.freshBelow γ) (Γ.substDead γ a) (Γ.substDead γ b) := by
  induction h with
  | refl he => exact .refl (congrArg _ he)
  | @assum x y hc =>
      have hx : ¬ LftDead Γ (some x) := fun hd => by
        cases hd with | mem hn => exact hn (Γ.liveValid _ hc).1
      have hy : ¬ LftDead Γ (some y) := fun hd => by
        cases hd with | mem hn => exact hn (Γ.liveValid _ hc).2
      rw [LftCtx.substDead_of_not_dead hx, LftCtx.substDead_of_not_dead hy]
      exact .assum (Finset.mem_union_left _ hc)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | @deadLe x y hd =>
      rw [LftCtx.substDead_of_dead hd]
      by_cases hy : LftDead Γ y
      · rw [LftCtx.substDead_of_dead hy]
        exact .refl rfl
      · rw [LftCtx.substDead_of_not_dead hy]
        rcases y with _ | l
        · exact absurd .empty hy
        · have hl : l ∈ Γ.live := by
            by_contra hl
            exact hy (.mem hl)
          exact .assum (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l, hl, rfl⟩))

/-- Variance comparisons along `replace_dead`. -/
theorem LftComp.replaceDead {Γ : LftCtx} {p : Variance} {a b : Option Lifetime}
    (h : LftComp Γ p a b) (γ : Lifetime) :
    LftComp (Γ.freshBelow γ) p (Γ.substDead γ a) (Γ.substDead γ b) := by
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
    {τs τs₁ : List Value}
    (hτ : ∀ a, ((T_d.tyArg τs a).getD (.var a)).mapOptLifetimes g = (T₁.tyArg τs₁ a).getD (.var a)) :
    ∀ a, ((T_d.tyArg (τs.map (Value.shiftLft 0)) a).getD (.var a)).mapOptLifetimes g =
      (T₁.tyArg (τs₁.map (Value.shiftLft 0)) a).getD (.var a) := by
  intro a
  have h := hτ a
  rw [TypeDecl.tyArg_map_ext, TypeDecl.tyArg_map_ext]
  cases h₀ : T_d.tyArg τs a with
  | none =>
      cases h₁ : T₁.tyArg τs₁ a with
      | none => simp [Value.mapOptLifetimes]
      | some v =>
          rw [h₀, h₁] at h
          simp only [Option.getD_none, Option.getD_some, Value.mapOptLifetimes] at h
          subst h
          simp [Value.shiftLft, Value.mapOptLifetimes]
  | some u =>
      cases h₁ : T₁.tyArg τs₁ a with
      | none =>
          rw [h₀, h₁] at h
          simp only [Option.getD_none, Option.getD_some] at h
          simp only [Option.map_some, Option.map_none, Option.getD_some, Option.getD_none,
            Value.mapOptLifetimes_shiftLft, h]
          simp [Value.shiftLft]
      | some v =>
          rw [h₀, h₁] at h
          simp only [Option.getD_some] at h
          simp only [Option.map_some, Option.getD_some, Value.mapOptLifetimes_shiftLft, h]

/-- **Instantiation commutes with lifetime maps** (proof-only). Mapping the lifetimes of
    `σ(τ)` by `g` is the instantiation of `τ` at the mapped arguments, possibly through
    another declaration `T₁`: the lifetime arguments agree at the free lifetimes of `τ` up to
    `g`, the type arguments up to `g` (`τ` has no `∅`, which `g` might rewrite while
    instantiation keeps it). -/
theorem Value.substDecl_mapOpt {T_d T₁ : TypeDecl} (g : Option Lifetime → Option Lifetime) :
    ∀ τ : Value, τ.noEmptyLifetime → ∀ {S : Finset Lifetime}, τ.allLifetimes ⊆ S →
      ∀ {αs αs₁ : List (Option LftVar)} {τs τs₁ : List Value},
      (∀ x ∈ S, LftVar.mapFree g (T_d.lftArg αs x) = T₁.lftArg αs₁ x) →
      (∀ a, ((T_d.tyArg τs a).getD (.var a)).mapOptLifetimes g = (T₁.tyArg τs₁ a).getD (.var a)) →
      (τ.substDecl T_d αs τs).mapOptLifetimes g = τ.substDecl T₁ αs₁ τs₁ := by
  have hsub : ∀ {s t S : Finset Lifetime}, s ∪ t ⊆ S → s ⊆ S ∧ t ⊆ S := fun h =>
    ⟨fun x hx => h (Finset.mem_union_left _ hx), fun x hx => h (Finset.mem_union_right _ hx)⟩
  have hlist : ∀ {ts : List Value} {t : Value} {S : Finset Lifetime}, t ∈ ts →
      ts.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ ⊆ S → t.allLifetimes ⊆ S :=
    fun hm h x hx => h (Values.mem_foldl_allLifetimes hm hx)
  intro τ
  induction τ using Value.induct with
  | lit | symbolic => intros; simp [Value.mapOptLifetimes, Value.substDecl]
  | var a => intro _ _ _ _ _ _ _ _ hτ; simp only [Value.substDecl]; exact hτ a
  | tuple ts ih =>
      intro hn S hb αs αs₁ τs τs₁ hα hτ
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.allLifetimes] at hb
      simp only [Value.substDecl, Value.mapOptLifetimes, List.map_map]
      congr 1
      exact List.map_congr_left (fun t ht => by
        simpa only [Function.comp_apply] using ih t ht (hn t ht) (hlist ht hb) hα hτ)
  | mutBorrow α p c ihp ihc =>
      intro hn S hb αs αs₁ τs τs₁ hα hτ
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.allLifetimes] at hb
      obtain ⟨hb₁, hbc⟩ := hsub hb
      obtain ⟨hbα, hbp⟩ := hsub hb₁
      simp only [Value.substDecl, Value.mapOptLifetimes, ihp hn.2.1 hbp hα hτ,
        ihc hn.2.2 hbc hα hτ, LftVar.mapFree_substLftVar hα α hn.1 hbα]
  | shrBorrow α t ih | mutLoan α t ih | shrLoan α t ih =>
      intro hn S hb αs αs₁ τs τs₁ hα hτ
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.allLifetimes] at hb
      obtain ⟨hbα, hbt⟩ := hsub hb
      simp only [Value.substDecl, Value.mapOptLifetimes, ih hn.2 hbt hα hτ,
        LftVar.mapFree_substLftVar hα α hn.1 hbα]
  | resBorrow α p β f ihp ihf =>
      intro hn S hb αs αs₁ τs τs₁ hα hτ
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.allLifetimes] at hb
      obtain ⟨hb₁, hbf⟩ := hsub hb
      obtain ⟨hb₂, hbβ⟩ := hsub hb₁
      obtain ⟨hbα, hbp⟩ := hsub hb₂
      simp only [Value.substDecl, Value.mapOptLifetimes, ihp hn.2.2.1 hbp hα hτ,
        ihf hn.2.2.2 hbf hα hτ, LftVar.mapFree_substLftVar hα α hn.1 hbα,
        LftVar.mapFree_substLftVar hα β hn.2.1 hbβ]
  | resLoan α p c β f ihp ihc ihf =>
      intro hn S hb αs αs₁ τs τs₁ hα hτ
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.allLifetimes] at hb
      obtain ⟨hb₁, hbf⟩ := hsub hb
      obtain ⟨hb₂, hbβ⟩ := hsub hb₁
      obtain ⟨hb₃, hbc⟩ := hsub hb₂
      obtain ⟨hbα, hbp⟩ := hsub hb₃
      simp only [Value.substDecl, Value.mapOptLifetimes, ihp hn.2.2.1 hbp hα hτ,
        ihc hn.2.2.2.1 hbc hα hτ, ihf hn.2.2.2.2 hbf hα hτ,
        LftVar.mapFree_substLftVar hα α hn.1 hbα, LftVar.mapFree_substLftVar hα β hn.2.1 hbβ]
  | box t ih | bot t ih =>
      intro hn S hb αs αs₁ τs τs₁ hα hτ
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.allLifetimes] at hb
      simp only [Value.substDecl, Value.mapOptLifetimes, ih hn hb hα hτ]
  | adt U βs ts ih =>
      intro hn S hb αs αs₁ τs τs₁ hα hτ
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.allLifetimes] at hb
      obtain ⟨hbβ, hbt⟩ := hsub hb
      simp only [Value.substDecl, Value.mapOptLifetimes, List.map_map]
      congr 1
      · refine List.map_congr_left (fun β hβ => ?_)
        refine LftVar.mapFree_substLftVar hα β (hn.1 β hβ) (fun x hx => hbβ ?_)
        simp only [List.mem_toFinset, List.mem_flatMap]
        exact ⟨β, hβ, by simpa [LftVar.freeLifetimes] using hx⟩
      · exact List.map_congr_left (fun t ht => by
          simpa only [Function.comp_apply] using ih t ht (hn.2 t ht) (hlist ht hbt) hα hτ)
  | cons U n ts us iht ihu =>
      intro hn S hb αs αs₁ τs τs₁ hα hτ
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.allLifetimes] at hb
      obtain ⟨hbt, hbu⟩ := hsub hb
      simp only [Value.substDecl, Value.mapOptLifetimes, List.map_map]
      congr 1
      · exact List.map_congr_left (fun t ht => by
          simpa only [Function.comp_apply] using iht t ht (hn.1 t ht) (hlist ht hbt) hα hτ)
      · exact List.map_congr_left (fun t ht => by
          simpa only [Function.comp_apply] using ihu t ht (hn.2 t ht) (hlist ht hbu) hα hτ)
  | fnPtr n C ts t ihs ih =>
      intro hn S hb αs αs₁ τs τs₁ hα hτ
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.allLifetimes] at hb
      obtain ⟨hb₁, hbt⟩ := hsub hb
      obtain ⟨hbC, hbs⟩ := hsub hb₁
      have hα' := lftArg_shift_mapFree hα
      have hτ' := tyArg_shift_mapOpt hτ
      simp only [Value.substDecl, Value.mapOptLifetimes, ih hn.2.2 hbt hα' hτ']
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
      simp only [Value.noEmptyLifetime] at hn
      simp only [Value.allLifetimes] at hb
      obtain ⟨hb₀, hb₁⟩ := hsub hb
      simp only [Value.substDecl, Value.mapOptLifetimes, ih₀ hn.1 hb₀ hα hτ, ih₁ hn.2 hb₁ hα hτ]

/- Moved from `FnPtrOpen.lean`. -/

/-! ### The lifetimes of a type after the replacement of the dead lifetimes -/

/-- A lifetime `x` reached by a lifetime map only from `x` itself does not occur
    after the map when it does not occur before (layout annotations included).
    (BC copy of `LLBCA.not_mem_allLifetimes_mapOpt`.) -/
theorem Value.not_mem_allLifetimes_mapOpt {g : Option Lifetime → Option Lifetime}
    {x : Lifetime} (hg : ∀ o, g o = some x → o = some x) (τ : Value)
    (h : x ∉ τ.allLifetimes) : x ∉ (τ.mapOptLifetimes g).allLifetimes := by
  have hv : ∀ a : Option LftVar, x ∉ LftVar.freeLifetimes a →
      x ∉ LftVar.freeLifetimes (LftVar.mapFree g a) := by
    intro a ha hm
    rcases a with _ | (b | b)
    · simp only [LftVar.mapFree] at hm
      cases hgo : g none with
      | none =>
          rw [hgo] at hm
          simp [LftVar.ofOpt, LftVar.freeLifetimes, LftVar.toFree?] at hm
      | some y =>
          rw [hgo] at hm
          simp [LftVar.ofOpt, LftVar.freeLifetimes, LftVar.toFree?] at hm
          subst hm
          cases hg none hgo
    · simp only [LftVar.mapFree] at hm
      cases hgo : g (some b) with
      | none =>
          rw [hgo] at hm
          simp [LftVar.ofOpt, LftVar.freeLifetimes, LftVar.toFree?] at hm
      | some y =>
          rw [hgo] at hm
          simp [LftVar.ofOpt, LftVar.freeLifetimes, LftVar.toFree?] at hm
          subst hm
          have := hg _ hgo
          simp only [Option.some.injEq] at this
          subst this
          exact ha (by simp [LftVar.freeLifetimes, LftVar.toFree?])
    · simp [LftVar.mapFree, LftVar.freeLifetimes, LftVar.toFree?] at hm
  have hC : ∀ C : List LftVarConstraint, x ∉ LftVarConstraint.lifetimes C →
      x ∉ LftVarConstraint.lifetimes (LftVarConstraint.mapFree g C) := by
    intro C hC hm
    obtain ⟨c, hc, hm⟩ := LftVarConstraint.mem_lifetimes_iff.mp hm
    simp only [LftVarConstraint.mapFree, List.mem_map] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := hc
    rcases hm with hm | hm
    · exact hv c₀.shorter (fun h' => hC (LftVarConstraint.mem_lifetimes_iff.mpr
        ⟨c₀, hc₀, Or.inl h'⟩)) hm
    · exact hv c₀.longer (fun h' => hC (LftVarConstraint.mem_lifetimes_iff.mpr
        ⟨c₀, hc₀, Or.inr h'⟩)) hm
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, x ∉ τ.allLifetimes →
      x ∉ (τ.mapOptLifetimes g).allLifetimes) →
      x ∉ τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ →
      x ∉ (τs.map (Value.mapOptLifetimes g)).foldl
        (fun acc τ => acc ∪ τ.allLifetimes) ∅ := by
    intro τs ih h hx
    obtain ⟨τ, hτ, hxτ⟩ := (Values.mem_foldl_allLifetimes_iff.mp hx).resolve_left
      (Finset.notMem_empty x)
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact ih τ₀ hτ₀ (fun h' => h (Values.mem_foldl_allLifetimes_iff.mpr
      (Or.inr ⟨τ₀, hτ₀, h'⟩))) hxτ
  induction τ using Value.induct with
  | lit | var | symbolic => simp [Value.mapOptLifetimes, Value.allLifetimes]
  | tuple τs ih =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes] at h ⊢; exact hlist τs ih h
  | mutBorrow α p c ihp ihc =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨⟨hv α h.1.1, ihp h.1.2⟩, ihc h.2⟩
  | shrBorrow α τ ih =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨hv α h.1, ih h.2⟩
  | mutLoan α τ ih =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨hv α h.1, ih h.2⟩
  | shrLoan α τ ih =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨hv α h.1, ih h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨⟨⟨⟨hv α h.1.1.1.1, ihp h.1.1.1.2⟩, ihc h.1.1.2⟩, hv β h.1.2⟩, ihf h.2⟩
  | resBorrow α p β f ihp ihf =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨⟨⟨hv α h.1.1.1, ihp h.1.1.2⟩, hv β h.1.2⟩, ihf h.2⟩
  | box τ ih =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes] at h ⊢; exact ih h
  | bot τ ih =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes] at h ⊢; exact ih h
  | adt T αs τs ih =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      refine ⟨fun hm => ?_, hlist τs ih h.2⟩
      simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map] at hm
      obtain ⟨_, ⟨a, ha, rfl⟩, hm⟩ := hm
      refine hv a (fun h' => h.1 ?_) (by simpa [LftVar.freeLifetimes] using hm)
      simp only [List.mem_toFinset, List.mem_flatMap]
      exact ⟨a, ha, by simpa [LftVar.freeLifetimes] using h'⟩
  | cons T n τs υs ihτ ihυ =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨hlist τs ihτ h.1, hlist υs ihυ h.2⟩
  | fnPtr n C τs τ ihs ih =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨⟨hC C h.1.1, hlist τs ihs h.1.2⟩, ih h.2⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.mapOptLifetimes, Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩

/-- `replace_dead(Γ, γ, ·)` only reaches a lifetime other than `γ` from itself. -/
theorem LftCtx.substDead_eq_some {Γ : LftCtx} {γ x : Lifetime} {o : Option Lifetime}
    (h : Γ.substDead γ o = some x) (hx : x ≠ γ) : o = some x := by
  unfold LftCtx.substDead at h
  split_ifs at h with hd
  · exact absurd (Option.some.inj h).symm hx
  · exact h

/-- The replacement of the dead lifetimes only adds `γ`. -/
theorem Value.allLifetimes_mapOpt_substDead_subset (Γ : LftCtx) (γ : Lifetime) (v : Value) :
    (v.mapOptLifetimes (Γ.substDead γ)).allLifetimes ⊆ insert γ v.allLifetimes := by
  intro x hx
  by_cases hxγ : x = γ
  · exact Finset.mem_insert.mpr (Or.inl hxγ)
  · refine Finset.mem_insert_of_mem (by_contra fun h => ?_)
    exact Value.not_mem_allLifetimes_mapOpt (fun _ ho => LftCtx.substDead_eq_some ho hxγ) v h hx

end BorrowCheck.BC

end
