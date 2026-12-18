module

public import BorrowCheck.BL.Spec.ForgHeads

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! A declaration's own judgements read at an instance: its lifetimes read through `declLft` model its lifetime
    context once the instance's arguments satisfy the declared constraints (`models_decl`), and killing a lifetime
    that is dead keeps a world a model (`models_killOpt`). -/

namespace BorrowCheck.BL.Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC
open Worlds (dead)

variable [Adts] {W A : Type} [Worlds W A]

theorem declLft_lftArg (T_d : TypeDecl) (ι : Interp A) (αs : List (Option Lifetime)) (a : Lifetime) :
    declLft T_d (ι.lft none) (αs.map ι.lft) (some a) = ι.lft (T_d.lftArg αs a) := by
  simp only [declLft, TypeDecl.lftIdx, TypeDecl.lftArg, List.findIdx?_map, Function.comp_def]
  cases h : T_d.lifetimes.findIdx? (fun b => decide (b.name = a)) with
  | none => rfl
  | some i =>
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases αs[i]? <;> rfl

theorem models_decl {D : DeclCtx} {Γ : LftCtx} {T : String} {T_d : TypeDecl} (hc : T_d.Consistent)
    {αs : List (Option Lifetime)} {ι : Interp A} {w : W} (hd : D.HasTypeDecl T T_d) (hm : Models ι.lft Γ w)
    (hl : AdtLftForgettable D Γ T αs) :
    Models (declLft T_d (ι.lft none) (αs.map ι.lft)) (T_d.lftCtx hc) w := by
  obtain ⟨T_d', hd', hcs⟩ := AdtLftForgettable.iff.1 hl
  obtain rfl := hd.unique hd'
  have h0 : dead w (ι.lft none) := hm.dead (LftDead.emptyDead rfl)
  have hdead : ∀ {α : Option Lifetime}, LftDead (T_d.lftCtx hc) α →
      dead w (declLft T_d (ι.lft none) (αs.map ι.lft) α) := by
    intro α hα
    rcases hα with ⟨e, hn⟩ | ⟨e⟩
    · rename_i a
      subst e
      rw [declLft_lftArg]
      have : T_d.lftArg αs a = none := by
        simp only [TypeDecl.lftArg]
        rw [List.findIdx?_eq_none_iff.2]
        intro b hb
        refine decide_eq_false fun hbe => hn ?_
        simp only [TypeDecl.lftCtx, TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map]
        exact ⟨b, hb, hbe⟩
      rw [this]; exact h0
    · subst e; exact h0
  refine ⟨fun {α β} hle => ?_, hdead⟩
  induction hle with
  | refl e => subst e; exact fun _ _ h => h
  | @assum a b hab =>
    intro v hv h
    have hc' := hcs ⟨a, b⟩ (by simpa [TypeDecl.lftCtx] using hab)
    rw [declLft_lftArg] at h ⊢
    exact hm.le hc' v hv h
  | trans _ _ ih₁ ih₂ => exact fun v hv h => ih₁ v hv (ih₂ v hv h)
  | deadLe hα => exact fun v hv _ => Worlds.dead_mono hv (hdead hα)

/-- Existential-aware `models_decl`: `declLftExists` models the constructor lifetime context
    `T_d.ctorLftCtx n hc` for EVERY tuple of existential witnesses `γs` (live or dead!). -/
theorem models_declEx {D : DeclCtx} {Γ : LftCtx} {T : String} {T_d : TypeDecl} (hc : T_d.Consistent)
    {n : Nat} {αs : List (Option Lifetime)} {ι : Interp A} {w : W}
    (γs : Fin (T_d.ctor n).exists.length → A)
    (hd : D.HasTypeDecl T T_d) (hm : Models ι.lft Γ w) (hl : AdtLftForgettable D Γ T αs) :
    Models (declLftExists T_d (T_d.ctor n) (ι.lft none) (αs.map ι.lft) γs) (T_d.ctorLftCtx n hc) w := by
  obtain ⟨T_d', hd', hcs⟩ := AdtLftForgettable.iff.1 hl
  obtain rfl := hd.unique hd'
  have h0 : dead w (ι.lft none) := hm.dead (LftDead.emptyDead rfl)
  have hbound : ∀ a ∈ T_d.boundLifetimes,
      declLftExists T_d (T_d.ctor n) (ι.lft none) (αs.map ι.lft) γs (some a) = ι.lft (T_d.lftArg αs a) := by
    intro a ha
    have ha' : a ∈ T_d.lifetimes.map LftBinder.name := by simpa [TypeDecl.boundLifetimes] using ha
    cases e : T_d.lftIdx a with
    | none => exact absurd (List.findIdx?_eq_none_iff.1 e a ha') (by simp)
    | some k =>
      have := declLft_lftArg T_d ι αs a
      simpa [declLftExists, declLft, e] using this
  have hdead : ∀ {α : Option Lifetime}, LftDead (T_d.ctorLftCtx n hc) α →
      dead w (declLftExists T_d (T_d.ctor n) (ι.lft none) (αs.map ι.lft) γs α) := by
    intro α hα
    rcases hα with ⟨e, hn⟩ | ⟨e⟩
    · rename_i a
      subst e
      have hnb : a ∉ T_d.boundLifetimes := fun h => hn (Finset.mem_union_left _ h)
      have hne : a ∉ (T_d.ctor n).exists := fun h => hn (Finset.mem_union_right _ (List.mem_toFinset.2 h))
      have h1 : T_d.lftIdx a = none := List.findIdx?_eq_none_iff.2 fun b hb =>
        decide_eq_false fun he => hnb (by simpa [TypeDecl.boundLifetimes, he] using hb)
      have h2 : (T_d.ctor n).exIdx a = none := List.findIdx?_eq_none_iff.2 fun b hb =>
        decide_eq_false fun he => hne (by simpa [he] using hb)
      simpa [declLftExists, h1, h2] using h0
    · subst e; exact h0
  refine ⟨fun {α β} hle => ?_, hdead⟩
  induction hle with
  | refl e => subst e; exact fun _ _ h => h
  | @assum a b hab =>
    intro v hv h
    have hab' : ⟨a, b⟩ ∈ T_d.lifetimeConstraints := by simpa [TypeDecl.ctorLftCtx] using hab
    have hc' := hcs ⟨a, b⟩ hab'
    have hconsB := hc.2.2.2.1 ⟨a, b⟩ hab'
    rw [hbound a hconsB.1]
    rw [hbound b hconsB.2] at h
    exact hm.le hc' v hv h
  | trans _ _ ih₁ ih₂ => exact fun v hv h => ih₁ v hv (ih₂ v hv h)
  | deadLe hα => exact fun v hv _ => Worlds.dead_mono hv (hdead hα)

end BorrowCheck.BL.Sound
