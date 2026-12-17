module

public import BorrowCheck.BL.Spec.ForgHeads

@[expose] public section

set_option linter.unusedSectionVars false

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

end BorrowCheck.BL.Sound
