module

public import BorrowCheck.BC.Proofs.Tactics.LftDecide
public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.Proofs.AllValid
public import BorrowCheck.BC.Proofs.Lifetime
public import BorrowCheck.Tactics.Termination

@[expose] public section

/-!
# Validity of the lifetimes of an environment, by computation

`Env.allValidB` checks that every lifetime of an environment is `∅` or a
free lifetime live in the lifetime context, without function pointers; its
soundness gives `Env.AllValidLifetimes`, so that the tactics close this
premise of the reorganizations in one kernel evaluation.
-/

namespace BorrowCheck.BC.Tactics

open BorrowCheck.BC

/-- An optional lifetime of a type which is `∅` or a free lifetime live in
    `Γ`. -/
def lftValidB (Γ : LftCtx) : Option LftVar → Bool
  | none => true
  | some (.free a) => decide (a ∈ Γ.live)
  | some (.bound _) => false

mutual

/-- `τ` has only lifetimes `∅` or live in `Γ`, and no function pointer
    (`Ty.allValidB_sound`). -/
def Ty.allValidB (Γ : LftCtx) : Ty → Bool
  | .lit _ => true
  | .var _ => true
  | .tuple τs => Ty.allValidListB Γ τs
  | .mutBorrow α τ_p τ_c => lftValidB Γ α && Ty.allValidB Γ τ_p && Ty.allValidB Γ τ_c
  | .shrBorrow α τ => lftValidB Γ α && Ty.allValidB Γ τ
  | .mutLoan α τ => lftValidB Γ α && Ty.allValidB Γ τ
  | .shrLoan α τ => lftValidB Γ α && Ty.allValidB Γ τ
  | .resBorrow α τ_p β τ_f =>
    lftValidB Γ α && lftValidB Γ β && Ty.allValidB Γ τ_p && Ty.allValidB Γ τ_f
  | .resLoan α τ_p τ_c β τ_f =>
    lftValidB Γ α && lftValidB Γ β && Ty.allValidB Γ τ_p && Ty.allValidB Γ τ_c &&
      Ty.allValidB Γ τ_f
  | .box τ => Ty.allValidB Γ τ
  | .adt _ αs τs => αs.all (lftValidB Γ) && Ty.allValidListB Γ τs
  | .cons _ _ _ υs => Ty.allValidListB Γ υs
  | .bot _ => true
  | .fnPtr .. => false
  | .symbolic .. => true
  | .ifThenElse _ τ₀ τ₁ => Ty.allValidB Γ τ₀ && Ty.allValidB Γ τ₁
  | .variants .. => false

/-- `Ty.allValidB` on every element of a list. -/
def Ty.allValidListB (Γ : LftCtx) : List Ty → Bool
  | [] => true
  | τ :: τs => Ty.allValidB Γ τ && Ty.allValidListB Γ τs

end

/-- `Ty.allValidB` on the values of the bindings `bs`. -/
def Env.allValidB (Γ : LftCtx) : List (String × Ty) → Bool
  | [] => true
  | (_, τ) :: bs => Ty.allValidB Γ τ && Env.allValidB Γ bs

theorem lftValidB_sound {Γ : LftCtx} {α : Option LftVar} (h : lftValidB Γ α = true) :
    ∃ a : Option Lifetime, α = (a : Option LftVar) ∧ LftValid Γ a := by
  match α, h with
  | none, _ => exact ⟨none, rfl, LftValid_none⟩
  | some (.free a), h =>
    exact ⟨some a, rfl, LftValid_some.mpr (by simpa [lftValidB, LftLive] using h)⟩

theorem Ty.allValidListB_iff {Γ : LftCtx} :
    ∀ {τs : List Ty}, Ty.allValidListB Γ τs = true ↔
      ∀ i (hi : i < τs.length), Ty.allValidB Γ τs[i] = true
  | [] => by simp [Ty.allValidListB]
  | τ :: τs => by
    rw [Ty.allValidListB, Bool.and_eq_true, Ty.allValidListB_iff]
    constructor
    · rintro ⟨h, hs⟩ i hi
      cases i with
      | zero => exact h
      | succ i => exact hs i (by simpa using hi)
    · intro h
      exact ⟨h 0 (by simp), fun i hi => h (i + 1) (by simpa using hi)⟩

theorem Ty.allValidB_sound {Γ : LftCtx} :
    ∀ (τ : Ty), Ty.allValidB Γ τ = true → Ty.ValidLifetimes Γ τ
  | .lit _, _ => .lit rfl
  | .var _, _ => .var rfl
  | .tuple τs, h => by
    rw [Ty.allValidB, Ty.allValidListB_iff] at h
    exact .tuple rfl (fun i hi => Ty.allValidB_sound τs[i] (h i hi))
  | .mutBorrow α τ_p τ_c, h => by
    simp only [Ty.allValidB, Bool.and_eq_true] at h
    obtain ⟨⟨hα, hp⟩, hc⟩ := h
    obtain ⟨a, rfl, ha⟩ := lftValidB_sound hα
    exact .mutBorrow rfl ha (Ty.allValidB_sound τ_p hp) (Ty.allValidB_sound τ_c hc)
  | .shrBorrow α τ, h => by
    simp only [Ty.allValidB, Bool.and_eq_true] at h
    obtain ⟨hα, h⟩ := h
    obtain ⟨a, rfl, ha⟩ := lftValidB_sound hα
    exact .shrBorrow rfl ha (Ty.allValidB_sound τ h)
  | .mutLoan α τ, h => by
    simp only [Ty.allValidB, Bool.and_eq_true] at h
    obtain ⟨hα, h⟩ := h
    obtain ⟨a, rfl, ha⟩ := lftValidB_sound hα
    exact .mutLoan rfl ha (Ty.allValidB_sound τ h)
  | .shrLoan α τ, h => by
    simp only [Ty.allValidB, Bool.and_eq_true] at h
    obtain ⟨hα, h⟩ := h
    obtain ⟨a, rfl, ha⟩ := lftValidB_sound hα
    exact .shrLoan rfl ha (Ty.allValidB_sound τ h)
  | .resBorrow α τ_p β τ_f, h => by
    simp only [Ty.allValidB, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hα, hβ⟩, hp⟩, hf⟩ := h
    obtain ⟨a, rfl, ha⟩ := lftValidB_sound hα
    obtain ⟨b, rfl, hb⟩ := lftValidB_sound hβ
    exact .resBorrow rfl ha hb (Ty.allValidB_sound τ_p hp) (Ty.allValidB_sound τ_f hf)
  | .resLoan α τ_p τ_c β τ_f, h => by
    simp only [Ty.allValidB, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hα, hβ⟩, hp⟩, hc⟩, hf⟩ := h
    obtain ⟨a, rfl, ha⟩ := lftValidB_sound hα
    obtain ⟨b, rfl, hb⟩ := lftValidB_sound hβ
    exact .resLoan rfl ha hb (Ty.allValidB_sound τ_p hp) (Ty.allValidB_sound τ_c hc)
      (Ty.allValidB_sound τ_f hf)
  | .box τ, h => by
    rw [Ty.allValidB] at h
    exact .box rfl (Ty.allValidB_sound τ h)
  | .adt T αs τs, h => by
    simp only [Ty.allValidB, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨hαs, hτs⟩ := h
    rw [Ty.allValidListB_iff] at hτs
    have hfree : αs = (αs.map LftVar.toFree?).map LftVar.ofOpt := by
      rw [List.map_map]
      conv => lhs; rw [← List.map_id αs]
      apply List.map_congr_left
      intro α hα
      obtain ⟨a, rfl, _⟩ := lftValidB_sound (hαs α hα)
      cases a with
      | none => rfl
      | some a => rfl
    rw [hfree]
    refine .adt rfl (fun i hi => ?_) (fun j hj => Ty.allValidB_sound τs[j] (hτs j hj))
    rw [List.length_map] at hi
    obtain ⟨a, ha, hlive⟩ := lftValidB_sound (hαs αs[i] (List.getElem_mem hi))
    rw [List.getElem_map, ha]
    cases a with
    | none => exact LftValid_none
    | some a => exact hlive
  | .cons T n τs υs, h => by
    rw [Ty.allValidB, Ty.allValidListB_iff] at h
    exact .cons rfl (fun k hk => Ty.allValidB_sound υs[k] (h k hk))
  | .bot _, _ => .bot rfl
  | .symbolic _ _, _ => .symbolic rfl
  | .ifThenElse _ τ₀ τ₁, h => by
    simp only [Ty.allValidB, Bool.and_eq_true] at h
    exact .ifThenElse rfl (Ty.allValidB_sound τ₀ h.1) (Ty.allValidB_sound τ₁ h.2)
  | .variants .., h => absurd h (by simp [Ty.allValidB])
decreasing_by
  all_goals remove_invImage_assumptions
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem (List.getElem_mem (by assumption)); omega)

theorem Env.allValidB_sound {Γ : LftCtx} :
    ∀ {bs : List (String × Ty)}, Env.allValidB Γ bs = true →
      ∀ p ∈ bs, Ty.ValidLifetimes Γ p.2
  | [], _ => by simp
  | (_, τ) :: bs, h => by
    rw [Env.allValidB, Bool.and_eq_true] at h
    intro p hp
    rcases List.mem_cons.mp hp with hp | hp
    · subst hp
      exact Ty.allValidB_sound τ h.1
    · exact Env.allValidB_sound h.2 p hp

theorem Env.allValidLifetimes_of_allValidB {Γ : LftCtx} {Ω : Env}
    (h : Env.allValidB Γ Ω.bindings = true) : Env.ValidLifetimes Γ Ω :=
  fun x τ hp => Env.allValidB_sound h (x, τ) hp

end BorrowCheck.BC.Tactics
