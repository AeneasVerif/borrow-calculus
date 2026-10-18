module

public import BorrowCheck.LLBCA.EnlargeCyclicSets

@[expose] public section

/-! # Generic facts about `EnlargeCyclicSets`

`Γ ⊢ Ω ≈_cyclic Ω'` is the reflexive-transitive closure of the direct rules
EnlargeCyclicSets-Mutable and EnlargeCyclicSets-Reserved. Each direct step is two
writes; the lemmas below lift per-step facts to the closure. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem EnlargeCyclicSets.refl {Γ : BC.LftCtx} {Ω : Env} : EnlargeCyclicSets Γ Ω Ω :=
  Relation.ReflTransGen.refl

theorem EnlargeCyclicSets.single {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : DirectEnlargeCyclicSets Γ Ω Ω') : EnlargeCyclicSets Γ Ω Ω' :=
  Relation.ReflTransGen.single h

theorem EnlargeCyclicSets.trans {Γ : BC.LftCtx} {Ω₁ Ω₂ Ω₃ : Env}
    (h₁ : EnlargeCyclicSets Γ Ω₁ Ω₂) (h₂ : EnlargeCyclicSets Γ Ω₂ Ω₃) :
    EnlargeCyclicSets Γ Ω₁ Ω₃ :=
  Relation.ReflTransGen.trans h₁ h₂

theorem EnlargeCyclicSets.tail {Γ : BC.LftCtx} {Ω₁ Ω₂ Ω₃ : Env}
    (h₁ : EnlargeCyclicSets Γ Ω₁ Ω₂) (h₂ : DirectEnlargeCyclicSets Γ Ω₂ Ω₃) :
    EnlargeCyclicSets Γ Ω₁ Ω₃ :=
  Relation.ReflTransGen.tail h₁ h₂

/-- Any reflexive and transitive relation containing the direct steps contains the
    closure. -/
theorem EnlargeCyclicSets.lift {Γ : BC.LftCtx} {R : Env → Env → Prop}
    (hrefl : ∀ Ω, R Ω Ω)
    (htrans : ∀ {Ω₁ Ω₂ Ω₃}, R Ω₁ Ω₂ → R Ω₂ Ω₃ → R Ω₁ Ω₃)
    (hstep : ∀ {Ω Ω'}, DirectEnlargeCyclicSets Γ Ω Ω' → R Ω Ω')
    {Ω Ω' : Env} (h : EnlargeCyclicSets Γ Ω Ω') : R Ω Ω' := by
  induction h with
  | refl => exact hrefl _
  | tail _ hd ih => exact htrans ih (hstep hd)

/-- A property preserved by every direct step is preserved by the closure. -/
theorem EnlargeCyclicSets.preserve {Γ : BC.LftCtx} {P : Env → Prop}
    (hstep : ∀ {Ω Ω'}, DirectEnlargeCyclicSets Γ Ω Ω' → P Ω → P Ω')
    {Ω Ω' : Env} (h : EnlargeCyclicSets Γ Ω Ω') (hP : P Ω) : P Ω' :=
  EnlargeCyclicSets.lift (R := fun Ω Ω' => P Ω → P Ω') (fun _ h => h)
    (fun h₁ h₂ hP => h₂ (h₁ hP)) hstep h hP

/-- A direct step is two writes. -/
theorem DirectEnlargeCyclicSets.writes {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : DirectEnlargeCyclicSets Γ Ω Ω') :
    ∃ (π₁ π₂ : Path) (v₁ v₂ : Value) (Ω₁ : Env),
      EnvWrite Ω π₁ v₁ Ω₁ ∧ EnvWrite Ω₁ π₂ v₂ Ω' := by
  cases h with
  | mutable _ _ _ _ hw₁ hw₂ => exact ⟨_, _, _, _, _, hw₁, hw₂⟩
  | reserved _ _ _ _ hw₁ hw₂ => exact ⟨_, _, _, _, _, hw₁, hw₂⟩

end BorrowCheck.LLBCA

end
