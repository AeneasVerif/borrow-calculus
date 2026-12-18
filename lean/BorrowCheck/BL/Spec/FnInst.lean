module

public import BorrowCheck.BL.Spec.FnCodes
public import BorrowCheck.BC.Proofs.Substitution

@[expose] public section

set_option linter.unusedSectionVars false

/-! The instantiation of a `.fnptr`-mode derivation at the codes of its type variables: a synthetic declaration binds
    the context's names (instantiated at themselves) and the variables (instantiated at the codes), and BC's
    `SubtypeM.substDeclFn` transports the derivation; it reads no mark of the variables, only the well-formedness of
    the codes. -/

namespace BorrowCheck.BC

/-- The declaration binding the names `ns` and the variables `vs`. -/
def instDecl (ns : List Lifetime) (vs : List String) : TypeDecl where
  name := ""
  lifetimes := ns.map fun n => ⟨n, .covariant⟩
  typeVars := vs.map fun a => ⟨a, .covariant⟩
  constructors := []
  lifetimeConstraints := []
  forget := []
  call := []
  move := none
  copy := none

theorem LftLe.eq_or_dead {Γ : LftCtx} : ∀ {α β : Option Lifetime}, LftLe Γ α β →
    (∀ b, β = some b → b ∉ Γ.live) → α = β ∨ LftDead Γ α
  | _, _, .refl, _ => .inl rfl
  | _, _, .assum hc, hβ => absurd (Γ.liveValid _ hc).2 (hβ _ rfl)
  | _, _, @LftLe.trans _ _ γ _ h₁ h₂, hβ => by
    rcases LftLe.eq_or_dead h₂ hβ with rfl | hd
    · exact LftLe.eq_or_dead h₁ hβ
    · have hγ : ∀ b, γ = some b → b ∉ Γ.live := fun b e' => by
        cases hd with
        | dead e hx => rw [e] at e'; cases e'; exact hx
        | emptyDead e => rw [e] at e'; cases e'
      rcases LftLe.eq_or_dead h₁ hγ with rfl | hd'
      · exact .inr hd
      · exact .inr hd'
  | _, _, .deadLe h, _ => .inr h

theorem instDecl_lftArg (ns : List Lifetime) (vs : List String) (α : Lifetime) :
    (instDecl ns vs).lftArg (ns.map some) α = if α ∈ ns then some α else none := by
  unfold TypeDecl.lftArg instDecl
  split
  · rename_i i hi
    obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hi
    simp only [List.length_map] at hlt
    simp only [List.getElem_map, decide_eq_true_eq] at hp
    rw [ite_eq_left (hp ▸ List.getElem_mem hlt), List.getElem?_map, List.getElem?_eq_getElem hlt]
    simp [hp]
  · rename_i hn
    rw [ite_eq_right]
    intro hm
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hm
    have := List.findIdx?_eq_none_iff.1 hn ⟨ns[i], .covariant⟩ (List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩)
    simp [e] at this

/-- The synthetic declaration's lifetimes are the identity on the names of `Γ`. -/
theorem instDecl_lftSubstOk {Γ : LftCtx} {ns : List Lifetime} {vs : List String} (hns : ∀ x ∈ Γ.live, x ∈ ns) :
    LftSubstOk (instDecl ns vs) (ns.map some) Γ Γ := by
  have hg : ∀ α : Option Lifetime, (∀ x, α = some x → x ∈ ns) → α.bind ((instDecl ns vs).lftArg (ns.map some)) = α :=
    fun α h => by
      rcases α with _ | x
      · rfl
      · simp [instDecl_lftArg, h x rfl]
  have hout : ∀ x, x ∉ ns → (some x).bind ((instDecl ns vs).lftArg (ns.map some)) = none := fun x h => by
    simp [instDecl_lftArg, h]
  have hdead : ∀ {α}, LftDead Γ α → LftDead Γ (α.bind ((instDecl ns vs).lftArg (ns.map some))) := fun {α} hα => by
    rcases α with _ | x
    · exact hα
    · by_cases hx : x ∈ ns
      · rw [hg _ fun y e => by cases e; exact hx]; exact hα
      · rw [hout x hx]; exact .emptyDead rfl
  refine ⟨fun {α β} h => ?_, hdead⟩
  by_cases hα : ∀ x, α = some x → x ∈ ns
  · by_cases hβ : ∀ x, β = some x → x ∈ ns
    · rw [hg α hα, hg β hβ]; exact h
    · push Not at hβ
      obtain ⟨y, rfl, hy⟩ := hβ
      rcases LftLe.eq_or_dead h (fun b e hb => by cases e; exact hy (hns _ hb)) with rfl | hd
      · exact absurd (hα y rfl) hy
      · exact .deadLe (hdead hd)
  · push Not at hα
    obtain ⟨x, rfl, hx⟩ := hα
    rw [hout x hx]
    exact .deadLe (.emptyDead rfl)

/-- **A `.fnptr` derivation instantiated at codes.** The context's names stay (they are bound to themselves), the
    variables become the codes; only the codes' well-formedness is asked. -/
theorem SubtypeM.instCodes {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {τ τ' : Ty}
    (h : SubtypeM D Δ Γ Α .fnptr τ τ') (hτ : τ.WellFormedLayout D Δ) (hτ' : τ'.WellFormedLayout D Δ)
    {ns : List Lifetime} (hns : ∀ x ∈ Γ.live, x ∈ ns) {vs : List String} {θs : List Ty}
    (hlen : vs.length ≤ θs.length) (hθ : ∀ θ ∈ θs, θ.WellFormed D TyVarCtx.empty)
    (hvs : ∀ a ∈ Δ.names, a ∈ vs) :
    SubtypeM D TyVarCtx.empty Γ ∅ .fnptr (τ.subst ((instDecl ns vs).substParams (ns.map some) θs))
      (τ'.subst ((instDecl ns vs).substParams (ns.map some) θs)) := by
  rw [Ty.subst_substParams, Ty.subst_substParams]
  refine SubtypeM.substDeclFn hD h rfl _ _ _ Γ ⟨instDecl_lftSubstOk hns, by simpa [instDecl] using hlen, hθ,
    fun a ha => .inl ?_⟩ hτ hτ'
  simp [instDecl, TypeDecl.boundTypeVars, hvs a ha]

end BorrowCheck.BC
