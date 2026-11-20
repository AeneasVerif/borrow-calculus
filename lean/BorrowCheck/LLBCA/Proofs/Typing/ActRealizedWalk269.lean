module

public import BorrowCheck.LLBCA.Proofs.Typing.ActRealizedDefs269
public import BorrowCheck.BC.Proofs.ReplaceBot

/-!
# Walks along structural paths, and the node fact of the content rewrites (round m269A)

`reports/bc3-wA-m269.md`. The content-rewriting steps below an activated node (WRAP-V,
`Env.ExitWrapVStep`; W-DR, `Env.ExitWrapDRStepAct`) replace a node of the content at a structural
path by a wrapper. This file proves, at the type level, that the node fact (`TyRef0_m257I` of the
content's view against the stored type) is kept by the self-typed and exact-image writes of their
producers `Env.ExitWrapVStep.of_top`, `.of_in`, `Env.ExitWrapDRStepAct.of_arlCrossing`,
`.of_arbDirect`:

* `RWalk_m257I.structAt_iff_m269A`: a walk through a structural path is a walk of the node there;
* `RWalk_m257I.replaceAt_m269A`: a walk of a structural replacement is a walk of the new node or
  of the original type;
* `TyRef0_m257I.wrapTop_m269A` (R-WV-TOP), `TyRef0_m257I.replaceIn_m269A` (WRAP-V-IN, the stored
  type has `⌊ρ mut τ'⌋` at the path), `TyRef0_m257I.replaceImage_m269A` (W-DR at the stored image,
  a mutable borrow).
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck

/-- The type path of a BC structural path. -/
def BC.PathElems.toRSteps_m269A : BC.PathElems → List RStep_m257I
  | [] => []
  | .deref :: P => .deref :: BC.PathElems.toRSteps_m269A P
  | .field k :: P => .field k :: BC.PathElems.toRSteps_m269A P
  | .loan :: P => .res :: BC.PathElems.toRSteps_m269A P

/-- **A walk through a structural path is a walk of the node there** (no loan layer is crossed
    on a structural path). -/
theorem RWalk_m257I.structAt_iff_m269A {τ u : BC.Ty} {P : BC.PathElems}
    (h : BC.Ty.StructAt τ P u) (π : List RStep_m257I) (K : List (Option Lifetime)) :
    RWalk_m257I τ (BC.PathElems.toRSteps_m269A P ++ π) K ↔ RWalk_m257I u π K := by
  induction h with
  | nil => exact Iff.rfl
  | box _ ih =>
      constructor
      · intro hw
        cases hw with
        | box hw => exact ih.mp hw
      · exact fun hw => .box (ih.mpr hw)
  | @tuple τs i τ' u' P hget _ ih =>
      constructor
      · intro hw
        cases hw with
        | tuple hk hw =>
            rw [hget] at hk
            cases hk
            exact ih.mp hw
      · exact fun hw => .tuple hget (ih.mpr hw)
  | @cons T n τs υs k υ u' P hget _ ih =>
      constructor
      · intro hw
        cases hw with
        | cons hk hw =>
            rw [hget] at hk
            cases hk
            exact ih.mp hw
      · exact fun hw => .cons hget (ih.mpr hw)
  | mutBorrow _ ih =>
      constructor
      · intro hw
        cases hw with
        | mutBorrow hw => exact ih.mp hw
      · exact fun hw => .mutBorrow (ih.mpr hw)

/-- **A walk of a structural replacement** is a walk of the new node below the path, or a walk of
    the original type. -/
theorem RWalk_m257I.replaceAt_m269A {σ u w σ' : BC.Ty} {P : BC.PathElems}
    (h : BC.Ty.ReplaceAt σ P u w σ') {π : List RStep_m257I} {K : List (Option Lifetime)}
    (hw : RWalk_m257I σ' π K) :
    (∃ π', π = BC.PathElems.toRSteps_m269A P ++ π' ∧ RWalk_m257I w π' K) ∨ RWalk_m257I σ π K := by
  induction h generalizing π K with
  | nil => exact .inl ⟨π, rfl, hw⟩
  | box _ ih =>
      cases hw with
      | nil => exact .inr .nil
      | box hw =>
          rcases ih hw with ⟨π', rfl, h'⟩ | h'
          · exact .inl ⟨π', rfl, h'⟩
          · exact .inr (.box h')
  | @tuple τs i τ τ' u w P hget _ ih =>
      cases hw with
      | nil => exact .inr .nil
      | @tuple _ j υ π₁ _ hj hw =>
          have hi : i < τs.length := (List.getElem?_eq_some_iff.mp hget).1
          by_cases hji : j = i
          · subst hji
            rw [List.getElem?_set_self hi] at hj
            cases hj
            rcases ih hw with ⟨π', rfl, h'⟩ | h'
            · exact .inl ⟨π', rfl, h'⟩
            · exact .inr (.tuple hget h')
          · rw [List.getElem?_set_ne (Ne.symm hji)] at hj
            exact .inr (.tuple hj hw)
  | @cons T n τs υs k υ υ' u w P hget _ ih =>
      cases hw with
      | nil => exact .inr .nil
      | @cons _ _ _ _ j υ₁ π₁ _ hj hw =>
          have hk : k < υs.length := (List.getElem?_eq_some_iff.mp hget).1
          by_cases hjk : j = k
          · subst hjk
            rw [List.getElem?_set_self hk] at hj
            cases hj
            rcases ih hw with ⟨π', rfl, h'⟩ | h'
            · exact .inl ⟨π', rfl, h'⟩
            · exact .inr (.cons hget h')
          · rw [List.getElem?_set_ne (Ne.symm hjk)] at hj
            exact .inr (.cons hj hw)
  | mutBorrow _ ih =>
      cases hw with
      | nil => exact .inr .nil
      | mutBorrow hw =>
          rcases ih hw with ⟨π', rfl, h'⟩ | h'
          · exact .inl ⟨π', rfl, h'⟩
          · exact .inr (.mutBorrow h')

/-- A walk through a mutable loan layer is dominated by one that enters the layer. -/
theorem RWalk_m257I.mutLoan_enter_m269A {a : Option Lifetime} {τ : BC.Ty}
    {π : List RStep_m257I} {K : List (Option Lifetime)}
    (h : RWalk_m257I (.mutLoan (BC.LftVar.ofOpt a) τ) π K) :
    ∃ K₁, RWalk_m257I τ π K₁ ∧ ∀ x ∈ K, x ∈ a :: K₁ := by
  cases h with
  | nil => exact ⟨[], .nil, fun _ hx => by simp at hx⟩
  | mutLoan he hw =>
      obtain rfl := BC.LftVar.ofOpt_inj.mp he
      exact ⟨_, hw, fun _ hx => hx⟩

/-- A mutable borrow type has no walk along the empty path but the empty one. -/
theorem RWalk_m257I.mutBorrow_nil_m269A {α : Option BC.LftVar} {p c : BC.Ty}
    {K : List (Option Lifetime)} (h : RWalk_m257I (.mutBorrow α p c) [] K) : K = [] := by
  cases h with
  | nil => rfl

/-- **R-WV-TOP**: wrapping the content in a loan of the stored type's own top lifetime keeps the
    node fact (m263's `TyRef0_m263I.wrapVTop`). -/
theorem TyRef0_m257I.wrapTop_m269A {a : Option Lifetime} {σ τ : BC.Ty}
    (h : TyRef0_m257I σ (.mutLoan (BC.LftVar.ofOpt a) τ)) :
    TyRef0_m257I (.mutLoan (BC.LftVar.ofOpt a) σ) (.mutLoan (BC.LftVar.ofOpt a) τ) := by
  intro π K hw
  cases hw with
  | nil => exact ⟨[], .nil, fun _ hx => by simp at hx⟩
  | @mutLoan _ b _ _ K₀ he hw =>
      obtain rfl := BC.LftVar.ofOpt_inj.mp he
      obtain ⟨K', hK', hk⟩ := h π K₀ hw
      obtain ⟨K₁, hK₁, hsub⟩ := hK'.mutLoan_enter_m269A
      refine ⟨_ :: K₁, .mutLoan rfl hK₁, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .inr (List.mem_cons_self ..)
      · rcases hk x hx with hn | hm
        · exact .inl hn
        · exact .inr (hsub x hm)

/-- The general replacement step: a structural replacement inside the content keeps the node fact
    when every walk of the new node, prefixed by the path, is dominated by a walk of the stored
    type (`hleaf`). -/
theorem TyRef0_m257I.replace_m269A {γ : Option Lifetime} {s u w s' T : BC.Ty} {P : BC.PathElems}
    (hT : TyRef0_m257I (.mutLoan (BC.LftVar.ofOpt γ) s) T) (hrep : BC.Ty.ReplaceAt s P u w s')
    (hleaf : ∀ π' K, RWalk_m257I w π' K →
      ∃ K', RWalk_m257I T (BC.PathElems.toRSteps_m269A P ++ π') K' ∧ KillsLe0_m257I (γ :: K) K') :
    TyRef0_m257I (.mutLoan (BC.LftVar.ofOpt γ) s') T := by
  intro π K hw
  cases hw with
  | nil => exact hT [] [] .nil
  | @mutLoan _ b _ _ K₀ he hw =>
      obtain rfl := BC.LftVar.ofOpt_inj.mp he
      rcases RWalk_m257I.replaceAt_m269A hrep hw with ⟨π', rfl, h'⟩ | h'
      · exact hleaf π' K₀ h'
      · exact hT π (_ :: K₀) (.mutLoan rfl h')

/-- **WRAP-V-IN**: the content `mut_loan γ s` has the node `u` at the structural path `P`, the
    stored type `mut_loan β τ_f` has `⌊ρ mut τ'⌋` there; wrapping `u` as `⌊ρ mut u⌋` keeps the
    node fact. -/
theorem TyRef0_m257I.replaceIn_m269A {γ β ρ : Option Lifetime} {s u s' τ_f τ' : BC.Ty}
    {P : BC.PathElems}
    (hT : TyRef0_m257I (.mutLoan (BC.LftVar.ofOpt γ) s) (.mutLoan (BC.LftVar.ofOpt β) τ_f))
    (hsu : BC.Ty.StructAt s P u)
    (hrep : BC.Ty.ReplaceAt s P u (.mutLoan (BC.LftVar.ofOpt ρ) u) s')
    (hτ : BC.Ty.StructAt τ_f P (.mutLoan (BC.LftVar.ofOpt ρ) τ')) :
    TyRef0_m257I (.mutLoan (BC.LftVar.ofOpt γ) s') (.mutLoan (BC.LftVar.ofOpt β) τ_f) := by
  refine hT.replace_m269A hrep fun π' K hw => ?_
  -- the stored type's walk through the path, entering both loan layers
  have hdom : ∀ π'' K₀, RWalk_m257I u π'' K₀ →
      ∃ K₂, RWalk_m257I τ' π'' K₂ ∧
        RWalk_m257I (.mutLoan (BC.LftVar.ofOpt β) τ_f) (BC.PathElems.toRSteps_m269A P ++ π'')
          (β :: ρ :: K₂) ∧
        ∀ x ∈ γ :: K₀, x = none ∨ x ∈ β :: ρ :: K₂ := by
    intro π'' K₀ hu
    obtain ⟨K', hK', hk⟩ := hT _ (γ :: K₀)
      (.mutLoan rfl ((RWalk_m257I.structAt_iff_m269A hsu π'' K₀).mpr hu))
    obtain ⟨K₁, hK₁, hs₁⟩ := hK'.mutLoan_enter_m269A
    obtain ⟨K₂, hK₂, hs₂⟩ :=
      ((RWalk_m257I.structAt_iff_m269A hτ π'' K₁).mp hK₁).mutLoan_enter_m269A
    refine ⟨K₂, hK₂, .mutLoan rfl ((RWalk_m257I.structAt_iff_m269A hτ π'' _).mpr
      (.mutLoan rfl hK₂)), fun x hx => ?_⟩
    rcases hk x hx with hn | hm
    · exact .inl hn
    · rcases List.mem_cons.mp (hs₁ x hm) with rfl | hm₁
      · exact .inr (List.mem_cons_self ..)
      · exact .inr (List.mem_cons_of_mem _ (hs₂ x hm₁))
  cases hw with
  | nil =>
      obtain ⟨K₂, -, hw₂, hk⟩ := hdom [] [] .nil
      exact ⟨_, hw₂, fun x hx => hk x (by simpa using hx)⟩
  | @mutLoan _ b _ _ K₀ he hu =>
      obtain rfl := BC.LftVar.ofOpt_inj.mp he
      obtain ⟨K₂, -, hw₂, hk⟩ := hdom π' K₀ hu
      refine ⟨_, hw₂, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hk x (List.mem_cons_self ..)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact .inr (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        · exact hk x (List.mem_cons_of_mem _ hx)

/-- **W-DR at the stored image**: the content `mut_loan γ s` has the node `u` at the structural
    path `P`; the stored type `mut_loan β τ_f` has the mutable borrow `m` there, and the node is
    replaced by a value whose view is exactly `m`; the node fact is kept. -/
theorem TyRef0_m257I.replaceImage_m269A {γ β : Option Lifetime} {s u s' τ_f : BC.Ty}
    {α : Option BC.LftVar} {p c : BC.Ty} {P : BC.PathElems}
    (hT : TyRef0_m257I (.mutLoan (BC.LftVar.ofOpt γ) s) (.mutLoan (BC.LftVar.ofOpt β) τ_f))
    (hsu : BC.Ty.StructAt s P u)
    (hrep : BC.Ty.ReplaceAt s P u (.mutBorrow α p c) s')
    (hτ : BC.Ty.StructAt τ_f P (.mutBorrow α p c)) :
    TyRef0_m257I (.mutLoan (BC.LftVar.ofOpt γ) s') (.mutLoan (BC.LftVar.ofOpt β) τ_f) := by
  refine hT.replace_m269A hrep fun π' K hw => ?_
  -- `γ` is a kill of the stored type's walk stopping at the path
  obtain ⟨K', hK', hk⟩ := hT (BC.PathElems.toRSteps_m269A P) [γ]
    (.mutLoan rfl (by simpa using (RWalk_m257I.structAt_iff_m269A hsu [] []).mpr .nil))
  obtain ⟨K₁, hK₁, hs₁⟩ := hK'.mutLoan_enter_m269A
  have hK₁e : K₁ = [] := RWalk_m257I.mutBorrow_nil_m269A
    ((RWalk_m257I.structAt_iff_m269A hτ [] K₁).mp (by simpa using hK₁))
  subst hK₁e
  refine ⟨β :: K, .mutLoan rfl ((RWalk_m257I.structAt_iff_m269A hτ π' K).mpr hw), fun x hx => ?_⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · rcases hk x (List.mem_cons_self ..) with hn | hm
    · exact .inl hn
    · exact .inr (List.mem_cons.mpr (.inl (List.mem_singleton.mp (hs₁ x hm))))
  · exact .inr (List.mem_cons_of_mem _ hx)

end BorrowCheck.LLBCA

end
