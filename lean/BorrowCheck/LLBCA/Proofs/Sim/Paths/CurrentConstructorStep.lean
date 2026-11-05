module

public import BorrowCheck.LLBCA.Proofs.Sim.Paths.AccessPullback

@[expose] public section

namespace BorrowCheck.BC

/-- A constructor replacement at an actual immutable access of this initial.
    The selected path and declaration arguments are part of the witness. -/
def CurrentConstructorStep (D : DeclCtx) (Γ : LftCtx) (source target : Value) : Prop :=
  ∃ T T_d c, ∃ αs : List (Option Lifetime), ∃ τs Q Pi,
    D.HasTypeDecl T T_d ∧ c < T_d.constructors.length ∧ T_d.ctorExists c = [] ∧
    Access Γ source Q .immut (.adt T (αs.map LftVar.ofOpt) τs) Pi ∧
    Write source Pi (.cons T c τs (T_d.fieldTypes c αs τs [])) target

theorem CurrentConstructorStep.sharedSubtype
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value}
    (h : CurrentConstructorStep D Γ source target) (hD : D.WellFormed)
    (hw : source.WellFormed D Δ) (hl : source.AllValidLifetimes Γ) :
    SharedSubtype D Δ Γ target source := by
  obtain ⟨T, T_d, c, αs, τs, Q, Pi, hT, hc, hex, ha, hwrite⟩ := h
  have hleaf := ha.wellFormedWF hw
  obtain ⟨hb, ht, hvalid⟩ :=
    SharedSubtype.constructor_common_refinement_of_subtype (.refl rfl)
      (Γ := Γ) hD hT hc hex hleaf
  exact (ha.write_shared_refinement hb (hvalid Γ) hwrite hl hw).1

theorem CurrentConstructorStep.initial_support
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value}
    (h : CurrentConstructorStep D Γ source target) (hD : D.WellFormed)
    (hw : source.WellFormed D Δ) :
    (∀ Ξ, source.AllValidLifetimes Ξ → target.AllValidLifetimes Ξ) ∧
    (∀ Ξ, LLBCA.BCValueAllFrozenDeep Ξ source → LLBCA.BCValueAllFrozenDeep Ξ target) := by
  obtain ⟨T, T_d, c, αs, τs, Q, Pi, hT, hc, hex, ha, hwrite⟩ := h
  have hleaf := ha.wellFormedWF hw
  obtain ⟨hb, ht, hvalid⟩ :=
    SharedSubtype.constructor_common_refinement_of_subtype (.refl rfl)
      (Γ := Γ) hD hT hc hex hleaf
  exact ha.write_initial_support hwrite hvalid
    (fun Ξ h => h.constructor hD hT hc hex hleaf.toL)

end BorrowCheck.BC

end
