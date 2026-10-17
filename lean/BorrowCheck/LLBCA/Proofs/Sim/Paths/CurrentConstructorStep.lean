module

public import BorrowCheck.LLBCA.Proofs.Sim.Paths.AccessPullback

@[expose] public section

namespace BorrowCheck.BC

/-- A constructor replacement at an actual immutable access of this initial.
    The selected path and declaration arguments are part of the witness. -/
def CurrentConstructorStep (D : DeclCtx) (Γ : LftCtx) (source target : Value) : Prop :=
  ∃ T T_d c, ∃ αs : List (Option Lifetime), ∃ τs Q Pi,
    D.HasTypeDecl T T_d ∧ c < T_d.constructors.length ∧
    Access Γ source Q .immut (.adt T (αs.map LftVar.ofOpt) τs) Pi ∧
    Write source Pi (.cons T c τs (T_d.fieldTypes c αs τs)) target

/-- Projecting into a closed BC type yields a closed BC type. -/
theorem Access.closed {Γ : LftCtx} {τ τ' : Value} {P : Projs} {k : Capa} {Pi : PathElems}
    (hacc : Access Γ τ P k τ' Pi) (hcl : τ.Closed) : τ'.Closed := by
  induction hacc with
  | enterReservedLoan hv _ _ _ _ _ ih => subst hv; exact ih hcl.2.2.1
  | base _ hout _ => subst hout; exact hcl
  | derefBox hv _ _ _ ih => subst hv; exact ih hcl
  | derefMutBorrow hv _ _ _ _ ih => subst hv; exact ih hcl.2.2
  | derefSharedBorrow hv _ _ _ _ ih => subst hv; exact ih hcl.2
  | enterMutableLoan hv _ _ _ _ ih => subst hv; exact ih hcl.2
  | enterSharedLoan hv _ _ _ _ ih => subst hv; exact ih hcl.2
  | fieldTuple hv hlookup _ _ _ ih =>
      subst hv
      exact ih (Values.LC_iff.mp hcl _ (List.mem_of_getElem? hlookup))
  | fieldCons hv hlookup _ _ _ ih =>
      subst hv
      exact ih (Values.LC_iff.mp hcl.2 _ (List.mem_of_getElem? hlookup))

theorem CurrentConstructorStep.sharedSubtype
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value}
    (h : CurrentConstructorStep D Γ source target) (hD : D.WellFormed)
    (hw : source.WellFormed D Δ) (hl : source.AllValidLifetimes Γ) :
    SharedSubtype D Δ Γ target source := by
  obtain ⟨T, T_d, c, αs, τs, Q, Pi, hT, hc, ha, hwrite⟩ := h
  have hleaf := ha.wellFormed hw.toL
  obtain ⟨hb, ht, hvalid⟩ :=
    (SharedSubtype.refl rfl).constructor_common_refinement_of_subtype
      (Γ := Γ) hD hT hc hleaf (ha.closed (hw.closed _))
  exact (ha.write_shared_refinement hb (hvalid Γ) hwrite hl).1

theorem CurrentConstructorStep.initial_support
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value}
    (h : CurrentConstructorStep D Γ source target) (hD : D.WellFormed)
    (hw : source.WellFormed D Δ) :
    (∀ Ξ, source.AllValidLifetimes Ξ → target.AllValidLifetimes Ξ) ∧
    (∀ Ξ, LLBCA.BCValueAllFrozenDeep Ξ source → LLBCA.BCValueAllFrozenDeep Ξ target) := by
  obtain ⟨T, T_d, c, αs, τs, Q, Pi, hT, hc, ha, hwrite⟩ := h
  have hleaf := ha.wellFormed hw.toL
  obtain ⟨hb, ht, hvalid⟩ :=
    (SharedSubtype.refl rfl).constructor_common_refinement_of_subtype
      (Γ := Γ) hD hT hc hleaf (ha.closed (hw.closed _))
  exact ha.write_initial_support hwrite hvalid
    (fun Ξ h => h.constructor hD hT hc hleaf)

end BorrowCheck.BC

end
