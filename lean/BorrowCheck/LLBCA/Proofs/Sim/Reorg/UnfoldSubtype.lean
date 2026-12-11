module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldSubtype
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.LayoutAgree
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.LayoutArgs
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Operations.BodyPathWellFormed
public import BorrowCheck.BC.Proofs.EnvLegacy
public import BorrowCheck.LLBCA.Proofs.BCFieldTypesExists

/-!
# The BC subtyping that ends a reveal

After the normalization of a reveal (Reorg-SubstLifetimes with a permutation `ρ` fixing the
lifetimes of `Γ`) and the plain unfold, the LLBCα view differs from BC's result in two ways
only: the layout annotations renamed by `ρ` (BC's views only mention lifetimes of `Γ`, which
`ρ` fixes, outside their layout annotations), and the fields at the unfolded place, which have
the declared field types only up to subtyping. This module provides the BC facts used to
relate them by BC Reorg-Subtype.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A BC write along a path does not depend on the written value. -/
theorem bcWrite_exists {v a b o : BC.Ty} {P : BC.PathElems} (h : BC.Ty.Write v P a o) :
    ∃ o', BC.Ty.Write v P b o' := by
  induction h with
  | empty hp _ => exact ⟨b, .emptyOld hp rfl⟩
  | derefBox hv hp _ _ ih =>
      obtain ⟨o', h'⟩ := ih
      exact ⟨_, .derefBox hv hp rfl h'⟩
  | mutBorrow hv hp _ _ ih =>
      obtain ⟨o', h'⟩ := ih
      exact ⟨_, .mutBorrow hv hp rfl h'⟩
  | mutLoan hv hp _ _ ih =>
      obtain ⟨o', h'⟩ := ih
      exact ⟨_, .mutLoan hv hp rfl h'⟩
  | shrBorrow hv hp _ _ ih =>
      obtain ⟨o', h'⟩ := ih
      exact ⟨_, .shrBorrow hv hp rfl h'⟩
  | shrLoan hv hp _ _ ih =>
      obtain ⟨o', h'⟩ := ih
      exact ⟨_, .shrLoan hv hp rfl h'⟩
  | resLoan hv hp _ _ ih =>
      obtain ⟨o', h'⟩ := ih
      exact ⟨_, .resLoan hv hp rfl h'⟩
  | fieldTuple hv hg hp _ _ ih =>
      obtain ⟨o', h'⟩ := ih
      exact ⟨_, .fieldTupleOld hv hg hp rfl h'⟩
  | fieldCons hv hg hp _ _ ih =>
      obtain ⟨o', h'⟩ := ih
      exact ⟨_, .fieldConsOld hv hg hp rfl h'⟩

/-- A BC environment write does not depend on the written value. -/
theorem bcEnvWrite_exists {Ω Ω' : BC.Env} {π : BC.Path} {a : BC.Ty} (b : BC.Ty)
    (h : BC.Env.Write Ω π a Ω') : ∃ Ω'', BC.Env.Write Ω π b Ω'' := by
  cases h with
  | base hl hw _ =>
      obtain ⟨o', h'⟩ := bcWrite_exists (b := b) hw
      exact ⟨_, .baseOld hl h' rfl⟩

/-- BC environment subtyping is transitive. -/
theorem bcEnvSubtype_trans {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω₀ Ω₁ Ω₂ : BC.Env} (h₀ : BC.Env.Subtype D Δ Γ Ω₀ Ω₁) (h₁ : BC.Env.Subtype D Δ Γ Ω₁ Ω₂) :
    BC.Env.Subtype D Δ Γ Ω₀ Ω₂ := by
  rw [BC.Env.Subtype.iff_forall₂] at *
  generalize Ω₀.bindings = ps at *
  generalize Ω₁.bindings = qs at *
  generalize Ω₂.bindings = rs at *
  induction h₀ generalizing rs with
  | nil =>
      cases h₁ with
      | nil => exact .nil
  | cons hpq _ ih =>
      cases h₁ with
      | cons hqr hrest =>
          exact .cons ⟨hpq.1.trans hqr.1, BC.Subtype.trans hpq.2 hqr.2⟩ (ih _ hrest)

/-- Layout-equivalent well-formed environments are subtypes of each other. -/
theorem bcEnvSubtype_of_layoutEquivalent {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : BC.Env} (hD : D.WellFormed) (h : BC.Env.LayoutEquivalent D Ω Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ) (hw' : ∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ) :
    BC.Env.Subtype D Δ Γ Ω Ω' := by
  unfold BC.Env.LayoutEquivalent at *
  rw [BC.Env.Subtype.iff_forall₂]
  generalize Ω.bindings = ps at *
  generalize Ω'.bindings = qs at *
  induction h with
  | nil => exact .nil
  | @cons p q ps qs hpq _ ih =>
      exact .cons ⟨hpq.1, (hpq.2.subtype hD Δ Γ ∅ (hw p (List.mem_cons_self ..))
        (hw' q (List.mem_cons_self ..))).1⟩
        (ih (fun r hr => hw r (List.mem_cons_of_mem _ hr))
          (fun r hr => hw' r (List.mem_cons_of_mem _ hr)))

/-- A constructor application of the declared field types is compatible with its ADT type. -/
theorem bcCons_adt_compat {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option BC.Lifetime)} {ts : List BC.Ty} {n : Nat}
    {γs : List (Option BC.Lifetime)}
    (hD : D.WellFormed) (hd : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hw : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) ts).WellFormedV D Δ) :
    BC.Compat D (.cons T n ts (T_d.fieldTypesExists n αs ts γs))
      (.adt T (αs.map BC.LftVar.ofOpt) ts) := by
  obtain ⟨⟨U_d, hu, hα, hτ⟩, hargs, -⟩ := BC.Ty.WellFormedV.adt_iff.mp hw
  have hU := hd.unique hu
  subst U_d
  refine .consAdtOld rfl rfl hd (by simpa only [List.length_map] using hα.symm) rfl
    (fun _ _ => .reflOld rfl) hn rfl
    (by simp only [BC.TypeDecl.length_fieldTypesExists, BC.TypeDecl.length_fieldTypes,
      BC.Constructor.types, List.length_map]) (fun k hk => ?_) hτ.symm
  exact BC.TypeDecl.fieldTypesExists_compat_fieldTypes hD hd hτ
    (fun τ hτ' => (hargs τ hτ').toLayout) k hk
    (by simpa only [BC.TypeDecl.length_fieldTypesExists, BC.TypeDecl.length_fieldTypes,
      BC.Constructor.types, List.length_map] using hk)

end BorrowCheck.LLBCA
