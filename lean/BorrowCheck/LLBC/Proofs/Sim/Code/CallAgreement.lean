module

public import BorrowCheck.LLBC.Proofs.Sim.Code.Program
public import BorrowCheck.LLBC.Proofs.Sim.Code.CallFrames
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.Instantiation

@[expose] public section

namespace BorrowCheck.LLBCA.Program

theorem call_type_images {fd : BC.FunDecl} {σ δ : BC.Subst}
    {αs_l : List Lifetime} {τs τs_l : List BC.Value}
    (hlen : τs.length = fd.typeVars.length)
    (hσ : ∀ (j : Nat) a, fd.typeVars[j]? = some a → τs[j]? = some (σ.ty a))
    (hcode : (τs.map (BC.Value.subst δ)).map BC.Value.eraseLifetimes =
      τs_l.map BC.Value.eraseLifetimes)
    (a : String) (ha : a ∈ fd.typeVars) :
    ((σ.ty a).subst δ).eraseLifetimes =
      ((LLBC.FunDecl.callSubst fd αs_l τs_l).ty a).eraseLifetimes := by
  have hrel := erased_list_relation hcode
  show _ = BC.Value.eraseLifetimes
    (match fd.typeVars.findIdx? (fun b => decide (b = a)) with
      | some j => (τs_l[j]?).getD (.var a)
      | none => .var a)
  cases hf : fd.typeVars.findIdx? (fun b => decide (b = a)) with
  | none =>
      have hn := List.findIdx?_eq_none_iff.mp hf a ha
      simp at hn
  | some j =>
      obtain ⟨hj, hname, hbefore⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
      have hname' : fd.typeVars[j] = a := by simpa using hname
      have hget : fd.typeVars[j]? = some a := by
        simpa only [hname'] using List.getElem?_eq_getElem hj
      have hjτ : j < τs.length := by omega
      have hjmap : j < (τs.map (BC.Value.subst δ)).length := by simpa using hjτ
      have hjtarget : j < τs_l.length := by rw [← hrel.length_eq]; exact hjmap
      have harg := hσ j a hget
      have hval := Option.some.inj ((List.getElem?_eq_getElem hjτ).symm.trans harg)
      have he := hrel.get hjmap hjtarget
      simpa only [List.get_eq_getElem, List.getElem_map, hval, List.getElem?_eq_getElem hjtarget,
        Option.getD_some] using he

theorem call_body_code_agreement {D : BC.DeclCtx} {Δ : TyVarCtx}
    {fd : BC.FunDecl} {σ : BC.Subst} {αs_l : List Lifetime} {τs τs_l : List BC.Value}
    (hwf : fd.WellFormed D) (hlen : τs.length = fd.typeVars.length)
    (hσ : ∀ (j : Nat) a, fd.typeVars[j]? = some a → τs[j]? = some (σ.ty a))
    (hcode : (τs.map (BC.Value.subst Δ.layoutSubst)).map BC.Value.eraseLifetimes =
      τs_l.map BC.Value.eraseLifetimes) :
    eraseBlock (BC.Block.subst Δ.layoutSubst (BC.Block.subst σ fd.body)) =
      eraseBlock (BC.Block.subst (LLBC.FunDecl.callSubst fd αs_l τs_l) fd.body) := by
  apply observe_block
  intro a ha
  have hscope : BC.Block.typeVars fd.body ⊆ fd.typeVars.toFinset :=
    BC.FunDecl.WellFormed.bodyTypeVars hwf
  exact call_type_images hlen hσ hcode a (List.mem_toFinset.mp (hscope ha))

theorem declared_type_scope {D : BC.DeclCtx} {fd : BC.FunDecl} (hwf : fd.WellFormed D) :
    ∀ τ ∈ (fd.inputs ++ fd.locals).map Prod.snd ++ [fd.output],
      τ.typeVars ⊆ fd.typeVars.toFinset := by
  obtain ⟨-, -, -, -, hsig, hlocals, -⟩ := hwf
  intro τ hτ
  simp only [List.map_append, List.mem_append, List.mem_singleton] at hτ
  rcases hτ with (hin | hlocal) | rfl
  · exact (hsig τ (List.mem_append_left _ hin)).2
  · exact hlocals τ hlocal
  · exact (hsig fd.output (List.mem_append_right _ (List.mem_singleton_self _))).2

theorem call_declared_types_compatible {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {fd : BC.FunDecl} {σ : BC.RenSubst} {αs_l : List Lifetime} {τs τs_l : List BC.Value}
    (hD : D.WellFormed) (hΔ : TyVarCtx.WellFormed D Δ Γ) (hwf : fd.WellFormed D)
    (hlen : τs.length = fd.typeVars.length)
    (hσ : ∀ (j : Nat) a, fd.typeVars[j]? = some a → τs[j]? = some (σ.applyTy a))
    (hargs : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC)
    (hcode : (τs.map (BC.Value.subst Δ.layoutSubst)).map BC.Value.eraseLifetimes =
      τs_l.map BC.Value.eraseLifetimes) :
    ∀ τ ∈ (fd.inputs ++ fd.locals).map Prod.snd ++ [fd.output],
      BC.Compat D ((τ.subst σ).subst Δ.layoutSubst)
        (τ.subst (LLBC.FunDecl.callSubst fd αs_l τs_l)) := by
  intro τ hτ
  have ht := Call.declared_types_subst_wellFormedLayout hD hwf hlen hσ
    (fun τ hτ => (hargs τ hτ).toLayout) τ hτ
  apply value_compat_of_erasureLayout hD (hΔ.layout_typeLayout hD ht)
  apply observe_value
  intro a ha
  exact call_type_images (σ := (σ : BC.Subst)) hlen hσ hcode a
    (List.mem_toFinset.mp (declared_type_scope hwf τ hτ ha))

end BorrowCheck.LLBCA.Program

end
