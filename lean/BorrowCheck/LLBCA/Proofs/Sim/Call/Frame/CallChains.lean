module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterChainsPrep
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.Pop

@[expose] public section

/-! # Chain premises of the call transports (proof layer)

Round 52 (`reports/bc3-w1-r52.md`): the chain premises Fix B of `reports/bc3-inv-entrycut.md`
introduced in `Env.P3D.callEntry(_held)` and `Env.P3D.callBodyReturn` (the landing of an outer loan
reads its hiding chain in the full environment).

* **Entry** (`Env.ChainSubTuD.callEntry_tuD`, claim EC-3): the entry subtyping keeps the hidden
  lifetimes and anchor pairs, and the entry frame holds the arguments, whose folds are those of the
  caller's held arguments.
* **Return** (`Env.ChainSubTuD.callReturn_tuD`): the output subtyping keeps the hidden lifetimes
  and anchor pairs, the move of the output keeps the folds (the output is held), the pop keeps
  every value, and the destination write permutes the folds (the old value is held). -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Equal folds up to membership keep the chains. -/
theorem Env.ChainSubTuD.of_folds_mem {E E' : Env} (h : ∀ f ∈ E.folds, f ∈ E'.folds) :
    Env.ChainSubTuD E E' :=
  Env.chain_mono (Call.Env.hidden_mem_of_folds h) (Call.Env.anchors_mem_of_folds h)

theorem Env.ChainSubTuD.trans {E E' E'' : Env} (h : Env.ChainSubTuD E E')
    (h' : Env.ChainSubTuD E' E'') : Env.ChainSubTuD E E'' :=
  fun a _ hx => h' a (h a hx)

/-- **The call entry keeps the caller's chains** (claim EC-3 of `reports/bc3-inv-entrycut.md`):
    the caller's environment with its held arguments has its chains in the callee's entry
    environment. -/
theorem Env.ChainSubTuD.callEntry_tuD {Δ : TyVarCtx} {Γ : BC.LftCtx} {f_d : BC.FunDecl}
    {σ : BC.Subst} {υs : Nat → Value} {Ω Ω_e : Env}
    (hs : EnvSubtype D Δ Γ ((FunDecl.envCall f_d σ υs).pushCallFrame Ω) Ω_e) :
    Env.ChainSubTuD (Env.consAnonList ((List.range f_d.inputs.length).map υs).reverse Ω) Ω_e :=
  Env.chain_mono (fun a ha => by
      rw [Call.EnvSubtype.hidden_eq hs]
      exact Call.Env.hidden_mem_of_folds Call.entry_folds_mem a ha)
    (Call.entry_anchors_mem hs)

/-- The pop keeps the folds. -/
theorem Env.folds_popFrame_tuD (Ω : Env) : Ω.popFrame.folds = Ω.folds := by
  have h := Call.popFrame_values Ω
  have he : ∀ E : Env, E.folds = (E.bindings.map Prod.snd).flatMap Value.folds := fun E => by
    simp only [Env.folds, List.flatMap_map]
  rw [he, he, h]

/-- **The return of a call body keeps the body's chains**: the output subtyping at `π_o`, the move
    of the output, the pop and the destination write (the old value `v_dest` held). -/
theorem Env.ChainSubTuD.callReturn_tuD {Δ : TyVarCtx} {Γ_s Γ' : BC.LftCtx}
    {Λ : Finset LoanId} {Ω'₁ Ω'₂ Ω'₃ Ω'₅ : Env} {π_o π_dest : Path} {v_o v_out v_dest : Value}
    {op : BC.Operand} (hro : EnvRead Ω'₁ π_o v_o) (hs : Subtype D Δ Γ_s ∅ Λ v_o v_out)
    (hw₁ : EnvWrite Ω'₁ π_o v_out Ω'₂) (hmv : EvalOp D Δ Γ' Ω'₂ op v_out Ω'₃)
    (hrd : EnvRead Ω'₃.popFrame π_dest v_dest) (hw₂ : EnvWrite Ω'₃.popFrame π_dest v_out Ω'₅) :
    Env.ChainSubTuD Ω'₁ (Ω'₅.pushAnon v_dest) := by
  have h₁ : Env.ChainSubTuD Ω'₁ Ω'₂ :=
    Env.chain_mono (fun a ha => by
        rw [hw₁.hidden_eq hro hs.hidden_eq]
        exact ha)
      fun p hp => (hw₁.anchors_perm_of_anchorList_eq hro hs.anchorList_eq).mem_iff.mpr hp
  have h₂ : Env.ChainSubTuD Ω'₂ (Env.consAnon v_out Ω'₃) :=
    Env.ChainSubTuD.of_folds_mem (Call.EvalOp.folds_mem hmv)
  have h₃ : Env.ChainSubTuD (Env.consAnon v_out Ω'₃) (Env.consAnon v_out Ω'₃.popFrame) :=
    Env.ChainSubTuD.of_folds_mem fun f hf => by
      rw [Env.folds_consAnon, Env.folds_popFrame_tuD]
      rwa [Env.folds_consAnon] at hf
  have h₄ : Env.ChainSubTuD (Env.consAnon v_out Ω'₃.popFrame) (Ω'₅.pushAnon v_dest) :=
    Env.ChainSubTuD.of_folds_mem fun f hf =>
      (Call.EnvWrite.store_folds_perm hrd hw₂).mem_iff.mpr hf
  exact h₁.trans (h₂.trans (h₃.trans h₄))

/-- **P3D at the entry of a call body** from the caller's state with its held arguments, the chain
    premise discharged by the entry subtyping (`Env.ChainSubTuD.callEntry_tuD`). -/
theorem Env.P3D.callEntry_tuD {L L_b Φ Φ_b : Nat → Finset Lifetime} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {f_d : BC.FunDecl} {σ : BC.Subst} {υs : Nat → Value} {Ω Ω_e : Env}
    (hcaller : Env.P3D D L Φ
      (Env.consAnonList ((List.range f_d.inputs.length).map υs).reverse Ω))
    (hs : EnvSubtype D Δ Γ ((FunDecl.envCall f_d σ υs).pushCallFrame Ω) Ω_e)
    (he_out : Ω_e.outFrames = Ω)
    (hentry : ∀ k a, a ∈ L_b (k + 1) → a ∉ Φ_b (k + 1) → a ∈ L k ∧ a ∉ Φ k)
    (hentryΦ : ∀ k, Φ k ⊆ Φ_b (k + 1))
    (h₀ : Env.P3D D (fun _ => L_b 0) (fun _ => Φ_b 0) Ω_e) :
    Env.P3D D L_b Φ_b Ω_e :=
  Env.P3D.callEntry_held hcaller he_out hentry hentryΦ h₀ (Env.ChainSubTuD.callEntry_tuD hs)

/-- **P3D across the return of a call body**, the chain premise discharged by the return steps
    (`Env.ChainSubTuD.callReturn_tuD`). -/
theorem Env.P3D.callReturn_tuD {L L_b Φ Φ_b : Nat → Finset Lifetime} {Δ : TyVarCtx}
    {Γ_s Γ' : BC.LftCtx} {Λ : Finset LoanId} {Ω'₁ Ω'₂ Ω'₃ Ω'₅ : Env} {π_o π_dest : Path}
    {v_o v_out v_dest : Value} {op : BC.Operand} (hbody : Env.P3D D L_b Φ_b Ω'₁)
    (hfin : (Ω'₅.pushAnon v_dest).outFrames = Ω'₁.outFrames.outFrames)
    (hshift : ∀ k, L k ⊆ L_b (k + 1))
    (hshiftΦ : ∀ k, ∀ a ∈ L k, a ∈ Φ_b (k + 1) ↔ a ∈ Φ k)
    (hΦ : ∀ k, Φ_b (k + 1) ⊆ Φ k) (hro : EnvRead Ω'₁ π_o v_o)
    (hs : Subtype D Δ Γ_s ∅ Λ v_o v_out) (hw₁ : EnvWrite Ω'₁ π_o v_out Ω'₂)
    (hmv : EvalOp D Δ Γ' Ω'₂ op v_out Ω'₃) (hrd : EnvRead Ω'₃.popFrame π_dest v_dest)
    (hw₂ : EnvWrite Ω'₃.popFrame π_dest v_out Ω'₅) :
    Env.P3D D L Φ (Ω'₅.pushAnon v_dest) :=
  Env.P3D.callBodyReturn hbody hfin hshift hshiftΦ hΦ
    (Env.ChainSubTuD.callReturn_tuD hro hs hw₁ hmv hrd hw₂)

end BorrowCheck.LLBCA

end
