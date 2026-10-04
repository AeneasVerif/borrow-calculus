module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MutableFrame

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Creating a shared loan may enter an existing loan but cannot follow a
shared borrow. Closed cyclic pairs keep the remaining jump at the same root. -/
theorem noShrDeref_placeEval_root {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {π π' : Path} {v v' : Value} {P : BC.Projs}
    (hw : Env.WellFormed D Δ Γ S Ω) (hc : Ω.ClosedCycles)
    (h : PlaceEval Γ Ω π v P .noShrDeref v' π') (hr : EnvRead Ω π v) :
    π'.pos = π.pos := by
  generalize hk : Capa.noShrDeref = k at h
  induction h with
  | base hp hv => rfl
  | ifThenElse hs h ih =>
      subst_vars
      exact ih (hr.append (.ifThenElse rfl rfl (.base rfl rfl))) rfl
  | derefBox hs hp h ih =>
      subst_vars
      exact ih (hr.append (.derefBox rfl rfl (.base rfl rfl))) rfl
  | derefMutBorrow hs hp hcap h ih =>
      subst_vars
      exact ih (hr.append (.derefMutBorrow rfl rfl (.base rfl rfl))) rfl
  | derefMutBorrowDerefCapa hs hp hcap hl h ih =>
      subst_vars
      cases hk
  | derefShrBorrow hs hloan hp hcap h ih =>
      subst_vars
      rcases hcap with he | ⟨γ, he, hl⟩
      · cases he
      · cases he
  | enterDeadMutBorrow hs hcap h ih =>
      subst_vars
      rcases hcap with he | ⟨γ, he⟩
      · cases he
      · cases he
  | enterDeadShrBorrow hs hcap h ih =>
      subst_vars
      rcases hcap with he | ⟨γ, he⟩
      · cases he
      · cases he
  | enterSharedLoan hs hcap h ih =>
      subst_vars
      exact ih (hr.append (.shrLoan rfl rfl (.base rfl rfl))) rfl
  | enterReservedLoan hs hcap h ih =>
      subst_vars
      exact ih (hr.append (.resLoan rfl rfl (.base rfl rfl))) rfl
  | enterActivatedResLoan hs h ih =>
      subst_vars
      exact ih (hr.append (.activatedResLoan rfl rfl (.base rfl rfl))) rfl
  | enterActivatedResBorrow hs h ih =>
      subst_vars
      exact ih (hr.append (.activatedResBorrow rfl rfl (.base rfl rfl))) rfl
  | enterVirtualMutLoan hs hcap h ih =>
      subst_vars
      rcases hcap with he | ⟨γ, he⟩
      · cases he
      · cases he
  | enterFakeMutLoan hs h ih =>
      subst_vars
      exact ih (hr.append (.fakeMutLoan rfl rfl (.base rfl rfl))) rfl
  | @cyclicMutLoan π π_b π' v v_c v' vis ℓ α β τ_p τ_bc τ_f τs P k hs hb h ih =>
      subst v
      obtain ⟨π₀, β₀, τ_p₀, τ_c₀, v₀, hb₀, hp⟩ := hc.1 hr
      have he : π_b = π₀ := hw.borrowUnique hb₀ hb rfl rfl
      have hi := ih (hb.append (.cyclicMutBorrow rfl rfl (.base rfl rfl))) hk
      exact hi.trans ((congrArg Path.pos he).trans hp.1)
  | @cyclicResBorrow π π_l π' v v_c v' vis ℓ β₀ β β_b τ_f τ_b τ_p τs τs' P Q k
      hs hP hcap hl h ih =>
      subst v
      obtain ⟨π₀, vis₀, β_l₀, f₀, ts₀, c₀, hl₀, hp⟩ := hc.2 hr
      have he : π_l = π₀ := hw.loanUnique hl₀ hl rfl rfl
      have hi := ih (hl.append (.cyclicResLoan rfl rfl (.base rfl rfl))) hk
      exact hi.trans ((congrArg Path.pos he).trans hp.1)
  | enterVirtualBottom hs h ih =>
      subst_vars
      exact ih (hr.append (.bot rfl rfl (.base rfl rfl))) rfl
  | fieldTuple hs hg hp h ih =>
      subst_vars
      exact ih (hr.append (.fieldTuple rfl hg rfl (.base rfl rfl))) rfl
  | fieldAdt hs hg hp h ih =>
      subst_vars
      exact ih (hr.append (.fieldAdt rfl hg rfl (.base rfl rfl))) rfl

theorem noShrDeref_place_current {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {p : BC.Place} {v : Value} {π : Path}
    (hw : Env.WellFormed D Δ Γ S Ω) (hc : Ω.ClosedCycles)
    (h : Place Γ Ω p .noShrDeref v π) :
    π.pos < Ω.curFrame.bindings.length := by
  cases h with
  | base hf hl hp =>
      have he := noShrDeref_placeEval_root hw hc hp (.base hl (.base rfl rfl))
      rw [he]
      exact Env.lt_curFrame_length_of_findVarPos hf

theorem noShrDeref_write_outer_bindings {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {p : BC.Place} {v new : Value} {π : Path}
    (hw : Env.WellFormed D Δ Γ S Ω) (hc : Ω.ClosedCycles)
    (hp : Place Γ Ω p .noShrDeref v π) (he : EnvWrite Ω π new Ω') :
    Ω'.outFrames.bindings = Ω.outFrames.bindings := by
  have hi := noShrDeref_place_current hw hc hp
  cases he with
  | base hl hv he =>
      subst Ω'
      exact Env.outFrames_bindings_update_of_lt _ _ _ hi

/-- All three real shared-borrow rvalue rules preserve outer binding values.
The reuse rules can traverse caller loans, but do not write the environment. -/
theorem shared_borrow_outer_bindings {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {p : BC.Place} {v : Value}
    (hw : Env.WellFormed D Δ Γ S Ω) (hc : Ω.ClosedCycles)
    (h : EvalRv D Δ Γ S Ω (.shrBorrow p) v Ω') :
    Ω'.outFrames.bindings = Ω.outFrames.bindings := by
  cases h with
  | op he hop => cases he
  | mutBorrow he => cases he
  | resBorrow he => cases he
  | shrBorrowFresh he hp hl hge hsub hav hf hwrite hv =>
      exact noShrDeref_write_outer_bindings hw hc hp hwrite
  | shrBorrowBorrow he hp hr hl hge hplace hsub hav hv => rfl
  | shrBorrowLoan he hp hl hge hplace hsub hav hv => rfl
  | boolNeg he => cases he
  | u32Add he => cases he
  | new he => cases he

end BorrowCheck.LLBCA.Call

end
