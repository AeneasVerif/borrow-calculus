module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.Entry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.Pop

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- A mutable access cannot jump through a shared borrow. Its only other
environment jump follows a closed cyclic pair, which has the same root. -/
theorem mutable_placeEval_root {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {π π' : Path} {v v' : Value} {P : BC.Projs}
    (hw : Env.WellFormed D Δ Γ Ω) (hc : Ω.ClosedCycles) {Γp : BC.LftCtx}
    (h : PlaceEval Γp Ω π v P .mut v' π') (hr : EnvRead Ω π v) :
    π'.pos = π.pos := by
  generalize hk : Capa.mut = k at h
  induction h with
  | ifThenElse hs h ih =>
      subst_vars
      exact ih (hr.append (.ifThenElse rfl rfl (.base rfl rfl))) rfl
  | base hp hv => rfl
  | derefBox hs hp h ih =>
      subst_vars
      exact ih (hr.append (.derefBox rfl rfl (.base rfl rfl))) rfl
  | derefMutBorrow hs hp hcap h ih =>
      subst_vars
      exact ih (hr.append (.derefMutBorrow rfl rfl (.base rfl rfl))) rfl
  | derefMutBorrowDerefCapa hs hp hcap hl h ih =>
      subst_vars
      cases hk
  | derefPinnedMutBorrow hs hp hcap h ih =>
      subst_vars
      rcases hcap with he | ⟨γ, he, hl⟩
      · cases he
      · cases he
  | derefShrBorrow hs hloan hcap h ih =>
      subst_vars
      rcases hcap with he | ⟨γ, he, hl⟩
      · cases he
      · cases he
  | enterSharedLoan hs hcap h ih =>
      subst_vars
      exact (hcap rfl).elim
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
  | @cyclicMutLoan π π_b π' v v_c v' vis ℓ Α_c α β τ_p_0 τ_p τ_bc_0 τ_bc τ_f τs P k hs hb h ih =>
      subst v
      obtain ⟨π₀, β₀, τ_p₀_0, τ_p₀, τ_c₀_0, τ_c₀, v₀, hb₀, hp⟩ := hc.1 hr
      have he : π_b = π₀ := hw.borrowUnique hb₀ hb rfl rfl
      have hi := ih (hb.append (.cyclicMutBorrow rfl rfl (.base rfl rfl))) hk
      exact hi.trans ((congrArg Path.pos he).trans hp.1)
  | @cyclicResBorrow π π_l π' v v_c v' vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' P Q k
      hs hP hcap hl h ih =>
      subst v
      obtain ⟨π₀, vis₀, β_l₀, f₀, ts₀, c₀, hl₀, hp⟩ := hc.2 hr
      have he : π_l = π₀ := hw.loanUnique hl₀ hl rfl rfl
      have hi := ih (hl.append (.cyclicResLoan rfl rfl (.base rfl rfl))) hk
      exact hi.trans ((congrArg Path.pos he).trans hp.1)
  | enterVirtualBottom hs h ih =>
      subst_vars
      exact ih (hr.append (.bot rfl rfl (.base rfl rfl))) rfl
  | enterDeadMutBorrow hs h ih =>
      subst_vars
      exact ih (hr.append (.deadMutBorrow rfl rfl (.base rfl rfl))) rfl
  | enterDeadShrBorrow hs h ih =>
      subst_vars
      exact ih (hr.append (.deadShrBorrow rfl rfl (.base rfl rfl))) rfl
  | fieldTuple hs hg hp h ih =>
      subst_vars
      exact ih (hr.append (.fieldTuple rfl hg rfl (.base rfl rfl))) rfl
  | fieldAdt hs hg hp h ih =>
      subst_vars
      exact ih (hr.append (.fieldAdt rfl hg rfl (.base rfl rfl))) rfl
  | fieldVariants hs hg hp h ih =>
      subst_vars
      exact ih (hr.append (.fieldVariants rfl hg rfl (.base rfl rfl))) rfl

/-- Source-variable lookup and closed cyclic linkage keep a mutable place
inside the current frame, not merely inside the same named-variable scope. -/
theorem mutable_place_current {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {p : BC.Place} {v : Value} {π : Path}
    (hw : Env.WellFormed D Δ Γ Ω) (hc : Ω.ClosedCycles)
    (h : Place Γ Ω p .mut v π) :
    π.pos < Ω.curFrame.bindings.length := by
  cases h with
  | base hf hl hp =>
      have he := mutable_placeEval_root hw hc hp (.base hl (.base rfl rfl))
      rw [he]
      exact Env.lt_curFrame_length_of_findVarPos hf

/-- A real mutable-place write leaves every outer binding value unchanged. -/
theorem mutable_write_outer_bindings {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {p : BC.Place} {v new : Value} {π : Path}
    (hw : Env.WellFormed D Δ Γ Ω) (hc : Ω.ClosedCycles)
    (hp : Place Γ Ω p .mut v π) (he : EnvWrite Ω π new Ω') :
    Ω'.outFrames.bindings = Ω.outFrames.bindings := by
  have hi := mutable_place_current hw hc hp
  cases he with
  | base hl hv he =>
      subst Ω'
      exact Env.outFrames_bindings_update_of_lt _ _ _ hi

/-- Moving an operand leaves every caller binding value unchanged, including
bottom metadata; the moved value itself is still returned by the operation. -/
theorem move_operand_outer_bindings {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {p : BC.Place} {v : Value}
    (hw : Env.WellFormed D Δ Γ Ω) (hc : Ω.ClosedCycles)
    (h : EvalOp D Δ Γ Ω (.move p) v Ω') :
    Ω'.outFrames.bindings = Ω.outFrames.bindings := by
  cases h with
  | move hop hp hm hcompat he => exact mutable_write_outer_bindings hw hc hp he
  | copy hop hp hc he => cases hop
  | lit hop hv he => cases hop
  | literalValue hop hv he => cases hop
  | tuple hop hv hl hs ht hlen hsteps => cases hop
  | cons hop => cases hop

end BorrowCheck.LLBCA.Call

end
