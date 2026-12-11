module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.NonOpaqueWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.SharedFreshFrame
public import BorrowCheck.LLBCA.Proofs.WfCtxP3

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem read_no_var_of_not_frozen {Γ : BC.LftCtx} {v r : Value} {P : PathElems}
    (hvars : ∀ {Q name w}, Read v Q (.var name w) → w.Frozen Γ)
    (hn : ¬ r.Frozen Γ) (hr : Read v P r) : PathElem.var ∉ P := by
  intro hm
  obtain ⟨Q, R, he⟩ := List.mem_iff_append.mp hm
  rw [he] at hr
  obtain ⟨mid, hpre, hrest⟩ := hr.split
  cases hrest with
  | ifThenElse hs hp hi => cases hp
  | base hp hv => cases hp
  | var hs hp hi =>
      subst mid
      exact hn (Value.Frozen.read (hvars hpre) hi)
  | derefBox hs hp hi => cases hp
  | derefMutBorrow hs hp hi => cases hp
  | cyclicMutBorrow hs hp hi => cases hp
  | pinnedMutBorrow hs hp hi => cases hp
  | virtualMutLoan hs hp hi => cases hp
  | fakeMutLoan hs hp hi => cases hp
  | bot hs hp hi => cases hp
  | deadShrBorrow hs hp hi => cases hp
  | deadMutBorrow hs hp hi => cases hp
  | shrLoan hs hp hi => cases hp
  | fieldTuple hs hg hp hi => cases hp
  | fieldAdt hs hg hp hi => cases hp
  | fieldVariants hs hg hp hi => cases hp
  | resLoan hs hp hi => cases hp
  | cyclicResLoan hs hp hi => cases hp
  | activatedResLoan hs hp hi => cases hp
  | activatedResBorrow hs hp hi => cases hp

theorem envRead_no_var_of_not_frozen
    {Γ : BC.LftCtx} {Ω : Env} {π : Path} {v : Value}
    (hvf : Env.VarPayloadsFrozen Γ Ω)
    (hn : ¬ v.Frozen Γ) (hr : EnvRead Ω π v) : PathElem.var ∉ π.projs := by
  cases hr with
  | base hl hr =>
      obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
      exact read_no_var_of_not_frozen (fun hr' => hvf _ hb hr') hn hr

theorem cyclic_borrow_read_no_var {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {π : Path} {ℓ : LoanId} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v : Value}
    (hw : Env.WellFormed D Δ Γ Ω) (hvf : Env.VarPayloadsFrozen Γ Ω)
    (hr : EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v)) :
    PathElem.var ∉ π.projs := by
  have hv := Env.wellFormed_read_at hw.bindingsWf hr hw.declsWf
  have hd : BC.LftDead Γ β := by
    simp only [Value.WellFormed] at hv
    exact BC.LftDead.of_extend_nil (BC.LftDead.hctx_iff.mp hv.2.1)
  apply envRead_no_var_of_not_frozen hvf ?_ hr
  intro hf
  simp only [Value.Frozen] at hf
  cases β with
  | none => exact hf.1
  | some β => exact hd.not_live (Γ.frozenLive hf.1)

/-- A writable place in a closed-cycle environment never enters an opaque
payload. Reserved-borrow jumps follow an actual source read back to its owner,
whose retained-current path prefixes that source path. -/
theorem placeEval_no_var {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γp : BC.LftCtx}
    {Ω : Env} {π π' : Path} {v v' : Value} {P : BC.Projs} {k : Capa}
    (hw : Env.WellFormed D Δ Γ Ω) (hvf : Env.VarPayloadsFrozen Γ Ω) (hc : Ω.ClosedCycles)
    (h : PlaceEval Γp Ω π v P k v' π')
    (hr : EnvRead Ω π v)
    (hsrc : PathElem.var ∉ π.projs)
    (himm : k ≠ .immut) (hderef : ∀ α, k ≠ .deref α) :
    PathElem.var ∉ π'.projs := by
  revert hr hsrc himm hderef
  induction h with
  | ifThenElse hs h ih =>
      intro hr hsrc himm hderef
      cases hs
      exact ih (hr.append (.ifThenElse rfl rfl (.base rfl rfl)))
        (by simpa using hsrc) himm hderef
  | base hp hv => exact fun _ hsrc _ _ => hsrc
  | derefBox hs hp h ih =>
      intro hr hsrc himm hderef
      cases hs
      exact ih (hr.append (.derefBox rfl rfl (.base rfl rfl)))
        (by simpa using hsrc) himm hderef
  | derefMutBorrow hs hp hcap h ih =>
      intro hr hsrc himm hderef
      cases hs
      exact ih (hr.append (.derefMutBorrow rfl rfl (.base rfl rfl)))
        (by simpa using hsrc) himm hderef
  | derefMutBorrowDerefCapa hs hp hcap hl h ih =>
      intro hr hsrc himm hderef
      exact (hderef _ hcap).elim
  | derefPinnedMutBorrow hs hp hcap h ih =>
      intro hr hsrc himm hderef
      rcases hcap with he | ⟨γ, he, hl⟩
      · exact (himm he).elim
      · exact (hderef γ he).elim
  | derefShrBorrow hs hloan hcap h ih =>
      intro hr hsrc himm hderef
      rcases hcap with he | ⟨γ, he, hl⟩
      · exact (himm he).elim
      · exact (hderef γ he).elim
  | enterSharedLoan hs hcap h ih =>
      intro hr hsrc himm hderef
      cases hs
      exact ih (hr.append (.shrLoan rfl rfl (.base rfl rfl)))
        (by simpa using hsrc) himm hderef
  | enterVirtualMutLoan hs hcap h ih =>
      intro hr hsrc himm hderef
      rcases hcap with he | ⟨γ, he⟩
      · exact (himm he).elim
      · exact (hderef γ he).elim
  | enterFakeMutLoan hs h ih =>
      intro hr hsrc himm hderef
      cases hs
      exact ih (hr.append (.fakeMutLoan rfl rfl (.base rfl rfl)))
        (by simpa using hsrc) himm hderef
  | cyclicMutLoan hs hb h ih =>
      intro hr hsrc himm hderef
      exact ih (hb.append (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
        (by simpa using cyclic_borrow_read_no_var hw hvf hb) himm hderef
  | enterVirtualBottom hs h ih =>
      intro hr hsrc himm hderef
      cases hs
      exact ih (hr.append (.bot rfl rfl (.base rfl rfl)))
        (by simpa using hsrc) himm hderef
  | enterDeadShrBorrow hs h ih =>
      intro hr hsrc himm hderef
      cases hs
      exact ih (hr.append (.deadShrBorrow rfl rfl (.base rfl rfl)))
        (by simpa using hsrc) himm hderef
  | enterDeadMutBorrow hs h ih =>
      intro hr hsrc himm hderef
      cases hs
      exact ih (hr.append (.deadMutBorrow rfl rfl (.base rfl rfl)))
        (by simpa using hsrc) himm hderef
  | fieldTuple hs hg hp h ih =>
      intro hr hsrc himm hderef
      cases hs
      exact ih (hr.append (.fieldTuple rfl hg rfl (.base rfl rfl)))
        (by simpa using hsrc) himm hderef
  | fieldAdt hs hg hp h ih =>
      intro hr hsrc himm hderef
      cases hs
      exact ih (hr.append (.fieldAdt rfl hg rfl (.base rfl rfl)))
        (by simpa using hsrc) himm hderef
  | fieldVariants hs hg hp h ih =>
      intro hr hsrc himm hderef
      cases hs
      exact ih (hr.append (.fieldVariants rfl hg rfl (.base rfl rfl)))
        (by simpa using hsrc) himm hderef
  | enterReservedLoan hs hcap h ih =>
      intro hr hsrc himm hderef
      cases hs
      exact ih (hr.append (.resLoan rfl rfl (.base rfl rfl)))
        (by simpa using hsrc) himm hderef
  | enterActivatedResLoan hs h ih =>
      intro hr hsrc himm hderef
      cases hs
      exact ih (hr.append (.activatedResLoan rfl rfl (.base rfl rfl)))
        (by simpa using hsrc) himm hderef
  | enterActivatedResBorrow hs h ih =>
      intro hr hsrc himm hderef
      cases hs
      exact ih (hr.append (.activatedResBorrow rfl rfl (.base rfl rfl)))
        (by simpa using hsrc) himm hderef
  | cyclicResBorrow hs hp hcap hl h ih =>
      intro hr hsrc himm hderef
      cases hs
      obtain ⟨π₀, vis₀, β₀, f₀, ts₀, c₀, hl₀, hprefix⟩ := hc.2 hr
      have he := hw.loanUnique hl₀ hl rfl rfl
      subst π₀
      apply ih (hl.append (.cyclicResLoan rfl rfl (.base rfl rfl))) ?_ himm hderef
      obtain ⟨suffix, he⟩ := hprefix.2
      intro hm
      apply hsrc
      rw [← he]
      exact List.mem_append_left _ hm

theorem place_no_var {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {p : BC.Place} {v : Value} {π : Path} {k : Capa}
    (hw : Env.WellFormed D Δ Γ Ω) (hvf : Env.VarPayloadsFrozen Γ Ω) (hc : Ω.ClosedCycles)
    (hp : Place Γ Ω p k v π)
    (himm : k ≠ .immut) (hderef : ∀ α, k ≠ .deref α) :
    PathElem.var ∉ π.projs := by
  cases hp with
  | base hf hl hp =>
      exact placeEval_no_var hw hvf hc hp (.base hl (.base rfl rfl)) (by simp) himm hderef

end BorrowCheck.LLBCA.Call
