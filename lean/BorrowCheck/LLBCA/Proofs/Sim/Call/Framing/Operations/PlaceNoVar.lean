module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Operations.NonOpaqueWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.SharedFreshFrame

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
  | base hp hv => cases hp
  | var hs hp hi =>
      subst mid
      exact hn (Value.Frozen.read (hvars hpre) hi)
  | derefBox hs hp hi => cases hp
  | derefMutBorrow hs hp hi => cases hp
  | deadMutBorrow hs hp hi => cases hp
  | deadShrBorrow hs hp hi => cases hp
  | cyclicMutBorrow hs hp hi => cases hp
  | virtualMutLoan hs hp hi => cases hp
  | fakeMutLoan hs hp hi => cases hp
  | bot hs hp hi => cases hp
  | shrLoan hs hp hi => cases hp
  | fieldTuple hs hg hp hi => cases hp
  | fieldAdt hs hg hp hi => cases hp

theorem envRead_no_var_of_not_frozen {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {π : Path} {v : Value}
    (hw : Env.WellFormed D Δ Γ Ω)
    (hn : ¬ v.Frozen Γ) (hr : EnvRead Ω π v) : PathElem.var ∉ π.projs := by
  cases hr with
  | base hl hr =>
      obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
      exact read_no_var_of_not_frozen
        (var_payload_frozen_of_wf (hw.bindingsWf _ hb)) hn hr

theorem cyclic_borrow_read_no_var {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {π : Path} {ℓ : LoanId} {β : Option Lifetime}
    {τ_p τ_c : BC.Value} {v : Value}
    (hw : Env.WellFormed D Δ Γ Ω)
    (hr : EnvRead Ω π (.cyclicMutBorrow ℓ β τ_p τ_c v)) :
    PathElem.var ∉ π.projs := by
  have hv := Env.wellFormed_read_at hw.bindingsWf hr
  have hd : BC.LftDead Γ β := by
    simp only [Value.WellFormed] at hv
    exact hv.2.1
  apply envRead_no_var_of_not_frozen hw ?_ hr
  intro hf
  simp only [Value.Frozen] at hf
  cases β with
  | none => exact hf.1
  | some β => exact hd.not_live (Γ.frozenLive hf.1)

/-- A writable place never enters an opaque payload. The only environment
jump remaining for these capabilities reaches a cyclic borrow, which cannot
occur inside a frozen opaque payload in the actual well-formed source. -/
theorem placeEval_no_var {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {π π' : Path} {v v' : Value} {P : BC.Projs} {k : Capa}
    (hw : Env.WellFormed D Δ Γ Ω)
    (h : PlaceEval Γ Ω π v P k v' π')
    (hsrc : PathElem.var ∉ π.projs)
    (himm : k ≠ .immut) (hderef : ∀ α, k ≠ .deref α) :
    PathElem.var ∉ π'.projs := by
  revert hsrc himm hderef
  induction h with
  | base hp hv => exact fun hsrc _ _ => hsrc
  | derefBox hs hp h ih =>
      intro hsrc himm hderef
      exact ih (by simpa using hsrc) himm hderef
  | derefMutBorrow hs hp hcap h ih =>
      intro hsrc himm hderef
      exact ih (by simpa using hsrc) himm hderef
  | derefMutBorrowDerefCapa hs hp hcap hl h ih =>
      intro hsrc himm hderef
      exact (hderef _ hcap).elim
  | derefShrBorrow hs hloan hp hcap h ih =>
      intro hsrc himm hderef
      rcases hcap with he | ⟨γ, he, hl⟩
      · exact (himm he).elim
      · exact (hderef γ he).elim
  | enterDeadMutBorrow hs hcap h ih =>
      intro hsrc himm hderef
      rcases hcap with he | ⟨γ, he⟩
      · exact (himm he).elim
      · exact (hderef γ he).elim
  | enterDeadShrBorrow hs hcap h ih =>
      intro hsrc himm hderef
      rcases hcap with he | ⟨γ, he⟩
      · exact (himm he).elim
      · exact (hderef γ he).elim
  | enterSharedLoan hs hcap h ih =>
      intro hsrc himm hderef
      exact ih (by simpa using hsrc) himm hderef
  | enterVirtualMutLoan hs hcap h ih =>
      intro hsrc himm hderef
      rcases hcap with he | ⟨γ, he⟩
      · exact (himm he).elim
      · exact (hderef γ he).elim
  | enterFakeMutLoan hs h ih =>
      intro hsrc himm hderef
      exact ih (by simpa using hsrc) himm hderef
  | cyclicMutLoan hs hb h ih =>
      intro hsrc himm hderef
      exact ih (by simpa using cyclic_borrow_read_no_var hw hb) himm hderef
  | enterVirtualBottom hs h ih =>
      intro hsrc himm hderef
      exact ih (by simpa using hsrc) himm hderef
  | fieldTuple hs hg hp h ih =>
      intro hsrc himm hderef
      exact ih (by simpa using hsrc) himm hderef
  | fieldAdt hs hg hp h ih =>
      intro hsrc himm hderef
      exact ih (by simpa using hsrc) himm hderef

theorem place_no_var {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {p : BC.Place} {v : Value} {π : Path} {k : Capa}
    (hw : Env.WellFormed D Δ Γ Ω) (hp : Place Γ Ω p k v π)
    (himm : k ≠ .immut) (hderef : ∀ α, k ≠ .deref α) :
    PathElem.var ∉ π.projs := by
  cases hp with
  | base hf hl hp => exact placeEval_no_var hw hp (by simp) himm hderef

end BorrowCheck.LLBCA.Call
