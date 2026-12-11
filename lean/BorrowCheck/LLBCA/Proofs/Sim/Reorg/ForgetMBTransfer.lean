module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldTransfer
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Pin
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ForgetMB

@[expose] public section

namespace BorrowCheck.LLBCA

/-! # Reorg-Forget-MutableBorrow: the transfer of BC's step to LLBCα

Lemma 14 of `reports/bc3-hcs-design-v17.md` (Step:1012), item (b): the source of BC's
Reorg-Forget-MutableBorrow at a place reached with `mut` is an LLBCα `.mutBorrow` (never another
representation of a BC `&β mut`: the dead, cyclic and pinned ones have a dead view, the hidden
loans are excluded at a mutable place, and the reserved ones by their dead lifetimes or by
`ClosedCycles`). -/

/-- The reserved representations never have the BC image of a mutable borrow at a live view in a
    value with closed cycles. -/
theorem Value.ReservedImage.not_mutBorrow_live {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v : Value} {β : Lifetime} {p c : BC.Ty}
    (h : v.ReservedImage (.mutBorrow (some β) p c))
    (hwf : v.WellFormed D Δ Γ ∅) (hal : v.AllValidLifetimes Γ)
    (hlocal : v.ClosedCycles) : False := by
  cases v with
  | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      cases res with
      | false =>
          cases vis with
          | false => exact (((hwf.2.2.2.2.2.2.2.2.1 rfl).leDead hwf.2.1).not_live hal.2.2.1).elim
          | true => simp [Value.ReservedImage, Value.toBC] at h
      | true => simp [Value.ReservedImage, Value.toBC] at h
  | cyclicResLoan vis =>
      cases vis with
      | false => exact ((hwf.2.1 rfl).not_live hal.2.1).elim
      | true => simp [Value.ReservedImage, Value.toBC] at h
  | cyclicResBorrow => exact hlocal.cyclicResBorrow_elim
  | resBorrow res =>
      cases res with
      | false => exact ((hwf.2.2.2.1 rfl).not_live hal.2.1).elim
      | true => simp [Value.ReservedImage, Value.toBC] at h
  | activatedResLoan | activatedResBorrow =>
      simp [Value.ReservedImage, Value.toBC] at h
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
  | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | deadShrBorrow | box | adt | variants | bot | ifThenElse | fnPtr =>
      simp [Value.ReservedImage] at h

/-- The value at a mutable place whose BC image is a mutable borrow at a live view is an LLBCα
    mutable borrow. -/
theorem mutBorrow_of_mutable_image {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {π : Path} {v : Value} {β : Lifetime} {τ_p τ_c : BC.Ty}
    (hwf : v.WellFormed D Δ Γ ∅) (hal : v.AllValidLifetimes Γ)
    (hc : Ω.ClosedCycles) (hnc : PathElem.cycle ∉ π.projs) (hr : EnvRead Ω π v)
    (hlocal : v.ClosedCycles) (hto : v.toBC = .mutBorrow (some β) τ_p τ_c) :
    ∃ ℓ α₀ τ_p₀ v_c, v = .mutBorrow ℓ α₀ (some β) τ_p₀ τ_p v_c ∧ v_c.toBC = τ_c := by
  rcases toBC_mutBorrow_inv (α := some β) hwf.fnPtrShaped hto with h | ⟨_, _, v?, rfl⟩ |
      ⟨_, _, _, _, _, rfl⟩ | hhidden
  · exact h
  · cases v? with
    | none => exact (hwf.2.1.not_live (BC.LftValid_some.mp hal.1)).elim
    | some _ => exact (hwf.2.1.not_live (BC.LftValid_some.mp hal.1)).elim
  · exact (hwf.2.1.not_live (BC.LftValid_some.mp hal.1)).elim
  · rcases hhidden with ⟨_, _, _, _, rfl⟩ | hh | hh | hh | hres
    · exact (hwf.2.2.2.2.2.2.not_live (BC.LftValid_some.mp hal.2.1)).elim
    · exact (hidden_absurd_empty hc hnc hr hwf hal (Or.inl hh)).elim
    · exact (hidden_absurd_empty hc hnc hr hwf hal (Or.inr (Or.inl hh))).elim
    · exact (hidden_absurd_empty hc hnc hr hwf hal (Or.inr (Or.inr hh))).elim
    · exact (hres.not_mutBorrow_live hwf hal hlocal).elim

/-- **The source of Reorg-Forget-MutableBorrow** (lemma 14 (b)): BC's mutable access to a
    mutable borrow at a live view is an LLBCα place reaching an LLBCα mutable borrow with the same
    view, whose promise and current have BC's promise and current as images. -/
theorem forgetMB_place {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {p : BC.Place} {ν : SymbolicId → SymbolicId} {β : Lifetime} {τ_p τ_c : BC.Ty}
    {i_r : Nat} {Pi : BC.PathElems}
    (hinj : Function.Injective ν)
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hcl : Env.ClosedCycles Ω)
    (hbc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds ν) p .mut (.mutBorrow (some β) τ_p τ_c)
      ⟨i_r, Pi⟩) :
    ∃ i_l ℓ β₀ τ_p₀ τ_p' v₀,
      Place Γ Ω p .mut (.mutBorrow ℓ β₀ (some β) τ_p₀ τ_p' v₀) ⟨i_l, BC.PathElems.toLLBCA Pi⟩ ∧
      τ_p'.substSymbolicIds ν = τ_p ∧ v₀.toBC.substSymbolicIds ν = τ_c ∧
      Env.UnfoldedPath Ω ⟨i_l, BC.PathElems.toLLBCA Pi⟩ ∧
      Env.MutablePath Ω ⟨i_l, BC.PathElems.toLLBCA Pi⟩
        (.mutBorrow ℓ β₀ (some β) τ_p₀ τ_p' v₀) := by
  obtain ⟨v, i_l, hpl, hto, hal, hu, hm⟩ :=
    access_toBC_mut_supported_of_namespace hinj hwf hhw hcl hbc
  have hr := place_envRead hpl
  obtain ⟨root, hlook, -⟩ : ∃ root, Ω.lookup i_l = some root ∧
      Read root (BC.PathElems.toLLBCA Pi) v := by
    cases hr with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook
  have hmr := hm root hlook
  have hvwf := (hwf.bindingsWf (b, root) hmem).mutRead hmr
  have hlocal : v.ClosedCycles :=
    (hcl.root hlook).read_without_cycle hmr.toRead hmr.cycleFreePath
  obtain ⟨τ_p', τ_c', hv, rfl, rfl⟩ : ∃ τ_p' τ_c', v.toBC = .mutBorrow (some β) τ_p' τ_c' ∧
      τ_p'.substSymbolicIds ν = τ_p ∧ τ_c'.substSymbolicIds ν = τ_c := by
    rw [Value.toBCWithSymbolicIds] at hto
    cases hv : v.toBC with
    | mutBorrow a x y =>
        rw [hv] at hto
        simp only [BC.Ty.substSymbolicIds, BC.Ty.mutBorrow.injEq] at hto
        obtain ⟨rfl, rfl, rfl⟩ := hto
        exact ⟨x, y, rfl, rfl, rfl⟩
    | _ =>
        rw [hv] at hto
        simp [BC.Ty.substSymbolicIds] at hto
  obtain ⟨ℓ, β₀, τ_p₀, v₀, rfl, hv₀⟩ := mutBorrow_of_mutable_image hvwf hal hcl
    (BC.PathElems.cycle_not_mem_toLLBCA Pi) hr hlocal hv
  exact ⟨i_l, ℓ, β₀, τ_p₀, τ_p', v₀, hpl, rfl, by rw [hv₀], hu, hm⟩

end BorrowCheck.LLBCA

end
