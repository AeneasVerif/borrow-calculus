module

public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.FutureSequence
@[expose] public section

namespace BorrowCheck.LLBCA

theorem Env.WeakWellFormed.virtual_giveBack
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Γ₀ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {α₀ α : Lifetime} {β : Option Lifetime} {v vf : Value}
    {tf : BC.Value} {ts : List BC.Value} {Α : BC.LftSet}
    (hs : Ω.WeakWellFormed D Δ Γ₀)
    (hr : EnvRead Ω π (.virtualMutLoan α₀ α v tf ts))
    (hseq : subtypedValSequence D Δ Γ Α Ω.loanSet v (tf :: ts) vf)
    (hw : EnvWrite Ω π (.fakeMutLoan β vf) Ω') :
    Ω'.WeakWellFormed D Δ Γ₀ := by
  have hD := hs.declsWf
  obtain ⟨Ωprep, hparent⟩ :=
    hr.write_exists (new := .virtualMutLoan α₀ α vf tf ts)
  have hinner : Write (.virtualMutLoan α₀ α v tf ts) [.loan] vf
      (.virtualMutLoan α₀ α vf tf ts) :=
    .virtualMutLoan rfl rfl rfl (.base rfl rfl)
  have hwrite : EnvWrite Ω (π ++ [PathElem.loan]) vf Ωprep := EnvWrite.append hr hinner hparent
  have hread : EnvRead Ω (π ++ [PathElem.loan]) v :=
    hr.append (.virtualMutLoan rfl rfl (.base rfl rfl))
  have hprep := hseq.write_weak (Finset.Subset.refl _) hs hread hwrite
  have hnew : (Value.fakeMutLoan β vf).WeakWellFormed D Δ :=
    (hprep.read hparent.readback).1
  have hshape : (Value.virtualMutLoan α₀ α vf tf ts).toBC.shape =
      (Value.fakeMutLoan β vf).toBC.shape := by
    simp [Value.toBC, BC.Value.shape, hseq.latest_toBC]
  apply (hparent.replace hw).weak_runtime_metadata hparent.readback hprep hnew
  · exact BC.Compat.ofShapeRec (hprep.read hparent.readback).toBC hnew.toBC
      (hprep.read hparent.readback).toBC_closed hnew.toBC_closed hshape
  · intro e
    cases e with
    | var | deref | loan | bot | cycle | field i => rfl
    | ifThenElse => rfl
  · exact ⟨rfl, rfl⟩

end BorrowCheck.LLBCA

end
