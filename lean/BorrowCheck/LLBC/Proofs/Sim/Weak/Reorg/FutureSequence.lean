module

public import BorrowCheck.LLBC.Proofs.Sim.Weak.Subtyping.RootSubtyping
public import BorrowCheck.LLBC.Proofs.Sim.Weak.Relocation
public import BorrowCheck.LLBC.Proofs.Sim.Operand.RawRelocation
@[expose] public section

namespace BorrowCheck.LLBCA

theorem subtypedValSequence.latest_toBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v w : Value} {τ : BC.Value} {ts : List BC.Value}
    (h : subtypedValSequence D Δ Γ Α Λ v (τ :: ts) w) : w.toBC = latestFuture τ ts := by
  induction ts generalizing Λ v τ with
  | nil =>
      obtain ⟨v', hs, ht, -, hr⟩ := h
      cases hr
      exact ht
  | cons τ' ts ih =>
      obtain ⟨v', hs, ht, -, hr⟩ := h
      exact ih hr

theorem subtypedValSequence.toBC_shape {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v w : Value} {ts : List BC.Value}
    (h : subtypedValSequence D Δ Γ Α Λ v ts w) (hD : D.WellFormed)
    (hw : v.WeakWellFormed D Δ) : v.toBC.shape = w.toBC.shape := by
  induction ts generalizing Λ v with
  | nil => cases h; rfl
  | cons τ ts ih =>
      obtain ⟨v', hs, ht, -, hr⟩ := h
      exact (hs.toBC_shape hD hw).trans (ih hr (hs.weak_compat hD hw).1)

theorem subtypedValSequence.weak_value {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v w : Value} {ts : List BC.Value}
    (h : subtypedValSequence D Δ Γ Α Λ v ts w) (hD : D.WellFormed)
    (hw : v.WeakWellFormed D Δ) : w.WeakWellFormed D Δ := by
  induction ts generalizing Λ v with
  | nil => cases h; exact hw
  | cons τ ts ih =>
      obtain ⟨v', hs, ht, -, hr⟩ := h
      exact ih hr (hs.weak_compat hD hw).1

theorem subtypedValSequence.held_weak {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Γ₀ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {Ω : Env} {v w : Value} {ts : List BC.Value}
    (h : subtypedValSequence D Δ Γ Α Λ v ts w) (hΛ : Ω.loanSet ⊆ Λ)
    (hs : (Env.consAnon v Ω).WeakWellFormed D Δ Γ₀) :
    (Env.consAnon w Ω).WeakWellFormed D Δ Γ₀ := by
  induction ts generalizing Λ v with
  | nil =>
      cases h
      exact hs
  | cons τ ts ih =>
      obtain ⟨v', hsub, htype, -, hrest⟩ := h
      have hreserve : (Env.consAnon v Ω).loanSet ⊆ Λ ∪ v.loanSet := by
        intro ℓ hℓ
        have hm : ℓ ∈ v.loanSet ∨ ℓ ∈ Ω.loanSet := by
          simpa [Env.loanSet, Env.loans, Env.bindings_consAnon, Value.loanSet] using hℓ
        rcases hm with hm | hm
        · exact Finset.mem_union_right Λ hm
        · exact Finset.mem_union_left _ (hΛ hm)
      have hnext : (Env.consAnon v' Ω).WeakWellFormed D Δ Γ₀ :=
        hs.subtype_root (i := 0) rfl hsub.reserve_source hreserve
      exact ih hrest (hΛ.trans Finset.subset_union_left) hnext

theorem Subtype.write_weak {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Γ₀ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {Ω Ω' : Env} {π : Path} {v w : Value}
    (hsub : Subtype D Δ Γ Α Λ v w) (hΛ : Ω.loanSet ⊆ Λ)
    (hs : Ω.WeakWellFormed D Δ Γ₀) (hr : EnvRead Ω π v) (hw : EnvWrite Ω π w Ω') :
    Ω'.WeakWellFormed D Δ Γ₀ := by
  have hD := hs.declsWf
  obtain ⟨Ωhole, herase⟩ := hr.write_exists (new := .bot none v.toBC)
  have hheld := herase.weak_extract hs hr (.refl rfl) (hs.read hr).toBCWF
  have hreserve := (herase.held_loanSet_subset hr).trans hΛ
  have hnew : (Env.consAnon w Ωhole).WeakWellFormed D Δ Γ₀ :=
    hheld.subtype_root (i := 0) rfl hsub hreserve
  have hv := hs.read hr
  have hwv : w.WeakWellFormed D Δ := hnew.bindingsWf (.anon, w) (by simp)
  exact herase.weak_restore_held hw hnew
    (BC.Compat.ofShapeRec hwv.toBC hv.toBC hwv.toBC_closed hv.toBC_closed (hsub.toBC_shape hs.declsWf hv).symm)

theorem subtypedValSequence.write_weak {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Γ₀ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {Ω Ω' : Env} {π : Path} {v w : Value}
    {ts : List BC.Value}
    (h : subtypedValSequence D Δ Γ Α Λ v ts w) (hΛ : Ω.loanSet ⊆ Λ)
    (hs : Ω.WeakWellFormed D Δ Γ₀) (hr : EnvRead Ω π v) (hw : EnvWrite Ω π w Ω') :
    Ω'.WeakWellFormed D Δ Γ₀ := by
  have hD := hs.declsWf
  obtain ⟨Ωhole, herase⟩ := hr.write_exists (new := .bot none v.toBC)
  have hheld := herase.weak_extract hs hr (.refl rfl) (hs.read hr).toBCWF
  have hreserve := (herase.loanSet_subset_of_nil (by simp [Value.loans])).trans hΛ
  have hnew := h.held_weak hreserve hheld
  have hv := hs.read hr
  have hwv : w.WeakWellFormed D Δ := hnew.bindingsWf (.anon, w) (by simp)
  exact herase.weak_restore_held hw hnew
    (BC.Compat.ofShapeRec hwv.toBC hv.toBC hwv.toBC_closed hv.toBC_closed (h.toBC_shape hs.declsWf hv).symm)

end BorrowCheck.LLBCA

end
