module

public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.DropPair
@[expose] public section

namespace BorrowCheck.LLBCA

private theorem shift_disjoint {p q : Path} (h : Path.Disjoint p q) :
    Path.Disjoint (shiftPath p) (shiftPath q) := by
  constructor
  · intro hp
    exact h.1 ⟨Nat.add_right_cancel hp.1, hp.2⟩
  · intro hp
    exact h.2 ⟨Nat.add_right_cancel hp.1, hp.2⟩

private theorem write_held {Ω Ω' : Env} {π : Path} {v w : Value}
    (h : EnvWrite Ω π v Ω') :
    EnvWrite (Env.consAnon w Ω) (shiftPath π) v (Env.consAnon w Ω') := by
  cases π with
  | mk i P =>
      simpa only [Env.consAnonList, List.length_cons, List.length_nil, Nat.zero_add,
        Nat.add_comm, shiftPath] using h.consAnonList (held := [w])

theorem Env.WeakWellFormed.giveBack_extracted
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ Ω' : Env}
    {π_b π_l : Path} {P : PathElems} {b bHole bDead l v vf returned : Value}
    {ℓ : LoanId} {Α : BC.LftSet} {ts : List BC.Value}
    (hs : Ω.WeakWellFormed D Δ Γ) (hb : EnvRead Ω π_b b) (hl : EnvRead Ω π_l l)
    (hdisj : Path.Disjoint π_b π_l)
    (hchild : Read b P v) (heraseChild : Write b P (.bot none v.toBC) bHole)
    (hbid : bHole.mutBorrowId = some ℓ) (hlid : l.loanId = some ℓ)
    (hleafb : ∀ {Q r}, Read bHole Q r →
      (r.loanId ≠ none ∨ r.mutBorrowId ≠ none) → r = bHole)
    (hleafl : ∀ {Q r}, Read l Q r →
      (r.loanId ≠ none ∨ r.mutBorrowId ≠ none) → r = l)
    (hdead : bDead.WeakWellFormed D Δ)
    (hdeadCompat : BC.Compat D b.toBC bDead.toBC)
    (hdeadNoPtrs : ∀ {Q r}, Read bDead Q r → r.loanId = none ∧ r.mutBorrowId = none)
    (hwrite_b : EnvWrite Ω π_b bDead Ω₁)
    (hseq : subtypedValSequence D Δ Γ Α Ω.loanSet v ts vf)
    (hwrap : ∀ Λ, Subtype D Δ Γ ∅ Λ vf returned)
    (hreturnShape : returned.toBC.shape = l.toBC.shape)
    (hwrite_l : EnvWrite Ω₁ π_l returned Ω') : Ω'.WeakWellFormed D Δ Γ := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

theorem Read.pointer_leaf_mutBorrow_bot {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {tp₀ tp tc : BC.Value} {P : PathElems} {r : Value}
    (h : Read (.mutBorrow ℓ α₀ α tp₀ tp (.bot none tc)) P r)
    (hp : r.loanId ≠ none ∨ r.mutBorrowId ≠ none) :
    r = .mutBorrow ℓ α₀ α tp₀ tp (.bot none tc) := by
  cases P with
  | nil => exact h.det (.base rfl rfl)
  | cons e P =>
      obtain ⟨u, hu, hr⟩ := Read.cons_iff.mp h
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hu
          subst u
          obtain ⟨hP, rfl⟩ := OperandSafety.read_leaf_self (by simp [Value.childAt]) hr
          simp [Value.loanId, Value.mutBorrowId] at hp
      | var | loan | bot | cycle | field i => simp [Value.childAt] at hu
      | ifThenElse => simp [Value.childAt] at hu

theorem Read.pointer_leaf_cyclicBorrow_bot {ℓ : LoanId} {α : Option Lifetime}
    {tp₀ tp tc₀ tc τ : BC.Value} {P : PathElems} {r : Value}
    (h : Read (.cyclicMutBorrow ℓ Α_c α tp₀ tp tc₀ tc (.bot none τ)) P r)
    (hp : r.loanId ≠ none ∨ r.mutBorrowId ≠ none) :
    r = .cyclicMutBorrow ℓ Α_c α tp₀ tp tc₀ tc (.bot none τ) := by
  cases P with
  | nil => exact h.det (.base rfl rfl)
  | cons e P =>
      obtain ⟨u, hu, hr⟩ := Read.cons_iff.mp h
      cases e with
      | cycle =>
          simp only [Value.childAt, Option.some.injEq] at hu
          subst u
          obtain ⟨hP, rfl⟩ := OperandSafety.read_leaf_self (by simp [Value.childAt]) hr
          simp [Value.loanId, Value.mutBorrowId] at hp
      | var | deref | loan | bot | field i => simp [Value.childAt] at hu
      | ifThenElse => simp [Value.childAt] at hu

theorem Env.WeakWellFormed.mutBorrow_giveBack
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ Ω' : Env}
    {π_b π_l : Path} {vis : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime}
    {α β : Option Lifetime} {tp₀ tp tf : BC.Value} {ts : List BC.Value}
    {vc vf : Value} {Α : BC.LftSet}
    (hs : Ω.WeakWellFormed D Δ Γ)
    (hb : EnvRead Ω π_b (.mutBorrow ℓ α₀ α tp₀ tp vc))
    (hl : EnvRead Ω π_l (.mutLoan vis ℓ α₀ α_l tf ts))
    (hd : Path.Disjoint π_b π_l)
    (hwb : EnvWrite Ω π_b (.deadMutBorrow none tp₀ tp (vc.sharedCore D) vc.toBC) Ω₁)
    (hseq : subtypedValSequence D Δ Γ Α Ω.loanSet vc (tf :: ts) vf)
    (hwl : EnvWrite Ω₁ π_l (if vis then .fakeMutLoan β vf else vf) Ω') :
    Ω'.WeakWellFormed D Δ Γ := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

theorem Env.WeakWellFormed.cyclicBorrow_giveBack
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ Ω' : Env}
    {π_b π_l : Path} {vis : Bool} {ℓ : LoanId} {α β : Option Lifetime}
    {tp₀ tp tc₀ tc tf : BC.Value} {ts : List BC.Value} {vc vf : Value} {Α : BC.LftSet}
    (hs : Ω.WeakWellFormed D Δ Γ)
    (hb : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β tp₀ tp tc₀ tc vc))
    (hl : EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c α tf ts))
    (hd : Path.Disjoint π_b π_l)
    (hwb : EnvWrite Ω π_b (.deadMutBorrow none tp₀ tp tc₀ tc) Ω₁)
    (hseq : subtypedValSequence D Δ Γ Α Ω.loanSet vc (tf :: ts) vf)
    (hwl : EnvWrite Ω₁ π_l (if vis then .fakeMutLoan α vf else vf) Ω') :
    Ω'.WeakWellFormed D Δ Γ := by
  have hv := hs.read hb
  have hdead : (Value.deadMutBorrow none tp₀ tp tc₀ tc).WeakWellFormed D Δ :=
    ⟨hv.1, hv.2.2.2.1, hv.2.2.2.2⟩
  refine hs.giveBack_extracted hb hl hd
    (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
    (Write.cyclicMutBorrow rfl rfl rfl (.base rfl rfl)) rfl rfl
    (fun hr hp => hr.pointer_leaf_cyclicBorrow_bot hp)
    (fun hr hp => (OperandSafety.read_leaf_self (by simp [Value.childAt]) hr).2)
    hdead ?_ ?_ hwb hseq ?_ ?_ hwl
  · exact BC.Compat.ofShapeRec hv.toBC hdead.toBC (by simp [Value.toBC, BC.Value.shape])
  · intro Q r hr
    obtain ⟨hQ, rfl⟩ := OperandSafety.read_leaf_self (by simp [Value.childAt]) hr
    exact ⟨rfl, rfl⟩
  · intro Λ
    cases vis with
    | false => exact .refl rfl
    | true => exact .fakeMutLoanRight rfl rfl (.refl rfl)
  · cases vis with
    | false => simp [Value.toBC, hseq.latest_toBC]
    | true => simp [Value.toBC, BC.Value.shape, hseq.latest_toBC]

end BorrowCheck.LLBCA

end
