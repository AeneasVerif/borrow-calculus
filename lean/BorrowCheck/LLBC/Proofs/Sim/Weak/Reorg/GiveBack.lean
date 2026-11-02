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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω₁ Ω' : Env}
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
    (hdeadSA : bDead.StrongAdt D)
    (hwrite_b : EnvWrite Ω π_b bDead Ω₁)
    (hseq : subtypedValSequence D Δ Γ Α Ω.loanSet v ts vf)
    (hwrap : ∀ Λ, Subtype D Δ Γ ∅ Λ vf returned)
    (hreturnShape : returned.toBC.shape = l.toBC.shape)
    (hwrite_l : EnvWrite Ω₁ π_l returned Ω') : Ω'.WeakWellFormed D Δ Γ := by
  obtain ⟨Ωhole, hparent⟩ := hb.write_exists (new := bHole)
  have herase : EnvWrite Ω (π_b ++ P) (.bot none v.toBC) Ωhole :=
    EnvWrite.append hb heraseChild hparent
  have hread := hb.append hchild
  have hheld := herase.weak_extract hs hread (.refl rfl) (hs.read hread).toBCWF
  have hreserve := herase.loanSet_subset_of_nil (by simp [Value.loans])
  have hrefined := hseq.held_weak hreserve hheld
  have hlHole := (EnvWrite.read_disjoint hparent hdisj).mpr hl
  have hbHole : EnvRead (Env.consAnon vf Ωhole) (shiftPath π_b) bHole :=
    consAnon_envRead_succ.mpr hparent.readback
  have hlHeld : EnvRead (Env.consAnon vf Ωhole) (shiftPath π_l) l :=
    consAnon_envRead_succ.mpr hlHole
  have hwrite_bHole : EnvWrite Ωhole π_b bDead Ω₁ := hparent.replace hwrite_b
  have hl₁ := (EnvWrite.read_disjoint hwrite_b hdisj).mpr hl
  obtain ⟨Ωclear, hloanErase⟩ := hl₁.write_exists (new := .bot none l.toBC)
  have hbCompat : BC.Compat D b.toBC bHole.toBC :=
    OperandPreservation.write_toBC_compat heraseChild hchild
      (OperandPreservation.LayoutTree.of_weak hs.declsWf hs.tyVarsWf (hs.read hb))
      (by simp only [Value.toBC]; exact (BC.Compat.bot rfl (.refl rfl)).symm)
  have hlBot : (Value.bot none l.toBC).WeakWellFormed D Δ := (hs.read hl).toBCWF
  have hlCompat : BC.Compat D l.toBC (Value.bot none l.toBC).toBC := by
    simp only [Value.toBC]
    exact (BC.Compat.bot rfl (.refl rfl)).symm
  have hlNoPtrs : ∀ {Q r}, Read (Value.bot none l.toBC) Q r →
      r.loanId = none ∧ r.mutBorrowId = none := by
    intro Q r hr
    obtain ⟨hQ, rfl⟩ := OperandSafety.read_leaf_self (by simp [Value.childAt]) hr
    exact ⟨rfl, rfl⟩
  have hcleared : (Env.consAnon vf Ωclear).WeakWellFormed D Δ Γ :=
    hrefined.clear_pair hbHole hlHeld hbid hlid (shift_disjoint hdisj)
      (write_held hwrite_bHole) (write_held hloanErase) hdead hlBot
      (hbCompat.symm.trans hdeadCompat) hlCompat hleafb hleafl hdeadNoPtrs hlNoPtrs
      hdeadSA Value.bot_strongAdt
  have hreturned : (Env.consAnon returned Ωclear).WeakWellFormed D Δ Γ :=
    hcleared.subtype_root (i := 0) rfl (hwrap _) (Finset.Subset.refl _)
  have hretWF : returned.WeakWellFormed D Δ := hreturned.bindingsWf (.anon, returned) (by simp)
  exact hloanErase.weak_restore_held hwrite_l hreturned
    (BC.Compat.ofShapeRec hretWF.toBC (hs.read hl).toBC
      hretWF.toBC_closed (hs.read hl).toBC_closed hreturnShape)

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
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω₁ Ω' : Env}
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
  have hv := hs.read hb
  have hcore := hv.2.1.sharedCore_compat
    ((hb.append (Read.derefMutBorrow rfl rfl (.base rfl rfl))).strongAdt hs.strongAdt)
  have hdead : (Value.deadMutBorrow none tp₀ tp (vc.sharedCore D) vc.toBC).WeakWellFormed D Δ :=
    ⟨hv.1.symm, hv.2.2.1, hv.2.1.toBCWF, hv.2.2.2.1, hv.2.2.2.2, hcore,
      hcore.wf_bwd hs.declsWf hv.2.1.toBCWF⟩
  refine hs.giveBack_extracted hb hl hd
    (Read.derefMutBorrow rfl rfl (.base rfl rfl))
    (Write.derefMutBorrow rfl rfl rfl (.base rfl rfl)) rfl rfl
    (fun hr hp => hr.pointer_leaf_mutBorrow_bot hp)
    (fun hr hp => (OperandSafety.read_leaf_self (by simp [Value.childAt]) hr).2)
    hdead ?_ ?_ (Value.leaf_strongAdt (fun _ _ _ _ _ _ _ _ he => by cases he)
      (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl)) hwb hseq ?_ ?_ hwl
  · exact BC.Compat.ofShapeRec hv.toBC hdead.toBC hv.toBC_closed hdead.toBC_closed
      (by simp [Value.toBC, BC.Value.shape])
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

theorem Env.WeakWellFormed.cyclicBorrow_giveBack
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω₁ Ω' : Env}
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
    hdead ?_ ?_ (Value.leaf_strongAdt (fun _ _ _ _ _ _ _ _ he => by cases he)
      (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl)) hwb hseq ?_ ?_ hwl
  · exact BC.Compat.ofShapeRec hv.toBC hdead.toBC hv.toBC_closed hdead.toBC_closed
      (by simp [Value.toBC, BC.Value.shape])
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
