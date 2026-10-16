module

public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.FutureSequence
public import BorrowCheck.LLBC.Proofs.Sim.Operand.RawRelocation
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.ActivationEndpoint

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem read_avoiding_leaf {Ω Ω' : Env} {π ρ : Path} {old new u : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω') (hu : EnvRead Ω' ρ u)
    (hn : u ≠ new) (hl : ∀ e, new.childAt e = none) :
    ∃ before, EnvRead Ω ρ before ∧
      (u = before ∨ ∃ Q, Q ≠ [] ∧ Read before Q old ∧ Write before Q new u) := by
  rcases hw.read_cases hu with ⟨hd, hs⟩ | ⟨Q, he, hq⟩ | ⟨Q, he, hQ, before, hb, hi⟩
  · exact ⟨u, hs, .inl rfl⟩
  · exact (hn (OperandSafety.read_leaf_self hl hq).2).elim
  · have hr' : EnvRead Ω (ρ ++ Q) old := he ▸ hr
    obtain ⟨v, hv, hread⟩ := hr'.split
    cases hv.det hb
    exact ⟨before, hb, .inr ⟨Q, hQ, hread, hi⟩⟩

theorem EnvWrite.clear_reservedBorrow_weak
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {f₀ f p : BC.Value} {ts : List BC.Value}
    (hs : Ω.WeakWellFormed D Δ Γ)
    (hr : EnvRead Ω π (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts))
    (hw : EnvWrite Ω π (.deadMutBorrow none f₀ f p (latestFuture p ts)) Ω') :
    Ω'.WeakWellFormed D Δ Γ := by
  -- TODO(port): proof not yet ported to the open-binders rules (function-pointer binders opened at fresh lifetimes).
  sorry

theorem EnvWrite.unwrap_loan_weak
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} {π_l : Path}
    {old current : Value}
    (hs : Ω.WeakWellFormed D Δ Γ)
    (hr : EnvRead Ω π_l old)
    (hw : EnvWrite Ω π_l current Ω')
    (hc : BC.Compat D old.toBC current.toBC)
    (hcurrent : current.WeakWellFormed D Δ)
    (hchild : ∀ e, old.childAt e = if e = .loan then some current else none)
    (hnotOrdinary : (match old with
      | .mutLoan .. | .cyclicMutLoan .. | .mutBorrow .. | .cyclicMutBorrow .. => False
      | _ => True)) :
    Ω'.WeakWellFormed D Δ Γ := by
  have hb := hw.weak_bindings hs.declsWf hs.tyVarsWf hs.bindingsWf hcurrent hr hc
  let R : Path → Path → Prop := fun π ρ =>
    (ρ = π ∧ ¬ π_l.IsPrefix π) ∨
      ∃ Q : PathElems, π = π_l ++ (PathElem.loan :: Q) ∧ ρ = π_l ++ Q
  have hback : ∀ {ρ u}, EnvRead Ω' ρ u → (u.loanId ≠ none ∨ u.mutBorrowId ≠ none) →
      ∃ π before, EnvRead Ω π before ∧ R π ρ ∧
        WeakHeads.loan before = WeakHeads.loan u ∧ WeakHeads.borrow before = WeakHeads.borrow u := by
    intro ρ u hu hptr
    rcases hw.read_cases hu with ⟨hd, hold⟩ | ⟨Q, he, hread⟩ |
      ⟨Q, he, hQ, before, hold, hwrite⟩
    · exact ⟨ρ, u, hold, .inl ⟨rfl, hd.1⟩, rfl, rfl⟩
    · exact ⟨π_l ++ (.loan :: Q), u, hr.append (Read.cons_iff.mpr
        ⟨current, by simp [hchild], hread⟩),
        .inr ⟨Q, rfl, he⟩, rfl, rfl⟩
    · have hread : Read before Q old := by
        have hr' : EnvRead Ω (ρ ++ Q) _ := he ▸ hr
        obtain ⟨root, hroot, hi⟩ := hr'.split
        cases hroot.det hold
        exact hi
      have hn : ¬ π_l.IsPrefix ρ := by
        intro hp
        have hlen := hp.2.length_le
        have he' := congrArg (fun p : Path => p.projs.length) he
        simp only [Path.append_projs, List.length_append] at he'
        have hz : Q.length = 0 := by omega
        exact hQ (List.length_eq_zero_iff.mp hz)
      exact ⟨ρ, before, hold, .inl ⟨rfl, hn⟩,
        hwrite.weak_heads_ancestor hs.declsWf hs.tyVarsWf hread hQ (hs.read hold) hc⟩
  apply hs.relocate_ordinary_heads hb R ?_ hback ?_
  · intro π u hu hordinary
    have hn : u ≠ old := by
      intro he
      subst u
      cases old with
      | mutLoan | cyclicMutLoan | mutBorrow | cyclicMutBorrow => exact hnotOrdinary.elim
      | lit | var | tuple | deadMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
      | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
      | cyclicResLoan | box | adt | bot | fnPtr => exact hordinary.elim
      | ifThenElse => exact hordinary.elim
    by_cases hp : π_l.IsPrefix π
    · obtain ⟨Q, he, hi⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current)
        hr hu hp hchild hn
      exact ⟨π_l ++ Q, u, hw.read_append.mpr hi, .inr ⟨Q, he, rfl⟩, rfl, rfl⟩
    · rcases (hw.reverse hr).read_cases hu with ⟨hd, hout⟩ | ⟨Q, he, hi⟩ |
        ⟨Q, he, hQ, after, hout, hwrite⟩
      · exact ⟨π, u, hout, .inl ⟨rfl, hp⟩, rfl, rfl⟩
      · have hpre : π_l.IsPrefix π := he ▸ ⟨rfl, ⟨Q, rfl⟩⟩
        exact (hp hpre).elim
      · have hread : Read after Q current := by
          have hr' : EnvRead Ω' (π ++ Q) current := he ▸ hw.readback
          obtain ⟨root, hroot, hi⟩ := hr'.split
          cases hroot.det hout
          exact hi
        have hheads := hwrite.weak_heads_ancestor hs.declsWf hs.tyVarsWf hread hQ
          (hout.weak_value hb) hc.symm
        exact ⟨π, after, hout, .inl ⟨rfl, hp⟩, hheads.1.symm, hheads.2.symm⟩
  · intro π ρ ρ' u u' hR hR' hu hu' hn hn'
    rcases hR with ⟨rfl, hp⟩ | ⟨Q, he, rfl⟩
    · rcases hR' with ⟨rfl, hp'⟩ | ⟨Q, he, rfl⟩
      · rfl
      · exact (hp (he ▸ ⟨rfl, ⟨.loan :: Q, rfl⟩⟩)).elim
    · rcases hR' with ⟨rfl, hp'⟩ | ⟨Q', he', rfl⟩
      · exact (hp' (he ▸ ⟨rfl, ⟨.loan :: Q, rfl⟩⟩)).elim
      · have heQ : Q = Q' :=
          (List.cons.inj (List.append_cancel_left (congrArg Path.projs (he.symm.trans he')))).2
        subst Q'
        rfl

theorem EnvWrite.unwrap_reservedLoan_weak
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} {π_l : Path}
    {vis : Bool} {ℓ : LoanId} {β₀ β : Lifetime} {f : BC.Value} {ts : List BC.Value} {current : Value}
    (hs : Ω.WeakWellFormed D Δ Γ)
    (hr : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β f ts current))
    (hw : EnvWrite Ω π_l current Ω')
    (hc : BC.Compat D (Value.cyclicResLoan vis ℓ Α_c β₀ β f ts current).toBC current.toBC) :
    Ω'.WeakWellFormed D Δ Γ :=
  hw.unwrap_loan_weak hs hr hc (hs.read hr).1
    (by intro e; cases e with | var | deref | loan | bot | cycle | field | ifThenElse => rfl) trivial

theorem Env.reservedReturn_weak
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {P : PathElems} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {β_b β' : Option Lifetime} {f b₀ b p : BC.Value} {ts ps : List BC.Value}
    {current cut vp vf : Value} {Α_c Α_p Α : BC.LftSet}
    (hs : Ω.WeakWellFormed D Δ Γ)
    (hl : EnvRead Ω π (.cyclicResLoan vis ℓ Α_c β₀ β_l f ts current))
    (hb : Read current P (.cyclicResBorrow ℓ Α_c β₀ β_b b₀ b p ps))
    (hcut : Write current P (.deadMutBorrow none b₀ b p (latestFuture p ps)) cut)
    (hsp : subtypedValSequence D Δ Γ Α_p Ω.loanSet cut (p :: ps) vp)
    (hsf : subtypedValSequence D Δ Γ Α Ω.loanSet vp (f :: ts) vf)
    (hw : EnvWrite Ω π (if vis then .fakeMutLoan β' vf else vf) Ω') :
    Ω'.WeakWellFormed D Δ Γ := by
  obtain ⟨Ωcut, hrootCut⟩ := hl.write_exists (new := .cyclicResLoan vis ℓ Α_c β₀ β_l f ts cut)
  have hwhole : Write (.cyclicResLoan vis ℓ Α_c β₀ β_l f ts current) (.loan :: P)
      (.deadMutBorrow none b₀ b p (latestFuture p ps)) (.cyclicResLoan vis ℓ Α_c β₀ β_l f ts cut) :=
    .cyclicResLoan rfl rfl rfl hcut
  have hcutEnv := EnvWrite.append hl hwhole hrootCut
  have hbEnv := hl.append (.cyclicResLoan rfl rfl hb)
  have hsCut := hcutEnv.clear_reservedBorrow_weak hs hbEnv
  have hwCut := (hsCut.read hrootCut.readback).1
  have hwp := hsp.weak_value hs.declsWf hwCut
  have hwf := hsf.weak_value hs.declsWf hwp
  have hcp := BC.Compat.ofShapeRec hwCut.toBC hwp.toBC (hsp.toBC_shape hs.declsWf hwCut)
  have hcf := BC.Compat.ofShapeRec hwp.toBC hwf.toBC (hsf.toBC_shape hs.declsWf hwp)
  have hcfuture : BC.Compat D cut.toBC (latestFuture f ts) := by
    simpa only [hsf.latest_toBC] using hcp.trans hcf
  obtain ⟨Ωbare, hbare⟩ := hrootCut.readback.write_exists (new := cut)
  have hrootCompat : BC.Compat D (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f ts cut).toBC cut.toBC := by
    cases vis with
    | false => simpa only [Value.toBC] using hcfuture.symm
    | true => simp only [Value.toBC]; exact .mutLoan rfl hcfuture.symm
  have hsBare := hbare.unwrap_reservedLoan_weak hsCut hrootCut.readback hrootCompat
  have hcutCover : Ωcut.loanSet ⊆ Ω.loanSet := by
    apply hcutEnv.loanSet_cover (Finset.Subset.refl _)
    simp [Value.loanSet, Value.loans]
  have hcurrentCover : cut.loanSet ⊆ Ω.loanSet :=
    ((hrootCut.readback.append (.cyclicResLoan rfl rfl (.base rfl rfl))).loanSet_subset).trans hcutCover
  have hbareCover := hbare.loanSet_cover hcutCover hcurrentCover
  obtain ⟨Ωhole, herase⟩ := hbare.readback.write_exists (new := .bot none cut.toBC)
  have hsHeld := herase.weak_extract hsBare hbare.readback (.refl rfl)
  have hholeCover := (herase.loanSet_subset_of_nil (by simp [Value.loans])).trans hbareCover
  have hsP := hsp.held_weak hholeCover hsHeld
  have hsF := hsf.held_weak hholeCover hsP
  have hsFinal : (Env.consAnon (if vis then .fakeMutLoan β' vf else vf) Ωhole).WeakWellFormed D Δ Γ := by
    cases vis with
    | false => exact hsF
    | true =>
        exact hsF.subtype_root (i := 0) (Α := ∅) rfl
          (.fakeMutLoanRight rfl rfl (.refl rfl)) (Finset.Subset.refl _)
  have hwFinal := hbare.replace (hrootCut.replace hw)
  have hcFinal : BC.Compat D (if vis then Value.fakeMutLoan β' vf else vf).toBC cut.toBC := by
    cases vis with
    | false => exact (hcp.trans hcf).symm
    | true =>
        simp only [↓reduceIte, Value.toBC]
        exact .mutLoan rfl (hcp.trans hcf).symm
  exact herase.weak_restore_held hwFinal hsFinal hcFinal

end BorrowCheck.LLBCA

end
