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
    {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {f₀ f p : BC.Ty} {ts : List BC.Ty}
    (hs : Ω.WeakWellFormed D Δ Γ)
    (hr : EnvRead Ω π (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts))
    (hw : EnvWrite Ω π (.deadMutBorrow none f₀ f p (latestFuture p ts) none) Ω') :
    Ω'.WeakWellFormed D Δ Γ := by
  have hwold := hs.read hr
  have hlatest := weak_latestFuture hwold.2.2.2.2.1.toL (fun _x _hx => ⟨(hwold.2.2.2.2.2 _x _hx).1.toL, (hwold.2.2.2.2.2 _x _hx).2⟩)
  have hwnew : (Value.deadMutBorrow none f₀ f p (latestFuture p ts) none).WeakWellFormed D Δ :=
    ⟨hwold.1.trans hlatest.2, hwold.2.1,
      (weak_latestFutureWF hwold.2.2.2.2.1 hwold.2.2.2.2.2).1, hwold.2.2.1, hwold.2.2.2.1, hlatest.2,
      hwold.2.2.2.2.1⟩
  have hcomp : BC.Compat D (Value.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts).toBC
      (Value.deadMutBorrow none f₀ f p (latestFuture p ts) none).toBC := by
    simp only [Value.toBC]
    exact .mutBorrow rfl rfl (.refl) (.refl)
  have hb := hw.weak_bindings hs.declsWf hs.tyVarsWf hs.bindingsWf hwnew hr hcomp
  have hback : ∀ {ρ u}, EnvRead Ω' ρ u → (u.loanId ≠ none ∨ u.mutBorrowId ≠ none) →
      ∃ before, EnvRead Ω ρ before ∧ WeakHeads.loan before = WeakHeads.loan u ∧
        WeakHeads.borrow before = WeakHeads.borrow u := by
    intro ρ u hu hi
    have hn : u ≠ .deadMutBorrow none f₀ f p (latestFuture p ts) none := by
      intro he; subst u; simp [Value.loanId, Value.mutBorrowId] at hi
    obtain ⟨before, hs', he | ⟨Q, hQ, hread, hwrite⟩⟩ :=
      read_avoiding_leaf hr hw hu hn (by intro e; simp [Value.childAt])
    · subst before; exact ⟨u, hs', rfl, rfl⟩
    · exact ⟨before, hs', hwrite.weak_heads_ancestor hs.declsWf hs.tyVarsWf hread hQ
        (hs.read hs') hcomp⟩
  have hforward : ∀ {ρ u}, EnvRead Ω ρ u → u ≠ .cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts →
      ∃ after, EnvRead Ω' ρ after ∧ WeakHeads.loan after = WeakHeads.loan u ∧
        WeakHeads.borrow after = WeakHeads.borrow u := by
    intro ρ u hu hn
    obtain ⟨after, ht, he | ⟨Q, hQ, hread, hwrite⟩⟩ :=
      read_avoiding_leaf hw.readback (hw.reverse hr) hu hn (by intro e; simp [Value.childAt])
    · subst after; exact ⟨u, ht, rfl, rfl⟩
    · exact ⟨after, ht, hwrite.weak_heads_ancestor hs.declsWf hs.tyVarsWf hread hQ
        (ht.weak_value hb) hcomp.symm⟩
  refine ⟨hs.declsWf, hs.tyVarsWf, hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro π π' k v v' hv hv' hi hi'
    obtain ⟨s, hs₀, hl, hb₀⟩ := hback hv (.inl (by rw [hi]; simp))
    obtain ⟨s', hs₁, hl', hb₁⟩ := hback hv' (.inl (by rw [hi']; simp))
    exact hs.loanUnique hs₀ hs₁
      (by simpa only [WeakHeads.loan_id, hl] using hi)
      (by simpa only [WeakHeads.loan_id, hl'] using hi')
  · intro π π' k v v' hv hv' hi hi'
    obtain ⟨s, hs₀, hl, hb₀⟩ := hback hv (.inr (by rw [hi]; simp))
    obtain ⟨s', hs₁, hl', hb₁⟩ := hback hv' (.inr (by rw [hi']; simp))
    exact hs.borrowUnique hs₀ hs₁
      (by simpa only [WeakHeads.borrow_id, hb₀] using hi)
      (by simpa only [WeakHeads.borrow_id, hb₁] using hi')
  · intro π vis k a₀ a tf ss hv
    obtain ⟨s, hs₀, hl, hb₀⟩ := hback hv (.inl (by simp [Value.loanId]))
    obtain ⟨vis₀, c₀, c, tf₀, ss₀, rfl, htf⟩ := WeakHeads.mutLoan hl
    obtain ⟨π_b, b₀, b, tp₀, tp, vc, hborrow, hc⟩ := hs.mlToMb hs₀
    rcases hborrow with hborrow | ⟨τ_c, hborrow⟩
    · obtain ⟨after, hborrow', hl', hb'⟩ := hforward hborrow (by intro he; cases he)
      obtain ⟨d₀, d, tp₀', tp', vc', rfl, htp⟩ := WeakHeads.mutBorrow hb'
      exact ⟨π_b, d₀, d, tp₀', tp', vc', Or.inl hborrow',
        BC.Compat.ofShapeRec (hv.weak_value hb).1.toL (hborrow'.weak_value hb).2.2.1.toL
          (hv.weak_value hb).1.closed (hborrow'.weak_value hb).2.2.1.closed
          (htf.symm.trans (hc.toShape.trans htp.symm))⟩
    · obtain ⟨after, hborrow', hl', hb'⟩ := hforward hborrow (by intro he; cases he)
      obtain ⟨d₀, δ, tp₀', tp', tc', vc', rfl, htp⟩ := WeakHeads.pinnedBorrow hb'
      exact ⟨π_b, d₀, δ, tp₀', tp', vc', Or.inr ⟨tc', hborrow'⟩,
        BC.Compat.ofShapeRec (hv.weak_value hb).1.toL (hborrow'.weak_value hb).2.2.2.1.toL
          (hv.weak_value hb).1.closed (hborrow'.weak_value hb).2.2.2.1.closed
          (htf.symm.trans (hc.toShape.trans htp.symm))⟩
  · intro π k b₀ b pin tp vc hv
    obtain ⟨s, hs₀, hl, hb₀⟩ := hback hv (.inr (by simp [Value.mutBorrowId]))
    obtain ⟨c₀, c, pin₀, tp₀, vc₀, rfl, htp⟩ := WeakHeads.mutBorrow hb₀
    obtain ⟨π_l, vis, a₀, a, tf, ss, hloan, hc⟩ := hs.mbToMl hs₀
    obtain ⟨after, hloan', hl', hb'⟩ := hforward hloan (by intro he; cases he)
    obtain ⟨vis', d₀, d, tf', ss', rfl, htf⟩ := WeakHeads.mutLoan hl'
    exact ⟨π_l, vis', d₀, d, tf', ss', hloan', BC.Compat.ofShapeRec (hloan'.weak_value hb).1.toL
      (hv.weak_value hb).2.2.1.toL
      (hloan'.weak_value hb).1.closed (hv.weak_value hb).2.2.1.closed (htf.trans (hc.toShape.trans htp))⟩
  · intro π vis k A a tf ss hv
    obtain ⟨s, hs₀, hl, hb₀⟩ := hback hv (.inl (by simp [Value.loanId]))
    obtain ⟨vis₀, c, tf₀, ss₀, rfl, htf⟩ := WeakHeads.cyclicLoan hl
    obtain ⟨π_b, b, tp₀, tp, tc₀, tc, vc, hborrow, hc⟩ := hs.cmlToCmb hs₀
    obtain ⟨after, hborrow', hl', hb'⟩ := hforward hborrow (by intro he; cases he)
    obtain ⟨d, tp'₀, tp', tc'₀, tc', vc', rfl, htc⟩ := WeakHeads.cyclicBorrow hb'
    exact ⟨π_b, d, tp'₀, tp', tc'₀, tc', vc', hborrow', BC.Compat.ofShapeRec (hborrow'.weak_value hb).2.2.1.toBC
      (hv.weak_value hb).1.toL
      (hborrow'.weak_value hb).2.2.1.toBC_closed (hv.weak_value hb).1.closed (htc.trans (hc.toShape.trans htf))⟩
  · intro π k A b tp₀ tp tc₀ tc vc hv
    obtain ⟨s, hs₀, hl, hb₀⟩ := hback hv (.inr (by simp [Value.mutBorrowId]))
    obtain ⟨c, sp₀, sp, sc₀, sc, vc₀, rfl, htc⟩ := WeakHeads.cyclicBorrow hb₀
    obtain ⟨π_l, vis, a, tf, ss, hloan, hc⟩ := hs.cmbToCml hs₀
    obtain ⟨after, hloan', hl', hb'⟩ := hforward hloan (by intro he; cases he)
    obtain ⟨vis', d, tf', ss', rfl, htf⟩ := WeakHeads.cyclicLoan hl'
    exact ⟨π_l, vis', d, tf', ss', hloan', BC.Compat.ofShapeRec (hv.weak_value hb).2.2.1.toBC
      (hloan'.weak_value hb).1.toL
      (hv.weak_value hb).2.2.1.toBC_closed (hloan'.weak_value hb).1.closed (htc.symm.trans (hc.toShape.trans htf.symm))⟩

  · intros; rename_i hl hr
    obtain ⟨vl, hl₀, he_l, hm_l⟩ := hback hl (.inl (by simp [Value.loanId]))
    obtain ⟨vr, hr₀, he_r, hm_r⟩ := hback hr (.inr (by simp [Value.mutBorrowId]))
    have hwl := hl.weak_value hb
    have hwr := hr.weak_value hb
    exact hs.reserved_heads hl₀ hr₀ he_l hm_r hwl.2.2.2.2.1 hwr.1 hwr.2.2.1
  · intros; rename_i hl hr
    obtain ⟨vl, hl₀, he_l, hm_l⟩ := hback hl (.inl (by simp [Value.loanId]))
    obtain ⟨vr, hr₀, he_r, hm_r⟩ := hback hr (.inr (by simp [Value.mutBorrowId]))
    have hwl := hl.weak_value hb
    have hwr := hr.weak_value hb
    exact hs.cyclic_reserved_heads hl₀ hr₀ he_l hm_r hwl.2.1 hwr.1 hwr.2.1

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
      | pinnedMutBorrow =>
          have h := hchild .deref
          simp [Value.childAt] at h
      | lit | var | tuple | deadMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
      | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
      | cyclicResLoan | box | adt | bot | fnPtr => exact hordinary.elim
      | ifThenElse | variants => exact hordinary.elim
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
    {vis : Bool} {ℓ : LoanId} {β₀ β : Lifetime} {f : BC.Ty} {ts : List BC.Ty} {current : Value}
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
    {β_b β' : Option Lifetime} {f b₀ b p : BC.Ty} {ts ps : List BC.Ty}
    {current cut vp vf : Value} {Α_c Α_p Α : BC.LftSet}
    (hs : Ω.WeakWellFormed D Δ Γ)
    (hl : EnvRead Ω π (.cyclicResLoan vis ℓ Α_c β₀ β_l f ts current))
    (hb : Read current P (.cyclicResBorrow ℓ Α_c β₀ β_b b₀ b p ps))
    (hcut : Write current P (.deadMutBorrow none b₀ b p (latestFuture p ps) none) cut)
    (hsp : subtypedValSequence D Δ Γ Α_p Ω.loanSet cut (p :: ps) vp)
    (hsf : subtypedValSequence D Δ Γ Α Ω.loanSet vp (f :: ts) vf)
    (hw : EnvWrite Ω π (if vis then .fakeMutLoan β' vf else vf) Ω') :
    Ω'.WeakWellFormed D Δ Γ := by
  obtain ⟨Ωcut, hrootCut⟩ := hl.write_exists (new := .cyclicResLoan vis ℓ Α_c β₀ β_l f ts cut)
  have hwhole : Write (.cyclicResLoan vis ℓ Α_c β₀ β_l f ts current) (.loan :: P)
      (.deadMutBorrow none b₀ b p (latestFuture p ps) none) (.cyclicResLoan vis ℓ Α_c β₀ β_l f ts cut) :=
    .cyclicResLoan rfl rfl rfl hcut
  have hcutEnv := EnvWrite.append hl hwhole hrootCut
  have hbEnv := hl.append (.cyclicResLoan rfl rfl hb)
  have hsCut := hcutEnv.clear_reservedBorrow_weak hs hbEnv
  have hwCut := (hsCut.read hrootCut.readback).1
  have hwp := hsp.weak_value hs.declsWf hwCut
  have hwf := hsf.weak_value hs.declsWf hwp
  have hcp := BC.Compat.ofShapeRec hwCut.toBC hwp.toBC
    hwCut.toBC_closed hwp.toBC_closed (hsp.toBC_shape hs.declsWf hwCut)
  have hcf := BC.Compat.ofShapeRec hwp.toBC hwf.toBC
    hwp.toBC_closed hwf.toBC_closed (hsf.toBC_shape hs.declsWf hwp)
  have hcfuture : BC.Compat D cut.toBC (latestFuture f ts) := by
    simpa only [hsf.latest_toBC] using hcp.trans hcf
  obtain ⟨Ωbare, hbare⟩ := hrootCut.readback.write_exists (new := cut)
  have hrootCompat : BC.Compat D (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f ts cut).toBC cut.toBC := by
    cases vis with
    | false => simpa only [Value.toBC] using hcfuture.symm
    | true => simp only [Value.toBC]; exact .mutLoan (α := some β_l) rfl hcfuture.symm
  have hsBare := hbare.unwrap_reservedLoan_weak hsCut hrootCut.readback hrootCompat
  have hcutCover : Ωcut.loanSet ⊆ Ω.loanSet := by
    apply hcutEnv.loanSet_cover (Finset.Subset.refl _)
    simp [Value.loanSet, Value.loans]
  have hcurrentCover : cut.loanSet ⊆ Ω.loanSet :=
    ((hrootCut.readback.append (.cyclicResLoan rfl rfl (.base rfl rfl))).loanSet_subset).trans hcutCover
  have hbareCover := hbare.loanSet_cover hcutCover hcurrentCover
  obtain ⟨Ωhole, herase⟩ := hbare.readback.write_exists (new := .bot none cut.toBC)
  have hsHeld := herase.weak_extract hsBare hbare.readback (.refl)
    (hsBare.read hbare.readback).toBCWF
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
