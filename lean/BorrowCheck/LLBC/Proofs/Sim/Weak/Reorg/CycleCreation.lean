module

public import BorrowCheck.LLBC.Proofs.Sim.Weak.Reorg.GiveBack
@[expose] public section

namespace BorrowCheck.LLBCA

theorem Env.WeakWellFormed.create_cyclic_pair
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π_b : Path} {P_l : PathElems} {vis : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {α β : Option Lifetime} {tp₀ tp tf : BC.Value} {ts : List BC.Value}
    {vc vc' : Value}
    (hs : Ω.WeakWellFormed D Δ Γ)
    (hb : EnvRead Ω π_b (.mutBorrow ℓ α₀ α tp₀ tp vc))
    (hl : EnvRead Ω (π_b ++ (PathElem.deref :: P_l)) (.mutLoan vis ℓ α₀ α_l tf ts))
    (hinner : Write vc P_l (.cyclicMutLoan vis ℓ Α_c β tf ts) vc')
    (hw : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none tp₀ tp (vc.sharedCore D) vc'.toBC vc') Ω') :
    Ω'.WeakWellFormed D Δ Γ := by
  have hr := hb.mutBorrow_inner_read hl
  have hbwf := hs.read hb
  have hlwf := hs.read hl
  have hnLoan : (Value.cyclicMutLoan vis ℓ Α_c β tf ts).WeakWellFormed D Δ := by
    simpa only [Value.WeakWellFormed] using hlwf
  have hlShape : (Value.mutLoan vis ℓ α₀ α_l tf ts).toBC.shape =
      (Value.cyclicMutLoan vis ℓ Α_c β tf ts).toBC.shape := by
    cases vis with
    | false => simp [Value.toBC]
    | true => simp [Value.toBC, BC.Value.shape]
  have hlCompat := BC.Compat.ofShapeRec hlwf.toBC hnLoan.toBC
    hlwf.toBC_closed hnLoan.toBC_closed hlShape
  have hv' := hinner.weakWellFormed hs.declsWf hs.tyVarsWf hbwf.2.1 hnLoan hr hlCompat
  have hvcCompat := OperandPreservation.write_toBC_compat hinner hr
    (OperandPreservation.LayoutTree.of_weak hs.declsWf hs.tyVarsWf hbwf.2.1) hlCompat
  have hvcSA : vc.StrongAdt D :=
    (hb.append (Read.derefMutBorrow rfl rfl (.base rfl rfl))).strongAdt hs.strongAdt
  have hnBorrow :
      (Value.cyclicMutBorrow ℓ Α_c none tp₀ tp (vc.sharedCore D) vc'.toBC vc').WeakWellFormed D Δ :=
    have hcore := hbwf.2.1.sharedCore_compat hvcSA
    ⟨hbwf.1.symm.trans hvcCompat, .refl rfl, hv', hbwf.2.2.1, hv'.toBCWF, hbwf.2.2.2.1,
      hbwf.2.2.2.2, hcore.trans hvcCompat,
      hbwf.2.1.sharedCoreWF hvcSA hs.declsWf⟩
  have hbShape : (Value.mutBorrow ℓ α₀ α tp₀ tp vc).toBC.shape =
      (Value.cyclicMutBorrow ℓ Α_c none tp₀ tp (vc.sharedCore D) vc'.toBC vc').toBC.shape := by
    simp only [Value.toBC, BC.Value.shape, hvcCompat.toShape]
  have hbCompat := BC.Compat.ofShapeRec hbwf.toBC hnBorrow.toBC
    hbwf.toBC_closed hnBorrow.toBC_closed hbShape
  have hbindings := hw.weak_bindings hs.declsWf hs.tyVarsWf hs.bindingsWf hnBorrow hb hbCompat
  have hpair : BC.Compat D tf tp := by
    obtain ⟨π, vis₀, γ₀, γ, tf₀, ts₀, hr₀, hc⟩ := hs.mbToMl hb
    have hp := hs.loanUnique hl hr₀ rfl rfl
    rw [hp] at hr₀
    have he := hl.det hr₀
    cases he
    exact hc
  have hnewCompat : CompatType D vc' tf :=
    hvcCompat.symm.trans (hbwf.1.trans hpair.symm)
  have hnewLoan : EnvRead Ω' (π_b ++ (PathElem.cycle :: P_l))
      (.cyclicMutLoan vis ℓ Α_c β tf ts) :=
    hw.readback.append (.cyclicMutBorrow rfl rfl hinner.readback)
  have hvc'SA : vc'.StrongAdt D := hinner.strongAdt hvcSA
    (Value.leaf_strongAdt (fun _ _ _ _ _ _ _ _ he => by cases he)
      (PathElem.forall_of_cases rfl rfl rfl rfl rfl (fun _ => rfl) rfl))
  have hnewSA : (Value.cyclicMutBorrow ℓ Α_c none tp₀ tp (vc.sharedCore D) vc'.toBC vc').StrongAdt D := by
    apply Value.ReadProperty.of_children (fun _ _ _ _ _ _ _ _ he => by cases he)
    intro e c h
    cases e with
    | cycle =>
        simp only [Value.childAt, Option.some.injEq] at h
        subst h
        exact hvc'SA
    | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at h
  refine ⟨hs.declsWf, hs.tyVarsWf, hbindings, hw.strongAdt_of_new hs.strongAdt hnewSA,
    Env.cyclicPair_loanUnique hs.loanUnique hb hl hinner hw,
    Env.cyclicPair_borrowUnique hs.borrowUnique hb hinner hw, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro π vis₁ k γ₀ γ sf ss ht
    obtain ⟨π₀, hsLoan, hrel⟩ := Env.cyclicPair_mutLoanOrigin hb hinner hw ht
    obtain ⟨π_b₀, δ₀, δ, sp₀, sp, current, hsBorrow, hc⟩ := hs.mlToMb hsLoan
    have hne : π_b₀ ≠ π_b := by
      intro he
      subst π_b₀
      have hv := hb.det hsBorrow
      cases hv
      exact Env.cyclicPair_origin_ne_loan hinner hw ht hrel
        (hs.loanUnique hl hsLoan rfl rfl)
    obtain ⟨π', current', htBorrow, hrel'⟩ :=
      Env.cyclicPair_mutBorrowTarget hb hr hinner hw hsBorrow hne
    exact ⟨π', δ₀, δ, sp₀, sp, current', htBorrow, hc⟩
  · intro π k γ₀ γ sp₀ sp current ht
    obtain ⟨π₀, oldCurrent, hsBorrow, hrel⟩ :=
      Env.cyclicPair_mutBorrowOrigin hb hinner hw ht
    obtain ⟨π_l₀, vis₀, δ₀, δ, sf, ss, hsLoan, hc⟩ := hs.mbToMl hsBorrow
    have hne : π_l₀ ≠ π_b ++ (PathElem.deref :: P_l) := by
      intro he
      rw [he] at hsLoan
      have hv := hl.det hsLoan
      cases hv
      exact Env.cyclicPair_origin_ne_borrow hw ht hrel
        (hs.borrowUnique hb hsBorrow rfl rfl)
    obtain ⟨π', htLoan, hrel'⟩ := Env.cyclicPair_mutLoanTarget hb hr hinner hw hsLoan hne
    exact ⟨π', vis₀, δ₀, δ, sf, ss, htLoan, hc⟩
  · intro π vis₁ k A γ sf ss ht
    rcases Env.cyclicPair_cyclicMutLoanOrigin hb hinner hw ht with
      ⟨hpath, he⟩ | ⟨π₀, hsLoan, hrel⟩
    · cases he
      exact ⟨π_b, none, tp₀, tp, (vc.sharedCore D), vc'.toBC, vc', hw.readback, hnewCompat⟩
    · obtain ⟨π_b₀, δ, sp₀, sp, sc₀, sc, current, hsBorrow, hc⟩ := hs.cmlToCmb hsLoan
      have hne : π_b₀ ≠ π_b := by
        intro he
        rw [he] at hsBorrow
        have hv := hb.det hsBorrow
        cases hv
      obtain ⟨π', current', htBorrow, hrel'⟩ :=
        Env.cyclicPair_cyclicBorrowTarget_geometry hb hr hinner hw hsBorrow hne
      have hnewCurrent := (htBorrow.weak_value hbindings).2.1
      have holdCurrent := (hs.read hsBorrow).2.1
      exact ⟨π', δ, sp₀, sp, sc₀, sc, current', htBorrow,
        hnewCurrent.trans (holdCurrent.symm.trans hc)⟩
  · intro π k A γ sp₀ sp sc₀ sc current ht
    rcases Env.cyclicPair_cyclicMutBorrowOrigin hb hinner hw ht with
      ⟨hpath, he⟩ | ⟨π₀, oldCurrent, hsBorrow, hrel⟩
    · cases he
      exact ⟨π_b ++ (PathElem.cycle :: P_l), vis, β, tf, ts, hnewLoan, hnewCompat⟩
    · obtain ⟨π_l₀, vis₀, δ, sf, ss, hsLoan, hc⟩ := hs.cmbToCml hsBorrow
      obtain ⟨π', htLoan, hrel'⟩ :=
        Env.cyclicPair_cyclicMutLoanTarget hb hr hinner hw hsLoan
      have hnewCurrent := (ht.weak_value hbindings).2.1
      have holdCurrent := (hs.read hsBorrow).2.1
      exact ⟨π', vis₀, δ, sf, ss, htLoan,
        hnewCurrent.trans (holdCurrent.symm.trans hc)⟩

  · intro π_l π_b' res' res_b' vis' k a₀ a₁ a' b₀ b₁ a b' b p p' f f₀' f' ts ts' c hl' hb'
    obtain ⟨ρ_l, c₀, hl₀, hpath_l⟩ := Env.cyclicPair_reservedShellOrigin
      (s := .loan res' k a₀ a p vis' b₀ b f ts) hb hinner hw hl'
    obtain ⟨ρ_b, hb₀, hpath_b⟩ := Env.cyclicPair_reservedLeafOrigin hb hinner hw
      (by simp) (by simp) (by
        intro e
        cases e with
        | var | deref | loan | bot | cycle | field | ifThenElse => rfl) hb'
    exact hs.rlRbCompat hl₀ hb₀
  · intro π_l π_b' vis' k A b₀ b₁ b b' f f₀' f' p ts ts' c hl' hb'
    obtain ⟨ρ_l, c₀, hl₀, hpath_l⟩ := Env.cyclicPair_reservedShellOrigin
      (s := .cyclicLoan vis' k A b₀ b f ts) hb hinner hw hl'
    obtain ⟨ρ_b, hb₀, hpath_b⟩ := Env.cyclicPair_reservedLeafOrigin hb hinner hw
      (by simp) (by simp) (by
        intro e
        cases e with
        | var | deref | loan | bot | cycle | field | ifThenElse => rfl) hb'
    exact hs.crlCrbCompat hl₀ hb₀

end BorrowCheck.LLBCA

end
