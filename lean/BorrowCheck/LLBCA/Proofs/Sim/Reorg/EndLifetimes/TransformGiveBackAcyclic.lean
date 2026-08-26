import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.TransformGiveBack
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.PreserveEnv
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SequenceLinksBorrowEdge

namespace BorrowCheck.LLBCA

theorem Env.giveBack_sameOuter_movedEdge
    {Ω : Env} {π_l : BC.Path}
    {vis₀ : Bool} {ℓ₀ k k' : LoanId} {α₀ α_l γ₀ : Lifetime}
    {γ : Option Lifetime}
    {τ_f σ_p : BC.Value} {τs : List BC.Value}
    {current : Value}
    {sourceOuter targetOuter targetInner : BC.Path}
    {Q' R : BC.PathElems}
    (hloan : EnvRead Ω π_l
      (.mutLoan vis₀ ℓ₀ α₀ α_l τ_f τs))
    (hsourceOuter : EnvRead Ω sourceOuter
      (.mutBorrow k γ₀ γ σ_p current))
    (houterSame : targetOuter = sourceOuter)
    (hinnerNested :
      targetInner = targetOuter ++ (.deref :: R))
    (htargetMoved :
      targetInner = π_l ++ Q')
    (hforward : BorrowDep Ω ℓ₀ k') :
    BorrowDep Ω k k' := by
  have houterPrefixLoan :
      BC.Path.IsPrefix sourceOuter π_l := by
    subst targetOuter
    rw [htargetMoved] at hinnerNested
    have houterTargetPrefix :
        BC.Path.IsPrefix sourceOuter
          (π_l ++ Q') :=
      ⟨(congrArg BC.Path.pos hinnerNested).symm,
        by
          have hp := congrArg BC.Path.projs hinnerNested
          exact ⟨.deref :: R, hp.symm⟩⟩
    have hπlTarget :
        BC.Path.IsPrefix π_l (π_l ++ Q') :=
      ⟨rfl, ⟨Q', rfl⟩⟩
    have hpaths :=
      List.prefix_or_prefix_of_prefix
        houterTargetPrefix.2 hπlTarget.2
    rcases hpaths with houterπl | hπlOuter
    · exact ⟨houterTargetPrefix.1, houterπl⟩
    · have hπlOuterPath :
          BC.Path.IsPrefix π_l sourceOuter :=
        ⟨houterTargetPrefix.1.symm, hπlOuter⟩
      have heq :=
        hloan.mutLoan_prefix_eq hsourceOuter hπlOuterPath
      have hvalue := heq.2
      simp at hvalue
  have hneq : π_l ≠ sourceOuter := by
    intro heq
    have hsourceAtLoan : EnvRead Ω π_l
        (.mutBorrow k γ₀ γ σ_p current) := by
      rw [heq]
      exact hsourceOuter
    have hvalue := EnvRead.det hloan hsourceAtLoan
    simp at hvalue
  obtain ⟨T, hpath, hinnerOuterLoan⟩ :=
    hsourceOuter.mutBorrow_prefix_inner
      hloan houterPrefixLoan hneq
  have hreverse : BorrowDep Ω k ℓ₀ :=
    Relation.TransGen.single
      (.mutLoan rfl rfl hsourceOuter hinnerOuterLoan)
  exact hreverse.trans hforward


theorem Env.giveBack_directBorrowDepOrigin (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : BC.Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {α₀ α_l : Lifetime}
    {α_b β : Option Lifetime}
    {τ_p τ_c τ_f : BC.Value} {τs : List BC.Value}
    {source target : Value}
    (hwf : Env.WellFormed D Δ Γ Ω)
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ₀ α₀ α_b τ_p source))
    (hloan : EnvRead Ω π_l
      (.mutLoan vis₀ ℓ₀ α₀ α_l τ_f τs))
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    {ℓ ℓ' : LoanId}
    (hdep : DirectBorrowDep Ω₂ ℓ ℓ') :
    BorrowDep Ω ℓ ℓ' := by
  have hsourceUnique : source.MutBorrowUnique := by
    intro Q Q' k γ₀ γ'₀ γ γ' σ_p σ'_p
        current current' hread hread'
    have hpath :=
      hwf.mbUnique
        (hborrow.append (.derefMutBorrow rfl rfl hread))
        (hborrow.append (.derefMutBorrow rfl rfl hread'))
    have hp := congrArg BC.Path.projs hpath
    have hp' := List.append_cancel_left (as := π_b.projs) hp
    exact List.cons.inj hp' |>.2
  cases hdep with
  | @mutLoan π Q vis sourceId targetId γ₀ γ
      δ₀ δ σ_p σ_f σs current hs ht houter hinner =>
      subst sourceId
      subst targetId
      obtain ⟨sourceOuter, ε₀, ε, θ_p, sourceCurrent,
          hsourceOuter, hfixed, hpromise, houterRet⟩ :=
        Env.giveBack_mutBorrowOriginFull hwf hborrow
          hwrite_b hwrite_l hlinks houter
      have htargetInner :=
        houter.append (.derefMutBorrow rfl rfl hinner)
      obtain ⟨sourceInner, vis_s, ζ, ζs, hsourceInner,
          hle, hfuture, hinnerRet⟩ :=
        Env.giveBack_mutLoanOrigin hborrow hwrite_b hwrite_l
          hlinks htargetInner
      cases houterRet with
      | same houterEq =>
          cases hinnerRet with
          | same hinnerEq =>
              have hsourceInnerPath :
                  sourceInner =
                    sourceOuter ++ (.deref :: Q) := by
                calc
                  sourceInner = π ++ (.deref :: Q) :=
                    hinnerEq.symm
                  _ = sourceOuter ++ (.deref :: Q) := by
                    rw [houterEq]
              rw [hsourceInnerPath] at hsourceInner
              have hinnerRead :=
                hsourceOuter.mutBorrow_inner_read hsourceInner
              exact Relation.TransGen.single
                (.mutLoan rfl rfl hsourceOuter hinnerRead)
          | @moved R R' hsourceMoved htargetMoved hbranches =>
              have hsourceMovedRead := hsourceInner
              rw [hsourceMoved] at hsourceMovedRead
              have hsourceLocal :=
                hborrow.mutBorrow_inner_read hsourceMovedRead
              have hforward : BorrowDep Ω ℓ₀ ℓ' :=
                Relation.TransGen.single
                  (.mutLoan rfl rfl hborrow hsourceLocal)
              exact Env.giveBack_sameOuter_movedEdge
                hloan hsourceOuter houterEq rfl
                  htargetMoved hforward
      | @moved R R' hsourceMoved htargetMoved hbranches =>
          cases hinnerRet with
          | same hinnerEq =>
              have hinnerPath :
                  sourceInner =
                    π_l ++ R' ++ (.deref :: Q) := by
                rw [← hinnerEq, htargetMoved]
                rfl
              have hπlPrefix :
                  BC.Path.IsPrefix π_l sourceInner := by
                rw [hinnerPath]
                exact ⟨rfl,
                  ⟨R' ++ (.deref :: Q), by
                    simp [List.append_assoc]⟩⟩
              have heq :=
                hloan.mutLoan_prefix_eq hsourceInner hπlPrefix
              rw [hinnerPath] at heq
              have hp := congrArg BC.Path.projs heq.1
              simp at hp
          | moved hsourceMoved' htargetMoved' hbranches' =>
              rw [htargetMoved] at houter
              obtain ⟨R₀, rfl, houterLocal⟩ :=
                hwrite_l.read_written.givenBack_inner_read houter (by simp)
              have hedge : target.BorrowEdge ℓ ℓ' :=
                .mutLoan houterLocal hinner
              cases hlinks.borrowEdgeOrigin hD
                (hwf.readValue hborrow).2.2.1 hsourceUnique hedge with
              | @mutLoan A B vis_s η₀ η κ_p sourceCurrent
                  θ₀ θ κ_f κs hsourceOuterLocal hsourceInnerLocal =>
                  exact Relation.TransGen.single
                    (.mutLoan rfl rfl
                      (hborrow.append
                        (.derefMutBorrow rfl rfl hsourceOuterLocal))
                      hsourceInnerLocal)
              | @mutBorrow A B η₀ θ₀ η θ κ_p ρ_p
                  sourceCurrent sourceInnerLocal
                  hsourceOuterLocal hsourceInnerLocal =>
                  exact Relation.TransGen.single
                    (.mutBorrow rfl rfl
                      (hborrow.append
                        (.derefMutBorrow rfl rfl hsourceOuterLocal))
                      hsourceInnerLocal)
  | @mutBorrow π Q sourceId targetId γ₀ δ₀ γ δ
      σ_p σ'_p current inner hs ht houter hinner =>
      subst sourceId
      subst targetId
      obtain ⟨sourceOuter, ε₀, ε, θ_p, sourceCurrent,
          hsourceOuter, hfixed, hpromise, houterRet⟩ :=
        Env.giveBack_mutBorrowOriginFull hwf hborrow
          hwrite_b hwrite_l hlinks houter
      have htargetInner :=
        houter.append (.derefMutBorrow rfl rfl hinner)
      obtain ⟨sourceInner, ζ₀, ζ, κ_p, sourceInnerCurrent,
          hsourceInner, hfixedInner, hpromiseInner, hinnerRet⟩ :=
        Env.giveBack_mutBorrowOriginFull hwf hborrow
          hwrite_b hwrite_l hlinks htargetInner
      cases houterRet with
      | same houterEq =>
          cases hinnerRet with
          | same hinnerEq =>
              have hsourceInnerPath :
                  sourceInner =
                    sourceOuter ++ (.deref :: Q) := by
                calc
                  sourceInner = π ++ (.deref :: Q) :=
                    hinnerEq.symm
                  _ = sourceOuter ++ (.deref :: Q) := by
                    rw [houterEq]
              rw [hsourceInnerPath] at hsourceInner
              have hinnerRead :=
                hsourceOuter.mutBorrow_inner_read hsourceInner
              exact Relation.TransGen.single
                (.mutBorrow rfl rfl hsourceOuter hinnerRead)
          | @moved R R' hsourceMoved htargetMoved hbranches =>
              have hsourceMovedRead := hsourceInner
              rw [hsourceMoved] at hsourceMovedRead
              have hsourceLocal :=
                hborrow.mutBorrow_inner_read hsourceMovedRead
              have hforward : BorrowDep Ω ℓ₀ ℓ' :=
                Relation.TransGen.single
                  (.mutBorrow rfl rfl hborrow hsourceLocal)
              exact Env.giveBack_sameOuter_movedEdge
                hloan hsourceOuter houterEq rfl
                  htargetMoved hforward
      | @moved R R' hsourceMoved htargetMoved hbranches =>
          cases hinnerRet with
          | same hinnerEq =>
              have hinnerPath :
                  sourceInner =
                    π_l ++ R' ++ (.deref :: Q) := by
                rw [← hinnerEq, htargetMoved]
                rfl
              have hπlPrefix :
                  BC.Path.IsPrefix π_l sourceInner := by
                rw [hinnerPath]
                exact ⟨rfl,
                  ⟨R' ++ (.deref :: Q), by
                    simp [List.append_assoc]⟩⟩
              have heq :=
                hloan.mutLoan_prefix_eq hsourceInner hπlPrefix
              rw [hinnerPath] at heq
              have hp := congrArg BC.Path.projs heq.1
              simp at hp
          | moved hsourceMoved' htargetMoved' hbranches' =>
              rw [htargetMoved] at houter
              obtain ⟨R₀, rfl, houterLocal⟩ :=
                hwrite_l.read_written.givenBack_inner_read houter (by simp)
              have hedge : target.BorrowEdge ℓ ℓ' :=
                .mutBorrow houterLocal hinner
              cases hlinks.borrowEdgeOrigin hD
                (hwf.readValue hborrow).2.2.1 hsourceUnique hedge with
              | @mutLoan A B vis_s η₀ η κ_p sourceCurrent
                  θ₀ θ κ_f κs hsourceOuterLocal hsourceInnerLocal =>
                  exact Relation.TransGen.single
                    (.mutLoan rfl rfl
                      (hborrow.append
                        (.derefMutBorrow rfl rfl hsourceOuterLocal))
                      hsourceInnerLocal)
              | @mutBorrow A B η₀ θ₀ η θ κ_p ρ_p
                  sourceCurrent sourceInnerLocal
                  hsourceOuterLocal hsourceInnerLocal =>
                  exact Relation.TransGen.single
                    (.mutBorrow rfl rfl
                      (hborrow.append
                        (.derefMutBorrow rfl rfl hsourceOuterLocal))
                      hsourceInnerLocal)

theorem Env.giveBack_borrowAcyclic {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Λ : Finset LoanId}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : BC.Path}
    {vis₀ : Bool} {ℓ₀ : LoanId} {α₀ α_l : Lifetime}
    {α_b β : Option Lifetime}
    {τ_p τ_c τ_f : BC.Value} {τs : List BC.Value}
    {source target : Value}
    (hwf : Env.WellFormed D Δ Γ Ω)
    (hacyc : Env.BorrowAcyclic Ω)
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ₀ α₀ α_b τ_p source))
    (hloan : EnvRead Ω π_l
      (.mutLoan vis₀ ℓ₀ α₀ α_l τ_f τs))
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target) :
    Env.BorrowAcyclic Ω₂ :=
  hacyc.of_direct_origin (fun hdep =>
    Env.giveBack_directBorrowDepOrigin hwf.declsWf hwf hborrow hloan
      hwrite_b hwrite_l hlinks hdep)

theorem Env.giveBack_shrBorrowOrigin {Δ : TyVarCtx}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l π : BC.Path}
    {ℓ₀ : LoanId} {α₀ : Lifetime} {α_b : Option Lifetime}
    {τ_p τ_c : BC.Value} {source target : Value}
    {β : Option Lifetime}
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ₀ α₀ α_b τ_p source))
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    {ℓ : LoanId} {P : Projs} {γ₀ : Lifetime}
    {τ₀ : BC.Value} {γ : Option Lifetime} {τ : BC.Value}
    (hread : EnvRead Ω₂ π
      (.shrBorrow ℓ P γ₀ τ₀ γ τ)) :
    ∃ π₀ δ σ,
      EnvRead Ω π₀ (.shrBorrow ℓ P γ₀ τ₀ δ σ) ∧
      BC.LftLe Γ γ δ ∧
      BC.SharedSubtype D Δ.toBC Γ σ τ ∧
      Env.GivenBack π_b π_l π₀ π := by
  rcases hwrite_l.read_cases hread with
    ⟨hdisj, hsource⟩ |
    ⟨S, hπ, hnew⟩ |
    ⟨S, hπ, hS, old, hold, hwriteOld⟩
  · exact ⟨π, γ, τ,
      hwrite_b.returnBorrow_shrBorrowOrigin hsource,
      .refl rfl, .refl rfl, .same rfl⟩
  · obtain ⟨R, rfl, hinner⟩ :=
      hnew.givenBack_inner_return (by simp)
    obtain ⟨R₀, δ, σ, hsource, hbranches, hle, hsub⟩ :=
      hlinks.sharedBorrowOrigins.read hinner
    exact ⟨π_b ++ (.deref :: R₀), δ, σ,
      hborrow.append (.derefMutBorrow rfl rfl hsource),
      hle, hsub, .moved rfl hπ
        ((PathElems.branches_givenBack vis_l R).trans
          hbranches.symm)⟩
  · exact (hwriteOld.shrBorrow_not_ancestor hS).elim

theorem Env.giveBack_noHardShrBorrow {Δ : TyVarCtx}
    {Ω Ω₁ Ω₂ : Env} {π_b π_l : BC.Path}
    {ℓ₀ : LoanId} {α₀ : Lifetime} {α_b : Option Lifetime}
    {τ_p τ_c : BC.Value} {source target : Value}
    {β : Option Lifetime}
    (hborrow : EnvRead Ω π_b
      (.mutBorrow ℓ₀ α₀ α_b τ_p source))
    (hwrite_b : EnvWrite Ω π_b
      (.deadMutBorrow none τ_p τ_c none) Ω₁)
    {vis_l : Bool}
    (hwrite_l : EnvWrite Ω₁ π_l
      (if vis_l then Value.fakeMutLoan β target else target) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Λ source target)
    (hnosb : Ω.NoHardShrBorrow Alpha) :
    Ω₂.NoHardShrBorrow Alpha := by
  intro π ℓ P γ₀ τ₀ γ τ hread
  obtain ⟨π₀, δ, σ, hsource, hle, hsub, hreturned⟩ :=
    Env.giveBack_shrBorrowOrigin hborrow hwrite_b hwrite_l
      hlinks hread
  exact hnosb hsource

end BorrowCheck.LLBCA
