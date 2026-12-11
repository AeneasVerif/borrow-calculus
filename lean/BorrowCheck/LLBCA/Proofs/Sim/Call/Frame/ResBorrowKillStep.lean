module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Est.LiveView

/-!
# The kill-step of a reserved borrow from an endable source of its BC view (round 34)

`reports/bc3-inv-landing.md` §5 (`resBorrowSourceForm`): the reserved-borrow version of
`BC.SubtypeTF.killStep_or_live` / `BCValueEndableSource.killStep_or_live`. A reserved-borrow
type `resBorrow(a, P, β, F)` below a BC bound with the (KS) dead clauses (`BC.Ty.KSDead`) has
its kill-step `kill(Γ, β) ⊢ P ≤ F`, or a live lifetime `b ≤ β` of the bound's component above
it. By inversion of the trans-free derivation:
* Subtype-ReservedBorrow composes `P ≤ P' ≤ F' ≤ F` in `kill(Γ, β)` (the bound's reserved
  borrow, once dead, has its give-back `P' ≤ F'`);
* Subtype-ReservedBorrow-Left passes into the mutable borrow type `&β mut (F | P)` it reverses
  (`BC.SubtypeTF.killStep_or_live`);
* Subtype-Bot and -MutableLoan-RightForget carry the source's forgettability, whose
  Forgettable-ReservedBorrow head is the kill-step (`BC.Forgettable.forgetHead`);
* the -Right wrappers of the bound recurse.
BC-only; proof-side.
-/

@[expose] public section

namespace BorrowCheck.BC

private theorem value_sizeOf_pos_rbk (v : Ty) : 0 < sizeOf v := by
  cases v with
  | lit | var | mutBorrow | mutLoan | shrBorrow | shrLoan | resBorrow | resLoan | box | tuple
    | adt | cons | variants | bot | fnPtr | symbolic | ifThenElse =>
        simp
        omega

/-- The kill-step of a forgettable reserved-borrow type. -/
theorem Forgettable.resBorrow_killStep_rbk {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {inside : Bool} {a β : Option Lifetime} {P F : Ty} (hD : D.WellFormed)
    (hw : (Ty.resBorrow a P β F).WellFormed D Δ)
    (h : Forgettable D Δ Γ Α inside (.resBorrow a P β F)) :
    Subtype D Δ (Γ.killOpt β) ∅ P F := by
  have hh := h.forgetHead hD hw
  simp only [ForgetHead, LftVar.toFree?_bind_free] at hh
  exact hh.1

/-- **The kill-step of a reserved borrow against an endable-shaped bound**, or a live lifetime
    `b ≤ β` of the bound's component above it. By recursion on the bound. -/
theorem SubtypeTF.resBorrowKillStep_or_live_rbk {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {a β : Option Lifetime} {P F : Ty}
    (hw : (Ty.resBorrow a P β F).WellFormed D Δ) :
    ∀ (σ : Ty) {Γ : LftCtx} {Α : LftSet},
      SubtypeTF D Δ Γ Α (.resBorrow a P β F) σ → Ty.KSDead D Δ Γ σ →
      Subtype D Δ (Γ.killOpt β) ∅ P F ∨ ∃ b : Option Lifetime, ¬ LftDead Γ b ∧ LftGe Γ β b
  | σ, Γ, Α, h, hb => by
      cases h with
      | refl he =>
          subst he
          by_cases hd : LftDead Γ β
          · have hs := hb (by rwa [LftVar.toFree?_bind_free])
            rw [LftCtx.kill_eq_of_dead hd]
            exact .inl hs
          · exact .inr ⟨β, hd, .reflOld rfl⟩
      | @resBorrow _ _ v₀ v₁ α α' β₁ β' τ_p τ'_p τ_f τ'_f h0 h1 hle hge hp hf hwf =>
          subst h1
          injection h0 with ha hP hβ hF
          have hβ' : β₁ = β := by
            have := congrArg LftVar.toFree? hβ
            simpa only [LftVar.toFree?_bind_free] using this.symm
          subst hβ' hP hF
          by_cases hd : LftDead Γ β'
          · have hs := hb (by rwa [LftVar.toFree?_bind_free])
            have hpp : Subtype D Δ (Γ.killOpt β₁) ∅ P τ'_p := by
              refine (hp.toSubtype.mono (Ctx.Le.kill_self Γ β₁)).to_empty_alpha fun γ hγ => ?_
              cases β₁ with
              | none => simp [LftSet.filterLe] at hγ
              | some b =>
                  have hle' := (Ctx.Le.kill_self Γ (some b)).lftLe (LftSet.le_of_mem_filterLe hγ)
                  exact (LftDead.killed Γ (some b)).leDead hle'
            have hpf : Subtype D Δ (Γ.killOpt β₁) ∅ τ'_p τ'_f := hs.mono (Ctx.Le.kill_self Γ β₁)
            have hff : Subtype D Δ (Γ.killOpt β₁) ∅ τ'_f F :=
              hf.toSubtype.mono (Ctx.Le.kill_self Γ β₁)
            exact .inl (Subtype.trans hpp (Subtype.trans hpf hff))
          · exact .inr ⟨β', hd, hge⟩
      | @resBorrowLeft _ _ v₀ v₁ α β₁ τ_p τ_f h0 hd hs =>
          injection h0 with ha hP hβ hF
          have hβ' : β₁ = β := by
            have := congrArg LftVar.toFree? hβ
            simpa only [LftVar.toFree?_bind_free] using this.symm
          subst hβ' hP hF
          obtain ⟨hc, hpw, hfw, -, hβw⟩ := Ty.WellFormed.resBorrow_iff.mp hw
          exact SubtypeTF.killStep_or_live hD
            (Ty.WellFormed.mutBorrow_iff.mpr ⟨hc.symm, hfw, hpw, hβw⟩) σ hs hb
      | bot h0 _ hf _ _ =>
          subst h0
          exact .inl (Forgettable.resBorrow_killStep_rbk hD hw hf)
      | mutBorrowDeadRight _ _ hf _ _ =>
          exact .inl (Forgettable.resBorrow_killStep_rbk hD hw hf)
      | shrBorrowDeadRight _ _ hf _ =>
          exact .inl (Forgettable.resBorrow_killStep_rbk hD hw hf)
      | mutLoanRightForget h0 _ _ hf =>
          subst h0
          exact .inl (Forgettable.resBorrow_killStep_rbk hD hw hf)
      | @mutLoanRight _ _ _ _ κ _ τ' h0 h1 hs =>
          subst h0 h1
          exact SubtypeTF.resBorrowKillStep_or_live_rbk hD hw τ' hs hb
      | @shrLoanRight _ _ _ _ κ _ τ' h0 h1 hs =>
          subst h0 h1
          exact SubtypeTF.resBorrowKillStep_or_live_rbk hD hw τ' hs hb
      | @resLoanRight _ _ _ _ a' b' τ_p' τ_c' τ_f' h1 hd _ _ hs _ _ =>
          subst h1
          have hpos := value_sizeOf_pos_rbk τ_c'
          exact SubtypeTF.resBorrowKillStep_or_live_rbk hD hw _ hs (by
            simp only [Ty.KSDead] at hb ⊢
            exact hb (by rwa [LftVar.toFree?_bind_free]))
      | @resBorrowRight _ _ _ _ a' b' τ_p' τ_f' h1 hs _ =>
          subst h1
          have hlt : sizeOf (Ty.mutBorrow (b' : Option LftVar) τ_f' τ_p') <
              sizeOf (Ty.resBorrow (a' : Option LftVar) τ_p' (b' : Option LftVar) τ_f') := by
            cases a' with | none | some => simp; omega
          exact SubtypeTF.resBorrowKillStep_or_live_rbk hD hw _ hs (by
            simp only [Ty.KSDead] at hb ⊢
            exact hb)
      | _ => simp_all
termination_by σ => sizeOf σ
decreasing_by
  all_goals
    subst_vars
    simp_wf
    first
      | omega
      | exact hlt
      | (simp only [Ty.resBorrow.sizeOf_spec, Ty.mutBorrow.sizeOf_spec,
           LftVar.monadLift_eq_ofOpt] at hlt ⊢
         omega)

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **The kill-step of a reserved borrow from an endable source of its BC view** (the
    reserved-borrow twin of `BCValueEndableSource.killStep_or_live`), or a live lifetime `b ≤ β`
    of the source's bound. -/
theorem BCValueEndableSource.resBorrowKillStep_or_live_rbk {Δ : TyVarCtx} {Γ Γv : BC.LftCtx}
    {Alpha : Finset Lifetime} {a β : Option Lifetime} {P F : BC.Ty} (hD : D.WellFormed)
    (hw : (BC.Ty.resBorrow a P β F).WellFormed D Δ.toBC)
    (hτl : (BC.Ty.resBorrow a P β F).Closed)
    (hsource : BCValueEndableSource D Δ Γ Γv Alpha (.resBorrow a P β F)) :
    BC.Subtype D Δ.toBC ((Γ.kill Alpha).killOpt β) ∅ P F ∨
      ∃ b : Option Lifetime, ¬ BC.LftDead (Γ.kill Alpha) b ∧ BC.LftGe (Γ.kill Alpha) β b := by
  rcases hsource with ⟨Α, target, hs, he, hl⟩ | ⟨Α, inside, hf⟩ | ⟨Α, target, hs, hinst⟩
  · have htc := (hs.closed_iff hD).mp hτl
    exact BC.SubtypeTF.resBorrowKillStep_or_live_rbk hD hw target
      (hs.toTransFreeRec hD hw hτl htc)
      (BCValueDeadBorrow.toKSDead
        (endable_live_deadBorrow hD ((BC.Subtype.wellFormedL_iff hD hs).mp hw.toL) htc he hl))
  · exact .inl (BC.Forgettable.resBorrow_killStep_rbk hD hw hf)
  · obtain ⟨T_b, Γd, hsh, αs, τs, Α_d, inside, f, hargs, hforget, hwff, hvalf, hnef, rfl⟩ :=
      hinst
    have htc := (hs.closed_iff hD).mp hτl
    exact BC.SubtypeTF.resBorrowKillStep_or_live_rbk hD hw _ (hs.toTransFreeRec hD hw hτl htc)
      (BCValueDeadBorrow.toKSDead
        (instForgettable_deadBorrow hD hsh.nodup hsh.liveSub hargs hforget hwff hvalf hnef))

/-- At the view `∅`: the form `P ≤ F` itself. -/
theorem BCValueEndableSource.resBorrowNoneForm_rbk {Δ : TyVarCtx} {Γ Γv : BC.LftCtx}
    {Alpha : Finset Lifetime} {a : Option Lifetime} {P F : BC.Ty} (hD : D.WellFormed)
    (hw : (BC.Ty.resBorrow a P none F).WellFormed D Δ.toBC)
    (hτl : (BC.Ty.resBorrow a P none F).Closed)
    (hsource : BCValueEndableSource D Δ Γ Γv Alpha (.resBorrow a P none F)) :
    BC.Subtype D Δ.toBC (Γ.kill Alpha) ∅ P F := by
  rcases BCValueEndableSource.resBorrowKillStep_or_live_rbk (β := none) hD hw hτl hsource with
    h | ⟨b, hnd, hge⟩
  · exact h
  · exact absurd (BC.LftDead.leDead (.emptyDead rfl) hge) hnd

end BorrowCheck.LLBCA

end
