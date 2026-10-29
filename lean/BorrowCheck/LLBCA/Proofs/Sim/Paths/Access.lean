module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Environment
public import BorrowCheck.LLBCA.Proofs.Sim.Core.TypeInversion
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Place
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.MutablePaths
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.Held
public import BorrowCheck.LLBCA.Proofs.Typing.LatestFuture
public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.LLBCA.Proofs.Sim.Core.NamespacePermutation
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.OpenBinders

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

private theorem BC.Values.AllValidLifetimes.of_getElem?
    {Γ : LftCtx} {τs : List BC.Value} {i : Nat} {τ : BC.Value}
    (hal : BC.Values.AllValidLifetimes Γ τs)
    (hget : τs[i]? = some τ) :
    τ.AllValidLifetimes Γ := by
  exact hal τ (List.mem_of_getElem? hget)

/-- **Under `Env.ClosedCycles`, BC can never reach a cyclic mutable loan.**

    A cyclic mutable loan lies inside its own cyclic mutable borrow, and a
    cyclic mutable borrow's retained value is hidden from BC (`Value.toBC` maps
    it to a plain mutable borrow), so it can only be entered through a `cycle`
    projection. Any path that avoids `cycle` therefore cannot end on a cyclic
    mutable loan — which is what makes the hidden-cyclic alternative of the
    `ToBC` inversions refutable *here*, where the concrete-loan refutation
    (dead vs. live) fails because a cyclic loan's lifetime is optional. -/
theorem Env.ClosedCycles.cyclicMutLoan_absurd {Ω : Env} {π : Path}
    (hclosed : Env.ClosedCycles Ω) (hnc : PathElem.cycle ∉ π.projs)
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hread : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c α τ_f τs)) : False := by
  obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, _, hpos, hprefix⟩ := hclosed.1 hread
  exact hnc (hprefix.subset (by simp))

/-- The hidden-loan alternatives of the `ToBC` inversions, refuted together: a
    hidden concrete mutable loan by the dead/live clash on its current lifetime,
    a hidden *cyclic* one — whose lifetime is optional, so that clash is
    unavailable — by `Env.ClosedCycles`. -/
theorem hiddenLoan_absurd {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {Ω : Env}
    {allowDead : Bool}
    {π : Path} {v : Value} {τ : BC.Value}
    (hclosed : Env.ClosedCycles Ω)
    (hnc : PathElem.cycle ∉ π.projs) (hread : EnvRead Ω π v)
    (hwf : v.WellFormed D Δ Γ Α allowDead) (hal : Value.AllValidLifetimes Γ v)
    (h : v.HiddenMutLoan τ ∨ v.HiddenCyclicMutLoan τ) : False := by
  rcases h with hhid | hcyc
  · exact hhid.absurd hwf hal
  · obtain ⟨ℓ, Α_c, α, τ_f, τs, rfl, -⟩ := hcyc
    exact hclosed.cyclicMutLoan_absurd hnc hread

/-- The *three* hidden-loan alternatives of the `ToBC` inversions, refuted
    together at the empty subtyping index. A hidden **shared** loan is
    refuted outright: at `allowDead = false` `Value.WellFormed` justifies one
    only by an enclosing shared loan recorded in `Α`, and `Α = ∅` here. The
    deadness disjunct is unavailable in that mode, which is exactly the
    property it was introduced for — outside `Reorg-EndLifetimes` a hidden
    shared loan is only ever reachable *underneath* a visible one, so it is
    never reachable at an `Α = ∅` position. -/
theorem hidden_absurd_empty {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {π : Path} {v : Value} {τ : BC.Value}
    (hclosed : Env.ClosedCycles Ω)
    (hnc : PathElem.cycle ∉ π.projs) (hread : EnvRead Ω π v)
    (hwf : v.WellFormed D Δ Γ ∅) (hal : Value.AllValidLifetimes Γ v)
    (h : v.HiddenMutLoan τ ∨ v.HiddenCyclicMutLoan τ ∨ v.HiddenShrLoan τ) :
    False := by
  rcases h with hhid | hcyc | hshr
  · exact hiddenLoan_absurd hclosed hnc hread hwf hal (Or.inl hhid)
  · exact hiddenLoan_absurd hclosed hnc hread hwf hal (Or.inr hcyc)
  · obtain ⟨ℓ, α, w, rfl, -⟩ := hshr
    simp only [Value.WellFormed] at hwf
    rcases hwf.1 trivial with ⟨hmode, -⟩ | ⟨γ, hγ, -⟩
    · exact Bool.false_ne_true hmode
    · simp at hγ

private theorem reserved_mutBorrow_absurd {Δ : TyVarCtx} {Γ : LftCtx}
    {v : Value} {α : Option Lifetime} {p c : BC.Value}
    (h : v.ReservedImage (.mutBorrow α p c))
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
  | activatedResLoan | ghost | activatedResBorrow =>
      simp [Value.ReservedImage, Value.toBC] at h
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
  | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | deadShrBorrow | box | adt | bot | ifThenElse | fnPtr =>
      simp [Value.ReservedImage] at h

/-- **Peel the ghost holders above a BC `mut` access.** `toBC` is transparent for
    `GH(v, η⃗)`, so a BC access walks straight through it while LLBCα enters it with
    `PlaceProj-Enter-Ghost` (a `loan` projection that BC never emitted). It is therefore enough
    to match a BC access at values that are not ghost holders: the ghost layers above them are
    crossed by `enterGhost`, recorded by `MutRead.ghost`, and realised by
    `Value.RealizesPath.ghost`. -/
private theorem placeEval_toBC_mut_ghost {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {σ τ : BC.Value} {P : BC.Projs} {Pi : BC.PathElems}
    (hbase : ∀ (w : Value) (pre : Path), (∀ u ηs, w ≠ .ghost u ηs) →
      EnvRead Ω pre w → PathElem.cycle ∉ pre.projs →
      w.WellFormed D Δ Γ ∅ → Value.AllValidLifetimes Γ w → w.ClosedCycles → (w.toBC = σ) →
      ∃ Pi_l v', PlaceEval Γ Ω pre w P .mut v' ⟨pre.pos, pre.projs ++ Pi_l⟩ ∧ (v'.toBC = τ) ∧
        w.UnfoldedPath Pi_l ∧ MutRead w Pi_l v' ∧ w.RealizesPath Pi Pi_l) :
    ∀ (v : Value) (pre : Path),
      EnvRead Ω pre v → PathElem.cycle ∉ pre.projs →
      v.WellFormed D Δ Γ ∅ → Value.AllValidLifetimes Γ v → v.ClosedCycles → (v.toBC = σ) →
      ∃ Pi_l v', PlaceEval Γ Ω pre v P .mut v' ⟨pre.pos, pre.projs ++ Pi_l⟩ ∧ (v'.toBC = τ) ∧
        v.UnfoldedPath Pi_l ∧ MutRead v Pi_l v' ∧ v.RealizesPath Pi Pi_l := by
  intro v
  induction hsz : sizeOf v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    intro pre hread hnc hwf hal hlocal hto
    by_cases hg : ∃ u ηs, v = .ghost u ηs
    · obtain ⟨u, ηs, rfl⟩ := hg
      obtain ⟨Pi_l, v', hpe, hto', hup, hmr, hreal⟩ :=
        ih (sizeOf u) (by subst hsz; simp; omega) u rfl (pre ++ [PathElem.loan])
          (by
            obtain ⟨pos, projs⟩ := pre
            exact hread.append (Read.ghost rfl rfl (.base rfl rfl)))
          (by simpa using hnc) hwf hal
          (hlocal.read_without_cycle (.ghost rfl rfl (.base rfl rfl)) (by simp))
          (by simpa only [Value.toBC] using hto)
      refine ⟨.loan :: Pi_l, v', ?_, hto', .step rfl rfl (fun hv _ => by cases hv) hup,
        .ghost rfl rfl hmr, .ghost rfl rfl hreal⟩
      simpa [List.append_assoc] using PlaceEval.enterGhost (Ω := Ω) (π := pre) rfl hpe
    · exact hbase v pre (fun u ηs h => hg ⟨u, ηs, h⟩) hread hnc hwf hal hlocal hto

/-- **BC `mut` access is matched by LLBCα place evaluation.**

    The only shape BC cannot see and LLBCα cannot cross with a `mut` capability
    is a *hidden* shared loan: `toBC`'s hidden-SL case erases the wrapper, so
    BC walks straight through, while `PlaceProj-Enter-SharedLoan` refuses `mut`
    whatever the loan's visibility. `Value.WellFormed` at the default mode
    excludes that shape at an `Α = ∅` position — a hidden shared loan then
    needs `∃ γ ∈ Α`, which forces an enclosing *visible* shared loan — and the
    recursion only ever reaches such positions, since it descends through
    borrows and boxes, never into a shared loan. -/
private theorem placeEval_toBC_mut {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {σ : BC.Value} {P : BC.Projs} {k : BC.Capa}
    {τ : BC.Value} {Pi : BC.PathElems}
    (hD : BC.DeclCtx.WellFormed D)
    (hclosed : Env.ClosedCycles Ω)
    (hacc : BC.Access Γ σ P k τ Pi) :
    k = .mut → ∀ (v : Value) (pre : Path),
      EnvRead Ω pre v → PathElem.cycle ∉ pre.projs →
      v.WellFormed D Δ Γ ∅ → Value.AllValidLifetimes Γ v → v.ClosedCycles → (v.toBC = σ) →
      ∃ Pi_l v', PlaceEval Γ Ω pre v P .mut v' ⟨pre.pos, pre.projs ++ Pi_l⟩ ∧ (v'.toBC = τ) ∧
        v.UnfoldedPath Pi_l ∧ MutRead v Pi_l v' ∧ v.RealizesPath Pi Pi_l := by
  induction hacc with
  | base hP hτ hPi =>
      intro _ v pre _ _ _ _ _ hto
      subst hP
      subst hτ
      subst hPi
      have hpe : PlaceEval Γ Ω pre v [] .mut v ⟨pre.pos, pre.projs ++ []⟩ := by
        simpa using PlaceEval.base (Ω := Ω) (π := pre) rfl rfl
      exact ⟨[], v, hpe, hto, .nil rfl, .base rfl rfl, .nil rfl rfl⟩
  | derefBox hv hP hPi _ ih =>
      intro hk v pre hread hnc hwf hal hlocal hto
      refine placeEval_toBC_mut_ghost (fun v pre hng hread hnc hwf hal hlocal hto => ?_)
        v pre hread hnc hwf hal hlocal hto
      subst hv
      subst hP
      subst hPi
      rcases toBC_box_inv hwf.fnPtrShaped hto with ⟨v_inner, rfl, hto_inner⟩ | hhidden
      · obtain ⟨Pi_l, v', hpe, hto', hup, hrd, hreal⟩ :=
          ih hk v_inner (pre ++ [PathElem.deref])
            (by
              obtain ⟨pos, projs⟩ := pre
              exact hread.append (Read.derefBox rfl rfl (.base rfl rfl)))
            (by simpa using hnc) hwf hal
            (hlocal.read_without_cycle (.derefBox rfl rfl (.base rfl rfl)) (by simp)) hto_inner
        refine ⟨.deref :: Pi_l, v', ?_, hto',
          .step rfl rfl (by simp) hup, .derefBox rfl rfl hrd,
          .step (by simp) rfl rfl rfl hreal trivial⟩
        simpa [List.append_assoc] using
          PlaceEval.derefBox (Ω := Ω) (π := pre) rfl rfl hpe
      · rcases hhidden with hh | hh | hh | hr | hgh
        · exact (hidden_absurd_empty hclosed hnc hread hwf hal (Or.inl hh)).elim
        · exact (hidden_absurd_empty hclosed hnc hread hwf hal (Or.inr (Or.inl hh))).elim
        · exact (hidden_absurd_empty hclosed hnc hread hwf hal (Or.inr (Or.inr hh))).elim
        · exact (hr.not_plain hwf hal trivial).elim
        · obtain ⟨w, ηs, hv, -⟩ := hgh
          exact (hng w ηs hv).elim
  | derefMutBorrow hv hP hPi _ _ ih =>
      intro hk v pre hread hnc hwf hal hlocal hto
      refine placeEval_toBC_mut_ghost (fun v pre hng hread hnc hwf hal hlocal hto => ?_)
        v pre hread hnc hwf hal hlocal hto
      subst hv
      subst hP
      subst hPi
      rcases toBC_mutBorrow_inv (α := some _) hwf.fnPtrShaped hto with
        ⟨ℓ, α₀, τ_p₀, v_cur, rfl, hto_cur⟩ | ⟨τ_p_0, τ_c_0, ηs, rfl⟩ | ⟨ℓ, Α_c, τ_p_0, τ_c_0, v_c, rfl⟩ | hhidden
      · obtain ⟨Pi_l, v', hpe, hto', hup, hrd, hreal⟩ :=
          ih hk v_cur (pre ++ [PathElem.deref])
            (by
              obtain ⟨pos, projs⟩ := pre
              exact hread.append (Read.derefMutBorrow rfl rfl (.base rfl rfl)))
            (by simpa using hnc)
            (by simpa using hwf.2.2.2.1) hal.2.2.2.2
            (hlocal.read_without_cycle (.derefMutBorrow rfl rfl (.base rfl rfl)) (by simp)) hto_cur
        refine ⟨.deref :: Pi_l, v', ?_, hto', .step rfl rfl (by simp) hup,
          .derefMutBorrow rfl rfl hrd, .step (by simp) rfl rfl rfl hreal trivial⟩
        simpa [List.append_assoc] using
          PlaceEval.derefMutBorrow (Ω := Ω) (π := pre)
            (v := .mutBorrow ℓ α₀ _ τ_p₀ _ v_cur)
            rfl rfl (Or.inl rfl) hpe
      · exact (hwf.2.1.not_live hal.1).elim
      · /- A cyclic mutable borrow is a *dead* borrow, so it is refuted exactly
           like a dead mutable borrow: its lifetime is dead by well-formedness
           and live by `Value.AllValidLifetimes`. -/
        exact (hwf.2.1.not_live hal.1).elim
      · rcases hhidden with hh | hh | hh | hr | hgh
        · exact (hidden_absurd_empty hclosed hnc hread hwf hal (Or.inl hh)).elim
        · exact (hidden_absurd_empty hclosed hnc hread hwf hal (Or.inr (Or.inl hh))).elim
        · exact (hidden_absurd_empty hclosed hnc hread hwf hal (Or.inr (Or.inr hh))).elim
        · exact (reserved_mutBorrow_absurd hr hwf hal hlocal).elim
        · obtain ⟨w, ηs, hv, -⟩ := hgh
          exact (hng w ηs hv).elim
  | derefSharedBorrow _ _ _ hallow _ _ =>
      intro hk
      subst hk
      rcases hallow with h | ⟨β, h, _⟩
      · cases h
      · cases h
  | enterMutableLoan hv hdead hP hPi _ ih =>
      intro hk v pre hread hnc hwf hal hlocal hto
      refine placeEval_toBC_mut_ghost (fun v pre hng hread hnc hwf hal hlocal hto => ?_)
        v pre hread hnc hwf hal hlocal hto
      subst hv
      subst hP
      subst hPi
      rcases toBC_mutLoan_inv hwf.fnPtrShaped hto with
        ⟨ℓ, α₀, α, τ_f, τs, rfl, hα, hlatest⟩ |
        ⟨ℓ, Α_c, α, τ_f, τs, rfl, -, hlatest⟩ |
        ⟨α₀, α, v_inner, τ_f, τs, rfl, hα, hlatest⟩ |
        ⟨α', v_inner, rfl, hα, hto_inner⟩ | hhidden
      · rw [BC.LftVar.monadLift_eq_some_free] at hα
        subst hα
        exact (hdead.not_live hal.2.1).elim
      · /- A *visible* cyclic mutable loan cannot be refuted by the dead/live
           clash — its lifetime is optional — but `Env.ClosedCycles` puts it
           inside its own cyclic mutable borrow, which BC cannot enter. -/
        exact (hclosed.cyclicMutLoan_absurd hnc hread).elim
      · rw [BC.LftVar.monadLift_eq_some_free] at hα
        subst hα
        exact (hdead.not_live hal.2.1).elim
      · rw [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_inj] at hα
        subst hα
        obtain ⟨Pi_l, v', hpe, hto', hup, hrd, hreal⟩ :=
          ih hk v_inner (pre ++ [PathElem.loan])
            (by
              obtain ⟨pos, projs⟩ := pre
              exact hread.append (Read.fakeMutLoan rfl rfl (.base rfl rfl)))
            (by simpa using hnc)
            hwf hal.2 (hlocal.read_without_cycle (.fakeMutLoan rfl rfl (.base rfl rfl)) (by simp)) hto_inner
        refine ⟨.loan :: Pi_l, v', ?_,
          hto', .step rfl rfl (by simp) hup, .fakeMutLoan rfl rfl hrd,
          .step (by simp) rfl rfl rfl hreal trivial⟩
        simpa [List.append_assoc] using
          PlaceEval.enterFakeMutLoan (Ω := Ω) (π := pre) rfl hpe
      · rcases hhidden with hh | hh | hh | hr | hgh
        · exact (hidden_absurd_empty hclosed hnc hread hwf hal (Or.inl hh)).elim
        · exact (hidden_absurd_empty hclosed hnc hread hwf hal (Or.inr (Or.inl hh))).elim
        · exact (hidden_absurd_empty hclosed hnc hread hwf hal (Or.inr (Or.inr hh))).elim
        · have hl := toBC_allLive (hwf.weak hD) hal hto
          rcases hr.outer_cases hwf hal with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩ |
            ⟨β, f, he⟩ | ⟨_, _, _, he⟩
          · cases he
          · cases he
          · injection he with ha hf
            rw [BC.Value.AllValidLifetimes_mutLoan] at hl
            cases hdead with
            | empty => cases ha
            | mem hnot => exact (BC.LftDead.not_live (.mem hnot) (by simpa using hl.1)).elim
          · cases he
        · obtain ⟨w, ηs, hv, -⟩ := hgh
          exact (hng w ηs hv).elim
  | enterSharedLoan _ hkne _ _ _ _ =>
      intro hk
      exact absurd hk hkne
  | enterReservedLoan hv hlive hcap hP hPi hi ih =>
      intro hk v pre hread hnc hwf hal hlocal hto
      refine placeEval_toBC_mut_ghost (fun v pre hng hread hnc hwf hal hlocal hto => ?_)
        v pre hread hnc hwf hal hlocal hto
      subst hv
      subst hP
      subst hPi
      apply Value.toBC_cases hto
      case resLoanReserved =>
        intro ℓ α₀ α p current vis β₀ β f ts he ht
        subst v
        injection ht with _ _ hc _ _
        subst hc
        obtain ⟨Pi_l, v', hpe, hto', hup, hrd, hreal⟩ := ih hk current (pre ++ [PathElem.loan])
          (hread.append (.resLoan rfl rfl (.base rfl rfl)))
          (by simpa using hnc) (by simpa using hwf.2.2.2.1) hal.2.2.2.2.1
          (hlocal.read_without_cycle (.resLoan rfl rfl (.base rfl rfl)) (by simp)) rfl
        refine ⟨.loan :: Pi_l, v', ?_, hto', .step rfl rfl (by simp) hup, .resLoan rfl rfl hrd,
          .step (by simp) rfl rfl rfl hreal trivial⟩
        simpa [List.append_assoc] using
          PlaceEval.enterReservedLoan (Ω := Ω) (π := pre) rfl (.inl rfl) hpe
      case activatedResLoan =>
        intros; rename_i he ht
        subst v
        injection ht with ha
        subst_free
        exact (BC.LftDead.iff_not_liveNonempty.mp hwf.1 hlive).elim
      case mutLoanHidden =>
        intros; rename_i he ht
        subst v
        exact ((hwf.2.1 rfl).not_live hal.2.1).elim
      case cyclicMutLoanHidden =>
        intros; rename_i he ht
        subst v
        exact (hclosed.cyclicMutLoan_absurd hnc hread).elim
      case cyclicResLoanHidden =>
        intros; rename_i he ht
        subst v
        exact ((hwf.2.1 rfl).not_live hal.2.1).elim
      case shrLoanHidden =>
        intros; rename_i he hinner ht
        exact (hidden_absurd_empty hclosed hnc hread hwf hal
          (.inr (.inr ⟨_, _, _, he, hinner⟩))).elim
      case ghost =>
        intro inner ηs he hinner
        exact (hng inner ηs he).elim
      case litUntagged | litHidden =>
        intros; rename_i he ht
        simp only [reduceCtorEq] at ht
      case fnPtr =>
        intros; rename_i he ht
        subst v
        exact (Value.WellFormed.visibleFnPtr_foreign_absurd hwf (by rw [← ht]; rfl)).elim
      case var | tuple | mutLoanVisible | mutBorrow | adt | cons | deadMutBorrow
        | virtualMutLoan | cyclicMutLoanVisible | cyclicMutBorrow | fakeMutLoan
        | shrLoanVisible | shrBorrow | deadShrBorrow | resLoanVisible
        | resBorrowReserved | resBorrowMutable
        | activatedResBorrow | cyclicResLoanVisible | cyclicResBorrow | box | bot
        | litVisible | ifThenElseTrue | ifThenElseFalse =>
        intros
        simp only [reduceCtorEq] at *
      case resLoanHidden =>
        intros
        subst_vars
        exact (((hwf.2.2.2.2.2.2.2.2.1 rfl).leDead hwf.2.1).not_live hal.2.2.1).elim
  | fieldTuple hv hlookup hP hPi _ ih =>
      rename_i component target types index rest pi capa
      intro hk v pre hread hnc hwf hal hlocal hto
      refine placeEval_toBC_mut_ghost (fun v pre hng hread hnc hwf hal hlocal hto => ?_)
        v pre hread hnc hwf hal hlocal hto
      subst hv
      subst hP
      subst hPi
      rcases toBC_tuple_inv hwf.fnPtrShaped hto with ⟨vs, rfl, hlen, htos⟩ | hhidden
      · obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
        have hiVs : component < vs.length := by omega
        have htoComponent := htos component hiVs hi
        rw [hget] at htoComponent
        obtain ⟨Pi_l, v', hpe, hto', hup, hrd, hreal⟩ :=
          ih hk vs[component] (pre ++ [PathElem.field component])
            (by
              obtain ⟨pos, projs⟩ := pre
              exact hread.append (Read.fieldTuple rfl
                (List.getElem?_eq_getElem hiVs) rfl (.base rfl rfl)))
            (by simpa using hnc)
            (Values.WellFormed.get hwf component hiVs)
            (Values.AllValidLifetimes.get hal component hiVs)
            (hlocal.read_without_cycle (.fieldTuple rfl (List.getElem?_eq_getElem hiVs) rfl (.base rfl rfl))
              (by simp [Value.childAt, List.getElem?_eq_getElem hiVs]))
            htoComponent
        refine ⟨.field component :: Pi_l, v', ?_, hto',
          .step rfl (by simp [Value.childAt]) (by simp) hup,
          .fieldTuple rfl (List.getElem?_eq_getElem hiVs) rfl hrd,
          .step (by simp) rfl (by simp [BC.PathElem.toLLBCA, Value.childAt]) rfl hreal trivial⟩
        simpa [List.append_assoc] using
          PlaceEval.fieldTuple (Ω := Ω) (π := pre) rfl
            (List.getElem?_eq_getElem hiVs) rfl hpe
      · rcases hhidden with hh | hh | hh | hr | hgh
        · exact (hidden_absurd_empty hclosed hnc hread hwf hal (Or.inl hh)).elim
        · exact (hidden_absurd_empty hclosed hnc hread hwf hal (Or.inr (Or.inl hh))).elim
        · exact (hidden_absurd_empty hclosed hnc hread hwf hal (Or.inr (Or.inr hh))).elim
        · exact (hr.not_plain hwf hal trivial).elim

        · obtain ⟨w, ηs, hv, -⟩ := hgh
          exact (hng w ηs hv).elim
  | @fieldCons _ target _ _ _ _ _ component _ _ _ _ _
      hv hlookup hP hPi _ ih =>
      intro hk v pre hread hnc hwf hal hlocal hto
      refine placeEval_toBC_mut_ghost (fun v pre hng hread hnc hwf hal hlocal hto => ?_)
        v pre hread hnc hwf hal hlocal hto
      subst hv
      subst hP
      subst hPi
      rcases toBC_cons_inv hwf.fnPtrShaped hto with ⟨αs?, vs, ηs, rfl, hlen, htos⟩ | hhidden
      · have hnone : αs? = none := by
          obtain ⟨Td, hd, hshape, _⟩ := hwf.1
          exact hshape.mp rfl
        subst αs?
        obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
        have hiVs : component < vs.length := by omega
        have htoComponent := htos component hiVs hi
        rw [hget] at htoComponent
        simp only [Value.WellFormed] at hwf
        simp only [Value.AllValidLifetimes] at hal
        obtain ⟨Pi_l, v', hpe, hto', hup, hrd, hreal⟩ :=
          ih hk vs[component] (pre ++ [PathElem.field component])
            (by
              obtain ⟨pos, projs⟩ := pre
              exact hread.append (Read.fieldAdt rfl
                (List.getElem?_eq_getElem hiVs) rfl (.base rfl rfl)))
            (by simpa using hnc)
            (Values.WellFormed.get hwf.2.1 component hiVs)
            (Values.AllValidLifetimes.get hal.1 component hiVs)
            (hlocal.read_without_cycle (.fieldAdt rfl (List.getElem?_eq_getElem hiVs) rfl (.base rfl rfl))
              (by simp [Value.childAt, List.getElem?_eq_getElem hiVs]))
            htoComponent
        refine ⟨.field component :: Pi_l, v', ?_, hto',
          .step rfl (by simp [Value.childAt]) (fun hv _ => by
              injection hv with _ hn hc _ _ _
              subst hn
              subst hc
              exact rfl) hup,
          .fieldAdt rfl (List.getElem?_eq_getElem hiVs) rfl hrd,
          .step (by simp) rfl (by simp [BC.PathElem.toLLBCA, Value.childAt]) rfl hreal trivial⟩
        simpa [List.append_assoc] using
          PlaceEval.fieldAdt (Ω := Ω) (π := pre) rfl
            (List.getElem?_eq_getElem hiVs) rfl hpe
      · rcases hhidden with hh | hh | hh | hr | hgh
        · exact (hidden_absurd_empty hclosed hnc hread hwf hal (Or.inl hh)).elim
        · exact (hidden_absurd_empty hclosed hnc hread hwf hal (Or.inr (Or.inl hh))).elim
        · exact (hidden_absurd_empty hclosed hnc hread hwf hal (Or.inr (Or.inr hh))).elim
        · exact (hr.not_plain hwf hal trivial).elim

        · obtain ⟨w, ηs, hv, -⟩ := hgh
          exact (hng w ηs hv).elim
/-- **A BC `mut` environment access is matched by an LLBCα place evaluation.** -/
theorem access_toBC_mut_supported {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Value} {i_r : Nat} {Pi : BC.PathElems}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hclosed : Env.ClosedCycles Ω)
    (hbc : BC.EnvAccess Γ Ω.toBC p .mut τ ⟨i_r, Pi⟩) :
    ∃ v i_l Pi_l, Place Γ Ω p .mut v ⟨i_l, Pi_l⟩ ∧
      (v.toBC = τ) ∧ Value.AllValidLifetimes Γ v ∧
      Env.UnfoldedPath Ω ⟨i_l, Pi_l⟩ ∧
      Env.MutablePath Ω ⟨i_l, Pi_l⟩ v ∧
      ∀ root, Ω.lookup i_l = some root → root.RealizesPath Pi Pi_l := by
  cases hbc with
  | base hfind hlook hacc hpath =>
      simp only [BC.Path.mk.injEq] at hpath
      obtain ⟨_, hPi⟩ := hpath
      subst hPi
      obtain ⟨i_l, v_bind, hf_l, hl_l, hto_eq⟩ :=
        Ω.toBC_resolve hfind hlook
      obtain ⟨pr, hpr, hpr2⟩ := Option.map_eq_some_iff.mp hl_l
      have hal : Value.AllValidLifetimes Γ v_bind :=
        hpr2 ▸ hwf.allLive pr (List.mem_of_getElem? hpr)
      have hwell : v_bind.WellFormed D Δ Γ ∅ :=
        hpr2 ▸ hwf.bindingsWf pr (List.mem_of_getElem? hpr)
      have hto := hto_eq
      obtain ⟨Pi_l, v, hpe, hto_v, hup, hread, hreal⟩ :=
        placeEval_toBC_mut hwf.declsWf hclosed hacc rfl v_bind
          ⟨i_l, []⟩ (EnvRead.base hl_l (.base rfl rfl)) (by simp)
          hwell hal (hclosed.root hl_l) hto
      refine ⟨v, i_l, Pi_l, .base hf_l hl_l (by simpa using hpe),
        hto_v, Value.AllValidLifetimes.read hal hread.toRead, ?_, ?_, ?_⟩
      · intro root hroot
        have : root = v_bind := Option.some.inj (hroot.symm.trans hl_l)
        subst this
        exact hup
      · intro root hroot
        have : root = v_bind := Option.some.inj (hroot.symm.trans hl_l)
        subst this
        exact hread
      · intro root hroot
        have : root = v_bind := Option.some.inj (hroot.symm.trans hl_l)
        subst this
        exact hreal

/-- The mutable-access guarantee, without exposing its additional proof-only relocation
    certificate. The LLBCα path realises the BC one (`Value.RealizesPath`): it is `ι(Π)` with a
    `loan` projection inserted at each ghost holder crossed. -/
theorem access_toBC_mut {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Value} {i_r : Nat} {Pi : BC.PathElems}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hclosed : Env.ClosedCycles Ω)
    (hbc : BC.EnvAccess Γ Ω.toBC p .mut τ ⟨i_r, Pi⟩) :
    ∃ v i_l Pi_l, Place Γ Ω p .mut v ⟨i_l, Pi_l⟩ ∧
      (v.toBC = τ) ∧ Value.AllValidLifetimes Γ v ∧
      Env.UnfoldedPath Ω ⟨i_l, Pi_l⟩ ∧
      ∀ root, Ω.lookup i_l = some root → root.RealizesPath Pi Pi_l := by
  obtain ⟨v, i, Pi_l, hp, ht, hl, hu, hm, hr⟩ := access_toBC_mut_supported hwf hclosed hbc
  exact ⟨v, i, Pi_l, hp, ht, hl, hu, hr⟩

/-- `access_toBC_mut` under a prefix of held intermediate values. -/
theorem access_toBC_mut_held_supported {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {held : List Value} {p : BC.Place} {τ : BC.Value}
    {i_r : Nat} {Pi : BC.PathElems}
    (hwf : Env.WellFormedAndLive D Δ Γ (Env.consAnonList held Ω))
    (hclosed : Env.ClosedCycles Ω)
    (hbc : BC.EnvAccess Γ Ω.toBC p .mut τ ⟨i_r, Pi⟩) :
    ∃ v i_l Pi_l, Place Γ Ω p .mut v ⟨i_l, Pi_l⟩ ∧
      (v.toBC = τ) ∧ Value.AllValidLifetimes Γ v ∧
      Env.UnfoldedPath Ω ⟨i_l, Pi_l⟩ ∧
      Env.MutablePath Ω ⟨i_l, Pi_l⟩ v ∧
      ∀ root, Ω.lookup i_l = some root → root.RealizesPath Pi Pi_l := by
  cases hbc with
  | base hfind hlook hacc hpath =>
      simp only [BC.Path.mk.injEq] at hpath
      obtain ⟨_, hPi⟩ := hpath
      subst hPi
      obtain ⟨i_l, v_bind, hf_l, hl_l, hto_eq⟩ :=
        Ω.toBC_resolve hfind hlook
      obtain ⟨pr, hpr, hpr2⟩ := Option.map_eq_some_iff.mp hl_l
      have hal : Value.AllValidLifetimes Γ v_bind :=
        hpr2 ▸ hwf.allLive pr
          (mem_consAnonList_of_mem (List.mem_of_getElem? hpr))
      have hwell : v_bind.WellFormed D Δ Γ ∅ :=
        hpr2 ▸ hwf.bindingsWf pr
          (mem_consAnonList_of_mem (List.mem_of_getElem? hpr))
      have hto := hto_eq
      obtain ⟨Pi_l, v, hpe, hto_v, hup, hread, hreal⟩ :=
        placeEval_toBC_mut hwf.declsWf hclosed hacc rfl v_bind
          ⟨i_l, []⟩ (EnvRead.base hl_l (.base rfl rfl)) (by simp)
          hwell hal (hclosed.root hl_l) hto
      refine ⟨v, i_l, Pi_l, .base hf_l hl_l (by simpa using hpe),
        hto_v, Value.AllValidLifetimes.read hal hread.toRead, ?_, ?_, ?_⟩
      · intro root hroot
        have : root = v_bind := Option.some.inj (hroot.symm.trans hl_l)
        subst this
        exact hup
      · intro root hroot
        have : root = v_bind := Option.some.inj (hroot.symm.trans hl_l)
        subst this
        exact hread
      · intro root hroot
        have : root = v_bind := Option.some.inj (hroot.symm.trans hl_l)
        subst this
        exact hreal

theorem access_toBC_mut_held {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {held : List Value} {p : BC.Place} {τ : BC.Value}
    {i_r : Nat} {Pi : BC.PathElems}
    (hwf : Env.WellFormedAndLive D Δ Γ (Env.consAnonList held Ω))
    (hclosed : Env.ClosedCycles Ω)
    (hbc : BC.EnvAccess Γ Ω.toBC p .mut τ ⟨i_r, Pi⟩) :
    ∃ v i_l Pi_l, Place Γ Ω p .mut v ⟨i_l, Pi_l⟩ ∧
      (v.toBC = τ) ∧ Value.AllValidLifetimes Γ v ∧
      Env.UnfoldedPath Ω ⟨i_l, Pi_l⟩ ∧
      ∀ root, Ω.lookup i_l = some root → root.RealizesPath Pi Pi_l := by
  obtain ⟨v, i, Pi_l, hp, ht, hl, hu, hm, hr⟩ := access_toBC_mut_held_supported hwf hclosed hbc
  exact ⟨v, i, Pi_l, hp, ht, hl, hu, hr⟩

theorem bcAccess_allLive {Γ Γv : BC.LftCtx} {σ τ : BC.Value}
    {P : BC.Projs} {k : BC.Capa} {Pi : BC.PathElems}
    (h : BC.Access Γ σ P k τ Pi)
    (hal : σ.AllValidLifetimes Γv) :
    τ.AllValidLifetimes Γv := by
  induction h with
  | base hP hτ hPi =>
      subst hP; subst hτ; subst hPi
      exact hal
  | derefBox hv hP hPi _ ih =>
      subst hv; subst hP; subst hPi
      rw [BC.Value.AllValidLifetimes_box] at hal
      exact ih hal
  | derefMutBorrow hv hP hPi _ _ ih =>
      subst hv; subst hP; subst hPi
      rw [BC.Value.AllValidLifetimes_mutBorrow] at hal
      exact ih hal.2.2
  | derefSharedBorrow hv hP hPi _ _ ih =>
      subst hv; subst hP; subst hPi
      rw [BC.Value.AllValidLifetimes_shrBorrow] at hal
      exact ih hal.2
  | enterMutableLoan hv hdead hP hPi _ ih =>
      subst hv; subst hP; subst hPi
      rw [BC.Value.AllValidLifetimes_mutLoan] at hal
      exact ih hal.2
  | enterSharedLoan hv hk hP hPi _ ih =>
      subst hv; subst hP; subst hPi
      rw [BC.Value.AllValidLifetimes_shrLoan] at hal
      exact ih hal.2
  | enterReservedLoan hv hl hk hP hPi _ ih =>
      subst hv; subst hP; subst hPi
      rw [BC.Value.AllValidLifetimes_resLoan] at hal
      exact ih hal.2.2.2.1
  | fieldTuple hv hlookup hP hPi _ ih =>
      rename_i component target types index rest pi capa
      subst hv; subst hP; subst hPi
      rw [BC.Value.AllValidLifetimes_tuple] at hal
      exact ih (hal _ (List.mem_of_getElem? hlookup))
  | fieldCons hv hlookup hP hPi _ ih =>
      subst hv; subst hP; subst hPi
      rw [BC.Value.AllValidLifetimes_cons] at hal
      exact ih (hal _ (List.mem_of_getElem? hlookup))

theorem access_toBC_allLive {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {k : BC.Capa} {τ : BC.Value} {i_r : Nat} {Pi : BC.PathElems}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hbc : BC.EnvAccess Γ Ω.toBC p k τ ⟨i_r, Pi⟩) :
    τ.AllValidLifetimes Γ := by
  cases hbc with
  | base hfind hlook hacc hpath =>
      obtain ⟨i_l, v_bind, hf_l, hl_l, hto_eq⟩ :=
        Ω.toBC_resolve hfind hlook
      obtain ⟨pr, hpr, hpr2⟩ :=
        Option.map_eq_some_iff.mp hl_l
      have hal : Value.AllValidLifetimes Γ v_bind :=
        hpr2 ▸ hwf.allLive pr (List.mem_of_getElem? hpr)
      have hwell : v_bind.WellFormed D Δ Γ ∅ :=
        hpr2 ▸ hwf.bindingsWf pr (List.mem_of_getElem? hpr)
      have hto := hto_eq
      exact bcAccess_allLive hacc (toBC_allLive (hwell.weak hwf.declsWf) hal hto)

/-! ### Place evaluation read in `toBC(Γ)` -/

/-- Place evaluation transfers between lifetime contexts which agree on the side conditions
    it consults: the deadness of the lifetimes of the accessed type, the liveness of
    reserved loans and the orderings from the lifetime of the capability. -/
theorem BC.Access.of_ctx {Γ₁ Γ₂ : BC.LftCtx}
    (hlive : ∀ α, BC.LftLiveNonempty Γ₁ α → BC.LftLiveNonempty Γ₂ α) :
    ∀ {τ : BC.Value} {ps : List BC.Proj} {k : BC.Capa} {τ' : BC.Value} {Pi : BC.PathElems},
      BC.Access Γ₁ τ ps k τ' Pi →
      (∀ β α, k = .deref β → BC.LftLe Γ₁ (some β) α → BC.LftLe Γ₂ (some β) α) →
      (∀ a ∈ τ.lifetimes, BC.LftDead Γ₁ (some a) → BC.LftDead Γ₂ (some a)) →
      BC.Access Γ₂ τ ps k τ' Pi := by
  intro τ ps k τ' Pi h
  induction h with
  | base hps hτ hps' =>
      intro _ _
      exact .base hps hτ hps'
  | derefBox hv hps hps' _ ih =>
      intro hcap hd
      subst hv
      exact .derefBox rfl hps hps' (ih hcap fun a ha => hd a (by simpa [BC.Value.lifetimes] using ha))
  | derefMutBorrow hv hps hps' hk _ ih =>
      intro hcap hd
      subst hv
      refine .derefMutBorrow rfl hps hps' ?_
        (ih hcap fun a ha => hd a (by simp [BC.Value.lifetimes, ha]))
      rcases hk with hk | hk | hk | ⟨β, hβ, hle⟩
      · exact Or.inl hk
      · exact Or.inr (Or.inl hk)
      · exact Or.inr (Or.inr (Or.inl hk))
      · exact Or.inr (Or.inr (Or.inr ⟨β, hβ, hcap β _ hβ hle⟩))
  | derefSharedBorrow hv hps hps' hk _ ih =>
      intro hcap hd
      subst hv
      refine .derefSharedBorrow rfl hps hps' ?_
        (ih hcap fun a ha => hd a (by simp [BC.Value.lifetimes, ha]))
      rcases hk with hk | ⟨β, hβ, hle⟩
      · exact Or.inl hk
      · exact Or.inr ⟨β, hβ, hcap β _ hβ hle⟩
  | @enterMutableLoan v τ' τ α _ _ _ _ _ hv hdead hps hps' _ ih =>
      intro hcap hd
      subst hv
      have hdead' : BC.LftDead Γ₂ α := by
        rcases α with _ | a
        · exact .empty
        · exact hd a (by simp [BC.Value.lifetimes]) hdead
      exact .enterMutableLoan rfl hdead' hps hps'
        (ih hcap fun a ha => hd a (by simp [BC.Value.lifetimes, ha]))
  | enterSharedLoan hv hk hps hps' _ ih =>
      intro hcap hd
      subst hv
      exact .enterSharedLoan rfl hk hps hps'
        (ih hcap fun a ha => hd a (by simp [BC.Value.lifetimes, ha]))
  | enterReservedLoan hv hα hk hps hps' _ ih =>
      intro hcap hd
      subst hv
      refine .enterReservedLoan rfl (hlive _ hα) ?_ hps hps'
        (ih hcap fun a ha => hd a (by simp [BC.Value.lifetimes, ha]))
      rcases hk with hk | hk | hk | ⟨γ, hγ, hle⟩
      · exact Or.inl hk
      · exact Or.inr (Or.inl hk)
      · exact Or.inr (Or.inr (Or.inl hk))
      · exact Or.inr (Or.inr (Or.inr ⟨γ, hγ, hcap γ _ hγ hle⟩))
  | @fieldTuple v τ τ' τs _ _ _ _ _ _ hv hτ hps hps' _ ih =>
      intro hcap hd
      subst hv
      refine .fieldTuple rfl hτ hps hps' (ih hcap fun a ha => hd a ?_)
      simp only [BC.Value.lifetimes]
      exact BC.Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨τ, List.mem_of_getElem? hτ, ha⟩)
  | @fieldCons v τ' υ_f _ _ _ υs _ _ _ _ _ _ hv hυ hps hps' _ ih =>
      intro hcap hd
      subst hv
      refine .fieldCons rfl hυ hps hps' (ih hcap fun a ha => hd a ?_)
      simp only [BC.Value.lifetimes]
      exact BC.Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨υ_f, List.mem_of_getElem? hυ, ha⟩)

/-- The BC image of an environment satisfying the invariant has valid lifetimes in
    `toBC(Γ)`: it consists of the named bindings, whose BC views mention no hidden lifetime
    (`hidden_wf`, clause 3). -/
theorem Env.SimInvariant.image_allValid_toBC_held {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} (hi : Env.SimInvariant D Δ Γ held Ω)
    (ν : SymbolId → SymbolId) :
    BC.Env.AllValidLifetimes Γ.toBC (Ω.toBCWithSymbols ν) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hq
  have hmem := mem_consAnonList_of_mem (held := held) (Env.mem_bindings_of_mem_curFrame hm)
  have hw := (hi.core.wellFormedAndLive.bindingsWf (b, v) hmem).weak
    hi.core.wellFormedAndLive.declsWf
  have hl := hi.core.wellFormedAndLive.allLive (b, v) hmem
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      subst q
      have hfree : v.toBC.lifetimes ∩ Γ.hidden = ∅ := hi.hiddenWf.2.2.1 x v hmem
      refine (allValidLifetimes_substSymbols ν Γ.toBC v.toBC).mpr
        (BC.Value.AllValidLifetimes.of_both v.toBC (fun α h₁ h₂ => ?_) (toBC_allLive hw hl rfl)
          (BC.Value.allValid_own hw.toBC_closed))
      refine Finset.mem_sdiff.mpr ⟨h₁, fun hh => ?_⟩
      have hα : α ∈ v.toBC.lifetimes ∩ Γ.hidden := Finset.mem_inter.mpr ⟨h₂, hh⟩
      rw [hfree] at hα
      exact Finset.notMem_empty α hα

/-- A type with valid lifetimes in `toBC(Γ)` has valid lifetimes in `Γ`. -/
theorem LftCtx.allValid_of_toBC_allValid {Γ : LftCtx} {τ : BC.Value}
    (h : τ.AllValidLifetimes Γ.toBC) : τ.AllValidLifetimes Γ :=
  BC.Value.AllValidLifetimes.mono (fun _ h => LftCtx.live_of_toBC_live h) h

/-- The BC image of a binding whose BC view mentions no hidden lifetime has valid lifetimes
    in `toBC(Γ)`. -/
theorem Env.WellFormedAndLive.binding_toBC_allValid_toBC {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {b : Binder} {v : Value} (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hm : (b, v) ∈ Ω.bindings) (hfree : v.toBC.lifetimes ∩ Γ.hidden = ∅) :
    v.toBC.AllValidLifetimes Γ.toBC := by
  have hw := (hwf.bindingsWf (b, v) hm).weak hwf.declsWf
  have hl := hwf.allLive (b, v) hm
  refine BC.Value.AllValidLifetimes.of_both v.toBC (fun α h₁ h₂ => ?_) (toBC_allLive hw hl rfl)
    (BC.Value.allValid_own hw.toBC_closed)
  refine Finset.mem_sdiff.mpr ⟨h₁, fun hh => ?_⟩
  have hα : α ∈ v.toBC.lifetimes ∩ Γ.hidden := Finset.mem_inter.mpr ⟨h₂, hh⟩
  rw [hfree] at hα
  exact Finset.notMem_empty α hα

/-- **The type reached by a BC access of the image of an environment is valid in
    `toBC(Γ)`** when the BC views of the named bindings mention no hidden lifetime
    (`hidden_wf`, clause 3). -/
theorem access_toBC_allValid_toBC {Δ : TyVarCtx} {Γ : LftCtx} {Γa : BC.LftCtx} {Ω : Env}
    {p : BC.Place} {k : BC.Capa} {τ : BC.Value} {π : BC.Path}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hfree : ∀ x w, (.named x, w) ∈ Ω.bindings → w.toBC.lifetimes ∩ Γ.hidden = ∅)
    (hbc : BC.EnvAccess Γa Ω.toBC p k τ π) :
    τ.AllValidLifetimes Γ.toBC := by
  cases hbc with
  | base hfind hlook hacc hpath =>
      obtain ⟨i_l, v_bind, hf_l, hl_l, hto_eq⟩ := Ω.toBC_resolve hfind hlook
      obtain ⟨pr, hpr, hpr2⟩ := Option.map_eq_some_iff.mp hl_l
      obtain ⟨b, w⟩ := pr
      simp only at hpr2
      subst hpr2
      have hb := Env.binder_of_findVarPos hf_l hpr
      subst hb
      have hm := List.mem_of_getElem? hpr
      rw [← hto_eq] at hacc
      exact bcAccess_allLive hacc (hwf.binding_toBC_allValid_toBC hm (hfree _ _ hm))

/-- **A projection in `toBC(Γ)` is a projection in `Γ`**, from a type valid in `toBC(Γ)`
    and for a capability whose lifetime is not hidden: `toBC(Γ)` and `Γ` agree on the
    orderings from a lifetime which is not hidden, and the lifetimes of the type are live. -/
theorem BC.Access.of_toBC {Γ : LftCtx} {σ τ : BC.Value} {P : BC.Projs} {k : BC.Capa}
    {Pi : BC.PathElems} (h : BC.Access Γ.toBC σ P k τ Pi)
    (hσ : σ.AllValidLifetimes Γ.toBC) (hk : ∀ β, k = .deref β → β ∉ Γ.hidden) :
    BC.Access Γ σ P k τ Pi := by
  refine BC.Access.of_ctx (fun α hα => ?_) h
    (fun β α hβ hle => LftLe.of_toBC_not_hidden (hk β hβ) hle)
    (fun a ha hd => absurd (BC.Value.lifetimes_allLive hσ a ha) ?_)
  · rcases α with _ | a
    · exact hα
    · exact LftCtx.live_of_toBC_live hα
  · intro hl
    cases hd with
    | mem hn => exact hn hl

/-- The type reached by a place evaluation in `toBC(Γ)` of the BC image of an environment
    satisfying the invariant is valid in `toBC(Γ)`. -/
theorem Env.SimInvariant.envAccess_allValid_toBC {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} {ν : SymbolId → SymbolId} {p : BC.Place} {k : BC.Capa}
    {τ : BC.Value} {π : BC.Path} (hi : Env.SimInvariant D Δ Γ held Ω)
    (h : BC.EnvAccess Γ.toBC (Ω.toBCWithSymbols ν) p k τ π) :
    τ.AllValidLifetimes Γ.toBC := by
  cases h with
  | base _ hlook hacc _ =>
      obtain ⟨q, hget, hq⟩ := Option.map_eq_some_iff.mp hlook
      have hvalid := hi.image_allValid_toBC_held ν q (List.mem_of_getElem? hget)
      rw [hq] at hvalid
      exact bcAccess_allLive hacc hvalid

/-- **Place evaluation in `toBC(Γ)` is place evaluation in `Γ`**, for a capability whose
    lifetime is not hidden (`BC.Access.of_toBC`; the accessed root is a named binding, valid
    in `toBC(Γ)`). -/
theorem Env.SimInvariant.envAccess_of_toBC_of_cap {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} {ν : SymbolId → SymbolId} {p : BC.Place} {k : BC.Capa}
    {τ : BC.Value} {π : BC.Path} (hi : Env.SimInvariant D Δ Γ held Ω)
    (hk : ∀ β, k = .deref β → β ∉ Γ.hidden)
    (h : BC.EnvAccess Γ.toBC (Ω.toBCWithSymbols ν) p k τ π) :
    BC.EnvAccess Γ (Ω.toBCWithSymbols ν) p k τ π := by
  cases h with
  | base hfind hlook hacc hπ =>
      obtain ⟨q, hget, hq⟩ := Option.map_eq_some_iff.mp hlook
      have hvalid := hi.image_allValid_toBC_held ν q (List.mem_of_getElem? hget)
      rw [hq] at hvalid
      exact .base hfind hlook (BC.Access.of_toBC hacc hvalid hk) hπ

end BorrowCheck.LLBCA

end
