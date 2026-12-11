module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Schedule
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Schedule
public import BorrowCheck.BC.Proofs.Basic


@[expose] public section

namespace BorrowCheck.LLBCA

open private Env.ReorgInvariant.pending_resLoan_current
  Env.ReorgInvariant.pending_resBorrow_return Env.ReorgInvariant.pending_cyclicResBorrow_return
  Env.ReorgInvariant.deadBorrowH Env.ReorgInvariant.killCovered_or_source
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Schedule

/-- The index of a subtyping towards an endable type can be emptied: every
    member of `Α` becomes a target-side shared loan (`Subtype-SharedLoan-Right`),
    which endability ignores. -/
private theorem BC.Subtype.wrapShrLoans {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    (Α : BC.LftSet) :
    ∀ {τ T : BC.Ty}, BC.Subtype D Δ Γ Α τ T → T.Endable D Δ Γ →
      ∃ T', BC.Subtype D Δ Γ ∅ τ T' ∧ T'.Endable D Δ Γ := by
  induction Α using Finset.induction_on with
  | empty => exact fun hsub hend => ⟨_, hsub, hend⟩
  | insert a S _ ih =>
      intro τ T hsub hend
      exact ih (.shrLoanRightOld rfl rfl hsub) (.shrLoan rfl hend)

/-- Arguments of the binders of a constructor, none of them dead, split into the declared
    lifetime arguments and the existential ones. -/
private theorem ctorArgs_split {K : BC.LftCtx} {L : Nat} {αs' : List (Option Lifetime)}
    (hL : L ≤ αs'.length) (hnd : ∀ i (hi : i < αs'.length), ¬ BC.LftDead K αs'[i]) :
    ∃ (αs : List (Option Lifetime)) (γs : List Lifetime), αs' = αs ++ γs.map some ∧
      αs.length = L ∧ γs.length = αs'.length - L ∧
      (∀ i (hi : i < αs.length), ¬ BC.LftDead K αs[i]) ∧
      (∀ l (hl : l < γs.length), ¬ BC.LftDead K (some γs[l])) := by
  have hsome : ∀ (l : List (Option Lifetime)), (∀ x ∈ l, x ≠ none) →
      l = (l.filterMap id).map some := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x l ih =>
        intro h
        obtain ⟨g, rfl⟩ := Option.ne_none_iff_exists'.mp (h x (List.mem_cons_self ..))
        simp only [List.filterMap_cons, id, List.map_cons]
        exact congrArg _ (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
  have hdrop : ∀ x ∈ αs'.drop L, x ≠ none := by
    intro x hx hxn
    subst hxn
    obtain ⟨j, hj, hx⟩ := List.getElem_of_mem hx
    rw [List.getElem_drop] at hx
    exact hnd _ _ (by rw [hx]; exact (.emptyDead rfl))
  set γs := (αs'.drop L).filterMap id with hγs
  have hγ : αs'.drop L = γs.map some := hsome _ hdrop
  refine ⟨αs'.take L, γs, by rw [← hγ, List.take_append_drop], by simp [hL], ?_, ?_, ?_⟩
  · have := congrArg List.length hγ
    simp only [List.length_drop, List.length_map] at this
    omega
  · intro i hi
    rw [List.getElem_take]
    exact hnd i _
  · intro l hl
    have hl' : l < (αs'.drop L).length := by rw [hγ, List.length_map]; exact hl
    have hidx : L + l < αs'.length := by simp only [List.length_drop] at hl'; omega
    have h := hnd (L + l) hidx
    have heq : αs'[L + l]'hidx = some γs[l] := by
      rw [← List.getElem_drop (h := hl')]
      simp only [hγ, List.getElem_map]
    rwa [heq] at h

/-- An endable source of the existential form of the scheduling machinery is an
    `endable_source` at any enclosing set `Α`. -/
private theorem EndableSource.of_source {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γv : BC.LftCtx}
    {Alpha : Finset Lifetime} {Α : BC.LftSet} {τ : BC.Ty}
    (hs : BCValueEndableSource D Δ Γ Γv Alpha τ) :
    EndableSource D Δ (Γ.kill Alpha) Α τ := by
  rcases hs with ⟨Α', T, hsub, hend, -⟩ | ⟨Α', inside', hforget⟩ | ⟨Α', T, hsub, hinst⟩
  · obtain ⟨T', hsub', hend'⟩ := BC.Subtype.wrapShrLoans Α' hsub hend
    exact Or.inl ⟨T', hsub'.mono_alpha (Finset.empty_subset Α), Or.inl hend'⟩
  · have htrue : BC.Forgettable D Δ.toBC (Γ.kill Alpha) Α' true τ :=
      hforget.mono_inside (fun _ => rfl)
    exact Or.inl ⟨τ, .reflOld rfl, Or.inr htrue.change_alpha_inside⟩
  · obtain ⟨T_b, Γd, ⟨T, T_d, hc, gs, hd, hnd, ⟨rfl, rfl, hfr⟩ | ⟨n, rfl, rfl, hfr⟩⟩, αs, τs, Α_d,
      inside, f, hargs, hforget, -, -, -, rfl⟩ := hinst
    · have hlen : (withLftsDecl T_d gs).lifetimes.length = αs.length := hargs.1
      simp only [withLftsDecl_lifetimes, List.length_append, List.length_map] at hlen
      obtain ⟨αs₀, δs, rfl, hlen₀, hlenδ, hα, hδ⟩ :=
        ctorArgs_split (L := T_d.lifetimes.length) (by omega) hargs.2.2.1
      exact Or.inr ⟨Α', _, hsub,
        .inl ⟨T, T_d, f, Α_d, inside, αs₀, τs, gs, δs, hd, hlen₀.symm, hargs.2.1, by omega,
          hnd, fun m hm => hfr _ (List.getElem_mem hm), ⟨hc, hforget⟩, hα, hδ, hargs.2.2.2.1,
          by
            rw [← BC.Ty.subst_substParams]
            simp [BC.TypeDecl.substParams, withLftsDecl_lifetimes, withLftsDecl_typeVars,
              Function.comp_def]⟩⟩
    · have hlen : (withLftsDecl (T_d.ctorBinders n) gs).lifetimes.length = αs.length := hargs.1
      simp only [withLftsDecl_lifetimes, BC.TypeDecl.ctorBinders, List.length_append,
        List.length_map] at hlen
      obtain ⟨αs₁, δs, rfl, hlen₁, hlenδ, hα₁, hδ⟩ :=
        ctorArgs_split (L := T_d.lifetimes.length + (T_d.ctorExists n).length) (by omega)
          hargs.2.2.1
      obtain ⟨αs₀, γs, rfl, hlen₀, hlenγ, hα, hγ⟩ :=
        ctorArgs_split (L := T_d.lifetimes.length) (by omega) hα₁
      exact Or.inr ⟨Α', _, hsub,
        .inr ⟨T, T_d, n, f, Α_d, inside, αs₀, τs, γs, gs, δs, hd, hlen₀.symm, hargs.2.1,
          by omega, by omega, hnd, fun m hm => hfr _ (List.getElem_mem hm), ⟨hc, hforget⟩, hα,
          hγ, hδ, hargs.2.2.2.1, by
            rw [← BC.Ty.subst_substParams]
            simp [BC.TypeDecl.substParams, withLftsDecl_lifetimes, withLftsDecl_typeVars,
              BC.TypeDecl.ctorBinders, BC.TypeDecl.ctorExists, Function.comp_def]⟩⟩

private theorem EnvRead.child {Ω : Env} {v w : Value} {e : PathElem}
    (hr : ∃ π, EnvRead Ω π v) (hstep : Read v [e] w) : ∃ π, EnvRead Ω π w := by
  obtain ⟨⟨pos, P⟩, hr⟩ := hr
  exact ⟨_, hr.append hstep⟩

section
variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
  {Ω : Env} {Ω'_r : BC.Env}

/-- The existential endable source of a dying head, in
    `Ξh = kill(Γ, Α) ∪ {hidden(Ω), ∅}` (`Env.ReorgInvariant.killSet_hidden`). -/
private theorem Env.ReorgInvariant.headSource
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hfacts : Env.PhaseOuterFacts D Δ Γ Alpha Ω)
    {π : Path} {v : Value} {a : Lifetime} (hr : EnvRead Ω π v)
    (hd : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some a))
    (hnh : v.HardHeadLive (Env.hctx (Γ.kill Alpha) Ω) →
      BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) a)
    (hks : v.isKillShape = false) (hcf : v.ContentFreeHead) :
    BCValueEndableSource D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω)
      (Alpha.filter (· ∉ Ω.hidden)) v.toBC := by
  rcases hinv.killCovered_or_source hfacts hr hd hnh with hk | hs | ⟨Αf, inside, Γf, hle, hf⟩
  · exact (hk.elim hks).elim
  · exact hs
  · exact Forgettable.headSource_ofBC (by rwa [← hinv.killSet_hidden] at hle) hf hcf

/-- An endable source in `Ξh`, as `endable_dying` asks. -/
private theorem Env.ReorgInvariant.endableSourceH
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω) {Γv : BC.LftCtx} {Α : BC.LftSet}
    {τ : BC.Ty}
    (hs : BCValueEndableSource D Δ (Env.hctx Γ Ω) Γv (Alpha.filter (· ∉ Ω.hidden)) τ) :
    EndableSource D Δ (Env.hctx (Γ.kill Alpha) Ω) Α τ := by
  have h := EndableSource.of_source (Α := Α) hs
  rwa [hinv.killSet_hidden] at h

/-- The give-back obligation of a dying mutable borrow. -/
private theorem Env.ReorgInvariant.mutBorrow_giveBack
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hfacts : Env.PhaseOuterFacts D Δ Γ Alpha Ω)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {v : Value} (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hd : BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some α₀)) :
    BC.Subtype D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) ∅ v.toBC τ_p := by
  have hw := Env.wellFormed_read_at hinv.wellFormed.bindingsWf hr hinv.wellFormed.declsWf
  have hdb := hinv.deadBorrowH hfacts hr hd (fun h => h) (fun hk => by
    rcases hk with ⟨_, _, _, _, _, _, heq, hk, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨⟩, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, ⟨⟩, -⟩
    cases heq
    rw [BC.LftCtx.kill_eq_of_dead hd] at hk
    simp only [Value.toBC, BCValueDeadBorrow]
    exact fun _ => hk) (fun hle hfg => hfg.mutBorrow_deadBorrow hle)
  simp only [Value.toBC, BCValueDeadBorrow] at hdb
  exact hdb (by rw [BC.LftVar.toFree?_monadLift]; exact .leDead hd hw.1)

mutual
/-- **`endable_dying` of every value read in the environment**, at the
    enclosing set of its position. -/
private theorem Value.endableDying_of_read
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hfacts : Env.PhaseOuterFacts D Δ Γ Alpha Ω) :
    ∀ (v : Value) {Α : BC.LftSet}, (∃ π, EnvRead Ω π v) →
      v.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) Α true →
      v.EndableDying D Δ (Env.hctx (Γ.kill Alpha) Ω) Α
  | .lit _ _, _, _, _ => by simp only [Value.EndableDying]
  | .var _ w, _, hr, hwf => by
      simp only [Value.EndableDying]
      obtain ⟨_, _, hwfw, _⟩ := hwf
      exact Value.endableDying_of_read hinv hfacts w (EnvRead.child hr (.var rfl rfl (.base rfl rfl))) hwfw
  | .tuple vs, _, hr, hwf => by
      simp only [Value.EndableDying]
      refine Values.endableDying_of_read hinv hfacts vs (fun w hw => ?_) hwf
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hw
      exact EnvRead.child hr (.fieldTuple rfl hi rfl (.base rfl rfl))
  | .mutLoan vis _ _ _ _ _, _, hr, hwf => by
      simp only [Value.EndableDying]
      intro hd
      obtain ⟨π, hr⟩ := hr
      have hs := hinv.headSource hfacts hr hd (fun h => h) rfl trivial
      cases vis with
      | true =>
          have hc := BCValueEndableSource_childSources hinv.wellFormed.declsWf
            (by simpa only [Value.toBC] using hwf.toBC)
            (by simpa only [Value.toBC, BC.Ty.Closed] using
              (hwf.weak hinv.wellFormed.declsWf).toBC_closed) hs
          simp only [Value.toBC, BCValueChildSources] at hc
          exact hinv.endableSourceH hc
      | false =>
          simp only [Value.toBC] at hs
          exact hinv.endableSourceH hs
  | .mutBorrow _ _ _ _ _ w, _, hr, hwf => by
      simp only [Value.EndableDying]
      refine ⟨fun hd => ?_, Value.endableDying_of_read hinv hfacts w
        (EnvRead.child hr (.derefMutBorrow rfl rfl (.base rfl rfl))) hwf.2.2.2.1⟩
      obtain ⟨π, hr⟩ := hr
      exact hinv.mutBorrow_giveBack hfacts hr hd
  | .deadMutBorrow _ _ _ _ _ none, _, _, _ => by simp only [Value.EndableDying]
  | .deadMutBorrow _ _ _ _ _ (some w), _, hr, hwf => by
      simp only [Value.EndableDying]
      exact Value.endableDying_of_read hinv hfacts w
        (EnvRead.child hr (.deadMutBorrow rfl rfl (.base rfl rfl))) hwf.2.2.2.2.2.2.2.2.2
  | .pinnedMutBorrow _ _ _ _ _ _ w, _, hr, hwf => by
      simp only [Value.EndableDying]
      exact Value.endableDying_of_read hinv hfacts w
        (EnvRead.child hr (.pinnedMutBorrow rfl rfl (.base rfl rfl))) hwf.2.2.2.1
  | .cyclicMutLoan .., _, _, _ => by simp only [Value.EndableDying]
  | .cyclicMutBorrow _ _ _ _ _ _ _ w, _, hr, hwf => by
      simp only [Value.EndableDying]
      exact Value.endableDying_of_read hinv hfacts w
        (EnvRead.child hr (.cyclicMutBorrow rfl rfl (.base rfl rfl))) hwf.2.2.2.1
  | .virtualMutLoan _ _ w _ _, _, hr, hwf => by
      simp only [Value.EndableDying]
      exact Value.endableDying_of_read hinv hfacts w
        (EnvRead.child hr (.virtualMutLoan rfl rfl (.base rfl rfl))) hwf.1
  | .fakeMutLoan _ w, _, hr, hwf => by
      simp only [Value.EndableDying]
      exact Value.endableDying_of_read hinv hfacts w
        (EnvRead.child hr (.fakeMutLoan rfl rfl (.base rfl rfl))) hwf
  | .shrLoan _ _ _ w, _, hr, hwf => by
      simp only [Value.EndableDying]
      exact Value.endableDying_of_read hinv hfacts w
        (EnvRead.child hr (.shrLoan rfl rfl (.base rfl rfl))) hwf.2
  | .shrBorrow .., _, _, _ => by simp only [Value.EndableDying]
  | .deadShrBorrow _ _ _ none, _, _, _ => by simp only [Value.EndableDying]
  | .deadShrBorrow _ _ _ (some w), _, hr, hwf => by
      simp only [Value.EndableDying]
      exact Value.endableDying_of_read hinv hfacts w
        (EnvRead.child hr (.deadShrBorrow rfl rfl (.base rfl rfl))) hwf.2.2.2.2.2.2
  | .resBorrow res _ _ _ _ _ _ _ _ _, _, hr, hwf => by
      simp only [Value.EndableDying]
      obtain ⟨π, hr⟩ := hr
      refine ⟨fun hd => ?_, fun hd => hinv.pending_resBorrow_return hfacts hr hd⟩
      rcases hinv.killCovered_or_source hfacts hr hd (fun h => h.1) with hk | hs |
        ⟨Αf, inside, Γf, hle, hfg⟩
      · rcases hk with ⟨_, _, _, _, _, _, ⟨⟩, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, heq, -, hf⟩ |
          ⟨_, _, _, _, _, _, _, _, _, ⟨⟩, -⟩
        cases heq
        exact .inl ⟨_, .reflOld rfl, .inr hf.change_alpha_inside⟩
      rotate_left
      · -- Forgettable-ReservedBorrow's BC premise forgets the latest promise (S4)
        have hD := hinv.wellFormed.declsWf
        have hwbc := (hwf.weak hD).toBCWF
        cases hfg with
        | resBorrow htarget hbc =>
            cases htarget
            cases res with
            | false =>
                simp only [Value.toBC] at hwbc
                have hf' := (BC.Forgettable.mutBorrow_inv' hD hwbc.toL hwbc.closed hbc).2.mono hle
                rw [← hinv.killSet_hidden] at hf'
                exact hinv.endableSourceH
                  (BCValueEndableSource_of_forgettable (Γv := Env.hctx Γ Ω) hf')
            | true =>
                simp only [Value.toBC, BC.Ty.WellFormed.resBorrow_iff] at hwbc
                have hmb := BC.Ty.WellFormed.mutBorrow_iff.mpr
                  ⟨hwbc.1.symm, hwbc.2.2.1, hwbc.2.1, hwbc.2.2.2.2⟩
                have hf' := (BC.Forgettable.mutBorrow_inv' hD hmb.toL hmb.closed hbc).2.mono hle
                rw [← hinv.killSet_hidden] at hf'
                exact hinv.endableSourceH
                  (BCValueEndableSource_of_forgettable (Γv := Env.hctx Γ Ω) hf')
        | _ => simp only [reduceCtorEq] at *
      have hc := BCValueEndableSource_childSources hinv.wellFormed.declsWf hwf.toBC
        ((hwf.weak hinv.wellFormed.declsWf).toBC_closed) hs
      cases res with
      | true =>
          simp only [Value.toBC, BCValueChildSources] at hc
          exact hinv.endableSourceH hc
      | false =>
          simp only [Value.toBC, BCValueChildSources] at hc
          exact hinv.endableSourceH hc
  | .activatedResBorrow _ _ _ _ w, _, hr, hwf => by
      simp only [Value.EndableDying]
      exact Value.endableDying_of_read hinv hfacts w
        (EnvRead.child hr (.activatedResBorrow rfl rfl (.base rfl rfl))) hwf.2.1
  | .cyclicResBorrow .., _, hr, hwf => by
      simp only [Value.EndableDying]
      obtain ⟨π, hr⟩ := hr
      intro hd
      refine ⟨hinv.pending_cyclicResBorrow_return hfacts hr hd, ?_⟩
      rcases hinv.killCovered_or_source hfacts hr hd (fun h => h) with hk | hs |
        ⟨Αf, inside, Γf, hle, hfg⟩
      · rcases hk with ⟨_, _, _, _, _, _, ⟨⟩, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨⟩, -⟩ |
          ⟨_, _, _, _, _, _, _, _, _, heq, -, hf⟩
        cases heq
        exact .inl ⟨_, .reflOld rfl, .inr hf.change_alpha_inside⟩
      rotate_left
      · have hs' := Forgettable.headSource_ofBC (Γv := Env.hctx Γ Ω)
          (by rwa [← hinv.killSet_hidden] at hle) hfg trivial
        have hc := BCValueEndableSource_childSources hinv.wellFormed.declsWf hwf.toBC
          ((hwf.weak hinv.wellFormed.declsWf).toBC_closed) hs'
        simp only [Value.toBC, BCValueChildSources] at hc
        exact hinv.endableSourceH hc
      have hc := BCValueEndableSource_childSources hinv.wellFormed.declsWf hwf.toBC
        ((hwf.weak hinv.wellFormed.declsWf).toBC_closed) hs
      simp only [Value.toBC, BCValueChildSources] at hc
      exact hinv.endableSourceH hc
  | .resLoan res _ _ _ _ w vis _ _ _ _, _, hr, hwf => by
      simp only [Value.EndableDying]
      have hrest := Value.endableDying_of_read hinv hfacts w
        (EnvRead.child hr (.resLoan rfl rfl (.base rfl rfl))) hwf.2.2.2.1
      obtain ⟨π, hr⟩ := hr
      refine ⟨fun h => ?_, fun hd => ?_, hrest⟩
      · obtain ⟨hres, hd⟩ := h
        subst hres
        exact hinv.pending_resLoan_current hfacts hr hd
      · rcases hinv.killCovered_or_source hfacts hr hd (fun h => h.2) with hk | hs |
          ⟨Αf, inside, Γf, hle, hfg⟩
        · exact (hk.elim rfl).elim
        rotate_left
        · -- Forgettable-ReservedLoan's BC premise forgets the latest future (S4)
          cases hfg with
          | resLoan htarget _ _ hbc =>
              cases htarget
              have hf' := (BC.Forgettable.subtype (.mutLoanRightOld rfl rfl (.reflOld rfl)) hbc).mono hle
              rw [← hinv.killSet_hidden] at hf'
              cases res with
              | false | true =>
                cases vis with
                | false | true =>
                  exact hinv.endableSourceH
                    (BCValueEndableSource_of_forgettable (Γv := Env.hctx Γ Ω) hf')
          | _ => simp only [reduceCtorEq] at *
        have hc := BCValueEndableSource_childSources hinv.wellFormed.declsWf hwf.toBC
          ((hwf.weak hinv.wellFormed.declsWf).toBC_closed) hs
        cases res with
        | true =>
            simp only [Value.toBC, BCValueChildSources] at hc
            exact hinv.endableSourceH
              (hc.2 (by
                rw [BC.LftVar.toFree?_monadLift, hinv.killSet_hidden]
                exact .leDead (.leDead hd hwf.2.2.1) hwf.1))
        | false =>
            cases vis with
            | true =>
                simp only [Value.toBC, BCValueChildSources] at hc
                exact hinv.endableSourceH hc
            | false =>
                simp only [Value.toBC] at hs
                exact hinv.endableSourceH hs
  | .activatedResLoan _ _ _ _ _ w, _, hr, hwf => by
      simp only [Value.EndableDying]
      exact Value.endableDying_of_read hinv hfacts w
        (EnvRead.child hr (.activatedResLoan rfl rfl (.base rfl rfl))) hwf.2.2.1
  | .cyclicResLoan vis _ _ _ _ _ _ w, _, hr, hwf => by
      simp only [Value.EndableDying]
      have hrest := Value.endableDying_of_read hinv hfacts w
        (EnvRead.child hr (.cyclicResLoan rfl rfl (.base rfl rfl))) hwf.2.2.2.1
      obtain ⟨π, hr⟩ := hr
      refine ⟨fun hd => ?_, hrest⟩
      have hs := hinv.headSource hfacts hr hd (fun h => h) rfl trivial
      cases vis with
      | true =>
          have hc := BCValueEndableSource_childSources hinv.wellFormed.declsWf
            (by simpa only [Value.toBC] using hwf.toBC)
            (by simpa only [Value.toBC, BC.Ty.Closed] using
              (hwf.weak hinv.wellFormed.declsWf).toBC_closed) hs
          simp only [Value.toBC, BCValueChildSources] at hc
          exact hinv.endableSourceH hc
      | false =>
          simp only [Value.toBC] at hs
          exact hinv.endableSourceH hs
  | .box w, _, hr, hwf => by
      simp only [Value.EndableDying]
      exact Value.endableDying_of_read hinv hfacts w
        (EnvRead.child hr (.derefBox rfl rfl (.base rfl rfl))) hwf
  | .adt _ _ _ _ _ vs _ _ _, _, hr, hwf => by
      simp only [Value.EndableDying]
      refine Values.endableDying_of_read hinv hfacts vs (fun w hw => ?_) hwf.adt_values
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hw
      exact EnvRead.child hr (.fieldAdt rfl hi rfl (.base rfl rfl))
  | .variants _ _ _ vs _, _, hr, hwf => by
      simp only [Value.EndableDying]
      refine Values.endableDying_of_read hinv hfacts vs (fun w hw => ?_) hwf.2.2
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hw
      exact EnvRead.child hr (.fieldVariants rfl hi rfl (.base rfl rfl))
  | .bot none _, _, _, _ => by simp only [Value.EndableDying]
  | .bot (some w) _, _, hr, hwf => by
      simp only [Value.EndableDying]
      exact Value.endableDying_of_read hinv hfacts w
        (EnvRead.child hr (.bot rfl rfl (.base rfl rfl))) hwf.2.2.1
  | .fnPtr .., _, _, _ => by simp only [Value.EndableDying]
  | .ifThenElse _ _ w _ _, _, hr, hwf => by
      simp only [Value.EndableDying]
      exact Value.endableDying_of_read hinv hfacts w
        (EnvRead.child hr (.ifThenElse rfl rfl (.base rfl rfl))) hwf.1

private theorem Values.endableDying_of_read
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hfacts : Env.PhaseOuterFacts D Δ Γ Alpha Ω) :
    ∀ (vs : List Value) {Α : BC.LftSet}, (∀ w ∈ vs, ∃ π, EnvRead Ω π w) →
      Values.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) Α vs true →
      Values.EndableDying D Δ (Env.hctx (Γ.kill Alpha) Ω) Α vs
  | [], _, _, _ => by simp only [Values.EndableDying]
  | w :: tl, _, hr, hwf => by
      simp only [Values.EndableDying]
      exact ⟨Value.endableDying_of_read hinv hfacts w (hr w (List.mem_cons_self ..)) hwf.1,
        Values.endableDying_of_read hinv hfacts tl (fun x hx => hr x (List.mem_cons_of_mem _ hx))
          hwf.2⟩
end

end

/-! ### Monotonicity of `endable_dying` along a weakening keeping the live lifetimes -/

section
variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ Ξ' : BC.LftCtx}

/-- BC endability moves along a weakening of the context that kills no live lifetime. -/
theorem BC.Ty.Endable.mono_live {Δ : BC.TyVarCtx} (h₁ : BC.Ctx.Le Ξ Ξ')
    (hd : ∀ a, BC.LftDead Ξ' a → BC.LftDead Ξ a) {τ : BC.Ty}
    (h : τ.Endable D Δ Ξ) : τ.Endable D Δ Ξ' := by
  induction h with
  | lit hv => exact .lit hv
  | var hv => exact .var hv
  | tuple hv _ ih => exact .tuple hv ih
  | mutBorrow hv hdd _ ih => exact .mutBorrow hv (fun hd' => (hdd (hd _ hd')).mono h₁) ih
  | shrBorrow hv => exact .shrBorrow hv
  | mutLoan hv _ ih => exact .mutLoan hv ih
  | shrLoan hv _ ih => exact .shrLoan hv ih
  | resBorrow hv _ hdd ih => exact .resBorrow hv ih (fun hd' => (hdd (hd _ hd')).mono h₁)
  | resLoan hv _ _ hdd ihc ihf =>
      exact .resLoan hv ihc ihf (fun hd' => (hdd (hd _ hd')).mono h₁)
  | box hv _ ih => exact .box hv ih
  | bot hv => exact .bot hv
  | fnPtr hv => exact .fnPtr hv
  | adtPending hv hdd hp hf =>
      obtain ⟨i, hi, hdi⟩ := hp
      exact .adtPending hv hdd ⟨i, hi, h₁.lftDead hdi⟩ (hf.mono h₁)
  | adt hv hdd hnp _ ih =>
      exact .adt hv hdd (fun ⟨i, hi, hdi⟩ => hnp ⟨i, hi, hd _ hdi⟩) ih
  | cons hv _ ih => exact .cons hv ih
  | symbolic hv => exact .symbolic hv
  | ifThenElse hv _ _ ih₀ ih₁ => exact .ifThenElse hv ih₀ ih₁
  | variants hv _ ih => exact .variants hv ih

/-- `endable_source` moves along a weakening of the context that kills no live lifetime, and to a
    larger enclosing set. -/
theorem EndableSource.mono_live (h₁ : BC.Ctx.Le Ξ Ξ')
    (hd : ∀ a, BC.LftDead Ξ' a → BC.LftDead Ξ a) {Α Α' : BC.LftSet} (hA : Α ⊆ Α')
    {τ : BC.Ty} (h : EndableSource D Δ Ξ Α τ) : EndableSource D Δ Ξ' Α' τ := by
  rcases h with ⟨τ', hs, he | hf⟩ | ⟨Α₁, τ', hs, ⟨T, T_d, τ_d, Α_d, inside, αs, τs, gs, δs, hT, hl,
      ht, hgδ, hng, hfg, hc, hnd, hndδ, hend, hτ⟩ | ⟨T, T_d, n, τ_d, Α_d, inside, αs, τs, γs, gs,
      δs, hT, hl, ht, hγ, hgδ, hng, hfg, hc, hnd, hndγ, hndδ, hend, hτ⟩⟩
  · exact .inl ⟨τ', (BC.Subtype.mono h₁ hs).mono_alpha hA, .inl (BC.Ty.Endable.mono_live h₁ hd he)⟩
  · exact .inl ⟨τ', (BC.Subtype.mono h₁ hs).mono_alpha hA,
      .inr ((BC.Forgettable.mono h₁ hf).mono_alpha hA)⟩
  · exact .inr ⟨Α₁, τ', BC.Subtype.mono h₁ hs, .inl ⟨T, T_d, τ_d, Α_d, inside, αs, τs, gs, δs, hT,
      hl, ht, hgδ, hng, hfg, hc, fun i hi hdi => hnd i hi (hd _ hdi),
      fun m hm hdm => hndδ m hm (hd _ hdm),
      fun j hj hfj => BC.Ty.Endable.mono_live h₁ hd (hend j hj hfj), hτ⟩⟩
  · exact .inr ⟨Α₁, τ', BC.Subtype.mono h₁ hs, .inr ⟨T, T_d, n, τ_d, Α_d, inside, αs, τs, γs, gs,
      δs, hT, hl, ht, hγ, hgδ, hng, hfg, hc, fun i hi hdi => hnd i hi (hd _ hdi),
      fun l hl' hdl => hndγ l hl' (hd _ hdl), fun m hm hdm => hndδ m hm (hd _ hdm),
      fun j hj hfj => BC.Ty.Endable.mono_live h₁ hd (hend j hj hfj), hτ⟩⟩

/-- `filter_le` grows along a weakening of the context that kills no live lifetime. -/
theorem BC.LftSet.filterLe_mono_live (h₁ : BC.Ctx.Le Ξ Ξ')
    (hd : ∀ a, BC.LftDead Ξ' a → BC.LftDead Ξ a) (μ : Option Lifetime) {Α Α' : BC.LftSet}
    (hA : Α ⊆ Α') : BC.LftSet.filterLe Ξ μ Α ⊆ BC.LftSet.filterLe Ξ' μ Α' := by
  intro β hβ
  rcases BC.LftSet.filterLe_ctxLe h₁ β (BC.LftSet.filterLe_mono hA hβ) with h | h
  · exact h
  · obtain ⟨hl, -⟩ := BC.LftSet.mem_filterLe.mp hβ
    cases β with
    | none => exact absurd hl id
    | some b =>
        cases hd _ h with
        | dead hdeq hn => cases hdeq; exact absurd hl hn
        | emptyDead hdeq => cases hdeq

mutual
/-- `endable_dying` moves along a weakening of the context that kills no live lifetime, and to a
    larger enclosing set. -/
theorem Value.EndableDying.mono_live (h₁ : BC.Ctx.Le Ξ Ξ')
    (hd : ∀ a, BC.LftDead Ξ' a → BC.LftDead Ξ a)
    (hlive : ∀ x, x ∈ Ξ.live → x ∈ Ξ'.live) :
    ∀ {v : Value} {Α Α' : BC.LftSet}, Α ⊆ Α' → v.EndableDying D Δ Ξ Α →
      v.EndableDying D Δ Ξ' Α'
  | .lit _ _, _, _, _, _ => trivial
  | .var _ v, _, _, hA, h => Value.EndableDying.mono_live h₁ hd hlive (v := v) hA h
  | .tuple vs, _, _, hA, h => Values.EndableDying.mono_live h₁ hd hlive (vs := vs) hA h
  | .mutBorrow _ α₀ _ _ _ v, _, _, hA, h =>
      ⟨fun hdd => BC.Subtype.mono h₁ (h.1 (hd _ hdd)),
        Value.EndableDying.mono_live h₁ hd hlive (v := v)
          (BC.LftSet.filterLe_mono_live h₁ hd (some α₀) hA) h.2⟩
  | .deadMutBorrow _ _ _ _ _ none, _, _, _, _ => trivial
  | .deadMutBorrow _ _ _ _ _ (some v), _, _, hA, h =>
      Value.EndableDying.mono_live h₁ hd hlive (v := v) hA h
  | .cyclicMutBorrow _ _ _ _ _ _ _ v, _, _, _, h =>
      Value.EndableDying.mono_live h₁ hd hlive (v := v) (subset_refl _) h
  | .pinnedMutBorrow _ α₀ _ _ _ _ v, _, _, hA, h =>
      Value.EndableDying.mono_live h₁ hd hlive (v := v)
        (BC.LftSet.filterLe_mono_live h₁ hd (some α₀) hA) h
  | .mutLoan .., _, _, hA, h => fun hdd => (h (hd _ hdd)).mono_live h₁ hd hA
  | .cyclicMutLoan .., _, _, _, _ => trivial
  | .virtualMutLoan _ _ v _ _, _, _, hA, h => Value.EndableDying.mono_live h₁ hd hlive (v := v) hA h
  | .fakeMutLoan _ v, _, _, hA, h => Value.EndableDying.mono_live h₁ hd hlive (v := v) hA h
  | .shrLoan vis _ _ v, _, _, hA, h => by
      cases vis with
      | true =>
          exact Value.EndableDying.mono_live h₁ hd hlive (v := v) (Finset.insert_subset_insert _ hA) h
      | false => exact Value.EndableDying.mono_live h₁ hd hlive (v := v) hA h
  | .shrBorrow .., _, _, _, _ => trivial
  | .deadShrBorrow _ _ _ none, _, _, _, _ => trivial
  | .deadShrBorrow _ _ _ (some v), _, _, hA, h =>
      Value.EndableDying.mono_live h₁ hd hlive (v := v) hA h
  | .resBorrow _ _ _ _ _ _ β₀ _ _ _, _, _, hA, h =>
      ⟨fun hdd => (h.1 (hd _ hdd)).mono_live h₁ hd
          (BC.LftSet.filterLe_mono_live h₁ hd (some β₀) hA),
        fun hdd => BC.Subtype.mono h₁ (h.2 (hd _ hdd))⟩
  | .activatedResBorrow _ _ _ _ v, _, _, hA, h =>
      Value.EndableDying.mono_live h₁ hd hlive (v := v) hA h
  | .cyclicResBorrow _ _ β₀ _ _ _ _ _, _, _, hA, h => fun hdd =>
      ⟨BC.Subtype.mono h₁ (h (hd _ hdd)).1, (h (hd _ hdd)).2.mono_live h₁ hd
        (BC.LftSet.filterLe_mono_live h₁ hd (some β₀) hA)⟩
  | .resLoan _ _ α₀ _ _ v _ _ _ _ _, _, _, hA, h =>
      ⟨fun hr => ⟨BC.Subtype.mono h₁ (h.1 ⟨hr.1, hd _ hr.2⟩).1,
          (h.1 ⟨hr.1, hd _ hr.2⟩).2.mono h₁ fun η _ hη => hlive η hη⟩,
        fun hdd => (h.2.1 (hd _ hdd)).mono_live h₁ hd hA,
        Value.EndableDying.mono_live h₁ hd hlive (v := v)
          (BC.LftSet.filterLe_mono_live h₁ hd (some α₀) hA) h.2.2⟩
  | .activatedResLoan _ _ _ _ _ v, _, _, hA, h =>
      Value.EndableDying.mono_live h₁ hd hlive (v := v) hA h
  | .cyclicResLoan _ _ _ _ _ _ _ v, _, _, hA, h =>
      ⟨fun hdd => (h.1 (hd _ hdd)).mono_live h₁ hd hA,
        Value.EndableDying.mono_live h₁ hd hlive (v := v) (subset_refl _) h.2⟩
  | .box v, _, _, hA, h => Value.EndableDying.mono_live h₁ hd hlive (v := v) hA h
  | .bot none _, _, _, _, _ => trivial
  | .bot (some v) _, _, _, hA, h => Value.EndableDying.mono_live h₁ hd hlive (v := v) hA h
  | .fnPtr .., _, _, _, _ => trivial
  | .adt _ _ _ _ _ vs _ _ _, _, _, hA, h =>
      Values.EndableDying.mono_live h₁ hd hlive (vs := vs) hA h
  | .variants _ _ _ vs _, _, _, hA, h =>
      Values.EndableDying.mono_live h₁ hd hlive (vs := vs) hA h
  | .ifThenElse _ _ v _ _, _, _, hA, h => Value.EndableDying.mono_live h₁ hd hlive (v := v) hA h

theorem Values.EndableDying.mono_live (h₁ : BC.Ctx.Le Ξ Ξ')
    (hd : ∀ a, BC.LftDead Ξ' a → BC.LftDead Ξ a)
    (hlive : ∀ x, x ∈ Ξ.live → x ∈ Ξ'.live) :
    ∀ {vs : List Value} {Α Α' : BC.LftSet}, Α ⊆ Α' → Values.EndableDying D Δ Ξ Α vs →
      Values.EndableDying D Δ Ξ' Α' vs
  | [], _, _, _, _ => trivial
  | _ :: _, _, _, hA, ⟨h, hs⟩ =>
      ⟨Value.EndableDying.mono_live h₁ hd hlive hA h,
        Values.EndableDying.mono_live h₁ hd hlive hA hs⟩
end

end

/-- **The `endable_dying` premise of `Reorg-EndLifetimes`**, at the entry of the
    lifetime-ending phase (regular case). Every binding, named or anonymous, in
    every frame, is read at the root path, where its enclosing set is `∅`. -/
theorem Env.ReorgInvariant.endableDying {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hfacts : Env.PhaseOuterFacts D Δ Γ Alpha Ω) :
    Env.EndableDying D Δ (Γ.kill Alpha) Ω := by
  intro p hp
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  have hr : EnvRead Ω ⟨i, []⟩ p.2 :=
    .base (by simp only [Env.lookup, hi, Option.map_some]) (.base rfl rfl)
  exact (Value.endableDying_of_read hinv hfacts p.2 ⟨_, hr⟩
    (hinv.wellFormed.bindingsWf p hp)).mono_live (Env.hctx_le_hctx _ _)
    (fun _ h => Iff.rfl.mpr h)
    (fun x h => (Env.hctx_live_iff _ _ x).mpr
      ((BC.LftCtx.extend_nil_live _ _ x).mpr ((Env.hctx_live_mem_iff _ _ x).mp h)))
    (subset_refl _)

end BorrowCheck.LLBCA

end
