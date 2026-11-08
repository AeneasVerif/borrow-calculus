module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.Cleanup

attribute [local semireducible] BorrowCheck.LLBCA.Env.wfCtx

@[expose] public section

namespace BorrowCheck.LLBCA

inductive DirectSimpleValue (Γ : BC.LftCtx)
    (v v' : Value) : Prop where
  | step : ∀ {P : PathElems} {old new : Value},
      Read v P old →
      Write v P new v' →
      (∀ {Ω Ω' : Env} {π : Path},
        EnvRead Ω π old →
        EnvWrite Ω π new Ω' →
        DirectSimpleEnd Γ Ω Ω') →
      DirectSimpleValue Γ v v'

def SimpleValueEnd (Γ : BC.LftCtx)
    (v v' : Value) : Prop :=
  Relation.ReflTransGen (DirectSimpleValue Γ) v v'

private def singletonEnv (v : Value) : Env :=
  Env.consAnon v ⟨[]⟩

private theorem singletonEnv.lookup_zero (v : Value) :
    (singletonEnv v).lookup 0 = some v := by
  simp [singletonEnv, Env.consAnon, Env.lookup]

private theorem singletonEnv.allValid
    {Γ : BC.LftCtx} {v : Value}
    (h : v.AllValidLifetimes Γ) :
    Env.AllValidLifetimes Γ (singletonEnv v) := by
  intro p hp
  simp [singletonEnv, Env.consAnon] at hp
  subst p
  exact Value.AllValidLifetimes.hctx_iff.mpr <| h.monoLive fun _ ha => BC.LftCtx.live_extend_nil ha

private theorem singletonEnv.allNoHard
    {Γ : BC.LftCtx} {v : Value}
    (h : v.NoHardPendingIn Γ) :
    (singletonEnv v).AllNoHard Γ := by
  intro p hp
  simp [singletonEnv, Env.consAnon] at hp
  subst p
  exact h

private theorem singletonEnv.pendingCount
    {Γ : BC.LftCtx} {v : Value} :
    (singletonEnv v).pendingCount Γ =
      v.pendingCount Γ := by
  simp [singletonEnv, Env.consAnon, Env.pendingCount]

private theorem EnvRead.singleton_inv
    {v old : Value} {π : Path}
    (h : EnvRead (singletonEnv v) π old) :
    π.pos = 0 ∧ Read v π.projs old := by
  cases h with
  | @base root hlook hread =>
      cases π with
      | mk pos projs =>
          cases pos with
          | zero =>
              have hroot : root = v :=
                Option.some.inj
                  (hlook.symm.trans (singletonEnv.lookup_zero v))
              subst root
              exact ⟨rfl, hread⟩
          | succ pos =>
              simp [singletonEnv, Env.consAnon, Env.lookup] at hlook

private theorem EnvWrite.singleton_inv
    {v new : Value} {π : Path} {Ω' : Env}
    (h : EnvWrite (singletonEnv v) π new Ω') :
    ∃ v',
      Write v π.projs new v' ∧ Ω' = singletonEnv v' := by
  cases h with
  | @base root root' hlook hwrite hΩ =>
      have hroot : root = v := by
        have hzero := singletonEnv.lookup_zero v
        cases π with
        | mk pos projs =>
            cases pos with
            | zero =>
                exact Option.some.inj (hlook.symm.trans hzero)
            | succ pos =>
                simp [singletonEnv, Env.consAnon, Env.lookup] at hlook
      subst root
      subst Ω'
      cases π with
      | mk pos projs =>
          cases pos with
          | zero =>
              exact ⟨root', hwrite, by
                simp [singletonEnv, Env.consAnon, Env.update,
                  Env.updateElems]⟩
          | succ pos =>
              simp [singletonEnv, Env.consAnon, Env.lookup] at hlook

private theorem DirectSimpleEnd.singleton_inv
    {Γ : BC.LftCtx}
    {v : Value} {Ω' : Env}
    (h : DirectSimpleEnd Γ (singletonEnv v) Ω') :
    ∃ v', DirectSimpleValue Γ v v' ∧
      Ω' = singletonEnv v' := by
  cases h with
  | resLoanKeep hr hd hl hw =>
      obtain ⟨hp, hr⟩ := hr.singleton_inv
      obtain ⟨v', hw, he⟩ := hw.singleton_inv
      exact ⟨v', .step hr hw (fun hr hw => .resLoanKeep hr hd hl hw), he⟩
  | resBorrowKeep hr hd hl hw =>
      obtain ⟨hp, hr⟩ := hr.singleton_inv
      obtain ⟨v', hw, he⟩ := hw.singleton_inv
      exact ⟨v', .step hr hw (fun hr hw => .resBorrowKeep hr hd hl hw), he⟩
  | cyclicResBorrowKeep hr hd hl hw =>
      obtain ⟨hp, hr⟩ := hr.singleton_inv
      obtain ⟨v', hw, he⟩ := hw.singleton_inv
      exact ⟨v', .step hr hw (fun hr hw => .cyclicResBorrowKeep hr hd hl hw), he⟩
  | activatedResLoan hr hd hw =>
      obtain ⟨hp, hr⟩ := hr.singleton_inv
      obtain ⟨v', hw, he⟩ := hw.singleton_inv
      exact ⟨v', .step hr hw (fun hr hw => .activatedResLoan hr hd hw), he⟩
  | activatedResBorrow hr hd hw =>
      obtain ⟨hp, hr⟩ := hr.singleton_inv
      obtain ⟨v', hw, he⟩ := hw.singleton_inv
      exact ⟨v', .step hr hw (fun hr hw => .activatedResBorrow hr hd hw), he⟩
  | deadMutBorrow hread hmem hwrite =>
      obtain ⟨hpos, hr⟩ := hread.singleton_inv
      obtain ⟨v', hw, hΩ⟩ := hwrite.singleton_inv
      exact ⟨v', .step hr hw (fun hread hwrite => by
        exact .deadMutBorrow hread hmem hwrite), hΩ⟩
  | pinnedMutBorrowReset hread hmem hwrite =>
      obtain ⟨hpos, hr⟩ := hread.singleton_inv
      obtain ⟨v', hw, hΩ⟩ := hwrite.singleton_inv
      exact ⟨v', .step hr hw (fun hread hwrite => by
        exact .pinnedMutBorrowReset hread hmem hwrite), hΩ⟩
  | deadShrBorrow hread hmem hwrite =>
      obtain ⟨hpos, hr⟩ := hread.singleton_inv
      obtain ⟨v', hw, hΩ⟩ := hwrite.singleton_inv
      exact ⟨v', .step hr hw (fun hread hwrite => by
        exact .deadShrBorrow hread hmem hwrite), hΩ⟩
  | shrBorrowKeep hread hmem hdead hlive hwrite =>
      obtain ⟨hpos, hr⟩ := hread.singleton_inv
      obtain ⟨v', hw, hΩ⟩ := hwrite.singleton_inv
      exact ⟨v', .step hr hw (fun hread hwrite => by
        exact .shrBorrowKeep hread hmem hdead hlive hwrite), hΩ⟩
  | shrLoan hread hmem hdead hwrite =>
      obtain ⟨hpos, hr⟩ := hread.singleton_inv
      obtain ⟨v', hw, hΩ⟩ := hwrite.singleton_inv
      exact ⟨v', .step hr hw (fun hread hwrite => by
        exact .shrLoan hread hmem hdead hwrite), hΩ⟩
  | mutBorrowKeep hread hmem hdead hlive hwrite =>
      obtain ⟨hpos, hr⟩ := hread.singleton_inv
      obtain ⟨v', hw, hΩ⟩ := hwrite.singleton_inv
      exact ⟨v', .step hr hw (fun hread hwrite => by
        exact .mutBorrowKeep hread hmem hdead hlive hwrite), hΩ⟩
  | cyclicMutBorrowKeep hread hmem hwrite =>
      obtain ⟨hpos, hr⟩ := hread.singleton_inv
      obtain ⟨v', hw, hΩ⟩ := hwrite.singleton_inv
      exact ⟨v', .step hr hw (fun hread hwrite => by
        exact .cyclicMutBorrowKeep hread hmem hwrite), hΩ⟩
  | fakeMutLoan hread hmem hdead hwrite =>
      obtain ⟨hpos, hr⟩ := hread.singleton_inv
      obtain ⟨v', hw, hΩ⟩ := hwrite.singleton_inv
      exact ⟨v', .step hr hw (fun hread hwrite => by
        exact .fakeMutLoan hread hmem hdead hwrite), hΩ⟩
  | cyclicMutLoan hread hmem hdead hwrite =>
      obtain ⟨hpos, hr⟩ := hread.singleton_inv
      obtain ⟨v', hw, hΩ⟩ := hwrite.singleton_inv
      exact ⟨v', .step hr hw (fun hread hwrite => by
        exact .cyclicMutLoan hread hmem hdead hwrite), hΩ⟩

theorem Value.simpleEndRun
    {Γ Ξ : BC.LftCtx} {v : Value}
    (hvalid : v.AllValidLifetimes Γ)
    (hhard : v.NoHardPendingIn Ξ)
    (hfuture : ∀ {P : PathElems} {w : Value}, Read v P w →
      w.PendingFutureValid Ξ) :
    ∃ v',
      SimpleValueEnd Ξ v v' ∧
      v'.AllValidLifetimes (Γ.extend v.hidden []) ∧
      v'.NoHardPendingIn Ξ ∧
      v'.noLifetimeFor Ξ := by
  obtain ⟨Ω', hsteps, hvalid', hhard', hnone⟩ :=
    Env.simpleEndRun
      (singletonEnv.allValid hvalid)
      (singletonEnv.allNoHard hhard)
      (by
        intro π w hr
        obtain ⟨hpos, hi⟩ := hr.singleton_inv
        exact hfuture hi)
  have key : ∀ {Ω'},
      SimpleReorgEnd Ξ
        (singletonEnv v) Ω' →
      ∃ v',
        SimpleValueEnd Ξ v v' ∧
        Ω' = singletonEnv v' := by
    intro Ω' hsteps
    induction hsteps with
    | refl =>
        exact ⟨v, Relation.ReflTransGen.refl, rfl⟩
    | tail hprefix hlast ih =>
        obtain ⟨mid, hp, hmid⟩ := ih
        rw [hmid] at hlast
        obtain ⟨out, hs, hout⟩ := hlast.singleton_inv
        exact ⟨out, Relation.ReflTransGen.tail hp hs, hout⟩
  obtain ⟨v', hvalueSteps, hΩ'⟩ := key hsteps
  have hhid : Ω'.hidden = (singletonEnv v).hidden := hsteps.hidden_eq
  subst Ω'
  have hvh : (singletonEnv v).hidden = v.hidden := by
    simp [singletonEnv, Env.hidden]
  have hvValid : v'.AllValidLifetimes (Γ.extend v.hidden []) := by
    have h := hvalid' (.anon, v') (by simp [singletonEnv, Env.consAnon])
    rwa [Value.AllValidLifetimes.hctx_iff, hhid, hvh] at h
  have hvHard : v'.NoHardPendingIn Ξ := by
    exact hhard'
      (.anon, v')
      (by simp [singletonEnv, Env.consAnon])
  have hvNone : v'.noLifetimeFor Ξ := by
    exact Env.pendingCount_eq_zero_bindings.mp hnone
      (.anon, v')
      (by simp [singletonEnv, Env.consAnon])
  exact ⟨v', hvalueSteps, hvValid, hvHard, hvNone⟩

theorem SimpleValueEnd.fakeMutLoan
    {Γ : BC.LftCtx}
    {α : Option Lifetime} {v v' : Value}
    (h : SimpleValueEnd Γ v v') :
    SimpleValueEnd Γ (.fakeMutLoan α v)
      (.fakeMutLoan α v') := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hprefix hlast ih =>
      cases hlast with
      | @step P old new hread hwrite hdirect =>
          have hstep :
              DirectSimpleValue Γ
                (.fakeMutLoan α _) (.fakeMutLoan α _) :=
            .step
              (.fakeMutLoan rfl rfl hread)
              (.fakeMutLoan rfl rfl rfl hwrite)
              hdirect
          exact Relation.ReflTransGen.tail ih hstep

private theorem DirectSimpleValue.lift
    {Γ : BC.LftCtx}
    {Ω : Env} {π : Path} {v v' : Value}
    (hroot : EnvRead Ω π v)
    (hstep : DirectSimpleValue Γ v v') :
    ∃ Ω',
      DirectSimpleEnd Γ Ω Ω' ∧
      EnvRead Ω' π v' ∧
      EnvWrite Ω π v' Ω' ∧
      Ω'.pendingCount Γ + v.pendingCount Γ =
        Ω.pendingCount Γ + v'.pendingCount Γ := by
  cases hstep with
  | @step P old new hread hwrite hdirect =>
      obtain ⟨Ω', hrootWrite⟩ := hroot.write_exists (new := v')
      have hwrite' : EnvWrite Ω (π ++ P) new Ω' :=
        EnvWrite.append hroot hwrite hrootWrite
      exact ⟨Ω', hdirect (hroot.append hread) hwrite',
        hrootWrite.read_written,
        hrootWrite,
        Env.pendingCount_write_balance
          (Γ := Γ) hroot hrootWrite⟩

theorem SimpleValueEnd.lift
    {Γ : BC.LftCtx}
    {Ω : Env} {π : Path} {v v' : Value}
    (hroot : EnvRead Ω π v)
    (hsteps : SimpleValueEnd Γ v v') :
    ∃ Ω',
      SimpleReorgEnd Γ Ω Ω' ∧
      EnvRead Ω' π v' ∧
      Ω'.pendingCount Γ + v.pendingCount Γ =
        Ω.pendingCount Γ + v'.pendingCount Γ := by
  induction hsteps generalizing Ω with
  | refl =>
      exact ⟨Ω, Relation.ReflTransGen.refl, hroot, by omega⟩
  | tail hprefix hlast ih =>
      obtain ⟨Ω₁, hprefix', hroot₁, hbalance₀⟩ := ih hroot
      obtain ⟨Ω', hlast', hroot', hrootWrite, hbalance₁⟩ :=
        hlast.lift hroot₁
      exact ⟨Ω', Relation.ReflTransGen.tail hprefix' hlast',
        hroot', by omega⟩

private theorem SimpleValueEnd.lift_disjoint
    {Γ : BC.LftCtx}
    {Ω : Env} {π π' : Path} {v v' other : Value}
    (hroot : EnvRead Ω π v)
    (hother : EnvRead Ω π' other)
    (hdisj : Path.Disjoint π π')
    (hsteps : SimpleValueEnd Γ v v') :
    ∃ Ω',
      SimpleReorgEnd Γ Ω Ω' ∧
      EnvRead Ω' π v' ∧
      EnvRead Ω' π' other ∧
      Ω'.pendingCount Γ + v.pendingCount Γ =
        Ω.pendingCount Γ + v'.pendingCount Γ := by
  induction hsteps generalizing Ω with
  | refl =>
      exact ⟨Ω, Relation.ReflTransGen.refl,
        hroot, hother, by omega⟩
  | tail hprefix hlast ih =>
      obtain ⟨Ω₁, hprefix', hroot₁, hother₁, hbalance₀⟩ :=
        ih hroot hother
      obtain ⟨Ω', hlast', hroot', hrootWrite, hbalance₁⟩ :=
        hlast.lift hroot₁
      have hother' : EnvRead Ω' π' other :=
        (EnvWrite.read_disjoint hrootWrite hdisj).mpr hother₁
      exact ⟨Ω', Relation.ReflTransGen.tail hprefix' hlast',
        hroot', hother', by omega⟩

end BorrowCheck.LLBCA

end
