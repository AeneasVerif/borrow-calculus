import BorrowCheck.LLBCA.Proofs.Sim.Assign.AssignCore
import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype
import BorrowCheck.LLBCA.Proofs.Sim.Acyclic
import BorrowCheck.LLBCA.Proofs.Sim.Operand.ConsWf

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

def Value.NoMutBorrow (v : Value) : Prop :=
  ∀ {Q : BC.PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {current : Value},
    ¬Read v Q (.mutBorrow ℓ α₀ α τ_p current)

theorem Copy.noMutBorrow {Δ : TyVarCtx} {Γ : LftCtx} {v out : Value}
    (hcopy : Copy Δ Γ v out) :
    out.NoMutBorrow := by
  induction hcopy with
  | lit hv hout =>
      subst hv
      subst hout
      intro Q ℓ α₀ α τ_p current hread
      cases hread with
      | _ => simp_all
  | var hv hout _ hinner ih =>
      subst hv
      subst hout
      intro Q ℓ α₀ α τ_p current hread
      cases hread with
      | var hvalue hP hreadInner =>
          injection hvalue
          subst_vars
          exact ih hreadInner
      | _ => simp_all
  | shrBorrow hv hout hshared hle =>
      subst hv
      subst hout
      intro Q k α₀ α' τ_p current hread
      cases hread with
      | _ => simp_all
  | tuple hv hout hlen hcomponents ih =>
      subst_vars
      intro Q k α₀ α τ_p current hread
      cases hread with
      | fieldTuple hv hlookup hP hinner =>
          injection hv
          subst_vars
          obtain ⟨hi, hget⟩ :=
            List.getElem?_eq_some_iff.mp hlookup
          rw [← hget] at hinner
          exact ih _ (by omega) hinner
      | _ => simp_all
  | shrLoan hv hinner ih =>
      subst hv
      exact ih
  | virtualMutLoanSkip hv hinner ih =>
      subst hv
      exact ih
  | fakeMutLoanSkip hv hinner ih =>
      subst hv
      exact ih
  | deadMutBorrowSkip hv hinner ih =>
      subst hv
      exact ih
  | deadShrBorrowSkip hv hinner ih =>
      subst hv
      exact ih
  | botSkip hv hinner ih =>
      subst hv
      exact ih

theorem Subtype.noMutBorrow {Δ : TyVarCtx} {Γ : LftCtx}
    {Λ : Finset LoanId} {v out : Value}
    (hsub : Subtype D Δ Γ Λ v out)
    (hnv : v.NoMutBorrow) :
    out.NoMutBorrow := by
  intro Q ℓ α₀ α τ_p current hread
  obtain ⟨Q₀, β₀, β, σ_p, sourceCurrent,
      hsource, htrace⟩ :=
    hsub.mutBorrowOrigin hread
  exact hnv hsource

theorem Env.BorrowAcyclic.consAnon_noMutBorrow
    {Ω : Env} {v : Value}
    (hacyc : Ω.BorrowAcyclic)
    (hnv : v.NoMutBorrow) :
    (Env.consAnon v Ω).BorrowAcyclic := by
  apply hacyc.of_direct_origin
  intro ℓ ℓ' hdep
  cases hdep with
  | @mutLoan π Q vis source target α₀ α
      α'₀ α' τ_p τ'_f τs' current
      hsource htarget houter hinner =>
      subst_vars
      obtain ⟨pos, projs⟩ := π
      cases pos with
      | zero =>
          rw [consAnon_envRead_zero] at houter
          exact (hnv houter).elim
      | succ i =>
          rw [consAnon_envRead_succ] at houter
          exact BorrowDep.mutLoan houter hinner
  | @mutBorrow π Q source target α₀ β₀
      α β τ_p τ'_p current current'
      hsource htarget houter hinner =>
      subst_vars
      obtain ⟨pos, projs⟩ := π
      cases pos with
      | zero =>
          rw [consAnon_envRead_zero] at houter
          exact (hnv houter).elim
      | succ i =>
          rw [consAnon_envRead_succ] at houter
          exact BorrowDep.mutBorrow houter hinner

theorem Env.BorrowAcyclic.tuple_of_stack
    {Ω : Env} {vs : List Value}
    (hacyc : Env.BorrowAcyclic
      (Env.consAnonList vs.reverse Ω)) :
    (Env.consAnon (.tuple vs) Ω).BorrowAcyclic := by
  apply hacyc.of_direct_origin
  intro ℓ ℓ' hdep
  cases hdep with
  | mutLoan hsource htarget houter hinner =>
      subst_vars
      obtain ⟨π, hcorr, houter'⟩ :=
        envRead_tuple_to_stack' houter (by simp)
      exact BorrowDep.mutLoan houter' hinner
  | mutBorrow hsource htarget houter hinner =>
      subst_vars
      obtain ⟨π, hcorr, houter'⟩ :=
        envRead_tuple_to_stack' houter (by simp)
      exact BorrowDep.mutBorrow houter' hinner

theorem Env.BorrowAcyclic.cons_of_stack
    {Ω : Env} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {τargs : List BC.Value} {vs : List Value}
    (hacyc : Env.BorrowAcyclic
      (Env.consAnonList vs.reverse Ω)) :
    (Env.consAnon
      (.adt T (some n) true αs τargs vs) Ω).BorrowAcyclic := by
  apply hacyc.of_direct_origin
  intro ℓ ℓ' hdep
  cases hdep with
  | mutLoan hsource htarget houter hinner =>
      subst_vars
      obtain ⟨π, hcorr, houter'⟩ :=
        envRead_cons_to_stack' houter (by simp)
      exact BorrowDep.mutLoan houter' hinner
  | mutBorrow hsource htarget houter hinner =>
      subst_vars
      obtain ⟨π, hcorr, houter'⟩ :=
        envRead_cons_to_stack' houter (by simp)
      exact BorrowDep.mutBorrow houter' hinner

theorem Relocated.source_append
    {i : Nat} {Pi suffix : BC.PathElems}
    {source target source' : BC.Path}
    (h₀ : Relocated i Pi source target)
    (h₁ : Relocated i Pi source' (target ++ suffix)) :
    source' = source ++ suffix := by
  obtain ⟨p, P⟩ := source
  obtain ⟨p', P'⟩ := source'
  rcases h₀ with rfl | ⟨rfl, Q, rfl, rfl⟩
  case inl =>
    rcases h₁ with hshift |
      ⟨hpos, Q', hprojs, hzero⟩
    · injection hshift with hpos hprojs
      change p + 1 = p' + 1 at hpos
      have hp : p = p' := by omega
      subst p'
      change P ++ suffix = P' at hprojs
      cases hprojs
      rfl
    · have hposZero := congrArg BC.Path.pos hzero
      simp at hposZero
  case inr =>
    rcases h₁ with hshift |
      ⟨hpos, Q', hprojs, hzero⟩
    · have hposShift := congrArg BC.Path.pos hshift
      simp at hposShift
    · injection hzero with hpos' hprojs'
      change Q ++ suffix = Q' at hprojs'
      subst Q'
      apply congrArg₂ BC.Path.mk
      · exact hpos
      · simpa [List.append_assoc] using hprojs

theorem Env.BorrowAcyclic.move_relocate
    {Γ : LftCtx} {Ω Ω' : Env} {p : BC.Place}
    {v : Value} {π : BC.Path} {τ : BC.Value}
    (hacyc : Ω.BorrowAcyclic)
    (hpl : Place Γ Ω p .mut v π)
    (hwrite : EnvWrite Ω π (.bot none τ) Ω') :
    (Env.consAnon v Ω').BorrowAcyclic := by
  obtain ⟨i, Pi⟩ := π
  cases hpl with
  | base hfind hlook hpe =>
      obtain ⟨Pi₀, hpath, hreadV⟩ :=
        place_mut_read hpe rfl
      simp only [BC.Path.mk.injEq, List.nil_append] at hpath
      obtain ⟨rfl, rfl⟩ := hpath
      cases hwrite with
      | @base old out hlook' hwriteValue hΩ =>
          change Ω.lookup i = some old at hlook'
          obtain rfl : old = _ :=
            Option.some.inj (hlook'.symm.trans hlook)
          subst hΩ
          apply hacyc.of_direct_origin
          intro ℓ ℓ' hdep
          cases hdep with
          | @mutLoan π Q vis source target α₀ α'
              α'₀ α'' τ_b τ'_f τs' current
              hsource htarget houter hinner =>
              subst_vars
              obtain ⟨source, current, hrel, houterSource⟩ :=
                reloc_in_mutBorrow hlook hreadV
                  hwriteValue houter
              have hcombined :
                  EnvRead
                    (Env.consAnon v (Ω.update i out))
                    (π ++ (BC.PathElem.deref :: Q))
                    (.mutLoan vis target α'₀ α'' τ'_f τs') :=
                houter.append
                  (Read.derefMutBorrow rfl rfl hinner)
              obtain ⟨sourceCombined, hrelCombined,
                  hcombinedSource⟩ :=
                reloc_in_simple hlook hreadV hwriteValue
                  ⟨by simp, by simp, by simp, by simp⟩
                  hcombined
              have hsourcePath :=
                hrel.source_append hrelCombined
              subst sourceCombined
              obtain ⟨mid, hprefix, hrest⟩ :=
                hcombinedSource.split
              have heq := EnvRead.det hprefix houterSource
              subst mid
              cases hrest with
              | derefMutBorrow hv hP hinnerSource =>
                  injection hv
                  subst_vars
                  exact BorrowDep.mutLoan
                    houterSource hinnerSource
              | _ => simp_all
          | @mutBorrow π Q source target α₀ β₀
              α' β τ_b τ'_p current current'
              hsource htarget houter hinner =>
              subst_vars
              obtain ⟨source, current, hrel, houterSource⟩ :=
                reloc_in_mutBorrow hlook hreadV
                  hwriteValue houter
              have hcombined :
                  EnvRead
                    (Env.consAnon v (Ω.update i out))
                    (π ++ (BC.PathElem.deref :: Q))
                    (.mutBorrow target β₀ β τ'_p current') :=
                houter.append
                  (Read.derefMutBorrow rfl rfl hinner)
              obtain ⟨sourceCombined, currentCombined,
                  hrelCombined, hcombinedSource⟩ :=
                reloc_in_mutBorrow hlook hreadV
                  hwriteValue hcombined
              have hsourcePath :=
                hrel.source_append hrelCombined
              subst sourceCombined
              obtain ⟨mid, hprefix, hrest⟩ :=
                hcombinedSource.split
              have heq := EnvRead.det hprefix houterSource
              subst mid
              cases hrest with
              | derefMutBorrow hv hP hinnerSource =>
                  injection hv
                  subst_vars
                  exact BorrowDep.mutBorrow
                    houterSource hinnerSource
              | _ => simp_all

theorem Env.consAnonList_inj {held : List Value}
    {Ω Ω' : Env}
    (h : Env.consAnonList held Ω =
      Env.consAnonList held Ω') :
    Ω = Ω' := by
  induction held with
  | nil =>
      simpa [Env.consAnonList] using h
  | cons head tail ih =>
      simp only [Env.consAnonList] at h
      injection h with hbindings
      apply ih
      exact congrArg Env.mk (List.cons.inj hbindings).2

theorem opMove_sim_held_acyclic {Δ : TyVarCtx}
    {Γ : LftCtx} {held : List Value}
    {Ω : Env} {p : BC.Place} {τ : BC.Value}
    {π : BC.Path} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ held Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .mut τ π)
    (hmv : τ.isMoveable D Δ.toBC)
    (hwrite : BC.EnvWrite Ω.toBC π (.bot τ) Ω_r') :
    OpSimHeld D Δ Γ held Ω (.move p) τ Ω_r' := by
  obtain ⟨Ω', v, heval, hcore, htoEnv, hto⟩ :=
    opMove_sim_held hinv.1 hacc hmv hwrite
  have hacyc :
      Env.BorrowAcyclic
        (Env.consAnonList (v :: held) Ω') := by
    change Env.BorrowAcyclic
      (Env.consAnon v (Env.consAnonList held Ω'))
    have hsourceAcyclic :
        Env.BorrowAcyclic
          (Env.consAnonList held Ω) := hinv.2
    cases heval with
    | move hrv hpl hmove hto' hsub hwrite' =>
        exact hsourceAcyclic.move_relocate hpl hwrite'
    | copy hop hpl hcopy hsub hΩ =>
        simp at hop
    | lit hop hvalue hΩ =>
        simp at hop
    | tuple hop hτ henvs hfirst hlast htypes hcomponents =>
        simp at hop
    | cons =>
        simp_all
  exact ⟨Ω', v, heval, ⟨hcore, hacyc⟩, htoEnv, hto⟩

theorem opCopy_sim_held_acyclic {Δ : TyVarCtx}
    {Γ : LftCtx} {held : List Value}
    {Ω : Env} {p : BC.Place} {τ τ' : BC.Value}
    {π : BC.Path}
    (hinv : Env.SimInvariant D Δ Γ held Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut τ π)
    (hcopy : BC.Copy Δ.toBC τ τ') :
    OpSimHeld D Δ Γ held Ω (.copy p) τ' Ω.toBC := by
  obtain ⟨Ω', out, heval, hcore, htoEnv, hto⟩ :=
    opCopy_sim_held hinv.1 hacc hcopy
  have hacyc :
      Env.BorrowAcyclic
        (Env.consAnonList (out :: held) Ω') := by
    change Env.BorrowAcyclic
      (Env.consAnon out (Env.consAnonList held Ω'))
    cases heval with
    | move hop hpl hmove hto' hsub hwrite' =>
        simp at hop
    | copy hop hpl hcopyValue hsub hΩ =>
        have henv : Ω' = Ω :=
          Env.consAnonList_inj hΩ
        subst Ω'
        exact hinv.2.consAnon_noMutBorrow
          (hsub.noMutBorrow hcopyValue.noMutBorrow)
    | lit hop hvalue hΩ =>
        simp at hop
    | tuple hop hτ henvs hfirst hlast htypes hcomponents =>
        simp at hop
    | cons =>
        simp_all
  exact ⟨Ω', out, heval, ⟨hcore, hacyc⟩,
    htoEnv, hto⟩

theorem opLit_sim_held_acyclic {Δ : TyVarCtx}
    {Γ : LftCtx} {held : List Value}
    {Ω : Env} {lv : Literal}
    (hinv : Env.SimInvariant D Δ Γ held Ω) :
    OpSimHeld D Δ Γ held Ω (.lit lv) lv.toType Ω.toBC := by
  obtain ⟨Ω', out, heval, hcore, htoEnv, hto⟩ :=
    opLit_sim_held hinv.1
  have hacyc :
      Env.BorrowAcyclic
        (Env.consAnonList (out :: held) Ω') := by
    change Env.BorrowAcyclic
      (Env.consAnon out (Env.consAnonList held Ω'))
    cases heval with
    | move hop hpl hmove hto' hsub hwrite' =>
        simp at hop
    | copy hop hpl hcopyValue hsub hΩ =>
        simp at hop
    | lit hop hvalue hΩ =>
        have henv : Ω' = Ω :=
          Env.consAnonList_inj hΩ
        subst Ω'
        exact hinv.2.consAnon_noMutBorrow
          (by
            intro Q ℓ α₀ α τ_p current hread
            cases hread with
            | _ => simp_all)
    | tuple hop hτ henvs hfirst hlast htypes hcomponents =>
        simp at hop
    | cons =>
        simp_all
  exact ⟨Ω', out, heval, ⟨hcore, hacyc⟩,
    htoEnv, hto⟩

theorem operand_sim_held {Δ : TyVarCtx} {Γ : LftCtx} {Ω_r : BC.Env}
    {op : BC.Operand} {τ : BC.Value} {Ω_r' : BC.Env}
    (hbc : BC.EvalOp D Δ.toBC Γ Ω_r op τ Ω_r') :
    ∀ {held : List Value} {Ω : Env},
      Env.SimInvariant D Δ Γ held Ω →
      Ω.toBC = Ω_r →
      OpSimHeld D Δ Γ held Ω op τ Ω_r' := by
  induction hbc with
  | move hop hacc hmove hwrite =>
      intro held Ω hinv hΩ
      subst hop
      rw [← hΩ] at hacc hwrite
      exact opMove_sim_held_acyclic hinv hacc hmove hwrite
  | copy hop hacc hcopy hΩ' =>
      intro held Ω hinv hΩ
      subst hop
      subst hΩ'
      rw [← hΩ] at hacc
      simpa [hΩ] using
        opCopy_sim_held_acyclic hinv hacc hcopy
  | lit hop hτ hΩ' =>
      intro held Ω hinv hΩ
      subst hop
      subst hτ
      subst hΩ'
      simpa [hΩ] using opLit_sim_held_acyclic hinv
  | tuple hop hτ henvs hfirst hlast htypes hsteps ih =>
      intro held Ω hinv hΩ
      subst hop
      rename_i ops τs Ωs
      classical
      have build : ∀ i, (hi : i ≤ ops.length) →
          ∃ (vals : List Value) (envs : List Env) (cur : Env),
            ∃ hlenVals : vals.length = i,
            ∃ hlenEnvs : envs.length = i + 1,
            envs[0] = Env.consAnonList held Ω ∧
            envs[i] = Env.consAnonList held cur ∧
            (∀ j (hj : j < i),
              EvalOp D Δ Γ
                (Env.consAnonList (vals.take j).reverse envs[j])
                ops[j] vals[j]
                (Env.consAnonList (vals.take j).reverse envs[j + 1])) ∧
            Env.SimInvariant D Δ Γ (vals.reverse ++ held) cur ∧
            cur.toBC = Ωs[i] ∧
            (∀ j (hj : j < i), ToBC vals[j] τs[j]) := by
        intro i hi
        induction i with
        | zero =>
            refine ⟨[], [Env.consAnonList held Ω], Ω,
              rfl, rfl, rfl, ?_, ?_, hinv, ?_,
              (fun _ hj => by omega)⟩
            · simp
            · intro j hj
              omega
            · simpa [hfirst] using hΩ
        | succ i ihi =>
            have hiOps : i < ops.length := by omega
            obtain ⟨vals, envs, cur, hlenVals, hlenEnvs,
                henvFirst, henvLast, hevals, hinvCur,
                hcurBC, htos⟩ := ihi (by omega)
            obtain ⟨next, value, heval, hinvNext,
                hnextBC, htoValue⟩ :=
              ih i hiOps hinvCur hcurBC
            refine ⟨vals ++ [value],
              envs ++ [Env.consAnonList held next], next,
              by simp [hlenVals], by simp [hlenEnvs],
              ?_, ?_, ?_, ?_, hnextBC, ?_⟩
            · convert henvFirst using 1
              exact List.getElem_append_left (by omega)
            · simp [hlenEnvs]
            · intro j hj
              by_cases hji : j < i
              · have htake :
                    (vals ++ [value]).take j = vals.take j :=
                  List.take_append_of_le_length (by omega)
                have hjEnv : j < envs.length := by omega
                have hjEnvNew :
                    j < (envs ++ [Env.consAnonList held next]).length := by
                  simp [hlenEnvs]
                  omega
                have hjVal : j < vals.length := by omega
                have hjValNew : j < (vals ++ [value]).length := by
                  simp [hlenVals]
                  omega
                have hjSuccEnv : j + 1 < envs.length := by omega
                have hjSuccEnvNew :
                    j + 1 <
                      (envs ++ [Env.consAnonList held next]).length := by
                  simp [hlenEnvs]
                  omega
                have henvJ :
                    (envs ++ [Env.consAnonList held next]).get
                        ⟨j, hjEnvNew⟩ =
                      envs.get ⟨j, hjEnv⟩ := by
                  simp only [List.get_eq_getElem]
                  exact List.getElem_append_left hjEnv
                have hvalJ :
                    (vals ++ [value]).get ⟨j, hjValNew⟩ =
                      vals.get ⟨j, hjVal⟩ := by
                  simp only [List.get_eq_getElem]
                  exact List.getElem_append_left hjVal
                have henvSucc :
                    (envs ++ [Env.consAnonList held next]).get
                        ⟨j + 1, hjSuccEnvNew⟩ =
                      envs.get ⟨j + 1, hjSuccEnv⟩ := by
                  simp only [List.get_eq_getElem]
                  exact List.getElem_append_left hjSuccEnv
                convert hevals j hji using 1
                · rw [htake]
                  exact congrArg
                    (fun env =>
                      Env.consAnonList (vals.take j).reverse env)
                    (by simpa only [List.get_eq_getElem] using henvJ)
                · simpa only [List.get_eq_getElem] using hvalJ
                · rw [htake]
                  exact congrArg
                    (fun env =>
                      Env.consAnonList (vals.take j).reverse env)
                    (by simpa only [List.get_eq_getElem] using henvSucc)
              · have hjiEq : j = i := by omega
                subst j
                have htakeVals : vals.take i = vals :=
                  (List.take_eq_self_iff vals).mpr (by omega)
                have hiEnvNew :
                    i < (envs ++ [Env.consAnonList held next]).length := by
                  simp [hlenEnvs]
                  omega
                have hiValNew : i < (vals ++ [value]).length := by
                  simp [hlenVals]
                have hiNextEnvNew :
                    i + 1 <
                      (envs ++ [Env.consAnonList held next]).length := by
                  simp [hlenEnvs]
                have henvCurrent :
                    (envs ++ [Env.consAnonList held next])[i] =
                      Env.consAnonList held cur := by
                  rw [List.getElem_append_left (by omega)]
                  exact henvLast
                have hvalueCurrent :
                    (vals ++ [value])[i] = value := by
                  simp [hlenVals]
                have henvNext :
                    (envs ++ [Env.consAnonList held next])[i + 1] =
                      Env.consAnonList held next := by
                  simp [hlenEnvs]
                have htakeAppend :
                    (vals ++ [value]).take i = vals := by
                  rw [List.take_append_of_le_length (by omega)]
                  exact htakeVals
                have hinput :
                    Env.consAnonList
                        ((vals ++ [value]).take i).reverse
                        (envs ++ [Env.consAnonList held next])[i] =
                      Env.consAnonList (vals.reverse ++ held) cur := by
                  rw [htakeAppend, henvCurrent, consAnonList_append]
                have houtput :
                    Env.consAnonList
                        ((vals ++ [value]).take i).reverse
                        (envs ++ [Env.consAnonList held next])[i + 1] =
                      Env.consAnonList (vals.reverse ++ held) next := by
                  rw [htakeAppend, henvNext, consAnonList_append]
                simpa only [hinput, hvalueCurrent, houtput] using heval
            · simpa [List.reverse_append, List.append_assoc] using
                hinvNext
            · intro j hj
              by_cases hji : j < i
              · convert htos j hji using 1
                exact List.getElem_append_left (by omega)
              · have hjiEq : j = i := by omega
                subst j
                simpa [hlenVals] using htoValue
      obtain ⟨vals, envs, cur, hlenVals, hlenEnvs,
          henvFirst, henvLast, hevals, hinvFinal,
          hcurBC, htos⟩ := build ops.length (by omega)
      obtain ⟨⟨hwfStack, hanon⟩, hacycStack⟩ := hinvFinal
      have hwfPrefix : Env.WellFormedAndLive D Δ Γ
          (Env.consAnonList vals.reverse
            (Env.consAnonList held cur)) := by
        simpa only [consAnonList_append] using hwfStack
      have hacycPrefix : Env.BorrowAcyclic
          (Env.consAnonList vals.reverse
            (Env.consAnonList held cur)) := by
        simpa only [consAnonList_append] using hacycStack
      have hwfTuple := wf_tuple_of_stack hwfPrefix
      have hacycTuple :=
        Env.BorrowAcyclic.tuple_of_stack hacycPrefix
      refine ⟨cur, .tuple vals, ?_, ?_, ?_, ?_⟩
      · exact EvalOp.tuple rfl rfl hlenEnvs henvFirst
          (by simp [henvLast]) hlenVals hevals
      · refine ⟨?_, ?_⟩
        · exact ⟨by
            simpa [Env.consAnonList] using hwfTuple,
            hanon⟩
        · simpa [Env.consAnonList] using hacycTuple
      · simp [hlast] at hcurBC
        exact hcurBC
      · subst hτ
        exact ToBC.tuple rfl rfl (by omega)
          (fun i hi => htos i (by omega))
  | cons hop hτ hmem hn hlenα hlenτ hαsLive hτargsLive hτargsWf henvs
      hfirst hlast
      htypes hsteps hfieldTypes hlenf hcompatBC ih =>
      intro held Ω hinv hΩ
      subst hop
      rename_i T n αs τargs ops υs τf Ωs
      classical
      have build : ∀ i, (hi : i ≤ ops.length) →
          ∃ (vals : List Value) (envs : List Env) (cur : Env),
            ∃ hlenVals : vals.length = i,
            ∃ hlenEnvs : envs.length = i + 1,
            envs[0] = Env.consAnonList held Ω ∧
            envs[i] = Env.consAnonList held cur ∧
            (∀ j (hj : j < i),
              EvalOp D Δ Γ
                (Env.consAnonList (vals.take j).reverse envs[j])
                ops[j] vals[j]
                (Env.consAnonList (vals.take j).reverse envs[j + 1])) ∧
            Env.SimInvariant D Δ Γ (vals.reverse ++ held) cur ∧
            cur.toBC = Ωs[i] ∧
            (∀ j (hj : j < i), ToBC vals[j] υs[j]) := by
        intro i hi
        induction i with
        | zero =>
            refine ⟨[], [Env.consAnonList held Ω], Ω,
              rfl, rfl, rfl, ?_, ?_, hinv, ?_, (fun _ hj => by omega)⟩
            · simp
            · intro j hj
              omega
            · simpa [hfirst] using hΩ
        | succ i ihi =>
            have hiOps : i < ops.length := by omega
            obtain ⟨vals, envs, cur, hlenVals, hlenEnvs,
                henvFirst, henvLast, hevals, hinvCur,
                hcurBC, htos⟩ := ihi (by omega)
            obtain ⟨next, value, heval, hinvNext,
                hnextBC, htoValue⟩ :=
              ih i hiOps hinvCur hcurBC
            refine ⟨vals ++ [value],
              envs ++ [Env.consAnonList held next], next,
              by simp [hlenVals], by simp [hlenEnvs],
              ?_, ?_, ?_, ?_, hnextBC, ?_⟩
            · convert henvFirst using 1
              exact List.getElem_append_left (by omega)
            · simp [hlenEnvs]
            · intro j hj
              by_cases hji : j < i
              · have htake :
                    (vals ++ [value]).take j = vals.take j :=
                  List.take_append_of_le_length (by omega)
                have hjEnv : j < envs.length := by omega
                have hjEnvNew :
                    j < (envs ++ [Env.consAnonList held next]).length := by
                  simp [hlenEnvs]
                  omega
                have hjVal : j < vals.length := by omega
                have hjValNew : j < (vals ++ [value]).length := by
                  simp [hlenVals]
                  omega
                have hjSuccEnv : j + 1 < envs.length := by omega
                have hjSuccEnvNew :
                    j + 1 <
                      (envs ++ [Env.consAnonList held next]).length := by
                  simp [hlenEnvs]
                  omega
                have henvJ :
                    (envs ++ [Env.consAnonList held next]).get
                        ⟨j, hjEnvNew⟩ =
                      envs.get ⟨j, hjEnv⟩ := by
                  simp only [List.get_eq_getElem]
                  exact List.getElem_append_left hjEnv
                have hvalJ :
                    (vals ++ [value]).get ⟨j, hjValNew⟩ =
                      vals.get ⟨j, hjVal⟩ := by
                  simp only [List.get_eq_getElem]
                  exact List.getElem_append_left hjVal
                have henvSucc :
                    (envs ++ [Env.consAnonList held next]).get
                        ⟨j + 1, hjSuccEnvNew⟩ =
                      envs.get ⟨j + 1, hjSuccEnv⟩ := by
                  simp only [List.get_eq_getElem]
                  exact List.getElem_append_left hjSuccEnv
                convert hevals j hji using 1
                · rw [htake]
                  exact congrArg
                    (fun env =>
                      Env.consAnonList (vals.take j).reverse env)
                    (by simpa only [List.get_eq_getElem] using henvJ)
                · simpa only [List.get_eq_getElem] using hvalJ
                · rw [htake]
                  exact congrArg
                    (fun env =>
                      Env.consAnonList (vals.take j).reverse env)
                    (by simpa only [List.get_eq_getElem] using henvSucc)
              · have hjiEq : j = i := by omega
                subst j
                have htakeVals : vals.take i = vals :=
                  (List.take_eq_self_iff vals).mpr (by omega)
                have hiEnvNew :
                    i < (envs ++ [Env.consAnonList held next]).length := by
                  simp [hlenEnvs]
                  omega
                have hiValNew : i < (vals ++ [value]).length := by
                  simp [hlenVals]
                have hiNextEnvNew :
                    i + 1 <
                      (envs ++ [Env.consAnonList held next]).length := by
                  simp [hlenEnvs]
                have henvCurrent :
                    (envs ++ [Env.consAnonList held next])[i] =
                      Env.consAnonList held cur := by
                  rw [List.getElem_append_left (by omega)]
                  exact henvLast
                have hvalueCurrent :
                    (vals ++ [value])[i] = value := by
                  simp [hlenVals]
                have henvNext :
                    (envs ++ [Env.consAnonList held next])[i + 1] =
                      Env.consAnonList held next := by
                  simp [hlenEnvs]
                have htakeAppend :
                    (vals ++ [value]).take i = vals := by
                  rw [List.take_append_of_le_length (by omega)]
                  exact htakeVals
                have hinput :
                    Env.consAnonList
                        ((vals ++ [value]).take i).reverse
                        (envs ++ [Env.consAnonList held next])[i] =
                      Env.consAnonList (vals.reverse ++ held) cur := by
                  rw [htakeAppend, henvCurrent, consAnonList_append]
                have houtput :
                    Env.consAnonList
                        ((vals ++ [value]).take i).reverse
                        (envs ++ [Env.consAnonList held next])[i + 1] =
                      Env.consAnonList (vals.reverse ++ held) next := by
                  rw [htakeAppend, henvNext, consAnonList_append]
                simpa only [hinput, hvalueCurrent, houtput] using heval
            · simpa [List.reverse_append, List.append_assoc] using
                hinvNext
            · intro j hj
              by_cases hji : j < i
              · convert htos j hji using 1
                exact List.getElem_append_left (by omega)
              · have hjiEq : j = i := by omega
                subst j
                simpa [hlenVals] using htoValue
      obtain ⟨vals, envs, cur, hlenVals, hlenEnvs,
          henvFirst, henvLast, hevals, hinvFinal,
          hcurBC, htos⟩ := build ops.length (by omega)
      obtain ⟨⟨hwfStack, hanon⟩, hacycStack⟩ := hinvFinal
      have hwfPrefix : Env.WellFormedAndLive D Δ Γ
          (Env.consAnonList vals.reverse
            (Env.consAnonList held cur)) := by
        simpa only [consAnonList_append] using hwfStack
      have hacycPrefix : Env.BorrowAcyclic
          (Env.consAnonList vals.reverse
            (Env.consAnonList held cur)) := by
        simpa only [consAnonList_append] using hacycStack
      have hacycCons :=
        Env.BorrowAcyclic.cons_of_stack
          (T := T) (n := n) (αs := αs.map Option.some)
          (τargs := τargs) hacycPrefix
      -- the field values are compatible with the declared field types: the BC
      -- premise gives `Compat τf[k] τs[k]` and `htos` converts `vals[k]` to
      -- `τs[k]`
      have hcompat : ∀ k (hk : k < vals.length) (hk' : k < τf.length),
          CompatType D vals[k] τf[k] := by
        intro k hk hk'
        have hto := htos k (by omega)
        exact ⟨_, hto, BC.Compat.symm (hcompatBC k (by omega))⟩
      have hwfCons :=
        wf_cons_of_stack (T := T) (n := n) (αs := αs.map Option.some)
          (τargs := τargs)
          hwfPrefix hmem hn (by simpa using hlenα) hlenτ hfieldTypes
          (by omega) hcompat
          (by
            intro α hα
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hα
            exact hαsLive a ha)
          hτargsLive
      refine ⟨cur,
        .adt T (some n) true (αs.map Option.some) τargs vals,
        ?_, ?_, ?_, ?_⟩
      · exact EvalOp.cons rfl rfl hmem hn hlenα hlenτ hαsLive hτargsLive
          hτargsWf hlenEnvs henvFirst (by simp [henvLast]) hlenVals hevals
          hfieldTypes (by omega)
          (fun k hk => hcompat k hk (by omega))
      · refine ⟨?_, ?_⟩
        · exact ⟨by
            simpa [Env.consAnonList] using hwfCons hτargsWf,
            hanon⟩
        · simpa [Env.consAnonList] using hacycCons
      · simp [hlast] at hcurBC
        exact hcurBC
      · subst hτ
        exact ToBC.cons rfl (by omega)
          (fun k hk => htos k (by omega)) rfl
theorem Env.BorrowAcyclic.of_inserted_node_acyclic
    {Ω Ω' : Env} {fresh : LoanId}
    (hacyc : Ω.BorrowAcyclic)
    (hmap : ∀ {ℓ ℓ' : LoanId},
        ℓ ≠ fresh → ℓ' ≠ fresh →
        DirectBorrowDep Ω' ℓ ℓ' → BorrowDep Ω ℓ ℓ')
    (hself : ¬ DirectBorrowDep Ω' fresh fresh)
    (hcontract : ∀ {ℓ ℓ' : LoanId},
        ℓ ≠ fresh → ℓ' ≠ fresh →
        DirectBorrowDep Ω' ℓ fresh →
        DirectBorrowDep Ω' fresh ℓ' →
        BorrowDep Ω ℓ ℓ') :
    Ω'.BorrowAcyclic := by
  have htransport : ∀ {a b : LoanId}
        (h : BorrowDep Ω' a b),
        (a ≠ fresh → b ≠ fresh → BorrowDep Ω a b) ∧
        (a = fresh → b ≠ fresh →
          ∀ {z : LoanId}, z ≠ fresh →
          DirectBorrowDep Ω' z fresh →
          BorrowDep Ω z b) := by
    intro a b h
    induction h using Relation.TransGen.head_induction_on with
    | single hedge =>
          constructor
          · intro ha hb
            exact hmap ha hb hedge
          · intro ha hb z hz hzin
            rw [ha] at hedge
            exact hcontract hz hb hzin hedge
    | @head a c hedge htail ih =>
          constructor
          · intro ha hb
            by_cases hc : c = fresh
            · subst c
              exact ih.2 rfl hb ha hedge
            · exact (hmap ha hc hedge).trans
                (ih.1 hc hb)
          · intro ha hb z hz hzin
            subst a
            by_cases hc : c = fresh
            · subst c
              exact absurd hedge hself
            · exact (hcontract hz hc hzin hedge).trans
                (ih.1 hc hb)
  intro ℓ hmem hcycle
  by_cases hℓ : ℓ = fresh
  · subst ℓ
    cases hcycle with
    | single hedge =>
          exact hself hedge
    | tail hprefix hlast =>
          rename_i c
          by_cases hc : c = fresh
          · subst c
            exact hself hlast
          · have hrot : BorrowDep Ω' c c :=
              Relation.TransGen.head hlast hprefix
            have hrot' : BorrowDep Ω c c :=
              (htransport hrot).1 hc hc
            exact hacyc c hrot'.source_mem_acyclic hrot'
  · have hcycle' : BorrowDep Ω ℓ ℓ :=
        (htransport hcycle).1 hℓ hℓ
    exact hacyc ℓ hcycle'.source_mem_acyclic hcycle'

theorem MutBorrowRelocated.source_append
    {i : Nat} {Pi suffix : BC.PathElems}
    {source target source' : BC.Path}
    (h₀ : MutBorrowRelocated i Pi source target)
    (h₁ : MutBorrowRelocated i Pi source'
        (target ++ suffix)) :
    source' = source ++ suffix := by
  obtain ⟨p, P⟩ := source
  obtain ⟨p', P'⟩ := source'
  rcases h₀ with rfl | ⟨rfl, Q, rfl, rfl⟩
  case inl =>
    rcases h₁ with hshift |
        ⟨hpos, Q', hprojs, hzero⟩
    · injection hshift with hpos hprojs
      change p + 1 = p' + 1 at hpos
      have hp : p = p' := by omega
      subst p'
      change P ++ suffix = P' at hprojs
      cases hprojs
      rfl
    · have hposZero := congrArg BC.Path.pos hzero
      simp at hposZero
  case inr =>
    rcases h₁ with hshift |
        ⟨hpos, Q', hprojs, hzero⟩
    · have hposShift := congrArg BC.Path.pos hshift
      simp at hposShift
    · injection hzero with hpos' hprojs'
      simp at hprojs'
      subst Q'
      apply congrArg₂ BC.Path.mk
      · exact hpos
      · simpa [List.append_assoc] using hprojs

theorem Env.BorrowAcyclic.mutBorrow_relocate
    {Ω Ω' : Env} {v_c w : Value}
    {i : Nat} {Pi : BC.PathElems}
    {ℓ : LoanId} {α β : Lifetime} {τ_p : BC.Value}
    (hacyc : Ω.BorrowAcyclic)
    (hfresh : ℓ ∉ Ω.loanSet)
    (hlook : Ω.lookup i = some w)
    (hread_v : MutRead w Pi v_c)
    (hwr : EnvWrite Ω ⟨i, Pi⟩
        (.mutLoan true ℓ α α τ_p []) Ω') :
    (Env.consAnon
        (.mutBorrow ℓ α (some β) τ_p v_c) Ω').BorrowAcyclic := by
  apply hacyc.of_inserted_node_acyclic (fresh := ℓ)
  · intro k k' hk hk' hdep
    cases hdep with
    | @mutLoan π Q vis k₀ k₁ α₀ α' α'₀ α''
          τ_b τ'_f τs' current
          hsource htarget houter hinner =>
          subst_vars
          rcases mutBorrowReloc_in_mutBorrow
              hlook hread_v hwr houter with
            ⟨_, hk₀, _, _, _, _⟩ |
            ⟨σ, current₀, hrel, houter₀⟩
          · exact absurd hk₀ hk
          · have hcombined :=
              houter.append
                (Read.derefMutBorrow rfl rfl hinner)
            rcases mutBorrowReloc_in_mutLoan
                hlook hread_v hwr hcombined with
              ⟨_, hk₁, _, _, _, _⟩ |
              ⟨σc, hrelc, hcombined₀⟩
            · exact absurd hk₁ hk'
            · have hσc := hrel.source_append hrelc
              subst σc
              obtain ⟨mid, hprefix, hrest⟩ :=
                hcombined₀.split
              have hmid := EnvRead.det hprefix houter₀
              subst mid
              cases hrest with
              | derefMutBorrow hv _ hinside =>
                  cases hv
                  exact BorrowDep.mutLoan
                    houter₀ hinside
              | _ => simp_all
    | @mutBorrow π Q k₀ k₁ α₀ β₀ α' β'
          τ_b τ'_p current current'
          hsource htarget houter hinner =>
          subst_vars
          rcases mutBorrowReloc_in_mutBorrow
              hlook hread_v hwr houter with
            ⟨_, hk₀, _, _, _, _⟩ |
            ⟨σ, current₀, hrel, houter₀⟩
          · exact absurd hk₀ hk
          · have hcombined :=
              houter.append
                (Read.derefMutBorrow rfl rfl hinner)
            rcases mutBorrowReloc_in_mutBorrow
                hlook hread_v hwr hcombined with
              ⟨_, hk₁, _, _, _, _⟩ |
              ⟨σc, current₁, hrelc, hcombined₀⟩
            · exact absurd hk₁ hk'
            · have hσc := hrel.source_append hrelc
              subst σc
              obtain ⟨mid, hprefix, hrest⟩ :=
                hcombined₀.split
              have hmid := EnvRead.det hprefix houter₀
              subst mid
              cases hrest with
              | derefMutBorrow hv _ hinside =>
                  cases hv
                  exact BorrowDep.mutBorrow
                    houter₀ hinside
              | _ => simp_all
  · intro hself
    cases hself with
    | @mutLoan π Q vis k₀ k₁ α₀ α' α'₀ α''
          τ_b τ'_f τs' current
          hsource htarget houter hinner =>
          subst_vars
          rcases mutBorrowReloc_in_mutBorrow
              hlook hread_v hwr houter with
            ⟨_, _, _, _, _, hcurrent⟩ |
            ⟨σ, current₀, hrel, houter₀⟩
          · subst current
            have hmem : k₁ ∈ v_c.loanSet :=
              by
                simpa [Value.loanSet] using
                  hinner.loans_subset k₁
                    (by simp [Value.loans])
            exact hfresh
              ((EnvRead.base (π := ⟨i, Pi⟩)
                hlook hread_v.toRead).loanSet_subset hmem)
          · exact hfresh
              (houter₀.loanSet_subset
                (by simp [Value.loanSet, Value.loans]))
    | @mutBorrow π Q k₀ k₁ α₀ β₀ α' β'
          τ_b τ'_p current current'
          hsource htarget houter hinner =>
          subst_vars
          rcases mutBorrowReloc_in_mutBorrow
              hlook hread_v hwr houter with
            ⟨_, _, _, _, _, hcurrent⟩ |
            ⟨σ, current₀, hrel, houter₀⟩
          · subst current
            have hmem : k₁ ∈ v_c.loanSet :=
              by
                simpa [Value.loanSet] using
                  hinner.loans_subset k₁
                    (by simp [Value.loans])
            exact hfresh
              ((EnvRead.base (π := ⟨i, Pi⟩)
                hlook hread_v.toRead).loanSet_subset hmem)
          · exact hfresh
              (houter₀.loanSet_subset
                (by simp [Value.loanSet, Value.loans]))
  · intro k k' hk hk' hin hout
    have houtInner :
          (∃ Q vis α₀ α' τ_f τs,
            Read v_c Q
              (.mutLoan vis k' α₀ α' τ_f τs)) ∨
          (∃ Q β₀ β' τ'_p current',
            Read v_c Q
              (.mutBorrow k' β₀ β' τ'_p current')) := by
        cases hout with
        | @mutLoan π Q vis k₀ k₁ α₀ α' α'₀ α''
            τ_b τ'_f τs' current
            hsource htarget houter hinner =>
            subst_vars
            rcases mutBorrowReloc_in_mutBorrow
                hlook hread_v hwr houter with
              ⟨_, _, _, _, _, hcurrent⟩ |
              ⟨σ, current₀, hrel, houter₀⟩
            · subst current
              exact Or.inl
                ⟨Q, vis, α'₀, α'', τ'_f, τs', hinner⟩
            · exact absurd
                (houter₀.loanSet_subset
                  (by simp [Value.loanSet, Value.loans]))
                hfresh
        | @mutBorrow π Q k₀ k₁ α₀ β₀ α' β'
            τ_b τ'_p current current'
            hsource htarget houter hinner =>
            subst_vars
            rcases mutBorrowReloc_in_mutBorrow
                hlook hread_v hwr houter with
              ⟨_, _, _, _, _, hcurrent⟩ |
              ⟨σ, current₀, hrel, houter₀⟩
            · subst current
              exact Or.inr
                ⟨Q, β₀, β', τ'_p, current', hinner⟩
            · exact absurd
                (houter₀.loanSet_subset
                  (by simp [Value.loanSet, Value.loans]))
                hfresh
    cases hin with
    | @mutLoan π Q vis k₀ k₁ α₀ α' α'₀ α''
          τ_b τ'_f τs' current
          hsource htarget houter hinner =>
          subst_vars
          rcases mutBorrowReloc_in_mutBorrow
              hlook hread_v hwr houter with
            ⟨_, hk₀, _, _, _, _⟩ |
            ⟨σ, current₀, hrel, houter₀⟩
          · exact absurd hk₀ hk
          · have hcombined :=
              houter.append
                (Read.derefMutBorrow rfl rfl hinner)
            rcases mutBorrowReloc_in_mutLoan
                hlook hread_v hwr hcombined with
              ⟨hnewPath, _, _, _, _, _⟩ |
              ⟨σc, hrelc, hcombined₀⟩
            · have hdestRel :
                  MutBorrowRelocated i Pi ⟨i, Pi⟩
                    (π ++ (.deref :: Q)) := by
                  exact Or.inl hnewPath
              have hdestEq :=
                hrel.source_append hdestRel
              have hdest : EnvRead Ω ⟨i, Pi⟩ v_c :=
                EnvRead.base hlook hread_v.toRead
              rw [hdestEq] at hdest
              obtain ⟨mid, hprefix, hrest⟩ :=
                hdest.split
              have hmid := EnvRead.det hprefix houter₀
              subst mid
              cases hrest with
              | derefMutBorrow hv _ hinside =>
                  cases hv
                  rcases houtInner with
                    ⟨R, vis_o, γ₀, γ, ρ_f, ρs, houtRead⟩ |
                    ⟨R, γ₀, γ, ρ_p, current',
                      houtRead⟩
                  · exact BorrowDep.mutLoan houter₀
                      (hinside.append houtRead)
                  · exact BorrowDep.mutBorrow houter₀
                      (hinside.append houtRead)
              | _ => simp_all
            · exact absurd
                (hcombined₀.loanSet_subset
                  (by simp [Value.loanSet, Value.loans]))
                hfresh
    | @mutBorrow π Q k₀ k₁ α₀ β₀ α' β'
          τ_b τ'_p current current'
          hsource htarget houter hinner =>
          subst_vars
          rcases mutBorrowReloc_in_mutBorrow
              hlook hread_v hwr houter with
            ⟨_, hk₀, _, _, _, _⟩ |
            ⟨σ, current₀, hrel, houter₀⟩
          · exact absurd hk₀ hk
          · have hcombined :=
              houter.append
                (Read.derefMutBorrow rfl rfl hinner)
            rcases mutBorrowReloc_in_mutBorrow
                hlook hread_v hwr hcombined with
              ⟨hnewPath, _, _, _, _, _⟩ |
              ⟨σc, current₁, hrelc, hcombined₀⟩
            · have hprojs :=
                congrArg BC.Path.projs hnewPath
              simp at hprojs
            · exact absurd
                (hcombined₀.loanSet_subset
                  (by simp [Value.loanSet, Value.loans]))
                hfresh

theorem Env.BorrowAcyclic.of_mutBorrow_read_origin
    {Ω Ω' : Env}
    (hacyc : Ω.BorrowAcyclic)
    (horigin : ∀ {π : BC.Path} {ℓ : LoanId}
      {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p : BC.Value} {v : Value},
      EnvRead Ω' π (.mutBorrow ℓ α₀ α τ_p v) →
      ∃ π₀, EnvRead Ω π₀
        (.mutBorrow ℓ α₀ α τ_p v)) :
    Ω'.BorrowAcyclic := by
  apply hacyc.of_direct_origin
  intro ℓ ℓ' hdep
  cases hdep with
  | mutLoan hsource htarget hread hinner =>
      subst_vars
      obtain ⟨π₀, hread₀⟩ := horigin hread
      exact BorrowDep.mutLoan hread₀ hinner
  | mutBorrow hsource htarget hread hinner =>
      subst_vars
      obtain ⟨π₀, hread₀⟩ := horigin hread
      exact BorrowDep.mutBorrow hread₀ hinner

theorem Env.BorrowAcyclic.tail_consAnon
    {Ω : Env} {v : Value}
    (hacyc : (Env.consAnon v Ω).BorrowAcyclic) :
    Ω.BorrowAcyclic := by
  apply hacyc.of_mutBorrow_read_origin
  intro π ℓ α₀ α τ_p current hread
  exact ⟨⟨π.pos + 1, π.projs⟩,
    (consAnon_envRead_succ (v := v)).mpr hread⟩

theorem Env.BorrowAcyclic.box_of_held
    {Ω : Env} {v : Value}
    (hacyc : (Env.consAnon v Ω).BorrowAcyclic) :
    (Env.consAnon (.box v) Ω).BorrowAcyclic := by
  apply hacyc.of_mutBorrow_read_origin
  intro π ℓ α₀ α τ_p current hread
  obtain ⟨π₀, hπ, hread₀⟩ :=
    boxShift_read_input hread
      (by intro w h; simp at h)
  exact ⟨π₀, hread₀⟩

theorem Value.NoMutBorrow.lit {lv : Literal} :
    (Value.lit lv).NoMutBorrow := by
  intro Q ℓ α₀ α τ_p current hread
  cases hread with
  | _ => simp_all

theorem Value.NoMutBorrow.shrBorrow
    {ℓ : LoanId} {P : Projs} {α₀ : Lifetime}
    {τ₀ : BC.Value} {α : Option Lifetime}
    {τ : BC.Value} :
    (Value.shrBorrow ℓ P α₀ τ₀ α τ).NoMutBorrow := by
  intro Q k β₀ β σ_p current hread
  cases hread with
  | _ => simp_all

theorem simInvariant_tail_lit_acyclic {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {lv : Literal}
    (hinv : Env.SimInvariant D Δ Γ [.lit lv] Ω) :
    Env.SimInvariant D Δ Γ [] Ω := by
  obtain ⟨hcore, hacyc⟩ := hinv
  exact ⟨simInvariant_tail_lit hcore,
    hacyc.tail_consAnon⟩

theorem rvMutBorrow_sim_acyclic {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ_p τ_c : BC.Value} {π : BC.Path}
    {α β : Lifetime} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .mut τ_c π)
    (hcompat : BC.Compat D τ_p τ_c)
    (hwfτ : BC.Value.AllLive Γ τ_p)
    (hβ : BC.LftLive Γ β)
    (hαβ : BC.LftGe Γ (some α) (some β))
    (hwr : BC.EnvWrite Ω.toBC π
      (.mutLoan (some α) τ_p) Ω_r') :
    RvSim D Δ Γ Ω (.mutBorrow p)
      (.mutBorrow (some β) τ_p τ_c) Ω_r' := by
  obtain ⟨hcore, hacyc⟩ := hinv
  have hacycΩ : Ω.BorrowAcyclic := by
    simpa [Env.consAnonList] using hacyc
  obtain ⟨hwfHeld, hanon⟩ := hcore
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hwfHeld
  obtain ⟨i, Pi⟩ := π
  obtain ⟨v_c, i_l, hpl, hto, hal, hup⟩ :=
    access_toBC_mut hwf hacc
  have hα : BC.LftLive Γ α :=
    hwf.lftWf.live_of_ge hβ hαβ
  obtain ⟨ℓ, hfreshSet⟩ :=
    exists_freshLoanSet Ω.loanSet
  have hfresh : Ω.FreshLoan ℓ := by
    unfold Env.FreshLoan
    simpa [Env.loanSet] using hfreshSet
  obtain ⟨Ω', hwrite⟩ :=
    writeExists_of_place hpl
      (.mutLoan true ℓ α α τ_p [])
  let target :=
    Value.mutBorrow ℓ α (some β) τ_p v_c
  have hwfTarget :
      Env.WellFormedAndLive D Δ Γ
        (Env.consAnon target Ω') := by
    simpa [target, WellFormedVal] using
      BorrowCheck.LLBCA.wf_mutBorrow_relocate
        hwf hpl hto hwfτ hcompat hα hβ hαβ
        hfresh hwrite hup hacc.bot_not_mem
  obtain ⟨w, hlook_l, hread_l⟩ :
      ∃ w, Ω.lookup i_l = some w ∧
        MutRead w Pi v_c := by
    cases hpl with
    | base _ hlook hpe =>
        obtain ⟨Pi₀, hpath, hread⟩ :=
          place_mut_read hpe rfl
        simp only [BC.Path.mk.injEq, List.nil_append] at hpath
        obtain ⟨rfl, rfl⟩ := hpath
        exact ⟨_, hlook, hread⟩
  have hacycTarget :
      (Env.consAnon target Ω').BorrowAcyclic := by
    apply hacycΩ.mutBorrow_relocate
      (i := i_l) (Pi := Pi)
      (ℓ := ℓ) (α := α) (β := β) (τ_p := τ_p)
    · simpa [Env.loanSet] using hfreshSet
    · exact hlook_l
    · exact hread_l
    · exact hwrite
  refine ⟨Ω', target,
    EvalRv.mutBorrow rfl hpl hto hcompat hwfτ
      hβ hαβ hfresh hwrite rfl,
    ⟨⟨by
      simpa [Env.consAnonList] using hwfTarget,
      hanon.write_place hpl hwrite⟩,
      by simpa [Env.consAnonList] using hacycTarget⟩,
    envWrite_toBC hpl hacc hwrite hwr
      (ToBC.mutLoanVisible rfl rfl)
      (fun q hq => Value.WellFormed.consIndexed _ (hwf.bindingsWf q hq)),
    ToBC.mutBorrow rfl hto rfl⟩

theorem rvShrBorrowFresh_sim_acyclic {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ_a τ_l τ_c : BC.Value} {π : BC.Path}
    {α β : Lifetime} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .noShrDeref τ_a π)
    (hβ : BC.LftLive Γ β)
    (hαβ : BC.LftGe Γ (some α) (some β))
    (hsub : BC.Subtype D Δ.toBC Γ τ_a τ_l)
    (hss : BC.SharedSubtype D Δ.toBC Γ τ_l τ_c)
    (hal_l : BC.Value.AllLive Γ τ_l)
    (hal_c : BC.Value.AllLive Γ τ_c)
    (hwr : BC.EnvWrite Ω.toBC π
      (.shrLoan (some α) τ_l) Ω_r')
    (hD : D.WellFormed) :
    RvSim D Δ Γ Ω (.shrBorrow p)
      (.shrBorrow (some β) τ_c) Ω_r' := by
  obtain ⟨hcore, hacyc⟩ := hinv
  obtain ⟨hwfHeld, hanon⟩ := hcore
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hwfHeld
  obtain ⟨i, Pi⟩ := π
  obtain ⟨v_a, i_l, hpl, hto_a, hal_a, hup⟩ :=
    access_toBC_noShrDeref hwf hacc
  obtain ⟨ρ, hread_a⟩ := hpl.envRead
  have hwf_a : v_a.WellFormed D Δ Γ :=
    hwf.wellTyped_of_envRead hread_a
  have hmut_a : v_a.MutBorrowLinked D Δ Γ Ω :=
    hwf.mutBorrowLinked_of_envRead hread_a
  have hshared_a : v_a.SharedBorrowLinked D Δ Γ Ω :=
    hwf.sharedBorrowLinked_of_envRead hread_a
  obtain ⟨v_l, hsub_l, hto_l, hal_v_l, hwf_l,
      hmutLoan_l, hmut_l, hshared_l⟩ :=
    BC.Subtype.retargetValue hwf.lftWf hsub
      hwf hto_a hal_a hwf_a hmut_a hshared_a
      hread_a.loanSet_subset hal_l hD
  have hrel_l : SharedSubtypeVT D Δ Γ v_l τ_c := by
    have hrefl : SharedSubtypeVT D Δ Γ v_l τ_l := by
      rw [← hto_l.toBC_eq]
      exact hwf_l.shared_toBC hD
    exact SharedSubtypeVT.trans hD hwf_l hrefl hss
  have hwfτc : BC.Value.WellFormed D Δ.toBC τ_c :=
    (BC.SharedSubtype.wellFormed_compat hD hss).1.mp
      (hto_l.toBC_eq ▸ hwf_l.toBC)
  obtain ⟨ℓ, hfresh⟩ :=
    exists_freshLoanSet (Ω.loanSet ∪ v_l.loanSet)
  have hfreshΩ : Ω.FreshLoan ℓ := by
    intro hmem
    exact hfresh (Finset.mem_union.mpr
      (Or.inl (by simpa [Env.loanSet] using hmem)))
  have hfreshValue : ℓ ∉ v_l.loanSet := by
    intro hmem
    exact hfresh (Finset.mem_union.mpr (Or.inr hmem))
  obtain ⟨Ω', hwrite⟩ :=
    writeExists_of_place_shared hpl
      (.shrLoan ℓ (some α) v_l)
  have hα : BC.LftLive Γ α :=
    hwf.lftWf.live_of_ge hβ hαβ
  have hwf' : Env.WellFormedAndLive D Δ Γ Ω' :=
    sharedLoan_write_preserves hwf hpl
      hsub_l hal_v_l hmut_l hshared_l hα
      hfreshΩ hfreshValue hwrite hup hacc.bot_not_mem
      hacc.var_not_mem
  have hbindings :=
    sharedLoan_write_retargetedBindings
      hwf hpl hsub_l hal_v_l hmut_l hshared_l hα
      hfreshΩ hfreshValue hwrite hacc.bot_not_mem
      hacc.var_not_mem hup
  have hacyc' : Ω'.BorrowAcyclic :=
    RetargetedBindings.borrowAcyclic hwfHeld.declsWf
      ⟨⟨hwfHeld, hanon⟩, hacyc⟩ hbindings
  let target :=
    Value.shrBorrow ℓ [] β τ_c (some β) τ_c
  have hwfTarget : target.WellFormed D Δ Γ :=
    ⟨BC.LftLe.refl rfl, BC.SharedSubtype.refl rfl, hwfτc, hwfτc⟩
  have halTarget : target.AllValidLifetimes Γ :=
    ⟨hβ, hal_c, by simpa [BC.LftLiveOpt] using hβ,
      hal_c⟩
  have hwfResult :
      Env.WellFormedAndLive D Δ Γ
        (Env.consAnon target Ω') := by
    apply wf_consAnon_shrBorrow_existing
      hwf' hwfTarget halTarget
    exact ⟨⟨i_l, Pi⟩,
      ⟨i_l, Pi ++ [BC.PathElem.loan]⟩,
      some α, v_l, v_l,
      hwrite.read_written, hαβ,
      PlaceEval.base rfl rfl, hrel_l⟩
  have hacycResult :
      (Env.consAnon target Ω').BorrowAcyclic :=
    hacyc'.consAnon_noMutBorrow
      Value.NoMutBorrow.shrBorrow
  refine ⟨Ω', target,
    EvalRv.shrBorrowFresh rfl hpl hβ hαβ
      hsub_l hrel_l hal_v_l hal_c hfreshΩ
      hfreshValue hwrite rfl,
    ⟨⟨by
      simpa [Env.consAnonList, target] using hwfResult,
      hanon.write_place_shared hpl hwrite⟩,
      by simpa [Env.consAnonList] using hacycResult⟩,
    envWrite_toBC_noShrDeref hpl hacc
      hwrite hwr (ToBC.shrLoan rfl hto_l rfl)
      (fun q hq => Value.WellFormed.consIndexed _ (hwf.bindingsWf q hq)),
    ToBC.shrBorrow rfl rfl⟩

theorem rvShrBorrowBorrow_sim_acyclic {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {P : BC.Projs} {α β : Lifetime}
    {τ_l τ_a τ_c : BC.Value}
    {π_b : BC.Path} {Pi : BC.PathElems}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut
      (.shrBorrow (some α) τ_l) π_b)
    (hβ : BC.LftLive Γ β)
    (hαβ : BC.LftGe Γ (some α) (some β))
    (hproj : BC.Access Γ τ_l P (.deref β) τ_a Pi)
    (hss : BC.SharedSubtype D Δ.toBC Γ τ_a τ_c)
    (hal_c : BC.Value.AllLive Γ τ_c) :
    RvSim D Δ Γ Ω (.shrBorrow (p ++ .deref :: P))
      (.shrBorrow (some β) τ_c) Ω.toBC := by
  obtain ⟨hcore, hacyc⟩ := hinv
  obtain ⟨hwfHeld, hanon⟩ := hcore
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hwfHeld
  obtain ⟨v, π₀, ρ₀, hpl₀, hrel₀, hread₀, hal₀⟩ :=
    access_shared hwf hacc
  have halAccess := access_toBC_allLive hwf hacc
  have hαlive : BC.LftLive Γ α := by
    have h := halAccess.1
    change BC.LftLive Γ α at h
    exact h
  obtain ⟨ℓ, P_b, α₀, τ₀, currentα, τ_b,
      π_b', ρ_b, π_l, π_a, γ, v_l, v_a,
      hpl, _, hα₀α, hread_b, hloan,
      hγα, hpePrefix, hrel_a⟩ :=
    hpl₀.normalize_sharedBorrow hwf hrel₀ hal₀ hαlive
  have hwfτa : BC.Value.WellFormed D Δ.toBC τ_a :=
    hproj.wellFormed
      (BC.Value.WellFormed.shrBorrow_iff.mp
        (hrel₀.wellFormed hwf.declsWf
          (hwf.wellFormed_of_envRead hread₀)))
  have hwfτc : BC.Value.WellFormed D Δ.toBC τ_c :=
    (BC.SharedSubtype.wellFormed_compat hwf.declsWf hss).1.mp hwfτa
  have hα₀β : BC.LftGe Γ (some α₀) (some β) :=
    BC.LftLe.trans hαβ hα₀α
  have hread_l :
      EnvRead Ω (π_l ++ [BC.PathElem.loan]) v_l :=
    hloan.append
      (Read.shrLoan rfl rfl (Read.base rfl rfl))
  obtain ⟨ρ_a, hread_a⟩ :=
    hpePrefix.envRead_output hread_l
  obtain ⟨v_out, π', hpe, hrel_out, hal_out⟩ :=
    placeEval_shared_subtype hwf hproj
      (.deref β rfl rfl) v_a hrel_a
      P rfl τ_l rfl π_a ρ_a
      (hwf.allLive_read hread_a)
      halAccess.2 hread_a
  have hrel_c :=
    SharedSubtypeVT.trans hwf.declsWf
      (hwf.wellFormed_of_envRead
        (hpe.envRead_output hread_a).choose_spec)
      hrel_out hss
  have hγβ : BC.LftGe Γ γ (some β) :=
    BC.LftLe.trans hαβ hγα
  have hpeFull :
      PlaceEval Γ Ω (π_l ++ [BC.PathElem.loan])
        v_l (P_b ++ P) (.deref β) v_out π' :=
    (hpePrefix.deref_mono hαβ).then hpe
  let target :=
    Value.shrBorrow ℓ (P_b ++ P) β τ_c
      (some β) τ_c
  have hwfTarget : target.WellFormed D Δ Γ :=
    ⟨BC.LftLe.refl rfl, BC.SharedSubtype.refl rfl, hwfτc, hwfτc⟩
  have halTarget : target.AllValidLifetimes Γ :=
    ⟨hβ, hal_c, by simpa [BC.LftLiveOpt] using hβ,
      hal_c⟩
  have hwfResult :
      Env.WellFormedAndLive D Δ Γ
        (Env.consAnon target Ω) :=
    wf_consAnon_shrBorrow_existing
      hwf hwfTarget halTarget
      ⟨π_l, π', γ, v_l, v_out,
        hloan, hγβ, hpeFull, hrel_c⟩
  have hacycΩ : Ω.BorrowAcyclic := by
    simpa [Env.consAnonList] using hacyc
  have hacycResult :
      (Env.consAnon target Ω).BorrowAcyclic :=
    hacycΩ.consAnon_noMutBorrow
      Value.NoMutBorrow.shrBorrow
  refine ⟨Ω, target,
    EvalRv.shrBorrowBorrow rfl hpl hloan hβ hα₀β
      hpeFull hrel_c hal_c rfl,
    ⟨⟨by
      simpa [Env.consAnonList, target] using hwfResult,
      hanon⟩,
      by simpa [Env.consAnonList] using hacycResult⟩,
    rfl, ToBC.shrBorrow rfl rfl⟩

theorem rvShrBorrowLoan_sim_acyclic {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {P : BC.Projs} {α β : Lifetime}
    {τ_l τ_a τ_c : BC.Value}
    {π : BC.Path} {Pi : BC.PathElems}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .noShrDeref
      (.shrLoan (some α) τ_l) π)
    (hβ : BC.LftLive Γ β)
    (hαβ : BC.LftGe Γ (some α) (some β))
    (hproj : BC.Access Γ τ_l P (.deref β) τ_a Pi)
    (hss : BC.SharedSubtype D Δ.toBC Γ τ_a τ_c)
    (hal_c : BC.Value.AllLive Γ τ_c) :
    RvSim D Δ Γ Ω (.shrBorrow (p ++ P))
      (.shrBorrow (some β) τ_c) Ω.toBC := by
  obtain ⟨hcore, hacyc⟩ := hinv
  obtain ⟨hwfHeld, hanon⟩ := hcore
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hwfHeld
  obtain ⟨i, Pi_p⟩ := π
  obtain ⟨v, i_l, hpl, hto, hal, _hup⟩ :=
    BorrowCheck.LLBCA.access_toBC_noShrDeref hwf hacc
  obtain ⟨ρ_l, hloan⟩ := hpl.envRead
  obtain ⟨ℓ, v_l, rfl, hto_l⟩ :=
    (toBC_shrLoan_inv hto).resolve_right
      (fun hhidden => hhidden.absurd hwf.lftWf
        (hwf.wellFormed_of_envRead hloan)
        (hwf.allLive_of_envRead hloan))
  have halAccess : BC.Value.AllLive Γ (.shrLoan (some α) τ_l) :=
    toBC_allLive hal hto
  have hread_l :
      EnvRead Ω (ρ_l ++ [BC.PathElem.loan]) v_l :=
    hloan.append
      (Read.shrLoan rfl rfl (Read.base rfl rfl))
  have hrel_l : SharedSubtypeVT D Δ Γ v_l τ_l := by
    rw [← hto_l.toBC_eq]
    exact (hwf.wellFormed_of_envRead hread_l).shared_toBC hwf.declsWf
  obtain ⟨v_out, π', hpe, hrel_out, hal_out⟩ :=
    placeEval_shared_subtype hwf hproj
      (.deref β rfl rfl) v_l hrel_l
      P rfl τ_l rfl
      (ρ_l ++ [BC.PathElem.loan])
      (ρ_l ++ [BC.PathElem.loan])
      (hwf.allLive_read hread_l) halAccess.2 hread_l
  have hrel_c :=
    SharedSubtypeVT.trans hwf.declsWf
      (hwf.wellFormed_of_envRead
        (hpe.envRead_output hread_l).choose_spec)
      hrel_out hss
  have hwfτc : BC.Value.WellFormed D Δ.toBC τ_c :=
    hrel_c.wellFormed hwf.declsWf
      (hwf.wellFormed_of_envRead
        (hpe.envRead_output hread_l).choose_spec)
  obtain ⟨π_eval, hpe_eval⟩ :=
    hpe.rebase ((⟨i_l, Pi_p⟩ : BC.Path) ++ [BC.PathElem.loan])
  let target :=
    Value.shrBorrow ℓ P β τ_c (some β) τ_c
  have hwfTarget : target.WellFormed D Δ Γ :=
    ⟨BC.LftLe.refl rfl, BC.SharedSubtype.refl rfl, hwfτc, hwfτc⟩
  have halTarget : target.AllValidLifetimes Γ :=
    ⟨hβ, hal_c, by simpa [BC.LftLiveOpt] using hβ,
      hal_c⟩
  have hwfResult :
      Env.WellFormedAndLive D Δ Γ
        (Env.consAnon target Ω) :=
    wf_consAnon_shrBorrow_existing
      hwf hwfTarget halTarget
      ⟨ρ_l, π', some α, v_l, v_out, hloan,
        hαβ, hpe, hrel_c⟩
  have hacycΩ : Ω.BorrowAcyclic := by
    simpa [Env.consAnonList] using hacyc
  have hacycResult :
      (Env.consAnon target Ω).BorrowAcyclic :=
    hacycΩ.consAnon_noMutBorrow
      Value.NoMutBorrow.shrBorrow
  refine ⟨Ω, target,
    EvalRv.shrBorrowLoan rfl hpl hβ hαβ hpe_eval
      hrel_c hal_c rfl,
    ⟨⟨by
      simpa [target, Env.consAnonList] using hwfResult,
      hanon⟩,
      by simpa [Env.consAnonList] using hacycResult⟩,
    rfl, ToBC.shrBorrow rfl rfl⟩

theorem operand_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {op : BC.Operand}
    {τ : BC.Value} {Ω_r' : BC.Env}
    (hbc : BC.EvalOp D Δ.toBC Γ Ω.toBC op τ Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    OpSim D Δ Γ Ω op τ Ω_r' := by
  simpa [OpSimHeld, OpSim, Env.consAnonList] using
    (operand_sim_held hbc hinv rfl)

theorem rvalue_sim {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {rv : BC.Rvalue}
    {τ : BC.Value} {Ω_r' : BC.Env}
    (hbc : BC.EvalRv D Δ.toBC Γ Ω.toBC rv τ Ω_r')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hD : D.WellFormed) :
    RvSim D Δ Γ Ω rv τ Ω_r' := by
  cases hbc with
  | op hrv hop =>
      subst hrv
      obtain ⟨Ω', v, heval, hinv', hΩ', hto⟩ :=
        operand_sim hop hinv
      exact ⟨Ω', v, EvalRv.op rfl heval,
        hinv', hΩ', hto⟩
  | mutBorrow hrv hacc hcompat hwfτ hβ hαβ hwr hτ =>
      subst hrv
      subst hτ
      exact rvMutBorrow_sim_acyclic hinv hacc
        hcompat hwfτ hβ hαβ hwr
  | shrBorrowFresh hrv hacc hβ hαβ hsub hss
      hal_l hal_c hwr hτ =>
      subst hrv
      subst hτ
      exact rvShrBorrowFresh_sim_acyclic hinv hacc
        hβ hαβ hsub hss hal_l hal_c hwr hD
  | shrBorrowBorrow hrv hacc hβ hαβ hproj hss
      hal_c hτ hΩ =>
      subst hrv
      subst hτ
      subst hΩ
      exact rvShrBorrowBorrow_sim_acyclic hinv
        hacc hβ hαβ hproj hss hal_c
  | shrBorrowLoan hrv hacc hβ hαβ hproj hss
      hal_c hτ hΩ =>
      subst hrv
      subst hτ
      subst hΩ
      exact rvShrBorrowLoan_sim_acyclic hinv
        hacc hβ hαβ hproj hss hal_c
  | boolNeg hrv hop hτ =>
      subst hrv
      subst hτ
      obtain ⟨Ω', v, heval, hinv', hΩ', hto⟩ :=
        operand_sim hop hinv
      obtain ⟨lv, hv, hty⟩ :=
        (toBC_lit_inv hto).resolve_right
          (Env.CoreSimInvariant.head_hiddenMutLoan_elim hinv'.1)
      subst hv
      obtain ⟨b, rfl⟩ : ∃ b, lv = .bool b := by
        cases lv with
        | bool b => exact ⟨b, rfl⟩
        | u32 _ =>
            simp [BC.Literal.Val.toType,
              BC.Literal.Val.ty] at hty
        | i32 _ =>
            simp [BC.Literal.Val.toType,
              BC.Literal.Val.ty] at hty
      have hinvTail :=
        simInvariant_tail_lit_acyclic hinv'
      obtain ⟨hcoreTail, hacycTail⟩ := hinvTail
      obtain ⟨hwfTail, hanon⟩ := hcoreTail
      have hwfΩ' : Env.WellFormedAndLive D Δ Γ Ω' := by
        simpa [Env.consAnonList] using hwfTail
      have hacycΩ' : Ω'.BorrowAcyclic := by
        simpa [Env.consAnonList] using hacycTail
      have hacycResult :
          (Env.consAnon (.lit (.bool (!b))) Ω').BorrowAcyclic :=
        hacycΩ'.consAnon_noMutBorrow
          Value.NoMutBorrow.lit
      refine ⟨Ω', .lit (.bool (!b)),
        EvalRv.boolNeg rfl heval rfl, ?_, hΩ',
        ToBC.lit rfl rfl⟩
      exact ⟨⟨by
        simpa [Env.consAnonList] using
          wf_consAnon_loanFree hwfΩ' rfl
            (by trivial) (by trivial),
        hanon⟩,
        by simpa [Env.consAnonList] using hacycResult⟩
  | u32Add hrv hop₁ hop₂ hτ =>
      subst hrv
      subst hτ
      obtain ⟨Ω₁, v₁, heval₁, hinv₁, hΩ₁, hto₁⟩ :=
        operand_sim hop₁ hinv
      obtain ⟨lv₁, hv₁, hty₁⟩ :=
        (toBC_lit_inv hto₁).resolve_right
          (Env.CoreSimInvariant.head_hiddenMutLoan_elim hinv₁.1)
      subst hv₁
      obtain ⟨n, rfl⟩ : ∃ n, lv₁ = .u32 n := by
        cases lv₁ with
        | u32 n => exact ⟨n, rfl⟩
        | bool _ =>
            simp [BC.Literal.Val.toType,
              BC.Literal.Val.ty] at hty₁
        | i32 _ =>
            simp [BC.Literal.Val.toType,
              BC.Literal.Val.ty] at hty₁
      have hinv₁' :=
        simInvariant_tail_lit_acyclic hinv₁
      rw [← hΩ₁] at hop₂
      obtain ⟨Ω₂, v₂, heval₂, hinv₂, hΩ₂, hto₂⟩ :=
        operand_sim hop₂ hinv₁'
      obtain ⟨lv₂, hv₂, hty₂⟩ :=
        (toBC_lit_inv hto₂).resolve_right
          (Env.CoreSimInvariant.head_hiddenMutLoan_elim hinv₂.1)
      subst hv₂
      obtain ⟨m, rfl⟩ : ∃ m, lv₂ = .u32 m := by
        cases lv₂ with
        | u32 m => exact ⟨m, rfl⟩
        | bool _ =>
            simp [BC.Literal.Val.toType,
              BC.Literal.Val.ty] at hty₂
        | i32 _ =>
            simp [BC.Literal.Val.toType,
              BC.Literal.Val.ty] at hty₂
      have hinv₂' :=
        simInvariant_tail_lit_acyclic hinv₂
      obtain ⟨hcore₂, hacyc₂⟩ := hinv₂'
      obtain ⟨hwf₂, hanon₂⟩ := hcore₂
      have hwfΩ₂ : Env.WellFormedAndLive D Δ Γ Ω₂ := by
        simpa [Env.consAnonList] using hwf₂
      have hacycΩ₂ : Ω₂.BorrowAcyclic := by
        simpa [Env.consAnonList] using hacyc₂
      have hacycResult :
          (Env.consAnon (.lit (.u32 (n + m))) Ω₂).BorrowAcyclic :=
        hacycΩ₂.consAnon_noMutBorrow
          Value.NoMutBorrow.lit
      refine ⟨Ω₂, .lit (.u32 (n + m)),
        EvalRv.u32Add rfl heval₁ heval₂ rfl,
        ?_, hΩ₂, ToBC.lit rfl rfl⟩
      exact ⟨⟨by
        simpa [Env.consAnonList] using
          wf_consAnon_loanFree hwfΩ₂ rfl
            (by trivial) (by trivial),
        hanon₂⟩,
        by simpa [Env.consAnonList] using hacycResult⟩
  | new hrv hop hτ =>
      subst hrv
      subst hτ
      obtain ⟨Ω', v, heval, hinv', hΩ', hto⟩ :=
        operand_sim hop hinv
      obtain ⟨hcore', hacyc'⟩ := hinv'
      obtain ⟨hwf', hanon'⟩ := hcore'
      refine ⟨Ω', .box v, EvalRv.new rfl heval rfl,
        ?_, hΩ', ToBC.box rfl hto rfl⟩
      exact ⟨⟨by
        simpa [Env.consAnonList] using
          wf_consAnon_box hwf',
        hanon'⟩,
        by
          simpa [Env.consAnonList] using
            hacyc'.box_of_held⟩

def MutBorrowRank (D : BC.DeclCtx) (Δ : TyVarCtx) (Ω : Env) (ℓ : LoanId) (n : Nat) : Prop :=
  ∃ (π : BC.Path) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p : BC.Value) (v : Value),
    EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p v) ∧
      n = sizeOf (v.assignmentShape D Δ)

theorem MutBorrowRank.unique {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {ℓ : LoanId} {n n' : Nat}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (h : MutBorrowRank D Δ Ω ℓ n)
    (h' : MutBorrowRank D Δ Ω ℓ n') :
    n = n' := by
  obtain ⟨π, α₀, α, τ_p, v, hread, rfl⟩ := h
  obtain ⟨π', α'₀, α', τ'_p, v', hread', rfl⟩ := h'
  have hπ := hwf.mbUnique hread hread'
  subst π'
  have hv := EnvRead.det hread hread'
  injection hv
  subst_vars
  rfl

theorem EnvRead.mutBorrowRank {Δ : TyVarCtx} {Ω : Env}
    {π : BC.Path} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {v : Value}
    (hread : EnvRead Ω π
      (.mutBorrow ℓ α₀ α τ_p v)) :
    MutBorrowRank D Δ Ω ℓ (sizeOf (v.assignmentShape D Δ)) :=
  ⟨π, α₀, α, τ_p, v, hread, rfl⟩

theorem DirectBorrowDep.rank_le {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    {ℓ ℓ' : LoanId}
    (hdep : DirectBorrowDep Ω ℓ ℓ')
    {n n' : Nat}
    (hrank : MutBorrowRank D Δ Ω ℓ n)
    (hrank' : MutBorrowRank D Δ Ω ℓ' n') :
    n' ≤ n := by
  cases hdep with
  | @mutBorrow π Q k k' α₀ β₀ α β
      τ_p τ'_p v v' hs ht houter hinner =>
      subst_vars
      have hwfOuter := hwf.wellFormed_of_envRead houter
      have hle :=
        hinner.assignmentShape_size_le hwfOuter.2.2.1
          hwf.tyVarsConcrete
      have htarget :=
        houter.append (Read.derefMutBorrow rfl rfl hinner)
      have hn : n = sizeOf (v.assignmentShape D Δ) :=
        hrank.unique hwf houter.mutBorrowRank
      have hn' : n' = sizeOf (v'.assignmentShape D Δ) :=
        hrank'.unique hwf htarget.mutBorrowRank
      have hcurrentLe :
          sizeOf (v'.assignmentShape D Δ) ≤
            sizeOf (v.assignmentShape D Δ) := by
        unfold Value.assignmentShape at hle ⊢
        simp [Value.toBC, BC.Value.shape,
          BC.Shape.assignmentShape] at hle
        omega
      rw [hn, hn']
      exact hcurrentLe
  | @mutLoan π Q vis k k' α₀ α
      β₀ β τ_p τ_f τs v hs ht houter hinner =>
      subst_vars
      have hwfOuter := hwf.wellFormed_of_envRead houter
      have hle :=
        hinner.assignmentShape_size_le hwfOuter.2.2.1
          hwf.tyVarsConcrete
      have hloan :=
        houter.append (Read.derefMutBorrow rfl rfl hinner)
      obtain ⟨π_b, γ₀, γ, τ'_p, current,
          hborrow, hdisjoint, hrelated⟩ :=
        hwf.mlToMb hloan
      have hwfBorrow := hwf.wellFormed_of_envRead hborrow
      have hcurrentShape := congrArg
        (BC.Shape.assignmentShape Δ)
        (CompatType.toBC_shape hwfBorrow.2.1)
      have hpromiseFutureShape := congrArg
        (BC.Shape.assignmentShape Δ)
        (BC.Subtype.toShape hrelated.2)
      have hwfLoan := hwfOuter.2.2.1.read hinner
      have hfutureShape := congrArg
        (BC.Shape.assignmentShape Δ)
        (subtypeSequence.latestFuture_shape hwfLoan.2.2.1)
      unfold Value.assignmentShape at hle
      rw [Value.toBC_shape_mutLoan] at hle
      rw [hfutureShape, ← hpromiseFutureShape,
        ← hcurrentShape] at hle
      have hn : n = sizeOf (v.assignmentShape D Δ) :=
        hrank.unique hwf houter.mutBorrowRank
      have hn' : n' = sizeOf (current.assignmentShape D Δ) :=
        hrank'.unique hwf hborrow.mutBorrowRank
      rw [hn, hn']
      unfold Value.assignmentShape
      exact hle

theorem DirectBorrowDep.source_rank_exists {Δ : TyVarCtx}
    {Ω : Env} {ℓ ℓ' : LoanId}
    (hdep : DirectBorrowDep Ω ℓ ℓ') :
    ∃ n, MutBorrowRank D Δ Ω ℓ n := by
  cases hdep with
  | mutLoan _ _ houter _
  | mutBorrow _ _ houter _ =>
      subst_vars
      exact ⟨_, houter.mutBorrowRank⟩

theorem DirectBorrowDep.target_rank_exists {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    {ℓ ℓ' : LoanId}
    (hdep : DirectBorrowDep Ω ℓ ℓ') :
    ∃ n, MutBorrowRank D Δ Ω ℓ' n := by
  cases hdep with
  | mutBorrow _ _ houter hinner =>
      subst_vars
      exact ⟨_, (houter.append
        (Read.derefMutBorrow rfl rfl hinner)).mutBorrowRank⟩
  | mutLoan _ _ houter hinner =>
      subst_vars
      have hloan :=
        houter.append
          (Read.derefMutBorrow rfl rfl hinner)
      obtain ⟨π_b, α₀, α, τ_p, current,
          hborrow, hdisjoint, hrelated⟩ :=
        hwf.mlToMb hloan
      exact ⟨_, hborrow.mutBorrowRank⟩

theorem BorrowDep.source_rank_exists {Δ : TyVarCtx}
    {Ω : Env} {ℓ ℓ' : LoanId}
    (hdep : BorrowDep Ω ℓ ℓ') :
    ∃ n, MutBorrowRank D Δ Ω ℓ n := by
  induction hdep with
  | single hedge =>
      exact hedge.source_rank_exists
  | tail _ _ ih =>
      exact ih

theorem BorrowDep.target_rank_exists {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    {ℓ ℓ' : LoanId}
    (hdep : BorrowDep Ω ℓ ℓ') :
    ∃ n, MutBorrowRank D Δ Ω ℓ' n := by
  induction hdep with
  | single hedge =>
      exact hedge.target_rank_exists hwf
  | tail _ hedge _ =>
      exact hedge.target_rank_exists hwf

theorem BorrowDep.rank_le {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    {ℓ ℓ' : LoanId}
    (hdep : BorrowDep Ω ℓ ℓ')
    {n n' : Nat}
    (hrank : MutBorrowRank D Δ Ω ℓ n)
    (hrank' : MutBorrowRank D Δ Ω ℓ' n') :
    n' ≤ n := by
  induction hdep generalizing n n' with
  | single hedge =>
      exact hedge.rank_le hwf hrank hrank'
  | tail hprefix hedge ih =>
      obtain ⟨m, hrankm⟩ :=
        hedge.source_rank_exists
      exact Nat.le_trans
        (hedge.rank_le hwf hrankm hrank')
        (ih hrank hrankm)

theorem Env.BorrowAcyclic.of_ranked_edges {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    (hacyc : Ω.BorrowAcyclic)
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hranks : ∀ {ℓ ℓ' : LoanId},
      DirectBorrowDep Ω' ℓ ℓ' →
      (∃ n, MutBorrowRank D Δ Ω ℓ n) ∧
        ∃ n', MutBorrowRank D Δ Ω ℓ' n')
    (hedges : ∀ {ℓ ℓ' : LoanId}
      (_h : DirectBorrowDep Ω' ℓ ℓ')
      {n n' : Nat},
      MutBorrowRank D Δ Ω ℓ n →
      MutBorrowRank D Δ Ω ℓ' n' →
      BorrowDep Ω ℓ ℓ' ∨ n' < n) :
    Ω'.BorrowAcyclic := by
  have hsummary : ∀ {ℓ ℓ' : LoanId}
      (h : BorrowDep Ω' ℓ ℓ')
      {n n' : Nat},
      MutBorrowRank D Δ Ω ℓ n →
      MutBorrowRank D Δ Ω ℓ' n' →
      BorrowDep Ω ℓ ℓ' ∨ n' < n := by
    intro ℓ ℓ' h n n' hrank hrank'
    induction h generalizing n n' with
    | single hedge =>
        exact hedges hedge hrank hrank'
    | tail hprefix hedge ih =>
        obtain ⟨⟨m, hrankm⟩, _⟩ := hranks hedge
        rcases ih hrank hrankm with hsource | hlt
        · rcases hedges hedge hrankm hrank' with
            hsource' | hlt'
          · exact Or.inl (hsource.trans hsource')
          · have hle :=
              hsource.rank_le hwf hrank hrankm
            exact Or.inr (by omega)
        · rcases hedges hedge hrankm hrank' with
            hsource' | hlt'
          · have hle :=
              hsource'.rank_le hwf
                hrankm hrank'
            exact Or.inr (by omega)
          · exact Or.inr (by omega)
  intro ℓ hmem hcycle
  have hstart : ∀ {a b : LoanId},
      BorrowDep Ω' a b →
      ∃ n, MutBorrowRank D Δ Ω a n := by
    intro a b h
    induction h with
    | single hedge => exact (hranks hedge).1
    | tail _ _ ih => exact ih
  have hend : ∀ {a b : LoanId},
      BorrowDep Ω' a b →
      ∃ n, MutBorrowRank D Δ Ω b n := by
    intro a b h
    induction h with
    | single hedge => exact (hranks hedge).2
    | tail _ hedge _ => exact (hranks hedge).2
  have hfirst := hstart hcycle
  have hlast := hend hcycle
  obtain ⟨n, hrank⟩ := hfirst
  obtain ⟨n', hrank'⟩ := hlast
  have hnn : n = n' := hrank.unique hwf hrank'
  subst n'
  rcases hsummary hcycle hrank hrank with hsource | hlt
  · exact hacyc ℓ hsource.source_mem_acyclic hsource
  · omega

theorem Relocated.nested_cases
    {i : Nat} {Pi S : BC.PathElems}
    {π ρ ρ' : BC.Path}
    (houter : Relocated i Pi π ρ)
    (hinner : Relocated i Pi (π ++ S) ρ') :
    ρ' = ρ ++ S ∨
      (π.pos = i ∧ ∃ Q,
        π.projs ++ S = Pi ++ Q ∧
        ρ = ⟨π.pos + 1, π.projs⟩ ∧
        ρ' = ⟨0, Q⟩) ∨
      (π.pos = i ∧ ∃ Q,
        π.projs = Pi ++ Q ∧
        ρ = ⟨0, Q⟩ ∧
        ρ' = ⟨π.pos + 1, π.projs ++ S⟩) := by
  rcases houter with hshift |
      ⟨hpos, Q, hprojs, hhead⟩
  · rcases hinner with hshift' |
        ⟨hpos', Q, hprojs', hhead'⟩
    · left
      rw [hshift, hshift']
      rfl
    · exact Or.inr (Or.inl
        ⟨hpos', Q, hprojs', hshift, hhead'⟩)
  · rcases hinner with hshift |
        ⟨hpos', Q', hprojs', hhead'⟩
    · exact Or.inr (Or.inr
        ⟨hpos, Q, hprojs, hhead, hshift⟩)
    · left
      subst ρ
      subst ρ'
      have htail : Q' = Q ++ S := by
        change π.projs ++ S = Pi ++ Q' at hprojs'
        rw [hprojs, List.append_assoc] at hprojs'
        exact List.append_cancel_left hprojs'.symm
      subst Q'
      rfl

theorem restore_outer_shape_ge {Δ : TyVarCtx}
    {Ω : Env} {v w w' v_c v'_c : Value}
    {i : Nat} {Pi P S : BC.PathElems}
    {τ_h τ_p : BC.Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime}
    (hlook : Ω.lookup i = some w)
    (hread_v : MutRead w Pi v)
    (hwrite : Write w Pi (.bot none τ_h) w')
    (hnoBot : BC.PathElem.bot ∉ Pi)
    (houter : EnvRead Ω ⟨i, P⟩
      (.mutBorrow ℓ α₀ α τ_p v_c))
    (houter' : EnvRead
      (Env.consAnon v (Ω.update i w')) ⟨i + 1, P⟩
      (.mutBorrow ℓ α₀ α τ_p v'_c))
    (hunder : Pi <+: P ++ S) :
    sizeOf (v.assignmentShape D Δ) ≤
      sizeOf (v_c.assignmentShape D Δ) := by
  have houterPrefix : P <+: Pi := by
    have hP : P <+: P ++ S := ⟨S, rfl⟩
    rcases List.prefix_or_prefix_of_prefix hP hunder with
      hPPi | hPiP
    · exact hPPi
    · obtain ⟨Q, hP⟩ := hPiP
      rw [← hP] at houter'
      have hbot := Eread_underPi_bot hlook hwrite houter'
      simp at hbot
  obtain ⟨T, hPi⟩ := houterPrefix
  have hT : T ≠ [] := by
    rintro rfl
    simp only [List.append_nil] at hPi
    rw [hPi] at houter'
    have hbot := Eread_underPi_bot (Q := [])
      hlook hwrite (by simpa using houter')
    simp at hbot
  cases houter with
  | base hlook' hreadOuter =>
      rw [hlook] at hlook'
      injection hlook' with hw
      subst hw
      rw [← hPi] at hread_v
      obtain ⟨mid, hprefix, htail⟩ := hread_v.split
      have hmid := Read.det hprefix.toRead hreadOuter
      subst mid
      cases htail with
      | derefMutBorrow he hpath hcur =>
          injection he
          subst_vars
          exact hcur.assignmentShape_size_le_noBot (Δ := Δ) (by
            intro hm
            apply hnoBot
            exact List.mem_append_right _
              (List.mem_cons_of_mem _ hm))
      | base hpath _ =>
          exact absurd hpath hT
      | _ => simp_all

theorem Value.mutBorrow_shape_lt {Δ : TyVarCtx}
    {Γ : LftCtx} {v : Value}
    {P : BC.PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {v_c : Value}
    (hread : Read v P
      (.mutBorrow ℓ α₀ α τ_p v_c))
    (hwf : v.WellFormed D Δ Γ)
    (hconcrete : ∀ {name : String} {τ : BC.Value},
      Δ.types name = some τ → τ.hasNoVariable) :
    sizeOf (v_c.assignmentShape D Δ) <
      sizeOf (v.assignmentShape D Δ) := by
  have hle := hread.assignmentShape_size_le hwf hconcrete
  unfold Value.assignmentShape at hle ⊢
  simp [Value.toBC, BC.Value.shape,
    BC.Shape.assignmentShape] at hle
  omega

theorem Env.BorrowAcyclic.move_restore {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env}
    {v w : Value} {i : Nat} {Pi : BC.PathElems}
    {τ_h : BC.Value}
    (hacyc : (Env.consAnon v Ω').BorrowAcyclic)
    (hwfMoved :
      Env.WellFormedAndLive D Δ Γ (Env.consAnon v Ω'))
    (hwfSource : Env.WellFormedAndLive D Δ Γ Ω)
    (hlook : Ω.lookup i = some w)
    (hread_v : MutRead w Pi v)
    (hsafe : v.AssignmentSafe)
    (hwr : EnvWrite Ω ⟨i, Pi⟩
      (.bot none τ_h) Ω')
    (hnoBot : BC.PathElem.bot ∉ Pi) :
    Ω.BorrowAcyclic := by
  obtain ⟨w', hwrite, rfl⟩ :
      ∃ w', Write w Pi (.bot none τ_h) w' ∧
        Ω' = Ω.update i w' := by
    cases hwr with
    | base hlook' hwrite hΩ' =>
        obtain rfl : w = _ :=
          Option.some.inj (hlook.symm.trans hlook')
        exact ⟨_, hwrite, hΩ'⟩
  have hwr' :
      EnvWrite Ω ⟨i, Pi⟩ (.bot none τ_h)
        (Ω.update i w') :=
    EnvWrite.base hlook hwrite rfl
  have hwf_v : v.WellFormed D Δ Γ :=
    hwfMoved.bindingsWf
      (⟨.anon, .bot (.lit .bool)⟩, v)
      (by simp [Env.consAnon])
  apply hacyc.of_ranked_edges hwfMoved
  · intro ℓ ℓ' hdep
    cases hdep with
    | @mutBorrow π Q k k' α₀ β₀ α β
        τ_p τ'_p v_c v'_c hs ht houter hinner =>
        subst_vars
        obtain ⟨ρ, v_m, hrel, houter_m⟩ :=
          reloc_out_mutBorrow hlook hread_v hwr' houter
        have hcombined :
            EnvRead Ω (π ++ (.deref :: Q))
              (.mutBorrow k' β₀ β τ'_p v'_c) :=
          houter.append
            (Read.derefMutBorrow rfl rfl hinner)
        obtain ⟨ρ', v'_m, hrel', hinner_m⟩ :=
          reloc_out_mutBorrow hlook hread_v hwr'
            hcombined
        exact ⟨⟨_, houter_m.mutBorrowRank⟩,
          ⟨_, hinner_m.mutBorrowRank⟩⟩
    | @mutLoan π Q vis k k' α₀ α
        α'₀ α' τ_p τ'_f τs' v_c
        hs ht houter hinner =>
        subst_vars
        obtain ⟨ρ, v_m, hrel, houter_m⟩ :=
          reloc_out_mutBorrow hlook hread_v hwr' houter
        have hcombined :
            EnvRead Ω (π ++ (.deref :: Q))
              (.mutLoan vis k' α'₀ α' τ'_f τs') :=
          houter.append
            (Read.derefMutBorrow rfl rfl hinner)
        obtain ⟨ρ', hrel', hloan_m⟩ :=
          reloc_out_simple hlook hread_v hwr'
            ⟨by simp, by simp, by simp, by simp⟩
            hcombined
        obtain ⟨π_b, β₀, β, τ'_p, v'_c,
            hborrow_m, hdisjoint, hrelated⟩ :=
          hwfMoved.mlToMb hloan_m
        exact ⟨⟨_, houter_m.mutBorrowRank⟩,
          ⟨_, hborrow_m.mutBorrowRank⟩⟩
  · intro ℓ ℓ' hdep n n' hrank hrank'
    cases hdep with
    | @mutBorrow π Q k k' α₀ β₀ α β
        τ_p τ'_p v_c v'_c hs ht houter hinner =>
        subst_vars
        obtain ⟨ρ, v_m, hrel, houter_m⟩ :=
          reloc_out_mutBorrow hlook hread_v hwr' houter
        have hn : n = sizeOf (v_m.assignmentShape D Δ) :=
          hrank.unique hwfMoved houter_m.mutBorrowRank
        have hcombined :
            EnvRead Ω (π ++ (.deref :: Q))
              (.mutBorrow k' β₀ β τ'_p v'_c) :=
          houter.append
            (Read.derefMutBorrow rfl rfl hinner)
        obtain ⟨ρ', v'_m, hrel', hinner_m⟩ :=
          reloc_out_mutBorrow hlook hread_v hwr'
            hcombined
        have hn' : n' = sizeOf (v'_m.assignmentShape D Δ) :=
          hrank'.unique hwfMoved
            hinner_m.mutBorrowRank
        rcases hrel.nested_cases hrel' with
          hold | hnew | hbad
        · left
          rw [hold] at hinner_m
          obtain ⟨mid, hprefix, hrest⟩ :=
            hinner_m.split
          have hmid := EnvRead.det hprefix houter_m
          subst mid
          cases hrest with
          | derefMutBorrow he _ hinside =>
              cases he
              exact BorrowDep.mutBorrow houter_m hinside
          | _ => simp_all
        · right
          rcases hnew with
            ⟨hpos, R, hunder, hshift, hhead⟩
          obtain ⟨p, P⟩ := π
          simp only at hpos hunder hshift hhead
          subst p
          rw [hshift] at houter_m
          rw [hhead] at hinner_m
          have hreadInner :
              Read v R
                (.mutBorrow k' β₀ β τ'_p v'_m) := by
            rw [consAnon_envRead_zero] at hinner_m
            exact hinner_m
          have hlt :=
            Value.mutBorrow_shape_lt hreadInner hwf_v
              hwfMoved.tyVarsConcrete
          have hle :=
            restore_outer_shape_ge (D := D) (Δ := Δ) hlook
              hread_v hwrite hnoBot houter houter_m
              ⟨R, hunder.symm⟩
          have hwfOuterSource :=
            hwfSource.wellFormed_of_envRead houter
          have hwfOuterMoved :=
            hwfMoved.wellFormed_of_envRead houter_m
          have houterShape :
              v_m.assignmentShape D Δ =
                v_c.assignmentShape D Δ := by
            unfold Value.assignmentShape
            exact congrArg (BC.Shape.assignmentShape Δ)
              ((CompatType.toBC_shape
                hwfOuterMoved.2.1).trans
                (CompatType.toBC_shape
                  hwfOuterSource.2.1).symm)
          rw [hn, hn', houterShape]
          omega
        · rcases hbad with
            ⟨hpos, R, hprojs, hhead, hshift⟩
          obtain ⟨p, P⟩ := π
          simp only at hpos hprojs hhead hshift
          subst p
          rw [hshift] at hinner_m
          have hbot := Eread_underPi_bot hlook hwrite (by
            simpa [hprojs, List.append_assoc] using hinner_m)
          simp at hbot
    | @mutLoan π Q vis k k' α₀ α
        α'₀ α' τ_p τ'_f τs' v_c
        hs ht houter hinner =>
        subst_vars
        obtain ⟨ρ, v_m, hrel, houter_m⟩ :=
          reloc_out_mutBorrow hlook hread_v hwr' houter
        have hn : n = sizeOf (v_m.assignmentShape D Δ) :=
          hrank.unique hwfMoved houter_m.mutBorrowRank
        have hcombined :
            EnvRead Ω (π ++ (.deref :: Q))
              (.mutLoan vis k' α'₀ α' τ'_f τs') :=
          houter.append
            (Read.derefMutBorrow rfl rfl hinner)
        obtain ⟨ρ', hrel', hloan_m⟩ :=
          reloc_out_simple hlook hread_v hwr'
            ⟨by simp, by simp, by simp, by simp⟩
            hcombined
        obtain ⟨π_b, β₀, β, τ'_p, v'_c,
            hborrow_m, hdisjoint, hrelated⟩ :=
          hwfMoved.mlToMb hloan_m
        have hn' : n' = sizeOf (v'_c.assignmentShape D Δ) :=
          hrank'.unique hwfMoved
            hborrow_m.mutBorrowRank
        rcases hrel.nested_cases hrel' with
          hold | hnew | hbad
        · left
          rw [hold] at hloan_m
          obtain ⟨mid, hprefix, hrest⟩ :=
            hloan_m.split
          have hmid := EnvRead.det hprefix houter_m
          subst mid
          cases hrest with
          | derefMutBorrow he _ hinside =>
              cases he
              exact BorrowDep.mutLoan houter_m hinside
          | _ => simp_all
        · right
          rcases hnew with
            ⟨hpos, R, hunder, hshift, hhead⟩
          obtain ⟨p, P⟩ := π
          simp only at hpos hunder hshift hhead
          subst p
          rw [hshift] at houter_m
          rw [hhead] at hloan_m
          have hreadInner :
              Read v R
                (.mutLoan vis k' α'₀ α' τ'_f τs') := by
            rw [consAnon_envRead_zero] at hloan_m
            exact hloan_m
          have hlt :=
            hsafe.mutLoan_shape_lt hreadInner hwf_v
              hwfMoved.tyVarsConcrete
          have hle :=
            restore_outer_shape_ge (D := D) (Δ := Δ) hlook
              hread_v hwrite hnoBot houter houter_m
              ⟨R, hunder.symm⟩
          have hwfOuterSource :=
            hwfSource.wellFormed_of_envRead houter
          have hwfOuterMoved :=
            hwfMoved.wellFormed_of_envRead houter_m
          have houterShape :
              v_m.assignmentShape D Δ =
                v_c.assignmentShape D Δ := by
            unfold Value.assignmentShape
            exact congrArg (BC.Shape.assignmentShape Δ)
              ((CompatType.toBC_shape
                hwfOuterMoved.2.1).trans
                (CompatType.toBC_shape
                  hwfOuterSource.2.1).symm)
          have hwfBorrow :=
            hwfMoved.wellFormed_of_envRead hborrow_m
          have htargetShape :
              v'_c.assignmentShape D Δ =
                τ'_p.assignmentShape Δ := by
            unfold Value.assignmentShape BC.Value.assignmentShape
            exact congrArg (BC.Shape.assignmentShape Δ)
              (CompatType.toBC_shape hwfBorrow.2.1)
          have hpromiseFutureShape :
              τ'_p.assignmentShape Δ =
                τ'_f.assignmentShape Δ := by
            unfold BC.Value.assignmentShape
            exact congrArg (BC.Shape.assignmentShape Δ)
              (BC.Subtype.toShape hrelated.2)
          have hwfLoan :=
            hwfMoved.wellFormed_of_envRead hloan_m
          have hlatestShape :
              (latestFuture τ'_f τs').assignmentShape Δ =
                τ'_f.assignmentShape Δ := by
            unfold BC.Value.assignmentShape
            exact congrArg (BC.Shape.assignmentShape Δ)
              (subtypeSequence.latestFuture_shape hwfLoan.2.2.1)
          rw [hn, hn', houterShape, htargetShape,
            hpromiseFutureShape, ← hlatestShape]
          omega
        · rcases hbad with
            ⟨hpos, R, hprojs, hhead, hshift⟩
          obtain ⟨p, P⟩ := π
          simp only at hpos hprojs hhead hshift
          subst p
          rw [hshift] at hloan_m
          have hbot := Eread_underPi_bot hlook hwrite (by
            simpa [hprojs, List.append_assoc] using hloan_m)
          simp at hbot

theorem Env.BorrowAcyclic.swap_heads
    {Ω : Env} {v₀ v₁ : Value}
    (hacyc :
      (Env.consAnon v₀ (Env.consAnon v₁ Ω)).BorrowAcyclic) :
    (Env.consAnon v₁ (Env.consAnon v₀ Ω)).BorrowAcyclic := by
  apply hacyc.of_mutBorrow_read_origin
  intro π ℓ α₀ α τ_p current hread
  obtain ⟨π₀, hcorr, hread₀⟩ :=
    envRead_swap_heads (a := v₁) (b := v₀) hread
  exact ⟨π₀, hread₀⟩

theorem Env.BorrowAcyclic.pushAnon_of_consAnon
    {Ω : Env} {v : Value} {τ : BC.Value}
    (hacyc : (Env.consAnon v Ω).BorrowAcyclic) :
    (Ω.pushAnon τ v).BorrowAcyclic := by
  apply hacyc.of_mutBorrow_read_origin
  intro π ℓ α₀ α τ_p current hread
  exact ⟨π, hread.pushAnon_to_consAnon⟩


end BorrowCheck.LLBCA
