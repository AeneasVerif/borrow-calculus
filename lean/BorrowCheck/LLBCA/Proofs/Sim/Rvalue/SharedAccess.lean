import BorrowCheck.LLBCA.Proofs.Sim.Access
import BorrowCheck.LLBCA.Proofs.Sim.Operand.Copy
import BorrowCheck.Tactics.Termination
import BorrowCheck.LLBCA.Proofs.Subtyping.ToBC
import BorrowCheck.LLBCA.Proofs.Subtyping.SharedSubtypeTrans
import BorrowCheck.LLBCA.Proofs.Subtyping.ToCompat
import BorrowCheck.LLBCA.Proofs.RetargetSharedUnique

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)
open BorrowCheck.Tactics

inductive Capa.Sim (k : BC.Capa) (k' : Capa) : Prop where
  | immut : k = .immut → k' = .immut → Capa.Sim k k'
  | deref (δ : Lifetime) :
      k = .deref δ → k' = .deref δ → Capa.Sim k k'

theorem PlaceEval.envRead_output {Ω : Env}
    {π π' ρ : BC.Path} {v v' : Value}
    {P : Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k v' π')
    (hread : EnvRead Ω ρ v) :
    ∃ ρ', EnvRead Ω ρ' v' := by
  induction h generalizing ρ with
  | base hP hv =>
      subst hP
      subst hv
      exact ⟨ρ, hread⟩
  | derefBox hv hP _ ih =>
      subst hv
      subst hP
      exact ih (hread.append
        (Read.derefBox rfl rfl (Read.base rfl rfl)))
  | derefMutBorrow hv hP _ _ ih =>
      subst hv
      subst hP
      exact ih (hread.append
        (Read.derefMutBorrow rfl rfl (Read.base rfl rfl)))
  | derefMutBorrowDerefCapa hv hP _ _ _ ih =>
      subst hv
      subst hP
      exact ih (hread.append
        (Read.derefMutBorrow rfl rfl (Read.base rfl rfl)))
  | derefShrBorrow hv hloan hPk hallow _ ih =>
      exact ih (hloan.append
        (Read.shrLoan rfl rfl (Read.base rfl rfl)))
  | enterDeadMutBorrow hv hallow _ ih =>
      subst hv
      exact ih (hread.append
        (Read.deadMutBorrow rfl rfl (Read.base rfl rfl)))
  | enterDeadShrBorrow hv hallow _ ih =>
      subst hv
      exact ih (hread.append
        (Read.deadShrBorrow rfl rfl (Read.base rfl rfl)))
  | enterSharedLoan hv _ _ ih =>
      subst hv
      exact ih (hread.append
        (Read.shrLoan rfl rfl (Read.base rfl rfl)))
  | enterVirtualMutLoan hv _ _ ih =>
      subst hv
      exact ih (hread.append
        (Read.virtualMutLoan rfl rfl (Read.base rfl rfl)))
  | enterFakeMutLoan hv _ _ ih =>
      subst hv
      exact ih (hread.append
        (Read.fakeMutLoan rfl rfl (Read.base rfl rfl)))
  | enterVirtualBottom hv _ ih =>
      subst hv
      exact ih (hread.append
        (Read.bot rfl rfl (Read.base rfl rfl)))
  | fieldFst hv hP _ ih =>
      subst hv
      subst hP
      exact ih (hread.append
        (Read.fieldFst rfl rfl (Read.base rfl rfl)))
  | fieldSnd hv hP _ ih =>
      subst hv
      subst hP
      exact ih (hread.append
        (Read.fieldSnd rfl rfl (Read.base rfl rfl)))

theorem PlaceEval.then {Ω : Env}
    {π π' π'' : BC.Path} {v v' out : Value}
    {P Q : Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k v' π')
    (hnext : PlaceEval Γ Ω π' v' Q k out π'') :
    PlaceEval Γ Ω π v (P ++ Q) k out π'' := by
  induction h with
  | base hP hv =>
      subst hP
      subst hv
      simpa using hnext
  | derefBox hv hP _ ih =>
      exact .derefBox hv (by rw [hP]; rfl) (ih hnext)
  | derefMutBorrow hv hP hallow _ ih =>
      exact .derefMutBorrow hv (by rw [hP]; rfl)
        hallow (ih hnext)
  | derefMutBorrowDerefCapa hv hP hk hle _ ih =>
      exact .derefMutBorrowDerefCapa hv
        (by rw [hP]; rfl) hk hle (ih hnext)
  | derefShrBorrow hv hloan hPk hallow _ ih =>
      exact .derefShrBorrow hv hloan
        (by rw [hPk]; simp [List.append_assoc])
        hallow (ih hnext)
  | enterDeadMutBorrow hv hallow _ ih =>
      exact .enterDeadMutBorrow hv hallow (ih hnext)
  | enterDeadShrBorrow hv hallow _ ih =>
      exact .enterDeadShrBorrow hv hallow (ih hnext)
  | enterSharedLoan hv hk _ ih =>
      exact .enterSharedLoan hv hk (ih hnext)
  | enterVirtualMutLoan hv hallow _ ih =>
      exact .enterVirtualMutLoan hv hallow (ih hnext)
  | enterFakeMutLoan hv hallow _ ih =>
      exact .enterFakeMutLoan hv hallow (ih hnext)
  | enterVirtualBottom hv _ ih =>
      exact .enterVirtualBottom hv (ih hnext)
  | fieldFst hv hP _ ih =>
      exact .fieldFst hv (by rw [hP]; rfl) (ih hnext)
  | fieldSnd hv hP _ ih =>
      exact .fieldSnd hv (by rw [hP]; rfl) (ih hnext)

theorem Env.WellFormedAndLive.wellFormed_of_envRead
    {Γ : LftCtx} {Ω : Env} {ρ : BC.Path} {v : Value}
    (hwf : Env.WellFormedAndLive Γ Ω)
    (hread : EnvRead Ω ρ v) :
    v.WellFormed Γ := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨binding, hget, hvalue⟩ :=
        Option.map_eq_some_iff.mp hlook
      have hroot := hwf.bindingsWf binding
        (List.mem_of_getElem? hget)
      rw [hvalue] at hroot
      exact hroot.read hinner

theorem _root_.BorrowCheck.BC.SharedSubtype.access_usableMutLoan
    {Γ : LftCtx} {β : Option Lifetime} {τ_view σ τ : BC.Value}
    {P : BC.Projs} {k : BC.Capa} {Pi : BC.PathElems}
    (hΓ : LftCtxWellFormed Γ)
    (hnotDead : ¬ BC.LftDead Γ β)
    (hall : BC.Value.AllLive Γ σ)
    (hshared : BC.SharedSubtype Γ (.mutLoan β τ_view) σ)
    (hacc : BC.Access Γ σ P k τ Pi) :
    (P = [] ∧ τ = σ ∧ Pi = []) ∨
    ∃ (δ : Option Lifetime) (σ_inner : BC.Value)
      (Pi_inner : BC.PathElems),
      (σ = .shrLoan δ σ_inner ∨
        σ = .mutLoan δ σ_inner) ∧
      Pi = .loan :: Pi_inner ∧
      BC.Access Γ σ_inner P k τ Pi_inner ∧
      BC.SharedSubtype Γ (.mutLoan β τ_view) σ_inner := by
  cases hacc with
  | base hP hτ hPi =>
      exact Or.inl ⟨hP, hτ, hPi⟩
  | derefBox hv hP hPi hinner =>
      cases hshared with
      | mutLoanDeadLeft hsource htarget hdead hsub =>
          injection hsource with hβ hτ
          subst_vars
          exact (hnotDead hdead).elim
      | refl heq => simp_all
      | mutBorrow hsource htarget hge hcompat hsub => simp_all
      | shrBorrow hsource htarget hge hsub => simp_all
      | mutLoan hsource htarget hge hsub => simp_all
      | shrLoan hsource htarget hge hsub => simp_all
      | box hsource htarget hsub => simp_all
      | pair hsource htarget hleft hright => simp_all
      | bot hsource htarget hcompat => simp_all
      | mutBorrowDeadRight htarget hdead hcompat => simp_all
      | shrBorrowDeadRight htarget hdead hcompat => simp_all
      | shrLoanLeft hsource htarget hsub => simp_all
      | mutLoanRight hsource htarget hsub => simp_all
      | shrLoanDeadRight hsource htarget hdead hsub => simp_all
  | derefMutBorrow hv hP hPi hallow hinner =>
      cases hshared with
      | mutLoanDeadLeft hsource htarget hdead hsub =>
          injection hsource with hβ hτ
          subst_vars
          exact (hnotDead hdead).elim
      | mutBorrowDeadRight htarget hdead hcompat =>
          injection (htarget.symm.trans hv) with hα hτp hτc
          subst_vars
          exact (hΓ.not_live_of_dead hdead hall.1).elim
      | refl heq => simp_all
      | mutBorrow hsource htarget hge hcompat hsub => simp_all
      | shrBorrow hsource htarget hge hsub => simp_all
      | mutLoan hsource htarget hge hsub => simp_all
      | shrLoan hsource htarget hge hsub => simp_all
      | box hsource htarget hsub => simp_all
      | pair hsource htarget hleft hright => simp_all
      | bot hsource htarget hcompat => simp_all
      | shrBorrowDeadRight htarget hdead hcompat => simp_all
      | shrLoanLeft hsource htarget hsub => simp_all
      | mutLoanRight hsource htarget hsub => simp_all
      | shrLoanDeadRight hsource htarget hdead hsub => simp_all
  | derefSharedBorrow hv hP hPi hallow hinner =>
      cases hshared with
      | mutLoanDeadLeft hsource htarget hdead hsub =>
          injection hsource with hβ hτ
          subst_vars
          exact (hnotDead hdead).elim
      | shrBorrowDeadRight htarget hdead hcompat =>
          injection (htarget.symm.trans hv) with hα hτ
          subst_vars
          exact (hΓ.not_live_of_dead hdead hall.1).elim
      | refl heq => simp_all
      | mutBorrow hsource htarget hge hcompat hsub => simp_all
      | shrBorrow hsource htarget hge hsub => simp_all
      | mutLoan hsource htarget hge hsub => simp_all
      | shrLoan hsource htarget hge hsub => simp_all
      | box hsource htarget hsub => simp_all
      | pair hsource htarget hleft hright => simp_all
      | bot hsource htarget hcompat => simp_all
      | mutBorrowDeadRight htarget hdead hcompat => simp_all
      | shrLoanLeft hsource htarget hsub => simp_all
      | mutLoanRight hsource htarget hsub => simp_all
      | shrLoanDeadRight hsource htarget hdead hsub => simp_all
  | enterSharedLoan hv hk hP hPi hinner =>
      cases hshared with
      | shrLoanDeadRight hsource htarget hdead hsub =>
          have hPi' := hPi
          injection (htarget.symm.trans hv) with hδ hτ
          subst_vars
          exact Or.inr ⟨_, _, _, Or.inl rfl,
            hPi', hinner, hsub⟩
      | mutLoanDeadLeft hsource htarget hdead hsub =>
          injection hsource with hβ hτ
          subst_vars
          exact (hnotDead hdead).elim
      | refl heq => simp_all
      | mutBorrow hsource htarget hge hcompat hsub => simp_all
      | shrBorrow hsource htarget hge hsub => simp_all
      | mutLoan hsource htarget hge hsub => simp_all
      | shrLoan hsource htarget hge hsub => simp_all
      | box hsource htarget hsub => simp_all
      | pair hsource htarget hleft hright => simp_all
      | bot hsource htarget hcompat => simp_all
      | mutBorrowDeadRight htarget hdead hcompat => simp_all
      | shrBorrowDeadRight htarget hdead hcompat => simp_all
      | shrLoanLeft hsource htarget hsub => simp_all
      | mutLoanRight hsource htarget hsub => simp_all
  | enterMutableLoan hv hdead hallow hP hPi hinner =>
      cases hshared with
      | refl heq =>
          injection (heq.trans hv) with hβ hτ
          subst_vars
          exact (hnotDead hdead).elim
      | mutLoan hsource htarget hle hsub =>
          injection hsource with hβ hτ
          injection (htarget.symm.trans hv) with hδ hinner
          subst_vars
          exact (hnotDead (.leDead hdead hle)).elim
      | mutLoanDeadLeft hsource htarget hdead' hsub =>
          injection hsource with hβ hτ
          subst_vars
          exact (hnotDead hdead').elim
      | mutLoanRight hsource htarget hsub =>
          injection (htarget.symm.trans hv) with hδ hinner
          subst_vars
          exact Or.inr ⟨_, _, _, Or.inr rfl, rfl,
            hinner, hsub.mono (BC.Ctx.Le.kill_dead hdead)⟩
      | shrBorrow hsource htarget hge hsub => simp_all
      | mutBorrow hsource htarget hge hcompat hsub => simp_all
      | shrLoan hsource htarget hge hsub => simp_all
      | box hsource htarget hsub => simp_all
      | pair hsource htarget hleft hright => simp_all
      | bot hsource htarget hcompat => simp_all
      | mutBorrowDeadRight htarget hdead' hcompat => simp_all
      | shrBorrowDeadRight htarget hdead' hcompat => simp_all
      | shrLoanLeft hsource htarget hsub => simp_all
      | shrLoanDeadRight hsource htarget hdead' hsub => simp_all
  | fieldFst hv hP hPi hinner
  | fieldSnd hv hP hPi hinner =>
      cases hshared with
      | mutLoanDeadLeft hsource htarget hdead hsub =>
          injection hsource with hβ hτ
          subst_vars
          exact (hnotDead hdead).elim
      | refl heq => simp_all
      | mutBorrow hsource htarget hge hcompat hsub => simp_all
      | shrBorrow hsource htarget hge hsub => simp_all
      | mutLoan hsource htarget hge hsub => simp_all
      | shrLoan hsource htarget hge hsub => simp_all
      | box hsource htarget hsub => simp_all
      | pair hsource htarget hleft hright => simp_all
      | bot hsource htarget hcompat => simp_all
      | mutBorrowDeadRight htarget hdead hcompat => simp_all
      | shrBorrowDeadRight htarget hdead hcompat => simp_all
      | shrLoanLeft hsource htarget hsub => simp_all
      | mutLoanRight hsource htarget hsub => simp_all
      | shrLoanDeadRight hsource htarget hdead hsub => simp_all

theorem _root_.BorrowCheck.BC.SharedSubtype.access_usableMutLoan_base
    {Γ : LftCtx} {β : Option Lifetime} {τ_view σ τ : BC.Value}
    {P : BC.Projs} {k : BC.Capa} {Pi : BC.PathElems}
    (hΓ : LftCtxWellFormed Γ)
    (hnotDead : ¬ BC.LftDead Γ β)
    (hall : BC.Value.AllLive Γ σ)
    (hshared : BC.SharedSubtype Γ (.mutLoan β τ_view) σ)
    (hacc : BC.Access Γ σ P k τ Pi) :
    P = [] ∧ BC.SharedSubtype Γ (.mutLoan β τ_view) τ := by
  rcases hshared.access_usableMutLoan hΓ hnotDead hall hacc with
    ⟨hP, hτ, hPi⟩ |
      ⟨δ, σ_inner, Pi_inner, hσ, hPi,
        haccInner, hinner⟩
  · subst τ
    exact ⟨hP, hshared⟩
  · have hallInner : BC.Value.AllLive Γ σ_inner := by
      rcases hσ with hσ | hσ
      · rw [hσ] at hall
        exact hall.2
      · rw [hσ] at hall
        exact hall.2
    exact hinner.access_usableMutLoan_base
      hΓ hnotDead hallInner haccInner
termination_by sizeOf σ
decreasing_by
  rcases hσ with hσ | hσ
  · rw [hσ]
    simp
    omega
  · rw [hσ]
    simp
    omega

theorem _root_.BorrowCheck.BC.SharedSubtype.access_deref_backward
    {Γ : LftCtx} {source target out : BC.Value}
    {P : BC.Projs} {δ : Lifetime} {Pi : BC.PathElems}
    (hΓ : LftCtxWellFormed Γ)
    (hsub : BC.SharedSubtype Γ source target)
    (halSource : BC.Value.AllLive Γ source)
    (halTarget : BC.Value.AllLive Γ target)
    (hacc : BC.Access Γ target P (.deref δ) out Pi) :
    ∃ sourceOut sourcePi,
      BC.Access Γ source P (.deref δ) sourceOut sourcePi ∧
      BC.SharedSubtype Γ sourceOut out := by
  cases hacc with
  | base hP hout hPi =>
      subst hP
      subst hout
      subst hPi
      exact ⟨source, [], .base rfl rfl rfl, hsub⟩
  | derefBox htarget hP hPi hinner =>
      have haccWhole :
          BC.Access Γ target P (.deref δ) out Pi :=
        .derefBox htarget hP hPi hinner
      cases hsub with
      | refl heq =>
          subst_vars
          exact ⟨out, _, .derefBox rfl rfl rfl hinner,
            .refl rfl⟩
      | box hsource htarget' hsub =>
          injection (htarget'.symm.trans htarget) with hinnerEq
          subst_vars
          obtain ⟨sourceOut, sourcePi, hacc', hrel⟩ :=
            hsub.access_deref_backward hΓ halSource halTarget hinner
          exact ⟨sourceOut, .deref :: sourcePi,
            .derefBox rfl rfl rfl hacc', hrel⟩
      | mutLoanDeadLeft hsource htarget' hdead hsub =>
          subst_vars
          obtain ⟨sourceOut, sourcePi, hacc', hrel⟩ :=
            hsub.access_deref_backward hΓ
              halSource.2 halTarget haccWhole
          exact ⟨sourceOut, .loan :: sourcePi,
            .enterMutableLoan rfl hdead
              (Or.inr ⟨δ, rfl⟩) rfl rfl hacc',
            hrel⟩
      | shrLoanLeft hsource htarget' hsub =>
          subst_vars
          obtain ⟨sourceOut, sourcePi, hacc', hrel⟩ :=
            hsub.access_deref_backward hΓ
              halSource.2 halTarget haccWhole
          exact ⟨sourceOut, .loan :: sourcePi,
            .enterSharedLoan rfl (by simp) rfl rfl hacc',
            hrel⟩
      | mutBorrow hsource htarget' hle hcompat hsub => simp_all
      | shrBorrow hsource htarget' hle hsub => simp_all
      | mutLoan hsource htarget' hle hsub => simp_all
      | shrLoan hsource htarget' hle hsub => simp_all
      | pair hsource htarget' hleft hright => simp_all
      | bot hsource htarget' hcompat => simp_all
      | mutBorrowDeadRight htarget' hdead hcompat => simp_all
      | shrBorrowDeadRight htarget' hdead hcompat => simp_all
      | mutLoanRight hsource htarget' hsub => simp_all
      | shrLoanDeadRight hsource htarget' hdead hsub => simp_all
  | derefMutBorrow htarget hP hPi hallow hinner =>
      have haccWhole :
          BC.Access Γ target P (.deref δ) out Pi :=
        .derefMutBorrow htarget hP hPi hallow hinner
      cases hsub with
      | refl heq =>
          subst_vars
          exact ⟨out, _, .derefMutBorrow rfl rfl rfl
            hallow hinner, .refl rfl⟩
      | @mutBorrow _ _ _ αSource αTarget τ_p τ'_p τ_c τ'_c
          hsource htarget' hle hcompat hsub =>
          injection (htarget'.symm.trans htarget) with
            hβ hpromise hcurrent
          subst_vars
          cases αSource with
          | none =>
              exact (hΓ.not_le_none halTarget.1 hle).elim
          | some α =>
              obtain ⟨sourceOut, sourcePi, hacc', hrel⟩ :=
                hsub.access_deref_backward hΓ
                  halSource.2.2 halTarget.2.2 hinner
              have hallow' :
                  (BC.Capa.deref δ = .mut ∨
                    BC.Capa.deref δ = .immut ∨
                    BC.Capa.deref δ = .noShrDeref ∨
                    ∃ γ, BC.Capa.deref δ = .deref γ ∧
                      BC.LftLe Γ (some γ) (some α)) := by
                rcases hallow with hmut | himmut | hno |
                  ⟨γ, heq, hδ⟩
                · cases hmut
                · cases himmut
                · cases hno
                · injection heq
                  subst γ
                  exact Or.inr (Or.inr (Or.inr
                    ⟨δ, rfl, BC.LftLe.trans hδ hle⟩))
              exact ⟨sourceOut, .deref :: sourcePi,
                .derefMutBorrow rfl rfl rfl hallow' hacc',
                hrel⟩
      | mutLoanDeadLeft hsource htarget' hdead hsub =>
          subst_vars
          obtain ⟨sourceOut, sourcePi, hacc', hrel⟩ :=
            hsub.access_deref_backward hΓ
              halSource.2 halTarget haccWhole
          exact ⟨sourceOut, .loan :: sourcePi,
            .enterMutableLoan rfl hdead
              (Or.inr ⟨δ, rfl⟩) rfl rfl hacc',
            hrel⟩
      | shrLoanLeft hsource htarget' hsub =>
          subst_vars
          obtain ⟨sourceOut, sourcePi, hacc', hrel⟩ :=
            hsub.access_deref_backward hΓ
              halSource.2 halTarget haccWhole
          exact ⟨sourceOut, .loan :: sourcePi,
            .enterSharedLoan rfl (by simp) rfl rfl hacc',
            hrel⟩
      | mutBorrowDeadRight htarget' hdead hcompat =>
          injection (htarget'.symm.trans htarget) with hα hτp hτc
          subst_vars
          exact (hΓ.not_live_of_dead hdead halTarget.1).elim
      | shrBorrow hsource htarget' hle hsub => simp_all
      | mutLoan hsource htarget' hle hsub => simp_all
      | shrLoan hsource htarget' hle hsub => simp_all
      | box hsource htarget' hsub => simp_all
      | pair hsource htarget' hleft hright => simp_all
      | bot hsource htarget' hcompat => simp_all
      | shrBorrowDeadRight htarget' hdead hcompat => simp_all
      | mutLoanRight hsource htarget' hsub => simp_all
      | shrLoanDeadRight hsource htarget' hdead hsub => simp_all
  | derefSharedBorrow htarget hP hPi hallow hinner =>
      have haccWhole :
          BC.Access Γ target P (.deref δ) out Pi :=
        .derefSharedBorrow htarget hP hPi hallow hinner
      cases hsub with
      | refl heq =>
          subst_vars
          exact ⟨out, _, .derefSharedBorrow rfl rfl rfl
            hallow hinner, .refl rfl⟩
      | @shrBorrow _ _ _ αSource αTarget τ τ'
          hsource htarget' hle hsub =>
          injection (htarget'.symm.trans htarget) with hβ hcurrent
          subst_vars
          cases αSource with
          | none =>
              exact (hΓ.not_le_none halTarget.1 hle).elim
          | some α =>
              obtain ⟨sourceOut, sourcePi, hacc', hrel⟩ :=
                hsub.access_deref_backward hΓ
                  halSource.2 halTarget.2 hinner
              have hallow' :
                  (BC.Capa.deref δ = .immut ∨
                    ∃ γ, BC.Capa.deref δ = .deref γ ∧
                      BC.LftLe Γ (some γ) (some α)) := by
                rcases hallow with himmut | ⟨γ, heq, hδ⟩
                · cases himmut
                · injection heq
                  subst γ
                  exact Or.inr
                    ⟨δ, rfl, BC.LftLe.trans hδ hle⟩
              exact ⟨sourceOut, .deref :: sourcePi,
                .derefSharedBorrow rfl rfl rfl hallow' hacc',
                hrel⟩
      | mutLoanDeadLeft hsource htarget' hdead hsub =>
          subst_vars
          obtain ⟨sourceOut, sourcePi, hacc', hrel⟩ :=
            hsub.access_deref_backward hΓ
              halSource.2 halTarget haccWhole
          exact ⟨sourceOut, .loan :: sourcePi,
            .enterMutableLoan rfl hdead
              (Or.inr ⟨δ, rfl⟩) rfl rfl hacc',
            hrel⟩
      | shrLoanLeft hsource htarget' hsub =>
          subst_vars
          obtain ⟨sourceOut, sourcePi, hacc', hrel⟩ :=
            hsub.access_deref_backward hΓ
              halSource.2 halTarget haccWhole
          exact ⟨sourceOut, .loan :: sourcePi,
            .enterSharedLoan rfl (by simp) rfl rfl hacc',
            hrel⟩
      | shrBorrowDeadRight htarget' hdead hcompat =>
          injection (htarget'.symm.trans htarget) with hα hτ
          subst_vars
          exact (hΓ.not_live_of_dead hdead halTarget.1).elim
      | mutBorrow hsource htarget' hle hcompat hsub => simp_all
      | mutLoan hsource htarget' hle hsub => simp_all
      | shrLoan hsource htarget' hle hsub => simp_all
      | box hsource htarget' hsub => simp_all
      | pair hsource htarget' hleft hright => simp_all
      | bot hsource htarget' hcompat => simp_all
      | mutBorrowDeadRight htarget' hdead hcompat => simp_all
      | mutLoanRight hsource htarget' hsub => simp_all
      | shrLoanDeadRight hsource htarget' hdead hsub => simp_all
  | enterMutableLoan htarget hdead hallow hP hPi hinner =>
      have haccWhole :
          BC.Access Γ target P (.deref δ) out Pi :=
        .enterMutableLoan htarget hdead hallow hP hPi hinner
      cases hsub with
      | refl heq =>
          subst_vars
          exact ⟨out, _, .enterMutableLoan rfl hdead
            hallow rfl rfl hinner, .refl rfl⟩
      | mutLoan hsource htarget' hle hsub =>
          injection (htarget'.symm.trans htarget) with hβ hinnerEq
          subst_vars
          have hsourceDead : BC.LftDead Γ _ :=
            .leDead hdead hle
          obtain ⟨sourceOut, sourcePi, hacc', hrel⟩ :=
            hsub.access_deref_backward hΓ
              halSource.2 halTarget.2 hinner
          exact ⟨sourceOut, .loan :: sourcePi,
            .enterMutableLoan rfl hsourceDead
              (Or.inr ⟨δ, rfl⟩) rfl rfl hacc',
            hrel⟩
      | mutLoanRight hsource htarget' hsub =>
          injection (htarget'.symm.trans htarget) with hα hinnerEq
          subst_vars
          have hsubΓ :=
            hsub.mono (BC.Ctx.Le.kill_dead hdead)
          exact hsubΓ.access_deref_backward hΓ
            halSource halTarget.2 hinner
      | mutLoanDeadLeft hsource htarget' hdead' hsub =>
          subst_vars
          obtain ⟨sourceOut, sourcePi, hacc', hrel⟩ :=
            hsub.access_deref_backward hΓ
              halSource.2 halTarget haccWhole
          exact ⟨sourceOut, .loan :: sourcePi,
            .enterMutableLoan rfl hdead'
              (Or.inr ⟨δ, rfl⟩) rfl rfl hacc',
            hrel⟩
      | shrLoanLeft hsource htarget' hsub =>
          subst_vars
          obtain ⟨sourceOut, sourcePi, hacc', hrel⟩ :=
            hsub.access_deref_backward hΓ
              halSource.2 halTarget haccWhole
          exact ⟨sourceOut, .loan :: sourcePi,
            .enterSharedLoan rfl (by simp) rfl rfl hacc',
            hrel⟩
      | mutBorrow hsource htarget' hle hcompat hsub => simp_all
      | shrBorrow hsource htarget' hle hsub => simp_all
      | shrLoan hsource htarget' hle hsub => simp_all
      | box hsource htarget' hsub => simp_all
      | pair hsource htarget' hleft hright => simp_all
      | bot hsource htarget' hcompat => simp_all
      | mutBorrowDeadRight htarget' hdead' hcompat => simp_all
      | shrBorrowDeadRight htarget' hdead' hcompat => simp_all
      | shrLoanDeadRight hsource htarget' hdead' hsub => simp_all
  | enterSharedLoan htarget hk hP hPi hinner =>
      have haccWhole :
          BC.Access Γ target P (.deref δ) out Pi :=
        .enterSharedLoan htarget hk hP hPi hinner
      cases hsub with
      | refl heq =>
          subst_vars
          exact ⟨out, _, .enterSharedLoan rfl (by simp)
            rfl rfl hinner, .refl rfl⟩
      | shrLoan hsource htarget' hle hsub =>
          injection (htarget'.symm.trans htarget) with hβ hinnerEq
          subst_vars
          obtain ⟨sourceOut, sourcePi, hacc', hrel⟩ :=
            hsub.access_deref_backward hΓ
              halSource.2 halTarget.2 hinner
          exact ⟨sourceOut, .loan :: sourcePi,
            .enterSharedLoan rfl (by simp) rfl rfl hacc',
            hrel⟩
      | shrLoanDeadRight hsource htarget' hdead hsub =>
          injection (htarget'.symm.trans htarget) with hα hinnerEq
          subst_vars
          exact hsub.access_deref_backward hΓ
            halSource halTarget.2 hinner
      | mutLoanDeadLeft hsource htarget' hdead hsub =>
          subst_vars
          obtain ⟨sourceOut, sourcePi, hacc', hrel⟩ :=
            hsub.access_deref_backward hΓ
              halSource.2 halTarget haccWhole
          exact ⟨sourceOut, .loan :: sourcePi,
            .enterMutableLoan rfl hdead
              (Or.inr ⟨δ, rfl⟩) rfl rfl hacc',
            hrel⟩
      | shrLoanLeft hsource htarget' hsub =>
          subst_vars
          obtain ⟨sourceOut, sourcePi, hacc', hrel⟩ :=
            hsub.access_deref_backward hΓ
              halSource.2 halTarget haccWhole
          exact ⟨sourceOut, .loan :: sourcePi,
            .enterSharedLoan rfl (by simp) rfl rfl hacc',
            hrel⟩
      | mutBorrow hsource htarget' hle hcompat hsub => simp_all
      | shrBorrow hsource htarget' hle hsub => simp_all
      | mutLoan hsource htarget' hle hsub => simp_all
      | box hsource htarget' hsub => simp_all
      | pair hsource htarget' hleft hright => simp_all
      | bot hsource htarget' hcompat => simp_all
      | mutBorrowDeadRight htarget' hdead hcompat => simp_all
      | shrBorrowDeadRight htarget' hdead hcompat => simp_all
      | mutLoanRight hsource htarget' hsub => simp_all
  | fieldFst htarget hP hPi hinner =>
      have haccWhole :
          BC.Access Γ target P (.deref δ) out Pi :=
        .fieldFst htarget hP hPi hinner
      cases hsub with
      | refl heq =>
          subst_vars
          exact ⟨out, _, .fieldFst rfl rfl rfl hinner,
            .refl rfl⟩
      | pair hsource htarget' hleft hright =>
          injection (htarget'.symm.trans htarget) with
            hleftEq hrightEq
          subst_vars
          obtain ⟨sourceOut, sourcePi, hacc', hrel⟩ :=
            hleft.access_deref_backward hΓ
              halSource.1 halTarget.1 hinner
          exact ⟨sourceOut, .fst :: sourcePi,
            .fieldFst rfl rfl rfl hacc', hrel⟩
      | mutLoanDeadLeft hsource htarget' hdead hsub =>
          subst_vars
          obtain ⟨sourceOut, sourcePi, hacc', hrel⟩ :=
            hsub.access_deref_backward hΓ
              halSource.2 halTarget haccWhole
          exact ⟨sourceOut, .loan :: sourcePi,
            .enterMutableLoan rfl hdead
              (Or.inr ⟨δ, rfl⟩) rfl rfl hacc',
            hrel⟩
      | shrLoanLeft hsource htarget' hsub =>
          subst_vars
          obtain ⟨sourceOut, sourcePi, hacc', hrel⟩ :=
            hsub.access_deref_backward hΓ
              halSource.2 halTarget haccWhole
          exact ⟨sourceOut, .loan :: sourcePi,
            .enterSharedLoan rfl (by simp) rfl rfl hacc',
            hrel⟩
      | mutBorrow hsource htarget' hle hcompat hsub => simp_all
      | shrBorrow hsource htarget' hle hsub => simp_all
      | mutLoan hsource htarget' hle hsub => simp_all
      | shrLoan hsource htarget' hle hsub => simp_all
      | box hsource htarget' hsub => simp_all
      | bot hsource htarget' hcompat => simp_all
      | mutBorrowDeadRight htarget' hdead hcompat => simp_all
      | shrBorrowDeadRight htarget' hdead hcompat => simp_all
      | mutLoanRight hsource htarget' hsub => simp_all
      | shrLoanDeadRight hsource htarget' hdead hsub => simp_all
  | fieldSnd htarget hP hPi hinner =>
      have haccWhole :
          BC.Access Γ target P (.deref δ) out Pi :=
        .fieldSnd htarget hP hPi hinner
      cases hsub with
      | refl heq =>
          subst_vars
          exact ⟨out, _, .fieldSnd rfl rfl rfl hinner,
            .refl rfl⟩
      | pair hsource htarget' hleft hright =>
          injection (htarget'.symm.trans htarget) with
            hleftEq hrightEq
          subst_vars
          obtain ⟨sourceOut, sourcePi, hacc', hrel⟩ :=
            hright.access_deref_backward hΓ
              halSource.2 halTarget.2 hinner
          exact ⟨sourceOut, .snd :: sourcePi,
            .fieldSnd rfl rfl rfl hacc', hrel⟩
      | mutLoanDeadLeft hsource htarget' hdead hsub =>
          subst_vars
          obtain ⟨sourceOut, sourcePi, hacc', hrel⟩ :=
            hsub.access_deref_backward hΓ
              halSource.2 halTarget haccWhole
          exact ⟨sourceOut, .loan :: sourcePi,
            .enterMutableLoan rfl hdead
              (Or.inr ⟨δ, rfl⟩) rfl rfl hacc',
            hrel⟩
      | shrLoanLeft hsource htarget' hsub =>
          subst_vars
          obtain ⟨sourceOut, sourcePi, hacc', hrel⟩ :=
            hsub.access_deref_backward hΓ
              halSource.2 halTarget haccWhole
          exact ⟨sourceOut, .loan :: sourcePi,
            .enterSharedLoan rfl (by simp) rfl rfl hacc',
            hrel⟩
      | mutBorrow hsource htarget' hle hcompat hsub => simp_all
      | shrBorrow hsource htarget' hle hsub => simp_all
      | mutLoan hsource htarget' hle hsub => simp_all
      | shrLoan hsource htarget' hle hsub => simp_all
      | box hsource htarget' hsub => simp_all
      | bot hsource htarget' hcompat => simp_all
      | mutBorrowDeadRight htarget' hdead hcompat => simp_all
      | shrBorrowDeadRight htarget' hdead hcompat => simp_all
      | mutLoanRight hsource htarget' hsub => simp_all
      | shrLoanDeadRight hsource htarget' hdead hsub => simp_all
termination_by sizeOf source + sizeOf target
decreasing_by
  all_goals remove_invImage_assumptions
  all_goals subst_vars
  all_goals simp_all
  all_goals omega

theorem _root_.BorrowCheck.BC.SharedSubtype.usableMutLoan_not_liveShrBorrow
    {Γ : LftCtx} {α : Option Lifetime} {β : Lifetime}
    {τ σ : BC.Value}
    (hΓ : LftCtxWellFormed Γ)
    (hnotDead : ¬ BC.LftDead Γ α)
    (hβlive : BC.LftLive Γ β)
    (h : BC.SharedSubtype Γ (.mutLoan α τ) (.shrBorrow β σ)) :
    False := by
  cases h with
  | mutLoanDeadLeft hsource htarget hdead hinner =>
      injection hsource
      subst_vars
      exact hnotDead hdead
  | shrBorrowDeadRight htarget hdead hcompat =>
      injection htarget
      subst_vars
      exact (hΓ.not_live_of_dead hdead hβlive).elim
  | refl | mutBorrow | shrBorrow | mutLoan | shrLoan | box | pair | bot |
      mutBorrowDeadRight | shrLoanLeft | mutLoanRight |
      shrLoanDeadRight =>
      simp_all

theorem _root_.BorrowCheck.BC.SharedSubtype.usableMutLoan_not_liveShrLoan
    {Γ : LftCtx} {α : Option Lifetime} {β : Lifetime}
    {τ σ : BC.Value}
    (hΓ : LftCtxWellFormed Γ)
    (hnotDead : ¬ BC.LftDead Γ α)
    (hβlive : BC.LftLive Γ β)
    (h : BC.SharedSubtype Γ (.mutLoan α τ) (.shrLoan β σ)) :
    False := by
  cases h with
  | mutLoanDeadLeft hsource htarget hdead hinner =>
      injection hsource
      subst_vars
      exact hnotDead hdead
  | shrLoanDeadRight hsource htarget hdead hinner =>
      injection htarget
      subst_vars
      exact (hΓ.not_live_of_dead hdead hβlive).elim
  | refl | mutBorrow | shrBorrow | mutLoan | shrLoan | box | pair | bot |
      mutBorrowDeadRight | shrBorrowDeadRight | shrLoanLeft |
      mutLoanRight =>
      simp_all


theorem Env.WellFormedAndLive.sharedSubtype_refl {Γ : LftCtx} {Ω : Env}
    {ρ : BC.Path} {v : Value} {τ : BC.Value}
    (hwf : Env.WellFormedAndLive Γ Ω)
    (hread : EnvRead Ω ρ v) (hto : ToBC v τ) :
    SharedSubtypeVT Γ v τ := by
  rw [← hto.toBC_eq]
  cases hread with
  | base hlook hinner =>
      obtain ⟨p, hp, hvalue⟩ :=
        Option.map_eq_some_iff.mp hlook
      have hroot := hwf.bindingsWf p
        (List.mem_of_getElem? hp)
      rw [hvalue] at hroot
      exact (hroot.read hinner).shared_toBC

set_option maxHeartbeats 3000000 in
theorem placeEval_shared_subtype {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive Γ Ω)
    {σ : BC.Value} {P : BC.Projs} {k : BC.Capa} {k' : Capa}
    {τ : BC.Value} {Pi : BC.PathElems}
    (hacc : BC.Access Γ σ P k τ Pi) (hcap : Capa.Sim k k') (v : Value)
    (hrel : SharedSubtypeVT Γ v σ)
    (P₀ : BC.Projs) (hP₀ : P = P₀)
    (σ₀ : BC.Value) (hσ₀ : σ = σ₀) :
    ∀ (pre ρ : BC.Path),
      Value.AllLive Γ v → BC.Value.AllLive Γ σ → EnvRead Ω ρ v →
    ∃ v_a π',
      PlaceEval Γ Ω pre v P k' v_a π' ∧
      SharedSubtypeVT Γ v_a τ ∧ Value.AllLive Γ v_a := by
  induction hsize : sizeOf σ₀ using Nat.strong_induction_on
      generalizing Γ σ P k τ Pi v P₀ σ₀ with
  | h n decr => {
  subst n
  intro pre ρ hal halσ hread
  subst P
  have hwhole := hrel
  induction hrel generalizing τ Pi pre ρ P₀ with
  | @lit _ _ _ lv hv hσ =>
      subst_vars
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl,
            SharedSubtypeVT.lit rfl rfl, hal⟩
      | _ =>
          clear decr
          simp_all [BC.Literal.Val.toType]
  | @pair _ _ _ v₁ v₂ τ₁ τ₂ hv hσ h₁ h₂ _ _ =>
      subst hv
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl,
            .pair rfl rfl h₁ h₂, hal⟩
      | fieldFst hv hP hPi hinner =>
          injection hv with e₁ e₂
          subst e₁; subst e₂; subst hP; subst hPi
          obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
            decr (sizeOf τ₁) (by simp; omega)
              hwf hinner hcap v₁ h₁ _ rfl τ₁ rfl rfl
              (pre ++ [BC.PathElem.fst]) _
              hal.1 halσ.1
              (hread.append
                (Read.fieldFst rfl rfl (Read.base rfl rfl)))
          exact ⟨v_a, π', PlaceEval.fieldFst rfl rfl hpe, hrel, hal_a⟩
      | fieldSnd hv hP hPi hinner =>
          injection hv with e₁ e₂
          subst e₁; subst e₂; subst hP; subst hPi
          obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
            decr (sizeOf τ₂) (by simp; omega)
              hwf hinner hcap v₂ h₂ _ rfl τ₂ rfl rfl
              (pre ++ [BC.PathElem.snd]) _
              hal.2 halσ.2
              (hread.append
                (Read.fieldSnd rfl rfl (Read.base rfl rfl)))
          exact ⟨v_a, π', PlaceEval.fieldSnd rfl rfl hpe, hrel, hal_a⟩
      | _ =>
          clear decr
          simp_all
  | @mutBorrow _ _ _ ℓ α₀ α β τ_p τ'_p τ'_c v_c
      hv hσ hge hc hcur _ =>
      subst hv
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl,
            .mutBorrow rfl rfl hge hc hcur, hal⟩
      | derefMutBorrow hv hP hPi hallow hinner =>
          injection hv with e₁ e₂ e₃
          subst e₁; subst e₂; subst e₃; subst hP; subst hPi
          obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
            decr (sizeOf τ'_c) (by simp; omega)
              hwf hinner hcap v_c hcur _ rfl τ'_c rfl rfl
              (pre ++ [BC.PathElem.deref]) _
              hal.2.2.2 halσ.2.2
              (hread.append
                (Read.derefMutBorrow rfl rfl (Read.base rfl rfl)))
          cases hcap with
          | immut hk hk' =>
              subst k; subst k'
              exact ⟨v_a, π', PlaceEval.derefMutBorrow rfl rfl
                (Or.inr (Or.inl rfl)) hpe, hrel, hal_a⟩
          | deref γ hk hk' =>
              subst k; subst k'
              rcases hallow with h | h | h | ⟨γ', hk, hleγ⟩
              · contradiction
              · contradiction
              · contradiction
              · injection hk with e
                subst e
                exact ⟨v_a, π',
                  PlaceEval.derefMutBorrowDerefCapa rfl rfl rfl
                    (BC.LftLe.trans hleγ hge) hpe,
                  hrel, hal_a⟩
      | _ =>
          clear decr
          simp_all
  | @shrBorrow _ _ _ ℓ P_b α₀ τ₀ α β τ_b τ'
      hv hσ hge hshared =>
      subst hv
      subst hσ
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl,
            .shrBorrow rfl rfl hge hshared, hal⟩
      | @derefSharedBorrow source target innerTy lifetime
          ps P_inner psout Pi_inner cap
          hv hP hPi hallow hacc_inner =>
          injection hv with e₁ e₂
          subst e₁; subst e₂
          obtain ⟨π_l, π_prefix, γ, v_l, v_prefix,
              hloan, hdisjoint, hα₀γ, hpePrefix, hprefixRel⟩ :=
            hwf.sbToSl hread
          obtain ⟨ρ_a, hreal⟩ := hpePrefix.envRead_output
            (hloan.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
          have hprefixWf := hwf.wellFormed_of_envRead hreal
          have hprefixRel' : SharedSubtypeVT _ v_prefix τ' :=
            SharedSubtypeVT.trans hprefixWf hprefixRel hshared
          obtain ⟨v_a, π_out, hpe', hrel, hal_a⟩ :=
            decr (sizeOf τ') (by rw [← hσ₀]; simp; omega)
              hwf hacc_inner hcap v_prefix hprefixRel'
              P_inner rfl τ' rfl rfl
              π_prefix ρ_a
              (hwf.allLive_read hreal) halσ.2 hreal
          obtain ⟨hallow', hpePrefix'⟩ :
              (k' = .immut ∨
                ∃ δ, k' = .deref δ ∧ BC.LftLe _ δ α₀) ∧
              PlaceEval _ Ω (π_l ++ [BC.PathElem.loan])
                v_l P_b k' v_prefix π_prefix := by
            cases hcap with
            | immut hk hk' =>
                subst k; subst k'
                exact ⟨Or.inl rfl, hpePrefix.deref_to_immut⟩
            | deref δ hk hk' =>
                subst k; subst k'
                rcases hallow with h | ⟨δ', hk, hleδ⟩
                · contradiction
                · injection hk with e
                  subst e
                  exact ⟨Or.inr ⟨δ, rfl,
                    BC.LftLe.trans hleδ hge⟩,
                    hpePrefix.deref_mono
                      (BC.LftLe.trans hleδ hge)⟩
          rw [hP]
          exact ⟨v_a, π_out,
            PlaceEval.derefShrBorrow rfl hloan rfl hallow'
              (hpePrefix'.then hpe'),
            hrel, hal_a⟩
      | _ =>
          clear decr
          subst σ₀
          simp_all
  | @shrLoan _ _ _ ℓ α β v_inner τ' hv hσ hle hinner _ =>
      subst hv
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl,
            .shrLoan rfl rfl hle hinner, hal⟩
      | enterSharedLoan hv hk hP hPi hacc_inner =>
          injection hv with e₁ e₂
          subst e₁; subst e₂; subst hP; subst hPi
          obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
            decr (sizeOf τ') (by simp; omega)
              hwf hacc_inner hcap v_inner hinner _ rfl τ' rfl rfl
              (pre ++ [BC.PathElem.loan]) _
              hal.2 halσ.2
              (hread.append
                (Read.shrLoan rfl rfl (Read.base rfl rfl)))
          have hk' : k' ≠ .mut := by
            intro hk
            cases hcap with
            | immut h₁ h₂ => simp [h₂] at hk
            | deref δ h₁ h₂ => simp [h₂] at hk
          exact ⟨v_a, π', PlaceEval.enterSharedLoan rfl hk' hpe,
            hrel, hal_a⟩
      | _ =>
          clear decr
          simp_all
  | @box _ _ _ v_inner τ' hv hσ hinner _ =>
      subst hv
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl, .box rfl rfl hinner, hal⟩
      | derefBox hv hP hPi hacc_inner =>
          injection hv with e
          subst e; subst hP; subst hPi
          obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
            decr (sizeOf τ') (by simp)
              hwf hacc_inner hcap v_inner hinner _ rfl τ' rfl rfl
              (pre ++ [BC.PathElem.deref]) _
              hal halσ
              (hread.append
                (Read.derefBox rfl rfl (Read.base rfl rfl)))
          exact ⟨v_a, π', PlaceEval.derefBox rfl rfl hpe, hrel, hal_a⟩
      | _ =>
          clear decr
          simp_all
  | botEnter hv hinner ih =>
      subst hv
      obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
        ih hwf _ hσ₀
          (pre ++ [BC.PathElem.bot]) _ hal halσ
          (hread.append
            (Read.bot rfl rfl (Read.base rfl rfl))) hacc hinner
      exact ⟨v_a, π', PlaceEval.enterVirtualBottom rfl hpe, hrel, hal_a⟩
  | shrLoanLeft hv hinner ih =>
      subst hv
      obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
        ih hwf _ hσ₀
          (pre ++ [BC.PathElem.loan]) _ hal.2 halσ
          (hread.append
            (Read.shrLoan rfl rfl (Read.base rfl rfl))) hacc hinner
      have hk' : k' ≠ .mut := by
        intro hk
        cases hcap with
        | immut h₁ h₂ => simp [h₂] at hk
        | deref δ h₁ h₂ => simp [h₂] at hk
      exact ⟨v_a, π', PlaceEval.enterSharedLoan rfl hk' hpe,
        hrel, hal_a⟩
  | virtualMutLoanSkip hv hinner ih =>
      subst hv
      obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
        ih hwf _ hσ₀
          (pre ++ [BC.PathElem.loan]) _
          hal.2.2.1 halσ
          (hread.append
            (Read.virtualMutLoan rfl rfl (Read.base rfl rfl)))
          hacc hinner
      have hallow' : k' = .immut ∨ ∃ δ, k' = .deref δ := by
        cases hcap with
        | immut hk hk' => exact Or.inl hk'
        | deref δ hk hk' => exact Or.inr ⟨δ, hk'⟩
      exact ⟨v_a, π', PlaceEval.enterVirtualMutLoan rfl hallow' hpe,
        hrel, hal_a⟩
  | @shrLoanDeadRight _ v_inner _ α τ' hσ hd hinner ih =>
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl,
            .shrLoanDeadRight rfl hd hinner, hal⟩
      | enterSharedLoan hv hk hP hPi hacc_inner =>
          injection hv with e₁ e₂
          subst e₁; subst e₂; subst hP; subst hPi
          exact decr (sizeOf τ') (by simp; omega)
            hwf hacc_inner hcap v_inner hinner P₀ rfl τ' rfl rfl
            pre ρ hal halσ.2 hread
      | _ =>
          clear decr
          simp_all
  | deadMutBorrow hv hσ hge hp hshared =>
      subst hv
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP
          subst hτ
          subst hPi
          exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
      | derefMutBorrow hv hP hPi hallow hinner =>
          injection hv with hα hτp hτc
          subst_vars
          have hsourceWf := hwf.wellFormed_of_envRead hread
          have hnone :=
            hsourceWf.deadMutBorrow_lifetime_eq_none
              hwf.lftWf hal
          subst hnone
          exact (hwf.lftWf.not_le_none halσ.1 hge).elim
      | _ =>
          clear decr
          simp_all
  | deadShrBorrow hv hσ hge hshared =>
      subst hv
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP
          subst hτ
          subst hPi
          exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
      | derefSharedBorrow hv hP hPi hallow hinner =>
          injection hv with hα hτ
          subst_vars
          have hsourceWf := hwf.wellFormed_of_envRead hread
          have hnone :=
            hsourceWf.deadShrBorrow_lifetime_eq_none
              hwf.lftWf hal
          subst hnone
          exact (hwf.lftWf.not_le_none halσ.1 hge).elim
      | _ =>
          clear decr
          simp_all
  | mutLoan hv hle hmem hshared =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        (UsableSharedLifetime.not_dead hwf.lftWf
          ⟨_, hal.1, hle⟩)
      obtain ⟨hP, hfinal⟩ :=
        hshared.access_usableMutLoan_base
          hwf.lftWf hnotDead halσ hacc
      subst P₀
      exact ⟨_, pre, .base rfl rfl,
        .mutLoan rfl hle hmem hfinal, hal⟩
  | virtualMutLoan hv hle hmem hshared =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        (UsableSharedLifetime.not_dead hwf.lftWf
          ⟨_, hal.1, hle⟩)
      obtain ⟨hP, hfinal⟩ :=
        hshared.access_usableMutLoan_base
          hwf.lftWf hnotDead halσ hacc
      subst P₀
      exact ⟨_, pre, .base rfl rfl,
        .virtualMutLoan rfl hle hmem hfinal, hal⟩
  | fakeMutLoan hv hσ hle hinner ih =>
      rename_i α₀ β v_inner τ_inner
      subst hv
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP
          subst hτ
          subst hPi
          exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
      | @enterMutableLoan source targetValue targetInner
          targetLifetime ps P ps' targetPi capa
          hv hdead hallow hP hPi haccInner =>
          subst hP
          subst hPi
          injection hv
          subst_vars
          have hallow' :
              k' = .immut ∨ ∃ β, k' = .deref β := by
            cases hcap with
            | immut hk hk' =>
                exact Or.inl hk'
            | deref δ hk hk' =>
                exact Or.inr ⟨δ, hk'⟩
          have hreadInner :
              EnvRead Ω (ρ ++ [BC.PathElem.loan]) v_inner :=
            hread.append
              (Read.fakeMutLoan rfl rfl (Read.base rfl rfl))
          obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
            decr (sizeOf targetInner) (by simp; omega)
              hwf haccInner hcap v_inner hinner
              P₀ rfl targetInner rfl rfl
              (pre ++ [BC.PathElem.loan])
              (ρ ++ [BC.PathElem.loan])
              hal.2 halσ.2 hreadInner
          exact ⟨v_a, π',
            .enterFakeMutLoan rfl hallow' hpe,
            hrel, hal_a⟩
      | _ =>
          clear decr
          simp_all
  | botBot hv hσ hcompat =>
      subst hv
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP
          subst hτ
          subst hPi
          exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
      | enterMutableLoan hv hdead hallow hP hPi haccInner =>
          simp at hv
      | _ =>
          clear decr
          simp_all
  | bot hσ hcompat =>
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP
          subst hτ
          subst hPi
          exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
      | _ =>
          clear decr
          simp_all
  | mutLoanRight hσ hinner ih =>
      rename_i sourceValue α τ_inner
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP
          subst hτ
          subst hPi
          exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
      | @enterMutableLoan source targetValue targetInner
          targetLifetime ps P ps' targetPi capa
          hv hdead hallow hP hPi haccInner =>
          subst hP
          subst hPi
          injection hv
          subst_vars
          have hinnerΓ :=
            hinner.mono (BC.Ctx.Le.kill_dead hdead)
          exact decr (sizeOf targetInner) (by simp; omega)
            hwf haccInner hcap _ hinnerΓ
            P₀ rfl targetInner rfl rfl pre ρ
            hal halσ.2 hread
      | _ =>
          clear decr
          simp_all
  | mutBorrowDeadRight hσ hd hcompat =>
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP
          subst hτ
          subst hPi
          exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
      | derefMutBorrow hv hP hPi hallow hinner =>
          injection hv with hα hτp hτc
          subst_vars
          exact (hwf.lftWf.not_live_of_dead hd halσ.1).elim
      | _ =>
          clear decr
          simp_all
  | shrBorrowDeadRight hσ hd hcompat =>
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP
          subst hτ
          subst hPi
          exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
      | derefSharedBorrow hv hP hPi hallow hinner =>
          injection hv with hα hτ
          subst_vars
          exact (hwf.lftWf.not_live_of_dead hd halσ.1).elim
      | _ =>
          clear decr
          simp_all
  | deadMutBorrowSkip hv hinner ih =>
      subst hv
      obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
        ih hwf _ hσ₀
          (pre ++ [BC.PathElem.bot]) _
          hal.2.2.2 halσ
          (hread.append
            (Read.deadMutBorrow rfl rfl (Read.base rfl rfl)))
          hacc hinner
      have hallow : k' = .immut ∨ ∃ δ, k' = .deref δ := by
        cases hcap with
        | immut hk hk' => exact Or.inl hk'
        | deref δ hk hk' => exact Or.inr ⟨δ, hk'⟩
      exact ⟨v_a, π', .enterDeadMutBorrow rfl hallow hpe,
        hrel, hal_a⟩
  | deadShrBorrowSkip hv hinner ih =>
      subst hv
      obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
        ih hwf _ hσ₀
          (pre ++ [BC.PathElem.bot]) _
          hal.2.2 halσ
          (hread.append
            (Read.deadShrBorrow rfl rfl (Read.base rfl rfl)))
          hacc hinner
      have hallow : k' = .immut ∨ ∃ δ, k' = .deref δ := by
        cases hcap with
        | immut hk hk' => exact Or.inl hk'
        | deref δ hk hk' => exact Or.inr ⟨δ, hk'⟩
      exact ⟨v_a, π', .enterDeadShrBorrow rfl hallow hpe,
        hrel, hal_a⟩
  | fakeMutLoanSkip hv hinner ih =>
      subst hv
      obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
        ih hwf _ hσ₀
          (pre ++ [BC.PathElem.loan]) _
          hal.2 halσ
          (hread.append
            (Read.fakeMutLoan rfl rfl (Read.base rfl rfl)))
          hacc hinner
      have hallow : k' = .immut ∨ ∃ δ, k' = .deref δ := by
        cases hcap with
        | immut hk hk' => exact Or.inl hk'
        | deref δ hk hk' => exact Or.inr ⟨δ, hk'⟩
      exact ⟨v_a, π', .enterFakeMutLoan rfl hallow hpe,
        hrel, hal_a⟩
  }

theorem placeEval_shared {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive Γ Ω)
    {σ : BC.Value} {P : BC.Projs} {k : BC.Capa} {τ : BC.Value} {Pi : BC.PathElems}
    (hacc : BC.Access Γ σ P k τ Pi) (v : Value)
    (P₀ : BC.Projs) (_hP₀ : P = P₀) (τ₀ : BC.Value) (_hτ₀ : τ = τ₀) :
    k = .immut → ∀ (pre ρ : BC.Path), ToBC v σ →
      Value.AllLive Γ v → EnvRead Ω ρ v →
    ∃ v_a π',
      PlaceEval Γ Ω pre v P .immut v_a π' ∧
      SharedSubtypeVT Γ v_a τ ∧ Value.AllLive Γ v_a := by
  intro hk pre ρ hto hal hread
  subst k
  exact placeEval_shared_subtype hwf hacc (.immut rfl rfl) v
    (hwf.sharedSubtype_refl hread hto)
    _ rfl _ rfl pre ρ hal
    (toBC_allLive hal hto) hread

theorem access_shared {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Value} {π : BC.Path}
    (hwf : Env.WellFormedAndLive Γ Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut τ π) :
    ∃ v π' ρ',
      Place Γ Ω p .immut v π' ∧ SharedSubtypeVT Γ v τ ∧
      EnvRead Ω ρ' v ∧ Value.AllLive Γ v := by
  cases hacc with
  | base hfind hlook hacc hpath =>
      obtain ⟨i_l, v_bind, hf_l, hl_l, hto_eq⟩ := Ω.toBC_resolve hfind hlook
      obtain ⟨pr, hpr, hpr2⟩ := Option.map_eq_some_iff.mp hl_l
      have hal : Value.AllLive Γ v_bind :=
        hpr2 ▸ hwf.allLive pr (List.mem_of_getElem? hpr)
      have hto : ToBC v_bind _ := ToBC.total v_bind
      rw [hto_eq] at hto
      have hread : EnvRead Ω ⟨i_l, []⟩ v_bind :=
        EnvRead.base hl_l (Read.base rfl rfl)
      obtain ⟨v, π', hpe, hrel, hal_v⟩ :=
        placeEval_shared hwf hacc v_bind _ rfl _ rfl rfl
          ⟨i_l, []⟩ ⟨i_l, []⟩ hto hal hread
      obtain ⟨ρ', hread'⟩ := hpe.envRead_output hread
      exact ⟨v, π', ρ', Place.base hf_l hl_l hpe, hrel, hread', hal_v⟩

theorem PlaceEval.then_empty {Ω : Env} {π π' π'' : BC.Path}
    {v v' out : Value} {P : Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k v' π')
    (hnext : PlaceEval Γ Ω π' v' [] k out π'') :
    PlaceEval Γ Ω π v P k out π'' := by
  induction h with
  | base hP hv =>
      subst hP; subst hv
      exact hnext
  | derefBox hv hP _ ih =>
      exact PlaceEval.derefBox hv hP (ih hnext)
  | derefMutBorrow hv hP hallow _ ih =>
      exact PlaceEval.derefMutBorrow hv hP hallow (ih hnext)
  | derefMutBorrowDerefCapa hv hP hk hle _ ih =>
      exact PlaceEval.derefMutBorrowDerefCapa hv hP hk hle (ih hnext)
  | derefShrBorrow hv hread hPk hallow _ ih =>
      exact PlaceEval.derefShrBorrow hv hread hPk hallow (ih hnext)
  | enterDeadMutBorrow hv hallow _ ih =>
      exact PlaceEval.enterDeadMutBorrow hv hallow (ih hnext)
  | enterDeadShrBorrow hv hallow _ ih =>
      exact PlaceEval.enterDeadShrBorrow hv hallow (ih hnext)
  | enterSharedLoan hv hk _ ih =>
      exact PlaceEval.enterSharedLoan hv hk (ih hnext)
  | enterVirtualMutLoan hv hallow _ ih =>
      exact PlaceEval.enterVirtualMutLoan hv hallow (ih hnext)
  | enterFakeMutLoan hv hallow _ ih =>
      exact PlaceEval.enterFakeMutLoan hv hallow (ih hnext)
  | enterVirtualBottom hv _ ih =>
      exact PlaceEval.enterVirtualBottom hv (ih hnext)
  | fieldFst hv hP _ ih =>
      exact PlaceEval.fieldFst hv hP (ih hnext)
  | fieldSnd hv hP _ ih =>
      exact PlaceEval.fieldSnd hv hP (ih hnext)

theorem PlaceEval.enter_output_sharedLoan {Ω : Env} {π π' : BC.Path}
    {v v_l : Value} {P : Projs} {ℓ : LoanId} {α : Option Lifetime}
    (h : PlaceEval Γ Ω π v P .immut (.shrLoan ℓ α v_l) π') :
    PlaceEval Γ Ω π v P .immut v_l (π' ++ [BC.PathElem.loan]) :=
  h.then_empty (PlaceEval.enterSharedLoan rfl (by decide) (PlaceEval.base rfl rfl))

theorem Place.enter_output_sharedLoan {Ω : Env} {p : BC.Place} {π : BC.Path}
    {v_l : Value} {ℓ : LoanId} {α : Option Lifetime}
    (h : Place Γ Ω p .immut (.shrLoan ℓ α v_l) π) :
    Place Γ Ω p .immut v_l (π ++ [BC.PathElem.loan]) := by
  cases h with
  | base hfind hlook hpe =>
      exact Place.base hfind hlook hpe.enter_output_sharedLoan

theorem Place.enter_output_virtualBottom {Ω : Env} {p : BC.Place} {π : BC.Path}
    {v : Value} {τ : BC.Value}
    (h : Place Γ Ω p .immut (.bot (some v) τ) π) :
    Place Γ Ω p .immut v (π ++ [BC.PathElem.bot]) := by
  cases h with
  | base hfind hlook hpe =>
      exact Place.base hfind hlook
        (hpe.then_empty
          (PlaceEval.enterVirtualBottom rfl (PlaceEval.base rfl rfl)))

theorem Place.enter_output_virtualMutLoan {Ω : Env} {p : BC.Place} {π : BC.Path}
    {v : Value} {α_s α : Lifetime} {τ_f : BC.Value}
    {τ_s : List BC.Value}
    (h : Place Γ Ω p .immut (.virtualMutLoan α_s α v τ_f τ_s) π) :
    Place Γ Ω p .immut v (π ++ [BC.PathElem.loan]) := by
  cases h with
  | base hfind hlook hpe =>
      exact Place.base hfind hlook
        (hpe.then_empty
          (PlaceEval.enterVirtualMutLoan rfl
            (Or.inl rfl) (PlaceEval.base rfl rfl)))

theorem Place.enter_output_deadMutBorrow {Ω : Env} {p : BC.Place}
    {π : BC.Path} {v : Value} {α : Option Lifetime}
    {τ_p τ_c : BC.Value}
    (h : Place Γ Ω p .immut
      (.deadMutBorrow α τ_p τ_c (some v)) π) :
    Place Γ Ω p .immut v (π ++ [BC.PathElem.bot]) := by
  cases h with
  | base hfind hlook hpe =>
      exact Place.base hfind hlook
        (hpe.then_empty
          (PlaceEval.enterDeadMutBorrow rfl
            (Or.inl rfl) (PlaceEval.base rfl rfl)))

theorem Place.enter_output_deadShrBorrow {Ω : Env} {p : BC.Place}
    {π : BC.Path} {v : Value} {α : Option Lifetime} {τ : BC.Value}
    (h : Place Γ Ω p .immut
      (.deadShrBorrow α τ (some v)) π) :
    Place Γ Ω p .immut v (π ++ [BC.PathElem.bot]) := by
  cases h with
  | base hfind hlook hpe =>
      exact Place.base hfind hlook
        (hpe.then_empty
          (PlaceEval.enterDeadShrBorrow rfl
            (Or.inl rfl) (PlaceEval.base rfl rfl)))

theorem Place.enter_output_fakeMutLoan {Ω : Env} {p : BC.Place}
    {π : BC.Path} {v : Value} {α : Option Lifetime}
    (h : Place Γ Ω p .immut (.fakeMutLoan α v) π) :
    Place Γ Ω p .immut v (π ++ [BC.PathElem.loan]) := by
  cases h with
  | base hfind hlook hpe =>
      exact Place.base hfind hlook
        (hpe.then_empty
          (PlaceEval.enterFakeMutLoan rfl
            (Or.inl rfl) (PlaceEval.base rfl rfl)))

theorem Place.envRead {Ω : Env} {p : BC.Place} {k : Capa}
    {v : Value} {π : BC.Path}
    (h : Place Γ Ω p k v π) :
    ∃ ρ, EnvRead Ω ρ v := by
  cases h with
  | @base i v₀ hfind hlook hpe =>
      exact hpe.envRead_output
        (EnvRead.base (π := ⟨i, []⟩) hlook (Read.base rfl rfl))


theorem Place.normalize_sharedBorrow {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {v : Value} {π : BC.Path} {β : Lifetime} {τ : BC.Value}
    (hwf : Env.WellFormedAndLive Γ Ω)
    (hpl : Place Γ Ω p .immut v π)
    (hrel : SharedSubtypeVT Γ v (.shrBorrow β τ))
    (hal : Value.AllLive Γ v) (hβlive : BC.LftLive Γ β) :
    ∃ ℓ P α₀ τ₀ α τ_b π_b ρ_b π_l π_a γ v_l v_a,
      Place Γ Ω p .immut (.shrBorrow ℓ P α₀ τ₀ α τ_b) π_b ∧
      BC.SharedSubtype Γ τ₀ τ ∧
      BC.LftGe Γ (some α₀) (some β) ∧
      EnvRead Ω ρ_b (.shrBorrow ℓ P α₀ τ₀ α τ_b) ∧
      EnvRead Ω π_l (.shrLoan ℓ γ v_l) ∧
      BC.Path.Disjoint π_l ρ_b ∧ BC.LftGe Γ γ β ∧
      PlaceEval Γ Ω (π_l ++ [BC.PathElem.loan])
        v_l P (.deref β) v_a π_a ∧
      SharedSubtypeVT Γ v_a τ := by
  generalize htarget : BC.Value.shrBorrow β τ = target at hrel
  induction hrel generalizing p π with
  | @shrBorrow _ _ _ ℓ P α₀ τ₀ α targetα τ_b τ'
      hv hτ hge hinner =>
      subst hv
      injection (htarget.trans hτ)
      subst_vars
      obtain ⟨ρ_b, hread_b⟩ := hpl.envRead
      obtain ⟨π_l, π_a, γ, v_l, v_a, hEl, hdisjoint,
          hα₀γ, hpe, hrel_a⟩ := hwf.sbToSl hread_b
      obtain ⟨ρ_a, hread_a⟩ := hpe.envRead_output
        (hEl.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
      have hrel_a' :=
        SharedSubtypeVT.trans (hwf.wellFormed_of_envRead hread_a)
          hrel_a hinner
      exact ⟨ℓ, P, α₀, τ₀, α, τ_b, π, ρ_b, π_l, π_a,
        γ, v_l, v_a, hpl, hinner, hge, hread_b, hEl, hdisjoint,
        BC.LftLe.trans hge hα₀γ, hpe.deref_mono hge, hrel_a'⟩
  | botEnter hv hinner ih =>
      subst hv
      exact ih hwf hpl.enter_output_virtualBottom hal hβlive htarget
  | shrLoanLeft hv hinner ih =>
      subst hv
      exact ih hwf hpl.enter_output_sharedLoan hal.2 hβlive htarget
  | deadMutBorrowSkip hv hinner ih =>
      subst hv
      exact ih hwf hpl.enter_output_deadMutBorrow
        hal.2.2.2 hβlive htarget
  | deadShrBorrowSkip hv hinner ih =>
      subst hv
      exact ih hwf hpl.enter_output_deadShrBorrow
        hal.2.2 hβlive htarget
  | virtualMutLoanSkip hv hinner ih =>
      subst hv
      exact ih hwf hpl.enter_output_virtualMutLoan
        hal.2.2.1 hβlive htarget
  | fakeMutLoanSkip hv hinner ih =>
      subst hv
      exact ih hwf hpl.enter_output_fakeMutLoan hal.2 hβlive htarget
  | deadShrBorrow hv hτ hge hshared =>
      subst hv
      injection (htarget.trans hτ)
      subst_vars
      obtain ⟨ρ_b, hread_b⟩ := hpl.envRead
      have hsourceWf := hwf.wellFormed_of_envRead hread_b
      have hnone :=
        hsourceWf.deadShrBorrow_lifetime_eq_none hwf.lftWf hal
      subst hnone
      exact (hwf.lftWf.not_le_none hβlive hge).elim
  | mutLoan hv hle hmem hshared =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        UsableSharedLifetime.not_dead hwf.lftWf
          ⟨_, hal.1, hle⟩
      rw [← htarget] at hshared
      exact (hshared.usableMutLoan_not_liveShrBorrow
        hwf.lftWf hnotDead hβlive).elim
  | virtualMutLoan hv hle hmem hshared =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        UsableSharedLifetime.not_dead hwf.lftWf
          ⟨_, hal.1, hle⟩
      rw [← htarget] at hshared
      exact (hshared.usableMutLoan_not_liveShrBorrow
        hwf.lftWf hnotDead hβlive).elim
  | shrBorrowDeadRight hτ hd hcompat =>
      injection (htarget.trans hτ)
      subst_vars
      exact absurd hβlive (lftDead_not_live hwf.lftWf hd)
  | _ => simp_all [BC.Literal.Val.toType]

theorem Place.normalize_sharedLoan {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {v : Value} {π : BC.Path} {β : Lifetime} {τ : BC.Value}
    (hwf : Env.WellFormedAndLive Γ Ω)
    (hpl : Place Γ Ω p .immut v π)
    (hrel : SharedSubtypeVT Γ v (.shrLoan β τ))
    (hal : Value.AllLive Γ v)
    (halτ : BC.Value.AllLive Γ (.shrLoan β τ)) :
    ∃ ℓ α v_l π_l ρ_l,
      Place Γ Ω p .immut (.shrLoan ℓ α v_l) π_l ∧
      BC.LftGe Γ α β ∧ SharedSubtypeVT Γ v_l τ ∧
      EnvRead Ω ρ_l (.shrLoan ℓ α v_l) := by
  generalize htarget : BC.Value.shrLoan β τ = target at hrel
  induction hrel generalizing p π with
  | @shrLoan _ _ _ ℓ α targetα v_inner τ'
      hv hτ hle hinner ih =>
      subst hv
      injection (htarget.trans hτ)
      subst_vars
      obtain ⟨ρ_l, hread_l⟩ := hpl.envRead
      exact ⟨ℓ, α, v_inner, π, ρ_l, hpl, hle, hinner, hread_l⟩
  | botEnter hv hinner ih =>
      subst hv
      exact ih hwf hpl.enter_output_virtualBottom hal halτ htarget
  | shrLoanLeft hv hinner ih =>
      subst hv
      exact ih hwf hpl.enter_output_sharedLoan hal.2 halτ htarget
  | deadMutBorrowSkip hv hinner ih =>
      subst hv
      exact ih hwf hpl.enter_output_deadMutBorrow
        hal.2.2.2 halτ htarget
  | deadShrBorrowSkip hv hinner ih =>
      subst hv
      exact ih hwf hpl.enter_output_deadShrBorrow
        hal.2.2 halτ htarget
  | virtualMutLoanSkip hv hinner ih =>
      subst hv
      exact ih hwf hpl.enter_output_virtualMutLoan
        hal.2.2.1 halτ htarget
  | fakeMutLoanSkip hv hinner ih =>
      subst hv
      exact ih hwf hpl.enter_output_fakeMutLoan hal.2 halτ htarget
  | mutLoan hv hle hmem hshared =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        UsableSharedLifetime.not_dead hwf.lftWf
          ⟨_, hal.1, hle⟩
      rw [← htarget] at hshared
      exact (hshared.usableMutLoan_not_liveShrLoan
        hwf.lftWf hnotDead halτ.1).elim
  | virtualMutLoan hv hle hmem hshared =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        UsableSharedLifetime.not_dead hwf.lftWf
          ⟨_, hal.1, hle⟩
      rw [← htarget] at hshared
      exact (hshared.usableMutLoan_not_liveShrLoan
        hwf.lftWf hnotDead halτ.1).elim
  | shrLoanDeadRight hτ hd hinner ih =>
      injection (htarget.trans hτ)
      subst_vars
      exact absurd halτ.1 (lftDead_not_live hwf.lftWf hd)
  | _ => simp_all [BC.Literal.Val.toType]

end BorrowCheck.LLBCA
