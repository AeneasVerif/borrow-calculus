import BorrowCheck.LLBCA.Proofs.Sim.Access
import BorrowCheck.LLBCA.Proofs.Sim.Operand.Copy
import BorrowCheck.Tactics.Termination
import BorrowCheck.LLBCA.Proofs.Typing.ToBC
import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeTrans
import BorrowCheck.LLBCA.Proofs.Typing.ToCompat
import BorrowCheck.LLBCA.Proofs.RetargetSharedUnique

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

private theorem BC.Values.AllLive.get {Γ : LftCtx}
    {τs : List BC.Value} (h : BC.Values.AllLive Γ τs)
    (i : Nat) (hi : i < τs.length) :
    BC.Value.AllLive Γ τs[i] := by
  induction τs generalizing i with
  | nil => simp at hi
  | cons τ τs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)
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
  | enterFakeMutLoan hv _ ih =>
      subst hv
      exact ih (hread.append
        (Read.fakeMutLoan rfl rfl (Read.base rfl rfl)))
  | enterVirtualBottom hv _ ih =>
      subst hv
      exact ih (hread.append
        (Read.bot rfl rfl (Read.base rfl rfl)))
  | @fieldTuple π₀ π₁ source component out vs index
      P₀ Q capa hv hlookup hP hinner ih =>
      subst hv
      subst hP
      exact ih (hread.append
        (Read.fieldTuple rfl hlookup rfl (Read.base rfl rfl)))

  | fieldAdt hv hlookup hP hinner ih =>
      subst hv
      subst hP
      exact ih (hread.append
        (Read.fieldAdt rfl hlookup rfl (Read.base rfl rfl)))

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
  | enterFakeMutLoan hv _ ih =>
      exact .enterFakeMutLoan hv (ih hnext)
  | enterVirtualBottom hv _ ih =>
      exact .enterVirtualBottom hv (ih hnext)
  | fieldTuple hv hlookup hP _ ih =>
      exact .fieldTuple hv hlookup (by rw [hP]; rfl) (ih hnext)

  | fieldAdt hv hlookup hP _ ih =>
      exact .fieldAdt hv hlookup (by rw [hP]; rfl) (ih hnext)

theorem _root_.BorrowCheck.BC.SharedSubtype.access_usableMutLoan {Δ : TyVarCtx}
    {Γ : LftCtx} {β : Option Lifetime} {τ_view σ τ : BC.Value}
    {P : BC.Projs} {k : BC.Capa} {Pi : BC.PathElems}
    (hΓ : LftCtxWellFormed Γ)
    (hnotDead : ¬ BC.LftDead Γ β)
    (hall : BC.Value.AllLive Γ σ)
    (hshared : BC.SharedSubtype D Δ.toBC Γ (.mutLoan β τ_view) σ)
    (hacc : BC.Access Γ σ P k τ Pi) :
    (P = [] ∧ τ = σ ∧ Pi = []) ∨
    ∃ (δ : Option Lifetime) (σ_inner : BC.Value)
      (Pi_inner : BC.PathElems),
      (σ = .shrLoan δ σ_inner ∨
        σ = .mutLoan δ σ_inner) ∧
      Pi = .loan :: Pi_inner ∧
      BC.Access Γ σ_inner P k τ Pi_inner ∧
      BC.SharedSubtype D Δ.toBC Γ (.mutLoan β τ_view) σ_inner := by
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
      | shrLoan hsource htarget hsub => simp_all
      | box hsource htarget hsub => simp_all
      | tuple hsource htarget hlen hcomponents => simp_all
      | bot hsource htarget hcompat => simp_all
      | mutBorrowDeadRight htarget hdead hcompat => simp_all
      | shrBorrowDeadRight htarget hdead hcompat => simp_all
      | shrLoanLeft hsource htarget hsub => simp_all
      | mutLoanRight hsource htarget hsub => simp_all
      | shrLoanRight hsource htarget hsub => simp_all
      | adt => simp_all
      | cons => simp_all
      | consAdt => simp_all
      | adtStruct => simp_all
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
      | shrLoan hsource htarget hsub => simp_all
      | box hsource htarget hsub => simp_all
      | tuple hsource htarget hlen hcomponents => simp_all
      | bot hsource htarget hcompat => simp_all
      | shrBorrowDeadRight htarget hdead hcompat => simp_all
      | shrLoanLeft hsource htarget hsub => simp_all
      | mutLoanRight hsource htarget hsub => simp_all
      | shrLoanRight hsource htarget hsub => simp_all
      | adt => simp_all
      | cons => simp_all
      | consAdt => simp_all
      | adtStruct => simp_all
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
      | shrLoan hsource htarget hsub => simp_all
      | box hsource htarget hsub => simp_all
      | tuple hsource htarget hlen hcomponents => simp_all
      | bot hsource htarget hcompat => simp_all
      | mutBorrowDeadRight htarget hdead hcompat => simp_all
      | shrLoanLeft hsource htarget hsub => simp_all
      | mutLoanRight hsource htarget hsub => simp_all
      | shrLoanRight hsource htarget hsub => simp_all
      | adt => simp_all
      | cons => simp_all
      | consAdt => simp_all
      | adtStruct => simp_all
  | enterSharedLoan hv hk hP hPi hinner =>
      cases hshared with
      | shrLoanRight hsource htarget hsub =>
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
      | shrLoan hsource htarget hsub => simp_all
      | box hsource htarget hsub => simp_all
      | tuple hsource htarget hlen hcomponents => simp_all
      | bot hsource htarget hcompat => simp_all
      | mutBorrowDeadRight htarget hdead hcompat => simp_all
      | shrBorrowDeadRight htarget hdead hcompat => simp_all
      | shrLoanLeft hsource htarget hsub => simp_all
      | mutLoanRight hsource htarget hsub => simp_all
      | adt => simp_all
      | cons => simp_all
      | consAdt => simp_all
      | adtStruct => simp_all
  | enterMutableLoan hv hdead hP hPi hinner =>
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
      | shrLoan hsource htarget hsub => simp_all
      | box hsource htarget hsub => simp_all
      | tuple hsource htarget hlen hcomponents => simp_all
      | bot hsource htarget hcompat => simp_all
      | mutBorrowDeadRight htarget hdead' hcompat => simp_all
      | shrBorrowDeadRight htarget hdead' hcompat => simp_all
      | shrLoanLeft hsource htarget hsub => simp_all
      | shrLoanRight hsource htarget hsub => simp_all
      | adt => simp_all
      | cons => simp_all
      | consAdt => simp_all
      | adtStruct => simp_all
  | fieldTuple hv hlookup hP hPi hinner =>
      cases hshared with
      | mutLoanDeadLeft hsource htarget hdead hsub =>
          injection hsource with hβ hτ
          subst_vars
          exact (hnotDead hdead).elim
      | refl heq => simp_all
      | mutBorrow hsource htarget hge hcompat hsub => simp_all
      | shrBorrow hsource htarget hge hsub => simp_all
      | mutLoan hsource htarget hge hsub => simp_all
      | shrLoan hsource htarget hsub => simp_all
      | box hsource htarget hsub => simp_all
      | tuple hsource htarget hlen hcomponents => simp_all
      | bot hsource htarget hcompat => simp_all
      | mutBorrowDeadRight htarget hdead hcompat => simp_all
      | shrBorrowDeadRight htarget hdead hcompat => simp_all
      | shrLoanLeft hsource htarget hsub => simp_all
      | mutLoanRight hsource htarget hsub => simp_all
      | shrLoanRight hsource htarget hsub => simp_all
      | adt => simp_all
      | cons => simp_all
      | consAdt => simp_all
      | adtStruct => simp_all

  | fieldCons hv hlookup hP hPi hinner =>
      cases hshared with
      | mutLoanDeadLeft hsource htarget hdead hsub =>
          injection hsource with hβ hτ
          subst_vars
          exact (hnotDead hdead).elim
      | refl heq => simp_all
      | mutBorrow hsource htarget hge hcompat hsub => simp_all
      | shrBorrow hsource htarget hge hsub => simp_all
      | mutLoan hsource htarget hge hsub => simp_all
      | shrLoan hsource htarget hsub => simp_all
      | box hsource htarget hsub => simp_all
      | tuple hsource htarget hlen hcomponents => simp_all
      | bot hsource htarget hcompat => simp_all
      | mutBorrowDeadRight htarget hdead hcompat => simp_all
      | shrBorrowDeadRight htarget hdead hcompat => simp_all
      | shrLoanLeft hsource htarget hsub => simp_all
      | mutLoanRight hsource htarget hsub => simp_all
      | shrLoanRight hsource htarget hsub => simp_all
      | adt => simp_all
      | cons => simp_all
      | consAdt => simp_all
      | adtStruct => simp_all

theorem _root_.BorrowCheck.BC.SharedSubtype.access_usableMutLoan_base {Δ : TyVarCtx}
    {Γ : LftCtx} {β : Option Lifetime} {τ_view σ τ : BC.Value}
    {P : BC.Projs} {k : BC.Capa} {Pi : BC.PathElems}
    (hΓ : LftCtxWellFormed Γ)
    (hnotDead : ¬ BC.LftDead Γ β)
    (hall : BC.Value.AllLive Γ σ)
    (hshared : BC.SharedSubtype D Δ.toBC Γ (.mutLoan β τ_view) σ)
    (hacc : BC.Access Γ σ P k τ Pi) :
    P = [] ∧ BC.SharedSubtype D Δ.toBC Γ (.mutLoan β τ_view) τ := by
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

/-- Projecting into a well-formed BC type yields a well-formed BC type: every
    `Access` step descends into a component the predicate already constrains. -/
theorem _root_.BorrowCheck.BC.Access.wellFormed {Δ : BC.TyVarCtx} {Γ : LftCtx}
    {τ τ' : BC.Value} {P : BC.Projs} {k : BC.Capa} {Pi : BC.PathElems}
    (hacc : BC.Access Γ τ P k τ' Pi)
    (hwf : BC.Value.WellFormed D Δ τ) :
    BC.Value.WellFormed D Δ τ' := by
  induction hacc with
  | base _ hout _ => subst hout; exact hwf
  | derefBox hv _ _ _ ih =>
      subst hv
      exact ih (BC.Value.WellFormed.box_iff.mp hwf)
  | derefMutBorrow hv _ _ _ _ ih =>
      subst hv
      exact ih (BC.Value.WellFormed.mutBorrow_iff.mp hwf).2.2
  | derefSharedBorrow hv _ _ _ _ ih =>
      subst hv
      exact ih (BC.Value.WellFormed.shrBorrow_iff.mp hwf)
  | enterMutableLoan hv _ _ _ _ ih =>
      subst hv
      exact ih (BC.Value.WellFormed.mutLoan_iff.mp hwf)
  | enterSharedLoan hv _ _ _ _ ih =>
      subst hv
      exact ih (BC.Value.WellFormed.shrLoan_iff.mp hwf)
  | fieldTuple hv hlookup _ _ _ ih =>
      subst hv
      exact ih (BC.Value.WellFormed.tuple_iff.mp hwf _
        (List.mem_of_getElem? hlookup))
  | fieldCons hv hlookup _ _ _ ih =>
      subst hv
      exact ih ((BC.Value.WellFormed.cons_iff.mp hwf).2.2 _
        (List.mem_of_getElem? hlookup))

theorem _root_.BorrowCheck.BC.SharedSubtype.access_deref_backward {Δ : TyVarCtx}
    {Γ : LftCtx} {source target out : BC.Value}
    {P : BC.Projs} {δ : Lifetime} {Pi : BC.PathElems}
    (hΓ : LftCtxWellFormed Γ)
    (hsub : BC.SharedSubtype D Δ.toBC Γ source target)
    (halSource : BC.Value.AllLive Γ source)
    (halTarget : BC.Value.AllLive Γ target)
    (hacc : BC.Access Γ target P (.deref δ) out Pi) :
    ∃ sourceOut sourcePi,
      BC.Access Γ source P (.deref δ) sourceOut sourcePi ∧
      BC.SharedSubtype D Δ.toBC Γ sourceOut out := by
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
              rfl rfl hacc',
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
      | shrLoan hsource htarget' hsub => simp_all
      | tuple hsource htarget' hlen hcomponents => simp_all
      | bot hsource htarget' hcompat => simp_all
      | mutBorrowDeadRight htarget' hdead hcompat => simp_all
      | shrBorrowDeadRight htarget' hdead hcompat => simp_all
      | mutLoanRight hsource htarget' hsub => simp_all
      | shrLoanRight hsource htarget' hsub => simp_all
      | adt => simp_all
      | cons => simp_all
      | consAdt => simp_all
      | adtStruct => simp_all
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
              rfl rfl hacc',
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
      | shrLoan hsource htarget' hsub => simp_all
      | box hsource htarget' hsub => simp_all
      | tuple hsource htarget' hlen hcomponents => simp_all
      | bot hsource htarget' hcompat => simp_all
      | shrBorrowDeadRight htarget' hdead hcompat => simp_all
      | mutLoanRight hsource htarget' hsub => simp_all
      | shrLoanRight hsource htarget' hsub => simp_all
      | adt => simp_all
      | cons => simp_all
      | consAdt => simp_all
      | adtStruct => simp_all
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
              rfl rfl hacc',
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
      | shrLoan hsource htarget' hsub => simp_all
      | box hsource htarget' hsub => simp_all
      | tuple hsource htarget' hlen hcomponents => simp_all
      | bot hsource htarget' hcompat => simp_all
      | mutBorrowDeadRight htarget' hdead hcompat => simp_all
      | mutLoanRight hsource htarget' hsub => simp_all
      | shrLoanRight hsource htarget' hsub => simp_all
      | adt => simp_all
      | cons => simp_all
      | consAdt => simp_all
      | adtStruct => simp_all
  | enterMutableLoan htarget hdead hP hPi hinner =>
      have haccWhole :
          BC.Access Γ target P (.deref δ) out Pi :=
        .enterMutableLoan htarget hdead hP hPi hinner
      cases hsub with
      | refl heq =>
          subst_vars
          exact ⟨out, _, .enterMutableLoan rfl hdead
            rfl rfl hinner, .refl rfl⟩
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
              rfl rfl hacc',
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
              rfl rfl hacc',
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
      | shrLoan hsource htarget' hsub => simp_all
      | box hsource htarget' hsub => simp_all
      | tuple hsource htarget' hlen hcomponents => simp_all
      | bot hsource htarget' hcompat => simp_all
      | mutBorrowDeadRight htarget' hdead' hcompat => simp_all
      | shrBorrowDeadRight htarget' hdead' hcompat => simp_all
      | shrLoanRight hsource htarget' hsub => simp_all
      | adt => simp_all
      | cons => simp_all
      | consAdt => simp_all
      | adtStruct => simp_all
  | enterSharedLoan htarget hk hP hPi hinner =>
      have haccWhole :
          BC.Access Γ target P (.deref δ) out Pi :=
        .enterSharedLoan htarget hk hP hPi hinner
      cases hsub with
      | refl heq =>
          subst_vars
          exact ⟨out, _, .enterSharedLoan rfl (by simp)
            rfl rfl hinner, .refl rfl⟩
      | shrLoan hsource htarget' hsub =>
          injection (htarget'.symm.trans htarget) with hβ hinnerEq
          subst_vars
          obtain ⟨sourceOut, sourcePi, hacc', hrel⟩ :=
            hsub.access_deref_backward hΓ
              halSource.2 halTarget.2 hinner
          exact ⟨sourceOut, .loan :: sourcePi,
            .enterSharedLoan rfl (by simp) rfl rfl hacc',
            hrel⟩
      | shrLoanRight hsource htarget' hsub =>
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
              rfl rfl hacc',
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
      | tuple hsource htarget' hlen hcomponents => simp_all
      | bot hsource htarget' hcompat => simp_all
      | mutBorrowDeadRight htarget' hdead hcompat => simp_all
      | shrBorrowDeadRight htarget' hdead hcompat => simp_all
      | mutLoanRight hsource htarget' hsub => simp_all
      | adt => simp_all
      | cons => simp_all
      | consAdt => simp_all
      | adtStruct => simp_all
  | fieldTuple htarget hlookup hP hPi hinner =>
      rename_i targetComponent index innerP innerPi
      have haccWhole :
          BC.Access Γ target P (.deref δ) out Pi :=
        .fieldTuple htarget hlookup hP hPi hinner
      cases hsub with
      | refl heq =>
          subst_vars
          exact ⟨out, _, .fieldTuple rfl hlookup rfl rfl hinner,
            .refl rfl⟩
      | tuple hsource htarget' hlen hcomponents =>
          rename_i sourceTypes targetTypes
          injection (htarget'.symm.trans htarget)
          subst_vars
          obtain ⟨hiTarget, hgetTarget⟩ :=
            List.getElem?_eq_some_iff.mp hlookup
          have hiSource : index < sourceTypes.length := by omega
          have hsourceSize :=
            BC.Value.getElem_size_lt sourceTypes index hiSource
          have htargetSize :=
            BC.Value.getElem_size_lt targetTypes index hiTarget
          obtain ⟨sourceOut, sourcePi, hacc', hrel⟩ :=
            (hcomponents index hiSource).access_deref_backward hΓ
              (BC.Values.AllLive.get halSource _ hiSource)
              (by
                exact BC.Values.AllLive.get halTarget _ hiTarget)
              (by
                rw [← hgetTarget] at hinner
                exact hinner)
          exact ⟨sourceOut, .field index :: sourcePi,
            .fieldTuple rfl
              (List.getElem?_eq_getElem hiSource) rfl rfl hacc',
            hrel⟩
      | mutLoanDeadLeft hsource htarget' hdead hsub =>
          subst_vars
          obtain ⟨sourceOut, sourcePi, hacc', hrel⟩ :=
            hsub.access_deref_backward hΓ
              halSource.2 halTarget haccWhole
          exact ⟨sourceOut, .loan :: sourcePi,
            .enterMutableLoan rfl hdead
              rfl rfl hacc',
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
      | shrLoan hsource htarget' hsub => simp_all
      | box hsource htarget' hsub => simp_all
      | bot hsource htarget' hcompat => simp_all
      | mutBorrowDeadRight htarget' hdead hcompat => simp_all
      | shrBorrowDeadRight htarget' hdead hcompat => simp_all
      | mutLoanRight hsource htarget' hsub => simp_all
      | shrLoanRight hsource htarget' hsub => simp_all
      | adt => simp_all
      | cons => simp_all
      | consAdt => simp_all
      | adtStruct => simp_all
  | fieldCons htarget hlookup hP hPi hinner =>
      rename_i targetField index innerP innerPi
      have haccWhole :
          BC.Access Γ target P (.deref δ) out Pi :=
        .fieldCons htarget hlookup hP hPi hinner
      cases hsub with
      | refl heq =>
          subst_vars
          exact ⟨out, _, .fieldCons rfl hlookup rfl rfl hinner,
            .refl rfl⟩
      | cons hsource htarget' hview hlen hcomponents =>
          rename_i sourceFields targetFields
          injection (htarget'.symm.trans htarget)
          subst_vars
          obtain ⟨hiTarget, hgetTarget⟩ :=
            List.getElem?_eq_some_iff.mp hlookup
          have hiSource : index < sourceFields.length := by omega
          have hsourceSize :=
            BC.Values.getElem_sizeOf_lt sourceFields index hiSource
          have htargetSize :=
            BC.Values.getElem_sizeOf_lt targetFields index hiTarget
          obtain ⟨sourceOut, sourcePi, hacc', hrel⟩ :=
            (hcomponents index hiSource).access_deref_backward hΓ
              (BC.Values.AllLive.get halSource.2.2 _ hiSource)
              (BC.Values.AllLive.get halTarget.2.2 _ hiTarget)
              (by
                rw [← hgetTarget] at hinner
                exact hinner)
          exact ⟨sourceOut, .field index :: sourcePi,
            .fieldCons rfl
              (List.getElem?_eq_getElem hiSource) rfl rfl hacc',
            hrel⟩
      | mutLoanDeadLeft hsource htarget' hdead hsub =>
          subst_vars
          obtain ⟨sourceOut, sourcePi, hacc', hrel⟩ :=
            hsub.access_deref_backward hΓ
              halSource.2 halTarget haccWhole
          exact ⟨sourceOut, .loan :: sourcePi,
            .enterMutableLoan rfl hdead
              rfl rfl hacc',
            hrel⟩
      | shrLoanLeft hsource htarget' hsub =>
          subst_vars
          obtain ⟨sourceOut, sourcePi, hacc', hrel⟩ :=
            hsub.access_deref_backward hΓ
              halSource.2 halTarget haccWhole
          exact ⟨sourceOut, .loan :: sourcePi,
            .enterSharedLoan rfl (by simp) rfl rfl hacc',
            hrel⟩
      | adtStruct hsource htarget' hcons hview hfields
          hlenf hcomponents =>
          -- BLOCKER.  `SharedSubtype-Adt-Struct` relates a *folded* source
          -- `T⟨αs, τs⟩` to an unfolded target `T.C_0⟨αs', τs'⟩(υs)`.  The
          -- target admits the field projection we are transporting, but
          -- `BC.Access` has no rule for a folded ADT (`Access.fieldCons`
          -- requires a `.cons`, and there is no `Access.fieldAdt`), so no
          -- source access exists and the conclusion is *false* for this rule.
          --
          -- Minimal counterexample: `Γ ⊢ T⟨⟩ ≤ˢʰ T.C_0⟨⟩(&'a mut u32)` by
          -- Adt-Struct; the target is accessible at `field 0 · deref` while
          -- `T⟨⟩` is not accessible at `field 0` at all.
          --
          -- THE SIDE-CONDITION FIX USED ELSEWHERE DOES NOT APPLY HERE.  The
          -- LLBCα-side instances of this gap (`Value.WellFormed.write_pres`
          -- and `WriteRead.write_freshSharedLoan_subtype`) are now closed with
          -- `Value.UnfoldedPath` (LLBCα/Proofs/Path.lean), discharged at every
          -- call site from the BC access the place evaluation mirrors
          -- (`placeEval_toBC_mut` / `placeEval_toBC_noShrDeref`).  That route
          -- is unavailable here because the "source" is the *stored view* `τ₀`
          -- of an LLBCα shared borrow, which exists only on the LLBCα side:
          -- there is no BC access into `τ₀` to read the condition off.  The
          -- required premise, `∃ o q, BC.Access Γ source P (.deref δ) o q`,
          -- would have to be discharged at `rvShrBorrowBorrow_sim`
          -- (Sim/Rvalue/Rvalue.lean) and `rvShrBorrowBorrow_sim_acyclic`
          -- (Sim/Assign/Acyclic.lean), where nothing relates `τ₀` to the
          -- projections `P` supplied by the program: `Value.WellFormed` of a
          -- shared borrow only records `SharedSubtype D Δ Γ τ₀ τ`, and
          -- `Env.WellFormed.sbToSl` only records a place evaluation into the
          -- matching loan.
          --
          -- So closing this needs one of (decisions for the author):
          --  * an invariant clause stating that a shared borrow's stored view
          --    is accessible wherever its loan value is (`Env.WellFormed`);
          --  * a BC `Access` rule unfolding a single-constructor ADT; or
          --  * proving the simulation of `Rv-SharedBorrow-Borrow` through
          --    `Rv-SharedBorrow-Loan` instead when the stored view is folded.
          sorry
      | mutBorrow hsource htarget' hle hcompat hsub => simp_all
      | shrBorrow hsource htarget' hle hsub => simp_all
      | mutLoan hsource htarget' hle hsub => simp_all
      | shrLoan hsource htarget' hsub => simp_all
      | box hsource htarget' hsub => simp_all
      | tuple hsource htarget' hlen hcomponents => simp_all
      | bot hsource htarget' hcompat => simp_all
      | mutBorrowDeadRight htarget' hdead hcompat => simp_all
      | shrBorrowDeadRight htarget' hdead hcompat => simp_all
      | mutLoanRight hsource htarget' hsub => simp_all
      | shrLoanRight hsource htarget' hsub => simp_all
      | adt => simp_all
      | consAdt => simp_all
termination_by sizeOf source + sizeOf target
decreasing_by
  all_goals remove_invImage_assumptions
  all_goals subst_vars
  all_goals simp_all
  all_goals omega

theorem _root_.BorrowCheck.BC.SharedSubtype.usableMutLoan_not_liveShrBorrow {Δ : TyVarCtx}
    {Γ : LftCtx} {α : Option Lifetime} {β : Lifetime}
    {τ σ : BC.Value}
    (hΓ : LftCtxWellFormed Γ)
    (hnotDead : ¬ BC.LftDead Γ α)
    (hβlive : BC.LftLive Γ β)
    (h : BC.SharedSubtype D Δ.toBC Γ (.mutLoan α τ) (.shrBorrow β σ)) :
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
  | refl | mutBorrow | shrBorrow | mutLoan | shrLoan | box | tuple | bot |
      mutBorrowDeadRight | shrLoanLeft | mutLoanRight |
      shrLoanRight =>
      simp_all
  | adt => simp_all
  | cons =>
      simp_all
  | consAdt => simp_all
  | adtStruct => simp_all

theorem Env.WellFormedAndLive.sharedSubtype_refl {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {ρ : BC.Path} {v : Value} {τ : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hread : EnvRead Ω ρ v) (hto : ToBC v τ) :
    SharedSubtypeVT D Δ Γ v τ := by
  rw [← hto.toBC_eq]
  cases hread with
  | base hlook hinner =>
      obtain ⟨p, hp, hvalue⟩ :=
        Option.map_eq_some_iff.mp hlook
      have hroot := hwf.bindingsWf p
        (List.mem_of_getElem? hp)
      rw [hvalue] at hroot
      exact (hroot.read hinner).shared_toBC hwf.declsWf

set_option maxHeartbeats 3000000 in
theorem placeEval_shared_subtype {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    {σ : BC.Value} {P : BC.Projs} {k : BC.Capa} {k' : Capa}
    {τ : BC.Value} {Pi : BC.PathElems}
    (hacc : BC.Access Γ σ P k τ Pi) (hcap : Capa.Sim k k') (v : Value)
    (hrel : SharedSubtypeVT D Δ Γ v σ)
    (P₀ : BC.Projs) (hP₀ : P = P₀)
    (σ₀ : BC.Value) (hσ₀ : σ = σ₀) :
    ∀ (pre ρ : BC.Path),
      Value.AllLive Γ v → BC.Value.AllLive Γ σ → EnvRead Ω ρ v →
    ∃ v_a π',
      PlaceEval Γ Ω pre v P k' v_a π' ∧
      SharedSubtypeVT D Δ Γ v_a τ ∧ Value.AllLive Γ v_a := by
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
  | @var _ _ _ name v_inner hv hσ hcontains =>
      subst_vars
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl,
            SharedSubtypeVT.var rfl rfl hcontains, hal⟩
      | _ =>
          clear decr
          simp_all
  | @tuple _ _ _ vs τs hv hσ hlen hcomponents ih =>
      subst hv
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl,
            .tuple rfl rfl hlen hcomponents, hal⟩
      | @fieldTuple _ targetTy _ targetTypes tupleIndex
          _ innerP _ innerPi _ hv hlookup hP hPi hinner =>
          injection hv
          subst_vars
          obtain ⟨hiTarget, hgetTarget⟩ :=
            List.getElem?_eq_some_iff.mp hlookup
          have hiValue : tupleIndex < vs.length := by omega
          rw [← hgetTarget] at hinner
          obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
            decr (sizeOf targetTypes[tupleIndex])
              (BC.Value.getElem_size_lt targetTypes tupleIndex hiTarget)
              hwf hinner hcap vs[tupleIndex]
              (hcomponents tupleIndex hiValue)
              _ rfl targetTypes[tupleIndex] rfl rfl
              (pre ++ [BC.PathElem.field tupleIndex]) _
              (Values.AllValidLifetimes.get hal tupleIndex hiValue)
              (BC.Values.AllLive.get halσ tupleIndex hiTarget)
              (hread.append
                (Read.fieldTuple rfl
                  (List.getElem?_eq_getElem hiValue) rfl
                  (Read.base rfl rfl)))
          exact ⟨v_a, π',
            PlaceEval.fieldTuple rfl
              (List.getElem?_eq_getElem hiValue) rfl hpe,
            hrel, hal_a⟩
      | fieldCons hv hlookup hP hPi hinner =>
          simp_all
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
              hloan, hα₀γ, hpePrefix, hprefixRel⟩ :=
            hwf.sbToSl hread
          obtain ⟨ρ_a, hreal⟩ := hpePrefix.envRead_output
            (hloan.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
          have hprefixWf := hwf.wellFormed_of_envRead hreal
          have hprefixRel' :=
            SharedSubtypeVT.trans hwf.declsWf hprefixWf hprefixRel hshared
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
  | @shrLoan _ _ _ ℓ α β v_inner τ' hv hσ hinner _ =>
      subst hv
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl,
            .shrLoan rfl rfl hinner, hal⟩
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
  | @shrLoanRight _ v_inner _ α τ' hσ hinner ih =>
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl,
            .shrLoanRight rfl hinner, hal⟩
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
          hv hdead hP hPi haccInner =>
          subst hP
          subst hPi
          injection hv
          subst_vars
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
            .enterFakeMutLoan rfl hpe,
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
      | enterMutableLoan hv hdead hP hPi haccInner =>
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
          hv hdead hP hPi haccInner =>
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
      exact ⟨v_a, π', .enterFakeMutLoan rfl hpe,
        hrel, hal_a⟩
  | adt hv hσ hview =>
      -- A folded ADT admits no projection in BC, so only `Access-Base` applies.
      subst hv
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl, hwhole, hal⟩
      | _ =>
          clear decr
          simp_all
  | @cons _ _ _ T n consFlag αs βs τs τs' αs' τs'' vs μs
      hv hσ hview hlen hcomponents ih =>
      subst hv
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl, hwhole, hal⟩
      | @fieldCons _ _ _ _ _ _ _ fieldValues fieldIndex _ innerP _ innerPi _
          hv hlookup hP hPi hinner =>
          injection hv
          subst_vars
          obtain ⟨hiTarget, hgetTarget⟩ :=
            List.getElem?_eq_some_iff.mp hlookup
          have hiValue : fieldIndex < vs.length := by omega
          rw [← hgetTarget] at hinner
          obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
            decr (sizeOf fieldValues[fieldIndex])
              (by
                have hlt :=
                  BC.Values.getElem_sizeOf_lt fieldValues fieldIndex hiTarget
                simp
                omega)
              hwf hinner hcap vs[fieldIndex]
              (hcomponents fieldIndex hiValue)
              _ rfl fieldValues[fieldIndex] rfl rfl
              (pre ++ [BC.PathElem.field fieldIndex]) _
              (Values.AllValidLifetimes.get hal.2.2.2.2 fieldIndex hiValue)
              (BC.Values.AllLive.get halσ.2.2 fieldIndex hiTarget)
              (hread.append
                (Read.fieldAdt rfl
                  (List.getElem?_eq_getElem hiValue) rfl
                  (Read.base rfl rfl)))
          exact ⟨v_a, π',
            PlaceEval.fieldAdt rfl
              (List.getElem?_eq_getElem hiValue) rfl hpe,
            hrel, hal_a⟩
      | _ =>
          clear decr
          simp_all
  }

theorem placeEval_shared {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    {σ : BC.Value} {P : BC.Projs} {k : BC.Capa} {τ : BC.Value} {Pi : BC.PathElems}
    (hacc : BC.Access Γ σ P k τ Pi) (v : Value)
    (P₀ : BC.Projs) (_hP₀ : P = P₀) (τ₀ : BC.Value) (_hτ₀ : τ = τ₀) :
    k = .immut → ∀ (pre ρ : BC.Path), ToBC v σ →
      Value.AllLive Γ v → EnvRead Ω ρ v →
    ∃ v_a π',
      PlaceEval Γ Ω pre v P .immut v_a π' ∧
      SharedSubtypeVT D Δ Γ v_a τ ∧ Value.AllLive Γ v_a := by
  intro hk pre ρ hto hal hread
  subst k
  exact placeEval_shared_subtype hwf hacc (.immut rfl rfl) v
    (hwf.sharedSubtype_refl hread hto)
    _ rfl _ rfl pre ρ hal
    (toBC_allLive hal hto) hread

theorem access_shared {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Value} {π : BC.Path}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut τ π) :
    ∃ v π' ρ',
      Place Γ Ω p .immut v π' ∧ SharedSubtypeVT D Δ Γ v τ ∧
      EnvRead Ω ρ' v ∧ Value.AllLive Γ v := by
  cases hacc with
  | base hfind hlook hacc hpath =>
      obtain ⟨i_l, v_bind, hf_l, hl_l, hto_eq⟩ := Ω.toBC_resolve hfind hlook
      obtain ⟨pr, hpr, hpr2⟩ := Option.map_eq_some_iff.mp hl_l
      have hal : Value.AllLive Γ v_bind :=
        hpr2 ▸ hwf.allLive pr (List.mem_of_getElem? hpr)
      have hto : ToBC v_bind _ := ToBC.total (v := v_bind) (by
        have h' := Value.WellFormed.consIndexed _
          (hwf.wellFormed_of_envRead
            (EnvRead.base (π := ⟨i_l, []⟩) hl_l
              (Read.base rfl rfl)))
        exact h')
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
  | enterFakeMutLoan hv _ ih =>
      exact PlaceEval.enterFakeMutLoan hv (ih hnext)
  | enterVirtualBottom hv _ ih =>
      exact PlaceEval.enterVirtualBottom hv (ih hnext)
  | fieldTuple hv hlookup hP _ ih =>
      exact PlaceEval.fieldTuple hv hlookup hP (ih hnext)

  | fieldAdt hv hlookup hP _ ih =>
      exact PlaceEval.fieldAdt hv hlookup hP (ih hnext)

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
            (PlaceEval.base rfl rfl)))

theorem Place.envRead {Ω : Env} {p : BC.Place} {k : Capa}
    {v : Value} {π : BC.Path}
    (h : Place Γ Ω p k v π) :
    ∃ ρ, EnvRead Ω ρ v := by
  cases h with
  | @base i v₀ hfind hlook hpe =>
      exact hpe.envRead_output
        (EnvRead.base (π := ⟨i, []⟩) hlook (Read.base rfl rfl))


theorem Place.normalize_sharedBorrow {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {v : Value} {π : BC.Path} {β : Lifetime} {τ : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hpl : Place Γ Ω p .immut v π)
    (hrel : SharedSubtypeVT D Δ Γ v (.shrBorrow β τ))
    (hal : Value.AllLive Γ v) (hβlive : BC.LftLive Γ β) :
    ∃ ℓ P α₀ τ₀ α τ_b π_b ρ_b π_l π_a γ v_l v_a,
      Place Γ Ω p .immut (.shrBorrow ℓ P α₀ τ₀ α τ_b) π_b ∧
      BC.SharedSubtype D Δ.toBC Γ τ₀ τ ∧
      BC.LftGe Γ (some α₀) (some β) ∧
      EnvRead Ω ρ_b (.shrBorrow ℓ P α₀ τ₀ α τ_b) ∧
      EnvRead Ω π_l (.shrLoan ℓ γ v_l) ∧
      BC.LftGe Γ γ β ∧
      PlaceEval Γ Ω (π_l ++ [BC.PathElem.loan])
        v_l P (.deref β) v_a π_a ∧
      SharedSubtypeVT D Δ Γ v_a τ := by
  generalize htarget : BC.Value.shrBorrow β τ = target at hrel
  induction hrel generalizing p π with
  | @shrBorrow _ _ _ ℓ P α₀ τ₀ α targetα τ_b τ'
      hv hτ hge hinner =>
      subst hv
      injection (htarget.trans hτ)
      subst_vars
      obtain ⟨ρ_b, hread_b⟩ := hpl.envRead
      obtain ⟨π_l, π_a, γ, v_l, v_a, hEl,
          hα₀γ, hpe, hrel_a⟩ := hwf.sbToSl hread_b
      obtain ⟨ρ_a, hread_a⟩ := hpe.envRead_output
        (hEl.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
      have hrel_a' :=
        SharedSubtypeVT.trans hwf.declsWf (hwf.wellFormed_of_envRead hread_a)
          hrel_a hinner
      exact ⟨ℓ, P, α₀, τ₀, α, τ_b, π, ρ_b, π_l, π_a,
        γ, v_l, v_a, hpl, hinner, hge, hread_b, hEl,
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

end BorrowCheck.LLBCA
