module

public import BorrowCheck.LLBCA.Proofs.Sim.Access
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowDep
public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeTrans
public import BorrowCheck.LLBCA.Proofs.Typing.ToCompat
public import BorrowCheck.LLBCA.Proofs.Lifetime

@[expose] public section

/-! # Building blocks of the shared-access simulation

Place-evaluation composition lemmas, BC-side inversion and well-formedness
lemmas for `BC.Access` under `BC.SharedSubtype`, and `AccessFuel`, the
depth-indexed mirror of `BC.Access` that supplies the induction measure.

`Proofs/Sim/Rvalue/SharedAccess.lean` and
`Proofs/Sim/Rvalue/SharedNormalize.lean` build on these. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

inductive Capa.Sim (k : BC.Capa) (k' : Capa) : Prop where
  | immut : k = .immut → k' = .immut → Capa.Sim k k'
  | deref (δ : Lifetime) :
      k = .deref δ → k' = .deref δ → Capa.Sim k k'

theorem PlaceEval.envRead_output {Ω : Env}
    {π π' ρ : Path} {v v' : Value}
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
  | cyclicMutLoan hv hborrow _ ih =>
      /- `PlaceProj-CyclicMutableLoan` jumps to the matching cyclic mutable
         borrow, which is itself reachable, and continues in its retained
         value behind `cycle`. -/
      exact ih (hborrow.append
        (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl)))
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
    {π π' π'' : Path} {v v' out : Value}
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
  | cyclicMutLoan hv hborrow _ ih =>
      exact .cyclicMutLoan hv hborrow (ih hnext)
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
    (hall : BC.Value.AllValidLifetimes Γ σ)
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
      | mutBorrow hsource htarget hge hcompat hsub => simp only [reduceCtorEq] at *
      | shrBorrow hsource htarget hge hsub => simp only [reduceCtorEq] at *
      | mutLoan hsource htarget hge hsub => simp_all
      | shrLoan hsource htarget hsub => simp only [reduceCtorEq] at *
      | box hsource htarget hsub => simp only [reduceCtorEq] at *
      | tuple hsource htarget hlen hcomponents => simp only [reduceCtorEq] at *
      | bot hsource htarget hcompat => simp_all
      | mutBorrowDeadRight htarget hdead hcompat => simp_all
      | shrBorrowDeadRight htarget hdead hcompat => simp_all
      | shrLoanLeft hsource htarget hsub => simp only [reduceCtorEq] at *
      | mutLoanRight hsource htarget hsub => simp_all
      | shrLoanRight hsource htarget hsub => simp_all
      | adt => simp only [reduceCtorEq] at *
      | cons => simp only [reduceCtorEq] at *
      | consAdt => simp only [reduceCtorEq] at *
      | adtStruct => simp only [reduceCtorEq] at *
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
      | mutBorrow hsource htarget hge hcompat hsub => simp only [reduceCtorEq] at *
      | shrBorrow hsource htarget hge hsub => simp only [reduceCtorEq] at *
      | mutLoan hsource htarget hge hsub => simp_all
      | shrLoan hsource htarget hsub => simp only [reduceCtorEq] at *
      | box hsource htarget hsub => simp only [reduceCtorEq] at *
      | tuple hsource htarget hlen hcomponents => simp only [reduceCtorEq] at *
      | bot hsource htarget hcompat => simp_all
      | shrBorrowDeadRight htarget hdead hcompat => simp_all
      | shrLoanLeft hsource htarget hsub => simp only [reduceCtorEq] at *
      | mutLoanRight hsource htarget hsub => simp_all
      | shrLoanRight hsource htarget hsub => simp_all
      | adt => simp only [reduceCtorEq] at *
      | cons => simp only [reduceCtorEq] at *
      | consAdt => simp only [reduceCtorEq] at *
      | adtStruct => simp only [reduceCtorEq] at *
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
      | mutBorrow hsource htarget hge hcompat hsub => simp only [reduceCtorEq] at *
      | shrBorrow hsource htarget hge hsub => simp only [reduceCtorEq] at *
      | mutLoan hsource htarget hge hsub => simp_all
      | shrLoan hsource htarget hsub => simp only [reduceCtorEq] at *
      | box hsource htarget hsub => simp only [reduceCtorEq] at *
      | tuple hsource htarget hlen hcomponents => simp only [reduceCtorEq] at *
      | bot hsource htarget hcompat => simp_all
      | mutBorrowDeadRight htarget hdead hcompat => simp_all
      | shrLoanLeft hsource htarget hsub => simp only [reduceCtorEq] at *
      | mutLoanRight hsource htarget hsub => simp_all
      | shrLoanRight hsource htarget hsub => simp_all
      | adt => simp only [reduceCtorEq] at *
      | cons => simp only [reduceCtorEq] at *
      | consAdt => simp only [reduceCtorEq] at *
      | adtStruct => simp only [reduceCtorEq] at *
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
      | mutBorrow hsource htarget hge hcompat hsub => simp only [reduceCtorEq] at *
      | shrBorrow hsource htarget hge hsub => simp only [reduceCtorEq] at *
      | mutLoan hsource htarget hge hsub => simp_all
      | shrLoan hsource htarget hsub => simp only [reduceCtorEq] at *
      | box hsource htarget hsub => simp only [reduceCtorEq] at *
      | tuple hsource htarget hlen hcomponents => simp only [reduceCtorEq] at *
      | bot hsource htarget hcompat => simp_all
      | mutBorrowDeadRight htarget hdead hcompat => simp_all
      | shrBorrowDeadRight htarget hdead hcompat => simp_all
      | shrLoanLeft hsource htarget hsub => simp only [reduceCtorEq] at *
      | mutLoanRight hsource htarget hsub => simp_all
      | adt => simp only [reduceCtorEq] at *
      | cons => simp only [reduceCtorEq] at *
      | consAdt => simp only [reduceCtorEq] at *
      | adtStruct => simp only [reduceCtorEq] at *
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
      | shrBorrow hsource htarget hge hsub => simp only [reduceCtorEq] at *
      | mutBorrow hsource htarget hge hcompat hsub => simp only [reduceCtorEq] at *
      | shrLoan hsource htarget hsub => simp only [reduceCtorEq] at *
      | box hsource htarget hsub => simp only [reduceCtorEq] at *
      | tuple hsource htarget hlen hcomponents => simp only [reduceCtorEq] at *
      | bot hsource htarget hcompat => simp_all
      | mutBorrowDeadRight htarget hdead' hcompat => simp_all
      | shrBorrowDeadRight htarget hdead' hcompat => simp_all
      | shrLoanLeft hsource htarget hsub => simp only [reduceCtorEq] at *
      | shrLoanRight hsource htarget hsub => simp_all
      | adt => simp only [reduceCtorEq] at *
      | cons => simp only [reduceCtorEq] at *
      | consAdt => simp only [reduceCtorEq] at *
      | adtStruct => simp only [reduceCtorEq] at *
  | fieldTuple hv hlookup hP hPi hinner =>
      cases hshared with
      | mutLoanDeadLeft hsource htarget hdead hsub =>
          injection hsource with hβ hτ
          subst_vars
          exact (hnotDead hdead).elim
      | refl heq => simp_all
      | mutBorrow hsource htarget hge hcompat hsub => simp only [reduceCtorEq] at *
      | shrBorrow hsource htarget hge hsub => simp only [reduceCtorEq] at *
      | mutLoan hsource htarget hge hsub => simp_all
      | shrLoan hsource htarget hsub => simp only [reduceCtorEq] at *
      | box hsource htarget hsub => simp only [reduceCtorEq] at *
      | tuple hsource htarget hlen hcomponents => simp only [reduceCtorEq] at *
      | bot hsource htarget hcompat => simp_all
      | mutBorrowDeadRight htarget hdead hcompat => simp_all
      | shrBorrowDeadRight htarget hdead hcompat => simp_all
      | shrLoanLeft hsource htarget hsub => simp only [reduceCtorEq] at *
      | mutLoanRight hsource htarget hsub => simp_all
      | shrLoanRight hsource htarget hsub => simp_all
      | adt => simp only [reduceCtorEq] at *
      | cons => simp only [reduceCtorEq] at *
      | consAdt => simp only [reduceCtorEq] at *
      | adtStruct => simp only [reduceCtorEq] at *

  | fieldCons hv hlookup hP hPi hinner =>
      cases hshared with
      | mutLoanDeadLeft hsource htarget hdead hsub =>
          injection hsource with hβ hτ
          subst_vars
          exact (hnotDead hdead).elim
      | refl heq => simp_all
      | mutBorrow hsource htarget hge hcompat hsub => simp only [reduceCtorEq] at *
      | shrBorrow hsource htarget hge hsub => simp only [reduceCtorEq] at *
      | mutLoan hsource htarget hge hsub => simp_all
      | shrLoan hsource htarget hsub => simp only [reduceCtorEq] at *
      | box hsource htarget hsub => simp only [reduceCtorEq] at *
      | tuple hsource htarget hlen hcomponents => simp only [reduceCtorEq] at *
      | bot hsource htarget hcompat => simp_all
      | mutBorrowDeadRight htarget hdead hcompat => simp_all
      | shrBorrowDeadRight htarget hdead hcompat => simp_all
      | shrLoanLeft hsource htarget hsub => simp only [reduceCtorEq] at *
      | mutLoanRight hsource htarget hsub => simp_all
      | shrLoanRight hsource htarget hsub => simp_all
      | adt => simp only [reduceCtorEq] at *
      | cons => simp only [reduceCtorEq] at *
      | consAdt => simp only [reduceCtorEq] at *
      | adtStruct => simp only [reduceCtorEq] at *

theorem _root_.BorrowCheck.BC.SharedSubtype.access_usableMutLoan_base {Δ : TyVarCtx}
    {Γ : LftCtx} {β : Option Lifetime} {τ_view σ τ : BC.Value}
    {P : BC.Projs} {k : BC.Capa} {Pi : BC.PathElems}
    (hΓ : LftCtxWellFormed Γ)
    (hnotDead : ¬ BC.LftDead Γ β)
    (hall : BC.Value.AllValidLifetimes Γ σ)
    (hshared : BC.SharedSubtype D Δ.toBC Γ (.mutLoan β τ_view) σ)
    (hacc : BC.Access Γ σ P k τ Pi) :
    P = [] ∧ BC.SharedSubtype D Δ.toBC Γ (.mutLoan β τ_view) τ := by
  rcases hshared.access_usableMutLoan hΓ hnotDead hall hacc with
    ⟨hP, hτ, hPi⟩ |
      ⟨δ, σ_inner, Pi_inner, hσ, hPi,
        haccInner, hinner⟩
  · subst τ
    exact ⟨hP, hshared⟩
  · have hallInner : BC.Value.AllValidLifetimes Γ σ_inner := by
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
      simp only [reduceCtorEq] at *
  | adt => simp only [reduceCtorEq] at *
  | cons =>
      simp only [reduceCtorEq] at *
  | consAdt => simp only [reduceCtorEq] at *
  | adtStruct => simp only [reduceCtorEq] at *

theorem Env.WellFormedAndLive.sharedSubtype_refl {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {ρ : Path} {v : Value} {τ : BC.Value}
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
      obtain ⟨_, hreadWf⟩ := hroot.read hinner
      exact hreadWf.shared_toBC hwf.declsWf

/-- Membership in the future-view list of a loan is a BC subtype of the base
    future type. -/
theorem subtypeSequence.mem_subtype {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hseq : subtypeSequence D Δ Γ Α τ_f τs)
    {τ : BC.Value} (hτ : τ ∈ τ_f :: τs) :
    BC.Subtype D Δ.toBC Γ Α τ_f τ := by
  induction τs generalizing τ_f with
  | nil =>
      simp at hτ
      subst τ
      exact .refl rfl
  | cons τ₁ τs ih =>
      rcases List.mem_cons.mp hτ with rfl | hτ
      · exact .refl rfl
      · exact BC.Subtype.trans hseq.1 (ih hseq.2 hτ)

/-- A value typed at a loan's base future type shared-subtypes every stored
    future view of that loan. -/
theorem HasType.sharedView {Δ : TyVarCtx} {Γ : LftCtx} {Αwf Α Α' : BC.LftSet}
    {allowDead : Bool} {v : Value}
    {τ_f τ_view : BC.Value} {τ_seq : List BC.Value}
    (hD : D.WellFormed) (hwf : v.WellFormed D Δ Γ Αwf allowDead)
    (hwfτ : BC.Value.WellFormed D Δ.toBC τ_f)
    (hseq : subtypeSequence D Δ Γ Α τ_f τ_seq)
    (hmem : τ_view ∈ τ_f :: τ_seq)
    (h : HasType D Δ Γ Α' v τ_f) :
    SharedSubtypeVT D Δ Γ v τ_view := by
  obtain ⟨τ', hto, hsub⟩ := h
  have hbase : SharedSubtypeVT D Δ Γ v v.toBC := hwf.shared_toBC hD
  have hwfBC : BC.Value.WellFormed D Δ.toBC v.toBC := hwf.toBC
  rw [hto.toBC_eq] at hbase hwfBC
  have hf : SharedSubtypeVT D Δ Γ v τ_f :=
    SharedSubtypeVT.trans hD hwf hbase (hsub.toShared hD hwfBC)
  exact SharedSubtypeVT.trans hD hwf hf
    ((hseq.mem_subtype hmem).toShared hD hwfτ)

/-- Head inversion of `BC.SharedSubtype` at a *mutable loan source*.

    This is the liveness-free counterpart of
    `BC.SharedSubtype.access_usableMutLoan`: it does not assume `β` alive, and
    therefore keeps `SharedSubtype-MutableLoan-Dead-Left` as a last alternative
    instead of refuting it. In the first two alternatives a BC access into `σ`
    has something *strictly smaller* left to do; in the middle three `σ` admits
    no BC access at all beyond `PlaceProj-Base`. -/
theorem _root_.BorrowCheck.BC.SharedSubtype.mutLoan_source_inv {Δ : TyVarCtx}
    {Γ : LftCtx} {β : Option Lifetime} {τ_view σ : BC.Value}
    (h : BC.SharedSubtype D Δ.toBC Γ (.mutLoan β τ_view) σ) :
    (∃ β' σ', σ = .mutLoan β' σ' ∧
        (BC.SharedSubtype D Δ.toBC Γ τ_view σ' ∨
         BC.SharedSubtype D Δ.toBC (Γ.kill β') (.mutLoan β τ_view) σ')) ∨
    (∃ ρ σ', σ = .shrLoan ρ σ' ∧
        BC.SharedSubtype D Δ.toBC Γ (.mutLoan β τ_view) σ') ∨
    (∃ τ_b, σ = .bot τ_b) ∨
    (∃ α τ_p τ_c, σ = .mutBorrow α τ_p τ_c ∧ BC.LftDead Γ α) ∨
    (∃ α τ', σ = .shrBorrow α τ' ∧ BC.LftDead Γ α) ∨
    (BC.LftDead Γ β ∧ BC.SharedSubtype D Δ.toBC Γ τ_view σ) := by
  cases h with
  | refl heq =>
      subst heq
      exact Or.inl ⟨_, _, rfl, Or.inl (.refl rfl)⟩
  | mutLoan hsource htarget hle hsub =>
      injection hsource with hβ hτ
      subst_vars
      exact Or.inl ⟨_, _, rfl, Or.inl hsub⟩
  | mutLoanRight hsource htarget hsub =>
      subst hsource
      exact Or.inl ⟨_, _, htarget, Or.inr hsub⟩
  | shrLoanRight hsource htarget hsub =>
      subst hsource
      exact Or.inr (Or.inl ⟨_, _, htarget, hsub⟩)
  | bot hsource htarget hcompat =>
      exact Or.inr (Or.inr (Or.inl ⟨_, htarget⟩))
  | mutBorrowDeadRight htarget hdead hcompat =>
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, htarget, hdead⟩)))
  | shrBorrowDeadRight htarget hdead hcompat =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, htarget, hdead⟩))))
  | mutLoanDeadLeft hsource htarget hdead hsub =>
      injection hsource with hβ hτ
      subst_vars
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hdead, hsub⟩))))
  | mutBorrow hsource htarget hge hcompat hsub => simp only [reduceCtorEq] at *
  | shrBorrow hsource htarget hge hsub => simp only [reduceCtorEq] at *
  | shrLoan hsource htarget hsub => simp only [reduceCtorEq] at *
  | box hsource htarget hsub => simp only [reduceCtorEq] at *
  | tuple hsource htarget hlen hcomponents => simp only [reduceCtorEq] at *
  | shrLoanLeft hsource htarget hsub => simp only [reduceCtorEq] at *
  | adt => simp only [reduceCtorEq] at *
  | cons => simp only [reduceCtorEq] at *
  | consAdt => simp only [reduceCtorEq] at *
  | adtStruct => simp only [reduceCtorEq] at *

/-- A depth-indexed copy of `BC.Access`.

    `BC.Access` lives in `Prop`, so a derivation cannot be measured directly;
    `placeEval_shared_subtype` nevertheless has to induct on *how big the BC
    access derivation is*, because the `PlaceProj-CyclicMutableLoan` jump
    consumes no place projection and resets the `SharedSubtypeVT` derivation —
    only the BC access is guaranteed to shrink (BC must have taken
    `PlaceProj-Enter-MutableLoan` to look through the loan the cyclic loan
    presents). This mirror carries that measure as an explicit fuel. -/
inductive AccessFuel (Γ : LftCtx) :
    Nat → BC.Value → BC.Projs → BC.Capa → BC.Value → BC.PathElems → Prop where
  | base : ∀ {n : Nat} {τ τ' : BC.Value} {ps : BC.Projs} {ps' : BC.PathElems}
      {k : BC.Capa},
      ps = [] → τ' = τ → ps' = [] → AccessFuel Γ n τ ps k τ' ps'
  | derefBox : ∀ {n : Nat} {v τ' τ : BC.Value} {ps P : BC.Projs}
      {ps' Pi : BC.PathElems} {k : BC.Capa},
      v = .box τ →
      ps = BC.Proj.deref :: P →
      ps' = BC.PathElem.deref :: Pi →
      AccessFuel Γ n τ P k τ' Pi →
      AccessFuel Γ (n + 1) v ps k τ' ps'
  | derefMutBorrow : ∀ {n : Nat} {v τ' : BC.Value} {α : Lifetime}
      {τ_p τ_c : BC.Value} {ps P : BC.Projs} {ps' Pi : BC.PathElems} {k : BC.Capa},
      v = .mutBorrow (some α) τ_p τ_c →
      ps = BC.Proj.deref :: P →
      ps' = BC.PathElem.deref :: Pi →
      (k = .mut ∨ k = .immut ∨ k = .noShrDeref ∨
        ∃ β, k = .deref β ∧ BC.LftLe Γ (some β) (some α)) →
      AccessFuel Γ n τ_c P k τ' Pi →
      AccessFuel Γ (n + 1) v ps k τ' ps'
  | derefSharedBorrow : ∀ {n : Nat} {v τ' τ : BC.Value} {α : Lifetime}
      {ps P : BC.Projs} {ps' Pi : BC.PathElems} {k : BC.Capa},
      v = .shrBorrow (some α) τ →
      ps = BC.Proj.deref :: P →
      ps' = BC.PathElem.deref :: Pi →
      (k = .immut ∨ ∃ β, k = .deref β ∧ BC.LftLe Γ (some β) (some α)) →
      AccessFuel Γ n τ P k τ' Pi →
      AccessFuel Γ (n + 1) v ps k τ' ps'
  | enterMutableLoan : ∀ {n : Nat} {v τ' τ : BC.Value} {α : Option Lifetime}
      {ps P : BC.Projs} {ps' Pi : BC.PathElems} {k : BC.Capa},
      v = .mutLoan α τ →
      BC.LftDead Γ α →
      ps = P →
      ps' = BC.PathElem.loan :: Pi →
      AccessFuel Γ n τ P k τ' Pi →
      AccessFuel Γ (n + 1) v ps k τ' ps'
  | enterSharedLoan : ∀ {n : Nat} {v τ' τ : BC.Value} {ρ : Option Lifetime}
      {ps P : BC.Projs} {ps' Pi : BC.PathElems} {k : BC.Capa},
      v = .shrLoan ρ τ →
      k ≠ .mut →
      ps = P →
      ps' = BC.PathElem.loan :: Pi →
      AccessFuel Γ n τ P k τ' Pi →
      AccessFuel Γ (n + 1) v ps k τ' ps'
  | fieldTuple : ∀ {n : Nat} {v τ τ' : BC.Value} {τs : List BC.Value} {i : Nat}
      {ps P : BC.Projs} {ps' Pi : BC.PathElems} {k : BC.Capa},
      v = .tuple τs →
      τs[i]? = some τ →
      ps = BC.Proj.field i :: P →
      ps' = BC.PathElem.field i :: Pi →
      AccessFuel Γ n τ P k τ' Pi →
      AccessFuel Γ (n + 1) v ps k τ' ps'
  | fieldCons : ∀ {n : Nat} {v τ' υ_f : BC.Value} {T : String} {m : Nat}
      {αs : List (Option Lifetime)} {τs υs : List BC.Value} {f : Nat}
      {ps P : BC.Projs} {ps' Pi : BC.PathElems} {k : BC.Capa},
      v = .cons T m αs τs υs →
      υs[f]? = some υ_f →
      ps = BC.Proj.field f :: P →
      ps' = BC.PathElem.field f :: Pi →
      AccessFuel Γ n υ_f P k τ' Pi →
      AccessFuel Γ (n + 1) v ps k τ' ps'

theorem AccessFuel.toAccess {Γ : LftCtx} {n : Nat} {σ τ : BC.Value}
    {P : BC.Projs} {k : BC.Capa} {Pi : BC.PathElems}
    (h : AccessFuel Γ n σ P k τ Pi) : BC.Access Γ σ P k τ Pi := by
  induction h with
  | base hp hτ hp' => exact .base hp hτ hp'
  | derefBox hv hp hp' _ ih => exact .derefBox hv hp hp' ih
  | derefMutBorrow hv hp hp' hallow _ ih => exact .derefMutBorrow hv hp hp' hallow ih
  | derefSharedBorrow hv hp hp' hallow _ ih => exact .derefSharedBorrow hv hp hp' hallow ih
  | enterMutableLoan hv hd hp hp' _ ih => exact .enterMutableLoan hv hd hp hp' ih
  | enterSharedLoan hv hk hp hp' _ ih => exact .enterSharedLoan hv hk hp hp' ih
  | fieldTuple hv hl hp hp' _ ih => exact .fieldTuple hv hl hp hp' ih
  | fieldCons hv hl hp hp' _ ih => exact .fieldCons hv hl hp hp' ih

theorem _root_.BorrowCheck.BC.Access.fuel {Γ : LftCtx} {σ τ : BC.Value}
    {P : BC.Projs} {k : BC.Capa} {Pi : BC.PathElems}
    (h : BC.Access Γ σ P k τ Pi) : ∃ n, AccessFuel Γ n σ P k τ Pi := by
  induction h with
  | base hp hτ hp' => exact ⟨0, .base hp hτ hp'⟩
  | derefBox hv hp hp' _ ih =>
      obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .derefBox hv hp hp' hn⟩
  | derefMutBorrow hv hp hp' hallow _ ih =>
      obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .derefMutBorrow hv hp hp' hallow hn⟩
  | derefSharedBorrow hv hp hp' hallow _ ih =>
      obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .derefSharedBorrow hv hp hp' hallow hn⟩
  | enterMutableLoan hv hd hp hp' _ ih =>
      obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .enterMutableLoan hv hd hp hp' hn⟩
  | enterSharedLoan hv hk hp hp' _ ih =>
      obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .enterSharedLoan hv hk hp hp' hn⟩
  | fieldTuple hv hl hp hp' _ ih =>
      obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .fieldTuple hv hl hp hp' hn⟩
  | fieldCons hv hl hp hp' _ ih =>
      obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .fieldCons hv hl hp hp' hn⟩

end BorrowCheck.LLBCA

end
