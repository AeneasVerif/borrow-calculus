import BorrowCheck.LLBCA.Proofs.Sim.Access
import BorrowCheck.LLBCA.Proofs.Sim.BorrowDep
import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeTrans
import BorrowCheck.LLBCA.Proofs.Typing.ToCompat
import BorrowCheck.LLBCA.Proofs.RetargetSharedUnique

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

private theorem BC.Values.AllValidLifetimes.get {Γ : LftCtx}
    {τs : List BC.Value} (h : BC.Values.AllValidLifetimes Γ τs)
    (i : Nat) (hi : i < τs.length) :
    BC.Value.AllValidLifetimes Γ τs[i] := by
  induction τs generalizing i with
  | nil => simp at hi
  | cons τ τs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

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
      simp_all
  | adt => simp_all
  | cons =>
      simp_all
  | consAdt => simp_all
  | adtStruct => simp_all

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
      exact (hroot.read hinner).shared_toBC hwf.declsWf

/-- Membership in the future-view list of a loan is a BC subtype of the base
    future type. -/
theorem subtypeSequence.mem_subtype {Δ : TyVarCtx} {Γ : LftCtx}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hseq : subtypeSequence D Δ Γ τ_f τs)
    {τ : BC.Value} (hτ : τ ∈ τ_f :: τs) :
    BC.Subtype D Δ.toBC Γ τ_f τ := by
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
theorem HasType.sharedView {Δ : TyVarCtx} {Γ : LftCtx} {v : Value}
    {τ_f τ_view : BC.Value} {τ_seq : List BC.Value}
    (hD : D.WellFormed) (hwf : v.WellFormed D Δ Γ)
    (hwfτ : BC.Value.WellFormed D Δ.toBC τ_f)
    (hseq : subtypeSequence D Δ Γ τ_f τ_seq)
    (hmem : τ_view ∈ τ_f :: τ_seq)
    (h : HasType D Δ Γ v τ_f) :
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
    instead of refuting it.  In the first two alternatives a BC access into `σ`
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
  | mutBorrow hsource htarget hge hcompat hsub => simp_all
  | shrBorrow hsource htarget hge hsub => simp_all
  | shrLoan hsource htarget hsub => simp_all
  | box hsource htarget hsub => simp_all
  | tuple hsource htarget hlen hcomponents => simp_all
  | shrLoanLeft hsource htarget hsub => simp_all
  | adt => simp_all
  | cons => simp_all
  | consAdt => simp_all
  | adtStruct => simp_all

/-- A depth-indexed copy of `BC.Access`.

    `BC.Access` lives in `Prop`, so a derivation cannot be measured directly;
    `placeEval_shared_subtype` nevertheless has to induct on *how big the BC
    access derivation is*, because the `PlaceProj-CyclicMutableLoan` jump
    consumes no place projection and resets the `SharedSubtypeVT` derivation —
    only the BC access is guaranteed to shrink (BC must have taken
    `PlaceProj-Enter-MutableLoan` to look through the loan the cyclic loan
    presents).  This mirror carries that measure as an explicit fuel. -/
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

set_option maxHeartbeats 3000000 in
/-- The lexicographic measure is `(n, |Ω.loanSet| - |V|)`: `n` is the BC access
    fuel, and `V` is the set of cyclic mutable loans already jumped through by
    `PlaceProj-CyclicMutableLoan`.  `Env.ZeroReach Ω V v` (see
    `Proofs/Sim/BorrowDep.lean`) says every mutable or cyclic mutable loan still
    reachable from `v` without crossing an indirection is at borrow-distance `0`
    from every identifier of `V`; `Env.BorrowDepAcyclic` then forbids revisiting
    one, so `V` strictly grows at every jump.

    Every step that leaves the access fuel unchanged extends the environment read
    path by a `.bot` or a `.loan`, neither of which `PathElems.derefCount`
    counts, so `Env.ZeroReach` survives them (`Env.ZeroReach.elem`).  Every step
    that consumes fuel resets `V` to `∅`. -/
private theorem placeEval_shared_subtype_aux {Δ : TyVarCtx} :
    ∀ (n m : Nat) {Γ : LftCtx} {Ω : Env} {V : Finset LoanId}
      {σ : BC.Value} {P : BC.Projs} {k : BC.Capa} {k' : Capa}
      {τ : BC.Value} {Pi : BC.PathElems},
    Env.WellFormedAndLive D Δ Γ Ω →
    Ω.BorrowDepAcyclic → V ⊆ Ω.loanSet → Ω.loanSet.card - V.card ≤ m →
    AccessFuel Γ n σ P k τ Pi → Capa.Sim k k' → ∀ (v : Value),
    SharedSubtypeVT D Δ Γ v σ →
    ∀ (P₀ : BC.Projs), P = P₀ → ∀ (σ₀ : BC.Value), σ = σ₀ →
    ∀ (pre ρ : Path),
      Value.AllValidLifetimes Γ v → BC.Value.AllValidLifetimes Γ σ → EnvRead Ω ρ v →
      Env.ZeroReach Ω V v →
    ∃ v_a π',
      PlaceEval Γ Ω pre v P k' v_a π' ∧
      SharedSubtypeVT D Δ Γ v_a τ ∧ Value.AllValidLifetimes Γ v_a := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n decr => {
  intro m
  induction m using Nat.strong_induction_on with
  | h m decrV => {
  intro Γ Ω V σ P k k' τ Pi hwf hacyc hVsub hVcard hacc hcap v hrel P₀ hP₀ σ₀ hσ₀
  intro pre ρ hal halσ hread hzr
  subst P
  have hVempty : (∅ : Finset LoanId) ⊆ Ω.loanSet := Finset.empty_subset _
  have hCardEmpty : Ω.loanSet.card - (∅ : Finset LoanId).card ≤ Ω.loanSet.card := by
    simp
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
      | @fieldTuple nInner _ targetTy _ targetTypes tupleIndex
          _ innerP _ innerPi _ hv hlookup hP hPi hinner =>
          injection hv
          subst_vars
          obtain ⟨hiTarget, hgetTarget⟩ :=
            List.getElem?_eq_some_iff.mp hlookup
          have hiValue : tupleIndex < vs.length := by omega
          rw [← hgetTarget] at hinner
          obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
            decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅)
              hwf hacyc hVempty hCardEmpty hinner hcap vs[tupleIndex]
              (hcomponents tupleIndex hiValue)
              _ rfl targetTypes[tupleIndex] rfl
              (pre ++ [PathElem.field tupleIndex]) _
              (Values.AllValidLifetimes.get hal tupleIndex hiValue)
              (BC.Values.AllValidLifetimes.get halσ tupleIndex hiTarget)
              (hread.append
                (Read.fieldTuple rfl
                  (List.getElem?_eq_getElem hiValue) rfl
                  (Read.base rfl rfl)))
              Env.ZeroReach.empty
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
            decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅)
              hwf hacyc hVempty hCardEmpty hinner hcap v_c hcur _ rfl τ'_c rfl
              (pre ++ [PathElem.deref]) _
              hal.2.2.2 halσ.2.2
              (hread.append
                (Read.derefMutBorrow rfl rfl (Read.base rfl rfl)))
              Env.ZeroReach.empty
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
      | @derefSharedBorrow nInner source target innerTy lifetime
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
            decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅)
              hwf hacyc hVempty hCardEmpty hacc_inner hcap v_prefix hprefixRel'
              P_inner rfl τ' rfl
              π_prefix ρ_a
              (hwf.allLive_read hreal) halσ.2 hreal Env.ZeroReach.empty
          obtain ⟨hallow', hpePrefix'⟩ :
              (k' = .immut ∨
                ∃ δ, k' = .deref δ ∧ BC.LftLe _ δ α₀) ∧
              PlaceEval _ Ω (π_l ++ [PathElem.loan])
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
            decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅)
              hwf hacyc hVempty hCardEmpty hacc_inner hcap v_inner hinner _ rfl τ' rfl
              (pre ++ [PathElem.loan]) _
              hal.2 halσ.2
              (hread.append
                (Read.shrLoan rfl rfl (Read.base rfl rfl)))
              Env.ZeroReach.empty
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
            decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅)
              hwf hacyc hVempty hCardEmpty hacc_inner hcap v_inner hinner _ rfl τ' rfl
              (pre ++ [PathElem.deref]) _
              hal halσ
              (hread.append
                (Read.derefBox rfl rfl (Read.base rfl rfl)))
              Env.ZeroReach.empty
          exact ⟨v_a, π', PlaceEval.derefBox rfl rfl hpe, hrel, hal_a⟩
      | _ =>
          clear decr
          simp_all
  | botEnter hv hinner ih =>
      subst hv
      obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
        ih hwf _ hσ₀
          (pre ++ [PathElem.bot]) _ hal halσ
          (hread.append
            (Read.bot rfl rfl (Read.base rfl rfl)))
          (hzr.elem (Read.bot rfl rfl (Read.base rfl rfl)) rfl) hacc hinner
      exact ⟨v_a, π', PlaceEval.enterVirtualBottom rfl hpe, hrel, hal_a⟩
  | shrLoanLeft hv hinner ih =>
      subst hv
      obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
        ih hwf _ hσ₀
          (pre ++ [PathElem.loan]) _ hal.2 halσ
          (hread.append
            (Read.shrLoan rfl rfl (Read.base rfl rfl)))
          (hzr.elem (Read.shrLoan rfl rfl (Read.base rfl rfl)) rfl) hacc hinner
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
          (pre ++ [PathElem.loan]) _
          hal.2.2.1 halσ
          (hread.append
            (Read.virtualMutLoan rfl rfl (Read.base rfl rfl)))
          (hzr.elem (Read.virtualMutLoan rfl rfl (Read.base rfl rfl)) rfl)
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
          exact decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅)
            hwf hacyc hVempty hCardEmpty hacc_inner hcap v_inner hinner P₀ rfl τ' rfl
            pre ρ hal halσ.2 hread Env.ZeroReach.empty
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
  | cyclicMutBorrow hv hσ hge hp hshared =>
      /- A cyclic mutable borrow is a *dead* mutable borrow that still holds
         its value, so this case mirrors `deadMutBorrow`: `Value.WellFormed`
         gives `LftDead Γ α`, `hge` pushes it down to the BC lifetime `β`, and
         the BC view is live, so BC cannot dereference it. -/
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
          exact (hwf.lftWf.not_live_of_dead
            (BC.LftDead.leDead hsourceWf.2.1 hge) halσ.1).elim
      | _ =>
          clear decr
          simp_all
  | @cyclicMutLoan _ _ _ vis ℓ α β τ_f τ_view τ_seq hv hmem hshared =>
      /- A cyclic mutable loan stores no value: the value that belongs here is
         the content `v_c` of the matching cyclic mutable borrow, which
         `PlaceProj-CyclicMutableLoan` reaches.  `Env.WellFormed.cmlToCmb` types
         `v_c` at the loan's *base* future type `τ_f`, and `subtypeSequence`
         raises that to the view `τ_view` the shared subtyping picked.

         Termination: the jump consumes no place projection and replaces the
         `SharedSubtypeVT` derivation by a fresh one, so the only measure that
         can pay for it is the BC access `hacc` — which is exactly why this proof
         inducts on `AccessFuel` rather than on `sizeOf σ`. -/
      subst hv
      subst σ₀
      have hcmlWf := hwf.wellFormed_of_envRead hread
      obtain ⟨π_b, β_b, τ_bp, τ_bc, v_c, hborrow, hty⟩ := hwf.cmlToCmb hread
      have hreadC := hborrow.append
        (Read.cyclicMutBorrow (v := Value.cyclicMutBorrow ℓ β_b τ_bp τ_bc v_c)
          rfl rfl (Read.base rfl rfl))
      have halC := hwf.allLive_read hreadC
      have hwfC := hwf.wellFormed_of_envRead hreadC
      have hviewC :=
        HasType.sharedView hwf.declsWf hwfC hcmlWf.2.2.1 hcmlWf.2.1 hmem hty
      rcases hshared.mutLoan_source_inv with
        ⟨β', σ', hσ, hcase⟩ | ⟨ρ', σ', hσ, hsub⟩ | ⟨τ_b, hσ⟩ |
        ⟨α_b, τ_p', τ_c', hσ, hdeadb⟩ | ⟨α_b, τ_b, hσ, hdeadb⟩ |
        ⟨hdeadβ, hsub⟩
      · -- BC sees a mutable loan: only `PlaceProj-Enter-MutableLoan` gets past it
        subst hσ
        cases hacc with
        | base hP hτ hPi =>
            subst hP
            subst hτ
            subst hPi
            exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
        | @enterMutableLoan nInner _ _ _ _ ps Pin ps' Piin capa
            hvσ hdead hP hPi hinner =>
            subst hP
            subst hPi
            injection hvσ with hβ' hσ'
            subst hβ'
            subst hσ'
            rcases hcase with hsub | hsub
            · obtain ⟨v_a, π', hpe, hrelA, halA⟩ :=
                decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅) hwf hacyc hVempty hCardEmpty hinner hcap v_c
                  (SharedSubtypeVT.trans hwf.declsWf hwfC hviewC hsub)
                  P₀ rfl _ rfl
                  (π_b ++ [PathElem.cycle]) (π_b ++ [PathElem.cycle])
                  halC halσ.2 hreadC Env.ZeroReach.empty
              exact ⟨v_a, π', .cyclicMutLoan rfl hborrow hpe, hrelA, halA⟩
            · exact decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅) hwf hacyc hVempty hCardEmpty hinner hcap _
                (.cyclicMutLoan rfl hmem
                  (hsub.mono (BC.Ctx.Le.kill_dead hdead)))
                P₀ rfl _ rfl pre ρ hal halσ.2 hread Env.ZeroReach.empty
        | _ =>
            clear decr
            simp_all
      · -- BC sees a shared loan wrapped around the loan: step through it
        subst hσ
        cases hacc with
        | base hP hτ hPi =>
            subst hP
            subst hτ
            subst hPi
            exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
        | @enterSharedLoan nInner _ _ _ _ ps Pin ps' Piin capa
            hvσ hk hP hPi hinner =>
            subst hP
            subst hPi
            injection hvσ with hρ hσ'
            subst hρ
            subst hσ'
            exact decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅) hwf hacyc hVempty hCardEmpty hinner hcap _
              (.cyclicMutLoan rfl hmem hsub)
              P₀ rfl _ rfl pre ρ hal halσ.2 hread Env.ZeroReach.empty
        | _ =>
            clear decr
            simp_all
      · -- a bottom type admits no projection
        subst hσ
        cases hacc with
        | base hP hτ hPi =>
            subst hP
            subst hτ
            subst hPi
            exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
        | _ =>
            clear decr
            simp_all
      · -- `SharedSubtype-MutableBorrow-Dead-Right`: BC cannot dereference it
        subst hσ
        cases hacc with
        | base hP hτ hPi =>
            subst hP
            subst hτ
            subst hPi
            exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
        | derefMutBorrow hvσ hP hPi hallow hinner =>
            injection hvσ with hα' hτp hτc
            subst_vars
            exact (hwf.lftWf.not_live_of_dead hdeadb halσ.1).elim
        | _ =>
            clear decr
            simp_all
      · -- `SharedSubtype-SharedBorrow-Dead-Right`: likewise
        subst hσ
        cases hacc with
        | base hP hτ hPi =>
            subst hP
            subst hτ
            subst hPi
            exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
        | derefSharedBorrow hvσ hP hPi hallow hinner =>
            injection hvσ with hα' hτ'
            subst_vars
            exact (hwf.lftWf.not_live_of_dead hdeadb halσ.1).elim
        | _ =>
            clear decr
            simp_all
      · /- `SharedSubtype-MutableLoan-Dead-Left`: the shared view's lifetime `β`
           is dead, so the loan has already disappeared at the BC level and BC
           may project into `σ` without ever taking
           `PlaceProj-Enter-MutableLoan`.  The jump is still forced on the
           LLBC^α side, and the BC access does *not* shrink — this is the step
           the *second* component of the measure pays for.

           `Env.ZeroReach` says every loan still reachable from the current value
           without crossing an indirection is at borrow-distance `0` from every
           identifier already jumped through, so `Env.BorrowDepAcyclic` forbids
           `ℓ` from being one of them (`Env.ZeroReach.not_mem`); adding it to `V`
           strictly shrinks `|Ω.loanSet| - |V|`.  The hypothesis is
           re-established at the jump target by `Env.ZeroReach.jump`. -/
        have hrelC := SharedSubtypeVT.trans hwf.declsWf hwfC hviewC hsub
        have hloanId :
            (Value.cyclicMutLoan vis ℓ α τ_f τ_seq).toMutOrCyclicLoan = some ℓ :=
          rfl
        have hnotMem : ℓ ∉ V := Env.ZeroReach.not_mem hacyc hzr hloanId
        have hmemΩ : ℓ ∈ Ω.loanSet :=
          hread.loanSet_subset
            (by simpa [Value.loanSet] using
              Value.toMutOrCyclicLoan_mem_loans hloanId)
        obtain ⟨v_a, π', hpe, hrelA, halA⟩ :=
          decrV _ (lt_of_lt_of_le
              (Env.ZeroReach.card_lt hVsub hmemΩ hnotMem) hVcard)
            hwf hacyc (Env.ZeroReach.insert_subset hVsub hread hloanId)
            (le_refl _) hacc hcap v_c hrelC P₀ rfl _ rfl
            (π_b ++ [PathElem.cycle]) (π_b ++ [PathElem.cycle])
            halC halσ hreadC (Env.ZeroReach.jump hzr hborrow rfl hloanId)
        exact ⟨v_a, π', .cyclicMutLoan rfl hborrow hpe, hrelA, halA⟩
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
          hwf.lftWf hnotDead halσ hacc.toAccess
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
          hwf.lftWf hnotDead halσ hacc.toAccess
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
      | @enterMutableLoan nInner source targetValue targetInner
          targetLifetime ps P ps' targetPi capa
          hv hdead hP hPi haccInner =>
          subst hP
          subst hPi
          injection hv
          subst_vars
          have hreadInner :
              EnvRead Ω (ρ ++ [PathElem.loan]) v_inner :=
            hread.append
              (Read.fakeMutLoan rfl rfl (Read.base rfl rfl))
          obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
            decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅)
              hwf hacyc hVempty hCardEmpty haccInner hcap v_inner hinner
              P₀ rfl targetInner rfl
              (pre ++ [PathElem.loan])
              (ρ ++ [PathElem.loan])
              hal.2 halσ.2 hreadInner Env.ZeroReach.empty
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
      | @enterMutableLoan nInner source targetValue targetInner
          targetLifetime ps P ps' targetPi capa
          hv hdead hP hPi haccInner =>
          subst hP
          subst hPi
          injection hv
          subst_vars
          have hinnerΓ :=
            hinner.mono (BC.Ctx.Le.kill_dead hdead)
          exact decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅)
            hwf hacyc hVempty hCardEmpty haccInner hcap _ hinnerΓ
            P₀ rfl targetInner rfl pre ρ
            hal halσ.2 hread Env.ZeroReach.empty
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
          (pre ++ [PathElem.bot]) _
          hal.2.2.2 halσ
          (hread.append
            (Read.deadMutBorrow rfl rfl (Read.base rfl rfl)))
          (hzr.elem (Read.deadMutBorrow rfl rfl (Read.base rfl rfl)) rfl)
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
          (pre ++ [PathElem.bot]) _
          hal.2.2 halσ
          (hread.append
            (Read.deadShrBorrow rfl rfl (Read.base rfl rfl)))
          (hzr.elem (Read.deadShrBorrow rfl rfl (Read.base rfl rfl)) rfl)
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
          (pre ++ [PathElem.loan]) _
          hal.2 halσ
          (hread.append
            (Read.fakeMutLoan rfl rfl (Read.base rfl rfl)))
          (hzr.elem (Read.fakeMutLoan rfl rfl (Read.base rfl rfl)) rfl)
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
  | @cons _ _ _ T n consFlag βs τs' αs' τs'' vs μs
      hv hσ hcompat hlen hcomponents ih =>
      subst hv
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl, hwhole, hal⟩
      | @fieldCons nInner _ _ _ _ _ _ _ fieldValues fieldIndex _ innerP _ innerPi _
          hv hlookup hP hPi hinner =>
          injection hv
          subst_vars
          obtain ⟨hiTarget, hgetTarget⟩ :=
            List.getElem?_eq_some_iff.mp hlookup
          have hiValue : fieldIndex < vs.length := by omega
          rw [← hgetTarget] at hinner
          obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
            decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅)
              hwf hacyc hVempty hCardEmpty hinner hcap vs[fieldIndex]
              (hcomponents fieldIndex hiValue)
              _ rfl fieldValues[fieldIndex] rfl
              (pre ++ [PathElem.field fieldIndex]) _
              (Values.AllValidLifetimes.get hal.2.2 fieldIndex hiValue)
              (BC.Values.AllValidLifetimes.get halσ.2.2 fieldIndex hiTarget)
              (hread.append
                (Read.fieldAdt rfl
                  (List.getElem?_eq_getElem hiValue) rfl
                  (Read.base rfl rfl)))
              Env.ZeroReach.empty
          exact ⟨v_a, π',
            PlaceEval.fieldAdt rfl
              (List.getElem?_eq_getElem hiValue) rfl hpe,
            hrel, hal_a⟩
      | _ =>
          clear decr
          simp_all
  }
  }

theorem placeEval_shared_subtype {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    {σ : BC.Value} {P : BC.Projs} {k : BC.Capa} {k' : Capa}
    {τ : BC.Value} {Pi : BC.PathElems}
    (hacc : BC.Access Γ σ P k τ Pi) (hcap : Capa.Sim k k') (v : Value)
    (hrel : SharedSubtypeVT D Δ Γ v σ)
    (P₀ : BC.Projs) (hP₀ : P = P₀)
    (σ₀ : BC.Value) (hσ₀ : σ = σ₀) :
    ∀ (pre ρ : Path),
      Value.AllValidLifetimes Γ v → BC.Value.AllValidLifetimes Γ σ → EnvRead Ω ρ v →
    ∃ v_a π',
      PlaceEval Γ Ω pre v P k' v_a π' ∧
      SharedSubtypeVT D Δ Γ v_a τ ∧ Value.AllValidLifetimes Γ v_a := by
  intro pre ρ hal halσ hread
  obtain ⟨n, hn⟩ := hacc.fuel
  exact placeEval_shared_subtype_aux n Ω.loanSet.card (V := ∅) hwf hacyc
    (Finset.empty_subset _) (by simp) hn hcap v hrel P₀ hP₀ σ₀ hσ₀
    pre ρ hal halσ hread Env.ZeroReach.empty

theorem placeEval_shared {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    {σ : BC.Value} {P : BC.Projs} {k : BC.Capa} {τ : BC.Value} {Pi : BC.PathElems}
    (hacc : BC.Access Γ σ P k τ Pi) (v : Value) :
    k = .immut → ∀ (pre ρ : Path), ToBC v σ →
      Value.AllValidLifetimes Γ v → EnvRead Ω ρ v →
    ∃ v_a π',
      PlaceEval Γ Ω pre v P .immut v_a π' ∧
      SharedSubtypeVT D Δ Γ v_a τ ∧ Value.AllValidLifetimes Γ v_a := by
  intro hk pre ρ hto hal hread
  subst k
  exact placeEval_shared_subtype hwf hacyc hacc (.immut rfl rfl) v
    (hwf.sharedSubtype_refl hread hto)
    _ rfl _ rfl pre ρ hal
    (toBC_allLive hal hto) hread

theorem access_shared {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Value} {π : BC.Path}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut τ π) :
    ∃ v π' ρ',
      Place Γ Ω p .immut v π' ∧ SharedSubtypeVT D Δ Γ v τ ∧
      EnvRead Ω ρ' v ∧ Value.AllValidLifetimes Γ v := by
  cases hacc with
  | base hfind hlook hacc hpath =>
      obtain ⟨i_l, v_bind, hf_l, hl_l, hto_eq⟩ := Ω.toBC_resolve hfind hlook
      obtain ⟨pr, hpr, hpr2⟩ := Option.map_eq_some_iff.mp hl_l
      have hal : Value.AllValidLifetimes Γ v_bind :=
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
        placeEval_shared hwf hacyc hacc v_bind rfl
          ⟨i_l, []⟩ ⟨i_l, []⟩ hto hal hread
      obtain ⟨ρ', hread'⟩ := hpe.envRead_output hread
      exact ⟨v, π', ρ', Place.base hf_l hl_l hpe, hrel, hread', hal_v⟩

theorem PlaceEval.then_empty {Ω : Env} {π π' π'' : Path}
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
  | cyclicMutLoan hv hborrow _ ih =>
      exact PlaceEval.cyclicMutLoan hv hborrow (ih hnext)
  | enterVirtualBottom hv _ ih =>
      exact PlaceEval.enterVirtualBottom hv (ih hnext)
  | fieldTuple hv hlookup hP _ ih =>
      exact PlaceEval.fieldTuple hv hlookup hP (ih hnext)

  | fieldAdt hv hlookup hP _ ih =>
      exact PlaceEval.fieldAdt hv hlookup hP (ih hnext)

theorem PlaceEval.enter_output_sharedLoan {Ω : Env} {π π' : Path}
    {v v_l : Value} {P : Projs} {ℓ : LoanId} {α : Option Lifetime}
    (h : PlaceEval Γ Ω π v P .immut (.shrLoan ℓ α v_l) π') :
    PlaceEval Γ Ω π v P .immut v_l (π' ++ [PathElem.loan]) :=
  h.then_empty (PlaceEval.enterSharedLoan rfl (by decide) (PlaceEval.base rfl rfl))

theorem Place.enter_output_sharedLoan {Ω : Env} {p : BC.Place} {π : Path}
    {v_l : Value} {ℓ : LoanId} {α : Option Lifetime}
    (h : Place Γ Ω p .immut (.shrLoan ℓ α v_l) π) :
    Place Γ Ω p .immut v_l (π ++ [PathElem.loan]) := by
  cases h with
  | base hfind hlook hpe =>
      exact Place.base hfind hlook hpe.enter_output_sharedLoan

theorem Place.enter_output_virtualBottom {Ω : Env} {p : BC.Place} {π : Path}
    {v : Value} {τ : BC.Value}
    (h : Place Γ Ω p .immut (.bot (some v) τ) π) :
    Place Γ Ω p .immut v (π ++ [PathElem.bot]) := by
  cases h with
  | base hfind hlook hpe =>
      exact Place.base hfind hlook
        (hpe.then_empty
          (PlaceEval.enterVirtualBottom rfl (PlaceEval.base rfl rfl)))

theorem Place.enter_output_virtualMutLoan {Ω : Env} {p : BC.Place} {π : Path}
    {v : Value} {α_s α : Lifetime} {τ_f : BC.Value}
    {τ_s : List BC.Value}
    (h : Place Γ Ω p .immut (.virtualMutLoan α_s α v τ_f τ_s) π) :
    Place Γ Ω p .immut v (π ++ [PathElem.loan]) := by
  cases h with
  | base hfind hlook hpe =>
      exact Place.base hfind hlook
        (hpe.then_empty
          (PlaceEval.enterVirtualMutLoan rfl
            (Or.inl rfl) (PlaceEval.base rfl rfl)))

theorem Place.enter_output_deadMutBorrow {Ω : Env} {p : BC.Place}
    {π : Path} {v : Value} {α : Option Lifetime}
    {τ_p τ_c : BC.Value}
    (h : Place Γ Ω p .immut
      (.deadMutBorrow α τ_p τ_c (some v)) π) :
    Place Γ Ω p .immut v (π ++ [PathElem.bot]) := by
  cases h with
  | base hfind hlook hpe =>
      exact Place.base hfind hlook
        (hpe.then_empty
          (PlaceEval.enterDeadMutBorrow rfl
            (Or.inl rfl) (PlaceEval.base rfl rfl)))

theorem Place.enter_output_deadShrBorrow {Ω : Env} {p : BC.Place}
    {π : Path} {v : Value} {α : Option Lifetime} {τ : BC.Value}
    (h : Place Γ Ω p .immut
      (.deadShrBorrow α τ (some v)) π) :
    Place Γ Ω p .immut v (π ++ [PathElem.bot]) := by
  cases h with
  | base hfind hlook hpe =>
      exact Place.base hfind hlook
        (hpe.then_empty
          (PlaceEval.enterDeadShrBorrow rfl
            (Or.inl rfl) (PlaceEval.base rfl rfl)))

theorem Place.enter_output_fakeMutLoan {Ω : Env} {p : BC.Place}
    {π : Path} {v : Value} {α : Option Lifetime}
    (h : Place Γ Ω p .immut (.fakeMutLoan α v) π) :
    Place Γ Ω p .immut v (π ++ [PathElem.loan]) := by
  cases h with
  | base hfind hlook hpe =>
      exact Place.base hfind hlook
        (hpe.then_empty
          (PlaceEval.enterFakeMutLoan rfl
            (PlaceEval.base rfl rfl)))

/-- `PlaceProj-CyclicMutableLoan` as an output extension: place evaluation sees
    *through* a cyclic mutable loan and continues from the retained value of the
    matching cyclic mutable borrow, so the output path moves to
    `π_b ++ [cycle]`. -/
theorem Place.enter_output_cyclicMutLoan {Ω : Env} {p : BC.Place}
    {π π_b : Path} {v_c : Value} {vis : Bool} {ℓ : LoanId}
    {α β : Option Lifetime} {τ_f τ_p τ_bc : BC.Value}
    {τ_seq : List BC.Value}
    (h : Place Γ Ω p .immut (.cyclicMutLoan vis ℓ α τ_f τ_seq) π)
    (hborrow : EnvRead Ω π_b (.cyclicMutBorrow ℓ β τ_p τ_bc v_c)) :
    Place Γ Ω p .immut v_c (π_b ++ [PathElem.cycle]) := by
  cases h with
  | base hfind hlook hpe =>
      exact Place.base hfind hlook
        (hpe.then_empty
          (PlaceEval.cyclicMutLoan rfl hborrow (PlaceEval.base rfl rfl)))

theorem Place.envRead {Ω : Env} {p : BC.Place} {k : Capa}
    {v : Value} {π : Path}
    (h : Place Γ Ω p k v π) :
    ∃ ρ, EnvRead Ω ρ v := by
  cases h with
  | @base i v₀ hfind hlook hpe =>
      exact hpe.envRead_output
        (EnvRead.base (π := ⟨i, []⟩) hlook (Read.base rfl rfl))


/-- The measure is `|Ω.loanSet| - |V|`, as in `placeEval_shared_subtype_aux`;
    this judgement has no BC access to shrink, so it is the *only* component.
    Each `PlaceProj-CyclicMutableLoan` jump adds the loan's identifier to `V`,
    and `Env.BorrowDepAcyclic` forbids revisiting one. -/
private theorem Place.normalize_sharedBorrow_aux {Δ : TyVarCtx} :
    ∀ (m : Nat) {Γ : LftCtx} {Ω : Env} {V : Finset LoanId} {p : BC.Place}
      {v : Value} {π : Path} {β : Lifetime} {τ : BC.Value},
    Env.WellFormedAndLive D Δ Γ Ω →
    Ω.BorrowDepAcyclic → V ⊆ Ω.loanSet → Ω.loanSet.card - V.card ≤ m →
    Place Γ Ω p .immut v π →
    SharedSubtypeVT D Δ Γ v (.shrBorrow β τ) →
    Value.AllValidLifetimes Γ v → BC.LftLive Γ β →
    Env.ZeroReach Ω V v →
    ∃ ℓ P α₀ τ₀ α τ_b π_b ρ_b π_l π_a γ v_l v_a,
      Place Γ Ω p .immut (.shrBorrow ℓ P α₀ τ₀ α τ_b) π_b ∧
      BC.SharedSubtype D Δ.toBC Γ τ₀ τ ∧
      BC.LftGe Γ (some α₀) (some β) ∧
      EnvRead Ω ρ_b (.shrBorrow ℓ P α₀ τ₀ α τ_b) ∧
      EnvRead Ω π_l (.shrLoan ℓ γ v_l) ∧
      BC.LftGe Γ γ β ∧
      PlaceEval Γ Ω (π_l ++ [PathElem.loan])
        v_l P (.deref β) v_a π_a ∧
      SharedSubtypeVT D Δ Γ v_a τ := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m decrV =>
  intro Γ Ω V p v π β τ hwf hacyc hVsub hVcard hpl hrel hal hβlive hzr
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
      exact ih hwf hpl.enter_output_virtualBottom hal hβlive
        (hzr.elem (Read.bot rfl rfl (Read.base rfl rfl)) rfl) htarget
  | shrLoanLeft hv hinner ih =>
      subst hv
      exact ih hwf hpl.enter_output_sharedLoan hal.2 hβlive
        (hzr.elem (Read.shrLoan rfl rfl (Read.base rfl rfl)) rfl) htarget
  | deadMutBorrowSkip hv hinner ih =>
      subst hv
      exact ih hwf hpl.enter_output_deadMutBorrow
        hal.2.2.2 hβlive
        (hzr.elem (Read.deadMutBorrow rfl rfl (Read.base rfl rfl)) rfl) htarget
  | deadShrBorrowSkip hv hinner ih =>
      subst hv
      exact ih hwf hpl.enter_output_deadShrBorrow
        hal.2.2 hβlive
        (hzr.elem (Read.deadShrBorrow rfl rfl (Read.base rfl rfl)) rfl) htarget
  | virtualMutLoanSkip hv hinner ih =>
      subst hv
      exact ih hwf hpl.enter_output_virtualMutLoan
        hal.2.2.1 hβlive
        (hzr.elem (Read.virtualMutLoan rfl rfl (Read.base rfl rfl)) rfl) htarget
  | fakeMutLoanSkip hv hinner ih =>
      subst hv
      exact ih hwf hpl.enter_output_fakeMutLoan hal.2 hβlive
        (hzr.elem (Read.fakeMutLoan rfl rfl (Read.base rfl rfl)) rfl) htarget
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
  | @cyclicMutLoan _ _ _ vis ℓ α β_v τ_f τ_view τ_seq hv hmem hshared =>
      /- Five of the six `BC.SharedSubtype` shapes that can present a cyclic
         mutable loan as `shrBorrow (some β) τ` are impossible; the sixth,
         `SharedSubtype-MutableLoan-Dead-Left`, forces the
         `PlaceProj-CyclicMutableLoan` jump and there is no measure that pays
         for it here (this judgement has no BC access to shrink).  See
         `reports/report-cyclic-w7.md` §2. -/
      subst hv
      rcases hshared.mutLoan_source_inv with
        ⟨_, _, hσ, _⟩ | ⟨_, _, hσ, _⟩ | ⟨_, hσ⟩ |
        ⟨_, _, _, hσ, _⟩ | ⟨_, _, hσ, hdeadb⟩ | ⟨hdeadβ, hsub⟩
      · exact absurd (htarget.trans hσ) (by simp)
      · exact absurd (htarget.trans hσ) (by simp)
      · exact absurd (htarget.trans hσ) (by simp)
      · exact absurd (htarget.trans hσ) (by simp)
      · injection (htarget.trans hσ) with hα hτ
        subst hα
        exact absurd hβlive (lftDead_not_live hwf.lftWf hdeadb)
      · /- `SharedSubtype-MutableLoan-Dead-Left`: the loan is transparent at the
           BC level, so the `PlaceProj-CyclicMutableLoan` jump is forced with
           nothing consumed on the BC side.  `Env.ZeroReach` plus
           `Env.BorrowDepAcyclic` pay for it: `ℓ` cannot already be in `V`, so
           `|Ω.loanSet| - |V|` strictly decreases. -/
        have hloanId :
            (Value.cyclicMutLoan vis ℓ α τ_f τ_seq).toMutOrCyclicLoan = some ℓ :=
          rfl
        obtain ⟨ρ_l, hread_l⟩ := hpl.envRead
        have hcmlWf := hwf.wellFormed_of_envRead hread_l
        obtain ⟨π_b, β_b, τ_bp, τ_bc, v_c, hborrow, hty⟩ :=
          hwf.cmlToCmb hread_l
        have hreadC := hborrow.append
          (Read.cyclicMutBorrow (v := Value.cyclicMutBorrow ℓ β_b τ_bp τ_bc v_c)
            rfl rfl (Read.base rfl rfl))
        have halC := hwf.allLive_read hreadC
        have hwfC := hwf.wellFormed_of_envRead hreadC
        have hviewC :=
          HasType.sharedView hwf.declsWf hwfC hcmlWf.2.2.1 hcmlWf.2.1 hmem hty
        have hrelC := SharedSubtypeVT.trans hwf.declsWf hwfC hviewC hsub
        have hnotMem : ℓ ∉ V := Env.ZeroReach.not_mem hacyc hzr hloanId
        have hmemΩ : ℓ ∈ Ω.loanSet :=
          hread_l.loanSet_subset
            (by simpa [Value.loanSet] using
              Value.toMutOrCyclicLoan_mem_loans hloanId)
        exact decrV _ (lt_of_lt_of_le
            (Env.ZeroReach.card_lt hVsub hmemΩ hnotMem) hVcard)
          hwf hacyc (Env.ZeroReach.insert_subset hVsub hread_l hloanId)
          (le_refl _) (hpl.enter_output_cyclicMutLoan hborrow)
          (htarget ▸ hrelC) halC hβlive
          (Env.ZeroReach.jump hzr hborrow rfl hloanId)
  | _ =>
      clear decrV
      simp_all [BC.Literal.Val.toType]

theorem Place.normalize_sharedBorrow {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : BC.Place} {v : Value} {π : Path} {β : Lifetime} {τ : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hpl : Place Γ Ω p .immut v π)
    (hrel : SharedSubtypeVT D Δ Γ v (.shrBorrow β τ))
    (hal : Value.AllValidLifetimes Γ v) (hβlive : BC.LftLive Γ β) :
    ∃ ℓ P α₀ τ₀ α τ_b π_b ρ_b π_l π_a γ v_l v_a,
      Place Γ Ω p .immut (.shrBorrow ℓ P α₀ τ₀ α τ_b) π_b ∧
      BC.SharedSubtype D Δ.toBC Γ τ₀ τ ∧
      BC.LftGe Γ (some α₀) (some β) ∧
      EnvRead Ω ρ_b (.shrBorrow ℓ P α₀ τ₀ α τ_b) ∧
      EnvRead Ω π_l (.shrLoan ℓ γ v_l) ∧
      BC.LftGe Γ γ β ∧
      PlaceEval Γ Ω (π_l ++ [PathElem.loan])
        v_l P (.deref β) v_a π_a ∧
      SharedSubtypeVT D Δ Γ v_a τ :=
  Place.normalize_sharedBorrow_aux Ω.loanSet.card (V := ∅) hwf hacyc
    (Finset.empty_subset _) (by simp) hpl hrel hal hβlive Env.ZeroReach.empty

end BorrowCheck.LLBCA
