module

public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Access
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.BorrowDep
public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeTrans
public import BorrowCheck.LLBCA.Proofs.Typing.ToCompat
public import BorrowCheck.LLBCA.Proofs.Lifetime
public import BorrowCheck.Tactics.Termination
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedBorrowCurrent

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
  | ifThenElse hv hi ih =>
      subst hv
      exact ih (hread.append (.ifThenElse rfl rfl (.base rfl rfl)))
  | enterReservedLoan hv hk hi ih =>
      subst hv
      exact ih (hread.append (.resLoan rfl rfl (.base rfl rfl)))
  | enterActivatedResLoan hv hi ih =>
      subst hv
      exact ih (hread.append (.activatedResLoan rfl rfl (.base rfl rfl)))
  | enterActivatedResBorrow hv hi ih =>
      subst hv
      exact ih (hread.append (.activatedResBorrow rfl rfl (.base rfl rfl)))
  | cyclicResBorrow hv hp hc hr hi ih =>
      exact ih (hr.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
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
  | derefShrBorrow hv hloan hallow _ ih =>
      exact ih (hloan.append
        (Read.shrLoan rfl rfl (Read.base rfl rfl)))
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

/-- Proof-only classification of types whose accessible root is blocked.
    Dead loan wrappers propagate the classification to their payload. -/
private def sharedAccessBlockedAux (Γ : BC.LftCtx) (checkCurrent : Bool) : BC.Value → Prop
  | .resLoan α _ _ β f =>
      (if checkCurrent then BC.LftDead Γ (BC.LftVar.toFree? α) else True) ∧
        (BC.LftDead Γ (BC.LftVar.toFree? β) → sharedAccessBlockedAux Γ checkCurrent f)
  | .resBorrow _ _ β _ => BC.LftDead Γ (BC.LftVar.toFree? β)
  | .mutLoan α τ =>
      BC.LftDead Γ (BC.LftVar.toFree? α) → sharedAccessBlockedAux Γ checkCurrent τ
  | .shrLoan _ τ => sharedAccessBlockedAux Γ checkCurrent τ
  | .bot _ => True
  | .mutBorrow α _ _ => BC.LftDead Γ (BC.LftVar.toFree? α)
  | .shrBorrow α _ => BC.LftDead Γ (BC.LftVar.toFree? α)
  | _ => False

private theorem sharedAccessBlockedAux_transport {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    (checkCurrent : Bool)
    {τ σ : BC.Value} (h : BC.SharedSubtype D Δ Γ τ σ)
    (hb : sharedAccessBlockedAux Γ checkCurrent τ) : sharedAccessBlockedAux Γ checkCurrent σ := by
  revert hb
  induction h using BC.SharedSubtype.recShared (motive_2 := fun _ _ _ _ _ => True) with
  | fnPtr hv hw =>
      subst hv
      exact fun hb => by simp only [sharedAccessBlockedAux] at hb
  | resLoan hv hw ha hb hp hc hf ihc ihf =>
      subst hv; subst hw
      simp only [sharedAccessBlockedAux, BC.LftVar.toFree?_monadLift]
      cases checkCurrent with
      | false => exact fun hs => ⟨trivial, fun hd => ihf (hs.2 (BC.LftDead.leDead hd hb))⟩
      | true => exact fun hs => ⟨BC.LftDead.leDead hs.1 ha,
          fun hd => ihf (hs.2 (BC.LftDead.leDead hd hb))⟩
  | resBorrow hv hw ha hb hp hf ih =>
      subst hv; subst hw
      simp only [sharedAccessBlockedAux, BC.LftVar.toFree?_monadLift]
      exact fun hs => BC.LftDead.leDead hs hb
  | resLoanActivate hv hw hd hpc hcf =>
      subst hv; subst hw
      simp only [sharedAccessBlockedAux, BC.LftVar.toFree?_monadLift]
      exact fun hs => hs.2
  | resBorrowActivate hv hw hd =>
      subst hv; subst hw
      simp only [sharedAccessBlockedAux, BC.LftVar.toFree?_monadLift]
      exact id
  | resLoanDeadRight hv hw hd hpc hcf =>
      subst hv; subst hw
      simp only [sharedAccessBlockedAux, BC.LftVar.toFree?_monadLift]
      cases checkCurrent with
      | false => exact fun hs => ⟨trivial, hs⟩
      | true => exact fun hs => ⟨hd, hs⟩
  | resBorrowRight hv hw =>
      subst hv; subst hw
      simp only [sharedAccessBlockedAux, BC.LftVar.toFree?_monadLift]
      exact id
  | refl he => subst he; exact id
  | transRule h₀₁ h₁₂ ih₀₁ ih₁₂ => exact fun hb => ih₁₂ (ih₀₁ hb)
  | mutBorrow hv hw hle hc hs ih =>
      subst hv; subst hw
      simp only [sharedAccessBlockedAux, BC.LftVar.toFree?_monadLift]
      exact fun hb => BC.LftDead.leDead hb hle
  | shrBorrow hv hw hle hs ih =>
      subst hv; subst hw
      simp only [sharedAccessBlockedAux, BC.LftVar.toFree?_monadLift]
      exact fun hb => BC.LftDead.leDead hb hle
  | mutLoan hv hw hle hs ih =>
      subst hv; subst hw
      simp only [sharedAccessBlockedAux, BC.LftVar.toFree?_monadLift]
      exact fun hb hd => ih (hb (BC.LftDead.leDead hd hle))
  | shrLoan hv hw hs ih =>
      subst hv; subst hw
      simp only [sharedAccessBlockedAux]
      exact ih
  | mutLoanDeadLeft hv hw hd hs ih =>
      subst hv; subst hw
      simp only [sharedAccessBlockedAux, BC.LftVar.toFree?_monadLift]
      exact fun hb => ih (hb hd)
  | shrLoanLeft hv hw hs ih =>
      subst hv; subst hw
      simp only [sharedAccessBlockedAux]
      exact ih
  | mutLoanRight hv hw hs ih =>
      subst hv; subst hw
      simp only [sharedAccessBlockedAux, BC.LftVar.toFree?_monadLift]
      intro hb hd
      rw [BC.LftCtx.kill_eq_of_dead hd] at ih
      exact ih hb
  | shrLoanRight hv hw hs ih =>
      subst hv; subst hw
      simp only [sharedAccessBlockedAux]
      exact ih
  | bot hv hw hc =>
      subst hw
      exact fun _ => trivial
  | box hv | tuple hv | adt hv | cons hv | consAdt hv | adtStruct hv
  | literalValue hv | symbolicElim hv | symbolicSubtype hv | ifThenElse hv =>
      subst hv
      simp only [sharedAccessBlockedAux, false_implies]
  | covariant hs ih => trivial
  | contravariant hs ih => trivial
  | invariant hs hs' ih ih' => trivial

private abbrev sharedAccessBlocked (Γ : BC.LftCtx) : BC.Value → Prop :=
  sharedAccessBlockedAux Γ true

private theorem sharedAccessBlocked_transport {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {τ σ : BC.Value} (h : BC.SharedSubtype D Δ Γ τ σ)
    (hb : sharedAccessBlocked Γ τ) : sharedAccessBlocked Γ σ :=
  sharedAccessBlockedAux_transport true h hb

theorem _root_.BorrowCheck.BC.SharedSubtype.resLoan_future_not_liveShrBorrow
    {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {α β : Option Lifetime} {γ : Lifetime}
    {p c f τ : BC.Value}
    (hfuture : ¬ BC.LftDead Γ β) (hγ : BC.LftLive Γ γ)
    (h : BC.SharedSubtype D Δ Γ (.resLoan α p c β f) (.shrBorrow (some γ) τ)) : False := by
  have hb := sharedAccessBlockedAux_transport false h (by
    simp only [sharedAccessBlockedAux, BC.LftVar.toFree?_monadLift]
    exact ⟨trivial, fun hd => (hfuture hd).elim⟩)
  simp only [sharedAccessBlockedAux] at hb
  exact hb.not_live hγ

/-- A live mutable-loan source cannot acquire a live copyable shared view,
    including through primitive shared-subtyping composition. -/
theorem _root_.BorrowCheck.BC.SharedSubtype.usableMutLoan_not_copy {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {α : Option Lifetime} {τ σ σ' : BC.Value}
    (hnotDead : ¬ BC.LftDead Γ α)
    (hsub : BC.SharedSubtype D Δ.toBC Γ (.mutLoan α τ) σ)
    (hal : BC.Value.AllValidLifetimes Γ σ)
    (hcp : BC.Copy Δ.toBC σ σ') : False := by
  have hb := sharedAccessBlocked_transport hsub (by
    simp only [sharedAccessBlocked, sharedAccessBlockedAux, BC.LftVar.toFree?_monadLift]
    exact fun hd => (hnotDead hd).elim)
  clear hsub hnotDead
  revert hb hal
  induction hcp with
  | lit hs ht =>
      subst hs
      exact fun _ hb => hb
  | var hs ht hc =>
      subst hs
      exact fun _ hb => hb
  | tuple hs ht hl hfields ih =>
      subst hs
      exact fun _ hb => hb
  | shrBorrow hs ht =>
      subst hs
      exact fun hal hb => by
        rw [BC.Value.AllValidLifetimes_shrBorrow] at hal
        simp only [sharedAccessBlocked, sharedAccessBlockedAux] at hb
        exact hb.not_live (by simpa using hal.1)
  | shrLoan hs hc ih =>
      subst hs
      exact fun hal hb => by
        rw [BC.Value.AllValidLifetimes_shrLoan] at hal
        exact ih hal.2 hb
  | symbolic hs ht | ifThenElse hs ht hc₀ hc₁ ih₀ ih₁ =>
      subst hs
      exact fun _ hb => hb
  | fnPtr hs ht =>
      subst hs
      exact fun _ hb => hb

theorem _root_.BorrowCheck.BC.SharedSubtype.access_usableMutLoan {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {β : Option Lifetime} {τ_view σ τ : BC.Value}
    {P : BC.Projs} {k : BC.Capa} {Pi : BC.PathElems}
    (hnotDead : ¬ BC.LftDead Γ β)
    (hall : BC.Value.AllValidLifetimes Γ σ)
    (hshared : BC.SharedSubtype D Δ.toBC Γ (.mutLoan β τ_view) σ)
    (hacc : BC.Access Γ σ P k τ Pi) :
    (P = [] ∧ τ = σ ∧ Pi = []) ∨
    ∃ (δ : Option BC.LftVar) (σ_inner : BC.Value)
      (Pi_inner : BC.PathElems),
      (σ = .shrLoan δ σ_inner ∨
        σ = .mutLoan δ σ_inner) ∧
      Pi = .loan :: Pi_inner ∧
      BC.Access Γ σ_inner P k τ Pi_inner ∧
      BC.SharedSubtype D Δ.toBC Γ (.mutLoan β τ_view) σ_inner := by
  have hb := sharedAccessBlocked_transport hshared (by
    simp only [sharedAccessBlocked, sharedAccessBlockedAux, BC.LftVar.toFree?_monadLift]
    exact fun hd => (hnotDead hd).elim)
  cases hacc with
  | enterReservedLoan hv hl hk hp hi hs =>
      subst hv
      simp only [sharedAccessBlocked, sharedAccessBlockedAux, BC.LftVar.toFree?_monadLift] at hb
      exact (hl.not_dead (by simpa using hb.1)).elim
  | base hp ht hi => exact Or.inl ⟨hp, ht, hi⟩
  | derefBox hv hp hi hs | fieldTuple hv hg hp hi hs | fieldCons hv hg hp hi hs =>
      subst hv
      simp only [sharedAccessBlocked, sharedAccessBlockedAux] at hb
  | derefMutBorrow hv hp hi ha hs =>
      subst hv
      rw [BC.Value.AllValidLifetimes_mutBorrow] at hall
      simp only [sharedAccessBlocked, sharedAccessBlockedAux] at hb
      exact (hb.not_live (by simpa using hall.1)).elim
  | derefSharedBorrow hv hp hi ha hs =>
      subst hv
      rw [BC.Value.AllValidLifetimes_shrBorrow] at hall
      simp only [sharedAccessBlocked, sharedAccessBlockedAux] at hb
      exact (hb.not_live (by simpa using hall.1)).elim
  | enterMutableLoan hv hd hp hi hs =>
      subst hv
      subst hp
      exact Or.inr ⟨_, _, _, Or.inr rfl, hi, hs,
        .transRule hshared (.mutLoanDeadLeft rfl rfl hd (.refl rfl))⟩
  | enterSharedLoan hv hk hp hi hs =>
      subst hv
      subst hp
      exact Or.inr ⟨_, _, _, Or.inl rfl, hi, hs,
        .transRule hshared (.shrLoanLeft rfl rfl (.refl rfl))⟩

theorem _root_.BorrowCheck.BC.SharedSubtype.access_usableMutLoan_base {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {β : Option Lifetime} {τ_view σ τ : BC.Value}
    {P : BC.Projs} {k : BC.Capa} {Pi : BC.PathElems}
    (hnotDead : ¬ BC.LftDead Γ β)
    (hall : BC.Value.AllValidLifetimes Γ σ)
    (hshared : BC.SharedSubtype D Δ.toBC Γ (.mutLoan β τ_view) σ)
    (hacc : BC.Access Γ σ P k τ Pi) :
    P = [] ∧ BC.SharedSubtype D Δ.toBC Γ (.mutLoan β τ_view) τ := by
  rcases hshared.access_usableMutLoan hnotDead hall hacc with
    ⟨hP, hτ, hPi⟩ |
      ⟨δ, σ_inner, Pi_inner, hσ, hPi,
        haccInner, hinner⟩
  · subst τ
    exact ⟨hP, hshared⟩
  · have hallInner : BC.Value.AllValidLifetimes Γ σ_inner := by
      rcases hσ with hσ | hσ
      · rw [hσ, BC.Value.AllValidLifetimes_shrLoan] at hall
        exact hall.2
      · rw [hσ, BC.Value.AllValidLifetimes_mutLoan] at hall
        exact hall.2
    exact hinner.access_usableMutLoan_base
      hnotDead hallInner haccInner
termination_by sizeOf σ
decreasing_by
  remove_invImage_assumptions
  rcases hσ with hσ | hσ
  · rw [hσ]
    simp
    omega
  · rw [hσ]
    simp
    omega

/-- Projecting into a well-formed BC type yields a well-formed BC type: every
    `Access` step descends into a component the predicate already constrains. -/
theorem _root_.BorrowCheck.BC.Access.wellFormed {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {τ τ' : BC.Value} {P : BC.Projs} {k : BC.Capa} {Pi : BC.PathElems}
    (hacc : BC.Access Γ τ P k τ' Pi)
    (hwf : BC.Value.WellFormedL D Δ τ) :
    BC.Value.WellFormedL D Δ τ' := by
  induction hacc with
  | enterReservedLoan hv hl hk hp hi hs ih =>
      subst hv
      exact ih (BC.Value.WellFormedL.resLoan_iff.mp hwf).2.2.2.1
  | base _ hout _ => subst hout; exact hwf
  | derefBox hv _ _ _ ih =>
      subst hv
      exact ih (BC.Value.WellFormedL.box_iff.mp hwf)
  | derefMutBorrow hv _ _ _ _ ih =>
      subst hv
      exact ih (BC.Value.WellFormedL.mutBorrow_iff.mp hwf).2.2
  | derefSharedBorrow hv _ _ _ _ ih =>
      subst hv
      exact ih (BC.Value.WellFormedL.shrBorrow_iff.mp hwf)
  | enterMutableLoan hv _ _ _ _ ih =>
      subst hv
      exact ih (BC.Value.WellFormedL.mutLoan_iff.mp hwf)
  | enterSharedLoan hv _ _ _ _ ih =>
      subst hv
      exact ih (BC.Value.WellFormedL.shrLoan_iff.mp hwf)
  | fieldTuple hv hlookup _ _ _ ih =>
      subst hv
      exact ih (BC.Value.WellFormedL.tuple_iff.mp hwf _
        (List.mem_of_getElem? hlookup))
  | fieldCons hv hlookup _ _ _ ih =>
      subst hv
      exact ih ((BC.Value.WellFormedL.cons_iff.mp hwf).2.2 _
        (List.mem_of_getElem? hlookup))

theorem _root_.BorrowCheck.BC.SharedSubtype.usableMutLoan_not_liveShrBorrow {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {α : Option Lifetime} {β : Lifetime}
    {τ σ : BC.Value}
    (hnotDead : ¬ BC.LftDead Γ α)
    (hβlive : BC.LftLive Γ β)
    (h : BC.SharedSubtype D Δ.toBC Γ (.mutLoan α τ) (.shrBorrow (some β) σ)) :
    False := by
  have hb := sharedAccessBlocked_transport h (by
    simp only [sharedAccessBlocked, sharedAccessBlockedAux, BC.LftVar.toFree?_monadLift]
    exact fun hd => (hnotDead hd).elim)
  simp only [sharedAccessBlocked, sharedAccessBlockedAux] at hb
  exact hb.not_live hβlive

theorem Env.WellFormedAndLive.sharedSubtype_refl {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {ρ : Path} {v : Value} {τ : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hread : EnvRead Ω ρ v) (hto : v.toBC = τ) :
    SharedSubtypeVT D Δ Γ v τ := by
  rw [← hto]
  cases hread with
  | base hlook hinner =>
      obtain ⟨b_mem, h_mem⟩ := Env.mem_bindings_of_lookup hlook
      have hroot := hwf.bindingsWf (b_mem, _) h_mem
      obtain ⟨_, hreadWf⟩ := hroot.read hinner
      exact hreadWf.shared_toBC hwf.declsWf

/-- Membership in the future-view list of a loan is a BC subtype of the base
    future type. -/
theorem subtypeSequence.mem_subtype {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Α : BC.LftSet}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hseq : subtypeSequence D Δ Γ Α τ_f τs)
    {τ : BC.Value} (hτ : τ ∈ τ_f :: τs) :
    SubtypeGhost D Δ Γ Α τ_f τ := by
  induction τs generalizing τ_f with
  | nil =>
      simp at hτ
      subst τ
      exact .refl rfl
  | cons τ₁ τs ih =>
      rcases List.mem_cons.mp hτ with rfl | hτ
      · exact .refl rfl
      · exact SubtypeMixed.transRule hseq.1.pkill (ih hseq.2 hτ)

/-- `subtypeSequence.mem_subtype` at the polarity of the sequence, `±Γ` (RC-18). -/
theorem subtypeSequence.mem_subtypePm {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Α : BC.LftSet}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hseq : subtypeSequence D Δ Γ Α τ_f τs)
    {τ : BC.Value} (hτ : τ ∈ τ_f :: τs) :
    SubtypeGhostPol D Δ Γ (.pm Γ) Α τ_f τ := by
  induction τs generalizing τ_f with
  | nil =>
      simp at hτ
      subst τ
      exact .refl rfl
  | cons τ₁ τs ih =>
      rcases List.mem_cons.mp hτ with rfl | hτ
      · exact .refl rfl
      · exact SubtypeMixed.transRule hseq.1 (ih hseq.2 hτ)

/-- A value typed at a loan's base future type shared-subtypes every stored
    future view of that loan (RC-18: the typing and the views at `±Γ`). -/
theorem HasType.sharedView {Δ : TyVarCtx} {Γ : LftCtx} {Αwf Α Α' : BC.LftSet}
    {allowDead : Bool} {v : Value}
    {τ_f τ_view : BC.Value} {τ_seq : List BC.Value}
    (hD : D.WellFormed) (hwf : v.WellFormed D Δ Γ Αwf allowDead)
    (hwfτ : BC.Value.WellFormedL D Δ.toBC τ_f)
    (hseq : subtypeSequence D Δ Γ Α τ_f τ_seq)
    (hmem : τ_view ∈ τ_f :: τ_seq)
    (h : HasTypeGhostPol D Δ Γ (.pm Γ) Α' v τ_f) :
    SharedSubtypeVT D Δ Γ v τ_view := by
  have hsub : SubtypeGhostPol D Δ Γ (.pm Γ) Α' v.toBC τ_f := h
  have hbase : SharedSubtypeVT D Δ Γ v v.toBC := hwf.shared_toBC hD
  have hwfBC : BC.Value.WellFormedL D Δ.toBC v.toBC := hwf.toBC
  have hf : SharedSubtypeVT D Δ Γ v τ_f :=
    SharedSubtypeVTP.transGhost hD hwf hbase (hsub.toSharedRecPol hD hwfBC (hwf.weak hD).toBC_closed)
  have hcτ : τ_f.Closed := (hsub.pkill.closed_iff hD).mp (hwf.weak hD).toBC_closed
  exact SharedSubtypeVTP.transGhost hD hwf hf
    ((hseq.mem_subtypePm hmem).toSharedRecPol hD hwfτ hcτ)

/-- Head inversion of `BC.SharedSubtype` at a *mutable loan source*.

    This is the liveness-free counterpart of
    `BC.SharedSubtype.access_usableMutLoan`: it does not assume `β` alive, and
    therefore keeps `SharedSubtype-MutableLoan-Dead-Left` as a last alternative
    instead of refuting it. In the first two alternatives a BC access into `σ`
    has something *strictly smaller* left to do; in the middle three `σ` admits
    no BC access at all beyond `PlaceProj-Base`. -/
theorem _root_.BorrowCheck.BC.SharedSubtype.mutLoan_source_inv {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {β : Option Lifetime} {τ_view σ : BC.Value}
    (h : BC.SharedSubtype D Δ.toBC Γ (.mutLoan β τ_view) σ) :
    (∃ β' σ', σ = .mutLoan β' σ' ∧
        (BC.SharedSubtype D Δ.toBC Γ τ_view σ' ∨
         (∀ b : Option Lifetime, β' = (b >>= fun x => pure (BC.LftVar.free x)) →
          BC.LftDead Γ b → BC.SharedSubtype D Δ.toBC Γ (.mutLoan β τ_view) σ'))) ∨
    (∃ ρ σ', σ = .shrLoan ρ σ' ∧
        ∀ r : Option Lifetime, ρ = (r >>= fun x => pure (BC.LftVar.free x)) →
          BC.SharedSubtype D Δ.toBC Γ (.mutLoan β τ_view) σ') ∨
    (∃ τ_b, σ = .bot τ_b) ∨
    (∃ α τ_p τ_c, σ = .mutBorrow α τ_p τ_c ∧ BC.LftDead Γ (BC.LftVar.toFree? α)) ∨
    (∃ α τ', σ = .shrBorrow α τ' ∧ BC.LftDead Γ (BC.LftVar.toFree? α)) ∨
    (BC.LftDead Γ β ∧ BC.SharedSubtype D Δ.toBC Γ τ_view σ) ∨
    (∃ α p c β f, σ = .resLoan α p c β f ∧ BC.LftDead Γ (BC.LftVar.toFree? α)) ∨
    (∃ α p β f, σ = .resBorrow α p β f ∧ BC.LftDead Γ (BC.LftVar.toFree? β)) := by
  by_cases hd : BC.LftDead Γ β
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨hd, .transRule (.mutLoanRight rfl rfl (.refl rfl)) h⟩)))))
  · have hb := sharedAccessBlocked_transport h (by
      simp only [sharedAccessBlocked, sharedAccessBlockedAux, BC.LftVar.toFree?_monadLift]
      exact fun hdead => (hd hdead).elim)
    cases σ with
    | resLoan α p c β f =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨α, p, c, β, f, rfl, hb.1⟩))))))
    | resBorrow α p β f =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr ⟨α, p, β, f, rfl, hb⟩))))))
    | mutLoan α τ =>
        refine Or.inl ⟨α, τ, rfl, Or.inr fun b hb hdα => ?_⟩
        subst hb
        exact .transRule h (.mutLoanDeadLeft rfl rfl hdα (.refl rfl))
    | shrLoan α τ =>
        refine Or.inr (Or.inl ⟨α, τ, rfl, fun r hr => ?_⟩)
        subst hr
        exact .transRule h (.shrLoanLeft rfl rfl (.refl rfl))
    | bot τ => exact Or.inr (Or.inr (Or.inl ⟨τ, rfl⟩))
    | mutBorrow α tp tc =>
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨α, tp, tc, rfl, hb⟩)))
    | shrBorrow α τ =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨α, τ, rfl, hb⟩))))
    | lit | var | tuple | box | adt | cons | symbolic | ifThenElse | fnPtr =>
        simp only [sharedAccessBlocked, sharedAccessBlockedAux] at hb


/-! ### The same inversions along the mixed shared subtyping `⊢_G` -/

private theorem sharedAccessBlockedAux_transportM {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime}
    (checkCurrent : Bool)
    {ε : Polarity} {τ σ : BC.Value} (h : SharedSubtypeMixed D Δ Γ G ε τ σ)
    (hb : sharedAccessBlockedAux Γ.toLftCtx checkCurrent τ) : sharedAccessBlockedAux Γ.toLftCtx checkCurrent σ := by
  revert hb
  induction h using SharedSubtypeMixed.rec (motive_2 := fun _ _ _ _ _ _ _ => True) with
  | fnPtr _ hv hw =>
      subst hv
      exact fun hb => by simp only [sharedAccessBlockedAux] at hb
  | fnPtrPos _ hv =>
      subst hv
      exact fun hb => by simp only [sharedAccessBlockedAux] at hb
  | fnPtrLink hv =>
      subst hv
      exact fun hb => by simp only [sharedAccessBlockedAux] at hb
  | fnPtrNegKill hv =>
      subst hv
      exact fun hb => by simp only [sharedAccessBlockedAux] at hb
  | fnPtrNegLocal hv =>
      subst hv
      exact fun hb => by simp only [sharedAccessBlockedAux] at hb
  | resLoan hv hw ha hb hp hc hf ihc ihf =>
      subst hv; subst hw
      simp only [sharedAccessBlockedAux, BC.LftVar.toFree?_monadLift]
      cases checkCurrent with
      | false => exact fun hs => ⟨trivial, fun hd => ihf (hs.2 (BC.LftDead.leDead hd hb))⟩
      | true => exact fun hs => ⟨BC.LftDead.leDead hs.1 ha,
          fun hd => ihf (hs.2 (BC.LftDead.leDead hd hb))⟩
  | resBorrow hv hw ha hb hp hf ih =>
      subst hv; subst hw
      simp only [sharedAccessBlockedAux, BC.LftVar.toFree?_monadLift]
      exact fun hs => BC.LftDead.leDead hs hb
  | resLoanActivate hv hw hd hpc hcf =>
      subst hv; subst hw
      simp only [sharedAccessBlockedAux, BC.LftVar.toFree?_monadLift]
      exact fun hs => hs.2
  | resBorrowActivate hv hw hd =>
      subst hv; subst hw
      simp only [sharedAccessBlockedAux, BC.LftVar.toFree?_monadLift]
      exact id
  | resLoanDeadRight hv hw hd hpc hcf =>
      subst hv; subst hw
      simp only [sharedAccessBlockedAux, BC.LftVar.toFree?_monadLift]
      cases checkCurrent with
      | false => exact fun hs => ⟨trivial, hs⟩
      | true => exact fun hs => ⟨hd, hs⟩
  | resBorrowRight hv hw =>
      subst hv; subst hw
      simp only [sharedAccessBlockedAux, BC.LftVar.toFree?_monadLift]
      exact id
  | refl he => subst he; exact id
  | transRule h₀₁ h₁₂ ih₀₁ ih₁₂ => exact fun hb => ih₁₂ (ih₀₁ hb)
  | mutBorrow hv hw hle hc hs ih =>
      subst hv; subst hw
      simp only [sharedAccessBlockedAux, BC.LftVar.toFree?_monadLift]
      exact fun hb => BC.LftDead.leDead hb hle
  | shrBorrow hv hw hle hs ih =>
      subst hv; subst hw
      simp only [sharedAccessBlockedAux, BC.LftVar.toFree?_monadLift]
      exact fun hb => BC.LftDead.leDead hb hle
  | mutLoan hv hw hle hs ih =>
      subst hv; subst hw
      simp only [sharedAccessBlockedAux, BC.LftVar.toFree?_monadLift]
      exact fun hb hd => ih (hb (BC.LftDead.leDead hd hle))
  | shrLoan hv hw hs ih =>
      subst hv; subst hw
      simp only [sharedAccessBlockedAux]
      exact ih
  | mutLoanDeadLeft hv hw hd hs ih =>
      subst hv; subst hw
      simp only [sharedAccessBlockedAux, BC.LftVar.toFree?_monadLift]
      exact fun hb => ih (hb hd)
  | shrLoanLeft hv hw hs ih =>
      subst hv; subst hw
      simp only [sharedAccessBlockedAux]
      exact ih
  | mutLoanRight hv hw hs ih =>
      subst hv; subst hw
      simp only [sharedAccessBlockedAux, BC.LftVar.toFree?_monadLift]
      intro hb hd
      rw [LftCtx.kill_eq_of_dead hd] at ih
      exact ih hb
  | shrLoanRight hv hw hs ih =>
      subst hv; subst hw
      simp only [sharedAccessBlockedAux]
      exact ih
  | bot hv hw hc =>
      subst hw
      exact fun _ => trivial
  | box hv | tuple hv | adt hv | cons hv | consAdt hv | adtStruct hv
  | literalValue hv | symbolicElim hv | symbolicSubtype hv | ifThenElse hv =>
      subst hv
      simp only [sharedAccessBlockedAux, false_implies]
  | covariant hs ih => trivial
  | contravariant hs ih => trivial
  | invariant hs hs' ih ih' => trivial


private theorem sharedAccessBlocked_transportM {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : Polarity}
    {τ σ : BC.Value} (h : SharedSubtypeMixed D Δ Γ G ε τ σ)
    (hb : sharedAccessBlocked Γ.toLftCtx τ) : sharedAccessBlocked Γ.toLftCtx σ :=
  sharedAccessBlockedAux_transportM true h hb

theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.resLoan_future_not_liveShrBorrow
    {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : Polarity} {α β : Option Lifetime} {γ : Lifetime}
    {p c f τ : BC.Value}
    (hfuture : ¬ BC.LftDead Γ β) (hγ : BC.LftLive Γ γ)
    (h : SharedSubtypeMixed D Δ Γ G ε (.resLoan α p c β f) (.shrBorrow (some γ) τ)) : False := by
  have hb := sharedAccessBlockedAux_transportM false h (by
    simp only [sharedAccessBlockedAux, BC.LftVar.toFree?_monadLift]
    exact ⟨trivial, fun hd => (hfuture hd).elim⟩)
  simp only [sharedAccessBlockedAux] at hb
  exact hb.not_live hγ

/-- A live mutable-loan source cannot acquire a live copyable shared view,
    including through primitive shared-subtyping composition. -/
theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.usableMutLoan_not_copy {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : Polarity} {α : Option Lifetime} {τ σ σ' : BC.Value}
    (hnotDead : ¬ BC.LftDead Γ α)
    (hsub : SharedSubtypeMixed D Δ Γ G ε (.mutLoan α τ) σ)
    (hal : BC.Value.AllValidLifetimes Γ σ)
    (hcp : BC.Copy Δ.toBC σ σ') : False := by
  have hb := sharedAccessBlocked_transportM hsub (by
    simp only [sharedAccessBlocked, sharedAccessBlockedAux, BC.LftVar.toFree?_monadLift]
    exact fun hd => (hnotDead hd).elim)
  clear hsub hnotDead
  revert hb hal
  induction hcp with
  | lit hs ht =>
      subst hs
      exact fun _ hb => hb
  | var hs ht hc =>
      subst hs
      exact fun _ hb => hb
  | tuple hs ht hl hfields ih =>
      subst hs
      exact fun _ hb => hb
  | shrBorrow hs ht =>
      subst hs
      exact fun hal hb => by
        rw [BC.Value.AllValidLifetimes_shrBorrow] at hal
        simp only [sharedAccessBlocked, sharedAccessBlockedAux] at hb
        exact hb.not_live (by simpa using hal.1)
  | shrLoan hs hc ih =>
      subst hs
      exact fun hal hb => by
        rw [BC.Value.AllValidLifetimes_shrLoan] at hal
        exact ih hal.2 hb
  | symbolic hs ht | ifThenElse hs ht hc₀ hc₁ ih₀ ih₁ =>
      subst hs
      exact fun _ hb => hb
  | fnPtr hs ht =>
      subst hs
      exact fun _ hb => hb

theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.access_usableMutLoan {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : Polarity} {β : Option Lifetime} {τ_view σ τ : BC.Value}
    {P : BC.Projs} {k : BC.Capa} {Pi : BC.PathElems}
    (hnotDead : ¬ BC.LftDead Γ β)
    (hall : BC.Value.AllValidLifetimes Γ σ)
    (hshared : SharedSubtypeMixed D Δ Γ G ε (.mutLoan β τ_view) σ)
    (hacc : BC.Access Γ σ P k τ Pi) :
    (P = [] ∧ τ = σ ∧ Pi = []) ∨
    ∃ (δ : Option BC.LftVar) (σ_inner : BC.Value)
      (Pi_inner : BC.PathElems),
      (σ = .shrLoan δ σ_inner ∨
        σ = .mutLoan δ σ_inner) ∧
      Pi = .loan :: Pi_inner ∧
      BC.Access Γ σ_inner P k τ Pi_inner ∧
      SharedSubtypeMixed D Δ Γ G ε (.mutLoan β τ_view) σ_inner := by
  have hb := sharedAccessBlocked_transportM hshared (by
    simp only [sharedAccessBlocked, sharedAccessBlockedAux, BC.LftVar.toFree?_monadLift]
    exact fun hd => (hnotDead hd).elim)
  cases hacc with
  | enterReservedLoan hv hl hk hp hi hs =>
      subst hv
      simp only [sharedAccessBlocked, sharedAccessBlockedAux, BC.LftVar.toFree?_monadLift] at hb
      exact (hl.not_dead (by simpa using hb.1)).elim
  | base hp ht hi => exact Or.inl ⟨hp, ht, hi⟩
  | derefBox hv hp hi hs | fieldTuple hv hg hp hi hs | fieldCons hv hg hp hi hs =>
      subst hv
      simp only [sharedAccessBlocked, sharedAccessBlockedAux] at hb
  | derefMutBorrow hv hp hi ha hs =>
      subst hv
      rw [BC.Value.AllValidLifetimes_mutBorrow] at hall
      simp only [sharedAccessBlocked, sharedAccessBlockedAux] at hb
      exact (hb.not_live (by simpa using hall.1)).elim
  | derefSharedBorrow hv hp hi ha hs =>
      subst hv
      rw [BC.Value.AllValidLifetimes_shrBorrow] at hall
      simp only [sharedAccessBlocked, sharedAccessBlockedAux] at hb
      exact (hb.not_live (by simpa using hall.1)).elim
  | enterMutableLoan hv hd hp hi hs =>
      subst hv
      subst hp
      exact Or.inr ⟨_, _, _, Or.inr rfl, hi, hs,
        .transRule hshared (.mutLoanDeadLeft rfl rfl hd (.refl rfl))⟩
  | enterSharedLoan hv hk hp hi hs =>
      subst hv
      subst hp
      exact Or.inr ⟨_, _, _, Or.inl rfl, hi, hs,
        .transRule hshared (.shrLoanLeft rfl rfl (.refl rfl))⟩

theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.access_usableMutLoan_base {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : Polarity} {β : Option Lifetime} {τ_view σ τ : BC.Value}
    {P : BC.Projs} {k : BC.Capa} {Pi : BC.PathElems}
    (hnotDead : ¬ BC.LftDead Γ β)
    (hall : BC.Value.AllValidLifetimes Γ σ)
    (hshared : SharedSubtypeMixed D Δ Γ G ε (.mutLoan β τ_view) σ)
    (hacc : BC.Access Γ σ P k τ Pi) :
    P = [] ∧ SharedSubtypeMixed D Δ Γ G ε (.mutLoan β τ_view) τ := by
  rcases hshared.access_usableMutLoan hnotDead hall hacc with
    ⟨hP, hτ, hPi⟩ |
      ⟨δ, σ_inner, Pi_inner, hσ, hPi,
        haccInner, hinner⟩
  · subst τ
    exact ⟨hP, hshared⟩
  · have hallInner : BC.Value.AllValidLifetimes Γ σ_inner := by
      rcases hσ with hσ | hσ
      · rw [hσ, BC.Value.AllValidLifetimes_shrLoan] at hall
        exact hall.2
      · rw [hσ, BC.Value.AllValidLifetimes_mutLoan] at hall
        exact hall.2
    exact hinner.access_usableMutLoan_base
      hnotDead hallInner haccInner
termination_by sizeOf σ
decreasing_by
  remove_invImage_assumptions
  rcases hσ with hσ | hσ
  · rw [hσ]
    simp
    omega
  · rw [hσ]
    simp
    omega

/-- Projecting into a well-formed BC type yields a well-formed BC type: every
    `Access` step descends into a component the predicate already constrains. -/

theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.usableMutLoan_not_liveShrBorrow {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : Polarity} {α : Option Lifetime} {β : Lifetime}
    {τ σ : BC.Value}
    (hnotDead : ¬ BC.LftDead Γ α)
    (hβlive : BC.LftLive Γ β)
    (h : SharedSubtypeMixed D Δ Γ G ε (.mutLoan α τ) (.shrBorrow (some β) σ)) :
    False := by
  have hb := sharedAccessBlocked_transportM h (by
    simp only [sharedAccessBlocked, sharedAccessBlockedAux, BC.LftVar.toFree?_monadLift]
    exact fun hd => (hnotDead hd).elim)
  simp only [sharedAccessBlocked, sharedAccessBlockedAux] at hb
  exact hb.not_live hβlive


theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.mutLoan_source_inv {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {ε : Polarity} {β : Option Lifetime} {τ_view σ : BC.Value}
    (h : SharedSubtypeMixed D Δ Γ G ε (.mutLoan β τ_view) σ) :
    (∃ β' σ', σ = .mutLoan β' σ' ∧
        (SharedSubtypeMixed D Δ Γ G ε τ_view σ' ∨
         (∀ b : Option Lifetime, β' = (b >>= fun x => pure (BC.LftVar.free x)) →
          BC.LftDead Γ b → SharedSubtypeMixed D Δ Γ G ε (.mutLoan β τ_view) σ'))) ∨
    (∃ ρ σ', σ = .shrLoan ρ σ' ∧
        ∀ r : Option Lifetime, ρ = (r >>= fun x => pure (BC.LftVar.free x)) →
          SharedSubtypeMixed D Δ Γ G ε (.mutLoan β τ_view) σ') ∨
    (∃ τ_b, σ = .bot τ_b) ∨
    (∃ α τ_p τ_c, σ = .mutBorrow α τ_p τ_c ∧ BC.LftDead Γ (BC.LftVar.toFree? α)) ∨
    (∃ α τ', σ = .shrBorrow α τ' ∧ BC.LftDead Γ (BC.LftVar.toFree? α)) ∨
    (BC.LftDead Γ β ∧ SharedSubtypeMixed D Δ Γ G ε τ_view σ) ∨
    (∃ α p c β f, σ = .resLoan α p c β f ∧ BC.LftDead Γ (BC.LftVar.toFree? α)) ∨
    (∃ α p β f, σ = .resBorrow α p β f ∧ BC.LftDead Γ (BC.LftVar.toFree? β)) := by
  by_cases hd : BC.LftDead Γ β
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨hd, .transRule (.mutLoanRight rfl rfl (.refl rfl)) h⟩)))))
  · have hb := sharedAccessBlocked_transportM h (by
      simp only [sharedAccessBlocked, sharedAccessBlockedAux, BC.LftVar.toFree?_monadLift]
      exact fun hdead => (hd hdead).elim)
    cases σ with
    | resLoan α p c β f =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨α, p, c, β, f, rfl, hb.1⟩))))))
    | resBorrow α p β f =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr ⟨α, p, β, f, rfl, hb⟩))))))
    | mutLoan α τ =>
        refine Or.inl ⟨α, τ, rfl, Or.inr fun b hb hdα => ?_⟩
        subst hb
        exact .transRule h (.mutLoanDeadLeft rfl rfl hdα (.refl rfl))
    | shrLoan α τ =>
        refine Or.inr (Or.inl ⟨α, τ, rfl, fun r hr => ?_⟩)
        subst hr
        exact .transRule h (.shrLoanLeft rfl rfl (.refl rfl))
    | bot τ => exact Or.inr (Or.inr (Or.inl ⟨τ, rfl⟩))
    | mutBorrow α tp tc =>
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨α, tp, tc, rfl, hb⟩)))
    | shrBorrow α τ =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨α, τ, rfl, hb⟩))))
    | lit | var | tuple | box | adt | cons | symbolic | ifThenElse | fnPtr =>
        simp only [sharedAccessBlocked, sharedAccessBlockedAux] at hb

/-- A depth-indexed copy of `BC.Access`.

    `BC.Access` lives in `Prop`, so a derivation cannot be measured directly;
    `placeEval_shared_subtype` nevertheless has to induct on *how big the BC
    access derivation is*, because the `PlaceProj-CyclicMutableLoan` jump
    consumes no place projection and resets the `SharedSubtypeVT` derivation —
    only the BC access is guaranteed to shrink (BC must have taken
    `PlaceProj-Enter-MutableLoan` to look through the loan the cyclic loan
    presents). This mirror carries that measure as an explicit fuel. -/
inductive AccessFuel (Γ : BC.LftCtx) :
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
  | enterReservedLoan : ∀ {n : Nat} {v τ' p c f : BC.Value} {α β : Option Lifetime}
      {ps P : BC.Projs} {ps' Pi : BC.PathElems} {k : BC.Capa},
      v = .resLoan α p c β f →
      BC.LftLiveNonempty Γ α →
      (k = .mut ∨ k = .immut ∨ k = .noShrDeref ∨
        ∃ γ, k = .deref γ ∧ BC.LftLe Γ (some γ) α) →
      ps = P → ps' = .loan :: Pi →
      AccessFuel Γ n c P k τ' Pi → AccessFuel Γ (n + 1) v ps k τ' ps'
  | fieldTuple : ∀ {n : Nat} {v τ τ' : BC.Value} {τs : List BC.Value} {i : Nat}
      {ps P : BC.Projs} {ps' Pi : BC.PathElems} {k : BC.Capa},
      v = .tuple τs →
      τs[i]? = some τ →
      ps = BC.Proj.field i :: P →
      ps' = BC.PathElem.field i :: Pi →
      AccessFuel Γ n τ P k τ' Pi →
      AccessFuel Γ (n + 1) v ps k τ' ps'
  | fieldCons : ∀ {n : Nat} {v τ' υ_f : BC.Value} {T : String} {m : Nat}
      {τs υs : List BC.Value} {f : Nat}
      {ps P : BC.Projs} {ps' Pi : BC.PathElems} {k : BC.Capa},
      v = .cons T m τs υs →
      υs[f]? = some υ_f →
      ps = BC.Proj.field f :: P →
      ps' = BC.PathElem.field f :: Pi →
      AccessFuel Γ n υ_f P k τ' Pi →
      AccessFuel Γ (n + 1) v ps k τ' ps'

theorem AccessFuel.toAccess {Γ : BC.LftCtx} {n : Nat} {σ τ : BC.Value}
    {P : BC.Projs} {k : BC.Capa} {Pi : BC.PathElems}
    (h : AccessFuel Γ n σ P k τ Pi) : BC.Access Γ σ P k τ Pi := by
  induction h with
  | enterReservedLoan hv hl hk hp hPi hi ih => exact .enterReservedLoan hv hl hk hp hPi ih
  | base hp hτ hp' => exact .base hp hτ hp'
  | derefBox hv hp hp' _ ih => exact .derefBox hv hp hp' ih
  | derefMutBorrow hv hp hp' hallow _ ih => exact .derefMutBorrow hv hp hp' hallow ih
  | derefSharedBorrow hv hp hp' hallow _ ih => exact .derefSharedBorrow hv hp hp' hallow ih
  | enterMutableLoan hv hd hp hp' _ ih => exact .enterMutableLoan hv hd hp hp' ih
  | enterSharedLoan hv hk hp hp' _ ih => exact .enterSharedLoan hv hk hp hp' ih
  | fieldTuple hv hl hp hp' _ ih => exact .fieldTuple hv hl hp hp' ih
  | fieldCons hv hl hp hp' _ ih => exact .fieldCons hv hl hp hp' ih

theorem _root_.BorrowCheck.BC.Access.fuel {Γ : BC.LftCtx} {σ τ : BC.Value}
    {P : BC.Projs} {k : BC.Capa} {Pi : BC.PathElems}
    (h : BC.Access Γ σ P k τ Pi) : ∃ n, AccessFuel Γ n σ P k τ Pi := by
  induction h with
  | enterReservedLoan hv hl hk hp hPi hi ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, .enterReservedLoan hv hl hk hp hPi hn⟩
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

/-- BC accesses a function-pointer view without any projection: it can only
    enter dead mutable loans and shared loans (a reserved loan of the view has
    a dead reservation), each of which is a shared supertype of its content. -/
theorem _root_.BorrowCheck.BC.Access.fnView {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {σ τ : BC.Value} {P : BC.Projs} {k : BC.Capa} {Pi : BC.PathElems}
    (h : BC.Access Γ σ P k τ Pi) (hv : σ.FnView Γ) :
    P = [] ∧ BC.SharedSubtype D Δ Γ σ τ := by
  induction h with
  | base hp hτ _ =>
      subst hp hτ
      exact ⟨rfl, .refl rfl⟩
  | enterMutableLoan he hd hp _ _ ih =>
      subst he hp
      obtain ⟨hP, hs⟩ := ih (hv (by simpa only [BC.LftVar.toFree?_monadLift] using hd))
      exact ⟨hP, .transRule (.mutLoanDeadLeft rfl rfl hd (.refl rfl)) hs⟩
  | enterSharedLoan he _ hp _ _ ih =>
      subst he hp
      obtain ⟨hP, hs⟩ := ih hv
      exact ⟨hP, .transRule (.shrLoanLeft rfl rfl (.refl rfl)) hs⟩
  | enterReservedLoan he hl _ _ _ _ _ =>
      subst he
      exact (hl.not_dead (by simpa only [BC.LftVar.toFree?_monadLift] using hv.1)).elim
  | derefBox he _ _ _ _ | derefMutBorrow he _ _ _ _ _ | derefSharedBorrow he _ _ _ _ _
  | fieldTuple he _ _ _ _ _ | fieldCons he _ _ _ _ _ =>
      subst he
      simp [BC.Value.FnView] at hv

end BorrowCheck.LLBCA

end
