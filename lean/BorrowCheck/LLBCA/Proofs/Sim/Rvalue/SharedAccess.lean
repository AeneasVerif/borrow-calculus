module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers
public import BorrowCheck.LLBCA.Proofs.Typing.SharedReservedAccess
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorInitial
public import BorrowCheck.LLBCA.Proofs.Typing.ReservedCurrent
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenCtx
public import BorrowCheck.LLBCA.Proofs.WfCtxP2

@[expose] public section

/-! # The shared-access simulation

`access_shared_hidden`: whenever BC reads a place through an immutable capability,
LLBC^α can evaluate the same place and the resulting value shared-subtypes the
BC result. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)


private theorem bc_valid_get {Γ : LftCtx}
    {τs : List BC.Value} (h : BC.Values.AllValidLifetimes Γ τs)
    (i : Nat) (hi : i < τs.length) :
    BC.Value.AllValidLifetimes Γ τs[i] := by
  induction τs generalizing i with
  | nil => simp at hi
  | cons τ τs ih =>
      cases i with
      | zero => exact h.unfoldStep.1
      | succ i => exact ih h.unfoldStep.2 i (by simpa using hi)


/-- A blocked/reserved view has only a base access, a transparent loan step,
    or the explicitly supported reserved-current step. (Local copy of the
    pre-open-binders `SharedReservedRoot.access`, removed upstream.) -/
private theorem SharedReservedRoot.accessSim {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {observe : Bool} {observer : Option Lifetime}
    {current σ τ : BC.Value} {P : BC.Projs} {Pi : BC.PathElems}
    {k : BC.Capa} {n : Nat} (hr : SharedReservedRoot D Δ Γ observe observer current σ)
    (hal : σ.AllValidLifetimes Γ) (hacc : AccessFuel Γ n σ P k τ Pi) :
    (P = [] ∧ τ = σ) ∨
    (∃ m inner Q, m < n ∧ AccessFuel Γ m inner P k τ Q ∧ inner.AllValidLifetimes Γ ∧
      BC.SharedSubtype D Δ Γ σ inner) ∨
    (∃ m inner Q, m < n ∧ AccessFuel Γ m inner P k τ Q ∧ inner.AllValidLifetimes Γ ∧
      observe = true ∧ BC.SharedSubtype D Δ Γ current inner ∧
        (k = .mut ∨ k = .immut ∨ k = .noShrDeref ∨
          ∃ γ, k = .deref γ ∧ BC.LftLe Γ (some γ) observer)) := by
  cases hacc with
  | base hp ht hi => exact Or.inl ⟨hp, ht⟩
  | enterMutableLoan hv hd hp hi hs =>
      subst hv; subst hp
      exact Or.inr (Or.inl ⟨_, _, _, Nat.lt_succ_self _, hs, hal.unfoldStep.2,
        .mutLoanDeadLeft rfl rfl (by decide) hd (.refl rfl)⟩)
  | enterSharedLoan hv hk hp hi hs =>
      subst hv; subst hp
      exact Or.inr (Or.inl ⟨_, _, _, Nat.lt_succ_self _, hs, hal.unfoldStep.2,
        .sharedShrLoanLeft rfl rfl rfl (.refl rfl)⟩)
  | enterReservedLoan hv hl hk hp hi hs =>
      subst hv; subst hp
      simp only [SharedReservedRoot, BC.LftVar.toFree?_monadLift] at hr
      rcases hr.1 with hd | ⟨ho, hc, hbound⟩
      · exact (hl.not_dead hd).elim
      · refine Or.inr (Or.inr ⟨_, _, _, Nat.lt_succ_self _, hs, hal.unfoldStep.2.2.2.1, ho, hc, ?_⟩)
        rcases hk with hk | hk | hk | ⟨γ, hk, hγ⟩
        · exact Or.inl hk
        · exact Or.inr (Or.inl hk)
        · exact Or.inr (Or.inr (Or.inl hk))
        · exact Or.inr (Or.inr (Or.inr ⟨γ, hk, BC.LftLe.trans hγ hbound⟩))
  | derefMutBorrow hv hp hi ha hs | derefSharedBorrow hv hp hi ha hs =>
      subst hv
      exact ((hr : BC.LftDead Γ (some _)).not_live
        (BC.LftLiveOptV_free.mp hal.unfoldStep.1)).elim
  | derefBox hv hp hi hs | fieldTuple hv hg hp hi hs | fieldCons hv hg hp hi hs =>
      subst hv
      simp only [SharedReservedRoot] at hr

set_option maxHeartbeats 3000000 in
/-- The lexicographic measure is `(n, |Ω.loanSet| - |V|)`: `n` is the BC access
    fuel, and `V` is the set of cyclic mutable loans already jumped through by
    `PlaceProj-CyclicMutableLoan`. `Env.ZeroReach Ω V v` (see
    `Proofs/Sim/BorrowGraph/BorrowDep.lean`) says every mutable or cyclic mutable loan still
    reachable from `v` without crossing an indirection is at borrow-distance `0`
    from every identifier of `V`; `Env.BorrowDepAcyclic` then forbids revisiting
    one, so `V` strictly grows at every jump.

    Every step that leaves the access fuel unchanged extends the environment read
    path by a `.bot`, `.loan`, or `.ifThenElse`, none of which `PathElems.derefCount`
    counts, so `Env.ZeroReach` survives them (`Env.ZeroReach.elem`). Every step
    that consumes fuel resets `V` to `∅`. -/
private theorem placeEval_shared_subtype_aux {Δ : TyVarCtx} :
    ∀ (n m : Nat) {Γ₀ Γ : LftCtx} {Ω : Env} {V : Finset LoanId}
      {σ : BC.Value} {P : BC.Projs} {k : BC.Capa} {k' : Capa}
      {τ : BC.Value} {Pi : BC.PathElems},
    Env.WellFormedAndLive D Δ Γ₀ Ω → BC.Ctx.Le (Env.wfCtx Γ₀ Ω) Γ →
    (∀ {ρ : Path} {w : Value}, EnvRead Ω ρ w → w.AllValidLifetimes Γ) →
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
  intro Γ₀ Γ Ω V σ P k k' τ Pi hwf hcl hval hacyc hVsub hVcard hacc hcap v hrel P₀ hP₀ σ₀ hσ₀
  intro pre ρ hal halσ hread hzr
  subst P
  have hVempty : (∅ : Finset LoanId) ⊆ Ω.loanSet := Finset.empty_subset _
  have hCardEmpty : Ω.loanSet.card - (∅ : Finset LoanId).card ≤ Ω.loanSet.card := by
    simp
  have hwhole := hrel
  induction hrel generalizing τ Pi pre ρ P₀ with
  | resLoanDeadRight ht hd hp hf hi ih =>
      subst ht
      cases hacc with
      | base hP hτ hPi =>
          subst P₀; subst τ
          exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
      | enterReservedLoan hs hl =>
          injection hs with hα
          rw [BC.LftVar.monadLift_inj] at hα
          subst hα
          cases hd with
          | empty => cases hl
          | mem hn => exact (hn hl).elim
      | derefBox hs | derefMutBorrow hs | derefSharedBorrow hs | enterMutableLoan hs
      | enterSharedLoan hs | fieldTuple hs | fieldCons hs => cases hs
  | resBorrowRight ht hi ih =>
      subst ht
      cases hacc with
      | base hP hτ hPi =>
          subst P₀; subst τ
          exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
      | derefBox hs | derefMutBorrow hs | derefSharedBorrow hs | enterMutableLoan hs
      | enterSharedLoan hs | enterReservedLoan hs | fieldTuple hs | fieldCons hs => cases hs
  | resLoan hv ha hb hp hc hm hs ih =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => (BC.LftDead.leDead hd hb).not_live hal.2.2.1
      have hroot := SharedReservedRoot.resLoan hnotDead hs
      rcases hroot.accessSim halσ hacc with ⟨hP, ht⟩ |
          ⟨m', inner, Q, hm', hac, hali, hsi⟩ |
          ⟨m', inner, Q, hm', hac, hali, ho, hsi, hbound⟩
      · subst P₀; subst τ
        exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
      · obtain ⟨Α, hwr⟩ := hwf.wellFormed_of_envRead_wfCtx hread
        have hs' := SharedSubtypeVT.trans hwf.declsWf hwr hwhole hsi
        exact decr m' hm' Ω.loanSet.card hwf hcl hval hacyc hVempty hCardEmpty hac hcap _ hs'
          P₀ rfl inner rfl pre ρ hal hali hread Env.ZeroReach.empty
      · have hrc := hread.append (.resLoan rfl rfl (.base rfl rfl))
        obtain ⟨Α, hwc⟩ := hwf.wellFormed_of_envRead_wfCtx hrc
        have hc' := SharedSubtypeVT.trans hwf.declsWf hwc hc hsi
        obtain ⟨va, π', he, ht, hl⟩ := decr m' hm' Ω.loanSet.card hwf hcl hval hacyc hVempty hCardEmpty
          hac hcap _ hc' P₀ rfl inner rfl (pre ++ [PathElem.loan]) _ hal.2.2.2.2.1 hali hrc
          Env.ZeroReach.empty
        refine ⟨va, π', .enterReservedLoan rfl ?_ he, ht, hl⟩
        cases hcap with
        | immut hk hk' => exact .inr (.inl hk')
        | deref δ hk hk' =>
            subst hk
            rcases hbound with hb' | hb' | hb' | ⟨γ, hγk, hγ⟩
            · cases hb'
            · cases hb'
            · cases hb'
            · cases hγk
              exact .inr (.inr (.inr ⟨δ, hk', BC.LftLe.trans hγ ha⟩))
  | resBorrow hv ha hb hm hf hs =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => (BC.LftDead.leDead hd ha).not_live hal.1
      have hroot := SharedReservedRoot.resBorrow (current := .tuple []) hnotDead hs
      rcases hroot.accessSim halσ hacc with ⟨hP, ht⟩ |
          ⟨m', inner, Q, hm', hac, hali, hsi⟩ |
          ⟨m', inner, Q, hm', hac, hali, ho, hsi⟩
      · subst P₀; subst τ
        exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
      · obtain ⟨Α, hwr⟩ := hwf.wellFormed_of_envRead_wfCtx hread
        have hs' := SharedSubtypeVT.trans hwf.declsWf hwr hwhole hsi
        exact decr m' hm' Ω.loanSet.card hwf hcl hval hacyc hVempty hCardEmpty hac hcap _ hs'
          P₀ rfl inner rfl pre ρ hal hali hread Env.ZeroReach.empty
      · cases ho
  | cyclicResLoan hv hb hm hs =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => (BC.LftDead.leDead hd hb).not_live hal.1
      obtain ⟨hP, hfinal⟩ := hs.access_usableMutLoan_base hnotDead halσ hacc.toAccess
      subst P₀
      exact ⟨_, pre, .base rfl rfl, .cyclicResLoan rfl hb hm hfinal, hal⟩
  | activatedResLoanSkip hv hi ih =>
      subst hv
      obtain ⟨va, π', he, ht, hl⟩ := ih hcl hval _ hσ₀ (pre ++ [PathElem.loan]) _
        hal.2.2.1 halσ (hread.append (.activatedResLoan rfl rfl (.base rfl rfl)))
        (hzr.elem (.activatedResLoan rfl rfl (.base rfl rfl)) rfl) hacc hi
      exact ⟨va, π', .enterActivatedResLoan rfl he, ht, hl⟩
  | activatedResBorrowSkip hv hi ih =>
      subst hv
      obtain ⟨va, π', he, ht, hl⟩ := ih hcl hval _ hσ₀ (pre ++ [PathElem.loan]) _
        hal.2.2.1 halσ (hread.append (.activatedResBorrow rfl rfl (.base rfl rfl)))
        (hzr.elem (.activatedResBorrow rfl rfl (.base rfl rfl)) rfl) hacc hi
      exact ⟨va, π', .enterActivatedResBorrow rfl he, ht, hl⟩
  | activatedResLoan hv ht hd hp hc hl ih =>
      subst hv; subst ht; subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst P₀; subst τ
          exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
      | enterReservedLoan hv hl hk hp hPi hi =>
          injection hv with hα
          rw [BC.LftVar.monadLift_inj] at hα
          subst hα
          exact (hl.not_dead hd).elim
      | _ => simp only [reduceCtorEq] at *
  | activatedResBorrow hv ht hl ih =>
      subst hv; subst ht; subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst P₀; subst τ
          exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
      | _ => simp only [reduceCtorEq] at *
  | @cyclicResBorrow Γ₀ source target f₀ f f' p c' view ts ℓ Α_c b₀ β β' hv ht hb hm hf hc =>
      subst hv; subst ht; subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst P₀; subst τ
          exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
      | derefMutBorrow hv hp hPi hk hi =>
          injection hv with hβ hvp hvc
          rw [BC.LftVar.monadLift_eq_some_free] at hβ
          subst hβ hvp hvc
          obtain ⟨π_l, vis, β_l, f_l, ts_l, c, hl, hty, hf⟩ := hwf.crbToCrlH hread
          obtain ⟨Α, hwb⟩ := hwf.wellFormed_of_envRead_wfCtx hread
          have hrc := hl.append (.cyclicResLoan rfl rfl (.base rfl rfl))
          obtain ⟨Α_c, hwc⟩ := hwf.wellFormed_of_envRead_wfCtx hrc
          have hview :=
            (HasType.sharedView hwf.declsWf hwc hwb.2.2.2.2.1 hm hty).mono
              hcl
          have hview' := SharedSubtypeVT.trans hwf.declsWf hwc hview hc
          obtain ⟨va, π', he, ht, hla⟩ := decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅)
            hwf hcl hval hacyc hVempty hCardEmpty hi hcap c hview' _ rfl _ rfl
            (π_l ++ [PathElem.loan]) _ (hval hrc) halσ.unfoldStep.2.2 hrc Env.ZeroReach.empty
          have hk' : k' = .mut ∨ k' = .immut ∨ k' = .noShrDeref ∨
              ∃ γ, k' = .deref γ ∧ BC.LftLe Γ₀ (some γ) (some b₀) := by
            cases hcap with
            | immut hk hk' => subst k'; exact Or.inr (Or.inl rfl)
            | deref γ he he' =>
                subst k; subst k'
                rcases hk with hm | hi | hn | ⟨γ', he, hle⟩
                · cases hm
                · cases hi
                · cases hn
                · cases he
                  exact Or.inr (Or.inr (Or.inr ⟨γ, rfl, .trans hle hb⟩))
          exact ⟨va, π', .cyclicResBorrow rfl hp hk' hl he, ht, hla⟩
      | _ => simp only [reduceCtorEq] at *
  | lit hv hσ hshared =>
      subst_vars
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl, hwhole, hal⟩
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | fnPtr hv hσ hs =>
      subst_vars
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl, .fnPtr rfl rfl hs, hal⟩
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | @var _ _ _ name v_inner hv hσ hcontains =>
      subst_vars
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl,
            SharedSubtypeVT.var rfl rfl hcontains, hal⟩
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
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
              hwf hcl hval hacyc hVempty hCardEmpty hinner hcap vs[tupleIndex]
              (hcomponents tupleIndex hiValue)
              _ rfl targetTypes[tupleIndex] rfl
              (pre ++ [PathElem.field tupleIndex]) _
              (Values.AllValidLifetimes.get hal tupleIndex hiValue)
              (bc_valid_get halσ.unfoldStep tupleIndex hiTarget)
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
          simp only [reduceCtorEq] at *
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | @mutBorrow _ _ _ ℓ α₀ α β τ_p_0 τ_p τ'_p τ'_c v_c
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
          simp only [BC.LftVar.monadLift_eq_some_free] at e₁
          subst e₁; subst e₂; subst e₃; subst hP; subst hPi
          obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
            decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅)
              hwf hcl hval hacyc hVempty hCardEmpty hinner hcap v_c hcur _ rfl τ'_c rfl
              (pre ++ [PathElem.deref]) _
              hal.2.2.2.2 halσ.unfoldStep.2.2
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
          simp only [reduceCtorEq] at *
  | @shrBorrow _ _ _ ℓ α₀ τ₀ α β τ_b τ'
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
          simp only [BC.LftVar.monadLift_eq_some_free] at e₁
          subst e₁; subst e₂
          obtain ⟨π_l, vis_l, γ, v_l, hloan, hα₀γ, hprefixRel⟩ :=
            hwf.sbToSl_le hcl hread
          have hreal := hloan.append (Read.shrLoan rfl rfl (Read.base rfl rfl))
          obtain ⟨_, hprefixWf⟩ := hwf.wellFormed_of_envRead_wfCtx hreal
          have hprefixRel' :=
            SharedSubtypeVT.trans hwf.declsWf hprefixWf hprefixRel hshared
          obtain ⟨v_a, π_out, hpe', hrel, hal_a⟩ :=
            decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅)
              hwf hcl hval hacyc hVempty hCardEmpty hacc_inner hcap v_l hprefixRel'
              P_inner rfl τ' rfl
              (π_l ++ [PathElem.loan]) (π_l ++ [PathElem.loan])
              (hval hreal) halσ.unfoldStep.2 hreal Env.ZeroReach.empty
          rw [hP]
          refine ⟨v_a, π_out, PlaceEval.derefShrBorrow rfl hloan ?_ hpe', hrel, hal_a⟩
          cases hcap with
          | immut hk hk' =>
              subst k; subst k'
              exact Or.inl rfl
          | deref δ hk hk' =>
              subst k; subst k'
              rcases hallow with h | ⟨δ', hk, hleδ⟩
              · contradiction
              · injection hk with e
                subst e
                exact Or.inr ⟨δ, rfl, BC.LftLe.trans hleδ hge⟩
      | _ =>
          clear decr
          subst σ₀
          simp only [reduceCtorEq] at *
  | @shrLoan _ _ _ vis ℓ α β v_inner τ' hv hσ hinner _ =>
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
          simp only [BC.LftVar.monadLift_inj] at e₁
          subst e₁; subst e₂; subst hP; subst hPi
          obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
            decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅)
              hwf hcl hval hacyc hVempty hCardEmpty hacc_inner hcap v_inner hinner _ rfl τ' rfl
              (pre ++ [PathElem.loan]) _
              hal.2 halσ.unfoldStep.2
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
          simp only [reduceCtorEq] at *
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
              hwf hcl hval hacyc hVempty hCardEmpty hacc_inner hcap v_inner hinner _ rfl τ' rfl
              (pre ++ [PathElem.deref]) _
              hal halσ.unfoldStep
              (hread.append
                (Read.derefBox rfl rfl (Read.base rfl rfl)))
              Env.ZeroReach.empty
          exact ⟨v_a, π', PlaceEval.derefBox rfl rfl hpe, hrel, hal_a⟩
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | botEnter hv hinner ih =>
      subst hv
      obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
        ih hcl hval _ hσ₀
          (pre ++ [PathElem.bot]) _ hal halσ
          (hread.append
            (Read.bot rfl rfl (Read.base rfl rfl)))
          (hzr.elem (Read.bot rfl rfl (Read.base rfl rfl)) rfl) hacc hinner
      exact ⟨v_a, π', PlaceEval.enterVirtualBottom rfl hpe, hrel, hal_a⟩
  | shrLoanLeft hv hinner ih =>
      subst hv
      obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
        ih hcl hval _ hσ₀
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
        ih hcl hval _ hσ₀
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
          simp only [BC.LftVar.monadLift_inj] at e₁
          subst e₁; subst e₂; subst hP; subst hPi
          exact decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅)
            hwf hcl hval hacyc hVempty hCardEmpty hacc_inner hcap v_inner hinner P₀ rfl τ' rfl
            pre ρ hal halσ.unfoldStep.2 hread Env.ZeroReach.empty
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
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
          subst_free
          obtain ⟨_, hsourceWf⟩ := hwf.wellFormed_of_envRead_wfCtx hread
          have hnone :=
            hsourceWf.deadMutBorrow_lifetime_eq_none
              (Value.AllValidLifetimes.monoLive
                (fun α h => BC.Ctx.Le.mem_live_of_live hcl h) hal)
          subst hnone
          exact (hge.not_le_none (BC.LftLiveOptV_free.mp halσ.unfoldStep.1)).elim
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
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
          subst_free
          obtain ⟨_, hsourceWf⟩ := hwf.wellFormed_of_envRead_wfCtx hread
          exact (LftCtxWellFormed.not_live_of_dead
            (BC.LftDead.leDead (hcl.lftDead hsourceWf.2.1) hge)
            (BC.LftLiveOptV_free.mp halσ.unfoldStep.1)).elim
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | @pinnedMutBorrow _ _ _ ℓ α₀ β_c β τ_p_0 τ_p τ_c τ'_p τ'_c v_c
      hv hσ hge hc hcur _ =>
      /- BC dereferences the view `&β mut` with a shared capability only, which
         PlaceProj-Deref-PinnedMutableBorrow accepts below `α₀`. -/
      subst hv
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl,
            .pinnedMutBorrow rfl rfl hge hc hcur, hal⟩
      | derefMutBorrow hv hP hPi hallow hinner =>
          injection hv with e₁ e₂ e₃
          simp only [BC.LftVar.monadLift_eq_some_free] at e₁
          subst e₁; subst e₂; subst e₃; subst hP; subst hPi
          obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
            decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅)
              hwf hcl hval hacyc hVempty hCardEmpty hinner hcap v_c hcur _ rfl τ'_c rfl
              (pre ++ [PathElem.deref]) _
              hal.2.2.2.2.2 halσ.unfoldStep.2.2
              (hread.append
                (Read.pinnedMutBorrow rfl rfl (Read.base rfl rfl)))
              Env.ZeroReach.empty
          cases hcap with
          | immut hk hk' =>
              subst k; subst k'
              exact ⟨v_a, π', PlaceEval.derefPinnedMutBorrow rfl rfl
                (Or.inl rfl) hpe, hrel, hal_a⟩
          | deref γ hk hk' =>
              subst k; subst k'
              rcases hallow with h | h | h | ⟨γ', hk, hleγ⟩
              · contradiction
              · contradiction
              · contradiction
              · injection hk with e
                subst e
                exact ⟨v_a, π',
                  PlaceEval.derefPinnedMutBorrow rfl rfl
                    (Or.inr ⟨_, rfl, BC.LftLe.trans hleγ hge⟩) hpe,
                  hrel, hal_a⟩
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | @cyclicMutLoan _ _ _ vis ℓ Α_c α β τ_f τ_view τ_seq hv hmem hshared =>
      /- A cyclic mutable loan stores no value: the value that belongs here is
         the content `v_c` of the matching cyclic mutable borrow, which
         `PlaceProj-CyclicMutableLoan` reaches. `Env.WellFormed.cmlToCmb` types
         `v_c` at the loan's *base* future type `τ_f`, and `subtypeSequence`
         raises that to the view `τ_view` the shared subtyping picked.

         Termination: the jump consumes no place projection and replaces the
         `SharedSubtypeVT` derivation by a fresh one, so the only measure that
         can pay for it is the BC access `hacc` — which is exactly why this proof
         inducts on `AccessFuel` rather than on `sizeOf σ`. -/
      subst hv
      subst σ₀
      obtain ⟨_, hcmlWf⟩ := hwf.wellFormed_of_envRead_wfCtx hread
      obtain ⟨π_b, β_b, τ_bp_0, τ_bp, τ_bc_0, τ_bc, v_c, hborrow, hty⟩ := hwf.cmlToCmbH hread
      have hreadC := hborrow.append
        (Read.cyclicMutBorrow (v := Value.cyclicMutBorrow ℓ Α_c β_b τ_bp_0 τ_bp τ_bc_0 τ_bc v_c)
          rfl rfl (Read.base rfl rfl))
      have halC := hval hreadC
      obtain ⟨_, hwfC⟩ := hwf.wellFormed_of_envRead_wfCtx hreadC
      have hviewC :=
        (HasType.sharedView hwf.declsWf hwfC hcmlWf.2.2.1 hmem hty).mono
          hcl
      rcases hshared.mutLoan_source_inv with
        ⟨β', σ', hσ, hcase⟩ | ⟨ρ', σ', hσ, hsub⟩ | ⟨τ_b, hσ⟩ |
        ⟨α_b, τ_p', τ_c', hσ, hdeadb⟩ | ⟨α_b, τ_b, hσ, hdeadb⟩ |
        ⟨hdeadβ, hsub⟩ | ⟨α_b, p_b, c_b, β_b, f_b, hσ, hdeadb⟩ |
        ⟨α_b, p_b, β_b, f_b, hσ, hdeadb⟩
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
                decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅) hwf hcl hval hacyc hVempty hCardEmpty hinner hcap v_c
                  (SharedSubtypeVT.trans hwf.declsWf hwfC hviewC hsub)
                  P₀ rfl _ rfl
                  (π_b ++ [PathElem.cycle]) (π_b ++ [PathElem.cycle])
                  halC halσ.unfoldStep.2 hreadC Env.ZeroReach.empty
              exact ⟨v_a, π', .cyclicMutLoan rfl hborrow hpe, hrelA, halA⟩
            · exact decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅) hwf hcl hval hacyc hVempty hCardEmpty hinner hcap _
                (.cyclicMutLoan rfl hmem
                  (hsub _ rfl hdead))
                P₀ rfl _ rfl pre ρ hal halσ.unfoldStep.2 hread Env.ZeroReach.empty
        | _ =>
            clear decr
            simp only [reduceCtorEq] at *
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
            exact decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅) hwf hcl hval hacyc hVempty hCardEmpty hinner hcap _
              (.cyclicMutLoan rfl hmem (hsub _ rfl))
              P₀ rfl _ rfl pre ρ hal halσ.unfoldStep.2 hread Env.ZeroReach.empty
        | _ =>
            clear decr
            simp only [reduceCtorEq] at *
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
            simp only [reduceCtorEq] at *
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
            exact ((hdeadb : BC.LftDead _ (some _)).not_live
              (BC.LftLiveOptV_free.mp halσ.unfoldStep.1)).elim
        | _ =>
            clear decr
            simp only [reduceCtorEq] at *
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
            exact ((hdeadb : BC.LftDead _ (some _)).not_live
              (BC.LftLiveOptV_free.mp halσ.unfoldStep.1)).elim
        | _ =>
            clear decr
            simp only [reduceCtorEq] at *
      · /- `SharedSubtype-MutableLoan-Dead-Left`: the shared view's lifetime `β`
           is dead, so the loan has already disappeared at the BC level and BC
           may project into `σ` without ever taking
           `PlaceProj-Enter-MutableLoan`. The jump is still forced on the
           LLBC^α side, and the BC access does *not* shrink — this is the step
           the *second* component of the measure pays for.

           `Env.ZeroReach` says every loan still reachable from the current value
           without crossing an indirection is at borrow-distance `0` from every
           identifier already jumped through, so `Env.BorrowDepAcyclic` forbids
           `ℓ` from being one of them (`Env.ZeroReach.not_mem`); adding it to `V`
           strictly shrinks `|Ω.loanSet| - |V|`. The hypothesis is
           re-established at the jump target by `Env.ZeroReach.jump`. -/
        have hrelC := SharedSubtypeVT.trans hwf.declsWf hwfC hviewC hsub
        have hloanId :
            (Value.cyclicMutLoan vis ℓ Α_c α τ_f τ_seq).toMutOrCyclicLoan = some ℓ :=
          rfl
        have hnotMem : ℓ ∉ V := Env.ZeroReach.not_mem hacyc hzr hloanId
        have hmemΩ : ℓ ∈ Ω.loanSet :=
          hread.loanSet_subset
            (by simpa [Value.loanSet] using
              Value.toMutOrCyclicLoan_mem_loans hloanId)
        obtain ⟨v_a, π', hpe, hrelA, halA⟩ :=
          decrV _ (lt_of_lt_of_le
              (Env.ZeroReach.card_lt hVsub hmemΩ hnotMem) hVcard)
            hwf hcl hval hacyc (Env.ZeroReach.insert_subset hVsub hread hloanId)
            (le_refl _) hacc hcap v_c hrelC P₀ rfl _ rfl
            (π_b ++ [PathElem.cycle]) (π_b ++ [PathElem.cycle])
            halC halσ hreadC (Env.ZeroReach.jump hzr hborrow rfl hloanId)
        exact ⟨v_a, π', .cyclicMutLoan rfl hborrow hpe, hrelA, halA⟩
      · subst hσ
        cases hacc with
        | base hP hτ hPi =>
            subst P₀; subst τ
            exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
        | enterReservedLoan hv hl hk hp hPi hi =>
            cases hv
            exact (hl.not_dead (by simpa only [BC.LftVar.toFree?_monadLift] using hdeadb)).elim
        | _ => simp only [reduceCtorEq] at *
      · subst hσ
        cases hacc with
        | base hP hτ hPi =>
            subst P₀; subst τ
            exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
        | _ => simp only [reduceCtorEq] at *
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
          subst_free
          obtain ⟨_, hsourceWf⟩ := hwf.wellFormed_of_envRead_wfCtx hread
          have hnone :=
            hsourceWf.deadShrBorrow_lifetime_eq_none
              (Value.AllValidLifetimes.monoLive
                (fun α h => BC.Ctx.Le.mem_live_of_live hcl h) hal)
          subst hnone
          exact (hge.not_le_none (BC.LftLiveOptV_free.mp halσ.unfoldStep.1)).elim
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | mutLoan hv hle hmem hshared =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        (BC.LftLiveNonempty.of_le (a := some _) hal.1 hle).not_dead
      obtain ⟨hP, hfinal⟩ :=
        hshared.access_usableMutLoan_base
          hnotDead halσ hacc.toAccess
      subst P₀
      exact ⟨_, pre, .base rfl rfl,
        .mutLoan rfl hle hmem hfinal, hal⟩
  | virtualMutLoan hv hle hmem hshared =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        (BC.LftLiveNonempty.of_le (a := some _) hal.1 hle).not_dead
      obtain ⟨hP, hfinal⟩ :=
        hshared.access_usableMutLoan_base
          hnotDead halσ hacc.toAccess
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
              hwf hcl hval hacyc hVempty hCardEmpty haccInner hcap v_inner hinner
              P₀ rfl targetInner rfl
              (pre ++ [PathElem.loan])
              (ρ ++ [PathElem.loan])
              hal.2 halσ.unfoldStep.2 hreadInner Env.ZeroReach.empty
          exact ⟨v_a, π',
            .enterFakeMutLoan rfl hpe,
            hrel, hal_a⟩
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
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
          simp only [reduceCtorEq] at *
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
          simp only [reduceCtorEq] at *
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
          subst_free
          have hinnerΓ :=
            hinner.mono (BC.Ctx.Le.kill_dead hdead)
          exact decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅)
            hwf hcl hval hacyc hVempty hCardEmpty haccInner hcap _ hinnerΓ
            P₀ rfl targetInner rfl pre ρ
            hal halσ.unfoldStep.2 hread Env.ZeroReach.empty
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | fakeMutLoanSkip hv hinner ih =>
      subst hv
      obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
        ih hcl hval _ hσ₀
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
          simp only [reduceCtorEq] at *
  | folded hv hne hs =>
      /- A folded ADT admits no projection in BC: its view `σ` is the folded type up to
         loans, which are skipped as dead or shared ones, and never a constructor type. -/
      subst hv
      subst σ₀
      -- the pinned initial header read by the view is a folded type
      obtain ⟨_, hwv₀⟩ := hwf.wellFormed_of_envRead_wfCtx hread
      obtain ⟨T_d₀, -, -, hα₀, -⟩ := hwv₀
      obtain ⟨-, ⟨a₀, t₀, hθ₀, -⟩, -⟩ := hα₀ _ _ rfl
      subst hθ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl, hwhole, hal⟩
      | enterMutableLoan hv hdead hP hPi haccInner =>
          subst hv hP hPi
          exact decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅)
            hwf hcl hval hacyc hVempty hCardEmpty haccInner hcap _
            (.folded rfl hne (.transRule hs (.mutLoanDeadLeft rfl rfl (by decide) hdead
              (.refl rfl))))
            P₀ rfl _ rfl pre ρ hal halσ.unfoldStep.2 hread Env.ZeroReach.empty
      | enterSharedLoan hv hk hP hPi haccInner =>
          subst hv hP hPi
          exact decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅)
            hwf hcl hval hacyc hVempty hCardEmpty haccInner hcap _
            (.folded rfl hne (.transRule hs (.sharedShrLoanLeft rfl rfl rfl (.refl rfl))))
            P₀ rfl _ rfl pre ρ hal halσ.unfoldStep.2 hread Env.ZeroReach.empty
      | enterReservedLoan hv hl hk hP hPi haccInner =>
          subst hv
          rename_i a₀ b₀ _ _
          cases a₀ with
          | none => exact hl.elim
          | some a =>
              rcases BC.SharedSubtype.live_reserved_source (β := b₀) hs hwf.declsWf hl with
                ⟨_, _, _, _, _, hsrc⟩ | ⟨_, _, hsrc⟩ | ⟨_, _, hsrc⟩
              · cases hsrc
              · cases hsrc
              · cases hsrc
      | fieldCons hv =>
          subst hv
          obtain ⟨_, hwv⟩ := hwf.wellFormed_of_envRead_wfCtx hread
          exact (hwv.foldedHidden.not_cons hne hs).elim
      | derefBox hv | derefMutBorrow hv | derefSharedBorrow hv | fieldTuple hv =>
          subst hv
          have hshape := hs.toShape
          simp only [BC.Value.shape, reduceCtorEq] at hshape
  | @cons Γ₁ _ _ T n consFlag βs τs' τs'' vs μs φ
      hv hσ hlenτ hcompat hlen hcomponents ih =>
      subst hv
      subst hσ
      subst σ₀
      have hvals : Values.AllValidLifetimes Γ₁ vs := by
        cases βs with
        | none => exact hal.2
        | some βs => exact hal.2.2.2.2
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl, hwhole, hal⟩
      | @fieldCons nInner _ _ _ _ _ _ fieldValues fieldIndex _ innerP _ innerPi _
          hv hlookup hP hPi hinner =>
          injection hv
          subst_vars
          obtain ⟨hiTarget, hgetTarget⟩ :=
            List.getElem?_eq_some_iff.mp hlookup
          have hiValue : fieldIndex < vs.length := by omega
          rw [← hgetTarget] at hinner
          obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
            decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅)
              hwf hcl hval hacyc hVempty hCardEmpty hinner hcap vs[fieldIndex]
              (hcomponents fieldIndex hiValue)
              _ rfl fieldValues[fieldIndex] rfl
              (pre ++ [PathElem.field fieldIndex]) _
              (Values.AllValidLifetimes.get hvals fieldIndex hiValue)
              (bc_valid_get halσ.unfoldStep fieldIndex hiTarget)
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
          simp only [reduceCtorEq] at *
  | symbolicElim hv ht hs ih | symbolicSubtype hv ht hs ih =>
      subst_vars
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
      | derefBox hv | derefMutBorrow hv | derefSharedBorrow hv
      | enterMutableLoan hv | enterSharedLoan hv | enterReservedLoan hv
      | fieldTuple hv | fieldCons hv => cases hv
  | ifThenElseTrue hv ht h₀ h₁ ih | ifThenElseFalse hv ht h₀ h₁ ih =>
      subst_vars
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, .base rfl rfl, hwhole, hal⟩
      | derefBox hv | derefMutBorrow hv | derefSharedBorrow hv
      | enterMutableLoan hv | enterSharedLoan hv | enterReservedLoan hv
      | fieldTuple hv | fieldCons hv => cases hv
  }
  }

/-- The shared-access simulation `placeEval_shared_subtype_aux` in a context `Γ` where every
    value read in `Ω` is valid. -/
theorem placeEval_shared_subtype_of_valid_le {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hcl : BC.Ctx.Le (Env.wfCtx Γ Ω) Γ)
    (hval : ∀ {ρ : Path} {w : Value}, EnvRead Ω ρ w → w.AllValidLifetimes Γ)
    (hacyc : Ω.BorrowDepAcyclic)
    {σ : BC.Value} {P : BC.Projs} {k : BC.Capa} {k' : Capa}
    {τ : BC.Value} {Pi : BC.PathElems}
    (hacc : BC.Access Γ σ P k τ Pi) (hcap : Capa.Sim k k') (v : Value)
    (hrel : SharedSubtypeVT D Δ Γ v σ) (pre ρ : Path)
    (halσ : BC.Value.AllValidLifetimes Γ σ) (hread : EnvRead Ω ρ v) :
    ∃ v_a π',
      PlaceEval Γ Ω pre v P k' v_a π' ∧
      SharedSubtypeVT D Δ Γ v_a τ ∧ Value.AllValidLifetimes Γ v_a := by
  obtain ⟨n, hn⟩ := hacc.fuel
  exact placeEval_shared_subtype_aux n Ω.loanSet.card (V := ∅) hwf hcl hval hacyc
    (Finset.empty_subset _) (by simp) hn hcap v hrel P rfl σ rfl pre ρ (hval hread) halσ hread
    Env.ZeroReach.empty

/-- `placeEval_shared_subtype_of_valid_le` through `Env.wfCtx_le_self`. -/
theorem placeEval_shared_subtype_of_valid {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hval : ∀ {ρ : Path} {w : Value}, EnvRead Ω ρ w → w.AllValidLifetimes Γ)
    (hacyc : Ω.BorrowDepAcyclic)
    {σ : BC.Value} {P : BC.Projs} {k : BC.Capa} {k' : Capa}
    {τ : BC.Value} {Pi : BC.PathElems}
    (hacc : BC.Access Γ σ P k τ Pi) (hcap : Capa.Sim k k') (v : Value)
    (hrel : SharedSubtypeVT D Δ Γ v σ) (pre ρ : Path)
    (halσ : BC.Value.AllValidLifetimes Γ σ) (hread : EnvRead Ω ρ v) :
    ∃ v_a π',
      PlaceEval Γ Ω pre v P k' v_a π' ∧
      SharedSubtypeVT D Δ Γ v_a τ ∧ Value.AllValidLifetimes Γ v_a :=
  placeEval_shared_subtype_of_valid_le hwf (Env.wfCtx_le_self Γ Ω) hval hacyc hacc hcap v hrel
    pre ρ halσ hread

/-- A BC access survives adding live lifetimes `X` unknown to `Γ` that neither the accessed
    type nor a `deref` capability mentions: its dead loans stay dead and its inclusions hold. -/
theorem BC.Access.extend_nil {Γ : LftCtx} {X : List Lifetime} {σ τ : BC.Value}
    {P : BC.Projs} {k : BC.Capa} {Pi : BC.PathElems} (hX : ∀ x ∈ X, x ∉ Γ.live)
    (h : BC.Access Γ σ P k τ Pi) (hσ : ∀ x ∈ X, x ∉ σ.lifetimes)
    (hk : ∀ β, k = .deref β → β ∉ X) :
    BC.Access (Γ.extend X []) σ P k τ Pi := by
  induction h with
  | base hp hτ hPi => exact .base hp hτ hPi
  | derefBox hv hp hp' _ ih =>
      subst hv
      exact .derefBox rfl hp hp' (ih (fun x hx hm => hσ x hx (by simpa [BC.Value.lifetimes] using hm)) hk)
  | derefMutBorrow hv hp hp' hcap _ ih =>
      subst hv
      refine .derefMutBorrow rfl hp hp' ?_
        (ih (fun x hx hm => hσ x hx (by simp [BC.Value.lifetimes, hm])) hk)
      rcases hcap with hc | hc | hc | ⟨β, hkβ, hle⟩
      · exact .inl hc
      · exact .inr (.inl hc)
      · exact .inr (.inr (.inl hc))
      · exact .inr (.inr (.inr ⟨β, hkβ, BC.LftLe.extend_nil hX hle
          (fun a ha => by cases ha; exact hk β hkβ)⟩))
  | derefSharedBorrow hv hp hp' hcap _ ih =>
      subst hv
      refine .derefSharedBorrow rfl hp hp' ?_
        (ih (fun x hx hm => hσ x hx (by simp [BC.Value.lifetimes, hm])) hk)
      rcases hcap with hc | ⟨β, hkβ, hle⟩
      · exact .inl hc
      · exact .inr ⟨β, hkβ, BC.LftLe.extend_nil hX hle
          (fun a ha => by cases ha; exact hk β hkβ)⟩
  | enterMutableLoan hv hd hp hp' _ ih =>
      subst hv
      refine .enterMutableLoan rfl (BC.LftDead.extend_nil_of_not_mem hd fun a ha hm => ?_) hp hp'
        (ih (fun x hx hm => hσ x hx (by simp [BC.Value.lifetimes, hm])) hk)
      subst ha
      exact hσ a hm (by simp [BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
  | enterSharedLoan hv hne hp hp' _ ih =>
      subst hv
      exact .enterSharedLoan rfl hne hp hp'
        (ih (fun x hx hm => hσ x hx (by simp [BC.Value.lifetimes, hm])) hk)
  | enterReservedLoan hv hl hcap hp hp' _ ih =>
      subst hv
      have hlive : ∀ {α : Option Lifetime}, BC.LftLiveNonempty Γ α →
          BC.LftLiveNonempty (Γ.extend X []) α
        | some _, h => BC.LftCtx.live_extend_nil h
      refine .enterReservedLoan rfl (hlive hl) ?_ hp hp'
        (ih (fun x hx hm => hσ x hx (by simp [BC.Value.lifetimes, hm])) hk)
      · rcases hcap with hc | hc | hc | ⟨β, hkβ, hle⟩
        · exact .inl hc
        · exact .inr (.inl hc)
        · exact .inr (.inr (.inl hc))
        · exact .inr (.inr (.inr ⟨β, hkβ, BC.LftLe.extend_nil hX hle
            (fun a ha => by cases ha; exact hk β hkβ)⟩))
  | fieldTuple hv hl hp hp' _ ih =>
      subst hv
      exact .fieldTuple rfl hl hp hp' (ih (fun x hx hm => hσ x hx (by
        simp only [BC.Value.lifetimes]
        exact mem_foldl_union_lifetimes.mpr (Or.inr ⟨_, List.mem_of_getElem? hl, hm⟩))) hk)
  | fieldCons hv hl hp hp' _ ih =>
      subst hv
      exact .fieldCons rfl hl hp hp' (ih (fun x hx hm => hσ x hx (by
        simp only [BC.Value.lifetimes]
        exact mem_foldl_union_lifetimes.mpr (Or.inr ⟨_, List.mem_of_getElem? hl, hm⟩))) hk)


/-- `BC.Access.extend_nil` in `Env.wfCtx Γ Ω`. -/
theorem BC.Access.wfCtx {Γ : LftCtx} {Ω : Env} {σ τ : BC.Value}
    {P : BC.Projs} {k : BC.Capa} {Pi : BC.PathElems} (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live)
    (h : BC.Access Γ σ P k τ Pi) (hσ : ∀ x ∈ Ω.hidden, x ∉ σ.lifetimes)
    (hk : ∀ β, k = .deref β → β ∉ Ω.hidden) :
    BC.Access (Env.wfCtx Γ Ω) σ P k τ Pi := by
  induction h with
  | base hp hτ hPi => exact .base hp hτ hPi
  | derefBox hv hp hp' _ ih =>
      subst hv
      exact .derefBox rfl hp hp' (ih (fun x hx hm => hσ x hx (by simpa [BC.Value.lifetimes] using hm)) hk)
  | derefMutBorrow hv hp hp' hcap _ ih =>
      subst hv
      refine .derefMutBorrow rfl hp hp' ?_
        (ih (fun x hx hm => hσ x hx (by simp [BC.Value.lifetimes, hm])) hk)
      rcases hcap with hc | hc | hc | ⟨β, hkβ, hle⟩
      · exact .inl hc
      · exact .inr (.inl hc)
      · exact .inr (.inr (.inl hc))
      · exact .inr (.inr (.inr ⟨β, hkβ, BC.LftLe.wfCtx_of_not_hidden hX hle
          (fun a ha => by cases ha; exact hk β hkβ)⟩))
  | derefSharedBorrow hv hp hp' hcap _ ih =>
      subst hv
      refine .derefSharedBorrow rfl hp hp' ?_
        (ih (fun x hx hm => hσ x hx (by simp [BC.Value.lifetimes, hm])) hk)
      rcases hcap with hc | ⟨β, hkβ, hle⟩
      · exact .inl hc
      · exact .inr ⟨β, hkβ, BC.LftLe.wfCtx_of_not_hidden hX hle
          (fun a ha => by cases ha; exact hk β hkβ)⟩
  | enterMutableLoan hv hd hp hp' _ ih =>
      subst hv
      refine .enterMutableLoan rfl
        (BC.LftDead.wfCtx_iff.mpr (BC.LftDead.extend_nil_of_not_mem hd fun a ha hm => ?_)) hp hp'
        (ih (fun x hx hm => hσ x hx (by simp [BC.Value.lifetimes, hm])) hk)
      subst ha
      exact hσ a hm (by simp [BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
  | enterSharedLoan hv hne hp hp' _ ih =>
      subst hv
      exact .enterSharedLoan rfl hne hp hp'
        (ih (fun x hx hm => hσ x hx (by simp [BC.Value.lifetimes, hm])) hk)
  | enterReservedLoan hv hl hcap hp hp' _ ih =>
      subst hv
      have hlive : ∀ {α : Option Lifetime}, BC.LftLiveNonempty Γ α →
          BC.LftLiveNonempty (Env.wfCtx Γ Ω) α
        | some a, h => (Env.wfCtx_live_iff Γ Ω a).mpr (.inl h)
      refine .enterReservedLoan rfl (hlive hl) ?_ hp hp'
        (ih (fun x hx hm => hσ x hx (by simp [BC.Value.lifetimes, hm])) hk)
      · rcases hcap with hc | hc | hc | ⟨β, hkβ, hle⟩
        · exact .inl hc
        · exact .inr (.inl hc)
        · exact .inr (.inr (.inl hc))
        · exact .inr (.inr (.inr ⟨β, hkβ, BC.LftLe.wfCtx_of_not_hidden hX hle
            (fun a ha => by cases ha; exact hk β hkβ)⟩))
  | fieldTuple hv hl hp hp' _ ih =>
      subst hv
      exact .fieldTuple rfl hl hp hp' (ih (fun x hx hm => hσ x hx (by
        simp only [BC.Value.lifetimes]
        exact mem_foldl_union_lifetimes.mpr (Or.inr ⟨_, List.mem_of_getElem? hl, hm⟩))) hk)
  | fieldCons hv hl hp hp' _ ih =>
      subst hv
      exact .fieldCons rfl hl hp hp' (ih (fun x hx hm => hσ x hx (by
        simp only [BC.Value.lifetimes]
        exact mem_foldl_union_lifetimes.mpr (Or.inr ⟨_, List.mem_of_getElem? hl, hm⟩))) hk)

/-- `placeEval_shared_subtype_of_valid` in `Γ ∪ {hidden(Ω), ∅}`, where every value of `Ω` is
    valid (`doc/Proofs/llbca.typ`, § Self-referential values: the place evaluations of the shared
    borrows are stated in that context). -/
theorem placeEval_shared_subtype_hidden {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live)
    (hacyc : Ω.BorrowDepAcyclic)
    {σ : BC.Value} {P : BC.Projs} {k : BC.Capa} {k' : Capa}
    {τ : BC.Value} {Pi : BC.PathElems}
    (hacc : BC.Access (Γ.extend Ω.hidden []) σ P k τ Pi) (hcap : Capa.Sim k k') (v : Value)
    (hrel : SharedSubtypeVT D Δ (Γ.extend Ω.hidden []) v σ)
    (pre ρ : Path) (halσ : BC.Value.AllValidLifetimes (Γ.extend Ω.hidden []) σ)
    (hread : EnvRead Ω ρ v) :
    ∃ v_a π',
      PlaceEval (Γ.extend Ω.hidden []) Ω pre v P k' v_a π' ∧
      SharedSubtypeVT D Δ (Γ.extend Ω.hidden []) v_a τ ∧
      Value.AllValidLifetimes (Γ.extend Ω.hidden []) v_a := by
  obtain ⟨n, hn⟩ := hacc.fuel
  exact placeEval_shared_subtype_aux n Ω.loanSet.card (V := ∅) (hwf.extend_hidden hX)
    (Env.wfCtx_le_self _ Ω) (fun h => hwf.allLive_read h) hacyc (Finset.empty_subset _) (by simp) hn hcap v hrel
    P rfl σ rfl pre ρ (hwf.allLive_read hread) halσ hread Env.ZeroReach.empty

/-- The shared-access simulation in `Γ ∪ {hidden(Ω), ∅}`: BC's access to a named binding,
    whose BC view avoids the hidden lifetimes (`hidden_wf`), carries over to that context. -/
theorem access_shared_hidden {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Value} {π : BC.Path}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hacyc : Ω.BorrowDepAcyclic)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut τ π) :
    ∃ v π' ρ',
      Place Γ Ω p .immut v π' ∧
      SharedSubtypeVT D Δ (Γ.extend Ω.hidden []) v τ ∧
      EnvRead Ω ρ' v ∧ Value.AllValidLifetimes (Γ.extend Ω.hidden []) v := by
  cases hacc with
  | base hfind hlook hacc hpath =>
      obtain ⟨i_l, v_bind, hf_l, hl_l, hto_eq⟩ := Ω.toBC_resolve hfind hlook
      obtain ⟨⟨b, w⟩, hget, hw⟩ := Option.map_eq_some_iff.mp hl_l
      simp only at hw
      subst w
      have hnamed := Env.binder_of_findVarPos hf_l hget
      subst hnamed
      have hread : EnvRead Ω ⟨i_l, []⟩ v_bind := EnvRead.base hl_l (Read.base rfl rfl)
      have hwh := hwf.extend_hidden hhw.not_live
      have hal := hwf.allLive_read hread
      obtain ⟨Α, hvalueWf⟩ := hwh.wellFormed_of_envRead_wfCtx hread
      have haccH : BC.Access (Γ.extend Ω.hidden []) v_bind.toBC p.elems .immut τ _ :=
        BC.Access.extend_nil hhw.not_live (hto_eq ▸ hacc)
          (fun x hx hm => hhw.not_mem_named (List.mem_of_getElem? hget) x hm hx)
          (fun _ h => by cases h)
      obtain ⟨v, π', hpe, hrel, hal_v⟩ :=
        placeEval_shared_subtype_hidden hwf hhw.not_live hacyc haccH (.immut rfl rfl) v_bind
          (hwh.sharedSubtype_refl hread rfl) ⟨i_l, []⟩ ⟨i_l, []⟩
          (toBC_allLive (hvalueWf.weak hwf.declsWf) hal rfl) hread
      obtain ⟨ρ', hread'⟩ := hpe.envRead_output hread
      exact ⟨v, π', ρ', Place.base hf_l hl_l (hpe.changeCtx_of_ne_deref (fun _ h => by cases h)),
        hrel, hread', hal_v⟩

/-- `placeEval_shared_subtype_of_valid` in `Env.wfCtx Γ Ω`, where every value of `Ω` is valid
    (`doc/Proofs/llbca.typ`, § Self-referential values: the place evaluations of the shared
    borrows are stated in that context). -/
theorem placeEval_shared_subtype_wfCtx {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    {σ : BC.Value} {P : BC.Projs} {k : BC.Capa} {k' : Capa}
    {τ : BC.Value} {Pi : BC.PathElems}
    (hacc : BC.Access (Env.wfCtx Γ Ω) σ P k τ Pi) (hcap : Capa.Sim k k') (v : Value)
    (hrel : SharedSubtypeVT D Δ (Env.wfCtx Γ Ω) v σ)
    (pre ρ : Path) (halσ : BC.Value.AllValidLifetimes (Env.wfCtx Γ Ω) σ)
    (hread : EnvRead Ω ρ v) :
    ∃ v_a π',
      PlaceEval (Env.wfCtx Γ Ω) Ω pre v P k' v_a π' ∧
      SharedSubtypeVT D Δ (Env.wfCtx Γ Ω) v_a τ ∧
      Value.AllValidLifetimes (Env.wfCtx Γ Ω) v_a := by
  obtain ⟨n, hn⟩ := hacc.fuel
  exact placeEval_shared_subtype_aux n Ω.loanSet.card (V := ∅) hwf (BC.Ctx.Le.refl _)
    (fun h => hwf.allLive_read_wfCtx h) hacyc (Finset.empty_subset _) (by simp) hn hcap v hrel
    P rfl σ rfl pre ρ (hwf.allLive_read_wfCtx hread) halσ hread Env.ZeroReach.empty

/-- The shared-access simulation in `Env.wfCtx Γ Ω`: BC's access to a named binding, whose BC
    view avoids the hidden lifetimes (`hidden_wf`), carries over to that context. -/
theorem access_shared_wfCtx {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Value} {π : BC.Path}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hacyc : Ω.BorrowDepAcyclic)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut τ π) :
    ∃ v π' ρ',
      Place Γ Ω p .immut v π' ∧
      SharedSubtypeVT D Δ (Env.wfCtx Γ Ω) v τ ∧
      EnvRead Ω ρ' v ∧ Value.AllValidLifetimes (Env.wfCtx Γ Ω) v := by
  cases hacc with
  | base hfind hlook hacc hpath =>
      obtain ⟨i_l, v_bind, hf_l, hl_l, hto_eq⟩ := Ω.toBC_resolve hfind hlook
      obtain ⟨⟨b, w⟩, hget, hw⟩ := Option.map_eq_some_iff.mp hl_l
      simp only at hw
      subst w
      have hnamed := Env.binder_of_findVarPos hf_l hget
      subst hnamed
      have hread : EnvRead Ω ⟨i_l, []⟩ v_bind := EnvRead.base hl_l (Read.base rfl rfl)
      have hal := hwf.allLive_read_wfCtx hread
      obtain ⟨Α, hvalueWf⟩ := hwf.wellFormed_of_envRead_wfCtx hread
      have haccH : BC.Access (Env.wfCtx Γ Ω) v_bind.toBC p.elems .immut τ _ :=
        BC.Access.wfCtx hhw.not_live (hto_eq ▸ hacc)
          (fun x hx hm => hhw.not_mem_named (List.mem_of_getElem? hget) x hm hx)
          (fun _ h => by cases h)
      obtain ⟨v, π', hpe, hrel, hal_v⟩ :=
        placeEval_shared_subtype_wfCtx hwf hacyc haccH (.immut rfl rfl) v_bind
          (hwf.sharedSubtype_refl_le (BC.Ctx.Le.refl _) hread rfl) ⟨i_l, []⟩ ⟨i_l, []⟩
          (toBC_allLive (hvalueWf.weak hwf.declsWf) hal rfl) hread
      obtain ⟨ρ', hread'⟩ := hpe.envRead_output hread
      exact ⟨v, π', ρ', Place.base hf_l hl_l (hpe.changeCtx_of_ne_deref (fun _ h => by cases h)),
        hrel, hread', hal_v⟩

end BorrowCheck.LLBCA

end
