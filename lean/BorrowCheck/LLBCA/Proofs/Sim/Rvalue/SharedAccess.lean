module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers
public import BorrowCheck.LLBCA.Proofs.Typing.ViewSatLoans
public import BorrowCheck.LLBCA.Proofs.Typing.SharedReservedAccess
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessExt

@[expose] public section

/-! # The shared-access simulation

`access_shared`: whenever BC reads a place through an immutable capability,
LLBC^α can evaluate the same place and the resulting value shared-subtypes the
BC result. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)


private theorem bc_valid_get {Γ : BC.LftCtx}
    {τs : List BC.Value} (h : BC.Values.AllValidLifetimes Γ τs)
    (i : Nat) (hi : i < τs.length) :
    BC.Value.AllValidLifetimes Γ τs[i] := by
  induction τs generalizing i with
  | nil => simp at hi
  | cons τ τs ih =>
      cases i with
      | zero => exact h.unfoldStep.1
      | succ i => exact ih h.unfoldStep.2 i (by simpa using hi)


/-- Shared typing in some shared mode whose lifetime, if any, is not dead: the
    relation `placeEval_shared_subtype` preserves along a place evaluation
    (dereferencing a shared borrow continues in the mode of its stored view). -/
def SharedSubtypeVTAny (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (v : Value)
    (τ : BC.Value) : Prop :=
  ∃ m : BC.ExtSubtypeMode, ExtModeLive Γ m ∧ SharedSubtypeVT D Δ Γ m v τ

theorem SharedSubtypeVTAny.of_strict {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Value}
    {τ : BC.Value} (h : SharedSubtypeVT D Δ Γ .sharedStrict v τ) :
    SharedSubtypeVTAny D Δ Γ v τ :=
  ⟨_, ExtModeLive.sharedStrict Γ, h⟩

/-- `SharedSubtypeVTAny` with the provenance of the mode (Lean-only): in `shared-exists(ρ)`, the
    value is saturated below `ρ` (`Value.ShcProv`), as `SharedSubtypeVT.trans` needs. -/
def SharedSubtypeVTSat (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) (v : Value)
    (τ : BC.Value) : Prop :=
  ∃ m : BC.ExtSubtypeMode, ExtModeLive Γ m ∧ SharedSubtypeVT D Δ Γ m v τ ∧ Value.ShcProv Γ Ω m v

theorem SharedSubtypeVTSat.of_strict {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {v : Value}
    {τ : BC.Value} (h : SharedSubtypeVT D Δ Γ .sharedStrict v τ) :
    SharedSubtypeVTSat D Δ Γ Ω v τ :=
  ⟨_, ExtModeLive.sharedStrict Γ, h, Value.ShcProv.sharedStrict⟩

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
    ∀ (n m : Nat) {Γ : LftCtx} {Ω : Env} {V : Finset LoanId}
      {σ : BC.Value} {P : BC.Projs} {k : BC.Capa} {k' : Capa}
      {τ : BC.Value} {Pi : BC.PathElems},
    Env.WellFormedAndLive D Δ Γ Ω → Env.LoansHiddenSat Γ Ω →
    Ω.BorrowDepAcyclic → V ⊆ Ω.loanSet → Ω.loanSet.card - V.card ≤ m →
    AccessFuel Γ n σ P k τ Pi → Capa.Sim k k' → ∀ (v : Value),
    SharedSubtypeVTSat D Δ Γ Ω v σ →
    ∀ (P₀ : BC.Projs), P = P₀ → ∀ (σ₀ : BC.Value), σ = σ₀ →
    ∀ (pre ρ : Path),
      Value.AllValidLifetimes Γ v → BC.Value.AllValidLifetimes Γ.toBC σ → EnvRead Ω ρ v →
      Env.ZeroReach Ω V v →
    ∃ v_a π',
      PlaceEval Γ Ω pre v P k' v_a π' ∧
      SharedSubtypeVTSat D Δ Γ Ω v_a τ ∧ Value.AllValidLifetimes Γ v_a := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n decr => {
  intro m
  induction m using Nat.strong_induction_on with
  | h m decrV => {
  intro Γ Ω V σ P k k' τ Pi hwf hsatL hacyc hVsub hVcard hacc hcap v hrelAny P₀ hP₀ σ₀ hσ₀
  intro pre ρ hal halσ hread hzr
  obtain ⟨md, hmd, hrel, hprov⟩ := hrelAny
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
          exact ⟨_, pre, .base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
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
          exact ⟨_, pre, .base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
      | derefBox hs | derefMutBorrow hs | derefSharedBorrow hs | enterMutableLoan hs
      | enterSharedLoan hs | enterReservedLoan hs | fieldTuple hs | fieldCons hs => cases hs
  | resLoan hv ha hb hp hc hm hs ih =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => (BC.LftDead.leDead hd hb).not_live hal.2.2.1
      have hroot := ExtReservedRoot.resLoan hmd hnotDead hs
      rcases hroot.accessSim hmd halσ hacc with ⟨hP, ht⟩ |
          ⟨m', inner, Q, hm', hac, hali, hsi⟩ |
          ⟨m', inner, Q, hm', hac, hali, ho, hsi, hbound⟩
      · subst P₀; subst τ
        exact ⟨_, pre, .base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
      · obtain ⟨Α, hwr⟩ := hwf.wellFormed_of_envRead hread
        have hs' := SharedSubtypeVT.trans hmd.1 hwf.declsWf hwr
          hprov.satBelowMode
          hwhole hsi
        exact decr m' hm' Ω.loanSet.card hwf hsatL hacyc hVempty hCardEmpty hac hcap _ ⟨_, hmd, hs', hprov⟩
          P₀ rfl inner rfl pre ρ hal hali hread Env.ZeroReach.empty
      · have hrc := hread.append (.resLoan rfl rfl (.base rfl rfl))
        obtain ⟨Α, hwc⟩ := hwf.wellFormed_of_envRead hrc
        have hcs : SharedSubtypeVT D Δ _ .sharedStrict _ _ := hmd.1.strict_eq ▸ hc
        obtain ⟨va, π', he, ht, hl⟩ := decr m' hm' Ω.loanSet.card hwf hsatL hacyc hVempty hCardEmpty
          hac hcap _ ⟨_, hmd, by
            -- TODO(exadt-w3): the content is typed at the reserved loan's current type in
            -- `shared-strict` (`hcs`, well formed by `hwc`), and the accessed `inner` is reached
            -- from it by extended steps each in some live shared mode (`hsi : ExtSharedReach`:
            -- the content premise of ExtSubtype-Shared-ReservedLoan-Exists is in
            -- `cross(Γ, m, α')`, not in `m`). Folding `SharedSubtypeVT.trans` along the reach
            -- needs the view in the mode of each step (mode conversion of shared typing). The
            -- provenance of `md` for the content (`Value.ShcProv Γ md c`) is also needed: in
            -- `md = shared-exists(ρ)`, the content of the reserved loan is saturated below the
            -- lifetimes `ρ' ≤ ρ` with `ρ' ≤ α₀` (`Value.HiddenSatBelow.cross`).
            exact sorry⟩ P₀ rfl inner rfl (pre ++ [PathElem.loan]) _ hal.2.2.2.2.1 hali hrc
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
      have hroot := ExtReservedRoot.resBorrow (current := .tuple []) hmd hnotDead hs
      rcases hroot.accessSim hmd halσ hacc with ⟨hP, ht⟩ |
          ⟨m', inner, Q, hm', hac, hali, hsi⟩ |
          ⟨m', inner, Q, hm', hac, hali, ho, hsi⟩
      · subst P₀; subst τ
        exact ⟨_, pre, .base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
      · obtain ⟨Α, hwr⟩ := hwf.wellFormed_of_envRead hread
        have hs' := SharedSubtypeVT.trans hmd.1 hwf.declsWf hwr
          hprov.satBelowMode
          hwhole hsi
        exact decr m' hm' Ω.loanSet.card hwf hsatL hacyc hVempty hCardEmpty hac hcap _ ⟨_, hmd, hs', hprov⟩
          P₀ rfl inner rfl pre ρ hal hali hread Env.ZeroReach.empty
      · cases ho
  | cyclicResLoan hv hb hm hs =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => (BC.LftDead.leDead hd hb).not_live hal.1
      obtain ⟨hP, hfinal⟩ := hs.access_usableMutLoan_base hmd hnotDead (LftCtx.allValid_of_toBC_allValid halσ) hacc.toAccess
      subst P₀
      exact ⟨_, pre, .base rfl rfl, ⟨_, hmd, .cyclicResLoan rfl hb hm hfinal, hprov⟩, hal⟩
  | activatedResLoanSkip hv hi ih =>
      subst hv
      obtain ⟨va, π', he, ht, hl⟩ := ih hwf hsatL _ hσ₀ (pre ++ [PathElem.loan]) _
        hal.2.2.1 halσ (hread.append (.activatedResLoan rfl rfl (.base rfl rfl)))
        (hzr.elem (.activatedResLoan rfl rfl (.base rfl rfl)) rfl) hmd
            (hprov.child (e := .loan) rfl (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hacc hi
      exact ⟨va, π', .enterActivatedResLoan rfl he, ht, hl⟩
  | ghost hv hi ih =>
      subst hv
      obtain ⟨va, π', he, ht, hl⟩ := ih hwf hsatL _ hσ₀ (pre ++ [PathElem.loan]) _
        hal halσ (hread.append (.ghost rfl rfl (.base rfl rfl)))
        (hzr.elem (.ghost rfl rfl (.base rfl rfl)) rfl) hmd
            (hprov.child (e := .loan) rfl (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hacc hi
      exact ⟨va, π', .enterGhost rfl he, ht, hl⟩
  | activatedResBorrowSkip hv hi ih =>
      subst hv
      obtain ⟨va, π', he, ht, hl⟩ := ih hwf hsatL _ hσ₀ (pre ++ [PathElem.loan]) _
        hal.2.2.1 halσ (hread.append (.activatedResBorrow rfl rfl (.base rfl rfl)))
        (hzr.elem (.activatedResBorrow rfl rfl (.base rfl rfl)) rfl) hmd
            (hprov.child (e := .loan) rfl (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hacc hi
      exact ⟨va, π', .enterActivatedResBorrow rfl he, ht, hl⟩
  | activatedResLoan hv ht hd hp hc hl ih =>
      subst hv; subst ht; subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst P₀; subst τ
          exact ⟨_, pre, .base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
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
          exact ⟨_, pre, .base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
      | _ => simp only [reduceCtorEq] at *
  | @cyclicResBorrow Γ₀ m₀ source target f₀ f f' p c' view ts ℓ Α_c b₀ β β' hv ht hb hm hf hc =>
      subst hv; subst ht; subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst P₀; subst τ
          exact ⟨_, pre, .base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
      | derefMutBorrow hv hp hPi hk hi =>
          injection hv with hβ hvp hvc
          rw [BC.LftVar.monadLift_eq_some_free] at hβ
          subst hβ hvp hvc
          obtain ⟨π_l, vis, β_l, f_l, ts_l, c, hl, -, hf⟩ := hwf.crbToCrl hread
          have hty := hwf.toWellFormed.crlContent_hasType hl hread
          obtain ⟨Α, hwb⟩ := hwf.wellFormed_of_envRead hread
          have hrc := hl.append (.cyclicResLoan rfl rfl (.base rfl rfl))
          obtain ⟨Α_c, hwc⟩ := hwf.wellFormed_of_envRead hrc
          have hview :=
            HasType.sharedView BC.ExtSubtypeMode.isShared_sharedStrict hwf.declsWf
              Value.SatBelowMode.sharedStrict hwc
              hwb.2.2.2.2.1 hm hty
          have hview' := SharedSubtypeVT.trans BC.ExtSubtypeMode.isShared_sharedStrict
            hwf.declsWf hwc Value.SatBelowMode.sharedStrict hview (hmd.1.strict_eq ▸ hc)
          obtain ⟨va, π', he, ht, hla⟩ := decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅)
            hwf hsatL hacyc hVempty hCardEmpty hi hcap c (.of_strict hview') _ rfl _ rfl
            (π_l ++ [PathElem.loan]) _ (hwf.allLive_read hrc) halσ.unfoldStep.2.2 hrc Env.ZeroReach.empty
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
          exact ⟨_, pre, PlaceEval.base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | fnPtr hv hσ hs =>
      subst_vars
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | @var _ _ _ _ name v_inner hv hσ hcontains =>
      subst_vars
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | @tuple _ _ _ _ vs τs hv hσ hlen hcomponents ih =>
      subst hv
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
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
              hwf hsatL hacyc hVempty hCardEmpty hinner hcap vs[tupleIndex]
              ⟨_, hmd, hcomponents tupleIndex hiValue,
                hprov.child (e := .field tupleIndex) (by exact List.getElem?_eq_getElem hiValue)
                  (fun _ _ _ _ _ _ he => nomatch he) (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)⟩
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
  | @mutBorrow _ _ _ _ ℓ α₀ α β τ_p_0 τ_p τ'_p τ'_c v_c
      hv hσ hge hc hcur _ =>
      subst hv
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
      | derefMutBorrow hv hP hPi hallow hinner =>
          injection hv with e₁ e₂ e₃
          simp only [BC.LftVar.monadLift_eq_some_free] at e₁
          subst e₁; subst e₂; subst e₃; subst hP; subst hPi
          obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
            decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅)
              hwf hsatL hacyc hVempty hCardEmpty hinner hcap v_c ⟨_, hmd.strict, hcur, Value.ShcProv.modeStrict⟩ _ rfl τ'_c rfl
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
  | @shrBorrow Γs _ _ _ ℓ α₀ τ₀ α β τ_b τ'
      hv hσ hge hshared =>
      subst hv
      subst hσ
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
      | @derefSharedBorrow nInner source target innerTy lifetime
          ps P_inner psout Pi_inner cap
          hv hP hPi hallow hacc_inner =>
          injection hv with e₁ e₂
          simp only [BC.LftVar.monadLift_eq_some_free] at e₁
          subst e₁; subst e₂
          obtain ⟨π_l, vis_l, γ, v_l, hloan, hα₀γ, hprefixRelU⟩ :=
            hwf.sbToSl hread
          obtain ⟨_, hwfb⟩ := hwf.wellFormed_of_envRead hread
          have hprefixRel := hprefixRelU.here hwfb.2.2.1
            (Env.LoansHiddenSat.satBelow hsatL hloan hα₀γ)
          have hreal := hloan.append (Read.shrLoan rfl rfl (Read.base rfl rfl))
          obtain ⟨_, hprefixWf⟩ := hwf.wellFormed_of_envRead hreal
          have hprefixRel' :=
            SharedSubtypeVT.shrBorrow_deref hmd.1 hwf.declsWf hprefixWf hprefixRel hshared
          have hlive : ExtModeLive Γs (.sharedExists (some lifetime)) :=
            ⟨BC.ExtSubtypeMode.isShared_sharedExists _, fun _ h hd => by
              cases h
              exact hd.not_live (LftCtx.live_of_toBC_live (BC.LftLiveOptV_free.mp (by simpa using halσ.unfoldStep.1)))⟩
          have hprovL : Value.ShcProv Γs Ω (.sharedExists (some lifetime)) v_l := by
            intro ρ' hρ'
            cases hρ'
            exact hsatL hloan (BC.LftLe.trans hge hα₀γ)
              (LftCtx.not_hidden_of_toBC_live (BC.LftLiveOptV_free.mp halσ.unfoldStep.1))
          obtain ⟨v_a, π_out, hpe', hrel, hal_a⟩ :=
            decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅)
              hwf hsatL hacyc hVempty hCardEmpty hacc_inner hcap v_l ⟨_, hlive, hprefixRel', hprovL⟩
              P_inner rfl τ' rfl
              (π_l ++ [PathElem.loan]) (π_l ++ [PathElem.loan])
              (hwf.allLive_read hreal) halσ.unfoldStep.2 hreal Env.ZeroReach.empty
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
  | @shrLoan _ _ _ _ vis ℓ α β v_inner τ' hv hσ hinner _ =>
      subst hv
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
      | enterSharedLoan hv hk hP hPi hacc_inner =>
          injection hv with e₁ e₂
          simp only [BC.LftVar.monadLift_inj] at e₁
          subst e₁; subst e₂; subst hP; subst hPi
          obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
            decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅)
              hwf hsatL hacyc hVempty hCardEmpty hacc_inner hcap v_inner ⟨_, hmd, hinner,
                hprov.child (e := .loan) rfl (fun _ _ _ _ _ _ he => nomatch he) (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)⟩ _ rfl τ' rfl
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
  | @box _ _ _ _ v_inner τ' hv hσ hinner _ =>
      subst hv
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
      | derefBox hv hP hPi hacc_inner =>
          injection hv with e
          subst e; subst hP; subst hPi
          obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
            decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅)
              hwf hsatL hacyc hVempty hCardEmpty hacc_inner hcap v_inner ⟨_, hmd, hinner,
                hprov.child (e := .deref) rfl (fun _ _ _ _ _ _ _ => by simp)
                  (fun _ _ _ _ _ _ _ _ _ _ _ he => nomatch he)⟩ _ rfl τ' rfl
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
        ih hwf hsatL _ hσ₀
          (pre ++ [PathElem.bot]) _ hal halσ
          (hread.append
            (Read.bot rfl rfl (Read.base rfl rfl)))
          (hzr.elem (Read.bot rfl rfl (Read.base rfl rfl)) rfl) hmd
            (hprov.child (e := .bot) rfl (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hacc hinner
      exact ⟨v_a, π', PlaceEval.enterVirtualBottom rfl hpe, hrel, hal_a⟩
  | shrLoanLeft hv hinner ih =>
      subst hv
      obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
        ih hwf hsatL _ hσ₀
          (pre ++ [PathElem.loan]) _ hal.2 halσ
          (hread.append
            (Read.shrLoan rfl rfl (Read.base rfl rfl)))
          (hzr.elem (Read.shrLoan rfl rfl (Read.base rfl rfl)) rfl) hmd
            (hprov.child (e := .loan) rfl (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hacc hinner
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
        ih hwf hsatL _ hσ₀
          (pre ++ [PathElem.loan]) _
          hal.2.2.1 halσ
          (hread.append
            (Read.virtualMutLoan rfl rfl (Read.base rfl rfl)))
          (hzr.elem (Read.virtualMutLoan rfl rfl (Read.base rfl rfl)) rfl)
          hmd
            (hprov.child (e := .loan) rfl (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hacc hinner
      have hallow' : k' = .immut ∨ ∃ δ, k' = .deref δ := by
        cases hcap with
        | immut hk hk' => exact Or.inl hk'
        | deref δ hk hk' => exact Or.inr ⟨δ, hk'⟩
      exact ⟨v_a, π', PlaceEval.enterVirtualMutLoan rfl hallow' hpe,
        hrel, hal_a⟩
  | @shrLoanRight _ _ v_inner _ α τ' hσ hinner ih =>
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
      | enterSharedLoan hv hk hP hPi hacc_inner =>
          injection hv with e₁ e₂
          simp only [BC.LftVar.monadLift_inj] at e₁
          subst e₁; subst e₂; subst hP; subst hPi
          exact decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅)
            hwf hsatL hacyc hVempty hCardEmpty hacc_inner hcap v_inner ⟨_, hmd, hinner, hprov⟩ P₀ rfl τ' rfl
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
          exact ⟨_, pre, .base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
      | derefMutBorrow hv hP hPi hallow hinner =>
          injection hv with hα hτp hτc
          subst_free
          obtain ⟨_, hsourceWf⟩ := hwf.wellFormed_of_envRead hread
          have hnone :=
            hsourceWf.deadMutBorrow_lifetime_eq_none
              hal
          subst hnone
          exact (hge.not_le_none (LftCtx.live_of_toBC_live (BC.LftLiveOptV_free.mp halσ.unfoldStep.1))).elim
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
          exact ⟨_, pre, .base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
      | derefMutBorrow hv hP hPi hallow hinner =>
          injection hv with hα hτp hτc
          subst_free
          obtain ⟨_, hsourceWf⟩ := hwf.wellFormed_of_envRead hread
          exact (LftCtxWellFormed.not_live_of_dead
            (BC.LftDead.leDead hsourceWf.2.1 hge) (LftCtx.live_of_toBC_live (BC.LftLiveOptV_free.mp halσ.unfoldStep.1))).elim
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | @cyclicMutLoan Γc mc _ _ vis ℓ Α_c α β τ_f τ_view τ_seq hv hmem hshared =>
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
      obtain ⟨_, hcmlWf⟩ := hwf.wellFormed_of_envRead hread
      obtain ⟨π_b, β_b, τ_bp_0, τ_bp, τ_bc_0, τ_bc, v_c, hborrow, -⟩ := hwf.cmlToCmb hread
      have hreadC := hborrow.append
        (Read.cyclicMutBorrow (v := Value.cyclicMutBorrow ℓ Α_c β_b τ_bp_0 τ_bp τ_bc_0 τ_bc v_c)
          rfl rfl (Read.base rfl rfl))
      have halC := hwf.allLive_read hreadC
      obtain ⟨_, hwfC⟩ := hwf.wellFormed_of_envRead hreadC
      have hprovC : Value.ShcProv Γc Ω mc v_c := hprov.cml_content hborrow
      have hviewC :=
        HasType.sharedView hmd.1 hwf.declsWf
          hprovC.satBelowMode
          hwfC hcmlWf.2.2.1 hmem
          (hwf.toWellFormed.cmbContent_hasType hread hborrow)
      -- TODO(exadt-w3): SharedSubtype-CyclicMutableLoan now relates the view through the
      -- pinned relation `pn` (reference 30384077). Missing: the head inversion of a `Pin` at a
      -- mutable-loan source (`BC.ExtSubtype.mutLoan_source_inv` along the pinned steps, whose
      -- contexts bind lifetimes), with `Pin` remainders, and `SharedSubtypeVT.trans` along a
      -- `Pin`. The case below still uses a single extended-subtyping step.
      have hsharedE := (sorry : ∀ {a b : BC.Value}, Pin D Δ (.ext Γc) ∅ mc a b →
        BC.ExtSubtype D Δ.toBC (.ext Γc) ∅ mc a b) hshared
      clear hshared
      rcases hsharedE.mutLoan_source_inv hmd with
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
            exact ⟨_, pre, .base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
        | @enterMutableLoan nInner _ _ _ _ ps Pin ps' Piin capa
            hvσ hdead hP hPi hinner =>
            subst hP
            subst hPi
            injection hvσ with hβ' hσ'
            subst hβ'
            subst hσ'
            rcases hcase with hsub | hsub
            · obtain ⟨v_a, π', hpe, hrelA, halA⟩ :=
                decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅) hwf hsatL hacyc hVempty hCardEmpty hinner hcap v_c
                  ⟨_, hmd, SharedSubtypeVT.trans hmd.1 hwf.declsWf hwfC
                    hprovC.satBelowMode
                    hviewC hsub, hprovC⟩
                  P₀ rfl _ rfl
                  (π_b ++ [PathElem.cycle]) (π_b ++ [PathElem.cycle])
                  halC halσ.unfoldStep.2 hreadC Env.ZeroReach.empty
              exact ⟨v_a, π', .cyclicMutLoan rfl hborrow hpe, hrelA, halA⟩
            · exact decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅) hwf hsatL hacyc hVempty hCardEmpty hinner hcap _
                ⟨_, hmd, .cyclicMutLoan rfl hmem (.of_ext (hsub _ rfl hdead)), hprov⟩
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
            exact ⟨_, pre, .base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
        | @enterSharedLoan nInner _ _ _ _ ps Pin ps' Piin capa
            hvσ hk hP hPi hinner =>
            subst hP
            subst hPi
            injection hvσ with hρ hσ'
            subst hρ
            subst hσ'
            exact decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅) hwf hsatL hacyc hVempty hCardEmpty hinner hcap _
              ⟨_, hmd, .cyclicMutLoan rfl hmem (.of_ext (hsub _ rfl)), hprov⟩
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
            exact ⟨_, pre, .base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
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
            exact ⟨_, pre, .base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
        | derefMutBorrow hvσ hP hPi hallow hinner =>
            injection hvσ with hα' hτp hτc
            subst_vars
            exact ((hdeadb : BC.LftDead _ (some _)).not_live
              (LftCtx.live_of_toBC_live (BC.LftLiveOptV_free.mp halσ.unfoldStep.1))).elim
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
            exact ⟨_, pre, .base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
        | derefSharedBorrow hvσ hP hPi hallow hinner =>
            injection hvσ with hα' hτ'
            subst_vars
            exact ((hdeadb : BC.LftDead _ (some _)).not_live
              (LftCtx.live_of_toBC_live (BC.LftLiveOptV_free.mp halσ.unfoldStep.1))).elim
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
        have hrelC : SharedSubtypeVTSat D Δ _ _ v_c _ :=
          ⟨_, hmd, SharedSubtypeVT.trans hmd.1 hwf.declsWf hwfC
            hprovC.satBelowMode
            hviewC hsub, hprovC⟩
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
            hwf hsatL hacyc (Env.ZeroReach.insert_subset hVsub hread hloanId)
            (le_refl _) hacc hcap v_c hrelC P₀ rfl _ rfl
            (π_b ++ [PathElem.cycle]) (π_b ++ [PathElem.cycle])
            halC halσ hreadC (Env.ZeroReach.jump hzr hborrow rfl hloanId)
        exact ⟨v_a, π', .cyclicMutLoan rfl hborrow hpe, hrelA, halA⟩
      · subst hσ
        cases hacc with
        | base hP hτ hPi =>
            subst P₀; subst τ
            exact ⟨_, pre, .base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
        | enterReservedLoan hv hl hk hp hPi hi =>
            cases hv
            exact (hl.not_dead (by simpa only [BC.LftVar.toFree?_monadLift] using hdeadb)).elim
        | _ => simp only [reduceCtorEq] at *
      · subst hσ
        cases hacc with
        | base hP hτ hPi =>
            subst P₀; subst τ
            exact ⟨_, pre, .base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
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
          exact ⟨_, pre, .base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
      | derefSharedBorrow hv hP hPi hallow hinner =>
          injection hv with hα hτ
          subst_free
          obtain ⟨_, hsourceWf⟩ := hwf.wellFormed_of_envRead hread
          have hnone :=
            hsourceWf.deadShrBorrow_lifetime_eq_none
              hal
          subst hnone
          exact (hge.not_le_none (LftCtx.live_of_toBC_live (BC.LftLiveOptV_free.mp halσ.unfoldStep.1))).elim
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | mutLoan hv hle hmem hshared =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        (BC.LftLiveNonempty.of_le (a := some _) hal.1 hle).not_dead
      obtain ⟨hP, hfinal⟩ :=
        hshared.access_usableMutLoan_base hmd
          hnotDead (LftCtx.allValid_of_toBC_allValid halσ) hacc.toAccess
      subst P₀
      exact ⟨_, pre, .base rfl rfl,
        ⟨_, hmd, .mutLoan rfl hle hmem hfinal, hprov⟩, hal⟩
  | virtualMutLoan hv hle hmem hshared =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        (BC.LftLiveNonempty.of_le (a := some _) hal.1 hle).not_dead
      obtain ⟨hP, hfinal⟩ :=
        hshared.access_usableMutLoan_base hmd
          hnotDead (LftCtx.allValid_of_toBC_allValid halσ) hacc.toAccess
      subst P₀
      exact ⟨_, pre, .base rfl rfl,
        ⟨_, hmd, .virtualMutLoan rfl hle hmem hfinal, hprov⟩, hal⟩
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
          exact ⟨_, pre, .base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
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
              hwf hsatL hacyc hVempty hCardEmpty haccInner hcap v_inner ⟨_, hmd.strict, hinner, Value.ShcProv.modeStrict⟩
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
          exact ⟨_, pre, .base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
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
          exact ⟨_, pre, .base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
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
          exact ⟨_, pre, .base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
      | @enterMutableLoan nInner source targetValue targetInner
          targetLifetime ps P ps' targetPi capa
          hv hdead hP hPi haccInner =>
          subst hP
          subst hPi
          injection hv
          subst_free
          obtain ⟨_, hwfv⟩ := hwf.wellFormed_of_envRead hread
          have hinnerΓ :=
            hinner.mono_of_wf hwf.declsWf hwfv
              (LftCtx.kill_toLftCtx _ _ ▸ BC.Ctx.Le.kill_dead hdead)
          exact decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅)
            hwf hsatL hacyc hVempty hCardEmpty haccInner hcap _ (.of_strict hinnerΓ)
            P₀ rfl targetInner rfl pre ρ
            hal halσ.unfoldStep.2 hread Env.ZeroReach.empty
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | fakeMutLoanSkip hv hinner ih =>
      subst hv
      obtain ⟨v_a, π', hpe, hrel, hal_a⟩ :=
        ih hwf hsatL _ hσ₀
          (pre ++ [PathElem.loan]) _
          hal.2 halσ
          (hread.append
            (Read.fakeMutLoan rfl rfl (Read.base rfl rfl)))
          (hzr.elem (Read.fakeMutLoan rfl rfl (Read.base rfl rfl)) rfl)
          hmd
            (hprov.child (e := .loan) rfl (fun _ _ _ _ _ _ he => nomatch he)
            (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) hacc hinner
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
          exact ⟨_, pre, PlaceEval.base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | @cons Γ₁ _ _ _ T n consFlag βs τs' τs'' vs ηs μs
      hv hσ hlenτ hcompat hlen hcomponents ih =>
      subst hv
      subst hσ
      subst σ₀
      have hvals : Values.AllValidLifetimes Γ₁ vs := by
        cases βs with
        | none => exact hal.1
        | some βs => exact hal.2.2.1
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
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
              hwf hsatL hacyc hVempty hCardEmpty hinner hcap vs[fieldIndex]
              ⟨_, hmd, hcomponents fieldIndex hiValue,
                hprov.child (e := .field fieldIndex) (by exact List.getElem?_eq_getElem hiValue)
                  (fun _ _ _ _ _ _ he => nomatch he) (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)⟩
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
  | cyclicMutBorrowExists hv hσ hmρ hge hp hshared =>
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
          exact ⟨_, pre, .base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
      | derefMutBorrow hv hP hPi hallow hinner =>
          injection hv with hα hτp hτc
          subst_free
          obtain ⟨_, hsourceWf⟩ := hwf.wellFormed_of_envRead hread
          exact (LftCtxWellFormed.not_live_of_dead
            (BC.LftDead.leDead hsourceWf.2.1 hge) (LftCtx.live_of_toBC_live (BC.LftLiveOptV_free.mp halσ.unfoldStep.1))).elim
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | deadMutBorrowExists hv hσ hmρ hge hp hshared =>
      subst hv
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP
          subst hτ
          subst hPi
          exact ⟨_, pre, .base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
      | derefMutBorrow hv hP hPi hallow hinner =>
          injection hv with hα hτp hτc
          subst_free
          obtain ⟨_, hsourceWf⟩ := hwf.wellFormed_of_envRead hread
          have hnone :=
            hsourceWf.deadMutBorrow_lifetime_eq_none
              hal
          subst hnone
          exact (hge.not_le_none (LftCtx.live_of_toBC_live (BC.LftLiveOptV_free.mp halσ.unfoldStep.1))).elim
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | mutLoanExists hv hmρ hle hmem hshared =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => hmd.2 _ hmρ (BC.LftDead.leDead hd hle)
      obtain ⟨hP, hfinal⟩ :=
        hshared.access_usableMutLoan_base hmd
          hnotDead (LftCtx.allValid_of_toBC_allValid halσ) hacc.toAccess
      subst P₀
      exact ⟨_, pre, .base rfl rfl,
        ⟨_, hmd, .mutLoanExists rfl hmρ hle hmem hfinal, hprov⟩, hal⟩
  | virtualMutLoanExists hv hmρ hle hmem hshared =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => hmd.2 _ hmρ (BC.LftDead.leDead hd hle)
      obtain ⟨hP, hfinal⟩ :=
        hshared.access_usableMutLoan_base hmd
          hnotDead (LftCtx.allValid_of_toBC_allValid halσ) hacc.toAccess
      subst P₀
      exact ⟨_, pre, .base rfl rfl,
        ⟨_, hmd, .virtualMutLoanExists rfl hmρ hle hmem hfinal, hprov⟩, hal⟩
  | fakeMutLoanExists hv hσ hmρ hle hinner ih =>
      rename_i α₀ β v_inner τ_inner
      subst hv
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP
          subst hτ
          subst hPi
          exact ⟨_, pre, .base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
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
              hwf hsatL hacyc hVempty hCardEmpty haccInner hcap v_inner ⟨_, ExtModeLive.sharedStrict _, hinner,
                Value.ShcProv.sharedStrict⟩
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
  | resBorrowExists hv hmρ ha hb hm hf hs =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => hmd.2 _ hmρ (BC.LftDead.leDead hd ha)
      have hroot := ExtReservedRoot.resBorrow (current := .tuple []) hmd hnotDead hs
      rcases hroot.accessSim hmd halσ hacc with ⟨hP, ht⟩ |
          ⟨m', inner, Q, hm', hac, hali, hsi⟩ |
          ⟨m', inner, Q, hm', hac, hali, ho, hsi⟩
      · subst P₀; subst τ
        exact ⟨_, pre, .base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
      · obtain ⟨Α, hwr⟩ := hwf.wellFormed_of_envRead hread
        have hs' := SharedSubtypeVT.trans hmd.1 hwf.declsWf hwr
          hprov.satBelowMode
          hwhole hsi
        exact decr m' hm' Ω.loanSet.card hwf hsatL hacyc hVempty hCardEmpty hac hcap _ ⟨_, hmd, hs', hprov⟩
          P₀ rfl inner rfl pre ρ hal hali hread Env.ZeroReach.empty
      · cases ho
  | cyclicResLoanExists hv hmρ hb hm hs =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => hmd.2 _ hmρ (BC.LftDead.leDead hd hb)
      obtain ⟨hP, hfinal⟩ := hs.access_usableMutLoan_base hmd hnotDead (LftCtx.allValid_of_toBC_allValid halσ) hacc.toAccess
      subst P₀
      exact ⟨_, pre, .base rfl rfl, ⟨_, hmd, .cyclicResLoanExists rfl hmρ hb hm hfinal, hprov⟩, hal⟩
  | resLoanExists hv hmρ hμ ha hb hp hc hm hs ih =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => hmd.2 _ hmρ (BC.LftDead.leDead hd hb)
      have hroot := ExtReservedRoot.resLoan hmd hnotDead hs
      rcases hroot.accessSim hmd halσ hacc with ⟨hP, ht⟩ |
          ⟨m', inner, Q, hm', hac, hali, hsi⟩ |
          ⟨m', inner, Q, hm', hac, hali, ho, hsi, hbound⟩
      · subst P₀; subst τ
        exact ⟨_, pre, .base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
      · obtain ⟨Α, hwr⟩ := hwf.wellFormed_of_envRead hread
        have hs' := SharedSubtypeVT.trans hmd.1 hwf.declsWf hwr
          hprov.satBelowMode
          hwhole hsi
        exact decr m' hm' Ω.loanSet.card hwf hsatL hacyc hVempty hCardEmpty hac hcap _ ⟨_, hmd, hs', hprov⟩
          P₀ rfl inner rfl pre ρ hal hali hread Env.ZeroReach.empty
      · -- TODO(exadt-w3): SharedSubtype-ReservedLoan-Exists, BC entering the reserved loan
        -- through its observed current type: the content `v_c` is typed in
        -- `cross(Γ, shared-exists(μ), α'^?)` (`ρ ≤ μ`), while the observed current relation
        -- is in `m` (`ExtReservedRoot`); composing them needs the mode lowering of shared
        -- typing (`cross(Γ, shared-exists(μ), α'^?)` vs `m`), as in `SharedSubtypeVT.trans`.
        sorry
  | mutBorrowExists hv hσ hmρ hγ hge hp hcur hb ih =>
      subst hv
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
      | derefMutBorrow hv hP hPi hallow hinner =>
          -- TODO(exadt-w3): SharedSubtype-MutableBorrow-Exists, BC dereferencing the
          -- borrow: the content is typed at the intermediate `τ''_c` in
          -- `cross(Γ, m, γ^?)`, and the BC premise relates the whole borrow types
          -- `&γ^? mut (τ''_p | τ''_c) ≤ &β^? mut (τ'_p | τ'_c)` in `m`; continuing at `τ'_c`
          -- needs the inversion of that premise (content step in `cross(Γ, m, β^?)`) and
          -- the mode lowering of shared typing from `cross(Γ, m, γ^?)`.
          sorry
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | cyclicResBorrowExists hv hσ hmρ hb hm hf hc =>
      subst hv; subst hσ; subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst P₀; subst τ
          exact ⟨_, pre, .base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
      | derefMutBorrow hv hp hPi hk hi =>
          -- TODO(exadt-w3): SharedSubtype-CyclicReservedBorrow-Exists, BC dereferencing
          -- the borrow: the BC premise relates the whole borrow types
          -- `&β₀ mut (τ_(f,0) | τ_view) ≤ &β'^? mut (τ'_f | τ'_c)` in `m`; continuing at
          -- `τ'_c` needs the inversion of that premise (content step in
          -- `cross(Γ, m, β'^?)`) composed with the view of the cyclic reserved loan.
          sorry
      | _ => simp only [reduceCtorEq] at *
  | mutLoanRightExists hσ hmρ hinner hb ih =>
      rename_i sourceValue α τ₁ τ_inner
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP
          subst hτ
          subst hPi
          exact ⟨_, pre, .base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
      | @enterMutableLoan nInner source targetValue targetInner
          targetLifetime ps P ps' targetPi capa
          hv hdead hP hPi haccInner =>
          subst hP
          subst hPi
          injection hv
          subst_free
          obtain ⟨_, hvWf⟩ := hwf.wellFormed_of_envRead hread
          have hstep := hb.trans_ext (.mutLoanDeadLeft rfl rfl hmd.1.ne_fnptr hdead
            (BC.ExtSubtype.refl_ext _))
          have hinner' := SharedSubtypeVT.trans hmd.1 hwf.declsWf hvWf
            hprov.satBelowMode
            hinner hstep
          exact decr _ (Nat.lt_succ_self _) Ω.loanSet.card (V := ∅)
            hwf hsatL hacyc hVempty hCardEmpty haccInner hcap _ ⟨_, hmd, hinner', hprov⟩
            P₀ rfl targetInner rfl pre ρ
            hal halσ.unfoldStep.2 hread Env.ZeroReach.empty
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | resBorrowRightExists hσ hmρ hinner hb ih =>
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP
          subst hτ
          exact ⟨_, pre, .base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | lower hmρ hle hinner ih =>
      -- TODO(exadt-w3): SharedSubtype-Lower case: a non-base access needs the IH for the inner view in `shared-exists(ρ)`, i.e. `ShcProv Γ Ω (shared-exists(ρ)) v` (saturation below the longer `ρ`), while `hprov` only gives it below `ρ'`.
      sorry
  | adtView hv hσ hmρ hview =>
      -- A folded ADT admits no projection in BC, so only `Access-Base` applies.
      subst hv
      subst hσ
      subst σ₀
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, PlaceEval.base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
      | _ =>
          clear decr
          simp only [reduceCtorEq] at *
  | symbolicElim hv ht hs ih | symbolicSubtype hv ht hs ih =>
      subst_vars
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, .base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
      | derefBox hv | derefMutBorrow hv | derefSharedBorrow hv
      | enterMutableLoan hv | enterSharedLoan hv | enterReservedLoan hv
      | fieldTuple hv | fieldCons hv => cases hv
  | ifThenElseTrue hv ht h₀ h₁ ih | ifThenElseFalse hv ht h₀ h₁ ih =>
      subst_vars
      cases hacc with
      | base hP hτ hPi =>
          subst hP; subst hτ; subst hPi
          exact ⟨_, pre, .base rfl rfl, ⟨_, hmd, hwhole, hprov⟩, hal⟩
      | derefBox hv | derefMutBorrow hv | derefSharedBorrow hv
      | enterMutableLoan hv | enterSharedLoan hv | enterReservedLoan hv
      | fieldTuple hv | fieldCons hv => cases hv
  }
  }

theorem placeEval_shared_subtype {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hsatL : Env.LoansHiddenSat Γ Ω)
    (hacyc : Ω.BorrowDepAcyclic)
    {σ : BC.Value} {P : BC.Projs} {k : BC.Capa} {k' : Capa}
    {τ : BC.Value} {Pi : BC.PathElems}
    (hacc : BC.Access Γ σ P k τ Pi) (hcap : Capa.Sim k k') (v : Value)
    (hrel : SharedSubtypeVTSat D Δ Γ Ω v σ)
    (P₀ : BC.Projs) (hP₀ : P = P₀)
    (σ₀ : BC.Value) (hσ₀ : σ = σ₀) :
    ∀ (pre ρ : Path),
      Value.AllValidLifetimes Γ v → BC.Value.AllValidLifetimes Γ.toBC σ → EnvRead Ω ρ v →
    ∃ v_a π',
      PlaceEval Γ Ω pre v P k' v_a π' ∧
      SharedSubtypeVTSat D Δ Γ Ω v_a τ ∧ Value.AllValidLifetimes Γ v_a := by
  intro pre ρ hal halσ hread
  obtain ⟨n, hn⟩ := hacc.fuel
  exact placeEval_shared_subtype_aux n Ω.loanSet.card (V := ∅) hwf hsatL hacyc
    (Finset.empty_subset _) (by simp) hn hcap v hrel P₀ hP₀ σ₀ hσ₀
    pre ρ hal halσ hread Env.ZeroReach.empty

private theorem placeEval_shared {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hsatL : Env.LoansHiddenSat Γ Ω)
    (hacyc : Ω.BorrowDepAcyclic)
    {σ : BC.Value} {P : BC.Projs} {k : BC.Capa} {τ : BC.Value} {Pi : BC.PathElems}
    (hacc : BC.Access Γ σ P k τ Pi) (v : Value) :
    k = .immut → ∀ (pre ρ : Path), v.toBC = σ →
      Value.AllValidLifetimes Γ v → v.toBC.AllValidLifetimes Γ.toBC → EnvRead Ω ρ v →
    ∃ v_a π',
      PlaceEval Γ Ω pre v P .immut v_a π' ∧
      SharedSubtypeVTSat D Δ Γ Ω v_a τ ∧ Value.AllValidLifetimes Γ v_a := by
  intro hk pre ρ hto hal halB hread
  subst k
  exact placeEval_shared_subtype hwf hsatL hacyc hacc (.immut rfl rfl) v
    (.of_strict (hwf.sharedSubtype_refl BC.ExtSubtypeMode.isShared_sharedStrict
      Value.SatBelowMode.sharedStrict hread hto))
    _ rfl _ rfl pre ρ hal (hto ▸ halB) hread

theorem access_shared {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {τ : BC.Value} {π : BC.Path}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hsatL : Env.LoansHiddenSat Γ Ω)
    (hfree : ∀ x w, (.named x, w) ∈ Ω.bindings → w.toBC.lifetimes ∩ Γ.hidden = ∅)
    (hacyc : Ω.BorrowDepAcyclic)
    (hacc : BC.EnvAccess Γ Ω.toBC p .immut τ π) :
    ∃ v π' ρ',
      Place Γ Ω p .immut v π' ∧ SharedSubtypeVTSat D Δ Γ Ω v τ ∧
      EnvRead Ω ρ' v ∧ Value.AllValidLifetimes Γ v := by
  cases hacc with
  | base hfind hlook hacc hpath =>
      obtain ⟨i_l, v_bind, hf_l, hl_l, hto_eq⟩ := Ω.toBC_resolve hfind hlook
      obtain ⟨pr, hpr, hpr2⟩ := Option.map_eq_some_iff.mp hl_l
      have hal : Value.AllValidLifetimes Γ v_bind :=
        hpr2 ▸ hwf.allLive pr (List.mem_of_getElem? hpr)
      have halB : v_bind.toBC.AllValidLifetimes Γ.toBC := by
        obtain ⟨b, w⟩ := pr
        simp only at hpr2
        subst hpr2
        have hb := Env.binder_of_findVarPos hf_l hpr
        subst hb
        have hm := List.mem_of_getElem? hpr
        exact hwf.binding_toBC_allValid_toBC hm (hfree _ _ hm)
      have hto := hto_eq
      have hread : EnvRead Ω ⟨i_l, []⟩ v_bind :=
        EnvRead.base hl_l (Read.base rfl rfl)
      obtain ⟨v, π', hpe, hrel, hal_v⟩ :=
        placeEval_shared hwf hsatL hacyc hacc v_bind rfl
          ⟨i_l, []⟩ ⟨i_l, []⟩ hto hal halB hread
      obtain ⟨ρ', hread'⟩ := hpe.envRead_output hread
      exact ⟨v, π', ρ', Place.base hf_l hl_l hpe, hrel, hread', hal_v⟩

end BorrowCheck.LLBCA

end
