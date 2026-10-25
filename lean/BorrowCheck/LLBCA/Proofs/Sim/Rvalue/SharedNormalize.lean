module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessExt
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.ZeroBorrowGraph

@[expose] public section

/-! # Normalizing a place to a shared borrow

`Place.normalize_sharedBorrow`: a place whose value shared-subtypes a shared
borrow can be re-evaluated to an actual shared borrow, by entering through the
loans, bottoms, dead borrows, and actual conditional payloads the value may be
wrapped in. The
`Place.enter_output_*` lemmas are those entering steps. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem PlaceEval.then_empty {Ω : Env} {π π' π'' : Path}
    {v v' out : Value} {P : Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k v' π')
    (hnext : PlaceEval Γ Ω π' v' [] k out π'') :
    PlaceEval Γ Ω π v P k out π'' := by
  induction h with
  | ifThenElse hv hi ih => exact .ifThenElse hv (ih hnext)
  | enterReservedLoan hv hk hi ih => exact .enterReservedLoan hv hk (ih hnext)
  | enterActivatedResLoan hv hi ih => exact .enterActivatedResLoan hv (ih hnext)
  | enterActivatedResBorrow hv hi ih => exact .enterActivatedResBorrow hv (ih hnext)
  | cyclicResBorrow hv hp hc hr hi ih => exact .cyclicResBorrow hv hp hc hr (ih hnext)
  | base hP hv =>
      subst hP; subst hv
      exact hnext
  | derefBox hv hP _ ih =>
      exact PlaceEval.derefBox hv hP (ih hnext)
  | derefMutBorrow hv hP hallow _ ih =>
      exact PlaceEval.derefMutBorrow hv hP hallow (ih hnext)
  | derefMutBorrowDerefCapa hv hP hk hle _ ih =>
      exact PlaceEval.derefMutBorrowDerefCapa hv hP hk hle (ih hnext)
  | derefShrBorrow hv hread hallow _ ih =>
      exact PlaceEval.derefShrBorrow hv hread hallow (ih hnext)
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

private theorem PlaceEval.enter_output_sharedLoan {Ω : Env} {π π' : Path}
    {v v_l : Value} {P : Projs} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    (h : PlaceEval Γ Ω π v P .immut (.shrLoan vis ℓ α v_l) π') :
    PlaceEval Γ Ω π v P .immut v_l (π' ++ [PathElem.loan]) :=
  h.then_empty (PlaceEval.enterSharedLoan rfl (by decide) (PlaceEval.base rfl rfl))

theorem Place.enter_output_sharedLoan {Ω : Env} {p : BC.Place} {π : Path}
    {v_l : Value} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    (h : Place Γ Ω p .immut (.shrLoan vis ℓ α v_l) π) :
    Place Γ Ω p .immut v_l (π ++ [PathElem.loan]) := by
  cases h with
  | base hfind hlook hpe =>
      exact Place.base hfind hlook hpe.enter_output_sharedLoan

theorem Place.enter_output_ifThenElse {Ω : Env} {p : BC.Place} {π : Path}
    {s : SymbolId} {b : Bool} {v : Value} {τ_i_0 τ : BC.Value}
    (h : Place Γ Ω p .immut (.ifThenElse s b v τ_i_0 τ) π) :
    Place Γ Ω p .immut v (π ++ [PathElem.ifThenElse]) := by
  cases h with
  | base hfind hlook hpe =>
      exact .base hfind hlook
        (hpe.then_empty (.ifThenElse rfl (.base rfl rfl)))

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

theorem Place.enter_output_activatedResLoan {Ω : Env} {p : BC.Place} {π : Path}
    {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Value} {v : Value}
    (h : Place Γ Ω p .immut (.activatedResLoan α τ_p τ_c β τ_f v) π) :
    Place Γ Ω p .immut v (π ++ [PathElem.loan]) := by
  cases h with
  | base hf hl hp =>
      exact .base hf hl (hp.then_empty (.enterActivatedResLoan rfl (.base rfl rfl)))

theorem Place.enter_output_activatedResBorrow {Ω : Env} {p : BC.Place} {π : Path}
    {α β : Option Lifetime} {τ_p τ_f : BC.Value} {v : Value}
    (h : Place Γ Ω p .immut (.activatedResBorrow α τ_p β τ_f v) π) :
    Place Γ Ω p .immut v (π ++ [PathElem.loan]) := by
  cases h with
  | base hf hl hp =>
      exact .base hf hl (hp.then_empty (.enterActivatedResBorrow rfl (.base rfl rfl)))

/-- `PlaceProj-CyclicMutableLoan` as an output extension: place evaluation sees
    *through* a cyclic mutable loan and continues from the retained value of the
    matching cyclic mutable borrow, so the output path moves to
    `π_b ++ [cycle]`. -/
theorem Place.enter_output_cyclicMutLoan {Ω : Env} {p : BC.Place}
    {π π_b : Path} {v_c : Value} {vis : Bool} {ℓ : LoanId}
    {α β : Option Lifetime} {τ_f τ_p_0 τ_p τ_bc_0 τ_bc : BC.Value}
    {τ_seq : List BC.Value}
    (h : Place Γ Ω p .immut (.cyclicMutLoan vis ℓ Α_c α τ_f τ_seq) π)
    (hborrow : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_bc_0 τ_bc v_c)) :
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

/-- A shared view, in a live shared mode, of a mutable loan whose lifetime is not
    dead is never a live shared borrow type. -/
private theorem usableMutLoan_not_liveShrBorrow {Δ : TyVarCtx} {Γ : LftCtx}
    {m : BC.ExtSubtypeMode} (hm : ExtModeLive Γ m) {β' : Option Lifetime}
    {τ_view τ : BC.Value} {β : Lifetime} (hnd : ¬ BC.LftDead Γ β')
    (h : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β' τ_view) (.shrBorrow β τ))
    (hβ : BC.LftLive Γ β) : False := by
  rcases h.mutLoan_source_inv hm with
    ⟨_, _, hσ, _⟩ | ⟨_, _, hσ, _⟩ | ⟨_, hσ⟩ |
    ⟨_, _, _, hσ, _⟩ | ⟨_, _, hσ, hdeadb⟩ | ⟨hdeadβ, _⟩ |
    ⟨_, _, _, _, _, hσ, _⟩ | ⟨_, _, _, _, hσ, _⟩
  · cases hσ
  · cases hσ
  · cases hσ
  · cases hσ
  · injection hσ with hα hτ
    subst hα
    exact absurd hβ hdeadb.not_live
  · exact hnd hdeadβ
  · cases hσ
  · cases hσ

/-- The measure is `|Ω.loanSet| - |V|`, as in the auxiliary induction behind
    `placeEval_shared_subtype` (see `Proofs/Sim/Rvalue/SharedAccess.lean`);
    this judgement has no BC access to shrink, so it is the *only* component.
    Each `PlaceProj-CyclicMutableLoan` jump adds the loan's identifier to `V`,
    and `Env.BorrowDepAcyclic` forbids revisiting one. -/
private theorem Place.normalize_sharedBorrow_aux {Δ : TyVarCtx} :
    ∀ (n : Nat) {Γ : LftCtx} {Ω : Env} {V : Finset LoanId} {p : BC.Place}
      {m : BC.ExtSubtypeMode} {v : Value} {π : Path} {β : Lifetime} {τ : BC.Value},
    Env.WellFormedAndLive D Δ Γ Ω →
    Ω.BorrowDepAcyclic → V ⊆ Ω.loanSet → Ω.loanSet.card - V.card ≤ n →
    ExtModeLive Γ m →
    Place Γ Ω p .immut v π →
    SharedSubtypeVT D Δ Γ m v (.shrBorrow β τ) →
    Value.AllValidLifetimes Γ v → BC.LftLive Γ β →
    Env.ZeroReach Ω V v →
    ∃ ℓ α₀ τ₀ α τ_b π_b ρ_b π_l vis γ v_l,
      Place Γ Ω p .immut (.shrBorrow ℓ α₀ τ₀ α τ_b) π_b ∧
      BC.LftGe Γ (some α₀) (some β) ∧
      EnvRead Ω ρ_b (.shrBorrow ℓ α₀ τ₀ α τ_b) ∧
      EnvRead Ω π_l (.shrLoan vis ℓ γ v_l) ∧
      BC.LftGe Γ γ β ∧
      SharedSubtypeVT D Δ Γ (.sharedExists (some β)) v_l τ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n decrV =>
  intro Γ Ω V p m v π β τ hwf hacyc hVsub hVcard hmd hpl hrel hal hβlive hzr
  generalize htarget : BC.Value.shrBorrow β τ = target at hrel
  induction hrel generalizing p π with
  | resLoan hv ha hb hp hc hm hs ih =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => (BC.LftDead.leDead hd hb).not_live hal.2.2.1
      rw [← htarget] at hs
      have hroot := ExtReservedRoot.resLoan hmd hnotDead hs
      simp only [ExtReservedRoot] at hroot
      exact (hroot.not_live hβlive).elim
  | resLoanExists hv hmρ ha hb hp hc hm hs ih =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => hmd.2 _ hmρ (BC.LftDead.leDead hd hb)
      rw [← htarget] at hs
      have hroot := ExtReservedRoot.resLoan hmd hnotDead hs
      simp only [ExtReservedRoot] at hroot
      exact (hroot.not_live hβlive).elim
  | resBorrow hv ha hb hm hf hs =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => (BC.LftDead.leDead hd ha).not_live hal.1
      rw [← htarget] at hs
      have hroot := ExtReservedRoot.resBorrow (current := .tuple []) hmd hnotDead hs
      simp only [ExtReservedRoot] at hroot
      exact (hroot.not_live hβlive).elim
  | resBorrowExists hv hmρ ha hb hm hc hs =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => hmd.2 _ hmρ (BC.LftDead.leDead hd ha)
      rw [← htarget] at hs
      have hroot := ExtReservedRoot.resBorrow (current := .tuple []) hmd hnotDead hs
      simp only [ExtReservedRoot] at hroot
      exact (hroot.not_live hβlive).elim
  | cyclicResLoan hv hb hm hs =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => (BC.LftDead.leDead hd hb).not_live hal.1
      rw [← htarget] at hs
      exact (usableMutLoan_not_liveShrBorrow hmd hnotDead hs hβlive).elim
  | cyclicResLoanExists hv hmρ hb hm hs =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => hmd.2 _ hmρ (BC.LftDead.leDead hd hb)
      rw [← htarget] at hs
      exact (usableMutLoan_not_liveShrBorrow hmd hnotDead hs hβlive).elim
  | cyclicResBorrow hv ht hb hm hf hc | cyclicResBorrowExists hv ht hmρ hb hm hc hs
  | activatedResLoan hv ht hd hp hc hl ih | activatedResBorrow hv ht hb ih =>
      have he := htarget.trans ht
      cases he
  | activatedResLoanSkip hv hi ih =>
      subst hv
      exact ih hwf hmd hpl.enter_output_activatedResLoan hal.2.2.1 hβlive
        (hzr.elem (.activatedResLoan rfl rfl (.base rfl rfl)) rfl) htarget
  | activatedResBorrowSkip hv hi ih =>
      subst hv
      exact ih hwf hmd hpl.enter_output_activatedResBorrow hal.2.2.1 hβlive
        (hzr.elem (.activatedResBorrow rfl rfl (.base rfl rfl)) rfl) htarget
  | @shrBorrow _ m₀ _ _ ℓ α₀ τ₀ α targetα τ_b τ' hv hτ hge hinner =>
      subst hv
      injection (htarget.trans hτ) with hβ
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_inj] at hβ
      subst_vars
      obtain ⟨ρ_b, hread_b⟩ := hpl.envRead
      obtain ⟨π_l, vis, γ, v_l, hEl, hα₀γ, hrel_a⟩ := hwf.sbToSl hread_b
      obtain ⟨_, hwf_a⟩ := hwf.wellFormed_of_envRead
        (hEl.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
      have hrel_a' := SharedSubtypeVT.shrBorrow_deref hmd.1 hwf.declsWf hwf_a hrel_a hinner
      exact ⟨ℓ, α₀, τ₀, α, τ_b, π, ρ_b, π_l,
        vis, γ, v_l, hpl, hge, hread_b, hEl,
        BC.LftLe.trans hge hα₀γ, hrel_a'⟩
  | botEnter hv hinner ih =>
      subst hv
      exact ih hwf hmd hpl.enter_output_virtualBottom hal hβlive
        (hzr.elem (Read.bot rfl rfl (Read.base rfl rfl)) rfl) htarget
  | shrLoanLeft hv hinner ih =>
      subst hv
      exact ih hwf hmd hpl.enter_output_sharedLoan hal.2 hβlive
        (hzr.elem (Read.shrLoan rfl rfl (Read.base rfl rfl)) rfl) htarget
  | virtualMutLoanSkip hv hinner ih =>
      subst hv
      exact ih hwf hmd hpl.enter_output_virtualMutLoan
        hal.2.2.1 hβlive
        (hzr.elem (Read.virtualMutLoan rfl rfl (Read.base rfl rfl)) rfl) htarget
  | fakeMutLoanSkip hv hinner ih =>
      subst hv
      exact ih hwf hmd hpl.enter_output_fakeMutLoan hal.2 hβlive
        (hzr.elem (Read.fakeMutLoan rfl rfl (Read.base rfl rfl)) rfl) htarget
  | deadShrBorrow hv hτ hge hshared =>
      subst hv
      injection (htarget.trans hτ) with hβ
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_inj] at hβ
      subst_vars
      obtain ⟨ρ_b, hread_b⟩ := hpl.envRead
      obtain ⟨_, hsourceWf⟩ := hwf.wellFormed_of_envRead hread_b
      have hnone :=
        hsourceWf.deadShrBorrow_lifetime_eq_none hal
      subst hnone
      exact (hge.not_le_none hβlive).elim
  | mutLoan hv hle hmem hshared =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ := not_dead_of_live_le hal.1 hle
      rw [← htarget] at hshared
      exact (usableMutLoan_not_liveShrBorrow hmd hnotDead hshared hβlive).elim
  | mutLoanExists hv hmρ hle hmem hshared =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => hmd.2 _ hmρ (BC.LftDead.leDead hd hle)
      rw [← htarget] at hshared
      exact (usableMutLoan_not_liveShrBorrow hmd hnotDead hshared hβlive).elim
  | virtualMutLoan hv hle hmem hshared =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ := not_dead_of_live_le hal.1 hle
      rw [← htarget] at hshared
      exact (usableMutLoan_not_liveShrBorrow hmd hnotDead hshared hβlive).elim
  | virtualMutLoanExists hv hmρ hle hmem hshared =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => hmd.2 _ hmρ (BC.LftDead.leDead hd hle)
      rw [← htarget] at hshared
      exact (usableMutLoan_not_liveShrBorrow hmd hnotDead hshared hβlive).elim
  | @cyclicMutLoan _ m₀ _ _ vis ℓ Α_c α β_v τ_f τ_view τ_seq hv hmem hshared =>
      /- Of the shapes that can present a cyclic mutable loan as `shrBorrow (some β) τ`,
         only `MutableLoan-Dead-Left` is possible; it forces the
         `PlaceProj-CyclicMutableLoan` jump. -/
      subst hv
      rw [← htarget] at hshared
      rcases hshared.mutLoan_source_inv hmd with
        ⟨_, _, hσ, _⟩ | ⟨_, _, hσ, _⟩ | ⟨_, hσ⟩ |
        ⟨_, _, _, hσ, _⟩ | ⟨_, _, hσ, hdeadb⟩ | ⟨hdeadβ, hsub⟩ |
        ⟨_, _, _, _, _, hσ, _⟩ | ⟨_, _, _, _, hσ, _⟩
      · cases hσ
      · cases hσ
      · cases hσ
      · cases hσ
      · injection hσ with hα hτ
        subst hα
        exact absurd hβlive hdeadb.not_live
      · /- `MutableLoan-Dead-Left`: the loan is transparent at the BC level, so the
           `PlaceProj-CyclicMutableLoan` jump is forced with nothing consumed on the
           BC side. `Env.ZeroReach` plus `Env.BorrowDepAcyclic` pay for it: `ℓ`
           cannot already be in `V`, so `|Ω.loanSet| - |V|` strictly decreases. -/
        have hloanId :
            (Value.cyclicMutLoan vis ℓ Α_c α τ_f τ_seq).toMutOrCyclicLoan = some ℓ :=
          rfl
        obtain ⟨ρ_l, hread_l⟩ := hpl.envRead
        obtain ⟨_, hcmlWf⟩ := hwf.wellFormed_of_envRead hread_l
        obtain ⟨π_b, β_b, τ_bp_0, τ_bp, τ_bc_0, τ_bc, v_c, hborrow, hty⟩ :=
          hwf.cmlToCmb hread_l
        have hreadC := hborrow.append
          (Read.cyclicMutBorrow (v := Value.cyclicMutBorrow ℓ Α_c β_b τ_bp_0 τ_bp τ_bc_0 τ_bc v_c)
            rfl rfl (Read.base rfl rfl))
        have halC := hwf.allLive_read hreadC
        obtain ⟨_, hwfC⟩ := hwf.wellFormed_of_envRead hreadC
        have hviewC :=
          HasType.sharedView hmd.1 hwf.declsWf hwfC hcmlWf.2.2.1 hmem hty
        have hrelC := SharedSubtypeVT.trans hmd.1 hwf.declsWf hwfC hviewC hsub
        have hnotMem : ℓ ∉ V := Env.ZeroReach.not_mem hacyc hzr hloanId
        have hmemΩ : ℓ ∈ Ω.loanSet :=
          hread_l.loanSet_subset
            (by simpa [Value.loanSet] using
              Value.toMutOrCyclicLoan_mem_loans hloanId)
        exact decrV _ (lt_of_lt_of_le
            (Env.ZeroReach.card_lt hVsub hmemΩ hnotMem) hVcard)
          hwf hacyc (Env.ZeroReach.insert_subset hVsub hread_l hloanId)
          (le_refl _) hmd (hpl.enter_output_cyclicMutLoan hborrow)
          hrelC halC hβlive
          (Env.ZeroReach.jump hzr hborrow rfl hloanId)
      · cases hσ
      · cases hσ
  | symbolicElim hv ht hs ih | symbolicSubtype hv ht hs ih
  | ifThenElseTrue hv ht hs ht' ih | ifThenElseFalse hv ht hs ht' ih =>
      cases htarget.trans ht
  | fnPtr hv ht => cases htarget.trans ht
  | mutBorrow hv ht | mutBorrowExists hv ht | cyclicMutBorrow hv ht
  | cyclicMutBorrowExists hv ht | deadMutBorrow hv ht | deadMutBorrowExists hv ht
  | fakeMutLoan hv ht | fakeMutLoanExists hv ht | shrLoan hv ht | box hv ht | tuple hv ht
  | botBot hv ht | adt hv ht | adtView hv ht | cons hv ht | lit hv ht | var hv ht =>
      cases htarget.trans ht
  | mutLoanRight ht | mutLoanRightExists ht | shrLoanRight ht | resBorrowRight ht
  | resLoanDeadRight ht | bot ht =>
      cases htarget.trans ht

theorem Place.normalize_sharedBorrow {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : BC.Place} {m : BC.ExtSubtypeMode} {v : Value} {π : Path} {β : Lifetime}
    {τ : BC.Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hmd : ExtModeLive Γ m)
    (hpl : Place Γ Ω p .immut v π)
    (hrel : SharedSubtypeVT D Δ Γ m v (.shrBorrow β τ))
    (hal : Value.AllValidLifetimes Γ v) (hβlive : BC.LftLive Γ β) :
    ∃ ℓ α₀ τ₀ α τ_b π_b ρ_b π_l vis γ v_l,
      Place Γ Ω p .immut (.shrBorrow ℓ α₀ τ₀ α τ_b) π_b ∧
      BC.LftGe Γ (some α₀) (some β) ∧
      EnvRead Ω ρ_b (.shrBorrow ℓ α₀ τ₀ α τ_b) ∧
      EnvRead Ω π_l (.shrLoan vis ℓ γ v_l) ∧
      BC.LftGe Γ γ β ∧
      SharedSubtypeVT D Δ Γ (.sharedExists (some β)) v_l τ :=
  Place.normalize_sharedBorrow_aux Ω.loanSet.card (V := ∅) hwf hacyc
    (Finset.empty_subset _) (by simp) hmd hpl hrel hal hβlive Env.ZeroReach.empty

end BorrowCheck.LLBCA

end
