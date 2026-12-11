module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.ZeroBorrowGraph
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenCtx
public import BorrowCheck.LLBCA.Proofs.WfCtxP2

@[expose] public section

/-! # Normalizing a place to a shared borrow

`Place.normalize_sharedBorrow_hidden`: a place whose value shared-subtypes a shared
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
  | derefPinnedMutBorrow hv hP hallow _ ih =>
      exact PlaceEval.derefPinnedMutBorrow hv hP hallow (ih hnext)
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
  | enterDeadMutBorrow hv _ ih =>
      exact PlaceEval.enterDeadMutBorrow hv (ih hnext)
  | enterDeadShrBorrow hv _ ih =>
      exact PlaceEval.enterDeadShrBorrow hv (ih hnext)
  | fieldTuple hv hlookup hP _ ih =>
      exact PlaceEval.fieldTuple hv hlookup hP (ih hnext)

  | fieldAdt hv hlookup hP _ ih =>
      exact PlaceEval.fieldAdt hv hlookup hP (ih hnext)
  | fieldVariants hv hlookup hP _ ih =>
      exact PlaceEval.fieldVariants hv hlookup hP (ih hnext)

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
    {s : SymbolicId} {b : Bool} {v : Value} {τ_i_0 τ : BC.Ty}
    (h : Place Γ Ω p .immut (.ifThenElse s b v τ_i_0 τ) π) :
    Place Γ Ω p .immut v (π ++ [PathElem.ifThenElse]) := by
  cases h with
  | base hfind hlook hpe =>
      exact .base hfind hlook
        (hpe.then_empty (.ifThenElse rfl (.base rfl rfl)))

theorem Place.enter_output_virtualBottom {Ω : Env} {p : BC.Place} {π : Path}
    {v : Value} {τ : BC.Ty}
    (h : Place Γ Ω p .immut (.bot (some v) τ) π) :
    Place Γ Ω p .immut v (π ++ [PathElem.bot]) := by
  cases h with
  | base hfind hlook hpe =>
      exact Place.base hfind hlook
        (hpe.then_empty
          (PlaceEval.enterVirtualBottom rfl (PlaceEval.base rfl rfl)))

theorem Place.enter_output_deadMutBorrow {Ω : Env} {p : BC.Place} {π : Path}
    {v : Value} {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
    (h : Place Γ Ω p .immut (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some v)) π) :
    Place Γ Ω p .immut v (π ++ [PathElem.bot]) := by
  cases h with
  | base hfind hlook hpe =>
      exact Place.base hfind hlook
        (hpe.then_empty
          (PlaceEval.enterDeadMutBorrow rfl (PlaceEval.base rfl rfl)))

theorem Place.enter_output_deadShrBorrow {Ω : Env} {p : BC.Place} {π : Path}
    {v : Value} {α : Option Lifetime} {τ₀ τ : BC.Ty}
    (h : Place Γ Ω p .immut (.deadShrBorrow α τ₀ τ (some v)) π) :
    Place Γ Ω p .immut v (π ++ [PathElem.bot]) := by
  cases h with
  | base hfind hlook hpe =>
      exact Place.base hfind hlook
        (hpe.then_empty
          (PlaceEval.enterDeadShrBorrow rfl (PlaceEval.base rfl rfl)))

theorem Place.enter_output_virtualMutLoan {Ω : Env} {p : BC.Place} {π : Path}
    {v : Value} {α_s α : Lifetime} {τ_f : BC.Ty}
    {τ_s : List BC.Ty}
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
    {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty} {v : Value}
    (h : Place Γ Ω p .immut (.activatedResLoan α τ_p τ_c β τ_f v) π) :
    Place Γ Ω p .immut v (π ++ [PathElem.loan]) := by
  cases h with
  | base hf hl hp =>
      exact .base hf hl (hp.then_empty (.enterActivatedResLoan rfl (.base rfl rfl)))

theorem Place.enter_output_activatedResBorrow {Ω : Env} {p : BC.Place} {π : Path}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {v : Value}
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
    {α β : Option Lifetime} {τ_f τ_p_0 τ_p τ_bc_0 τ_bc : BC.Ty}
    {τ_seq : List BC.Ty}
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

/-- The measure is `|Ω.loanSet| - |V|`, as in the auxiliary induction behind
    `placeEval_shared_subtype_aux` (see `Proofs/Sim/Rvalue/SharedAccess.lean`);
    this judgement has no BC access to shrink, so it is the *only* component.
    Each `PlaceProj-CyclicMutableLoan` jump adds the loan's identifier to `V`,
    and `Env.BorrowDepAcyclic` forbids revisiting one. -/
private theorem Place.normalize_sharedBorrow_aux {Δ : TyVarCtx} :
    ∀ (m : Nat) {Γ : LftCtx} {Ω : Env} {V : Finset LoanId} {p : BC.Place}
      {v : Value} {π : Path} {β : Lifetime} {τ : BC.Ty},
    Env.WellFormedAndLive D Δ Γ Ω → BC.Ctx.Le (Env.hctx Γ Ω) Γ →
    (∀ {ρ : Path} {w : Value}, EnvRead Ω ρ w → w.AllValidLifetimes Γ) →
    Ω.BorrowDepAcyclic → V ⊆ Ω.loanSet → Ω.loanSet.card - V.card ≤ m →
    Place Γ Ω p .immut v π →
    SharedSubtypeVT D Δ Γ v (.shrBorrow β τ) →
    Value.AllValidLifetimes Γ v → BC.LftLive Γ β →
    Env.ZeroReach Ω V v →
    ∃ ℓ α₀ τ₀ α τ_b π_b ρ_b π_l vis γ v_l,
      Place Γ Ω p .immut (.shrBorrow ℓ α₀ τ₀ α τ_b) π_b ∧
      BC.SharedSubtype D Δ.toBC Γ τ₀ τ ∧
      BC.LftGe Γ (some α₀) (some β) ∧
      EnvRead Ω ρ_b (.shrBorrow ℓ α₀ τ₀ α τ_b) ∧
      EnvRead Ω π_l (.shrLoan vis ℓ γ v_l) ∧
      BC.LftGe Γ γ β ∧
      SharedSubtypeVT D Δ Γ v_l τ := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m decrV =>
  intro Γ Ω V p v π β τ hwf hcl hval hacyc hVsub hVcard hpl hrel hal hβlive hzr
  generalize htarget : BC.Ty.shrBorrow β τ = target at hrel
  induction hrel generalizing p π with
  | resLoan hv ha hb hp hc hm hs ih =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => (BC.LftDead.leDead hd hb).not_live hal.2.2.1
      rw [← htarget] at hs
      exact (hs.resLoan_future_not_liveShrBorrow hnotDead hβlive).elim
  | resBorrow hv ha hb hm hf hs =>
      have he := hs.toShape
      rw [← htarget] at he
      simp only [BC.Ty.shape] at he
      cases he
  | folded hv hne hs =>
      subst hv
      obtain ⟨ρ, hread⟩ := hpl.envRead
      obtain ⟨a₀, t₀, rfl⟩ :=
        (Env.wellFormed_read_at (hD := hwf.declsWf) hwf.bindingsWf hread).pinnedHeader_adt
      have he := hs.toShape
      rw [← htarget] at he
      simp only [BC.Ty.shape] at he
      cases he
  | cyclicResLoan hv hb hm hs =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ :=
        fun hd => (BC.LftDead.leDead hd hb).not_live hal.1
      rw [← htarget] at hs
      exact (hs.usableMutLoan_not_liveShrBorrow hnotDead hβlive).elim
  | cyclicResBorrow hv ht hb hm hf hc | activatedResLoan hv ht hd hp hc hl ih
  | activatedResBorrow hv ht hb ih =>
      have he := htarget.trans ht
      cases he
  | activatedResLoanSkip hv hi ih =>
      subst hv
      exact ih hwf hcl hval hpl.enter_output_activatedResLoan hal.2.2.1 hβlive
        (hzr.elem (.activatedResLoan rfl rfl (.base rfl rfl)) rfl) htarget
  | activatedResBorrowSkip hv hi ih =>
      subst hv
      exact ih hwf hcl hval hpl.enter_output_activatedResBorrow hal.2.2.1 hβlive
        (hzr.elem (.activatedResBorrow rfl rfl (.base rfl rfl)) rfl) htarget
  | @shrBorrow _ _ _ ℓ α₀ τ₀ α targetα τ_b τ'
      hv hτ hge hinner =>
      subst hv
      injection (htarget.trans hτ) with hβ
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_inj] at hβ
      subst_vars
      obtain ⟨ρ_b, hread_b⟩ := hpl.envRead
      obtain ⟨π_l, vis, γ, v_l, hEl, hα₀γ, hrel_a⟩ := hwf.sbToSl_le hcl hread_b
      obtain ⟨_, hwf_a⟩ := hwf.wellFormed_of_envRead_hctx
        (hEl.append (Read.shrLoan rfl rfl (Read.base rfl rfl)))
      have hrel_a' :=
        SharedSubtypeVT.trans hwf.declsWf hwf_a
          hrel_a hinner
      exact ⟨ℓ, α₀, τ₀, α, τ_b, π, ρ_b, π_l,
        vis, γ, v_l, hpl, hinner, hge, hread_b, hEl,
        BC.LftLe.trans hge hα₀γ, hrel_a'⟩
  | botEnter hv hinner ih =>
      subst hv
      exact ih hwf hcl hval hpl.enter_output_virtualBottom hal hβlive
        (hzr.elem (Read.bot rfl rfl (Read.base rfl rfl)) rfl) htarget
  | deadMutBorrowEnter hv hinner ih =>
      subst hv
      exact ih hwf hcl hval hpl.enter_output_deadMutBorrow hal.2.2.2.2.2 hβlive
        (hzr.elem (Read.deadMutBorrow rfl rfl (Read.base rfl rfl)) rfl) htarget
  | deadShrBorrowEnter hv hinner ih =>
      subst hv
      exact ih hwf hcl hval hpl.enter_output_deadShrBorrow hal.2.2.2 hβlive
        (hzr.elem (Read.deadShrBorrow rfl rfl (Read.base rfl rfl)) rfl) htarget
  | mutBorrowDeadRight ht hdead hc => cases htarget.trans ht
  | shrBorrowDeadRight ht hdead hc =>
      have he := htarget.trans ht
      injection he with hβ
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_inj] at hβ
      subst hβ
      exact (hdead.not_live hβlive).elim
  | shrLoanLeft hv hinner ih =>
      subst hv
      exact ih hwf hcl hval hpl.enter_output_sharedLoan hal.2 hβlive
        (hzr.elem (Read.shrLoan rfl rfl (Read.base rfl rfl)) rfl) htarget
  | virtualMutLoanSkip hv hinner ih =>
      subst hv
      exact ih hwf hcl hval hpl.enter_output_virtualMutLoan
        hal.2.2.1 hβlive
        (hzr.elem (Read.virtualMutLoan rfl rfl (Read.base rfl rfl)) rfl) htarget
  | fakeMutLoanSkip hv hinner ih =>
      subst hv
      exact ih hwf hcl hval hpl.enter_output_fakeMutLoan hal.2 hβlive
        (hzr.elem (Read.fakeMutLoan rfl rfl (Read.base rfl rfl)) rfl) htarget
  | deadShrBorrow hv hτ hge hshared =>
      subst hv
      injection (htarget.trans hτ) with hβ
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_inj] at hβ
      subst_vars
      obtain ⟨ρ_b, hread_b⟩ := hpl.envRead
      obtain ⟨_, hsourceWf⟩ := hwf.wellFormed_of_envRead_hctx hread_b
      have hnone :=
        hsourceWf.deadShrBorrow_lifetime_eq_none
          (Value.AllValidLifetimes.monoLive
            (fun α h => (Env.hctx_live_mem_iff _ _ α).2 (Or.inl h)) hal)
      subst hnone
      exact (hge.not_le_none hβlive).elim
  | mutLoan hv hle hmem hshared =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ := not_dead_of_live_le hal.1 hle
      rw [← htarget] at hshared
      exact (hshared.usableMutLoan_not_liveShrBorrow
        hnotDead hβlive).elim
  | virtualMutLoan hv hle hmem hshared =>
      subst hv
      have hnotDead : ¬ BC.LftDead _ _ := not_dead_of_live_le hal.1 hle
      rw [← htarget] at hshared
      exact (hshared.usableMutLoan_not_liveShrBorrow
        hnotDead hβlive).elim
  | @cyclicMutLoan _ _ _ vis ℓ Α_c α β_v τ_f τ_view τ_seq hv hmem hshared =>
      /- Five of the six `BC.SharedSubtype` shapes that can present a cyclic
         mutable loan as `shrBorrow (some β) τ` are impossible; the sixth,
         `SharedSubtype-MutableLoan-Dead-Left`, forces the
         `PlaceProj-CyclicMutableLoan` jump and there is no measure that pays
         for it here (this judgement has no BC access to shrink). -/
      subst hv
      rcases hshared.mutLoan_source_inv with
        ⟨_, _, hσ, _⟩ | ⟨_, _, hσ, _⟩ | ⟨_, hσ⟩ |
        ⟨_, _, _, hσ, _⟩ | ⟨_, _, hσ, hdeadb⟩ | ⟨hdeadβ, hsub⟩ |
        ⟨_, _, _, _, _, hσ, _⟩ | ⟨_, _, _, _, hσ, _⟩
      · exact absurd (htarget.trans hσ) (by simp)
      · exact absurd (htarget.trans hσ) (by simp)
      · exact absurd (htarget.trans hσ) (by simp)
      · exact absurd (htarget.trans hσ) (by simp)
      · injection (htarget.trans hσ) with hα hτ
        subst hα
        exact absurd hβlive hdeadb.not_live
      · /- `SharedSubtype-MutableLoan-Dead-Left`: the loan is transparent at the
           BC level, so the `PlaceProj-CyclicMutableLoan` jump is forced with
           nothing consumed on the BC side. `Env.ZeroReach` plus
           `Env.BorrowDepAcyclic` pay for it: `ℓ` cannot already be in `V`, so
           `|Ω.loanSet| - |V|` strictly decreases. -/
        have hloanId :
            (Value.cyclicMutLoan vis ℓ Α_c α τ_f τ_seq).toMutOrCyclicLoan = some ℓ :=
          rfl
        obtain ⟨ρ_l, hread_l⟩ := hpl.envRead
        obtain ⟨_, hcmlWf⟩ := hwf.wellFormed_of_envRead_hctx hread_l
        obtain ⟨π_b, β_b, τ_bp_0, τ_bp, τ_bc_0, τ_bc, v_c, hborrow, hty⟩ :=
          hwf.cmlToCmbH hread_l
        have hreadC := hborrow.append
          (Read.cyclicMutBorrow (v := Value.cyclicMutBorrow ℓ Α_c β_b τ_bp_0 τ_bp τ_bc_0 τ_bc v_c)
            rfl rfl (Read.base rfl rfl))
        have halC := hval hreadC
        obtain ⟨_, hwfC⟩ := hwf.wellFormed_of_envRead_hctx hreadC
        have hviewC :=
          (HasType.sharedView hwf.declsWf hwfC hcmlWf.2.2.1 hmem hty).mono
            hcl
        have hrelC := SharedSubtypeVT.trans hwf.declsWf hwfC hviewC hsub
        have hnotMem : ℓ ∉ V := Env.ZeroReach.not_mem hacyc hzr hloanId
        have hmemΩ : ℓ ∈ Ω.loanSet :=
          hread_l.loanSet_subset
            (by simpa [Value.loanSet] using
              Value.toMutOrCyclicLoan_mem_loans hloanId)
        exact decrV _ (lt_of_lt_of_le
            (Env.ZeroReach.card_lt hVsub hmemΩ hnotMem) hVcard)
          hwf hcl hval hacyc (Env.ZeroReach.insert_subset hVsub hread_l hloanId)
          (le_refl _) (hpl.enter_output_cyclicMutLoan hborrow)
          (htarget ▸ hrelC) halC hβlive
          (Env.ZeroReach.jump hzr hborrow rfl hloanId)
      · exact absurd (htarget.trans hσ) (by simp)
      · exact absurd (htarget.trans hσ) (by simp)
  | symbolicElim hv ht hs ih | symbolicSubtype hv ht hs ih
  | ifThenElseTrue hv ht hs ht' ih | ifThenElseFalse hv ht hs ht' ih =>
      cases htarget.trans ht
  | fnPtr hv ht => cases htarget.trans ht
  | _ =>
      clear decrV
      grind [BC.Literal.Val.toType]

/-- `Place.normalize_sharedBorrow_aux` in `Env.hctx Γ Ω`, where every value of `Ω` is
    valid. -/
theorem Place.normalize_sharedBorrow_hctx {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {p : BC.Place} {v : Value} {π : Path} {β : Lifetime} {τ : BC.Ty}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live)
    (hacyc : Ω.BorrowDepAcyclic)
    (hpl : Place Γ Ω p .immut v π)
    (hrel : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v (.shrBorrow β τ))
    (hβlive : BC.LftLive Γ β) :
    ∃ ℓ α₀ τ₀ α τ_b π_b ρ_b π_l vis γ v_l,
      Place Γ Ω p .immut (.shrBorrow ℓ α₀ τ₀ α τ_b) π_b ∧
      BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) τ₀ τ ∧
      BC.LftGe (Env.hctx Γ Ω) (some α₀) (some β) ∧
      EnvRead Ω ρ_b (.shrBorrow ℓ α₀ τ₀ α τ_b) ∧
      EnvRead Ω π_l (.shrLoan vis ℓ γ v_l) ∧
      BC.LftGe (Env.hctx Γ Ω) γ β ∧
      SharedSubtypeVT D Δ (Env.hctx Γ Ω) v_l τ := by
  obtain ⟨ρ, hread⟩ := hpl.envRead
  have hcl : BC.Ctx.Le (Env.hctx (Env.hctx Γ Ω) Ω) (Env.hctx Γ Ω) := by
    rw [Env.hctx_idem]
    exact BC.Ctx.Le.refl _
  have hβ : BC.LftLive (Env.hctx Γ Ω) β := by
    simpa [BC.LftLive] using (Env.hctx_live_mem_iff Γ Ω β).mpr (.inl hβlive)
  obtain ⟨ℓ, α₀, τ₀, α, τ_b, π_b, ρ_b, π_l, vis, γ, v_l, hp, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
    Place.normalize_sharedBorrow_aux Ω.loanSet.card (V := ∅) (hwf.hctx_self hX) hcl
      (fun h => hwf.allLive_read_hctx h) hacyc (Finset.empty_subset _) (by simp)
      hpl.changeCtx_immut hrel (hwf.allLive_read_hctx hread) hβ Env.ZeroReach.empty
  exact ⟨ℓ, α₀, τ₀, α, τ_b, π_b, ρ_b, π_l, vis, γ, v_l, hp.changeCtx_immut, h₁, h₂, h₃, h₄, h₅,
    h₆⟩

end BorrowCheck.LLBCA

end
