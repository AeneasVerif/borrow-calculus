module

public import BorrowCheck.LLBC.Proofs.Sim.Translation.Layout
public import BorrowCheck.LLBC.Proofs.Sim.Translation.Place
public import BorrowCheck.LLBCA.Proofs.Sim.Move.Moveable
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

private def targetLeaf : LLBC.Value → Bool
  | .lit _ | .mutLoan _ _ | .cyclicMutLoan _ _ | .shrBorrow _ _ | .bot _ => true
  | .resBorrow .. | .cyclicResBorrow .. | .fnPtr .. => true
  | _ => false

private theorem target_read_leaf {v w : LLBC.Value} {P : LLBC.PathElems}
    (h : LLBC.Read v P w) (hl : targetLeaf v = true) : P = [] ∧ w = v := by
  cases h with
  | base hP hw => exact ⟨hP, hw⟩
  | derefBox hv => subst hv; simp [targetLeaf] at hl
  | mutBorrow hv => subst hv; simp [targetLeaf] at hl
  | shrLoan hv => subst hv; simp [targetLeaf] at hl
  | cyclicMutBorrow hv => subst hv; simp [targetLeaf] at hl
  | resLoan hv | cyclicResLoan hv => subst hv; simp [targetLeaf] at hl
  | fieldTuple hv => subst hv; simp [targetLeaf] at hl
  | fieldAdt hv => subst hv; simp [targetLeaf] at hl

/-- An actual target SB occurrence comes from a real source SB, not a layout annotation. -/
theorem ToLLBC.sharedBorrow_origin {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v : Value} {w : LLBC.Value} (h : ToLLBC D Δ v w) :
    ∀ {Pi : LLBC.PathElems} {ℓ : LoanId} {τ : BC.Ty},
      LLBC.Read w Pi (.shrBorrow ℓ τ) →
      ∃ Q α₀ τ₀ α τ_s, Read v Q (.shrBorrow ℓ α₀ τ₀ α τ_s) := by
  induction h with
  | ifThenElse hv h ih =>
      intro Pi ℓ τ hr
      subst hv
      obtain ⟨Q, α₀, τ₀, α, τ_s, hs⟩ := ih hr
      exact ⟨.ifThenElse :: Q, α₀, τ₀, α, τ_s, .ifThenElse rfl rfl hs⟩
  | lit hv hw =>
      intro Pi ℓ τ hr
      subst hw
      have he := (target_read_leaf hr rfl).2
      cases he
  | fnPtr hv hτs hw =>
      intro Pi ℓ τ hr
      subst hw
      have he := (target_read_leaf hr rfl).2
      cases he
  | var hv h ih =>
      intro Pi ℓ τ hr
      subst hv
      obtain ⟨Q, α₀, τ₀, α, τ_s, hs⟩ := ih hr
      exact ⟨.var :: Q, α₀, τ₀, α, τ_s, .var rfl rfl hs⟩
  | @tuple v w vs ws hv hw hlen hs ih =>
      intro Pi ℓ τ hr
      subst hv; subst hw
      cases hr with
      | base hP he => cases he
      | derefBox he => cases he
      | mutBorrow he => cases he
      | shrLoan he => cases he
      | cyclicMutBorrow he | resLoan he | cyclicResLoan he => cases he
      | @fieldTuple w wr wi ws' i Ps Q he hget hp hr =>
          injection he with he
          subst ws'
          obtain ⟨hi, heq⟩ := List.getElem_of_getElem? hget
          rw [← heq] at hr
          have hi' : i < vs.length := by simpa only [hlen] using hi
          obtain ⟨R, α₀, τ₀, α, τ_s, hsrc⟩ := ih i hi' hr
          exact ⟨.field i :: R, α₀, τ₀, α, τ_s,
            .fieldTuple rfl (List.getElem?_eq_getElem hi') rfl hsrc⟩
      | fieldAdt he => cases he
  | mutLoan hv hc hw =>
      intro Pi ℓ τ hr
      subst hw
      have he := (target_read_leaf hr rfl).2
      cases he
  | mutBorrow hv h hw ih =>
      intro Pi ℓ τ hr
      subst hv; subst hw
      cases hr with
      | base hp he => cases he
      | derefBox he => cases he
      | mutBorrow he hp hr =>
          injection he with hℓ hv
          subst hℓ; subst hv
          obtain ⟨Q, α₀, τ₀, α, τ_s, hs⟩ := ih hr
          exact ⟨.deref :: Q, α₀, τ₀, α, τ_s, .derefMutBorrow rfl rfl hs⟩
      | shrLoan he => cases he
      | cyclicMutBorrow he | resLoan he | cyclicResLoan he => cases he
      | fieldTuple he => cases he
      | fieldAdt he => cases he
  | deadMutBorrowNone hv hc hw =>
      intro Pi ℓ τ hr
      subst hw
      have he := (target_read_leaf hr rfl).2
      cases he
  | deadMutBorrowSome hv h ih =>
      intro Pi ℓ τ hr
      subst hv
      obtain ⟨Q, α₀, τ₀, α, τ_s, hs⟩ := ih hr
      exact ⟨.bot :: Q, α₀, τ₀, α, τ_s, .deadMutBorrow rfl rfl hs⟩
  | cyclicMutLoan hv hc hw =>
      intro Pi ℓ τ hr
      subst hw
      have he := (target_read_leaf hr rfl).2
      cases he
  | cyclicMutBorrow hv hc h hw ih =>
      intro Pi ℓ τ hr
      subst hv; subst hw
      cases hr with
      | base hp he => cases he
      | derefBox he => cases he
      | mutBorrow he => cases he
      | shrLoan he => cases he
      | cyclicMutBorrow he hp hr =>
          injection he with hℓ hτ hv
          subst hℓ; subst hτ; subst hv
          obtain ⟨Q, α₀, τ₀, α, τ_s, hs⟩ := ih hr
          exact ⟨.cycle :: Q, α₀, τ₀, α, τ_s, .cyclicMutBorrow rfl rfl hs⟩
      | resLoan he | cyclicResLoan he => cases he
      | fieldTuple he => cases he
      | fieldAdt he => cases he
  | virtualMutLoan hv h ih =>
      intro Pi ℓ τ hr
      subst hv
      obtain ⟨Q, α₀, τ₀, α, τ_s, hs⟩ := ih hr
      exact ⟨.loan :: Q, α₀, τ₀, α, τ_s, .virtualMutLoan rfl rfl hs⟩
  | fakeMutLoan hv h ih =>
      intro Pi ℓ τ hr
      subst hv
      obtain ⟨Q, α₀, τ₀, α, τ_s, hs⟩ := ih hr
      exact ⟨.loan :: Q, α₀, τ₀, α, τ_s, .fakeMutLoan rfl rfl hs⟩
  | shrLoan hv h hw ih =>
      intro Pi ℓ τ hr
      subst hv; subst hw
      cases hr with
      | base hp he => cases he
      | derefBox he => cases he
      | mutBorrow he => cases he
      | shrLoan he hp hr =>
          injection he with hℓ hv
          subst hℓ; subst hv
          obtain ⟨Q, α₀, τ₀, α, τ_s, hs⟩ := ih hr
          exact ⟨.loan :: Q, α₀, τ₀, α, τ_s, .shrLoan rfl rfl hs⟩
      | cyclicMutBorrow he | resLoan he | cyclicResLoan he => cases he
      | fieldTuple he => cases he
      | fieldAdt he => cases he
  | @shrBorrow v w ℓ₀ α₀ α τ₀ τ τ' hv hc hw =>
      intro Pi ℓ τ_l hr
      subst hv; subst hw
      have he := (target_read_leaf hr rfl).2
      injection he with hℓ hτ
      subst ℓ
      exact ⟨[], α₀, τ₀, α, τ, .base rfl rfl⟩
  | deadShrBorrowNone hv hc hw =>
      intro Pi ℓ τ hr
      subst hw
      have he := (target_read_leaf hr rfl).2
      cases he
  | deadShrBorrowSome hv h ih =>
      intro Pi ℓ τ hr
      subst hv
      obtain ⟨Q, α₀, τ₀, α, τ_s, hs⟩ := ih hr
      exact ⟨.bot :: Q, α₀, τ₀, α, τ_s, .deadShrBorrow rfl rfl hs⟩
  | box hv h hw ih =>
      intro Pi ℓ τ hr
      subst hv; subst hw
      cases hr with
      | base hp he => cases he
      | derefBox he hp hr =>
          have hv := (LLBC.Value.box.inj he).2
          subst hv
          obtain ⟨Q, α₀, τ₀, α, τ_s, hs⟩ := ih hr
          exact ⟨.deref :: Q, α₀, τ₀, α, τ_s, .derefBox rfl rfl hs⟩
      | mutBorrow he => cases he
      | shrLoan he => cases he
      | cyclicMutBorrow he | resLoan he | cyclicResLoan he => cases he
      | fieldTuple he => cases he
      | fieldAdt he => cases he
  | @adt v w T n cons αs τs τs' vs ws hv ht hlen hann hs hw ih =>
      intro Pi ℓ τ hr
      subst hv; subst hw
      cases hr with
      | base hp he => cases he
      | derefBox he => cases he
      | mutBorrow he => cases he
      | shrLoan he => cases he
      | cyclicMutBorrow he | resLoan he | cyclicResLoan he => cases he
      | fieldTuple he => cases he
      | @fieldAdt w wr wi T' n' ts ws' i Ps Q he hget hp hr =>
          injection he with hT hn hts hws
          subst T'; subst n'; subst ts; subst ws'
          obtain ⟨hi, heq⟩ := List.getElem_of_getElem? hget
          rw [← heq] at hr
          have hi' : i < vs.length := by simpa only [hlen] using hi
          obtain ⟨R, α₀, τ₀, α, τ_s, hsrc⟩ := ih i hi' hr
          exact ⟨.field i :: R, α₀, τ₀, α, τ_s,
            .fieldAdt rfl (List.getElem?_eq_getElem hi') rfl hsrc⟩
  | @variants v w T n τs τs' vs ws V hv ht hlen hann hs hw ih =>
      intro Pi ℓ τ hr
      subst hv; subst hw
      cases hr with
      | base hp he => cases he
      | derefBox he => cases he
      | mutBorrow he => cases he
      | shrLoan he => cases he
      | cyclicMutBorrow he | resLoan he | cyclicResLoan he => cases he
      | fieldTuple he => cases he
      | @fieldAdt w wr wi T' n' ts ws' i Ps Q he hget hp hr =>
          injection he with hT hn hts hws
          subst T'; subst n'; subst ts; subst ws'
          obtain ⟨hi, heq⟩ := List.getElem_of_getElem? hget
          rw [← heq] at hr
          have hi' : i < vs.length := by simpa only [hlen] using hi
          obtain ⟨R, α₀, τ₀, α, τ_s, hsrc⟩ := ih i hi' hr
          exact ⟨.field i :: R, α₀, τ₀, α, τ_s,
            .fieldVariants rfl (List.getElem?_eq_getElem hi') rfl hsrc⟩
  | botNone hv hc hw =>
      intro Pi ℓ τ hr
      subst hw
      have he := (target_read_leaf hr rfl).2
      cases he
  | botSome hv h ih =>
      intro Pi ℓ τ hr
      subst hv
      obtain ⟨Q, α₀, τ₀, α, τ_s, hs⟩ := ih hr
      exact ⟨.bot :: Q, α₀, τ₀, α, τ_s, .bot rfl rfl hs⟩
  | resBorrow hv hc hw | cyclicResBorrow hv hc hw =>
      intro Pi ℓ τ hr
      subst hw
      have he := (target_read_leaf hr rfl).2
      cases he
  | activatedResBorrow hv h ih =>
      intro Pi ℓ τ hr
      subst hv
      obtain ⟨Q, α₀, τ₀, α, τ_s, hs⟩ := ih hr
      exact ⟨.loan :: Q, α₀, τ₀, α, τ_s, .activatedResBorrow rfl rfl hs⟩
  | activatedResLoan hv h ih =>
      intro Pi ℓ τ hr
      subst hv
      obtain ⟨Q, α₀, τ₀, α, τ_s, hs⟩ := ih hr
      exact ⟨.loan :: Q, α₀, τ₀, α, τ_s, .activatedResLoan rfl rfl hs⟩
  | resLoan hv h hc hw ih =>
      intro Pi ℓ τ hr
      subst hv; subst hw
      cases hr with
      | base hp he | derefBox he | mutBorrow he | shrLoan he | cyclicMutBorrow he
      | cyclicResLoan he | fieldTuple he | fieldAdt he => cases he
      | resLoan he hp hr =>
          injection he with hℓ hv hτ
          subst hℓ; subst hv; subst hτ
          obtain ⟨Q, α₀, τ₀, α, τ_s, hs⟩ := ih hr
          exact ⟨.loan :: Q, α₀, τ₀, α, τ_s, .resLoan rfl rfl hs⟩
  | cyclicResLoan hv h hc hw ih =>
      intro Pi ℓ τ hr
      subst hv; subst hw
      cases hr with
      | base hp he | derefBox he | mutBorrow he | shrLoan he | cyclicMutBorrow he
      | resLoan he | fieldTuple he | fieldAdt he => cases he
      | cyclicResLoan he hp hr =>
          injection he with hℓ hτ hv
          subst hℓ; subst hv; subst hτ
          obtain ⟨Q, α₀, τ₀, α, τ_s, hs⟩ := ih hr
          exact ⟨.loan :: Q, α₀, τ₀, α, τ_s, .cyclicResLoan rfl rfl hs⟩

theorem EnvToLLBC.sharedBorrow_origin {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Ω_r : Env} {Ω_l : LLBC.Env} (h : EnvToLLBC D Δ Ω_r Ω_l)
    {π_l : LLBC.Path} {ℓ : LoanId} {τ : BC.Ty}
    (hr : LLBC.EnvRead Ω_l π_l (.shrBorrow ℓ τ)) :
    ∃ π_r α₀ τ₀ α τ_s, EnvRead Ω_r π_r (.shrBorrow ℓ α₀ τ₀ α τ_s) := by
  cases hr with
  | base hl hr =>
      obtain ⟨i, v, hv, hi, he⟩ := h.lookup_right hl
      obtain ⟨Q, α₀, τ₀, α, τ_s, hs⟩ := he.sharedBorrow_origin hr
      exact ⟨⟨i, Q⟩, α₀, τ₀, α, τ_s, .base hv hs⟩

theorem Env.WellFormedAndLive.noSharedBorrowFor_emptyLoan
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω_r : Env} {Ω_l : LLBC.Env}
    {π : Path} {vis : Bool} {ℓ : LoanId} {v : Value}
    (hinv : Env.WellFormedAndLive D Δ Γ Ω_r) (hEnv : EnvToLLBC D Δ Ω_r Ω_l)
    (hl : EnvRead Ω_r π (.shrLoan vis ℓ none v)) : Ω_l.NoSharedBorrowFor ℓ := by
  intro π_l τ hr
  obtain ⟨π_r, α₀, τ₀, α, τ_s, hs⟩ := hEnv.sharedBorrow_origin hr
  exact hinv.no_sharedBorrow_for_emptyLoan hl hs

private def moveShape (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) : Value → Prop
  | .ifThenElse _ _ v _ _ => moveShape D Δ Γ v
  | .lit .. | .mutBorrow .. | .cyclicMutBorrow .. | .shrBorrow .. | .box _ => True
  | .resBorrow .. | .cyclicResBorrow .. | .fnPtr .. => True
  | .resLoan .. | .cyclicResLoan .. => False
  | .activatedResBorrow _ _ _ _ v | .activatedResLoan _ _ _ _ _ v => moveShape D Δ Γ v
  | .var _ v | .fakeMutLoan _ v | .virtualMutLoan _ _ v _ _ => moveShape D Δ Γ v
  | .tuple vs | .adt _ _ _ _ _ vs | .variants _ _ _ vs _ => ∀ v ∈ vs, moveShape D Δ Γ v
  | .mutLoan .. => False
  | .cyclicMutLoan _ _ _ α τ_f _ =>
      α = none ∧ BC.Forgettable D Δ.toBC Γ ∅ false τ_f
  | .shrLoan _ _ α v => α = none ∧ moveShape D Δ Γ v
  | .deadMutBorrow _ _ _ _ _ none | .deadShrBorrow _ _ _ none | .bot none _ => True
  | .deadMutBorrow _ _ _ _ _ (some v) | .deadShrBorrow _ _ _ (some v) | .bot (some v) _ =>
      moveShape D Δ Γ v

private def wrapperSafe (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) : Value → Prop
  | .var _ v | .fakeMutLoan _ v => wrapperSafe D Δ Γ v
  | .activatedResBorrow _ _ _ _ v | .activatedResLoan _ _ _ _ _ v => wrapperSafe D Δ Γ v
  | .tuple vs | .adt _ _ _ _ _ vs | .variants _ _ _ vs _ => ∀ v ∈ vs, wrapperSafe D Δ Γ v
  | .shrLoan _ _ α v => α = none → wrapperSafe D Δ Γ v
  | .deadMutBorrow _ _ _ _ _ (some v) | .deadShrBorrow _ _ _ (some v) | .bot (some v) _ =>
      moveShape D Δ Γ v
  | _ => True

private theorem bc_forget_loan_inner {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {α : Option Lifetime} {τ : BC.Ty} (hD : D.WellFormed)
    (hw : τ.WellFormed D Δ.toBC)
    (h : BC.Forgettable D Δ.toBC Γ ∅ false (.mutLoan α τ)) :
    BC.Forgettable D Δ.toBC Γ ∅ false τ := by
  have hwl : (BC.Ty.mutLoan α τ).WellFormed D Δ.toBC := by
    refine BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hw, ?_⟩
    cases α with
    | none => simp [BC.LftVar.ClosedIn]
    | some a => simp [BC.LftVar.ClosedIn]
  have hh := h.forgetHead hD hwl
  simp only [BC.ForgetHead] at hh
  exact hh.2.1

private theorem forgotten_shape {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v : Value} (hD : D.WellFormed)
    (hw : v.WellFormed D Δ Γ ∅ true) (hal : v.AllValidLifetimes Γ)
    (hf : Forgettable D Δ Γ ∅ false v) : moveShape D Δ Γ v := by
  have hsm := hf.structMoveable_of_wellFormed hD hw hal
  cases hf with
  | ifThenElse hv hi ho =>
      subst hv
      simp only [moveShape]
      exact forgotten_shape hD hw.1 hal.1 hi
  | var hv hc =>
      rename_i v_inner name
      subst hv
      simp only [moveShape]
      obtain ⟨τ, ht, hwv, hty, hfr, hτ, hfc, -⟩ := hw
      exact forgotten_shape hD hwv hal (hfc hc)
  | lit hv => subst hv; simp only [moveShape]
  | fnPtr hv => subst hv; simp only [moveShape]
  | tuple hv hs =>
      subst hv
      simp only [moveShape]
      intro w hwmem
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwmem
      exact forgotten_shape hD (Values.WellFormed.get hw i hi)
        (Values.AllValidLifetimes.get hal i hi) (hs i hi)
  | mutBorrow hv => subst hv; simp only [moveShape]
  | deadMutBorrow hv hbc =>
      rename_i β τ_p_0 τ_p τ_c_0 τ_c ov
      subst hv
      cases ov with
      | none => simp only [moveShape]
      | some v =>
          simp only [moveShape]
          exact forgotten_shape hD hw.2.2.2.2.2.2.2.2.2 hal.2.2.2.2.2 hw.2.2.2.2.2.2.2.1
  | mutLoan hv hbc =>
      subst hv
      simp only [Value.StructMoveable] at hsm
  | cyclicMutLoan hv hbc =>
      subst hv
      simp only [moveShape]
      simp only [Value.StructMoveable] at hsm
      refine ⟨hsm.1, ?_⟩
      exact BC.Subtype.forgettable_left (subtypeSequence.baseToLatest hw.2.2.1)
        (bc_forget_loan_inner hD (BC.Ty.WellFormed.latestFuture hw.2.2.2.1 hw.2.2.2.2) hbc)
  | cyclicMutBorrow hv => subst hv; simp only [moveShape]
  | resBorrow hv | cyclicResBorrow hv => subst hv; simp only [moveShape]
  | activatedResBorrow hv hbc hi =>
      subst hv
      simp only [moveShape]
      exact forgotten_shape hD hw.2.1 hal.2.2.1 hi
  | activatedResLoan hv hbc hi =>
      subst hv
      simp only [moveShape]
      exact forgotten_shape hD hw.2.2.1 hal.2.2.1 hi
  | resLoan hv ht hc hf | cyclicResLoan hv hf =>
      subst hv
      simp only [Value.StructMoveable] at hsm
  | virtualMutLoan hv hbc hi =>
      subst hv
      simp only [Value.StructMoveable] at hsm
  | fakeMutLoan hv hd hi =>
      subst hv
      simp only [moveShape]
      exact forgotten_shape hD hw hal.2 hi
  | shrLoan hv hd hi =>
      rename_i v_inner vis ℓ β
      subst hv
      simp only [moveShape]
      simp only [Value.StructMoveable] at hsm
      have hdead : BC.LftDead Γ β := hsm.1 ▸ (BC.LftDead.emptyDead rfl)
      have hwv : v_inner.WellFormed D Δ Γ ∅ true := by
        apply hw.2.change_alpha
        intro γ hγ
        cases vis with
        | true =>
            rcases Finset.mem_insert.mp hγ with rfl | hγ
            · exact Or.inl (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hdead)
            · exact Or.inr ⟨γ, hγ, BC.LftLe.refl⟩
        | false => exact Or.inr ⟨γ, hγ, BC.LftLe.refl⟩
      exact ⟨hsm.1, forgotten_shape hD hwv hal.2 (hi.of_shrLoan_alpha hd)⟩
  | shrBorrow hv => subst hv; simp only [moveShape]
  | deadShrBorrow hv =>
      rename_i β τ₀ τ ov
      subst hv
      cases ov with
      | none => simp only [moveShape]
      | some v =>
          simp only [moveShape]
          exact forgotten_shape hD hw.2.2.2.2.2.2 hal.2.2.2 hw.2.2.2.2.1
  | box hv hi => subst hv; simp only [moveShape]
  | adt hv hd hα hτ hm hlen hc hs =>
      subst hv
      simp only [moveShape]
      intro w hwmem
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwmem
      exact forgotten_shape hD (Values.WellFormed.get hw.2.1 i hi)
        (hal.read (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))) (hs i hi)
  | variants hv hs hbc =>
      subst hv
      simp only [moveShape]
      intro w hwmem
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hwmem
      exact forgotten_shape hD (Values.WellFormed.get hw.2.2 i hi)
        (hal.read (.fieldVariants rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))) (hs i hi)
  | bot hv =>
      rename_i ov τ
      subst hv
      cases ov with
      | none => simp only [moveShape]
      | some v =>
          simp only [moveShape]
          exact forgotten_shape hD hw.2.2.1 hal hw.1
termination_by sizeOf v

private theorem safe_of_wf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v : Value} (hD : D.WellFormed)
    (hw : v.WellFormed D Δ Γ ∅ true) (hal : v.AllValidLifetimes Γ) :
    wrapperSafe D Δ Γ v := by
  cases v with
  | ifThenElse => simp only [wrapperSafe]
  | lit tag lv => simp only [wrapperSafe]
  | var a v =>
      simp only [wrapperSafe]
      obtain ⟨τ, ht, hwv, hty, hfr, hτ, hfc, -⟩ := hw
      exact safe_of_wf hD hwv hal
  | tuple vs =>
      simp only [wrapperSafe]
      intro w hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      exact safe_of_wf hD (Values.WellFormed.get hw i hi) (Values.AllValidLifetimes.get hal i hi)
  | mutLoan vis ℓ α₀ α τ ts => simp only [wrapperSafe]
  | mutBorrow ℓ α₀ α τ_0 τ v => simp only [wrapperSafe]
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov =>
      cases ov with
      | none => simp only [wrapperSafe]
      | some v =>
          simp only [wrapperSafe]
          exact forgotten_shape hD hw.2.2.2.2.2.2.2.2.2 hal.2.2.2.2.2 hw.2.2.2.2.2.2.2.1
  | cyclicMutLoan vis ℓ Α_c α τ ts => simp only [wrapperSafe]
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v => simp only [wrapperSafe]
  | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | fnPtr => simp only [wrapperSafe]
  | activatedResBorrow α p β f v =>
      simp only [wrapperSafe]
      exact safe_of_wf hD hw.2.1 hal.2.2.1
  | activatedResLoan α p c β f v =>
      simp only [wrapperSafe]
      exact safe_of_wf hD hw.2.2.1 hal.2.2.1
  | virtualMutLoan α₀ α v τ ts => simp only [wrapperSafe]
  | fakeMutLoan α v =>
      simp only [wrapperSafe]
      exact safe_of_wf hD hw hal.2
  | shrLoan vis ℓ α v =>
      simp only [wrapperSafe]
      intro hα
      have hwv : v.WellFormed D Δ Γ ∅ true := by
        apply hw.2.change_alpha
        intro γ hγ
        cases vis with
        | true =>
            rcases Finset.mem_insert.mp hγ with rfl | hγ
            · exact Or.inl (hα ▸ (BC.LftDead.emptyDead rfl))
            · exact Or.inr ⟨γ, hγ, BC.LftLe.refl⟩
        | false => exact Or.inr ⟨γ, hγ, BC.LftLe.refl⟩
      exact safe_of_wf hD hwv hal.2
  | shrBorrow ℓ α₀ τ₀ α τ => simp only [wrapperSafe]
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none => simp only [wrapperSafe]
      | some v =>
          simp only [wrapperSafe]
          exact forgotten_shape hD hw.2.2.2.2.2.2 hal.2.2.2 hw.2.2.2.2.1
  | box v => simp only [wrapperSafe]
  | adt T n c αs τs vs =>
      simp only [wrapperSafe]
      intro w hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      exact safe_of_wf hD (Values.WellFormed.get hw.2.1 i hi)
        (hal.read (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
  | variants T n τs vs V =>
      simp only [wrapperSafe]
      intro w hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      exact safe_of_wf hD (Values.WellFormed.get hw.2.2 i hi)
        (hal.read (.fieldVariants rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
  | bot ov τ =>
      cases ov with
      | none => simp only [wrapperSafe]
      | some v =>
          simp only [wrapperSafe]
          exact forgotten_shape hD hw.2.2.1 hal hw.1
termination_by sizeOf v

private theorem safe_of_shape {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v : Value} (h : moveShape D Δ Γ v) : wrapperSafe D Δ Γ v := by
  cases v with
  | ifThenElse => simp only [wrapperSafe]
  | lit tag lv => simp only [wrapperSafe]
  | var a v =>
      simp only [moveShape] at h
      simp only [wrapperSafe]
      exact safe_of_shape h
  | tuple vs =>
      simp only [moveShape] at h
      simp only [wrapperSafe]
      exact fun v hv => safe_of_shape (h v hv)
  | mutLoan vis ℓ α₀ α τ ts => simp only [wrapperSafe]
  | mutBorrow ℓ α₀ α τ_0 τ v => simp only [wrapperSafe]
  | deadMutBorrow α τ_p_0 p τ_c_0 c ov =>
      cases ov with
      | none => simp only [wrapperSafe]
      | some v => simpa only [moveShape, wrapperSafe] using h
  | cyclicMutLoan vis ℓ Α_c α τ ts => simp only [wrapperSafe]
  | cyclicMutBorrow ℓ Α_c α τ_p_0 p τ_c_0 c v => simp only [wrapperSafe]
  | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | fnPtr => simp only [wrapperSafe]
  | activatedResBorrow α p β f v | activatedResLoan α p c β f v =>
      simp only [moveShape] at h
      simp only [wrapperSafe]
      exact safe_of_shape h
  | virtualMutLoan α₀ α v τ ts => simp only [wrapperSafe]
  | fakeMutLoan α v =>
      simp only [moveShape] at h
      simp only [wrapperSafe]
      exact safe_of_shape h
  | shrLoan vis ℓ α v =>
      simp only [moveShape] at h
      simp only [wrapperSafe]
      exact fun _ => safe_of_shape h.2
  | shrBorrow ℓ α₀ τ₀ α τ => simp only [wrapperSafe]
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none => simp only [wrapperSafe]
      | some v => simpa only [moveShape, wrapperSafe] using h
  | box v => simp only [wrapperSafe]
  | adt T n c αs τs vs =>
      simp only [moveShape] at h
      simp only [wrapperSafe]
      exact fun v hv => safe_of_shape (h v hv)
  | variants T n τs vs V =>
      simp only [moveShape] at h
      simp only [wrapperSafe]
      exact fun v hv => safe_of_shape (h v hv)
  | bot ov τ =>
      cases ov with
      | none => simp only [wrapperSafe]
      | some v => simpa only [moveShape, wrapperSafe] using h
termination_by sizeOf v

private theorem write_shape {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v new out : Value} {P : PathElems} (h : Write v P new out) :
    moveShape D Δ Γ new → moveShape D Δ Γ v → moveShape D Δ Γ out := by
  induction h with
  | ifThenElse hv hp ho h ih =>
      intro hn hs
      subst hv; subst ho
      simp only [moveShape] at hs ⊢
      exact ih hn hs
  | base hp ho => intro hn hv; subst ho; exact hn
  | var hv hp ho h ih =>
      intro hn hs; subst hv; subst ho
      simp only [moveShape] at hs ⊢
      exact ih hn hs
  | derefBox hv hp ho h ih => intro hn hs; subst ho; simp only [moveShape]
  | derefMutBorrow hv hp ho h ih => intro hn hs; subst ho; simp only [moveShape]
  | cyclicMutBorrow hv hp ho h ih => intro hn hs; subst ho; simp only [moveShape]
  | virtualMutLoan hv hp ho h ih =>
      intro hn hs; subst hv; subst ho
      simp only [moveShape] at hs ⊢
      exact ih hn hs
  | fakeMutLoan hv hp ho h ih =>
      intro hn hs; subst hv; subst ho
      simp only [moveShape] at hs ⊢
      exact ih hn hs
  | activatedResBorrow hv hp ho h ih | activatedResLoan hv hp ho h ih =>
      intro hn hs; subst hv; subst ho
      simp only [moveShape] at hs ⊢
      exact ih hn hs
  | resLoan hv hp ho h ih | cyclicResLoan hv hp ho h ih =>
      intro hn hs; subst hv
      simp only [moveShape] at hs
  | bot hv hp ho h ih =>
      intro hn hs; subst hv; subst ho
      simp only [moveShape] at hs ⊢
      exact ih hn hs
  | deadShrBorrow hv hp ho h ih =>
      intro hn hs; subst hv; subst ho
      simp only [moveShape] at hs ⊢
      exact ih hn hs
  | deadMutBorrow hv hp ho h ih =>
      intro hn hs; subst hv; subst ho
      simp only [moveShape] at hs ⊢
      exact ih hn hs
  | shrLoan hv hp ho h ih =>
      intro hn hs; subst hv; subst ho
      simp only [moveShape] at hs ⊢
      exact ⟨hs.1, ih hn hs.2⟩
  | fieldTuple hv hget hp ho h ih =>
      intro hn hs; subst hv; subst ho
      simp only [moveShape] at hs ⊢
      intro w hw
      rcases List.mem_or_eq_of_mem_set hw with hm | rfl
      · exact hs w hm
      · exact ih hn (hs _ (List.mem_of_getElem? hget))
  | fieldAdt hv hget hp ho h ih =>
      intro hn hs; subst hv; subst ho
      simp only [moveShape] at hs ⊢
      intro w hw
      rcases List.mem_or_eq_of_mem_set hw with hm | rfl
      · exact hs w hm
      · exact ih hn (hs _ (List.mem_of_getElem? hget))
  | fieldVariants hv hget hp ho h ih =>
      intro hn hs; subst hv; subst ho
      simp only [moveShape] at hs ⊢
      intro w hw
      rcases List.mem_or_eq_of_mem_set hw with hm | rfl
      · exact hs w hm
      · exact ih hn (hs _ (List.mem_of_getElem? hget))

private theorem write_safe {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v new out : Value} {P : PathElems} (h : Write v P new out) :
    moveShape D Δ Γ new → wrapperSafe D Δ Γ v → wrapperSafe D Δ Γ out := by
  induction h with
  | ifThenElse hv hp ho h ih =>
      intro hn hs
      subst ho
      simp only [wrapperSafe]
  | base hp ho => intro hn hv; subst ho; exact safe_of_shape hn
  | var hv hp ho h ih =>
      intro hn hs; subst hv; subst ho
      simp only [wrapperSafe] at hs ⊢
      exact ih hn hs
  | derefBox hv hp ho h ih => intro hn hs; subst ho; simp only [wrapperSafe]
  | derefMutBorrow hv hp ho h ih => intro hn hs; subst ho; simp only [wrapperSafe]
  | cyclicMutBorrow hv hp ho h ih => intro hn hs; subst ho; simp only [wrapperSafe]
  | virtualMutLoan hv hp ho h ih => intro hn hs; subst ho; simp only [wrapperSafe]
  | fakeMutLoan hv hp ho h ih =>
      intro hn hs; subst hv; subst ho
      simp only [wrapperSafe] at hs ⊢
      exact ih hn hs
  | activatedResBorrow hv hp ho h ih | activatedResLoan hv hp ho h ih =>
      intro hn hs; subst hv; subst ho
      simp only [wrapperSafe] at hs ⊢
      exact ih hn hs
  | resLoan hv hp ho h ih | cyclicResLoan hv hp ho h ih =>
      intro hn hs; subst ho
      simp only [wrapperSafe]
  | bot hv hp ho h ih =>
      intro hn hs; subst hv; subst ho
      simp only [wrapperSafe] at hs ⊢
      exact write_shape h hn hs
  | deadShrBorrow hv hp ho h ih =>
      intro hn hs; subst hv; subst ho
      simp only [wrapperSafe] at hs ⊢
      exact write_shape h hn hs
  | deadMutBorrow hv hp ho h ih =>
      intro hn hs; subst hv; subst ho
      simp only [wrapperSafe] at hs ⊢
      exact write_shape h hn hs
  | shrLoan hv hp ho h ih =>
      intro hn hs; subst hv; subst ho
      simp only [wrapperSafe] at hs ⊢
      exact fun ha => ih hn (hs ha)
  | fieldTuple hv hget hp ho h ih =>
      intro hn hs; subst hv; subst ho
      simp only [wrapperSafe] at hs ⊢
      intro w hw
      rcases List.mem_or_eq_of_mem_set hw with hm | rfl
      · exact hs w hm
      · exact ih hn (hs _ (List.mem_of_getElem? hget))

  | fieldAdt hv hget hp ho h ih =>
      intro hn hs; subst hv; subst ho
      simp only [wrapperSafe] at hs ⊢
      intro w hw
      rcases List.mem_or_eq_of_mem_set hw with hm | rfl
      · exact hs w hm
      · exact ih hn (hs _ (List.mem_of_getElem? hget))
  | fieldVariants hv hget hp ho h ih =>
      intro hn hs; subst hv; subst ho
      simp only [wrapperSafe] at hs ⊢
      intro w hw
      rcases List.mem_or_eq_of_mem_set hw with hm | rfl
      · exact hs w hm
      · exact ih hn (hs _ (List.mem_of_getElem? hget))

private def sourceLeaf : Value → Bool
  | .lit .. | .mutLoan .. | .cyclicMutLoan .. | .shrBorrow .. | .bot none _
  | .deadMutBorrow _ _ _ _ _ none | .deadShrBorrow _ _ _ none => true
  | .resBorrow .. | .cyclicResBorrow .. => true
  | _ => false

private theorem source_read_leaf {v w : Value} {P : PathElems}
    (h : Read v P w) (hl : sourceLeaf v = true) : P = [] ∧ w = v := by
  cases h with
  | ifThenElse hv => subst hv; simp [sourceLeaf] at hl
  | base hp hw => exact ⟨hp, hw⟩
  | var hv => subst hv; simp [sourceLeaf] at hl
  | derefBox hv => subst hv; simp [sourceLeaf] at hl
  | derefMutBorrow hv => subst hv; simp [sourceLeaf] at hl
  | cyclicMutBorrow hv => subst hv; simp [sourceLeaf] at hl
  | virtualMutLoan hv => subst hv; simp [sourceLeaf] at hl
  | fakeMutLoan hv => subst hv; simp [sourceLeaf] at hl
  | activatedResBorrow hv | activatedResLoan hv | resLoan hv | cyclicResLoan hv =>
      subst hv; simp [sourceLeaf] at hl
  | bot hv => subst hv; simp [sourceLeaf] at hl
  | deadMutBorrow hv => subst hv; simp [sourceLeaf] at hl
  | deadShrBorrow hv => subst hv; simp [sourceLeaf] at hl
  | shrLoan hv => subst hv; simp [sourceLeaf] at hl
  | fieldTuple hv => subst hv; simp [sourceLeaf] at hl
  | fieldAdt hv => subst hv; simp [sourceLeaf] at hl
  | fieldVariants hv => subst hv; simp [sourceLeaf] at hl

private theorem path_trichotomy (p q : Path) :
    p.IsPrefix q ∨ q.IsPrefix p ∨ Path.Disjoint p q := by
  by_cases h₁ : p.IsPrefix q
  · exact Or.inl h₁
  · by_cases h₂ : q.IsPrefix p
    · exact Or.inr (Or.inl h₂)
    · exact Or.inr (Or.inr ⟨h₁, h₂⟩)

private theorem read_after_leaf_write {Ω Ω' : Env} {π_l π_b : Path}
    {old new w : Value} (hLeaf : sourceLeaf old = true)
    (hread : EnvRead Ω π_l old) (hw : EnvWrite Ω π_l new Ω')
    (hr : EnvRead Ω π_b w) :
    ∃ w', EnvRead Ω' π_b w' ∧
      (w' = w ∨ ∃ Q, Read w Q old ∧ Write w Q new w') := by
  obtain ⟨posl, Pl⟩ := π_l
  obtain ⟨posb, Pb⟩ := π_b
  rcases path_trichotomy ⟨posb, Pb⟩ ⟨posl, Pl⟩ with hpre | hpre | hdisj
  · obtain ⟨hpos, Q, hQ⟩ := hpre
    simp only at hpos hQ
    subst hpos; subst hQ
    obtain ⟨v₁, v₁', hr₁, hw₁, he₁⟩ := EnvWrite.split hw
    have hv₁ : v₁ = w := EnvRead.det hr₁ hr
    subst hv₁
    obtain ⟨w₀, hr₀, hrQ⟩ := EnvRead.split hread
    have hw₀ : w₀ = v₁ := EnvRead.det hr₀ hr₁
    subst hw₀
    refine ⟨v₁', ?_, Or.inr ⟨Q, hrQ, hw₁⟩⟩
    have h := (EnvWrite.read_append (π' := []) he₁).mpr (Read.base rfl rfl)
    simpa using h
  · obtain ⟨hpos, Q, hQ⟩ := hpre
    simp only at hpos hQ
    subst hpos; subst hQ
    obtain ⟨w₀, hr₀, hrQ⟩ := EnvRead.split hr
    have hw₀ : w₀ = old := EnvRead.det hr₀ hread
    rw [hw₀] at hrQ
    have hQnil := (source_read_leaf hrQ hLeaf).1
    subst Q
    have he : w = old := (source_read_leaf hrQ hLeaf).2
    subst w
    refine ⟨new, ?_, Or.inr ⟨[], .base rfl rfl, .base rfl rfl⟩⟩
    have h := (EnvWrite.read_append (π' := []) hw).mpr (Read.base rfl rfl)
    simpa using h
  · exact ⟨w, (hw.read_disjoint ⟨hdisj.2, hdisj.1⟩).mpr hr, Or.inl rfl⟩

private theorem read_before_leaf_write {Ω Ω' : Env} {π_l π_b : Path}
    {old new w : Value} (hLeaf : sourceLeaf new = true)
    (hread : EnvRead Ω π_l old) (hw : EnvWrite Ω π_l new Ω')
    (hr : EnvRead Ω' π_b w) :
    ∃ w₀, EnvRead Ω π_b w₀ ∧
      (w = w₀ ∨ ∃ Q, Read w₀ Q old ∧ Write w₀ Q new w) := by
  obtain ⟨posl, Pl⟩ := π_l
  obtain ⟨posb, Pb⟩ := π_b
  rcases path_trichotomy ⟨posb, Pb⟩ ⟨posl, Pl⟩ with hpre | hpre | hdisj
  · obtain ⟨hpos, Q, hQ⟩ := hpre
    simp only at hpos hQ
    subst hpos; subst hQ
    obtain ⟨v₁, v₁', hr₁, hw₁, he₁⟩ := EnvWrite.split hw
    have hbase : EnvRead Ω' ⟨posb, Pb⟩ v₁' := by
      have h := (EnvWrite.read_append (π' := []) he₁).mpr (Read.base rfl rfl)
      simpa using h
    have he : w = v₁' := EnvRead.det hr hbase
    subst w
    obtain ⟨w₀, hr₀, hrQ⟩ := EnvRead.split hread
    have he₀ : w₀ = v₁ := EnvRead.det hr₀ hr₁
    subst w₀
    exact ⟨v₁, hr₁, Or.inr ⟨Q, hrQ, hw₁⟩⟩
  · obtain ⟨hpos, Q, hQ⟩ := hpre
    simp only at hpos hQ
    subst hpos; subst hQ
    have hrQ : Read new Q w := (EnvWrite.read_append hw).mp (by simpa using hr)
    have hQnil := (source_read_leaf hrQ hLeaf).1
    subst Q
    have he : w = new := (source_read_leaf hrQ hLeaf).2
    subst w
    refine ⟨old, ?_, Or.inr ⟨[], .base rfl rfl, .base rfl rfl⟩⟩
    simpa using hread
  · exact ⟨w, (hw.read_disjoint ⟨hdisj.2, hdisj.1⟩).mp hr, Or.inl rfl⟩

private theorem write_leaf_eq {v new out : Value} {P : PathElems}
    (h : Write v P new out) (hl : sourceLeaf out = true) : out = new :=
  (source_read_leaf h.readback hl).2.symm

private theorem read_leaf_before_cut {Ω Ω' : Env} {π π' : Path}
    {vis : Bool} {ℓ : LoanId} {τ : BC.Ty} {ts : List BC.Ty} {v : Value}
    (hc : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c none τ ts))
    (hw : EnvWrite Ω π (.bot none τ) Ω') (hr : EnvRead Ω' π' v)
    (hl : sourceLeaf v = true) (hne : v ≠ .bot none τ) : EnvRead Ω π' v := by
  obtain ⟨v₀, hr₀, he | ⟨Q, hQ, hwQ⟩⟩ := read_before_leaf_write rfl hc hw hr
  · exact he ▸ hr₀
  · exact (hne (write_leaf_eq hwQ hl)).elim

private theorem write_loanId_origin {v out : Value} {Q : PathElems} {τ : BC.Ty}
    {ℓ : LoanId} (hw : Write v Q (.bot none τ) out) (hi : out.loanId = some ℓ) :
    v.loanId = some ℓ := by
  cases hw with
  | ifThenElse hv hp ho h => subst ho; simp [Value.loanId] at hi
  | base hp ho => subst ho; simp [Value.loanId] at hi
  | var hv hp ho h => subst ho; simp [Value.loanId] at hi
  | derefBox hv hp ho h => subst ho; simp [Value.loanId] at hi
  | derefMutBorrow hv hp ho h => subst ho; simp [Value.loanId] at hi
  | cyclicMutBorrow hv hp ho h => subst ho; simp [Value.loanId] at hi
  | virtualMutLoan hv hp ho h => subst ho; simp [Value.loanId] at hi
  | fakeMutLoan hv hp ho h => subst ho; simp [Value.loanId] at hi
  | activatedResBorrow hv hp ho h | activatedResLoan hv hp ho h =>
      subst ho; simp [Value.loanId] at hi
  | resLoan hv hp ho h | cyclicResLoan hv hp ho h =>
      subst hv; subst ho; exact hi
  | bot hv hp ho h => subst ho; simp [Value.loanId] at hi
  | deadMutBorrow hv hp ho h => subst ho; simp [Value.loanId] at hi
  | deadShrBorrow hv hp ho h => subst ho; simp [Value.loanId] at hi
  | shrLoan hv hp ho h => subst hv; subst ho; exact hi
  | fieldTuple hv hg hp ho h => subst ho; simp [Value.loanId] at hi
  | fieldAdt hv hg hp ho h => subst ho; simp [Value.loanId] at hi
  | fieldVariants hv hg hp ho h => subst ho; simp [Value.loanId] at hi

private theorem write_shrLoan_origin {v body : Value} {Q : PathElems} {τ : BC.Ty}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    (hw : Write v Q (.bot none τ) (.shrLoan vis ℓ α body)) :
    ∃ v₀, v = .shrLoan vis ℓ α v₀ := by
  cases hw with
  | ifThenElse hv hp ho h => cases ho
  | base hp ho => cases ho
  | var hv hp ho h => cases ho
  | derefBox hv hp ho h => cases ho
  | derefMutBorrow hv hp ho h => cases ho
  | cyclicMutBorrow hv hp ho h => cases ho
  | virtualMutLoan hv hp ho h => cases ho
  | fakeMutLoan hv hp ho h => cases ho
  | activatedResBorrow hv hp ho h | activatedResLoan hv hp ho h
  | resLoan hv hp ho h | cyclicResLoan hv hp ho h => cases ho
  | bot hv hp ho h => cases ho
  | deadMutBorrow hv hp ho h => cases ho
  | deadShrBorrow hv hp ho h => cases ho
  | shrLoan hv hp ho h =>
      injection ho with hVis hℓ hα hb
      subst hVis; subst hℓ; subst hα; subst hb
      exact ⟨_, hv⟩
  | fieldTuple hv hg hp ho h => cases ho
  | fieldAdt hv hg hp ho h => cases ho
  | fieldVariants hv hg hp ho h => cases ho

private theorem write_cmb_origin {v body : Value} {Q : PathElems} {τ : BC.Ty}
    {ℓ : LoanId} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
    (hw : Write v Q (.bot none τ) (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c body)) :
    ∃ v₀ Q₀, v = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v₀ ∧ Write v₀ Q₀ (.bot none τ) body := by
  cases hw with
  | ifThenElse hv hp ho h => cases ho
  | base hp ho => cases ho
  | var hv hp ho h => cases ho
  | derefBox hv hp ho h => cases ho
  | derefMutBorrow hv hp ho h => cases ho
  | cyclicMutBorrow hv hp ho h =>
      injection ho with hℓ hA hβ hp₀ hp hc₀ hc hb
      subst hℓ; subst hA; subst hβ; subst hp₀; subst hp; subst hc₀; subst hc; subst hb
      exact ⟨_, _, hv, h⟩
  | virtualMutLoan hv hp ho h => cases ho
  | fakeMutLoan hv hp ho h => cases ho
  | activatedResBorrow hv hp ho h | activatedResLoan hv hp ho h
  | resLoan hv hp ho h | cyclicResLoan hv hp ho h => cases ho
  | bot hv hp ho h => cases ho
  | deadMutBorrow hv hp ho h => cases ho
  | deadShrBorrow hv hp ho h => cases ho
  | shrLoan hv hp ho h => cases ho
  | fieldTuple hv hg hp ho h => cases ho
  | fieldAdt hv hg hp ho h => cases ho
  | fieldVariants hv hg hp ho h => cases ho

private theorem read_cmb_after_cut {Ω Ω' : Env} {π π_b : Path}
    {vis : Bool} {ℓ : LoanId} {τ : BC.Ty} {ts : List BC.Ty}
    {ℓ_b : LoanId} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v : Value}
    {K : Value → Prop}
    (hK : ∀ {v v' Q}, Write v Q (.bot none τ) v' → K v → K v')
    (hc : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c none τ ts))
    (hw : EnvWrite Ω π (.bot none τ) Ω')
    {Α_b : BC.LftSet} (hb : EnvRead Ω π_b (.cyclicMutBorrow ℓ_b Α_b β τ_p_0 τ_p τ_c_0 τ_c v)) (hv : K v) :
    ∃ v', EnvRead Ω' π_b (.cyclicMutBorrow ℓ_b Α_b β τ_p_0 τ_p τ_c_0 τ_c v') ∧ K v' := by
  obtain ⟨out, hr, he | ⟨Q, hread, hwrite⟩⟩ := read_after_leaf_write rfl hc hw hb
  · subst out
    exact ⟨v, hr, hv⟩
  · cases hwrite with
    | ifThenElse he => cases he
    | base hp ho =>
        rw [hp] at hread
        have heq := Read.det hread (Read.base rfl rfl)
        cases heq
    | var he => cases he
    | derefBox he => cases he
    | derefMutBorrow he => cases he
    | deadMutBorrow he => cases he
    | deadShrBorrow he => cases he
    | cyclicMutBorrow he hp ho hbody =>
        injection he with hℓ hA hβ hτp₀ hτp hτc₀ hτc hvbody
        subst hℓ; subst hA; subst hβ; subst hτp₀; subst hτp; subst hτc₀; subst hτc; subst hvbody
        subst out
        exact ⟨_, hr, hK hbody hv⟩
    | virtualMutLoan he => cases he
    | fakeMutLoan he => cases he
    | activatedResBorrow he | activatedResLoan he | resLoan he | cyclicResLoan he => cases he
    | bot he => cases he
    | shrLoan he => cases he
    | fieldTuple he => cases he
    | fieldAdt he => cases he
    | fieldVariants he => cases he

/-- A derived, cut-stable weakening: no local typing or full cyclic linkage is
    asserted after deleting a loan. -/
private structure CutFacts (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop where
  safeCmb : ∀ {π ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v},
    EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v) → wrapperSafe D Δ Γ v
  forgottenCml : ∀ {π vis ℓ Α_c τ_f ts},
    EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c none τ_f ts) →
    BC.Forgettable D Δ.toBC Γ ∅ false τ_f →
    ∃ π_b β τ_p_0 τ_p τ_c_0 τ_c v, EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v) ∧ moveShape D Δ Γ v
  noSb : ∀ {π vis ℓ v}, EnvRead Ω π (.shrLoan vis ℓ none v) →
    ∀ {π_b α₀ τ₀ α τ}, ¬ EnvRead Ω π_b (.shrBorrow ℓ α₀ τ₀ α τ)
  unique : ∀ {π π' ℓ v v'}, EnvRead Ω π v → EnvRead Ω π' v' →
    v.loanId = some ℓ → v'.loanId = some ℓ → π' = π

private theorem CutFacts.after_cut {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {vis : Bool} {ℓ : LoanId} {τ : BC.Ty} {ts : List BC.Ty}
    (h : CutFacts D Δ Γ Ω) (hc : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c none τ ts))
    (hw : EnvWrite Ω π (.bot none τ) Ω') : CutFacts D Δ Γ Ω' := by
  have hn : moveShape D Δ Γ (.bot none τ) := by simp [moveShape]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro π_b ℓ_b A_b β τ_p_0 τ_p τ_c_0 τ_c v hr
    obtain ⟨v₀, hr₀, he | ⟨Q, hQ, hwQ⟩⟩ := read_before_leaf_write rfl hc hw hr
    · subst v₀
      exact h.safeCmb hr₀
    · obtain ⟨v_before, P, he, hbody⟩ := write_cmb_origin hwQ
      subst v₀
      exact write_safe hbody hn (h.safeCmb hr₀)
  · intro π₂ vis₂ ℓ₂ A₂ τ_f ts₂ hr hf
    have hr₀ := read_leaf_before_cut hc hw hr rfl (by intro he; cases he)
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v, hb, hv⟩ := h.forgottenCml hr₀ hf
    obtain ⟨v', hb', hv'⟩ := read_cmb_after_cut (fun h => write_shape h hn) hc hw hb hv
    exact ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v', hb', hv'⟩
  · intro π₂ vis₂ ℓ₂ v hr π_b α₀ τ₀ α τ_b hb
    have hb₀ := read_leaf_before_cut hc hw hb rfl (by intro he; cases he)
    obtain ⟨v₀, hr₀, he | ⟨Q, hQ, hwQ⟩⟩ := read_before_leaf_write rfl hc hw hr
    · subst v₀
      exact h.noSb hr₀ hb₀
    · obtain ⟨v_before, he⟩ := write_shrLoan_origin hwQ
      subst v₀
      exact h.noSb hr₀ hb₀
  · intro π₁ π₂ ℓ₂ v₁ v₂ hr₁ hr₂ hi₁ hi₂
    obtain ⟨u₁, hu₁, he₁⟩ := read_before_leaf_write rfl hc hw hr₁
    obtain ⟨u₂, hu₂, he₂⟩ := read_before_leaf_write rfl hc hw hr₂
    have hiu₁ : u₁.loanId = some ℓ₂ := by
      rcases he₁ with he | ⟨Q, hQ, hwQ⟩
      · simpa only [← he] using hi₁
      · exact write_loanId_origin hwQ hi₁
    have hiu₂ : u₂.loanId = some ℓ₂ := by
      rcases he₂ with he | ⟨Q, hQ, hwQ⟩
      · simpa only [← he] using hi₂
      · exact write_loanId_origin hwQ hi₂
    exact h.unique hu₁ hu₂ hiu₁ hiu₂

private theorem CutFacts.target_noSb {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {Ω_l : LLBC.Env} {π : Path} {vis : Bool} {ℓ : LoanId} {v : Value}
    (h : CutFacts D Δ Γ Ω) (he : EnvToLLBC D Δ Ω Ω_l)
    (hr : EnvRead Ω π (.shrLoan vis ℓ none v)) : Ω_l.NoSharedBorrowFor ℓ := by
  intro π_l τ hb
  obtain ⟨π_b, α₀, τ₀, α, τ_s, hb₀⟩ := he.sharedBorrow_origin hb
  exact h.noSb hr hb₀

private theorem list_set_size_lt {α : Type} [SizeOf α] {xs : List α}
    {i : Nat} {old new : α} (hl : xs[i]? = some old) (hs : sizeOf new < sizeOf old) :
    sizeOf (xs.set i new) < sizeOf xs := by
  induction xs generalizing i with
  | nil => simp at hl
  | cons x xs ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hl
          subst old
          simp only [List.set_cons_zero, List.cons.sizeOf_spec]
          omega
      | succ i =>
          simp only [List.getElem?_cons_succ] at hl
          have ht := ih hl
          simp only [List.set_cons_succ, List.cons.sizeOf_spec]
          omega

private theorem read_write_smaller {v old : Value} {P : PathElems} (hr : Read v P old) :
    ∀ new, sizeOf new < sizeOf old → ∃ out, Write v P new out ∧ sizeOf out < sizeOf v := by
  induction hr with
  | ifThenElse hv hp h ih =>
      intro new hs
      subst hv; subst hp
      obtain ⟨out, hw, ht⟩ := ih new hs
      refine ⟨.ifThenElse _ _ out _ _, .ifThenElse rfl rfl rfl hw, ?_⟩
      simp only [Value.ifThenElse.sizeOf_spec]
      omega
  | base hp he =>
      intro new hs
      subst hp; subst he
      exact ⟨new, .base rfl rfl, hs⟩
  | var hv hp h ih =>
      intro new hs
      subst hv; subst hp
      obtain ⟨out, hw, ht⟩ := ih new hs
      refine ⟨.var _ out, .var rfl rfl rfl hw, ?_⟩
      simp only [Value.var.sizeOf_spec]
      omega
  | derefBox hv hp h ih =>
      intro new hs
      subst hv; subst hp
      obtain ⟨out, hw, ht⟩ := ih new hs
      refine ⟨.box out, .derefBox rfl rfl rfl hw, ?_⟩
      simp only [Value.box.sizeOf_spec]
      omega
  | derefMutBorrow hv hp h ih =>
      intro new hs
      subst hv; subst hp
      obtain ⟨out, hw, ht⟩ := ih new hs
      refine ⟨.mutBorrow _ _ _ _ _ out, .derefMutBorrow rfl rfl rfl hw, ?_⟩
      simp only [Value.mutBorrow.sizeOf_spec]
      omega
  | cyclicMutBorrow hv hp h ih =>
      intro new hs
      subst hv; subst hp
      obtain ⟨out, hw, ht⟩ := ih new hs
      refine ⟨.cyclicMutBorrow _ _ _ _ _ _ _ out, .cyclicMutBorrow rfl rfl rfl hw, ?_⟩
      simp only [Value.cyclicMutBorrow.sizeOf_spec]
      omega
  | virtualMutLoan hv hp h ih =>
      intro new hs
      subst hv; subst hp
      obtain ⟨out, hw, ht⟩ := ih new hs
      refine ⟨.virtualMutLoan _ _ out _ _, .virtualMutLoan rfl rfl rfl hw, ?_⟩
      simp only [Value.virtualMutLoan.sizeOf_spec]
      omega
  | fakeMutLoan hv hp h ih =>
      intro new hs
      subst hv; subst hp
      obtain ⟨out, hw, ht⟩ := ih new hs
      refine ⟨.fakeMutLoan _ out, .fakeMutLoan rfl rfl rfl hw, ?_⟩
      simp only [Value.fakeMutLoan.sizeOf_spec]
      omega
  | activatedResBorrow hv hp h ih =>
      intro new hs
      subst hv; subst hp
      obtain ⟨out, hw, ht⟩ := ih new hs
      refine ⟨.activatedResBorrow _ _ _ _ out, .activatedResBorrow rfl rfl rfl hw, ?_⟩
      simp only [Value.activatedResBorrow.sizeOf_spec]
      omega
  | activatedResLoan hv hp h ih =>
      intro new hs
      subst hv; subst hp
      obtain ⟨out, hw, ht⟩ := ih new hs
      refine ⟨.activatedResLoan _ _ _ _ _ out, .activatedResLoan rfl rfl rfl hw, ?_⟩
      simp only [Value.activatedResLoan.sizeOf_spec]
      omega
  | resLoan hv hp h ih =>
      intro new hs
      subst hv; subst hp
      obtain ⟨out, hw, ht⟩ := ih new hs
      refine ⟨.resLoan _ _ _ _ _ out _ _ _ _ _, .resLoan rfl rfl rfl hw, ?_⟩
      simp only [Value.resLoan.sizeOf_spec]
      omega
  | cyclicResLoan hv hp h ih =>
      intro new hs
      subst hv; subst hp
      obtain ⟨out, hw, ht⟩ := ih new hs
      refine ⟨.cyclicResLoan _ _ _ _ _ _ _ out, .cyclicResLoan rfl rfl rfl hw, ?_⟩
      simp only [Value.cyclicResLoan.sizeOf_spec]
      omega
  | bot hv hp h ih =>
      intro new hs
      subst hv; subst hp
      obtain ⟨out, hw, ht⟩ := ih new hs
      refine ⟨.bot (some out) _, .bot rfl rfl rfl hw, ?_⟩
      simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec]
      omega
  | deadShrBorrow hv hp h ih =>
      intro new hs
      subst hv; subst hp
      obtain ⟨out, hw, ht⟩ := ih new hs
      refine ⟨.deadShrBorrow _ _ _ (some out), .deadShrBorrow rfl rfl rfl hw, ?_⟩
      simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec]
      omega
  | deadMutBorrow hv hp h ih =>
      intro new hs
      subst hv; subst hp
      obtain ⟨out, hw, ht⟩ := ih new hs
      refine ⟨.deadMutBorrow _ _ _ _ _ (some out), .deadMutBorrow rfl rfl rfl hw, ?_⟩
      simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec]
      omega
  | shrLoan hv hp h ih =>
      intro new hs
      subst hv; subst hp
      obtain ⟨out, hw, ht⟩ := ih new hs
      refine ⟨.shrLoan _ _ _ out, .shrLoan rfl rfl rfl hw, ?_⟩
      simp only [Value.shrLoan.sizeOf_spec]
      omega
  | fieldTuple hv hg hp h ih =>
      intro new hs
      subst hv; subst hp
      obtain ⟨out, hw, ht⟩ := ih new hs
      refine ⟨.tuple (List.set _ _ out), .fieldTuple rfl hg rfl rfl hw, ?_⟩
      have hsize := list_set_size_lt hg ht
      simp only [Value.tuple.sizeOf_spec]
      omega
  | fieldAdt hv hg hp h ih =>
      intro new hs
      subst hv; subst hp
      obtain ⟨out, hw, ht⟩ := ih new hs
      refine ⟨.adt _ _ _ _ _ (List.set _ _ out), .fieldAdt rfl hg rfl rfl hw, ?_⟩
      have hsize := list_set_size_lt hg ht
      simp only [Value.adt.sizeOf_spec]
      omega
  | fieldVariants hv hg hp h ih =>
      intro new hs
      subst hv; subst hp
      obtain ⟨out, hw, ht⟩ := ih new hs
      refine ⟨.variants _ _ _ (List.set _ _ out) _, .fieldVariants rfl hg rfl rfl hw, ?_⟩
      have hsize := list_set_size_lt hg ht
      simp only [Value.variants.sizeOf_spec]
      omega

private theorem env_read_write_smaller {Ω : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hs : sizeOf new < sizeOf old) :
    ∃ Ω', EnvWrite Ω π new Ω' ∧ sizeOf Ω'.bindings < sizeOf Ω.bindings := by
  cases hr with
  | @base root hl hr =>
      obtain ⟨out, hw, hsize⟩ := read_write_smaller hr new hs
      refine ⟨Ω.update π.pos out, .base hl hw rfl, ?_⟩
      cases hb : Ω.bindings[π.pos]? with
      | none => simp [Env.lookup, hb] at hl
      | some p =>
          obtain ⟨b, val⟩ := p
          have hv : val = root := by simpa [Env.lookup, hb] using hl
          subst val
          rw [Env.bindings_update Ω π.pos out hb]
          apply list_set_size_lt hb
          simp only [Prod.mk.sizeOf_spec]
          omega

private theorem cut_exists_smaller {Ω : Env} {π : Path} {vis : Bool}
    {ℓ : LoanId} {τ : BC.Ty} {ts : List BC.Ty}
    (hr : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c none τ ts)) :
    ∃ Ω', EnvWrite Ω π (.bot none τ) Ω' ∧ sizeOf Ω'.bindings < sizeOf Ω.bindings := by
  have hts : 0 < sizeOf ts := by
    cases ts with
    | nil => simp
    | cons t ts => simp only [List.cons.sizeOf_spec]; omega
  apply env_read_write_smaller hr
  simp only [Value.bot.sizeOf_spec, Value.cyclicMutLoan.sizeOf_spec, Option.none.sizeOf_spec]
  omega

private theorem shape_moveable_bounded (n m : Nat) {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {Ω_l : LLBC.Env} {π : Path} {π_l : LLBC.Path} {v : Value} {w : LLBC.Value}
    (hΩ : sizeOf Ω.bindings ≤ n) (hbound : sizeOf v < m)
    (hf : CutFacts D Δ Γ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l)
    (hr : EnvRead Ω π v) (hl : LLBC.EnvRead Ω_l π_l w)
    (hπ : Ω.pathToLLBC π = some π_l) (he : ToLLBC D Δ v w)
    (hs : moveShape D Δ Γ v) : LLBC.Moveable Ω_l w := by
  cases v with
  | ifThenElse s b child τ_i_0 other =>
      rw [ToLLBC.cases_iff] at he
      simp only [moveShape] at hs
      obtain ⟨hr₀, hl₀, hπ₀⟩ := hr.extend_translated (Qi := []) hl hπ
        (.ifThenElse rfl rfl (.base rfl rfl)) (.base rfl rfl)
        (by simp [Value.pathToLLBC])
      have hm : sizeOf child + 1 < m := by
        simp only [Value.ifThenElse.sizeOf_spec] at hbound
        omega
      exact shape_moveable_bounded n (sizeOf child + 1) hΩ (Nat.lt_succ_self _)
        hf hEnv hr₀ hl₀ hπ₀ he hs
  | lit tag lv =>
      rw [ToLLBC.cases_iff] at he
      subst w
      exact .lit rfl
  | fnPtr f τs τ_fn =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τs', hτs, rfl⟩ := he
      exact .fnPtr rfl
  | var a v =>
      rw [ToLLBC.cases_iff] at he
      simp only [moveShape] at hs
      obtain ⟨hr₀, hl₀, hπ₀⟩ := hr.extend_translated (Qi := []) hl hπ
        (.var rfl rfl (.base rfl rfl)) (.base rfl rfl) (by simp [Value.pathToLLBC])
      have hm : sizeOf v + 1 < m := by simp only [Value.var.sizeOf_spec] at hbound; omega
      exact shape_moveable_bounded n (sizeOf v + 1) hΩ (Nat.lt_succ_self _) hf hEnv hr₀ hl₀ hπ₀ he hs
  | tuple vs =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨ws, rfl, he⟩ := he
      simp only [moveShape] at hs
      apply LLBC.Moveable.tuple rfl
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      have hi' : i < vs.length := by simpa only [he.length_eq] using hi
      have hg := List.getElem?_eq_getElem hi'
      obtain ⟨hr₀, hl₀, hπ₀⟩ := hr.extend_translated (Qi := [.field i]) hl hπ
        (.fieldTuple rfl hg rfl (.base rfl rfl))
        (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
        (by simp [Value.pathToLLBC, hg])
      have hm : sizeOf vs[i] + 1 < m := by
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi')
        simp only [Value.tuple.sizeOf_spec] at hbound
        omega
      exact shape_moveable_bounded n (sizeOf vs[i] + 1) hΩ (Nat.lt_succ_self _)
        hf hEnv hr₀ hl₀ hπ₀ (he.get hi' hi) (hs _ (List.getElem_mem hi'))
  | mutLoan vis ℓ α₀ α τ ts => simp only [moveShape] at hs
  | resLoan | cyclicResLoan => simp only [moveShape] at hs
  | resBorrow res_b ℓ α₀ α p ts β₀ β f =>
      obtain ⟨τ, rfl, hc⟩ := ToLLBC.cases_iff.mp he
      exact .resBorrow rfl
  | cyclicResBorrow ℓ Α_c β₀ β f p ts =>
      obtain ⟨τ, rfl, hc⟩ := ToLLBC.cases_iff.mp he
      exact .cyclicResBorrow rfl
  | activatedResBorrow α p β f v =>
      rw [ToLLBC.cases_iff] at he
      simp only [moveShape] at hs
      obtain ⟨hr₀, hl₀, hπ₀⟩ := hr.extend_translated (Qi := []) hl hπ
        (.activatedResBorrow rfl rfl (.base rfl rfl)) (.base rfl rfl)
        (by simp [Value.pathToLLBC])
      have hm : sizeOf v + 1 < m := by
        simp only [Value.activatedResBorrow.sizeOf_spec] at hbound
        omega
      exact shape_moveable_bounded n (sizeOf v + 1) hΩ (Nat.lt_succ_self _)
        hf hEnv hr₀ hl₀ hπ₀ he hs
  | activatedResLoan α p c β f v =>
      rw [ToLLBC.cases_iff] at he
      simp only [moveShape] at hs
      obtain ⟨hr₀, hl₀, hπ₀⟩ := hr.extend_translated (Qi := []) hl hπ
        (.activatedResLoan rfl rfl (.base rfl rfl)) (.base rfl rfl)
        (by simp [Value.pathToLLBC])
      have hm : sizeOf v + 1 < m := by
        simp only [Value.activatedResLoan.sizeOf_spec] at hbound
        omega
      exact shape_moveable_bounded n (sizeOf v + 1) hΩ (Nat.lt_succ_self _)
        hf hEnv hr₀ hl₀ hπ₀ he hs
  | mutBorrow ℓ α₀ α τ_0 τ v =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨wc, rfl, he⟩ := he
      exact .mutBorrow rfl
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov =>
      cases ov with
      | none =>
          rw [ToLLBC.cases_iff] at he
          obtain ⟨τ_w, rfl, he⟩ := he
          exact .bot rfl
      | some v =>
          rw [ToLLBC.cases_iff] at he
          simp only [moveShape] at hs
          obtain ⟨hr₀, hl₀, hπ₀⟩ := hr.extend_translated (Qi := []) hl hπ
            (.deadMutBorrow rfl rfl (.base rfl rfl)) (.base rfl rfl) (by simp [Value.pathToLLBC])
          have hm : sizeOf v + 1 < m := by
            simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec] at hbound
            omega
          exact shape_moveable_bounded n (sizeOf v + 1) hΩ (Nat.lt_succ_self _)
            hf hEnv hr₀ hl₀ hπ₀ he hs
  | cyclicMutLoan vis ℓ Α_c α τ_f ts =>
      simp only [moveShape] at hs
      obtain ⟨rfl, hforget⟩ := hs
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τ_w, rfl, hAnn⟩ := he
      obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hb, hshape⟩ := hf.forgottenCml hr hforget
      obtain ⟨Ω', hcut, hsize⟩ := cut_exists_smaller hr
      have hf' := hf.after_cut hr hcut
      have hbot : ToLLBC D Δ (.bot none τ_f) (.bot τ_w) := .botNone rfl hAnn rfl
      obtain ⟨π_cut, Ω'_l, hπ_cut, hcut_l, hEnv'⟩ := hcut.toLLBC hEnv hbot
      have hpeq : π_cut = π_l := Option.some.inj (hπ_cut.symm.trans hπ)
      subst π_cut
      obtain ⟨v_c', hb', hshape'⟩ := read_cmb_after_cut
        (fun h => write_shape h (by simp [moveShape])) hr hcut hb hshape
      obtain ⟨π_b_l, wb, hπ_b, hb_l, hb_rel⟩ := hb'.toLLBC hEnv'
      rw [ToLLBC.cases_iff] at hb_rel
      obtain ⟨τ_b, wc, rfl, hAnn_b, hc_rel⟩ := hb_rel
      obtain ⟨hr_c, hl_c, hπ_c⟩ := hb'.extend_translated (Qi := [.cycle]) hb_l hπ_b
        (.cyclicMutBorrow rfl rfl (.base rfl rfl))
        (.cyclicMutBorrow rfl rfl (.base rfl rfl)) (by simp [Value.pathToLLBC])
      have hn : sizeOf Ω'.bindings < n := lt_of_lt_of_le hsize hΩ
      have hmc := shape_moveable_bounded (sizeOf Ω'.bindings) (sizeOf v_c' + 1)
        le_rfl (Nat.lt_succ_self _) hf' hEnv' hr_c hl_c hπ_c hc_rel hshape'
      exact .cyclicMutLoan rfl hl hcut_l hb_l hmc
  | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τ_w, wc, rfl, hAnn, he⟩ := he
      exact .cyclicMutBorrow rfl
  | virtualMutLoan α₀ α v τ ts =>
      rw [ToLLBC.cases_iff] at he
      simp only [moveShape] at hs
      obtain ⟨hr₀, hl₀, hπ₀⟩ := hr.extend_translated (Qi := []) hl hπ
        (.virtualMutLoan rfl rfl (.base rfl rfl)) (.base rfl rfl) (by simp [Value.pathToLLBC])
      have hm : sizeOf v + 1 < m := by simp only [Value.virtualMutLoan.sizeOf_spec] at hbound; omega
      exact shape_moveable_bounded n (sizeOf v + 1) hΩ (Nat.lt_succ_self _) hf hEnv hr₀ hl₀ hπ₀ he hs
  | fakeMutLoan α v =>
      rw [ToLLBC.cases_iff] at he
      simp only [moveShape] at hs
      obtain ⟨hr₀, hl₀, hπ₀⟩ := hr.extend_translated (Qi := []) hl hπ
        (.fakeMutLoan rfl rfl (.base rfl rfl)) (.base rfl rfl) (by simp [Value.pathToLLBC])
      have hm : sizeOf v + 1 < m := by simp only [Value.fakeMutLoan.sizeOf_spec] at hbound; omega
      exact shape_moveable_bounded n (sizeOf v + 1) hΩ (Nat.lt_succ_self _) hf hEnv hr₀ hl₀ hπ₀ he hs
  | shrLoan vis ℓ α v =>
      simp only [moveShape] at hs
      obtain ⟨rfl, hs⟩ := hs
      rw [ToLLBC.cases_iff] at he
      obtain ⟨wc, rfl, he⟩ := he
      have hn := hf.target_noSb hEnv hr
      obtain ⟨hr₀, hl₀, hπ₀⟩ := hr.extend_translated (Qi := [.loan]) hl hπ
        (.shrLoan rfl rfl (.base rfl rfl)) (.shrLoan rfl rfl (.base rfl rfl))
        (by simp [Value.pathToLLBC])
      have hm : sizeOf v + 1 < m := by simp only [Value.shrLoan.sizeOf_spec] at hbound; omega
      exact .shrLoan rfl hn (shape_moveable_bounded n (sizeOf v + 1) hΩ (Nat.lt_succ_self _)
        hf hEnv hr₀ hl₀ hπ₀ he hs)
  | shrBorrow ℓ α₀ τ₀ α τ =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τ_w, rfl, he⟩ := he
      exact .shrBorrow rfl
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none =>
          rw [ToLLBC.cases_iff] at he
          obtain ⟨τ_w, rfl, he⟩ := he
          exact .bot rfl
      | some v =>
          rw [ToLLBC.cases_iff] at he
          simp only [moveShape] at hs
          obtain ⟨hr₀, hl₀, hπ₀⟩ := hr.extend_translated (Qi := []) hl hπ
            (.deadShrBorrow rfl rfl (.base rfl rfl)) (.base rfl rfl) (by simp [Value.pathToLLBC])
          have hm : sizeOf v + 1 < m := by
            simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec] at hbound
            omega
          exact shape_moveable_bounded n (sizeOf v + 1) hΩ (Nat.lt_succ_self _)
            hf hEnv hr₀ hl₀ hπ₀ he hs
  | box v =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨id_box, wc, rfl, he⟩ := he
      exact .box rfl
  | adt T tag c αs τs vs =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τs', ws, rfl, hAnn, he⟩ := he
      simp only [moveShape] at hs
      apply LLBC.Moveable.adt rfl
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      have hi' : i < vs.length := by simpa only [he.length_eq] using hi
      have hg := List.getElem?_eq_getElem hi'
      obtain ⟨hr₀, hl₀, hπ₀⟩ := hr.extend_translated (Qi := [.field i]) hl hπ
        (.fieldAdt rfl hg rfl (.base rfl rfl))
        (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
        (by simp [Value.pathToLLBC, hg])
      have hm : sizeOf vs[i] + 1 < m := by
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi')
        simp only [Value.adt.sizeOf_spec] at hbound
        omega
      exact shape_moveable_bounded n (sizeOf vs[i] + 1) hΩ (Nat.lt_succ_self _)
        hf hEnv hr₀ hl₀ hπ₀ (he.get hi' hi) (hs _ (List.getElem_mem hi'))
  | variants T tag τs vs V =>
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τs', ws, rfl, hAnn, he⟩ := he
      simp only [moveShape] at hs
      apply LLBC.Moveable.adt rfl
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      have hi' : i < vs.length := by simpa only [he.length_eq] using hi
      have hg := List.getElem?_eq_getElem hi'
      obtain ⟨hr₀, hl₀, hπ₀⟩ := hr.extend_translated (Qi := [.field i]) hl hπ
        (.fieldVariants rfl hg rfl (.base rfl rfl))
        (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
        (by simp [Value.pathToLLBC, hg])
      have hm : sizeOf vs[i] + 1 < m := by
        have hsize := List.sizeOf_lt_of_mem (List.getElem_mem hi')
        simp only [Value.variants.sizeOf_spec] at hbound
        omega
      exact shape_moveable_bounded n (sizeOf vs[i] + 1) hΩ (Nat.lt_succ_self _)
        hf hEnv hr₀ hl₀ hπ₀ (he.get hi' hi) (hs _ (List.getElem_mem hi'))
  | bot ov τ =>
      cases ov with
      | none =>
          rw [ToLLBC.cases_iff] at he
          obtain ⟨τ_w, rfl, he⟩ := he
          exact .bot rfl
      | some v =>
          rw [ToLLBC.cases_iff] at he
          simp only [moveShape] at hs
          obtain ⟨hr₀, hl₀, hπ₀⟩ := hr.extend_translated (Qi := []) hl hπ
            (.bot rfl rfl (.base rfl rfl)) (.base rfl rfl) (by simp [Value.pathToLLBC])
          have hm : sizeOf v + 1 < m := by
            simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec] at hbound
            omega
          exact shape_moveable_bounded n (sizeOf v + 1) hΩ (Nat.lt_succ_self _)
            hf hEnv hr₀ hl₀ hπ₀ he hs
termination_by (n, m)

private theorem shape_moveable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {Ω_l : LLBC.Env} {π : Path} {π_l : LLBC.Path} {v : Value} {w : LLBC.Value}
    (hf : CutFacts D Δ Γ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l)
    (hr : EnvRead Ω π v) (hl : LLBC.EnvRead Ω_l π_l w)
    (hπ : Ω.pathToLLBC π = some π_l) (he : ToLLBC D Δ v w)
    (hs : moveShape D Δ Γ v) : LLBC.Moveable Ω_l w :=
  shape_moveable_bounded (sizeOf Ω.bindings) (sizeOf v + 1)
    le_rfl (Nat.lt_succ_self _) hf hEnv hr hl hπ he hs

private theorem moveable_transfer_core {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v : Value}
    (hm : Moveable D Δ Ω v) :
    ∀ {Γ : BC.LftCtx} {Ω_l : LLBC.Env} {π : Path} {π_l : LLBC.Path} {w : LLBC.Value},
      CutFacts D Δ Γ Ω → EnvToLLBC D Δ Ω Ω_l →
      EnvRead Ω π v → LLBC.EnvRead Ω_l π_l w → Ω.pathToLLBC π = some π_l →
      ToLLBC D Δ v w → LLBC.Moveable Ω_l w := by
  induction hm with
  | ifThenElse hv hm ih =>
      intro Γ Ω_l π π_l w hf hEnv hr hl hπ he
      subst hv
      rw [ToLLBC.cases_iff] at he
      obtain ⟨hr₀, hl₀, hπ₀⟩ := hr.extend_translated (Qi := []) hl hπ
        (.ifThenElse rfl rfl (.base rfl rfl)) (.base rfl rfl)
        (by simp [Value.pathToLLBC])
      exact ih hf hEnv hr₀ hl₀ hπ₀ he
  | resBorrow hv =>
      intro Γ Ω_l π π_l w hf hEnv hr hl hπ he
      subst hv
      obtain ⟨τ, rfl, hc⟩ := ToLLBC.cases_iff.mp he
      exact .resBorrow rfl
  | cyclicResBorrow hv =>
      intro Γ Ω_l π π_l w hf hEnv hr hl hπ he
      subst hv
      obtain ⟨τ, rfl, hc⟩ := ToLLBC.cases_iff.mp he
      exact .cyclicResBorrow rfl
  | activatedResBorrow hv hm ih =>
      intro Γ Ω_l π π_l w hf hEnv hr hl hπ he
      subst hv
      rw [ToLLBC.cases_iff] at he
      obtain ⟨hr₀, hl₀, hπ₀⟩ := hr.extend_translated (Qi := []) hl hπ
        (.activatedResBorrow rfl rfl (.base rfl rfl)) (.base rfl rfl)
        (by simp [Value.pathToLLBC])
      exact ih hf hEnv hr₀ hl₀ hπ₀ he
  | activatedResLoan hv hm ih =>
      intro Γ Ω_l π π_l w hf hEnv hr hl hπ he
      subst hv
      rw [ToLLBC.cases_iff] at he
      obtain ⟨hr₀, hl₀, hπ₀⟩ := hr.extend_translated (Qi := []) hl hπ
        (.activatedResLoan rfl rfl (.base rfl rfl)) (.base rfl rfl)
        (by simp [Value.pathToLLBC])
      exact ih hf hEnv hr₀ hl₀ hπ₀ he
  | lit hv =>
      intro Γ Ω_l π π_l w hf hEnv hr hl hπ he
      subst hv
      rw [ToLLBC.cases_iff] at he
      subst w
      exact .lit rfl
  | fnPtr hv =>
      intro Γ Ω_l π π_l w hf hEnv hr hl hπ he
      subst hv
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τs', hτs, rfl⟩ := he
      exact .fnPtr rfl
  | var hv hm ih =>
      intro Γ Ω_l π π_l w hf hEnv hr hl hπ he
      subst hv
      rw [ToLLBC.cases_iff] at he
      obtain ⟨hr₀, hl₀, hπ₀⟩ := hr.extend_translated (Qi := []) hl hπ
        (.var rfl rfl (.base rfl rfl)) (.base rfl rfl) (by simp [Value.pathToLLBC])
      exact ih hf hEnv hr₀ hl₀ hπ₀ he
  | @tuple Ω v vs hv hm ih =>
      intro Γ Ω_l π π_l w hf hEnv hr hl hπ he
      subst hv
      rw [ToLLBC.cases_iff] at he
      obtain ⟨ws, rfl, he⟩ := he
      apply LLBC.Moveable.tuple rfl
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      have hi' : i < vs.length := by simpa only [he.length_eq] using hi
      have hg := List.getElem?_eq_getElem hi'
      obtain ⟨hr₀, hl₀, hπ₀⟩ := hr.extend_translated (Qi := [.field i]) hl hπ
        (.fieldTuple rfl hg rfl (.base rfl rfl))
        (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
        (by simp [Value.pathToLLBC, hg])
      exact ih _ (List.getElem_mem hi') hf hEnv hr₀ hl₀ hπ₀
        (he.get hi' hi)
  | @variants Ω v T tag τs vs V hv hm ih =>
      intro Γ Ω_l π π_l w hf hEnv hr hl hπ he
      subst hv
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τs', ws, rfl, hAnn, he⟩ := he
      apply LLBC.Moveable.adt rfl
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      have hi' : i < vs.length := by simpa only [he.length_eq] using hi
      have hg := List.getElem?_eq_getElem hi'
      obtain ⟨hr₀, hl₀, hπ₀⟩ := hr.extend_translated (Qi := [.field i]) hl hπ
        (.fieldVariants rfl hg rfl (.base rfl rfl))
        (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
        (by simp [Value.pathToLLBC, hg])
      exact ih _ (List.getElem_mem hi') hf hEnv hr₀ hl₀ hπ₀
        (he.get hi' hi)
  | @adt Ω v T tag cons αs τs vs hv hm ih =>
      intro Γ Ω_l π π_l w hf hEnv hr hl hπ he
      subst hv
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τs', ws, rfl, hAnn, he⟩ := he
      apply LLBC.Moveable.adt rfl
      intro w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      have hi' : i < vs.length := by simpa only [he.length_eq] using hi
      have hg := List.getElem?_eq_getElem hi'
      obtain ⟨hr₀, hl₀, hπ₀⟩ := hr.extend_translated (Qi := [.field i]) hl hπ
        (.fieldAdt rfl hg rfl (.base rfl rfl))
        (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
        (by simp [Value.pathToLLBC, hg])
      exact ih _ (List.getElem_mem hi') hf hEnv hr₀ hl₀ hπ₀
        (he.get hi' hi)
  | mutBorrow hv =>
      intro Γ Ω_l π π_l w hf hEnv hr hl hπ he
      subst hv
      rw [ToLLBC.cases_iff] at he
      obtain ⟨wc, rfl, he⟩ := he
      exact .mutBorrow rfl
  | @deadMutBorrow Ω v α τ_p_0 τ_p τ_c_0 τ_c ov hv hm ih =>
      intro Γ Ω_l π π_l w hf hEnv hr hl hπ he
      subst hv
      cases ov with
      | none =>
          rw [ToLLBC.cases_iff] at he
          obtain ⟨τ, rfl, he⟩ := he
          exact .bot rfl
      | some v₀ =>
          rw [ToLLBC.cases_iff] at he
          obtain ⟨hr₀, hl₀, hπ₀⟩ := hr.extend_translated (Qi := []) hl hπ
            (.deadMutBorrow rfl rfl (.base rfl rfl)) (.base rfl rfl) (by simp [Value.pathToLLBC])
          exact ih v₀ rfl hf hEnv hr₀ hl₀ hπ₀ he
  | cyclicMutBorrow hv =>
      intro Γ Ω_l π π_l w hf hEnv hr hl hπ he
      subst hv
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τ, wc, rfl, hAnn, he⟩ := he
      exact .cyclicMutBorrow rfl
  | shrBorrow hv =>
      intro Γ Ω_l π π_l w hf hEnv hr hl hπ he
      subst hv
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τ, rfl, he⟩ := he
      exact .shrBorrow rfl
  | @deadShrBorrow Ω v α τ₀ τ ov hv hm ih =>
      intro Γ Ω_l π π_l w hf hEnv hr hl hπ he
      subst hv
      cases ov with
      | none =>
          rw [ToLLBC.cases_iff] at he
          obtain ⟨τ, rfl, he⟩ := he
          exact .bot rfl
      | some v₀ =>
          rw [ToLLBC.cases_iff] at he
          obtain ⟨hr₀, hl₀, hπ₀⟩ := hr.extend_translated (Qi := []) hl hπ
            (.deadShrBorrow rfl rfl (.base rfl rfl)) (.base rfl rfl) (by simp [Value.pathToLLBC])
          exact ih v₀ rfl hf hEnv hr₀ hl₀ hπ₀ he
  | box hv =>
      intro Γ Ω_l π π_l w hf hEnv hr hl hπ he
      subst hv
      rw [ToLLBC.cases_iff] at he
      obtain ⟨id_box, wc, rfl, he⟩ := he
      exact .box rfl
  | @bot Ω v ov τ hv hm ih =>
      intro Γ Ω_l π π_l w hf hEnv hr hl hπ he
      subst hv
      cases ov with
      | none =>
          rw [ToLLBC.cases_iff] at he
          obtain ⟨τ, rfl, he⟩ := he
          exact .bot rfl
      | some v₀ =>
          rw [ToLLBC.cases_iff] at he
          obtain ⟨hr₀, hl₀, hπ₀⟩ := hr.extend_translated (Qi := []) hl hπ
            (.bot rfl rfl (.base rfl rfl)) (.base rfl rfl) (by simp [Value.pathToLLBC])
          exact ih v₀ rfl hf hEnv hr₀ hl₀ hπ₀ he
  | fakeMutLoan hv hα hm ih =>
      intro Γ Ω_l π π_l w hf hEnv hr hl hπ he
      subst hv
      rw [ToLLBC.cases_iff] at he
      obtain ⟨hr₀, hl₀, hπ₀⟩ := hr.extend_translated (Qi := []) hl hπ
        (.fakeMutLoan rfl rfl (.base rfl rfl)) (.base rfl rfl) (by simp [Value.pathToLLBC])
      exact ih hf hEnv hr₀ hl₀ hπ₀ he
  | shrLoan hv hα hno hm ih =>
      intro Γ Ω_l π π_l w hf hEnv hr hl hπ he
      subst hv; subst hα
      rw [ToLLBC.cases_iff] at he
      obtain ⟨wc, rfl, he⟩ := he
      have hn := hf.target_noSb hEnv hr
      obtain ⟨hr₀, hl₀, hπ₀⟩ := hr.extend_translated (Qi := [.loan]) hl hπ
        (.shrLoan rfl rfl (.base rfl rfl)) (.shrLoan rfl rfl (.base rfl rfl))
        (by simp [Value.pathToLLBC])
      exact .shrLoan rfl hn (ih hf hEnv hr₀ hl₀ hπ₀ he)
  | @cyclicMutLoan Ω Ω' v vc vis ℓ A α β τ_f τ_p_0 τ_p τ_c_0 τ_c ts π_cut π_b
      hv hα hLoan hcut hb hm ih =>
      intro Γ Ω_l π π_l w hf hEnv hr hl hπ he
      subst hv; subst hα
      have hp : π_cut = π := hf.unique hr hLoan rfl rfl
      subst π_cut
      rw [ToLLBC.cases_iff] at he
      obtain ⟨τ_w, rfl, hAnn⟩ := he
      have hf' := hf.after_cut hLoan hcut
      have hbot : ToLLBC D Δ (.bot none τ_f) (.bot τ_w) := .botNone rfl hAnn rfl
      obtain ⟨π_cut_l, Ω'_l, hπ_cut, hcut_l, hEnv'⟩ := hcut.toLLBC hEnv hbot
      have hpeq : π_cut_l = π_l := Option.some.inj (hπ_cut.symm.trans hπ)
      subst π_cut_l
      obtain ⟨π_b_l, wb, hπ_b, hb_l, hb_rel⟩ := hb.toLLBC hEnv'
      rw [ToLLBC.cases_iff] at hb_rel
      obtain ⟨τ_b, wc, rfl, hAnn_b, hc_rel⟩ := hb_rel
      obtain ⟨hr_c, hl_c, hπ_c⟩ := hb.extend_translated (Qi := [.cycle]) hb_l hπ_b
        (.cyclicMutBorrow rfl rfl (.base rfl rfl))
        (.cyclicMutBorrow rfl rfl (.base rfl rfl)) (by simp [Value.pathToLLBC])
      have hmc := ih hf' hEnv' hr_c hl_c hπ_c hc_rel
      exact .cyclicMutLoan rfl hl hcut_l hb_l hmc

private theorem moveable_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {v : Value}
    (hm : Moveable D Δ Ω v) :
    ∀ {Γ : BC.LftCtx} {Ω_l : LLBC.Env} {π : Path} {π_l : LLBC.Path} {w : LLBC.Value},
      CutFacts D Δ Γ Ω → EnvToLLBC D Δ Ω Ω_l →
      EnvRead Ω π v → LLBC.EnvRead Ω_l π_l w → Ω.pathToLLBC π = some π_l →
      ToLLBC D Δ v w → wrapperSafe D Δ Γ v → LLBC.Moveable Ω_l w := by
  intro Γ Ω_l π π_l w hf hEnv hr hl hπ he
  exact fun _ => moveable_transfer_core hm hf hEnv hr hl hπ he

end BorrowCheck.LLBCA

end

public section

namespace BorrowCheck.LLBCA.OperandSafety

def MoveShape := moveShape
def WrapperSafe := wrapperSafe
def Facts := CutFacts

theorem wrapperSafe_of_wf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v : Value}
    (hD : D.WellFormed) (hw : v.WellFormed D Δ Γ ∅ true)
    (hal : v.AllValidLifetimes Γ) : WrapperSafe D Δ Γ v :=
  safe_of_wf hD hw hal

theorem wrapperSafe_of_shape {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v : Value}
    (h : MoveShape D Δ Γ v) : WrapperSafe D Δ Γ v :=
  safe_of_shape h

theorem write_moveShape {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v out new : Value} {P : PathElems} (hw : Write v P new out)
    (hn : MoveShape D Δ Γ new) (hv : MoveShape D Δ Γ v) : MoveShape D Δ Γ out :=
  write_shape hw hn hv

theorem write_wrapperSafe {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v out new : Value} {P : PathElems} (hw : Write v P new out)
    (hn : MoveShape D Δ Γ new) (hv : WrapperSafe D Δ Γ v) : WrapperSafe D Δ Γ out :=
  write_safe hw hn hv

theorem Facts.intro {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : ∀ {π ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v},
      EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v) → WrapperSafe D Δ Γ v)
    (hf : ∀ {π vis ℓ Α_c τ_f ts},
      EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c none τ_f ts) →
      BC.Forgettable D Δ.toBC Γ ∅ false τ_f →
      ∃ π_b β τ_p_0 τ_p τ_c_0 τ_c v, EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v) ∧
        MoveShape D Δ Γ v)
    (hn : ∀ {π vis ℓ v}, EnvRead Ω π (.shrLoan vis ℓ none v) →
      ∀ {π_b α₀ τ₀ α τ}, ¬ EnvRead Ω π_b (.shrBorrow ℓ α₀ τ₀ α τ))
    (hu : ∀ {π π' ℓ v v'}, EnvRead Ω π v → EnvRead Ω π' v' →
      v.loanId = some ℓ → v'.loanId = some ℓ → π' = π) : Facts D Δ Γ Ω :=
  ⟨hs, hf, hn, hu⟩

theorem Facts.cmb_safe {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Facts D Δ Γ Ω) {π ℓ β τ_p τ_c v}
    (hr : EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v)) : WrapperSafe D Δ Γ v :=
  h.safeCmb hr

theorem Facts.cml_shape {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Facts D Δ Γ Ω) {π vis ℓ τ_f ts}
    (hr : EnvRead Ω π (.cyclicMutLoan vis ℓ Α_c none τ_f ts))
    (hf : BC.Forgettable D Δ.toBC Γ ∅ false τ_f) :
    ∃ π_b β τ_p_0 τ_p τ_c_0 τ_c v, EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v) ∧
      MoveShape D Δ Γ v :=
  h.forgottenCml hr hf

theorem Facts.no_sharedBorrow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Facts D Δ Γ Ω) {π vis ℓ v}
    (hr : EnvRead Ω π (.shrLoan vis ℓ none v)) {π_b α₀ τ₀ α τ} :
    ¬ EnvRead Ω π_b (.shrBorrow ℓ α₀ τ₀ α τ) :=
  h.noSb hr

theorem Facts.loan_unique {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Facts D Δ Γ Ω) {π π' ℓ v v'} (hr : EnvRead Ω π v) (hr' : EnvRead Ω π' v')
    (hi : v.loanId = some ℓ) (hi' : v'.loanId = some ℓ) : π' = π :=
  h.unique hr hr' hi hi'

theorem moveable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {Ω_l : LLBC.Env} {π : Path} {π_l : LLBC.Path} {v : Value} {w : LLBC.Value}
    (hm : Moveable D Δ Ω v) (hf : Facts D Δ Γ Ω) (hEnv : EnvToLLBC D Δ Ω Ω_l)
    (hr : EnvRead Ω π v) (hl : LLBC.EnvRead Ω_l π_l w)
    (hπ : Ω.pathToLLBC π = some π_l) (he : ToLLBC D Δ v w)
    (hs : WrapperSafe D Δ Γ v) : LLBC.Moveable Ω_l w :=
  moveable_transfer hm hf hEnv hr hl hπ he hs

theorem write_loan_origin {v out : Value} {P : PathElems} {τ : BC.Ty} {ℓ : LoanId}
    (hw : Write v P (.bot none τ) out) (hi : out.loanId = some ℓ) : v.loanId = some ℓ :=
  write_loanId_origin hw hi

theorem write_sharedLoan_origin {v body : Value} {P : PathElems} {τ : BC.Ty}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    (hw : Write v P (.bot none τ) (.shrLoan vis ℓ α body)) :
    ∃ v₀, v = .shrLoan vis ℓ α v₀ :=
  write_shrLoan_origin hw

theorem write_cyclicBorrow_origin {v body : Value} {P : PathElems} {τ : BC.Ty}
    {ℓ : LoanId} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
    (hw : Write v P (.bot none τ) (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c body)) :
    ∃ v₀ Q, v = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v₀ ∧ Write v₀ Q (.bot none τ) body :=
  write_cmb_origin hw

theorem write_sharedBorrow_false {v : Value} {Q : PathElems} {τ_b : BC.Ty}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ τ : BC.Ty} {α : Option Lifetime}
    (hw : Write v Q (.bot none τ_b) (.shrBorrow ℓ α₀ τ₀ α τ)) : False := by
  have he := write_leaf_eq hw rfl
  cases he

theorem write_cyclicLoan_false {v : Value} {Q : PathElems} {τ_b : BC.Ty}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {τ_f : BC.Ty} {ts : List BC.Ty}
    (hw : Write v Q (.bot none τ_b) (.cyclicMutLoan vis ℓ Α_c α τ_f ts)) : False := by
  have he := write_leaf_eq hw rfl
  cases he

theorem read_bottom {τ : BC.Ty} {P : PathElems} {v : Value}
    (hr : Read (.bot none τ) P v) : P = [] ∧ v = .bot none τ :=
  source_read_leaf hr rfl

theorem moveShape_bottom {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} (τ : BC.Ty) :
    MoveShape D Δ Γ (.bot none τ) := by
  simp [MoveShape, moveShape]

def Mutable (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (v : Value) : Prop :=
  wrapperSafe D Δ Γ v ∧
    match v with
    | .box u | .mutBorrow _ _ _ _ _ u | .fakeMutLoan _ u | .bot (some u) _
    | .deadMutBorrow _ _ _ _ _ (some u) | .deadShrBorrow _ _ _ (some u)
    | .ifThenElse _ _ u _ _ =>
        Mutable D Δ Γ u
    | .activatedResBorrow _ _ _ _ u | .activatedResLoan _ _ _ _ _ u =>
        Mutable D Δ Γ u
    | .resLoan _ _ _ _ _ u _ _ _ _ _ => Mutable D Δ Γ u
    | .tuple vs | .adt _ _ _ _ _ vs | .variants _ _ _ vs _ => ∀ u ∈ vs, Mutable D Δ Γ u
    | _ => True
termination_by sizeOf v

theorem Mutable.wrapper {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v : Value}
    (h : Mutable D Δ Γ v) : WrapperSafe D Δ Γ v := by
  rw [Mutable.eq_def] at h
  exact h.1

theorem Mutable.cyclicMutLoan {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (vis : Bool) (ℓ : LoanId) (α : Option Lifetime) (τ : BC.Ty) (ts : List BC.Ty) :
    Mutable D Δ Γ (.cyclicMutLoan vis ℓ Α_c α τ ts) := by
  rw [Mutable.eq_def]
  simp [wrapperSafe]

theorem Mutable.box {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v : Value}
    (h : Mutable D Δ Γ v) : Mutable D Δ Γ (.box v) := by
  rw [Mutable.eq_def]
  simpa only [wrapperSafe, true_and] using h

theorem Mutable.box_inner {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v : Value}
    (h : Mutable D Δ Γ (.box v)) : Mutable D Δ Γ v := by
  rw [Mutable.eq_def] at h
  simpa only [wrapperSafe, true_and] using h

theorem MoveShape.cyclicMutLoan_iff {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {τ : BC.Ty} {ts : List BC.Ty} :
    MoveShape D Δ Γ (.cyclicMutLoan vis ℓ Α_c α τ ts) ↔
      α = none ∧ BC.Forgettable D Δ.toBC Γ ∅ false τ := by
  simp only [MoveShape, moveShape]

theorem MoveShape.not_mutLoan {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ : BC.Ty} {ts : List BC.Ty} :
    ¬ MoveShape D Δ Γ (.mutLoan vis ℓ α₀ α τ ts) := by
  simp only [MoveShape, moveShape, not_false_eq_true]

theorem MoveShape.shrLoan_none {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {v : Value}
    (h : MoveShape D Δ Γ (.shrLoan vis ℓ α v)) : α = none := by
  simp only [MoveShape, moveShape] at h
  exact h.1

theorem Mutable.cyclicMutBorrow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (ℓ : LoanId) (α : Option Lifetime) (τ_p_0 τ_p τ_c_0 τ_c : BC.Ty) (v : Value) :
    Mutable D Δ Γ (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v) := by
  rw [Mutable.eq_def]
  simp [wrapperSafe]

theorem Mutable.botSome {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v : Value} {τ : BC.Ty} (hshape : MoveShape D Δ Γ v) (hmut : Mutable D Δ Γ v) :
    Mutable D Δ Γ (.bot (some v) τ) := by
  rw [Mutable.eq_def]
  simpa only [wrapperSafe, MoveShape] using And.intro hshape hmut

theorem Mutable.botSome_shape {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v : Value} {τ : BC.Ty} (h : Mutable D Δ Γ (.bot (some v) τ)) :
    MoveShape D Δ Γ v := by
  have hs := h.wrapper
  simpa only [WrapperSafe, wrapperSafe, MoveShape] using hs

theorem Mutable.of_wf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v : Value}
    (hD : D.WellFormed) (hw : v.WellFormed D Δ Γ ∅ true)
    (hal : v.AllValidLifetimes Γ) : Mutable D Δ Γ v := by
  rw [Mutable.eq_def]
  refine ⟨safe_of_wf hD hw hal, ?_⟩
  cases v with
  | ifThenElse s b v τ_i_0 τ => exact Mutable.of_wf hD hw.1 hal.1
  | lit tag lv => trivial
  | var a v => trivial
  | tuple vs =>
      intro u hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      exact Mutable.of_wf hD (Values.WellFormed.get hw i hi)
        (Values.AllValidLifetimes.get hal i hi)
  | mutLoan vis ℓ α₀ α τ ts => trivial
  | mutBorrow ℓ α₀ α τ_0 τ v =>
      exact Mutable.of_wf hD (by simpa only [BC.LftSet.filterLe_empty] using hw.2.2.2.1) hal.2.2.2.2
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov =>
      cases ov with
      | none => trivial
      | some v => exact Mutable.of_wf hD hw.2.2.2.2.2.2.2.2.2 hal.2.2.2.2.2
  | cyclicMutLoan vis ℓ Α_c α τ ts => trivial
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v => trivial
  | resBorrow | cyclicResBorrow | cyclicResLoan | fnPtr => trivial
  | resLoan res ℓ a₀ a p c vis b₀ b f ts =>
      exact Mutable.of_wf hD (by simpa only [BC.LftSet.filterLe_empty] using hw.2.2.2.1)
        hal.2.2.2.2.1
  | activatedResBorrow α p β f v => exact Mutable.of_wf hD hw.2.1 hal.2.2.1
  | activatedResLoan α p c β f v => exact Mutable.of_wf hD hw.2.2.1 hal.2.2.1
  | virtualMutLoan α₀ α v τ ts => trivial
  | fakeMutLoan α v => exact Mutable.of_wf hD hw hal.2
  | shrLoan vis ℓ α v => trivial
  | shrBorrow ℓ α₀ τ₀ α τ => trivial
  | deadShrBorrow α τ₀ τ ov =>
      cases ov with
      | none => trivial
      | some v => exact Mutable.of_wf hD hw.2.2.2.2.2.2 hal.2.2.2
  | box v => exact Mutable.of_wf hD hw hal
  | adt T tag cons αs τs vs =>
      intro u hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      exact Mutable.of_wf hD (Values.WellFormed.get hw.2.1 i hi)
        (hal.read (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
  | variants T tag τs vs V =>
      intro u hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      exact Mutable.of_wf hD (Values.WellFormed.get hw.2.2 i hi)
        (hal.read (.fieldVariants rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
  | bot ov τ =>
      cases ov with
      | none => trivial
      | some v => exact Mutable.of_wf hD hw.2.2.1 hal
termination_by sizeOf v

theorem Mutable.bot {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} (τ : BC.Ty) :
    Mutable D Δ Γ (.bot none τ) := by
  simp [Mutable, wrapperSafe]

theorem Mutable.write {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v out new : Value} {P : PathElems}
    (hw : Write v P new out) (hn : MoveShape D Δ Γ new)
    (hnew : Mutable D Δ Γ new) (hv : Mutable D Δ Γ v) : Mutable D Δ Γ out := by
  induction hw with
  | ifThenElse he hP hout hw ih =>
      subst he; subst hout
      rw [Mutable.eq_def] at hv ⊢
      exact ⟨by simp [wrapperSafe], ih hn hnew hv.2⟩
  | base hP hout => subst hout; exact hnew
  | var he hP hout hw ih =>
      subst he; subst hout
      rw [Mutable.eq_def]
      exact ⟨write_safe (.var rfl hP rfl hw) hn hv.wrapper, trivial⟩
  | derefBox he hP hout hw ih =>
      subst he; subst hout
      rw [Mutable.eq_def] at hv ⊢
      exact ⟨by simp [wrapperSafe], ih hn hnew hv.2⟩
  | derefMutBorrow he hP hout hw ih =>
      subst he; subst hout
      rw [Mutable.eq_def] at hv ⊢
      exact ⟨by simp [wrapperSafe], ih hn hnew hv.2⟩
  | cyclicMutBorrow he hP hout hw ih =>
      subst he; subst hout
      simp [Mutable, wrapperSafe]
  | virtualMutLoan he hP hout hw ih =>
      subst he; subst hout
      simp [Mutable, wrapperSafe]
  | fakeMutLoan he hP hout hw ih =>
      subst he; subst hout
      have hs := write_safe (.fakeMutLoan rfl hP rfl hw) hn hv.wrapper
      rw [Mutable.eq_def] at hv ⊢
      exact ⟨hs, ih hn hnew hv.2⟩
  | activatedResBorrow he hP hout hw ih =>
      subst he; subst hout
      have hs := write_safe (.activatedResBorrow rfl hP rfl hw) hn hv.wrapper
      rw [Mutable.eq_def] at hv ⊢
      exact ⟨hs, ih hn hnew hv.2⟩
  | activatedResLoan he hP hout hw ih =>
      subst he; subst hout
      have hs := write_safe (.activatedResLoan rfl hP rfl hw) hn hv.wrapper
      rw [Mutable.eq_def] at hv ⊢
      exact ⟨hs, ih hn hnew hv.2⟩
  | resLoan he hP hout hw ih =>
      subst he; subst hout
      rw [Mutable.eq_def] at hv ⊢
      exact ⟨by simp [wrapperSafe], ih hn hnew hv.2⟩
  | cyclicResLoan he hP hout hw ih =>
      subst hout
      simp [Mutable, wrapperSafe]
  | bot he hP hout hw ih =>
      subst he; subst hout
      have hs := write_safe (.bot rfl hP rfl hw) hn hv.wrapper
      rw [Mutable.eq_def] at hv ⊢
      exact ⟨hs, ih hn hnew hv.2⟩
  | deadMutBorrow he hP hout hw ih =>
      subst he; subst hout
      have hs := write_safe (.deadMutBorrow rfl hP rfl hw) hn hv.wrapper
      rw [Mutable.eq_def] at hv ⊢
      exact ⟨hs, ih hn hnew hv.2⟩
  | deadShrBorrow he hP hout hw ih =>
      subst he; subst hout
      have hs := write_safe (.deadShrBorrow rfl hP rfl hw) hn hv.wrapper
      rw [Mutable.eq_def] at hv ⊢
      exact ⟨hs, ih hn hnew hv.2⟩
  | shrLoan he hP hout hw ih =>
      subst he; subst hout
      rw [Mutable.eq_def]
      exact ⟨write_safe (.shrLoan rfl hP rfl hw) hn hv.wrapper, trivial⟩
  | fieldTuple he hg hP hout hw ih =>
      subst he; subst hout
      have hs := write_safe (.fieldTuple rfl hg hP rfl hw) hn hv.wrapper
      rw [Mutable.eq_def] at hv ⊢
      refine ⟨hs, ?_⟩
      intro u hm
      rcases List.mem_or_eq_of_mem_set hm with hm | rfl
      · exact hv.2 u hm
      · exact ih hn hnew (hv.2 _ (List.mem_of_getElem? hg))
  | fieldAdt he hg hP hout hw ih =>
      subst he; subst hout
      have hs := write_safe (.fieldAdt rfl hg hP rfl hw) hn hv.wrapper
      rw [Mutable.eq_def] at hv ⊢
      refine ⟨hs, ?_⟩
      intro u hm
      rcases List.mem_or_eq_of_mem_set hm with hm | rfl
      · exact hv.2 u hm
      · exact ih hn hnew (hv.2 _ (List.mem_of_getElem? hg))
  | fieldVariants he hg hP hout hw ih =>
      subst he; subst hout
      have hs := write_safe (.fieldVariants rfl hg hP rfl hw) hn hv.wrapper
      rw [Mutable.eq_def] at hv ⊢
      refine ⟨hs, ?_⟩
      intro u hm
      rcases List.mem_or_eq_of_mem_set hm with hm | rfl
      · exact hv.2 u hm
      · exact ih hn hnew (hv.2 _ (List.mem_of_getElem? hg))

structure MutableEnv (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop where
  root : ∀ {i v}, Ω.lookup i = some v → Mutable D Δ Γ v
  cmb : ∀ {π ℓ Α_c β τ_p τ_c v},
    EnvRead Ω π (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v) → Mutable D Δ Γ v
  crl : ∀ {π vis ℓ Α_c β₀ β τ_f τs v},
    EnvRead Ω π (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v) → Mutable D Δ Γ v

theorem Mutable.placeEval {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {π π' : Path} {v v' : Value} {P : Projs} {k : Capa}
    (hEnv : MutableEnv D Δ Γ Ω) (hp : PlaceEval Γ Ω π v P k v' π') :
    k = .mut → Mutable D Δ Γ v → Mutable D Δ Γ v' := by
  induction hp with
  | ifThenElse hv hp ih =>
      intro hk hm
      subst hv
      rw [Mutable.eq_def] at hm
      exact ih hk hm.2
  | base hP hv =>
      intro hk hm
      subst hv
      exact hm
  | derefBox hv hP hp ih =>
      intro hk hm
      subst hv
      rw [Mutable.eq_def] at hm
      exact ih hk hm.2
  | derefMutBorrow hv hP hcap hp ih =>
      intro hk hm
      subst hv
      rw [Mutable.eq_def] at hm
      exact ih hk hm.2
  | derefMutBorrowDerefCapa hv hP hcap hle hp ih =>
      intro hk hm
      subst hk
      cases hcap
  | derefShrBorrow hv hr hcap hp ih =>
      intro hk hm
      subst hk
      simp at hcap
  | enterSharedLoan hv hcap hp ih =>
      intro hk hm
      exact (hcap hk).elim
  | enterVirtualMutLoan hv hcap hp ih =>
      intro hk hm
      subst hk
      simp at hcap
  | enterFakeMutLoan hv hp ih =>
      intro hk hm
      subst hv
      rw [Mutable.eq_def] at hm
      exact ih hk hm.2
  | enterActivatedResBorrow hv hp ih | enterActivatedResLoan hv hp ih =>
      intro hk hm
      subst hv
      rw [Mutable.eq_def] at hm
      exact ih hk hm.2
  | enterReservedLoan hv hcap hp ih =>
      intro hk hm
      subst hv
      rw [Mutable.eq_def] at hm
      exact ih hk hm.2
  | cyclicResBorrow hv hP hcap hr hp ih =>
      intro hk hm
      exact ih hk (hEnv.crl hr)
  | cyclicMutLoan hv hr hp ih =>
      intro hk hm
      exact ih hk (hEnv.cmb hr)
  | enterVirtualBottom hv hp ih =>
      intro hk hm
      subst hv
      rw [Mutable.eq_def] at hm
      exact ih hk hm.2
  | enterDeadMutBorrow hv hp ih =>
      intro hk hm
      subst hv
      rw [Mutable.eq_def] at hm
      exact ih hk hm.2
  | enterDeadShrBorrow hv hp ih =>
      intro hk hm
      subst hv
      rw [Mutable.eq_def] at hm
      exact ih hk hm.2
  | fieldTuple hv hg hP hp ih =>
      intro hk hm
      subst hv
      rw [Mutable.eq_def] at hm
      exact ih hk (hm.2 _ (List.mem_of_getElem? hg))
  | fieldAdt hv hg hP hp ih =>
      intro hk hm
      subst hv
      rw [Mutable.eq_def] at hm
      exact ih hk (hm.2 _ (List.mem_of_getElem? hg))
  | fieldVariants hv hg hP hp ih =>
      intro hk hm
      subst hv
      rw [Mutable.eq_def] at hm
      exact ih hk (hm.2 _ (List.mem_of_getElem? hg))

theorem MutableEnv.place {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {p : BC.Place} {π : Path} {v : Value}
    (h : MutableEnv D Δ Γ Ω) (hp : Place Γ Ω p .mut v π) : Mutable D Δ Γ v := by
  cases hp with
  | base hfind hl hp => exact Mutable.placeEval h hp rfl (h.root hl)

def Copied : Value → Prop
  | .ifThenElse _ _ v _ _ => Copied v
  | .lit .. | .shrBorrow .. | .fnPtr .. => True
  | .var _ v => Copied v
  | .tuple vs | .adt _ _ _ _ _ vs | .variants _ _ _ vs _ => ∀ v ∈ vs, Copied v
  | _ => False
termination_by v => sizeOf v

theorem copied_of_copy {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v v' : Value} (h : Copy D Δ Γ v v') : Copied v' := by
  induction h with
  | literalValue hv hv' => subst hv'; simp [Copied]
  | symbolicElim hv hv' hc ih => subst hv'; simp [Copied]
  | ifThenElseSkip hv hc ih => exact ih
  | ifThenElse hv hv' hc hcompat hvalid ih =>
      subst hv'
      simpa only [Copied] using ih
  | lit hv hv' => subst hv'; simp [Copied]
  | fnPtr hv hv' => subst hv'; simp [Copied]
  | var hv hv' hc h ih => subst hv'; simpa only [Copied] using ih
  | shrBorrow hv hv' hs hl => subst hv'; simp [Copied]
  | @tuple v v' vs vs' hv hv' hlen hc ih =>
      subst hv'
      simp only [Copied]
      intro u hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      exact ih i (by omega)
  | @adt v v' T T_d n cons cons' αs? αs'? τs τs' vs vs' hv hv' hlen hc _ _ _ _ _ ih =>
      subst hv'
      simp only [Copied]
      intro u hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      exact ih i (by omega)
  | adtVariants hv hv' hlen hc _ _ _ _ _ _ _ _ _ ih =>
      subst hv'
      simp only [Copied]
      intro u hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      exact ih i (by omega)
  | variantsSkip hv h ih => exact ih
  | shrLoan hv h ih => exact ih
  | virtualMutLoanSkip hv h ih => exact ih
  | fakeMutLoanSkip hv h ih => exact ih
  | deadMutBorrowSkip hv h ih => exact ih
  | deadShrBorrowSkip hv h ih => exact ih
  | botSkip hv h ih => exact ih
  | activatedResBorrowSkip hv h ih | activatedResLoanSkip hv h ih => exact ih

theorem Copied.read {v u : Value} {P : PathElems} (h : Copied v) (hr : Read v P u) : Copied u := by
  induction hr with
  | ifThenElse hv hp hr ih =>
      subst hv
      simp only [Copied] at h
      exact ih h
  | base hp hv => subst hv; exact h
  | var hv hp hr ih =>
      subst hv
      simp only [Copied] at h
      exact ih h
  | derefBox hv hp hr ih => subst hv; simp [Copied] at h
  | derefMutBorrow hv hp hr ih => subst hv; simp [Copied] at h
  | cyclicMutBorrow hv hp hr ih => subst hv; simp [Copied] at h
  | virtualMutLoan hv hp hr ih => subst hv; simp [Copied] at h
  | fakeMutLoan hv hp hr ih => subst hv; simp [Copied] at h
  | activatedResBorrow hv hp hr ih | activatedResLoan hv hp hr ih
  | resLoan hv hp hr ih | cyclicResLoan hv hp hr ih => subst hv; simp [Copied] at h
  | bot hv hp hr ih => subst hv; simp [Copied] at h
  | deadMutBorrow hv hp hr ih => subst hv; simp [Copied] at h
  | deadShrBorrow hv hp hr ih => subst hv; simp [Copied] at h
  | shrLoan hv hp hr ih => subst hv; simp [Copied] at h
  | fieldTuple hv hg hp hr ih =>
      subst hv
      simp only [Copied] at h
      exact ih (h _ (List.mem_of_getElem? hg))
  | fieldAdt hv hg hp hr ih =>
      subst hv
      simp only [Copied] at h
      exact ih (h _ (List.mem_of_getElem? hg))
  | fieldVariants hv hg hp hr ih =>
      subst hv
      simp only [Copied] at h
      exact ih (h _ (List.mem_of_getElem? hg))

theorem Copied.loanId {v : Value} (h : Copied v) : v.loanId = none := by
  cases v with
  | ifThenElse => rfl
  | lit tag lv => rfl
  | var a v => rfl
  | tuple vs => rfl
  | mutLoan vis ℓ α₀ α τ ts => simp [Copied] at h
  | mutBorrow ℓ α₀ α τ_0 τ v => rfl
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c => rfl
  | cyclicMutLoan vis ℓ Α_c α τ ts => simp [Copied] at h
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v => rfl
  | virtualMutLoan α₀ α v τ ts => rfl
  | fakeMutLoan α v => rfl
  | shrLoan vis ℓ α v => simp [Copied] at h
  | shrBorrow ℓ α₀ τ₀ α τ => rfl
  | deadShrBorrow α τ₀ τ => rfl
  | box v => rfl
  | adt T tag cons αs τs vs => rfl
  | variants T tag τs vs V => rfl
  | bot ov τ => rfl
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan =>
      simp [Copied] at h
  | fnPtr => rfl

theorem Copied.no_cmb {v body : Value} {P : PathElems}
    {ℓ : LoanId} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
    (h : Copied v) (hr : Read v P (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c body)) : False := by
  have hc := h.read hr
  simp [Copied] at hc

theorem Copied.mutBorrowId {v : Value} (h : Copied v) : v.mutBorrowId = none := by
  cases v with
  | ifThenElse => rfl
  | mutBorrow ℓ α₀ α τ_0 τ v | cyclicMutBorrow ℓ Α_c α tp₀ tp tc₀ tc v =>
      simp [Copied] at h
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan =>
      simp [Copied] at h
  | lit tag lv | var a v | tuple vs | mutLoan vis ℓ α₀ α τ ts
  | deadMutBorrow α tp tc ov | cyclicMutLoan vis ℓ Α_c α τ ts
  | virtualMutLoan α₀ α v τ ts | fakeMutLoan α v | shrLoan vis ℓ α v
  | shrBorrow ℓ α₀ τ₀ α τ | deadShrBorrow α τ ov | box v
  | adt T tag cons αs ts vs | bot ov τ | fnPtr | variants => rfl

theorem Copied.shape {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v : Value}
    (h : Copied v) : MoveShape D Δ Γ v := by
  cases v with
  | ifThenElse s b v τ_i_0 alt =>
      simp only [Copied] at h
      simpa only [MoveShape, moveShape] using
        (Copied.shape (D := D) (Δ := Δ) (Γ := Γ) h)
  | lit tag lv => simp [MoveShape, moveShape]
  | var a v =>
      simp only [Copied] at h
      simpa only [MoveShape, moveShape] using (Copied.shape (D := D) (Δ := Δ) (Γ := Γ) h)
  | tuple vs =>
      simp only [Copied] at h
      simp only [MoveShape, moveShape]
      intro u hu
      exact Copied.shape (h u hu)
  | mutLoan vis ℓ α₀ α τ ts => simp [Copied] at h
  | mutBorrow ℓ α₀ α τ_0 τ v => simp [Copied] at h
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c => simp [Copied] at h
  | cyclicMutLoan vis ℓ Α_c α τ ts => simp [Copied] at h
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v => simp [Copied] at h
  | virtualMutLoan α₀ α v τ ts => simp [Copied] at h
  | fakeMutLoan α v => simp [Copied] at h
  | shrLoan vis ℓ α v => simp [Copied] at h
  | shrBorrow ℓ α₀ τ₀ α τ => simp [MoveShape, moveShape]
  | deadShrBorrow α τ₀ τ => simp [Copied] at h
  | box v => simp [Copied] at h
  | adt T tag cons αs τs vs =>
      simp only [Copied] at h
      simp only [MoveShape, moveShape]
      intro u hu
      exact Copied.shape (h u hu)
  | variants T tag τs vs V =>
      simp only [Copied] at h
      simp only [MoveShape, moveShape]
      intro u hu
      exact Copied.shape (h u hu)
  | bot ov τ => simp [Copied] at h
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan =>
      simp [Copied] at h
  | fnPtr => simp only [MoveShape, moveShape]
termination_by sizeOf v

theorem Copied.mutable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v : Value}
    (h : Copied v) : Mutable D Δ Γ v := by
  rw [Mutable.eq_def]
  refine ⟨safe_of_shape h.shape, ?_⟩
  cases v with
  | ifThenElse s b v τ_i_0 τ =>
      simp only [Copied] at h
      exact Copied.mutable h
  | lit tag lv => trivial
  | var a v => trivial
  | tuple vs =>
      simp only [Copied] at h
      intro u hm
      exact Copied.mutable (h u hm)
  | mutLoan vis ℓ α₀ α τ ts => trivial
  | mutBorrow ℓ α₀ α τ_0 τ v => simp [Copied] at h
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c => simp [Copied] at h
  | cyclicMutLoan vis ℓ Α_c α τ ts => trivial
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v => trivial
  | virtualMutLoan α₀ α v τ ts => trivial
  | fakeMutLoan α v => simp [Copied] at h
  | shrLoan vis ℓ α v => trivial
  | shrBorrow ℓ α₀ τ₀ α τ => trivial
  | deadShrBorrow α τ₀ τ => simp [Copied] at h
  | box v => simp [Copied] at h
  | adt T tag cons αs τs vs =>
      simp only [Copied] at h
      intro u hm
      exact Copied.mutable (h u hm)
  | variants T tag τs vs V =>
      simp only [Copied] at h
      intro u hm
      exact Copied.mutable (h u hm)
  | bot ov τ => simp [Copied] at h
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan =>
      simp [Copied] at h
  | fnPtr => trivial
termination_by sizeOf v

theorem copied_lit (lv : Literal) : Copied (.lit none lv) := by simp [Copied]

theorem copied_shrBorrow (ℓ : LoanId) (α₀ : Lifetime) (τ₀ : BC.Ty)
    (α : Option Lifetime) (τ : BC.Ty) : Copied (.shrBorrow ℓ α₀ τ₀ α τ) := by
  simp [Copied]

theorem read_leaf_self {v u : Value} {P : PathElems}
    (hl : ∀ e, v.childAt e = none) (hr : Read v P u) : P = [] ∧ u = v := by
  cases P with
  | nil => exact ⟨rfl, hr.det (.base rfl rfl)⟩
  | cons e Q =>
      obtain ⟨c, hg, hq⟩ := Read.cons_iff.mp hr
      rw [hl] at hg
      cases hg

theorem copied_borrow_origin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v v' : Value} (hc : Copy D Δ Γ v v') :
    ∀ {Q ℓ α₀ τ₀ α τ}, Read v' Q (.shrBorrow ℓ α₀ τ₀ α τ) →
      ∃ R β₀ σ₀ β σ, Read v R (.shrBorrow ℓ β₀ σ₀ β σ) := by
  induction hc with
  | lit hv hv' | literalValue hv hv' | symbolicElim hv hv' | fnPtr hv hv' =>
      intro Q ℓ α₀ τ₀ α τ hr
      subst hv'
      have he := (read_leaf_self (by intro e; simp [Value.childAt]) hr).2
      cases he
  | ifThenElseSkip hv hc ih =>
      intro Q ℓ α₀ τ₀ α τ hr
      subst hv
      obtain ⟨R, β₀, σ₀, β, σ, hb⟩ := ih hr
      exact ⟨.ifThenElse :: R, β₀, σ₀, β, σ, .ifThenElse rfl rfl hb⟩
  | ifThenElse hv hv' hc hcompat hvalid ih =>
      intro Q ℓ α₀ τ₀ α τ hr
      subst hv; subst hv'
      obtain ⟨S, hQ, hi⟩ := hr.ifThenElse_payload (by intro he; cases he)
      obtain ⟨R, β₀, σ₀, β, σ, hb⟩ := ih hi
      exact ⟨.ifThenElse :: R, β₀, σ₀, β, σ, .ifThenElse rfl rfl hb⟩
  | var hv hv' hcopy hc ih =>
      intro Q ℓ α₀ τ₀ α τ hr
      subst hv; subst hv'
      cases Q with
      | nil =>
          have he := hr.det (.base rfl rfl)
          cases he
      | cons e Q =>
          obtain ⟨u, hg, hu⟩ := Read.cons_iff.mp hr
          cases e with
          | deref => simp [Value.childAt] at hg
          | loan => simp [Value.childAt] at hg
          | bot => simp [Value.childAt] at hg
          | var =>
              simp only [Value.childAt, Option.some.injEq] at hg
              subst u
              obtain ⟨R, β₀, σ₀, β, σ, hb⟩ := ih hu
              exact ⟨.var :: R, β₀, σ₀, β, σ, .var rfl rfl hb⟩
          | cycle => simp [Value.childAt] at hg
          | field i => simp [Value.childAt] at hg
          | ifThenElse => simp [Value.childAt] at hg
  | @shrBorrow v v' ℓ α₀ β α τ₀ τ τ' hv hv' hsub hle =>
      intro Q ℓ' α₀' τ₀' α' τ'' hr
      subst hv; subst hv'
      have he := (read_leaf_self (by intro e; simp [Value.childAt]) hr).2
      injection he with hℓ ha₀ ht₀ ha ht
      subst ℓ'
      exact ⟨[], α₀, τ₀, α, τ, .base rfl rfl⟩
  | @tuple v v' vs vs' hv hv' hlen hc ih =>
      intro Q ℓ α₀ τ₀ α τ hr
      subst hv; subst hv'
      cases Q with
      | nil =>
          have he := hr.det (.base rfl rfl)
          cases he
      | cons e Q =>
          obtain ⟨u, hg, hu⟩ := Read.cons_iff.mp hr
          cases e with
          | deref => simp [Value.childAt] at hg
          | loan => simp [Value.childAt] at hg
          | bot => simp [Value.childAt] at hg
          | var => simp [Value.childAt] at hg
          | cycle => simp [Value.childAt] at hg
          | ifThenElse => simp [Value.childAt] at hg
          | field i =>
              simp only [Value.childAt] at hg
              obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hg
              subst u
              have hiv : i < vs.length := by omega
              obtain ⟨R, β₀, σ₀, β, σ, hb⟩ := ih i hiv hu
              exact ⟨.field i :: R, β₀, σ₀, β, σ,
                .fieldTuple rfl (List.getElem?_eq_getElem hiv) rfl hb⟩
  | @adt v v' T T_d n cons cons' αs? αs'? τs τs' vs vs' hv hv' hlen hc _ _ _ _ _ ih =>
      intro Q ℓ α₀ τ₀ α τ hr
      subst hv; subst hv'
      cases Q with
      | nil =>
          have he := hr.det (.base rfl rfl)
          cases he
      | cons e Q =>
          obtain ⟨u, hg, hu⟩ := Read.cons_iff.mp hr
          cases e with
          | deref => simp [Value.childAt] at hg
          | loan => simp [Value.childAt] at hg
          | bot => simp [Value.childAt] at hg
          | var => simp [Value.childAt] at hg
          | cycle => simp [Value.childAt] at hg
          | ifThenElse => simp [Value.childAt] at hg
          | field i =>
              simp only [Value.childAt] at hg
              obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hg
              subst u
              have hiv : i < vs.length := by omega
              obtain ⟨R, β₀, σ₀, β, σ, hb⟩ := ih i hiv hu
              exact ⟨.field i :: R, β₀, σ₀, β, σ,
                .fieldAdt rfl (List.getElem?_eq_getElem hiv) rfl hb⟩
  | @adtVariants v v' T T_d n cons αs? τs τs' vs vs' V' σ hv hv' hlen hc _ _ _ _ _ _ _ _ _ ih =>
      intro Q ℓ α₀ τ₀ α τ hr
      subst hv; subst hv'
      cases Q with
      | nil =>
          have he := hr.det (.base rfl rfl)
          cases he
      | cons e Q =>
          obtain ⟨u, hg, hu⟩ := Read.cons_iff.mp hr
          cases e with
          | deref => simp [Value.childAt] at hg
          | loan => simp [Value.childAt] at hg
          | bot => simp [Value.childAt] at hg
          | var => simp [Value.childAt] at hg
          | cycle => simp [Value.childAt] at hg
          | ifThenElse => simp [Value.childAt] at hg
          | field i =>
              simp only [Value.childAt] at hg
              obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hg
              subst u
              have hiv : i < vs.length := by omega
              obtain ⟨R, β₀, σ₀, β, σ, hb⟩ := ih i hiv hu
              exact ⟨.field i :: R, β₀, σ₀, β, σ,
                .fieldAdt rfl (List.getElem?_eq_getElem hiv) rfl hb⟩
  | @variantsSkip v v' T n τs vs V hv hc ih =>
      intro Q ℓ α₀ τ₀ α τ hr
      subst hv
      obtain ⟨R, β₀, σ₀, β, σ, hb⟩ := ih hr
      cases R with
      | nil =>
          have he := hb.det (.base rfl rfl)
          cases he
      | cons e R =>
          obtain ⟨u, hg, hu⟩ := Read.cons_iff.mp hb
          have hchild : (Value.variants T n τs vs V).childAt e =
              (Value.adt T n true none τs vs).childAt e := by
            cases e with
            | deref => rfl
            | loan => rfl
            | bot => rfl
            | var => rfl
            | cycle => rfl
            | ifThenElse => rfl
            | field i => rfl
          exact ⟨e :: R, β₀, σ₀, β, σ, Read.cons_iff.mpr ⟨u, hchild.trans hg, hu⟩⟩
  | shrLoan hv hc ih =>
      intro Q ℓ α₀ τ₀ α τ hr
      subst hv
      obtain ⟨R, β₀, σ₀, β, σ, hb⟩ := ih hr
      exact ⟨.loan :: R, β₀, σ₀, β, σ, .shrLoan rfl rfl hb⟩
  | virtualMutLoanSkip hv hc ih =>
      intro Q ℓ α₀ τ₀ α τ hr
      subst hv
      obtain ⟨R, β₀, σ₀, β, σ, hb⟩ := ih hr
      exact ⟨.loan :: R, β₀, σ₀, β, σ, .virtualMutLoan rfl rfl hb⟩
  | fakeMutLoanSkip hv hc ih =>
      intro Q ℓ α₀ τ₀ α τ hr
      subst hv
      obtain ⟨R, β₀, σ₀, β, σ, hb⟩ := ih hr
      exact ⟨.loan :: R, β₀, σ₀, β, σ, .fakeMutLoan rfl rfl hb⟩
  | activatedResBorrowSkip hv hc ih =>
      intro Q ℓ α₀ τ₀ α τ hr
      subst hv
      obtain ⟨R, β₀, σ₀, β, σ, hb⟩ := ih hr
      exact ⟨.loan :: R, β₀, σ₀, β, σ, .activatedResBorrow rfl rfl hb⟩
  | activatedResLoanSkip hv hc ih =>
      intro Q ℓ α₀ τ₀ α τ hr
      subst hv
      obtain ⟨R, β₀, σ₀, β, σ, hb⟩ := ih hr
      exact ⟨.loan :: R, β₀, σ₀, β, σ, .activatedResLoan rfl rfl hb⟩
  | deadMutBorrowSkip hv hc ih =>
      intro Q ℓ α₀ τ₀ α τ hr
      subst hv
      obtain ⟨R, β₀, σ₀, β, σ, hb⟩ := ih hr
      exact ⟨.bot :: R, β₀, σ₀, β, σ, .deadMutBorrow rfl rfl hb⟩
  | deadShrBorrowSkip hv hc ih =>
      intro Q ℓ α₀ τ₀ α τ hr
      subst hv
      obtain ⟨R, β₀, σ₀, β, σ, hb⟩ := ih hr
      exact ⟨.bot :: R, β₀, σ₀, β, σ, .deadShrBorrow rfl rfl hb⟩
  | botSkip hv hc ih =>
      intro Q ℓ α₀ τ₀ α τ hr
      subst hv
      obtain ⟨R, β₀, σ₀, β, σ, hb⟩ := ih hr
      exact ⟨.bot :: R, β₀, σ₀, β, σ, .bot rfl rfl hb⟩

theorem Mutable.tuple {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {vs : List Value}
    (h : ∀ v ∈ vs, Mutable D Δ Γ v) : Mutable D Δ Γ (.tuple vs) := by
  rw [Mutable.eq_def]
  refine ⟨?_, h⟩
  simp only [wrapperSafe]
  exact fun v hv => (h v hv).wrapper

theorem Mutable.adt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {T : String} {tag : Nat} {cons : Bool} {αs : Option (List (Option Lifetime))}
    {τs : List BC.Ty} {vs : List Value}
    (h : ∀ v ∈ vs, Mutable D Δ Γ v) : Mutable D Δ Γ (.adt T tag cons αs τs vs) := by
  rw [Mutable.eq_def]
  refine ⟨?_, h⟩
  simp only [wrapperSafe]
  exact fun v hv => (h v hv).wrapper

theorem Mutable.variants {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {T : String} {tag : Nat} {τs : List BC.Ty} {vs : List Value}
    {V : List (Option (List BC.Ty))}
    (h : ∀ v ∈ vs, Mutable D Δ Γ v) : Mutable D Δ Γ (.variants T tag τs vs V) := by
  rw [Mutable.eq_def]
  refine ⟨?_, h⟩
  simp only [wrapperSafe]
  exact fun v hv => (h v hv).wrapper

end BorrowCheck.LLBCA.OperandSafety

end
