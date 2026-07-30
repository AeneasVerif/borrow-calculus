import BorrowCheck.LLBCA.Proofs.Sim.Rvalue
import BorrowCheck.BC.EvalStatement

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-
theorem _root_.BorrowCheck.BC.Subtype.bot_source_assignable {Γ : LftCtx} {σ τ : BC.Value}
    (hlft : LftCtxWellFormed Γ)
    (hsub : BC.Subtype Γ σ (.bot τ)) (hal : BCValueAllLive Γ σ) :
    σ.isAssignable = true := by
  induction σ generalizing τ with
  | lit =>
      simp [BC.Value.isAssignable]
  | pair τ₁ τ₂ ih₁ ih₂ =>
      cases hsub
      case pairBot =>
        simp_all
        exact ⟨ih₁ (by assumption) hal.1, ih₂ (by assumption) hal.2⟩
      case refl | mutBorrow | shrBorrow | mutLoan | shrLoan | box | pair |
          boxBot | litBot | mutBorrowBot | shrBorrowBot | botBot |
          mutLoanDeadLeft | shrLoanDeadLeft | mutLoanRight | shrLoanRight =>
        simp_all
  | mutBorrow =>
      simp [BC.Value.isAssignable]
  | shrBorrow =>
      simp [BC.Value.isAssignable]
  | mutLoan α τ ih =>
      cases hsub
      case mutLoanDeadLeft =>
        simp_all
        exact absurd hal.1 (lftDead_not_live hlft (by assumption))
      case refl | mutBorrow | shrBorrow | mutLoan | shrLoan | box | pair |
          boxBot | pairBot | litBot | mutBorrowBot | shrBorrowBot | botBot |
          shrLoanDeadLeft | mutLoanRight | shrLoanRight =>
        simp_all
  | shrLoan α τ ih =>
      cases hsub
      case shrLoanDeadLeft =>
        simp_all [BC.Value.isAssignable]
        exact absurd hal.1 (lftDead_not_live hlft (by assumption))
      case refl | mutBorrow | shrBorrow | mutLoan | shrLoan | box | pair |
          boxBot | pairBot | litBot | mutBorrowBot | shrBorrowBot | botBot |
          mutLoanDeadLeft | mutLoanRight | shrLoanRight =>
        simp_all
  | box τ ih =>
      cases hsub
      case boxBot =>
        simp_all [BC.Value.isAssignable]
        exact ih (by assumption) hal
      case refl | mutBorrow | shrBorrow | mutLoan | shrLoan | box | pair |
          pairBot | litBot | mutBorrowBot | shrBorrowBot | botBot |
          mutLoanDeadLeft | shrLoanDeadLeft | mutLoanRight | shrLoanRight =>
        simp_all
  | bot =>
      simp [BC.Value.isAssignable]

-/

theorem _root_.BorrowCheck.BC.Value.moveable_of_assignable {τ : BC.Value}
    (h : τ.isAssignable = true) : τ.isMoveable = true := by
  induction τ with
  | lit => rfl
  | pair a b ih₁ ih₂ =>
      simp only [BC.Value.isAssignable, Bool.and_eq_true] at h
      simp [BC.Value.isMoveable, ih₁ h.1, ih₂ h.2]
  | mutBorrow => rfl
  | shrBorrow => rfl
  | mutLoan => simp at h
  | shrLoan => simp at h
  | box => rfl
  | bot => rfl

inductive Value.AssignmentSafe : Value → Prop where
  | lit : AssignmentSafe (.lit lv)
  | pair : AssignmentSafe v₁ → AssignmentSafe v₂ → AssignmentSafe (.pair v₁ v₂)
  | mutBorrow : AssignmentSafe (.mutBorrow ℓ α τ_p v)
  | shrBorrow : AssignmentSafe (.shrBorrow ℓ P α τ)
  | box : AssignmentSafe (.box v)
  | botNone : AssignmentSafe (.bot none τ)
  | botSome : AssignmentSafe v → AssignmentSafe (.bot (some v) τ)

theorem Value.assignmentSafe_of_wellTyped {Γ : LftCtx} {Ω : Env}
    {v : Value} {τ : BC.Value}
    (hlft : LftCtxWellFormed Γ)
    (hwt : WellTyped Γ Ω v) (hal : Value.AllLive Γ v)
    (hvml : v.VmlTyped Γ Ω)
    (hto : ToBC v τ) (hmove : τ.isMoveable = true) :
    v.AssignmentSafe := by
  induction hwt generalizing τ with
  | lit hv =>
      subst hv
      exact .lit
  | pair hv hwt₁ hwt₂ ih₁ ih₂ =>
      subst hv
      cases hto with
      | pair he hτ hto₁ hto₂ =>
          injection he with e₁ e₂
          subst e₁; subst e₂; subst hτ
          simp only [BC.Value.isMoveable, Bool.and_eq_true] at hmove
          exact .pair
            (ih₁ hal.1 hvml.of_pair_fst hto₁ hmove.1)
            (ih₂ hal.2 hvml.of_pair_snd hto₂ hmove.2)
      | _ => simp_all
  | mutLoan hv =>
      subst hv
      cases hto
      case mutLoan hv hτ =>
        injection hv with e₁ e₂ e₃ e₄ e₅
        subst_vars
        simp [BC.Value.isMoveable] at hmove
      case lit | pair | mutBorrow | virtualMutLoan | shrLoan | shrBorrow | box | bot =>
        simp_all
  | mutBorrow hv hty hcompat hwt ih =>
      subst hv
      exact .mutBorrow
  | virtualMutLoan hv hwt ih =>
      subst hv
      cases hto
      case virtualMutLoan hv hτ =>
        injection hv with e₁ e₂ e₃
        subst e₁; subst e₂; subst e₃; subst hτ
        simp [BC.Value.isMoveable] at hmove
      case lit | pair | mutLoan | mutBorrow | shrLoan | shrBorrow | box | bot =>
        simp_all
  | shrLoan hv hwt ih =>
      subst hv
      cases hto
      case shrLoan hto_inner hv hτ =>
        injection hv with e₁ e₂ e₃
        subst e₁; subst e₂; subst e₃; subst hτ
        simp [BC.Value.isMoveable] at hmove
      case lit | pair | mutLoan | mutBorrow | virtualMutLoan | shrBorrow | box | bot =>
        simp_all
  | shrBorrow hv =>
      subst hv
      exact .shrBorrow
  | box hv hwt ih =>
      subst hv
      exact .box
  | @bot v₀ v_inner τ_inner hv hforget hcompat hwt ih =>
      subst hv
      cases v_inner with
      | none => exact .botNone
      | some w =>
          apply Value.AssignmentSafe.botSome
          have hwmem : w ∈ some w := by simp
          obtain ⟨σ, hto_w, _⟩ := hcompat w hwmem
          change Value.AllLive Γ w at hal
          have hal_w := hal
          /- BLOCKER (documented, not a rule/invariant issue): needs converting
             `hforget w hwmem : Forgettable Γ Ω none w` into `BC.Forgettable Γ none τ_w` (for
             `τ_w := w.toBC`) to feed `forgettable_moveable`. No such conversion exists: the only
             candidate machinery (`ForgettableToBCPartialMotive` in `Subtyping.lean`) is itself
             inside a commented-out block and is a placeholder (`:= True`), not a real bridge; and
             `Forgettable.toPartial` (`PartialSubtyping.lean`), a related bridge, is separately
             `sorry`-blocked. Left as a documented sorry pending that upstream conversion. -/
          have hf : BC.Forgettable Γ none w.toBC := by sorry
          rw [hto_w.toBC_eq] at hf
          exact ih w hwmem hal_w hvml.of_bot hto_w
            (forgettable_moveable hf (toBC_allLive hal_w hto_w) hlft)

theorem HasType.toBC_shape_eq {Γ : LftCtx} {Ω : Env}
    {v : Value} {τ : BC.Value}
    (h : HasType Γ Ω v τ) : v.toBC.shape = τ.shape := by
  cases h with
  | intro hsub hto =>
      have hc := hsub.toBCPartial.toCompat
      rw [hto.toBC_eq] at hc
      exact BC.Compat.toShape hc

theorem Read.toBC_shape_size_le {Γ : LftCtx} {Ω : Env}
    {v r : Value} {P : BC.PathElems}
    (hr : Read v P r) (hwt : WellTyped Γ Ω v)
    (hvml : v.VmlTyped Γ Ω) :
    sizeOf r.toBC.shape ≤ sizeOf v.toBC.shape := by
  induction hr with
  | base hP hv =>
      subst hv
      exact Nat.le_refl _
  | derefBox he hP _ ih =>
      subst he
      cases hwt with
      | box he hwt =>
          injection he with h
          subst h
          have hle := ih hwt hvml.of_box
          simp [Value.toBC, BC.Value.shape]
          omega
      | _ => simp_all
  | derefMutBorrow he hP _ ih =>
      subst he
      cases hwt with
      | mutBorrow he hty hcompat hwt =>
          injection he with h₁ h₂ h₃ h₄
          subst h₄
          have hle := ih hwt hvml.of_mutBorrow
          simp [Value.toBC, BC.Value.shape]
          omega
      | _ => simp_all
  | @virtualMutLoan v r v_inner α_s α τ_s τ_f projs Pi he hP hr ih =>
      subst he
      cases hwt with
      | virtualMutLoan he hwt =>
          injection he with h₁ h₂ h₃ h₄ h₅
          subst h₃
          have hle := ih hwt hvml.of_virtualMutLoan
          have hshape : v_inner.toBC.shape = τ_f.shape :=
            (hvml (Read.base rfl rfl)).toBC_shape_eq
          simpa [Value.toBC, BC.Value.shape, hshape] using hle
      | _ => simp_all
  | @bot v r v_inner τ projs Pi he hP hr ih =>
      subst he
      cases hwt with
      | bot he hforget hcompat hwt =>
          injection he with h₁ h₂
          subst h₁; subst h₂
          have hle := ih (hwt _ (by simp)) hvml.of_bot
          obtain ⟨σ, hto, hc⟩ := hcompat v_inner (by simp)
          have hshape : v_inner.toBC.shape = τ.shape := by
            rw [hto.toBC_eq]
            exact hc.toShape
          simpa [Value.toBC, BC.Value.shape, hshape] using hle
      | _ => simp_all
  | shrLoan he hP _ ih =>
      subst he
      cases hwt with
      | shrLoan he hwt =>
          injection he with h₁ h₂ h₃
          subst h₃
          simpa [Value.toBC, BC.Value.shape] using ih hwt hvml.of_shrLoan
      | _ => simp_all
  | fieldFst he hP _ ih =>
      subst he
      cases hwt with
      | pair he hwt₁ hwt₂ =>
          injection he with h₁ h₂
          subst h₁
          have hle := ih hwt₁ hvml.of_pair_fst
          simp [Value.toBC, BC.Value.shape]
          omega
      | _ => simp_all
  | fieldSnd he hP _ ih =>
      subst he
      cases hwt with
      | pair he hwt₁ hwt₂ =>
          injection he with h₁ h₂
          subst h₂
          have hle := ih hwt₂ hvml.of_pair_snd
          simp [Value.toBC, BC.Value.shape]
          omega
      | _ => simp_all

theorem Value.AssignmentSafe.mutLoan_shape_lt {Γ : LftCtx} {Ω : Env}
    {v : Value}
    {P : BC.PathElems} {ℓ : LoanId} {α_s α : Lifetime}
    {τ_s τ_f : BC.Value}
    (hsafe : v.AssignmentSafe)
    (hr : Read v P (.mutLoan ℓ α_s α τ_s τ_f))
    (hwt : WellTyped Γ Ω v) (hvml : v.VmlTyped Γ Ω) :
    sizeOf τ_f.shape < sizeOf v.toBC.shape := by
  induction hsafe generalizing P with
  | lit =>
      cases hr
      case base | derefBox | derefMutBorrow | virtualMutLoan | bot | shrLoan |
          fieldFst | fieldSnd => simp_all
  | pair hsafe₁ hsafe₂ ih₁ ih₂ =>
      cases hr with
      | fieldFst he hP hr =>
          injection he with e₁ e₂
          subst e₁; subst e₂
          cases hwt with
          | pair he hwt₁ hwt₂ =>
              injection he with h₁ h₂
              subst h₁
              have hlt := ih₁ hr hwt₁ hvml.of_pair_fst
              simp [Value.toBC, BC.Value.shape]
              omega
          | _ => simp_all
      | fieldSnd he hP hr =>
          injection he with e₁ e₂
          subst e₁; subst e₂
          cases hwt with
          | pair he hwt₁ hwt₂ =>
              injection he with h₁ h₂
              subst h₂
              have hlt := ih₂ hr hwt₂ hvml.of_pair_snd
              simp [Value.toBC, BC.Value.shape]
              omega
          | _ => simp_all
      | _ => simp_all
  | mutBorrow =>
      cases hr with
      | derefMutBorrow he hP hr =>
          injection he with e₁ e₂ e₃ e₄
          subst e₁; subst e₂; subst e₃; subst e₄
          cases hwt with
          | mutBorrow he hty hcompat hwt =>
              injection he with h₁ h₂ h₃ h₄
              subst h₄
              have hle := hr.toBC_shape_size_le hwt hvml.of_mutBorrow
              simp [Value.toBC, BC.Value.shape] at hle ⊢
              omega
          | _ => simp_all
      | _ => simp_all
  | shrBorrow =>
      cases hr
      case base | derefBox | derefMutBorrow | virtualMutLoan | bot | shrLoan |
          fieldFst | fieldSnd => simp_all
  | @box v =>
      cases hr with
      | derefBox he hP hr =>
          injection he with e
          subst e
          cases hwt with
          | box he hwt =>
              injection he with h
              subst h
              have hle := hr.toBC_shape_size_le hwt hvml.of_box
              simp [Value.toBC, BC.Value.shape] at hle ⊢
              omega
          | _ => simp_all
      | _ => simp_all
  | botNone =>
      cases hr
      case base | derefBox | derefMutBorrow | virtualMutLoan | bot | shrLoan |
          fieldFst | fieldSnd => simp_all
  | @botSome v τ hsafe ih =>
      cases hr with
      | bot he hP hr =>
          injection he with e₁ e₂
          injection e₁ with e
          subst e; subst e₂
          cases hwt with
          | bot he hforget hcompat hwt =>
              injection he with h₁ h₂
              subst h₁; subst h₂
              have hlt := ih hr (hwt v (by simp)) hvml.of_bot
              obtain ⟨σ, hto, hc⟩ := hcompat v (by simp)
              have hshape : v.toBC.shape = τ.shape := by
                rw [hto.toBC_eq]
                exact hc.toShape
              simpa [Value.toBC, BC.Value.shape, hshape] using hlt
          | _ => simp_all
      | _ => simp_all

theorem _root_.BorrowCheck.BC.Copy.target_moveable {τ τ' : BC.Value}
    (h : BC.Copy τ τ') : τ'.isMoveable = true := by
  induction h with
  | lit hτ hτ' =>
      subst hτ; subst hτ'
      rfl
  | shrBorrow hτ hτ' =>
      subst hτ; subst hτ'
      rfl
  | pair hτ hτ' h₁ h₂ ih₁ ih₂ =>
      subst hτ; subst hτ'
      simp [BC.Value.isMoveable, ih₁, ih₂]
  | shrLoan hτ hcopy ih =>
      subst hτ
      exact ih

theorem _root_.BorrowCheck.BC.EvalOp.result_moveable {Γ : LftCtx} {Ω Ω' : BC.Env}
    {op : BC.Operand} {τ : BC.Value}
    (h : BC.EvalOp Γ Ω op τ Ω') : τ.isMoveable = true := by
  induction h with
  | move hop hacc hmove hwrite =>
      subst hop
      exact hmove
  | copy hop hacc hcopy hΩ =>
      subst hop; subst hΩ
      exact hcopy.target_moveable
  | lit hop hτ hΩ =>
      subst hop; subst hτ; subst hΩ
      simp [BC.Literal.Val.toType, BC.Value.isMoveable]
  | pair hop hτ hop₁ hop₂ ih₁ ih₂ =>
      subst hop; subst hτ
      simp [BC.Value.isMoveable, ih₁, ih₂]

theorem _root_.BorrowCheck.BC.EvalRv.result_moveable {Γ : LftCtx} {Ω Ω' : BC.Env}
    {rv : BC.Rvalue} {τ : BC.Value}
    (h : BC.EvalRv Γ Ω rv τ Ω') : τ.isMoveable = true := by
  cases h with
  | op hrv hop =>
      exact hop.result_moveable
  | mutBorrow hrv hacc hcompat hall hβ hαβ hwrite hτ =>
      subst hτ
      rfl
  | shrBorrowFresh hrv hacc hβ hαβ hsub hss hall hallc hwrite hτ =>
      subst hτ
      rfl
  | shrBorrowBorrow hrv hacc hproj hβ hαβ hss hall hτ hΩ =>
      subst hτ
      rfl
  | shrBorrowLoan hrv hacc hproj hβ hαβ hss hall hτ hΩ =>
      subst hτ
      rfl
  | boolNeg hrv hop hτ =>
      subst hτ
      rfl
  | u32Add hrv hop₁ hop₂ hτ =>
      subst hτ
      rfl
  | new hrv hop hτ =>
      subst hτ
      rfl

def HeadSwapCorr (π π' : BC.Path) : Prop :=
  (∃ Q, π = ⟨0, Q⟩ ∧ π' = ⟨1, Q⟩) ∨
  (∃ Q, π = ⟨1, Q⟩ ∧ π' = ⟨0, Q⟩) ∨
  (∃ i Q, π = ⟨i + 2, Q⟩ ∧ π' = ⟨i + 2, Q⟩)

theorem headSwapCorr_isPrefix {π₁ π₁' π₂ π₂' : BC.Path}
    (h₁ : HeadSwapCorr π₁ π₁') (h₂ : HeadSwapCorr π₂ π₂')
    (hpre : BC.Path.IsPrefix π₁ π₂) : BC.Path.IsPrefix π₁' π₂' := by
  grind [HeadSwapCorr, BC.Path.IsPrefix]

theorem HeadSwapCorr.symm {π π' : BC.Path} (h : HeadSwapCorr π π') :
    HeadSwapCorr π' π := by
  rcases h with ⟨Q, rfl, rfl⟩ | ⟨Q, rfl, rfl⟩ | ⟨i, Q, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨Q, rfl, rfl⟩)
  · exact Or.inl ⟨Q, rfl, rfl⟩
  · exact Or.inr (Or.inr ⟨i, Q, rfl, rfl⟩)

theorem headSwapCorr_disj {π₁ π₁' π₂ π₂' : BC.Path}
    (h₁ : HeadSwapCorr π₁ π₁') (h₂ : HeadSwapCorr π₂ π₂')
    (hdisj : BC.Path.Disjoint π₁ π₂) : BC.Path.Disjoint π₁' π₂' := by
  exact ⟨fun h => hdisj.1 (headSwapCorr_isPrefix h₁.symm h₂.symm h),
    fun h => hdisj.2 (headSwapCorr_isPrefix h₂.symm h₁.symm h)⟩

theorem headSwapCorr_inj {π π₁ π₂ : BC.Path}
    (h₁ : HeadSwapCorr π π₁) (h₂ : HeadSwapCorr π π₂) : π₁ = π₂ := by
  grind [HeadSwapCorr]

theorem HeadSwapCorr.append {π π' : BC.Path}
    (h : HeadSwapCorr π π') (e : BC.PathElem) :
    HeadSwapCorr (π ++ [e]) (π' ++ [e]) := by
  rcases h with ⟨Q, rfl, rfl⟩ | ⟨Q, rfl, rfl⟩ | ⟨i, Q, rfl, rfl⟩
  · exact Or.inl ⟨Q ++ [e], rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨Q ++ [e], rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨i, Q ++ [e], rfl, rfl⟩)

theorem envRead_swap_heads {a b r : Value} {Ω : Env} {π : BC.Path}
    (h : EnvRead (Env.consAnon a (Env.consAnon b Ω)) π r) :
    ∃ π', HeadSwapCorr π π' ∧ EnvRead (Env.consAnon b (Env.consAnon a Ω)) π' r := by
  obtain ⟨i, Q⟩ := π
  cases i with
  | zero =>
      rw [consAnon_envRead_zero] at h
      exact ⟨⟨1, Q⟩, Or.inl ⟨Q, rfl, rfl⟩,
        (consAnon_envRead_succ).mpr ((consAnon_envRead_zero).mpr h)⟩
  | succ i =>
      cases i with
      | zero =>
          rw [consAnon_envRead_succ, consAnon_envRead_zero] at h
          exact ⟨⟨0, Q⟩, Or.inr (Or.inl ⟨Q, rfl, rfl⟩),
            (consAnon_envRead_zero).mpr h⟩
      | succ i =>
          rw [consAnon_envRead_succ, consAnon_envRead_succ] at h
          exact ⟨⟨i + 2, Q⟩, Or.inr (Or.inr ⟨i, Q, by congr, rfl⟩),
            (consAnon_envRead_succ).mpr ((consAnon_envRead_succ).mpr h)⟩

theorem PlaceEval.swap_heads {Γ : LftCtx} {a b v v' : Value} {Ω : Env}
    {π π' ρ : BC.Path} {P : BC.Projs} {k : Capa}
    (hcorr : HeadSwapCorr π ρ)
    (h : PlaceEval Γ (Env.consAnon a (Env.consAnon b Ω)) π v P k v' π') :
    ∃ ρ', HeadSwapCorr π' ρ' ∧
      PlaceEval Γ (Env.consAnon b (Env.consAnon a Ω)) ρ v P k v' ρ' := by
  induction h generalizing ρ with
  | base hP hv => exact ⟨ρ, hcorr, PlaceEval.base hP hv⟩
  | derefBox hv hP _ ih =>
      obtain ⟨ρ', hc, hpe⟩ := ih (hcorr.append .deref)
      exact ⟨ρ', hc, PlaceEval.derefBox hv hP hpe⟩
  | derefMutBorrow hv hP hallow _ ih =>
      obtain ⟨ρ', hc, hpe⟩ := ih (hcorr.append .deref)
      refine ⟨ρ', hc, PlaceEval.derefMutBorrow hv hP ?_ hpe⟩
      rcases hallow with hallow | hallow | hallow
      · exact Or.inl hallow
      · exact Or.inr (Or.inl hallow)
      · exact Or.inr (Or.inr hallow)
  | derefMutBorrowDerefCapa hv hP hk hloan hle _ ih =>
      obtain ⟨ρ_l, _, hloan'⟩ := envRead_swap_heads hloan
      obtain ⟨ρ', hc, hpe⟩ := ih (hcorr.append .deref)
      exact ⟨ρ', hc,
        PlaceEval.derefMutBorrowDerefCapa hv hP hk hloan' hle hpe⟩
  | derefShrBorrow hv hloan hPk hallow _ ih =>
      obtain ⟨ρ_l, hc_l, hloan'⟩ := envRead_swap_heads hloan
      obtain ⟨ρ', hc, hpe⟩ := ih hc_l
      exact ⟨ρ', hc, PlaceEval.derefShrBorrow hv hloan' hPk hallow hpe⟩
  | enterSharedLoan hv hk _ ih =>
      obtain ⟨ρ', hc, hpe⟩ := ih (hcorr.append .loan)
      exact ⟨ρ', hc, PlaceEval.enterSharedLoan hv hk hpe⟩
  | enterVirtualMutLoan hv hallow _ ih =>
      obtain ⟨ρ', hc, hpe⟩ := ih (hcorr.append .loan)
      exact ⟨ρ', hc, PlaceEval.enterVirtualMutLoan hv hallow hpe⟩
  | enterVirtualBottom hv _ ih =>
      obtain ⟨ρ', hc, hpe⟩ := ih (hcorr.append .bot)
      exact ⟨ρ', hc, PlaceEval.enterVirtualBottom hv hpe⟩
  | fieldFst hv hP _ ih =>
      obtain ⟨ρ', hc, hpe⟩ := ih (hcorr.append .fst)
      exact ⟨ρ', hc, PlaceEval.fieldFst hv hP hpe⟩
  | fieldSnd hv hP _ ih =>
      obtain ⟨ρ', hc, hpe⟩ := ih (hcorr.append .snd)
      exact ⟨ρ', hc, PlaceEval.fieldSnd hv hP hpe⟩

theorem SharedSubtypeVT.swap_heads {Γ : LftCtx} {a b v : Value}
    {Ω : Env} {τ : BC.Value}
    (h : SharedSubtypeVT Γ (Env.consAnon a (Env.consAnon b Ω)) v τ) :
    SharedSubtypeVT Γ (Env.consAnon b (Env.consAnon a Ω)) v τ := by
  generalize hΩ' : Env.consAnon a (Env.consAnon b Ω) = Ω' at h
  induction h generalizing a b Ω with
  | lit hv hτ hty => exact .lit hv hτ hty
  | pair hv hτ _ _ ih₁ ih₂ => exact .pair hv hτ (ih₁ hΩ') (ih₂ hΩ')
  | mutBorrow hv hτ hEl hge hc _ ih =>
      rw [← hΩ'] at hEl
      obtain ⟨_, _, hEl'⟩ := envRead_swap_heads hEl
      exact .mutBorrow hv hτ hEl' hge hc (ih hΩ')
  | shrBorrow hv hτ hEl hpe _ hle ih =>
      rw [← hΩ'] at hEl hpe
      obtain ⟨π_l, hc_l, hEl'⟩ := envRead_swap_heads hEl
      obtain ⟨π', hc', hpe'⟩ := hpe.swap_heads hc_l
      exact .shrBorrow hv hτ hEl' hpe' (ih hΩ') hle
  | mutLoan hv hτ hle hs => exact .mutLoan hv hτ hle hs
  | virtualMutLoan hv hτ hle hs => exact .virtualMutLoan hv hτ hle hs
  | virtualMutLoanSkip hv _ ih => exact .virtualMutLoanSkip hv (ih hΩ')
  | virtualMutLoanDeadLeft hv hd hs => exact .virtualMutLoanDeadLeft hv hd hs
  | shrLoan hv hτ hle _ ih => exact .shrLoan hv hτ hle (ih hΩ')
  | box hv hτ _ ih => exact .box hv hτ (ih hΩ')
  | botBot hv hτ hc => exact .botBot hv hτ hc
  | botEnter hv _ ih => exact .botEnter hv (ih hΩ')
  | bot hτ _ hc ih => exact .bot hτ (ih hΩ') hc
  | mutBorrowDeadRight hτ _ hd hc ih =>
      exact .mutBorrowDeadRight hτ (ih hΩ') hd hc
  | shrBorrowDeadRight hτ _ hd hc ih =>
      exact .shrBorrowDeadRight hτ (ih hΩ') hd hc
  | mutLoanDeadLeft hv hd hs => exact .mutLoanDeadLeft hv hd hs
  | shrLoanLeft hv _ ih => exact .shrLoanLeft hv (ih hΩ')
  | mutLoanRight hτ _ ih => exact .mutLoanRight hτ (ih hΩ')
  | shrLoanDeadRight hτ hd _ ih => exact .shrLoanDeadRight hτ hd (ih hΩ')

theorem Env.WellFormed.swap_heads {Γ : LftCtx} {a b : Value} {Ω : Env}
    (hwf : Env.WellFormed Γ (Env.consAnon a (Env.consAnon b Ω))) :
    Env.WellFormed Γ (Env.consAnon b (Env.consAnon a Ω)) := by
  have hmap : (Env.consAnon a (Env.consAnon b Ω)).MutLoansInto
      (Env.consAnon b (Env.consAnon a Ω)) := by
    constructor
    · intro π ℓ α_s α τ_s τ_f hread
      obtain ⟨π', _, hread'⟩ := envRead_swap_heads hread
      exact ⟨π', hread'⟩
    · ext ℓ
      simp only [Env.loanSet, Env.loans, Env.consAnon, List.flatMap_cons,
        List.mem_toFinset, List.mem_append]
      tauto
  refine {
    lftWf := hwf.lftWf
    bindingsWt := ?_
    mlToMb := ?_
    mbToMl := ?_
    borrowPromiseCompat := ?_
    allLive := ?_
    mlUnique := ?_
    mbUnique := ?_
    slUnique := ?_
    sbToSl := ?_
  }
  · intro q hq
    simp only [Env.consAnon, List.mem_cons] at hq ⊢
    rcases hq with rfl | rfl | hq
    · exact (hwf.bindingsWt (⟨.anon, .bot (.lit .bool)⟩, b)
        (by simp [Env.consAnon])).mapEnv hmap
    · exact (hwf.bindingsWt (⟨.anon, .bot (.lit .bool)⟩, a)
        (by simp [Env.consAnon])).mapEnv hmap
    · exact (hwf.bindingsWt q (by simp [Env.consAnon, hq])).mapEnv hmap
  · intro π_l ℓ α_s α τ_s τ_f hread
    obtain ⟨σ_l, hc_l, hEl⟩ := envRead_swap_heads hread
    obtain ⟨σ_b, β, τ_p, v_cur, τ_c, hEb, hto, hd, hrel⟩ := hwf.mlToMb hEl
    obtain ⟨π_b, hc_b, hEb'⟩ := envRead_swap_heads hEb
    exact ⟨π_b, β, τ_p, v_cur, τ_c, hEb', hto,
      headSwapCorr_disj hc_l.symm hc_b hd, hrel⟩
  · intro π_b ℓ β τ_p v_cur hread
    obtain ⟨σ_b, hc_b, hEb⟩ := envRead_swap_heads hread
    obtain ⟨σ_l, α_s, α, τ_s, τ_f, τ_c, hEl, hto, hd, hrel⟩ :=
      hwf.mbToMl hEb
    obtain ⟨π_l, hc_l, hEl'⟩ := envRead_swap_heads hEl
    exact ⟨π_l, α_s, α, τ_s, τ_f, τ_c, hEl', hto,
      headSwapCorr_disj hc_l hc_b.symm hd, hrel⟩
  · intro π ℓ β τ_p v_cur hread
    obtain ⟨σ, _, hread'⟩ := envRead_swap_heads hread
    exact hwf.borrowPromiseCompat hread'
  · intro q hq
    simp only [Env.consAnon, List.mem_cons] at hq ⊢
    rcases hq with rfl | rfl | hq
    · exact hwf.allLive _ (by simp [Env.consAnon])
    · exact hwf.allLive _ (by simp [Env.consAnon])
    · exact hwf.allLive _ (by simp [Env.consAnon, hq])
  · intro π π' ℓ α_s α α'_s α' τ_s τ_f τ'_s τ'_f hr hr'
    obtain ⟨σ, hc, h⟩ := envRead_swap_heads hr
    obtain ⟨σ', hc', h'⟩ := envRead_swap_heads hr'
    have heq := hwf.mlUnique h h'
    subst heq
    exact (headSwapCorr_inj hc.symm hc'.symm).symm
  · intro π π' ℓ β β' τ_p τ_p' v v' hr hr'
    obtain ⟨σ, hc, h⟩ := envRead_swap_heads hr
    obtain ⟨σ', hc', h'⟩ := envRead_swap_heads hr'
    have heq := hwf.mbUnique h h'
    subst heq
    exact (headSwapCorr_inj hc.symm hc'.symm).symm
  · intro π π' ℓ α α' v v' hr hr'
    obtain ⟨σ, hc, h⟩ := envRead_swap_heads hr
    obtain ⟨σ', hc', h'⟩ := envRead_swap_heads hr'
    have heq := hwf.slUnique h h'
    subst heq
    exact (headSwapCorr_inj hc.symm hc'.symm).symm
  · intro π_b ℓ P α τ_b hread
    obtain ⟨σ_b, hc_b, hEb⟩ := envRead_swap_heads hread
    obtain ⟨σ_l, σ', β, v_l, v', hEl, hd, hle, hpe, hsub⟩ := hwf.sbToSl hEb
    obtain ⟨π_l, hc_l, hEl'⟩ := envRead_swap_heads hEl
    obtain ⟨π', hc', hpe'⟩ := hpe.swap_heads hc_l
    exact ⟨π_l, π', β, v_l, v', hEl',
      headSwapCorr_disj hc_l hc_b.symm hd, hle, hpe',
      ⟨hsub.1.swap_heads, hsub.2⟩⟩

theorem Env.VmlTyped.swap_heads {Γ : LftCtx} {a b : Value} {Ω : Env}
    (hvml : Env.VmlTyped Γ (Env.consAnon a (Env.consAnon b Ω))) :
    Env.VmlTyped Γ (Env.consAnon b (Env.consAnon a Ω)) := by
  have hmap : (Env.consAnon a (Env.consAnon b Ω)).MutLoansInto
      (Env.consAnon b (Env.consAnon a Ω)) := by
    constructor
    · intro π ℓ α_s α τ_s τ_f hread
      obtain ⟨π', _, hread'⟩ := envRead_swap_heads hread
      exact ⟨π', hread'⟩
    · ext ℓ
      simp only [Env.loanSet, Env.loans, Env.consAnon, List.flatMap_cons,
        List.mem_toFinset, List.mem_append]
      tauto
  intro π α_s α v τ_s τ_f hread
  obtain ⟨σ, _, hread'⟩ := envRead_swap_heads hread
  exact (hvml hread').mapEnv hmap
theorem Env.VmlLinked.swap_heads {Γ : LftCtx} {a b : Value} {Ω : Env}
    (hvml : Env.VmlLinked Γ (Env.consAnon a (Env.consAnon b Ω))) :
    Env.VmlLinked Γ (Env.consAnon b (Env.consAnon a Ω)) := by
  intro π α_s α v τ_s τ_f hread
  obtain ⟨σ, _, hread'⟩ := envRead_swap_heads hread
  exact hvml hread'

theorem WellTyped.write_restore {Γ : LftCtx} {Ω : Env}
    {w w' nt old : Value}
    {P : BC.PathElems} {τ_n τ_o : BC.Value}
    (hwt' : WellTyped Γ Ω w') (hw : Write w P nt w')
    (hr : Read w P old)
    (hnt : ToBC nt τ_n) (hold : ToBC old τ_o)
    (hshape : τ_n.shape = τ_o.shape)
    (hwt_old : WellTyped Γ Ω old)
    (hnoBot : BC.PathElem.bot ∉ P) : WellTyped Γ Ω w := by
  induction hw with
  | base hP hout =>
      subst hP; subst hout
      cases hr with
      | base _ hv => subst hv; exact hwt_old
      | _ => simp_all
  | @derefBox v nt out inner out' P Q he hP hout hw ih =>
      subst he; subst hout
      cases hwt' with
      | box he hwt_inner' =>
          injection he with e
          subst e
          cases hr with
          | derefBox he' hP' hr' =>
              injection he' with e
              subst e
              injection (hP'.symm.trans hP) with _ eQ
              subst eQ
              exact WellTyped.box rfl
                (ih hwt_inner' hr' hnt (by simpa [hP] using hnoBot))
          | _ => simp_all
      | _ => simp_all
  | @derefMutBorrow v nt out ℓ α τ_p vc vc' P Q he hP hout hw ih =>
      subst he; subst hout
      cases hwt' with
      | mutBorrow he hty' hcompat' hwt_vc' =>
          injection he with e₁ e₂ e₃ e₄
          subst e₁; subst e₂; subst e₃; subst e₄
          cases hr with
          | derefMutBorrow he' hP' hr' =>
              injection he' with e₁ e₂ e₃ e₄
              subst e₄
              injection (hP'.symm.trans hP) with _ eQ
              subst eQ
              have hwt_vc :=
                ih hwt_vc' hr' hnt (by simpa [hP] using hnoBot)
              have hshape_vc := hty'.toBC_shape_eq
              obtain ⟨σ_out, hto_out, hshape_out⟩ :=
                toBC_write_shape hw hr' hnt hold hshape (ToBC.total vc)
              have hσ_eq : σ_out = vc'.toBC := ToBC.det hto_out (ToBC.total vc')
              have hcompat_exact : BC.Compat vc.toBC σ_out :=
                BC.Compat.ofShape hshape_out.symm
              have hcompat_sub : BC.Compat σ_out τ_p := by
                have h1 := BC.Compat.ofShape (hσ_eq ▸ hshape_vc)
                exact BC.Compat.trans h1 hcompat'
              exact WellTyped.mutBorrow rfl
                (HasType.intro (Subtype.refl rfl) (ToBC.total vc))
                (BC.Compat.trans hcompat_exact hcompat_sub) hwt_vc
          | _ => simp_all
      | _ => simp_all
  | @virtualMutLoan v nt out inner inner' α_s α τ_s τ_f
      P Q he hP hout hw ih =>
      subst he; subst hout
      cases hwt' with
      | virtualMutLoan he hwt_inner' =>
          injection he with e₁ e₂ e₃ e₄ e₅
          subst e₃
          cases hr with
          | virtualMutLoan he' hP' hr' =>
              injection he' with e₁ e₂ e₃ e₄ e₅
              subst e₃
              injection (hP'.symm.trans hP) with _ eQ
              subst eQ
              exact WellTyped.virtualMutLoan rfl
                (ih hwt_inner' hr' hnt (by simpa [hP] using hnoBot))
          | _ => simp_all
      | _ => simp_all
  | @bot v nt out inner inner' τ P Q he hP hout hw ih =>
      exact (hnoBot (by rw [hP]; simp)).elim
  | @shrLoan v nt out inner inner' ℓ α P Q he hP hout hw ih =>
      subst he; subst hout
      cases hwt' with
      | shrLoan he hwt_inner' =>
          injection he with e₁ e₂ e₃
          subst e₃
          cases hr with
          | shrLoan he' hP' hr' =>
              injection he' with e₁ e₂ e₃
              subst e₃
              injection (hP'.symm.trans hP) with _ eQ
              subst eQ
              exact WellTyped.shrLoan rfl
                (ih hwt_inner' hr' hnt (by simpa [hP] using hnoBot))
          | _ => simp_all
      | _ => simp_all
  | @fieldFst v nt out v₁ v₁' v₂ P Q he hP hout hw ih =>
      subst he; subst hout
      cases hwt' with
      | pair he hwt₁' hwt₂ =>
          injection he with e₁ e₂
          subst e₁; subst e₂
          cases hr with
          | fieldFst he' hP' hr' =>
              injection he' with e₁ e₂
              subst e₁; subst e₂
              injection (hP'.symm.trans hP) with _ eQ
              subst eQ
              exact WellTyped.pair rfl
                (ih hwt₁' hr' hnt (by simpa [hP] using hnoBot)) hwt₂
          | _ => simp_all
      | _ => simp_all
  | @fieldSnd v nt out v₁ v₂ v₂' P Q he hP hout hw ih =>
      subst he; subst hout
      cases hwt' with
      | pair he hwt₁ hwt₂' =>
          injection he with e₁ e₂
          subst e₁; subst e₂
          cases hr with
          | fieldSnd he' hP' hr' =>
              injection he' with e₁ e₂
              subst e₁; subst e₂
              injection (hP'.symm.trans hP) with _ eQ
              subst eQ
              exact WellTyped.pair rfl hwt₁
                (ih hwt₂' hr' hnt (by simpa [hP] using hnoBot))
          | _ => simp_all
      | _ => simp_all

theorem Value.AllLive.write_restore {Γ : LftCtx} {w w' nt old : Value}
    {P : BC.PathElems}
    (hal' : Value.AllLive Γ w') (hw : Write w P nt w')
    (hr : Read w P old) (hal_old : Value.AllLive Γ old) :
    Value.AllLive Γ w := by
  induction hw with
  | base hP hout =>
      subst hP; subst hout
      cases hr with
      | base _ hv => subst hv; exact hal_old
      | _ => simp_all
  | derefBox he hP hout _ ih =>
      subst he; subst hout
      cases hr with
      | derefBox he' hP' hr' =>
          injection he' with e
          subst e
          injection (hP'.symm.trans hP) with _ eP
          subst eP
          exact ih hal' hr'
      | _ => simp_all
  | derefMutBorrow he hP hout _ ih =>
      subst he; subst hout
      cases hr with
      | derefMutBorrow he' hP' hr' =>
          injection he' with e₁ e₂ e₃ e₄
          subst e₄
          injection (hP'.symm.trans hP) with _ eP
          subst eP
          exact ⟨hal'.1, hal'.2.1, ih hal'.2.2 hr'⟩
      | _ => simp_all
  | virtualMutLoan he hP hout _ ih =>
      subst he; subst hout
      cases hr with
      | virtualMutLoan he' hP' hr' =>
          injection he' with e₁ e₂ e₃ e₄ e₅
          subst e₃
          injection (hP'.symm.trans hP) with _ eP
          subst eP
          exact ⟨hal'.1, hal'.2.1, ih hal'.2.2.1 hr',
            hal'.2.2.2.1, hal'.2.2.2.2⟩
      | _ => simp_all
  | bot he hP hout _ ih =>
      subst he; subst hout
      cases hr with
      | bot he' hP' hr' =>
          injection he' with e₁ e₂
          injection e₁ with e
          subst e
          injection (hP'.symm.trans hP) with _ eP
          subst eP
          exact ih hal' hr'
      | _ => simp_all
  | shrLoan he hP hout _ ih =>
      subst he; subst hout
      cases hr with
      | shrLoan he' hP' hr' =>
          injection he' with e₁ e₂ e₃
          subst e₃
          injection (hP'.symm.trans hP) with _ eP
          subst eP
          exact ⟨hal'.1, ih hal'.2 hr'⟩
      | _ => simp_all
  | fieldFst he hP hout _ ih =>
      subst he; subst hout
      cases hr with
      | fieldFst he' hP' hr' =>
          injection he' with e₁ e₂
          subst e₁; subst e₂
          injection (hP'.symm.trans hP) with _ eP
          subst eP
          exact ⟨ih hal'.1 hr', hal'.2⟩
      | _ => simp_all
  | fieldSnd he hP hout _ ih =>
      subst he; subst hout
      cases hr with
      | fieldSnd he' hP' hr' =>
          injection he' with e₁ e₂
          subst e₁; subst e₂
          injection (hP'.symm.trans hP) with _ eP
          subst eP
          exact ⟨hal'.1, ih hal'.2 hr'⟩
      | _ => simp_all

theorem update_forall_restore {P : Value → Prop} {Ω : Env} {i : Nat}
    {b : TypedBinder} {w w' : Value}
    (hget : Ω.bindings[i]? = some (b, w))
    (hall : ∀ q ∈ (Ω.update i w').bindings, P q.2)
    (hw : P w) : ∀ q ∈ Ω.bindings, P q.2 := by
  obtain ⟨bindings⟩ := Ω
  induction bindings generalizing i b w with
  | nil => simp at hget
  | cons head tail ih =>
      cases i with
      | zero =>
          obtain ⟨b₀, v₀⟩ := head
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
          obtain ⟨rfl, rfl⟩ := hget
          change ∀ q ∈ (b₀, w') :: tail, P q.2 at hall
          simp only [List.mem_cons] at hall ⊢
          intro q hq
          rcases hq with rfl | hq
          · exact hw
          · exact hall q (Or.inr hq)
      | succ i =>
          obtain ⟨b₀, v₀⟩ := head
          simp only [List.getElem?_cons_succ] at hget
          simp only [Env.update, List.getElem?_cons_succ, List.mem_cons] at hall ⊢
          cases htail : tail[i]? with
          | none => rw [htail] at hget; simp at hget
          | some bt =>
              rw [htail] at hget
              have hbt : bt = (b, w) := Option.some.inj hget
              subst hbt
              simp [htail] at hall
              intro q hq
              rcases hq with rfl | hq
              · exact hall.1
              · have hall_tail : ∀ q ∈ ({ bindings := tail } : Env).update i w' |>.bindings,
                    P q.2 := by
                  simpa [Env.update, htail] using hall.2
                exact ih hw htail hall_tail q hq

theorem Env.update_override {Ω : Env} {i : Nat} {old a b : Value}
    (hlook : Ω.lookup i = some old) :
    (Ω.update i a).update i b = Ω.update i b := by
  unfold Env.lookup at hlook
  rcases h : Ω.bindings[i]? with _ | ⟨binder, value⟩
  · rw [h] at hlook
    simp at hlook
  · have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp h).1
    unfold Env.update
    rw [h]
    simp [hlt]

theorem MutRead.toBC_shape_size_le_noBot {v r : Value} {P : BC.PathElems}
    (h : MutRead v P r) (hnoBot : BC.PathElem.bot ∉ P) :
    sizeOf r.toBC.shape ≤ sizeOf v.toBC.shape := by
  induction h with
  | base hP hv =>
      subst hv
      exact Nat.le_refl _
  | derefBox hv hP _ ih =>
      subst hv
      have hle := ih (by simpa [hP] using hnoBot)
      simp [Value.toBC, BC.Value.shape] at hle ⊢
      omega
  | derefMutBorrow hv hP _ ih =>
      subst hv
      have hle := ih (by simpa [hP] using hnoBot)
      simp [Value.toBC, BC.Value.shape] at hle ⊢
      omega
  | virtualBottom hv hP _ ih =>
      exact (hnoBot (by rw [hP]; simp)).elim
  | fieldFst hv hP _ ih =>
      subst hv
      have hle := ih (by simpa [hP] using hnoBot)
      simp [Value.toBC, BC.Value.shape] at hle ⊢
      omega
  | fieldSnd hv hP _ ih =>
      subst hv
      have hle := ih (by simpa [hP] using hnoBot)
      simp [Value.toBC, BC.Value.shape] at hle ⊢
      omega

theorem reloc_disj_reflect_matching {Γ : LftCtx} {Ω : Env}
    {w v : Value} {i : Nat} {Pi : BC.PathElems} {τ_h : BC.Value}
    {π_l π_l' π_b π_b' : BC.Path} {ℓ : LoanId}
    {α_s α β : Lifetime}
    {τ_s τ_f τ_p τ_c : BC.Value} {v_cur : Value}
    (hlook : Ω.lookup i = some w) (hread_v : MutRead w Pi v)
    (hsafe : v.AssignmentSafe)
    (hwt_v : WellTyped Γ Ω v) (hvml_v : v.VmlTyped Γ Ω)
    (hnoBot : BC.PathElem.bot ∉ Pi)
    (hwrite : Write w Pi (.bot none τ_h) w')
    (hEl : EnvRead Ω π_l (.mutLoan ℓ α_s α τ_s τ_f))
    (hEb : EnvRead Ω π_b (.mutBorrow ℓ β τ_p v_cur))
    (htc : ToBC v_cur τ_c)
    (hrel : relatedMutb Γ α_s α τ_s τ_f β τ_p τ_c)
    (hrel_l : Relocated i Pi π_l π_l')
    (hrel_b : Relocated i Pi π_b π_b')
    (hEl' : EnvRead (Env.consAnon v (Ω.update i w')) π_l'
      (.mutLoan ℓ α_s α τ_s τ_f))
    (hEb' : EnvRead (Env.consAnon v (Ω.update i w')) π_b'
      (.mutBorrow ℓ β τ_p v_cur'))
    (hdisj : BC.Path.Disjoint π_l' π_b') :
    BC.Path.Disjoint π_l π_b := by
  rcases hrel_l with hls | ⟨hli, Ql, hlP, hl'⟩
  · rcases hrel_b with hbs | ⟨hbi, Qb, hbP, hb'⟩
    · subst hls; subst hbs
      simpa [BC.Path.Disjoint, BC.Path.IsPrefix] using hdisj
    · obtain ⟨j, L⟩ := π_l
      obtain ⟨jb, B⟩ := π_b
      simp only at hbi hbP hls hb'
      subst jb; subst B
      rw [hls] at hEl' hdisj
      rw [hb'] at hEb' hdisj
      have hnotUnder : ¬ (j = i ∧ Pi <+: L) := by
        rintro ⟨rfl, ⟨S, rfl⟩⟩
        have hbot := Eread_underPi_bot hlook hwrite hEl'
        simp at hbot
      have hnotAncestor : ¬ (j = i ∧ L <+: Pi) := by
        rintro ⟨rfl, hpre⟩
        have hne : L ≠ Pi := by
          rintro rfl
          exact hnotUnder ⟨rfl, List.prefix_rfl⟩
        cases hEl with
        | base hl hr =>
            rw [hlook] at hl
            injection hl with e
            subst e
            rcases ancestor_descendable hread_v hr hpre hne with
              ⟨x, hx⟩ | ⟨a, b, c, d, hx⟩ | ⟨x, σ, hx⟩ | ⟨a, b, hx⟩
            · simp at hx
            · simp at hx
            · simp at hx
            · simp at hx
      simp only [BC.Path.Disjoint, BC.Path.IsPrefix]
      constructor
      · rintro ⟨hji, hpre⟩
        have hPi : Pi <+: Pi ++ Qb := ⟨Qb, rfl⟩
        rcases List.prefix_or_prefix_of_prefix hpre hPi with hLPi | hPiL
        · exact hnotAncestor ⟨hji, hLPi⟩
        · exact hnotUnder ⟨hji, hPiL⟩
      · rintro ⟨hij, hpre⟩
        exact hnotUnder ⟨hij.symm,
          List.IsPrefix.trans ⟨Qb, rfl⟩ hpre⟩
  · rcases hrel_b with hbs | ⟨hbi, Qb, hbP, hb'⟩
    · obtain ⟨j, B⟩ := π_b
      simp only at hli hlP hl' hbs
      rw [hl'] at hEl' hdisj
      rw [hbs] at hEb' hdisj
      have hloan_v : Read v Ql (.mutLoan ℓ α_s α τ_s τ_f) := by
        rw [consAnon_envRead_zero] at hEl'
        exact hEl'
      have hnotUnder : ¬ (j = i ∧ Pi <+: B) := by
        rintro ⟨rfl, ⟨S, rfl⟩⟩
        have hbot := Eread_underPi_bot hlook hwrite hEb'
        simp at hbot
      have hnotAncestor : ¬ (j = i ∧ B <+: Pi) := by
        rintro ⟨rfl, hpre⟩
        have hne : B ≠ Pi := by
          rintro rfl
          exact hnotUnder ⟨rfl, List.prefix_rfl⟩
        obtain ⟨S, hPi⟩ := hpre
        have hSne : S ≠ [] := by
          rintro rfl
          apply hne
          simpa using hPi
        have hnoBotS : BC.PathElem.bot ∉ S := by
          intro hm
          apply hnoBot
          rw [← hPi]
          exact List.mem_append_right _ hm
        rw [← hPi] at hread_v
        obtain ⟨mid, hprefix, htail⟩ := hread_v.split
        cases hEb with
        | base hl hr =>
            rw [hlook] at hl
            injection hl with e
            subst e
            have hmid := Read.det hprefix.toRead hr
            subst mid
            cases htail with
            | derefMutBorrow he hP hcur =>
                injection he with e₁ e₂ e₃ e₄
                subst e₄
                have hle := hcur.toBC_shape_size_le_noBot (by
                  simpa [hP] using hnoBotS)
                have hlt := hsafe.mutLoan_shape_lt hloan_v hwt_v hvml_v
                have hcur_eq : v_cur.toBC = τ_c := ToBC.det (ToBC.total v_cur) htc
                have hshape_cp : τ_c.shape = τ_p.shape :=
                  BC.Compat.toShape hrel.2.2.2.1
                have hshape_ps : τ_p.shape = τ_s.shape :=
                  BC.Compat.toShape (BC.Subtype.toCompat hrel.1)
                have hshape_sf : τ_s.shape = τ_f.shape :=
                  BC.Compat.toShape (BC.Subtype.toCompat hrel.2.1)
                rw [hcur_eq, hshape_cp, hshape_ps, hshape_sf] at hle
                omega
            | base hP _ => exact absurd hP hSne
            | _ => simp_all
      simp only [BC.Path.Disjoint, BC.Path.IsPrefix]
      constructor
      · rintro ⟨hij, hpre⟩
        exact hnotUnder ⟨hij.symm.trans hli,
          List.IsPrefix.trans ⟨Ql, hlP.symm⟩ hpre⟩
      · rintro ⟨hji, hpre⟩
        have hPi : Pi <+: π_l.projs := ⟨Ql, hlP.symm⟩
        rcases List.prefix_or_prefix_of_prefix hpre hPi with hBPi | hPiB
        · exact hnotAncestor ⟨hji.trans hli, hBPi⟩
        · exact hnotUnder ⟨hji.trans hli, hPiB⟩
    · obtain ⟨jl, L⟩ := π_l
      obtain ⟨jb, B⟩ := π_b
      simp only at hli hbi hlP hbP hl' hb'
      subst jl; subst jb; subst L; subst B
      rw [hl', hb'] at hdisj
      simpa [BC.Path.Disjoint, BC.Path.IsPrefix, List.prefix_self_append_iff] using hdisj

theorem Relocated.source_inj {i : Nat} {Pi : BC.PathElems}
    {σ σ' ρ : BC.Path}
    (h : Relocated i Pi σ ρ) (h' : Relocated i Pi σ' ρ) : σ = σ' := by
  rcases h with hs | ⟨hi, Q, hP, hρ⟩
  · rcases h' with hs' | ⟨hi', Q', hP', hρ'⟩
    · have heq : (⟨σ.pos + 1, σ.projs⟩ : BC.Path) =
          ⟨σ'.pos + 1, σ'.projs⟩ := hs.symm.trans hs'
      obtain ⟨p, P⟩ := σ
      obtain ⟨p', P'⟩ := σ'
      injection heq with hpos hprojs
      have hp : p = p' := Nat.succ.inj (by simpa using hpos)
      subst p'
      congr
    · have heq : (⟨σ.pos + 1, σ.projs⟩ : BC.Path) = ⟨0, Q'⟩ :=
        hs.symm.trans hρ'
      have := congrArg BC.Path.pos heq
      simp at this
  · rcases h' with hs' | ⟨hi', Q', hP', hρ'⟩
    · have heq : (⟨0, Q⟩ : BC.Path) = ⟨σ'.pos + 1, σ'.projs⟩ :=
        hρ.symm.trans hs'
      have := congrArg BC.Path.pos heq
      simp at this
    · have heq : (⟨0, Q⟩ : BC.Path) = ⟨0, Q'⟩ := hρ.symm.trans hρ'
      injection heq with _ hQ
      obtain ⟨p, P⟩ := σ
      obtain ⟨p', P'⟩ := σ'
      simp only at hi hi' hP hP'
      have hp : p = p' := hi.trans hi'.symm
      subst p'
      congr
      rw [hP, hP', hQ]

theorem PlaceEval.reloc_in {Γ : LftCtx} {Ω : Env} {v w w' : Value}
    {i : Nat} {Pi : BC.PathElems} {τ_v : BC.Value}
    (hlook : Ω.lookup i = some w) (hread_v : MutRead w Pi v)
    (hwrite : Write w Pi (.bot none τ_v) w')
    {σ ρ ρ' : BC.Path} {u u' : Value} {P : BC.Projs} {k : Capa}
    (hrel : Relocated i Pi σ ρ)
    (h : PlaceEval Γ (Env.consAnon v (Ω.update i w')) ρ u P k u' ρ') :
    ∃ σ', Relocated i Pi σ' ρ' ∧ PlaceEval Γ Ω σ u P k u' σ' := by
  induction h generalizing σ with
  | base hP hu =>
      exact ⟨σ, hrel, PlaceEval.base hP hu⟩
  | derefBox hu hP _ ih =>
      obtain ⟨σ', hrel', hpe⟩ := ih (hrel.append .deref)
      exact ⟨σ', hrel', PlaceEval.derefBox hu hP hpe⟩
  | derefMutBorrow hu hP hallow _ ih =>
      obtain ⟨σ', hrel', hpe⟩ := ih (hrel.append .deref)
      refine ⟨σ', hrel', PlaceEval.derefMutBorrow hu hP ?_ hpe⟩
      rcases hallow with hallow | hallow | hallow
      · exact Or.inl hallow
      · exact Or.inr (Or.inl hallow)
      · exact Or.inr (Or.inr hallow)
  | derefMutBorrowDerefCapa hu hP hk hloan hle _ ih =>
      obtain ⟨σ_l, _, hloan'⟩ :=
        reloc_in_simple hlook hread_v hwrite
          ⟨by simp, by simp, by simp, by simp⟩ hloan
      obtain ⟨σ', hrel', hpe⟩ := ih (hrel.append .deref)
      exact ⟨σ', hrel',
        PlaceEval.derefMutBorrowDerefCapa hu hP hk hloan' hle hpe⟩
  | derefShrBorrow hu hloan hPk hallow _ ih =>
      obtain ⟨σ_l, hrel_l, hloan'⟩ :=
        reloc_in_simple hlook hread_v hwrite
          ⟨by simp, by simp, by simp, by simp⟩ hloan
      obtain ⟨σ', hrel', hpe⟩ := ih hrel_l
      exact ⟨σ', hrel', PlaceEval.derefShrBorrow hu hloan' hPk hallow hpe⟩
  | enterSharedLoan hu hk _ ih =>
      obtain ⟨σ', hrel', hpe⟩ := ih (hrel.append .loan)
      exact ⟨σ', hrel', PlaceEval.enterSharedLoan hu hk hpe⟩
  | enterVirtualMutLoan hu hallow _ ih =>
      obtain ⟨σ', hrel', hpe⟩ := ih (hrel.append .loan)
      exact ⟨σ', hrel', PlaceEval.enterVirtualMutLoan hu hallow hpe⟩
  | enterVirtualBottom hu _ ih =>
      obtain ⟨σ', hrel', hpe⟩ := ih (hrel.append .bot)
      exact ⟨σ', hrel', PlaceEval.enterVirtualBottom hu hpe⟩
  | fieldFst hu hP _ ih =>
      obtain ⟨σ', hrel', hpe⟩ := ih (hrel.append .fst)
      exact ⟨σ', hrel', PlaceEval.fieldFst hu hP hpe⟩
  | fieldSnd hu hP _ ih =>
      obtain ⟨σ', hrel', hpe⟩ := ih (hrel.append .snd)
      exact ⟨σ', hrel', PlaceEval.fieldSnd hu hP hpe⟩

theorem reloc_shift_under_disj {Ω : Env} {v w w' r : Value}
    {i : Nat} {Pi : BC.PathElems} {τ_v : BC.Value}
    {σ σ' ρ ρ' : BC.Path}
    (hlook : Ω.lookup i = some w) (hread_v : MutRead w Pi v)
    (hwrite : Write w Pi (.bot none τ_v) w')
    (hnd : (∀ x, r ≠ .box x) ∧ (∀ a b c d, r ≠ .mutBorrow a b c d) ∧
      (∀ x τ, r ≠ .bot (some x) τ) ∧ (∀ a b, r ≠ .pair a b))
    (hnotBot : ∀ x τ, r ≠ .bot x τ)
    (hread : EnvRead Ω σ r)
    (hshift : σ' = ⟨σ.pos + 1, σ.projs⟩)
    (hread' : EnvRead (Env.consAnon v (Ω.update i w')) σ' r)
    (hunderPos : ρ.pos = i) (Q : BC.PathElems)
    (hunderProjs : ρ.projs = Pi ++ Q) (_hunderOut : ρ' = ⟨0, Q⟩) :
    BC.Path.Disjoint σ ρ := by
  obtain ⟨j, L⟩ := σ
  obtain ⟨k, R⟩ := ρ
  simp only at hshift hunderPos hunderProjs
  subst k; subst R
  rw [hshift] at hread'
  have hnotUnder : ¬ (j = i ∧ Pi <+: L) := by
    rintro ⟨rfl, ⟨S, rfl⟩⟩
    have hbot := Eread_underPi_bot hlook hwrite hread'
    exact absurd hbot (hnotBot none _)
  have hnotAncestor : ¬ (j = i ∧ L <+: Pi) := by
    rintro ⟨rfl, hpre⟩
    have hne : L ≠ Pi := by
      rintro rfl
      exact hnotUnder ⟨rfl, List.prefix_rfl⟩
    cases hread with
    | base hl hr =>
        rw [hlook] at hl
        injection hl with e
        subst e
        rcases ancestor_descendable hread_v hr hpre hne with
          ⟨x, hx⟩ | ⟨a, b, c, d, hx⟩ | ⟨x, τ, hx⟩ | ⟨a, b, hx⟩
        · exact absurd hx (hnd.1 x)
        · exact absurd hx (hnd.2.1 a b c d)
        · exact absurd hx (hnd.2.2.1 x τ)
        · exact absurd hx (hnd.2.2.2 a b)
  simp only [BC.Path.Disjoint, BC.Path.IsPrefix]
  constructor
  · rintro ⟨hji, hpre⟩
    have hPi : Pi <+: Pi ++ Q := ⟨Q, rfl⟩
    rcases List.prefix_or_prefix_of_prefix hpre hPi with hLPi | hPiL
    · exact hnotAncestor ⟨hji, hLPi⟩
    · exact hnotUnder ⟨hji, hPiL⟩
  · rintro ⟨hij, hpre⟩
    exact hnotUnder ⟨hij.symm, List.IsPrefix.trans ⟨Q, rfl⟩ hpre⟩

theorem reloc_disj_reflect_simple {Ω : Env} {v w w' r₁ r₂ : Value}
    {i : Nat} {Pi : BC.PathElems} {τ_v : BC.Value}
    {σ₁ σ₁' σ₂ σ₂' : BC.Path}
    (hlook : Ω.lookup i = some w) (hread_v : MutRead w Pi v)
    (hwrite : Write w Pi (.bot none τ_v) w')
    (hnd₁ : (∀ x, r₁ ≠ .box x) ∧ (∀ a b c d, r₁ ≠ .mutBorrow a b c d) ∧
      (∀ x τ, r₁ ≠ .bot (some x) τ) ∧ (∀ a b, r₁ ≠ .pair a b))
    (hnd₂ : (∀ x, r₂ ≠ .box x) ∧ (∀ a b c d, r₂ ≠ .mutBorrow a b c d) ∧
      (∀ x τ, r₂ ≠ .bot (some x) τ) ∧ (∀ a b, r₂ ≠ .pair a b))
    (hnotBot₁ : ∀ x τ, r₁ ≠ .bot x τ)
    (hnotBot₂ : ∀ x τ, r₂ ≠ .bot x τ)
    (h₁ : EnvRead Ω σ₁ r₁) (h₂ : EnvRead Ω σ₂ r₂)
    (hrel₁ : Relocated i Pi σ₁ σ₁') (hrel₂ : Relocated i Pi σ₂ σ₂')
    (h₁' : EnvRead (Env.consAnon v (Ω.update i w')) σ₁' r₁)
    (h₂' : EnvRead (Env.consAnon v (Ω.update i w')) σ₂' r₂)
    (hdisj : BC.Path.Disjoint σ₁' σ₂') :
    BC.Path.Disjoint σ₁ σ₂ := by
  rcases hrel₁ with hs₁ | ⟨hi₁, Q₁, hP₁, hρ₁⟩
  · rcases hrel₂ with hs₂ | ⟨hi₂, Q₂, hP₂, hρ₂⟩
    · subst hs₁; subst hs₂
      simpa [BC.Path.Disjoint, BC.Path.IsPrefix] using hdisj
    · exact reloc_shift_under_disj hlook hread_v hwrite hnd₁ hnotBot₁ h₁ hs₁ h₁'
        hi₂ Q₂ hP₂ hρ₂
  · rcases hrel₂ with hs₂ | ⟨hi₂, Q₂, hP₂, hρ₂⟩
    · have hd := reloc_shift_under_disj hlook hread_v hwrite hnd₂ hnotBot₂ h₂ hs₂ h₂'
        hi₁ Q₁ hP₁ hρ₁
      exact ⟨hd.2, hd.1⟩
    · obtain ⟨p₁, P₁⟩ := σ₁
      obtain ⟨p₂, P₂⟩ := σ₂
      simp only at hi₁ hi₂ hP₁ hP₂ hρ₁ hρ₂
      subst p₁; subst p₂; subst P₁; subst P₂
      rw [hρ₁, hρ₂] at hdisj
      simpa [BC.Path.Disjoint, BC.Path.IsPrefix, List.prefix_self_append_iff] using hdisj

theorem Write.replace {w out₁ out₂ n₁ n₂ : Value} {P : BC.PathElems}
    (h₁ : Write w P n₁ out₁) (h₂ : Write w P n₂ out₂) :
    Write out₁ P n₂ out₂ := by
  induction h₁ generalizing out₂ n₂ with
  | base hP hout =>
      subst hP; subst hout
      cases h₂ with
      | base hP hout => exact Write.base hP hout
      | _ => simp_all
  | derefBox he hP hout _ ih =>
      subst he; subst hout
      cases h₂ with
      | derefBox he₂ hP₂ hout₂ hw₂ =>
          injection he₂ with e
          subst e
          injection (hP₂.symm.trans hP) with _ eP
          subst eP
          exact Write.derefBox rfl hP hout₂ (ih hw₂)
      | _ => simp_all
  | derefMutBorrow he hP hout _ ih =>
      subst he; subst hout
      cases h₂ with
      | derefMutBorrow he₂ hP₂ hout₂ hw₂ =>
          injection he₂ with e₁ e₂ e₃ e₄
          subst e₁; subst e₂; subst e₃; subst e₄
          injection (hP₂.symm.trans hP) with _ eP
          subst eP
          exact Write.derefMutBorrow rfl hP hout₂ (ih hw₂)
      | _ => simp_all
  | virtualMutLoan he hP hout _ ih =>
      subst he; subst hout
      cases h₂ with
      | virtualMutLoan he₂ hP₂ hout₂ hw₂ =>
          injection he₂ with e₁ e₂ e₃ e₄ e₅
          subst e₁; subst e₂; subst e₃; subst e₄; subst e₅
          injection (hP₂.symm.trans hP) with _ eP
          subst eP
          exact Write.virtualMutLoan rfl hP hout₂ (ih hw₂)
      | _ => simp_all
  | bot he hP hout _ ih =>
      subst he; subst hout
      cases h₂ with
      | bot he₂ hP₂ hout₂ hw₂ =>
          injection he₂ with e₁ e₂
          injection e₁ with e
          subst e; subst e₂
          injection (hP₂.symm.trans hP) with _ eP
          subst eP
          exact Write.bot rfl hP hout₂ (ih hw₂)
      | _ => simp_all
  | shrLoan he hP hout _ ih =>
      subst he; subst hout
      cases h₂ with
      | shrLoan he₂ hP₂ hout₂ hw₂ =>
          injection he₂ with e₁ e₂ e₃
          subst e₁; subst e₂; subst e₃
          injection (hP₂.symm.trans hP) with _ eP
          subst eP
          exact Write.shrLoan rfl hP hout₂ (ih hw₂)
      | _ => simp_all
  | fieldFst he hP hout _ ih =>
      subst he; subst hout
      cases h₂ with
      | fieldFst he₂ hP₂ hout₂ hw₂ =>
          injection he₂ with e₁ e₂
          subst e₁; subst e₂
          injection (hP₂.symm.trans hP) with _ eP
          subst eP
          exact Write.fieldFst rfl hP hout₂ (ih hw₂)
      | _ => simp_all
  | fieldSnd he hP hout _ ih =>
      subst he; subst hout
      cases h₂ with
      | fieldSnd he₂ hP₂ hout₂ hw₂ =>
          injection he₂ with e₁ e₂
          subst e₁; subst e₂
          injection (hP₂.symm.trans hP) with _ eP
          subst eP
          exact Write.fieldSnd rfl hP hout₂ (ih hw₂)
      | _ => simp_all

theorem MutRead.write_new {w old new out : Value} {P : BC.PathElems}
    (hr : MutRead w P old) (hw : Write w P new out) :
    MutRead out P new := by
  induction hr generalizing out with
  | base hP hold =>
      subst hP; subst hold
      cases hw with
      | base hP hout => exact MutRead.base hP hout.symm
      | _ => simp_all
  | derefBox he hP _ ih =>
      subst he
      cases hw with
      | derefBox he₂ hP₂ hout hw₂ =>
          injection he₂ with e
          subst e
          injection (hP₂.symm.trans hP) with _ eP
          subst eP
          exact MutRead.derefBox hout hP (ih hw₂)
      | _ => simp_all
  | derefMutBorrow he hP _ ih =>
      subst he
      cases hw with
      | derefMutBorrow he₂ hP₂ hout hw₂ =>
          injection he₂ with e₁ e₂ e₃ e₄
          subst e₁; subst e₂; subst e₃; subst e₄
          injection (hP₂.symm.trans hP) with _ eP
          subst eP
          exact MutRead.derefMutBorrow hout hP (ih hw₂)
      | _ => simp_all
  | virtualBottom he hP _ ih =>
      subst he
      cases hw with
      | bot he₂ hP₂ hout hw₂ =>
          injection he₂ with e₁ e₂
          injection e₁ with e
          subst e; subst e₂
          injection (hP₂.symm.trans hP) with _ eP
          subst eP
          exact MutRead.virtualBottom hout hP (ih hw₂)
      | _ => simp_all
  | fieldFst he hP _ ih =>
      subst he
      cases hw with
      | fieldFst he₂ hP₂ hout hw₂ =>
          injection he₂ with e₁ e₂
          subst e₁; subst e₂
          injection (hP₂.symm.trans hP) with _ eP
          subst eP
          exact MutRead.fieldFst hout hP (ih hw₂)
      | _ => simp_all
  | fieldSnd he hP _ ih =>
      subst he
      cases hw with
      | fieldSnd he₂ hP₂ hout hw₂ =>
          injection he₂ with e₁ e₂
          subst e₁; subst e₂
          injection (hP₂.symm.trans hP) with _ eP
          subst eP
          exact MutRead.fieldSnd hout hP (ih hw₂)
      | _ => simp_all

theorem SharedSubtypeVT.reloc_in_restore {Γ : LftCtx} {Ω : Env}
    {w w' v x : Value} {i : Nat} {Pi : BC.PathElems}
    {τ τ_h : BC.Value}
    (hlook : Ω.lookup i = some w)
    (hread_v : MutRead w Pi v)
    (hwrite : Write w Pi (.bot none τ_h) w')
    (h : SharedSubtypeVT Γ (Env.consAnon v (Ω.update i w')) x τ) :
    SharedSubtypeVT Γ Ω x τ := by
  generalize hΩ' : Env.consAnon v (Ω.update i w') = Ω' at h
  induction h generalizing Ω with
  | lit hv hτ hty => exact .lit hv hτ hty
  | pair hv hτ _ _ ih₁ ih₂ =>
      exact .pair hv hτ
        (ih₁ hlook hΩ') (ih₂ hlook hΩ')
  | mutBorrow hv hτ hEl hge hc _ ih =>
      rw [← hΩ'] at hEl
      obtain ⟨_, _, hEl'⟩ :=
        reloc_in_simple hlook hread_v hwrite
          ⟨by simp, by simp, by simp, by simp⟩ hEl
      exact .mutBorrow hv hτ hEl' hge hc (ih hlook hΩ')
  | shrBorrow hv hτ hEl hpe _ hle ih =>
      rw [← hΩ'] at hEl hpe
      obtain ⟨π_l, hrel_l, hEl'⟩ :=
        reloc_in_simple hlook hread_v hwrite
          ⟨by simp, by simp, by simp, by simp⟩ hEl
      obtain ⟨π', hrel', hpe'⟩ :=
        hpe.reloc_in hlook hread_v hwrite hrel_l
      exact .shrBorrow hv hτ hEl' hpe'
        (ih hlook hΩ') hle
  | mutLoan hv hτ hle hs => exact .mutLoan hv hτ hle hs
  | virtualMutLoan hv hτ hle hs => exact .virtualMutLoan hv hτ hle hs
  | virtualMutLoanSkip hv _ ih =>
      exact .virtualMutLoanSkip hv (ih hlook hΩ')
  | virtualMutLoanDeadLeft hv hd hs =>
      exact .virtualMutLoanDeadLeft hv hd hs
  | shrLoan hv hτ hle _ ih =>
      exact .shrLoan hv hτ hle (ih hlook hΩ')
  | box hv hτ _ ih => exact .box hv hτ (ih hlook hΩ')
  | botBot hv hτ hc => exact .botBot hv hτ hc
  | botEnter hv _ ih => exact .botEnter hv (ih hlook hΩ')
  | bot hτ _ hc ih => exact .bot hτ (ih hlook hΩ') hc
  | mutBorrowDeadRight hτ _ hd hc ih =>
      exact .mutBorrowDeadRight hτ (ih hlook hΩ') hd hc
  | shrBorrowDeadRight hτ _ hd hc ih =>
      exact .shrBorrowDeadRight hτ (ih hlook hΩ') hd hc
  | mutLoanDeadLeft hv hd hs => exact .mutLoanDeadLeft hv hd hs
  | shrLoanLeft hv _ ih => exact .shrLoanLeft hv (ih hlook hΩ')
  | mutLoanRight hτ _ ih => exact .mutLoanRight hτ (ih hlook hΩ')
  | shrLoanDeadRight hτ hd _ ih =>
      exact .shrLoanDeadRight hτ hd (ih hlook hΩ')

theorem wf_move_restore {Γ : LftCtx} {Ω Ω' : Env} {w v : Value}
    {i : Nat} {Pi : BC.PathElems} {τ_v τ_h : BC.Value}
    (hwf : Env.WellFormed Γ (Env.consAnon v Ω'))
    (hvml : Env.VmlTyped Γ (Env.consAnon v Ω'))
    (hlook : Ω.lookup i = some w) (hread_v : MutRead w Pi v)
    (hto : ToBC v τ_v) (hsafe : v.AssignmentSafe)
    (hshape : τ_h.shape = τ_v.shape)
    (hwr : EnvWrite Ω ⟨i, Pi⟩ (.bot none τ_h) Ω')
    (hnoBot : BC.PathElem.bot ∉ Pi) :
    Env.WellFormed Γ Ω := by
  obtain ⟨w', hwrite, hΩ'⟩ :
      ∃ w', Write w Pi (.bot none τ_h) w' ∧ Ω' = Ω.update i w' := by
    cases hwr with
    | base hlook_w hwrite hΩ' =>
        obtain rfl : w = _ := Option.some.inj (hlook.symm.trans hlook_w)
        exact ⟨_, hwrite, hΩ'⟩
  obtain ⟨b, hbmem⟩ : ∃ b, Ω.bindings[i]? = some (b, w) := by
    have h := hlook
    unfold Env.lookup at h
    rcases hb : Ω.bindings[i]? with _ | ⟨b, x⟩
    · rw [hb] at h; simp at h
    · rw [hb] at h
      simp only [Option.map_some] at h
      injection h with hx
      subst hx
      exact ⟨b, rfl⟩
  subst hΩ'
  obtain ⟨b', hbmem'⟩ : ∃ b', (Ω.update i w').bindings[i]? = some (b', w') := by
    have h : (Ω.update i w').lookup i = some w' :=
      Env.lookup_update_self (t' := w') hlook
    unfold Env.lookup at h
    rcases hb : (Ω.update i w').bindings[i]? with _ | ⟨b', x⟩
    · rw [hb] at h; simp at h
    · rw [hb] at h
      simp only [Option.map_some] at h
      injection h with hx
      subst hx
      exact ⟨b', rfl⟩
  have hmem' : (b', w') ∈ (Ω.update i w').bindings := List.mem_of_getElem? hbmem'
  have hwt_v : WellTyped Γ (Env.consAnon v (Ω.update i w')) v :=
    hwf.bindingsWt _ List.mem_cons_self
  have hal_v : Value.AllLive Γ v :=
    hwf.allLive _ List.mem_cons_self
  have hvml_v : v.VmlTyped Γ (Env.consAnon v (Ω.update i w')) :=
    Env.VmlTyped.value_of_envRead hvml
      (EnvRead.base (π := ⟨0, []⟩) (consAnon_lookup_zero _ _) (Read.base rfl rfl))
  have hwt_w' : WellTyped Γ (Env.consAnon v (Ω.update i w')) w' :=
    hwf.bindingsWt (b', w') (List.mem_cons_of_mem _ hmem')
  have hal_w' : Value.AllLive Γ w' :=
    hwf.allLive (b', w') (List.mem_cons_of_mem _ hmem')
  have hwt_w : WellTyped Γ Ω w :=
    (WellTyped.write_restore hwt_w' hwrite hread_v.toRead
      (ToBC.bot rfl rfl) hto hshape hwt_v hnoBot).mapEnv
      (Env.mutLoansInto_move_restore hlook hread_v hwrite)
  have hwt_v' : WellTyped Γ Ω v :=
    hwt_v.mapEnv (Env.mutLoansInto_move_restore hlook hread_v hwrite)
  have hvml_v' : v.VmlTyped Γ Ω :=
    hvml_v.mapEnv (Env.mutLoansInto_move_restore hlook hread_v hwrite)
  have hal_w : Value.AllLive Γ w :=
    Value.AllLive.write_restore hal_w' hwrite hread_v.toRead hal_v
  have hbindingsWt' : ∀ q ∈ (Ω.update i w').bindings, WellTyped Γ Ω q.2 :=
    fun q hq => (hwf.bindingsWt q (List.mem_cons_of_mem _ hq)).mapEnv
      (Env.mutLoansInto_move_restore hlook hread_v hwrite)
  have hallLive' : ∀ q ∈ (Ω.update i w').bindings, Value.AllLive Γ q.2 :=
    fun q hq => hwf.allLive q (List.mem_cons_of_mem _ hq)
  refine {
    lftWf := hwf.lftWf
    bindingsWt := update_forall_restore hbmem hbindingsWt' hwt_w
    mlToMb := ?_
    mbToMl := ?_
    borrowPromiseCompat := ?_
    allLive := update_forall_restore hbmem hallLive' hal_w
    mlUnique := ?_
    mbUnique := ?_
    slUnique := ?_
    sbToSl := ?_
  }
  · intro π_l ℓ α_s α τ_s τ_f hEl
    obtain ⟨π_l', hrel_l, hEl'⟩ :=
      reloc_out_simple hlook hread_v hwr
        ⟨by simp, by simp, by simp, by simp⟩ hEl
    obtain ⟨π_b', β, τ_p, v_cur', τ_c', hEb', htc', hdisj', hrel'⟩ :=
      hwf.mlToMb hEl'
    obtain ⟨π_b, v_cur, hrel_b, hEb, hbridge⟩ :=
      reloc_in_mutBorrow hlook hread_v hto hshape hwrite hEb'
    have htc : ToBC v_cur v_cur.toBC := ToBC.total v_cur
    obtain ⟨τ_post, hto_post, hshape⟩ := hbridge v_cur.toBC htc
    have hpost_eq : τ_post = τ_c' := ToBC.det hto_post htc'
    subst hpost_eq
    have hrel : relatedMutb Γ α_s α τ_s τ_f β τ_p v_cur.toBC :=
      ⟨hrel'.1, hrel'.2.1, hrel'.2.2.1,
        BC.Compat.trans (BC.Compat.ofShape hshape.symm) hrel'.2.2.2.1,
        hrel'.2.2.2.2.1, hrel'.2.2.2.2.2.1, hrel'.2.2.2.2.2.2⟩
    have hdisj := reloc_disj_reflect_matching hlook hread_v hsafe
      hwt_v' hvml_v' hnoBot hwrite hEl hEb htc hrel hrel_l hrel_b hEl' hEb' hdisj'
    exact ⟨π_b, β, τ_p, v_cur, v_cur.toBC, hEb, htc, hdisj, hrel⟩
  · intro π_b ℓ β τ_p v_cur hEb
    obtain ⟨π_b', v_cur', τ_c', hrel_b, hEb', htc', hshape⟩ :=
      reloc_out_mutBorrow hlook hread_v hto hshape hwr hEb (ToBC.total v_cur)
    obtain ⟨π_l', α_s, α, τ_s, τ_f, τ_post, hEl', hto_post, hdisj', hrel'⟩ :=
      hwf.mbToMl hEb'
    obtain ⟨π_l, hrel_l, hEl⟩ :=
      reloc_in_simple hlook hread_v hwrite
        ⟨by simp, by simp, by simp, by simp⟩ hEl'
    have hcur_eq : τ_c' = τ_post := ToBC.det htc' hto_post
    subst hcur_eq
    have hrel : relatedMutb Γ α_s α τ_s τ_f β τ_p v_cur.toBC :=
      ⟨hrel'.1, hrel'.2.1, hrel'.2.2.1,
        BC.Compat.trans (BC.Compat.ofShape hshape.symm) hrel'.2.2.2.1,
        hrel'.2.2.2.2.1, hrel'.2.2.2.2.2.1, hrel'.2.2.2.2.2.2⟩
    have hdisj := reloc_disj_reflect_matching hlook hread_v hsafe
      hwt_v' hvml_v' hnoBot hwrite hEl hEb (ToBC.total v_cur) hrel
      hrel_l hrel_b hEl' hEb' hdisj'
    exact ⟨π_l, α_s, α, τ_s, τ_f, v_cur.toBC, hEl,
      ToBC.total v_cur, hdisj, hrel⟩
  · intro π_b ℓ β τ_p v_cur hEb
    obtain ⟨π_b', v_cur', τ_c', hrel_b, hEb', htc', hshape⟩ :=
      reloc_out_mutBorrow hlook hread_v hto hshape hwr hEb (ToBC.total v_cur)
    obtain ⟨τ_post, hto_post, hcompat⟩ := hwf.borrowPromiseCompat hEb'
    have heq : τ_c' = τ_post := ToBC.det htc' hto_post
    subst heq
    exact ⟨v_cur.toBC, ToBC.total v_cur,
      BC.Compat.trans hcompat (BC.Compat.ofShape hshape)⟩
  · intro π π' ℓ α_s α α'_s α' τ_s τ_f τ'_s τ'_f hEl hEl'
    obtain ⟨ρ, hrel, hE⟩ := reloc_out_simple hlook hread_v hwr
      ⟨by simp, by simp, by simp, by simp⟩ hEl
    obtain ⟨ρ', hrel', hE'⟩ := reloc_out_simple hlook hread_v hwr
      ⟨by simp, by simp, by simp, by simp⟩ hEl'
    have heq := hwf.mlUnique hE hE'
    subst heq
    exact (hrel.source_inj hrel').symm
  · intro π π' ℓ β β' τ_p τ_p' v₁ v₂ hEb hEb'
    obtain ⟨ρ, vc, τc, hrel, hE, htc, hshape₁⟩ :=
      reloc_out_mutBorrow hlook hread_v hto hshape hwr hEb (ToBC.total v₁)
    obtain ⟨ρ', vc', τc', hrel', hE', htc', hshape₂⟩ :=
      reloc_out_mutBorrow hlook hread_v hto hshape hwr hEb' (ToBC.total v₂)
    have heq := hwf.mbUnique hE hE'
    subst heq
    exact (hrel.source_inj hrel').symm
  · intro π π' ℓ α α' v₁ v₂ hEl hEl'
    obtain ⟨ρ, hrel, hE⟩ := reloc_out_simple hlook hread_v hwr
      ⟨by simp, by simp, by simp, by simp⟩ hEl
    obtain ⟨ρ', hrel', hE'⟩ := reloc_out_simple hlook hread_v hwr
      ⟨by simp, by simp, by simp, by simp⟩ hEl'
    have heq := hwf.slUnique hE hE'
    subst heq
    exact (hrel.source_inj hrel').symm
  · intro π_b ℓ P α τ_b hEb
    obtain ⟨π_b', hrel_b, hEb'⟩ := reloc_out_simple hlook hread_v hwr
      ⟨by simp, by simp, by simp, by simp⟩ hEb
    obtain ⟨π_l', π_out', β, v_l, v_out, hEl', hdisj', hle, hpe', hsub⟩ :=
      hwf.sbToSl hEb'
    obtain ⟨π_l, hrel_l, hEl⟩ := reloc_in_simple hlook hread_v hwrite
      ⟨by simp, by simp, by simp, by simp⟩ hEl'
    obtain ⟨π_out, hrel_out, hpe⟩ :=
      hpe'.reloc_in hlook hread_v hwrite hrel_l
    have hdisj := reloc_disj_reflect_simple hlook hread_v hwrite
      ⟨by simp, by simp, by simp, by simp⟩
      ⟨by simp, by simp, by simp, by simp⟩
      (by simp) (by simp)
      hEl hEb hrel_l hrel_b hEl' hEb' hdisj'
    exact ⟨π_l, π_out, β, v_l, v_out, hEl, hdisj, hle, hpe,
      ⟨hsub.1.reloc_in_restore hlook hread_v hwrite, hsub.2⟩⟩

/-- Exact conversion preserves assignability. -/
theorem toBC_isAssignable {v : Value} {τ : BC.Value} (h : ToBC v τ) :
    v.isAssignable = τ.isAssignable := by
  induction h with
  | lit hv hτ => subst hv; subst hτ; rfl
  | pair hv hτ _ _ ih₁ ih₂ =>
      subst hv; subst hτ
      simp only [Value.isAssignable, BC.Value.isAssignable, ih₁, ih₂]
  | mutLoan hv hτ => subst hv; subst hτ; rfl
  | mutBorrow hv _ hτ _ => subst hv; subst hτ; rfl
  | virtualMutLoan hv hτ => subst hv; subst hτ; rfl
  | shrLoan hv _ hτ _ => subst hv; subst hτ; rfl
  | shrBorrow hv hτ => subst hv; subst hτ; rfl
  | box hv _ hτ ih => subst hv; subst hτ; simp [Value.isAssignable, BC.Value.isAssignable, ih]
  | bot hv hτ => subst hv; subst hτ; rfl

@[simp] theorem Env.toBC_pushAnon (Ω : Env) (τ : BC.Value) (v : Value) :
    (Ω.pushAnon τ v).toBC = Ω.toBC := by
  rfl

theorem Env.AnonDroppable.pushAnon {Γ : LftCtx} {Ω : Env} {τ : BC.Value} {v : Value}
    (h : Env.AnonDroppable Γ Ω)
    (hdrop : Forgettable Γ Ω none v) :
    Env.AnonDroppable Γ (Ω.pushAnon τ v) := by
  /- BLOCKER (documented, not a rule/invariant issue): the goal needs `Forgettable Γ
     (Ω.pushAnon τ v) none v`/`Forgettable Γ (Ω.pushAnon τ v) none w` (for the *new* environment),
     but `hdrop`/`h ... hAnon` only give these facts for the *old* `Ω`. The natural transport tool
     `Forgettable.mapEnv` (`Subtyping.lean`, itself `sorry`-blocked) needs an
     `Ω.MutLoansInto (Ω.pushAnon τ v)` instance, which in turn needs `v.loanSet ⊆ Ω.loanSet`
     (mirroring `Env.mutLoansInto_consAnon_subset` in `Sim/Operand.lean`, since `pushAnon` and
     `consAnon` differ only in the placeholder binder type, not in loan-set behaviour) — but this
     lemma's signature carries no such hypothesis connecting `v` to `Ω`. The only two call sites
     (`Sim/Assign.lean`, `Sim/Acyclic.lean`) are themselves inside commented-out (not-yet-restored)
     proof blocks, so it was not possible to confirm from context whether `v.loanSet ⊆ Ω.loanSet`
     is available there. Left as a documented sorry; likely fix is adding that hypothesis here and
     threading it from the call sites once those are restored. -/
  sorry
/-
  intro b w hmem hAnon
  simp only [Env.pushAnon, List.mem_cons] at hmem
  rcases hmem with hhead | htail
  · injection hhead with hb hw
    subst b; subst w
    exact hdrop
  · exact h htail hAnon
-/
theorem EnvRead.pushAnon_to_consAnon {Ω : Env} {τ : BC.Value} {v r : Value}
    {π : BC.Path} (h : EnvRead (Ω.pushAnon τ v) π r) :
    EnvRead (Env.consAnon v Ω) π r := by
  cases h with
  | base hlook hread =>
      exact EnvRead.base (by
        obtain ⟨i, P⟩ := π
        cases i with
        | zero => exact hlook
        | succ i => exact hlook) hread

theorem EnvRead.consAnon_to_pushAnon {Ω : Env} {τ : BC.Value} {v r : Value}
    {π : BC.Path} (h : EnvRead (Env.consAnon v Ω) π r) :
    EnvRead (Ω.pushAnon τ v) π r := by
  cases h with
  | base hlook hread =>
      exact EnvRead.base (by
        obtain ⟨i, P⟩ := π
        cases i with
        | zero => exact hlook
        | succ i => exact hlook) hread

theorem PlaceEval.consAnon_to_pushAnon {Γ : LftCtx} {Ω : Env}
    {τ : BC.Value} {v₀ v v' : Value}
    {π π' : BC.Path} {P : BC.Projs} {k : Capa}
    (h : PlaceEval Γ (Env.consAnon v₀ Ω) π v P k v' π') :
    PlaceEval Γ (Ω.pushAnon τ v₀) π v P k v' π' := by
  induction h with
  | base hP hv => exact PlaceEval.base hP hv
  | derefBox hv hP _ ih => exact PlaceEval.derefBox hv hP ih
  | derefMutBorrow hv hP hallow _ ih =>
      refine PlaceEval.derefMutBorrow hv hP ?_ ih
      rcases hallow with hallow | hallow | hallow
      · exact Or.inl hallow
      · exact Or.inr (Or.inl hallow)
      · exact Or.inr (Or.inr hallow)
  | derefMutBorrowDerefCapa hv hP hk hloan hle _ ih =>
      exact PlaceEval.derefMutBorrowDerefCapa hv hP hk
        hloan.consAnon_to_pushAnon hle ih
  | derefShrBorrow hv hloan hPk hallow _ ih =>
      exact PlaceEval.derefShrBorrow hv hloan.consAnon_to_pushAnon hPk hallow ih
  | enterSharedLoan hv hk _ ih => exact PlaceEval.enterSharedLoan hv hk ih
  | enterVirtualMutLoan hv hallow _ ih =>
      exact PlaceEval.enterVirtualMutLoan hv hallow ih
  | enterVirtualBottom hv _ ih => exact PlaceEval.enterVirtualBottom hv ih
  | fieldFst hv hP _ ih => exact PlaceEval.fieldFst hv hP ih
  | fieldSnd hv hP _ ih => exact PlaceEval.fieldSnd hv hP ih

theorem SharedSubtypeVT.consAnon_to_pushAnon {Γ : LftCtx} {Ω : Env}
    {τ_ann τ : BC.Value} {v₀ v : Value}
    (h : SharedSubtypeVT Γ (Env.consAnon v₀ Ω) v τ) :
    SharedSubtypeVT Γ (Ω.pushAnon τ_ann v₀) v τ := by
  generalize hΩ' : Env.consAnon v₀ Ω = Ω' at h
  induction h generalizing Ω with
  | lit hv hτ hty => exact .lit hv hτ hty
  | pair hv hτ _ _ ih₁ ih₂ => exact .pair hv hτ (ih₁ hΩ') (ih₂ hΩ')
  | mutBorrow hv hτ hEl hge hc _ ih =>
      rw [← hΩ'] at hEl
      exact .mutBorrow hv hτ hEl.consAnon_to_pushAnon hge hc (ih hΩ')
  | shrBorrow hv hτ hEl hpe _ hle ih =>
      rw [← hΩ'] at hEl hpe
      exact .shrBorrow hv hτ hEl.consAnon_to_pushAnon
        hpe.consAnon_to_pushAnon (ih hΩ') hle
  | mutLoan hv hτ hle hs => exact .mutLoan hv hτ hle hs
  | virtualMutLoan hv hτ hle hs => exact .virtualMutLoan hv hτ hle hs
  | virtualMutLoanSkip hv _ ih => exact .virtualMutLoanSkip hv (ih hΩ')
  | virtualMutLoanDeadLeft hv hd hs => exact .virtualMutLoanDeadLeft hv hd hs
  | shrLoan hv hτ hle _ ih => exact .shrLoan hv hτ hle (ih hΩ')
  | box hv hτ _ ih => exact .box hv hτ (ih hΩ')
  | botBot hv hτ hc => exact .botBot hv hτ hc
  | botEnter hv _ ih => exact .botEnter hv (ih hΩ')
  | bot hτ _ hc ih => exact .bot hτ (ih hΩ') hc
  | mutBorrowDeadRight hτ _ hd hc ih =>
      exact .mutBorrowDeadRight hτ (ih hΩ') hd hc
  | shrBorrowDeadRight hτ _ hd hc ih =>
      exact .shrBorrowDeadRight hτ (ih hΩ') hd hc
  | mutLoanDeadLeft hv hd hs => exact .mutLoanDeadLeft hv hd hs
  | shrLoanLeft hv _ ih => exact .shrLoanLeft hv (ih hΩ')
  | mutLoanRight hτ _ ih => exact .mutLoanRight hτ (ih hΩ')
  | shrLoanDeadRight hτ hd _ ih => exact .shrLoanDeadRight hτ hd (ih hΩ')

theorem Env.WellFormed.pushAnon_of_consAnon {Γ : LftCtx} {Ω : Env}
    {τ : BC.Value} {v : Value}
    (hwf : Env.WellFormed Γ (Env.consAnon v Ω)) :
    Env.WellFormed Γ (Ω.pushAnon τ v) := by
  have hmap : (Env.consAnon v Ω).MutLoansInto (Ω.pushAnon τ v) := by
    constructor
    · intro π ℓ α_s α τ_s τ_f hread
      exact ⟨π, hread.consAnon_to_pushAnon⟩
    · ext ℓ
      simp only [Env.loanSet, Env.loans, Env.consAnon, Env.pushAnon,
        List.flatMap_cons, List.mem_toFinset, List.mem_append]
  refine {
    lftWf := hwf.lftWf
    bindingsWt := ?_
    mlToMb := ?_
    mbToMl := ?_
    borrowPromiseCompat := ?_
    allLive := ?_
    mlUnique := ?_
    mbUnique := ?_
    slUnique := ?_
    sbToSl := ?_
  }
  · intro q hq
    simp only [Env.pushAnon, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact (hwf.bindingsWt
        (⟨.anon, .bot (.lit .bool)⟩, v) List.mem_cons_self).mapEnv hmap
    · exact (hwf.bindingsWt _ (List.mem_cons_of_mem _ hq)).mapEnv hmap
  · intro π_l ℓ α_s α τ_s τ_f hEl
    obtain ⟨π_b, β, τ_p, v_cur, τ_c, hEb, hto, hd, hrel⟩ :=
      hwf.mlToMb hEl.pushAnon_to_consAnon
    exact ⟨π_b, β, τ_p, v_cur, τ_c, hEb.consAnon_to_pushAnon, hto, hd, hrel⟩
  · intro π_b ℓ β τ_p v_cur hEb
    obtain ⟨π_l, α_s, α, τ_s, τ_f, τ_c, hEl, hto, hd, hrel⟩ :=
      hwf.mbToMl hEb.pushAnon_to_consAnon
    exact ⟨π_l, α_s, α, τ_s, τ_f, τ_c,
      hEl.consAnon_to_pushAnon, hto, hd, hrel⟩
  · intro π ℓ β τ_p v_cur hEb
    exact hwf.borrowPromiseCompat hEb.pushAnon_to_consAnon
  · intro q hq
    simp only [Env.pushAnon, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact hwf.allLive
        (⟨.anon, .bot (.lit .bool)⟩, v) List.mem_cons_self
    · exact hwf.allLive _ (List.mem_cons_of_mem _ hq)
  · intro π π' ℓ α_s α α'_s α' τ_s τ_f τ'_s τ'_f h h'
    exact hwf.mlUnique h.pushAnon_to_consAnon h'.pushAnon_to_consAnon
  · intro π π' ℓ β β' τ_p τ_p' v₁ v₂ h h'
    exact hwf.mbUnique h.pushAnon_to_consAnon h'.pushAnon_to_consAnon
  · intro π π' ℓ α α' v₁ v₂ h h'
    exact hwf.slUnique h.pushAnon_to_consAnon h'.pushAnon_to_consAnon
  · intro π_b ℓ P α τ_b hEb
    obtain ⟨π_l, π', β, v_l, v', hEl, hd, hle, hpe, hsub⟩ :=
      hwf.sbToSl hEb.pushAnon_to_consAnon
    exact ⟨π_l, π', β, v_l, v', hEl.consAnon_to_pushAnon, hd, hle,
      hpe.consAnon_to_pushAnon,
      ⟨hsub.1.consAnon_to_pushAnon, hsub.2⟩⟩

theorem EnvWrite.consAnonList {Ω Ω' : Env} {held : List Value} {i : Nat}
    {Pi : BC.PathElems} {v : Value}
    (h : EnvWrite Ω ⟨i, Pi⟩ v Ω') :
    EnvWrite (Env.consAnonList held Ω) ⟨held.length + i, Pi⟩ v
      (Env.consAnonList held Ω') := by
  cases h with
  | base hlook hwrite hΩ =>
      subst hΩ
      exact EnvWrite.base ((lookup_consAnonList held Ω i).trans hlook) hwrite
        (update_consAnonList held Ω i _).symm

theorem Env.VmlTyped.assign_swap {Γ : LftCtx} {Ω Ω' : Env} {p : BC.Place}
    {v_rv v_dest : Value} {i : Nat} {Pi : BC.PathElems} {τ_dest : BC.Value}
    (hvml : Env.VmlTyped Γ (Env.consAnon v_rv Ω))
    (hpl : Place Γ Ω p .mut v_dest ⟨i, Pi⟩)
    (hwr : EnvWrite Ω ⟨i, Pi⟩ v_rv Ω') :
    Env.VmlTyped Γ (Ω'.pushAnon τ_dest v_dest) := by
  /- BLOCKER (documented, not a rule/invariant issue): this is an assignment "swap" — `v_rv`
     (held anonymously at position 0) moves into place at `⟨i, Pi⟩` (replacing `v_dest`), while
     `v_dest` is pushed as a fresh anonymous binding. Since both `v_rv` and `v_dest` are
     *pre-existing* values (merely repositioned, not fresh), the combined environment's loan set
     should be unchanged (no growth) — but transporting `hvml`'s witnesses (stated for
     `Env.consAnon v_rv Ω`) to the swapped/pushed environment
     `(Ω.update i _).pushAnon τ_dest v_dest` needs an `Env.MutLoansInto` instance for this
     specific combined move+swap+push operation, which does not currently exist (it would need to
     compose the `Env.mutLoansInto_move_relocate`/`_move_restore`-style reasoning with a
     position-0-to-position-i repositioning, a genuinely new lemma not yet built). `HasType.mapEnv`
     is available but requires exactly that missing `MutLoansInto` instance. Left as a documented
     sorry; the commented-out proof below is otherwise structurally complete (its only gap is
     precisely this environment-transport step, at each `hvml (...)` application). -/
  sorry
/-
  cases hpl with
  | base hfind hlook hpe =>
      obtain ⟨Pi₀, hπ, hread_dest⟩ := place_mut_read hpe rfl
      simp only [BC.Path.mk.injEq, List.nil_append] at hπ
      obtain ⟨rfl, rfl⟩ := hπ
      cases hwr with
      | base hlook_w hwrite hΩ' =>
          have hroot := Option.some.inj (hlook.symm.trans hlook_w)
          subst hroot
          subst hΩ'
          intro π α_s α w τ_s τ_f hread
          have hread' := EnvRead.pushAnon_to_consAnon hread
          obtain ⟨pos, R⟩ := π
          cases pos with
          | zero =>
              rw [consAnon_envRead_zero] at hread'
              have hold : EnvRead Ω ⟨i, Pi ++ R⟩
                  (.virtualMutLoan α_s α w τ_s τ_f) :=
                EnvRead.base hlook (hread_dest.toRead.append hread')
              exact hvml ((consAnon_envRead_succ (v := v_rv)).mpr hold)
          | succ k =>
              rw [consAnon_envRead_succ] at hread'
              by_cases hk : k = i
              · subst k
                cases hread' with
                | base hlook' hread_out =>
                    rw [Env.lookup_update_self hlook_w] at hlook'
                    injection hlook' with hout
                    subst hout
                    rcases write_readI hwrite hread_out with
                      ⟨hdis, hread_old⟩ |
                      ⟨St, hR, hread_new⟩ |
                      ⟨St, hPi, hSt, mid, hread_mid, hwrite_mid⟩
                    · exact hvml ((consAnon_envRead_succ (v := v_rv)).mpr
                        (EnvRead.base hlook hread_old))
                    · subst hR
                      exact hvml ((consAnon_envRead_zero).mpr hread_new)
                    · have hpre : R <+: Pi := ⟨St, hPi.symm⟩
                      have hne : R ≠ Pi := by
                        rintro rfl
                        exact hSt (by simpa using hPi.symm)
                      have hdesc :=
                        ancestor_descendable hread_dest hread_mid hpre hne
                      rcases write_out_descendable hwrite_mid hSt hdesc with
                        ⟨x, hx⟩ | ⟨a, b, c, d, hx⟩ |
                        ⟨x, σ, hx⟩ | ⟨a, b, hx⟩
                      · simp at hx
                      · simp at hx
                      · simp at hx
                      · simp at hx
              · cases hread' with
                | base hlook' hread_out =>
                    rw [Env.lookup_update_ne (fun heq => hk heq.symm)] at hlook'
                    exact hvml ((consAnon_envRead_succ (v := v_rv)).mpr
                      (EnvRead.base hlook' hread_out))
-/
theorem Env.VmlLinked.assign_swap {Γ : LftCtx} {Ω Ω' : Env} {p : BC.Place}
    {v_rv v_dest : Value} {i : Nat} {Pi : BC.PathElems} {τ_dest : BC.Value}
    (hvml : Env.VmlLinked Γ (Env.consAnon v_rv Ω))
    (hpl : Place Γ Ω p .mut v_dest ⟨i, Pi⟩)
    (hwr : EnvWrite Ω ⟨i, Pi⟩ v_rv Ω') :
    Env.VmlLinked Γ (Ω'.pushAnon τ_dest v_dest) := by
  cases hpl with
  | base hfind hlook hpe =>
      obtain ⟨Pi₀, hπ, hread_dest⟩ := place_mut_read hpe rfl
      simp only [BC.Path.mk.injEq, List.nil_append] at hπ
      obtain ⟨rfl, rfl⟩ := hπ
      cases hwr with
      | base hlook_w hwrite hΩ' =>
          have hroot := Option.some.inj (hlook.symm.trans hlook_w)
          subst hroot
          subst hΩ'
          intro π α_s α w τ_s τ_f hread
          have hread' := EnvRead.pushAnon_to_consAnon hread
          obtain ⟨pos, R⟩ := π
          cases pos with
          | zero =>
              rw [consAnon_envRead_zero] at hread'
              have hold : EnvRead Ω ⟨i, Pi ++ R⟩
                  (.virtualMutLoan α_s α w τ_s τ_f) :=
                EnvRead.base hlook (hread_dest.toRead.append hread')
              exact hvml ((consAnon_envRead_succ (v := v_rv)).mpr hold)
          | succ k =>
              rw [consAnon_envRead_succ] at hread'
              by_cases hk : k = i
              · subst k
                cases hread' with
                | base hlook' hread_out =>
                    rw [Env.lookup_update_self hlook_w] at hlook'
                    injection hlook' with hout
                    subst hout
                    rcases write_readI hwrite hread_out with
                      ⟨hdis, hread_old⟩ |
                      ⟨St, hR, hread_new⟩ |
                      ⟨St, hPi, hSt, mid, hread_mid, hwrite_mid⟩
                    · exact hvml ((consAnon_envRead_succ (v := v_rv)).mpr
                        (EnvRead.base hlook hread_old))
                    · subst hR
                      exact hvml ((consAnon_envRead_zero).mpr hread_new)
                    · have hpre : R <+: Pi := ⟨St, hPi.symm⟩
                      have hne : R ≠ Pi := by
                        rintro rfl
                        exact hSt (by simpa using hPi.symm)
                      have hdesc :=
                        ancestor_descendable hread_dest hread_mid hpre hne
                      rcases write_out_descendable hwrite_mid hSt hdesc with
                        ⟨x, hx⟩ | ⟨a, b, c, d, hx⟩ |
                        ⟨x, σ, hx⟩ | ⟨a, b, hx⟩
                      · simp at hx
                      · simp at hx
                      · simp at hx
                      · simp at hx
              · cases hread' with
                | base hlook' hread_out =>
                    rw [Env.lookup_update_ne (fun heq => hk heq.symm)] at hlook'
                    exact hvml ((consAnon_envRead_succ (v := v_rv)).mpr
                      (EnvRead.base hlook' hread_out))

/-- Exact assignment simulation. The displaced destination is moved to a held binding, the two
    held values are swapped, and the rvalue is safely restored into the destination. -/
theorem assign_core_sim {Γ : LftCtx} {Ω : Env} {s : BC.Statement}
    {Γ' : LftCtx} {Ω_r' : BC.Env}
    (hinv : Env.CoreSimInvariant Γ [] Ω)
    (hbc : BC.EvalStmt Γ Ω.toBC s Γ' Ω_r') :
    CoreStmtSim Γ Ω s Γ' Ω_r' := by
  /- BLOCKER (documented, not a rule/invariant issue): this top-level assignment-simulation
     orchestrator is blocked by several compounding drifts from the current definitions, on top
     of the two already-documented blockers it calls (`Env.VmlTyped.assign_swap`,
     `Env.AnonDroppable.pushAnon`, both above in this file):
     - `Env.CoreSimInvariant`'s destructuring `⟨hwf₁, hlink₁, hvml₁, hanon₁⟩` no longer matches:
       the last component is now a *pair* `Env.VirtualBottomPartiallyForgettable Γ' ... ∧
       Env.AnonDroppable Γ' Ω₁`, not a single `Env.AnonDroppable` — the invariant apparently grew
       an extra tracked component that this proof does not yet destructure.
     - `Forgettable Γ Ω track v`'s constructor no longer accepts the bare
       `⟨τ_dest, hto_dest, hdrop⟩` triple used to build a `Forgettable` witness.
     - `WellTyped` now takes an explicit `Env` argument throughout (mechanical fix, as elsewhere
       in this file), needed for `hwt_rv`/`hvml_rv` here too.
     Given the scale of these compounding drifts plus the two independently-documented upstream
     blockers, this was not attempted further; left as a documented sorry. The commented-out body
     below reflects the pre-drift proof structure and is kept for reference — every step from
     `wf_move_relocate`/`swap_heads`/`wf_move_restore`/`pushAnon_of_consAnon` onward remains valid
     in spirit, only the destructuring/argument shapes above need updating once the upstream
     blockers are resolved. -/
  sorry
/-
  cases hbc with
  | @assign p rv τ_rv Ω_r₁ τ_dest π_dest Ω_r₂
      hs hrv hacc hassign hdrop hcompat hwr hΓ hΩ =>
      subst hs; subst hΓ; subst hΩ
      obtain ⟨Ω₁, v_rv, hrv_l, hinv₁, hΩ₁, hto_rv⟩ :=
        rvalue_core_sim hrv hinv
      rw [← hΩ₁] at hacc hwr
      obtain ⟨hwf₁, hlink₁, hvml₁, hanon₁⟩ := hinv₁
      obtain ⟨i, Pi⟩ := π_dest
      obtain ⟨v_dest, i_l, hpl, hto_dest, hal_dest⟩ :=
        access_toBC_mut_held (held := [v_rv]) hwf₁ hacc
      have hassign_dest : v_dest.isAssignable = true := by
        rw [toBC_isAssignable hto_dest]
        exact hassign
      have hcompat_l : Compat v_rv v_dest :=
        ⟨τ_rv, τ_dest, hto_rv, hto_dest, hcompat⟩
      obtain ⟨Ω₂, hwl⟩ := writeExists_of_place hpl v_rv
      have hΩ₂ := envWrite_toBC hpl hacc hwl hwr hto_rv
      refine ⟨Ω₂.pushAnon τ_dest v_dest,
        EvalStmt.assign rfl hrv_l hpl hassign_dest hto_dest
          ⟨τ_dest, hto_dest, hdrop⟩ hcompat_l hwl rfl rfl,
        ?_, by simpa using hΩ₂⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · change Env.WellFormed Γ' (Ω₂.pushAnon τ_dest v_dest)
        change Env.WellFormed Γ' (Env.consAnon v_rv Ω₁) at hwf₁
        change Env.VmlTyped Γ' (Env.consAnon v_rv Ω₁) at hvml₁
        have hwt_rv : WellTyped Γ' v_rv :=
          hwf₁.bindingsWt _ List.mem_cons_self
        have hal_rv : Value.AllLive Γ' v_rv :=
          hwf₁.allLive _ List.mem_cons_self
        have hvml_rv : v_rv.VmlTyped Γ' :=
          Env.VmlTyped.value_of_envRead hvml₁
            (EnvRead.base (π := ⟨0, []⟩) (consAnon_lookup_zero _ _)
              (Read.base rfl rfl))
        have hsafe_rv : v_rv.AssignmentSafe :=
          Value.assignmentSafe_of_wellTyped hwf₁.lftWf hwt_rv hal_rv hvml_rv
            hto_rv hrv.result_moveable
        obtain ⟨Ω_b, hbot⟩ := writeExists_of_place hpl (.bot none τ_dest)
        have hpl_held := place_mut_lift (held := [v_rv]) hpl
        have hbot_held := hbot.consAnonList (held := [v_rv])
        have hwf_moved :
            Env.WellFormed Γ'
              (Env.consAnon v_dest (Env.consAnon v_rv Ω_b)) := by
          change WellFormedVal Γ' v_dest (Env.consAnonList [v_rv] Ω_b)
          exact wf_move_relocate hwf₁ hpl_held hto_dest hbot_held hacc.bot_not_mem
        have hvml_moved :
            Env.VmlTyped Γ'
              (Env.consAnon v_dest (Env.consAnon v_rv Ω_b)) := by
          change Env.VmlTyped Γ'
            (Env.consAnon v_dest (Env.consAnonList [v_rv] Ω_b))
          exact hvml₁.move_relocate hpl_held hbot_held
        have hwf_swapped := hwf_moved.swap_heads
        have hvml_swapped :
            Env.VmlTyped Γ' (Env.consAnon v_rv (Env.consAnon v_dest Ω_b)) :=
          Env.VmlTyped.swap_heads hvml_moved
        cases hpl with
        | base hfind hlook_dest hpe =>
          obtain ⟨Pi₀, hπ, hread_dest⟩ := place_mut_read hpe rfl
          simp only [BC.Path.mk.injEq, List.nil_append] at hπ
          obtain ⟨rfl, rfl⟩ := hπ
          cases hwl with
          | @base old_new out_new hlook_new hwrite_new hΩ₂ =>
            have hroot_new := Option.some.inj (hlook_dest.symm.trans hlook_new)
            subst hroot_new
            cases hbot with
            | @base old_bot out_bot hlook_bot hwrite_bot hΩ_b =>
              have hroot_bot := Option.some.inj (hlook_dest.symm.trans hlook_bot)
              subst hroot_bot
              subst hΩ₂; subst hΩ_b
              have hread_new : MutRead out_new Pi v_rv :=
                hread_dest.write_new hwrite_new
              have hlook_new' :
                  (Env.consAnon v_dest (Ω₁.update i_l out_new)).lookup (i_l + 1) =
                    some out_new := by
                exact (consAnon_lookup_succ v_dest (Ω₁.update i_l out_new) i_l).trans
                  (Env.lookup_update_self (t' := out_new) hlook_dest)
              have hwrite_restore : Write out_new Pi (.bot none τ_dest) out_bot :=
                hwrite_new.replace hwrite_bot
              have hrestore :
                  EnvWrite (Env.consAnon v_dest (Ω₁.update i_l out_new))
                    ⟨i_l + 1, Pi⟩ (.bot none τ_dest)
                    (Env.consAnon v_dest (Ω₁.update i_l out_bot)) := by
                exact EnvWrite.base hlook_new' hwrite_restore
                  (calc
                    Env.consAnon v_dest (Ω₁.update i_l out_bot) =
                        Env.consAnon v_dest
                          ((Ω₁.update i_l out_new).update i_l out_bot) := by
                            rw [Env.update_override hlook_dest]
                    _ = (Env.consAnon v_dest (Ω₁.update i_l out_new)).update
                        (i_l + 1) out_bot :=
                      (update_consAnon v_dest (Ω₁.update i_l out_new) i_l out_bot).symm)
              have hwf_restored :=
                wf_move_restore hwf_swapped hvml_swapped hlook_new' hread_new
                  hto_rv hsafe_rv (BC.Compat.toShape hcompat).symm
                  hrestore hacc.bot_not_mem
              exact Env.WellFormed.pushAnon_of_consAnon hwf_restored
      · change Env.VmlLinked Γ' (Ω₂.pushAnon τ_dest v_dest)
        change Env.VmlLinked Γ' (Env.consAnon v_rv Ω₁) at hlink₁
        exact hlink₁.assign_swap hpl hwl
      · change Env.VmlTyped Γ' (Ω₂.pushAnon τ_dest v_dest)
        change Env.VmlTyped Γ' (Env.consAnon v_rv Ω₁) at hvml₁
        exact hvml₁.assign_swap hpl hwl
      · exact Env.AnonDroppable.pushAnon
          (hanon₁.write_place hpl hwl) ⟨τ_dest, hto_dest, hdrop⟩

-/

end BorrowCheck.LLBCA
