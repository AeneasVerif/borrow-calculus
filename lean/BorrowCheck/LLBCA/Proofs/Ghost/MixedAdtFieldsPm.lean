/-
  BorrowCheck.LLBCA.Proofs.Ghost.MixedAdtFieldsPm — the field substitution at `±` (H1, RC-15).

  P-sub at every polarity (`SubtypeMixed.toSharedRecPol`, the `∘` proof
  `SubtypeMixed.toSharedRec` read at `ε`); the mixed variance soundness at `ε ∉ {∘, +}` for the
  instances of a declared type whose guarded type arguments are also related in `Γ` (RC-15);
  and H1: the instantiated fields of two ADT types related at `±Γ` are related at `±Γ`.
-/
module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedAdtFields
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedVarianceFull
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedTransportPol
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedTransFreeCost
public import BorrowCheck.BC.Proofs.DeepTF.Defs

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **P-sub at every polarity**: the mixed subtyping of a well-formed type implies its mixed
    shared subtyping at the same `G` and `ε` (`SubtypeMixed.toSharedRec` at `ε`). -/
theorem SubtypeMixed.toSharedRecPol {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {Α : BC.LftSet} {v₀ v₁ : BC.Value}
    (h : SubtypeMixed D Δ Γ G ε Α v₀ v₁) (h₀ : v₀.WellFormedL D Δ.toBC)
    (hc : v₀.Closed := by lcv_close) :
    SharedSubtypeMixed D Δ Γ G ε v₀ v₁ := by
  have h₁ : v₁.WellFormedL D Δ.toBC := (h.pkill.toKill.wellFormedL_iff hD hc).mp h₀
  have hc₁ : v₁.Closed := (h.pkill.toKill.closed_iff hD).mp hc
  refine @SubtypeMixed.rec D Δ
    (motive_1 := fun Γ G ε _ v₀ v₁ _ => v₀.Closed → v₁.Closed →
      v₀.WellFormedL D Δ.toBC → v₁.WellFormedL D Δ.toBC → SharedSubtypeMixed D Δ Γ G ε v₀ v₁)
    (motive_2 := fun Γ G ε p τ τ' _ => τ.Closed → τ'.Closed →
      τ.WellFormedL D Δ.toBC → τ'.WellFormedL D Δ.toBC → SharedSubtypeMixedV D Δ Γ G ε p τ τ')
    (motive_3 := fun _ _ _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
    ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoan
    ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame
    ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct ?fnPtr ?fnPtrPos ?fnPtrLink ?fnPtrNegKill ?fnPtrNegLocal ?symbolicElim ?symbolicSubtype
    ?ifThenElse ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
    ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fSymbolic ?fIfThenElse
    _ _ _ _ _ _ h hc hc₁ h₀ h₁
  case literalValue => intros; exact .literalValue (by assumption) (by assumption)
  case fnPtrPos =>
    intros; rename_i βs hεm hv₀ hv₁ hlen hfr hC' hΓ' hC hsat _ _ ihargs ihret hc₀ hc₁ hw₀ hw₁
    subst hv₀ hv₁
    have hn : βs.length = _ := hfr.1
    obtain ⟨hcs₀, hcr₀⟩ := BC.Value.fnPtr_openBody_closed hc₀ hn
    obtain ⟨hcs₁, hcr₁⟩ := BC.Value.fnPtr_openBody_closed hc₁ hn
    obtain ⟨-, hws₀, hwr₀⟩ := BC.Value.WellFormedL.fnPtr_open hD hw₀ hc₀ (βs.map some)
      (by simpa using hn)
    obtain ⟨-, hws₁, hwr₁⟩ := BC.Value.WellFormedL.fnPtr_open hD hw₁ hc₁ (βs.map some)
      (by simpa using hn)
    exact .fnPtrPos hεm rfl rfl hlen hfr hC' hΓ' hC hsat
      (fun k hk => ihargs k hk (hcs₁ _ (List.getElem_mem (by omega)))
        (hcs₀ _ (List.getElem_mem hk)) (hws₁ _ (List.getElem_mem (by omega)))
        (hws₀ _ (List.getElem_mem hk)))
      (ihret hcr₀ hcr₁ hwr₀ hwr₁)
  case fnPtrLink =>
    intros; rename_i hv₀ hv₁ _ ih hc₀ hc₁ hw₀ hw₁
    exact .fnPtrLink hv₀ hv₁ (ih hc₀ hc₁ hw₀ hw₁)
  case fnPtrNegKill =>
    intros; rename_i hv₀ hv₁ hG₀ hfn hpure hprot hc₀ _ hw₀ _
    exact .fnPtrNegKill hv₀ hv₁ hG₀ (hfn.toSharedRec hD hw₀ hc₀) hpure hprot
  case fnPtrNegLocal =>
    intros; rename_i hv₀ hv₁ hfn hc₀ _ hw₀ _
    exact .fnPtrNegLocal hv₀ hv₁ (hfn.toSharedRec hD hw₀ hc₀)
  case symbolicElim => intros; exact .symbolicElim (by assumption) (by assumption)
  case symbolicSubtype =>
    intros; rename_i he₀ he₁ _ ih _ _ _ _
    exact .symbolicSubtype he₀ he₁ (ih (by lcv_close) (by lcv_close) (by simp) (by simp))
  case ifThenElse =>
    intros; rename_i he₀ he₁ _ _ ih₀ ih₁ _ _ hw₀ hw₁
    subst he₀; subst he₁
    rw [BC.Value.WellFormedL.ifThenElse_iff] at hw₀ hw₁
    exact .ifThenElse rfl rfl (ih₀ (by lcv_close) (by lcv_close) hw₀.2.1 hw₁.2.1)
      (ih₁ (by lcv_close) (by lcv_close) hw₀.2.2 hw₁.2.2)
  case resLoan =>
    intros; rename_i he₀ he₁ hα hβ hp _ _ _ ihc ihf _ _ hw₀ hw₁
    subst he₀; subst he₁
    rw [BC.Value.WellFormedL.resLoan_iff] at hw₀ hw₁
    exact .resLoan rfl rfl hα hβ (hp.pkill.toKill.toCompatRec hD hw₁.2.2.1).symm
      (ihc (by lcv_close) (by lcv_close) hw₀.2.2.2.1 hw₁.2.2.2.1)
      (ihf (by lcv_close) (by lcv_close) hw₀.2.2.2.2 hw₁.2.2.2.2)
  case resBorrow =>
    intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf _ _ hw₀ hw₁
    subst he₀; subst he₁
    rw [BC.Value.WellFormedL.resBorrow_iff] at hw₀ hw₁
    exact .resBorrow rfl rfl hα hβ (ihp (by lcv_close) (by lcv_close) hw₀.2.1 hw₁.2.1)
      (ihf (by lcv_close) (by lcv_close) hw₁.2.2 hw₀.2.2)
  case resLoanActivate =>
    intros; rename_i he₀ he₁ hd hcf _ _ _ _ hw _
    subst he₀
    exact .resLoanActivate rfl he₁ hd (BC.Value.WellFormedL.resLoan_iff.mp hw).1 hcf
  case resBorrowActivate =>
    intros; rename_i he₀ he₁ hd _ _ _ _; exact .resBorrowActivate he₀ he₁ hd
  case resLoanDeadRight =>
    intros; rename_i he₀ he₁ hd hpc hcf _ _ _ _; exact .resLoanDeadRight he₀ he₁ hd hpc hcf
  case resBorrowRight => intros; rename_i he₀ he₁ _ _ _ _; exact .resBorrowRight he₀ he₁
  case refl => intros; rename_i he₀ _ _ _ _; subst he₀; exact .refl rfl
  case transRule =>
    intros; rename_i hs₀ _ ih₀ ih₁ hc₀ hc₂ hw₀ hw₂
    have hwm := (hs₀.pkill.toKill.wellFormedL_iff hD hc₀).mp hw₀
    have hcm := (hs₀.pkill.toKill.closed_iff hD).mp hc₀
    exact .transRule (ih₀ hc₀ hcm hw₀ hwm) (ih₁ hcm hc₂ hwm hw₂)
  case mutBorrow =>
    intros; rename_i he0 he1 hle _ _ ihp ihc _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.mutBorrow_iff] at hw₀ hw₁
    exact .mutBorrow rfl rfl hle (ihp (by lcv_close) (by lcv_close) hw₁.2.1 hw₀.2.1)
      (ihc (by lcv_close) (by lcv_close) hw₀.2.2 hw₁.2.2)
  case shrBorrow =>
    intros; rename_i he0 he1 hle hss _ _ _ _; exact .shrBorrow he0 he1 hle hss
  case mutLoan =>
    intros; rename_i he0 he1 hle _ ih _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.mutLoan_iff] at hw₀ hw₁
    exact .mutLoan rfl rfl hle (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case shrLoan =>
    intros; rename_i he0 he1 _ _ ih _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.shrLoan_iff] at hw₀ hw₁
    exact .shrLoan rfl rfl (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case shrLoanSubsumed =>
    intros; rename_i he0 he1 _ _ _ ih _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.shrLoan_iff] at hw₀
    exact .shrLoanLeft rfl rfl (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case box =>
    intros; rename_i he0 he1 _ ih _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.box_iff] at hw₀ hw₁
    exact .box rfl rfl (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case tuple =>
    intros; rename_i he0 he1 hlen _ ih _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.tuple_iff] at hw₀ hw₁
    exact .tuple rfl rfl hlen (fun i hi =>
      ih i hi (by lcv_close) (by lcv_close) (hw₀ _ (List.getElem_mem hi))
        (hw₁ _ (List.getElem_mem (by omega))))
  case bot =>
    intros; rename_i he0 he1 _ hcompat _ _ _ _ _; exact .bot he0 he1 hcompat.symm
  case mutLoanDeadLeft =>
    intros; rename_i he0 he1 hdead _ ih _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.mutLoan_iff] at hw₀
    exact .mutLoanDeadLeft rfl rfl hdead (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case shrLoanDeadLeft =>
    intros; rename_i he0 he1 _ _ ih _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.shrLoan_iff] at hw₀
    exact .shrLoanLeft rfl rfl (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case mutLoanRight =>
    intros; rename_i he0 he1 _ _ ih _ _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.mutLoan_iff] at hw₁
    exact .mutLoanRight rfl rfl (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case mutLoanSame =>
    intros; rename_i he0 he1 _ ih _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.mutLoan_iff] at hw₁
    exact .mutLoanRight rfl rfl
      ((ih (by lcv_close) (by lcv_close) hw₀ hw₁).transport_pol (BC.Ctx.Le.kill_self _ _)
        (KillSubPol.of_killSub (KillSub.of_le_sub (BC.Ctx.Le.kill_self _ _) subset_rfl))
        (Polarity.TransRel.refl _ _))
  case shrLoanRight =>
    intros; rename_i he0 he1 _ ih _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.shrLoan_iff] at hw₁
    exact .shrLoanRight rfl rfl (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case adt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hlft _ hbc ih _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.adt_iff] at hw₀ hw₁
    exact .adt rfl rfl hd hlenα hlenτ hlft
      (fun j hj => ih j hj (by lcv_close) (by lcv_close) (hw₀.2 _ (List.getElem_mem hj))
        (hw₁.2 _ (List.getElem_mem (by omega))))
      (fun j hj hne hg => (hbc j hj hne hg).toSharedRec hD (hw₀.2 _ (List.getElem_mem hj))
        (by lcv_close))
  case cons =>
    intros; rename_i he0 he1 hlenτ hargs hlenυ _ ihυ _ _ hw₀ hw₁
    subst he0; subst he1
    rw [BC.Value.WellFormedL.cons_iff] at hw₀ hw₁
    exact .cons rfl rfl hlenτ hargs hlenυ
      (fun k hk => ihυ k hk (by lcv_close) (by lcv_close) (hw₀.2.2 _ (List.getElem_mem hk))
        (hw₁.2.2 _ (List.getElem_mem (by omega))))
  case consAdt =>
    intros; rename_i he0 he1 hd hlenα hlenτ hargs hn hfields hlenυ _ ihυ _ _ hw₀ hw₁
    subst he0; subst he1; subst hfields
    rw [BC.Value.WellFormedL.cons_iff] at hw₀
    exact .consAdt rfl rfl hd hlenα hlenτ hargs hn rfl hlenυ
      (fun k hk => ihυ k hk (by lcv_close) (by lcv_close) (hw₀.2.2 _ (List.getElem_mem hk))
        (BC.TypeDecl.fieldTypes_wellFormedL hD hd hw₁ k (by omega)))
  case adtStruct =>
    intros; rename_i he0 he1 hd hlenα hone hlenτ hargs hf hlenυ _ ihυ _ _ hw₀ hw₁
    subst he0; subst he1; subst hf
    rw [BC.Value.WellFormedL.cons_iff] at hw₁
    exact .adtStruct rfl rfl hd hlenα hone hlenτ hargs rfl hlenυ
      (fun k hk => ihυ k hk (by lcv_close) (by lcv_close)
        (BC.TypeDecl.fieldTypes_wellFormedL hD hd hw₀ k hk)
        (hw₁.2.2 _ (List.getElem_mem (by omega))))
  case fnPtr =>
    intros; rename_i hε he0 he1 hfn hc₀ _ hw₀ _
    exact .fnPtr hε he0 he1 (hfn.toSharedRec hD hw₀ hc₀)
  case covariant =>
    intros; rename_i _ ih _ _ hw₀ hw₁; exact .covariant (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
  case contravariant =>
    intros; rename_i _ ih _ _ hw₀ hw₁
    exact .contravariant (ih (by lcv_close) (by lcv_close) hw₁ hw₀)
  case invariant =>
    intros; rename_i _ _ ih ih' _ _ hw₀ hw₁
    exact .invariant (ih (by lcv_close) (by lcv_close) hw₀ hw₁)
      (ih' (by lcv_close) (by lcv_close) hw₁ hw₀)
  case fVar => intros; trivial
  case fBox => intros; trivial
  case fLit => intros; trivial
  case fShrBorrow => intros; trivial
  case fBot => intros; trivial
  case fFnPtr => intros; trivial
  case fTuple => intros; trivial
  case fMutLoan => intros; trivial
  case fShrLoan => intros; trivial
  case fMutBorrow => intros; trivial
  case fResBorrow => intros; trivial
  case fResLoan => intros; trivial
  case fAdt => intros; trivial
  case fCons => intros; trivial
  case fStruct => intros; trivial
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial

/-- `SubtypeMixed.toSharedRecPol` at a variance. -/
theorem SubtypeMixedV.toSharedVPol {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {G : Finset BC.Lifetime} {ε : Polarity} {p : BC.Variance} {τ τ' : BC.Value}
    (h : SubtypeMixedV D Δ Γ G ε p τ τ') (hw : τ.WellFormedL D Δ.toBC)
    (hw' : τ'.WellFormedL D Δ.toBC) (hc : τ.Closed) (hc' : τ'.Closed) :
    SharedSubtypeMixedV D Δ Γ G ε p τ τ' := by
  cases h with
  | covariant h => exact .covariant (h.toSharedRecPol hD hw hc)
  | contravariant h => exact .contravariant (h.toSharedRecPol hD hw' hc')
  | invariant h h' => exact .invariant (h.toSharedRecPol hD hw hc) (h'.toSharedRecPol hD hw' hc')

/-- A variable guarded at a position not yet below a guard is guarded at a position below one
    (the rules other than `GuardedTyVar-Var` pass the flag unchanged or set it). -/
theorem GuardedTyVar.flag_true {D : BC.DeclCtx} {b : Bool} {τ : BC.Value} {a : String}
    (h : GuardedTyVar D b τ a) : GuardedTyVar D true τ a := by
  induction h with
  | var _ he => exact .var rfl he
  | box he _ ih => exact .box he ih
  | tuple he hi _ ih => exact .tuple he hi ih
  | mutBorrowPromise he hne h _ => exact .mutBorrowPromise he hne h
  | mutBorrowCurrent he hne h _ => exact .mutBorrowCurrent he hne h
  | mutBorrowRefl he _ ih => exact .mutBorrowRefl he ih
  | shrBorrow he _ ih => exact .shrBorrow he ih
  | mutLoan he _ ih => exact .mutLoan he ih
  | shrLoan he _ ih => exact .shrLoan he ih
  | resBorrowPromise he hne h _ => exact .resBorrowPromise he hne h
  | resBorrowFuture he hne h _ => exact .resBorrowFuture he hne h
  | resBorrowRefl he _ ih => exact .resBorrowRefl he ih
  | resLoanPromise he hne h _ => exact .resLoanPromise he hne h
  | resLoanCurrent he hne h _ => exact .resLoanCurrent he hne h
  | resLoanRefl he _ ih => exact .resLoanRefl he ih
  | resLoanFuture he _ ih => exact .resLoanFuture he ih
  | adtArg he hj _ ih => exact .adtArg he hj ih
  | adtGuarded he hj hd hC hφ hj' hgφ h _ _ => exact .adtGuarded he hj hd hC hφ hj' hgφ h
  | consArg he hj _ ih => exact .consArg he hj ih
  | cons he hk _ ih => exact .cons he hk ih
  | bot he _ ih => exact .bot he ih
  | ifThenElseThen he _ ih => exact .ifThenElseThen he ih
  | ifThenElseElse he _ ih => exact .ifThenElseElse he ih
  | fnPtrParam he hk h _ => exact .fnPtrParam he hk h
  | fnPtrOut he h _ => exact .fnPtrOut he h

/-! The give-back rules read at the flag of the enclosing position (the pre-RC-17 rules) are
    admissible (RC-17b): with equal endpoints by the `-Refl` rule, otherwise by the guarding rule,
    whose flag `true` is implied by any flag (`flag_true`). -/

theorem GuardedTyVar.mutBorrow_of_promise {D : BC.DeclCtx} {b : Bool} {κ : Option BC.LftVar}
    {τ_p τ_c : BC.Value} {a : String} (h : GuardedTyVar D b τ_p a) :
    GuardedTyVar D b (.mutBorrow κ τ_p τ_c) a := by
  by_cases hpc : τ_p = τ_c
  · subst hpc; exact .mutBorrowRefl rfl h
  · exact .mutBorrowPromise rfl hpc h.flag_true

theorem GuardedTyVar.mutBorrow_of_current {D : BC.DeclCtx} {b : Bool} {κ : Option BC.LftVar}
    {τ_p τ_c : BC.Value} {a : String} (h : GuardedTyVar D b τ_c a) :
    GuardedTyVar D b (.mutBorrow κ τ_p τ_c) a := by
  by_cases hpc : τ_p = τ_c
  · subst hpc; exact .mutBorrowRefl rfl h
  · exact .mutBorrowCurrent rfl hpc h.flag_true

theorem GuardedTyVar.resBorrow_of_promise {D : BC.DeclCtx} {b : Bool} {κ κ' : Option BC.LftVar}
    {τ_p τ_f : BC.Value} {a : String} (h : GuardedTyVar D b τ_p a) :
    GuardedTyVar D b (.resBorrow κ τ_p κ' τ_f) a := by
  by_cases hpf : τ_p = τ_f
  · subst hpf; exact .resBorrowRefl rfl h
  · exact .resBorrowPromise rfl hpf h.flag_true

theorem GuardedTyVar.resBorrow_of_future {D : BC.DeclCtx} {b : Bool} {κ κ' : Option BC.LftVar}
    {τ_p τ_f : BC.Value} {a : String} (h : GuardedTyVar D b τ_f a) :
    GuardedTyVar D b (.resBorrow κ τ_p κ' τ_f) a := by
  by_cases hpf : τ_p = τ_f
  · subst hpf; exact .resBorrowRefl rfl h
  · exact .resBorrowFuture rfl hpf h.flag_true

theorem GuardedTyVar.resLoan_of_promise {D : BC.DeclCtx} {b : Bool} {κ κ' : Option BC.LftVar}
    {τ_p τ_c τ_f : BC.Value} {a : String} (h : GuardedTyVar D b τ_p a) :
    GuardedTyVar D b (.resLoan κ τ_p τ_c κ' τ_f) a := by
  by_cases hpc : τ_p = τ_c
  · subst hpc; exact .resLoanRefl rfl h
  · exact .resLoanPromise rfl hpc h.flag_true

theorem GuardedTyVar.resLoan_of_current {D : BC.DeclCtx} {b : Bool} {κ κ' : Option BC.LftVar}
    {τ_p τ_c τ_f : BC.Value} {a : String} (h : GuardedTyVar D b τ_c a) :
    GuardedTyVar D b (.resLoan κ τ_p τ_c κ' τ_f) a := by
  by_cases hpc : τ_p = τ_c
  · subst hpc; exact .resLoanRefl rfl h
  · exact .resLoanCurrent rfl hpc h.flag_true

/-! ### Guarded type arguments: the mixed argument list and the congruence of `substDecl` -/

theorem guardTyArg_map {T_d : BC.TypeDecl} {τs : List BC.Value} {e : BC.Value → BC.Value}
    {a : String} : T_d.tyArg (τs.map e) a = (T_d.tyArg τs a).map e := by
  unfold BC.TypeDecl.tyArg
  cases T_d.typeVars.findIdx? (fun b => b.name = a) with
  | none => rfl
  | some j => simp only [List.getElem?_map]

theorem guardTyArg_congr {T_d : BC.TypeDecl} {τs τs' : List BC.Value} {a : String}
    (h : ∀ j (hj : j < T_d.typeVars.length), (T_d.typeVars[j]).name = a → τs[j]? = τs'[j]?) :
    T_d.tyArg τs a = T_d.tyArg τs' a := by
  unfold BC.TypeDecl.tyArg
  cases hf : T_d.typeVars.findIdx? (fun b => b.name = a) with
  | none => rfl
  | some j =>
      obtain ⟨hj, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
      exact h j hj (by simpa using hp)

/-- `substDecl` only reads the type variables occurring in the declared type
    (`guarded_tyvar(𝒟, true, τ, ·)` reads every position it substitutes). -/
theorem substDecl_congr_guarded {D : BC.DeclCtx} {T_d : BC.TypeDecl} :
    ∀ (N : Nat) (τ : BC.Value), τ.nodes < N →
      ∀ {κs : List (Option BC.LftVar)} {σs σs' : List BC.Value},
      (∀ a, GuardedTyVar D true τ a → T_d.tyArg σs a = T_d.tyArg σs' a) →
      τ.substDecl T_d κs σs = τ.substDecl T_d κs σs' := by
  intro N
  induction N with
  | zero => intro τ hN; exact absurd hN (Nat.not_lt_zero _)
  | succ N IH =>
    intro τ hN κs σs σs' h
    have hmap : ∀ {κs' : List (Option BC.LftVar)} {σs₁ σs₁' : List BC.Value}
        (vs : List BC.Value), BC.Values.nodes vs < N →
        (∀ i (hi : i < vs.length) a, GuardedTyVar D true vs[i] a →
          T_d.tyArg σs₁ a = T_d.tyArg σs₁' a) →
        vs.map (BC.Value.substDecl T_d κs' σs₁) = vs.map (BC.Value.substDecl T_d κs' σs₁') := by
      intro κs' σs₁ σs₁' vs hvs hvi
      apply List.map_congr_left
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      have hle := BC.Values.nodes_getElem_le vs i hi
      exact IH vs[i] (by omega) (hvi i hi)
    cases τ with
    | lit l => simp only [BC.Value.substDecl]
    | var a =>
        simp only [BC.Value.substDecl]
        rw [h a (.var rfl rfl)]
    | tuple vs =>
        simp only [BC.Value.nodes] at hN
        simp only [BC.Value.substDecl]
        rw [hmap vs (by omega) (fun i hi a ha => h a (.tuple rfl hi ha))]
    | mutBorrow κ τ_p τ_c =>
        simp only [BC.Value.nodes] at hN
        simp only [BC.Value.substDecl]
        rw [IH τ_p (by omega) (fun a ha => h a ha.mutBorrow_of_promise),
          IH τ_c (by omega) (fun a ha => h a ha.mutBorrow_of_current)]
    | shrBorrow κ τ₀ =>
        simp only [BC.Value.nodes] at hN
        simp only [BC.Value.substDecl]
        rw [IH τ₀ (by omega) (fun a ha => h a (.shrBorrow rfl ha))]
    | mutLoan κ τ₀ =>
        simp only [BC.Value.nodes] at hN
        simp only [BC.Value.substDecl]
        rw [IH τ₀ (by omega) (fun a ha => h a (.mutLoan rfl ha))]
    | shrLoan κ τ₀ =>
        simp only [BC.Value.nodes] at hN
        simp only [BC.Value.substDecl]
        rw [IH τ₀ (by omega) (fun a ha => h a (.shrLoan rfl ha))]
    | resBorrow κ τ_p κ' τ_f =>
        simp only [BC.Value.nodes] at hN
        simp only [BC.Value.substDecl]
        rw [IH τ_p (by omega) (fun a ha => h a ha.resBorrow_of_promise),
          IH τ_f (by omega) (fun a ha => h a ha.resBorrow_of_future)]
    | resLoan κ τ_p τ_c κ' τ_f =>
        simp only [BC.Value.nodes] at hN
        simp only [BC.Value.substDecl]
        rw [IH τ_p (by omega) (fun a ha => h a ha.resLoan_of_promise),
          IH τ_c (by omega) (fun a ha => h a ha.resLoan_of_current),
          IH τ_f (by omega) (fun a ha => h a (.resLoanFuture rfl ha))]
    | box τ₀ =>
        simp only [BC.Value.nodes] at hN
        simp only [BC.Value.substDecl]
        rw [IH τ₀ (by omega) (fun a ha => h a (.box rfl ha))]
    | adt T κs₀ vs =>
        simp only [BC.Value.nodes] at hN
        simp only [BC.Value.substDecl]
        rw [hmap vs (by omega) (fun i hi a ha => h a (.adtArg rfl hi ha))]
    | cons T n vs us =>
        simp only [BC.Value.nodes] at hN
        simp only [BC.Value.substDecl]
        rw [hmap vs (by omega) (fun i hi a ha => h a (.consArg rfl hi ha)),
          hmap us (by omega) (fun i hi a ha => h a (.cons rfl hi ha))]
    | bot τ₀ =>
        simp only [BC.Value.nodes] at hN
        simp only [BC.Value.substDecl]
        rw [IH τ₀ (by omega) (fun a ha => h a (.bot rfl ha))]
    | fnPtr n C vs τ₀ =>
        simp only [BC.Value.nodes] at hN
        simp only [BC.Value.substDecl]
        rw [hmap (σs₁ := σs.map (BC.Value.shiftLft 0)) (σs₁' := σs'.map (BC.Value.shiftLft 0))
              vs (by omega) (fun i hi a ha => by
                simp only [guardTyArg_map, h a (.fnPtrParam rfl hi ha)]),
          IH τ₀ (by omega) (σs := σs.map (BC.Value.shiftLft 0))
            (σs' := σs'.map (BC.Value.shiftLft 0)) (fun a ha => by
              simp only [guardTyArg_map, h a (.fnPtrOut rfl ha)])]
    | symbolic s l => simp only [BC.Value.substDecl]
    | ifThenElse s τ₀ τ₁ =>
        simp only [BC.Value.nodes] at hN
        simp only [BC.Value.substDecl]
        rw [IH τ₀ (by omega) (fun a ha => h a (.ifThenElseThen rfl ha)),
          IH τ₁ (by omega) (fun a ha => h a (.ifThenElseElse rfl ha))]

open Classical in
/-- The mixed argument list: `σ_j` at the guarded type parameters of `T_d`, `ρ_j` elsewhere. -/
noncomputable def guardMix (D : BC.DeclCtx) (T_d : BC.TypeDecl) (σs ρs : List BC.Value) :
    List BC.Value :=
  List.ofFn (n := σs.length) fun j => if Guarded D T_d j.1 then σs[j] else ρs.getD j.1 σs[j]

theorem guardMix_length {D : BC.DeclCtx} {T_d : BC.TypeDecl} {σs ρs : List BC.Value} :
    (guardMix D T_d σs ρs).length = σs.length := by
  simp only [guardMix, List.length_ofFn]

theorem guardMix_getElem_pos {D : BC.DeclCtx} {T_d : BC.TypeDecl} {σs ρs : List BC.Value}
    {j : Nat} (hj : j < σs.length) (hg : Guarded D T_d j) :
    (guardMix D T_d σs ρs)[j]? = σs[j]? := by
  have hj' : j < (guardMix D T_d σs ρs).length := by rw [guardMix_length]; exact hj
  rw [List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hj]
  simp only [guardMix, List.getElem_ofFn, hg, if_true]
  rfl

theorem guardMix_getElem_neg {D : BC.DeclCtx} {T_d : BC.TypeDecl} {σs ρs : List BC.Value}
    (hlen : σs.length = ρs.length) {j : Nat} (hj : j < σs.length)
    (hg : ¬ Guarded D T_d j) :
    (guardMix D T_d σs ρs)[j]? = ρs[j]? := by
  have hj' : j < (guardMix D T_d σs ρs).length := by rw [guardMix_length]; exact hj
  rw [List.getElem?_eq_getElem hj', List.getElem?_eq_getElem (show j < ρs.length by omega)]
  simp only [guardMix, List.getElem_ofFn, hg, if_false, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show j < ρs.length by omega), Option.getD_some]

theorem guardMix_mem {D : BC.DeclCtx} {T_d : BC.TypeDecl} {σs ρs : List BC.Value}
    (hlen : σs.length = ρs.length) {v : BC.Value} (hv : v ∈ guardMix D T_d σs ρs) :
    v ∈ σs ∨ v ∈ ρs := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  have hj' : j < σs.length := by rw [guardMix_length] at hj; exact hj
  by_cases hg : Guarded D T_d j
  · have h := guardMix_getElem_pos (ρs := ρs) hj' hg
    rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj'] at h
    exact .inl (Option.some.inj h ▸ List.getElem_mem hj')
  · have h := guardMix_getElem_neg hlen hj' hg
    rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (show j < ρs.length by omega)] at h
    exact .inr (Option.some.inj h ▸ List.getElem_mem _)

theorem guardMix_shape {D : BC.DeclCtx} {T_d : BC.TypeDecl} {σs ρs : List BC.Value}
    (hs : σs.map BC.Value.shape = ρs.map BC.Value.shape) :
    (guardMix D T_d σs ρs).map BC.Value.shape = ρs.map BC.Value.shape := by
  have hlen : σs.length = ρs.length := by simpa using congrArg List.length hs
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_map]
  by_cases hj : j < σs.length
  · by_cases hg : Guarded D T_d j
    · rw [guardMix_getElem_pos hj hg]
      have h := congrArg (fun l => l[j]?) hs
      simpa only [List.getElem?_map] using h
    · rw [guardMix_getElem_neg hlen hj hg]
  · rw [List.getElem?_eq_none (by rw [guardMix_length]; omega),
      List.getElem?_eq_none (show ρs.length ≤ j by omega)]

/-- The binder-indexed BC hypothesis on the guarded type arguments (RC-15). -/
def VarGuardHyp (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (T_d : BC.TypeDecl)
    (τs τs' : List BC.Value) : Prop :=
  ∀ j (hj : j < T_d.typeVars.length), Guarded D T_d j →
    BC.SubtypeV D Δ Γ (T_d.typeVars[j]).variance
      ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
      ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))

/-- The data of BC's variance soundness on the mixed argument list `guardMix τs τs'` against
    `τs'`, for a declared type all of whose guarded variables are guarded parameters. -/
private theorem guardMix_data {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {T_d : BC.TypeDecl} (hnd : (T_d.typeVars.map BC.TyVarBinder.name).Nodup)
    {τ : BC.Value}
    (hctx : ∀ a, GuardedTyVar D true τ a → ∀ j (hj : j < T_d.typeVars.length),
      (T_d.typeVars[j]).name = a → Guarded D T_d j)
    {αs : List (Option BC.Lifetime)} {τs τs' : List BC.Value}
    (hg : VarGuardHyp D Δ Γ T_d τs τs') (hok : BC.SubstWfOk D T_d Δ τs τs') :
    τ.substDecl T_d (αs.map BC.LftVar.ofOpt) τs =
        τ.substDecl T_d (αs.map BC.LftVar.ofOpt) (guardMix D T_d τs τs') ∧
      BC.SubstWfOk D T_d Δ (guardMix D T_d τs τs') τs' ∧
      (∀ j (hj : j < T_d.typeVars.length),
        BC.SubtypeV D Δ Γ (T_d.typeVars[j]).variance
          ((T_d.tyArg (guardMix D T_d τs τs') (T_d.typeVars[j]).name).getD
            (.var (T_d.typeVars[j]).name))
          ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))) ∧
      (∀ j (hj : j < T_d.typeVars.length),
        BC.SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
          ((T_d.tyArg (guardMix D T_d τs τs') (T_d.typeVars[j]).name).getD
            (.var (T_d.typeVars[j]).name))
          ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))) := by
  have hlen : τs.length = τs'.length := hok.len.symm.trans hok.len'
  have hcongr : τ.substDecl T_d (αs.map BC.LftVar.ofOpt) τs =
      τ.substDecl T_d (αs.map BC.LftVar.ofOpt) (guardMix D T_d τs τs') :=
    substDecl_congr_guarded _ τ (Nat.lt_succ_self _) fun a ha =>
      guardTyArg_congr fun j hj hname =>
        (guardMix_getElem_pos (hok.len ▸ hj) (hctx a ha j hj hname)).symm
  have hok' : BC.SubstWfOk D T_d Δ (guardMix D T_d τs τs') τs' :=
    ⟨hok.decls, by rw [guardMix_length]; exact hok.len, hok.len',
      fun v hv => (guardMix_mem hlen hv).elim (hok.args v) (hok.args' v), hok.args',
      guardMix_shape hok.shape,
      fun v hv => (guardMix_mem hlen hv).elim (hok.closed v) (hok.closed' v), hok.closed'⟩
  have hargs : ∀ j (hj : j < T_d.typeVars.length),
      (T_d.tyArg (guardMix D T_d τs τs') (T_d.typeVars[j]).name =
          T_d.tyArg τs (T_d.typeVars[j]).name ∧ Guarded D T_d j) ∨
        T_d.tyArg (guardMix D T_d τs τs') (T_d.typeVars[j]).name =
          T_d.tyArg τs' (T_d.typeVars[j]).name := by
    intro j hj
    rw [BC.TypeDecl.tyArg_getElem hnd hj, BC.TypeDecl.tyArg_getElem hnd hj,
      BC.TypeDecl.tyArg_getElem hnd hj]
    by_cases hgj : Guarded D T_d j
    · exact .inl ⟨guardMix_getElem_pos (hok.len ▸ hj) hgj, hgj⟩
    · exact .inr (guardMix_getElem_neg hlen (hok.len ▸ hj) hgj)
  have hwarg : ∀ j (hj : j < T_d.typeVars.length),
      ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)).WellFormedL D Δ ∧
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)).Closed := by
    intro j hj
    have hj' : j < τs.length := hok.len ▸ hj
    rw [BC.TypeDecl.tyArg_getElem hnd hj, List.getElem?_eq_getElem hj', Option.getD_some]
    exact ⟨hok.args _ (List.getElem_mem hj'), hok.closed _ (List.getElem_mem hj')⟩
  refine ⟨hcongr, hok', fun j hj => ?_, fun j hj => ?_⟩
  · rcases hargs j hj with ⟨he, hgj⟩ | he
    · rw [he]; exact hg j hj hgj
    · rw [he]; exact BC.SubtypeV.of_both (.refl rfl) (.refl rfl)
  · rcases hargs j hj with ⟨he, hgj⟩ | he
    · rw [he]; exact (hg j hj hgj).toSharedRec hok.decls (hwarg j hj).1 (hwarg j hj).2
    · rw [he]; exact BC.SharedSubtypeV.of_both (.refl rfl) (.refl rfl)

/-- The binder-indexed BC shared-subtyping hypothesis on the guarded type arguments (RC-18b). -/
def VarGuardSharedHyp (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (T_d : BC.TypeDecl)
    (τs τs' : List BC.Value) : Prop :=
  ∀ j (hj : j < T_d.typeVars.length), Guarded D T_d j →
    BC.SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
      ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
      ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))

/-- BC's subtyping of the guarded type arguments gives their shared subtyping. -/
theorem VarGuardHyp.toShared {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {T_d : BC.TypeDecl} (hnd : (T_d.typeVars.map BC.TyVarBinder.name).Nodup)
    {τs τs' : List BC.Value} (hg : VarGuardHyp D Δ Γ T_d τs τs')
    (hok : BC.SubstWfOk D T_d Δ τs τs') : VarGuardSharedHyp D Δ Γ T_d τs τs' := by
  intro j hj hgj
  have hj' : j < τs.length := hok.len ▸ hj
  have hw : ((T_d.tyArg τs (T_d.typeVars[j]).name).getD
        (.var (T_d.typeVars[j]).name)).WellFormedL D Δ ∧
      ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)).Closed := by
    rw [BC.TypeDecl.tyArg_getElem hnd hj, List.getElem?_eq_getElem hj', Option.getD_some]
    exact ⟨hok.args _ (List.getElem_mem hj'), hok.closed _ (List.getElem_mem hj')⟩
  exact (hg j hj hgj).toSharedRec hok.decls hw.1 hw.2

/-- `guardMix_data` for the shared half, from BC's shared subtyping of the guarded type
    arguments (RC-18b). -/
private theorem guardMix_dataShared {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {T_d : BC.TypeDecl} (hnd : (T_d.typeVars.map BC.TyVarBinder.name).Nodup)
    {τ : BC.Value}
    (hctx : ∀ a, GuardedTyVar D true τ a → ∀ j (hj : j < T_d.typeVars.length),
      (T_d.typeVars[j]).name = a → Guarded D T_d j)
    {αs : List (Option BC.Lifetime)} {τs τs' : List BC.Value}
    (hg : VarGuardSharedHyp D Δ Γ T_d τs τs') (hok : BC.SubstWfOk D T_d Δ τs τs') :
    τ.substDecl T_d (αs.map BC.LftVar.ofOpt) τs =
        τ.substDecl T_d (αs.map BC.LftVar.ofOpt) (guardMix D T_d τs τs') ∧
      BC.SubstWfOk D T_d Δ (guardMix D T_d τs τs') τs' ∧
      (∀ j (hj : j < T_d.typeVars.length),
        BC.SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
          ((T_d.tyArg (guardMix D T_d τs τs') (T_d.typeVars[j]).name).getD
            (.var (T_d.typeVars[j]).name))
          ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))) := by
  have hlen : τs.length = τs'.length := hok.len.symm.trans hok.len'
  have hcongr : τ.substDecl T_d (αs.map BC.LftVar.ofOpt) τs =
      τ.substDecl T_d (αs.map BC.LftVar.ofOpt) (guardMix D T_d τs τs') :=
    substDecl_congr_guarded _ τ (Nat.lt_succ_self _) fun a ha =>
      guardTyArg_congr fun j hj hname =>
        (guardMix_getElem_pos (hok.len ▸ hj) (hctx a ha j hj hname)).symm
  have hok' : BC.SubstWfOk D T_d Δ (guardMix D T_d τs τs') τs' :=
    ⟨hok.decls, by rw [guardMix_length]; exact hok.len, hok.len',
      fun v hv => (guardMix_mem hlen hv).elim (hok.args v) (hok.args' v), hok.args',
      guardMix_shape hok.shape,
      fun v hv => (guardMix_mem hlen hv).elim (hok.closed v) (hok.closed' v), hok.closed'⟩
  refine ⟨hcongr, hok', fun j hj => ?_⟩
  rw [BC.TypeDecl.tyArg_getElem hnd hj, BC.TypeDecl.tyArg_getElem hnd hj]
  by_cases hgj : Guarded D T_d j
  · have h := hg j hj hgj
    rw [BC.TypeDecl.tyArg_getElem hnd hj, BC.TypeDecl.tyArg_getElem hnd hj] at h
    rw [guardMix_getElem_pos (hok.len ▸ hj) hgj]
    exact h
  · rw [guardMix_getElem_neg hlen (hok.len ▸ hj) hgj]
    exact BC.SharedSubtypeV.of_both (.refl rfl) (.refl rfl)

/-- **BC's variance soundness below a guarded position** (regular half): the instances of a
    declared type all of whose guarded variables are guarded parameters are related by BC in
    `Γ` when the lifetime arguments and the guarded type arguments are. -/
theorem WfVariance.substDecl_guarded {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {T_d : BC.TypeDecl} (hnd : (T_d.typeVars.map BC.TyVarBinder.name).Nodup)
    {shared : Bool} {p : BC.Variance} {τ : BC.Value} (h : BC.WfVariance D shared p T_d τ)
    (hsh : shared = false)
    (hctx : ∀ a, GuardedTyVar D true τ a → ∀ j (hj : j < T_d.typeVars.length),
      (T_d.typeVars[j]).name = a → Guarded D T_d j)
    {αs αs' : List (Option BC.Lifetime)} {τs τs' : List BC.Value}
    (hα : ∀ l (hl : l < T_d.lifetimes.length), BC.LftComp Γ (T_d.lifetimes[l]).variance
      (T_d.lftArg αs (T_d.lifetimes[l]).name) (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hg : VarGuardHyp D Δ Γ T_d τs τs') (hok : BC.SubstWfOk D T_d Δ τs τs')
    (hw : τ.WellFormed D T_d.boundTyVarCtx) (ha : τ.ArityOk D) (hne : τ.noEmptyLifetime) :
    BC.SubtypeV D Δ Γ p (τ.substDecl T_d (αs.map BC.LftVar.ofOpt) τs)
      (τ.substDecl T_d (αs'.map BC.LftVar.ofOpt) τs') := by
  obtain ⟨hcongr, hok', hsub, hshr⟩ := guardMix_data (αs := αs) hnd hctx hg hok
  rw [hcongr]
  exact h.substDecl hok'.shape hα hsub hshr hsh hok' hw ha hne

/-- **BC's variance soundness below a guarded position** (shared half). -/
theorem WfVariance.substDeclShared_guarded {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {T_d : BC.TypeDecl} (hnd : (T_d.typeVars.map BC.TyVarBinder.name).Nodup)
    {shared : Bool} {p : BC.Variance} {τ : BC.Value} (h : BC.WfVariance D shared p T_d τ)
    (hctx : ∀ a, GuardedTyVar D true τ a → ∀ j (hj : j < T_d.typeVars.length),
      (T_d.typeVars[j]).name = a → Guarded D T_d j)
    {αs αs' : List (Option BC.Lifetime)} {τs τs' : List BC.Value}
    (hα : ∀ l (hl : l < T_d.lifetimes.length), BC.LftComp Γ (T_d.lifetimes[l]).variance
      (T_d.lftArg αs (T_d.lifetimes[l]).name) (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hg : VarGuardSharedHyp D Δ Γ T_d τs τs') (hok : BC.SubstWfOk D T_d Δ τs τs')
    (hw : τ.WellFormed D T_d.boundTyVarCtx) (ha : τ.ArityOk D) (hne : τ.noEmptyLifetime) :
    BC.SharedSubtypeV D Δ Γ p (τ.substDecl T_d (αs.map BC.LftVar.ofOpt) τs)
      (τ.substDecl T_d (αs'.map BC.LftVar.ofOpt) τs') := by
  obtain ⟨hcongr, hok', hshr⟩ := guardMix_dataShared (αs := αs) hnd hctx hg hok
  rw [hcongr]
  exact h.substDeclShared hok'.shape hα hshr hok' hw ha hne

/-- A guarded variable of a function-pointer type is guarded at any flag. -/
theorem GuardedTyVar.fnPtr_any {D : BC.DeclCtx} {b b' : Bool} {n : Nat}
    {C : List BC.LftVarConstraint} {τs : List BC.Value} {τ : BC.Value} {a : String}
    (h : GuardedTyVar D b (.fnPtr n C τs τ) a) : GuardedTyVar D b' (.fnPtr n C τs τ) a := by
  cases h with
  | fnPtrParam he hk hg => cases he; exact .fnPtrParam rfl hk hg
  | fnPtrOut he hg => cases he; exact .fnPtrOut rfl hg
  | var _ he => cases he
  | box he _ => cases he
  | tuple he _ _ => cases he
  | mutBorrowPromise he _ _ => cases he
  | mutBorrowCurrent he _ _ => cases he
  | mutBorrowRefl he _ => cases he
  | shrBorrow he _ => cases he
  | mutLoan he _ => cases he
  | shrLoan he _ => cases he
  | resBorrowPromise he _ _ => cases he
  | resBorrowFuture he _ _ => cases he
  | resBorrowRefl he _ => cases he
  | resLoanPromise he _ _ => cases he
  | resLoanCurrent he _ _ => cases he
  | resLoanRefl he _ => cases he
  | resLoanFuture he _ => cases he
  | adtArg he _ _ => cases he
  | adtGuarded he _ _ _ _ _ _ _ => cases he
  | consArg he _ _ => cases he
  | cons he _ _ => cases he
  | bot he _ => cases he
  | ifThenElseThen he _ => cases he
  | ifThenElseElse he _ => cases he

/-- P-mono for BC's variance-indexed subtyping in `Γ`, at every polarity but `+`. -/
theorem SubtypeMixedV.of_bc_pol {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {p : BC.Variance} {τ τ' : BC.Value}
    (hε : ∀ Γ_b, ε ≠ .pos Γ_b) (h : BC.SubtypeV D Δ.toBC Γ.toLftCtx p τ τ') :
    SubtypeMixedV D Δ Γ G ε p τ τ' := by
  cases h with
  | covariant h => exact .covariant (SubtypeMixed.of_bc_le_pol hε h (BC.Ctx.Le.refl _))
  | contravariant h => exact .contravariant (SubtypeMixed.of_bc_le_pol hε h (BC.Ctx.Le.refl _))
  | invariant h h' =>
      exact .invariant (SubtypeMixed.of_bc_le_pol hε h (BC.Ctx.Le.refl _))
        (SubtypeMixed.of_bc_le_pol hε h' (BC.Ctx.Le.refl _))

/-- P-mono for BC's variance-indexed shared subtyping in `Γ`, at every polarity but `+`. -/
theorem SharedSubtypeMixedV.of_bc_pol {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {p : BC.Variance} {τ τ' : BC.Value}
    (hε : ∀ Γ_b, ε ≠ .pos Γ_b) (h : BC.SharedSubtypeV D Δ.toBC Γ.toLftCtx p τ τ') :
    SharedSubtypeMixedV D Δ Γ G ε p τ τ' := by
  cases h with
  | covariant h => exact .covariant (SharedSubtypeMixed.of_bc_le_pol hε h (BC.Ctx.Le.refl _))
  | contravariant h =>
      exact .contravariant (SharedSubtypeMixed.of_bc_le_pol hε h (BC.Ctx.Le.refl _))
  | invariant h h' =>
      exact .invariant (SharedSubtypeMixed.of_bc_le_pol hε h (BC.Ctx.Le.refl _))
        (SharedSubtypeMixed.of_bc_le_pol hε h' (BC.Ctx.Le.refl _))

/-- BC's variance-indexed subtyping at a reversed variance. -/
theorem bcSubtypeV_of_reverse {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {p : BC.Variance} {τ τ' : BC.Value} (h : BC.SubtypeV D Δ Γ p.reverse τ τ') :
    BC.SubtypeV D Δ Γ p τ' τ := by
  cases p
  · cases h with | contravariant h₀ => exact .covariant h₀
  · cases h with | covariant h₀ => exact .contravariant h₀
  · cases h with | invariant h₀ h₁ => exact .invariant h₁ h₀

/-- `SubtypeMixedV.adtV` at every polarity: the guarded type arguments are also related by BC
    in `Γ` (RC-15). -/
theorem SubtypeMixedV.adtVPol {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {p : BC.Variance} {U : String} {U_d : BC.TypeDecl}
    {αs αs' : List (Option BC.Lifetime)} {τs τs' : List BC.Value}
    (hd : D.HasTypeDecl U U_d)
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      BC.LftComp Γ.toLftCtx (p.compose (U_d.lftVariance i)) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeMixedV D Δ Γ G ε (p.compose (U_d.tyVarVariance j)) τs[j] τs'[j])
    (hbc : ∀ j (hj : j < τs.length), Guarded D U_d j →
      BC.SubtypeV D Δ.toBC Γ.toLftCtx (p.compose (U_d.tyVarVariance j)) τs[j] τs'[j]) :
    SubtypeMixedV D Δ Γ G ε p (.adt U (αs.map BC.LftVar.ofOpt) τs)
      (.adt U (αs'.map BC.LftVar.ofOpt) τs') := by
  cases p
  · exact .covariant (.adt rfl rfl hd hlenα hlenτ hα hτ (fun j hj _ hg => hbc j hj hg))
  · refine .contravariant (.adt rfl rfl hd hlenα.symm hlenτ.symm ?_ ?_ ?_)
    · intro i hi
      exact BC.LftComp.of_reverse (hα i (by omega))
    · intro j hj
      exact SubtypeMixedV.of_reverse (hτ j (by omega))
    · intro j hj _ hg
      exact bcSubtypeV_of_reverse (hbc j (by omega) hg)
  · refine .invariant (.adt rfl rfl hd hlenα hlenτ ?_ ?_ ?_)
      (.adt rfl rfl hd hlenα.symm hlenτ.symm ?_ ?_ ?_)
    · exact fun i hi => BC.LftComp.of_le BC.Variance.le_invariant (hα i hi)
    · exact fun j hj => SubtypeMixedV.of_le BC.Variance.le_invariant (hτ j hj)
    · exact fun j hj _ hg => BC.SubtypeV.of_le BC.Variance.le_invariant (hbc j hj hg)
    · exact fun i hi =>
        BC.LftComp.of_reverse (p := U_d.lftVariance i)
          (BC.LftComp.of_le BC.Variance.le_invariant (hα i (by omega)))
    · exact fun j hj =>
        SubtypeMixedV.of_reverse (p := U_d.tyVarVariance j)
          (SubtypeMixedV.of_le BC.Variance.le_invariant (hτ j (by omega)))
    · exact fun j hj _ hg =>
        bcSubtypeV_of_reverse (p := U_d.tyVarVariance j)
          (BC.SubtypeV.of_le BC.Variance.le_invariant (hbc j (by omega) hg))

end BorrowCheck.LLBCA

namespace BorrowCheck.BC

open BorrowCheck.LLBCA (SubtypeMixed SubtypeMixedV SharedSubtypeMixed SharedSubtypeMixedV
  GuardedTyVar Guarded VarGuardHyp VarGuardSharedHyp)

/-! ### Variance soundness at `ε ∉ {∘, +}` below the guarded positions (RC-15) -/

/-- The binder-indexed shared hypothesis on the type arguments, at the polarity `ε`. -/
def VarSharedHypMixedPol (D : DeclCtx) (Δ : LLBCA.TyVarCtx) (Γ : LLBCA.LftCtx)
    (G : Finset Lifetime) (ε : LLBCA.Polarity) (T_d : TypeDecl) (τs τs' : List Value) : Prop :=
  ∀ j (hj : j < T_d.typeVars.length),
    SharedSubtypeMixedV D Δ Γ G ε (T_d.typeVars[j]).variance
      ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
      ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))

/-- The binder-indexed hypothesis on the type arguments, at the polarity `ε`. -/
def VarSubHypMixedPol (D : DeclCtx) (Δ : LLBCA.TyVarCtx) (Γ : LLBCA.LftCtx)
    (G : Finset Lifetime) (ε : LLBCA.Polarity) (T_d : TypeDecl) (τs τs' : List Value) : Prop :=
  ∀ j (hj : j < T_d.typeVars.length),
    SubtypeMixedV D Δ Γ G ε (T_d.typeVars[j]).variance
      ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
      ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))

/-- The guarded variables of a node of a declared field type of `T_d` are guarded type
    parameters of `T_d`. -/
def GuardCtx (D : DeclCtx) (T_d : TypeDecl) (τ : Value) : Prop :=
  ∀ a, GuardedTyVar D false τ a → ∀ j (hj : j < T_d.typeVars.length),
    (T_d.typeVars[j]).name = a → Guarded D T_d j

/-- The shared half of variance soundness at `ε` (RC-15). -/
def SubstDeclSharedPolStmt (D : DeclCtx) (Δ : LLBCA.TyVarCtx) (Γ : LLBCA.LftCtx)
    (G : Finset Lifetime) (ε : LLBCA.Polarity) (T_d : TypeDecl) (p : Variance) (τ : Value) :
    Prop :=
  GuardCtx D T_d τ →
  ∀ {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
    τs.map Value.shape = τs'.map Value.shape →
    (∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ.toLftCtx (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name)) →
    (VarSharedHypMixedPol D Δ Γ G ε T_d τs τs' ∧
      VarGuardSharedHyp D Δ.toBC Γ.toLftCtx T_d τs τs') →
    SubstWfOk D T_d Δ.toBC τs τs' →
    τ.WellFormed D T_d.boundTyVarCtx →
    τ.ArityOk D →
    τ.noEmptyLifetime →
    SharedSubtypeMixedV D Δ Γ G ε p (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
      (τ.substDecl T_d (αs'.map LftVar.ofOpt) τs')

private theorem WfVariance.substDeclSharedPol_nodes {D : DeclCtx} {Δ : LLBCA.TyVarCtx}
    {ε : LLBCA.Polarity} (hεpos : ∀ Γ_b, ε ≠ .pos Γ_b) {T_d : TypeDecl}
    (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup) :
    ∀ (N : Nat) (τ : Value), τ.nodes < N →
      ∀ {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {shared : Bool}
        {p : Variance}, WfVariance D shared p T_d τ → SubstDeclSharedPolStmt D Δ Γ G ε T_d p τ := by
  intro N
  induction N with
  | zero => intro τ hN; exact absurd hN (Nat.not_lt_zero _)
  | succ N IH =>
  intro τ hN Γ G shared p h
  have h₀ := h
  cases h with
  | @resLoan _ _ _ _ ℓ ℓ' τ_p τ_c τ_f heq hℓ hℓ' hp hc hf =>
      subst heq
      simp only [Value.nodes] at hN
      have ihc : SubstDeclSharedPolStmt D Δ Γ G ε T_d _ τ_c := IH τ_c (by omega) (Γ := Γ) (G := G) hc
      have ihf : SubstDeclSharedPolStmt D Δ Γ G ε T_d _ τ_f := IH τ_f (by omega) (Γ := Γ) (G := G) hf
      intro hctx _ _ _ _ hs hα hτsh hok hw ha hne
      rw [Value.WellFormed.resLoan_iff] at hw
      simp only [Value.noEmptyLifetime] at hne
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      exact SharedSubtypeMixedV.resLoanV (hℓ.lftComp hα)
        (hℓ'.lftComp hα)
        (Value.compat_substDecl hok hw.2.2.1)
        (ihc (fun a h => hctx a h.resLoan_of_current) hs hα hτsh hok hw.2.2.2.1 ha.2.1 hne.2.2.2.1)
        (ihf (fun a h => hctx a (.resLoanFuture rfl h)) hs hα hτsh hok hw.2.2.2.2.1 ha.2.2 hne.2.2.2.2)
  | @resBorrow _ _ _ _ ℓ ℓ' τ_p τ_f heq hℓ hℓ' hp hf =>
      subst heq
      simp only [Value.nodes] at hN
      have ihp : SubstDeclSharedPolStmt D Δ Γ G ε T_d _ τ_p := IH τ_p (by omega) (Γ := Γ) (G := G) hp
      have ihf : SubstDeclSharedPolStmt D Δ Γ G ε T_d _ τ_f := IH τ_f (by omega) (Γ := Γ) (G := G) hf
      intro hctx _ _ _ _ hs hα hτsh hok hw ha hne
      rw [Value.WellFormed.resBorrow_iff] at hw
      simp only [Value.noEmptyLifetime] at hne
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      exact SharedSubtypeMixedV.resBorrowV (hℓ.lftComp hα)
        (hℓ'.lftComp hα)
        (ihp (fun a h => hctx a h.resBorrow_of_promise) hs hα hτsh hok hw.2.1 ha.1 hne.2.2.1)
        (ihf (fun a h => hctx a h.resBorrow_of_future) hs hα hτsh hok hw.2.2.1 ha.2 hne.2.2.2)
  | lit heq =>
      subst heq
      intro _ _ _ _ _ _ _ _ _ _ _ _
      simp only [Value.substDecl]
      exact SharedSubtypeMixedV.refl_self
  | bot heq =>
      subst heq
      intro _ _ _ _ _ _ _ _ hok hwfτ _ _
      rw [Value.WellFormed.bot_iff] at hwfτ
      simp only [Value.substDecl]
      exact SharedSubtypeMixedV.botV (Value.compat_substDecl hok hwfτ)
  | @var _ _ _ _ a i hi heq hname hle =>
      subst heq; subst hname
      intro _ _ _ _ _ _ _ hτsh _ _ _ _
      simp only [Value.substDecl]
      exact SharedSubtypeMixedV.of_le hle (hτsh.1 i hi)
  | @tuple _ _ _ _ vs heq hvs =>
      subst heq
      simp only [Value.nodes] at hN
      have ih : ∀ i (hi : i < vs.length), SubstDeclSharedPolStmt D Δ Γ G ε T_d p vs[i] := fun i hi =>
        IH vs[i] (by have := Values.nodes_getElem_le vs i hi; omega) (Γ := Γ) (G := G)
          (hvs i hi)
      intro hctx _ _ _ _ hs hα hτsh hok hwfτ haτ hne
      rw [Value.WellFormed.tuple_iff] at hwfτ
      simp only [Value.ArityOk] at haτ
      simp only [Value.noEmptyLifetime] at hne
      simp only [Value.substDecl]
      refine SharedSubtypeMixedV.tupleV (by simp) ?_
      intro i hi
      have hi' : i < vs.length := by simpa using hi
      simp only [List.getElem_map]
      exact ih i hi' (fun a h => hctx a (.tuple rfl hi' h)) hs hα hτsh
        hok (hwfτ vs[i] (List.getElem_mem hi')) (haτ.get i hi')
        (hne _ (List.getElem_mem hi'))
  | @fnPtr _ _ _ _ n C fs f₀ βs₀ heq hfr₀ hfs hf₀ hcl₀ hC₀ =>
      subst heq
      intro hctx _ _ _ _ hs hα hτsh hok hw ha hne
      have hK := LLBCA.WfVariance.substDeclShared_guarded (Δ := Δ.toBC) (Γ := Γ.toLftCtx) hnd h₀
        (fun a ha' => hctx a (GuardedTyVar.fnPtr_any ha')) hα hτsh.2 hok hw ha hne
      exact SharedSubtypeMixedV.of_bc_pol hεpos hK
  | @box _ _ _ _ v₀ heq hv₀ =>
      subst heq
      simp only [Value.nodes] at hN
      have ih : SubstDeclSharedPolStmt D Δ Γ G ε T_d _ v₀ := IH v₀ (by omega) (Γ := Γ) (G := G) hv₀
      intro hctx _ _ _ _ hs hα hτsh hok hwfτ haτ hne
      simp only [Value.substDecl]
      rw [Value.WellFormed.box_iff] at hwfτ
      simp only [Value.noEmptyLifetime] at hne
      exact SharedSubtypeMixedV.boxV (ih (fun a h => hctx a (.box rfl h)) hs hα hτsh hok hwfτ haτ hne)
  | @mutBorrow _ _ _ _ ℓ τ_p τ_c heq hℓ hp hc =>
      subst heq
      simp only [Value.nodes] at hN
      have ihp : SubstDeclSharedPolStmt D Δ Γ G ε T_d _ τ_p := IH τ_p (by omega) (Γ := Γ) (G := G) hp
      have ihc : SubstDeclSharedPolStmt D Δ Γ G ε T_d _ τ_c := IH τ_c (by omega) (Γ := Γ) (G := G) hc
      intro hctx _ _ _ _ hs hα hτsh hok hwfτ haτ hne
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      rw [Value.WellFormed.mutBorrow_iff] at hwfτ
      simp only [Value.noEmptyLifetime] at hne
      exact SharedSubtypeMixedV.mutBorrowV (hℓ.lftComp hα)
        (ihp (fun a h => hctx a h.mutBorrow_of_promise) hs hα hτsh hok hwfτ.2.1 haτ.1 hne.2.1)
        (ihc (fun a h => hctx a h.mutBorrow_of_current) hs hα hτsh hok hwfτ.2.2.1 haτ.2 hne.2.2)
  | @shrBorrow _ _ _ _ ℓ τ₀ heq hℓ h₁ =>
      subst heq
      simp only [Value.nodes] at hN
      have ih : SubstDeclSharedPolStmt D Δ Γ G ε T_d _ τ₀ := IH τ₀ (by omega) (Γ := Γ) (G := G) h₁
      intro hctx _ _ _ _ hs hα hτsh hok hwfτ haτ hne
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      rw [Value.WellFormed.shrBorrow_iff] at hwfτ
      simp only [Value.noEmptyLifetime] at hne
      exact SharedSubtypeMixedV.shrBorrowV (hℓ.lftComp hα)
        (ih (fun a h => hctx a (.shrBorrow rfl h)) hs hα hτsh hok hwfτ.1 haτ hne.2)
  | @mutLoan _ _ _ _ ℓ τ₀ heq hℓ h₁ =>
      subst heq
      simp only [Value.nodes] at hN
      have ih : SubstDeclSharedPolStmt D Δ Γ G ε T_d _ τ₀ := IH τ₀ (by omega) (Γ := Γ) (G := G) h₁
      intro hctx _ _ _ _ hs hα hτsh hok hwfτ haτ hne
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      rw [Value.WellFormed.mutLoan_iff] at hwfτ
      simp only [Value.noEmptyLifetime] at hne
      exact SharedSubtypeMixedV.mutLoanV (hℓ.lftComp hα)
        (ih (fun a h => hctx a (.mutLoan rfl h)) hs hα hτsh hok hwfτ.1 haτ hne.2)
  | @shrLoanRegular _ _ _ ℓ τ₀ heq hℓ h₁ =>
      subst heq
      simp only [Value.nodes] at hN
      have ih : SubstDeclSharedPolStmt D Δ Γ G ε T_d _ τ₀ := IH τ₀ (by omega) (Γ := Γ) (G := G) h₁
      intro hctx _ _ _ _ hs hα hτsh hok hwfτ haτ hne
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      rw [Value.WellFormed.shrLoan_iff] at hwfτ
      simp only [Value.noEmptyLifetime] at hne
      exact SharedSubtypeMixedV.shrLoanV (ih (fun a h => hctx a (.shrLoan rfl h)) hs hα hτsh hok hwfτ.1 haτ hne.2)
  | @shrLoanShared _ _ _ α τ₀ heq h₁ =>
      subst heq
      simp only [Value.nodes] at hN
      have ih : SubstDeclSharedPolStmt D Δ Γ G ε T_d _ τ₀ := IH τ₀ (by omega) (Γ := Γ) (G := G) h₁
      intro hctx _ _ _ _ hs hα hτsh hok hwfτ haτ hne
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      rw [Value.WellFormed.shrLoan_iff] at hwfτ
      simp only [Value.noEmptyLifetime] at hne
      exact SharedSubtypeMixedV.shrLoanV (ih (fun a h => hctx a (.shrLoan rfl h)) hs hα hτsh hok hwfτ.1 haτ hne.2)
  | @adt _ _ _ _ U U_d as ts heq hd _ _ hlftarg hts =>
      subst heq
      simp only [Value.nodes] at hN
      have ihf : ∀ j (hj : j < ts.length), SubstDeclSharedPolStmt D Δ Γ G ε T_d _ ts[j] := fun j hj =>
        IH ts[j] (by have := Values.nodes_getElem_le ts j hj; omega) (Γ := Γ) (G := G)
          (hts j hj)
      intro hctx αs αs' τs τs' hs hα hτsh hok hwfτ haτ hne
      rw [Value.WellFormed.adt_iff] at hwfτ
      simp only [Value.ArityOk] at haτ
      simp only [Value.noEmptyLifetime] at hne
      obtain ⟨⟨U_d', hd', _, _⟩, hwfArgs, _⟩ := hwfτ
      have heq := hd.unique hd'
      subst U_d'
      obtain ⟨U_d', hd', _, hArityArgs⟩ := haτ
      have heq := hd.unique hd'
      subst U_d'
      simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt]
      refine SharedSubtypeMixedV.adtV hd (by simp) ?_ (by simp) ?_ ?_
      · intro i hi
        simp only [List.length_map] at hi
        simp only [List.getElem_map]
        exact (hlftarg i hi).lftComp hα
      · intro j hj
        have hj' : j < ts.length := by simpa using hj
        simp only [List.getElem_map]
        exact ihf j hj' (fun a h => hctx a (.adtArg rfl hj' h)) hs hα hτsh hok
          (hwfArgs ts[j] (List.getElem_mem hj')) (hArityArgs.get j hj')
          (hne.2 _ (List.getElem_mem hj'))
      · intro j hj _ hgU
        have hj' : j < ts.length := by simpa using hj
        simp only [List.getElem_map]
        obtain ⟨C, hC, φ, hφ, hjU, hgφ⟩ := hgU
        exact LLBCA.WfVariance.substDeclShared_guarded (Δ := Δ.toBC) (Γ := Γ.toLftCtx) hnd
          (hts j hj') (fun a h => hctx a (.adtGuarded rfl hj' hd hC hφ hjU hgφ h)) hα hτsh.2 hok
          (hwfArgs ts[j] (List.getElem_mem hj')) (hArityArgs.get j hj')
          (hne.2 _ (List.getElem_mem hj'))
  | @cons _ _ _ _ _ _ _ υs heq hυs =>
      subst heq
      simp only [Value.nodes] at hN
      have ihf : ∀ k (hk : k < υs.length), SubstDeclSharedPolStmt D Δ Γ G ε T_d p υs[k] := fun k hk =>
        IH υs[k] (by have := Values.nodes_getElem_le υs k hk; omega) (Γ := Γ) (G := G)
          (hυs k hk)
      intro hctx _ _ _ _ hs hα hτsh hok hwfτ haτ hne
      rw [Value.WellFormed.cons_iff] at hwfτ
      simp only [Value.ArityOk] at haτ
      simp only [Value.noEmptyLifetime] at hne
      obtain ⟨_, _, _, _, hArityFields⟩ := haτ
      simp only [Value.substDecl]
      refine SharedSubtypeMixedV.consV (by simp) ?_ (by simp) ?_
      · intro j hj
        simp only [List.getElem_map]
        exact Value.compat_substDecl hok
          (hwfτ.1 _ (List.getElem_mem (by simpa using hj)))
      · intro k hk
        have hk' : k < υs.length := by simpa using hk
        simp only [List.getElem_map]
        exact ihf k hk' (fun a h => hctx a (.cons rfl hk' h)) hs hα hτsh hok
          (hwfτ.2.2 _ (List.getElem_mem hk')) (hArityFields.get k hk')
          (hne.2 _ (List.getElem_mem hk'))

/-- The regular half of variance soundness at `ε` (RC-15). -/
def SubstDeclPolStmt (D : DeclCtx) (Δ : LLBCA.TyVarCtx) (Γ : LLBCA.LftCtx)
    (G : Finset Lifetime) (ε : LLBCA.Polarity) (T_d : TypeDecl) (p : Variance) (τ : Value) :
    Prop :=
  GuardCtx D T_d τ →
  ∀ {αs αs' : List (Option Lifetime)} {τs τs' : List Value},
    τs.map Value.shape = τs'.map Value.shape →
    (∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ.toLftCtx (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name)) →
    (VarSubHypMixedPol D Δ Γ G ε T_d τs τs' ∧ VarGuardHyp D Δ.toBC Γ.toLftCtx T_d τs τs') →
    (VarSharedHypMixedPol D Δ Γ G ε T_d τs τs' ∧ VarGuardHyp D Δ.toBC Γ.toLftCtx T_d τs τs') →
    SubstWfOk D T_d Δ.toBC τs τs' →
    τ.WellFormed D T_d.boundTyVarCtx →
    τ.ArityOk D →
    τ.noEmptyLifetime →
    SubtypeMixedV D Δ Γ G ε p (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
      (τ.substDecl T_d (αs'.map LftVar.ofOpt) τs')

theorem WfVariance.substDeclPol_nodes {D : DeclCtx} {Δ : LLBCA.TyVarCtx}
    {ε : LLBCA.Polarity} (hεpos : ∀ Γ_b, ε ≠ .pos Γ_b) {T_d : TypeDecl}
    (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup) :
    ∀ (N : Nat) (τ : Value), τ.nodes < N →
      ∀ {Γ : LLBCA.LftCtx} {G : Finset Lifetime} {shared : Bool}
        {p : Variance}, WfVariance D shared p T_d τ → shared = false →
        SubstDeclPolStmt D Δ Γ G ε T_d p τ := by
  intro N
  induction N with
  | zero => intro τ hN; exact absurd hN (Nat.not_lt_zero _)
  | succ N IH =>
  intro τ hN Γ G shared p h hsh
  have h₀ := h
  cases h with
  | @resLoan _ _ _ _ ℓ ℓ' τ_p τ_c τ_f heq hℓ hℓ' hp hc hf =>
      subst heq
      simp only [Value.nodes] at hN
      have ihp : SubstDeclPolStmt D Δ Γ G ε T_d _ τ_p := IH τ_p (by omega) (Γ := Γ) (G := G) (hp hsh) hsh
      have ihc : SubstDeclPolStmt D Δ Γ G ε T_d _ τ_c := IH τ_c (by omega) (Γ := Γ) (G := G) hc hsh
      have ihf : SubstDeclPolStmt D Δ Γ G ε T_d _ τ_f := IH τ_f (by omega) (Γ := Γ) (G := G) hf hsh
      intro hctx _ _ _ _ hs hα hτ hτsh hok hw ha hne
      rw [Value.WellFormed.resLoan_iff] at hw
      simp only [Value.noEmptyLifetime] at hne
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      exact SubtypeMixedV.resLoanV (hℓ.lftComp hα) (hℓ'.lftComp hα)
        (ihp (fun a h => hctx a h.resLoan_of_promise) hs hα hτ hτsh hok hw.2.2.1 ha.1 hne.2.2.1)
        (ihc (fun a h => hctx a h.resLoan_of_current) hs hα hτ hτsh hok hw.2.2.2.1 ha.2.1 hne.2.2.2.1)
        (ihf (fun a h => hctx a (.resLoanFuture rfl h)) hs hα hτ hτsh hok hw.2.2.2.2.1 ha.2.2 hne.2.2.2.2)
  | @resBorrow _ _ _ _ ℓ ℓ' τ_p τ_f heq hℓ hℓ' hp hf =>
      subst heq
      simp only [Value.nodes] at hN
      have ihp : SubstDeclPolStmt D Δ Γ G ε T_d _ τ_p := IH τ_p (by omega) (Γ := Γ) (G := G) hp hsh
      have ihf : SubstDeclPolStmt D Δ Γ G ε T_d _ τ_f := IH τ_f (by omega) (Γ := Γ) (G := G) hf hsh
      intro hctx _ _ _ _ hs hα hτ hτsh hok hw ha hne
      rw [Value.WellFormed.resBorrow_iff] at hw
      simp only [Value.noEmptyLifetime] at hne
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      exact SubtypeMixedV.resBorrowV (hℓ.lftComp hα) (hℓ'.lftComp hα)
        (ihp (fun a h => hctx a h.resBorrow_of_promise) hs hα hτ hτsh hok hw.2.1 ha.1 hne.2.2.1)
        (ihf (fun a h => hctx a h.resBorrow_of_future) hs hα hτ hτsh hok hw.2.2.1 ha.2 hne.2.2.2)
  | lit heq =>
      subst heq
      intro _ _ _ _ _ _ _ _ _ _ _ _ _
      simp only [Value.substDecl]
      exact SubtypeMixedV.refl_self
  | bot heq =>
      subst heq
      intro _ _ _ _ _ _ _ _ _ hok hwfτ _ _
      rw [Value.WellFormed.bot_iff] at hwfτ
      simp only [Value.substDecl]
      exact SubtypeMixedV.botV (Value.compat_substDecl hok hwfτ)
  | @var _ _ _ _ a i hi heq hname hle =>
      subst heq; subst hname
      intro _ _ _ _ _ _ _ hτ _ _ _ _ _
      simp only [Value.substDecl]
      exact SubtypeMixedV.of_le hle (hτ.1 i hi)
  | @tuple _ _ _ _ vs heq hvs =>
      subst heq
      simp only [Value.nodes] at hN
      have ih : ∀ i (hi : i < vs.length), SubstDeclPolStmt D Δ Γ G ε T_d p vs[i] := fun i hi =>
        IH vs[i] (by have := Values.nodes_getElem_le vs i hi; omega) (Γ := Γ) (G := G)
          (hvs i hi) hsh
      intro hctx _ _ _ _ hs hα hτ hτsh hok hwfτ haτ hne
      rw [Value.WellFormed.tuple_iff] at hwfτ
      simp only [Value.ArityOk] at haτ
      simp only [Value.noEmptyLifetime] at hne
      simp only [Value.substDecl]
      refine SubtypeMixedV.tupleV (by simp) ?_
      intro i hi
      have hi' : i < vs.length := by simpa using hi
      simp only [List.getElem_map]
      exact ih i hi' (fun a h => hctx a (.tuple rfl hi' h)) hs hα hτ hτsh
        hok (hwfτ vs[i] (List.getElem_mem hi')) (haτ.get i hi')
        (hne _ (List.getElem_mem hi'))
  | @fnPtr _ _ _ _ n C fs f₀ βs₀ heq hfr₀ hfs hf₀ hcl₀ hC₀ =>
      subst heq
      intro hctx _ _ _ _ hs hα hτ hτsh hok hw ha hne
      have hK := LLBCA.WfVariance.substDecl_guarded (Δ := Δ.toBC) (Γ := Γ.toLftCtx) hnd h₀ hsh
        (fun a ha' => hctx a (GuardedTyVar.fnPtr_any ha')) hα hτ.2 hok hw ha hne
      exact SubtypeMixedV.of_bc_pol hεpos hK
  | @box _ _ _ _ v₀ heq hv₀ =>
      subst heq
      simp only [Value.nodes] at hN
      have ih : SubstDeclPolStmt D Δ Γ G ε T_d _ v₀ := IH v₀ (by omega) (Γ := Γ) (G := G) hv₀ hsh
      intro hctx _ _ _ _ hs hα hτ hτsh hok hwfτ haτ hne
      simp only [Value.substDecl]
      rw [Value.WellFormed.box_iff] at hwfτ
      simp only [Value.noEmptyLifetime] at hne
      exact SubtypeMixedV.boxV (ih (fun a h => hctx a (.box rfl h)) hs hα hτ hτsh hok hwfτ haτ hne)
  | @mutBorrow _ _ _ _ ℓ τ_p τ_c heq hℓ hp hc =>
      subst heq
      simp only [Value.nodes] at hN
      have ihp : SubstDeclPolStmt D Δ Γ G ε T_d _ τ_p := IH τ_p (by omega) (Γ := Γ) (G := G) hp hsh
      have ihc : SubstDeclPolStmt D Δ Γ G ε T_d _ τ_c := IH τ_c (by omega) (Γ := Γ) (G := G) hc hsh
      intro hctx _ _ _ _ hs hα hτ hτsh hok hwfτ haτ hne
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      rw [Value.WellFormed.mutBorrow_iff] at hwfτ
      simp only [Value.noEmptyLifetime] at hne
      exact SubtypeMixedV.mutBorrowV (hℓ.lftComp hα)
        (ihp (fun a h => hctx a h.mutBorrow_of_promise) hs hα hτ hτsh hok hwfτ.2.1 haτ.1 hne.2.1)
        (ihc (fun a h => hctx a h.mutBorrow_of_current) hs hα hτ hτsh hok hwfτ.2.2.1 haτ.2 hne.2.2)
  | @shrBorrow _ _ _ _ ℓ τ₀ heq hℓ h₁ =>
      subst heq
      intro hctx _ _ _ _ hs hα _ hτsh hok hwfτ haτ hne
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      rw [Value.WellFormed.shrBorrow_iff] at hwfτ
      simp only [Value.noEmptyLifetime] at hne
      exact SubtypeMixedV.shrBorrowV (hℓ.lftComp hα)
        (WfVariance.substDeclSharedPol_nodes hεpos hnd _ τ₀ (Nat.lt_succ_self _) h₁
          (fun a h => hctx a (.shrBorrow rfl h)) hs hα ⟨hτsh.1, hτsh.2.toShared hnd hok⟩ hok
          hwfτ.1 haτ hne.2)
  | @mutLoan _ _ _ _ ℓ τ₀ heq hℓ h₁ =>
      subst heq
      simp only [Value.nodes] at hN
      have ih : SubstDeclPolStmt D Δ Γ G ε T_d _ τ₀ := IH τ₀ (by omega) (Γ := Γ) (G := G) h₁ hsh
      intro hctx _ _ _ _ hs hα hτ hτsh hok hwfτ haτ hne
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      rw [Value.WellFormed.mutLoan_iff] at hwfτ
      simp only [Value.noEmptyLifetime] at hne
      exact SubtypeMixedV.mutLoanV (hℓ.lftComp hα) (ih (fun a h => hctx a (.mutLoan rfl h)) hs hα hτ hτsh hok hwfτ.1 haτ hne.2)
  | @shrLoanRegular _ _ _ ℓ τ₀ heq hℓ h₁ =>
      subst heq
      simp only [Value.nodes] at hN
      have ih : SubstDeclPolStmt D Δ Γ G ε T_d _ τ₀ := IH τ₀ (by omega) (Γ := Γ) (G := G) h₁ rfl
      intro hctx _ _ _ _ hs hα hτ hτsh hok hwfτ haτ hne
      simp only [Value.substDecl, TypeDecl.substLftVar_bind]
      rw [Value.WellFormed.shrLoan_iff] at hwfτ
      simp only [Value.noEmptyLifetime] at hne
      exact SubtypeMixedV.shrLoanV (hℓ.lftComp hα) (ih (fun a h => hctx a (.shrLoan rfl h)) hs hα hτ hτsh hok hwfτ.1 haτ hne.2)
  | @shrLoanShared _ _ _ α τ₀ heq h₁ => nomatch hsh
  | @adt _ _ _ _ U U_d as ts heq hd _ _ hlftarg hts =>
      subst heq
      simp only [Value.nodes] at hN
      have ihf : ∀ j (hj : j < ts.length), SubstDeclPolStmt D Δ Γ G ε T_d _ ts[j] := fun j hj =>
        IH ts[j] (by have := Values.nodes_getElem_le ts j hj; omega) (Γ := Γ) (G := G)
          (hts j hj) hsh
      intro hctx αs αs' τs τs' hs hα hτ hτsh hok hwfτ haτ hne
      rw [Value.WellFormed.adt_iff] at hwfτ
      simp only [Value.ArityOk] at haτ
      simp only [Value.noEmptyLifetime] at hne
      obtain ⟨⟨U_d', hd', _, _⟩, hwfArgs, _⟩ := hwfτ
      have heq := hd.unique hd'
      subst U_d'
      obtain ⟨U_d', hd', _, hArityArgs⟩ := haτ
      have heq := hd.unique hd'
      subst U_d'
      simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt]
      refine SubtypeMixedV.adtVPol hd (by simp) ?_ (by simp) ?_ ?_
      · intro i hi
        simp only [List.length_map] at hi
        simp only [List.getElem_map]
        exact (hlftarg i hi).lftComp hα
      · intro j hj
        have hj' : j < ts.length := by simpa using hj
        simp only [List.getElem_map]
        exact ihf j hj' (fun a h => hctx a (.adtArg rfl hj' h)) hs hα hτ hτsh hok
          (hwfArgs ts[j] (List.getElem_mem hj')) (hArityArgs.get j hj')
          (hne.2 _ (List.getElem_mem hj'))
      · intro j hj hgU
        have hj' : j < ts.length := by simpa using hj
        simp only [List.getElem_map]
        obtain ⟨C, hC, φ, hφ, hjU, hgφ⟩ := hgU
        exact LLBCA.WfVariance.substDecl_guarded (Δ := Δ.toBC) (Γ := Γ.toLftCtx) hnd (hts j hj')
          hsh (fun a h => hctx a (.adtGuarded rfl hj' hd hC hφ hjU hgφ h)) hα hτ.2 hok
          (hwfArgs ts[j] (List.getElem_mem hj')) (hArityArgs.get j hj')
          (hne.2 _ (List.getElem_mem hj'))
  | @cons _ _ _ _ _ _ _ υs heq hυs =>
      subst heq
      simp only [Value.nodes] at hN
      have ihf : ∀ k (hk : k < υs.length), SubstDeclPolStmt D Δ Γ G ε T_d p υs[k] := fun k hk =>
        IH υs[k] (by have := Values.nodes_getElem_le υs k hk; omega) (Γ := Γ) (G := G)
          (hυs k hk) hsh
      intro hctx _ _ _ _ hs hα hτ hτsh hok hwfτ haτ hne
      rw [Value.WellFormed.cons_iff] at hwfτ
      simp only [Value.ArityOk] at haτ
      simp only [Value.noEmptyLifetime] at hne
      obtain ⟨_, _, _, _, hArityFields⟩ := haτ
      simp only [Value.substDecl]
      refine SubtypeMixedV.consV (by simp) ?_ (by simp) ?_
      · intro j hj
        simp only [List.getElem_map]
        exact Value.compat_substDecl hok
          (hwfτ.1 _ (List.getElem_mem (by simpa using hj)))
      · intro k hk
        have hk' : k < υs.length := by simpa using hk
        simp only [List.getElem_map]
        exact ihf k hk' (fun a h => hctx a (.cons rfl hk' h)) hs hα hτ hτsh hok
          (hwfτ.2.2 _ (List.getElem_mem hk')) (hArityFields.get k hk')
          (hne.2 _ (List.getElem_mem hk'))

/-- The positional-to-binder bridge of a relation on the type arguments (reflexive outside the
    arguments). -/
theorem TypeDecl.tyArg_bridgeRel {T_d : TypeDecl}
    (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup) {τs τs' : List Value}
    (hlen : τs.length = τs'.length) (R : Nat → Variance → Value → Value → Prop)
    (hrefl : ∀ j v x, R j v x x)
    (h : ∀ j (hj : j < τs.length), R j (T_d.tyVarVariance j) τs[j] τs'[j]) :
    ∀ j (hj : j < T_d.typeVars.length), R j (T_d.typeVars[j]).variance
      ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
      ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)) := by
  intro j hj
  rw [TypeDecl.tyArg_getElem hnd hj, TypeDecl.tyArg_getElem hnd hj,
    ← TypeDecl.tyVarVariance_getElem hj]
  by_cases hlt : j < τs.length
  · rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem (show j < τs'.length by omega)]
    exact h j hlt
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (show τs'.length ≤ j by omega)]
    exact hrefl _ _ _

/-- **The declared-field-type transport at `ε ∉ {∘, +}`** (RC-15): the instantiated fields
    of two instantiations of a declaration whose lifetime arguments are related in `Γ`, whose
    type arguments are related at `ε`, and whose guarded type arguments are also related by BC
    in `Γ`, are related at `ε`. -/
theorem TypeDecl.fieldTypes_subtypeMixedPol {D : DeclCtx} {Δ : LLBCA.TyVarCtx}
    {G : Finset Lifetime} {Γ : LLBCA.LftCtx} {ε : LLBCA.Polarity}
    (hεpos : ∀ Γ_b, ε ≠ .pos Γ_b) {T_d : TypeDecl} (hcons : T_d.Consistent)
    (hvar : T_d.WfVarianceCond D) (hctors : T_d.WellFormedCtors D)
    {n : Nat} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hok : SubstWfOk D T_d Δ.toBC τs τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ.toLftCtx (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length), SubtypeMixedV D Δ Γ G ε (T_d.tyVarVariance j) τs[j] τs'[j])
    (hbc : ∀ j (hj : j < τs.length), Guarded D T_d j →
      SubtypeV D Δ.toBC Γ.toLftCtx (T_d.tyVarVariance j) τs[j] τs'[j]) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs).length),
      SubtypeMixed D Δ Γ G ε ∅ (T_d.fieldTypes n αs τs)[k]
        ((T_d.fieldTypes n αs' τs')[k]'(by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) := by
  have hnd := hcons.2.2.2.2.1
  intro k hk
  simp only [TypeDecl.fieldTypes, List.length_map] at hk
  simp only [TypeDecl.fieldTypes, List.getElem_map]
  have hn : n < T_d.constructors.length := by
    by_contra hn
    have hempty : T_d.ctor n = ⟨[]⟩ := by
      simp only [TypeDecl.ctor,
        List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega),
        Option.getD_none]
    rw [hempty] at hk
    simp at hk
  have hwf : WfVariance D false .covariant T_d ((T_d.ctor n).fields[k]'hk) :=
    hvar _ (TypeDecl.ctor_mem hn) _ (List.getElem_mem hk)
  have hwff : ((T_d.ctor n).fields[k]'hk).WellFormed D T_d.boundTyVarCtx :=
    hctors _ (TypeDecl.ctor_mem hn) k hk
  have hctx : GuardCtx D T_d ((T_d.ctor n).fields[k]'hk) := fun a h j hj hname =>
    ⟨T_d.ctor n, TypeDecl.ctor_mem hn, _, List.getElem_mem hk, hj, by rw [hname]; exact h⟩
  have hgd : VarGuardHyp D Δ.toBC Γ.toLftCtx T_d τs τs' := fun j hj hg =>
    TypeDecl.tyArg_bridgeRel hnd hlenτ
      (fun j v x y => Guarded D T_d j → SubtypeV D Δ.toBC Γ.toLftCtx v x y)
      (fun _ _ _ _ => SubtypeV.of_both (.refl rfl) (.refl rfl))
      (fun j hj hg => hbc j hj hg) j hj hg
  have hsub : VarSubHypMixedPol D Δ Γ G ε T_d τs τs' :=
    TypeDecl.tyArg_bridgeRel hnd hlenτ (fun _ v x y => SubtypeMixedV D Δ Γ G ε v x y)
      (fun _ _ _ => SubtypeMixedV.refl_self) hτ
  have hshr : VarSharedHypMixedPol D Δ Γ G ε T_d τs τs' :=
    TypeDecl.tyArg_bridgeRel hnd hlenτ (fun _ v x y => SharedSubtypeMixedV D Δ Γ G ε v x y)
      (fun _ _ _ => SharedSubtypeMixedV.refl_self) (fun j hj =>
        (hτ j hj).toSharedVPol hok.decls (hok.args _ (List.getElem_mem hj))
          (hok.args' _ (List.getElem_mem (by omega))) (hok.closed _ (List.getElem_mem hj))
          (hok.closed' _ (List.getElem_mem (by omega))))
  exact (WfVariance.substDeclPol_nodes hεpos hnd _ _ (Nat.lt_succ_self _) hwf rfl hctx
    hok.shape (TypeDecl.lftArg_bridge hcons.2.2.2.1 hlenα hα) ⟨hsub, hgd⟩ ⟨hshr, hgd⟩ hok hwff
    (Value.WellFormed.arityOk hwff)
    (hcons.2.1 _ (TypeDecl.ctor_mem hn) _ (List.getElem_mem hk))).out_cov


/-- **The declared-field-type transport for the mixed shared subtyping at `ε ∉ {∘, +}`**
    (RC-18, the shared analogue of `TypeDecl.fieldTypes_subtypeMixedPol`): the instantiated
    fields of two instantiations whose lifetime arguments are related in `Γ`, whose type
    arguments are related at `ε` and whose guarded type arguments are also related by BC's shared
    subtyping in `Γ` (RC-18b) are related at `ε`. -/
theorem TypeDecl.fieldTypes_sharedSubtypeMixedPol {D : DeclCtx} {Δ : LLBCA.TyVarCtx}
    {G : Finset Lifetime} {Γ : LLBCA.LftCtx} {ε : LLBCA.Polarity}
    (hεpos : ∀ Γ_b, ε ≠ .pos Γ_b) {T_d : TypeDecl} (hcons : T_d.Consistent)
    (hvar : T_d.WfVarianceCond D) (hctors : T_d.WellFormedCtors D)
    {n : Nat} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hok : SubstWfOk D T_d Δ.toBC τs τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ.toLftCtx (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SharedSubtypeMixedV D Δ Γ G ε (T_d.tyVarVariance j) τs[j] τs'[j])
    (hbc : ∀ j (hj : j < τs.length), Guarded D T_d j →
      SharedSubtypeV D Δ.toBC Γ.toLftCtx (T_d.tyVarVariance j) τs[j] τs'[j]) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs).length),
      SharedSubtypeMixed D Δ Γ G ε (T_d.fieldTypes n αs τs)[k]
        ((T_d.fieldTypes n αs' τs')[k]'(by
          simpa only [TypeDecl.fieldTypes, List.length_map] using hk)) := by
  have hnd := hcons.2.2.2.2.1
  intro k hk
  simp only [TypeDecl.fieldTypes, List.length_map] at hk
  simp only [TypeDecl.fieldTypes, List.getElem_map]
  have hn : n < T_d.constructors.length := by
    by_contra hn
    have hempty : T_d.ctor n = ⟨[]⟩ := by
      simp only [TypeDecl.ctor,
        List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega),
        Option.getD_none]
    rw [hempty] at hk
    simp at hk
  have hwf : WfVariance D false .covariant T_d ((T_d.ctor n).fields[k]'hk) :=
    hvar _ (TypeDecl.ctor_mem hn) _ (List.getElem_mem hk)
  have hwff : ((T_d.ctor n).fields[k]'hk).WellFormed D T_d.boundTyVarCtx :=
    hctors _ (TypeDecl.ctor_mem hn) k hk
  have hctx : GuardCtx D T_d ((T_d.ctor n).fields[k]'hk) := fun a h j hj hname =>
    ⟨T_d.ctor n, TypeDecl.ctor_mem hn, _, List.getElem_mem hk, hj, by rw [hname]; exact h⟩
  have hgd : VarGuardSharedHyp D Δ.toBC Γ.toLftCtx T_d τs τs' := fun j hj hg =>
    TypeDecl.tyArg_bridgeRel hnd hlenτ
      (fun j v x y => Guarded D T_d j → SharedSubtypeV D Δ.toBC Γ.toLftCtx v x y)
      (fun _ _ _ _ => SharedSubtypeV.of_both (.refl rfl) (.refl rfl))
      (fun j hj hg => hbc j hj hg) j hj hg
  have hshr : VarSharedHypMixedPol D Δ Γ G ε T_d τs τs' :=
    TypeDecl.tyArg_bridgeRel hnd hlenτ (fun _ v x y => SharedSubtypeMixedV D Δ Γ G ε v x y)
      (fun _ _ _ => SharedSubtypeMixedV.refl_self) hτ
  exact (WfVariance.substDeclSharedPol_nodes hεpos hnd _ _ (Nat.lt_succ_self _) hwf hctx
    hok.shape (TypeDecl.lftArg_bridge hcons.2.2.2.1 hlenα hα) ⟨hshr, hgd⟩ hok hwff
    (Value.WellFormed.arityOk hwff)
    (hcons.2.1 _ (TypeDecl.ctor_mem hn) _ (List.getElem_mem hk))).out_cov


end BorrowCheck.BC


namespace BorrowCheck.LLBCA

/-- Variance-indexed mixed subtyping relates values of the same shape. -/
theorem SubtypeMixedV.toShapePol {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} {p : BC.Variance} {τ τ' : BC.Value}
    (h : SubtypeMixedV D Δ Γ G ε p τ τ') : τ.shape = τ'.shape := by
  cases h with
  | covariant h => exact h.pkill.toShape
  | contravariant h => exact h.pkill.toShape.symm
  | invariant h _ => exact h.pkill.toShape

/-- **Field substitution at `ε ∉ {∘, +}`** (H1 under RC-15), on a cost certificate of a
    trans-free derivation: the instantiated fields of two ADT types related at `ε` are related
    at `ε`. The proof-only `adtVia` composes the two legs (induction on the cost) around the
    middle `Subtype-Adt`, whose argument comparisons give the field comparisons by the
    declared-field-type transport at `ε` (`TypeDecl.fieldTypes_subtypeMixedPol`). -/
theorem SubtypeMixed.adtFieldsCost {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} (hεpos : ∀ Γ_b, ε ≠ .pos Γ_b) (hne : ε ≠ .circ) :
    ∀ (c : Nat) {Γ : LftCtx} {Α : BC.LftSet} {T : String} {T_d : BC.TypeDecl}
      {αs βs : List (Option BC.Lifetime)} {σs ρs : List BC.Value},
      D.HasTypeDecl T T_d →
      (BC.Value.adt T (αs.map BC.LftVar.ofOpt) σs).WellFormed D Δ.toBC →
      BC.SubtypeMTFCost D Δ G ε c Γ Α (.adt T (αs.map BC.LftVar.ofOpt) σs)
        (.adt T (βs.map BC.LftVar.ofOpt) ρs) →
      ∀ (m k : Nat) (hk : k < (T_d.fieldTypes m αs σs).length)
        (hk' : k < (T_d.fieldTypes m βs ρs).length),
      SubtypeMixed D Δ Γ G ε Α (T_d.fieldTypes m αs σs)[k] (T_d.fieldTypes m βs ρs)[k] := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro Γ Α T T_d αs βs σs ρs hd hwf hcost m k hk hk'
  have hwf' : (BC.Value.adt T (βs.map BC.LftVar.ofOpt) ρs).WellFormed D Δ.toBC :=
    hcost.toTFP.toSubtype.pkill.wf_fwd hD hwf
  cases hcost with
  | refl he =>
      simp only [BC.Value.adt.injEq, BC.LftVar.map_ofOpt_inj, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      exact .refl rfl
  | adt he0 he1 hdB hlenα hlft hlenτ hargs hbc =>
      simp only [BC.Value.adt.injEq, BC.LftVar.map_ofOpt_inj] at he0 he1
      obtain ⟨rfl, rfl, rfl⟩ := he0
      obtain ⟨-, rfl, rfl⟩ := he1
      obtain rfl := hd.unique hdB
      obtain ⟨⟨T_dw, hdw, -, hlenτd⟩, hargsWf⟩ := BC.Value.WellFormedL.adt_iff.mp hwf.toL
      obtain rfl := hd.unique hdw
      obtain ⟨⟨T_dw', hdw', -, hlenτd'⟩, hargsWf'⟩ := BC.Value.WellFormedL.adt_iff.mp hwf'.toL
      obtain rfl := hd.unique hdw'
      have hok : BC.SubstWfOk D T_d Δ.toBC σs ρs :=
        ⟨hD, hlenτd, hlenτd', hargsWf, hargsWf',
          List.ext_getElem (by simpa using hlenτ) (fun j h₀ h₁ => by
            simp only [List.length_map] at h₀ h₁
            simp only [List.getElem_map]
            exact (hargs j h₀).toSubtypeV.toShapePol),
          fun t ht => BC.Values.LC_iff.mp hwf.closed.2 t ht,
          fun t ht => BC.Values.LC_iff.mp hwf'.closed.2 t ht⟩
      exact (BC.TypeDecl.fieldTypes_subtypeMixedPol (n := m) hεpos (hD.consistent hd)
        (hD.wfVarianceCond hd) (hD.wellFormedCtors hd) hok hlenα hlft hlenτ
        (fun j hj => (hargs j hj).toSubtypeV) (fun j hj hg => hbc j hj hne hg) k
        hk).of_empty_alpha_pol
  | adtStructAdt he0 he1 hdB hone hlenα hlenα' hlenτ hcompat hfields =>
      simp only [BC.Value.adt.injEq, BC.LftVar.map_ofOpt_inj] at he0 he1
      obtain ⟨rfl, rfl, rfl⟩ := he0
      obtain ⟨-, rfl, rfl⟩ := he1
      obtain rfl := hd.unique hdB
      by_cases hm : m = 0
      · subst hm
        exact (hfields k hk).toSubtype
      · exfalso
        have hnil : T_d.fieldTypes m αs σs = [] := by
          simp [BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor,
            List.getElem?_eq_none (show T_d.constructors.length ≤ m by omega)]
        rw [hnil] at hk
        exact absurd hk (by simp)
  | adtVia hne hy hdB hlenα hlft hlenτ hargs hbc hz hcy hcz =>
      rename_i c₁ c₂ T₂ T_d₂ γs γs' μs μs'
      have hshape := hy.toSubtype.pkill.toShape
      simp only [BC.Value.shape, BC.Shape.adt.injEq] at hshape
      obtain ⟨rfl, -⟩ := hshape
      obtain rfl := hd.unique hdB
      have hwfμ : (BC.Value.adt T (γs.map BC.LftVar.ofOpt) μs).WellFormed D Δ.toBC :=
        hy.toSubtype.pkill.wf_fwd hD hwf
      have hmid : BC.SubtypeMTFCost D Δ G ε 0 Γ Α (.adt T (γs.map BC.LftVar.ofOpt) μs)
          (.adt T (γs'.map BC.LftVar.ofOpt) μs') :=
        .adt rfl rfl hd hlenα hlft hlenτ hargs (fun j hj _ hg => hbc j hj hg)
      have hwfμ' : (BC.Value.adt T (γs'.map BC.LftVar.ofOpt) μs').WellFormed D Δ.toBC :=
        hmid.toTFP.toSubtype.pkill.wf_fwd hD hwfμ
      have hlen₁ : (T_d.fieldTypes m γs μs).length = (T_d.fieldTypes m αs σs).length := by
        simp [BC.TypeDecl.fieldTypes]
      have hlen₂ : (T_d.fieldTypes m γs' μs').length = (T_d.fieldTypes m αs σs).length := by
        simp [BC.TypeDecl.fieldTypes]
      have h₁ := ih c₁ (by omega) hd hwf hcy m k hk (by rw [hlen₁]; exact hk)
      have h₂ := ih 0 (by omega) hd hwfμ hmid m k (by rw [hlen₁]; exact hk)
        (by rw [hlen₂]; exact hk)
      have h₃ := ih c₂ (by omega) hd hwfμ' hcz m k (by rw [hlen₂]; exact hk) hk'
      exact .transRule h₁ (.transRule h₂ h₃)
  | _ => simp only [reduceCtorEq] at *

/-- **H1**: the instantiated fields of two ADT types related at `±Γ_b` are related at `±Γ_b`
    (`Subtype-Adt`'s `¬cons′` typing, RC-12; under RC-15). -/
theorem SubtypeMixed.adtFieldsPm {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ_b : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {T : String} {T_d : BC.TypeDecl}
    {αs βs : List (Option BC.Lifetime)} {σs ρs : List BC.Value}
    (hd : D.HasTypeDecl T T_d)
    (hwf : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) σs).WellFormed D Δ.toBC)
    (h : SubtypeMixed D Δ Γ G (.pm Γ_b) Α (.adt T (αs.map BC.LftVar.ofOpt) σs)
      (.adt T (βs.map BC.LftVar.ofOpt) ρs))
    (m k : Nat) (hk : k < (T_d.fieldTypes m αs σs).length)
    (hk' : k < (T_d.fieldTypes m βs ρs).length) :
    SubtypeMixed D Δ Γ G (.pm Γ_b) Α (T_d.fieldTypes m αs σs)[k]
      (T_d.fieldTypes m βs ρs)[k] := by
  have hwf' := h.pkill.wf_fwd hD hwf
  obtain ⟨c, hc⟩ := (h.toTransFreeRecPol hD hwf.toL (hwf.closed _) (hwf'.closed _)).toCost
  exact SubtypeMixed.adtFieldsCost hD (fun _ h => by cases h) (fun h => by cases h) c hd hwf hc m k hk
    hk'

/-- A constructor below an ADT type at `ε ∉ {∘, +}`, on a cost certificate: its fields are
    related at `ε` to the instantiated fields (`adtVia`: the first leg by induction, the
    middle `Subtype-Adt` and the second leg by `SubtypeMixed.adtFieldsCost`). -/
theorem SubtypeMixed.consAdtFieldsCost {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {G : Finset BC.Lifetime} {ε : Polarity} (hεpos : ∀ Γ_b, ε ≠ .pos Γ_b) (hne : ε ≠ .circ) :
    ∀ (c : Nat) {Γ : LftCtx} {Α : BC.LftSet} {T : String} {T_d : BC.TypeDecl} {m : Nat}
      {σs μs : List BC.Value} {βs : List (Option BC.Lifetime)} {ρs : List BC.Value},
      D.HasTypeDecl T T_d →
      (BC.Value.cons T m σs μs).WellFormed D Δ.toBC →
      BC.SubtypeMTFCost D Δ G ε c Γ Α (.cons T m σs μs) (.adt T (βs.map BC.LftVar.ofOpt) ρs) →
      ∀ (k : Nat) (hk : k < μs.length) (hk' : k < (T_d.fieldTypes m βs ρs).length),
      SubtypeMixed D Δ Γ G ε Α μs[k] (T_d.fieldTypes m βs ρs)[k] := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro Γ Α T T_d m σs μs βs ρs hd hwf hcost k hk hk'
  cases hcost with
  | consAdt he0 he1 hdB hlenα hlenτ hcompat hn hτf hlenυ hcomponents =>
      simp only [BC.Value.cons.injEq] at he0
      simp only [BC.Value.adt.injEq, BC.LftVar.map_ofOpt_inj] at he1
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he0
      obtain ⟨-, rfl, rfl⟩ := he1
      obtain rfl := hd.unique hdB
      subst hτf
      exact (hcomponents k hk).toSubtype
  | adtVia hne' hy hdB hlenα hlft hlenτ hargs hbc hz hcy hcz =>
      rename_i c₁ c₂ T₂ T_d₂ γs γs' νs νs'
      have hT : T₂ = T := by
        have h := hz.toSubtype.pkill.toShape
        simp only [BC.Value.shape, BC.Shape.adt.injEq] at h
        exact h.1
      subst hT
      obtain rfl := hd.unique hdB
      have hwfν : (BC.Value.adt T₂ (γs.map BC.LftVar.ofOpt) νs).WellFormed D Δ.toBC :=
        hy.toSubtype.pkill.wf_fwd hD hwf
      have hmid : BC.SubtypeMTFCost D Δ G ε 0 Γ Α (.adt T₂ (γs.map BC.LftVar.ofOpt) νs)
          (.adt T₂ (γs'.map BC.LftVar.ofOpt) νs') :=
        .adt rfl rfl hd hlenα hlft hlenτ hargs (fun j hj _ hg => hbc j hj hg)
      have hwfν' : (BC.Value.adt T₂ (γs'.map BC.LftVar.ofOpt) νs').WellFormed D Δ.toBC :=
        hmid.toTFP.toSubtype.pkill.wf_fwd hD hwfν
      have hlen₁ : (T_d.fieldTypes m γs νs).length = (T_d.fieldTypes m βs ρs).length := by
        simp [BC.TypeDecl.fieldTypes]
      have hlen₂ : (T_d.fieldTypes m γs' νs').length = (T_d.fieldTypes m βs ρs).length := by
        simp [BC.TypeDecl.fieldTypes]
      have h₁ := ih c₁ (by omega) hd hwf hcy k hk (by rw [hlen₁]; exact hk')
      have h₂ := SubtypeMixed.adtFieldsCost hD hεpos hne 0 hd hwfν hmid m k
        (by rw [hlen₁]; exact hk') (by rw [hlen₂]; exact hk')
      have h₃ := SubtypeMixed.adtFieldsCost hD hεpos hne c₂ hd hwfν' hcz m k
        (by rw [hlen₂]; exact hk') hk'
      exact .transRule h₁ (.transRule h₂ h₃)
  | _ => simp only [reduceCtorEq] at *

/-- **H1** for a constructor: the fields of a constructor value below an ADT type at `±Γ_b`
    are related at `±Γ_b` to the instantiated fields. -/
theorem SubtypeMixed.consAdtFieldsPm {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ_b : LftCtx} {G : Finset BC.Lifetime} {Α : BC.LftSet} {T : String} {T_d : BC.TypeDecl}
    {m : Nat} {σs μs : List BC.Value} {βs : List (Option BC.Lifetime)} {ρs : List BC.Value}
    (hd : D.HasTypeDecl T T_d)
    (hwf : (BC.Value.cons T m σs μs).WellFormed D Δ.toBC)
    (h : SubtypeMixed D Δ Γ G (.pm Γ_b) Α (.cons T m σs μs) (.adt T (βs.map BC.LftVar.ofOpt) ρs))
    (k : Nat) (hk : k < μs.length) (hk' : k < (T_d.fieldTypes m βs ρs).length) :
    SubtypeMixed D Δ Γ G (.pm Γ_b) Α μs[k] (T_d.fieldTypes m βs ρs)[k] := by
  have hwf' := h.pkill.wf_fwd hD hwf
  obtain ⟨c, hc⟩ := (h.toTransFreeRecPol hD hwf.toL (hwf.closed _) (hwf'.closed _)).toCost
  exact SubtypeMixed.consAdtFieldsCost hD (fun _ h => by cases h) (fun h => by cases h) c hd hwf
    hc k hk hk'

end BorrowCheck.LLBCA

end
