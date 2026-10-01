module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.SourceConstructorPullback
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.OrdinaryObservation

@[expose] public section

namespace BorrowCheck.BC

private def primitiveDecl : TypeDecl :=
  ⟨[], [⟨"A", .covariant⟩], [⟨[.var "A"]⟩, ⟨[]⟩], none, [true], ∅⟩

private def primitiveD : DeclCtx :=
  ⟨fun T => if T = "Choice" then some primitiveDecl else none, fun _ => none⟩

private def primitiveΔ : TyVarCtx := ⟨{"X"}, ∅⟩

private def primitiveΓ : LftCtx :=
  (LftCtx.empty.addLive ⟨"a"⟩).addLive ⟨"b"⟩

private def primitiveOld : Value := .adt "Choice" [] [.var "X"]
private def primitiveZero : Value := .cons "Choice" 0 [.var "X"] [.var "X"]
private def primitiveOne : Value := .cons "Choice" 1 [.var "X"] []

private def primitiveNode (current : Value) (β : Option Lifetime) (future : Value) : Value :=
  .resLoan (some ⟨"a"⟩) primitiveOld current β future

private def primitiveFuture : Value := .mutLoan (some ⟨"b"⟩) primitiveOld
private def primitiveBase : Value := primitiveNode primitiveOld (some ⟨"b"⟩) primitiveFuture
private def primitiveTarget : Value := primitiveNode primitiveOne (some ⟨"b"⟩) primitiveFuture
private def primitiveBad : Value :=
  primitiveNode primitiveZero none (primitiveNode primitiveOne (some ⟨"b"⟩) primitiveOld)
private def primitiveSource : Value := .ifThenElse ⟨0⟩ primitiveBad primitiveTarget

private theorem primitiveD_wf : primitiveD.WellFormed := by
  constructor
  · intro T Td hd
    by_cases hT : T = "Choice"
    · have he : primitiveDecl = Td := by
        simpa only [DeclCtx.HasTypeDecl, primitiveD, if_pos hT, Option.some.injEq] using hd
      subst Td
      simp [TypeDecl.WellFormed, TypeDecl.Consistent, TypeDecl.WellFormedCtors,
        TypeDecl.WfVarianceCond, TypeDecl.WfMoveable, TypeDecl.WfForgettable, primitiveDecl]
      refine ⟨?_, ?_, ?_⟩
      · simp [TypeDecl.boundTyVarCtx, TypeDecl.boundTypeVars]
      · exact .var (i := 0) (by simp) rfl rfl Variance.le_refl
      · have hl : (Value.var "A").allLifetimes = ∅ := by rw [Value.allLifetimes.eq_def]
        have ht : (Value.var "A").typeVars = {"A"} := by rw [Value.typeVars.eq_def]
        have hn : (Value.var "A").noEmptyLifetime := by rw [Value.noEmptyLifetime.eq_def]; trivial
        have hs : (Value.var "A").symbols = ∅ := by rw [Value.symbols.eq_def]
        refine ⟨by simp [hl, ht, hn, hs, TypeDecl.boundLifetimes, TypeDecl.boundTypeVars], ?_⟩
        apply Forgettable.var rfl
        simp [TyVarForget, TypeDecl.tyVarCtx]
    · simp [DeclCtx.HasTypeDecl, primitiveD, hT] at hd
  · intro name fd hf
    cases hf

private theorem primitive_lookup : primitiveD.HasTypeDecl "Choice" primitiveDecl := by
  simp [DeclCtx.HasTypeDecl, primitiveD]

private theorem primitive_zero_fold {Γ : LftCtx} {Α : LftSet} :
    Subtype primitiveD primitiveΔ Γ Α primitiveZero primitiveOld := by
  refine .consAdt rfl rfl primitive_lookup rfl rfl (fun _ _ => .refl rfl)
    (by decide) ?_ rfl (fun _ _ => .refl rfl)
  change [(.var "A" : Value).substDecl primitiveDecl [] [.var "X"]] = [.var "X"]
  rw [Value.substDecl.eq_def]
  simp [TypeDecl.tyArg, primitiveDecl]

private theorem primitive_one_fold {Γ : LftCtx} {Α : LftSet} :
    Subtype primitiveD primitiveΔ Γ Α primitiveOne primitiveOld := by
  exact .consAdt rfl rfl primitive_lookup rfl rfl (fun _ _ => .refl rfl)
    (by decide) rfl rfl (by intro i hi; simp at hi)

private theorem primitive_one_forget {Γ : LftCtx} {Α : LftSet} {inside : Bool} :
    Forgettable primitiveD primitiveΔ Γ Α inside primitiveOne :=
  .cons rfl primitive_lookup rfl (by decide) rfl (by intro i hi; simp at hi)

private theorem primitive_live_a : LftLive primitiveΓ ⟨"a"⟩ := by
  simp [primitiveΓ, LftCtx.addLive, LftCtx.empty, LftLive]

private theorem primitive_live_b : LftLive primitiveΓ ⟨"b"⟩ := by
  simp [primitiveΓ, LftCtx.addLive, LftCtx.empty, LftLive]

private theorem primitive_old_wf : primitiveOld.WellFormed primitiveD primitiveΔ := by
  apply Value.WellFormed.adt_iff.mpr
  exact ⟨⟨primitiveDecl, primitive_lookup, rfl, rfl⟩,
    fun v hv => by
      have he : v = .var "X" := List.mem_singleton.mp hv
      subst v
      exact Value.WellFormed.var_iff.mpr (by simp [primitiveΔ])⟩

private theorem primitive_zero_wf : primitiveZero.WellFormed primitiveD primitiveΔ :=
  ((primitive_zero_fold (Γ := primitiveΓ) (Α := ∅)).wellFormed_iff primitiveD_wf).mpr primitive_old_wf

private theorem primitive_one_wf : primitiveOne.WellFormed primitiveD primitiveΔ :=
  ((primitive_one_fold (Γ := primitiveΓ) (Α := ∅)).wellFormed_iff primitiveD_wf).mpr primitive_old_wf

private theorem primitive_node_wf {v f : Value} {β : Option Lifetime}
    (hv : v.WellFormed primitiveD primitiveΔ)
    (hf : f.WellFormed primitiveD primitiveΔ)
    (hvc : Compat primitiveD primitiveOld v)
    (hfc : Compat primitiveD primitiveOld f) :
    (primitiveNode v β f).WellFormed primitiveD primitiveΔ :=
  Value.WellFormed.resLoan_iff.mpr ⟨hvc, hfc, primitive_old_wf, hv, hf⟩

private theorem primitive_inner_to_future :
    Subtype primitiveD primitiveΔ primitiveΓ ∅
      (primitiveNode primitiveOne (some ⟨"b"⟩) primitiveOld) primitiveFuture := by
  have hc : Compat primitiveD primitiveOld primitiveOne :=
    ((primitive_one_fold (Γ := primitiveΓ) (Α := ∅)).toCompat primitiveD_wf primitive_one_wf).symm
  apply SubtypeTF.toSubtype
  exact .resLoanLeft rfl hc hc.symm
    (.mutBorrow rfl primitive_one_fold primitive_one_forget) (.refl rfl)

private theorem primitive_bad_to_base :
    Subtype primitiveD primitiveΔ primitiveΓ ∅ primitiveBad primitiveBase :=
  .resLoan rfl rfl (.refl rfl) (.deadLe .empty) (.refl rfl)
    primitive_zero_fold primitive_inner_to_future

private theorem primitive_target_to_base :
    Subtype primitiveD primitiveΔ primitiveΓ ∅ primitiveTarget primitiveBase :=
  .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl)
    primitive_one_fold (.refl rfl)

private theorem primitive_current_refinement :
    SourceConstructorRefines primitiveD primitiveΓ primitiveOld primitiveOne :=
  .legacy (ConstructorRefines.fold primitive_lookup (by decide))

private theorem primitive_refinement :
    SourceConstructorRefines primitiveD primitiveΓ primitiveBase primitiveTarget :=
  .resLoanCurrent primitive_live_a primitive_live_b primitive_current_refinement

private theorem primitive_bad_shared_target :
    SharedSubtype primitiveD primitiveΔ primitiveΓ primitiveBad primitiveTarget := by
  have hzero : Compat primitiveD primitiveOld primitiveZero :=
    ((primitive_zero_fold (Γ := primitiveΓ) (Α := ∅)).toCompat primitiveD_wf primitive_zero_wf).symm
  have hone : Compat primitiveD primitiveOld primitiveOne :=
    ((primitive_one_fold (Γ := primitiveΓ) (Α := ∅)).toCompat primitiveD_wf primitive_one_wf).symm
  have hi : Compat primitiveD primitiveOld
      (primitiveNode primitiveOne (some ⟨"b"⟩) primitiveOld) :=
    (Compat.resLoan rfl hone hone.symm hone.symm).symm
  exact .transRule
    (.resLoan (α' := none) rfl rfl (.deadLe .empty) (.refl rfl)
      (.refl rfl) (.refl rfl) (.refl rfl))
    (.transRule (.resLoanActivate rfl rfl .empty hzero (hzero.symm.trans hi))
    (.transRule (.mutLoanDeadLeft rfl rfl .empty (.refl rfl))
      (.resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl) (.refl rfl)
        (.mutLoanRight rfl rfl (.refl rfl)))))

private theorem primitive_base_wf : primitiveBase.WellFormed primitiveD primitiveΔ :=
  primitive_node_wf primitive_old_wf
    (Value.WellFormed.mutLoan_iff.mpr primitive_old_wf)
    (.refl rfl) (Compat.mutLoan rfl (.refl rfl)).symm

private theorem primitive_bad_wf : primitiveBad.WellFormed primitiveD primitiveΔ :=
  (primitive_bad_to_base.wellFormed_iff primitiveD_wf).mpr primitive_base_wf

private theorem primitive_target_wf : primitiveTarget.WellFormed primitiveD primitiveΔ :=
  (primitive_target_to_base.wellFormed_iff primitiveD_wf).mpr primitive_base_wf

private theorem primitive_source_wf : primitiveSource.WellFormed primitiveD primitiveΔ :=
  Value.WellFormed.ifThenElse_iff.mpr
    ⟨primitive_bad_shared_target.toCompat primitiveD_wf primitive_bad_wf,
      primitive_bad_wf, primitive_target_wf⟩

private theorem primitive_old_live : primitiveOld.AllValidLifetimes primitiveΓ := by
  simp [primitiveOld, Value.AllValidLifetimes, Values.AllValidLifetimes]

private theorem primitive_zero_live : primitiveZero.AllValidLifetimes primitiveΓ := by
  simp [primitiveZero, Value.AllValidLifetimes, Values.AllValidLifetimes]

private theorem primitive_one_live : primitiveOne.AllValidLifetimes primitiveΓ := by
  simp [primitiveOne, Value.AllValidLifetimes, Values.AllValidLifetimes]

private theorem primitive_future_live : primitiveFuture.AllValidLifetimes primitiveΓ :=
  ⟨primitive_live_b, primitive_old_live⟩

private theorem primitive_base_live : primitiveBase.AllValidLifetimes primitiveΓ :=
  ⟨primitive_live_a, primitive_live_b, primitive_old_live, primitive_old_live, primitive_future_live⟩

private theorem primitive_target_live : primitiveTarget.AllValidLifetimes primitiveΓ :=
  ⟨primitive_live_a, primitive_live_b, primitive_old_live, primitive_one_live, primitive_future_live⟩

private theorem primitive_source_live : primitiveSource.AllValidLifetimes primitiveΓ :=
  ⟨⟨primitive_live_a, trivial, primitive_old_live, primitive_zero_live,
      primitive_live_a, primitive_live_b, primitive_old_live, primitive_one_live, primitive_old_live⟩,
    primitive_target_live⟩

private theorem primitive_source_to_base :
    Subtype primitiveD primitiveΔ primitiveΓ ∅ primitiveSource primitiveBase :=
  .ifThenElseElim rfl primitive_bad_to_base primitive_target_to_base

private theorem primitive_source_shared_target :
    SharedSubtype primitiveD primitiveΔ primitiveΓ primitiveSource primitiveTarget :=
  .ifThenElseElim rfl primitive_bad_shared_target (.refl rfl)

private theorem primitive_var_unforgettable {Γ : LftCtx} {Α : LftSet} {inside : Bool} :
    ¬ Forgettable primitiveD primitiveΔ Γ Α inside (.var "X") := by
  intro h
  cases h with
  | var hv hc => simp only [TyVarForget, primitiveΔ, Set.mem_empty_iff_false] at hc
  | lit hv | symbolic hv | ifThenElse hv | box hv | tuple hv | mutBorrow hv | shrBorrow hv
  | mutLoan hv | shrLoan hv | resLoan hv | resBorrow hv | adt hv | cons hv | struct hv | bot hv =>
      cases hv

private theorem primitive_zero_unforgettable {Γ : LftCtx} {Α : LftSet} {inside : Bool} :
    ¬ Forgettable primitiveD primitiveΔ Γ Α inside primitiveZero := by
  intro h
  change Forgettable primitiveD primitiveΔ Γ Α inside (.cons "Choice" 0 [.var "X"] [.var "X"]) at h
  cases h with
  | cons hv hd hτ hn hlen hf =>
      cases hv
      exact primitive_var_unforgettable (hf 0 (by decide))
  | var hv | lit hv | symbolic hv | ifThenElse hv | box hv | tuple hv | mutBorrow hv | shrBorrow hv
  | mutLoan hv | shrLoan hv | resLoan hv | resBorrow hv | adt hv | struct hv | bot hv =>
      cases hv

private theorem primitive_zero_not_one {Γ : LftCtx} {Α : LftSet} :
    ¬ Subtype primitiveD primitiveΔ Γ Α primitiveZero primitiveOne := by
  intro h
  have ht := h.toTransFree primitiveD_wf primitive_zero_wf
  change SubtypeTF primitiveD primitiveΔ Γ Α
    (.cons "Choice" 0 [.var "X"] [.var "X"]) (.cons "Choice" 1 [.var "X"] []) at ht
  cases ht with
  | refl he => cases he
  | cons hv ht => cases hv; cases ht
  | literalValue hv | symbolicElim hv | symbolicSubtype hv | symbolicLeft hv
  | ifThenElse hv | ifThenElseElim hv | mutBorrow hv | shrBorrow hv | mutLoan hv | shrLoan hv
  | resLoan hv | resBorrow hv | resLoanLeft hv | resBorrowLeft hv | shrLoanSubsumed hv
  | box hv | tuple hv | mutLoanDeadLeft hv | shrLoanDeadLeft hv | adt hv | adtStruct hv
  | adtStructAdt hv => cases hv
  | resLoanRight ht | resBorrowRight ht | mutBorrowDeadRight ht | shrBorrowDeadRight ht
  | bot hv ht | mutLoanRight hv ht | mutLoanSame hv ht | shrLoanRight hv ht
  | consAdt hv ht => cases ht

private theorem primitive_bad_not_target :
    ¬ Subtype primitiveD primitiveΔ primitiveΓ ∅ primitiveBad primitiveTarget := by
  intro h
  have ht := h.toTransFree primitiveD_wf primitive_bad_wf
  change SubtypeTF primitiveD primitiveΔ primitiveΓ ∅
    (.resLoan (some ⟨"a"⟩) primitiveOld primitiveZero none
      (primitiveNode primitiveOne (some ⟨"b"⟩) primitiveOld))
    (.resLoan (some ⟨"a"⟩) primitiveOld primitiveOne (some ⟨"b"⟩) primitiveFuture) at ht
  cases ht with
  | refl he => cases he
  | resLoan hv ht ha hb hp hc hf =>
      cases hv; cases ht
      exact primitive_zero_not_one hc.toSubtype
  | resLoanLeft hv hp hc hf hi =>
      cases hv
      cases hf with
      | mutBorrow hv hs hf =>
          cases hv
          exact primitive_zero_unforgettable hf
      | var hv | lit hv | symbolic hv | ifThenElse hv | box hv | tuple hv | shrBorrow hv
      | mutLoan hv | shrLoan hv | resLoan hv | resBorrow hv | adt hv | cons hv | struct hv | bot hv =>
          cases hv
  | resLoanRight ht hd =>
      cases ht
      exact hd.not_live primitive_live_a
  | literalValue hv | symbolicElim hv | symbolicSubtype hv | symbolicLeft hv
  | ifThenElse hv | ifThenElseElim hv | mutBorrow hv | shrBorrow hv | mutLoan hv | shrLoan hv
  | resBorrow hv | resBorrowLeft hv | shrLoanSubsumed hv | box hv | tuple hv
  | mutLoanDeadLeft hv | shrLoanDeadLeft hv | adt hv | adtStruct hv | adtStructAdt hv
  | cons hv | consAdt hv => cases hv
  | resBorrowRight ht | mutBorrowDeadRight ht | shrBorrowDeadRight ht | bot hv ht
  | mutLoanRight hv ht | mutLoanSame hv ht | shrLoanRight hv ht => cases ht

private theorem primitive_source_not_target :
    ¬ Subtype primitiveD primitiveΔ primitiveΓ ∅ primitiveSource primitiveTarget := by
  intro h
  have ht := h.toTransFree primitiveD_wf primitive_source_wf
  change SubtypeTF primitiveD primitiveΔ primitiveΓ ∅
    (.ifThenElse ⟨0⟩ primitiveBad primitiveTarget)
    (.resLoan (some ⟨"a"⟩) primitiveOld primitiveOne (some ⟨"b"⟩) primitiveFuture) at ht
  cases ht with
  | ifThenElseElim hv h₀ h₁ =>
      cases hv
      exact primitive_bad_not_target h₀.toSubtype
  | resLoanRight ht hd =>
      cases ht
      exact hd.not_live primitive_live_a
  | refl he => cases he
  | literalValue hv | symbolicElim hv | symbolicSubtype hv | symbolicLeft hv
  | mutBorrow hv | shrBorrow hv | mutLoan hv | shrLoan hv
  | resLoan hv | resBorrow hv | resLoanLeft hv | resBorrowLeft hv | shrLoanSubsumed hv
  | box hv | tuple hv | mutLoanDeadLeft hv | shrLoanDeadLeft hv | adt hv | adtStruct hv
  | adtStructAdt hv | cons hv | consAdt hv => cases hv
  | resBorrowRight ht | mutBorrowDeadRight ht | shrBorrowDeadRight ht
  | bot hv ht | mutLoanRight hv ht | mutLoanSame hv ht | shrLoanRight hv ht
  | ifThenElse hv ht => cases ht

private def PrimitiveGuard (Γ : LftCtx) : Value → Prop
  | .ifThenElse _ x y => PrimitiveGuard Γ x ∨ PrimitiveGuard Γ y
  | .mutLoan α x => ¬ LftDead Γ α ∨ PrimitiveGuard Γ x
  | .shrLoan _ x => PrimitiveGuard Γ x
  | .resLoan α _ c β f =>
      (¬ LftDead Γ α → ¬ LftDead Γ β ∧ PrimitiveGuard Γ c) ∧
      (LftDead Γ α → ¬ LftDead Γ β ∨ PrimitiveGuard Γ f)
  | .mutBorrow α _ _ | .shrBorrow α _ | .resBorrow _ _ α _ => LftDead Γ α
  | .adt T _ _ => T = "Choice"
  | .cons T n _ vs => T = "Choice" ∧ n = 1 ∧ vs = []
  | .bot _ => True
  | .lit _ | .var _ | .symbolic .. | .box _ | .tuple _ => False

private theorem PrimitiveGuard.shared {Δ : TyVarCtx} {Γ : LftCtx} {v w : Value}
    (h : SharedSubtype primitiveD Δ Γ v w) :
    PrimitiveGuard Γ v → PrimitiveGuard Γ w := by
  apply SharedSubtype.rec (t := h)
    (motive_1 := fun Γ v w _ => PrimitiveGuard Γ v → PrimitiveGuard Γ w)
    (motive_2 := fun _ _ _ _ _ => True)
  case refl => intro Γ v w he h; subst w; exact h
  case transRule =>
    intro Γ v u w h₀ h₁ ih₀ ih₁ hg
    exact ih₁ (ih₀ hg)
  case literalValue | symbolicElim | symbolicSubtype | box | tuple =>
    intros
    rename_i hg
    subst_vars
    cases hg
  case bot =>
    intros
    subst_vars
    trivial
  case mutBorrow | shrBorrow | resBorrow =>
    intros
    rename_i hg
    subst_vars
    exact .leDead hg ‹LftGe _ _ _›
  case resBorrowActivate | resBorrowDeadRight =>
    intros
    rename_i hg
    subst_vars
    exact hg
  case mutLoan =>
    intro Γ v w a b c c' hv hw hab hc ih hg
    subst v; subst w
    rcases hg with hn | hg
    · exact .inl (fun hd => hn (.leDead hd hab))
    · exact .inr (ih hg)
  case shrLoan =>
    intro Γ v w a b c c' hv hw hc ih hg
    subst v; subst w
    exact ih hg
  case mutLoanDeadLeft =>
    intro Γ v w a c c' hv hw hd hc ih hg
    subst v; subst w
    exact ih (hg.resolve_left (fun hn => hn hd))
  case shrLoanLeft =>
    intro Γ v w a c c' hv hw hc ih hg
    subst v; subst w
    exact ih hg
  case mutLoanRight =>
    intro Γ v w a c c' hv hw hc ih hg
    subst v; subst w
    by_cases hd : LftDead Γ a
    · have hk := LftCtx.kill_eq_of_dead hd
      rw [hk] at ih
      exact .inr (ih hg)
    · exact .inl hd
  case shrLoanRight =>
    intro Γ v w a c c' hv hw hc ih hg
    subst v; subst w
    exact ih hg
  case resLoan =>
    intro Γ v w a a' b b' p p' c c' f f' hv hw ha hb hp hc hf ihc ihf hg
    subst v; subst w
    constructor
    · intro hn
      have hn₀ : ¬ LftDead Γ a := fun hd => hn (.leDead hd ha)
      exact ⟨fun hd => (hg.1 hn₀).1 (.leDead hd hb), ihc (hg.1 hn₀).2⟩
    · intro hd
      by_cases hd₀ : LftDead Γ a
      · rcases hg.2 hd₀ with hn | hgf
        · exact .inl (fun hd' => hn (.leDead hd' hb))
        · exact .inr (ihf hgf)
      · exact .inl (fun hd' => (hg.1 hd₀).1 (.leDead hd' hb))
  case resLoanActivate =>
    intro Γ v w a b p c f hv hw hd hp hc hg
    subst v; subst w
    exact hg.2 hd
  case resLoanDeadRight =>
    intro Γ v w a b p c f hv hw hd hp hc hg
    subst v; subst w
    exact ⟨fun hn => (hn hd).elim, fun _ => hg⟩
  case mutBorrowDeadRight | shrBorrowDeadRight =>
    intros
    subst_vars
    assumption
  case adt =>
    intro Γ v w T Td as bs ts us hv hw hd hα hle hτ ht ih hg
    subst v; subst w
    exact hg
  case cons =>
    intro Γ v w T n ts us xs ys hv hw hτ ht hlen hf ih hg
    subst v; subst w
    obtain ⟨hT, hn, hnil⟩ := hg
    have hys : ys = [] := by apply List.eq_nil_of_length_eq_zero; rw [← hlen, hnil]; rfl
    exact ⟨hT, hn, hys⟩
  case consAdt =>
    intro Γ v w T Td n as ts us xs fs hv hw hd hα hτ ht hn he hlen hf ih hg
    subst v; subst w
    exact hg.1
  case adtStruct =>
    intro Γ v w T Td as ts us xs fs hv hw hd hα hone hτ ht he hlen hf ih hg
    subst v; subst w
    change T = "Choice" at hg
    subst T
    have he : Td = primitiveDecl := (primitive_lookup.unique hd).symm
    subst Td
    cases hone
  case ifThenElse =>
    intro Γ v w a b a' b' s hv hw h₀ h₁ ih₀ ih₁ hg
    subst v; subst w
    exact hg.elim (fun h => .inl (ih₀ h)) (fun h => .inr (ih₁ h))
  case ifThenElseElim =>
    intro Γ v w a b s hv h₀ h₁ ih₀ ih₁ hg
    subst v
    exact hg.elim ih₀ ih₁
  case covariant | contravariant | invariant => intros; trivial

private theorem PrimitiveGuard.access {Γ : LftCtx} {v w : Value} {P : Projs}
    {Pi : PathElems} {k : Capa} (h : Access Γ v P k w Pi)
    (hl : v.AllValidLifetimes Γ) (hg : PrimitiveGuard Γ v) : PrimitiveGuard Γ w := by
  induction h with
  | base hP he hPi => subst he; exact hg
  | derefBox hv hP hPi hi ih => subst hv; cases hg
  | derefMutBorrow hv hP hPi hk hi ih =>
      subst hv
      exact (hg.not_live hl.1).elim
  | derefSharedBorrow hv hP hPi hk hi ih =>
      subst hv
      exact (hg.not_live hl.1).elim
  | enterMutableLoan hv hd hP hPi hi ih =>
      subst hv
      exact ih hl.2 (hg.resolve_left (fun hn => hn hd))
  | enterSharedLoan hv hk hP hPi hi ih =>
      subst hv
      exact ih hl.2 hg
  | @enterReservedLoan v w p c f α β ps P projs Pi k hv hα hk hP hPi hi ih =>
      subst hv
      apply ih hl.2.2.2.1
      apply (hg.1 ?_).2
      intro hd
      cases α with
      | none => exact hα.elim
      | some α => exact hd.not_live hα
  | fieldTuple hv hg' hP hPi hi ih => subst hv; cases hg
  | fieldCons hv hget hP hPi hi ih =>
      subst hv
      rw [hg.2.2] at hget
      cases hget

private theorem primitive_target_guard : PrimitiveGuard primitiveΓ primitiveTarget := by
  exact ⟨fun _ => ⟨fun hd => hd.not_live primitive_live_b, rfl, rfl, rfl⟩,
    fun _ => .inl (fun hd => hd.not_live primitive_live_b)⟩

private theorem primitive_source_coherent :
    AccessCoherent primitiveD primitiveΔ primitiveΓ primitiveSource := by
  intro σ P Pi a p c f hl hs ha hα
  have hg : PrimitiveGuard primitiveΓ σ :=
    PrimitiveGuard.shared hs (.inr primitive_target_guard)
  have ho := PrimitiveGuard.access ha hl hg
  exact (ho.1 (fun hd => hd.not_live hα)).1 .empty

/-- The original conditional refinement guarantee fails already for one
live reserved-current step, despite actual whole-source access coherence. -/
theorem source_constructor_refine_subtype_live_current_counterexample :
    ∃ (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (s : SymbolId)
      (τ₀ τ₁ : Value) (a b : Lifetime) (p old new f : Value),
      D.WellFormed ∧
      (Value.ifThenElse s τ₀ τ₁).WellFormed D Δ ∧
      (Value.ifThenElse s τ₀ τ₁).AllValidLifetimes Γ ∧
      (Value.resLoan (some a) p old (some b) f).AllValidLifetimes Γ ∧
      LftLive Γ a ∧ LftLive Γ b ∧
      SourceConstructorRefines D Γ old new ∧
      SourceConstructorRefines D Γ
        (.resLoan (some a) p old (some b) f) (.resLoan (some a) p new (some b) f) ∧
      SubtypeTF D Δ Γ ∅ τ₀ (.resLoan (some a) p old (some b) f) ∧
      SubtypeTF D Δ Γ ∅ τ₁ (.resLoan (some a) p old (some b) f) ∧
      Subtype D Δ Γ ∅ (.ifThenElse s τ₀ τ₁) (.resLoan (some a) p old (some b) f) ∧
      SharedSubtype D Δ Γ τ₀ (.resLoan (some a) p new (some b) f) ∧
      SharedSubtype D Δ Γ τ₁ (.resLoan (some a) p new (some b) f) ∧
      SharedSubtype D Δ Γ (.ifThenElse s τ₀ τ₁) (.resLoan (some a) p new (some b) f) ∧
      AccessCoherent D Δ Γ (.ifThenElse s τ₀ τ₁) ∧
      ¬ Subtype D Δ Γ ∅ (.ifThenElse s τ₀ τ₁) (.resLoan (some a) p new (some b) f) := by
  exact ⟨primitiveD, primitiveΔ, primitiveΓ, ⟨0⟩, primitiveBad, primitiveTarget,
    ⟨"a"⟩, ⟨"b"⟩, primitiveOld, primitiveOld, primitiveOne, primitiveFuture,
    primitiveD_wf, primitive_source_wf, primitive_source_live, primitive_base_live,
    primitive_live_a, primitive_live_b, primitive_current_refinement, primitive_refinement,
    primitive_bad_to_base.toTransFree primitiveD_wf primitive_bad_wf,
    primitive_target_to_base.toTransFree primitiveD_wf primitive_target_wf,
    primitive_source_to_base, primitive_bad_shared_target, .refl rfl,
    primitive_source_shared_target, primitive_source_coherent, primitive_source_not_target⟩

/-- Direct refutation of the original universally quantified theorem contract. -/
theorem source_constructor_refine_subtype_contract_false :
    ¬ (∀ {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
        {source base target : Value},
      D.WellFormed → source.WellFormed D Δ →
      source.AllValidLifetimes Γ → base.AllValidLifetimes Γ →
      SourceConstructorRefines D Γ base target →
      Subtype D Δ Γ Α source base → SharedSubtype D Δ Γ source target →
      (ConstructorRefines D base target ∨ AccessCoherent D Δ Γ source) →
      Subtype D Δ Γ Α source target) := by
  intro h
  exact primitive_source_not_target
    (h primitiveD_wf primitive_source_wf primitive_source_live primitive_base_live
      primitive_refinement primitive_source_to_base primitive_source_shared_target
      (.inr primitive_source_coherent))

end BorrowCheck.BC

end
