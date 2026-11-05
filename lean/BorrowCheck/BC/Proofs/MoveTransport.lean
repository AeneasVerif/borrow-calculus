/-
  BorrowCheck.BC.Proofs.MoveTransport — inverting BC subtyping for moveability.

  `Subtype μ τ → τ.isMoveable → μ.isMoveable` is **false**: `Subtype-Bot` puts
  every forgettable type below `⊥⟨τ_b⟩`, and a bottom is moveable; `Subtype-Adt-
  Struct` unfolds a folded ADT (whose moveability is move-clause based) into a
  constructor application (whose moveability is field based), so a folded ADT with
  no move clause can sit below a moveable constructor application. There is no
  sound *type-level* backward transport of moveability, so this module instead
  provides, per source head, an inversion of the trans-free subtyping mirror
  `SubtypeTF`, taken as an explicit hypothesis: from `SubtypeTF μ τ` with
  `τ.isMoveable`, it extracts either `Forgettable D Δ Γ false μ` or a structural
  certificate — for a tuple/constructor application, each field sits below some
  moveable type; for a loan, the lifetime is dead/empty and the inner type sits
  below some moveable type. The folded/unfolded asymmetry is harmless at the
  LLBCα level, where an ADT value always carries its fields, so
  `LLBCA.hasType_isMoveable` folds a folded-ADT value to a constructor application
  and consumes `Subtype.isMoveable_inv_cons`. These inversions take their
  enriched TF premise explicitly; callers may obtain it through the proved
  normalizer `Subtype.toTransFree`.
-/

module

public import BorrowCheck.BC.Proofs.SubtypeTransport
public import BorrowCheck.BC.Proofs.Substitution
public import BorrowCheck.BC.Proofs.Transitivity
public import BorrowCheck.BC.Proofs.TransFree
public import BorrowCheck.BC.Proofs.Moveable
public import BorrowCheck.BC.Proofs.ForgetInversion
public import BorrowCheck.Tactics.SubstFree

@[expose] public section

namespace BorrowCheck.BC

/-! ### Field moveability of a folded ADT -/

private theorem getElem_name_inj {T_d : TypeDecl}
    (hnodup : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {i j : Nat} (hi : i < T_d.typeVars.length) (hj : j < T_d.typeVars.length)
    (hname : (T_d.typeVars[i]).name = (T_d.typeVars[j]).name) : i = j := by
  have hmap : (T_d.typeVars.map TyVarBinder.name)[i]'(by simpa using hi) =
      (T_d.typeVars.map TyVarBinder.name)[j]'(by simpa using hj) := by
    simpa using hname
  exact hnodup.getElem_inj_iff.mp hmap


/-- **Every declared field type of a moveable folded ADT is moveable** (non-relaxed
    analogue of the deleted `TypeDecl.fieldTypes_isMoveableD`). -/
private theorem TypeDecl.fieldTypes_isMoveable {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)}
    {τs : List Value} (hd : D.HasTypeDecl T T_d)
    (hlen : τs.length = T_d.typeVars.length)
    (hmv : Value.isMoveable D Δ (.adt T (αs.map LftVar.ofOpt) τs))
    (n : Nat) {γs : List (Option Lifetime)} {σ : Value} (hσ : σ ∈ T_d.fieldTypes n αs τs γs) :
    σ.isMoveable D Δ := by
  obtain ⟨_, T_dm, C, hdm, hmove, hsel⟩ := Value.isMoveable_adt.mp hmv
  rw [hdm.unique hd] at hmove
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hσ
  have hwfT := hD.typeDecl hd
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor] at hf ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hf; simp at hf
    | some Ctor => simpa using List.mem_of_getElem? hn
  have hdecl : f.isMoveable D T_d.tyVarCtxMove :=
    hwfT.2.2.2.1 C hmove _ hctor f hf
  refine Value.isMoveable_substDecl (T_d := T_d.ctorBinders n) hlen ?_ f hdecl
  intro j hj hjmove hj'
  simp only [TyVarMove, TypeDecl.tyVarCtxMove, TypeDecl.tyVarCtx, TypeDecl.ctorBinders,
    Set.mem_union, Set.mem_ofPred_eq] at hjmove hj ⊢
  rcases hjmove with ⟨_, _, _, heq⟩ | ⟨i, hi, C', hmove', hC', heq⟩
  · injection heq with _ hc
    simp at hc
  · injection heq with hname _
    rw [hmove] at hmove'
    injection hmove' with hCC
    subst hCC
    have hij : i = j := getElem_name_inj hwfT.1.typeVars_nodup hi hj hname.symm
    subst hij
    exact hsel i hj' hC'

/-! ### Inverting `SubtypeTF` for moveability, by source head -/

private theorem resLoan_synthetic_size {α β : Option LftVar} {p c f : Value} :
    sizeOf (Value.mutLoan β f) < sizeOf (Value.resLoan α p c β f) := by
  have hα : 0 < sizeOf α := by
    cases α with
    | none => simp
    | some α => simp; omega
  simp only [Value.mutLoan.sizeOf_spec, Value.resLoan.sizeOf_spec]
  omega

private theorem resBorrow_synthetic_size {α β : Option LftVar} {p f : Value} :
    sizeOf (Value.mutBorrow β f p) < sizeOf (Value.resBorrow α p β f) := by
  have hα : 0 < sizeOf α := by
    cases α with
    | none => simp
    | some α => simp; omega
  simp only [Value.mutBorrow.sizeOf_spec, Value.resBorrow.sizeOf_spec]
  omega

/-- **Type-variable inversion.** A type variable below a moveable type is either
    move-declared or forgettable. -/
theorem Subtype.isMoveable_inv_var {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {a : String} {τ₀ : Value}
    (h : SubtypeTF D Δ Γ Α (.var a) τ₀) (hmv : τ₀.isMoveable D Δ) :
    TyVarMove Δ a ∨ Forgettable D Δ Γ Α false (.var a) := by
  have key : ∀ n, ∀ {τ : Value}, sizeOf τ < n →
      SubtypeTF D Δ Γ Α (.var a) τ → τ.isMoveable D Δ →
      TyVarMove Δ a ∨ Forgettable D Δ Γ Α false (.var a) := by
    intro n
    induction n with
    | zero => intro τ hs; omega
    | succ n ih =>
        intro τ hs h hmv
        cases h with
        | literalValue he => cases he
        | symbolicElim he => cases he
        | symbolicLeft he => cases he
        | fnPtr he => cases he
        | symbolicSubtype he => cases he
        | ifThenElse he => cases he
        | resLoan he | resBorrow he | resLoanLeft he | resBorrowLeft he => simp at he
        | resLoanRight he _ _ _ hsub =>
            subst he
            simp only [Value.isMoveable_resLoan] at hmv
            exact ih (lt_of_lt_of_le resLoan_synthetic_size (Nat.le_of_lt_succ hs))
              hsub (Value.isMoveable_mutLoan.mpr ⟨hmv.2.1, hmv.2.2⟩)
        | resBorrowRight he hsub =>
            subst he
            exact ih (lt_of_lt_of_le resBorrow_synthetic_size (Nat.le_of_lt_succ hs))
              hsub (.mutBorrow rfl)
        | refl he =>
            subst he
            simp only [Value.isMoveable_var] at hmv
            exact Or.inl hmv
        | bot he _ hf _ =>
            subst he
            exact Or.inr hf
        | mutLoanRightForget he heτ hsub _ =>
            subst he; subst heτ
            simp only [Value.isMoveable_mutLoan, LftVar.monadLift_eq_none] at hmv
            obtain ⟨hnone, hmv'⟩ := hmv
            subst hnone
            simp only [LftCtx.kill] at hsub
            exact ih (by simp only [Value.mutLoan.sizeOf_spec] at hs; omega) hsub hmv'
        | mutLoanRight he heτ hsub =>
            subst he; subst heτ
            simp only [Value.isMoveable_mutLoan, LftVar.monadLift_eq_none] at hmv
            obtain ⟨_, hmv'⟩ := hmv
            exact ih (by simp only [Value.mutLoan.sizeOf_spec] at hs; omega) hsub hmv'
        | shrLoanRight he heτ hsub =>
            subst he; subst heτ
            simp only [Value.isMoveable_shrLoan, LftVar.monadLift_eq_none] at hmv
            obtain ⟨hnone, hmv'⟩ := hmv
            subst hnone
            exact ih (by simp only [Value.shrLoan.sizeOf_spec] at hs; omega)
              (hsub.retarget_alpha (AlphaRetarget.same.insert_dead LftDead.empty)) hmv'
        | mutBorrow he | shrBorrow he | mutLoan he | shrLoan he | box he
        | tuple he | adt he | cons he | consAdt he | adtStruct he | adtStructAdt he
        | mutLoanDeadLeft he | shrLoanDeadLeft he | shrLoanSubsumed he =>
            exact absurd he (by simp)
  exact key (sizeOf τ₀ + 1) (Nat.lt_succ_self _) h hmv

/-- **Tuple inversion.** A tuple below a moveable type is either forgettable, or
    each component sits below some moveable type. -/
theorem Subtype.isMoveable_inv_tuple {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {μs : List Value} {τ₀ : Value}
    (h : SubtypeTF D Δ Γ Α (.tuple μs) τ₀) (hmv : τ₀.isMoveable D Δ) :
    Forgettable D Δ Γ Α false (.tuple μs) ∨
      ∀ i (hi : i < μs.length),
        ∃ ρ, Subtype D Δ Γ Α μs[i] ρ ∧ ρ.isMoveable D Δ := by
  have key : ∀ n, ∀ {τ : Value}, sizeOf τ < n →
      SubtypeTF D Δ Γ Α (.tuple μs) τ → τ.isMoveable D Δ →
      Forgettable D Δ Γ Α false (.tuple μs) ∨
        ∀ i (hi : i < μs.length),
          ∃ ρ, Subtype D Δ Γ Α μs[i] ρ ∧ ρ.isMoveable D Δ := by
    intro n
    induction n with
    | zero => intro τ hs; omega
    | succ n ih =>
        intro τ hs h hmv
        cases h with
        | literalValue he => cases he
        | symbolicElim he => cases he
        | symbolicLeft he => cases he
        | fnPtr he => cases he
        | symbolicSubtype he => cases he
        | ifThenElse he => cases he
        | resLoan he | resBorrow he | resLoanLeft he | resBorrowLeft he => simp at he
        | resLoanRight he _ _ _ hsub =>
            subst he
            simp only [Value.isMoveable_resLoan] at hmv
            exact ih (lt_of_lt_of_le resLoan_synthetic_size (Nat.le_of_lt_succ hs))
              hsub (Value.isMoveable_mutLoan.mpr ⟨hmv.2.1, hmv.2.2⟩)
        | resBorrowRight he hsub =>
            subst he
            exact ih (lt_of_lt_of_le resBorrow_synthetic_size (Nat.le_of_lt_succ hs))
              hsub (.mutBorrow rfl)
        | refl he =>
            subst he
            simp only [Value.isMoveable_tuple] at hmv
            exact Or.inr fun i hi =>
              ⟨μs[i], .refl rfl, hmv _ (List.getElem_mem hi)⟩
        | bot he _ hf _ =>
            subst he
            exact Or.inl hf
        | tuple he₀ he₁ hlen hfields =>
            injection he₀ with heμ
            subst heμ; subst he₁
            simp only [Value.isMoveable_tuple] at hmv
            refine Or.inr fun i hi => ⟨_, (hfields i hi).toSubtype, ?_⟩
            exact hmv _ (List.getElem_mem (by omega))
        | mutLoanRightForget he heτ hsub _ =>
            subst he; subst heτ
            simp only [Value.isMoveable_mutLoan, LftVar.monadLift_eq_none] at hmv
            obtain ⟨hnone, hmv'⟩ := hmv
            subst hnone
            simp only [LftCtx.kill] at hsub
            exact ih (by simp only [Value.mutLoan.sizeOf_spec] at hs; omega) hsub hmv'
        | mutLoanRight he heτ hsub =>
            subst he; subst heτ
            simp only [Value.isMoveable_mutLoan, LftVar.monadLift_eq_none] at hmv
            obtain ⟨_, hmv'⟩ := hmv
            exact ih (by simp only [Value.mutLoan.sizeOf_spec] at hs; omega) hsub hmv'
        | shrLoanRight he heτ hsub =>
            subst he; subst heτ
            simp only [Value.isMoveable_shrLoan, LftVar.monadLift_eq_none] at hmv
            obtain ⟨hnone, hmv'⟩ := hmv
            subst hnone
            exact ih (by simp only [Value.shrLoan.sizeOf_spec] at hs; omega)
              (hsub.retarget_alpha (AlphaRetarget.same.insert_dead LftDead.empty)) hmv'
        | mutBorrow he | shrBorrow he | mutLoan he | shrLoan he | box he
        | adt he | cons he | consAdt he | adtStruct he | adtStructAdt he
        | mutLoanDeadLeft he | shrLoanDeadLeft he | shrLoanSubsumed he =>
            exact absurd he (by simp)
  exact key (sizeOf τ₀ + 1) (Nat.lt_succ_self _) h hmv

/-- **Mutable-loan inversion.** A mutable loan below a moveable type is either
    forgettable, or its lifetime is dead/empty and its inner type sits below some
    moveable type. -/
theorem Subtype.isMoveable_inv_mutLoan {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {α : Option Lifetime} {τ_i τ₀ : Value}
    (h : SubtypeTF D Δ Γ Α (.mutLoan α τ_i) τ₀) (hmv : τ₀.isMoveable D Δ) :
    Forgettable D Δ Γ Α false (.mutLoan α τ_i) ∨
      ((α = none ∨ LftDead Γ α) ∧
        ∃ ρ, Subtype D Δ Γ Α τ_i ρ ∧ ρ.isMoveable D Δ) := by
  have key : ∀ n, ∀ {τ : Value}, sizeOf τ < n →
      SubtypeTF D Δ Γ Α (.mutLoan α τ_i) τ → τ.isMoveable D Δ →
      Forgettable D Δ Γ Α false (.mutLoan α τ_i) ∨
        ((α = none ∨ LftDead Γ α) ∧
          ∃ ρ, Subtype D Δ Γ Α τ_i ρ ∧ ρ.isMoveable D Δ) := by
    intro n
    induction n with
    | zero => intro τ hs; omega
    | succ n ih =>
        intro τ hs h hmv
        cases h with
        | literalValue he => cases he
        | symbolicElim he => cases he
        | symbolicLeft he => cases he
        | fnPtr he => cases he
        | symbolicSubtype he => cases he
        | ifThenElse he => cases he
        | resLoan he | resBorrow he | resLoanLeft he | resBorrowLeft he => simp at he
        | resLoanRight he _ _ _ hsub =>
            subst he
            simp only [Value.isMoveable_resLoan] at hmv
            exact ih (lt_of_lt_of_le resLoan_synthetic_size (Nat.le_of_lt_succ hs))
              hsub (Value.isMoveable_mutLoan.mpr ⟨hmv.2.1, hmv.2.2⟩)
        | resBorrowRight he hsub =>
            subst he
            exact ih (lt_of_lt_of_le resBorrow_synthetic_size (Nat.le_of_lt_succ hs))
              hsub (.mutBorrow rfl)
        | refl he =>
            subst he
            simp only [Value.isMoveable_mutLoan, LftVar.monadLift_eq_none] at hmv
            exact Or.inr ⟨Or.inl hmv.1, τ_i, .refl rfl, hmv.2⟩
        | bot he _ hf _ =>
            subst he
            exact Or.inl hf
        | mutLoan he₀ he₁ hlft hsub =>
            injection he₀ with heα heτ
            rw [LftVar.monadLift_inj] at heα
            subst heα; subst heτ; subst he₁
            simp only [Value.isMoveable_mutLoan, LftVar.monadLift_eq_none] at hmv
            obtain ⟨hβnone, hmv'⟩ := hmv
            subst hβnone
            exact Or.inr ⟨Or.inr (.leDead .empty hlft), _, hsub.toSubtype, hmv'⟩
        | mutLoanDeadLeft he₀ he₁ hdead hsub =>
            injection he₀ with heα heτ
            rw [LftVar.monadLift_inj] at heα
            subst heα; subst heτ; subst he₁
            exact Or.inr ⟨Or.inr hdead, _, hsub.toSubtype, hmv⟩
        | mutLoanRightForget he heτ hsub _ =>
            subst he; subst heτ
            simp only [Value.isMoveable_mutLoan, LftVar.monadLift_eq_none] at hmv
            obtain ⟨hnone, hmv'⟩ := hmv
            subst hnone
            simp only [LftCtx.kill] at hsub
            exact ih (by simp only [Value.mutLoan.sizeOf_spec] at hs; omega) hsub hmv'
        | mutLoanRight he heτ hsub =>
            subst he; subst heτ
            simp only [Value.isMoveable_mutLoan, LftVar.monadLift_eq_none] at hmv
            obtain ⟨_, hmv'⟩ := hmv
            exact ih (by simp only [Value.mutLoan.sizeOf_spec] at hs; omega) hsub hmv'
        | shrLoanRight he heτ hsub =>
            subst he; subst heτ
            simp only [Value.isMoveable_shrLoan, LftVar.monadLift_eq_none] at hmv
            obtain ⟨hnone, hmv'⟩ := hmv
            subst hnone
            exact ih (by simp only [Value.shrLoan.sizeOf_spec] at hs; omega)
              (hsub.retarget_alpha (AlphaRetarget.same.insert_dead LftDead.empty)) hmv'
        | mutBorrow he | shrBorrow he | shrLoan he | box he
        | tuple he | adt he | cons he | consAdt he | adtStruct he | adtStructAdt he
        | shrLoanDeadLeft he | shrLoanSubsumed he =>
            exact absurd he (by simp)
  exact key (sizeOf τ₀ + 1) (Nat.lt_succ_self _) h hmv

/-- A reserved loan below a moveable type is forgettable, or its future-loan
    observer is dead and that future loan lies below a moveable type. -/
theorem Subtype.isMoveable_inv_resLoan {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {α β : Option Lifetime} {p c f τ : Value}
    (h : SubtypeTF D Δ Γ Α (.resLoan α p c β f) τ) (hmv : τ.isMoveable D Δ) :
    Forgettable D Δ Γ Α false (.resLoan α p c β f) ∨
      (LftDead Γ β ∧ ∃ ρ, Subtype D Δ Γ Α (.mutLoan β f) ρ ∧ ρ.isMoveable D Δ) := by
  have key : ∀ n, ∀ {τ : Value}, sizeOf τ < n →
      SubtypeTF D Δ Γ Α (.resLoan α p c β f) τ → τ.isMoveable D Δ →
      Forgettable D Δ Γ Α false (.resLoan α p c β f) ∨
        (LftDead Γ β ∧ ∃ ρ, Subtype D Δ Γ Α (.mutLoan β f) ρ ∧ ρ.isMoveable D Δ) := by
    intro n
    induction n with
    | zero => intro τ hs; omega
    | succ n ih =>
        intro τ hs h hmv
        cases h with
        | literalValue he => cases he
        | symbolicElim he => cases he
        | symbolicLeft he => cases he
        | fnPtr he => cases he
        | symbolicSubtype he => cases he
        | ifThenElse he => cases he
        | refl he =>
            subst he
            simp only [Value.isMoveable_resLoan, LftVar.monadLift_eq_none] at hmv
            obtain ⟨_, rfl, hmvf⟩ := hmv
            exact Or.inr ⟨.empty, _, .refl rfl, .mutLoan rfl rfl hmvf⟩
        | bot he ht hf hc =>
            subst he
            exact Or.inl hf
        | resLoan he ht ha hb hp hc hf =>
            injection he
            subst_free
            simp only [Value.isMoveable_resLoan, LftVar.monadLift_eq_none] at hmv
            rw [hmv.2.1] at hb
            have hd := LftDead.leDead LftDead.empty hb
            exact Or.inr ⟨hd, _, .mutLoanDeadLeft rfl rfl (by decide) hd hf.toSubtype, hmv.2.2⟩
        | resLoanLeft he hpc hcf hcs hce hforget' hsub =>
            injection he
            subst_free
            have hwitness : ∃ ρ, Subtype D Δ Γ Α _ ρ ∧ ρ.isMoveable D Δ :=
              ⟨_, hsub.toSubtype, hmv⟩
            rcases Subtype.isMoveable_inv_mutLoan hsub hmv with hforget | ⟨hd, ht⟩
            · /- The guard of the activated loan is below the reserved one's own
                 mutable borrow, so the reserved loan is forgettable. -/
              refine Or.inl (.resLoan rfl ?_ hforget)
              exact .subtype (.mutBorrow (β := none) rfl rfl (.deadLe .empty) (.refl rfl) hcs)
                hforget'.of_empty_alpha
            · rcases hd with rfl | hd
              · exact Or.inr ⟨.empty, hwitness⟩
              · exact Or.inr ⟨hd, hwitness⟩
        | resLoanRight ht hd hpc hcf hsub =>
            subst ht
            simp only [Value.isMoveable_resLoan] at hmv
            exact ih (lt_of_lt_of_le resLoan_synthetic_size (Nat.le_of_lt_succ hs))
              hsub (Value.isMoveable_mutLoan.mpr ⟨hmv.2.1, hmv.2.2⟩)
        | resBorrowRight ht hsub =>
            subst ht
            exact ih (lt_of_lt_of_le resBorrow_synthetic_size (Nat.le_of_lt_succ hs))
              hsub (.mutBorrow rfl)
        | mutLoanRightForget he ht hsub hi =>
            subst he; subst ht
            simp only [Value.isMoveable_mutLoan, LftVar.monadLift_eq_none] at hmv
            obtain ⟨rfl, hmv⟩ := hmv
            simp only [LftCtx.kill] at hsub
            exact ih (by simp only [Value.mutLoan.sizeOf_spec] at hs; omega) hsub hmv
        | mutLoanRight he ht hsub =>
            subst he; subst ht
            exact ih (by simp only [Value.mutLoan.sizeOf_spec] at hs; omega) hsub (Value.isMoveable_mutLoan.mp hmv).2
        | shrLoanRight he ht hsub =>
            subst he; subst ht
            simp only [Value.isMoveable_shrLoan, LftVar.monadLift_eq_none] at hmv
            obtain ⟨rfl, hmv⟩ := hmv
            exact ih (by simp only [Value.shrLoan.sizeOf_spec] at hs; omega)
              (hsub.retarget_alpha (AlphaRetarget.same.insert_dead LftDead.empty)) hmv
        | mutBorrow he | shrBorrow he | mutLoan he | shrLoan he | box he
        | tuple he | adt he | cons he | consAdt he | adtStruct he | adtStructAdt he
        | mutLoanDeadLeft he | shrLoanDeadLeft he | shrLoanSubsumed he
        | resBorrow he | resBorrowLeft he => cases he
  exact key (sizeOf τ + 1) (Nat.lt_succ_self _) h hmv

/-- **Shared-loan inversion.** As `isMoveable_inv_mutLoan`, for shared loans.

    Unlike the other four inversions this one is stated at `Α = ∅`: at a nonempty
    `Α` it is **false**, because `Subtype-SharedLoan-Subsumed` puts a *live*
    shared loan below its own content whenever the loan's lifetime is subsumed by
    an enclosing target-side one. With `a` declared `Move` but not `Forget` and
    `β` live, `Γ; {β} ⊢ shrLoan β a ≤ a` holds, `a` is moveable, and neither
    disjunct below does. -/
theorem Subtype.isMoveable_inv_shrLoan {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {α : Option Lifetime} {τ_i τ₀ : Value}
    (h : SubtypeTF D Δ Γ ∅ (.shrLoan α τ_i) τ₀) (hmv : τ₀.isMoveable D Δ) :
    Forgettable D Δ Γ ∅ false (.shrLoan α τ_i) ∨
      ((α = none ∨ LftDead Γ α) ∧
        ∃ ρ, Subtype D Δ Γ ∅ τ_i ρ ∧ ρ.isMoveable D Δ) := by
  have key : ∀ n, ∀ {τ : Value}, sizeOf τ < n →
      SubtypeTF D Δ Γ ∅ (.shrLoan α τ_i) τ → τ.isMoveable D Δ →
      Forgettable D Δ Γ ∅ false (.shrLoan α τ_i) ∨
        ((α = none ∨ LftDead Γ α) ∧
          ∃ ρ, Subtype D Δ Γ ∅ τ_i ρ ∧ ρ.isMoveable D Δ) := by
    intro n
    induction n with
    | zero => intro τ hs; omega
    | succ n ih =>
        intro τ hs h hmv
        cases h with
        | literalValue he => cases he
        | symbolicElim he => cases he
        | symbolicLeft he => cases he
        | fnPtr he => cases he
        | symbolicSubtype he => cases he
        | ifThenElse he => cases he
        | resLoan he | resBorrow he | resLoanLeft he | resBorrowLeft he => simp at he
        | resLoanRight he _ _ _ hsub =>
            subst he
            simp only [Value.isMoveable_resLoan] at hmv
            exact ih (lt_of_lt_of_le resLoan_synthetic_size (Nat.le_of_lt_succ hs))
              hsub (Value.isMoveable_mutLoan.mpr ⟨hmv.2.1, hmv.2.2⟩)
        | resBorrowRight he hsub =>
            subst he
            exact ih (lt_of_lt_of_le resBorrow_synthetic_size (Nat.le_of_lt_succ hs))
              hsub (.mutBorrow rfl)
        | refl he =>
            subst he
            simp only [Value.isMoveable_shrLoan, LftVar.monadLift_eq_none] at hmv
            exact Or.inr ⟨Or.inl hmv.1, τ_i, .refl rfl, hmv.2⟩
        | bot he _ hf _ =>
            subst he
            exact Or.inl hf
        | shrLoan he₀ he₁ hlft hsub =>
            injection he₀ with heα heτ
            rw [LftVar.monadLift_inj] at heα
            subst heα; subst heτ; subst he₁
            simp only [Value.isMoveable_shrLoan, LftVar.monadLift_eq_none] at hmv
            obtain ⟨hβnone, hmv'⟩ := hmv
            subst hβnone
            exact Or.inr ⟨Or.inr (.leDead .empty hlft), _,
              (hsub.retarget_alpha
                (AlphaRetarget.same.insert_dead LftDead.empty)).toSubtype, hmv'⟩
        | shrLoanDeadLeft he₀ he₁ hdead hsub =>
            injection he₀ with heα heτ
            rw [LftVar.monadLift_inj] at heα
            subst heα; subst heτ; subst he₁
            exact Or.inr ⟨Or.inr hdead, _, hsub.toSubtype, hmv⟩
        | mutLoanRightForget he heτ hsub _ =>
            subst he; subst heτ
            simp only [Value.isMoveable_mutLoan, LftVar.monadLift_eq_none] at hmv
            obtain ⟨hnone, hmv'⟩ := hmv
            subst hnone
            simp only [LftCtx.kill] at hsub
            exact ih (by simp only [Value.mutLoan.sizeOf_spec] at hs; omega) hsub hmv'
        | mutLoanRight he heτ hsub =>
            subst he; subst heτ
            simp only [Value.isMoveable_mutLoan, LftVar.monadLift_eq_none] at hmv
            obtain ⟨_, hmv'⟩ := hmv
            exact ih (by simp only [Value.mutLoan.sizeOf_spec] at hs; omega) hsub hmv'
        | shrLoanRight he heτ hsub =>
            subst he; subst heτ
            simp only [Value.isMoveable_shrLoan, LftVar.monadLift_eq_none] at hmv
            obtain ⟨hnone, hmv'⟩ := hmv
            subst hnone
            exact ih (by simp only [Value.shrLoan.sizeOf_spec] at hs; omega)
              (hsub.retarget_alpha (AlphaRetarget.same.insert_dead LftDead.empty)) hmv'
        | shrLoanSubsumed _ _ hmem _ _ =>
            /- `Subtype-SharedLoan-Subsumed` needs an enclosing target-side shared
               loan, and the index is empty here. -/
            exact absurd hmem (Finset.notMem_empty _)
        | mutBorrow he | shrBorrow he | mutLoan he | box he
        | tuple he | adt he | cons he | consAdt he | adtStruct he | adtStructAdt he
        | mutLoanDeadLeft he =>
            exact absurd he (by simp)
  exact key (sizeOf τ₀ + 1) (Nat.lt_succ_self _) h hmv

/-- **Constructor-application inversion.** A constructor application below a
    moveable type has, field by field, either a moveable super-type or a
    forgettable field. `hmem`/`hlenτ` feed `fieldTypes_isMoveable` in the
    `Subtype-Cons-Adt` case, where the moveable target is a folded ADT. -/
theorem Subtype.isMoveable_inv_cons {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {T : String} {n : Nat}
    {τs' : List Value} {μs : List Value}
    {τ₀ : Value} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d)
    (hlenτ : τs'.length = T_d.typeVars.length)
    (h : SubtypeTF D Δ Γ Α (.cons T n τs' μs) τ₀) (hmv : τ₀.isMoveable D Δ) :
    ∀ k (hk : k < μs.length),
      (∃ ρ, Subtype D Δ Γ Α μs[k] ρ ∧ ρ.isMoveable D Δ) ∨
        Forgettable D Δ Γ Α false μs[k] := by
  have key : ∀ nn, ∀ {τ : Value}, sizeOf τ < nn →
      SubtypeTF D Δ Γ Α (.cons T n τs' μs) τ → τ.isMoveable D Δ →
      ∀ k (hk : k < μs.length),
        (∃ ρ, Subtype D Δ Γ Α μs[k] ρ ∧ ρ.isMoveable D Δ) ∨
          Forgettable D Δ Γ Α false μs[k] := by
    intro nn
    induction nn with
    | zero => intro τ hs; omega
    | succ nn ih =>
        intro τ hs h hmv
        cases h with
        | literalValue he => cases he
        | symbolicElim he => cases he
        | symbolicLeft he => cases he
        | fnPtr he => cases he
        | symbolicSubtype he => cases he
        | ifThenElse he => cases he
        | resLoan he | resBorrow he | resLoanLeft he | resBorrowLeft he => simp at he
        | resLoanRight he _ _ _ hsub =>
            subst he
            simp only [Value.isMoveable_resLoan] at hmv
            exact ih (lt_of_lt_of_le resLoan_synthetic_size (Nat.le_of_lt_succ hs))
              hsub (Value.isMoveable_mutLoan.mpr ⟨hmv.2.1, hmv.2.2⟩)
        | resBorrowRight he hsub =>
            subst he
            exact ih (lt_of_lt_of_le resBorrow_synthetic_size (Nat.le_of_lt_succ hs))
              hsub (.mutBorrow rfl)
        | refl he =>
            subst he
            simp only [Value.isMoveable_cons] at hmv
            exact fun k hk =>
              Or.inl ⟨μs[k], .refl rfl, hmv _ (List.getElem_mem hk)⟩
        | bot he _ hf hcompat hwb =>
            subst he
            have hcl := (Compat.closed_iff hD hcompat).mp hwb.closed
            have hwc := ((Compat.wellFormedL_iff hD hcompat hwb.closed).mp hwb.toL).toWF hcl
            exact fun k hk => Or.inr (Forgettable.cons_inv hD hwc hf k hk)
        | cons he₀ he₁ _ _ hlenυ hfields =>
            injection he₀ with _ _ _ heμ
            subst heμ; subst he₁
            simp only [Value.isMoveable_cons] at hmv
            exact fun k hk =>
              Or.inl ⟨_, (hfields k hk).toSubtype,
                hmv _ (List.getElem_mem (by omega))⟩
        | consAdt he₀ he₁ hdg hlenα hlenτ' hcompat _ hn _ hfeq hlenυ hfields =>
            injection he₀ with hT hn' hτ heμ
            subst hT; subst hn'; subst hτ; subst heμ; subst he₁
            obtain rfl := hd.unique hdg
            subst hfeq
            refine fun k hk => Or.inl ⟨_, (hfields k hk).toSubtype, ?_⟩
            exact TypeDecl.fieldTypes_isMoveable hD hd
              (hlenτ'.symm.trans hlenτ) hmv n (List.getElem_mem (by omega))
        | mutLoanRightForget he heτ hsub _ =>
            subst he; subst heτ
            simp only [Value.isMoveable_mutLoan, LftVar.monadLift_eq_none] at hmv
            obtain ⟨hnone, hmv'⟩ := hmv
            subst hnone
            simp only [LftCtx.kill] at hsub
            exact ih (by simp only [Value.mutLoan.sizeOf_spec] at hs; omega) hsub hmv'
        | mutLoanRight he heτ hsub =>
            subst he; subst heτ
            simp only [Value.isMoveable_mutLoan, LftVar.monadLift_eq_none] at hmv
            obtain ⟨_, hmv'⟩ := hmv
            exact ih (by simp only [Value.mutLoan.sizeOf_spec] at hs; omega) hsub hmv'
        | shrLoanRight he heτ hsub =>
            subst he; subst heτ
            simp only [Value.isMoveable_shrLoan, LftVar.monadLift_eq_none] at hmv
            obtain ⟨hnone, hmv'⟩ := hmv
            subst hnone
            exact ih (by simp only [Value.shrLoan.sizeOf_spec] at hs; omega)
              (hsub.retarget_alpha (AlphaRetarget.same.insert_dead LftDead.empty)) hmv'
        | mutBorrow he | shrBorrow he | mutLoan he | shrLoan he | box he
        | tuple he | adt he | adtStruct he | adtStructAdt he
        | mutLoanDeadLeft he | shrLoanDeadLeft he | shrLoanSubsumed he =>
            exact absurd he (by simp)
  exact key (sizeOf τ₀ + 1) (Nat.lt_succ_self _) h hmv

/-- **Folded-ADT inversion** at a constructor with existential lifetimes. A folded ADT
    below a moveable type is forgettable, or every declared field type of the
    constructor `n`, at any instantiation `γ⃗` of its existential lifetimes, has a
    moveable super-type. Subtype-Adt-Struct and its round trip do not apply, since they
    need a constructor without existential lifetimes. -/
theorem Subtype.isMoveable_inv_adt {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {T : String} {αs : List (Option Lifetime)}
    {τs : List Value} {τ₀ : Value} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d)
    (hlenτ : τs.length = T_d.typeVars.length) {n : Nat} (hn : n < T_d.constructors.length) (hex : T_d.ctorExists n ≠ [])
    (h : SubtypeTF D Δ Γ Α (.adt T (αs.map LftVar.ofOpt) τs) τ₀) (hmv : τ₀.isMoveable D Δ) :
    Forgettable D Δ Γ Α false (.adt T (αs.map LftVar.ofOpt) τs) ∨
      ∀ (γs : List (Option Lifetime)) k (hk : k < (T_d.fieldTypes n αs τs γs).length),
        ∃ ρ, Subtype D Δ Γ Α (T_d.fieldTypes n αs τs γs)[k] ρ ∧ ρ.isMoveable D Δ := by
  have key : ∀ nn, ∀ {τ : Value}, sizeOf τ < nn →
      SubtypeTF D Δ Γ Α (.adt T (αs.map LftVar.ofOpt) τs) τ → τ.isMoveable D Δ →
      Forgettable D Δ Γ Α false (.adt T (αs.map LftVar.ofOpt) τs) ∨
        ∀ (γs : List (Option Lifetime)) k (hk : k < (T_d.fieldTypes n αs τs γs).length),
          ∃ ρ, Subtype D Δ Γ Α (T_d.fieldTypes n αs τs γs)[k] ρ ∧ ρ.isMoveable D Δ := by
    intro nn
    induction nn with
    | zero => intro τ hs; omega
    | succ nn ih =>
        intro τ hs h hmv
        cases h with
        | literalValue he => cases he
        | symbolicElim he => cases he
        | symbolicLeft he => cases he
        | fnPtr he => cases he
        | symbolicSubtype he => cases he
        | ifThenElse he => cases he
        | resLoan he | resBorrow he | resLoanLeft he | resBorrowLeft he => simp at he
        | resLoanRight he _ _ _ hsub =>
            subst he
            simp only [Value.isMoveable_resLoan] at hmv
            exact ih (lt_of_lt_of_le resLoan_synthetic_size (Nat.le_of_lt_succ hs))
              hsub (Value.isMoveable_mutLoan.mpr ⟨hmv.2.1, hmv.2.2⟩)
        | resBorrowRight he hsub =>
            subst he
            exact ih (lt_of_lt_of_le resBorrow_synthetic_size (Nat.le_of_lt_succ hs))
              hsub (.mutBorrow rfl)
        | refl he =>
            subst he
            exact Or.inr fun γs k hk => ⟨_, .refl rfl,
              TypeDecl.fieldTypes_isMoveable hD hd hlenτ hmv n (List.getElem_mem hk)⟩
        | bot he _ hf _ _ =>
            subst he
            exact Or.inl hf
        | @adt _ _ _ _ _ _ _ αs' _ τs' he₀ he₁ hdg hlenα hα hlenτ' hτ hcall hwf' hwf =>
            injection he₀ with hT heα heτ
            rw [LftVar.map_ofOpt_inj] at heα
            subst hT heα heτ he₁
            obtain rfl := hd.unique hdg
            have hargs : ∀ v ∈ τs, v.WellFormed D Δ := by
              intro v hv
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
              exact hwf j hj
            have hargs' : ∀ v ∈ τs', v.WellFormed D Δ := by
              intro v hv
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
              exact hwf' j hj
            have hok : SubstWfOk D T_d Δ τs τs' :=
              ⟨hD, hlenτ.symm, hlenτ.symm.trans hlenτ', fun v hv => (hargs v hv).toL,
                fun v hv => (hargs' v hv).toL,
                List.ext_getElem (by simpa using hlenτ') fun j hj _ => by
                  simp only [List.getElem_map]
                  exact (hτ j (by simpa using hj)).toSubtypeV.toShape,
                fun v hv => (hargs v hv).closed, fun v hv => (hargs' v hv).closed⟩
            refine Or.inr fun γs k hk => ⟨_, TypeDecl.fieldTypes_subtype (γs := γs)
              (hD.consistent hd) (hD.wfVarianceCond hd) (hD.wellFormedCtors hd) (hD.wfCall hd)
              hok hlenα hα hlenτ' (fun j hj => ?_) hargs hargs' k hk, ?_⟩
            · unfold TypeDecl.adtMode
              split
              · exact hcall j hj ‹_›
              · exact (hτ j hj).toSubtypeV
            · exact TypeDecl.fieldTypes_isMoveable hD hd (hlenτ'.symm.trans hlenτ) hmv n
                (List.getElem_mem _)
        | adtStruct he₀ he₁ hdg _ hone hex0 =>
            injection he₀ with hT
            subst hT
            obtain rfl := hd.unique hdg
            exact absurd (by rw [show n = 0 by omega]; exact hex0) hex
        | adtStructAdt he₀ he₁ hdg hone hex0 =>
            injection he₀ with hT
            subst hT
            obtain rfl := hd.unique hdg
            exact absurd (by rw [show n = 0 by omega]; exact hex0) hex
        | mutLoanRightForget he heτ hsub _ =>
            subst he; subst heτ
            simp only [Value.isMoveable_mutLoan, LftVar.monadLift_eq_none] at hmv
            obtain ⟨hnone, hmv'⟩ := hmv
            subst hnone
            simp only [LftCtx.kill] at hsub
            exact ih (by simp only [Value.mutLoan.sizeOf_spec] at hs; omega) hsub hmv'
        | mutLoanRight he heτ hsub =>
            subst he; subst heτ
            simp only [Value.isMoveable_mutLoan, LftVar.monadLift_eq_none] at hmv
            obtain ⟨_, hmv'⟩ := hmv
            exact ih (by simp only [Value.mutLoan.sizeOf_spec] at hs; omega) hsub hmv'
        | shrLoanRight he heτ hsub =>
            subst he; subst heτ
            simp only [Value.isMoveable_shrLoan, LftVar.monadLift_eq_none] at hmv
            obtain ⟨hnone, hmv'⟩ := hmv
            subst hnone
            exact ih (by simp only [Value.shrLoan.sizeOf_spec] at hs; omega)
              (hsub.retarget_alpha (AlphaRetarget.same.insert_dead LftDead.empty)) hmv'
        | mutBorrow he | shrBorrow he | mutLoan he | shrLoan he | box he
        | tuple he | cons he | consAdt he
        | mutLoanDeadLeft he | shrLoanDeadLeft he | shrLoanSubsumed he =>
            exact absurd he (by simp)
  exact key (sizeOf τ₀ + 1) (Nat.lt_succ_self _) h hmv

/-- Sanitizing a moveable type keeps it moveable: the lifetimes inspected by
    moveability are free, and sanitizing leaves free lifetimes unchanged. -/
theorem Value.isMoveable_sanitize {D : DeclCtx} {Δ : TyVarCtx} (τ : Value) :
    τ.isMoveable D Δ → (τ.sanitize []).isMoveable D Δ := by
  intro h
  induction h with
  | lit hv =>
      subst hv
      simp only [Value.sanitize]
      exact .lit rfl
  | var hv hm =>
      subst hv
      simp only [Value.sanitize]
      exact .var rfl hm
  | mutBorrow hv =>
      subst hv
      simp only [Value.sanitize, LftVar.sanitize_bind_free]
      exact .mutBorrow rfl
  | shrBorrow hv =>
      subst hv
      simp only [Value.sanitize, LftVar.sanitize_bind_free]
      exact .shrBorrow rfl
  | resBorrow hv =>
      subst hv
      simp only [Value.sanitize, LftVar.sanitize_bind_free]
      exact .resBorrow rfl
  | box hv =>
      subst hv
      simp only [Value.sanitize]
      exact .box rfl
  | bot hv =>
      subst hv
      simp only [Value.sanitize]
      exact .bot rfl
  | fnPtr hv =>
      subst hv
      simp only [Value.sanitize]
      exact .fnPtr rfl
  | symbolic hv =>
      subst hv
      simp only [Value.sanitize]
      exact .symbolic rfl
  | tuple hv _ ih =>
      subst hv
      simp only [Value.sanitize]
      exact .tuple rfl (fun i hi => by
        simpa only [List.getElem_map] using ih i (by simpa only [List.length_map] using hi))
  | adt hv hd hmove _ ih =>
      subst hv
      simp only [Value.sanitize, LftVar.map_sanitize_ofOpt]
      exact .adt rfl hd hmove (fun j hj hC => by
        simpa only [List.getElem_map] using ih j (by simpa only [List.length_map] using hj) hC)
  | cons hv _ ih =>
      subst hv
      simp only [Value.sanitize]
      exact .cons rfl (fun k hk => by
        simpa only [List.getElem_map] using ih k (by simpa only [List.length_map] using hk))
  | mutLoan hv hα _ ih =>
      subst hv
      simp only [Value.sanitize, LftVar.sanitize_bind_free]
      exact .mutLoan rfl hα ih
  | shrLoan hv hα _ ih =>
      subst hv
      simp only [Value.sanitize, LftVar.sanitize_bind_free]
      exact .shrLoan rfl hα ih
  | resLoan hv hα hβ _ ih =>
      subst hv
      simp only [Value.sanitize, LftVar.sanitize_bind_free]
      exact .resLoan rfl hα hβ ih
  | ifThenElse hv _ _ ih₀ ih₁ =>
      subst hv
      simp only [Value.sanitize]
      exact .ifThenElse rfl ih₀ ih₁

end BorrowCheck.BC

end
