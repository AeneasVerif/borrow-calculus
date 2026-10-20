/-
  BorrowCheck.LLBCA.Proofs.Ghost.MixedMoveTransport — inverting the mixed transitivity-free
  subtyping for moveability (BC's `BC/Proofs/MoveTransport.lean` over `SubtypeMixedTF`).

  Per source head, from `SubtypeMixedTF μ τ` with `τ.isMoveable`, either the source is
  mixed-forgettable (`ForgettableMixed`, at `inside = false`) or a structural certificate
  holds, whose subtypings are the mixed ones at the same `G`.
-/
module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedTransFree
public import BorrowCheck.BC.Proofs.MoveTransport

@[expose] public section

namespace BorrowCheck.BC

open BorrowCheck.LLBCA (SubtypeMixed SubtypeMixedV SharedSubtypeMixed SharedSubtypeMixedV
  ForgettableMixed SubtypeMixedTF SubtypeMixedVTF SubtypeMixedTFP SubtypeMixedVTFP)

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
    {Δ : LLBCA.TyVarCtx} {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)}
    {τs : List Value} (hd : D.HasTypeDecl T T_d)
    (hlen : τs.length = T_d.typeVars.length)
    (hmv : Value.isMoveable D Δ.toBC (.adt T (αs.map LftVar.ofOpt) τs))
    (n : Nat) {σ : Value} (hσ : σ ∈ T_d.fieldTypes n αs τs) :
    σ.isMoveable D Δ.toBC := by
  obtain ⟨_, T_dm, C, hdm, hmove, hsel⟩ := Value.isMoveable_adt.mp hmv
  rw [hdm.unique hd] at hmove
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hσ
  have hwfT := hD.1 T T_d hd
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor] at hf ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hf; simp at hf
    | some Ctor => simpa using List.mem_of_getElem? hn
  have hdecl : f.isMoveable D T_d.tyVarCtx :=
    hwfT.2.2.2.1.1 C hmove _ hctor f hf
  refine Value.isMoveable_substDecl hlen ?_ f hdecl
  intro j hj hjmove hj'
  simp only [TyVarMove, TypeDecl.tyVarCtx, Set.mem_ofPred_eq] at hjmove
  rcases hjmove with ⟨i, hi, C', hmove', hC', heq⟩ | ⟨_, _, _, heq⟩
  · injection heq with hname _
    rw [hmove] at hmove'
    injection hmove' with hCC
    subst hCC
    have hij : i = j := getElem_name_inj hwfT.1.2.2.2.2.1 hi hj hname.symm
    subst hij
    exact hsel i hj' hC'
  · injection heq with _ hc
    simp at hc

/-- Inverting `Forgettable-Cons`: every field of a forgettable constructor
    application is forgettable. -/
private theorem forgettableMixed_cons_inv {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx}
    {Α : LftSet} {ins : Bool} {T : String} {n : Nat}
    {τs υs : List Value}
    (h : ForgettableMixed D Δ Γ G .circ Α ins (.cons T n τs υs)) :
    ∀ k (hk : k < υs.length), ForgettableMixed D Δ Γ G .circ Α ins υs[k] := by
  cases h with
  | cons hv _ _ _ _ hfields =>
      injection hv with hT hn hτs hυ
      subst hT; subst hn; subst hτs; subst hυ
      exact hfields
  | var hv _ => simp at hv
  | box hv _ => simp at hv
  | tuple hv _ => simp at hv
  | lit hv => simp at hv
  | mutBorrow hv _ _ => simp at hv
  | shrBorrow hv => simp at hv
  | mutLoan hv _ _ => simp at hv
  | shrLoan hv _ _ => simp at hv
  | resLoan hv _ _ => simp at hv
  | resBorrow hv _ => simp at hv
  | adt hv => simp at hv
  | struct hv => simp at hv
  | bot hv => simp at hv
  | fnPtr hv => simp at hv
  | symbolic hv => cases hv
  | ifThenElse hv => cases hv

/-! ### Inverting `SubtypeMixedTF` for moveability, by source head -/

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
theorem _root_.BorrowCheck.LLBCA.SubtypeMixedTFP.isMoveable_inv_var {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx}
    {Α : LftSet} {a : String} {τ₀ : Value}
    (h : SubtypeMixedTFP D Δ G .circ Γ Α (.var a) τ₀) (hmv : τ₀.isMoveable D Δ.toBC) :
    TyVarMove Δ.toBC a ∨ ForgettableMixed D Δ Γ G .circ Α false (.var a) := by
  have key : ∀ n, ∀ {τ : Value}, sizeOf τ < n →
      SubtypeMixedTFP D Δ G .circ Γ Α (.var a) τ → τ.isMoveable D Δ.toBC →
      TyVarMove Δ.toBC a ∨ ForgettableMixed D Δ Γ G .circ Α false (.var a) := by
    intro n
    induction n with
    | zero => intro τ hs; omega
    | succ n ih =>
        intro τ hs h hmv
        cases h with
        | adtVia hne => exact absurd rfl hne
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
            exact Or.inr hf.circ
        | mutLoanRight he heτ hsub _ =>
            subst he; subst heτ
            simp only [Value.isMoveable_mutLoan, LftVar.monadLift_eq_none] at hmv
            obtain ⟨hnone, hmv'⟩ := hmv
            subst hnone
            rw [LLBCA.LftCtx.kill_none] at hsub
            exact ih (by simp only [Value.mutLoan.sizeOf_spec] at hs; omega) hsub hmv'
        | mutLoanSame he heτ hsub =>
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
theorem _root_.BorrowCheck.LLBCA.SubtypeMixedTFP.isMoveable_inv_tuple {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx}
    {Α : LftSet} {μs : List Value} {τ₀ : Value}
    (h : SubtypeMixedTFP D Δ G .circ Γ Α (.tuple μs) τ₀) (hmv : τ₀.isMoveable D Δ.toBC) :
    ForgettableMixed D Δ Γ G .circ Α false (.tuple μs) ∨
      ∀ i (hi : i < μs.length),
        ∃ ρ, SubtypeMixed D Δ Γ G .circ Α μs[i] ρ ∧ ρ.isMoveable D Δ.toBC := by
  have key : ∀ n, ∀ {τ : Value}, sizeOf τ < n →
      SubtypeMixedTFP D Δ G .circ Γ Α (.tuple μs) τ → τ.isMoveable D Δ.toBC →
      ForgettableMixed D Δ Γ G .circ Α false (.tuple μs) ∨
        ∀ i (hi : i < μs.length),
          ∃ ρ, SubtypeMixed D Δ Γ G .circ Α μs[i] ρ ∧ ρ.isMoveable D Δ.toBC := by
    intro n
    induction n with
    | zero => intro τ hs; omega
    | succ n ih =>
        intro τ hs h hmv
        cases h with
        | adtVia hne => exact absurd rfl hne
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
            exact Or.inl hf.circ
        | tuple he₀ he₁ hlen hfields =>
            injection he₀ with heμ
            subst heμ; subst he₁
            simp only [Value.isMoveable_tuple] at hmv
            refine Or.inr fun i hi => ⟨_, (hfields i hi).toSubtype, ?_⟩
            exact hmv _ (List.getElem_mem (by omega))
        | mutLoanRight he heτ hsub _ =>
            subst he; subst heτ
            simp only [Value.isMoveable_mutLoan, LftVar.monadLift_eq_none] at hmv
            obtain ⟨hnone, hmv'⟩ := hmv
            subst hnone
            rw [LLBCA.LftCtx.kill_none] at hsub
            exact ih (by simp only [Value.mutLoan.sizeOf_spec] at hs; omega) hsub hmv'
        | mutLoanSame he heτ hsub =>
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
theorem _root_.BorrowCheck.LLBCA.SubtypeMixedTFP.isMoveable_inv_mutLoan {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx}
    {Α : LftSet} {α : Option Lifetime} {τ_i τ₀ : Value}
    (h : SubtypeMixedTFP D Δ G .circ Γ Α (.mutLoan α τ_i) τ₀) (hmv : τ₀.isMoveable D Δ.toBC) :
    ForgettableMixed D Δ Γ G .circ Α false (.mutLoan α τ_i) ∨
      ((α = none ∨ LftDead Γ α) ∧
        ∃ ρ, SubtypeMixed D Δ Γ G .circ Α τ_i ρ ∧ ρ.isMoveable D Δ.toBC) := by
  have key : ∀ n, ∀ {τ : Value}, sizeOf τ < n →
      SubtypeMixedTFP D Δ G .circ Γ Α (.mutLoan α τ_i) τ → τ.isMoveable D Δ.toBC →
      ForgettableMixed D Δ Γ G .circ Α false (.mutLoan α τ_i) ∨
        ((α = none ∨ LftDead Γ α) ∧
          ∃ ρ, SubtypeMixed D Δ Γ G .circ Α τ_i ρ ∧ ρ.isMoveable D Δ.toBC) := by
    intro n
    induction n with
    | zero => intro τ hs; omega
    | succ n ih =>
        intro τ hs h hmv
        cases h with
        | adtVia hne => exact absurd rfl hne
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
            exact Or.inl hf.circ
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
        | mutLoanRight he heτ hsub _ =>
            subst he; subst heτ
            simp only [Value.isMoveable_mutLoan, LftVar.monadLift_eq_none] at hmv
            obtain ⟨hnone, hmv'⟩ := hmv
            subst hnone
            rw [LLBCA.LftCtx.kill_none] at hsub
            exact ih (by simp only [Value.mutLoan.sizeOf_spec] at hs; omega) hsub hmv'
        | mutLoanSame he heτ hsub =>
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
theorem _root_.BorrowCheck.LLBCA.SubtypeMixedTFP.isMoveable_inv_resLoan {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx}
    {Α : LftSet} {α β : Option Lifetime} {p c f τ : Value}
    (h : SubtypeMixedTFP D Δ G .circ Γ Α (.resLoan α p c β f) τ) (hmv : τ.isMoveable D Δ.toBC) :
    ForgettableMixed D Δ Γ G .circ Α false (.resLoan α p c β f) ∨
      (LftDead Γ β ∧ ∃ ρ, SubtypeMixed D Δ Γ G .circ Α (.mutLoan β f) ρ ∧ ρ.isMoveable D Δ.toBC) := by
  have key : ∀ n, ∀ {τ : Value}, sizeOf τ < n →
      SubtypeMixedTFP D Δ G .circ Γ Α (.resLoan α p c β f) τ → τ.isMoveable D Δ.toBC →
      ForgettableMixed D Δ Γ G .circ Α false (.resLoan α p c β f) ∨
        (LftDead Γ β ∧ ∃ ρ, SubtypeMixed D Δ Γ G .circ Α (.mutLoan β f) ρ ∧ ρ.isMoveable D Δ.toBC) := by
    intro n
    induction n with
    | zero => intro τ hs; omega
    | succ n ih =>
        intro τ hs h hmv
        cases h with
        | adtVia hne => exact absurd rfl hne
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
            exact Or.inl hf.circ
        | resLoan he ht ha hb hp hc hf =>
            injection he
            subst_free
            simp only [Value.isMoveable_resLoan, LftVar.monadLift_eq_none] at hmv
            rw [hmv.2.1] at hb
            have hd := LftDead.leDead LftDead.empty hb
            exact Or.inr ⟨hd, _, .mutLoanDeadLeft rfl rfl hd hf.toSubtype, hmv.2.2⟩
        | resLoanLeft he hpc hcf hcs hce hforget hsub =>
            injection he
            subst_free
            have hwitness : ∃ ρ, SubtypeMixed D Δ Γ G .circ Α _ ρ ∧ ρ.isMoveable D Δ.toBC :=
              ⟨_, hsub.toSubtype, hmv⟩
            rcases SubtypeMixedTFP.isMoveable_inv_mutLoan hsub hmv with hforget | ⟨hd, ht⟩
            · cases hforget with
              | mutLoan he hi hallow =>
                  injection he
                  subst_free
                  rcases hallow with hfalse | hd
                  · cases hfalse
                  · exact Or.inr ⟨hd, hwitness⟩
              | var he | lit he | tuple he | mutBorrow he | shrBorrow he | shrLoan he
              | resLoan he | resBorrow he | box he | adt he | struct he | cons he | bot he
              | fnPtr he => cases he
              | symbolic he => cases he
              | ifThenElse he => cases he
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
        | mutLoanRight he ht hsub hi =>
            subst he; subst ht
            simp only [Value.isMoveable_mutLoan, LftVar.monadLift_eq_none] at hmv
            obtain ⟨rfl, hmv⟩ := hmv
            rw [LLBCA.LftCtx.kill_none] at hsub
            exact ih (by simp only [Value.mutLoan.sizeOf_spec] at hs; omega) hsub hmv
        | mutLoanSame he ht hsub =>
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
theorem _root_.BorrowCheck.LLBCA.SubtypeMixedTFP.isMoveable_inv_shrLoan {D : DeclCtx} {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx}
    {α : Option Lifetime} {τ_i τ₀ : Value}
    (h : SubtypeMixedTFP D Δ G .circ Γ ∅ (.shrLoan α τ_i) τ₀) (hmv : τ₀.isMoveable D Δ.toBC) :
    ForgettableMixed D Δ Γ G .circ ∅ false (.shrLoan α τ_i) ∨
      ((α = none ∨ LftDead Γ α) ∧
        ∃ ρ, SubtypeMixed D Δ Γ G .circ ∅ τ_i ρ ∧ ρ.isMoveable D Δ.toBC) := by
  have key : ∀ n, ∀ {τ : Value}, sizeOf τ < n →
      SubtypeMixedTFP D Δ G .circ Γ ∅ (.shrLoan α τ_i) τ → τ.isMoveable D Δ.toBC →
      ForgettableMixed D Δ Γ G .circ ∅ false (.shrLoan α τ_i) ∨
        ((α = none ∨ LftDead Γ α) ∧
          ∃ ρ, SubtypeMixed D Δ Γ G .circ ∅ τ_i ρ ∧ ρ.isMoveable D Δ.toBC) := by
    intro n
    induction n with
    | zero => intro τ hs; omega
    | succ n ih =>
        intro τ hs h hmv
        cases h with
        | adtVia hne => exact absurd rfl hne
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
            exact Or.inl hf.circ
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
        | mutLoanRight he heτ hsub _ =>
            subst he; subst heτ
            simp only [Value.isMoveable_mutLoan, LftVar.monadLift_eq_none] at hmv
            obtain ⟨hnone, hmv'⟩ := hmv
            subst hnone
            rw [LLBCA.LftCtx.kill_none] at hsub
            exact ih (by simp only [Value.mutLoan.sizeOf_spec] at hs; omega) hsub hmv'
        | mutLoanSame he heτ hsub =>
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
theorem _root_.BorrowCheck.LLBCA.SubtypeMixedTFP.isMoveable_inv_cons {D : DeclCtx} (hD : D.WellFormed)
    {Δ : LLBCA.TyVarCtx} {G : Finset Lifetime} {Γ : LLBCA.LftCtx} {Α : LftSet} {T : String} {n : Nat}
    {τs' : List Value} {μs : List Value}
    {τ₀ : Value} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d)
    (hlenτ : τs'.length = T_d.typeVars.length)
    (h : SubtypeMixedTFP D Δ G .circ Γ Α (.cons T n τs' μs) τ₀) (hmv : τ₀.isMoveable D Δ.toBC) :
    ∀ k (hk : k < μs.length),
      (∃ ρ, SubtypeMixed D Δ Γ G .circ Α μs[k] ρ ∧ ρ.isMoveable D Δ.toBC) ∨
        ForgettableMixed D Δ Γ G .circ Α false μs[k] := by
  have key : ∀ nn, ∀ {τ : Value}, sizeOf τ < nn →
      SubtypeMixedTFP D Δ G .circ Γ Α (.cons T n τs' μs) τ → τ.isMoveable D Δ.toBC →
      ∀ k (hk : k < μs.length),
        (∃ ρ, SubtypeMixed D Δ Γ G .circ Α μs[k] ρ ∧ ρ.isMoveable D Δ.toBC) ∨
          ForgettableMixed D Δ Γ G .circ Α false μs[k] := by
    intro nn
    induction nn with
    | zero => intro τ hs; omega
    | succ nn ih =>
        intro τ hs h hmv
        cases h with
        | adtVia hne => exact absurd rfl hne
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
        | bot he _ hf _ =>
            subst he
            exact fun k hk => Or.inr (forgettableMixed_cons_inv hf.circ k hk)
        | cons he₀ he₁ _ _ hlenυ hfields =>
            injection he₀ with _ _ _ heμ
            subst heμ; subst he₁
            simp only [Value.isMoveable_cons] at hmv
            exact fun k hk =>
              Or.inl ⟨_, (hfields k hk).toSubtype,
                hmv _ (List.getElem_mem (by omega))⟩
        | consAdt he₀ he₁ hdg hlenα hlenτ' hcompat hn hfeq hlenυ hfields =>
            injection he₀ with hT hn' hτ heμ
            subst hT; subst hn'; subst hτ; subst heμ; subst he₁
            obtain rfl := hd.unique hdg
            subst hfeq
            refine fun k hk => Or.inl ⟨_, (hfields k hk).toSubtype, ?_⟩
            exact TypeDecl.fieldTypes_isMoveable hD hd
              (hlenτ'.symm.trans hlenτ) hmv n (List.getElem_mem (by omega))
        | mutLoanRight he heτ hsub _ =>
            subst he; subst heτ
            simp only [Value.isMoveable_mutLoan, LftVar.monadLift_eq_none] at hmv
            obtain ⟨hnone, hmv'⟩ := hmv
            subst hnone
            rw [LLBCA.LftCtx.kill_none] at hsub
            exact ih (by simp only [Value.mutLoan.sizeOf_spec] at hs; omega) hsub hmv'
        | mutLoanSame he heτ hsub =>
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

end BorrowCheck.BC

end
