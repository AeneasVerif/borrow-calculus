/-
  BorrowCheck.BC.Proofs.ForgetInversion — inverting forgettability.

  With Forgettable-Subtype, a derivation of `𝒟, Δ, Γ, Α ⊢_inside τ ≤ ⊥` may end
  with a subtyping step, so the structural rules cannot be inverted by case
  analysis. This module proves, for well-formed values, that the premises of the
  structural rule matching the head of `τ` still hold (`ForgetHead`), the ADT case
  being read through the instantiated field types.

  The proof is one induction on the mutual subtyping/forgettability derivation:
  forgettability gives `ForgetHead`, and a regular subtyping derivation `a ≤ b`
  transports `ForgetHead` from `b` back to `a`, at any position. `ForgetHead` is
  hereditary through loans, so that the rules whose target is a loan
  (Subtype-MutableLoan-RightForget, -RightForget, Subtype-SharedLoan-Right, …) can read it at
  the inner type. Outside an indirection the side conditions of the loans let the
  enclosing shared-loan index be retargeted; inside one the index is inert
  (`ForgetHead.retarget`).
-/
module

public import BorrowCheck.BC.Proofs.Transitivity
public import BorrowCheck.BC.Proofs.TransFree
public import BorrowCheck.BC.Proofs.ToShared
public import BorrowCheck.BC.Proofs.CompatClosed
public import BorrowCheck.BC.Proofs.FieldTypesExists
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.BC

/-- The binders of a constructor instantiate a bound lifetime of the declaration as the
    declaration does. -/
theorem TypeDecl.ctorBinders_lftArg_of_bound {L : Type} (T_d : TypeDecl) (n : Nat)
    (αs γs : List (Option L)) {x : Lifetime} (hx : x ∈ T_d.boundLifetimes) :
    (T_d.ctorBinders n).lftArg (T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs) x =
      T_d.lftArg αs x := by
  simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map] at hx
  obtain ⟨b, hb, rfl⟩ := hx
  have hsome : (T_d.lifetimes.findIdx? (fun c => c.name = b.name)).isSome := by
    rw [List.findIdx?_isSome, List.any_eq_true]
    exact ⟨b, hb, by simp⟩
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsome
  have hilt : i < T_d.lifetimes.length := (List.findIdx?_eq_some_iff_getElem.mp hi).1
  have hi' : ((T_d.ctorBinders n).lifetimes.findIdx? (fun c => c.name = b.name)) = some i := by
    simp only [TypeDecl.ctorBinders, List.findIdx?_append, hi, Option.some_or]
  simp only [TypeDecl.lftArg, hi, hi']
  rw [List.getElem?_append_left (by simpa using hilt)]
  simp [List.getElem?_mapIdx, List.getElem?_eq_getElem hilt]

/-- `TypeDecl.fieldTypes_forgettableLC` at any instantiation `γ?⃗` of the existential
    lifetimes of the constructor: these are live and unconstrained in the context `Γ_n`
    of the well-formed forgettability conditions. -/
theorem TypeDecl.fieldTypesExists_forgettableLC {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {T : String} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Ty}
    (hd : D.HasTypeDecl T T_d)
    (hlen : τs.length = T_d.typeVars.length)
    (hargs : ∀ v ∈ τs, v.WellFormedL D Δ)
    (hτlc : ∀ v ∈ τs, v.ClosedIn [])
    (hlft : AdtLftForgettable D Γ T αs)
    (hvars : ∀ j (hj : j < τs.length),
      T_d.varIsForget j = true → Forgettable D Δ Γ ∅ false τs[j])
    (n : Nat) {γs : List (Option Lifetime)} {τ : Ty}
    (hτ : τ ∈ T_d.fieldTypesExists n αs τs γs) :
    Forgettable D Δ Γ ∅ false τ := by
  rw [TypeDecl.fieldTypesExists_eq_substDecl] at hτ
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hτ
  have hn : n < T_d.constructors.length := by
    by_contra hn
    simp [TypeDecl.ctor, List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega),
      Constructor.types] at hf
  have hctor : T_d.ctor n ∈ T_d.constructors := TypeDecl.ctor_mem hn
  have hcon := (hD.typeDecl hd).1
  have hdecl : Forgettable D T_d.tyVarCtx (T_d.ctorLftCtx n hcon) ∅ false f :=
    (hD.typeDecl hd).2.2.2.2.2.1.types hn hf
  obtain ⟨T_dl, hdl, hcons⟩ := AdtLftForgettable.iff.mp hlft
  rw [hdl.unique hd] at hcons
  have hwτ : ∀ v ∈ τs, v.WellFormed D Δ := fun v hv =>
    Ty.WellFormed.iff_closed_L.mpr ⟨hτlc v hv, hargs v hv⟩
  have hfw : f.WellFormed D T_d.tyVarCtx := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    exact (hD.wellFormedCtors hd).types hctor i hi
  set L := T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs with hL
  have hdead : ∀ {α : Option Lifetime}, LftDead (T_d.ctorLftCtx n hcon) α →
      LftDead Γ (α.bind ((T_d.ctorBinders n).lftArg L)) := by
    intro α hα
    cases hα with
    | @dead x hdeq hlive =>
        subst hdeq
        have hx : x ∉ (T_d.ctorBinders n).boundLifetimes := by
          intro hm
          apply hlive
          simp only [TypeDecl.ctorBinders, TypeDecl.boundLifetimes, List.map_append,
            List.map_map, List.toFinset_append, Finset.mem_union] at hm
          simp only [TypeDecl.ctorLftCtx, TypeDecl.boundLifetimes, Finset.mem_union]
          rcases hm with hm | hm
          · exact Or.inl hm
          · right
            simpa [Function.comp_def] using hm
        have hnone : (T_d.ctorBinders n).lftArg L x = none := by
          cases hfind : (T_d.ctorBinders n).lifetimes.findIdx? (fun b => b.name = x) with
          | none => simp [TypeDecl.lftArg, hfind]
          | some i =>
              exfalso
              obtain ⟨hilt, hname, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hfind
              refine hx ?_
              simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map]
              exact ⟨_, List.getElem_mem hilt, by simpa using hname⟩
        simp only [Option.bind_some, hnone]
        exact .emptyDead rfl
    | emptyDead hdeq =>
        subst hdeq
        exact .emptyDead rfl
  have hlftOk : LftSubstOk (T_d.ctorBinders n) L (T_d.ctorLftCtx n hcon) Γ := by
    refine ⟨fun h => ?_, hdead⟩
    induction h with
    | refl heq => exact .reflOld (congrArg (·.bind ((T_d.ctorBinders n).lftArg L)) heq)
    | @assum a b hmem =>
        have hc : (⟨a, b⟩ : LftConstraint) ∈ T_d.lifetimeConstraints :=
          List.mem_toFinset.mp hmem
        have hab := hcon.2.2.2.1 _ hc
        have e₁ : (T_d.ctorBinders n).lftArg L a = T_d.lftArg αs a :=
          TypeDecl.ctorBinders_lftArg_of_bound T_d n αs γs hab.1
        have e₂ : (T_d.ctorBinders n).lftArg L b = T_d.lftArg αs b :=
          TypeDecl.ctorBinders_lftArg_of_bound T_d n αs γs hab.2
        simp only [Option.bind_some, e₁, e₂]
        exact hcons _ hc
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    | deadLe hd' => exact .deadLe (hdead hd')
  refine Forgettable.substDeclCS_empty (Δ := Δ) (T_d := T_d.ctorBinders n) (αs := L) hD hdecl Γ
    ⟨hlftOk, ?_, le_of_eq hlen.symm, hwτ,
      fun a ha => Or.inl (by
        simpa [TypeDecl.tyVarCtx, TypeDecl.boundTypeVars, TypeDecl.ctorBinders] using ha)⟩ hfw
  intro a hb
  simp only [TyVarForget, TypeDecl.tyVarCtx, Set.mem_ofPred_eq] at hb
  obtain ⟨i, hi, hvi, heq⟩ := hb
  injection heq with hname hcap
  subst hname
  have hiρ : i < τs.length := by omega
  have htyArg : (T_d.ctorBinders n).tyArg τs = T_d.tyArg τs := rfl
  rw [htyArg, TypeDecl.tyArg_getElem (hD.typeDecl hd).1.2.2.2.2.2.1 hi,
    List.getElem?_eq_getElem hiρ, Option.getD_some]
  exact hvars i hiρ hvi

/-- The premises of the structural forgettability rule matching the head of a
    value, at `inside` (proof-only). Loans are read hereditarily; an ADT is read
    through its instantiated field types. -/
def ForgetHead (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (inside : Bool) :
    LftSet → Ty → Prop
  | _, .var a => TyVarForget Δ a
  | Α, .tuple τs => ∀ τ ∈ τs, Forgettable D Δ Γ Α inside τ
  | Α, .box τ => Forgettable D Δ Γ Α true τ
  | Α, .mutBorrow β p c =>
      Subtype D Δ (Γ.killOpt (LftVar.toFree? β)) ∅ c p ∧
        Forgettable D Δ Γ (LftSet.filterLe Γ (LftVar.toFree? β) Α) true c
  | Α, .mutLoan β τ =>
      (inside = true ∨ LftDead Γ (LftVar.toFree? β)) ∧ Forgettable D Δ Γ Α inside τ ∧
        ForgetHead D Δ Γ inside Α τ
  | Α, .shrLoan β τ =>
      (inside = true ∨ LftDead Γ (LftVar.toFree? β) ∨ ∃ γ ∈ Α, LftLe Γ (LftVar.toFree? β) γ) ∧
        Forgettable D Δ Γ (insert (LftVar.toFree? β) Α) inside τ ∧
        ForgetHead D Δ Γ inside (insert (LftVar.toFree? β) Α) τ
  | Α, .resBorrow _ p β f =>
      Subtype D Δ (Γ.killOpt (LftVar.toFree? β)) ∅ p f ∧
        Forgettable D Δ Γ (LftSet.filterLe Γ (LftVar.toFree? β) Α) true p
  | Α, .resLoan α p c β f =>
      (Subtype D Δ (Γ.killOpt (LftVar.toFree? α)) ∅ c p ∧
        Forgettable D Δ Γ (LftSet.filterLe Γ (LftVar.toFree? α) Α) true c) ∧
      (inside = true ∨ LftDead Γ (LftVar.toFree? β)) ∧ Forgettable D Δ Γ Α inside f ∧
        ForgetHead D Δ Γ inside Α f
  | Α, .ifThenElse _ τ₀ τ₁ =>
      Forgettable D Δ Γ Α inside τ₀ ∧ Forgettable D Δ Γ Α inside τ₁
  | Α, .cons _ _ _ υs => ∀ υ ∈ υs, Forgettable D Δ Γ Α inside υ
  | Α, .adt T αs τs => ∀ T_d, D.HasTypeDecl T T_d → ∀ n (γs : List (Option Lifetime)),
      ∀ τ ∈ T_d.fieldTypesExists n (αs.map LftVar.toFree?) τs γs, Forgettable D Δ Γ Α inside τ
  | _, .lit _ => True
  | _, .shrBorrow _ _ => True
  | _, .bot _ => True
  | _, .fnPtr _ _ _ _ => True
  | _, .symbolic _ _ => True
  | Α, .variants _ _ V => ∀ υs, some υs ∈ V → ∀ υ ∈ υs, Forgettable D Δ Γ Α inside υ

theorem LftVar.toFree?_bind_free (β : Option Lifetime) :
    LftVar.toFree? (β >>= fun a => pure (LftVar.free a)) = β := by
  rw [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt]

/-- Adding a lifetime to `Α` is a retargeting when it is dead or subsumed. -/
theorem LftSet.retarget_insert_side {Γ : LftCtx} {Α Α' : LftSet} {β : Option Lifetime}
    (hside : LftDead Γ β ∨ ∃ γ ∈ Α', LftLe Γ β γ) (hsub : Α ⊆ Α') :
    LftSet.Retarget Γ (insert β Α) Α' := by
  intro b hb
  rcases Finset.mem_insert.mp hb with rfl | hb
  · exact hside
  · exact Or.inr ⟨b, hsub hb, LftLe.refl⟩

/-- Retargeting the index, which is free inside an indirection. -/
theorem Forgettable.retargetOr {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α Α' : LftSet}
    {inside : Bool} {v : Ty} (h : Forgettable D Δ Γ Α inside v)
    (hr : inside = true ∨ LftSet.Retarget Γ Α Α') : Forgettable D Δ Γ Α' inside v := by
  rcases hr with hin | hr
  · subst hin
    exact h.change_alpha_inside
  · exact h.change_alpha hr

/-- Forgettability outside an indirection gives it at any position. -/
theorem Forgettable.to_inside {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {inside : Bool} {v : Ty} (h : Forgettable D Δ Γ Α false v) :
    Forgettable D Δ Γ Α inside v := by
  cases inside with
  | false => exact h
  | true => exact h.inside_true

/-- `ForgetHead` survives retargeting the enclosing shared-loan index, which is
    free inside an indirection. -/
theorem ForgetHead.retarget {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {inside : Bool} :
    ∀ (v : Ty) {Α Α' : LftSet}, (inside = true ∨ LftSet.Retarget Γ Α Α') →
      ForgetHead D Δ Γ inside Α v → ForgetHead D Δ Γ inside Α' v
  | .var _, _, _, _, h => h
  | .tuple _, _, _, hr, h => fun τ hτ => (h τ hτ).retargetOr hr
  | .box _, _, _, _, h => h.change_alpha_inside
  | .mutBorrow _ _ _, _, _, _, h => ⟨h.1, h.2.change_alpha_inside⟩
  | .mutLoan _ τ, _, _, hr, h => ⟨h.1, h.2.1.retargetOr hr, ForgetHead.retarget τ hr h.2.2⟩
  | .shrLoan β τ, _, _, hr, h => by
      have hr' := hr.imp_right (fun hr => hr.insert (LftVar.toFree? β))
      refine ⟨?_, h.2.1.retargetOr hr', ForgetHead.retarget τ hr' h.2.2⟩
      rcases h.1 with hin | hd | ⟨γ, hγ, hle⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl hd)
      · rcases hr with hin | hr
        · exact Or.inl hin
        · rcases hr γ hγ with hd | ⟨δ, hδ, hle'⟩
          · exact Or.inr (Or.inl (hd.leDead hle))
          · exact Or.inr (Or.inr ⟨δ, hδ, hle.trans hle'⟩)
  | .resBorrow _ _ _ _, _, _, _, h => ⟨h.1, h.2.change_alpha_inside⟩
  | .resLoan _ _ _ _ f, _, _, hr, h =>
      ⟨⟨h.1.1, h.1.2.change_alpha_inside⟩, h.2.1, h.2.2.1.retargetOr hr,
        ForgetHead.retarget f hr h.2.2.2⟩
  | .ifThenElse _ _ _, _, _, hr, h => ⟨h.1.retargetOr hr, h.2.retargetOr hr⟩
  | .cons _ _ _ _, _, _, hr, h => fun υ hυ => (h υ hυ).retargetOr hr
  | .adt _ _ _, _, _, hr, h => fun T_d hd n γs τ hτ => (h T_d hd n γs τ hτ).retargetOr hr
  | .lit _, _, _, _, h => h
  | .shrBorrow _ _, _, _, _, h => h
  | .bot _, _, _, _, h => h
  | .fnPtr _ _ _ _, _, _, _, h => h
  | .symbolic _ _, _, _, _, h => h
  | .variants _ _ _, _, _, hr, h => fun υs hυs υ hυ => (h υs hυs υ hυ).retargetOr hr

/-- `ForgetHead` outside an indirection gives it inside one. -/
theorem ForgetHead.inside_true {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ (v : Ty) {Α : LftSet}, ForgetHead D Δ Γ false Α v → ForgetHead D Δ Γ true Α v
  | .var _, _, h => h
  | .tuple _, _, h => fun τ hτ => (h τ hτ).inside_true
  | .box _, _, h => h
  | .mutBorrow _ _ _, _, h => h
  | .mutLoan _ τ, _, h => ⟨Or.inl rfl, h.2.1.inside_true, ForgetHead.inside_true τ h.2.2⟩
  | .shrLoan _ τ, _, h => ⟨Or.inl rfl, h.2.1.inside_true, ForgetHead.inside_true τ h.2.2⟩
  | .resBorrow _ _ _ _, _, h => h
  | .resLoan _ _ _ _ f, _, h =>
      ⟨h.1, Or.inl rfl, h.2.2.1.inside_true, ForgetHead.inside_true f h.2.2.2⟩
  | .ifThenElse _ _ _, _, h => ⟨h.1.inside_true, h.2.inside_true⟩
  | .cons _ _ _ _, _, h => fun υ hυ => (h υ hυ).inside_true
  | .adt _ _ _, _, h => fun T_d hd n γs τ hτ => (h T_d hd n γs τ hτ).inside_true
  | .lit _, _, h => h
  | .shrBorrow _ _, _, h => h
  | .bot _, _, h => h
  | .fnPtr _ _ _ _, _, h => h
  | .symbolic _ _, _, h => h
  | .variants _ _ _, _, h => fun υs hυs υ hυ => (h υs hυs υ hυ).inside_true

/-- `ForgetHead` outside an indirection gives it at any position. -/
theorem ForgetHead.of_false {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {inside : Bool}
    {Α : LftSet} {v : Ty} (h : ForgetHead D Δ Γ false Α v) :
    ForgetHead D Δ Γ inside Α v := by
  cases inside with
  | false => exact h
  | true => exact ForgetHead.inside_true v h

/-- **Inverting forgettability.** Forgettability of a well-formed value gives
    `ForgetHead`; a regular subtyping derivation from a well-formed source
    transports `ForgetHead` (together with forgettability) from its target back
    to its source, at any position. -/
theorem forgetHead_block {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) :
    (∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {a b : Ty}
      (h : SubtypeM D Δ Γ Α m a b),
      (fun Γ Α m a b _ => m = .regular → a.WellFormed D Δ → ∀ inside : Bool,
        Forgettable D Δ Γ Α inside b → ForgetHead D Δ Γ inside Α b →
        ForgetHead D Δ Γ inside Α a)
        Γ Α m a b h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty}
      (h : Forgettable D Δ Γ Α inside v),
      (fun Γ Α inside v _ => v.WellFormed D Δ → ForgetHead D Δ Γ inside Α v)
        Γ Α inside v h) := by
  refine ⟨@SubtypeM.recAll D Δ
      (fun Γ Α m a b _ => m = .regular → a.WellFormed D Δ → ∀ inside : Bool,
        Forgettable D Δ Γ Α inside b → ForgetHead D Δ Γ inside Α b →
        ForgetHead D Δ Γ inside Α a)
      (fun _ _ _ _ _ _ => True)
      (fun Γ Α inside v _ => v.WellFormed D Δ → ForgetHead D Δ Γ inside Α v)
      ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
      ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight
      ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRightForget
      ?mutLoanRight ?shrLoanRight
      ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr ?symbolicElim
      ?symbolicSubtype ?ifThenElse ?variants ?consVariants ?variantsCons ?variantsAdt
          ?sharedShrLoanLeft ?sharedBot
      ?sharedMutBorrowDeadRight ?sharedShrBorrowDeadRight ?sharedMutLoanRight
      ?sharedResLoan ?sharedResLoanActivate ?covariant ?contravariant ?invariant ?fSubtype
      ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow ?fMutLoan ?fShrLoan ?fResBorrow
      ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr ?fSymbolic ?fIfThenElse ?fVariants,
    @Forgettable.recAll D Δ
      (fun Γ Α m a b _ => m = .regular → a.WellFormed D Δ → ∀ inside : Bool,
        Forgettable D Δ Γ Α inside b → ForgetHead D Δ Γ inside Α b →
        ForgetHead D Δ Γ inside Α a)
      (fun _ _ _ _ _ _ => True)
      (fun Γ Α inside v _ => v.WellFormed D Δ → ForgetHead D Δ Γ inside Α v)
      ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow
      ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight
      ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRightForget
      ?mutLoanRight ?shrLoanRight
      ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr ?symbolicElim
      ?symbolicSubtype ?ifThenElse ?variants ?consVariants ?variantsCons ?variantsAdt
          ?sharedShrLoanLeft ?sharedBot
      ?sharedMutBorrowDeadRight ?sharedShrBorrowDeadRight ?sharedMutLoanRight
      ?sharedResLoan ?sharedResLoanActivate ?covariant ?contravariant ?invariant ?fSubtype
      ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow ?fMutLoan ?fShrLoan ?fResBorrow
      ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr ?fSymbolic ?fIfThenElse ?fVariants⟩
  case refl =>
    intro Γ Α m v₀ τ he _ _ _ _ hH
    subst he
    exact hH
  case transRule =>
    intro Γ Α m v₀ v₁ v₂ h₀ h₁ ih₀ ih₁ hm hw inside hfb hH
    subst hm
    exact ih₀ rfl hw inside (.subtype h₁ hfb)
      (ih₁ rfl (h₀.wf_fwd hD hw) inside hfb hH)
  case literalValue =>
    intro Γ Α m v₀ v₁ lit he₀
    intros
    subst he₀
    simp only [ForgetHead]
  case mutBorrow =>
    intro Γ Α m v₀ v₁ α β τ_p τ'_p τ_c τ'_c he₀ he₁ hge hp hc _ _ hm _ _ _ hH
    subst he₀ he₁ hm
    simp only [ForgetHead, LftVar.toFree?_bind_free] at hH ⊢
    refine ⟨SubtypeM.trans (Subtype.kill_filterLe (fun h => h) (hc.mono (Ctx.Le.kill_self Γ α)))
      (SubtypeM.trans (hH.1.mono (Ctx.Le.kill_le hge)) (hp.mono (Ctx.Le.kill_self Γ α))), ?_⟩
    exact .subtype hc (hH.2.change_alpha (AlphaRetarget.filterLe_le hge))
  case shrBorrow =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀
    intros
    subst he₀
    simp only [ForgetHead]
  case mutLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hle hs ih hm hw inside _ hH
    subst he₀ he₁ hm
    simp only [ForgetHead, LftVar.toFree?_bind_free] at hH ⊢
    exact ⟨hH.1.imp_right (fun hd => hd.leDead hle), .subtype hs hH.2.1,
      ih rfl (Ty.WellFormed.mutLoan_iff.mp hw).1 inside hH.2.1 hH.2.2⟩
  case shrLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hle hs ih hm hw inside _ hH
    subst he₀ he₁ hm
    simp only [ForgetHead, LftVar.toFree?_bind_free] at hH ⊢
    obtain ⟨hside, hf, hh⟩ := hH
    have hr : inside = true ∨ LftSet.Retarget Γ (insert β Α) (insert α Α) := by
      rcases hside with hin | hside
      · exact Or.inl hin
      · refine Or.inr (LftSet.retarget_insert_side ?_ (Finset.subset_insert _ _))
        rcases hside with hd | ⟨γ, hγ, hbγ⟩
        · exact Or.inl hd
        · exact Or.inr ⟨γ, Finset.mem_insert_of_mem hγ, hbγ⟩
    refine ⟨?_, (Forgettable.subtype hs hf).retargetOr hr,
      ForgetHead.retarget τ hr (ih rfl (Ty.WellFormed.shrLoan_iff.mp hw).1 inside hf hh)⟩
    rcases hside with hin | hd | ⟨γ, hγ, hβγ⟩
    · exact Or.inl hin
    · exact Or.inr (Or.inl (hd.leDead hle))
    · exact Or.inr (Or.inr ⟨γ, hγ, hle.trans hβγ⟩)
  case resBorrow =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_f τ'_f he₀ he₁ _ hβ hp hf _ _ hm _ _ _ hH
    subst he₀ he₁ hm
    simp only [ForgetHead, LftVar.toFree?_bind_free] at hH ⊢
    refine ⟨SubtypeM.trans (Subtype.kill_filterLe (fun h => h) (hp.mono (Ctx.Le.kill_self Γ β)))
      (SubtypeM.trans (hH.1.mono (Ctx.Le.kill_le hβ)) (hf.mono (Ctx.Le.kill_self Γ β))), ?_⟩
    exact .subtype hp (hH.2.change_alpha (AlphaRetarget.filterLe_le hβ))
  case resBorrowActivate =>
    intro Γ Α m v₀ v₁ α β τ_p τ_f he₀ he₁ _ _ _ _ _ _ hH
    subst he₀ he₁
    simp only [ForgetHead, LftVar.toFree?_bind_free] at hH ⊢
    exact hH
  case resBorrowRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_f he₀ he₁ _ _ _ _ hH
    subst he₀ he₁
    simp only [ForgetHead, LftVar.toFree?_bind_free] at hH ⊢
    exact hH
  case resLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ hα hβ hp hc hf _ _ ihf hm
      hw inside _ hH
    subst he₀ he₁ hm
    simp only [ForgetHead, LftVar.toFree?_bind_free] at hH ⊢
    refine ⟨⟨SubtypeM.trans (Subtype.kill_filterLe (fun h => h) (hc.mono (Ctx.Le.kill_self Γ α)))
      (SubtypeM.trans (hH.1.1.mono (Ctx.Le.kill_le hα)) (hp.mono (Ctx.Le.kill_self Γ α))),
      .subtype hc (hH.1.2.change_alpha (AlphaRetarget.filterLe_le hα))⟩,
      hH.2.1.imp_right (fun hd => hd.leDead hβ), .subtype hf hH.2.2.1, ?_⟩
    exact ihf rfl (Ty.WellFormed.resLoan_iff.mp hw).2.2.2.2.1 inside hH.2.2.1 hH.2.2.2
  case resLoanActivate =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ _ ihm _ hw _ _ hH
    subst he₀ he₁
    simp only [ForgetHead, LftVar.toFree?_bind_free] at hH ⊢
    obtain ⟨hpc, -, hwp, hwc, -, hcα, -⟩ := Ty.WellFormed.resLoan_iff.mp hw
    have hm := ihm (Ty.WellFormed.mutBorrow_iff.mpr ⟨hpc, hwp, hwc, hcα⟩)
    simp only [ForgetHead, LftVar.toFree?_bind_free, LftSet.filterLe_empty] at hm
    exact ⟨⟨hm.1, hm.2.of_empty_alpha⟩, hH⟩
  case resLoanDeadRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ _ _ _ _ _ hH
    subst he₀ he₁
    simp only [ForgetHead, LftVar.toFree?_bind_free] at hH ⊢
    exact hH.2
  case shrLoanSubsumed =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ hmem hle hs ih hm hw inside hfb hH
    subst he₀ he₁ hm
    simp only [ForgetHead, LftVar.toFree?_bind_free]
    have hr : LftSet.Retarget Γ Α (insert α Α) :=
      LftSet.Retarget.of_mem_or_dead fun b hb => Or.inl (Finset.mem_insert_of_mem hb)
    exact ⟨Or.inr (Or.inr ⟨β, hmem, hle⟩), (Forgettable.subtype hs hfb).change_alpha hr,
      ForgetHead.retarget τ (Or.inr hr)
        (ih rfl (Ty.WellFormed.shrLoan_iff.mp hw).1 inside hfb hH)⟩
  case box =>
    intro Γ Α m v₀ v₁ τ τ' he₀ he₁ hs _ hm _ _ _ hH
    subst he₀ he₁ hm
    simp only [ForgetHead] at hH ⊢
    exact .subtype hs hH
  case tuple =>
    intro Γ Α m v₀ v₁ τs τs' he₀ he₁ hlen hall _ hm _ _ _ hH
    subst he₀ he₁ hm
    simp only [ForgetHead] at hH ⊢
    intro τ hτ
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
    exact .subtype (hall i hi) (hH _ (List.getElem_mem (by omega)))
  case bot =>
    intro Γ Α m v₀ v₁ τ τ_b he₀ _ _ _ _ ihf _ hw _ _ _
    subst he₀
    exact ForgetHead.of_false (ihf hw)
  case mutBorrowDeadRight =>
    intro Γ Α m v₀ v₁ α τ_0 τ_p τ_c he₀ _ _ _ _ _ _ ihf _ hw _ _ _
    subst he₀
    exact ForgetHead.of_false (ihf hw)
  case shrBorrowDeadRight =>
    intro Γ Α m v₀ v₁ α τ_0 τ he₀ _ _ _ _ _ ihf _ hw _ _ _
    subst he₀
    exact ForgetHead.of_false (ihf hw)
  case mutLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ hdead hs ih hm hw inside hfb hH
    subst he₀ he₁ hm
    simp only [ForgetHead, LftVar.toFree?_bind_free]
    exact ⟨Or.inr hdead, .subtype hs hfb,
      ih rfl (Ty.WellFormed.mutLoan_iff.mp hw).1 inside hfb hH⟩
  case shrLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ hdead hs ih hm hw inside hfb hH
    subst he₀ he₁ hm
    simp only [ForgetHead, LftVar.toFree?_bind_free]
    have hr : LftSet.Retarget Γ Α (insert α Α) :=
      LftSet.Retarget.of_mem_or_dead fun b hb => Or.inl (Finset.mem_insert_of_mem hb)
    exact ⟨Or.inr (Or.inl hdead), (Forgettable.subtype hs hfb).change_alpha hr,
      ForgetHead.retarget τ (Or.inr hr)
        (ih rfl (Ty.WellFormed.shrLoan_iff.mp hw).1 inside hfb hH)⟩
  case mutLoanRightForget =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih ihf hm hw inside _ hH
    subst he₀ he₁ hm
    cases inside with
    | true => exact ihf hw
    | false =>
        simp only [ForgetHead, LftVar.toFree?_bind_free, Bool.false_eq_true, false_or] at hH
        rw [LftCtx.kill_eq_of_dead hH.1] at ih
        exact ih rfl hw false hH.2.1 hH.2.2
  case mutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ ih hm hw inside _ hH
    subst he₀ he₁ hm
    simp only [ForgetHead, LftVar.toFree?_bind_free] at hH
    exact ih rfl hw inside hH.2.1 hH.2.2
  case shrLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ ih hm hw inside _ hH
    subst he₀ he₁ hm
    simp only [ForgetHead, LftVar.toFree?_bind_free] at hH
    obtain ⟨hside, hf, hh⟩ := hH
    have hr : inside = true ∨ LftSet.Retarget Γ (insert α Α) Α := by
      rcases hside with hin | hside
      · exact Or.inl hin
      · exact Or.inr (LftSet.retarget_insert_side hside (Finset.Subset.refl _))
    exact ForgetHead.retarget _ hr (ih rfl hw inside hf hh)
  case adt =>
    intro Γ Α m v₀ v₁ T T_d αs αs' τs τs' he₀ he₁ hd hlenα hα hlenτ hτ _ hm hw _ _ hH
    subst he₀ he₁ hm
    have hw' := (SubtypeM.adtOld (Α := Α) rfl rfl hd hlenα hα hlenτ hτ).wf_fwd hD hw
    simp only [ForgetHead, List.map_map, Function.comp_def, LftVar.toFree?_ofOpt,
      List.map_id'] at hH ⊢
    intro T_d' hd' n γs τ hτm
    obtain rfl := hd.unique hd'
    obtain ⟨⟨T_dw, hdw, -, hlenw⟩, hargs, -⟩ := Ty.WellFormed.adt_iff.mp hw
    obtain rfl := hd.unique hdw
    obtain ⟨-, hargs', -⟩ := Ty.WellFormed.adt_iff.mp hw'
    have hok : SubstWfOk D T_d Δ τs τs' :=
      ⟨hD, hlenw, hlenw.trans hlenτ, fun v hv => (hargs v hv).toL,
        fun v hv => (hargs' v hv).toL,
        List.ext_getElem (by simpa using hlenτ) fun j hj _ => by
          simp only [List.getElem_map]
          exact (hτ j (by simpa using hj)).toShape,
        fun v hv => (hargs v hv).closed, fun v hv => (hargs' v hv).closed⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτm
    exact .subtype (TypeDecl.fieldTypesExists_subtype (hD.consistent hd) (hD.wfVarianceCond hd)
      (hD.wellFormedCtors hd) (hD.wfCall hd) hok hlenα hα hlenτ hτ hargs hargs' k hk)
      (hH T_d hd n γs _ (List.getElem_mem _))
  case cons =>
    intro Γ Α m v₀ v₁ T n τs τs' υs υs' he₀ he₁ _ _ hlenυ hυ _ hm _ _ _ hH
    subst he₀ he₁ hm
    simp only [ForgetHead] at hH ⊢
    intro υ hυm
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυm
    exact .subtype (hυ k hk) (hH _ (List.getElem_mem (by omega)))
  case consAdt =>
    intro Γ Α m v₀ v₁ T T_d n αs' τs τs' υs τf he₀ he₁ hd _ _ _ _ hτf hlenυ hυ _ _ hex hm _ _ _ hH
    subst he₀ he₁ hm hτf
    simp only [ForgetHead, List.map_map, Function.comp_def, LftVar.toFree?_ofOpt,
      List.map_id'] at hH ⊢
    intro υ hυm
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυm
    exact .subtype (hυ k hk) (hH T_d hd n [] _ (by
      rw [TypeDecl.fieldTypes_of_ctorExists_nil hex]
      exact List.getElem_mem _))
  case adtStruct =>
    intro Γ Α m v₀ v₁ T T_d αs τs τs' υs τf he₀ he₁ hd _ hone _ _ hτf hlenυ hυ _ _ hex hm _ _ _ hH
    subst he₀ he₁ hm hτf
    simp only [ForgetHead, List.map_map, Function.comp_def, LftVar.toFree?_ofOpt,
      List.map_id'] at hH ⊢
    intro T_d' hd' n γs τ hτm
    obtain rfl := hd.unique hd'
    cases n with
    | zero =>
        rw [TypeDecl.fieldTypes_of_ctorExists_nil hex] at hτm
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτm
        exact .subtype (hυ k hk) (hH _ (List.getElem_mem (by omega)))
    | succ n =>
        simp [TypeDecl.fieldTypesExists, TypeDecl.ctor,
          List.getElem?_eq_none (show T_d.constructors.length ≤ n + 1 by omega)] at hτm
  case variants =>
    intro Γ Α m v₀ v₁ T T_d τs τs' V V' σ he₀ he₁ _ _ _ _ _ _ hnone hlenυ hυ _ _ _ _ hm _ inside _
      hH
    subst he₀ he₁ hm
    simp only [ForgetHead] at hH ⊢
    intro υs hυs υ hυm
    obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hυs
    obtain ⟨υs', hn'⟩ := Option.ne_none_iff_exists'.mp (hnone n (by simp [hn]))
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυm
    have hl := hlenυ n υs υs' ⟨hn, hn'⟩
    exact .subtype (hυ n υs υs' ⟨hn, hn'⟩ k hk (hl ▸ hk))
      (hH υs' (Variants.lookup_mem hn') _ (List.getElem_mem _))
  case consVariants =>
    intro Γ Α m v₀ v₁ T T_d n τs υs V he₀ he₁ _ _ hn _ hm _ inside _ hH
    subst he₀ he₁ hm
    simp only [ForgetHead] at hH ⊢
    exact hH υs (Variants.lookup_mem hn)
  case variantsCons =>
    intro Γ Α m v₀ v₁ T T_d n τs τs' υs υs' V he₀ he₁ _ _ _ _ hn hnone hlenυ hυ _ hm _ _ _ hH
    subst he₀ he₁ hm
    simp only [ForgetHead] at hH ⊢
    intro υs₀ hυs₀ υ hυm
    obtain ⟨n', hn'⟩ := Variants.exists_lookup_of_mem hυs₀
    obtain ⟨-, rfl⟩ := Variants.eq_of_lookup_singleton hn hnone hn'
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυm
    exact .subtype (hυ k hk) (hH _ (List.getElem_mem (by omega)))
  case variantsAdt =>
    intro Γ Α m v₀ v₁ T T_d αs' τs τs' V σ he₀ he₁ hd _ _ _ _ _ hex hσ hlen hυ _ hm _ inside _
      hH
    subst he₀ he₁ hm hσ
    simp only [ForgetHead, List.map_map, Function.comp_def, LftVar.toFree?_ofOpt,
      List.map_id'] at hH ⊢
    intro υs hυs υ hυm
    obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hυs
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυm
    have hk' : k < (T_d.ctor n).fields.length := hlen n υs hn ▸ hk
    have hkf : k < (T_d.fieldTypes n αs' τs').length := by
      simpa [TypeDecl.fieldTypes, Constructor.types] using hk'
    have hF := hH T_d hd n [] _ (by
      rw [TypeDecl.fieldTypes_of_ctorExists_nil (hex n υs hn)]
      exact List.getElem_mem hkf)
    rw [TypeDecl.getElem_fieldTypes hkf hk'] at hF
    exact .subtype (hυ n υs hn k hk hk') hF
  case fVariants =>
    intro Γ Α inside v T T_d τs V he _ _ _ _ hυs _ _
    subst he
    simp only [ForgetHead]
    intro υs hυs' υ hυm
    obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hυs'
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυm
    exact hυs n υs hn k hk
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv₀
    intros
    unfold Ty.replaceDead at hv₀
    obtain ⟨_, _, _, rfl⟩ := Ty.eq_fnPtr_of_mapOptLifetimes hv₀
    simp only [ForgetHead]
  case symbolicElim =>
    intro Γ Α m v₀ v₁ s τ_lit he₀
    intros
    subst he₀
    simp only [ForgetHead]
  case symbolicSubtype =>
    intro Γ Α m v₀ v₁ s τ_lit τ'_lit he₀
    intros
    subst he₀
    simp only [ForgetHead]
  case ifThenElse =>
    intro Γ Α m v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ s he₀ he₁ h₀ h₁ _ _ hm _ _ _ hH
    subst he₀ he₁ hm
    simp only [ForgetHead] at hH ⊢
    exact ⟨.subtype h₀ hH.1, .subtype h₁ hH.2⟩
  case sharedShrLoanLeft =>
    intro _ _ m _ _ _ _ _ hsh _ _ _ _ hm _ _ _ _
    exact absurd (hsh.symm.trans hm) (by decide)
  case sharedBot =>
    intro _ _ m _ _ _ _ hsh _ _ _ hm _ _ _ _
    exact absurd (hsh.symm.trans hm) (by decide)
  case sharedMutBorrowDeadRight =>
    intro _ _ m _ _ _ _ _ _ hsh _ _ _ _ hm _ _ _ _
    exact absurd (hsh.symm.trans hm) (by decide)
  case sharedShrBorrowDeadRight =>
    intro _ _ m _ _ _ _ _ hsh _ _ _ _ hm _ _ _ _
    exact absurd (hsh.symm.trans hm) (by decide)
  case sharedMutLoanRight =>
    intro _ _ m _ _ _ _ _ hsh _ _ _ _ hm _ _ _ _
    exact absurd (hsh.symm.trans hm) (by decide)
  case sharedResLoan =>
    intro _ _ m _ _ _ _ _ _ _ _ _ _ _ _ hsh _ _ _ _ _ _ _ _ _ hm _ _ _ _
    exact absurd (hsh.symm.trans hm) (by decide)
  case sharedResLoanActivate =>
    intro _ _ m _ _ _ _ _ _ _ hsh _ _ _ _ _ hm _ _ _ _
    exact absurd (hsh.symm.trans hm) (by decide)
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial
  case fSubtype =>
    intro Γ Α inside τ τ' hs hf ihs ihf hw
    exact ihs rfl hw inside hf (ihf (hs.wf_fwd hD hw))
  case fVar =>
    intro Γ Α inside v name hv htv _
    subst hv
    simp only [ForgetHead]
    exact htv
  case fBox =>
    intro Γ Α inside v τ hv hf _ _
    subst hv
    simp only [ForgetHead]
    exact hf
  case fTuple =>
    intro Γ Α inside v τs hv hall _ _
    subst hv
    simp only [ForgetHead]
    intro τ hτ
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
    exact hall i hi
  case fLit =>
    intro Γ Α inside v τ_lit hv _
    subst hv
    simp only [ForgetHead]
  case fMutBorrow =>
    intro Γ Α inside v β τ_p τ_c hv hs hf _ _ _
    subst hv
    simp only [ForgetHead, LftVar.toFree?_bind_free]
    exact ⟨hs, hf⟩
  case fShrBorrow =>
    intro Γ Α inside v β τ hv _
    subst hv
    simp only [ForgetHead]
  case fMutLoan =>
    intro Γ Α inside v β τ hv hf hallow ih hw
    subst hv
    simp only [ForgetHead, LftVar.toFree?_bind_free]
    exact ⟨hallow, hf, ih (Ty.WellFormed.mutLoan_iff.mp hw).1⟩
  case fShrLoan =>
    intro Γ Α inside v β τ hv hf hallow ih hw
    subst hv
    simp only [ForgetHead, LftVar.toFree?_bind_free]
    exact ⟨hallow, hf, ih (Ty.WellFormed.shrLoan_iff.mp hw).1⟩
  case fResBorrow =>
    intro Γ Α inside v α β τ_p τ_f hv _ ih hw
    subst hv
    obtain ⟨hpf, hwp, hwf, -, hcβ⟩ := Ty.WellFormed.resBorrow_iff.mp hw
    have hm := ih (Ty.WellFormed.mutBorrow_iff.mpr ⟨hpf.symm, hwf, hwp, hcβ⟩)
    simp only [ForgetHead, LftVar.toFree?_bind_free] at hm ⊢
    exact hm
  case fResLoan =>
    intro Γ Α inside v α β τ_p τ_c τ_f hv _ _ ihm ihl hw
    subst hv
    obtain ⟨hpc, -, hwp, hwc, hwf, hcα, hcβ⟩ := Ty.WellFormed.resLoan_iff.mp hw
    have hm := ihm (Ty.WellFormed.mutBorrow_iff.mpr ⟨hpc, hwp, hwc, hcα⟩)
    have hl := ihl (Ty.WellFormed.mutLoan_iff.mpr ⟨hwf, hcβ⟩)
    simp only [ForgetHead, LftVar.toFree?_bind_free] at hm hl ⊢
    exact ⟨hm, hl⟩
  case fAdt =>
    intro Γ Α inside v T T_d αs τs hv hd _ hlenτ hlft hsel _ hw
    subst hv
    simp only [ForgetHead, List.map_map, Function.comp_def, LftVar.toFree?_ofOpt,
      List.map_id']
    intro T_d' hd' n γs τ hτ
    obtain rfl := hd.unique hd'
    obtain ⟨-, hargs, -⟩ := Ty.WellFormed.adt_iff.mp hw
    exact (TypeDecl.fieldTypesExists_forgettableLC hD hd hlenτ.symm
      (fun v hv => (hargs v hv).toL) (fun v hv => (hargs v hv).closed) hlft hsel n
      hτ).of_empty_alpha.to_inside
  case fCons =>
    intro Γ Α inside v T T_d n τs υs hv _ _ _ _ hall _ _
    subst hv
    simp only [ForgetHead]
    intro υ hυ
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
    exact hall k hk
  case fStruct =>
    intro Γ Α inside v T T_d αs τs τf hv hd _ _ hone hτf hall _ hex _
    subst hv hτf
    simp only [ForgetHead, List.map_map, Function.comp_def, LftVar.toFree?_ofOpt,
      List.map_id']
    intro T_d' hd' n γs τ hτ
    obtain rfl := hd.unique hd'
    cases n with
    | zero =>
        rw [TypeDecl.fieldTypes_of_ctorExists_nil hex] at hτ
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ
        exact hall k hk
    | succ n =>
        simp [TypeDecl.fieldTypesExists, TypeDecl.ctor,
          List.getElem?_eq_none (show T_d.constructors.length ≤ n + 1 by omega)] at hτ
  case fBot =>
    intro Γ Α inside v τ hv _
    subst hv
    simp only [ForgetHead]
  case fFnPtr =>
    intro Γ Α inside v n C τs τ hv _
    subst hv
    simp only [ForgetHead]
  case fSymbolic =>
    intro Γ Α inside v s τ_lit hv _
    subst hv
    simp only [ForgetHead]
  case fIfThenElse =>
    intro Γ Α inside v τ₀ τ₁ s hv h₀ h₁ _ _ _
    subst hv
    simp only [ForgetHead]
    exact ⟨h₀, h₁⟩

/-- `forgetHead_block`, for a forgettability derivation. -/
theorem Forgettable.forgetHead {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {inside : Bool} {v : Ty} (hD : D.WellFormed) (hw : v.WellFormed D Δ)
    (h : Forgettable D Δ Γ Α inside v) : ForgetHead D Δ Γ inside Α v :=
  (forgetHead_block hD).2 h hw

/-- Every field of a forgettable constructor application is forgettable. -/
theorem Forgettable.cons_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {inside : Bool} {T : String} {n : Nat} {τs υs : List Ty} (hD : D.WellFormed)
    (hw : (Ty.cons T n τs υs).WellFormed D Δ)
    (h : Forgettable D Δ Γ Α inside (.cons T n τs υs)) :
    ∀ k (hk : k < υs.length), Forgettable D Δ Γ Α inside υs[k] := by
  have hh := h.forgetHead hD hw
  simp only [ForgetHead] at hh
  exact fun k hk => hh _ (List.getElem_mem hk)

/-- The lifetime of a mutable loan forgettable outside an indirection is dead. -/
theorem Forgettable.mutLoan_dead {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {β : Option Lifetime} {τ : Ty} (hD : D.WellFormed)
    (hw : (Ty.mutLoan β τ).WellFormed D Δ)
    (h : Forgettable D Δ Γ Α false (.mutLoan β τ)) : LftDead Γ β := by
  have hh := h.forgetHead hD hw
  simp only [ForgetHead, LftVar.toFree?_bind_free, Bool.false_eq_true, false_or] at hh
  exact hh.1

/-- The premises of Forgettable-MutableBorrow, read back from a forgettable mutable
    borrow. -/
theorem Forgettable.mutBorrow_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {inside : Bool} {β : Option Lifetime} {p c : Ty} (hD : D.WellFormed)
    (hw : (Ty.mutBorrow β p c).WellFormed D Δ)
    (h : Forgettable D Δ Γ Α inside (.mutBorrow β p c)) :
    Subtype D Δ (Γ.killOpt β) ∅ c p ∧ Forgettable D Δ Γ (LftSet.filterLe Γ β Α) true c := by
  have hh := h.forgetHead hD hw
  simp only [ForgetHead, LftVar.toFree?_bind_free] at hh
  exact hh

end BorrowCheck.BC

end
