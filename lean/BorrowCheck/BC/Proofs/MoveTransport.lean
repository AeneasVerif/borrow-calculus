/-
  BorrowCheck.BC.Proofs.MoveTransport — moveability travels backwards along
  subtyping, once it is relaxed.

  `Subtype μ τ → τ.isMoveable → μ.isMoveable` is **false**: `Subtype-Bot` puts
  every forgettable type below `⊥⟨τ_b⟩`, and a bottom is moveable.  It is also
  false for a second, milder reason: `Subtype-MutableLoan` only relates the two
  loan lifetimes by `Γ ⊢ α ≤ β`, so a moveable `mut_loan ∅ σ'` sits above
  `mut_loan α σ` for every *dead* `α`, and `Value.isMoveable` asks for the
  lifetime to be literally `∅`.

  `Value.isMoveableD` repairs both: a forgettable type counts as moveable at
  every node, and a loan counts as soon as its lifetime is dead.  Neither
  relaxation loses anything on the LLBCα side — a forgettable LLBCα value is
  moveable (`Forgettable.isMoveable`), and a value's lifetimes are all live, so a
  dead loan lifetime is `∅` (`lft_eq_none_of_dead`).

  The escape has to sit at *every* node, not only at the top: a tuple may mix a
  component that is moveable but not forgettable with one that is forgettable but
  not moveable, and then neither `isMoveable` nor `Forgettable` holds of the
  tuple.
-/
import BorrowCheck.BC.Proofs.SubtypeTransport
import BorrowCheck.BC.Proofs.Substitution
import BorrowCheck.BC.Proofs.Transitivity

namespace BorrowCheck.BC

/-! ### The relaxed predicate -/

mutual

/-- `Value.isMoveable`, relaxed so that it transports backwards along
    `Subtype` (see the module docstring). -/
def Value.isMoveableD (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    Value → Prop
  | .lit _ => True
  | .var a =>
      TyVarMove Δ a ∨ Forgettable D Δ Γ false (.var a)
  | .tuple τs =>
      Forgettable D Δ Γ false (.tuple τs) ∨
        Values.isMoveableD D Δ Γ τs
  | .mutBorrow .. => True
  | .shrBorrow .. => True
  | .box _ => True
  | .mutLoan α τ =>
      Forgettable D Δ Γ false (.mutLoan α τ) ∨
        ((α = none ∨ LftDead Γ α) ∧ Value.isMoveableD D Δ Γ τ)
  | .shrLoan α τ =>
      Forgettable D Δ Γ false (.shrLoan α τ) ∨
        ((α = none ∨ LftDead Γ α) ∧ Value.isMoveableD D Δ Γ τ)
  | .adt T αs τs =>
      Forgettable D Δ Γ false (.adt T αs τs) ∨
        ∃ C, (D.lookup T).move = some C ∧ Values.isMoveableSelD D Δ Γ τs C
  | .cons T n αs τs υs =>
      Forgettable D Δ Γ false (.cons T n αs τs υs) ∨
        Values.isMoveableD D Δ Γ υs
  | .bot _ => True

/-- The pointwise extension of `Value.isMoveableD`. -/
def Values.isMoveableD (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    List Value → Prop
  | [] => True
  | τ :: τs => Value.isMoveableD D Δ Γ τ ∧ Values.isMoveableD D Δ Γ τs

/-- The relaxed counterpart of `Values.isMoveableSel`. -/
def Values.isMoveableSelD (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    List Value → List Bool → Prop
  | [], _ => True
  | _ :: _, [] => True
  | τ :: τs, b :: bs =>
      (b = true → Value.isMoveableD D Δ Γ τ) ∧
        Values.isMoveableSelD D Δ Γ τs bs

end

/-! ### The two ways into the relaxed predicate -/

mutual

/-- Moveability implies relaxed moveability. -/
theorem Value.isMoveableD_of_isMoveable {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} : ∀ {τ : Value},
    τ.isMoveable D Δ → τ.isMoveableD D Δ Γ := by
  intro τ h
  match τ with
  | .lit _ => trivial
  | .var _ => exact Or.inl h
  | .tuple _ =>
      simp only [Value.isMoveable] at h
      exact Or.inr (Values.isMoveableD_of_isMoveable h)
  | .mutBorrow .. => trivial
  | .shrBorrow .. => trivial
  | .box _ => trivial
  | .mutLoan _ _ =>
      simp only [Value.isMoveable] at h
      exact Or.inr ⟨Or.inl h.1, Value.isMoveableD_of_isMoveable h.2⟩
  | .shrLoan _ _ =>
      simp only [Value.isMoveable] at h
      exact Or.inr ⟨Or.inl h.1, Value.isMoveableD_of_isMoveable h.2⟩
  | .adt _ _ _ =>
      simp only [Value.isMoveable] at h
      obtain ⟨C, hmove, hsel⟩ := h
      exact Or.inr ⟨C, hmove, Values.isMoveableSelD_of_isMoveableSel hsel⟩
  | .cons _ _ _ _ _ =>
      simp only [Value.isMoveable] at h
      exact Or.inr (Values.isMoveableD_of_isMoveable h)
  | .bot _ => trivial

theorem Values.isMoveableD_of_isMoveable {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} : ∀ {τs : List Value},
    Values.isMoveable D Δ τs → Values.isMoveableD D Δ Γ τs := by
  intro τs h
  match τs with
  | [] => trivial
  | _ :: _ =>
      exact ⟨Value.isMoveableD_of_isMoveable h.1,
        Values.isMoveableD_of_isMoveable h.2⟩

theorem Values.isMoveableSelD_of_isMoveableSel {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} : ∀ {τs : List Value} {C : List Bool},
    Values.isMoveableSel D Δ τs C → Values.isMoveableSelD D Δ Γ τs C := by
  intro τs C h
  match τs, C with
  | [], _ => trivial
  | _ :: _, [] => trivial
  | _ :: _, _ :: _ =>
      exact ⟨fun hb => Value.isMoveableD_of_isMoveable (h.1 hb),
        Values.isMoveableSelD_of_isMoveableSel h.2⟩

end

/-- A forgettable type is relaxed-moveable: this is the escape clause, read off
    the definition at whichever head the type has. -/
theorem Value.isMoveableD_of_forgettable {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {τ : Value}
    (h : Forgettable D Δ Γ false τ) : τ.isMoveableD D Δ Γ := by
  match τ with
  | .lit _ => trivial
  | .var _ => exact Or.inr h
  | .tuple _ => exact Or.inl h
  | .mutBorrow .. => trivial
  | .shrBorrow .. => trivial
  | .box _ => trivial
  | .mutLoan _ _ => exact Or.inl h
  | .shrLoan _ _ => exact Or.inl h
  | .adt _ _ _ => exact Or.inl h
  | .cons _ _ _ _ _ => exact Or.inl h
  | .bot _ => trivial

/-! ### Instantiating a declaration's binders

`TypeDecl.WfMoveable` states the moveability of the *declared* field types in
`T_d.tyVarCtx`, so every consumer has to push it through `substDecl`.  This is
`Value.isMoveable_substDecl` with the *conclusion* relaxed: the declared type is
still plainly moveable, only the actual type arguments are allowed to be merely
relaxed-moveable. -/

mutual

theorem Value.isMoveableD_substDecl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Value}
    (hlen : τs.length = T_d.typeVars.length)
    (hargs : ∀ j (hj : j < T_d.typeVars.length),
      TyVarMove T_d.tyVarCtx (T_d.typeVars[j]).name →
      ∀ (hj' : j < τs.length), τs[j].isMoveableD D Δ Γ) :
    ∀ τ : Value, τ.isMoveable D T_d.tyVarCtx →
      (τ.substDecl T_d αs τs).isMoveableD D Δ Γ
  | .lit _, _ => by simp only [Value.substDecl, Value.isMoveableD]
  | .var a, h => by
      simp only [Value.isMoveable] at h
      obtain ⟨i, hi, hname⟩ := TyVarMove.tyVarCtx_index h
      obtain ⟨j, hj, hfind, hjname⟩ := TypeDecl.findIdx?_isSome_of_mem hi hname
      have hjτ : j < τs.length := by omega
      simp only [Value.substDecl, TypeDecl.tyArg, hfind,
        List.getElem?_eq_getElem hjτ, Option.getD_some]
      exact hargs j hj (hjname ▸ h) hjτ
  | .tuple vs, h => by
      simp only [Value.substDecl, Value.isMoveableD]
      exact Or.inr (Values.isMoveableD_substDecl hlen hargs vs h)
  | .mutBorrow .., _ => by simp only [Value.substDecl, Value.isMoveableD]
  | .shrBorrow .., _ => by simp only [Value.substDecl, Value.isMoveableD]
  | .box _, _ => by simp only [Value.substDecl, Value.isMoveableD]
  | .mutLoan α τ, h => by
      simp only [Value.isMoveable] at h
      obtain ⟨rfl, hτ⟩ := h
      simp only [Value.substDecl, Value.isMoveableD, Option.bind_none]
      exact Or.inr ⟨Or.inl trivial, Value.isMoveableD_substDecl hlen hargs τ hτ⟩
  | .shrLoan α τ, h => by
      simp only [Value.isMoveable] at h
      obtain ⟨rfl, hτ⟩ := h
      simp only [Value.substDecl, Value.isMoveableD, Option.bind_none]
      exact Or.inr ⟨Or.inl trivial, Value.isMoveableD_substDecl hlen hargs τ hτ⟩
  | .adt U βs υs, h => by
      simp only [Value.isMoveable] at h
      obtain ⟨C, hmove, hsel⟩ := h
      simp only [Value.substDecl, Value.isMoveableD]
      exact Or.inr ⟨C, hmove,
        Values.isMoveableSelD_substDecl hlen hargs υs C hsel⟩
  | .cons U n βs υs ws, h => by
      simp only [Value.isMoveable] at h
      simp only [Value.substDecl, Value.isMoveableD]
      exact Or.inr (Values.isMoveableD_substDecl hlen hargs ws h)
  | .bot _, _ => by simp only [Value.substDecl, Value.isMoveableD]

theorem Values.isMoveableD_substDecl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Value}
    (hlen : τs.length = T_d.typeVars.length)
    (hargs : ∀ j (hj : j < T_d.typeVars.length),
      TyVarMove T_d.tyVarCtx (T_d.typeVars[j]).name →
      ∀ (hj' : j < τs.length), τs[j].isMoveableD D Δ Γ) :
    ∀ vs : List Value, Values.isMoveable D T_d.tyVarCtx vs →
      Values.isMoveableD D Δ Γ (vs.map (Value.substDecl T_d αs τs))
  | [], _ => trivial
  | v :: vs, h =>
      ⟨Value.isMoveableD_substDecl hlen hargs v h.1,
        Values.isMoveableD_substDecl hlen hargs vs h.2⟩

theorem Values.isMoveableSelD_substDecl {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {T_d : TypeDecl} {αs : List (Option Lifetime)}
    {τs : List Value}
    (hlen : τs.length = T_d.typeVars.length)
    (hargs : ∀ j (hj : j < T_d.typeVars.length),
      TyVarMove T_d.tyVarCtx (T_d.typeVars[j]).name →
      ∀ (hj' : j < τs.length), τs[j].isMoveableD D Δ Γ) :
    ∀ (vs : List Value) (C : List Bool),
      Values.isMoveableSel D T_d.tyVarCtx vs C →
      Values.isMoveableSelD D Δ Γ (vs.map (Value.substDecl T_d αs τs)) C
  | [], _, _ => trivial
  | _ :: _, [], _ => trivial
  | v :: vs, _ :: bs, h =>
      ⟨fun hb => Value.isMoveableD_substDecl hlen hargs v (h.1 hb),
        Values.isMoveableSelD_substDecl hlen hargs vs bs h.2⟩

end

/-! ### Reading and building the selected-argument conjunction -/

theorem Values.isMoveableSelD_get {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ {τs : List Value} {C : List Bool} {j : Nat},
      Values.isMoveableSelD D Δ Γ τs C → C[j]? = some true →
      ∀ (hj : j < τs.length), τs[j].isMoveableD D Δ Γ := by
  intro τs
  induction τs with
  | nil => intro C j _ _ hj; simp at hj
  | cons τ τs ih =>
      intro C j hsel hC hj
      cases C with
      | nil => simp at hC
      | cons b bs =>
          cases j with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hC
              subst hC
              simpa using hsel.1 rfl
          | succ j =>
              simp only [List.getElem?_cons_succ] at hC
              simpa using ih hsel.2 hC (by simpa using hj)

theorem Values.isMoveableSelD_of_get {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ {τs : List Value} {C : List Bool},
      (∀ j (hj : j < τs.length), C[j]? = some true →
        τs[j].isMoveableD D Δ Γ) →
      Values.isMoveableSelD D Δ Γ τs C := by
  intro τs
  induction τs with
  | nil => intro C _; trivial
  | cons τ τs ih =>
      intro C h
      cases C with
      | nil => trivial
      | cons b bs =>
          refine ⟨fun hb => ?_, ih (fun j hj hC => ?_)⟩
          · have := h 0 (by simp) (by simp [hb])
            simpa only [List.getElem_cons_zero] using this
          · have := h (j + 1) (by simpa using hj) (by simpa using hC)
            simpa only [List.getElem_cons_succ] using this

/-! ### Instantiated field types of a relaxed-moveable ADT

The counterpart of `TypeDecl.fieldTypes_isMoveable`.  Only the *core* of
`Value.isMoveableD` is taken as input: a consumer that holds the forgettability
escape instead transports it directly with `Forgettable.of_subtype`, which is
cheaper than inverting `Forgettable-Adt` here. -/

private theorem getElem_name_inj {T_d : TypeDecl}
    (hnodup : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {i j : Nat} (hi : i < T_d.typeVars.length) (hj : j < T_d.typeVars.length)
    (hname : (T_d.typeVars[i]).name = (T_d.typeVars[j]).name) : i = j := by
  have hmap : (T_d.typeVars.map TyVarBinder.name)[i]'(by simpa using hi) =
      (T_d.typeVars.map TyVarBinder.name)[j]'(by simpa using hj) := by
    simpa using hname
  exact hnodup.getElem_inj_iff.mp hmap

theorem TypeDecl.fieldTypes_isMoveableD {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {T : String} {αs : List (Option Lifetime)}
    {τs : List Value} {C : List Bool}
    (hmem : D.Mem T)
    (hlen : τs.length = (D.lookup T).typeVars.length)
    (hmove : (D.lookup T).move = some C)
    (hsel : Values.isMoveableSelD D Δ Γ τs C)
    (n : Nat) {σ : Value} (hσ : σ ∈ (D.lookup T).fieldTypes n αs τs) :
    σ.isMoveableD D Δ Γ := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hσ
  have hwfT := hD T hmem
  have hctor : (D.lookup T).ctor n ∈ (D.lookup T).constructors := by
    simp only [TypeDecl.ctor] at hf ⊢
    cases hn : (D.lookup T).constructors[n]? with
    | none => rw [hn] at hf; simp at hf
    | some Ctor => simpa using List.mem_of_getElem? hn
  have hdecl : f.isMoveable D (D.lookup T).tyVarCtx :=
    hwfT.2.2.2.1.1 C hmove _ hctor f hf
  refine Value.isMoveableD_substDecl hlen ?_ f hdecl
  intro j hj hjmove hj'
  simp only [TyVarMove, TypeDecl.tyVarCtx, Set.mem_setOf_eq] at hjmove
  rcases hjmove with ⟨i, hi, C', hmove', hC', heq⟩ | ⟨_, _, _, _, _, _, heq⟩
  · injection heq with hname _
    rw [hmove] at hmove'
    injection hmove' with hCC
    subst hCC
    have hij : i = j := getElem_name_inj hwfT.1.2.2.2.2.1 hi hj hname.symm
    subst hij
    exact Values.isMoveableSelD_get hsel hC' hj'
  · injection heq with _ hc
    simp at hc

theorem Values.isMoveableD_get {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ {τs : List Value}, Values.isMoveableD D Δ Γ τs →
      ∀ i (hi : i < τs.length), τs[i].isMoveableD D Δ Γ := by
  intro τs
  induction τs with
  | nil => intro _ i hi; simp at hi
  | cons τ τs ih =>
      intro h i hi
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

theorem Values.isMoveableD_of_get {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ {τs : List Value},
      (∀ i (hi : i < τs.length), τs[i].isMoveableD D Δ Γ) →
      Values.isMoveableD D Δ Γ τs := by
  intro τs
  induction τs with
  | nil => intro _; trivial
  | cons τ τs ih =>
      intro h
      refine ⟨h 0 (by simp), ih (fun i hi => ?_)⟩
      have := h (i + 1) (by simpa using hi)
      simpa only [List.getElem_cons_succ] using this

/-! ### The backward transport

The whole point: `Value.isMoveableD` travels *backwards* along subtyping, which
`Value.isMoveable` does not.  `Subtype-Trans` is then a plain composition, and
`Subtype-Bot` and the three rules that carry a `Forgettable` premise on the
source are closed by that premise alone — which matters for
`Subtype-MutableLoan-Right`, the only rule whose subtyping premise sits at
`Γ.kill α` and whose induction hypothesis is therefore at the wrong context.

`motive_2` is guarded by `q ≠ contravariant`: `Subtype-Adt` compares a
contravariant type argument the other way round, and
`TypeDecl.WfMoveable`'s variance condition is exactly what says the move clause
never selects such an argument. -/

set_option maxHeartbeats 1000000 in
/-- **Relaxed moveability is preserved by going down a subtyping.** -/
theorem Subtype.isMoveableD {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {μ τ : Value} (h : Subtype D Δ Γ μ τ) :
    (∀ α : Option Lifetime, LftDead Γ α → Γ.kill α = Γ) →
    μ.WellFormed D Δ → τ.isMoveableD D Δ Γ → μ.isMoveableD D Δ Γ := by
  refine Subtype.rec (t := h)
    (motive_1 := fun Γ₀ μ τ _ =>
      (∀ α : Option Lifetime, LftDead Γ₀ α → Γ₀.kill α = Γ₀) →
      μ.WellFormed D Δ → τ.isMoveableD D Δ Γ₀ → μ.isMoveableD D Δ Γ₀)
    (motive_2 := fun Γ₀ q σ σ' _ =>
      (∀ α : Option Lifetime, LftDead Γ₀ α → Γ₀.kill α = Γ₀) →
      q ≠ Variance.contravariant → σ.WellFormed D Δ →
        σ'.isMoveableD D Δ Γ₀ → σ.isMoveableD D Δ Γ₀)
    (motive_3 := fun _ _ _ _ => True)
    ?refl ?transRule ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?box
    ?tuple ?bot ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft
    ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons
    ?consAdt ?adtStruct ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fMutBorrowEndable ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fAdt ?fCons ?fStruct ?fBot
  case refl =>
      intros
      rename_i he₀ _ _ hmv
      subst he₀
      exact hmv
  case transRule =>
      intros
      rename_i h₀ _ ih₀ ih₁ hkill hwμ hmv
      exact ih₀ hkill hwμ (ih₁ hkill ((Subtype.wellFormed_iff hD h₀).mp hwμ) hmv)
  case mutBorrow =>
      intros
      rename_i he₀ _ _ _ _ _ _ _ _ _
      subst he₀
      trivial
  case shrBorrow =>
      intros
      rename_i he₀ _ _ _ _ _ _
      subst he₀
      trivial
  case mutLoan =>
      intros
      rename_i he₀ he₁ hlft hp ih hkill hwμ hmv
      subst he₀; subst he₁
      rcases hmv with hf | ⟨hβ, hmv'⟩
      · exact Value.isMoveableD_of_forgettable
          (Forgettable.of_subtype hD hwμ (.mutLoan rfl rfl hlft hp) hf)
      · rw [Value.WellFormed.mutLoan_iff] at hwμ
        refine Or.inr ⟨Or.inr ?_, ih hkill hwμ hmv'⟩
        rcases hβ with rfl | hdead
        · exact .leDead .empty hlft
        · exact .leDead hdead hlft
  case shrLoan =>
      intros
      rename_i he₀ he₁ hlft hp ih hkill hwμ hmv
      subst he₀; subst he₁
      rcases hmv with hf | ⟨hβ, hmv'⟩
      · exact Value.isMoveableD_of_forgettable
          (Forgettable.of_subtype hD hwμ (.shrLoan rfl rfl hlft hp) hf)
      · rw [Value.WellFormed.shrLoan_iff] at hwμ
        refine Or.inr ⟨Or.inr ?_, ih hkill hwμ hmv'⟩
        rcases hβ with rfl | hdead
        · exact .leDead .empty hlft
        · exact .leDead hdead hlft
  case box =>
      intros
      rename_i he₀ _ _ _ _ _ _
      subst he₀
      trivial
  case tuple =>
      intros
      rename_i τs τs' he₀ he₁ hlen hp ih hkill hwμ hmv
      subst he₀; subst he₁
      rcases hmv with hf | hcomp
      · exact Value.isMoveableD_of_forgettable
          (Forgettable.of_subtype hD hwμ (.tuple rfl rfl hlen hp) hf)
      · rw [Value.WellFormed.tuple_iff] at hwμ
        refine Or.inr (Values.isMoveableD_of_get (fun i hi => ?_))
        exact ih i hi hkill (hwμ _ (List.getElem_mem hi))
          (Values.isMoveableD_get hcomp i (by omega))
  case bot =>
      intros
      rename_i he₀ _ hforget _ _ _ _ _
      subst he₀
      exact Value.isMoveableD_of_forgettable hforget
  case mutBorrowDeadRight =>
      intros
      rename_i hforget _ _ _ _ _ _
      exact Value.isMoveableD_of_forgettable hforget
  case shrBorrowDeadRight =>
      intros
      rename_i hforget _ _ _ _ _
      exact Value.isMoveableD_of_forgettable hforget
  case mutLoanDeadLeft =>
      intros
      rename_i he₀ he₁ hdead _ ih hkill hwμ hmv
      subst he₀; subst he₁
      rw [Value.WellFormed.mutLoan_iff] at hwμ
      exact Or.inr ⟨Or.inr hdead, ih hkill hwμ hmv⟩
  case shrLoanDeadLeft =>
      intros
      rename_i he₀ he₁ hdead _ ih hkill hwμ hmv
      subst he₀; subst he₁
      rw [Value.WellFormed.shrLoan_iff] at hwμ
      exact Or.inr ⟨Or.inr hdead, ih hkill hwμ hmv⟩
  case mutLoanRight =>
      /- The only rule whose subtyping premise sits at `Γ.kill α`.  Its
         `Forgettable` premise is at `inside = true`, which LLBCα cannot turn
         into moveability, so the core is used instead: the target's clause
         makes `α` dead, and killing an already-dead lifetime is a no-op. -/
      intros
      rename_i he₀ he₁ hp hforget ih _ hkill hwμ hmv
      subst he₀; subst he₁
      rcases hmv with hf | ⟨hβ, hmv'⟩
      · exact Value.isMoveableD_of_forgettable
          (Forgettable.of_subtype hD hwμ (.mutLoanRight rfl rfl hp hforget) hf)
      · rcases hβ with rfl | hdead
        · simp only [LftCtx.kill] at ih
          exact ih hkill hwμ hmv'
        · rw [hkill _ hdead] at ih
          exact ih hkill hwμ hmv'
  case mutLoanSame =>
      intros
      rename_i he₀ he₁ hp ih hkill hwμ hmv
      subst he₀; subst he₁
      rcases hmv with hf | ⟨hβ, hmv'⟩
      · exact Value.isMoveableD_of_forgettable
          (Forgettable.of_subtype hD hwμ (.mutLoanSame rfl rfl hp) hf)
      · exact ih hkill hwμ hmv'
  case shrLoanRight =>
      intros
      rename_i he₀ he₁ hp ih hkill hwμ hmv
      subst he₀; subst he₁
      rcases hmv with hf | ⟨_, hmv'⟩
      · exact Value.isMoveableD_of_forgettable
          (Forgettable.of_subtype hD hwμ (.shrLoanRight rfl rfl hp) hf)
      · exact ih hkill hwμ hmv'
  case adt =>
      intros
      rename_i T αs αs' τs τs' he₀ he₁ hlenα hlft hlenτ hp ih hkill hwμ hmv
      subst he₀; subst he₁
      rcases hmv with hf | ⟨C, hmove, hsel⟩
      · exact Value.isMoveableD_of_forgettable
          (Forgettable.of_subtype hD hwμ
            (.adt rfl rfl hlenα hlft hlenτ hp) hf)
      · rw [Value.WellFormed.adt_iff] at hwμ
        refine Or.inr ⟨C, hmove, Values.isMoveableSelD_of_get (fun j hj hC => ?_)⟩
        exact ih j hj hkill
          (DeclCtx.WellFormed.move_var_ne_contravariant hD hmove
            (by omega) hC)
          (hwμ.2 _ (List.getElem_mem hj))
          (Values.isMoveableSelD_get hsel hC (by omega))
  case cons =>
      intros
      rename_i υs υs' he₀ he₁ hadt hlenυ hp ihadt ih hkill hwμ hmv
      subst he₀; subst he₁
      rcases hmv with hf | hcomp
      · exact Value.isMoveableD_of_forgettable
          (Forgettable.of_subtype hD hwμ
            (.cons rfl rfl hadt hlenυ hp) hf)
      · rw [Value.WellFormed.cons_iff] at hwμ
        refine Or.inr (Values.isMoveableD_of_get (fun k hk => ?_))
        exact ih k hk hkill (hwμ.2.2 _ (List.getElem_mem hk))
          (Values.isMoveableD_get hcomp k (by omega))
  case consAdt =>
      intros
      rename_i T n αs αs' τs τs' υs τf he₀ he₁ hadt hn hfields hlenυ hp
        ihadt ih hkill hwμ hmv
      subst he₀; subst he₁; subst hfields
      have hsub : Subtype D Δ _ (.cons T n αs τs υs) (.adt T αs' τs') :=
        .consAdt rfl rfl hadt hn rfl hlenυ hp
      rcases hmv with hf | ⟨C, hmove, hsel⟩
      · exact Value.isMoveableD_of_forgettable
          (Forgettable.of_subtype hD hwμ hsub hf)
      · have hwfT : (Value.adt T αs' τs').WellFormed D Δ :=
          (Subtype.wellFormed_iff hD hsub).mp hwμ
        rw [Value.WellFormed.adt_iff] at hwfT
        rw [Value.WellFormed.cons_iff] at hwμ
        refine Or.inr (Values.isMoveableD_of_get (fun k hk => ?_))
        exact ih k hk hkill (hwμ.2.2 _ (List.getElem_mem hk))
          (TypeDecl.fieldTypes_isMoveableD hD hwfT.1.1 hwfT.1.2.2.symm hmove hsel n
            (List.getElem_mem (by omega)))
  case adtStruct =>
      /- **BLOCKER (see reports/BLOCKERS-subtype-adt-struct.md, and
         reports/report-lean-wave7-move-fresh.md).**
         Source `μ = T⟨ᾱ⟩⟨τ̄⟩` (folded ADT), target `τ = Cons(T, 0, ᾱ', τ̄', ῡ)`.
         The forgettable escape below discharges the case where the target is
         forgettable.  The remaining sub-case (`hcons`) is **not provable** with
         the current `Value.isMoveableD`: moveability of a folded ADT is
         move-clause based (`𝒟[T].move = some C ∧ …`, and — per the reference —
         "an ADT with no moveability clause is never moveable"), whereas the
         unfolded target is field based.  A box field witnesses the gap:
         `struct Foo⟨X⟩ { f : Box⟨X⟩ }` with `Foo.move = none` gives
         `μ = adt Foo [] [X↦.var a]` that is **not** moveable (Box hides `a`, so
         the source is neither forgettable nor move-clause moveable) while
         `τ = cons Foo 0 [] [] [Box(.var a)]` **is** moveable (Box is always
         moveable), and `μ ≤ τ` holds by `Subtype-Adt-Struct` with refl field
         premises.  Closing it requires (a) relaxing `Value.isMoveableD`'s `.adt`
         case with a single-constructor field `-Struct` disjunct, (b) a
         moveability analogue of `Forgettable.substDeclTrans`/`SubstHdrT` for the
         `Subtype-Adt` case, and (c) a matching branch in the non-owned
         `LLBCA/Proofs/Sim/Moveable.lean` `adt` consumer. -/
      intros
      rename_i T αs αs' τs τs' υs τf he₀ he₁ hone hhdr hτf hlenυ hfields
        ihadt ihfields hkill hwμ hmv
      subst he₀; subst he₁; subst hτf
      rcases hmv with hf | hcons
      · exact Value.isMoveableD_of_forgettable
          (Forgettable.of_subtype hD hwμ
            (.adtStruct rfl rfl hone hhdr rfl hlenυ hfields) hf)
      · sorry
  case covariant =>
      intros
      rename_i ih hkill _ hwμ hmv
      exact ih hkill hwμ hmv
  case contravariant =>
      intros
      rename_i _ _ hq _ _
      exact absurd rfl hq
  case invariant =>
      intros
      rename_i ih₀ _ hkill _ hwμ hmv
      exact ih₀ hkill hwμ hmv
  case fVar | fBox | fTuple | fLit | fMutBorrow | fMutBorrowEndable
  | fShrBorrow | fMutLoan | fShrLoan | fAdt | fCons | fStruct | fBot =>
      intros; trivial

end BorrowCheck.BC
