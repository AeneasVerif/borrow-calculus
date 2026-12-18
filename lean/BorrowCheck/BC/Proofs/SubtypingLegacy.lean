/-
  BorrowCheck.BC.Proofs.SubtypingLegacy — the subtyping block with its former
  rules.

  The definition layer states `SubtypeM`, `SubtypeMV` and `Forgettable` as in the
  reference (no useless equality premises, `Α ∪ {β}`, the substitution `σ` of a
  declaration, the coercion encoding of the opened constraints of a function
  pointer, …). The proofs were written against an earlier presentation of these
  rules. This module states the recursors of the block (`SubtypeM.recOld`,
  `SubtypeMV.recOld`, `Forgettable.recOld`) and case-analysis eliminators
  (`SubtypeM.legacyCases`, `Forgettable.legacyCases`, registered as the default
  `cases` eliminators) with the former rules, proved from the current
  definitions; the restricted recursors of `BC/Proofs/SubtypingRec.lean` are
  derived from them. The `…Old` lemmas build a judgement from the former
  premises. Premises that the current rules have and the former ones lacked
  (the arity of the type arguments in `Subtype-Cons-Adt` and
  `Subtype-Adt-Struct`) are passed last, after the induction hypotheses.
-/
module

public import BorrowCheck.BC.Subtyping
public import BorrowCheck.Tactics.RestrictRec
public import BorrowCheck.BC.Proofs.Declarations

@[expose] public section

namespace BorrowCheck.BC

theorem LftSet.union_singleton_eq_insert (Α : LftSet) (β : Option Lifetime) :
    Α ∪ {β} = insert β Α := by
  ext x
  simp

theorem LftOptConstraint.map_toVar_toFree (C : List LftOptConstraint) :
    (C.map LftOptConstraint.toVar).map LftVarConstraint.toFree = C := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id C]
  refine List.map_congr_left fun c _ => ?_
  obtain ⟨a, b⟩ := c
  have hofOpt : ∀ x : Option Lifetime, LftVar.toFree? (LftVar.ofOpt x) = x := by
    intro x
    cases x with
    | none => rfl
    | some x => rfl
  simp only [Function.comp, LftOptConstraint.toVar, LftVarConstraint.toFree, hofOpt, id]

theorem LftOptConstraint.closed_map_toVar (C : List LftOptConstraint) :
    LftVarConstraint.Closed (C.map LftOptConstraint.toVar) := by
  intro c hc
  obtain ⟨⟨a, b⟩, -, rfl⟩ := List.mem_map.mp hc
  constructor
  · cases a with
    | none => trivial
    | some a => trivial
  · cases b with
    | none => trivial
    | some b => trivial

theorem LftVarConstraint.map_toFree_toVar_of_closed {C : List LftVarConstraint}
    (h : LftVarConstraint.Closed C) :
    (C.map LftVarConstraint.toFree).map LftOptConstraint.toVar = C := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id C]
  refine List.map_congr_left fun c hc => ?_
  obtain ⟨hs, hl⟩ := h c hc
  obtain ⟨s, l⟩ := c
  simp only [Function.comp, LftVarConstraint.toFree, LftOptConstraint.toVar, id]
  congr 1
  · rcases s with _ | ⟨α⟩ | ⟨d, i⟩
    · rfl
    · rfl
    · exact absurd hs (by simp [LftVar.ClosedIn])
  · rcases l with _ | ⟨α⟩ | ⟨d, i⟩
    · rfl
    · rfl
    · exact absurd hl (by simp [LftVar.ClosedIn])

/-! ### The former rules, as lemmas -/

section
variable {D : DeclCtx} {Δ : TyVarCtx}

theorem SubtypeM.reflOld {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ τ : Ty}
    (h : v₀ = τ) : SubtypeM D Δ Γ Α m v₀ τ := by
  subst h
  exact .refl

theorem SubtypeM.shrLoanOld {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty}
    {α β : Option Lifetime} {τ τ' : Ty} (he₀ : v₀ = .shrLoan α τ)
    (he₁ : v₁ = .shrLoan β τ') (hle : LftLe Γ α β)
    (h : SubtypeM D Δ Γ (insert β Α) m τ τ') : SubtypeM D Δ Γ Α m v₀ v₁ :=
  .shrLoan he₀ he₁ hle (LftSet.union_singleton_eq_insert Α β ▸ h)

theorem SubtypeM.shrLoanSubsumedOld {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
    {v₀ v₁ : Ty} {α β : Option Lifetime} {τ τ' : Ty} (he₀ : v₀ = .shrLoan α τ)
    (he₁ : v₁ = τ') (hm : m ≠ .fnptr) (hβ : β ∈ Α) (hle : LftLe Γ α β)
    (h : SubtypeM D Δ Γ Α m τ τ') : SubtypeM D Δ Γ Α m v₀ v₁ := by
  subst he₁
  exact .shrLoanSubsumed he₀ hm hβ hle h

theorem SubtypeM.botOld {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ τ τ_b : Ty}
    (he₀ : v₀ = τ) (he₁ : v₁ = .bot τ_b) (hf : Forgettable D Δ Γ Α false τ)
    (hc : Compat D τ_b τ) (hfn : m = .fnptr → ∃ τ'', τ = .bot τ'') :
    SubtypeM D Δ Γ Α m v₀ v₁ := by
  subst he₀
  exact .bot he₁ hf hc hfn

theorem SubtypeM.mutBorrowDeadRightOld {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
    {v₀ v₁ : Ty} {α : Option Lifetime} {τ_0 τ_p τ_c : Ty} (he₀ : v₀ = τ_0)
    (he₁ : v₁ = .mutBorrow α τ_p τ_c) (hm : m ≠ .fnptr) (hd : LftDead Γ α)
    (hf : Forgettable D Δ Γ Α false τ_0) (hc : Compat D τ_p τ_c)
    (hc' : Compat D τ_0 (.mutBorrow α τ_p τ_c)) : SubtypeM D Δ Γ Α m v₀ v₁ := by
  subst he₀
  exact .mutBorrowDeadRight he₁ hm hd hf hc hc'

theorem SubtypeM.shrBorrowDeadRightOld {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
    {v₀ v₁ : Ty} {α : Option Lifetime} {τ_0 τ : Ty} (he₀ : v₀ = τ_0)
    (he₁ : v₁ = .shrBorrow α τ) (hm : m ≠ .fnptr) (hd : LftDead Γ α)
    (hf : Forgettable D Δ Γ Α false τ_0) (hc' : Compat D τ_0 (.shrBorrow α τ)) :
    SubtypeM D Δ Γ Α m v₀ v₁ := by
  subst he₀
  exact .shrBorrowDeadRight he₁ hm hd hf hc'

theorem SubtypeM.mutLoanDeadLeftOld {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
    {v₀ v₁ : Ty} {α : Option Lifetime} {τ τ' : Ty} (he₀ : v₀ = .mutLoan α τ)
    (he₁ : v₁ = τ') (hm : m ≠ .fnptr) (hd : LftDead Γ α) (h : SubtypeM D Δ Γ Α m τ τ') :
    SubtypeM D Δ Γ Α m v₀ v₁ := by
  subst he₁
  exact .mutLoanDeadLeft he₀ hm hd h

theorem SubtypeM.mutLoanRightForgetOld {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
    {v₀ v₁ : Ty} {α : Option Lifetime} {τ τ' : Ty} (he₀ : v₀ = τ)
    (he₁ : v₁ = .mutLoan α τ') (hm : m ≠ .fnptr) (h : SubtypeM D Δ (Γ.killOpt α) Α m τ τ')
    (hf : Forgettable D Δ Γ Α true τ) : SubtypeM D Δ Γ Α m v₀ v₁ := by
  subst he₀
  exact .mutLoanRightForget he₁ hm h hf

theorem SubtypeM.mutLoanRightOld {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
    {v₀ v₁ : Ty} {α : Option Lifetime} {τ τ' : Ty} (he₀ : v₀ = τ)
    (he₁ : v₁ = .mutLoan α τ') (h : SubtypeM D Δ Γ Α m τ τ') : SubtypeM D Δ Γ Α m v₀ v₁ := by
  subst he₀
  exact .mutLoanRight he₁ h

theorem SubtypeM.shrLoanDeadLeftOld {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
    {v₀ v₁ : Ty} {α : Option Lifetime} {τ τ' : Ty} (he₀ : v₀ = .shrLoan α τ)
    (he₁ : v₁ = τ') (hm : m ≠ .fnptr) (hd : LftDead Γ α) (h : SubtypeM D Δ Γ Α m τ τ') :
    SubtypeM D Δ Γ Α m v₀ v₁ := by
  subst he₁
  exact .shrLoanDeadLeft he₀ hm hd h

theorem SubtypeM.shrLoanRightOld {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
    {v₀ v₁ : Ty} {α : Option Lifetime} {τ τ' : Ty} (he₀ : v₀ = τ)
    (he₁ : v₁ = .shrLoan α τ') (h : SubtypeM D Δ Γ (insert α Α) m τ τ') :
    SubtypeM D Δ Γ Α m v₀ v₁ := by
  subst he₀
  exact .shrLoanRight he₁ (LftSet.union_singleton_eq_insert Α α ▸ h)

theorem SubtypeM.adtOld {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty}
    {T : String} {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (he₀ : v₀ = .adt T (αs.map LftVar.ofOpt) τs) (he₁ : v₁ = .adt T (αs'.map LftVar.ofOpt) τs')
    (hT : D.HasTypeDecl T T_d) (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeMV D Δ Γ (T_d.adtMode j m) (T_d.tyVarVariance j) τs[j] τs'[j]) :
    SubtypeM D Δ Γ Α m v₀ v₁ :=
  .adt he₀ he₁ hT hlenα hlenτ hα hτ

theorem SubtypeM.consAdtOld {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty}
    {T : String} {T_d : TypeDecl} {n : Nat} {αs' : List (Option Lifetime)}
    {τs τs' υs τf : List Ty} (he₀ : v₀ = .cons T n τs υs)
    (he₁ : v₁ = .adt T (αs'.map LftVar.ofOpt) τs') (hT : D.HasTypeDecl T T_d)
    (hα : αs'.length = T_d.lifetimes.length) (hlenτ : τs.length = τs'.length)
    (hτs : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hn : n < T_d.constructors.length) (hf : T_d.fieldTypes n αs' τs' = τf)
    (hlenυ : υs.length = τf.length)
    (hυs : ∀ k (hk : k < υs.length), SubtypeM D Δ Γ Α m υs[k] τf[k])
    (harity : τs'.length = T_d.typeVars.length) (hex : T_d.ctorExists n = []) :
    SubtypeM D Δ Γ Α m v₀ v₁ := by
  subst hf
  refine .consAdt he₀ he₁ hT hα hlenτ harity hτs hn hex rfl ?_ ?_
  · rw [TypeDecl.length_fieldTypes] at hlenυ
    exact hlenυ
  · intro k hk
    simpa [TypeDecl.fieldTypes, Constructor.types] using hυs k hk

theorem SubtypeM.adtStructOld {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty}
    {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs τs' υs τf : List Ty}
    (he₀ : v₀ = .adt T (αs.map LftVar.ofOpt) τs) (he₁ : v₁ = .cons T 0 τs' υs)
    (hT : D.HasTypeDecl T T_d) (hα : αs.length = T_d.lifetimes.length)
    (h1 : T_d.constructors.length = 1) (hlenτ : τs.length = τs'.length)
    (hτs : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hf : T_d.fieldTypes 0 αs τs = τf) (hlenυ : τf.length = υs.length)
    (hυs : ∀ k (hk : k < τf.length), SubtypeM D Δ Γ Α m τf[k] υs[k])
    (harity : τs'.length = T_d.typeVars.length) (hex : T_d.ctorExists 0 = []) :
    SubtypeM D Δ Γ Α m v₀ v₁ := by
  subst hf
  rw [TypeDecl.length_fieldTypes] at hlenυ
  refine .adtStruct he₀ he₁ hT hα h1 hex hlenτ harity hτs rfl hlenυ.symm ?_
  · intro k hk
    have hk' : k < (T_d.fieldTypes 0 αs τs).length := by
      rw [TypeDecl.length_fieldTypes]; omega
    simpa [TypeDecl.fieldTypes, Constructor.types] using hυs k hk'

theorem SubtypeM.fnPtrOld {Γ Γ' Γ'' Γ''' : LftCtx} {Α : LftSet} {m : SubtypeMode}
    {τ_fn τ'_fn : Ty} {γ δ : Lifetime} {n n' : Nat} {C C' : List LftVarConstraint}
    {τs τs' : List Ty} {τ τ' : Ty} {βs ιs : List Lifetime}
    (hγ : γ ∉ Γ.lifetimes ∪ τ_fn.lifetimes ∪ τ'_fn.lifetimes) (hΓ' : Γ' = Γ.freshBelow γ)
    (hrd : Ty.replaceDead Γ γ τ_fn = .fnPtr n C τs τ)
    (hrd' : Ty.replaceDead Γ γ τ'_fn = .fnPtr n' C' τs' τ')
    (hlen : τs.length = τs'.length)
    (hfr : Fresh n' βs (Γ'.lifetimes ∪ τ_fn.lifetimes ∪ τ'_fn.lifetimes))
    (hC' : LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0 C'))
    (hΓ'' : Γ'' = Γ'.extend βs (LftVarConstraint.openFree (βs.map some) C'))
    (hδ : δ ∉ Γ''.lifetimes ∪ τ_fn.lifetimes ∪ τ'_fn.lifetimes)
    (hΓ''' : Γ''' = Γ''.freshBelow δ) (hι : ιs.length = n)
    (hιl : ∀ ι ∈ ιs, LftLive Γ''' ι)
    (hC : LftVarConstraint.Closed (LftVarConstraint.open (ιs.map some) 0 C))
    (hsat : Γ'''.SatisfiesList (LftVarConstraint.openFree (ιs.map some) C))
    (hτs : ∀ k (hk : k < τs.length),
      SubtypeM D Δ Γ''' ∅ .fnptr (τs'[k].open (βs.map some)) (τs[k].open (ιs.map some)))
    (hτ : SubtypeM D Δ Γ''' ∅ .fnptr (τ.open (ιs.map some)) (τ'.open (βs.map some))) :
    SubtypeM D Δ Γ Α m τ_fn τ'_fn :=
  .fnPtr hγ hΓ' hrd hrd' hlen hfr
    (LftVarConstraint.map_toFree_toVar_of_closed hC').symm hΓ'' hδ hΓ''' hι
    (fun _ hi => hιl _ (List.getElem_mem hi))
    (LftVarConstraint.map_toFree_toVar_of_closed hC).symm hsat hτs hτ

theorem SubtypeM.sharedBotOld {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
    {v₀ v₁ τ τ_p : Ty} (hm : m = .shared) (he₀ : v₀ = τ) (he₁ : v₁ = .bot τ_p)
    (hc : Compat D τ τ_p) : SubtypeM D Δ Γ Α m v₀ v₁ := by
  subst he₀
  exact .sharedBot hm he₁ hc

theorem SubtypeM.sharedMutBorrowDeadRightOld {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
    {v₀ v₁ : Ty} {α : Option Lifetime} {τ_0 τ_p τ_c : Ty} (hm : m = .shared)
    (he₀ : v₀ = τ_0) (he₁ : v₁ = .mutBorrow α τ_p τ_c) (hd : LftDead Γ α)
    (hc : Compat D τ_0 (.mutBorrow α τ_p τ_c)) : SubtypeM D Δ Γ Α m v₀ v₁ := by
  subst he₀
  exact .sharedMutBorrowDeadRight hm he₁ hd hc

theorem SubtypeM.sharedShrBorrowDeadRightOld {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
    {v₀ v₁ : Ty} {α : Option Lifetime} {τ_0 τ : Ty} (hm : m = .shared)
    (he₀ : v₀ = τ_0) (he₁ : v₁ = .shrBorrow α τ) (hd : LftDead Γ α)
    (hc : Compat D τ_0 (.shrBorrow α τ)) : SubtypeM D Δ Γ Α m v₀ v₁ := by
  subst he₀
  exact .sharedShrBorrowDeadRight hm he₁ hd hc

theorem SubtypeM.sharedMutLoanRightOld {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
    {v₀ v₁ : Ty} {α : Option Lifetime} {τ τ' : Ty} (hm : m = .shared)
    (he₀ : v₀ = τ) (he₁ : v₁ = .mutLoan α τ')
    (h : SubtypeM D Δ (Γ.killOpt α) Α .shared τ τ') : SubtypeM D Δ Γ Α m v₀ v₁ := by
  subst he₀
  exact .sharedMutLoanRight hm he₁ h

theorem SubtypeM.sharedShrLoanLeftOld {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode}
    {v₀ v₁ : Ty} {α : Option Lifetime} {τ τ' : Ty} (hm : m = .shared)
    (he₀ : v₀ = .shrLoan α τ) (he₁ : v₁ = τ') (h : SubtypeM D Δ Γ Α .shared τ τ') :
    SubtypeM D Δ Γ Α m v₀ v₁ := by
  subst he₁
  exact .sharedShrLoanLeft hm he₀ h

theorem Forgettable.shrLoanOld {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty}
    {β : Option Lifetime} {τ : Ty} (he : v = .shrLoan β τ)
    (h : Forgettable D Δ Γ (insert β Α) inside τ)
    (hc : inside = true ∨ LftDead Γ β ∨ ∃ γ ∈ Α, LftLe Γ β γ) : Forgettable D Δ Γ Α inside v :=
  .shrLoan he (LftSet.union_singleton_eq_insert Α β ▸ h) hc

theorem Forgettable.structOld {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty}
    {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs τf : List Ty}
    (he : v = .adt T (αs.map LftVar.ofOpt) τs) (hT : D.HasTypeDecl T T_d)
    (hlenα : T_d.lifetimes.length = αs.length) (hlenτ : T_d.typeVars.length = τs.length)
    (h1 : T_d.constructors.length = 1) (hf : T_d.fieldTypes 0 αs τs = τf)
    (hk : ∀ k (hk : k < τf.length), Forgettable D Δ Γ Α inside τf[k])
    (hex : T_d.ctorExists 0 = []) : Forgettable D Δ Γ Α inside v := by
  subst hf
  refine .struct he hT hlenα hlenτ h1 hex rfl fun k hk' => ?_
  have hk'' : k < (T_d.fieldTypes 0 αs τs).length := by
    rw [TypeDecl.length_fieldTypes]; exact hk'
  simpa [TypeDecl.fieldTypes, Constructor.types] using hk k hk''

end

/-! ### The recursors with the former rules -/

/-! The minor premises with the former rules, as definitions (each elaborated
    on its own: the statements below are too large to be elaborated at once). -/

/-- The minor premise of the former rule `refl`. -/
def SubtypeBlock.LegacyMinor.m0_refl {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ τ : Ty} (a_2 : v₀ = τ), motive_1 Γ Α m v₀ τ (SubtypeM.reflOld a_2)

/-- The minor premise of the former rule `transRule`. -/
def SubtypeBlock.LegacyMinor.m1_transRule {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ v₂ : Ty} (a_2 : SubtypeM a a_1 Γ Α m v₀ v₁) (a_3 : SubtypeM a a_1 Γ Α m v₁ v₂), motive_1 Γ Α m v₀ v₁ a_2 → motive_1 Γ Α m v₁ v₂ a_3 → motive_1 Γ Α m v₀ v₂ (SubtypeM.trans a_2 a_3)

/-- The minor premise of the former rule `literalValue`. -/
def SubtypeBlock.LegacyMinor.m2_literalValue {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {lit : Literal.Val} (a_2 : v₀ = Ty.lit (Literal.Ty.val lit)) (a_3 : v₁ = Literal.Val.toType lit), motive_1 Γ Α m v₀ v₁ (SubtypeM.literalValue a_2 a_3)

/-- The minor premise of the former rule `mutBorrow`. -/
def SubtypeBlock.LegacyMinor.m3_mutBorrow {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Ty} (a_2 : v₀ = Ty.mutBorrow (α >>= fun a => pure (LftVar.free a)) τ_p τ_c) (a_3 : v₁ = Ty.mutBorrow (β >>= fun a => pure (LftVar.free a)) τ'_p τ'_c) (a_4 : LftGe Γ α β) (a_5 : SubtypeM a a_1 Γ ∅ m τ'_p τ_p) (a_6 : SubtypeM a a_1 Γ (LftSet.filterLe Γ α Α) m τ_c τ'_c), motive_1 Γ ∅ m τ'_p τ_p a_5 → motive_1 Γ (LftSet.filterLe Γ α Α) m τ_c τ'_c a_6 → motive_1 Γ Α m v₀ v₁ (SubtypeM.mutBorrow a_2 a_3 a_4 a_5 a_6)

/-- The minor premise of the former rule `shrBorrow`. -/
def SubtypeBlock.LegacyMinor.m4_shrBorrow {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ τ' : Ty} (a_2 : v₀ = Ty.shrBorrow (α >>= fun a => pure (LftVar.free a)) τ) (a_3 : v₁ = Ty.shrBorrow (β >>= fun a => pure (LftVar.free a)) τ') (a_4 : LftGe Γ α β) (a_5 : SubtypeM a a_1 Γ ∅ (SubtypeMode.share m) τ τ'), motive_1 Γ ∅ (SubtypeMode.share m) τ τ' a_5 → motive_1 Γ Α m v₀ v₁ (SubtypeM.shrBorrow a_2 a_3 a_4 a_5)

/-- The minor premise of the former rule `mutLoan`. -/
def SubtypeBlock.LegacyMinor.m5_mutLoan {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ τ' : Ty} (a_2 : v₀ = Ty.mutLoan (α >>= fun a => pure (LftVar.free a)) τ) (a_3 : v₁ = Ty.mutLoan (β >>= fun a => pure (LftVar.free a)) τ') (a_4 : LftLe Γ α β) (a_5 : SubtypeM a a_1 Γ Α m τ τ'), motive_1 Γ Α m τ τ' a_5 → motive_1 Γ Α m v₀ v₁ (SubtypeM.mutLoan a_2 a_3 a_4 a_5)

/-- The minor premise of the former rule `shrLoan`. -/
def SubtypeBlock.LegacyMinor.m6_shrLoan {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ τ' : Ty} (a_2 : v₀ = Ty.shrLoan (α >>= fun a => pure (LftVar.free a)) τ) (a_3 : v₁ = Ty.shrLoan (β >>= fun a => pure (LftVar.free a)) τ') (a_4 : LftLe Γ α β) (a_5 : SubtypeM a a_1 Γ (insert β Α) m τ τ'), motive_1 Γ (insert β Α) m τ τ' a_5 → motive_1 Γ Α m v₀ v₁ (SubtypeM.shrLoanOld a_2 a_3 a_4 a_5)

/-- The minor premise of the former rule `resBorrow`. -/
def SubtypeBlock.LegacyMinor.m7_resBorrow {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : Ty} (a_2 : v₀ = Ty.resBorrow (α >>= fun a => pure (LftVar.free a)) τ_p (β >>= fun a => pure (LftVar.free a)) τ_f) (a_3 : v₁ = Ty.resBorrow (α' >>= fun a => pure (LftVar.free a)) τ'_p (β' >>= fun a => pure (LftVar.free a)) τ'_f) (a_4 : LftLe Γ α α') (a_5 : LftGe Γ β β') (a_6 : SubtypeM a a_1 Γ (LftSet.filterLe Γ β Α) m τ_p τ'_p) (a_7 : SubtypeM a a_1 Γ ∅ m τ'_f τ_f), motive_1 Γ (LftSet.filterLe Γ β Α) m τ_p τ'_p a_6 → motive_1 Γ ∅ m τ'_f τ_f a_7 → motive_1 Γ Α m v₀ v₁ (SubtypeM.resBorrow a_2 a_3 a_4 a_5 a_6 a_7)

/-- The minor premise of the former rule `resBorrowActivate`. -/
def SubtypeBlock.LegacyMinor.m8_resBorrowActivate {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ_p τ_f : Ty} (a_2 : v₀ = Ty.resBorrow (α >>= fun a => pure (LftVar.free a)) τ_p (β >>= fun a => pure (LftVar.free a)) τ_f) (a_3 : v₁ = Ty.mutBorrow (β >>= fun a => pure (LftVar.free a)) τ_f τ_p) (a_4 : m ≠ SubtypeMode.fnptr) (a_5 : LftDead Γ α), motive_1 Γ Α m v₀ v₁ (SubtypeM.resBorrowActivate a_2 a_3 a_4 a_5)

/-- The minor premise of the former rule `resBorrowRight`. -/
def SubtypeBlock.LegacyMinor.m9_resBorrowRight {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ_p τ_f : Ty} (a_2 : v₀ = Ty.mutBorrow (β >>= fun a => pure (LftVar.free a)) τ_f τ_p) (a_3 : v₁ = Ty.resBorrow (α >>= fun a => pure (LftVar.free a)) τ_p (β >>= fun a => pure (LftVar.free a)) τ_f), motive_1 Γ Α m v₀ v₁ (SubtypeM.resBorrowRight a_2 a_3)

/-- The minor premise of the former rule `resLoan`. -/
def SubtypeBlock.LegacyMinor.m10_resLoan {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Ty} (a_2 : v₀ = Ty.resLoan (α >>= fun a => pure (LftVar.free a)) τ_p τ_c (β >>= fun a => pure (LftVar.free a)) τ_f) (a_3 : v₁ = Ty.resLoan (α' >>= fun a => pure (LftVar.free a)) τ'_p τ'_c (β' >>= fun a => pure (LftVar.free a)) τ'_f) (a_4 : LftGe Γ α α') (a_5 : LftLe Γ β β') (a_6 : SubtypeM a a_1 Γ ∅ m τ'_p τ_p) (a_7 : SubtypeM a a_1 Γ (LftSet.filterLe Γ α Α) m τ_c τ'_c) (a_8 : SubtypeM a a_1 Γ Α m τ_f τ'_f), motive_1 Γ ∅ m τ'_p τ_p a_6 → motive_1 Γ (LftSet.filterLe Γ α Α) m τ_c τ'_c a_7 → motive_1 Γ Α m τ_f τ'_f a_8 → motive_1 Γ Α m v₀ v₁ (SubtypeM.resLoan a_2 a_3 a_4 a_5 a_6 a_7 a_8)

/-- The minor premise of the former rule `resLoanActivate`. -/
def SubtypeBlock.LegacyMinor.m11_resLoanActivate {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) (motive_3 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty} (a_2 : v₀ = Ty.resLoan (α >>= fun a => pure (LftVar.free a)) τ_p τ_c (β >>= fun a => pure (LftVar.free a)) τ_f) (a_3 : v₁ = Ty.mutLoan (β >>= fun a => pure (LftVar.free a)) τ_f) (a_4 : m ≠ SubtypeMode.fnptr) (a_5 : LftDead Γ α) (a_6 : Compat a τ_c τ_f) (a_7 : Forgettable a a_1 Γ ∅ false (Ty.mutBorrow (α >>= fun a => pure (LftVar.free a)) τ_p τ_c)), motive_3 Γ ∅ false (Ty.mutBorrow (α >>= fun a => pure (LftVar.free a)) τ_p τ_c) a_7 → motive_1 Γ Α m v₀ v₁ (SubtypeM.resLoanActivate a_2 a_3 a_4 a_5 a_6 a_7)

/-- The minor premise of the former rule `resLoanDeadRight`. -/
def SubtypeBlock.LegacyMinor.m12_resLoanDeadRight {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty} (a_2 : v₀ = Ty.mutLoan (β >>= fun a => pure (LftVar.free a)) τ_f) (a_3 : v₁ = Ty.resLoan (α >>= fun a => pure (LftVar.free a)) τ_p τ_c (β >>= fun a => pure (LftVar.free a)) τ_f) (a_4 : m ≠ SubtypeMode.fnptr) (a_5 : LftDead Γ α) (a_6 : Compat a τ_p τ_c) (a_7 : Compat a τ_c τ_f), motive_1 Γ Α m v₀ v₁ (SubtypeM.resLoanDeadRight a_2 a_3 a_4 a_5 a_6 a_7)

/-- The minor premise of the former rule `shrLoanSubsumed`. -/
def SubtypeBlock.LegacyMinor.m13_shrLoanSubsumed {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ τ' : Ty} (a_2 : v₀ = Ty.shrLoan (α >>= fun a => pure (LftVar.free a)) τ) (a_3 : v₁ = τ') (a_4 : m ≠ SubtypeMode.fnptr) (a_5 : β ∈ Α) (a_6 : LftLe Γ α β) (a_7 : SubtypeM a a_1 Γ Α m τ τ'), motive_1 Γ Α m τ τ' a_7 → motive_1 Γ Α m v₀ v₁ (SubtypeM.shrLoanSubsumedOld a_2 a_3 a_4 a_5 a_6 a_7)

/-- The minor premise of the former rule `box`. -/
def SubtypeBlock.LegacyMinor.m14_box {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ τ τ' : Ty} (a_2 : v₀ = Ty.box τ) (a_3 : v₁ = Ty.box τ') (a_4 : SubtypeM a a_1 Γ Α m τ τ'), motive_1 Γ Α m τ τ' a_4 → motive_1 Γ Α m v₀ v₁ (SubtypeM.box a_2 a_3 a_4)

/-- The minor premise of the former rule `tuple`. -/
def SubtypeBlock.LegacyMinor.m15_tuple {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {τs τs' : List Ty} (a_2 : v₀ = Ty.tuple τs) (a_3 : v₁ = Ty.tuple τs') (hlen : List.length τs = List.length τs') (a_4 : ∀ (i : ℕ) (hi : i < List.length τs), SubtypeM a a_1 Γ Α m τs[i] τs'[i]), (∀ (i : ℕ) (hi : i < List.length τs), motive_1 Γ Α m τs[i] τs'[i] (a_4 i hi)) → motive_1 Γ Α m v₀ v₁ (SubtypeM.tuple a_2 a_3 hlen a_4)

/-- The minor premise of the former rule `bot`. -/
def SubtypeBlock.LegacyMinor.m16_bot {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) (motive_3 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ τ τ_b : Ty} (a_2 : v₀ = τ) (a_3 : v₁ = Ty.bot τ_b) (a_4 : Forgettable a a_1 Γ Α false τ) (a_5 : Compat a τ_b τ) (a_6 : m = SubtypeMode.fnptr → ∃ (τ'' : Ty), τ = Ty.bot τ''), motive_3 Γ Α false τ a_4 → motive_1 Γ Α m v₀ v₁ (SubtypeM.botOld a_2 a_3 a_4 a_5 a_6)

/-- The minor premise of the former rule `mutLoanDeadLeft`. -/
def SubtypeBlock.LegacyMinor.m17_mutLoanDeadLeft {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α : Option Lifetime} {τ τ' : Ty} (a_2 : v₀ = Ty.mutLoan (α >>= fun a => pure (LftVar.free a)) τ) (a_3 : v₁ = τ') (a_4 : m ≠ SubtypeMode.fnptr) (a_5 : LftDead Γ α) (a_6 : SubtypeM a a_1 Γ Α m τ τ'), motive_1 Γ Α m τ τ' a_6 → motive_1 Γ Α m v₀ v₁ (SubtypeM.mutLoanDeadLeftOld a_2 a_3 a_4 a_5 a_6)

/-- The minor premise of the former rule `shrLoanDeadLeft`. -/
def SubtypeBlock.LegacyMinor.m18_shrLoanDeadLeft {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α : Option Lifetime} {τ τ' : Ty} (a_2 : v₀ = Ty.shrLoan (α >>= fun a => pure (LftVar.free a)) τ) (a_3 : v₁ = τ') (a_4 : m ≠ SubtypeMode.fnptr) (a_5 : LftDead Γ α) (a_6 : SubtypeM a a_1 Γ Α m τ τ'), motive_1 Γ Α m τ τ' a_6 → motive_1 Γ Α m v₀ v₁ (SubtypeM.shrLoanDeadLeftOld a_2 a_3 a_4 a_5 a_6)

/-- The minor premise of the former rule `mutLoanRightForget`. -/
def SubtypeBlock.LegacyMinor.m19_mutLoanRightForget {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) (motive_3 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α : Option Lifetime} {τ τ' : Ty} (a_2 : v₀ = τ) (a_3 : v₁ = Ty.mutLoan (α >>= fun a => pure (LftVar.free a)) τ') (a_4 : m ≠ SubtypeMode.fnptr) (a_5 : SubtypeM a a_1 (LftCtx.killOpt Γ α) Α m τ τ') (a_6 : Forgettable a a_1 Γ Α true τ), motive_1 (LftCtx.killOpt Γ α) Α m τ τ' a_5 → motive_3 Γ Α true τ a_6 → motive_1 Γ Α m v₀ v₁ (SubtypeM.mutLoanRightForgetOld a_2 a_3 a_4 a_5 a_6)

/-- The minor premise of the former rule `mutLoanRight`. -/
def SubtypeBlock.LegacyMinor.m20_mutLoanRight {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α : Option Lifetime} {τ τ' : Ty} (a_2 : v₀ = τ) (a_3 : v₁ = Ty.mutLoan (α >>= fun a => pure (LftVar.free a)) τ') (a_4 : SubtypeM a a_1 Γ Α m τ τ'), motive_1 Γ Α m τ τ' a_4 → motive_1 Γ Α m v₀ v₁ (SubtypeM.mutLoanRightOld a_2 a_3 a_4)

/-- The minor premise of the former rule `shrLoanRight`. -/
def SubtypeBlock.LegacyMinor.m21_shrLoanRight {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α : Option Lifetime} {τ τ' : Ty} (a_2 : v₀ = τ) (a_3 : v₁ = Ty.shrLoan (α >>= fun a => pure (LftVar.free a)) τ') (a_4 : SubtypeM a a_1 Γ (insert α Α) m τ τ'), motive_1 Γ (insert α Α) m τ τ' a_4 → motive_1 Γ Α m v₀ v₁ (SubtypeM.shrLoanRightOld a_2 a_3 a_4)

/-- The minor premise of the former rule `mutBorrowDeadRight`. -/
def SubtypeBlock.LegacyMinor.m22_mutBorrowDeadRight {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) (motive_3 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α : Option Lifetime} {τ_0 τ_p τ_c : Ty} (a_2 : v₀ = τ_0) (a_3 : v₁ = Ty.mutBorrow (α >>= fun a => pure (LftVar.free a)) τ_p τ_c) (a_4 : m ≠ SubtypeMode.fnptr) (a_5 : LftDead Γ α) (a_6 : Forgettable a a_1 Γ Α false τ_0) (a_7 : Compat a τ_p τ_c) (a_8 : Compat a τ_0 (Ty.mutBorrow (α >>= fun a => pure (LftVar.free a)) τ_p τ_c)), motive_3 Γ Α false τ_0 a_6 → motive_1 Γ Α m v₀ v₁ (SubtypeM.mutBorrowDeadRightOld a_2 a_3 a_4 a_5 a_6 a_7 a_8)

/-- The minor premise of the former rule `shrBorrowDeadRight`. -/
def SubtypeBlock.LegacyMinor.m23_shrBorrowDeadRight {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) (motive_3 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α : Option Lifetime} {τ_0 τ : Ty} (a_2 : v₀ = τ_0) (a_3 : v₁ = Ty.shrBorrow (α >>= fun a => pure (LftVar.free a)) τ) (a_4 : m ≠ SubtypeMode.fnptr) (a_5 : LftDead Γ α) (a_6 : Forgettable a a_1 Γ Α false τ_0) (a_7 : Compat a τ_0 (Ty.shrBorrow (α >>= fun a => pure (LftVar.free a)) τ)), motive_3 Γ Α false τ_0 a_6 → motive_1 Γ Α m v₀ v₁ (SubtypeM.shrBorrowDeadRightOld a_2 a_3 a_4 a_5 a_6 a_7)

/-- The minor premise of the former rule `adt`. -/
def SubtypeBlock.LegacyMinor.m24_adt {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) (motive_2 : (a_2 : LftCtx) → (a_3 : SubtypeMode) → (a_4 : Variance) → (a_5 a_6 : Ty) → SubtypeMV a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Ty} (a_2 : v₀ = Ty.adt T (List.map LftVar.ofOpt αs) τs) (a_3 : v₁ = Ty.adt T (List.map LftVar.ofOpt αs') τs') (a_4 : DeclCtx.HasTypeDecl a T T_d) (hlenα : List.length αs = List.length αs') (a_5 : ∀ (i : ℕ) (hi : i < List.length αs), LftComp Γ (TypeDecl.lftVariance T_d i) αs[i] αs'[i]) (hlenτ : List.length τs = List.length τs') (a_6 : ∀ (j : ℕ) (hj : j < List.length τs), SubtypeMV a a_1 Γ (TypeDecl.adtMode T_d j m) (TypeDecl.tyVarVariance T_d j) τs[j] τs'[j]), (∀ (j : ℕ) (hj : j < List.length τs), motive_2 Γ (TypeDecl.adtMode T_d j m) (TypeDecl.tyVarVariance T_d j) τs[j] τs'[j] (a_6 j hj)) → motive_1 Γ Α m v₀ v₁ (SubtypeM.adtOld a_2 a_3 a_4 hlenα a_5 hlenτ a_6)

/-- The minor premise of the former rule `cons`. -/
def SubtypeBlock.LegacyMinor.m25_cons {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {T : String} {n : ℕ} {τs τs' υs υs' : List Ty} (a_2 : v₀ = Ty.cons T n τs υs) (a_3 : v₁ = Ty.cons T n τs' υs') (hlenτ : List.length τs = List.length τs') (a_4 : ∀ (j : ℕ) (hj : j < List.length τs), Compat a τs[j] τs'[j]) (hlenυ : List.length υs = List.length υs') (a_5 : ∀ (k : ℕ) (hk : k < List.length υs), SubtypeM a a_1 Γ Α m υs[k] υs'[k]), (∀ (k : ℕ) (hk : k < List.length υs), motive_1 Γ Α m υs[k] υs'[k] (a_5 k hk)) → motive_1 Γ Α m v₀ v₁ (SubtypeM.cons a_2 a_3 hlenτ a_4 hlenυ a_5)

/-- The minor premise of the former rule `consAdt`. -/
def SubtypeBlock.LegacyMinor.m26_consAdt {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl} {n : ℕ} {αs' : List (Option Lifetime)} {τs τs' υs τf : List Ty} (a_2 : v₀ = Ty.cons T n τs υs) (a_3 : v₁ = Ty.adt T (List.map LftVar.ofOpt αs') τs') (a_4 : DeclCtx.HasTypeDecl a T T_d) (a_5 : List.length αs' = List.length (TypeDecl.lifetimes T_d)) (hlenτ : List.length τs = List.length τs') (a_6 : ∀ (j : ℕ) (hj : j < List.length τs), Compat a τs[j] τs'[j]) (a_7 : n < List.length (TypeDecl.constructors T_d)) (a_8 : TypeDecl.fieldTypes T_d n αs' τs' = τf) (hlenυ : List.length υs = List.length τf) (a_9 : ∀ (k : ℕ) (hk : k < List.length υs), SubtypeM a a_1 Γ Α m υs[k] τf[k]), (∀ (k : ℕ) (hk : k < List.length υs), motive_1 Γ Α m υs[k] τf[k] (a_9 k hk)) → ∀ (harity : τs'.length = T_d.typeVars.length) (hex : T_d.ctorExists n = []), motive_1 Γ Α m v₀ v₁ (SubtypeM.consAdtOld a_2 a_3 a_4 a_5 hlenτ a_6 a_7 a_8 hlenυ a_9 harity hex)

/-- The minor premise of the former rule `adtStruct`. -/
def SubtypeBlock.LegacyMinor.m27_adtStruct {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs τs' υs τf : List Ty} (a_2 : v₀ = Ty.adt T (List.map LftVar.ofOpt αs) τs) (a_3 : v₁ = Ty.cons T 0 τs' υs) (a_4 : DeclCtx.HasTypeDecl a T T_d) (a_5 : List.length αs = List.length (TypeDecl.lifetimes T_d)) (a_6 : List.length (TypeDecl.constructors T_d) = 1) (hlenτ : List.length τs = List.length τs') (a_7 : ∀ (j : ℕ) (hj : j < List.length τs), Compat a τs[j] τs'[j]) (a_8 : TypeDecl.fieldTypes T_d 0 αs τs = τf) (hlenυ : List.length τf = List.length υs) (a_9 : ∀ (k : ℕ) (hk : k < List.length τf), SubtypeM a a_1 Γ Α m τf[k] υs[k]), (∀ (k : ℕ) (hk : k < List.length τf), motive_1 Γ Α m τf[k] υs[k] (a_9 k hk)) → ∀ (harity : τs'.length = T_d.typeVars.length) (hex : T_d.ctorExists 0 = []), motive_1 Γ Α m v₀ v₁ (SubtypeM.adtStructOld a_2 a_3 a_4 a_5 a_6 hlenτ a_7 a_8 hlenυ a_9 harity hex)

/-- The minor premise of the former rule `fnPtr`. -/
def SubtypeBlock.LegacyMinor.m28_fnPtr {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ Γ' Γ'' Γ''' : LftCtx} {Α : LftSet} {m : SubtypeMode} {τ_fn τ'_fn : Ty} {γ δ : Lifetime} {n n' : ℕ} {C C' : List LftVarConstraint} {τs τs' : List Ty} {τ τ' : Ty} {βs ιs : List Lifetime} (a_2 : γ ∉ LftCtx.lifetimes Γ ∪ Ty.lifetimes τ_fn ∪ Ty.lifetimes τ'_fn) (a_3 : Γ' = LftCtx.freshBelow Γ γ) (a_4 : Ty.replaceDead Γ γ τ_fn = Ty.fnPtr n C τs τ) (a_5 : Ty.replaceDead Γ γ τ'_fn = Ty.fnPtr n' C' τs' τ') (hlen : List.length τs = List.length τs') (a_6 : Fresh n' βs (LftCtx.lifetimes Γ' ∪ Ty.lifetimes τ_fn ∪ Ty.lifetimes τ'_fn)) (a_7 : LftVarConstraint.Closed (LftVarConstraint.open (List.map some βs) 0 C')) (a_8 : Γ'' = LftCtx.extend Γ' βs (LftVarConstraint.openFree (List.map some βs) C')) (a_9 : δ ∉ LftCtx.lifetimes Γ'' ∪ Ty.lifetimes τ_fn ∪ Ty.lifetimes τ'_fn) (a_10 : Γ''' = LftCtx.freshBelow Γ'' δ) (a_11 : List.length ιs = n) (a_12 : ∀ ι ∈ ιs, LftLive Γ''' ι) (a_13 : LftVarConstraint.Closed (LftVarConstraint.open (List.map some ιs) 0 C)) (a_14 : LftCtx.SatisfiesList Γ''' (LftVarConstraint.openFree (List.map some ιs) C)) (a_15 : ∀ (k : ℕ) (hk : k < List.length τs), SubtypeM a a_1 Γ''' ∅ SubtypeMode.fnptr (Ty.open (List.map some βs) 0 τs'[k]) (Ty.open (List.map some ιs) 0 τs[k])) (a_16 : SubtypeM a a_1 Γ''' ∅ SubtypeMode.fnptr (Ty.open (List.map some ιs) 0 τ) (Ty.open (List.map some βs) 0 τ')), (∀ (k : ℕ) (hk : k < List.length τs), motive_1 Γ''' ∅ SubtypeMode.fnptr (Ty.open (List.map some βs) 0 τs'[k]) (Ty.open (List.map some ιs) 0 τs[k]) (a_15 k hk)) → motive_1 Γ''' ∅ SubtypeMode.fnptr (Ty.open (List.map some ιs) 0 τ) (Ty.open (List.map some βs) 0 τ') a_16 → motive_1 Γ Α m τ_fn τ'_fn (SubtypeM.fnPtrOld a_2 a_3 a_4 a_5 hlen a_6 a_7 a_8 a_9 a_10 a_11 a_12 a_13 a_14 a_15 a_16)

/-- The minor premise of the former rule `symbolicElim`. -/
def SubtypeBlock.LegacyMinor.m29_symbolicElim {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {s : SymbolicId} {τ_lit : Literal.Ty} (a_2 : v₀ = Ty.symbolic s τ_lit) (a_3 : v₁ = Ty.lit τ_lit) (a_4 : m ≠ SubtypeMode.fnptr), motive_1 Γ Α m v₀ v₁ (SubtypeM.symbolicElim a_2 a_3 a_4)

/-- The minor premise of the former rule `symbolicSubtype`. -/
def SubtypeBlock.LegacyMinor.m30_symbolicSubtype {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {s : SymbolicId} {τ_lit τ'_lit : Literal.Ty} (a_2 : v₀ = Ty.symbolic s τ_lit) (a_3 : v₁ = Ty.symbolic s τ'_lit) (a_4 : m ≠ SubtypeMode.fnptr) (a_5 : SubtypeM a a_1 Γ Α m (Ty.lit τ_lit) (Ty.lit τ'_lit)), motive_1 Γ Α m (Ty.lit τ_lit) (Ty.lit τ'_lit) a_5 → motive_1 Γ Α m v₀ v₁ (SubtypeM.symbolicSubtype a_2 a_3 a_4 a_5)

/-- The minor premise of the former rule `ifThenElse`. -/
def SubtypeBlock.LegacyMinor.m31_ifThenElse {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ : Ty} {s : SymbolicId} (a_2 : v₀ = Ty.ifThenElse s τ₀ τ₁) (a_3 : v₁ = Ty.ifThenElse s τ'₀ τ'₁) (a_4 : SubtypeM a a_1 Γ Α m τ₀ τ'₀) (a_5 : SubtypeM a a_1 Γ Α m τ₁ τ'₁), motive_1 Γ Α m τ₀ τ'₀ a_4 → motive_1 Γ Α m τ₁ τ'₁ a_5 → motive_1 Γ Α m v₀ v₁ (SubtypeM.ifThenElse a_2 a_3 a_4 a_5)

/-- The minor premise of the former rule `sharedShrLoanLeft`. -/
def SubtypeBlock.LegacyMinor.m32_sharedShrLoanLeft {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α : Option Lifetime} {τ τ' : Ty} (a_2 : m = SubtypeMode.shared) (a_3 : v₀ = Ty.shrLoan (α >>= fun a => pure (LftVar.free a)) τ) (a_4 : v₁ = τ') (a_5 : SubtypeM a a_1 Γ Α SubtypeMode.shared τ τ'), motive_1 Γ Α SubtypeMode.shared τ τ' a_5 → motive_1 Γ Α m v₀ v₁ (SubtypeM.sharedShrLoanLeftOld a_2 a_3 a_4 a_5)

/-- The minor premise of the former rule `sharedBot`. -/
def SubtypeBlock.LegacyMinor.m33_sharedBot {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ τ τ_p : Ty} (a_2 : m = SubtypeMode.shared) (a_3 : v₀ = τ) (a_4 : v₁ = Ty.bot τ_p) (a_5 : Compat a τ τ_p), motive_1 Γ Α m v₀ v₁ (SubtypeM.sharedBotOld a_2 a_3 a_4 a_5)

/-- The minor premise of the former rule `sharedMutBorrowDeadRight`. -/
def SubtypeBlock.LegacyMinor.m34_sharedMutBorrowDeadRight {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α : Option Lifetime} {τ_0 τ_p τ_c : Ty} (a_2 : m = SubtypeMode.shared) (a_3 : v₀ = τ_0) (a_4 : v₁ = Ty.mutBorrow (α >>= fun a => pure (LftVar.free a)) τ_p τ_c) (a_5 : LftDead Γ α) (a_6 : Compat a τ_0 (Ty.mutBorrow (α >>= fun a => pure (LftVar.free a)) τ_p τ_c)), motive_1 Γ Α m v₀ v₁ (SubtypeM.sharedMutBorrowDeadRightOld a_2 a_3 a_4 a_5 a_6)

/-- The minor premise of the former rule `sharedShrBorrowDeadRight`. -/
def SubtypeBlock.LegacyMinor.m35_sharedShrBorrowDeadRight {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α : Option Lifetime} {τ_0 τ : Ty} (a_2 : m = SubtypeMode.shared) (a_3 : v₀ = τ_0) (a_4 : v₁ = Ty.shrBorrow (α >>= fun a => pure (LftVar.free a)) τ) (a_5 : LftDead Γ α) (a_6 : Compat a τ_0 (Ty.shrBorrow (α >>= fun a => pure (LftVar.free a)) τ)), motive_1 Γ Α m v₀ v₁ (SubtypeM.sharedShrBorrowDeadRightOld a_2 a_3 a_4 a_5 a_6)

/-- The minor premise of the former rule `sharedMutLoanRight`. -/
def SubtypeBlock.LegacyMinor.m36_sharedMutLoanRight {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α : Option Lifetime} {τ τ' : Ty} (a_2 : m = SubtypeMode.shared) (a_3 : v₀ = τ) (a_4 : v₁ = Ty.mutLoan (α >>= fun a => pure (LftVar.free a)) τ') (a_5 : SubtypeM a a_1 (LftCtx.killOpt Γ α) Α SubtypeMode.shared τ τ'), motive_1 (LftCtx.killOpt Γ α) Α SubtypeMode.shared τ τ' a_5 → motive_1 Γ Α m v₀ v₁ (SubtypeM.sharedMutLoanRightOld a_2 a_3 a_4 a_5)

/-- The minor premise of the former rule `sharedResLoan`. -/
def SubtypeBlock.LegacyMinor.m37_sharedResLoan {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Ty} (a_2 : m = SubtypeMode.shared) (a_3 : v₀ = Ty.resLoan (α >>= fun a => pure (LftVar.free a)) τ_p τ_c (β >>= fun a => pure (LftVar.free a)) τ_f) (a_4 : v₁ = Ty.resLoan (α' >>= fun a => pure (LftVar.free a)) τ'_p τ'_c (β' >>= fun a => pure (LftVar.free a)) τ'_f) (a_5 : LftGe Γ α α') (a_6 : LftLe Γ β β') (a_7 : Compat a τ_p τ'_p) (a_8 : SubtypeM a a_1 Γ (LftSet.filterLe Γ α Α) SubtypeMode.shared τ_c τ'_c) (a_9 : SubtypeM a a_1 Γ Α SubtypeMode.shared τ_f τ'_f), motive_1 Γ (LftSet.filterLe Γ α Α) SubtypeMode.shared τ_c τ'_c a_8 → motive_1 Γ Α SubtypeMode.shared τ_f τ'_f a_9 → motive_1 Γ Α m v₀ v₁ (SubtypeM.sharedResLoan a_2 a_3 a_4 a_5 a_6 a_7 a_8 a_9)

/-- The minor premise of the former rule `sharedResLoanActivate`. -/
def SubtypeBlock.LegacyMinor.m38_sharedResLoanActivate {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty} (a_2 : m = SubtypeMode.shared) (a_3 : v₀ = Ty.resLoan (α >>= fun a => pure (LftVar.free a)) τ_p τ_c (β >>= fun a => pure (LftVar.free a)) τ_f) (a_4 : v₁ = Ty.mutLoan (β >>= fun a => pure (LftVar.free a)) τ_f) (a_5 : LftDead Γ α) (a_6 : Compat a τ_p τ_c) (a_7 : Compat a τ_c τ_f), motive_1 Γ Α m v₀ v₁ (SubtypeM.sharedResLoanActivate a_2 a_3 a_4 a_5 a_6 a_7)

/-- The minor premise of the former rule `covariant`. -/
def SubtypeBlock.LegacyMinor.m39_covariant {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) (motive_2 : (a_2 : LftCtx) → (a_3 : SubtypeMode) → (a_4 : Variance) → (a_5 a_6 : Ty) → SubtypeMV a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {m : SubtypeMode} {τ τ' : Ty} (a_2 : SubtypeM a a_1 Γ ∅ m τ τ'), motive_1 Γ ∅ m τ τ' a_2 → motive_2 Γ m Variance.covariant τ τ' (SubtypeMV.covariant a_2)

/-- The minor premise of the former rule `contravariant`. -/
def SubtypeBlock.LegacyMinor.m40_contravariant {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) (motive_2 : (a_2 : LftCtx) → (a_3 : SubtypeMode) → (a_4 : Variance) → (a_5 a_6 : Ty) → SubtypeMV a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {m : SubtypeMode} {τ τ' : Ty} (a_2 : SubtypeM a a_1 Γ ∅ m τ' τ), motive_1 Γ ∅ m τ' τ a_2 → motive_2 Γ m Variance.contravariant τ τ' (SubtypeMV.contravariant a_2)

/-- The minor premise of the former rule `invariant`. -/
def SubtypeBlock.LegacyMinor.m41_invariant {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) (motive_2 : (a_2 : LftCtx) → (a_3 : SubtypeMode) → (a_4 : Variance) → (a_5 a_6 : Ty) → SubtypeMV a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {m : SubtypeMode} {τ τ' : Ty} (a_2 : SubtypeM a a_1 Γ ∅ m τ τ') (a_3 : SubtypeM a a_1 Γ ∅ m τ' τ), motive_1 Γ ∅ m τ τ' a_2 → motive_1 Γ ∅ m τ' τ a_3 → motive_2 Γ m Variance.invariant τ τ' (SubtypeMV.invariant a_2 a_3)

/-- The minor premise of the former rule `subtype`. -/
def SubtypeBlock.LegacyMinor.m42_subtype {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) (motive_3 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {τ τ' : Ty} (a_2 : SubtypeM a a_1 Γ Α SubtypeMode.regular τ τ') (a_3 : Forgettable a a_1 Γ Α inside τ'), motive_1 Γ Α SubtypeMode.regular τ τ' a_2 → motive_3 Γ Α inside τ' a_3 → motive_3 Γ Α inside τ (Forgettable.subtype a_2 a_3)

/-- The minor premise of the former rule `var`. -/
def SubtypeBlock.LegacyMinor.m43_var {a : DeclCtx} {a_1 : TyVarCtx} (motive_3 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {name : String} (a_2 : v = Ty.var name) (a_3 : TyVarForget a_1 name), motive_3 Γ Α inside v (Forgettable.var a_2 a_3)

/-- The minor premise of the former rule `box`. -/
def SubtypeBlock.LegacyMinor.m44_box {a : DeclCtx} {a_1 : TyVarCtx} (motive_3 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v τ : Ty} (a_2 : v = Ty.box τ) (a_3 : Forgettable a a_1 Γ Α true τ), motive_3 Γ Α true τ a_3 → motive_3 Γ Α inside v (Forgettable.box a_2 a_3)

/-- The minor premise of the former rule `tuple`. -/
def SubtypeBlock.LegacyMinor.m45_tuple {a : DeclCtx} {a_1 : TyVarCtx} (motive_3 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {τs : List Ty} (a_2 : v = Ty.tuple τs) (a_3 : ∀ (i : ℕ) (hi : i < List.length τs), Forgettable a a_1 Γ Α inside τs[i]), (∀ (i : ℕ) (hi : i < List.length τs), motive_3 Γ Α inside τs[i] (a_3 i hi)) → motive_3 Γ Α inside v (Forgettable.tuple a_2 a_3)

/-- The minor premise of the former rule `lit`. -/
def SubtypeBlock.LegacyMinor.m46_lit {a : DeclCtx} {a_1 : TyVarCtx} (motive_3 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {τ_lit : Literal.Ty} (a_2 : v = Ty.lit τ_lit), motive_3 Γ Α inside v (Forgettable.lit a_2)

/-- The minor premise of the former rule `mutBorrow`. -/
def SubtypeBlock.LegacyMinor.m47_mutBorrow {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) (motive_3 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {β : Option Lifetime} {τ_p τ_c : Ty} (a_2 : v = Ty.mutBorrow (β >>= fun a => pure (LftVar.free a)) τ_p τ_c) (a_3 : SubtypeM a a_1 (LftCtx.killOpt Γ β) ∅ SubtypeMode.regular τ_c τ_p) (a_4 : Forgettable a a_1 Γ (LftSet.filterLe Γ β Α) true τ_c), motive_1 (LftCtx.killOpt Γ β) ∅ SubtypeMode.regular τ_c τ_p a_3 → motive_3 Γ (LftSet.filterLe Γ β Α) true τ_c a_4 → motive_3 Γ Α inside v (Forgettable.mutBorrow a_2 a_3 a_4)

/-- The minor premise of the former rule `shrBorrow`. -/
def SubtypeBlock.LegacyMinor.m48_shrBorrow {a : DeclCtx} {a_1 : TyVarCtx} (motive_3 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {β : Option Lifetime} {τ : Ty} (a_2 : v = Ty.shrBorrow (β >>= fun a => pure (LftVar.free a)) τ), motive_3 Γ Α inside v (Forgettable.shrBorrow a_2)

/-- The minor premise of the former rule `mutLoan`. -/
def SubtypeBlock.LegacyMinor.m49_mutLoan {a : DeclCtx} {a_1 : TyVarCtx} (motive_3 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {β : Option Lifetime} {τ : Ty} (a_2 : v = Ty.mutLoan (β >>= fun a => pure (LftVar.free a)) τ) (a_3 : Forgettable a a_1 Γ Α inside τ) (a_4 : inside = true ∨ LftDead Γ β), motive_3 Γ Α inside τ a_3 → motive_3 Γ Α inside v (Forgettable.mutLoan a_2 a_3 a_4)

/-- The minor premise of the former rule `shrLoan`. -/
def SubtypeBlock.LegacyMinor.m50_shrLoan {a : DeclCtx} {a_1 : TyVarCtx} (motive_3 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {β : Option Lifetime} {τ : Ty} (a_2 : v = Ty.shrLoan (β >>= fun a => pure (LftVar.free a)) τ) (a_3 : Forgettable a a_1 Γ (insert β Α) inside τ) (a_4 : inside = true ∨ LftDead Γ β ∨ ∃ γ ∈ Α, LftLe Γ β γ), motive_3 Γ (insert β Α) inside τ a_3 → motive_3 Γ Α inside v (Forgettable.shrLoanOld a_2 a_3 a_4)

/-- The minor premise of the former rule `resBorrow`. -/
def SubtypeBlock.LegacyMinor.m51_resBorrow {a : DeclCtx} {a_1 : TyVarCtx} (motive_3 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {α β : Option Lifetime} {τ_p τ_f : Ty} (a_2 : v = Ty.resBorrow (α >>= fun a => pure (LftVar.free a)) τ_p (β >>= fun a => pure (LftVar.free a)) τ_f) (a_3 : Forgettable a a_1 Γ Α inside (Ty.mutBorrow (β >>= fun a => pure (LftVar.free a)) τ_f τ_p)), motive_3 Γ Α inside (Ty.mutBorrow (β >>= fun a => pure (LftVar.free a)) τ_f τ_p) a_3 → motive_3 Γ Α inside v (Forgettable.resBorrow a_2 a_3)

/-- The minor premise of the former rule `resLoan`. -/
def SubtypeBlock.LegacyMinor.m52_resLoan {a : DeclCtx} {a_1 : TyVarCtx} (motive_3 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty} (a_2 : v = Ty.resLoan (α >>= fun a => pure (LftVar.free a)) τ_p τ_c (β >>= fun a => pure (LftVar.free a)) τ_f) (a_3 : Forgettable a a_1 Γ Α inside (Ty.mutBorrow (α >>= fun a => pure (LftVar.free a)) τ_p τ_c)) (a_4 : Forgettable a a_1 Γ Α inside (Ty.mutLoan (β >>= fun a => pure (LftVar.free a)) τ_f)), motive_3 Γ Α inside (Ty.mutBorrow (α >>= fun a => pure (LftVar.free a)) τ_p τ_c) a_3 → motive_3 Γ Α inside (Ty.mutLoan (β >>= fun a => pure (LftVar.free a)) τ_f) a_4 → motive_3 Γ Α inside v (Forgettable.resLoan a_2 a_3 a_4)

/-- The minor premise of the former rule `adt`. -/
def SubtypeBlock.LegacyMinor.m53_adt {a : DeclCtx} {a_1 : TyVarCtx} (motive_3 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Ty} (a_2 : v = Ty.adt T (List.map LftVar.ofOpt αs) τs) (a_3 : DeclCtx.HasTypeDecl a T T_d) (hlenα : List.length (TypeDecl.lifetimes T_d) = List.length αs) (hlenτ : List.length (TypeDecl.typeVars T_d) = List.length τs) (a_4 : AdtLftForgettable a Γ T αs) (a_5 : ∀ (j : ℕ) (hj : j < List.length τs), TypeDecl.varIsForget T_d j = true → Forgettable a a_1 Γ ∅ false τs[j]), (∀ (j : ℕ) (hj : j < List.length τs) (a : TypeDecl.varIsForget T_d j = true), motive_3 Γ ∅ false τs[j] (a_5 j hj a)) → motive_3 Γ Α inside v (Forgettable.adt a_2 a_3 hlenα hlenτ a_4 a_5)

/-- The minor premise of the former rule `cons`. -/
def SubtypeBlock.LegacyMinor.m54_cons {a : DeclCtx} {a_1 : TyVarCtx} (motive_3 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {T : String} {T_d : TypeDecl} {n : ℕ} {τs υs : List Ty} (a_2 : v = Ty.cons T n τs υs) (a_3 : DeclCtx.HasTypeDecl a T T_d) (hlenτ : List.length (TypeDecl.typeVars T_d) = List.length τs) (hn : n < List.length (TypeDecl.constructors T_d)) (hlenυ : List.length υs = List.length (Constructor.fields (TypeDecl.ctor T_d n))) (a_4 : ∀ (k : ℕ) (hk : k < List.length υs), Forgettable a a_1 Γ Α inside υs[k]), (∀ (k : ℕ) (hk : k < List.length υs), motive_3 Γ Α inside υs[k] (a_4 k hk)) → motive_3 Γ Α inside v (Forgettable.cons a_2 a_3 hlenτ hn hlenυ a_4)

/-- The minor premise of the former rule `struct`. -/
def SubtypeBlock.LegacyMinor.m55_struct {a : DeclCtx} {a_1 : TyVarCtx} (motive_3 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs τf : List Ty} (a_2 : v = Ty.adt T (List.map LftVar.ofOpt αs) τs) (a_3 : DeclCtx.HasTypeDecl a T T_d) (hlenα : List.length (TypeDecl.lifetimes T_d) = List.length αs) (hlenτ : List.length (TypeDecl.typeVars T_d) = List.length τs) (a_4 : List.length (TypeDecl.constructors T_d) = 1) (a_5 : TypeDecl.fieldTypes T_d 0 αs τs = τf) (a_6 : ∀ (k : ℕ) (hk : k < List.length τf), Forgettable a a_1 Γ Α inside τf[k]), (∀ (k : ℕ) (hk : k < List.length τf), motive_3 Γ Α inside τf[k] (a_6 k hk)) → ∀ (hex : T_d.ctorExists 0 = []), motive_3 Γ Α inside v (Forgettable.structOld a_2 a_3 hlenα hlenτ a_4 a_5 a_6 hex)

/-- The minor premise of the former rule `bot`. -/
def SubtypeBlock.LegacyMinor.m56_bot {a : DeclCtx} {a_1 : TyVarCtx} (motive_3 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v τ : Ty} (a_2 : v = Ty.bot τ), motive_3 Γ Α inside v (Forgettable.bot a_2)

/-- The minor premise of the former rule `fnPtr`. -/
def SubtypeBlock.LegacyMinor.m57_fnPtr {a : DeclCtx} {a_1 : TyVarCtx} (motive_3 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {n : ℕ} {C : List LftVarConstraint} {τs : List Ty} {τ : Ty} (a_2 : v = Ty.fnPtr n C τs τ), motive_3 Γ Α inside v (Forgettable.fnPtr a_2)

/-- The minor premise of the former rule `symbolic`. -/
def SubtypeBlock.LegacyMinor.m58_symbolic {a : DeclCtx} {a_1 : TyVarCtx} (motive_3 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {s : SymbolicId} {τ_lit : Literal.Ty} (a_2 : v = Ty.symbolic s τ_lit), motive_3 Γ Α inside v (Forgettable.symbolic a_2)

/-- The minor premise of the former rule `ifThenElse`. -/
def SubtypeBlock.LegacyMinor.m59_ifThenElse {a : DeclCtx} {a_1 : TyVarCtx} (motive_3 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v τ₀ τ₁ : Ty} {s : SymbolicId} (a_2 : v = Ty.ifThenElse s τ₀ τ₁) (a_3 : Forgettable a a_1 Γ Α inside τ₀) (a_4 : Forgettable a a_1 Γ Α inside τ₁), motive_3 Γ Α inside τ₀ a_3 → motive_3 Γ Α inside τ₁ a_4 → motive_3 Γ Α inside v (Forgettable.ifThenElse a_2 a_3 a_4)

/-- The minor premise of the rule `variants`. -/
def SubtypeBlock.LegacyMinor.m60_variants {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 : (a_2 : LftCtx)
    → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty)
      → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl} {τs τs' :
      List Ty} {V V' : List (Option (List Ty))} {σ : Subst} (a_2 : v₀ = Ty.variants T τs V)
        (a_3 : v₁ = Ty.variants T τs' V') (a_4 : DeclCtx.HasTypeDecl a T T_d)
          (hlenτ : τs.length = τs'.length) (a_5 : τs'.length = T_d.typeVars.length) (a_6 : ∀ (j : ℕ)
      (hj : j < τs.length), Compat a τs[j] τs'[j]) (a_7 : V.length = V'.length)
        (a_8 : V'.length = T_d.constructors.length) (a_9 : ∀
      (n : ℕ), Variants.lookup V n ≠ none → Variants.lookup V' n ≠ none) (a_10 : ∀ (n : ℕ)
      (υs υs' : List Ty), Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs' →
        υs.length = υs'.length) (a_11 : ∀ (n : ℕ) (υs υs' : List Ty),
      Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs' → ∀ (k : ℕ)
        (hk : k < υs.length) (hk' : k < υs'.length), SubtypeM a a_1 Γ Α m υs[k] υs'[k])
          (a_12 : σ = T_d.substParams T_d.emptyLftArgs τs') (a_13 : ∀ (n : ℕ) (υs' : List Ty),
      Variants.lookup V n = none ∧ Variants.lookup V' n = some υs' → υs'.length =
        (T_d.ctor n).fields.length) (a_14 : ∀ (n : ℕ) (υs' : List Ty),
      Variants.lookup V n = none ∧ Variants.lookup V' n = some υs' → ∀ (k : ℕ) (hk : k < υs'.length)
        (hk' : k < (T_d.ctor n).fields.length), Compat a (Ty.subst σ (T_d.ctor n).fields[k])
          υs'[k]), (∀ (n : ℕ) (υs υs' : List Ty)
      (h : Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs') (k : ℕ)
        (hk : k < υs.length) (hk' : k < υs'.length), motive_1 Γ Α m υs[k] υs'[k]
          (a_11 n υs υs' h k hk hk')) → motive_1 Γ Α m v₀ v₁
            (SubtypeM.variants a_2 a_3 a_4 hlenτ a_5 a_6 a_7 a_8 a_9 a_10 a_11 a_12 a_13 a_14)

/-- The minor premise of the rule `consVariants`. -/
def SubtypeBlock.LegacyMinor.m61_consVariants {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 :
    (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty)
      → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl} {n : ℕ}
      {τs υs : List Ty} {V : List (Option (List Ty))} (a_2 : v₀ = Ty.cons T n τs υs)
        (a_3 : v₁ = Ty.variants T τs V) (a_4 : DeclCtx.HasTypeDecl a T T_d)
          (a_5 : V.length = T_d.constructors.length) (a_6 : Variants.lookup V n = some υs) (a_7 : ∀
      (n' : ℕ), n' ≠ n → Variants.lookup V n' = none), motive_1 Γ Α m v₀ v₁
        (SubtypeM.consVariants a_2 a_3 a_4 a_5 a_6 a_7)

/-- The minor premise of the rule `variantsCons`. -/
def SubtypeBlock.LegacyMinor.m64_variantsCons {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 :
    (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty)
      → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl} {n : ℕ}
      {τs τs' υs υs' : List Ty} {V : List (Option (List Ty))} (a_2 : v₀ = Ty.variants T τs V)
        (a_3 : v₁ = Ty.cons T n τs' υs') (hT : DeclCtx.HasTypeDecl a T T_d)
          (hV : V.length = T_d.constructors.length) (hlenτ : τs.length = τs'.length) (a_4 : ∀
      (j : ℕ) (hj : j < τs.length), Compat a τs[j] τs'[j]) (a_5 : Variants.lookup V n = some υs)
        (a_6 : ∀ (n' : ℕ), n' ≠ n → Variants.lookup V n' = none) (hlenυ : υs.length = υs'.length)
          (a_7 : ∀ (k : ℕ) (hk : k < υs.length), SubtypeM a a_1 Γ Α m υs[k] υs'[k]), (∀ (k : ℕ)
      (hk : k < υs.length), motive_1 Γ Α m υs[k] υs'[k] (a_7 k hk)) → motive_1 Γ Α m v₀ v₁
        (SubtypeM.variantsCons a_2 a_3 hT hV hlenτ a_4 a_5 a_6 hlenυ a_7)

/-- The minor premise of the rule `variantsAdt`. -/
def SubtypeBlock.LegacyMinor.m62_variantsAdt {a : DeclCtx} {a_1 : TyVarCtx} (motive_1 :
    (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty)
      → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl} {αs' :
      List (Option Lifetime)} {τs τs' : List Ty} {V : List (Option (List Ty))} {σ : Subst}
        (a_2 : v₀ = Ty.variants T τs V) (a_3 : v₁ = Ty.adt T (List.map LftVar.ofOpt αs') τs')
          (a_4 : DeclCtx.HasTypeDecl a T T_d) (a_5 : αs'.length = T_d.lifetimes.length)
            (hlenτ : τs.length = τs'.length) (a_6 : τs'.length = T_d.typeVars.length) (a_7 : ∀
      (j : ℕ) (hj : j < τs.length), Compat a τs[j] τs'[j])
        (a_8 : V.length = T_d.constructors.length)
          (hex : ∀ (n : ℕ) (υs : List Ty), Variants.lookup V n = some υs → T_d.ctorExists n = [])
          (a_9 : σ = T_d.substParams αs' τs') (a_10 : ∀ (n : ℕ) (υs : List Ty),
      Variants.lookup V n = some υs → υs.length = (T_d.ctor n).fields.length) (a_11 : ∀ (n : ℕ)
      (υs : List Ty), Variants.lookup V n = some υs → ∀ (k : ℕ) (hk : k < υs.length) (hk' : k <
      (T_d.ctor n).fields.length), SubtypeM a a_1 Γ Α m υs[k] (Ty.subst σ (T_d.ctor n).fields[k])),
        (∀ (n : ℕ) (υs : List Ty) (h : Variants.lookup V n = some υs) (k : ℕ) (hk : k < υs.length)
      (hk' : k < (T_d.ctor n).fields.length), motive_1 Γ Α m υs[k] (Ty.subst σ
      (T_d.ctor n).fields[k]) (a_11 n υs h k hk hk')) → motive_1 Γ Α m v₀ v₁
        (SubtypeM.variantsAdt a_2 a_3 a_4 a_5 hlenτ a_6 a_7 a_8 hex a_9 a_10 a_11)

/-- The minor premise of the rule `variants` (`Forgettable`). -/
def SubtypeBlock.LegacyMinor.m63_variants {a : DeclCtx} {a_1 : TyVarCtx} (motive_3 : (a_2 : LftCtx)
    → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) :
      Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {T : String} {T_d : TypeDecl} {τs : List Ty}
      {V : List (Option (List Ty))} (a_2 : v = Ty.variants T τs V)
        (a_3 : DeclCtx.HasTypeDecl a T T_d) (a_4 : T_d.typeVars.length = τs.length)
          (a_5 : V.length = T_d.constructors.length) (a_6 : ∀ (n : ℕ) (υs : List Ty),
      Variants.lookup V n = some υs → υs.length = (T_d.ctor n).fields.length) (a_7 : ∀ (n : ℕ)
      (υs : List Ty), Variants.lookup V n = some υs → ∀ (k : ℕ) (hk : k < υs.length),
        Forgettable a a_1 Γ Α inside υs[k]), (∀ (n : ℕ) (υs : List Ty)
      (h : Variants.lookup V n = some υs) (k : ℕ) (hk : k < υs.length), motive_3 Γ Α inside υs[k]
        (a_7 n υs h k hk)) → motive_3 Γ Α inside v (Forgettable.variants a_2 a_3 a_4 a_5 a_6 a_7)

theorem SubtypeBlock.recOldAux {a : DeclCtx} {a_1 : TyVarCtx} {motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop} {motive_2 : (a_2 : LftCtx) → (a_3 : SubtypeMode) → (a_4 : Variance) → (a_5 a_6 : Ty) → SubtypeMV a a_1 a_2 a_3 a_4 a_5 a_6 → Prop} {motive_3 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop}
    (o_refl : SubtypeBlock.LegacyMinor.m0_refl motive_1)
    (o_transRule : SubtypeBlock.LegacyMinor.m1_transRule motive_1)
    (o_literalValue : SubtypeBlock.LegacyMinor.m2_literalValue motive_1)
    (o_mutBorrow : SubtypeBlock.LegacyMinor.m3_mutBorrow motive_1)
    (o_shrBorrow : SubtypeBlock.LegacyMinor.m4_shrBorrow motive_1)
    (o_mutLoan : SubtypeBlock.LegacyMinor.m5_mutLoan motive_1)
    (o_shrLoan : SubtypeBlock.LegacyMinor.m6_shrLoan motive_1)
    (o_resBorrow : SubtypeBlock.LegacyMinor.m7_resBorrow motive_1)
    (o_resBorrowActivate : SubtypeBlock.LegacyMinor.m8_resBorrowActivate motive_1)
    (o_resBorrowRight : SubtypeBlock.LegacyMinor.m9_resBorrowRight motive_1)
    (o_resLoan : SubtypeBlock.LegacyMinor.m10_resLoan motive_1)
    (o_resLoanActivate : SubtypeBlock.LegacyMinor.m11_resLoanActivate motive_1 motive_3)
    (o_resLoanDeadRight : SubtypeBlock.LegacyMinor.m12_resLoanDeadRight motive_1)
    (o_shrLoanSubsumed : SubtypeBlock.LegacyMinor.m13_shrLoanSubsumed motive_1)
    (o_box : SubtypeBlock.LegacyMinor.m14_box motive_1)
    (o_tuple : SubtypeBlock.LegacyMinor.m15_tuple motive_1)
    (o_bot : SubtypeBlock.LegacyMinor.m16_bot motive_1 motive_3)
    (o_mutLoanDeadLeft : SubtypeBlock.LegacyMinor.m17_mutLoanDeadLeft motive_1)
    (o_shrLoanDeadLeft : SubtypeBlock.LegacyMinor.m18_shrLoanDeadLeft motive_1)
    (o_mutLoanRightForget : SubtypeBlock.LegacyMinor.m19_mutLoanRightForget motive_1 motive_3)
    (o_mutLoanRight : SubtypeBlock.LegacyMinor.m20_mutLoanRight motive_1)
    (o_shrLoanRight : SubtypeBlock.LegacyMinor.m21_shrLoanRight motive_1)
    (o_mutBorrowDeadRight : SubtypeBlock.LegacyMinor.m22_mutBorrowDeadRight motive_1 motive_3)
    (o_shrBorrowDeadRight : SubtypeBlock.LegacyMinor.m23_shrBorrowDeadRight motive_1 motive_3)
    (o_adt : SubtypeBlock.LegacyMinor.m24_adt motive_1 motive_2)
    (o_cons : SubtypeBlock.LegacyMinor.m25_cons motive_1)
    (o_consAdt : SubtypeBlock.LegacyMinor.m26_consAdt motive_1)
    (o_adtStruct : SubtypeBlock.LegacyMinor.m27_adtStruct motive_1)
    (o_fnPtr : SubtypeBlock.LegacyMinor.m28_fnPtr motive_1)
    (o_symbolicElim : SubtypeBlock.LegacyMinor.m29_symbolicElim motive_1)
    (o_symbolicSubtype : SubtypeBlock.LegacyMinor.m30_symbolicSubtype motive_1)
    (o_ifThenElse : SubtypeBlock.LegacyMinor.m31_ifThenElse motive_1)
    (o_variants : SubtypeBlock.LegacyMinor.m60_variants motive_1)
    (o_consVariants : SubtypeBlock.LegacyMinor.m61_consVariants motive_1)
    (o_variantsCons : SubtypeBlock.LegacyMinor.m64_variantsCons motive_1)
    (o_variantsAdt : SubtypeBlock.LegacyMinor.m62_variantsAdt motive_1)
    (o_sharedShrLoanLeft : SubtypeBlock.LegacyMinor.m32_sharedShrLoanLeft motive_1)
    (o_sharedBot : SubtypeBlock.LegacyMinor.m33_sharedBot motive_1)
    (o_sharedMutBorrowDeadRight : SubtypeBlock.LegacyMinor.m34_sharedMutBorrowDeadRight motive_1)
    (o_sharedShrBorrowDeadRight : SubtypeBlock.LegacyMinor.m35_sharedShrBorrowDeadRight motive_1)
    (o_sharedMutLoanRight : SubtypeBlock.LegacyMinor.m36_sharedMutLoanRight motive_1)
    (o_sharedResLoan : SubtypeBlock.LegacyMinor.m37_sharedResLoan motive_1)
    (o_sharedResLoanActivate : SubtypeBlock.LegacyMinor.m38_sharedResLoanActivate motive_1)
    (o_covariant : SubtypeBlock.LegacyMinor.m39_covariant motive_1 motive_2)
    (o_contravariant : SubtypeBlock.LegacyMinor.m40_contravariant motive_1 motive_2)
    (o_invariant : SubtypeBlock.LegacyMinor.m41_invariant motive_1 motive_2)
    (of_subtype : SubtypeBlock.LegacyMinor.m42_subtype motive_1 motive_3)
    (of_var : SubtypeBlock.LegacyMinor.m43_var motive_3)
    (of_box : SubtypeBlock.LegacyMinor.m44_box motive_3)
    (of_tuple : SubtypeBlock.LegacyMinor.m45_tuple motive_3)
    (of_lit : SubtypeBlock.LegacyMinor.m46_lit motive_3)
    (of_mutBorrow : SubtypeBlock.LegacyMinor.m47_mutBorrow motive_1 motive_3)
    (of_shrBorrow : SubtypeBlock.LegacyMinor.m48_shrBorrow motive_3)
    (of_mutLoan : SubtypeBlock.LegacyMinor.m49_mutLoan motive_3)
    (of_shrLoan : SubtypeBlock.LegacyMinor.m50_shrLoan motive_3)
    (of_resBorrow : SubtypeBlock.LegacyMinor.m51_resBorrow motive_3)
    (of_resLoan : SubtypeBlock.LegacyMinor.m52_resLoan motive_3)
    (of_adt : SubtypeBlock.LegacyMinor.m53_adt motive_3)
    (of_cons : SubtypeBlock.LegacyMinor.m54_cons motive_3)
    (of_struct : SubtypeBlock.LegacyMinor.m55_struct motive_3)
    (of_bot : SubtypeBlock.LegacyMinor.m56_bot motive_3)
    (of_fnPtr : SubtypeBlock.LegacyMinor.m57_fnPtr motive_3)
    (of_symbolic : SubtypeBlock.LegacyMinor.m58_symbolic motive_3)
    (of_ifThenElse : SubtypeBlock.LegacyMinor.m59_ifThenElse motive_3)
    (of_variants : SubtypeBlock.LegacyMinor.m63_variants motive_3)
    : (∀ {a_2 : LftCtx} {a_3 : LftSet} {a_4 : SubtypeMode} {a_5 a_6 : Ty} (t : SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6), motive_1 a_2 a_3 a_4 a_5 a_6 t) ∧
      (∀ {a_2 : LftCtx} {a_3 : SubtypeMode} {a_4 : Variance} {a_5 a_6 : Ty} (t : SubtypeMV a a_1 a_2 a_3 a_4 a_5 a_6), motive_2 a_2 a_3 a_4 a_5 a_6 t) ∧
      (∀ {a_2 : LftCtx} {a_3 : LftSet} {a_4 : Bool} {a_5 : Ty} (t : Forgettable a a_1 a_2 a_3 a_4 a_5), motive_3 a_2 a_3 a_4 a_5 t) := by
  refine (fun n_refl n_transRule n_literalValue n_mutBorrow n_shrBorrow n_resBorrow
      n_resBorrowActivate n_resBorrowRight n_mutLoan n_shrLoan n_shrLoanSubsumed n_resLoan
        n_resLoanActivate n_resLoanDeadRight n_box n_bot n_mutBorrowDeadRight n_shrBorrowDeadRight
          n_mutLoanDeadLeft n_mutLoanRightForget n_mutLoanRight n_shrLoanDeadLeft n_shrLoanRight
            n_tuple n_adt n_cons n_consAdt n_adtStruct n_fnPtr n_symbolicElim n_symbolicSubtype
              n_ifThenElse n_variants n_consVariants n_variantsCons n_variantsAdt n_sharedBot
                n_sharedMutBorrowDeadRight n_sharedShrBorrowDeadRight n_sharedMutLoanRight
                  n_sharedShrLoanLeft n_sharedResLoan n_sharedResLoanActivate n_covariant
                    n_contravariant n_invariant nf_subtype nf_var nf_box nf_lit nf_bot nf_fnPtr
                      nf_tuple nf_mutBorrow nf_shrBorrow nf_resBorrow nf_mutLoan nf_shrLoan
                        nf_resLoan nf_adt nf_cons nf_struct nf_symbolic nf_ifThenElse nf_variants =>
    ⟨fun t => SubtypeM.rec (motive_1 := motive_1) (motive_2 := motive_2)
      (motive_3 := motive_3) n_refl n_transRule n_literalValue n_mutBorrow n_shrBorrow n_resBorrow
          n_resBorrowActivate n_resBorrowRight n_mutLoan n_shrLoan n_shrLoanSubsumed n_resLoan
            n_resLoanActivate n_resLoanDeadRight n_box n_bot n_mutBorrowDeadRight
              n_shrBorrowDeadRight n_mutLoanDeadLeft n_mutLoanRightForget n_mutLoanRight
                n_shrLoanDeadLeft n_shrLoanRight n_tuple n_adt n_cons n_consAdt n_adtStruct n_fnPtr
                  n_symbolicElim n_symbolicSubtype n_ifThenElse n_variants n_consVariants
                    n_variantsCons n_variantsAdt n_sharedBot n_sharedMutBorrowDeadRight
                      n_sharedShrBorrowDeadRight n_sharedMutLoanRight n_sharedShrLoanLeft
                        n_sharedResLoan n_sharedResLoanActivate n_covariant n_contravariant
                          n_invariant nf_subtype nf_var nf_box nf_lit nf_bot nf_fnPtr nf_tuple
                            nf_mutBorrow nf_shrBorrow nf_resBorrow nf_mutLoan nf_shrLoan nf_resLoan
                              nf_adt nf_cons nf_struct nf_symbolic nf_ifThenElse nf_variants t,
    fun t => SubtypeMV.rec (motive_1 := motive_1) (motive_2 := motive_2)
      (motive_3 := motive_3) n_refl n_transRule n_literalValue n_mutBorrow n_shrBorrow n_resBorrow
          n_resBorrowActivate n_resBorrowRight n_mutLoan n_shrLoan n_shrLoanSubsumed n_resLoan
            n_resLoanActivate n_resLoanDeadRight n_box n_bot n_mutBorrowDeadRight
              n_shrBorrowDeadRight n_mutLoanDeadLeft n_mutLoanRightForget n_mutLoanRight
                n_shrLoanDeadLeft n_shrLoanRight n_tuple n_adt n_cons n_consAdt n_adtStruct n_fnPtr
                  n_symbolicElim n_symbolicSubtype n_ifThenElse n_variants n_consVariants
                    n_variantsCons n_variantsAdt n_sharedBot n_sharedMutBorrowDeadRight
                      n_sharedShrBorrowDeadRight n_sharedMutLoanRight n_sharedShrLoanLeft
                        n_sharedResLoan n_sharedResLoanActivate n_covariant n_contravariant
                          n_invariant nf_subtype nf_var nf_box nf_lit nf_bot nf_fnPtr nf_tuple
                            nf_mutBorrow nf_shrBorrow nf_resBorrow nf_mutLoan nf_shrLoan nf_resLoan
                              nf_adt nf_cons nf_struct nf_symbolic nf_ifThenElse nf_variants t,
    fun t => Forgettable.rec (motive_1 := motive_1) (motive_2 := motive_2)
      (motive_3 := motive_3) n_refl n_transRule n_literalValue n_mutBorrow n_shrBorrow n_resBorrow
          n_resBorrowActivate n_resBorrowRight n_mutLoan n_shrLoan n_shrLoanSubsumed n_resLoan
            n_resLoanActivate n_resLoanDeadRight n_box n_bot n_mutBorrowDeadRight
              n_shrBorrowDeadRight n_mutLoanDeadLeft n_mutLoanRightForget n_mutLoanRight
                n_shrLoanDeadLeft n_shrLoanRight n_tuple n_adt n_cons n_consAdt n_adtStruct n_fnPtr
                  n_symbolicElim n_symbolicSubtype n_ifThenElse n_variants n_consVariants
                    n_variantsCons n_variantsAdt n_sharedBot n_sharedMutBorrowDeadRight
                      n_sharedShrBorrowDeadRight n_sharedMutLoanRight n_sharedShrLoanLeft
                        n_sharedResLoan n_sharedResLoanActivate n_covariant n_contravariant
                          n_invariant nf_subtype nf_var nf_box nf_lit nf_bot nf_fnPtr nf_tuple
                            nf_mutBorrow nf_shrBorrow nf_resBorrow nf_mutLoan nf_shrLoan nf_resLoan
                              nf_adt nf_cons nf_struct nf_symbolic nf_ifThenElse nf_variants t⟩)
                                ?n_refl ?n_transRule ?n_literalValue ?n_mutBorrow ?n_shrBorrow
                                  ?n_resBorrow ?n_resBorrowActivate ?n_resBorrowRight ?n_mutLoan
                                    ?n_shrLoan ?n_shrLoanSubsumed ?n_resLoan ?n_resLoanActivate
                                      ?n_resLoanDeadRight ?n_box ?n_bot ?n_mutBorrowDeadRight
                                        ?n_shrBorrowDeadRight ?n_mutLoanDeadLeft
                                          ?n_mutLoanRightForget ?n_mutLoanRight ?n_shrLoanDeadLeft
                                            ?n_shrLoanRight ?n_tuple ?n_adt ?n_cons ?n_consAdt
                                              ?n_adtStruct ?n_fnPtr ?n_symbolicElim
                                                ?n_symbolicSubtype ?n_ifThenElse ?n_variants
                                                  ?n_consVariants ?n_variantsCons ?n_variantsAdt
                                                    ?n_sharedBot ?n_sharedMutBorrowDeadRight
                                                      ?n_sharedShrBorrowDeadRight
                                                        ?n_sharedMutLoanRight ?n_sharedShrLoanLeft
                                                          ?n_sharedResLoan ?n_sharedResLoanActivate
                                                            ?n_covariant ?n_contravariant
                                                              ?n_invariant ?nf_subtype ?nf_var
                                                                ?nf_box ?nf_lit ?nf_bot ?nf_fnPtr
                                                                  ?nf_tuple ?nf_mutBorrow
                                                                    ?nf_shrBorrow ?nf_resBorrow
                                                                      ?nf_mutLoan ?nf_shrLoan
                                                                        ?nf_resLoan ?nf_adt ?nf_cons
                                                                          ?nf_struct ?nf_symbolic
                                                                            ?nf_ifThenElse
                                                                              ?nf_variants
  case n_refl =>
    intro Γ Α m τ
    exact o_refl rfl
  case n_transRule =>
    exact o_transRule
  case n_literalValue =>
    exact o_literalValue
  case n_mutBorrow =>
    exact o_mutBorrow
  case n_shrBorrow =>
    exact o_shrBorrow
  case n_resBorrow =>
    exact o_resBorrow
  case n_resBorrowActivate =>
    exact o_resBorrowActivate
  case n_resBorrowRight =>
    exact o_resBorrowRight
  case n_mutLoan =>
    exact o_mutLoan
  case n_shrLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hle h ih
    have key : ∀ (A B : LftSet) (e : A = B) (h : SubtypeM a a_1 Γ A m τ τ'),
        motive_1 Γ A m τ τ' h → motive_1 Γ B m τ τ' (e ▸ h) := by
      intro A B e h ih
      subst e
      exact ih
    exact o_shrLoan he₀ he₁ hle _ (key _ _ (LftSet.union_singleton_eq_insert Α β) h ih)
  case n_shrLoanSubsumed =>
    intro Γ Α m v₀ α β τ τ' he₀ hm hβ hle h ih
    exact o_shrLoanSubsumed he₀ rfl hm hβ hle h ih
  case n_resLoan =>
    exact o_resLoan
  case n_resLoanActivate =>
    exact o_resLoanActivate
  case n_resLoanDeadRight =>
    exact o_resLoanDeadRight
  case n_box =>
    exact o_box
  case n_bot =>
    intro Γ Α m v₁ τ τ_b he₁ hf hc hfn ihf
    exact o_bot rfl he₁ hf hc hfn ihf
  case n_mutBorrowDeadRight =>
    intro Γ Α m v₁ α τ₀ τ_p τ_c he₁ hm hd hf hc hc' ihf
    exact o_mutBorrowDeadRight rfl he₁ hm hd hf hc hc' ihf
  case n_shrBorrowDeadRight =>
    intro Γ Α m v₁ α τ₀ τ he₁ hm hd hf hc' ihf
    exact o_shrBorrowDeadRight rfl he₁ hm hd hf hc' ihf
  case n_mutLoanDeadLeft =>
    intro Γ Α m v₀ α τ τ' he₀ hm hd h ih
    exact o_mutLoanDeadLeft he₀ rfl hm hd h ih
  case n_mutLoanRightForget =>
    intro Γ Α m v₁ α τ τ' he₁ hm h hf ih ihf
    exact o_mutLoanRightForget rfl he₁ hm h hf ih ihf
  case n_mutLoanRight =>
    intro Γ Α m v₁ α τ τ' he₁ h ih
    exact o_mutLoanRight rfl he₁ h ih
  case n_shrLoanDeadLeft =>
    intro Γ Α m v₀ α τ τ' he₀ hm hd h ih
    exact o_shrLoanDeadLeft he₀ rfl hm hd h ih
  case n_shrLoanRight =>
    intro Γ Α m v₁ α τ τ' he₁ h ih
    have key : ∀ (A B : LftSet) (e : A = B) (h : SubtypeM a a_1 Γ A m τ τ'),
        motive_1 Γ A m τ τ' h → motive_1 Γ B m τ τ' (e ▸ h) := by
      intro A B e h ih
      subst e
      exact ih
    exact o_shrLoanRight rfl he₁ _ (key _ _ (LftSet.union_singleton_eq_insert Α α) h ih)
  case n_tuple =>
    exact o_tuple
  case n_adt =>
    intro Γ Α m v₀ v₁ T T_d αs αs' τs τs' he₀ he₁ hT hlenα hlenτ hα hτ ihτ
    exact o_adt he₀ he₁ hT hlenα hα hlenτ hτ ihτ
  case n_cons =>
    exact o_cons
  case n_consAdt =>
    intro Γ Α m v₀ v₁ T T_d n αs' τs τs' υs σ he₀ he₁ hT hα hlenτ harity hτs hn hex hσ hlenυ hυs ihυs
    subst hσ
    have hlenυ' : υs.length = (T_d.fieldTypes n αs' τs').length := by
      rw [TypeDecl.length_fieldTypes]
      exact hlenυ
    have hget : ∀ k (hk : k < υs.length), (T_d.fieldTypes n αs' τs')[k]'(hlenυ' ▸ hk) =
        Ty.subst (T_d.substParams αs' τs') ((T_d.ctor n).fields[k]'(hlenυ ▸ hk)) := by
      intro k hk
      simp [TypeDecl.fieldTypes, Constructor.types]
    have hυs' : ∀ k (hk : k < υs.length),
        SubtypeM a a_1 Γ Α m υs[k] (T_d.fieldTypes n αs' τs')[k] := by
      intro k hk
      rw [hget k hk]
      exact hυs k hk
    have ihυs' : ∀ k (hk : k < υs.length),
        motive_1 Γ Α m υs[k] (T_d.fieldTypes n αs' τs')[k] (hυs' k hk) := by
      intro k hk
      have key : ∀ (x y : Ty) (e : y = x) (p : SubtypeM a a_1 Γ Α m υs[k] x)
          (q : SubtypeM a a_1 Γ Α m υs[k] y), motive_1 Γ Α m υs[k] x p →
          motive_1 Γ Α m υs[k] y q := by
        intro x y e p q h
        subst e
        exact h
      exact key _ _ (hget k hk) _ _ (ihυs k hk)
    exact o_consAdt he₀ he₁ hT hα hlenτ hτs hn rfl hlenυ' hυs' ihυs' harity hex
  case n_adtStruct =>
    intro Γ Α m v₀ v₁ T T_d αs τs τs' υs σ he₀ he₁ hT hα h1 hex hlenτ harity hτs hσ hlenυ hυs ihυs
    subst hσ
    have hlenυ' : (T_d.fieldTypes 0 αs τs).length = υs.length := by
      rw [TypeDecl.length_fieldTypes]
      exact hlenυ.symm
    have hget : ∀ k (hk : k < (T_d.fieldTypes 0 αs τs).length), (T_d.fieldTypes 0 αs τs)[k] =
        Ty.subst (T_d.substParams αs τs)
          ((T_d.ctor 0).fields[k]'(by rw [TypeDecl.length_fieldTypes] at hk; exact hk)) := by
      intro k hk
      simp [TypeDecl.fieldTypes, Constructor.types]
    have hυs' : ∀ k (hk : k < (T_d.fieldTypes 0 αs τs).length),
        SubtypeM a a_1 Γ Α m (T_d.fieldTypes 0 αs τs)[k] υs[k] := by
      intro k hk
      rw [hget k hk]
      exact hυs k (by omega)
    have ihυs' : ∀ k (hk : k < (T_d.fieldTypes 0 αs τs).length),
        motive_1 Γ Α m (T_d.fieldTypes 0 αs τs)[k] υs[k] (hυs' k hk) := by
      intro k hk
      have key : ∀ (x y : Ty) (e : y = x) (p : SubtypeM a a_1 Γ Α m x υs[k])
          (q : SubtypeM a a_1 Γ Α m y υs[k]), motive_1 Γ Α m x υs[k] p →
          motive_1 Γ Α m y υs[k] q := by
        intro x y e p q h
        subst e
        exact h
      exact key _ _ (hget k hk) _ _ (ihυs k (by omega))
    exact o_adtStruct he₀ he₁ hT hα h1 hlenτ hτs rfl hlenυ' hυs' ihυs' harity hex
  case n_fnPtr =>
    intro Γ Γ' Γ'' Γ''' Α m τ_fn τ'_fn γ δ n n' C C' C_o C'_o τs τs' τ τ' βs ιs hγ hΓ' hrd hrd'
      hlen hfr hC'o hΓ'' hδ hΓ''' hι hιl hCo hsat hτs hτ ihτs ihτ
    have hC' : LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0 C') := by
      rw [hC'o]; exact LftOptConstraint.closed_map_toVar _
    have hC : LftVarConstraint.Closed (LftVarConstraint.open (ιs.map some) 0 C) := by
      rw [hCo]; exact LftOptConstraint.closed_map_toVar _
    have hf' : LftVarConstraint.openFree (βs.map some) C' = C'_o := by
      rw [LftVarConstraint.openFree, hC'o, LftOptConstraint.map_toVar_toFree]
    have hf : LftVarConstraint.openFree (ιs.map some) C = C_o := by
      rw [LftVarConstraint.openFree, hCo, LftOptConstraint.map_toVar_toFree]
    have hιl' : ∀ ι ∈ ιs, LftLive Γ''' ι := by
      intro ι hmem
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      exact hιl i hi
    exact o_fnPtr hγ hΓ' hrd hrd' hlen hfr hC' (hf' ▸ hΓ'') hδ hΓ''' hι hιl' hC (hf ▸ hsat)
      hτs hτ ihτs ihτ
  case n_symbolicElim =>
    exact o_symbolicElim
  case n_symbolicSubtype =>
    exact o_symbolicSubtype
  case n_ifThenElse =>
    exact o_ifThenElse
  case n_variants =>
    exact o_variants
  case n_consVariants =>
    exact o_consVariants
  case n_variantsCons =>
    exact o_variantsCons
  case n_variantsAdt =>
    exact o_variantsAdt
  case n_sharedBot =>
    intro Γ Α m v₁ τ τ_p hm he₁ hc
    exact o_sharedBot hm rfl he₁ hc
  case n_sharedMutBorrowDeadRight =>
    intro Γ Α m v₁ α τ₀ τ_p τ_c hm he₁ hd hc
    exact o_sharedMutBorrowDeadRight hm rfl he₁ hd hc
  case n_sharedShrBorrowDeadRight =>
    intro Γ Α m v₁ α τ₀ τ hm he₁ hd hc
    exact o_sharedShrBorrowDeadRight hm rfl he₁ hd hc
  case n_sharedMutLoanRight =>
    intro Γ Α m v₁ α τ τ' hm he₁ h ih
    exact o_sharedMutLoanRight hm rfl he₁ h ih
  case n_sharedShrLoanLeft =>
    intro Γ Α m v₀ α τ τ' hm he₀ h ih
    exact o_sharedShrLoanLeft hm he₀ rfl h ih
  case n_sharedResLoan =>
    exact o_sharedResLoan
  case n_sharedResLoanActivate =>
    exact o_sharedResLoanActivate
  case n_covariant =>
    exact o_covariant
  case n_contravariant =>
    exact o_contravariant
  case n_invariant =>
    exact o_invariant
  case nf_subtype =>
    exact of_subtype
  case nf_var =>
    exact of_var
  case nf_box =>
    exact of_box
  case nf_lit =>
    exact of_lit
  case nf_bot =>
    exact of_bot
  case nf_fnPtr =>
    exact of_fnPtr
  case nf_tuple =>
    exact of_tuple
  case nf_mutBorrow =>
    exact of_mutBorrow
  case nf_shrBorrow =>
    exact of_shrBorrow
  case nf_resBorrow =>
    exact of_resBorrow
  case nf_mutLoan =>
    exact of_mutLoan
  case nf_shrLoan =>
    intro Γ Α inside v β τ he h hc ih
    have key : ∀ (A B : LftSet) (e : A = B) (h : Forgettable a a_1 Γ A inside τ),
        motive_3 Γ A inside τ h → motive_3 Γ B inside τ (e ▸ h) := by
      intro A B e h ih
      subst e
      exact ih
    exact of_shrLoan he _ hc (key _ _ (LftSet.union_singleton_eq_insert Α β) h ih)
  case nf_resLoan =>
    exact of_resLoan
  case nf_adt =>
    exact of_adt
  case nf_cons =>
    exact of_cons
  case nf_struct =>
    intro Γ Α inside v T T_d αs τs σ he hT hlenα hlenτ h1 hex hσ hk ihk
    subst hσ
    have hget : ∀ k (hk : k < (T_d.fieldTypes 0 αs τs).length), (T_d.fieldTypes 0 αs τs)[k] =
        Ty.subst (T_d.substParams αs τs)
          ((T_d.ctor 0).fields[k]'(by rw [TypeDecl.length_fieldTypes] at hk; exact hk)) := by
      intro k hk
      simp [TypeDecl.fieldTypes, Constructor.types]
    have hlen : ∀ k, k < (T_d.fieldTypes 0 αs τs).length → k < (T_d.ctor 0).fields.length := by
      intro k hk
      rw [TypeDecl.length_fieldTypes] at hk
      exact hk
    have hk' : ∀ k (hk : k < (T_d.fieldTypes 0 αs τs).length),
        Forgettable a a_1 Γ Α inside (T_d.fieldTypes 0 αs τs)[k] := by
      intro k hk₀
      rw [hget k hk₀]
      exact hk k (hlen k hk₀)
    have ihk' : ∀ k (hk : k < (T_d.fieldTypes 0 αs τs).length),
        motive_3 Γ Α inside (T_d.fieldTypes 0 αs τs)[k] (hk' k hk) := by
      intro k hk₀
      have key : ∀ (x y : Ty) (e : y = x) (p : Forgettable a a_1 Γ Α inside x)
          (q : Forgettable a a_1 Γ Α inside y), motive_3 Γ Α inside x p →
          motive_3 Γ Α inside y q := by
        intro x y e p q h
        subst e
        exact h
      exact key _ _ (hget k hk₀) _ _ (ihk k (hlen k hk₀))
    exact of_struct he hT hlenα hlenτ h1 rfl hk' ihk' hex
  case nf_symbolic =>
    exact of_symbolic
  case nf_ifThenElse =>
    exact of_ifThenElse
  case nf_variants =>
    exact of_variants

theorem SubtypeM.recOldRaw {a : DeclCtx} {a_1 : TyVarCtx} {motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop} {motive_2 : (a_2 : LftCtx) → (a_3 : SubtypeMode) → (a_4 : Variance) → (a_5 a_6 : Ty) → SubtypeMV a a_1 a_2 a_3 a_4 a_5 a_6 → Prop} {motive_3 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop} :
    (refl : SubtypeBlock.LegacyMinor.m0_refl motive_1) →
    (transRule : SubtypeBlock.LegacyMinor.m1_transRule motive_1) →
    (literalValue : SubtypeBlock.LegacyMinor.m2_literalValue motive_1) →
    (mutBorrow : SubtypeBlock.LegacyMinor.m3_mutBorrow motive_1) →
    (shrBorrow : SubtypeBlock.LegacyMinor.m4_shrBorrow motive_1) →
    (mutLoan : SubtypeBlock.LegacyMinor.m5_mutLoan motive_1) →
    (shrLoan : SubtypeBlock.LegacyMinor.m6_shrLoan motive_1) →
    (resBorrow : SubtypeBlock.LegacyMinor.m7_resBorrow motive_1) →
    (resBorrowActivate : SubtypeBlock.LegacyMinor.m8_resBorrowActivate motive_1) →
    (resBorrowRight : SubtypeBlock.LegacyMinor.m9_resBorrowRight motive_1) →
    (resLoan : SubtypeBlock.LegacyMinor.m10_resLoan motive_1) →
    (resLoanActivate : SubtypeBlock.LegacyMinor.m11_resLoanActivate motive_1 motive_3) →
    (resLoanDeadRight : SubtypeBlock.LegacyMinor.m12_resLoanDeadRight motive_1) →
    (shrLoanSubsumed : SubtypeBlock.LegacyMinor.m13_shrLoanSubsumed motive_1) →
    (box : SubtypeBlock.LegacyMinor.m14_box motive_1) →
    (tuple : SubtypeBlock.LegacyMinor.m15_tuple motive_1) →
    (bot : SubtypeBlock.LegacyMinor.m16_bot motive_1 motive_3) →
    (mutLoanDeadLeft : SubtypeBlock.LegacyMinor.m17_mutLoanDeadLeft motive_1) →
    (shrLoanDeadLeft : SubtypeBlock.LegacyMinor.m18_shrLoanDeadLeft motive_1) →
    (mutLoanRightForget : SubtypeBlock.LegacyMinor.m19_mutLoanRightForget motive_1 motive_3) →
    (mutLoanRight : SubtypeBlock.LegacyMinor.m20_mutLoanRight motive_1) →
    (shrLoanRight : SubtypeBlock.LegacyMinor.m21_shrLoanRight motive_1) →
    (mutBorrowDeadRight : SubtypeBlock.LegacyMinor.m22_mutBorrowDeadRight motive_1 motive_3) →
    (shrBorrowDeadRight : SubtypeBlock.LegacyMinor.m23_shrBorrowDeadRight motive_1 motive_3) →
    (adt : SubtypeBlock.LegacyMinor.m24_adt motive_1 motive_2) →
    (cons : SubtypeBlock.LegacyMinor.m25_cons motive_1) →
    (consAdt : SubtypeBlock.LegacyMinor.m26_consAdt motive_1) →
    (adtStruct : SubtypeBlock.LegacyMinor.m27_adtStruct motive_1) →
    (fnPtr : SubtypeBlock.LegacyMinor.m28_fnPtr motive_1) →
    (symbolicElim : SubtypeBlock.LegacyMinor.m29_symbolicElim motive_1) →
    (symbolicSubtype : SubtypeBlock.LegacyMinor.m30_symbolicSubtype motive_1) →
    (ifThenElse : SubtypeBlock.LegacyMinor.m31_ifThenElse motive_1) →
    (variants : SubtypeBlock.LegacyMinor.m60_variants motive_1) →
    (consVariants : SubtypeBlock.LegacyMinor.m61_consVariants motive_1) →
    (variantsCons : SubtypeBlock.LegacyMinor.m64_variantsCons motive_1) →
    (variantsAdt : SubtypeBlock.LegacyMinor.m62_variantsAdt motive_1) →
    (sharedShrLoanLeft : SubtypeBlock.LegacyMinor.m32_sharedShrLoanLeft motive_1) →
    (sharedBot : SubtypeBlock.LegacyMinor.m33_sharedBot motive_1) →
    (sharedMutBorrowDeadRight : SubtypeBlock.LegacyMinor.m34_sharedMutBorrowDeadRight motive_1) →
    (sharedShrBorrowDeadRight : SubtypeBlock.LegacyMinor.m35_sharedShrBorrowDeadRight motive_1) →
    (sharedMutLoanRight : SubtypeBlock.LegacyMinor.m36_sharedMutLoanRight motive_1) →
    (sharedResLoan : SubtypeBlock.LegacyMinor.m37_sharedResLoan motive_1) →
    (sharedResLoanActivate : SubtypeBlock.LegacyMinor.m38_sharedResLoanActivate motive_1) →
    (covariant : SubtypeBlock.LegacyMinor.m39_covariant motive_1 motive_2) →
    (contravariant : SubtypeBlock.LegacyMinor.m40_contravariant motive_1 motive_2) →
    (invariant : SubtypeBlock.LegacyMinor.m41_invariant motive_1 motive_2) →
    (subtype : SubtypeBlock.LegacyMinor.m42_subtype motive_1 motive_3) →
    (var : SubtypeBlock.LegacyMinor.m43_var motive_3) →
    (box : SubtypeBlock.LegacyMinor.m44_box motive_3) →
    (tuple : SubtypeBlock.LegacyMinor.m45_tuple motive_3) →
    (lit : SubtypeBlock.LegacyMinor.m46_lit motive_3) →
    (mutBorrow : SubtypeBlock.LegacyMinor.m47_mutBorrow motive_1 motive_3) →
    (shrBorrow : SubtypeBlock.LegacyMinor.m48_shrBorrow motive_3) →
    (mutLoan : SubtypeBlock.LegacyMinor.m49_mutLoan motive_3) →
    (shrLoan : SubtypeBlock.LegacyMinor.m50_shrLoan motive_3) →
    (resBorrow : SubtypeBlock.LegacyMinor.m51_resBorrow motive_3) →
    (resLoan : SubtypeBlock.LegacyMinor.m52_resLoan motive_3) →
    (adt : SubtypeBlock.LegacyMinor.m53_adt motive_3) →
    (cons : SubtypeBlock.LegacyMinor.m54_cons motive_3) →
    (struct : SubtypeBlock.LegacyMinor.m55_struct motive_3) →
    (bot : SubtypeBlock.LegacyMinor.m56_bot motive_3) →
    (fnPtr : SubtypeBlock.LegacyMinor.m57_fnPtr motive_3) →
    (symbolic : SubtypeBlock.LegacyMinor.m58_symbolic motive_3) →
    (ifThenElse : SubtypeBlock.LegacyMinor.m59_ifThenElse motive_3) →
    (variants : SubtypeBlock.LegacyMinor.m63_variants motive_3) →
    ∀ {a_2 : LftCtx} {a_3 : LftSet} {a_4 : SubtypeMode} {a_5 a_6 : Ty} (t : SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6), motive_1 a_2 a_3 a_4 a_5 a_6 t := by
  intro o_refl o_transRule o_literalValue o_mutBorrow o_shrBorrow o_mutLoan o_shrLoan o_resBorrow
    o_resBorrowActivate o_resBorrowRight o_resLoan o_resLoanActivate o_resLoanDeadRight
    o_shrLoanSubsumed o_box o_tuple o_bot o_mutLoanDeadLeft o_shrLoanDeadLeft o_mutLoanRightForget
    o_mutLoanRight o_shrLoanRight o_mutBorrowDeadRight o_shrBorrowDeadRight o_adt o_cons o_consAdt
    o_adtStruct o_fnPtr o_symbolicElim o_symbolicSubtype o_ifThenElse o_variants o_consVariants
    o_variantsCons o_variantsAdt o_sharedShrLoanLeft o_sharedBot o_sharedMutBorrowDeadRight
    o_sharedShrBorrowDeadRight o_sharedMutLoanRight o_sharedResLoan o_sharedResLoanActivate
    o_covariant o_contravariant o_invariant of_subtype of_var of_box of_tuple of_lit of_mutBorrow
    of_shrBorrow of_mutLoan of_shrLoan of_resBorrow of_resLoan of_adt of_cons of_struct of_bot
    of_fnPtr of_symbolic of_ifThenElse of_variants
  exact (SubtypeBlock.recOldAux o_refl o_transRule o_literalValue o_mutBorrow o_shrBorrow o_mutLoan
      o_shrLoan o_resBorrow o_resBorrowActivate o_resBorrowRight o_resLoan o_resLoanActivate
        o_resLoanDeadRight o_shrLoanSubsumed o_box o_tuple o_bot o_mutLoanDeadLeft o_shrLoanDeadLeft
          o_mutLoanRightForget o_mutLoanRight o_shrLoanRight o_mutBorrowDeadRight
            o_shrBorrowDeadRight o_adt o_cons o_consAdt o_adtStruct o_fnPtr o_symbolicElim
              o_symbolicSubtype o_ifThenElse o_variants o_consVariants o_variantsCons o_variantsAdt
                o_sharedShrLoanLeft o_sharedBot o_sharedMutBorrowDeadRight
                  o_sharedShrBorrowDeadRight o_sharedMutLoanRight o_sharedResLoan
                    o_sharedResLoanActivate o_covariant o_contravariant o_invariant of_subtype
                      of_var of_box of_tuple of_lit of_mutBorrow of_shrBorrow of_mutLoan of_shrLoan
                        of_resBorrow of_resLoan of_adt of_cons of_struct of_bot of_fnPtr of_symbolic
                          of_ifThenElse of_variants).1

/- The recursor of the subtyping block, with the former rules (concluding on
   `SubtypeM`). -/
derive_unfolded SubtypeM.recOld from SubtypeM.recOldRaw unfolding [SubtypeBlock.LegacyMinor]

theorem SubtypeMV.recOldRaw {a : DeclCtx} {a_1 : TyVarCtx} {motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop} {motive_2 : (a_2 : LftCtx) → (a_3 : SubtypeMode) → (a_4 : Variance) → (a_5 a_6 : Ty) → SubtypeMV a a_1 a_2 a_3 a_4 a_5 a_6 → Prop} {motive_3 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop} :
    (refl : SubtypeBlock.LegacyMinor.m0_refl motive_1) →
    (transRule : SubtypeBlock.LegacyMinor.m1_transRule motive_1) →
    (literalValue : SubtypeBlock.LegacyMinor.m2_literalValue motive_1) →
    (mutBorrow : SubtypeBlock.LegacyMinor.m3_mutBorrow motive_1) →
    (shrBorrow : SubtypeBlock.LegacyMinor.m4_shrBorrow motive_1) →
    (mutLoan : SubtypeBlock.LegacyMinor.m5_mutLoan motive_1) →
    (shrLoan : SubtypeBlock.LegacyMinor.m6_shrLoan motive_1) →
    (resBorrow : SubtypeBlock.LegacyMinor.m7_resBorrow motive_1) →
    (resBorrowActivate : SubtypeBlock.LegacyMinor.m8_resBorrowActivate motive_1) →
    (resBorrowRight : SubtypeBlock.LegacyMinor.m9_resBorrowRight motive_1) →
    (resLoan : SubtypeBlock.LegacyMinor.m10_resLoan motive_1) →
    (resLoanActivate : SubtypeBlock.LegacyMinor.m11_resLoanActivate motive_1 motive_3) →
    (resLoanDeadRight : SubtypeBlock.LegacyMinor.m12_resLoanDeadRight motive_1) →
    (shrLoanSubsumed : SubtypeBlock.LegacyMinor.m13_shrLoanSubsumed motive_1) →
    (box : SubtypeBlock.LegacyMinor.m14_box motive_1) →
    (tuple : SubtypeBlock.LegacyMinor.m15_tuple motive_1) →
    (bot : SubtypeBlock.LegacyMinor.m16_bot motive_1 motive_3) →
    (mutLoanDeadLeft : SubtypeBlock.LegacyMinor.m17_mutLoanDeadLeft motive_1) →
    (shrLoanDeadLeft : SubtypeBlock.LegacyMinor.m18_shrLoanDeadLeft motive_1) →
    (mutLoanRightForget : SubtypeBlock.LegacyMinor.m19_mutLoanRightForget motive_1 motive_3) →
    (mutLoanRight : SubtypeBlock.LegacyMinor.m20_mutLoanRight motive_1) →
    (shrLoanRight : SubtypeBlock.LegacyMinor.m21_shrLoanRight motive_1) →
    (mutBorrowDeadRight : SubtypeBlock.LegacyMinor.m22_mutBorrowDeadRight motive_1 motive_3) →
    (shrBorrowDeadRight : SubtypeBlock.LegacyMinor.m23_shrBorrowDeadRight motive_1 motive_3) →
    (adt : SubtypeBlock.LegacyMinor.m24_adt motive_1 motive_2) →
    (cons : SubtypeBlock.LegacyMinor.m25_cons motive_1) →
    (consAdt : SubtypeBlock.LegacyMinor.m26_consAdt motive_1) →
    (adtStruct : SubtypeBlock.LegacyMinor.m27_adtStruct motive_1) →
    (fnPtr : SubtypeBlock.LegacyMinor.m28_fnPtr motive_1) →
    (symbolicElim : SubtypeBlock.LegacyMinor.m29_symbolicElim motive_1) →
    (symbolicSubtype : SubtypeBlock.LegacyMinor.m30_symbolicSubtype motive_1) →
    (ifThenElse : SubtypeBlock.LegacyMinor.m31_ifThenElse motive_1) →
    (variants : SubtypeBlock.LegacyMinor.m60_variants motive_1) →
    (consVariants : SubtypeBlock.LegacyMinor.m61_consVariants motive_1) →
    (variantsCons : SubtypeBlock.LegacyMinor.m64_variantsCons motive_1) →
    (variantsAdt : SubtypeBlock.LegacyMinor.m62_variantsAdt motive_1) →
    (sharedShrLoanLeft : SubtypeBlock.LegacyMinor.m32_sharedShrLoanLeft motive_1) →
    (sharedBot : SubtypeBlock.LegacyMinor.m33_sharedBot motive_1) →
    (sharedMutBorrowDeadRight : SubtypeBlock.LegacyMinor.m34_sharedMutBorrowDeadRight motive_1) →
    (sharedShrBorrowDeadRight : SubtypeBlock.LegacyMinor.m35_sharedShrBorrowDeadRight motive_1) →
    (sharedMutLoanRight : SubtypeBlock.LegacyMinor.m36_sharedMutLoanRight motive_1) →
    (sharedResLoan : SubtypeBlock.LegacyMinor.m37_sharedResLoan motive_1) →
    (sharedResLoanActivate : SubtypeBlock.LegacyMinor.m38_sharedResLoanActivate motive_1) →
    (covariant : SubtypeBlock.LegacyMinor.m39_covariant motive_1 motive_2) →
    (contravariant : SubtypeBlock.LegacyMinor.m40_contravariant motive_1 motive_2) →
    (invariant : SubtypeBlock.LegacyMinor.m41_invariant motive_1 motive_2) →
    (subtype : SubtypeBlock.LegacyMinor.m42_subtype motive_1 motive_3) →
    (var : SubtypeBlock.LegacyMinor.m43_var motive_3) →
    (box : SubtypeBlock.LegacyMinor.m44_box motive_3) →
    (tuple : SubtypeBlock.LegacyMinor.m45_tuple motive_3) →
    (lit : SubtypeBlock.LegacyMinor.m46_lit motive_3) →
    (mutBorrow : SubtypeBlock.LegacyMinor.m47_mutBorrow motive_1 motive_3) →
    (shrBorrow : SubtypeBlock.LegacyMinor.m48_shrBorrow motive_3) →
    (mutLoan : SubtypeBlock.LegacyMinor.m49_mutLoan motive_3) →
    (shrLoan : SubtypeBlock.LegacyMinor.m50_shrLoan motive_3) →
    (resBorrow : SubtypeBlock.LegacyMinor.m51_resBorrow motive_3) →
    (resLoan : SubtypeBlock.LegacyMinor.m52_resLoan motive_3) →
    (adt : SubtypeBlock.LegacyMinor.m53_adt motive_3) →
    (cons : SubtypeBlock.LegacyMinor.m54_cons motive_3) →
    (struct : SubtypeBlock.LegacyMinor.m55_struct motive_3) →
    (bot : SubtypeBlock.LegacyMinor.m56_bot motive_3) →
    (fnPtr : SubtypeBlock.LegacyMinor.m57_fnPtr motive_3) →
    (symbolic : SubtypeBlock.LegacyMinor.m58_symbolic motive_3) →
    (ifThenElse : SubtypeBlock.LegacyMinor.m59_ifThenElse motive_3) →
    (variants : SubtypeBlock.LegacyMinor.m63_variants motive_3) →
    ∀ {a_2 : LftCtx} {a_3 : SubtypeMode} {a_4 : Variance} {a_5 a_6 : Ty} (t : SubtypeMV a a_1 a_2 a_3 a_4 a_5 a_6), motive_2 a_2 a_3 a_4 a_5 a_6 t := by
  intro o_refl o_transRule o_literalValue o_mutBorrow o_shrBorrow o_mutLoan o_shrLoan o_resBorrow
    o_resBorrowActivate o_resBorrowRight o_resLoan o_resLoanActivate o_resLoanDeadRight
    o_shrLoanSubsumed o_box o_tuple o_bot o_mutLoanDeadLeft o_shrLoanDeadLeft o_mutLoanRightForget
    o_mutLoanRight o_shrLoanRight o_mutBorrowDeadRight o_shrBorrowDeadRight o_adt o_cons o_consAdt
    o_adtStruct o_fnPtr o_symbolicElim o_symbolicSubtype o_ifThenElse o_variants o_consVariants
    o_variantsCons o_variantsAdt o_sharedShrLoanLeft o_sharedBot o_sharedMutBorrowDeadRight
    o_sharedShrBorrowDeadRight o_sharedMutLoanRight o_sharedResLoan o_sharedResLoanActivate
    o_covariant o_contravariant o_invariant of_subtype of_var of_box of_tuple of_lit of_mutBorrow
    of_shrBorrow of_mutLoan of_shrLoan of_resBorrow of_resLoan of_adt of_cons of_struct of_bot
    of_fnPtr of_symbolic of_ifThenElse of_variants
  exact (SubtypeBlock.recOldAux o_refl o_transRule o_literalValue o_mutBorrow o_shrBorrow o_mutLoan
      o_shrLoan o_resBorrow o_resBorrowActivate o_resBorrowRight o_resLoan o_resLoanActivate
        o_resLoanDeadRight o_shrLoanSubsumed o_box o_tuple o_bot o_mutLoanDeadLeft o_shrLoanDeadLeft
          o_mutLoanRightForget o_mutLoanRight o_shrLoanRight o_mutBorrowDeadRight
            o_shrBorrowDeadRight o_adt o_cons o_consAdt o_adtStruct o_fnPtr o_symbolicElim
              o_symbolicSubtype o_ifThenElse o_variants o_consVariants o_variantsCons o_variantsAdt
                o_sharedShrLoanLeft o_sharedBot o_sharedMutBorrowDeadRight
                  o_sharedShrBorrowDeadRight o_sharedMutLoanRight o_sharedResLoan
                    o_sharedResLoanActivate o_covariant o_contravariant o_invariant of_subtype
                      of_var of_box of_tuple of_lit of_mutBorrow of_shrBorrow of_mutLoan of_shrLoan
                        of_resBorrow of_resLoan of_adt of_cons of_struct of_bot of_fnPtr of_symbolic
                          of_ifThenElse of_variants).2.1

/- The recursor of the subtyping block, with the former rules (concluding on
   `SubtypeMV`). -/
derive_unfolded SubtypeMV.recOld from SubtypeMV.recOldRaw unfolding [SubtypeBlock.LegacyMinor]

theorem Forgettable.recOldRaw {a : DeclCtx} {a_1 : TyVarCtx} {motive_1 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop} {motive_2 : (a_2 : LftCtx) → (a_3 : SubtypeMode) → (a_4 : Variance) → (a_5 a_6 : Ty) → SubtypeMV a a_1 a_2 a_3 a_4 a_5 a_6 → Prop} {motive_3 : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop} :
    (refl : SubtypeBlock.LegacyMinor.m0_refl motive_1) →
    (transRule : SubtypeBlock.LegacyMinor.m1_transRule motive_1) →
    (literalValue : SubtypeBlock.LegacyMinor.m2_literalValue motive_1) →
    (mutBorrow : SubtypeBlock.LegacyMinor.m3_mutBorrow motive_1) →
    (shrBorrow : SubtypeBlock.LegacyMinor.m4_shrBorrow motive_1) →
    (mutLoan : SubtypeBlock.LegacyMinor.m5_mutLoan motive_1) →
    (shrLoan : SubtypeBlock.LegacyMinor.m6_shrLoan motive_1) →
    (resBorrow : SubtypeBlock.LegacyMinor.m7_resBorrow motive_1) →
    (resBorrowActivate : SubtypeBlock.LegacyMinor.m8_resBorrowActivate motive_1) →
    (resBorrowRight : SubtypeBlock.LegacyMinor.m9_resBorrowRight motive_1) →
    (resLoan : SubtypeBlock.LegacyMinor.m10_resLoan motive_1) →
    (resLoanActivate : SubtypeBlock.LegacyMinor.m11_resLoanActivate motive_1 motive_3) →
    (resLoanDeadRight : SubtypeBlock.LegacyMinor.m12_resLoanDeadRight motive_1) →
    (shrLoanSubsumed : SubtypeBlock.LegacyMinor.m13_shrLoanSubsumed motive_1) →
    (box : SubtypeBlock.LegacyMinor.m14_box motive_1) →
    (tuple : SubtypeBlock.LegacyMinor.m15_tuple motive_1) →
    (bot : SubtypeBlock.LegacyMinor.m16_bot motive_1 motive_3) →
    (mutLoanDeadLeft : SubtypeBlock.LegacyMinor.m17_mutLoanDeadLeft motive_1) →
    (shrLoanDeadLeft : SubtypeBlock.LegacyMinor.m18_shrLoanDeadLeft motive_1) →
    (mutLoanRightForget : SubtypeBlock.LegacyMinor.m19_mutLoanRightForget motive_1 motive_3) →
    (mutLoanRight : SubtypeBlock.LegacyMinor.m20_mutLoanRight motive_1) →
    (shrLoanRight : SubtypeBlock.LegacyMinor.m21_shrLoanRight motive_1) →
    (mutBorrowDeadRight : SubtypeBlock.LegacyMinor.m22_mutBorrowDeadRight motive_1 motive_3) →
    (shrBorrowDeadRight : SubtypeBlock.LegacyMinor.m23_shrBorrowDeadRight motive_1 motive_3) →
    (adt : SubtypeBlock.LegacyMinor.m24_adt motive_1 motive_2) →
    (cons : SubtypeBlock.LegacyMinor.m25_cons motive_1) →
    (consAdt : SubtypeBlock.LegacyMinor.m26_consAdt motive_1) →
    (adtStruct : SubtypeBlock.LegacyMinor.m27_adtStruct motive_1) →
    (fnPtr : SubtypeBlock.LegacyMinor.m28_fnPtr motive_1) →
    (symbolicElim : SubtypeBlock.LegacyMinor.m29_symbolicElim motive_1) →
    (symbolicSubtype : SubtypeBlock.LegacyMinor.m30_symbolicSubtype motive_1) →
    (ifThenElse : SubtypeBlock.LegacyMinor.m31_ifThenElse motive_1) →
    (variants : SubtypeBlock.LegacyMinor.m60_variants motive_1) →
    (consVariants : SubtypeBlock.LegacyMinor.m61_consVariants motive_1) →
    (variantsCons : SubtypeBlock.LegacyMinor.m64_variantsCons motive_1) →
    (variantsAdt : SubtypeBlock.LegacyMinor.m62_variantsAdt motive_1) →
    (sharedShrLoanLeft : SubtypeBlock.LegacyMinor.m32_sharedShrLoanLeft motive_1) →
    (sharedBot : SubtypeBlock.LegacyMinor.m33_sharedBot motive_1) →
    (sharedMutBorrowDeadRight : SubtypeBlock.LegacyMinor.m34_sharedMutBorrowDeadRight motive_1) →
    (sharedShrBorrowDeadRight : SubtypeBlock.LegacyMinor.m35_sharedShrBorrowDeadRight motive_1) →
    (sharedMutLoanRight : SubtypeBlock.LegacyMinor.m36_sharedMutLoanRight motive_1) →
    (sharedResLoan : SubtypeBlock.LegacyMinor.m37_sharedResLoan motive_1) →
    (sharedResLoanActivate : SubtypeBlock.LegacyMinor.m38_sharedResLoanActivate motive_1) →
    (covariant : SubtypeBlock.LegacyMinor.m39_covariant motive_1 motive_2) →
    (contravariant : SubtypeBlock.LegacyMinor.m40_contravariant motive_1 motive_2) →
    (invariant : SubtypeBlock.LegacyMinor.m41_invariant motive_1 motive_2) →
    (subtype : SubtypeBlock.LegacyMinor.m42_subtype motive_1 motive_3) →
    (var : SubtypeBlock.LegacyMinor.m43_var motive_3) →
    (box : SubtypeBlock.LegacyMinor.m44_box motive_3) →
    (tuple : SubtypeBlock.LegacyMinor.m45_tuple motive_3) →
    (lit : SubtypeBlock.LegacyMinor.m46_lit motive_3) →
    (mutBorrow : SubtypeBlock.LegacyMinor.m47_mutBorrow motive_1 motive_3) →
    (shrBorrow : SubtypeBlock.LegacyMinor.m48_shrBorrow motive_3) →
    (mutLoan : SubtypeBlock.LegacyMinor.m49_mutLoan motive_3) →
    (shrLoan : SubtypeBlock.LegacyMinor.m50_shrLoan motive_3) →
    (resBorrow : SubtypeBlock.LegacyMinor.m51_resBorrow motive_3) →
    (resLoan : SubtypeBlock.LegacyMinor.m52_resLoan motive_3) →
    (adt : SubtypeBlock.LegacyMinor.m53_adt motive_3) →
    (cons : SubtypeBlock.LegacyMinor.m54_cons motive_3) →
    (struct : SubtypeBlock.LegacyMinor.m55_struct motive_3) →
    (bot : SubtypeBlock.LegacyMinor.m56_bot motive_3) →
    (fnPtr : SubtypeBlock.LegacyMinor.m57_fnPtr motive_3) →
    (symbolic : SubtypeBlock.LegacyMinor.m58_symbolic motive_3) →
    (ifThenElse : SubtypeBlock.LegacyMinor.m59_ifThenElse motive_3) →
    (variants : SubtypeBlock.LegacyMinor.m63_variants motive_3) →
    ∀ {a_2 : LftCtx} {a_3 : LftSet} {a_4 : Bool} {a_5 : Ty} (t : Forgettable a a_1 a_2 a_3 a_4 a_5), motive_3 a_2 a_3 a_4 a_5 t := by
  intro o_refl o_transRule o_literalValue o_mutBorrow o_shrBorrow o_mutLoan o_shrLoan o_resBorrow
    o_resBorrowActivate o_resBorrowRight o_resLoan o_resLoanActivate o_resLoanDeadRight
    o_shrLoanSubsumed o_box o_tuple o_bot o_mutLoanDeadLeft o_shrLoanDeadLeft o_mutLoanRightForget
    o_mutLoanRight o_shrLoanRight o_mutBorrowDeadRight o_shrBorrowDeadRight o_adt o_cons o_consAdt
    o_adtStruct o_fnPtr o_symbolicElim o_symbolicSubtype o_ifThenElse o_variants o_consVariants
    o_variantsCons o_variantsAdt o_sharedShrLoanLeft o_sharedBot o_sharedMutBorrowDeadRight
    o_sharedShrBorrowDeadRight o_sharedMutLoanRight o_sharedResLoan o_sharedResLoanActivate
    o_covariant o_contravariant o_invariant of_subtype of_var of_box of_tuple of_lit of_mutBorrow
    of_shrBorrow of_mutLoan of_shrLoan of_resBorrow of_resLoan of_adt of_cons of_struct of_bot
    of_fnPtr of_symbolic of_ifThenElse of_variants
  exact (SubtypeBlock.recOldAux o_refl o_transRule o_literalValue o_mutBorrow o_shrBorrow o_mutLoan
      o_shrLoan o_resBorrow o_resBorrowActivate o_resBorrowRight o_resLoan o_resLoanActivate
        o_resLoanDeadRight o_shrLoanSubsumed o_box o_tuple o_bot o_mutLoanDeadLeft o_shrLoanDeadLeft
          o_mutLoanRightForget o_mutLoanRight o_shrLoanRight o_mutBorrowDeadRight
            o_shrBorrowDeadRight o_adt o_cons o_consAdt o_adtStruct o_fnPtr o_symbolicElim
              o_symbolicSubtype o_ifThenElse o_variants o_consVariants o_variantsCons o_variantsAdt
                o_sharedShrLoanLeft o_sharedBot o_sharedMutBorrowDeadRight
                  o_sharedShrBorrowDeadRight o_sharedMutLoanRight o_sharedResLoan
                    o_sharedResLoanActivate o_covariant o_contravariant o_invariant of_subtype
                      of_var of_box of_tuple of_lit of_mutBorrow of_shrBorrow of_mutLoan of_shrLoan
                        of_resBorrow of_resLoan of_adt of_cons of_struct of_bot of_fnPtr of_symbolic
                          of_ifThenElse of_variants).2.2

/- The recursor of the subtyping block, with the former rules (concluding on
   `Forgettable`). -/
derive_unfolded Forgettable.recOld from Forgettable.recOldRaw unfolding [SubtypeBlock.LegacyMinor]

/-- The case of the former rule `refl`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c0_refl {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ τ : Ty} (a_2 : v₀ = τ), motive Γ Α m v₀ τ (SubtypeM.reflOld a_2)

/-- The case of the former rule `transRule`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c1_transRule {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ v₂ : Ty} (a_2 : SubtypeM a a_1 Γ Α m v₀ v₁) (a_3 : SubtypeM a a_1 Γ Α m v₁ v₂), motive Γ Α m v₀ v₂ (SubtypeM.trans a_2 a_3)

/-- The case of the former rule `literalValue`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c2_literalValue {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {lit : Literal.Val} (a_2 : v₀ = Ty.lit (Literal.Ty.val lit)) (a_3 : v₁ = Literal.Val.toType lit), motive Γ Α m v₀ v₁ (SubtypeM.literalValue a_2 a_3)

/-- The case of the former rule `mutBorrow`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c3_mutBorrow {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : Ty} (a_2 : v₀ = Ty.mutBorrow (α >>= fun a => pure (LftVar.free a)) τ_p τ_c) (a_3 : v₁ = Ty.mutBorrow (β >>= fun a => pure (LftVar.free a)) τ'_p τ'_c) (a_4 : LftGe Γ α β) (a_5 : SubtypeM a a_1 Γ ∅ m τ'_p τ_p) (a_6 : SubtypeM a a_1 Γ (LftSet.filterLe Γ α Α) m τ_c τ'_c), motive Γ Α m v₀ v₁ (SubtypeM.mutBorrow a_2 a_3 a_4 a_5 a_6)

/-- The case of the former rule `shrBorrow`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c4_shrBorrow {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ τ' : Ty} (a_2 : v₀ = Ty.shrBorrow (α >>= fun a => pure (LftVar.free a)) τ) (a_3 : v₁ = Ty.shrBorrow (β >>= fun a => pure (LftVar.free a)) τ') (a_4 : LftGe Γ α β) (a_5 : SubtypeM a a_1 Γ ∅ (SubtypeMode.share m) τ τ'), motive Γ Α m v₀ v₁ (SubtypeM.shrBorrow a_2 a_3 a_4 a_5)

/-- The case of the former rule `mutLoan`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c5_mutLoan {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ τ' : Ty} (a_2 : v₀ = Ty.mutLoan (α >>= fun a => pure (LftVar.free a)) τ) (a_3 : v₁ = Ty.mutLoan (β >>= fun a => pure (LftVar.free a)) τ') (a_4 : LftLe Γ α β) (a_5 : SubtypeM a a_1 Γ Α m τ τ'), motive Γ Α m v₀ v₁ (SubtypeM.mutLoan a_2 a_3 a_4 a_5)

/-- The case of the former rule `shrLoan`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c6_shrLoan {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ τ' : Ty} (a_2 : v₀ = Ty.shrLoan (α >>= fun a => pure (LftVar.free a)) τ) (a_3 : v₁ = Ty.shrLoan (β >>= fun a => pure (LftVar.free a)) τ') (a_4 : LftLe Γ α β) (a_5 : SubtypeM a a_1 Γ (insert β Α) m τ τ'), motive Γ Α m v₀ v₁ (SubtypeM.shrLoanOld a_2 a_3 a_4 a_5)

/-- The case of the former rule `resBorrow`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c7_resBorrow {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : Ty} (a_2 : v₀ = Ty.resBorrow (α >>= fun a => pure (LftVar.free a)) τ_p (β >>= fun a => pure (LftVar.free a)) τ_f) (a_3 : v₁ = Ty.resBorrow (α' >>= fun a => pure (LftVar.free a)) τ'_p (β' >>= fun a => pure (LftVar.free a)) τ'_f) (a_4 : LftLe Γ α α') (a_5 : LftGe Γ β β') (a_6 : SubtypeM a a_1 Γ (LftSet.filterLe Γ β Α) m τ_p τ'_p) (a_7 : SubtypeM a a_1 Γ ∅ m τ'_f τ_f), motive Γ Α m v₀ v₁ (SubtypeM.resBorrow a_2 a_3 a_4 a_5 a_6 a_7)

/-- The case of the former rule `resBorrowActivate`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c8_resBorrowActivate {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ_p τ_f : Ty} (a_2 : v₀ = Ty.resBorrow (α >>= fun a => pure (LftVar.free a)) τ_p (β >>= fun a => pure (LftVar.free a)) τ_f) (a_3 : v₁ = Ty.mutBorrow (β >>= fun a => pure (LftVar.free a)) τ_f τ_p) (a_4 : m ≠ SubtypeMode.fnptr) (a_5 : LftDead Γ α), motive Γ Α m v₀ v₁ (SubtypeM.resBorrowActivate a_2 a_3 a_4 a_5)

/-- The case of the former rule `resBorrowRight`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c9_resBorrowRight {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ_p τ_f : Ty} (a_2 : v₀ = Ty.mutBorrow (β >>= fun a => pure (LftVar.free a)) τ_f τ_p) (a_3 : v₁ = Ty.resBorrow (α >>= fun a => pure (LftVar.free a)) τ_p (β >>= fun a => pure (LftVar.free a)) τ_f), motive Γ Α m v₀ v₁ (SubtypeM.resBorrowRight a_2 a_3)

/-- The case of the former rule `resLoan`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c10_resLoan {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Ty} (a_2 : v₀ = Ty.resLoan (α >>= fun a => pure (LftVar.free a)) τ_p τ_c (β >>= fun a => pure (LftVar.free a)) τ_f) (a_3 : v₁ = Ty.resLoan (α' >>= fun a => pure (LftVar.free a)) τ'_p τ'_c (β' >>= fun a => pure (LftVar.free a)) τ'_f) (a_4 : LftGe Γ α α') (a_5 : LftLe Γ β β') (a_6 : SubtypeM a a_1 Γ ∅ m τ'_p τ_p) (a_7 : SubtypeM a a_1 Γ (LftSet.filterLe Γ α Α) m τ_c τ'_c) (a_8 : SubtypeM a a_1 Γ Α m τ_f τ'_f), motive Γ Α m v₀ v₁ (SubtypeM.resLoan a_2 a_3 a_4 a_5 a_6 a_7 a_8)

/-- The case of the former rule `resLoanActivate`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c11_resLoanActivate {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty} (a_2 : v₀ = Ty.resLoan (α >>= fun a => pure (LftVar.free a)) τ_p τ_c (β >>= fun a => pure (LftVar.free a)) τ_f) (a_3 : v₁ = Ty.mutLoan (β >>= fun a => pure (LftVar.free a)) τ_f) (a_4 : m ≠ SubtypeMode.fnptr) (a_5 : LftDead Γ α) (a_6 : Compat a τ_c τ_f) (a_7 : Forgettable a a_1 Γ ∅ false (Ty.mutBorrow (α >>= fun a => pure (LftVar.free a)) τ_p τ_c)), motive Γ Α m v₀ v₁ (SubtypeM.resLoanActivate a_2 a_3 a_4 a_5 a_6 a_7)

/-- The case of the former rule `resLoanDeadRight`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c12_resLoanDeadRight {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty} (a_2 : v₀ = Ty.mutLoan (β >>= fun a => pure (LftVar.free a)) τ_f) (a_3 : v₁ = Ty.resLoan (α >>= fun a => pure (LftVar.free a)) τ_p τ_c (β >>= fun a => pure (LftVar.free a)) τ_f) (a_4 : m ≠ SubtypeMode.fnptr) (a_5 : LftDead Γ α) (a_6 : Compat a τ_p τ_c) (a_7 : Compat a τ_c τ_f), motive Γ Α m v₀ v₁ (SubtypeM.resLoanDeadRight a_2 a_3 a_4 a_5 a_6 a_7)

/-- The case of the former rule `shrLoanSubsumed`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c13_shrLoanSubsumed {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ τ' : Ty} (a_2 : v₀ = Ty.shrLoan (α >>= fun a => pure (LftVar.free a)) τ) (a_3 : v₁ = τ') (a_4 : m ≠ SubtypeMode.fnptr) (a_5 : β ∈ Α) (a_6 : LftLe Γ α β) (a_7 : SubtypeM a a_1 Γ Α m τ τ'), motive Γ Α m v₀ v₁ (SubtypeM.shrLoanSubsumedOld a_2 a_3 a_4 a_5 a_6 a_7)

/-- The case of the former rule `box`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c14_box {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ τ τ' : Ty} (a_2 : v₀ = Ty.box τ) (a_3 : v₁ = Ty.box τ') (a_4 : SubtypeM a a_1 Γ Α m τ τ'), motive Γ Α m v₀ v₁ (SubtypeM.box a_2 a_3 a_4)

/-- The case of the former rule `tuple`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c15_tuple {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {τs τs' : List Ty} (a_2 : v₀ = Ty.tuple τs) (a_3 : v₁ = Ty.tuple τs') (hlen : List.length τs = List.length τs') (a_4 : ∀ (i : ℕ) (hi : i < List.length τs), SubtypeM a a_1 Γ Α m τs[i] τs'[i]), motive Γ Α m v₀ v₁ (SubtypeM.tuple a_2 a_3 hlen a_4)

/-- The case of the former rule `bot`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c16_bot {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ τ τ_b : Ty} (a_2 : v₀ = τ) (a_3 : v₁ = Ty.bot τ_b) (a_4 : Forgettable a a_1 Γ Α false τ) (a_5 : Compat a τ_b τ) (a_6 : m = SubtypeMode.fnptr → ∃ (τ'' : Ty), τ = Ty.bot τ''), motive Γ Α m v₀ v₁ (SubtypeM.botOld a_2 a_3 a_4 a_5 a_6)

/-- The case of the former rule `mutLoanDeadLeft`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c17_mutLoanDeadLeft {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α : Option Lifetime} {τ τ' : Ty} (a_2 : v₀ = Ty.mutLoan (α >>= fun a => pure (LftVar.free a)) τ) (a_3 : v₁ = τ') (a_4 : m ≠ SubtypeMode.fnptr) (a_5 : LftDead Γ α) (a_6 : SubtypeM a a_1 Γ Α m τ τ'), motive Γ Α m v₀ v₁ (SubtypeM.mutLoanDeadLeftOld a_2 a_3 a_4 a_5 a_6)

/-- The case of the former rule `shrLoanDeadLeft`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c18_shrLoanDeadLeft {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α : Option Lifetime} {τ τ' : Ty} (a_2 : v₀ = Ty.shrLoan (α >>= fun a => pure (LftVar.free a)) τ) (a_3 : v₁ = τ') (a_4 : m ≠ SubtypeMode.fnptr) (a_5 : LftDead Γ α) (a_6 : SubtypeM a a_1 Γ Α m τ τ'), motive Γ Α m v₀ v₁ (SubtypeM.shrLoanDeadLeftOld a_2 a_3 a_4 a_5 a_6)

/-- The case of the former rule `mutLoanRightForget`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c19_mutLoanRightForget {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α : Option Lifetime} {τ τ' : Ty} (a_2 : v₀ = τ) (a_3 : v₁ = Ty.mutLoan (α >>= fun a => pure (LftVar.free a)) τ') (a_4 : m ≠ SubtypeMode.fnptr) (a_5 : SubtypeM a a_1 (LftCtx.killOpt Γ α) Α m τ τ') (a_6 : Forgettable a a_1 Γ Α true τ), motive Γ Α m v₀ v₁ (SubtypeM.mutLoanRightForgetOld a_2 a_3 a_4 a_5 a_6)

/-- The case of the former rule `mutLoanRight`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c20_mutLoanRight {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α : Option Lifetime} {τ τ' : Ty} (a_2 : v₀ = τ) (a_3 : v₁ = Ty.mutLoan (α >>= fun a => pure (LftVar.free a)) τ') (a_4 : SubtypeM a a_1 Γ Α m τ τ'), motive Γ Α m v₀ v₁ (SubtypeM.mutLoanRightOld a_2 a_3 a_4)

/-- The case of the former rule `shrLoanRight`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c21_shrLoanRight {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α : Option Lifetime} {τ τ' : Ty} (a_2 : v₀ = τ) (a_3 : v₁ = Ty.shrLoan (α >>= fun a => pure (LftVar.free a)) τ') (a_4 : SubtypeM a a_1 Γ (insert α Α) m τ τ'), motive Γ Α m v₀ v₁ (SubtypeM.shrLoanRightOld a_2 a_3 a_4)

/-- The case of the former rule `mutBorrowDeadRight`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c22_mutBorrowDeadRight {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α : Option Lifetime} {τ_0 τ_p τ_c : Ty} (a_2 : v₀ = τ_0) (a_3 : v₁ = Ty.mutBorrow (α >>= fun a => pure (LftVar.free a)) τ_p τ_c) (a_4 : m ≠ SubtypeMode.fnptr) (a_5 : LftDead Γ α) (a_6 : Forgettable a a_1 Γ Α false τ_0) (a_7 : Compat a τ_p τ_c) (a_8 : Compat a τ_0 (Ty.mutBorrow (α >>= fun a => pure (LftVar.free a)) τ_p τ_c)), motive Γ Α m v₀ v₁ (SubtypeM.mutBorrowDeadRightOld a_2 a_3 a_4 a_5 a_6 a_7 a_8)

/-- The case of the former rule `shrBorrowDeadRight`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c23_shrBorrowDeadRight {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α : Option Lifetime} {τ_0 τ : Ty} (a_2 : v₀ = τ_0) (a_3 : v₁ = Ty.shrBorrow (α >>= fun a => pure (LftVar.free a)) τ) (a_4 : m ≠ SubtypeMode.fnptr) (a_5 : LftDead Γ α) (a_6 : Forgettable a a_1 Γ Α false τ_0) (a_7 : Compat a τ_0 (Ty.shrBorrow (α >>= fun a => pure (LftVar.free a)) τ)), motive Γ Α m v₀ v₁ (SubtypeM.shrBorrowDeadRightOld a_2 a_3 a_4 a_5 a_6 a_7)

/-- The case of the former rule `adt`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c24_adt {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Ty} (a_2 : v₀ = Ty.adt T (List.map LftVar.ofOpt αs) τs) (a_3 : v₁ = Ty.adt T (List.map LftVar.ofOpt αs') τs') (a_4 : DeclCtx.HasTypeDecl a T T_d) (hlenα : List.length αs = List.length αs') (a_5 : ∀ (i : ℕ) (hi : i < List.length αs), LftComp Γ (TypeDecl.lftVariance T_d i) αs[i] αs'[i]) (hlenτ : List.length τs = List.length τs') (a_6 : ∀ (j : ℕ) (hj : j < List.length τs), SubtypeMV a a_1 Γ (TypeDecl.adtMode T_d j m) (TypeDecl.tyVarVariance T_d j) τs[j] τs'[j]), motive Γ Α m v₀ v₁ (SubtypeM.adtOld a_2 a_3 a_4 hlenα a_5 hlenτ a_6)

/-- The case of the former rule `cons`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c25_cons {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {T : String} {n : ℕ} {τs τs' υs υs' : List Ty} (a_2 : v₀ = Ty.cons T n τs υs) (a_3 : v₁ = Ty.cons T n τs' υs') (hlenτ : List.length τs = List.length τs') (a_4 : ∀ (j : ℕ) (hj : j < List.length τs), Compat a τs[j] τs'[j]) (hlenυ : List.length υs = List.length υs') (a_5 : ∀ (k : ℕ) (hk : k < List.length υs), SubtypeM a a_1 Γ Α m υs[k] υs'[k]), motive Γ Α m v₀ v₁ (SubtypeM.cons a_2 a_3 hlenτ a_4 hlenυ a_5)

/-- The case of the former rule `consAdt`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c26_consAdt {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl} {n : ℕ} {αs' : List (Option Lifetime)} {τs τs' υs τf : List Ty} (a_2 : v₀ = Ty.cons T n τs υs) (a_3 : v₁ = Ty.adt T (List.map LftVar.ofOpt αs') τs') (a_4 : DeclCtx.HasTypeDecl a T T_d) (a_5 : List.length αs' = List.length (TypeDecl.lifetimes T_d)) (hlenτ : List.length τs = List.length τs') (a_6 : ∀ (j : ℕ) (hj : j < List.length τs), Compat a τs[j] τs'[j]) (a_7 : n < List.length (TypeDecl.constructors T_d)) (a_8 : TypeDecl.fieldTypes T_d n αs' τs' = τf) (hlenυ : List.length υs = List.length τf) (a_9 : ∀ (k : ℕ) (hk : k < List.length υs), SubtypeM a a_1 Γ Α m υs[k] τf[k]), ∀ (harity : τs'.length = T_d.typeVars.length) (hex : T_d.ctorExists n = []), motive Γ Α m v₀ v₁ (SubtypeM.consAdtOld a_2 a_3 a_4 a_5 hlenτ a_6 a_7 a_8 hlenυ a_9 harity hex)

/-- The case of the former rule `adtStruct`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c27_adtStruct {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs τs' υs τf : List Ty} (a_2 : v₀ = Ty.adt T (List.map LftVar.ofOpt αs) τs) (a_3 : v₁ = Ty.cons T 0 τs' υs) (a_4 : DeclCtx.HasTypeDecl a T T_d) (a_5 : List.length αs = List.length (TypeDecl.lifetimes T_d)) (a_6 : List.length (TypeDecl.constructors T_d) = 1) (hlenτ : List.length τs = List.length τs') (a_7 : ∀ (j : ℕ) (hj : j < List.length τs), Compat a τs[j] τs'[j]) (a_8 : TypeDecl.fieldTypes T_d 0 αs τs = τf) (hlenυ : List.length τf = List.length υs) (a_9 : ∀ (k : ℕ) (hk : k < List.length τf), SubtypeM a a_1 Γ Α m τf[k] υs[k]), ∀ (harity : τs'.length = T_d.typeVars.length) (hex : T_d.ctorExists 0 = []), motive Γ Α m v₀ v₁ (SubtypeM.adtStructOld a_2 a_3 a_4 a_5 a_6 hlenτ a_7 a_8 hlenυ a_9 harity hex)

/-- The case of the former rule `fnPtr`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c28_fnPtr {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ Γ' Γ'' Γ''' : LftCtx} {Α : LftSet} {m : SubtypeMode} {τ_fn τ'_fn : Ty} {γ δ : Lifetime} {n n' : ℕ} {C C' : List LftVarConstraint} {τs τs' : List Ty} {τ τ' : Ty} {βs ιs : List Lifetime} (a_2 : γ ∉ LftCtx.lifetimes Γ ∪ Ty.lifetimes τ_fn ∪ Ty.lifetimes τ'_fn) (a_3 : Γ' = LftCtx.freshBelow Γ γ) (a_4 : Ty.replaceDead Γ γ τ_fn = Ty.fnPtr n C τs τ) (a_5 : Ty.replaceDead Γ γ τ'_fn = Ty.fnPtr n' C' τs' τ') (hlen : List.length τs = List.length τs') (a_6 : Fresh n' βs (LftCtx.lifetimes Γ' ∪ Ty.lifetimes τ_fn ∪ Ty.lifetimes τ'_fn)) (a_7 : LftVarConstraint.Closed (LftVarConstraint.open (List.map some βs) 0 C')) (a_8 : Γ'' = LftCtx.extend Γ' βs (LftVarConstraint.openFree (List.map some βs) C')) (a_9 : δ ∉ LftCtx.lifetimes Γ'' ∪ Ty.lifetimes τ_fn ∪ Ty.lifetimes τ'_fn) (a_10 : Γ''' = LftCtx.freshBelow Γ'' δ) (a_11 : List.length ιs = n) (a_12 : ∀ ι ∈ ιs, LftLive Γ''' ι) (a_13 : LftVarConstraint.Closed (LftVarConstraint.open (List.map some ιs) 0 C)) (a_14 : LftCtx.SatisfiesList Γ''' (LftVarConstraint.openFree (List.map some ιs) C)) (a_15 : ∀ (k : ℕ) (hk : k < List.length τs), SubtypeM a a_1 Γ''' ∅ SubtypeMode.fnptr (Ty.open (List.map some βs) 0 τs'[k]) (Ty.open (List.map some ιs) 0 τs[k])) (a_16 : SubtypeM a a_1 Γ''' ∅ SubtypeMode.fnptr (Ty.open (List.map some ιs) 0 τ) (Ty.open (List.map some βs) 0 τ')), motive Γ Α m τ_fn τ'_fn (SubtypeM.fnPtrOld a_2 a_3 a_4 a_5 hlen a_6 a_7 a_8 a_9 a_10 a_11 a_12 a_13 a_14 a_15 a_16)

/-- The case of the former rule `symbolicElim`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c29_symbolicElim {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {s : SymbolicId} {τ_lit : Literal.Ty} (a_2 : v₀ = Ty.symbolic s τ_lit) (a_3 : v₁ = Ty.lit τ_lit) (a_4 : m ≠ SubtypeMode.fnptr), motive Γ Α m v₀ v₁ (SubtypeM.symbolicElim a_2 a_3 a_4)

/-- The case of the former rule `symbolicSubtype`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c30_symbolicSubtype {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {s : SymbolicId} {τ_lit τ'_lit : Literal.Ty} (a_2 : v₀ = Ty.symbolic s τ_lit) (a_3 : v₁ = Ty.symbolic s τ'_lit) (a_4 : m ≠ SubtypeMode.fnptr) (a_5 : SubtypeM a a_1 Γ Α m (Ty.lit τ_lit) (Ty.lit τ'_lit)), motive Γ Α m v₀ v₁ (SubtypeM.symbolicSubtype a_2 a_3 a_4 a_5)

/-- The case of the former rule `ifThenElse`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c31_ifThenElse {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ τ₀ τ₁ τ'₀ τ'₁ : Ty} {s : SymbolicId} (a_2 : v₀ = Ty.ifThenElse s τ₀ τ₁) (a_3 : v₁ = Ty.ifThenElse s τ'₀ τ'₁) (a_4 : SubtypeM a a_1 Γ Α m τ₀ τ'₀) (a_5 : SubtypeM a a_1 Γ Α m τ₁ τ'₁), motive Γ Α m v₀ v₁ (SubtypeM.ifThenElse a_2 a_3 a_4 a_5)

/-- The case of the former rule `sharedShrLoanLeft`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c32_sharedShrLoanLeft {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α : Option Lifetime} {τ τ' : Ty} (a_2 : m = SubtypeMode.shared) (a_3 : v₀ = Ty.shrLoan (α >>= fun a => pure (LftVar.free a)) τ) (a_4 : v₁ = τ') (a_5 : SubtypeM a a_1 Γ Α SubtypeMode.shared τ τ'), motive Γ Α m v₀ v₁ (SubtypeM.sharedShrLoanLeftOld a_2 a_3 a_4 a_5)

/-- The case of the former rule `sharedBot`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c33_sharedBot {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ τ τ_p : Ty} (a_2 : m = SubtypeMode.shared) (a_3 : v₀ = τ) (a_4 : v₁ = Ty.bot τ_p) (a_5 : Compat a τ τ_p), motive Γ Α m v₀ v₁ (SubtypeM.sharedBotOld a_2 a_3 a_4 a_5)

/-- The case of the former rule `sharedMutBorrowDeadRight`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c34_sharedMutBorrowDeadRight {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α : Option Lifetime} {τ_0 τ_p τ_c : Ty} (a_2 : m = SubtypeMode.shared) (a_3 : v₀ = τ_0) (a_4 : v₁ = Ty.mutBorrow (α >>= fun a => pure (LftVar.free a)) τ_p τ_c) (a_5 : LftDead Γ α) (a_6 : Compat a τ_0 (Ty.mutBorrow (α >>= fun a => pure (LftVar.free a)) τ_p τ_c)), motive Γ Α m v₀ v₁ (SubtypeM.sharedMutBorrowDeadRightOld a_2 a_3 a_4 a_5 a_6)

/-- The case of the former rule `sharedShrBorrowDeadRight`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c35_sharedShrBorrowDeadRight {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α : Option Lifetime} {τ_0 τ : Ty} (a_2 : m = SubtypeMode.shared) (a_3 : v₀ = τ_0) (a_4 : v₁ = Ty.shrBorrow (α >>= fun a => pure (LftVar.free a)) τ) (a_5 : LftDead Γ α) (a_6 : Compat a τ_0 (Ty.shrBorrow (α >>= fun a => pure (LftVar.free a)) τ)), motive Γ Α m v₀ v₁ (SubtypeM.sharedShrBorrowDeadRightOld a_2 a_3 a_4 a_5 a_6)

/-- The case of the former rule `sharedMutLoanRight`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c36_sharedMutLoanRight {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α : Option Lifetime} {τ τ' : Ty} (a_2 : m = SubtypeMode.shared) (a_3 : v₀ = τ) (a_4 : v₁ = Ty.mutLoan (α >>= fun a => pure (LftVar.free a)) τ') (a_5 : SubtypeM a a_1 (LftCtx.killOpt Γ α) Α SubtypeMode.shared τ τ'), motive Γ Α m v₀ v₁ (SubtypeM.sharedMutLoanRightOld a_2 a_3 a_4 a_5)

/-- The case of the former rule `sharedResLoan`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c37_sharedResLoan {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Ty} (a_2 : m = SubtypeMode.shared) (a_3 : v₀ = Ty.resLoan (α >>= fun a => pure (LftVar.free a)) τ_p τ_c (β >>= fun a => pure (LftVar.free a)) τ_f) (a_4 : v₁ = Ty.resLoan (α' >>= fun a => pure (LftVar.free a)) τ'_p τ'_c (β' >>= fun a => pure (LftVar.free a)) τ'_f) (a_5 : LftGe Γ α α') (a_6 : LftLe Γ β β') (a_7 : Compat a τ_p τ'_p) (a_8 : SubtypeM a a_1 Γ (LftSet.filterLe Γ α Α) SubtypeMode.shared τ_c τ'_c) (a_9 : SubtypeM a a_1 Γ Α SubtypeMode.shared τ_f τ'_f), motive Γ Α m v₀ v₁ (SubtypeM.sharedResLoan a_2 a_3 a_4 a_5 a_6 a_7 a_8 a_9)

/-- The case of the former rule `sharedResLoanActivate`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c38_sharedResLoanActivate {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty} (a_2 : m = SubtypeMode.shared) (a_3 : v₀ = Ty.resLoan (α >>= fun a => pure (LftVar.free a)) τ_p τ_c (β >>= fun a => pure (LftVar.free a)) τ_f) (a_4 : v₁ = Ty.mutLoan (β >>= fun a => pure (LftVar.free a)) τ_f) (a_5 : LftDead Γ α) (a_6 : Compat a τ_p τ_c) (a_7 : Compat a τ_c τ_f), motive Γ Α m v₀ v₁ (SubtypeM.sharedResLoanActivate a_2 a_3 a_4 a_5 a_6 a_7)

/-- The case of the rule `variants`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c60_variants {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty)
        → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl} {τs τs' :
      List Ty} {V V' : List (Option (List Ty))} {σ : Subst} (a_2 : v₀ = Ty.variants T τs V)
        (a_3 : v₁ = Ty.variants T τs' V') (a_4 : DeclCtx.HasTypeDecl a T T_d)
          (hlenτ : τs.length = τs'.length) (a_5 : τs'.length = T_d.typeVars.length) (a_6 : ∀ (j : ℕ)
      (hj : j < τs.length), Compat a τs[j] τs'[j]) (a_7 : V.length = V'.length)
        (a_8 : V'.length = T_d.constructors.length) (a_9 : ∀
      (n : ℕ), Variants.lookup V n ≠ none → Variants.lookup V' n ≠ none) (a_10 : ∀ (n : ℕ)
      (υs υs' : List Ty), Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs' →
        υs.length = υs'.length) (a_11 : ∀ (n : ℕ) (υs υs' : List Ty),
      Variants.lookup V n = some υs ∧ Variants.lookup V' n = some υs' → ∀ (k : ℕ)
        (hk : k < υs.length) (hk' : k < υs'.length), SubtypeM a a_1 Γ Α m υs[k] υs'[k])
          (a_12 : σ = T_d.substParams T_d.emptyLftArgs τs') (a_13 : ∀ (n : ℕ) (υs' : List Ty),
      Variants.lookup V n = none ∧ Variants.lookup V' n = some υs' → υs'.length =
        (T_d.ctor n).fields.length) (a_14 : ∀ (n : ℕ) (υs' : List Ty),
      Variants.lookup V n = none ∧ Variants.lookup V' n = some υs' → ∀ (k : ℕ) (hk : k < υs'.length)
        (hk' : k < (T_d.ctor n).fields.length), Compat a (Ty.subst σ (T_d.ctor n).fields[k])
          υs'[k]), motive Γ Α m v₀ v₁ (SubtypeM.variants a_2 a_3 a_4 hlenτ a_5 a_6 a_7 a_8 a_9
      a_10 a_11 a_12 a_13 a_14)

/-- The case of the rule `consVariants`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c61_consVariants {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty)
        → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl} {n : ℕ}
      {τs υs : List Ty} {V : List (Option (List Ty))} (a_2 : v₀ = Ty.cons T n τs υs)
        (a_3 : v₁ = Ty.variants T τs V) (a_4 : DeclCtx.HasTypeDecl a T T_d)
          (a_5 : V.length = T_d.constructors.length) (a_6 : Variants.lookup V n = some υs) (a_7 : ∀
      (n' : ℕ), n' ≠ n → Variants.lookup V n' = none), motive Γ Α m v₀ v₁
        (SubtypeM.consVariants a_2 a_3 a_4 a_5 a_6 a_7)

/-- The case of the rule `variantsCons`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c64_variantsCons {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty)
        → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl} {n : ℕ}
      {τs τs' υs υs' : List Ty} {V : List (Option (List Ty))} (a_2 : v₀ = Ty.variants T τs V)
        (a_3 : v₁ = Ty.cons T n τs' υs') (hT : DeclCtx.HasTypeDecl a T T_d)
          (hV : V.length = T_d.constructors.length) (hlenτ : τs.length = τs'.length) (a_4 : ∀
      (j : ℕ) (hj : j < τs.length), Compat a τs[j] τs'[j]) (a_5 : Variants.lookup V n = some υs)
        (a_6 : ∀ (n' : ℕ), n' ≠ n → Variants.lookup V n' = none) (hlenυ : υs.length = υs'.length)
          (a_7 : ∀ (k : ℕ) (hk : k < υs.length), SubtypeM a a_1 Γ Α m υs[k] υs'[k]),
            motive Γ Α m v₀ v₁ (SubtypeM.variantsCons a_2 a_3 hT hV hlenτ a_4 a_5 a_6 hlenυ a_7)

/-- The case of the rule `variantsAdt`. -/
def SubtypeBlock.LegacyCase.SubtypeM.c62_variantsAdt {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty)
        → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty} {T : String} {T_d : TypeDecl} {αs' :
      List (Option Lifetime)} {τs τs' : List Ty} {V : List (Option (List Ty))} {σ : Subst}
        (a_2 : v₀ = Ty.variants T τs V) (a_3 : v₁ = Ty.adt T (List.map LftVar.ofOpt αs') τs')
          (a_4 : DeclCtx.HasTypeDecl a T T_d) (a_5 : αs'.length = T_d.lifetimes.length)
            (hlenτ : τs.length = τs'.length) (a_6 : τs'.length = T_d.typeVars.length) (a_7 : ∀
      (j : ℕ) (hj : j < τs.length), Compat a τs[j] τs'[j])
        (a_8 : V.length = T_d.constructors.length)
          (hex : ∀ (n : ℕ) (υs : List Ty), Variants.lookup V n = some υs → T_d.ctorExists n = [])
          (a_9 : σ = T_d.substParams αs' τs') (a_10 : ∀ (n : ℕ) (υs : List Ty),
      Variants.lookup V n = some υs → υs.length = (T_d.ctor n).fields.length) (a_11 : ∀ (n : ℕ)
      (υs : List Ty), Variants.lookup V n = some υs → ∀ (k : ℕ) (hk : k < υs.length) (hk' : k <
      (T_d.ctor n).fields.length), SubtypeM a a_1 Γ Α m υs[k] (Ty.subst σ (T_d.ctor n).fields[k])),
        motive Γ Α m v₀ v₁ (SubtypeM.variantsAdt a_2 a_3 a_4 a_5 hlenτ a_6 a_7 a_8 hex a_9
      a_10 a_11)

/-- The case of the rule `variants` (`Forgettable`). -/
def SubtypeBlock.LegacyCase.Forgettable.c63_variants {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty)
        → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {T : String} {T_d : TypeDecl} {τs : List Ty}
      {V : List (Option (List Ty))} (a_2 : v = Ty.variants T τs V)
        (a_3 : DeclCtx.HasTypeDecl a T T_d) (a_4 : T_d.typeVars.length = τs.length)
          (a_5 : V.length = T_d.constructors.length) (a_6 : ∀ (n : ℕ) (υs : List Ty),
      Variants.lookup V n = some υs → υs.length = (T_d.ctor n).fields.length) (a_7 : ∀ (n : ℕ)
      (υs : List Ty), Variants.lookup V n = some υs → ∀ (k : ℕ) (hk : k < υs.length),
        Forgettable a a_1 Γ Α inside υs[k]), motive Γ Α inside v
          (Forgettable.variants a_2 a_3 a_4 a_5 a_6 a_7)

theorem SubtypeM.legacyCasesRaw {a : DeclCtx} {a_1 : TyVarCtx}
    {motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : SubtypeMode) → (a_5 a_6 : Ty) → SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6 → Prop}
    (refl : SubtypeBlock.LegacyCase.SubtypeM.c0_refl motive)
    (transRule : SubtypeBlock.LegacyCase.SubtypeM.c1_transRule motive)
    (literalValue : SubtypeBlock.LegacyCase.SubtypeM.c2_literalValue motive)
    (mutBorrow : SubtypeBlock.LegacyCase.SubtypeM.c3_mutBorrow motive)
    (shrBorrow : SubtypeBlock.LegacyCase.SubtypeM.c4_shrBorrow motive)
    (mutLoan : SubtypeBlock.LegacyCase.SubtypeM.c5_mutLoan motive)
    (shrLoan : SubtypeBlock.LegacyCase.SubtypeM.c6_shrLoan motive)
    (resBorrow : SubtypeBlock.LegacyCase.SubtypeM.c7_resBorrow motive)
    (resBorrowActivate : SubtypeBlock.LegacyCase.SubtypeM.c8_resBorrowActivate motive)
    (resBorrowRight : SubtypeBlock.LegacyCase.SubtypeM.c9_resBorrowRight motive)
    (resLoan : SubtypeBlock.LegacyCase.SubtypeM.c10_resLoan motive)
    (resLoanActivate : SubtypeBlock.LegacyCase.SubtypeM.c11_resLoanActivate motive)
    (resLoanDeadRight : SubtypeBlock.LegacyCase.SubtypeM.c12_resLoanDeadRight motive)
    (shrLoanSubsumed : SubtypeBlock.LegacyCase.SubtypeM.c13_shrLoanSubsumed motive)
    (box : SubtypeBlock.LegacyCase.SubtypeM.c14_box motive)
    (tuple : SubtypeBlock.LegacyCase.SubtypeM.c15_tuple motive)
    (bot : SubtypeBlock.LegacyCase.SubtypeM.c16_bot motive)
    (mutLoanDeadLeft : SubtypeBlock.LegacyCase.SubtypeM.c17_mutLoanDeadLeft motive)
    (shrLoanDeadLeft : SubtypeBlock.LegacyCase.SubtypeM.c18_shrLoanDeadLeft motive)
    (mutLoanRightForget : SubtypeBlock.LegacyCase.SubtypeM.c19_mutLoanRightForget motive)
    (mutLoanRight : SubtypeBlock.LegacyCase.SubtypeM.c20_mutLoanRight motive)
    (shrLoanRight : SubtypeBlock.LegacyCase.SubtypeM.c21_shrLoanRight motive)
    (mutBorrowDeadRight : SubtypeBlock.LegacyCase.SubtypeM.c22_mutBorrowDeadRight motive)
    (shrBorrowDeadRight : SubtypeBlock.LegacyCase.SubtypeM.c23_shrBorrowDeadRight motive)
    (adt : SubtypeBlock.LegacyCase.SubtypeM.c24_adt motive)
    (cons : SubtypeBlock.LegacyCase.SubtypeM.c25_cons motive)
    (consAdt : SubtypeBlock.LegacyCase.SubtypeM.c26_consAdt motive)
    (adtStruct : SubtypeBlock.LegacyCase.SubtypeM.c27_adtStruct motive)
    (fnPtr : SubtypeBlock.LegacyCase.SubtypeM.c28_fnPtr motive)
    (symbolicElim : SubtypeBlock.LegacyCase.SubtypeM.c29_symbolicElim motive)
    (symbolicSubtype : SubtypeBlock.LegacyCase.SubtypeM.c30_symbolicSubtype motive)
    (ifThenElse : SubtypeBlock.LegacyCase.SubtypeM.c31_ifThenElse motive)
    (variants : SubtypeBlock.LegacyCase.SubtypeM.c60_variants motive)
    (consVariants : SubtypeBlock.LegacyCase.SubtypeM.c61_consVariants motive)
    (variantsCons : SubtypeBlock.LegacyCase.SubtypeM.c64_variantsCons motive)
    (variantsAdt : SubtypeBlock.LegacyCase.SubtypeM.c62_variantsAdt motive)
    (sharedShrLoanLeft : SubtypeBlock.LegacyCase.SubtypeM.c32_sharedShrLoanLeft motive)
    (sharedBot : SubtypeBlock.LegacyCase.SubtypeM.c33_sharedBot motive)
    (sharedMutBorrowDeadRight : SubtypeBlock.LegacyCase.SubtypeM.c34_sharedMutBorrowDeadRight motive)
    (sharedShrBorrowDeadRight : SubtypeBlock.LegacyCase.SubtypeM.c35_sharedShrBorrowDeadRight motive)
    (sharedMutLoanRight : SubtypeBlock.LegacyCase.SubtypeM.c36_sharedMutLoanRight motive)
    (sharedResLoan : SubtypeBlock.LegacyCase.SubtypeM.c37_sharedResLoan motive)
    (sharedResLoanActivate : SubtypeBlock.LegacyCase.SubtypeM.c38_sharedResLoanActivate motive)
    {a_2 : LftCtx} {a_3 : LftSet} {a_4 : SubtypeMode} {a_5 a_6 : Ty}
    (t : SubtypeM a a_1 a_2 a_3 a_4 a_5 a_6) : motive a_2 a_3 a_4 a_5 a_6 t := by
  refine SubtypeM.recOldRaw (motive_1 := motive) (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ => True)
    (fun {Γ} {Α} {m} {v₀} {τ} a_2 => refl a_2)
    (fun {Γ} {Α} {m} {v₀} {v₁} {v₂} a_2 a_3 _ _ => transRule a_2 a_3)
    (fun {Γ} {Α} {m} {v₀} {v₁} {lit} a_2 a_3 => literalValue a_2 a_3)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {β} {τ_p} {τ'_p} {τ_c} {τ'_c} a_2 a_3 a_4 a_5 a_6 _ _ => mutBorrow a_2 a_3 a_4 a_5 a_6)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {β} {τ} {τ'} a_2 a_3 a_4 a_5 _ => shrBorrow a_2 a_3 a_4 a_5)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {β} {τ} {τ'} a_2 a_3 a_4 a_5 _ => mutLoan a_2 a_3 a_4 a_5)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {β} {τ} {τ'} a_2 a_3 a_4 a_5 _ => shrLoan a_2 a_3 a_4 a_5)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {α'} {β} {β'} {τ_p} {τ'_p} {τ_f} {τ'_f} a_2 a_3 a_4 a_5 a_6 a_7 _ _ => resBorrow a_2 a_3 a_4 a_5 a_6 a_7)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {β} {τ_p} {τ_f} a_2 a_3 a_4 a_5 => resBorrowActivate a_2 a_3 a_4 a_5)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {β} {τ_p} {τ_f} a_2 a_3 => resBorrowRight a_2 a_3)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {α'} {β} {β'} {τ_p} {τ'_p} {τ_c} {τ'_c} {τ_f} {τ'_f} a_2 a_3 a_4 a_5 a_6 a_7 a_8 _ _ _ => resLoan a_2 a_3 a_4 a_5 a_6 a_7 a_8)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {β} {τ_p} {τ_c} {τ_f} a_2 a_3 a_4 a_5 a_6 a_7 _ => resLoanActivate a_2 a_3 a_4 a_5 a_6 a_7)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {β} {τ_p} {τ_c} {τ_f} a_2 a_3 a_4 a_5 a_6 a_7 => resLoanDeadRight a_2 a_3 a_4 a_5 a_6 a_7)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {β} {τ} {τ'} a_2 a_3 a_4 a_5 a_6 a_7 _ => shrLoanSubsumed a_2 a_3 a_4 a_5 a_6 a_7)
    (fun {Γ} {Α} {m} {v₀} {v₁} {τ} {τ'} a_2 a_3 a_4 _ => box a_2 a_3 a_4)
    (fun {Γ} {Α} {m} {v₀} {v₁} {τs} {τs'} a_2 a_3 hlen a_4 _ => tuple a_2 a_3 hlen a_4)
    (fun {Γ} {Α} {m} {v₀} {v₁} {τ} {τ_b} a_2 a_3 a_4 a_5 a_6 _ => bot a_2 a_3 a_4 a_5 a_6)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {τ} {τ'} a_2 a_3 a_4 a_5 a_6 _ => mutLoanDeadLeft a_2 a_3 a_4 a_5 a_6)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {τ} {τ'} a_2 a_3 a_4 a_5 a_6 _ => shrLoanDeadLeft a_2 a_3 a_4 a_5 a_6)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {τ} {τ'} a_2 a_3 a_4 a_5 a_6 _ _ => mutLoanRightForget a_2 a_3 a_4 a_5 a_6)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {τ} {τ'} a_2 a_3 a_4 _ => mutLoanRight a_2 a_3 a_4)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {τ} {τ'} a_2 a_3 a_4 _ => shrLoanRight a_2 a_3 a_4)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {τ_0} {τ_p} {τ_c} a_2 a_3 a_4 a_5 a_6 a_7 a_8 _ => mutBorrowDeadRight a_2 a_3 a_4 a_5 a_6 a_7 a_8)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {τ_0} {τ} a_2 a_3 a_4 a_5 a_6 a_7 _ => shrBorrowDeadRight a_2 a_3 a_4 a_5 a_6 a_7)
    (fun {Γ} {Α} {m} {v₀} {v₁} {T} {T_d} {αs} {αs'} {τs} {τs'} a_2 a_3 a_4 hlenα a_5 hlenτ a_6 _ => adt a_2 a_3 a_4 hlenα a_5 hlenτ a_6)
    (fun {Γ} {Α} {m} {v₀} {v₁} {T} {n} {τs} {τs'} {υs} {υs'} a_2 a_3 hlenτ a_4 hlenυ a_5 _ => cons a_2 a_3 hlenτ a_4 hlenυ a_5)
    (fun {Γ} {Α} {m} {v₀} {v₁} {T} {T_d} {n} {αs'} {τs} {τs'} {υs} {τf} a_2 a_3 a_4 a_5 hlenτ a_6 a_7 a_8 hlenυ a_9 _ harity hex => consAdt a_2 a_3 a_4 a_5 hlenτ a_6 a_7 a_8 hlenυ a_9 harity hex)
    (fun {Γ} {Α} {m} {v₀} {v₁} {T} {T_d} {αs} {τs} {τs'} {υs} {τf} a_2 a_3 a_4 a_5 a_6 hlenτ a_7 a_8 hlenυ a_9 _ harity hex => adtStruct a_2 a_3 a_4 a_5 a_6 hlenτ a_7 a_8 hlenυ a_9 harity hex)
    (fun {Γ} {Γ'} {Γ''} {Γ'''} {Α} {m} {τ_fn} {τ'_fn} {γ} {δ} {n} {n'} {C} {C'} {τs} {τs'} {τ} {τ'} {βs} {ιs} a_2 a_3 a_4 a_5 hlen a_6 a_7 a_8 a_9 a_10 a_11 a_12 a_13 a_14 a_15 a_16 _ _ => fnPtr a_2 a_3 a_4 a_5 hlen a_6 a_7 a_8 a_9 a_10 a_11 a_12 a_13 a_14 a_15 a_16)
    (fun {Γ} {Α} {m} {v₀} {v₁} {s} {τ_lit} a_2 a_3 a_4 => symbolicElim a_2 a_3 a_4)
    (fun {Γ} {Α} {m} {v₀} {v₁} {s} {τ_lit} {τ'_lit} a_2 a_3 a_4 a_5 _ => symbolicSubtype a_2 a_3 a_4 a_5)
    (fun {Γ} {Α} {m} {v₀} {v₁} {τ₀} {τ₁} {τ'₀} {τ'₁} {s} a_2 a_3 a_4 a_5 _ _ => ifThenElse a_2 a_3 a_4 a_5)
    (fun {Γ} {Α} {m} {v₀} {v₁} {T} {T_d} {τs} {τs'} {V} {V'} {σ} a_2 a_3 a_4 hlenτ a_5 a_6 a_7 a_8
        a_9 a_10 a_11 a_12 a_13 a_14 _ => variants a_2 a_3 a_4 hlenτ a_5 a_6 a_7 a_8 a_9
                                                a_10 a_11 a_12 a_13 a_14)
    (fun {Γ} {Α} {m} {v₀} {v₁} {T} {T_d} {n} {τs} {υs} {V} a_2 a_3 a_4 a_5 a_6 a_7 => consVariants
                                                                                        a_2 a_3 a_4
                                                                                          a_5 a_6
                                                                                            a_7)
    (fun {Γ} {Α} {m} {v₀} {v₁} {T} {T_d} {n} {τs} {τs'} {υs} {υs'} {V} a_2 a_3 hT hV hlenτ a_4 a_5
        a_6 hlenυ a_7 _ => variantsCons a_2 a_3 hT hV hlenτ a_4 a_5 a_6 hlenυ a_7)
    (fun {Γ} {Α} {m} {v₀} {v₁} {T} {T_d} {αs'} {τs} {τs'} {V} {σ} a_2 a_3 a_4 a_5 hlenτ a_6 a_7 a_8
        hex a_9 a_10 a_11 _ => variantsAdt a_2 a_3 a_4 a_5 hlenτ a_6 a_7 a_8 hex a_9 a_10 a_11)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {τ} {τ'} a_2 a_3 a_4 a_5 _ => sharedShrLoanLeft a_2 a_3 a_4 a_5)
    (fun {Γ} {Α} {m} {v₀} {v₁} {τ} {τ_p} a_2 a_3 a_4 a_5 => sharedBot a_2 a_3 a_4 a_5)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {τ_0} {τ_p} {τ_c} a_2 a_3 a_4 a_5 a_6 => sharedMutBorrowDeadRight a_2 a_3 a_4 a_5 a_6)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {τ_0} {τ} a_2 a_3 a_4 a_5 a_6 => sharedShrBorrowDeadRight a_2 a_3 a_4 a_5 a_6)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {τ} {τ'} a_2 a_3 a_4 a_5 _ => sharedMutLoanRight a_2 a_3 a_4 a_5)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {α'} {β} {β'} {τ_p} {τ'_p} {τ_c} {τ'_c} {τ_f} {τ'_f} a_2 a_3 a_4 a_5 a_6 a_7 a_8 a_9 _ _ => sharedResLoan a_2 a_3 a_4 a_5 a_6 a_7 a_8 a_9)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {β} {τ_p} {τ_c} {τ_f} a_2 a_3 a_4 a_5 a_6 a_7 => sharedResLoanActivate a_2 a_3 a_4 a_5 a_6 a_7)
    (fun {Γ} {m} {τ} {τ'} a_2 _ => trivial)
    (fun {Γ} {m} {τ} {τ'} a_2 _ => trivial)
    (fun {Γ} {m} {τ} {τ'} a_2 a_3 _ _ => trivial)
    (fun {Γ} {Α} {inside} {τ} {τ'} a_2 a_3 _ _ => trivial)
    (fun {Γ} {Α} {inside} {v} {name} a_2 a_3 => trivial)
    (fun {Γ} {Α} {inside} {v} {τ} a_2 a_3 _ => trivial)
    (fun {Γ} {Α} {inside} {v} {τs} a_2 a_3 _ => trivial)
    (fun {Γ} {Α} {inside} {v} {τ_lit} a_2 => trivial)
    (fun {Γ} {Α} {inside} {v} {β} {τ_p} {τ_c} a_2 a_3 a_4 _ _ => trivial)
    (fun {Γ} {Α} {inside} {v} {β} {τ} a_2 => trivial)
    (fun {Γ} {Α} {inside} {v} {β} {τ} a_2 a_3 a_4 _ => trivial)
    (fun {Γ} {Α} {inside} {v} {β} {τ} a_2 a_3 a_4 _ => trivial)
    (fun {Γ} {Α} {inside} {v} {α} {β} {τ_p} {τ_f} a_2 a_3 _ => trivial)
    (fun {Γ} {Α} {inside} {v} {α} {β} {τ_p} {τ_c} {τ_f} a_2 a_3 a_4 _ _ => trivial)
    (fun {Γ} {Α} {inside} {v} {T} {T_d} {αs} {τs} a_2 a_3 hlenα hlenτ a_4 a_5 _ => trivial)
    (fun {Γ} {Α} {inside} {v} {T} {T_d} {n} {τs} {υs} a_2 a_3 hlenτ hn hlenυ a_4 _ => trivial)
    (fun {Γ} {Α} {inside} {v} {T} {T_d} {αs} {τs} {τf} a_2 a_3 hlenα hlenτ a_4 a_5 a_6 _ _ => trivial)
    (fun {Γ} {Α} {inside} {v} {τ} a_2 => trivial)
    (fun {Γ} {Α} {inside} {v} {n} {C} {τs} {τ} a_2 => trivial)
    (fun {Γ} {Α} {inside} {v} {s} {τ_lit} a_2 => trivial)
    (fun {Γ} {Α} {inside} {v} {τ₀} {τ₁} {s} a_2 a_3 a_4 _ _ => trivial)
    (fun {Γ} {Α} {inside} {v} {T} {T_d} {τs} {V} a_2 a_3 a_4 a_5 a_6 a_7 _ => trivial) t

/- Case analysis on `SubtypeM` with the former rules. -/
derive_unfolded SubtypeM.legacyCases from SubtypeM.legacyCasesRaw unfolding [SubtypeBlock.LegacyCase]

attribute [cases_eliminator] SubtypeM.legacyCases

/-- The case of the former rule `subtype`. -/
def SubtypeBlock.LegacyCase.Forgettable.c42_subtype {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {τ τ' : Ty} (a_2 : SubtypeM a a_1 Γ Α SubtypeMode.regular τ τ') (a_3 : Forgettable a a_1 Γ Α inside τ'), motive Γ Α inside τ (Forgettable.subtype a_2 a_3)

/-- The case of the former rule `var`. -/
def SubtypeBlock.LegacyCase.Forgettable.c43_var {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {name : String} (a_2 : v = Ty.var name) (a_3 : TyVarForget a_1 name), motive Γ Α inside v (Forgettable.var a_2 a_3)

/-- The case of the former rule `box`. -/
def SubtypeBlock.LegacyCase.Forgettable.c44_box {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v τ : Ty} (a_2 : v = Ty.box τ) (a_3 : Forgettable a a_1 Γ Α true τ), motive Γ Α inside v (Forgettable.box a_2 a_3)

/-- The case of the former rule `tuple`. -/
def SubtypeBlock.LegacyCase.Forgettable.c45_tuple {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {τs : List Ty} (a_2 : v = Ty.tuple τs) (a_3 : ∀ (i : ℕ) (hi : i < List.length τs), Forgettable a a_1 Γ Α inside τs[i]), motive Γ Α inside v (Forgettable.tuple a_2 a_3)

/-- The case of the former rule `lit`. -/
def SubtypeBlock.LegacyCase.Forgettable.c46_lit {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {τ_lit : Literal.Ty} (a_2 : v = Ty.lit τ_lit), motive Γ Α inside v (Forgettable.lit a_2)

/-- The case of the former rule `mutBorrow`. -/
def SubtypeBlock.LegacyCase.Forgettable.c47_mutBorrow {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {β : Option Lifetime} {τ_p τ_c : Ty} (a_2 : v = Ty.mutBorrow (β >>= fun a => pure (LftVar.free a)) τ_p τ_c) (a_3 : SubtypeM a a_1 (LftCtx.killOpt Γ β) ∅ SubtypeMode.regular τ_c τ_p) (a_4 : Forgettable a a_1 Γ (LftSet.filterLe Γ β Α) true τ_c), motive Γ Α inside v (Forgettable.mutBorrow a_2 a_3 a_4)

/-- The case of the former rule `shrBorrow`. -/
def SubtypeBlock.LegacyCase.Forgettable.c48_shrBorrow {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {β : Option Lifetime} {τ : Ty} (a_2 : v = Ty.shrBorrow (β >>= fun a => pure (LftVar.free a)) τ), motive Γ Α inside v (Forgettable.shrBorrow a_2)

/-- The case of the former rule `mutLoan`. -/
def SubtypeBlock.LegacyCase.Forgettable.c49_mutLoan {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {β : Option Lifetime} {τ : Ty} (a_2 : v = Ty.mutLoan (β >>= fun a => pure (LftVar.free a)) τ) (a_3 : Forgettable a a_1 Γ Α inside τ) (a_4 : inside = true ∨ LftDead Γ β), motive Γ Α inside v (Forgettable.mutLoan a_2 a_3 a_4)

/-- The case of the former rule `shrLoan`. -/
def SubtypeBlock.LegacyCase.Forgettable.c50_shrLoan {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {β : Option Lifetime} {τ : Ty} (a_2 : v = Ty.shrLoan (β >>= fun a => pure (LftVar.free a)) τ) (a_3 : Forgettable a a_1 Γ (insert β Α) inside τ) (a_4 : inside = true ∨ LftDead Γ β ∨ ∃ γ ∈ Α, LftLe Γ β γ), motive Γ Α inside v (Forgettable.shrLoanOld a_2 a_3 a_4)

/-- The case of the former rule `resBorrow`. -/
def SubtypeBlock.LegacyCase.Forgettable.c51_resBorrow {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {α β : Option Lifetime} {τ_p τ_f : Ty} (a_2 : v = Ty.resBorrow (α >>= fun a => pure (LftVar.free a)) τ_p (β >>= fun a => pure (LftVar.free a)) τ_f) (a_3 : Forgettable a a_1 Γ Α inside (Ty.mutBorrow (β >>= fun a => pure (LftVar.free a)) τ_f τ_p)), motive Γ Α inside v (Forgettable.resBorrow a_2 a_3)

/-- The case of the former rule `resLoan`. -/
def SubtypeBlock.LegacyCase.Forgettable.c52_resLoan {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {α β : Option Lifetime} {τ_p τ_c τ_f : Ty} (a_2 : v = Ty.resLoan (α >>= fun a => pure (LftVar.free a)) τ_p τ_c (β >>= fun a => pure (LftVar.free a)) τ_f) (a_3 : Forgettable a a_1 Γ Α inside (Ty.mutBorrow (α >>= fun a => pure (LftVar.free a)) τ_p τ_c)) (a_4 : Forgettable a a_1 Γ Α inside (Ty.mutLoan (β >>= fun a => pure (LftVar.free a)) τ_f)), motive Γ Α inside v (Forgettable.resLoan a_2 a_3 a_4)

/-- The case of the former rule `adt`. -/
def SubtypeBlock.LegacyCase.Forgettable.c53_adt {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Ty} (a_2 : v = Ty.adt T (List.map LftVar.ofOpt αs) τs) (a_3 : DeclCtx.HasTypeDecl a T T_d) (hlenα : List.length (TypeDecl.lifetimes T_d) = List.length αs) (hlenτ : List.length (TypeDecl.typeVars T_d) = List.length τs) (a_4 : AdtLftForgettable a Γ T αs) (a_5 : ∀ (j : ℕ) (hj : j < List.length τs), TypeDecl.varIsForget T_d j = true → Forgettable a a_1 Γ ∅ false τs[j]), motive Γ Α inside v (Forgettable.adt a_2 a_3 hlenα hlenτ a_4 a_5)

/-- The case of the former rule `cons`. -/
def SubtypeBlock.LegacyCase.Forgettable.c54_cons {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {T : String} {T_d : TypeDecl} {n : ℕ} {τs υs : List Ty} (a_2 : v = Ty.cons T n τs υs) (a_3 : DeclCtx.HasTypeDecl a T T_d) (hlenτ : List.length (TypeDecl.typeVars T_d) = List.length τs) (hn : n < List.length (TypeDecl.constructors T_d)) (hlenυ : List.length υs = List.length (Constructor.fields (TypeDecl.ctor T_d n))) (a_4 : ∀ (k : ℕ) (hk : k < List.length υs), Forgettable a a_1 Γ Α inside υs[k]), motive Γ Α inside v (Forgettable.cons a_2 a_3 hlenτ hn hlenυ a_4)

/-- The case of the former rule `struct`. -/
def SubtypeBlock.LegacyCase.Forgettable.c55_struct {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs τf : List Ty} (a_2 : v = Ty.adt T (List.map LftVar.ofOpt αs) τs) (a_3 : DeclCtx.HasTypeDecl a T T_d) (hlenα : List.length (TypeDecl.lifetimes T_d) = List.length αs) (hlenτ : List.length (TypeDecl.typeVars T_d) = List.length τs) (a_4 : List.length (TypeDecl.constructors T_d) = 1) (a_5 : TypeDecl.fieldTypes T_d 0 αs τs = τf) (a_6 : ∀ (k : ℕ) (hk : k < List.length τf), Forgettable a a_1 Γ Α inside τf[k]), ∀ (hex : T_d.ctorExists 0 = []), motive Γ Α inside v (Forgettable.structOld a_2 a_3 hlenα hlenτ a_4 a_5 a_6 hex)

/-- The case of the former rule `bot`. -/
def SubtypeBlock.LegacyCase.Forgettable.c56_bot {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v τ : Ty} (a_2 : v = Ty.bot τ), motive Γ Α inside v (Forgettable.bot a_2)

/-- The case of the former rule `fnPtr`. -/
def SubtypeBlock.LegacyCase.Forgettable.c57_fnPtr {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {n : ℕ} {C : List LftVarConstraint} {τs : List Ty} {τ : Ty} (a_2 : v = Ty.fnPtr n C τs τ), motive Γ Α inside v (Forgettable.fnPtr a_2)

/-- The case of the former rule `symbolic`. -/
def SubtypeBlock.LegacyCase.Forgettable.c58_symbolic {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Ty} {s : SymbolicId} {τ_lit : Literal.Ty} (a_2 : v = Ty.symbolic s τ_lit), motive Γ Α inside v (Forgettable.symbolic a_2)

/-- The case of the former rule `ifThenElse`. -/
def SubtypeBlock.LegacyCase.Forgettable.c59_ifThenElse {a : DeclCtx} {a_1 : TyVarCtx}
    (motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop) : Prop :=
  ∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v τ₀ τ₁ : Ty} {s : SymbolicId} (a_2 : v = Ty.ifThenElse s τ₀ τ₁) (a_3 : Forgettable a a_1 Γ Α inside τ₀) (a_4 : Forgettable a a_1 Γ Α inside τ₁), motive Γ Α inside v (Forgettable.ifThenElse a_2 a_3 a_4)

theorem Forgettable.legacyCasesRaw {a : DeclCtx} {a_1 : TyVarCtx}
    {motive : (a_2 : LftCtx) → (a_3 : LftSet) → (a_4 : Bool) → (a_5 : Ty) → Forgettable a a_1 a_2 a_3 a_4 a_5 → Prop}
    (subtype : SubtypeBlock.LegacyCase.Forgettable.c42_subtype motive)
    (var : SubtypeBlock.LegacyCase.Forgettable.c43_var motive)
    (box : SubtypeBlock.LegacyCase.Forgettable.c44_box motive)
    (tuple : SubtypeBlock.LegacyCase.Forgettable.c45_tuple motive)
    (lit : SubtypeBlock.LegacyCase.Forgettable.c46_lit motive)
    (mutBorrow : SubtypeBlock.LegacyCase.Forgettable.c47_mutBorrow motive)
    (shrBorrow : SubtypeBlock.LegacyCase.Forgettable.c48_shrBorrow motive)
    (mutLoan : SubtypeBlock.LegacyCase.Forgettable.c49_mutLoan motive)
    (shrLoan : SubtypeBlock.LegacyCase.Forgettable.c50_shrLoan motive)
    (resBorrow : SubtypeBlock.LegacyCase.Forgettable.c51_resBorrow motive)
    (resLoan : SubtypeBlock.LegacyCase.Forgettable.c52_resLoan motive)
    (adt : SubtypeBlock.LegacyCase.Forgettable.c53_adt motive)
    (cons : SubtypeBlock.LegacyCase.Forgettable.c54_cons motive)
    (struct : SubtypeBlock.LegacyCase.Forgettable.c55_struct motive)
    (bot : SubtypeBlock.LegacyCase.Forgettable.c56_bot motive)
    (fnPtr : SubtypeBlock.LegacyCase.Forgettable.c57_fnPtr motive)
    (symbolic : SubtypeBlock.LegacyCase.Forgettable.c58_symbolic motive)
    (ifThenElse : SubtypeBlock.LegacyCase.Forgettable.c59_ifThenElse motive)
    (variants : SubtypeBlock.LegacyCase.Forgettable.c63_variants motive)
    {a_2 : LftCtx} {a_3 : LftSet} {a_4 : Bool} {a_5 : Ty}
    (t : Forgettable a a_1 a_2 a_3 a_4 a_5) : motive a_2 a_3 a_4 a_5 t := by
  refine Forgettable.recOldRaw (motive_1 := fun _ _ _ _ _ _ => True) (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := motive)
    (fun {Γ} {Α} {m} {v₀} {τ} a_2 => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {v₂} a_2 a_3 _ _ => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {lit} a_2 a_3 => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {β} {τ_p} {τ'_p} {τ_c} {τ'_c} a_2 a_3 a_4 a_5 a_6 _ _ => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {β} {τ} {τ'} a_2 a_3 a_4 a_5 _ => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {β} {τ} {τ'} a_2 a_3 a_4 a_5 _ => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {β} {τ} {τ'} a_2 a_3 a_4 a_5 _ => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {α'} {β} {β'} {τ_p} {τ'_p} {τ_f} {τ'_f} a_2 a_3 a_4 a_5 a_6 a_7 _ _ => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {β} {τ_p} {τ_f} a_2 a_3 a_4 a_5 => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {β} {τ_p} {τ_f} a_2 a_3 => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {α'} {β} {β'} {τ_p} {τ'_p} {τ_c} {τ'_c} {τ_f} {τ'_f} a_2 a_3 a_4 a_5 a_6 a_7 a_8 _ _ _ => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {β} {τ_p} {τ_c} {τ_f} a_2 a_3 a_4 a_5 a_6 a_7 _ => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {β} {τ_p} {τ_c} {τ_f} a_2 a_3 a_4 a_5 a_6 a_7 => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {β} {τ} {τ'} a_2 a_3 a_4 a_5 a_6 a_7 _ => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {τ} {τ'} a_2 a_3 a_4 _ => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {τs} {τs'} a_2 a_3 hlen a_4 _ => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {τ} {τ_b} a_2 a_3 a_4 a_5 a_6 _ => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {τ} {τ'} a_2 a_3 a_4 a_5 a_6 _ => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {τ} {τ'} a_2 a_3 a_4 a_5 a_6 _ => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {τ} {τ'} a_2 a_3 a_4 a_5 a_6 _ _ => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {τ} {τ'} a_2 a_3 a_4 _ => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {τ} {τ'} a_2 a_3 a_4 _ => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {τ_0} {τ_p} {τ_c} a_2 a_3 a_4 a_5 a_6 a_7 a_8 _ => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {τ_0} {τ} a_2 a_3 a_4 a_5 a_6 a_7 _ => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {T} {T_d} {αs} {αs'} {τs} {τs'} a_2 a_3 a_4 hlenα a_5 hlenτ a_6 _ => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {T} {n} {τs} {τs'} {υs} {υs'} a_2 a_3 hlenτ a_4 hlenυ a_5 _ => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {T} {T_d} {n} {αs'} {τs} {τs'} {υs} {τf} a_2 a_3 a_4 a_5 hlenτ a_6 a_7 a_8 hlenυ a_9 _ harity _ => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {T} {T_d} {αs} {τs} {τs'} {υs} {τf} a_2 a_3 a_4 a_5 a_6 hlenτ a_7 a_8 hlenυ a_9 _ harity _ => trivial)
    (fun {Γ} {Γ'} {Γ''} {Γ'''} {Α} {m} {τ_fn} {τ'_fn} {γ} {δ} {n} {n'} {C} {C'} {τs} {τs'} {τ} {τ'} {βs} {ιs} a_2 a_3 a_4 a_5 hlen a_6 a_7 a_8 a_9 a_10 a_11 a_12 a_13 a_14 a_15 a_16 _ _ => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {s} {τ_lit} a_2 a_3 a_4 => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {s} {τ_lit} {τ'_lit} a_2 a_3 a_4 a_5 _ => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {τ₀} {τ₁} {τ'₀} {τ'₁} {s} a_2 a_3 a_4 a_5 _ _ => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {T} {T_d} {τs} {τs'} {V} {V'} {σ} a_2 a_3 a_4 hlenτ a_5 a_6 a_7 a_8
        a_9 a_10 a_11 a_12 a_13 a_14 _ => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {T} {T_d} {n} {τs} {υs} {V} a_2 a_3 a_4 a_5 a_6 a_7 => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {T} {T_d} {n} {τs} {τs'} {υs} {υs'} {V} a_2 a_3 hT hV hlenτ a_4 a_5
        a_6 hlenυ a_7 _ => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {T} {T_d} {αs'} {τs} {τs'} {V} {σ} a_2 a_3 a_4 a_5 hlenτ a_6 a_7 a_8
        _ a_9 a_10 a_11 _ => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {τ} {τ'} a_2 a_3 a_4 a_5 _ => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {τ} {τ_p} a_2 a_3 a_4 a_5 => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {τ_0} {τ_p} {τ_c} a_2 a_3 a_4 a_5 a_6 => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {τ_0} {τ} a_2 a_3 a_4 a_5 a_6 => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {τ} {τ'} a_2 a_3 a_4 a_5 _ => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {α'} {β} {β'} {τ_p} {τ'_p} {τ_c} {τ'_c} {τ_f} {τ'_f} a_2 a_3 a_4 a_5 a_6 a_7 a_8 a_9 _ _ => trivial)
    (fun {Γ} {Α} {m} {v₀} {v₁} {α} {β} {τ_p} {τ_c} {τ_f} a_2 a_3 a_4 a_5 a_6 a_7 => trivial)
    (fun {Γ} {m} {τ} {τ'} a_2 _ => trivial)
    (fun {Γ} {m} {τ} {τ'} a_2 _ => trivial)
    (fun {Γ} {m} {τ} {τ'} a_2 a_3 _ _ => trivial)
    (fun {Γ} {Α} {inside} {τ} {τ'} a_2 a_3 _ _ => subtype a_2 a_3)
    (fun {Γ} {Α} {inside} {v} {name} a_2 a_3 => var a_2 a_3)
    (fun {Γ} {Α} {inside} {v} {τ} a_2 a_3 _ => box a_2 a_3)
    (fun {Γ} {Α} {inside} {v} {τs} a_2 a_3 _ => tuple a_2 a_3)
    (fun {Γ} {Α} {inside} {v} {τ_lit} a_2 => lit a_2)
    (fun {Γ} {Α} {inside} {v} {β} {τ_p} {τ_c} a_2 a_3 a_4 _ _ => mutBorrow a_2 a_3 a_4)
    (fun {Γ} {Α} {inside} {v} {β} {τ} a_2 => shrBorrow a_2)
    (fun {Γ} {Α} {inside} {v} {β} {τ} a_2 a_3 a_4 _ => mutLoan a_2 a_3 a_4)
    (fun {Γ} {Α} {inside} {v} {β} {τ} a_2 a_3 a_4 _ => shrLoan a_2 a_3 a_4)
    (fun {Γ} {Α} {inside} {v} {α} {β} {τ_p} {τ_f} a_2 a_3 _ => resBorrow a_2 a_3)
    (fun {Γ} {Α} {inside} {v} {α} {β} {τ_p} {τ_c} {τ_f} a_2 a_3 a_4 _ _ => resLoan a_2 a_3 a_4)
    (fun {Γ} {Α} {inside} {v} {T} {T_d} {αs} {τs} a_2 a_3 hlenα hlenτ a_4 a_5 _ => adt a_2 a_3 hlenα hlenτ a_4 a_5)
    (fun {Γ} {Α} {inside} {v} {T} {T_d} {n} {τs} {υs} a_2 a_3 hlenτ hn hlenυ a_4 _ => cons a_2 a_3 hlenτ hn hlenυ a_4)
    (fun {Γ} {Α} {inside} {v} {T} {T_d} {αs} {τs} {τf} a_2 a_3 hlenα hlenτ a_4 a_5 a_6 _ hex => struct a_2 a_3 hlenα hlenτ a_4 a_5 a_6 hex)
    (fun {Γ} {Α} {inside} {v} {τ} a_2 => bot a_2)
    (fun {Γ} {Α} {inside} {v} {n} {C} {τs} {τ} a_2 => fnPtr a_2)
    (fun {Γ} {Α} {inside} {v} {s} {τ_lit} a_2 => symbolic a_2)
    (fun {Γ} {Α} {inside} {v} {τ₀} {τ₁} {s} a_2 a_3 a_4 _ _ => ifThenElse a_2 a_3 a_4)
    (fun {Γ} {Α} {inside} {v} {T} {T_d} {τs} {V} a_2 a_3 a_4 a_5 a_6 a_7 _ => variants a_2 a_3 a_4
                                                                                a_5 a_6 a_7) t

/- Case analysis on `Forgettable` with the former rules. -/
derive_unfolded Forgettable.legacyCases from Forgettable.legacyCasesRaw unfolding [SubtypeBlock.LegacyCase]

attribute [cases_eliminator] Forgettable.legacyCases

end BorrowCheck.BC

end
