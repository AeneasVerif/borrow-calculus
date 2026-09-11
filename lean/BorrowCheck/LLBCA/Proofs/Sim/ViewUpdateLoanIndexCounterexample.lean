module

public import BorrowCheck.LLBCA.EvalStatement
public import BorrowCheck.LLBCA.ViewUpdate
public import BorrowCheck.LLBCA.Proofs.Sim.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowDep
public import BorrowCheck.LLBCA.Proofs.Sim.PlaceAgreement
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

namespace BorrowCheck.LLBCA.ViewUpdateLoanIndexCounterexample

mutual

/- A live visible loan remains observable when its enclosing target index
   contains only dead lifetimes. Opaque non-data forms are barriers: they
   cannot convert to the unit field or constructor used below. -/
private def ExposedLoan (Γ : BC.LftCtx) : Value → Prop
  | .adt _ _ _ _ _ vs => ExposedLoans Γ vs
  | .tuple vs => ExposedLoans Γ vs
  | .lit _ => False
  | .shrLoan true _ α w => ¬ BC.LftDead Γ α ∨ ExposedLoan Γ w
  | .shrLoan false _ _ w => ExposedLoan Γ w
  | .fakeMutLoan _ w => ExposedLoan Γ w
  | .virtualMutLoan _ α .. => ¬ BC.LftDead Γ (some α)
  | .mutLoan .. => False
  | .cyclicMutLoan .. => False
  | _ => True

private def ExposedLoans (Γ : BC.LftCtx) : List Value → Prop
  | [] => False
  | w :: ws => ExposedLoan Γ w ∨ ExposedLoans Γ ws

end

private theorem exposedLoans_iff {Γ : BC.LftCtx} {vs : List Value} :
    ExposedLoans Γ vs ↔ ∃ i, ∃ hi : i < vs.length, ExposedLoan Γ vs[i] := by
  induction vs with
  | nil => simp [ExposedLoans]
  | cons w ws ih =>
      constructor
      · intro h
        rcases h with hw | hws
        · exact ⟨0, by simp, hw⟩
        · obtain ⟨i, hi, hwi⟩ := ih.mp hws
          exact ⟨i + 1, by simp; omega, hwi⟩
      · rintro ⟨i, hi, hwi⟩
        cases i with
        | zero => exact Or.inl hwi
        | succ i => exact Or.inr (ih.mpr ⟨i, by simp at hi; omega, hwi⟩)

private theorem exposedLoan_shrLoan_dead {Γ : BC.LftCtx} {vis : Bool}
    {ℓ : LoanId} {α : Option Lifetime} {w : Value} (hd : BC.LftDead Γ α) :
    ExposedLoan Γ (.shrLoan vis ℓ α w) ↔ ExposedLoan Γ w := by
  cases vis with
  | false => rfl
  | true => simp [ExposedLoan, hd]

private def DeadIndex (Γ : BC.LftCtx) (Α : BC.LftSet) : Prop :=
  ∀ α ∈ Α, BC.LftDead Γ α

private theorem deadIndex_insert {Γ : BC.LftCtx} {Α : BC.LftSet}
    {α : Option Lifetime} (hΑ : DeadIndex Γ Α) (hd : BC.LftDead Γ α) :
    DeadIndex Γ (insert α Α) := by
  intro β hβ
  rcases Finset.mem_insert.mp hβ with rfl | hβ
  · exact hd
  · exact hΑ β hβ

private theorem subtype_exposed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {w w' : Value}
    (h : Subtype D Δ Γ Α Λ w w') :
    DeadIndex Γ Α → ExposedLoan Γ w → ExposedLoan Γ w' := by
  apply Subtype.rec (t := h)
    (motive_1 := fun Α _ w w' _ => DeadIndex Γ Α → ExposedLoan Γ w → ExposedLoan Γ w')
    (motive_2 := fun _ _ _ _ => True)
  case refl =>
    intros
    subst_vars
    assumption
  case transRule =>
    intro Α Λ w₀ w₁ w₂ h₀ h₁ ih₀ ih₁ hΑ hmark
    exact ih₁ hΑ (ih₀ hΑ hmark)
  case mutBorrow => intros; subst_vars; trivial
  case cyclicMutBorrow => intros; subst_vars; trivial
  case deadMutBorrow => intros; subst_vars; trivial
  case shrBorrow => intros; subst_vars; trivial
  case deadShrBorrow => intros; subst_vars; trivial
  case mutLoan => intros; subst_vars; assumption
  case cyclicMutLoan => intros; subst_vars; assumption
  case virtualMutLoan =>
    intros
    subst_vars
    rename_i hmark
    intro hdead
    apply hmark
    exact BC.LftDead.leDead hdead (by assumption)
  case fakeMutLoan =>
    intros
    subst_vars
    apply (by assumption : DeadIndex Γ _ → ExposedLoan Γ _ → ExposedLoan Γ _)
    · assumption
    · assumption
  case virtualMutLoanDeadLeft =>
    intros
    subst_vars
    rename_i hmark
    exact (hmark (by assumption)).elim
  case fakeMutLoanDeadLeft =>
    intros
    subst_vars
    apply (by assumption : DeadIndex Γ _ → ExposedLoan Γ _ → ExposedLoan Γ _)
    · assumption
    · assumption
  case shrLoan =>
    intro Α Λ w₀ w₁ w w' vis vis' ℓ α β hv hw hle hhide hsub ih hΑ hmark
    subst w₀
    subst w₁
    cases vis' with
    | false =>
        have hdβ : BC.LftDead Γ β := by
          rcases hhide rfl with hd | ⟨γ, hγ, hle⟩
          · exact hd
          · exact .leDead (hΑ γ hγ) hle
        have hdα := BC.LftDead.leDead hdβ hle
        exact ih hΑ ((exposedLoan_shrLoan_dead hdα).mp hmark)
    | true =>
        by_cases hdβ : BC.LftDead Γ β
        · have hdα := BC.LftDead.leDead hdβ hle
          exact Or.inr (ih (deadIndex_insert hΑ hdβ)
            ((exposedLoan_shrLoan_dead hdα).mp hmark))
        · exact Or.inl hdβ
  case shrLoanDeadLeft =>
    intro Α Λ w₀ w₁ w vis ℓ α hv hd hsub ih hΑ hmark
    subst w₀
    exact ih hΑ ((exposedLoan_shrLoan_dead hd).mp hmark)
  case box => intros; subst_vars; trivial
  case tuple =>
    intro Α Λ w w' vs vs' hv hw hlen hfields ih hΑ hmark
    subst w
    subst w'
    obtain ⟨i, hi, hmark⟩ := exposedLoans_iff.mp hmark
    exact exposedLoans_iff.mpr ⟨i, by omega, ih i hi hΑ hmark⟩
  case adt =>
    intro Α Λ w w' T n cons cons' αs αs' τs τs' vs vs'
      hv hw hhead hlen hfields htyped hidx ih hΑ hmark
    subst w
    subst w'
    obtain ⟨i, hi, hmark⟩ := exposedLoans_iff.mp hmark
    exact exposedLoans_iff.mpr ⟨i, by omega, ih i hi hΑ hmark⟩
  case bot => intros; subst_vars; trivial
  case botBotEmpty => intros; subst_vars; trivial
  case botBotValue => intros; subst_vars; trivial
  case mutBorrowDeadRight => intros; subst_vars; trivial
  case shrBorrowDeadRight => intros; subst_vars; trivial
  case virtualMutLoanRight =>
    intros
    subst_vars
    intro hdead
    exact hdead.not_live (by assumption)
  case fakeMutLoanRight =>
    intros
    subst_vars
    apply (by assumption : DeadIndex Γ _ → ExposedLoan Γ _ → ExposedLoan Γ _)
    · assumption
    · assumption
  case shrLoanRight =>
    intro Α Λ w₀ w₁ w w' vis ℓ α hv hw hf hf' hhide hsub ih hΑ hmark
    subst w₀
    subst w₁
    cases vis with
    | false => exact ih hΑ hmark
    | true =>
        by_cases hd : BC.LftDead Γ α
        · exact Or.inr (ih (deadIndex_insert hΑ hd) hmark)
        · exact Or.inl hd
  case lit => intros; trivial
  case var => intros; trivial
  case tuple => intros; trivial
  case mutBorrow => intros; trivial
  case cyclicMutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case cyclicMutLoan => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case shrLoan => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial
  case adt => intros; trivial

mutual

private def DataBarrier : BC.Value → Prop
  | .tuple τs => DataBarriers τs
  | .cons _ _ _ _ τs => DataBarriers τs
  | .lit _ => False
  | _ => True

private def DataBarriers : List BC.Value → Prop
  | [] => False
  | τ :: τs => DataBarrier τ ∨ DataBarriers τs

end

private theorem dataBarriers_iff {τs : List BC.Value} :
    DataBarriers τs ↔ ∃ i, ∃ hi : i < τs.length, DataBarrier τs[i] := by
  induction τs with
  | nil => simp [DataBarriers]
  | cons τ τs ih =>
      constructor
      · intro h
        rcases h with hτ | hτs
        · exact ⟨0, by simp, hτ⟩
        · obtain ⟨i, hi, hτi⟩ := ih.mp hτs
          exact ⟨i + 1, by simp; omega, hτi⟩
      · rintro ⟨i, hi, hτi⟩
        cases i with
        | zero => exact Or.inl hτi
        | succ i => exact Or.inr (ih.mpr ⟨i, by simp at hi; omega, hτi⟩)

private theorem conversion_barrier {Γ : BC.LftCtx} {w : Value} {τ : BC.Value}
    (h : ToBC w τ) : ExposedLoan Γ w → DataBarrier τ := by
  induction h with
  | lit hv hτ =>
      subst_vars
      intro hmark
      exact hmark.elim
  | var hv hτ => subst_vars; intro; trivial
  | tuple hv hτ hlen hfields ih =>
      subst_vars
      intro hmark
      obtain ⟨i, hi, hmark⟩ := exposedLoans_iff.mp hmark
      exact dataBarriers_iff.mpr ⟨i, by omega, ih i hi hmark⟩
  | mutLoanVisible hv hτ => subst_vars; intro; trivial
  | mutLoanHidden hv hτ =>
      subst_vars
      intro hmark
      exact hmark.elim
  | mutBorrow hv hinner hτ ih => subst_vars; intro; trivial
  | adt hv hτ => subst_vars; intro; trivial
  | cons hv hlen hfields hτ ih =>
      subst_vars
      intro hmark
      obtain ⟨i, hi, hmark⟩ := exposedLoans_iff.mp hmark
      exact dataBarriers_iff.mpr ⟨i, by omega, ih i hi hmark⟩
  | deadMutBorrow hv hτ => subst_vars; intro; trivial
  | virtualMutLoan hv hτ => subst_vars; intro; trivial
  | cyclicMutLoanVisible hv hτ => subst_vars; intro; trivial
  | cyclicMutLoanHidden hv hτ =>
      subst_vars
      intro hmark
      exact hmark.elim
  | cyclicMutBorrow hv hτ => subst_vars; intro; trivial
  | fakeMutLoan hv hinner hτ ih => subst_vars; intro; trivial
  | shrLoanVisible hv hinner hτ ih => subst_vars; intro; trivial
  | shrLoanHidden hv hinner hτ ih =>
      subst_vars
      exact ih
  | shrBorrow hv hτ => subst_vars; intro; trivial
  | deadShrBorrow hv hτ => subst_vars; intro; trivial
  | box hv hinner hτ ih => subst_vars; intro; trivial
  | bot hv hτ => subst_vars; intro; trivial

private def Γ : BC.LftCtx :=
  ⟨{⟨"a"⟩}, ∅, ∅, by simp, by simp⟩

private def T_d : BC.TypeDecl :=
  { BC.TypeDecl.default with constructors := [⟨[.tuple []]⟩] }

private def D : BC.DeclCtx := ⟨fun T => if T = "T" then some T_d else none, fun _ => none⟩

private def v : Value :=
  .adt "T" (some 0) false [] [] [.shrLoan true ⟨1⟩ (some ⟨"a"⟩) (.tuple [])]

private def Ω : Env :=
  ⟨[.binding ⟨.named "x", .tuple []⟩ (.shrLoan true ⟨0⟩ (some ⟨"a"⟩) v)]⟩

private theorem context_order {α β : Option Lifetime} (h : BC.LftLe Γ α β) :
    α = some ⟨"a"⟩ → β = some ⟨"a"⟩ := by
  intro hα
  exact BC.LftLe.eq_of_no_outgoing (Γ := Γ)
    (by simp [BC.LftLive, Γ]) (by simp [Γ]) h hα

private theorem no_widening {w : Value}
    (hsub : Subtype D TyVarCtx.empty Γ ∅ Ω.loanSet v w)
    (hto : ToBC w (.cons "T" 0 [] [] [.tuple []])) : False := by
  have hmark : ExposedLoan Γ v := by
    refine Or.inl (Or.inl ?_)
    intro hdead
    exact hdead.not_live (by simp [BC.LftLive, Γ])
  have hmark' := subtype_exposed hsub (by simp [DeadIndex]) hmark
  simpa [DataBarrier, DataBarriers] using conversion_barrier hto hmark'

private theorem decls_wf : D.WellFormed := by
  constructor
  · intro T Td hT
    have hTd : some T_d = some Td := by
      change (if T = "T" then some T_d else none) = some Td at hT
      split at hT
      · exact hT
      · cases hT
    have heq : T_d = Td := Option.some.inj hTd
    subst Td
    simp [BC.TypeDecl.WellFormed, BC.TypeDecl.Consistent,
      BC.TypeDecl.WellFormedCtors, BC.TypeDecl.WfVarianceCond,
      BC.TypeDecl.WfMoveable, BC.TypeDecl.WfForgettable,
      BC.TypeDecl.WfLftConstraints, T_d, BC.TypeDecl.default,
      BC.Value.allLifetimes, BC.Value.typeVars, BC.Value.noEmptyLifetime,
      BC.WfEndable, BC.WfEndables]
    exact .tuple rfl (by simp)
  · intro f fd hf
    cases hf

private theorem value_wf :
    v.WellFormed D TyVarCtx.empty Γ {some ⟨"a"⟩} := by
  simp [v, Value.WellFormed, Values.WellFormed,
    BC.DeclCtx.HasTypeDecl, D, T_d, BC.TypeDecl.default,
    BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor, BC.Value.WellFormed, BC.Value.substDecl]
  have hto : ToBC (.shrLoan true ⟨1⟩ (some ⟨"a"⟩) (.tuple []))
      (.shrLoan (some ⟨"a"⟩) (.tuple [])) :=
    .shrLoanVisible rfl (.tuple rfl rfl rfl (by simp)) rfl
  constructor
  · exact ⟨_, hto, .shrLoan rfl (.refl rfl)⟩
  · exact ⟨_, hto, .shrLoanSubsumed (β := some ⟨"a"⟩)
      rfl rfl (by simp) (.refl rfl) (.refl rfl)⟩

private theorem read_unit {P : PathElems} {w : Value} (h : Read (.tuple []) P w) :
    P = [] ∧ w = .tuple [] := by
  cases h with
  | base hP hw => exact ⟨hP, hw⟩
  | fieldTuple hv hi hP hrec =>
      cases hv
      simp at hi
  | var hv hP hrec
  | derefBox hv hP hrec
  | derefMutBorrow hv hP hrec
  | deadMutBorrow hv hP hrec
  | deadShrBorrow hv hP hrec
  | cyclicMutBorrow hv hP hrec
  | virtualMutLoan hv hP hrec
  | fakeMutLoan hv hP hrec
  | bot hv hP hrec
  | shrLoan hv hP hrec
  | fieldAdt hv hi hP hrec => cases hv

private theorem read_inner {vis : Bool} {P : PathElems} {w : Value}
    (h : Read (.shrLoan vis ⟨1⟩ (some ⟨"a"⟩) (.tuple [])) P w) :
    (P = [] ∧ w = .shrLoan vis ⟨1⟩ (some ⟨"a"⟩) (.tuple [])) ∨
    (P = [.loan] ∧ w = .tuple []) := by
  cases h with
  | base hP hw => exact Or.inl ⟨hP, hw⟩
  | shrLoan hv hP hrec =>
      cases hv
      obtain ⟨rfl, rfl⟩ := read_unit hrec
      exact Or.inr ⟨hP, rfl⟩
  | var hv hP hrec
  | derefBox hv hP hrec
  | derefMutBorrow hv hP hrec
  | deadMutBorrow hv hP hrec
  | deadShrBorrow hv hP hrec
  | cyclicMutBorrow hv hP hrec
  | virtualMutLoan hv hP hrec
  | fakeMutLoan hv hP hrec
  | bot hv hP hrec
  | fieldTuple hv hi hP hrec
  | fieldAdt hv hi hP hrec => cases hv

private theorem read_value {cons vis : Bool} {P : PathElems} {w : Value}
    (h : Read (.adt "T" (some 0) cons [] []
      [.shrLoan vis ⟨1⟩ (some ⟨"a"⟩) (.tuple [])]) P w) :
    (P = [] ∧ w = .adt "T" (some 0) cons [] []
      [.shrLoan vis ⟨1⟩ (some ⟨"a"⟩) (.tuple [])]) ∨
    (P = [.field 0] ∧ w = .shrLoan vis ⟨1⟩ (some ⟨"a"⟩) (.tuple [])) ∨
    (P = [.field 0, .loan] ∧ w = .tuple []) := by
  cases h with
  | base hP hw => exact Or.inl ⟨hP, hw⟩
  | fieldAdt hv hi hP hrec =>
      rename_i f Pi
      cases hv
      have hf : f = 0 := by
        have hf := (List.getElem?_eq_some_iff.mp hi).1
        simpa using hf
      subst f
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      rcases read_inner hrec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨hP, rfl⟩)
      · exact Or.inr (Or.inr ⟨hP, rfl⟩)
  | var hv hP hrec
  | derefBox hv hP hrec
  | derefMutBorrow hv hP hrec
  | deadMutBorrow hv hP hrec
  | deadShrBorrow hv hP hrec
  | cyclicMutBorrow hv hP hrec
  | virtualMutLoan hv hP hrec
  | fakeMutLoan hv hP hrec
  | bot hv hP hrec
  | shrLoan hv hP hrec
  | fieldTuple hv hi hP hrec => cases hv

private theorem read_outer {cons vis : Bool} {P : PathElems} {w : Value}
    (h : Read (.shrLoan true ⟨0⟩ (some ⟨"a"⟩)
      (.adt "T" (some 0) cons [] []
        [.shrLoan vis ⟨1⟩ (some ⟨"a"⟩) (.tuple [])])) P w) :
    (P = [] ∧ w = .shrLoan true ⟨0⟩ (some ⟨"a"⟩)
      (.adt "T" (some 0) cons [] []
        [.shrLoan vis ⟨1⟩ (some ⟨"a"⟩) (.tuple [])])) ∨
    (P = [.loan] ∧ w = .adt "T" (some 0) cons [] []
      [.shrLoan vis ⟨1⟩ (some ⟨"a"⟩) (.tuple [])]) ∨
    (P = [.loan, .field 0] ∧ w = .shrLoan vis ⟨1⟩ (some ⟨"a"⟩) (.tuple [])) ∨
    (P = [.loan, .field 0, .loan] ∧ w = .tuple []) := by
  cases h with
  | base hP hw => exact Or.inl ⟨hP, hw⟩
  | shrLoan hv hP hrec =>
      cases hv
      rcases read_value hrec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨hP, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hP, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hP, rfl⟩))
  | var hv hP hrec
  | derefBox hv hP hrec
  | derefMutBorrow hv hP hrec
  | deadMutBorrow hv hP hrec
  | deadShrBorrow hv hP hrec
  | cyclicMutBorrow hv hP hrec
  | virtualMutLoan hv hP hrec
  | fakeMutLoan hv hP hrec
  | bot hv hP hrec
  | fieldTuple hv hi hP hrec
  | fieldAdt hv hi hP hrec => cases hv

private theorem envRead_cases {π : Path} {w : Value} (h : EnvRead Ω π w) :
    (π = ⟨0, []⟩ ∧ w = .shrLoan true ⟨0⟩ (some ⟨"a"⟩) v) ∨
    (π = ⟨0, [.loan]⟩ ∧ w = v) ∨
    (π = ⟨0, [.loan, .field 0]⟩ ∧
      w = .shrLoan true ⟨1⟩ (some ⟨"a"⟩) (.tuple [])) ∨
    (π = ⟨0, [.loan, .field 0, .loan]⟩ ∧ w = .tuple []) := by
  obtain ⟨i, P⟩ := π
  cases h with
  | base hlook hr =>
      cases i with
      | zero =>
          have heq : some (Value.shrLoan true ⟨0⟩ (some ⟨"a"⟩) v) = _ := hlook
          cases Option.some.inj heq
          rcases read_outer hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      | succ i => simp [Ω, Env.lookup, Env.bindings] at hlook

private theorem invariant : Env.SimInvariant D TyVarCtx.empty Γ [] Ω := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Env.consAnonList_nil]
    refine
      { declsWf := decls_wf
        tyVarsWf := TyVarCtx.WellFormed.empty _ _
        bindingsWf := ?_
        mlToMb := ?_
        mbToMl := ?_
        cmlToCmb := ?_
        cmbToCml := ?_
        loanUnique := ?_
        borrowUnique := ?_
        sbToSl := ?_
        allLive := ?_ }
    · intro b hb
      simp only [Ω, Env.bindings, List.filterMap_cons, List.filterMap_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hb
      subst b
      exact ⟨by simp, value_wf⟩
    · intro π vis ℓ α₀ α τ_f τs hr
      rcases envRead_cases hr with ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩
      · cases heq
      · cases heq
      · cases heq
      · cases heq
    · intro π ℓ α₀ α τ_p w hr
      rcases envRead_cases hr with ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩
      · cases heq
      · cases heq
      · cases heq
      · cases heq
    · intro π vis ℓ α τ_f τs hr
      rcases envRead_cases hr with ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩
      · cases heq
      · cases heq
      · cases heq
      · cases heq
    · intro π ℓ α τ_p τ_c w hr
      rcases envRead_cases hr with ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩
      · cases heq
      · cases heq
      · cases heq
      · cases heq
    · intro π π' ℓ w w' hr hr' hid hid'
      rcases envRead_cases hr with ⟨rfl, rfl⟩ | ⟨-, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, rfl⟩
      · rcases envRead_cases hr' with ⟨rfl, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
        · rfl
        · cases hid'
        · cases hid
          cases hid'
        · cases hid'
      · cases hid
      · rcases envRead_cases hr' with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, rfl⟩
        · cases hid
          cases hid'
        · cases hid'
        · rfl
        · cases hid'
      · cases hid
    · intro π π' ℓ w w' hr hr' hid hid'
      rcases envRead_cases hr with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
      · cases hid
      · cases hid
      · cases hid
      · cases hid
    · intro π ℓ P α₀ τ₀ α τ hr
      rcases envRead_cases hr with ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩
      · cases heq
      · cases heq
      · cases heq
      · cases heq
    · intro b hb
      simp only [Ω, Env.bindings, List.filterMap_cons, List.filterMap_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hb
      subst b
      simp [Value.AllValidLifetimes, Values.AllValidLifetimes,
        BC.LftLiveOpt, BC.LftLive, Γ, v]
  · intro b w hb hbad
    simp [Ω, Env.bindings] at hb
    obtain ⟨rfl, rfl⟩ := hb
    cases hbad
  · simp [Env.OuterFramesFrozen, Ω, Env.outFrames, Env.bindings]
  · rw [Env.consAnonList_nil]
    intro π vis ℓ α τ_f τs hr
    rcases envRead_cases hr with ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩
    · cases heq
    · cases heq
    · cases heq
    · cases heq

private theorem acyclic : Ω.BorrowDepAcyclic := by
  have noEdge : ∀ {ℓ ℓ' n}, DirectBorrowDep Ω ℓ ℓ' n → False := by
    intro ℓ ℓ' n hedge
    cases hedge with
    | borrow hr hid hinner htarget hn
    | loan hr hid hinner htarget hn =>
        rcases envRead_cases hr with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
        · cases hid
        · cases hid
        · cases hid
        · cases hid
  have noDep : ∀ {ℓ ℓ' n}, BorrowDep Ω ℓ ℓ' n → False := by
    intro ℓ ℓ' n hdep
    induction hdep with
    | single hedge => exact noEdge hedge
    | trans hn hfirst hsecond ihfirst ihsecond => exact ihfirst
  intro ℓ n hdep
  exact (noDep hdep).elim

private def Ω_c : BC.Env :=
  Ω.toBC.update 0 (.shrLoan (some ⟨"a"⟩) (.cons "T" 0 [] [] [.tuple []]))

private theorem access :
    BC.EnvAccess Γ Ω.toBC ⟨"x", []⟩ .immut (.adt "T" [] []) ⟨0, [.loan]⟩ :=
  .base rfl rfl (.enterSharedLoan (by simp only [v, Value.toBC]; rfl)
    (by simp) rfl rfl (.base rfl rfl rfl)) rfl

private theorem place :
    Place Γ Ω ⟨"x", []⟩ .immut v ⟨0, [.loan]⟩ :=
  .base rfl rfl (.enterSharedLoan rfl (by simp) (.base rfl rfl))

private theorem write :
    BC.EnvWrite Ω.toBC ⟨0, [.loan]⟩ (.cons "T" 0 [] [] [.tuple []]) Ω_c :=
  .base rfl (.shrLoan (by simp only [Value.toBC]; rfl) rfl rfl (.base rfl rfl)) rfl

/-- LEGACY empty-index obstruction, with all finite-context and input-invariant
    assumptions preserved. It does not refute indexed physical update: the
    enclosing lifetime is now supplied by that judgement's descent. -/
theorem counterexample :
    ∃ (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
      (Ω : Env) (Ω_c : BC.Env) (p : BC.Place) (π : BC.Path)
      (T : String) (T_d : BC.TypeDecl) (c : Nat) (cons : Bool)
      (αs αs₀ : List (Option Lifetime)) (τs τs₀ : List BC.Value)
      (vs : List Value) (π_v : Path),
      (Γ.live : Set Lifetime).Finite ∧ (Γ.frozen : Set Lifetime).Finite ∧
      (Γ.constraints : Set BC.LftConstraint).Finite ∧
      D.WellFormed ∧ Env.SimInvariant D Δ Γ [] Ω ∧ Ω.BorrowDepAcyclic ∧
      BC.EnvAccess Γ Ω.toBC p .immut (.adt T αs τs) π ∧
      D.HasTypeDecl T T_d ∧
      Place Γ Ω p .immut (.adt T (some c) cons αs₀ τs₀ vs) π_v ∧
      BC.EnvWrite Ω.toBC π (.cons T c αs τs (T_d.fieldTypes c αs τs)) Ω_c ∧
      ¬ ∃ v' : Value,
        Subtype D Δ Γ ∅ Ω.loanSet (.adt T (some c) cons αs₀ τs₀ vs) v' ∧
        ToBC v' (.cons T c αs τs (T_d.fieldTypes c αs τs)) := by
  refine ⟨D, TyVarCtx.empty, Γ, Ω, Ω_c, ⟨"x", []⟩, ⟨0, [.loan]⟩, "T", T_d,
    0, false, [], [], [], [], [.shrLoan true ⟨1⟩ (some ⟨"a"⟩) (.tuple [])],
    ⟨0, [.loan]⟩, Γ.live.finite_toSet, Γ.frozen.finite_toSet, Γ.constraints.finite_toSet,
    decls_wf, invariant, acyclic, access, rfl, place, ?_, ?_⟩
  · simpa [T_d, BC.TypeDecl.default, BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor,
      BC.Value.substDecl] using write
  · rintro ⟨w, hsub, hto⟩
    apply no_widening hsub
    simpa [T_d, BC.TypeDecl.default, BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor,
      BC.Value.substDecl] using hto

private theorem access_types {τ : BC.Value} {π : BC.Path}
    (h : BC.EnvAccess Γ Ω.toBC ⟨"x", []⟩ .immut τ π) :
    τ = .shrLoan (some ⟨"a"⟩) (.adt "T" [] []) ∨ τ = .adt "T" [] [] := by
  cases h with
  | @base i τ₀ Pi hfind hlook hacc hπ =>
      have hi : (some 0 : Option Nat) = some i := hfind
      cases Option.some.inj hi
      have hroot : τ₀ = .shrLoan (some ⟨"a"⟩) (.adt "T" [] []) := by
        simpa [Ω, Env.toBC, Env.curFrame, Env.bindings, bindingsToBC,
          BC.Env.lookup, v, Value.toBC] using hlook.symm
      subst τ₀
      cases hacc with
      | base hP hτ hPi => exact Or.inl hτ
      | enterSharedLoan hv hk hP hPi hinner =>
          cases hv
          cases hP
          cases hinner with
          | base hP hτ hPi => exact Or.inr hτ
          | derefBox hv hP hPi hinner
          | derefMutBorrow hv hP hPi hk hinner
          | derefSharedBorrow hv hP hPi hk hinner
          | enterMutableLoan hv hd hP hPi hinner
          | enterSharedLoan hv hk hP hPi hinner
          | fieldTuple hv hi hP hPi hinner
          | fieldCons hv hi hP hPi hinner => cases hv
      | derefBox hv hP hPi hinner
      | derefMutBorrow hv hP hPi hk hinner
      | derefSharedBorrow hv hP hPi hk hinner
      | enterMutableLoan hv hd hP hPi hinner
      | fieldTuple hv hi hP hPi hinner
      | fieldCons hv hi hP hPi hinner => cases hv

private theorem bc_evaluation :
    BC.EvalStmt D TyVarCtx.empty.toBC Γ Ω.toBC
      (.match ⟨"x", []⟩ [(0, [])]) {.state .unit Γ Ω_c} := by
  refine .matchAdt (Ωs := fun _ => Ω_c) (outs := fun _ => {.state .unit Γ Ω_c})
    rfl access rfl (by simp [T_d]) ?_ ?_ ?_ ?_
  · intro n hn
    have hn0 : n = 0 := by simpa [T_d] using hn
    subst n
    exact ⟨(0, []), by simp, rfl⟩
  · intro k br hget
    have hbr : br = (0, []) := List.mem_singleton.mp (List.mem_of_getElem? hget)
    subst br
    simpa [T_d, BC.TypeDecl.default, BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor,
      BC.Value.substDecl] using write
  · intro k br hget
    have hbr : br = (0, []) := List.mem_singleton.mp (List.mem_of_getElem? hget)
    subst br
    exact .empty rfl .refl rfl
  · intro k br hget
    exact Set.Subset.rfl

private def v_out : Value :=
  .adt "T" (some 0) true [] []
    [.shrLoan false ⟨1⟩ (some ⟨"a"⟩) (.tuple [])]

private def Ω_out : Env :=
  ⟨[.binding ⟨.named "x", .tuple []⟩ (.shrLoan true ⟨0⟩ (some ⟨"a"⟩) v_out)]⟩

private theorem indexed_widening :
    Subtype D TyVarCtx.empty Γ {some ⟨"a"⟩} Ω.loanSet v v_out ∧
      ToBC v_out (.cons "T" 0 [] [] [.tuple []]) := by
  constructor
  · refine .adt rfl rfl (.refl rfl) rfl ?_ (by simp) (by simp)
    intro k hk
    have hk0 : k = 0 := by simpa using hk
    subst k
    exact .shrLoan rfl rfl (.refl rfl)
      (fun _ => Or.inr ⟨some ⟨"a"⟩, by simp, .refl rfl⟩) (.refl rfl)
  · refine .cons rfl rfl ?_ rfl
    intro k hk
    have hk0 : k = 0 := by simpa using hk
    subst k
    exact .shrLoanHidden rfl (.tuple rfl rfl rfl (by simp)) rfl

private theorem indexed_update :
    UpdateViewPlace D TyVarCtx.empty Γ Ω ⟨"x", []⟩
      (.cons "T" 0 [] [] [.tuple []]) Ω_out ∧ Ω_out.toBC = Ω_c := by
  obtain ⟨hsub, hto⟩ := indexed_widening
  constructor
  · refine .place (v' := .shrLoan true ⟨0⟩ (some ⟨"a"⟩) v_out)
      rfl rfl (.enterShrLoan rfl ?_ rfl)
      (.base rfl (.base rfl rfl) (by simp [Ω, Ω_out, Env.update, Env.updateElems]))
    exact .base rfl (by simp [v, Value.IsSharedLoan])
      (by simp [v, Value.IsFakeMutLoan]) hsub hto
  · simp [Ω, Ω_out, Ω_c, Env.toBC, Env.curFrame,
      Env.bindings, bindingsToBC, BC.Env.update, Value.toBC, hto.toBC_eq]

private theorem root_out_wf :
    (Value.shrLoan true ⟨0⟩ (some ⟨"a"⟩) v_out).WellFormed D TyVarCtx.empty Γ ∅ := by
  refine ⟨by simp, ?_⟩
  simp [v_out, Value.WellFormed, Values.WellFormed,
    BC.DeclCtx.HasTypeDecl, D, T_d, BC.TypeDecl.default,
    BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor, BC.Value.WellFormed, BC.Value.substDecl]
  constructor
  · exact ⟨.tuple [], .shrLoanHidden rfl (.tuple rfl rfl rfl (by simp)) rfl,
      .refl rfl⟩
  · exact ⟨.refl rfl, by simp [BC.LftLive, Γ]⟩

private theorem output_refinement :
    Refine D TyVarCtx.empty Γ Ω Ω_out ∧
      Env.SimInvariant D TyVarCtx.empty Γ [] Ω_out := by
  have hΩ : Env.WellFormedAndLive D TyVarCtx.empty Γ Ω := by
    simpa only [Env.consAnonList_nil] using invariant.core.wellFormedAndLive
  have hclosed : Ω.ClosedCycles := by
    have h : (Env.consAnonList [] Ω).ClosedCycles := invariant.closedCycles
    rwa [Env.consAnonList_nil] at h
  have hmem : (⟨0⟩ : LoanId) ∈ Ω.loanSet := by decide
  have hsub : Subtype D TyVarCtx.empty Γ ∅ Ω.loanSet
      (.shrLoan true ⟨0⟩ (some ⟨"a"⟩) v)
      (.shrLoan true ⟨0⟩ (some ⟨"a"⟩) v_out) := by
    refine .shrLoan rfl rfl (.refl rfl) (by intro h; cases h) ?_
    simpa [Finset.insert_eq_of_mem hmem] using indexed_widening.1
  have hret : BindingRetargets D TyVarCtx.empty Γ Ω
      (⟨.named "x", .tuple []⟩, .shrLoan true ⟨0⟩ (some ⟨"a"⟩) v)
      (⟨.named "x", .tuple []⟩, .shrLoan true ⟨0⟩ (some ⟨"a"⟩) v_out) := by
    refine ⟨rfl, (by intro h; cases h), hsub, ?_, root_out_wf,
      root_out_wf.mutLoanLinked, ?_, ?_⟩
    · simp [Value.AllValidLifetimes, Values.AllValidLifetimes,
        BC.LftLiveOpt, BC.LftLive, Γ, v_out]
    · intro Q ℓ α₀ α τ_p v_c hr
      rcases read_outer hr with ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩
      · cases heq
      · cases heq
      · cases heq
      · cases heq
    · intro Q ℓ P α₀ τ₀ α τ hr
      rcases read_outer hr with ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩
      · cases heq
      · cases heq
      · cases heq
      · cases heq
  have hinv : Env.SimInvariant D TyVarCtx.empty Γ [] Ω_out :=
    RetargetedBindings.simInvariant_of_permissive decls_wf hΩ.mono_allowDead
    invariant.core.anonDroppable hclosed
    (by simp [Env.OuterFramesFrozen, Ω_out, Env.outFrames, Env.bindings])
    (.cons hret hsub .nil)
  refine ⟨?_, hinv⟩
  obtain ⟨hb, hd, hs, hal, hwf, hml, hmb, hsb⟩ := hret
  refine .step (.physical (i := 0) rfl hs ?_
    (.base rfl (.base rfl rfl) (by simp [Ω, Ω_out, Env.update, Env.updateElems])))
    (.refl rfl)
  refine ⟨⟨.named "x", .tuple []⟩,
    .shrLoan true ⟨0⟩ (some ⟨"a"⟩) v, rfl, hwf, hal, hmb, hsb, ?_, ?_⟩
  · intro h
    cases h
  · intro h
    simp [Ω, Env.curFrame, Env.bindings] at h

private theorem output_invariant : Env.SimInvariant D TyVarCtx.empty Γ [] Ω_out :=
  output_refinement.2

private theorem output_acyclic : Ω_out.BorrowDepAcyclic := by
  have noBorrow {π : Path} {w : Value} (hr : EnvRead Ω_out π w) :
      w.toMutOrCyclicBorrow = none := by
    cases hr with
    | base hlookup hread =>
        obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlookup
        simp [Ω_out, Env.bindings] at hmem
        obtain ⟨rfl, rfl⟩ := hmem
        rcases read_outer hread with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
        · rfl
        · rfl
        · rfl
        · rfl
  have noEdge : ∀ {ℓ ℓ' n}, DirectBorrowDep Ω_out ℓ ℓ' n → False := by
    intro ℓ ℓ' n hedge
    cases hedge with
    | borrow hr hid hinner htarget hn
    | loan hr hid hinner htarget hn =>
        rw [noBorrow hr] at hid
        cases hid
  have noDep : ∀ {ℓ ℓ' n}, BorrowDep Ω_out ℓ ℓ' n → False := by
    intro ℓ ℓ' n hdep
    induction hdep with
    | single hedge => exact noEdge hedge
    | trans hn hfirst hsecond ihfirst ihsecond => exact ihfirst
  intro ℓ n hdep
  exact (noDep hdep).elim

private theorem indexed_evaluation (n : Nat) :
    ∃ Ω_l, EvalStmt D TyVarCtx.empty Γ Ω n
      (.match ⟨"x", []⟩ [(0, [])]) (.state .unit Γ Ω_l) ∧
      Env.SimInvariant D TyVarCtx.empty Γ [] Ω_l ∧
      Ω_l.BorrowDepAcyclic ∧ Ω_l.toBC = Ω_c := by
  have heq := indexed_update.2
  refine ⟨Ω_out, .matchAdt (T_d := T_d) (l := 0) rfl access place rfl rfl ?_ ?_
    output_refinement.1 heq (.empty rfl .refl rfl),
    output_invariant, output_acyclic, heq⟩
  · simp only [T_d, BC.TypeDecl.default, BC.TypeDecl.fieldTypes,
      BC.TypeDecl.ctor, BC.Value.substDecl, List.getElem?_cons_zero,
      Option.getD_some, List.map_cons, List.map_nil]
    refine .cons rfl rfl (.refl rfl) rfl ?_
    intro k hk
    have hk0 : k = 0 := by simpa [v] using hk
    subst k
    exact .shrLoanLeft rfl (.tuple rfl rfl rfl (by simp))
  · simpa [T_d, BC.TypeDecl.default, BC.TypeDecl.fieldTypes, BC.TypeDecl.ctor,
      BC.Value.substDecl] using write

/-- Checked physical refinement makes the former enclosing-loan match example
    evaluate at every fuel, preserving the full invariant and acyclicity.
    All context sets are finite and the output converts to BC's outcome. -/
theorem statement_regression :
    ∃ (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
      (s : BC.Statement) (Ω_c : BC.Env),
      (Γ.live : Set Lifetime).Finite ∧ (Γ.frozen : Set Lifetime).Finite ∧
      (Γ.constraints : Set BC.LftConstraint).Finite ∧ D.WellFormed ∧
      (∀ f f_d, D.HasFunDecl f f_d →
        ∀ hwf : f_d.WellFormed D, f_d.BorrowChecks D hwf) ∧
      Env.SimInvariant D Δ Γ [] Ω ∧ Ω.BorrowDepAcyclic ∧
      BC.EvalStmt D Δ.toBC Γ Ω.toBC s {.state .unit Γ Ω_c} ∧
      ∀ n, ∃ Ω_l, EvalStmt D Δ Γ Ω n s (.state .unit Γ Ω_l) ∧
        Env.SimInvariant D Δ Γ [] Ω_l ∧ Ω_l.BorrowDepAcyclic ∧ Ω_l.toBC = Ω_c := by
  refine ⟨D, TyVarCtx.empty, Γ, Ω, .match ⟨"x", []⟩ [(0, [])], Ω_c,
    Γ.live.finite_toSet, Γ.frozen.finite_toSet, Γ.constraints.finite_toSet, decls_wf,
    ?_, invariant, acyclic, bc_evaluation, indexed_evaluation⟩
  intro f fd hf
  cases hf

/-- The obstruction is precisely index-sensitive: existing ordinary subtyping
    already provides the required conversion at the enclosing live lifetime,
    while no empty-index widening can provide it. No subtyping rule is changed. -/
theorem enclosing_index_is_essential :
    ∃ (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
      (α : Lifetime) (v : Value) (τ : BC.Value),
      (Γ.live : Set Lifetime).Finite ∧ (Γ.frozen : Set Lifetime).Finite ∧
      (Γ.constraints : Set BC.LftConstraint).Finite ∧
      D.WellFormed ∧ Env.SimInvariant D Δ Γ [] Ω ∧ BC.LftLive Γ α ∧
      (¬ ∃ w, Subtype D Δ Γ ∅ Ω.loanSet v w ∧ ToBC w τ) ∧
      ∃ w, Subtype D Δ Γ {some α} Ω.loanSet v w ∧ ToBC w τ := by
  refine ⟨D, TyVarCtx.empty, Γ, Ω, ⟨"a"⟩, v, .cons "T" 0 [] [] [.tuple []],
    Γ.live.finite_toSet, Γ.frozen.finite_toSet, Γ.constraints.finite_toSet, decls_wf,
    invariant, by simp [BC.LftLive, Γ], ?_, ⟨v_out, indexed_widening⟩⟩
  rintro ⟨w, hsub, hto⟩
  exact no_widening hsub hto

end BorrowCheck.LLBCA.ViewUpdateLoanIndexCounterexample
