module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldLandingKit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.IteShiftKit
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant

/-!
# The own-view lemma at the plain unfold (round m25, w1)

`reports/bc3-inv-rvar.md` §3 (OV), `reports/bc3-w1-m24.md` §2. After Reorg-Unfold of a folded
value whose fields fit its declared field types exactly (`Value.FieldsFitExact`, the fit always
run before the unfold), a landing subject inside a field `w` that was landed by the folded value's
own typing anchor (the landing walk from the field at its declared type, which is `w.toBC`) is
landed without it (`Value.ownView_m25`): off the folded spine (a `⊥` node on the walk), by an inner
fold's anchor (the walk's `adt` step), or in activated content. The walk is read at `w.toBC` under
the conditional types of the conditional values it passes (`BC.Ty.iteWrap_m25`). The residues:
a loan node on the walk (`Env.SimKitOpen.ownViewU2`: the subject is the loan itself;
`Env.SimKitOpen.ownViewRRes`: below it), and a conditional entered at the other side of a
conditional type on the same symbol (`Env.SimKitOpen.ownViewGuard`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### Conditional wrappers -/

theorem flatMap_ofOpt_m25 (αs : List (Option Lifetime)) :
    List.flatMap (fun a => [BC.LftVar.ofOpt a]) αs = αs.map BC.LftVar.ofOpt := by
  induction αs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.map_cons, ih]
    rfl

theorem BC.Ty.iteWrap_m25_eq_of_not_ite {ws : List (SymbolicId × Bool × BC.Ty)} {τ t : BC.Ty}
    (h : t = BC.Ty.iteWrap_m25 ws τ) (ht : ∀ s a b, t ≠ .ifThenElse s a b) : ws = [] ∧ t = τ := by
  cases ws with
  | nil => exact ⟨rfl, h⟩
  | cons x ws =>
      obtain ⟨s, b, o⟩ := x
      cases b with
      | false => exact absurd h (ht _ _ _)
      | true => exact absurd h (ht _ _ _)

theorem BC.Ty.iteWrap_m25_append (ws : List (SymbolicId × Bool × BC.Ty)) (s : SymbolicId)
    (b : Bool) (o τ : BC.Ty) :
    BC.Ty.iteWrap_m25 (ws ++ [(s, b, o)]) τ =
      BC.Ty.iteWrap_m25 ws (BC.Ty.iteWrap_m25 [(s, b, o)] τ) := by
  induction ws with
  | nil => rfl
  | cons x ws ih =>
      obtain ⟨s', b', o'⟩ := x
      cases b' with
      | false => simp [BC.Ty.iteWrap_m25, ih]
      | true => simp [BC.Ty.iteWrap_m25, ih]

theorem Value.toBC_ifThenElse_m25 (s : SymbolicId) (b : Bool) (v : Value) (τ_i_0 τ : BC.Ty) :
    (Value.ifThenElse s b v τ_i_0 τ).toBC = BC.Ty.iteWrap_m25 [(s, b, τ)] v.toBC := by
  cases b with
  | false => simp [Value.toBC, BC.Ty.iteWrap_m25]
  | true => simp [Value.toBC, BC.Ty.iteWrap_m25]

/-! ### Node classes -/

/-- A landing subject at a node is a loan node. -/
theorem Value.LandSubjectAt.loanNode_m25 {w : Value} {a : Lifetime} (h : w.LandSubjectAt [] a) :
    w.LoanNode_m25 := by
  rcases h with ((⟨vis, ℓ, α, τ_f, τs, hr⟩ | ⟨α, v, τ_f, τs, hr⟩) |
      ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr, -⟩) |
      (⟨ℓ, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr⟩ | ⟨vis, ℓ, Α_c, β, τ_f, τs, v_c, hr⟩)
  · obtain rfl := Read.det hr (.base rfl rfl)
    simp [Value.LoanNode_m25]
  · obtain rfl := Read.det hr (.base rfl rfl)
    simp [Value.LoanNode_m25]
  · obtain rfl := Read.det hr (.base rfl rfl)
    simp [Value.LoanNode_m25]
  · obtain rfl := Read.det hr (.base rfl rfl)
    simp [Value.LoanNode_m25]
  · obtain rfl := Read.det hr (.base rfl rfl)
    simp [Value.LoanNode_m25]

/-- Proof-only (round m25): a node of a structural kind: no loan or conditional child, and a
    view that is no conditional, `⊥`, loan or reserved-loan type. -/
def Value.StructNode_m25 (w : Value) : Prop :=
  w.childAt .loan = none ∧ w.childAt .ifThenElse = none ∧
    (∀ s x y, w.toBC ≠ .ifThenElse s x y) ∧ (∀ A, w.toBC ≠ .bot A) ∧
    (∀ α t, w.toBC ≠ .mutLoan α t) ∧ (∀ α t, w.toBC ≠ .shrLoan α t) ∧
    (∀ α a b c d, w.toBC ≠ .resLoan α a b c d)

/-- **The node classes of the own-view walk.** -/
theorem Value.nodeClass_m25 (w : Value) :
    w.LoanNode_m25 ∨ (∃ α τp β τf c, w = .activatedResBorrow α τp β τf c) ∨
      (∃ α τp τc β τf c, w = .activatedResLoan α τp τc β τf c) ∨
      (∃ f τs t t0, w = .fnPtr f τs t t0) ∨ (∃ s b v t0 t, w = .ifThenElse s b v t0 t) ∨
      (∃ o t, w = .bot o t) ∨ w.StructNode_m25 := by
  cases w with
  | mutLoan | cyclicMutLoan | virtualMutLoan | fakeMutLoan | shrLoan | resLoan
  | cyclicResLoan => exact .inl (by simp [Value.LoanNode_m25])
  | activatedResBorrow => exact .inr (.inl ⟨_, _, _, _, _, rfl⟩)
  | activatedResLoan => exact .inr (.inr (.inl ⟨_, _, _, _, _, _, rfl⟩))
  | fnPtr => exact .inr (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩)))
  | ifThenElse => exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, rfl⟩))))
  | bot => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, rfl⟩)))))
  | lit q l =>
      refine .inr (.inr (.inr (.inr (.inr (.inr ?_)))))
      rcases q with _ | ⟨s, b⟩
      · simp [Value.StructNode_m25, Value.childAt, Value.toBC]
      · cases b with
        | false => simp [Value.StructNode_m25, Value.childAt, Value.toBC]
        | true => simp [Value.StructNode_m25, Value.childAt, Value.toBC]
  | resBorrow r =>
      refine .inr (.inr (.inr (.inr (.inr (.inr ?_)))))
      cases r with
      | false => simp [Value.StructNode_m25, Value.childAt, Value.toBC]
      | true => simp [Value.StructNode_m25, Value.childAt, Value.toBC]
  | adt T n c hd =>
      refine .inr (.inr (.inr (.inr (.inr (.inr ?_)))))
      cases c with
      | true => simp [Value.StructNode_m25, Value.childAt, Value.toBC]
      | false =>
          cases hd with
          | none => simp [Value.StructNode_m25, Value.childAt, Value.toBC]
          | some h =>
              obtain ⟨αs, θ⟩ := h
              simp [Value.StructNode_m25, Value.childAt, Value.toBC]
  | var | tuple | mutBorrow | deadMutBorrow | cyclicMutBorrow | pinnedMutBorrow | shrBorrow
  | deadShrBorrow | cyclicResBorrow | box =>
      exact .inr (.inr (.inr (.inr (.inr (.inr
        (by simp [Value.StructNode_m25, Value.childAt, Value.toBC]))))))

/-- Proof-only (round m25): no folded value without a header below `w` (every folded value of a
    well-formed value has one, `Value.WellFormed`'s `cons = true ↔ αs? = none`). -/
def Value.NoNoneHdr_m25 (w : Value) : Prop :=
  ∀ (R : PathElems) (T : String) (n : Nat) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
    ¬ Read w R (.adt T n false none τs vs ηs ζ φ)

theorem Value.NoNoneHdr_m25.child {w c : Value} {e : PathElem} (h : w.NoNoneHdr_m25)
    (hc : w.childAt e = some c) : c.NoNoneHdr_m25 :=
  fun R T n τs vs ηs ζ φ hr => h (e :: R) T n τs vs ηs ζ φ (Read.cons_iff.mpr ⟨c, hc, hr⟩)

/-- A landing subject strictly below a node is one of its child. -/
theorem Value.LandSubjectAt.child_m25 {v c : Value} {e : PathElem} {Y : PathElems}
    {a : Lifetime} (h : v.LandSubjectAt (e :: Y) a) (hc : v.childAt e = some c) :
    c.LandSubjectAt Y a := by
  obtain ⟨n, hr, hn⟩ := Value.LandSubjectAt.split_tuD h
  obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
  rw [hc] at hc'
  cases hc'
  exact Value.LandSubjectAt.of_read_tuD hr' hn

/-- A landing of a child is one of the node. -/
theorem Value.LandedAt.lift_m25 {E : Env} {v c : Value} {e : PathElem} {Y : PathElems}
    {a : Lifetime} (h : c.LandedAt D E Y a) (hc : v.childAt e = some c) :
    v.LandedAt D E (e :: Y) a := by
  simpa using h.under_m18 (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)

/-- A landing subject of a node is the node (a loan) or strictly below it. -/
theorem Value.LandSubjectAt.cases_m25 {v : Value} {P : PathElems} {a : Lifetime}
    (h : v.LandSubjectAt P a) :
    (P = [] ∧ v.LoanNode_m25) ∨ ∃ e Y c, P = e :: Y ∧ v.childAt e = some c := by
  cases P with
  | nil => exact .inl ⟨rfl, h.loanNode_m25⟩
  | cons e Y =>
      obtain ⟨n, hr, -⟩ := Value.LandSubjectAt.split_tuD h
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
      exact .inr ⟨e, Y, c, rfl, hc⟩

/-- No landing subject in a function pointer. -/
theorem Value.not_landSubjectAt_fnPtr_m25 {f : String} {τs : List BC.Ty} {t t0 : BC.Ty}
    {P : PathElems} {a : Lifetime} : ¬ (Value.fnPtr f τs t t0).LandSubjectAt P a := by
  intro h
  rcases h.cases_m25 with ⟨-, hl⟩ | ⟨e, Y, c, -, hc⟩
  · simp [Value.LoanNode_m25] at hl
  · cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- A subject in activated content is landed. -/
theorem Value.landedAt_act_m25 {E : Env} {v : Value} {P : PathElems} {a : Lifetime}
    (hv : (∃ α τp β τf c, v = .activatedResBorrow α τp β τf c) ∨
      (∃ α τp τc β τf c, v = .activatedResLoan α τp τc β τf c))
    (h : v.LandSubjectAt P a) : v.LandedAt D E P a := by
  rcases h.cases_m25 with ⟨-, hl⟩ | ⟨e, Y, c, rfl, hc⟩
  · rcases hv with ⟨α, τp, β, τf, c, rfl⟩ | ⟨α, τp, τc, β, τf, c, rfl⟩
    · simp [Value.LoanNode_m25] at hl
    · simp [Value.LoanNode_m25] at hl
  · rcases hv with ⟨α, τp, β, τf, c', rfl⟩ | ⟨α, τp, τc, β, τf, c', rfl⟩
    · cases e with
      | loan => exact .inr (.inr (.inl ⟨[], Y, _, rfl, .base rfl rfl, .inl ⟨_, _, _, _, _, rfl⟩⟩))
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
    · cases e with
      | loan =>
          exact .inr (.inr (.inl ⟨[], Y, _, rfl, .base rfl rfl, .inr ⟨_, _, _, _, _, _, rfl⟩⟩))
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- A subject strictly below a `⊥` node is off the folded spine. -/
theorem Value.landedAt_bot_m25 {E : Env} {o : Option Value} {t : BC.Ty} {P : PathElems}
    {a : Lifetime} (h : (Value.bot o t).LandSubjectAt P a) : (Value.bot o t).LandedAt D E P a := by
  rcases h.cases_m25 with ⟨-, hl⟩ | ⟨e, Y, c, rfl, -⟩
  · simp [Value.LoanNode_m25] at hl
  · exact .inl (by simp [Value.FoldedSpineAlong])

/-- The residue at a loan node (U2 or R-RES). -/
theorem Value.landedAt_loan_m25 {E : Env} {w : Value} {τ : BC.Ty} {S S₂ : PathElems}
    {A : BC.Ty} {ws : List (SymbolicId × Bool × BC.Ty)} {a : Lifetime}
    (hwalk : Value.StructAtD D true w τ S (.bot A)) (hτ : τ = BC.Ty.iteWrap_m25 ws w.toBC)
    (hl : w.LoanNode_m25) (hsub : w.LandSubjectAt (S ++ S₂) a) : w.LandedAt D E (S ++ S₂) a := by
  by_cases hnil : S ++ S₂ = []
  · exact Env.SimKitOpen.residue_TODO (.ownViewU2 hwalk hτ hl hnil hsub)
  · exact Env.SimKitOpen.residue_TODO (.ownViewRRes hwalk hτ hl hnil hsub)

/-- **The own-view lemma OV** (round m25; `reports/bc3-inv-rvar.md` §3): a landing walk of `w`
    to `⊥` at its own view (under the conditional types of the conditional values it passes,
    `ws`) lands every landing subject below its path: off the folded spine at a `⊥` node, by an
    inner fold's typing anchor (the walk's `adt` step), or in activated content. Residues: a loan
    node on the walk (`ownViewU2`, `ownViewRRes`) and a conditional entered at the other side
    (`ownViewGuard`). -/
theorem Value.ownView_m25 {E : Env} {w : Value} {τ u : BC.Ty} {S : PathElems}
    (h : Value.StructAtD D true w τ S u) :
    ∀ {A : BC.Ty}, u = .bot A → ∀ (ws : List (SymbolicId × Bool × BC.Ty)),
      τ = BC.Ty.iteWrap_m25 ws w.toBC → w.NoNoneHdr_m25 →
      ∀ {S₂ : PathElems} {a : Lifetime}, w.LandSubjectAt (S ++ S₂) a →
        w.LandedAt D E (S ++ S₂) a := by
  induction h with
  | @nil v τ =>
      intro A hu ws hτ hnn S₂ a hsub
      subst hu
      rcases Value.nodeClass_m25 v with hl | hA | hA | ⟨f, τs, t, t0, rfl⟩ |
          ⟨s, b, c, t0, t, rfl⟩ | ⟨o, t, rfl⟩ | hS
      · exact Value.landedAt_loan_m25 .nil hτ hl hsub
      · exact Value.landedAt_act_m25 (.inl hA) hsub
      · exact Value.landedAt_act_m25 (.inr hA) hsub
      · exact absurd hsub Value.not_landSubjectAt_fnPtr_m25
      · obtain ⟨-, he⟩ := BC.Ty.iteWrap_m25_eq_of_not_ite hτ (fun _ _ _ h => by cases h)
        rw [Value.toBC_ifThenElse_m25] at he
        cases b with
        | false => simp [BC.Ty.iteWrap_m25] at he
        | true => simp [BC.Ty.iteWrap_m25] at he
      · exact Value.landedAt_bot_m25 hsub
      · obtain ⟨-, he⟩ := BC.Ty.iteWrap_m25_eq_of_not_ite hτ (fun _ _ _ h => by cases h)
        exact absurd he.symm (hS.2.2.2.1 _)
  | @botBelow v A' P hlt =>
      intro A hu ws hτ hnn S₂ a hsub
      cases hu
      rcases Value.nodeClass_m25 v with hl | hA | hA | ⟨f, τs, t, t0, rfl⟩ |
          ⟨s, b, c, t0, t, rfl⟩ | ⟨o, t, rfl⟩ | hS
      · exact Value.landedAt_loan_m25 (.botBelow hlt) hτ hl hsub
      · exact Value.landedAt_act_m25 (.inl hA) hsub
      · exact Value.landedAt_act_m25 (.inr hA) hsub
      · exact absurd hsub Value.not_landSubjectAt_fnPtr_m25
      · obtain ⟨-, he⟩ := BC.Ty.iteWrap_m25_eq_of_not_ite hτ (fun _ _ _ h => by cases h)
        rw [Value.toBC_ifThenElse_m25] at he
        cases b with
        | false => simp [BC.Ty.iteWrap_m25] at he
        | true => simp [BC.Ty.iteWrap_m25] at he
      · exact Value.landedAt_bot_m25 hsub
      · obtain ⟨-, he⟩ := BC.Ty.iteWrap_m25_eq_of_not_ite hτ (fun _ _ _ h => by cases h)
        exact absurd he.symm (hS.2.2.2.1 _)
  | @tyIte v s τ₀ τ₁ A₀ A₁ P hlt hnone h₀ h₁ ih₀ ih₁ =>
      intro A hu ws hτ hnn S₂ a hsub
      cases ws with
      | cons x ws' =>
          obtain ⟨s', b, o⟩ := x
          cases b with
          | true =>
              simp only [BC.Ty.iteWrap_m25, if_true, BC.Ty.ifThenElse.injEq] at hτ
              exact ih₀ hu ws' hτ.2.1 hnn hsub
          | false =>
              simp only [BC.Ty.iteWrap_m25, Bool.false_eq_true, if_false,
                BC.Ty.ifThenElse.injEq] at hτ
              exact ih₁ rfl ws' hτ.2.2 hnn hsub
      | nil =>
          rcases Value.nodeClass_m25 v with hl | hA | hA | ⟨f, τs, t, t0, rfl⟩ |
              ⟨s₁, b, c, t0, t, rfl⟩ | ⟨o, t, rfl⟩ | hS
          · cases hu
            exact Value.landedAt_loan_m25 (.tyIte hlt hnone h₀ h₁) hτ hl hsub
          · exact Value.landedAt_act_m25 (.inl hA) hsub
          · exact Value.landedAt_act_m25 (.inr hA) hsub
          · exact absurd hsub Value.not_landSubjectAt_fnPtr_m25
          · simp [Value.childAt] at hnone
          · exact Value.landedAt_bot_m25 hsub
          · exact absurd hτ (hS.2.2.1 _ _ _ ∘ Eq.symm)
  | @tyMutLoan v α τ' u P hlt h ih =>
      intro A hu ws hτ hnn S₂ a hsub
      subst hu
      obtain ⟨rfl, he⟩ := BC.Ty.iteWrap_m25_eq_of_not_ite hτ (fun _ _ _ h => by cases h)
      rcases Value.nodeClass_m25 v with hl | hA | hA | ⟨f, τs, t, t0, rfl⟩ |
          ⟨s₁, b, c, t0, t, rfl⟩ | ⟨o, t, rfl⟩ | hS
      · exact Value.landedAt_loan_m25 (.tyMutLoan hlt h) hτ hl hsub
      · exact Value.landedAt_act_m25 (.inl hA) hsub
      · exact Value.landedAt_act_m25 (.inr hA) hsub
      · exact absurd hsub Value.not_landSubjectAt_fnPtr_m25
      · rw [Value.toBC_ifThenElse_m25] at he
        cases b with
        | false => simp [BC.Ty.iteWrap_m25] at he
        | true => simp [BC.Ty.iteWrap_m25] at he
      · exact Value.landedAt_bot_m25 hsub
      · exact absurd he.symm (hS.2.2.2.2.1 _ _)
  | @tyShrLoan v α τ' u P hlt h ih =>
      intro A hu ws hτ hnn S₂ a hsub
      subst hu
      obtain ⟨rfl, he⟩ := BC.Ty.iteWrap_m25_eq_of_not_ite hτ (fun _ _ _ h => by cases h)
      rcases Value.nodeClass_m25 v with hl | hA | hA | ⟨f, τs, t, t0, rfl⟩ |
          ⟨s₁, b, c, t0, t, rfl⟩ | ⟨o, t, rfl⟩ | hS
      · exact Value.landedAt_loan_m25 (.tyShrLoan hlt h) hτ hl hsub
      · exact Value.landedAt_act_m25 (.inl hA) hsub
      · exact Value.landedAt_act_m25 (.inr hA) hsub
      · exact absurd hsub Value.not_landSubjectAt_fnPtr_m25
      · rw [Value.toBC_ifThenElse_m25] at he
        cases b with
        | false => simp [BC.Ty.iteWrap_m25] at he
        | true => simp [BC.Ty.iteWrap_m25] at he
      · exact Value.landedAt_bot_m25 hsub
      · exact absurd he.symm (hS.2.2.2.2.2.1 _ _)
  | @tyMutLoanE v τ' u P h ih =>
      intro A hu ws hτ hnn S₂ a hsub
      subst hu
      obtain ⟨rfl, he⟩ := BC.Ty.iteWrap_m25_eq_of_not_ite hτ (fun _ _ _ h => by cases h)
      rcases Value.nodeClass_m25 v with hl | hA | hA | ⟨f, τs, t, t0, rfl⟩ |
          ⟨s₁, b, c, t0, t, rfl⟩ | ⟨o, t, rfl⟩ | hS
      · exact Value.landedAt_loan_m25 (.tyMutLoanE h) hτ hl hsub
      · exact Value.landedAt_act_m25 (.inl hA) hsub
      · exact Value.landedAt_act_m25 (.inr hA) hsub
      · exact absurd hsub Value.not_landSubjectAt_fnPtr_m25
      · rw [Value.toBC_ifThenElse_m25] at he
        cases b with
        | false => simp [BC.Ty.iteWrap_m25] at he
        | true => simp [BC.Ty.iteWrap_m25] at he
      · exact Value.landedAt_bot_m25 hsub
      · exact absurd he.symm (hS.2.2.2.2.1 _ _)
  | @tyShrLoanE v τ' u P h ih =>
      intro A hu ws hτ hnn S₂ a hsub
      subst hu
      obtain ⟨rfl, he⟩ := BC.Ty.iteWrap_m25_eq_of_not_ite hτ (fun _ _ _ h => by cases h)
      rcases Value.nodeClass_m25 v with hl | hA | hA | ⟨f, τs, t, t0, rfl⟩ |
          ⟨s₁, b, c, t0, t, rfl⟩ | ⟨o, t, rfl⟩ | hS
      · exact Value.landedAt_loan_m25 (.tyShrLoanE h) hτ hl hsub
      · exact Value.landedAt_act_m25 (.inl hA) hsub
      · exact Value.landedAt_act_m25 (.inr hA) hsub
      · exact absurd hsub Value.not_landSubjectAt_fnPtr_m25
      · rw [Value.toBC_ifThenElse_m25] at he
        cases b with
        | false => simp [BC.Ty.iteWrap_m25] at he
        | true => simp [BC.Ty.iteWrap_m25] at he
      · exact Value.landedAt_bot_m25 hsub
      · exact absurd he.symm (hS.2.2.2.2.2.1 _ _)
  | @tyResLoan v α τ_p τ_c β τ_f u P hlt hnh h ih =>
      intro A hu ws hτ hnn S₂ a hsub
      subst hu
      obtain ⟨rfl, he⟩ := BC.Ty.iteWrap_m25_eq_of_not_ite hτ (fun _ _ _ h => by cases h)
      rcases Value.nodeClass_m25 v with hl | hA | hA | ⟨f, τs, t, t0, rfl⟩ |
          ⟨s₁, b, c, t0, t, rfl⟩ | ⟨o, t, rfl⟩ | hS
      · exact Value.landedAt_loan_m25 (.tyResLoan hlt hnh h) hτ hl hsub
      · exact Value.landedAt_act_m25 (.inl hA) hsub
      · exact Value.landedAt_act_m25 (.inr hA) hsub
      · exact absurd hsub Value.not_landSubjectAt_fnPtr_m25
      · rw [Value.toBC_ifThenElse_m25] at he
        cases b with
        | false => simp [BC.Ty.iteWrap_m25] at he
        | true => simp [BC.Ty.iteWrap_m25] at he
      · exact Value.landedAt_bot_m25 hsub
      · exact absurd he.symm (hS.2.2.2.2.2.2 _ _ _ _ _)
  | @resLoanCur ℓ α₀ α τp c vis β₀ β τf τs α' τ_p τ_c β' τ_f u P hlt h ih =>
      intro A hu ws hτ hnn S₂ a hsub
      obtain ⟨rfl, he⟩ := BC.Ty.iteWrap_m25_eq_of_not_ite hτ (fun _ _ _ h => by cases h)
      simp only [Value.toBC, BC.Ty.resLoan.injEq] at he
      have hc : (Value.resLoan true ℓ α₀ α τp c vis β₀ β τf τs).childAt .loan = some c := rfl
      simp only [List.cons_append] at hsub ⊢
      exact (ih hu [] he.2.2.1 (hnn.child hc) (hsub.child_m25 hc)).lift_m25 hc
  | @ite s b c τ_i_0 τ' τ₀ τ₁ u P h ih =>
      intro A hu ws hτ hnn S₂ a hsub
      have hc : (Value.ifThenElse s b c τ_i_0 τ').childAt .ifThenElse = some c := rfl
      simp only [List.cons_append] at hsub ⊢
      rw [Value.toBC_ifThenElse_m25] at hτ
      cases ws with
      | nil =>
          have hb : (if b then τ₀ else τ₁) = BC.Ty.iteWrap_m25 [] c.toBC := by
            cases b with
            | false =>
                simp only [BC.Ty.iteWrap_m25, Bool.false_eq_true, if_false,
                  BC.Ty.ifThenElse.injEq] at hτ
                simp [BC.Ty.iteWrap_m25, hτ.2.2]
            | true =>
                simp only [BC.Ty.iteWrap_m25, if_true, BC.Ty.ifThenElse.injEq] at hτ
                simp [BC.Ty.iteWrap_m25, hτ.2.1]
          exact (ih hu [] hb (hnn.child hc) (hsub.child_m25 hc)).lift_m25 hc
      | cons x ws' =>
          obtain ⟨s₁, b₁, o⟩ := x
          by_cases hbb : b = b₁
          · subst hbb
            have hb : (if b then τ₀ else τ₁) = BC.Ty.iteWrap_m25 (ws' ++ [(s, b, τ')]) c.toBC := by
              rw [BC.Ty.iteWrap_m25_append]
              cases b with
              | false =>
                  simp only [BC.Ty.iteWrap_m25, Bool.false_eq_true, if_false,
                    BC.Ty.ifThenElse.injEq] at hτ
                  simpa [BC.Ty.iteWrap_m25] using hτ.2.2
              | true =>
                  simp only [BC.Ty.iteWrap_m25, if_true, BC.Ty.ifThenElse.injEq] at hτ
                  simpa [BC.Ty.iteWrap_m25] using hτ.2.1
            exact (ih hu _ hb (hnn.child hc) (hsub.child_m25 hc)).lift_m25 hc
          · subst hu
            have hs : s₁ = s := by
              cases b₁ with
              | false =>
                  simp only [BC.Ty.iteWrap_m25, Bool.false_eq_true, if_false,
                    BC.Ty.ifThenElse.injEq] at hτ
                  exact hτ.1.symm
              | true =>
                  simp only [BC.Ty.iteWrap_m25, if_true, BC.Ty.ifThenElse.injEq] at hτ
                  exact hτ.1.symm
            subst hs
            have hτ' : BC.Ty.ifThenElse s₁ τ₀ τ₁ = BC.Ty.iteWrap_m25 ((s₁, b₁, o) :: ws')
                (Value.ifThenElse s₁ b c τ_i_0 τ').toBC := by
              rw [Value.toBC_ifThenElse_m25]
              exact hτ
            exact Env.SimKitOpen.residue_TODO (.ownViewGuard hbb hτ' h hsub)
  | @vIte s b c τ_i_0 τ' τ u P h ih =>
      intro A hu ws hτ hnn S₂ a hsub
      have hc : (Value.ifThenElse s b c τ_i_0 τ').childAt .ifThenElse = some c := rfl
      simp only [List.cons_append] at hsub ⊢
      rw [Value.toBC_ifThenElse_m25, ← BC.Ty.iteWrap_m25_append] at hτ
      exact (ih hu _ hτ (hnn.child hc) (hsub.child_m25 hc)).lift_m25 hc
  | @vLoan v c τ u P hc hsp hnl h ih =>
      intro A hu ws hτ hnn S₂ a hsub
      subst hu
      rcases Value.nodeClass_m25 v with hl | hA | hA | ⟨f, τs, t, t0, rfl⟩ |
          ⟨s₁, b, c', t0, t, rfl⟩ | ⟨o, t, rfl⟩ | hS
      · exact Value.landedAt_loan_m25 (.vLoan hc hsp hnl h) hτ hl hsub
      · exact Value.landedAt_act_m25 (.inl hA) hsub
      · exact Value.landedAt_act_m25 (.inr hA) hsub
      · exact absurd hsub Value.not_landSubjectAt_fnPtr_m25
      · simp [Value.childAt] at hc
      · exact Value.landedAt_bot_m25 hsub
      · rw [hS.1] at hc
        cases hc
  | @box c τ u P h ih =>
      intro A hu ws hτ hnn S₂ a hsub
      obtain ⟨rfl, he⟩ := BC.Ty.iteWrap_m25_eq_of_not_ite hτ (fun _ _ _ h => by cases h)
      simp only [Value.toBC, BC.Ty.box.injEq] at he
      have hc : (Value.box c).childAt .deref = some c := rfl
      simp only [List.cons_append] at hsub ⊢
      exact (ih hu [] he (hnn.child hc) (hsub.child_m25 hc)).lift_m25 hc
  | @mutBorrow ℓ α₀ α τp0 τp c β τ_p τ_c u P h ih =>
      intro A hu ws hτ hnn S₂ a hsub
      obtain ⟨rfl, he⟩ := BC.Ty.iteWrap_m25_eq_of_not_ite hτ (fun _ _ _ h => by cases h)
      simp only [Value.toBC, BC.Ty.mutBorrow.injEq] at he
      have hc : (Value.mutBorrow ℓ α₀ α τp0 τp c).childAt .deref = some c := rfl
      simp only [List.cons_append] at hsub ⊢
      exact (ih hu [] he.2.2 (hnn.child hc) (hsub.child_m25 hc)).lift_m25 hc
  | @resBorrow ℓ α₀ α τp0 τp c α' τ_c β τ_f u P hlt h ih =>
      intro A hu ws hτ hnn S₂ a hsub
      obtain ⟨rfl, he⟩ := BC.Ty.iteWrap_m25_eq_of_not_ite hτ (fun _ _ _ h => by cases h)
      simp [Value.toBC] at he
  | @tuple wsv τs i c τ' u P hw hτi h ih =>
      intro A hu ws hτ hnn S₂ a hsub
      obtain ⟨rfl, he⟩ := BC.Ty.iteWrap_m25_eq_of_not_ite hτ (fun _ _ _ h => by cases h)
      simp only [Value.toBC, BC.Ty.tuple.injEq] at he
      have hc : (Value.tuple wsv).childAt (.field i) = some c := hw
      have hcτ : τ' = c.toBC := by
        rw [he, List.getElem?_map, hw] at hτi
        exact (Option.some.inj hτi).symm
      simp only [List.cons_append] at hsub ⊢
      exact (ih hu [] hcτ (hnn.child hc) (hsub.child_m25 hc)).lift_m25 hc
  | @cons T n cn hd τs' vs ηs ζ φ τs υs k c υ u P hw hυ h ih =>
      intro A hu ws hτ hnn S₂ a hsub
      obtain ⟨rfl, he⟩ := BC.Ty.iteWrap_m25_eq_of_not_ite hτ (fun _ _ _ h => by cases h)
      cases cn with
      | false =>
          cases hd with
          | none => simp [Value.toBC] at he
          | some hh =>
              obtain ⟨αs, θ⟩ := hh
              simp [Value.toBC] at he
      | true =>
          simp only [Value.toBC, BC.Ty.cons.injEq] at he
          have hc : (Value.adt T n true hd τs' vs ηs ζ φ).childAt (.field k) = some c := hw
          have hcτ : υ = c.toBC := by
            rw [he.2.2.2, List.getElem?_map, hw] at hυ
            exact (Option.some.inj hυ).symm
          simp only [List.cons_append] at hsub ⊢
          exact (ih hu [] hcτ (hnn.child hc) (hsub.child_m25 hc)).lift_m25 hc
  | @adt T n cn hd τs' vs ηs ζ φ T_d αsT τsT k c τ' u P hT hw hτk h ih =>
      intro A hu ws hτ hnn S₂ a hsub
      subst hu
      obtain ⟨rfl, he⟩ := BC.Ty.iteWrap_m25_eq_of_not_ite hτ (fun _ _ _ h => by cases h)
      cases cn with
      | true => simp [Value.toBC] at he
      | false =>
          cases hd with
          | none => exact absurd (.base rfl rfl) (hnn [] T n τs' vs ηs ζ φ)
          | some hh =>
              obtain ⟨αs, θ⟩ := hh
              simp only [Value.toBC, BC.Ty.adt.injEq] at he
              obtain ⟨-, hα, rfl⟩ := he
              have hα' : αsT = αs := by
                have h₁ : αsT.map BC.LftVar.ofOpt = αs.map BC.LftVar.ofOpt := by
                  rw [hα]
                  simp
                  exact flatMap_ofOpt_m25 αs
                exact BC.LftVar.map_ofOpt_inj.mp h₁
              subst hα'
              simp only [Bool.false_eq_true, if_false] at hτk
              have hc : (Value.adt T n false (some (αsT, θ)) τsT vs ηs ζ φ).childAt (.field k) =
                  some c := hw
              refine .inr (.inl ⟨[.field k], c, τ', P, S₂, A, by simp,
                ⟨[], trivial, Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩,
                  .inl ⟨k, T, n, αsT, θ, τsT, vs, ηs, ζ, φ, T_d, rfl, .base rfl rfl, hT, hτk⟩⟩, h⟩)

/-- Proof-only (round m25): **the fields of a folded value fit its declared field types
    exactly**, index by index (the fit before a reveal, `Value.fitFoldedAdt`): the basis of the
    own-view lemma at the plain unfold (`reports/bc3-w1-m24.md` §2). -/
def Value.FieldsFitExact (D : BC.DeclCtx) (T : String) (n : Nat) (αs : List (Option Lifetime))
    (τs : List BC.Ty) (γs : List Lifetime) (υs : List Value) : Prop :=
  ∀ T_d, D.HasTypeDecl T T_d → ∀ (k : Nat) (hk : k < υs.length)
    (hk' : k < (T_d.fieldTypesExists n αs τs (γs.map some)).length),
    υs[k].toBC = (T_d.fieldTypesExists n αs τs (γs.map some))[k]

/-- A value read in a well-formed environment has no folded value without a header. -/
theorem Value.noNoneHdr_of_wf_m25 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) {π : Path} {v : Value} (hr : EnvRead Ω π v) :
    v.NoNoneHdr_m25 := by
  intro R T n τs vs ηs ζ φ hR
  have hr' : EnvRead Ω ⟨π.pos, π.projs ++ R⟩ (.adt T n false none τs vs ηs ζ φ) := by
    cases hr with
    | base hl hrd => exact .base hl (hrd.append hR)
  obtain ⟨Α, hN⟩ := hwf.wellFormed_read_hctx hr'
  obtain ⟨T_d, -, hc, -⟩ := hN
  simp at hc

/-- The fields of an ADT read in a well-formed environment have no folded value without a
    header. -/
theorem Value.fieldsNoNoneHdr_m25 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) {π : Path} {T : String} {n : Nat} {cons : Bool}
    {hd : Option AdtHeader} {τs : List BC.Ty} {υs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} (hr : EnvRead Ω π (.adt T n cons hd τs υs ηs ζ φ)) :
    ∀ (k : Nat) (c : Value), υs[k]? = some c → c.NoNoneHdr_m25 := fun k _ hc =>
  (Value.noNoneHdr_of_wf_m25 hwf hr).child (e := .field k) (by simpa [Value.childAt] using hc)

/-! ### The folded value against its unfolded form -/

section UnfoldSwap

variable {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
  {υs : List Value} {γs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}

/-- A typing anchor of the folded value is its own (a field at its declared type) or one of the
    unfolded value. -/
theorem Value.TypeAnchor.unfoldSwap_m25 {Q' : PathElems} {x : Value} {τ : BC.Ty}
    (h : (Value.adt T n false (some (αs, θ₀)) τs υs γs ζ φ).TypeAnchor D Q' x τ) :
    (∃ k T_d, Q' = [.field k] ∧ υs[k]? = some x ∧ D.HasTypeDecl T T_d ∧
       (T_d.fieldTypesExists n αs τs (γs.map some))[k]? = some τ) ∨
    (Value.adt T n true none τs υs [] none false).TypeAnchor D Q' x τ := by
  obtain ⟨Q₀, hsp, hrQ, hcase⟩ := h
  cases Q₀ with
  | nil =>
      rcases hcase with ⟨k, T', n', αs', θ', τs', vs', ηs', ζ', φ', T_d, rfl, hr₀, hT, hk⟩ |
          ⟨α, τ_p, β, τ_f, c, rfl, hr₀, -⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl, hr₀, -⟩
      · cases Read.det hr₀ (.base rfl rfl)
        obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hrQ
        cases Read.det hrc (.base rfl rfl)
        exact .inl ⟨k, T_d, rfl, by simpa [Value.childAt] using hc, hT, hk⟩
      · cases Read.det hr₀ (.base rfl rfl)
      · cases Read.det hr₀ (.base rfl rfl)
  | cons e₁ Q₀ =>
      have hsp' := (Value.foldedSpineAlong_adtSwap_m20 (cons' := true) (hd' := none)
        (τs' := τs) (ηs' := []) (ζ' := none) (φ' := false)).mp hsp
      rcases hcase with ⟨k, T', n', αs', θ', τs', vs', ηs', ζ', φ', T_d, rfl, hr₀, hT, hk⟩ |
          ⟨α, τ_p, β, τ_f, c, rfl, hr₀, hτ⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl, hr₀, hc, hlr, hτ⟩
      · exact .inr ⟨e₁ :: Q₀, hsp', Read.foldSwap_m20 hrQ,
          .inl ⟨k, T', n', αs', θ', τs', vs', ηs', ζ', φ', T_d, rfl, Read.foldSwap_m20 hr₀, hT,
            hk⟩⟩
      · exact .inr ⟨e₁ :: Q₀, hsp', Read.foldSwap_m20 hrQ,
          .inr (.inl ⟨α, τ_p, β, τ_f, c, rfl, Read.foldSwap_m20 hr₀, hτ⟩)⟩
      · exact .inr ⟨e₁ :: Q₀, hsp', Read.foldSwap_m20 hrQ,
          .inr (.inr ⟨α, τ_p, τ_c, β, τ_f, c, rfl, Read.foldSwap_m20 hr₀, hc, hlr, hτ⟩)⟩

/-- Deep below ⊥ in the folded value: by its own anchor, or so in the unfolded value. -/
theorem Value.BelowBotD.unfoldSwap_m25 {Y : PathElems}
    (h : (Value.adt T n false (some (αs, θ₀)) τs υs γs ζ φ).BelowBotD D Y) :
    (∃ k T_d x τ S₁ S₂ A, Y = .field k :: (S₁ ++ S₂) ∧ υs[k]? = some x ∧
       D.HasTypeDecl T T_d ∧ (T_d.fieldTypesExists n αs τs (γs.map some))[k]? = some τ ∧
       Value.StructAtD D true x τ S₁ (.bot A)) ∨
    (Value.adt T n true none τs υs [] none false).BelowBotD D Y := by
  obtain ⟨Q', x, τ, S₁, S₂, A, rfl, hanc, hst⟩ := h
  rcases hanc.unfoldSwap_m25 with ⟨k, T_d, rfl, hx, hT, hk⟩ | hanc'
  · exact .inl ⟨k, T_d, x, τ, S₁, S₂, A, by simp, hx, hT, hk, hst⟩
  · exact .inr ⟨Q', x, τ, S₁, S₂, A, rfl, hanc', hst⟩

/-- Activated content in the folded value is so in the unfolded value. -/
theorem Value.InArlArbContent.unfoldSwap_m25 {Y : PathElems}
    (h : (Value.adt T n false (some (αs, θ₀)) τs υs γs ζ φ).InArlArbContent Y) :
    (Value.adt T n true none τs υs [] none false).InArlArbContent Y := by
  obtain ⟨Q₀, R, u, rfl, hru, hu⟩ := h
  cases Q₀ with
  | nil =>
      cases Read.det hru (.base rfl rfl)
      rcases hu with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, _, _, he⟩
      · cases he
      · cases he
  | cons e Q₀ => exact ⟨e :: Q₀, R, u, rfl, Read.foldSwap_m20 hru, hu⟩

/-- A hiding fold in the folded value: itself (hiding the subject's lifetime or a lifetime of its
    chain), or one in the unfolded value. -/
theorem Value.InsideFoldedHidingChainAlong.unfoldSwap_m25 {E : Env} {Y : PathElems}
    {a : Lifetime}
    (h : (Value.adt T n false (some (αs, θ₀)) τs υs γs ζ φ).InsideFoldedHidingChainAlong E Y a) :
    (a ∈ γs ∨ ∃ η ∈ γs, η ∈ Env.chain E a) ∨
      (Value.adt T n true none τs υs [] none false).InsideFoldedHidingChainAlong E Y a := by
  obtain ⟨Q₀, e, S, T', n', αs', τs', υs', ηs, ζ', φ', rfl, hr, hη⟩ := h
  cases Q₀ with
  | nil =>
      cases Read.det hr (.base rfl rfl)
      exact .inl hη
  | cons e₁ Q₀ =>
      exact .inr ⟨e₁ :: Q₀, e, S, T', n', αs', τs', υs', ηs, ζ', φ', rfl,
        Read.foldSwap_m20 hr, hη⟩

/-- **A landing in the folded value is one in its unfolded form** when its fields fit their
    declared types exactly: its own typing anchor is replaced by the own-view lemma
    (`Value.ownView_m25`); its own hiding is excluded (`hU3`). -/
theorem Value.LandedAt.unfold_m25 {E : Env} {X : PathElems} {a : Lifetime}
    (hfit : Value.FieldsFitExact D T n αs τs γs υs)
    (hnn : ∀ (k : Nat) (c : Value), υs[k]? = some c → c.NoNoneHdr_m25)
    (hsub : (Value.adt T n false (some (αs, θ₀)) τs υs γs ζ φ).LandSubjectAt X a)
    (hU3 : ¬ (a ∈ γs ∨ ∃ η ∈ γs, η ∈ Env.chain E a))
    (h : (Value.adt T n false (some (αs, θ₀)) τs υs γs ζ φ).LandedAt D E X a) :
    (Value.adt T n true none τs υs [] none false).LandedAt D E X a := by
  rcases h with hns | hbb | harl | hfc
  · exact .inl fun hs => hns ((Value.foldedSpineAlong_adtSwap_m20 (cons := true) (hd := none)
      (τs := τs) (ηs := []) (ζ := none) (φ := false)).mp hs)
  · rcases hbb.unfoldSwap_m25 with ⟨k, T_d, x, τ, S₁, S₂, A, rfl, hx, hT, hk, hst⟩ | hbb'
    · have hτ : τ = x.toBC := by
        obtain ⟨hlt, hxe⟩ := List.getElem?_eq_some_iff.mp hx
        obtain ⟨hlt', hke⟩ := List.getElem?_eq_some_iff.mp hk
        rw [← hxe, ← hke, hfit T_d hT k hlt hlt']
      have hcK : (Value.adt T n false (some (αs, θ₀)) τs υs γs ζ φ).childAt (.field k) = some x := by
        simpa [Value.childAt] using hx
      have hcK' : (Value.adt T n true none τs υs [] none false).childAt (.field k) = some x := by
        simpa [Value.childAt] using hx
      have hsubx : x.LandSubjectAt (S₁ ++ S₂) a := hsub.child_m25 hcK
      exact (Value.ownView_m25 (E := E) hst rfl [] (by simp [BC.Ty.iteWrap_m25, hτ])
        (hnn k x hx) hsubx).lift_m25 hcK'
    · exact .inr (.inl hbb')
  · exact .inr (.inr (.inl harl.unfoldSwap_m25))
  · rcases hfc.unfoldSwap_m25 with hK | hfc'
    · exact absurd hK hU3
    · exact .inr (.inr (.inr hfc'))

end UnfoldSwap

/-! ### The unfolded binding -/

/-- The hiding-chain witness of a landing in the unfolded binding survives the unfold (as in
    `Env.LoansLanded.of_unfold`). -/
theorem Value.LandedAt.unfoldChain_m25 {Ω Ω' : Env} {γs : List Lifetime} {i : Nat} {r : Value}
    {P : PathElems} {α₀ : Lifetime} (hl' : Ω'.lookup i = some r) (hnd : Ω.hidden.Nodup)
    (hfU : (γs, none) ∈ Ω.folds) (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors)
    (hmemH : ∀ a, a ∈ Ω.hidden ↔ a ∈ Ω'.hidden ∨ a ∈ γs)
    (h : r.LandedAt D Ω P α₀) : r.LandedAt D Ω' P α₀ := by
  rcases h with hL | hL | hL | ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, hη⟩
  · exact .inl hL
  · exact .inr (.inl hL)
  · exact .inr (.inr (.inl hL))
  · refine .inr (.inr (.inr ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, ?_⟩))
    rcases hη with hη | ⟨η, hm, hch⟩
    · exact .inl hη
    · refine .inr ⟨η, hm, ?_⟩
      have hηH : η ∈ Ω'.hidden :=
        EnvRead.hidden_subset (π := ⟨i, Q⟩) (.base hl' hrQ) η (by simp [Value.hidden, hm])
      exact Env.chain_of_hidden (fun p hp => (hA p).mpr hp)
        (fun y z hyz hz => ((hmemH z).mp hz).resolve_right fun hγ =>
          Env.not_anchor_target_of_fold_none hnd hfU hγ y hyz) hch hηH

/-- **`Env.UnfoldBindingLanded`** (round m25): after the plain unfold of the folded value `K`
    read at the mutable unfolded path `Q` of binding `i`, every hidden landing subject of the
    binding is landed. Off the written slot, by the source's landing (`writeH_m18`); below it, the
    source's landing taken down to `K` (`down_m18`), moved to the unfolded form
    (`Value.LandedAt.unfold_m25`, with the own-view lemma for `K`'s own anchor), and lifted back
    (`under_m18`). The hiding chain survives (`Value.LandedAt.unfoldChain_m25`). `hU3`: the chain
    of a hidden subject's lifetime meets no lifetime of `γ⃗` (residue U3). -/
theorem Env.unfoldBindingLanded_m25 {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {b : BC.Binder}
    {root root' : Value} {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {υs : List Value} {γs : List Lifetime} {φ : Bool}
    (hll : Env.LoansLanded D Γ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : MutRead root Q (.adt T n false (some (αs, θ₀)) τs υs γs none φ))
    (hu : root.UnfoldedPath Q)
    (hw : Write root Q (.adt T n true none τs υs [] none false) root')
    (hfit : Value.FieldsFitExact D T n αs τs γs υs)
    (hnn : ∀ (k : Nat) (c : Value), υs[k]? = some c → c.NoNoneHdr_m25)
    (hnd : Ω.hidden.Nodup) (hfU : (γs, none) ∈ Ω.folds)
    (hA : ∀ p, p ∈ (Ω.update i root').anchors ↔ p ∈ Ω.anchors)
    (hmemH : ∀ a, a ∈ Ω.hidden ↔ a ∈ (Ω.update i root').hidden ∨ a ∈ γs)
    (hγnh : ∀ a ∈ γs, a ∉ (Ω.update i root').hidden)
    (hU3 : ∀ a, a ∈ (Ω.update i root').hidden → ∀ η ∈ γs, η ∉ Env.chain Ω a) :
    Env.UnfoldBindingLanded D (Ω.update i root') i := by
  have hbind := Env.bindings_update Ω i root' hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hr := hm.toRead
  intro x r P α₀ hb hsub hα
  have hl' : (Ω.update i root').lookup i = some r := by simp [Env.lookup, hb]
  rw [hbind, List.getElem?_set_self hlt] at hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  have hαΩ : α₀ ∈ Ω.hidden := (hmemH α₀).mpr (.inl hα)
  refine Value.LandedAt.unfoldChain_m25 hl' hnd hfU hA hmemH ?_
  have hll₀ : ∀ P, root.LandSubjectAt P α₀ → root.LandedAt D Ω P α₀ := fun P h =>
    hll i x root P α₀ hget h (.inl hαΩ)
  by_cases hQP : Q <+: P
  · obtain ⟨X, rfl⟩ := hQP
    obtain ⟨y, hry, hy⟩ := Value.LandSubjectAt.split_tuD hsub
    have hrK' := Read.down_m18 hw.readback hry
    cases X with
    | nil =>
        cases Read.det hrK' (.base rfl rfl)
        exact absurd hy Value.adt_not_landSubjectAt_nil_m20
    | cons e Y =>
        have hsubK : (Value.adt T n false (some (αs, θ₀)) τs υs γs none φ).LandSubjectAt
            (e :: Y) α₀ := Value.LandSubjectAt.of_read_tuD (Read.foldSwap_m20 hrK') hy
        have hL := hll₀ _ (Value.LandSubjectAt.of_read_tuD (hr.append (Read.foldSwap_m20 hrK')) hy)
        by_cases hQs : root.FoldedSpineAlong Q
        · have hK := hL.down_m18 hm hu hQs
          have hK' := Value.LandedAt.unfold_m25 hfit hnn hsubK (fun h => by
            rcases h with h | ⟨η, hη, hch⟩
            · exact hγnh α₀ h hα
            · exact hU3 α₀ hα η hη hch) hK
          exact hK'.under_m18 hw.readback
        · exact .inl fun hs => hQs ((Value.FoldedSpineAlong.writeAt_iff_m18 hr hw).mp
            (Value.FoldedSpineAlong.of_append_m18 hs))
  · have hl₀ : root.LandSubjectAt P α₀ :=
      Value.LandSubjectAt.write_tuD hsub (Write.reverse_tuD hw hr) hQP
    exact (hll₀ P hl₀).writeH_m18 hw hr hQP (fun h => by simp [Value.HoldsLiveRes] at h)

end BorrowCheck.LLBCA

end
