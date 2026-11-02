/-
  BorrowCheck.LLBCA.Proofs.Typing.SubtypeStrongAdt — LLBCα subtyping keeps the local
  facts about folded values (`Value.StrongAdt`)

  `Subtype.strongAdt`: if `Γ, Α, Λ ⊢ v ≤ v'` and `v` is weakly well formed, then
  `Value.StrongAdt v → Value.StrongAdt v'`. The only rule building a new ADT node is
  Subtype-Adt: its premises give the full hidden list of a folded target, and its pin
  premise either pins the target header or keeps the source pin, compatible with the
  source header, hence with the target header (compatible type arguments). Every other
  target node is a source node or is built from targets of sub-derivations.
-/
module

public import BorrowCheck.LLBCA.Proofs.Typing.SubtypeWeak

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem flatMap_ofOpt (αs : List (Option Lifetime)) :
    List.flatMap (fun a => [BC.LftVar.ofOpt a]) αs = αs.map BC.LftVar.ofOpt := by
  induction αs with
  | nil => rfl
  | cons a αs ih => simp [ih]

private theorem strongAdt_node {D : BC.DeclCtx} {v : Value}
    (hv : ∀ T n cons αs? τs vs ηs τ_h_0?, v ≠ .adt T n cons αs? τs vs ηs τ_h_0?)
    (hc : ∀ e c, v.childAt e = some c → c.StrongAdt D) : v.StrongAdt D :=
  Value.ReadProperty.of_children
    (fun T n cons αs? τs vs ηs τ_h_0? he => absurd he (hv T n cons αs? τs vs ηs τ_h_0?)) hc

private theorem strongAdt_leaf {D : BC.DeclCtx} {v : Value}
    (hv : ∀ T n cons αs? τs vs ηs τ_h_0?, v ≠ .adt T n cons αs? τs vs ηs τ_h_0?)
    (hc : ∀ e, v.childAt e = none) : v.StrongAdt D :=
  strongAdt_node hv fun e c he => by
    rw [hc e] at he
    cases he

private theorem strongAdt_unary {D : BC.DeclCtx} {v c : Value}
    (hv : ∀ T n cons αs? τs vs ηs τ_h_0?, v ≠ .adt T n cons αs? τs vs ηs τ_h_0?)
    (hc : ∀ e c', v.childAt e = some c' → c' = c) (h : c.StrongAdt D) : v.StrongAdt D :=
  strongAdt_node hv fun e c' he => hc e c' he ▸ h

private theorem strongAdt_bot_none {D : BC.DeclCtx} {τ : BC.Value} :
    (Value.bot none τ).StrongAdt D :=
  strongAdt_leaf (fun _ _ _ _ _ _ _ _ h => by cases h) fun e => by
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => rfl

private theorem strongAdt_lit {D : BC.DeclCtx} {q : Option (SymbolId × Bool)}
    {l : Literal} : (Value.lit q l).StrongAdt D :=
  strongAdt_leaf (fun _ _ _ _ _ _ _ _ h => by cases h) fun e => by
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => rfl

/-- **LLBCα subtyping keeps `Value.StrongAdt`** from a weakly well-formed source. -/
theorem Subtype.strongAdt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {v v' : Value} (h : Subtype D Δ Γ Α Λ v v') (hD : D.WellFormed)
    (hw : v.WeakWellFormed D Δ) (hs : v.StrongAdt D) : v'.StrongAdt D := by
  revert hw hs
  apply Subtype.rec (t := h)
    (motive_1 := fun _ _ _ v v' _ => v.WeakWellFormed D Δ → v.StrongAdt D → v'.StrongAdt D)
    (motive_2 := fun _ _ _ _ _ => True)
  case refl =>
    intro Γ Α Λ v v' he hw hs
    subst he
    exact hs
  case ghost =>
    intro Γ Α Λ v v' _ hstep hw hs
    cases hstep
    case deadMutBorrow hv hv' _ _ _ =>
      subst hv hv'
      exact strongAdt_leaf (fun _ _ _ _ _ _ _ _ h => by cases h) fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl
    case cyclicMutBorrow hv hv' _ _ _ =>
      subst hv hv'
      refine strongAdt_unary (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e c he => ?_)
        (hs.child (e := .cycle) rfl)
      cases e with
      | cycle => exact (Option.some.inj he).symm
      | var | deref | loan | bot | field | ifThenElse => cases he
    case activatedResLoan hv hv' _ _ _ =>
      subst hv hv'
      refine strongAdt_unary (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e c he => ?_)
        (hs.child (e := .loan) rfl)
      cases e with
      | loan => exact (Option.some.inj he).symm
      | var | deref | cycle | bot | field | ifThenElse => cases he
    case ifThenElse hv hv' _ _ _ =>
      subst hv hv'
      refine strongAdt_unary (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e c he => ?_)
        (hs.child (e := .ifThenElse) rfl)
      cases e with
      | ifThenElse => exact (Option.some.inj he).symm
      | var | deref | loan | cycle | bot | field => cases he
  case transRule =>
    intro Γ Α Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂ hw hs
    exact ih₁₂ (h₀₁.weak_compat hD hw).1 (ih₀₁ hw hs)
  case literalValue =>
    intro Γ Α Λ v v' lit hv hv' hw hs
    subst hv'
    exact strongAdt_lit
  case symbolicElim =>
    intro Γ Α Λ v v' s v_lit hv hv' hw hs
    subst hv'
    exact strongAdt_lit
  case symbolicSubtype =>
    intro Γ Α Λ v v' s vis v_lit v'_lit hv hv' hsubLit ih hw hs
    subst hv'
    exact strongAdt_lit
  case fnPtr =>
    intro Γ Α Λ v v' f τs τ_fn τ'_fn τ_fn_0 n' C' τs' τ' hv hv' hshape hsubFn hw hs
    subst hv'
    exact strongAdt_leaf (fun _ _ _ _ _ _ _ _ h => by cases h) fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  case fnPtr => intros; trivial
  case ifThenElse =>
    intro Γ Α Λ source target v v' s b τ_i_0 τ τ' hv hv' hinner ht ih hw hs
    subst hv
    subst hv'
    simp only [Value.WeakWellFormed] at hw
    refine strongAdt_unary (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e c he => ?_)
      (ih hw.1 (hs.child (e := .ifThenElse) rfl))
    cases e with
    | ifThenElse => exact (Option.some.inj he).symm
    | var | deref | loan | cycle | bot | field => cases he
  case mutBorrow =>
    intro Γ Α Λ v v' ℓ α₀ α β τ_p_0 τ_p τ'_p v_c v'_c hv hv' hα hpromise hsubInner ih hw hs
    subst hv
    subst hv'
    simp only [Value.WeakWellFormed] at hw
    refine strongAdt_unary (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e c he => ?_)
      (ih hw.2.1 (hs.child (e := .deref) rfl))
    cases e with
    | deref => exact (Option.some.inj he).symm
    | var | loan | cycle | bot | field | ifThenElse => cases he
  case deadMutBorrow =>
    intro Γ Α Λ v v' α β τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c hv hv' hα hpromise hcurrent hw hs
    subst hv'
    exact strongAdt_leaf (fun _ _ _ _ _ _ _ _ h => by cases h) fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  case shrBorrow =>
    intro Γ Α Λ v v' ℓ α₀ τ₀ α β τ τ' hv hv' hα hshared hw hs
    subst hv'
    exact strongAdt_leaf (fun _ _ _ _ _ _ _ _ h => by cases h) fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  case deadShrBorrow =>
    intro Γ Α Λ v v' α β τ₀ τ τ' hv hv' hα hshared hw hs
    subst hv'
    exact strongAdt_leaf (fun _ _ _ _ _ _ _ _ h => by cases h) fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  case mutLoan =>
    intro Γ Α Λ v v' vis vis' ℓ α₀ α β τ_f τs τs' hv hv' hα hprefix hseq hdead hw hs
    subst hv'
    exact strongAdt_leaf (fun _ _ _ _ _ _ _ _ h => by cases h) fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  case cyclicMutLoan =>
    intro Γ Α Λ v v' vis vis' ℓ Α_c α β τ_f τs τs' hv hv' hα hprefix hseq hdead hw hs
    subst hv'
    exact strongAdt_leaf (fun _ _ _ _ _ _ _ _ h => by cases h) fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  case cyclicMutBorrow =>
    intro Γ Α Λ v v' ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c hv hv' hα hpromise hcurrent
      hw hs
    subst hv
    subst hv'
    refine strongAdt_unary (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e c he => ?_)
      (hs.child (e := .cycle) rfl)
    cases e with
    | cycle => exact (Option.some.inj he).symm
    | var | deref | loan | bot | field | ifThenElse => cases he
  case virtualMutLoan =>
    intro Γ Α Λ v v' v_inner v'_inner α₀ α β τ_f τs τs' hv hv' hα hprefix hsubInner hseq
      hbase hforget ih _ hw hs
    subst hv
    subst hv'
    simp only [Value.WeakWellFormed] at hw
    refine strongAdt_unary (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e c he => ?_)
      (ih hw.1 (hs.child (e := .loan) rfl))
    cases e with
    | loan => exact (Option.some.inj he).symm
    | var | deref | cycle | bot | field | ifThenElse => cases he
  case fakeMutLoan =>
    intro Γ Α Λ v v' v_inner v'_inner α β hv hv' hα hsubInner ih hw hs
    subst hv
    subst hv'
    simp only [Value.WeakWellFormed] at hw
    refine strongAdt_unary (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e c he => ?_)
      (ih hw (hs.child (e := .loan) rfl))
    cases e with
    | loan => exact (Option.some.inj he).symm
    | var | deref | cycle | bot | field | ifThenElse => cases he
  case fakeMutLoanDeadLeft =>
    intro Γ Α Λ v v' v_inner α hv hdead hsubInner ih hw hs
    subst hv
    simp only [Value.WeakWellFormed] at hw
    exact ih hw (hs.child (e := .loan) rfl)
  case shrLoan =>
    intro Γ Α Λ v v' v_inner v'_inner vis vis' ℓ α β hv hv' hα hhidden hsubInner ih hw hs
    subst hv
    subst hv'
    simp only [Value.WeakWellFormed] at hw
    refine strongAdt_unary (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e c he => ?_)
      (ih hw (hs.child (e := .loan) rfl))
    cases e with
    | loan => exact (Option.some.inj he).symm
    | var | deref | cycle | bot | field | ifThenElse => cases he
  case shrLoanDeadLeft =>
    intro Γ Α Λ v v' v_inner vis ℓ α hv hdead hsubInner ih hw hs
    subst hv
    simp only [Value.WeakWellFormed] at hw
    exact ih hw (hs.child (e := .loan) rfl)
  case box =>
    intro Γ Α Λ v v' v_inner v'_inner hv hv' hsubInner ih hw hs
    subst hv
    subst hv'
    simp only [Value.WeakWellFormed] at hw
    refine strongAdt_unary (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e c he => ?_)
      (ih hw (hs.child (e := .deref) rfl))
    cases e with
    | deref => exact (Option.some.inj he).symm
    | var | loan | cycle | bot | field | ifThenElse => cases he
  case tuple =>
    intro Γ Α Λ v v' vs vs' hv hv' hlen hsubs ih hw hs
    subst hv
    subst hv'
    simp only [Value.WeakWellFormed] at hw
    refine strongAdt_node (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e c he => ?_)
    cases e with
    | field i =>
        simp only [Value.childAt] at he
        obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp he
        have hi : i < vs.length := by omega
        exact ih i hi (Values.WeakWellFormed.get hw (List.getElem?_eq_getElem hi))
          (hs.child (e := .field i) (List.getElem?_eq_getElem hi))
    | var | deref | loan | cycle | bot | ifThenElse => cases he
  case bot =>
    intro Γ Α Λ v v' v_inner v'_inner τ_b hv hv' hsubInner hforget hcompat ih _ hw hs
    subst hv
    subst hv'
    refine strongAdt_unary (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e c he => ?_)
      (ih hw hs)
    cases e with
    | bot => exact (Option.some.inj he).symm
    | var | deref | loan | cycle | field | ifThenElse => cases he
  case botBotEmpty =>
    intro Γ Α Λ v v' τ τ_b hv hv' hcompat hw hs
    subst hv'
    exact strongAdt_bot_none
  case botBotValue =>
    intro Γ Α Λ v v' v_inner w_inner τ τ' hv hv' hcompat hsubInner hforget hinnerCompat ih _
      hw hs
    subst hv
    subst hv'
    simp only [Value.WeakWellFormed] at hw
    refine strongAdt_unary (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e c he => ?_)
      (ih hw.2.1 (hs.child (e := .bot) rfl))
    cases e with
    | bot => exact (Option.some.inj he).symm
    | var | deref | loan | cycle | field | ifThenElse => cases he
  case virtualMutLoanRight =>
    intro Γ Α Λ v v' v_inner v'_inner α τ_f τs hv hv' hlive hsubInner hforget hbase hseq ih _
      hw hs
    subst hv
    subst hv'
    refine strongAdt_unary (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e c he => ?_)
      (ih hw hs)
    cases e with
    | loan => exact (Option.some.inj he).symm
    | var | deref | cycle | bot | field | ifThenElse => cases he
  case fakeMutLoanRight =>
    intro Γ Α Λ v v' v_inner v'_inner α hv hv' hsubInner ih hw hs
    subst hv
    subst hv'
    refine strongAdt_unary (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e c he => ?_)
      (ih hw hs)
    cases e with
    | loan => exact (Option.some.inj he).symm
    | var | deref | cycle | bot | field | ifThenElse => cases he
  case shrLoanRight =>
    intro Γ Α Λ v v' v_inner v'_inner vis ℓ α hv hv' hfresh hvalueFresh hhidden hsubInner ih
      hw hs
    subst hv
    subst hv'
    refine strongAdt_unary (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e c he => ?_)
      (ih hw hs)
    cases e with
    | loan => exact (Option.some.inj he).symm
    | var | deref | cycle | bot | field | ifThenElse => cases he
  case virtualMutLoanDeadLeft =>
    intro Γ Α Λ v v' v_inner α₀ α τ_f τ_seq vl hv hdead hlen hfirst hlast hsubs htos ih hw hs
    subst hv
    simp only [Value.WeakWellFormed] at hw
    have hchain : ∀ i (hi : i ≤ (τ_f :: τ_seq).length),
        vl[i].WeakWellFormed D Δ ∧ vl[i].StrongAdt D := by
      intro i hi
      induction i with
      | zero =>
          rw [hfirst]
          exact ⟨hw.1, hs.child (e := .loan) rfl⟩
      | succ i ihIndex =>
          have hprev := ihIndex (Nat.le_of_succ_le hi)
          exact ⟨((hsubs i (Nat.lt_of_succ_le hi)).weak_compat hD hprev.1).1,
            ih i (Nat.lt_of_succ_le hi) hprev.1 hprev.2⟩
    have hl := (hchain (τ_f :: τ_seq).length (Nat.le_refl _)).2
    rw [hlast] at hl
    exact hl
  case adt =>
    intro Γ Α Λ v v' T n cons cons' αs αs' τs τs' vs vs' ηs ηs' τ_h_0? τ'_h_0?
      hv hv' hshape hshape' hhid hlenη hlenττ' hcompatτ hbcsub hpinCons hpin hlen hfieldsub
      hfieldTypes ih hw hs
    subst hv
    subst hv'
    simp only [Value.WeakWellFormed] at hw
    apply Value.ReadProperty.of_children
    · intro T₁ n₁ cons₁ αs₁ τs₁ vs₁ ηs₁ τ₁ he
      cases he
      refine ⟨fun hne => ?_, fun hc T_d hT hex hnil => ?_,
        fun αs₀ τ_h hαs hc hne hτ => ?_⟩
      · cases cons' with
        | true => exact hlenη rfl hne
        | false =>
            obtain ⟨T_d, -, -, hT, -, -, hη, -⟩ := hfieldTypes rfl
            exact ⟨T_d, hT, hη⟩
      · obtain ⟨T_d', -, -, hT', -, -, hη, -⟩ := hfieldTypes hc
        cases hT.unique hT'
        rw [hnil] at hη
        exact hex (List.eq_nil_of_length_eq_zero hη.symm)
      · obtain ⟨T_d', αs'', hαs'', hT', hlenα', -⟩ := hfieldTypes hc
        rw [hαs''] at hαs
        cases hαs
        have hpin' := hpin αs₀ ⟨hαs'', hc⟩
        subst hαs''
        cases cons with
        | true =>
            simp only [↓reduceIte, ne_eq, hne, not_false_eq_true] at hpin'
            rw [hpin'] at hτ
            cases hτ
            subst hc
            exact .refl (by simp [Value.toBC])
        | false =>
            subst hc
            have hηs : ηs' = ηs := by
              rcases hhid with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨-, h, -⟩
              · cases h
              · cases h
              · exact h
              · cases h
            subst hηs
            simp only [Bool.false_eq_true, ↓reduceIte] at hpin'
            rw [hpin'] at hτ
            obtain ⟨αs₁, rfl⟩ : ∃ αs₁, αs = some αs₁ := by
              cases αs with
              | none => exact absurd (hshape.mpr rfl) (by simp)
              | some αs₁ => exact ⟨αs₁, rfl⟩
            obtain ⟨T_d, hT, -, hlenα, -⟩ := hw.1
            cases hT.unique hT'
            have hroot := Value.ReadProperty.root hs T n false (some αs₁) τs vs ηs' τ_h_0? rfl
            refine (hroot.2.2 αs₁ τ_h rfl rfl hne hτ).trans ?_
            exact BC.Compat.adt (T := T) (αs := αs₁) (αs' := αs₀)
              (by simp [Value.toBC, flatMap_ofOpt])
              (by simp [Value.toBC, flatMap_ofOpt])
              ((hlenα αs₁ rfl).trans hlenα'.symm) hlenττ' hcompatτ
    · intro e c he
      cases e with
      | field i =>
          simp only [Value.childAt] at he
          obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp he
          have hi : i < vs.length := by omega
          exact ih i hi (Values.WeakWellFormed.get hw.2.1 (List.getElem?_eq_getElem hi))
            (hs.child (e := .field i) (List.getElem?_eq_getElem hi))
      | var | deref | loan | cycle | bot | ifThenElse => cases he
  case resLoan =>
    intro Γ Α Λ v v' c c' res res' vis vis' ℓ α₀ β₀ α α' β β' p p' f ts ts'
      hv hv' ha hb hp hi hpre hsq hd hf ht hvis ih ihf hw hs
    subst hv
    subst hv'
    simp only [Value.WeakWellFormed] at hw
    refine strongAdt_unary (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e c he => ?_)
      (ih hw.1 (hs.child (e := .loan) rfl))
    cases e with
    | loan => exact (Option.some.inj he).symm
    | var | deref | cycle | bot | field | ifThenElse => cases he
  case resBorrow =>
    intro Γ Α Λ v v' res res' ℓ α₀ α α' β₀ β β' p f₀ f f' ts ts' hv hv' ha hb hpre hsq hf hres
      hw hs
    subst hv'
    exact strongAdt_leaf (fun _ _ _ _ _ _ _ _ h => by cases h) fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  case cyclicResLoan =>
    intro Γ Α Λ v v' c vis vis' ℓ Α_c β₀ β β' f ts ts' hv hv' hb hpre hsq hd hw hs
    subst hv
    subst hv'
    refine strongAdt_unary (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e c' he => ?_)
      (hs.child (e := .loan) rfl)
    cases e with
    | loan => exact (Option.some.inj he).symm
    | var | deref | cycle | bot | field | ifThenElse => cases he
  case cyclicResBorrow =>
    intro Γ Α Λ v v' ℓ Α_c β₀ β β' f₀ f f' p ts ts' hv hv' hb hpre hf hsq hw hs
    subst hv'
    exact strongAdt_leaf (fun _ _ _ _ _ _ _ _ h => by cases h) fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  case activatedResLoan =>
    intro Γ Α Λ v v' l l' α α' β β' p p' c c' f f' hv hv' hsq hd hi ht ih hw hs
    subst hv
    subst hv'
    simp only [Value.WeakWellFormed] at hw
    refine strongAdt_unary (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e c he => ?_)
      (ih hw.2.1 (hs.child (e := .loan) rfl))
    cases e with
    | loan => exact (Option.some.inj he).symm
    | var | deref | cycle | bot | field | ifThenElse => cases he
  case activatedResBorrow =>
    intro Γ Α Λ v v' b b' α α' β β' p p' f f' hv hv' hsq hi ht ih hw hs
    subst hv
    subst hv'
    simp only [Value.WeakWellFormed] at hw
    refine strongAdt_unary (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e c he => ?_)
      (ih hw.2.1 (hs.child (e := .loan) rfl))
    cases e with
    | loan => exact (Option.some.inj he).symm
    | var | deref | cycle | bot | field | ifThenElse => cases he
  case activatedResLoanLeft =>
    intro Γ Α Λ v v' l α β p c f hv hd hi ht ih hw hs
    subst hv
    simp only [Value.WeakWellFormed] at hw
    exact ih hw.2.1 (hs.child (e := .loan) rfl)
  case activatedResBorrowLeft =>
    intro Γ Α Λ v v' b α β p f hv hd hi ht ih hw hs
    subst hv
    simp only [Value.WeakWellFormed] at hw
    exact ih hw.2.1 (hs.child (e := .loan) rfl)
  case activatedResLoanRight =>
    intro Γ Α Λ v v' α β p c f hv hd hpc hcf ht hw hs
    subst hv
    refine strongAdt_unary (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e c' he => ?_) hs
    cases e with
    | loan => exact (Option.some.inj he).symm
    | var | deref | cycle | bot | field | ifThenElse => cases he
  case activatedResBorrowRight =>
    intro Γ Α Λ v v' α β p f hv ht hw hs
    subst hv
    refine strongAdt_unary (fun _ _ _ _ _ _ _ _ h => by cases h) (fun e c' he => ?_) hs
    cases e with
    | loan => exact (Option.some.inj he).symm
    | var | deref | cycle | bot | field | ifThenElse => cases he
  case lit => intros; trivial
  case resLoan => intros; trivial
  case resBorrow => intros; trivial
  case activatedResLoan => intros; trivial
  case activatedResBorrow => intros; trivial
  case cyclicResLoan => intros; trivial
  case cyclicResBorrow => intros; trivial
  case var => intros; trivial
  case tuple => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case cyclicMutLoan => intros; trivial
  case cyclicMutBorrow => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial
  case adt => intros; trivial
  case ifThenElse => intros; trivial

end BorrowCheck.LLBCA

end
