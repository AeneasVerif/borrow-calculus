module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.StructAtDKit
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableEval

@[expose] public section

/-! # Node-wise maps for the `StructAtD` kit (proof layer)

Round 36 (`reports/bc3-w1-r36.md`). The instances of `Value.NodeMapTuD` and `Value.NodeHeadsTuD`:
the erasure of the cyclic sets (`Value.eraseCyclicSets`, types and heads unchanged) and a lifetime
substitution (`Value.substLifetimes σ` over `BC.Ty.substLifetimes σ`, heads renamed by `σ`). -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### The erasure of the cyclic sets -/

/-- The children of the erased value are the erased children. -/
theorem Value.childAt_eraseCyclicSets_tuD (v : Value) (e : PathElem) :
    v.eraseCyclicSets.childAt e = (v.childAt e).map Value.eraseCyclicSets := by
  cases v with
  | tuple vs =>
      cases e with
      | field i =>
          simp [Value.eraseCyclicSets, Value.childAt, Values.eraseCyclicSets_eq_map,
            List.getElem?_map]
      | var | deref | loan | cycle | bot | ifThenElse =>
          simp [Value.eraseCyclicSets, Value.childAt]
  | adt T n c h τs vs ηs ζ φ =>
      cases e with
      | field i =>
          simp [Value.eraseCyclicSets, Value.childAt, Values.eraseCyclicSets_eq_map,
            List.getElem?_map]
      | var | deref | loan | cycle | bot | ifThenElse =>
          simp [Value.eraseCyclicSets, Value.childAt]
  | variants T n τs vs V =>
      cases e with
      | field i =>
          simp [Value.eraseCyclicSets, Value.childAt, Values.eraseCyclicSets_eq_map,
            List.getElem?_map]
      | var | deref | loan | cycle | bot | ifThenElse =>
          simp [Value.eraseCyclicSets, Value.childAt]
  | bot o τ | deadMutBorrow _ _ _ _ τ o | deadShrBorrow _ _ τ o =>
      cases o with
      | none | some =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.eraseCyclicSets, Value.childAt]
  | lit | var | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
  | cyclicResLoan | box | fnPtr | ifThenElse =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp [Value.eraseCyclicSets, Value.childAt]

/-- The erased value of a mutable loan is a mutable loan. -/
theorem Value.eq_mutLoan_of_eraseCyclicSets_tuD {v : Value} {vis : Bool} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (h : v.eraseCyclicSets = .mutLoan vis ℓ α₀ α τ_f τs) : v = .mutLoan vis ℓ α₀ α τ_f τs := by
  cases v with
  | mutLoan => simpa [Value.eraseCyclicSets] using h
  | bot o τ => cases o with | none | some => simp [Value.eraseCyclicSets] at h
  | lit | var | tuple | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
  | cyclicResLoan | box | adt | variants | fnPtr | ifThenElse => simp [Value.eraseCyclicSets] at h

/-- (F6″) The erasure of the cyclic sets keeps live reservations both ways. -/
theorem Value.isLiveRes_eraseCyclicSets_tuD (v : Value) :
    v.eraseCyclicSets.IsLiveRes ↔ v.IsLiveRes := by
  cases v with
  | resLoan res =>
      cases res with
      | true => simp [Value.eraseCyclicSets, Value.IsLiveRes]
      | false => simp [Value.eraseCyclicSets, Value.IsLiveRes]
  | bot o τ => cases o with | none | some => simp [Value.eraseCyclicSets, Value.IsLiveRes]
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan
  | cyclicResLoan | box | adt | variants | fnPtr | ifThenElse =>
      simp [Value.eraseCyclicSets, Value.IsLiveRes]

/-- (Fix T) Holding a live reservation is kept by the erasure. -/
theorem Value.holdsLiveRes_eraseCyclicSets_tuD : ∀ v : Value,
    v.eraseCyclicSets.HoldsLiveRes ↔ v.HoldsLiveRes
  | .shrLoan vis ℓ α w => by
      simp only [Value.eraseCyclicSets, Value.HoldsLiveRes]
      exact Value.holdsLiveRes_eraseCyclicSets_tuD w
  | .fakeMutLoan α w => by
      simp only [Value.eraseCyclicSets, Value.HoldsLiveRes]
      exact Value.holdsLiveRes_eraseCyclicSets_tuD w
  | .ifThenElse s b w τi τ => by
      simp only [Value.eraseCyclicSets, Value.HoldsLiveRes]
      exact Value.holdsLiveRes_eraseCyclicSets_tuD w
  | .resLoan true .. => by simp [Value.eraseCyclicSets, Value.HoldsLiveRes]
  | .resLoan false .. => by simp [Value.eraseCyclicSets, Value.HoldsLiveRes]
  | .bot none _ => by simp [Value.eraseCyclicSets, Value.HoldsLiveRes]
  | .bot (some _) _ => by simp [Value.eraseCyclicSets, Value.HoldsLiveRes]
  | .lit .. | .var .. | .tuple .. | .mutLoan .. | .mutBorrow .. | .deadMutBorrow ..
  | .cyclicMutLoan .. | .cyclicMutBorrow .. | .pinnedMutBorrow .. | .virtualMutLoan ..
  | .shrBorrow .. | .deadShrBorrow .. | .resBorrow .. | .activatedResBorrow ..
  | .cyclicResBorrow .. | .activatedResLoan .. | .cyclicResLoan .. | .box .. | .adt ..
  | .variants .. | .fnPtr .. => by simp [Value.eraseCyclicSets, Value.HoldsLiveRes]

/-- (F6″) A live reservation of the erasure is the erasure of one. -/
theorem Value.eq_liveRes_of_eraseCyclicSets_tuD {v w : Value} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τp τf : BC.Ty} {vis : Bool} {τs : List BC.Ty}
    (h : v.eraseCyclicSets = .resLoan true ℓ α₀ α τp w vis β₀ β τf τs) :
    ∃ w₀, v = .resLoan true ℓ α₀ α τp w₀ vis β₀ β τf τs := by
  cases v with
  | resLoan =>
      simp only [Value.eraseCyclicSets, Value.resLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, -, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨_, rfl⟩
  | bot o τ => cases o with | none | some => simp [Value.eraseCyclicSets] at h
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan
  | cyclicResLoan | box | adt | variants | fnPtr | ifThenElse => simp [Value.eraseCyclicSets] at h

/-- (F6″) A lifetime substitution keeps live reservations both ways. -/
theorem Value.isLiveRes_substLifetimes_tuD (σ : Lifetime → Lifetime) (v : Value) :
    (v.substLifetimes σ).IsLiveRes ↔ v.IsLiveRes := by
  cases v with
  | resLoan res =>
      cases res with
      | true => simp [Value.substLifetimes, Value.IsLiveRes]
      | false => simp [Value.substLifetimes, Value.IsLiveRes]
  | bot o τ => cases o with | none | some => simp [Value.substLifetimes, Value.IsLiveRes]
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan
  | cyclicResLoan | box | adt | variants | fnPtr | ifThenElse =>
      simp [Value.substLifetimes, Value.IsLiveRes]

/-- (Fix T) Holding a live reservation is kept by a lifetime substitution. -/
theorem Value.holdsLiveRes_substLifetimes_tuD (σ : Lifetime → Lifetime) : ∀ v : Value,
    (v.substLifetimes σ).HoldsLiveRes ↔ v.HoldsLiveRes
  | .shrLoan vis ℓ α w => by
      simp only [Value.substLifetimes, Value.HoldsLiveRes]
      exact Value.holdsLiveRes_substLifetimes_tuD σ w
  | .fakeMutLoan α w => by
      simp only [Value.substLifetimes, Value.HoldsLiveRes]
      exact Value.holdsLiveRes_substLifetimes_tuD σ w
  | .ifThenElse s b w τi τ => by
      simp only [Value.substLifetimes, Value.HoldsLiveRes]
      exact Value.holdsLiveRes_substLifetimes_tuD σ w
  | .resLoan true .. => by simp [Value.substLifetimes, Value.HoldsLiveRes]
  | .resLoan false .. => by simp [Value.substLifetimes, Value.HoldsLiveRes]
  | .bot none _ => by simp [Value.substLifetimes, Value.HoldsLiveRes]
  | .bot (some _) _ => by simp [Value.substLifetimes, Value.HoldsLiveRes]
  | .lit .. | .var .. | .tuple .. | .mutLoan .. | .mutBorrow .. | .deadMutBorrow ..
  | .cyclicMutLoan .. | .cyclicMutBorrow .. | .pinnedMutBorrow .. | .virtualMutLoan ..
  | .shrBorrow .. | .deadShrBorrow .. | .resBorrow .. | .activatedResBorrow ..
  | .cyclicResBorrow .. | .activatedResLoan .. | .cyclicResLoan .. | .box .. | .adt ..
  | .variants .. | .fnPtr .. => by simp [Value.substLifetimes, Value.HoldsLiveRes]

/-- (F6″) A live reservation of a substitution is the substitution of one. -/
theorem Value.eq_liveRes_of_substLifetimes_tuD (σ : Lifetime → Lifetime) {v w : Value}
    {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τp τf : BC.Ty} {vis : Bool}
    {τs : List BC.Ty} (h : v.substLifetimes σ = .resLoan true ℓ α₀ α τp w vis β₀ β τf τs) :
    ∃ α₀' α' τp' w₀ β₀' β' τf' τs',
      v = .resLoan true ℓ α₀' α' τp' w₀ vis β₀' β' τf' τs' ∧ α₀ = σ α₀' ∧ β₀ = σ β₀' := by
  cases v with
  | resLoan =>
      simp only [Value.substLifetimes, Value.resLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, -, -, -, rfl, rfl, -, -, -⟩ := h
      exact ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl⟩
  | bot o τ => cases o with | none | some => simp [Value.substLifetimes] at h
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan
  | cyclicResLoan | box | adt | variants | fnPtr | ifThenElse => simp [Value.substLifetimes] at h

/-- (F6″) Type-level `∅` loan layers and reserved types of a substitution. -/
theorem BC.Ty.eq_mutLoanNone_of_substLifetimes_tuD (σ : Lifetime → Lifetime) {τ x : BC.Ty}
    (h : τ.substLifetimes σ = .mutLoan none x) : ∃ τ₀, τ = .mutLoan none τ₀ := by
  cases τ with
  | mutLoan α τ₀ =>
      cases α with
      | none => exact ⟨τ₀, rfl⟩
      | some a => simp [BC.Ty.substLifetimes] at h
  | lit | var | mutBorrow | shrBorrow | shrLoan | resBorrow | resLoan | box | tuple | adt
  | cons | variants | bot | fnPtr | symbolic | ifThenElse => simp [BC.Ty.substLifetimes] at h

theorem BC.Ty.eq_shrLoanNone_of_substLifetimes_tuD (σ : Lifetime → Lifetime) {τ x : BC.Ty}
    (h : τ.substLifetimes σ = .shrLoan none x) : ∃ τ₀, τ = .shrLoan none τ₀ := by
  cases τ with
  | shrLoan α τ₀ =>
      cases α with
      | none => exact ⟨τ₀, rfl⟩
      | some a => simp [BC.Ty.substLifetimes] at h
  | lit | var | mutBorrow | shrBorrow | mutLoan | resBorrow | resLoan | box | tuple | adt
  | cons | variants | bot | fnPtr | symbolic | ifThenElse => simp [BC.Ty.substLifetimes] at h

theorem BC.Ty.eq_resLoan_of_substLifetimes_tuD (σ : Lifetime → Lifetime)
    {τ : BC.Ty} {α' β' : Option BC.LftVar} {τp' τc' τf' : BC.Ty}
    (h : τ.substLifetimes σ = .resLoan α' τp' τc' β' τf') :
    ∃ α τp τc β τf, τ = .resLoan α τp τc β τf := by
  cases τ with
  | resLoan => exact ⟨_, _, _, _, _, rfl⟩
  | lit | var | mutBorrow | shrBorrow | mutLoan | resBorrow | shrLoan | box | tuple | adt
  | cons | variants | bot | fnPtr | symbolic | ifThenElse => simp [BC.Ty.substLifetimes] at h

theorem BC.Ty.eq_resBorrow_of_substLifetimes_tuD (σ : Lifetime → Lifetime)
    {τ : BC.Ty} {α' β' : Option BC.LftVar} {τc' τf' : BC.Ty}
    (h : τ.substLifetimes σ = .resBorrow α' τc' β' τf') :
    ∃ α τc β τf, τ = .resBorrow α τc β τf := by
  cases τ with
  | resBorrow => exact ⟨_, _, _, _, rfl⟩
  | lit | var | mutBorrow | shrBorrow | mutLoan | resLoan | shrLoan | box | tuple | adt
  | cons | variants | bot | fnPtr | symbolic | ifThenElse => simp [BC.Ty.substLifetimes] at h

/-- **The erasure of the cyclic sets is a node-wise map over the identity of types.** -/
theorem Value.nodeMap_eraseCyclicSets_tuD : Value.NodeMapTuD D Value.eraseCyclicSets id where
  childAt := Value.childAt_eraseCyclicSets_tuD
  spine v e := Value.foldedSpineAlong_eraseCyclicSets [e] v
  iteF _ _ _ a t := ⟨a, t, rfl⟩
  iteB _ _ _ _ _ _ h := by
    obtain ⟨u, rfl, -⟩ := Value.eq_ifThenElse_of_eraseCyclicSets h
    exact ⟨u, _, _, rfl⟩
  boxF _ := rfl
  boxB _ _ h := by
    obtain ⟨u, rfl, -⟩ := Value.eq_box_of_eraseCyclicSets h
    exact ⟨u, rfl⟩
  mbF _ _ _ _ _ _ := ⟨_, _, _, _, _, rfl⟩
  mbB _ _ _ _ _ _ _ h := by
    obtain ⟨u, rfl, -⟩ := Value.eq_mutBorrow_of_eraseCyclicSets h
    exact ⟨_, _, _, _, _, u, rfl⟩
  tupF ws := by simp [Value.eraseCyclicSets, Values.eraseCyclicSets_eq_map]
  tupB _ _ h := by
    obtain ⟨u, rfl, -⟩ := Value.eq_tuple_of_eraseCyclicSets h
    exact ⟨u, rfl⟩
  adtF T n c h τs vs ηs ζ φ := ⟨h, τs, ηs, ζ, φ,
    by simp [Value.eraseCyclicSets, Values.eraseCyclicSets_eq_map],
    fun _ αsT τsT => ⟨αsT, by simp, by simp⟩⟩
  adtB _ _ _ _ _ _ _ _ _ _ h := by
    obtain ⟨u, rfl, -⟩ := Value.eq_adt_of_eraseCyclicSets h
    exact ⟨_, _, u, _, _, _, rfl⟩
  tIte _ _ _ := rfl
  tMutLoan α _ := ⟨α, rfl⟩
  tShrLoan α _ := ⟨α, rfl⟩
  tBox _ := rfl
  tMB β p _ := ⟨β, p, rfl⟩
  tTup τs := by simp
  tCons _ _ τs _ := ⟨τs, by simp⟩
  tBot A := ⟨A, rfl⟩
  tBotB τ _ h := ⟨_, h⟩
  tIteB τ _ _ _ h := ⟨_, _, h⟩
  tBoxB τ _ h := ⟨_, h⟩
  tMBB τ _ _ _ h := ⟨_, _, _, h⟩
  tTupB τ _ h := ⟨_, h⟩
  tConsB τ _ _ _ _ h := ⟨_, _, h⟩
  tAdtB τ _ _ _ h := ⟨_, _, h⟩
  liveIff := Value.isLiveRes_eraseCyclicSets_tuD
  holdsLiveIff := Value.holdsLiveRes_eraseCyclicSets_tuD
  tMutLoanE _ := rfl
  tShrLoanE _ := rfl
  tMutLoanEB _ _ h := ⟨_, h⟩
  tShrLoanEB _ _ h := ⟨_, h⟩
  tResLoan α τ_p _ β _ := ⟨α, τ_p, β, rfl⟩
  tResLoanB _ _ _ _ _ _ h := ⟨_, _, _, _, _, h⟩
  tResBorrow α _ β τ_f := ⟨α, β, τ_f, rfl⟩
  tResBorrowB _ _ _ _ _ h := ⟨_, _, _, _, h⟩
  varF _ _ τs _ V := ⟨τs, V, by simp [Value.eraseCyclicSets, Values.eraseCyclicSets_eq_map]⟩
  varB _ _ _ _ _ _ h := by
    obtain ⟨u, rfl, -⟩ := Value.eq_variants_of_eraseCyclicSets h
    exact ⟨_, u, _, rfl⟩
  tVar _ τs _ := ⟨τs, by simp⟩
  tVarB _ _ _ _ h := ⟨_, _, h⟩
  tAdtFields _ _ _ αsT _ := ⟨αsT, by simp, by simp⟩

/-- **The erasure of the cyclic sets keeps the anchors, the loans and the borrow heads.** -/
theorem Value.nodeHeads_eraseCyclicSets_tuD : Value.NodeHeadsTuD Value.eraseCyclicSets id id where
  hdrF T n αs θ₀ τs vs ηs ζ φ := ⟨αs, θ₀, τs, ηs, ζ, φ,
    by simp [Value.eraseCyclicSets, Values.eraseCyclicSets_eq_map], fun _ => by simp⟩
  hdrB _ _ _ h _ _ _ _ _ he hs := by
    obtain ⟨u, rfl, -⟩ := Value.eq_adt_of_eraseCyclicSets he
    obtain ⟨⟨αs, θ₀⟩, rfl⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨αs, θ₀, _, u, _, _, _, rfl⟩
  arbF _ _ _ _ _ := ⟨_, _, _, rfl⟩
  arbB _ _ _ _ _ _ h := by
    obtain ⟨u, rfl, -⟩ := Value.eq_activatedResBorrow_of_eraseCyclicSets h
    exact ⟨_, _, _, _, u, rfl⟩
  arlF _ _ _ _ _ _ := ⟨_, _, _, _, rfl⟩
  arlB _ _ _ _ _ _ _ h := by
    obtain ⟨u, rfl, -⟩ := Value.eq_activatedResLoan_of_eraseCyclicSets h
    exact ⟨_, _, _, _, _, u, rfl⟩
  mbHead ℓ _ α p0 p _ := ⟨ℓ, p0, p, by simp [Value.eraseCyclicSets]⟩
  loanF x α₀ h := by
    rcases h with (⟨vis, ℓ, α, τ_f, τs, hr⟩ | ⟨α, v, τ_f, τs, hr⟩) |
      ⟨ℓ, a₀, α, τp, vc, vis, b₀, β, τf, τs, hr, ha⟩
    · obtain rfl := Read.det hr (.base rfl rfl)
      exact .inl (.inl ⟨vis, ℓ, α, τ_f, τs, .base rfl rfl⟩)
    · obtain rfl := Read.det hr (.base rfl rfl)
      exact .inl (.inr ⟨α, _, τ_f, τs, .base rfl rfl⟩)
    · obtain rfl := Read.det hr (.base rfl rfl)
      exact .inr ⟨ℓ, a₀, α, τp, _, vis, b₀, β, τf, τs, .base rfl rfl, ha⟩
  loanB x α₀ h := by
    rcases h with (⟨vis, ℓ, α, τ_f, τs, hr⟩ | ⟨α, v, τ_f, τs, hr⟩) |
      ⟨ℓ, a₀, α, τp, vc, vis, b₀, β, τf, τs, hr, ha⟩
    · obtain rfl := Value.eq_mutLoan_of_eraseCyclicSets_tuD (Read.det hr (.base rfl rfl)).symm
      exact ⟨α₀, .inl (.inl ⟨vis, ℓ, α, τ_f, τs, .base rfl rfl⟩), rfl⟩
    · obtain ⟨u, rfl, -⟩ :=
        Value.eq_virtualMutLoan_of_eraseCyclicSets (Read.det hr (.base rfl rfl)).symm
      exact ⟨α₀, .inl (.inr ⟨α, u, τ_f, τs, .base rfl rfl⟩), rfl⟩
    · obtain ⟨w₀, rfl⟩ :=
        Value.eq_liveRes_of_eraseCyclicSets_tuD (Read.det hr (.base rfl rfl)).symm
      exact ⟨α₀, .inr ⟨ℓ, a₀, α, τp, w₀, vis, b₀, β, τf, τs, .base rfl rfl, ha⟩, rfl⟩
  foldF _ _ h τs vs _ ζ φ := ⟨h, τs, Values.eraseCyclicSets vs, ζ, φ,
    by simp [Value.eraseCyclicSets]⟩
  foldB _ _ _ _ _ _ _ _ _ he := by
    obtain ⟨u, rfl, -⟩ := Value.eq_adt_of_eraseCyclicSets he
    exact ⟨_, _, u, _, _, _, rfl, by simp⟩


/-! ### A lifetime substitution -/

/-- The children of a substituted value are the substituted children. -/
theorem Value.childAt_substLifetimes_tuD (σ : Lifetime → Lifetime) (v : Value) (e : PathElem) :
    (v.substLifetimes σ).childAt e = (v.childAt e).map (Value.substLifetimes σ) := by
  cases v with
  | tuple vs =>
      cases e with
      | field i => simp [Value.substLifetimes, Value.childAt, List.getElem?_map]
      | var | deref | loan | cycle | bot | ifThenElse =>
          simp [Value.substLifetimes, Value.childAt]
  | adt T n c h τs vs ηs ζ φ =>
      cases e with
      | field i => simp [Value.substLifetimes, Value.childAt, List.getElem?_map]
      | var | deref | loan | cycle | bot | ifThenElse =>
          simp [Value.substLifetimes, Value.childAt]
  | variants T n τs vs V =>
      cases e with
      | field i => simp [Value.substLifetimes, Value.childAt, List.getElem?_map]
      | var | deref | loan | cycle | bot | ifThenElse =>
          simp [Value.substLifetimes, Value.childAt]
  | bot o τ | deadMutBorrow _ _ _ _ τ o | deadShrBorrow _ _ τ o =>
      cases o with
      | none | some =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.substLifetimes, Value.childAt]
  | lit | var | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
  | cyclicResLoan | box | fnPtr | ifThenElse =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp [Value.substLifetimes, Value.childAt]

/-- A substitution keeps the single folded-spine steps. -/
theorem Value.foldedSpineAlong_single_substLifetimes_tuD (σ : Lifetime → Lifetime) (v : Value)
    (e : PathElem) : (v.substLifetimes σ).FoldedSpineAlong [e] ↔ v.FoldedSpineAlong [e] := by
  cases v with
  | resLoan res =>
      cases res with
      | false | true =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.substLifetimes, Value.FoldedSpineAlong]
  | bot o τ =>
      cases o with
      | none | some =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              simp [Value.substLifetimes, Value.FoldedSpineAlong]
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan | box
  | adt | variants | fnPtr | ifThenElse =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp [Value.substLifetimes, Value.FoldedSpineAlong, List.getElem?_map]

/-- A substituted conditional is the substitution of one. -/
theorem Value.eq_ite_of_substLifetimes_tuD (σ : Lifetime → Lifetime) {v : Value}
    {s : SymbolicId} {b : Bool} {w : Value} {a t : BC.Ty}
    (h : v.substLifetimes σ = .ifThenElse s b w a t) :
    ∃ w₀ a₀ t₀, v = .ifThenElse s b w₀ a₀ t₀ := by
  cases v with
  | ifThenElse =>
      simp only [Value.substLifetimes, Value.ifThenElse.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      exact ⟨_, _, _, rfl⟩
  | bot o τ => cases o with | none | some => simp [Value.substLifetimes] at h
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
  | cyclicResLoan | box | adt | variants | fnPtr => simp [Value.substLifetimes] at h

/-- A substituted box is the substitution of one. -/
theorem Value.eq_box_of_substLifetimes_tuD (σ : Lifetime → Lifetime) {v : Value} {w : Value}
    (h : v.substLifetimes σ = .box w) : ∃ w₀, v = .box w₀ := by
  cases v with
  | box => exact ⟨_, rfl⟩
  | bot o τ => cases o with | none | some => simp [Value.substLifetimes] at h
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
  | cyclicResLoan | adt | variants | fnPtr | ifThenElse => simp [Value.substLifetimes] at h

/-- A substituted mutBorrow is the substitution of one. -/
theorem Value.eq_mutBorrow_of_substLifetimes_tuD (σ : Lifetime → Lifetime) {v : Value}
    {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {p0 p : BC.Ty} {w : Value}
    (h : v.substLifetimes σ = .mutBorrow ℓ α₀ α p0 p w) :
    ∃ ℓ' α₀' α' p0' p' w', v = .mutBorrow ℓ' α₀' α' p0' p' w' := by
  cases v with
  | mutBorrow => exact ⟨_, _, _, _, _, _, rfl⟩
  | bot o τ => cases o with | none | some => simp [Value.substLifetimes] at h
  | lit | var | tuple | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
  | cyclicResLoan | box | adt | variants | fnPtr | ifThenElse => simp [Value.substLifetimes] at h

/-- A substituted tuple is the substitution of one. -/
theorem Value.eq_tuple_of_substLifetimes_tuD (σ : Lifetime → Lifetime) {v : Value} {ws : List Value}
    (h : v.substLifetimes σ = .tuple ws) : ∃ ws₀, v = .tuple ws₀ := by
  cases v with
  | tuple => exact ⟨_, rfl⟩
  | bot o τ => cases o with | none | some => simp [Value.substLifetimes] at h
  | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
  | cyclicResLoan | box | adt | variants | fnPtr | ifThenElse => simp [Value.substLifetimes] at h

/-- A substituted ADT value is the substitution of one. -/
theorem Value.eq_adt_of_substLifetimes_tuD (σ : Lifetime → Lifetime) {v : Value} {T : String}
    {n : Nat} {c : Bool}
    {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool}
    (h : v.substLifetimes σ = .adt T n c hd τs vs ηs ζ φ) :
    ∃ hd₀ τs₀ vs₀ ηs₀ ζ₀ φ₀, v = .adt T n c hd₀ τs₀ vs₀ ηs₀ ζ₀ φ₀ ∧ hd₀.isSome = hd.isSome := by
  cases v with
  | adt =>
      simp only [Value.substLifetimes, Value.adt.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, -⟩ := h
      exact ⟨_, _, _, _, _, _, rfl, by simp⟩
  | bot o τ => cases o with | none | some => simp [Value.substLifetimes] at h
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
  | cyclicResLoan | box | variants | fnPtr | ifThenElse => simp [Value.substLifetimes] at h

/-- A substituted activated reserved borrow is the substitution of one. -/
theorem Value.eq_arb_of_substLifetimes_tuD (σ : Lifetime → Lifetime) {v : Value}
    {α β : Option Lifetime}
    {τ_p τ_f : BC.Ty} {c : Value}
    (h : v.substLifetimes σ = .activatedResBorrow α τ_p β τ_f c) :
    ∃ α₀ τ_p₀ β₀ τ_f₀ c₀, v = .activatedResBorrow α₀ τ_p₀ β₀ τ_f₀ c₀ := by
  cases v with
  | activatedResBorrow => exact ⟨_, _, _, _, _, rfl⟩
  | bot o τ => cases o with | none | some => simp [Value.substLifetimes] at h
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt
  | variants | fnPtr | ifThenElse => simp [Value.substLifetimes] at h

/-- A substituted activated reserved loan is the substitution of one. -/
theorem Value.eq_arl_of_substLifetimes_tuD (σ : Lifetime → Lifetime) {v : Value}
    {α β : Option Lifetime}
    {τ_p τ_c τ_f : BC.Ty} {c : Value}
    (h : v.substLifetimes σ = .activatedResLoan α τ_p τ_c β τ_f c) :
    ∃ α₀ τ_p₀ τ_c₀ β₀ τ_f₀ c₀, v = .activatedResLoan α₀ τ_p₀ τ_c₀ β₀ τ_f₀ c₀ := by
  cases v with
  | activatedResLoan => exact ⟨_, _, _, _, _, _, rfl⟩
  | bot o τ => cases o with | none | some => simp [Value.substLifetimes] at h
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | cyclicResLoan | box | adt
  | variants | fnPtr | ifThenElse => simp [Value.substLifetimes] at h

/-- A substituted mutable loan is the substitution of one. -/
theorem Value.eq_mutLoan_of_substLifetimes_tuD (σ : Lifetime → Lifetime) {v : Value}
    {vis : Bool} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (h : v.substLifetimes σ = .mutLoan vis ℓ α₀ α τ_f τs) :
    ∃ α₀' α' τ_f' τs', v = .mutLoan vis ℓ α₀' α' τ_f' τs' ∧ α₀ = σ α₀' := by
  cases v with
  | mutLoan =>
      simp only [Value.substLifetimes, Value.mutLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, -⟩ := h
      exact ⟨_, _, _, _, rfl, rfl⟩
  | bot o τ => cases o with | none | some => simp [Value.substLifetimes] at h
  | lit | var | tuple | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
  | cyclicResLoan | box | adt | variants | fnPtr | ifThenElse => simp [Value.substLifetimes] at h

/-- A substituted virtual mutable loan is the substitution of one. -/
theorem Value.eq_vml_of_substLifetimes_tuD (σ : Lifetime → Lifetime) {v : Value}
    {α₀ α : Lifetime} {w : Value}
    {τ_f : BC.Ty} {τs : List BC.Ty}
    (h : v.substLifetimes σ = .virtualMutLoan α₀ α w τ_f τs) :
    ∃ α₀' α' w' τ_f' τs', v = .virtualMutLoan α₀' α' w' τ_f' τs' ∧ α₀ = σ α₀' := by
  cases v with
  | virtualMutLoan =>
      simp only [Value.substLifetimes, Value.virtualMutLoan.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨_, _, _, _, _, rfl, rfl⟩
  | bot o τ => cases o with | none | some => simp [Value.substLifetimes] at h
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box
  | adt | variants | fnPtr | ifThenElse => simp [Value.substLifetimes] at h

/-- A substituted conditional type is the substitution of one. -/
theorem BC.Ty.eq_ite_of_substLifetimes_tuD (σ : Lifetime → Lifetime) {τ : BC.Ty}
    {s : SymbolicId} {a b : BC.Ty} (h : τ.substLifetimes σ = .ifThenElse s a b) :
    ∃ a₀ b₀, τ = .ifThenElse s a₀ b₀ := by
  cases τ with
  | ifThenElse =>
      simp only [BC.Ty.substLifetimes, BC.Ty.ifThenElse.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨_, _, rfl⟩
  | lit | var | mutBorrow | mutLoan | shrBorrow | shrLoan | resBorrow | resLoan | box
  | tuple | adt | cons | variants | bot | fnPtr | symbolic => simp [BC.Ty.substLifetimes] at h

/-- A substituted box type is the substitution of one. -/
theorem BC.Ty.eq_box_of_substLifetimes_tuD (σ : Lifetime → Lifetime) {τ : BC.Ty}
    {x : BC.Ty} (h : τ.substLifetimes σ = .box x) : ∃ τ₀, τ = .box τ₀ := by
  cases τ with
  | box =>
      exact ⟨_, rfl⟩
  | lit | var | mutBorrow | mutLoan | shrBorrow | shrLoan | resBorrow | resLoan | tuple
  | adt | cons | variants | bot | fnPtr | symbolic | ifThenElse => simp [BC.Ty.substLifetimes] at h

/-- A substituted borrow type is the substitution of one. -/
theorem BC.Ty.eq_mutBorrow_of_substLifetimes_tuD (σ : Lifetime → Lifetime) {τ : BC.Ty}
    {β : Option BC.LftVar} {p c : BC.Ty} (h : τ.substLifetimes σ = .mutBorrow β p c) :
    ∃ β₀ p₀ c₀, τ = .mutBorrow β₀ p₀ c₀ := by
  cases τ with
  | mutBorrow =>
      exact ⟨_, _, _, rfl⟩
  | lit | var | mutLoan | shrBorrow | shrLoan | resBorrow | resLoan | box | tuple | adt
  | cons | variants | bot | fnPtr | symbolic | ifThenElse => simp [BC.Ty.substLifetimes] at h

/-- A substituted tuple type is the substitution of one. -/
theorem BC.Ty.eq_tuple_of_substLifetimes_tuD (σ : Lifetime → Lifetime) {τ : BC.Ty}
    {xs : List BC.Ty} (h : τ.substLifetimes σ = .tuple xs) : ∃ τs, τ = .tuple τs := by
  cases τ with
  | tuple =>
      exact ⟨_, rfl⟩
  | lit | var | mutBorrow | mutLoan | shrBorrow | shrLoan | resBorrow | resLoan | box | adt
  | cons | variants | bot | fnPtr | symbolic | ifThenElse => simp [BC.Ty.substLifetimes] at h

/-- A substituted constructed type is the substitution of one. -/
theorem BC.Ty.eq_cons_of_substLifetimes_tuD (σ : Lifetime → Lifetime) {τ : BC.Ty}
    {T : String} {n : Nat} {τs xs : List BC.Ty}
    (h : τ.substLifetimes σ = .cons T n τs xs) : ∃ τs₀ υs, τ = .cons T n τs₀ υs := by
  cases τ with
  | cons =>
      simp only [BC.Ty.substLifetimes, BC.Ty.cons.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      exact ⟨_, _, rfl⟩
  | lit | var | mutBorrow | mutLoan | shrBorrow | shrLoan | resBorrow | resLoan | box
  | tuple | adt | variants | bot | fnPtr | symbolic | ifThenElse => simp [BC.Ty.substLifetimes] at h

/-- A substituted set of variants is the substitution of one. -/
theorem BC.Ty.eq_variants_of_substLifetimes_tuD (σ : Lifetime → Lifetime) {τ : BC.Ty}
    {T : String} {τs' : List BC.Ty} {W' : List (Option (List BC.Ty))}
    (h : τ.substLifetimes σ = .variants T τs' W') : ∃ τs W, τ = .variants T τs W := by
  cases τ with
  | variants =>
      rw [BC.Ty.substLifetimes_variants, BC.Ty.variants.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      exact ⟨_, _, rfl⟩
  | lit | var | mutBorrow | mutLoan | shrBorrow | shrLoan | resBorrow | resLoan | box
  | tuple | adt | cons | bot | fnPtr | symbolic | ifThenElse => simp [BC.Ty.substLifetimes] at h

/-- A substituted bottom type is the substitution of one. -/
theorem BC.Ty.eq_bot_of_substLifetimes_tuD (σ : Lifetime → Lifetime) {τ : BC.Ty}
    {A : BC.Ty} (h : τ.substLifetimes σ = .bot A) : ∃ A₀, τ = .bot A₀ := by
  cases τ with
  | bot =>
      exact ⟨_, rfl⟩
  | lit | var | mutBorrow | mutLoan | shrBorrow | shrLoan | resBorrow | resLoan | box
  | tuple | adt | cons | variants | fnPtr | symbolic | ifThenElse =>
      simp [BC.Ty.substLifetimes] at h

/-- Renamed optional lifetime variables that are optional free lifetimes were such. -/
theorem List.eq_map_ofOpt_of_rename_tuD (σ : Lifetime → Lifetime) :
    ∀ (l : List (Option BC.LftVar)) (l' : List (Option Lifetime)),
      l.map (fun α => α.map (BC.LftVar.rename σ)) = l'.map BC.LftVar.ofOpt →
      ∃ l₀ : List (Option Lifetime), l = l₀.map BC.LftVar.ofOpt
  | [], _, _ => ⟨[], rfl⟩
  | o :: l, [], h => by simp at h
  | o :: l, a :: l', h => by
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨l₀, rfl⟩ := List.eq_map_ofOpt_of_rename_tuD σ l l' h.2
      cases o with
      | none => exact ⟨none :: l₀, rfl⟩
      | some x =>
          cases x with
          | free y => exact ⟨some y :: l₀, rfl⟩
          | bound b =>
              cases a with
              | none => simp [BC.LftVar.ofOpt, BC.LftVar.rename] at h
              | some a => simp [BC.LftVar.ofOpt, BC.LftVar.rename] at h

/-- A substituted ADT type with free lifetime arguments is the substitution of one. -/
theorem BC.Ty.eq_adt_of_substLifetimes_tuD (σ : Lifetime → Lifetime) {τ : BC.Ty}
    {T : String} {αs' : List (Option Lifetime)} {τs' : List BC.Ty}
    (h : τ.substLifetimes σ = .adt T (αs'.map BC.LftVar.ofOpt) τs') :
    ∃ (αs : List (Option Lifetime)) (τs : List BC.Ty),
      τ = .adt T (αs.map BC.LftVar.ofOpt) τs := by
  cases τ with
  | adt T₀ αs₀ τs₀ =>
      simp only [BC.Ty.substLifetimes, BC.Ty.adt.injEq] at h
      obtain ⟨rfl, hα, -⟩ := h
      obtain ⟨l₀, rfl⟩ := List.eq_map_ofOpt_of_rename_tuD σ _ _ hα
      exact ⟨l₀, _, rfl⟩
  | lit | var | mutBorrow | mutLoan | shrBorrow | shrLoan | resBorrow | resLoan | box
  | tuple | cons | variants | bot | fnPtr | symbolic | ifThenElse =>
      simp [BC.Ty.substLifetimes] at h

/-- A renamed optional free lifetime is the free lifetime of the renamed one. -/
theorem List.map_ofOpt_rename_tuD (σ : Lifetime → Lifetime) (αs : List (Option Lifetime)) :
    (αs.map BC.LftVar.ofOpt).map (fun α => α.map (BC.LftVar.rename σ)) =
      (αs.map (Option.map σ)).map BC.LftVar.ofOpt := by
  simp only [List.map_map]
  refine List.map_congr_left fun a _ => ?_
  cases a with
  | none => rfl
  | some x => rfl

/-- The existential instantiation of a substituted value is the substituted one. -/
theorem List.ite_map_some_substLifetimes_tuD (σ : Lifetime → Lifetime) (c : Bool)
    (ηs : List Lifetime) :
    (if c then [] else (ηs.map σ).map some) =
      (if c then [] else ηs.map some).map (Option.map σ) := by
  cases c with
  | true => rfl
  | false => simp

/-- The substitution of a set-of-variants value. -/
theorem Value.substLifetimes_variants_tuD (σ : Lifetime → Lifetime) (T : String)
    (n : Nat) (τs : List BC.Ty) (vs : List Value) (V : List (Option (List BC.Ty))) :
    Value.substLifetimes σ (.variants T n τs vs V) =
      .variants T n (τs.map (BC.Ty.substLifetimes σ)) (vs.map (Value.substLifetimes σ))
        (V.map (Option.map (List.map (BC.Ty.substLifetimes σ)))) := by
  simp only [Value.substLifetimes, Value.variants.injEq, true_and]
  congr 1
  funext υs?
  cases υs? with
  | none => rfl
  | some => rfl

/-- A substituted set-of-variants value is the substitution of one. -/
theorem Value.eq_variants_of_substLifetimes_tuD (σ : Lifetime → Lifetime) {v : Value}
    {T : String} {n : Nat} {τs' : List BC.Ty} {vs' : List Value}
    {V' : List (Option (List BC.Ty))} (h : v.substLifetimes σ = .variants T n τs' vs' V') :
    ∃ τs vs V, v = .variants T n τs vs V := by
  cases v with
  | variants =>
      rw [Value.substLifetimes_variants_tuD, Value.variants.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      exact ⟨_, _, _, rfl⟩
  | bot o τ => cases o with | none | some => simp [Value.substLifetimes] at h
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
  | cyclicResLoan | box | adt | fnPtr | ifThenElse => simp [Value.substLifetimes] at h

/-- **A lifetime substitution is a node-wise map over the substitution of types.** -/
theorem Value.nodeMap_substLifetimes_tuD (σ : Lifetime → Lifetime) :
    Value.NodeMapTuD D (Value.substLifetimes σ) (BC.Ty.substLifetimes σ) where
  childAt := Value.childAt_substLifetimes_tuD σ
  spine := Value.foldedSpineAlong_single_substLifetimes_tuD σ
  iteF _ _ _ a t := ⟨a.substLifetimes σ, t.substLifetimes σ, by simp [Value.substLifetimes]⟩
  iteB _ _ _ _ _ _ h := Value.eq_ite_of_substLifetimes_tuD σ h
  boxF _ := by simp [Value.substLifetimes]
  boxB _ _ h := Value.eq_box_of_substLifetimes_tuD σ h
  mbF ℓ α₀ α p0 p _ := ⟨ℓ, σ α₀, α.map σ, p0.substLifetimes σ, p.substLifetimes σ,
    by simp [Value.substLifetimes]⟩
  mbB _ _ _ _ _ _ _ h := Value.eq_mutBorrow_of_substLifetimes_tuD σ h
  tupF _ := by simp [Value.substLifetimes]
  tupB _ _ h := Value.eq_tuple_of_substLifetimes_tuD σ h
  adtF T n c h τs vs ηs ζ φ := ⟨h.map (fun (αs, θ₀) => (αs.map (fun α => α.map σ),
    θ₀.substLifetimes σ)), τs.map (BC.Ty.substLifetimes σ), ηs.map σ, ζ.map σ, φ,
    by simp [Value.substLifetimes], fun T_d αsT τsT =>
    ⟨αsT.map (Option.map σ), by simp only [BC.Ty.substLifetimes, List.map_ofOpt_rename_tuD],
      by rw [List.ite_map_some_substLifetimes_tuD]
         exact BC.TypeDecl.fieldTypesExists_substLifetimes rfl⟩⟩
  adtB _ _ _ _ _ _ _ _ _ _ h := by
    obtain ⟨hd₀, τs₀, vs₀, ηs₀, ζ₀, φ₀, rfl, -⟩ := Value.eq_adt_of_substLifetimes_tuD σ h
    exact ⟨hd₀, τs₀, vs₀, ηs₀, ζ₀, φ₀, rfl⟩
  tIte _ _ _ := by simp [BC.Ty.substLifetimes]
  tMutLoan α _ := ⟨α.map (BC.LftVar.rename σ), by simp [BC.Ty.substLifetimes]⟩
  tShrLoan α _ := ⟨α.map (BC.LftVar.rename σ), by simp [BC.Ty.substLifetimes]⟩
  tBox _ := by simp [BC.Ty.substLifetimes]
  tMB β p _ := ⟨β.map (BC.LftVar.rename σ), p.substLifetimes σ, by simp [BC.Ty.substLifetimes]⟩
  tTup _ := by simp [BC.Ty.substLifetimes]
  tCons _ _ τs _ := ⟨τs.map (BC.Ty.substLifetimes σ), by simp [BC.Ty.substLifetimes]⟩
  tBot A := ⟨A.substLifetimes σ, by simp [BC.Ty.substLifetimes]⟩
  tBotB _ _ h := BC.Ty.eq_bot_of_substLifetimes_tuD σ h
  tIteB _ _ _ _ h := BC.Ty.eq_ite_of_substLifetimes_tuD σ h
  tBoxB _ _ h := BC.Ty.eq_box_of_substLifetimes_tuD σ h
  tMBB _ _ _ _ h := BC.Ty.eq_mutBorrow_of_substLifetimes_tuD σ h
  tTupB _ _ h := BC.Ty.eq_tuple_of_substLifetimes_tuD σ h
  tConsB _ _ _ _ _ h := BC.Ty.eq_cons_of_substLifetimes_tuD σ h
  tAdtB _ _ _ _ h := BC.Ty.eq_adt_of_substLifetimes_tuD σ h
  liveIff := Value.isLiveRes_substLifetimes_tuD σ
  holdsLiveIff := Value.holdsLiveRes_substLifetimes_tuD σ
  tMutLoanE _ := by simp [BC.Ty.substLifetimes]
  tShrLoanE _ := by simp [BC.Ty.substLifetimes]
  tMutLoanEB _ _ h := BC.Ty.eq_mutLoanNone_of_substLifetimes_tuD σ h
  tShrLoanEB _ _ h := BC.Ty.eq_shrLoanNone_of_substLifetimes_tuD σ h
  tResLoan α τ_p _ β _ := ⟨α.map (BC.LftVar.rename σ), τ_p.substLifetimes σ,
    β.map (BC.LftVar.rename σ), by simp [BC.Ty.substLifetimes]⟩
  tResLoanB _ _ _ _ _ _ h := BC.Ty.eq_resLoan_of_substLifetimes_tuD σ h
  tResBorrow α _ β τ_f := ⟨α.map (BC.LftVar.rename σ), β.map (BC.LftVar.rename σ),
    τ_f.substLifetimes σ, by simp [BC.Ty.substLifetimes]⟩
  tResBorrowB _ _ _ _ _ h := BC.Ty.eq_resBorrow_of_substLifetimes_tuD σ h
  varF T n τs vs V := ⟨τs.map (BC.Ty.substLifetimes σ),
    V.map (Option.map (List.map (BC.Ty.substLifetimes σ))),
    Value.substLifetimes_variants_tuD σ T n τs vs V⟩
  varB _ _ _ _ _ _ h := Value.eq_variants_of_substLifetimes_tuD σ h
  tVar T τs W := ⟨τs.map (BC.Ty.substLifetimes σ), BC.Ty.substLifetimes_variants σ T τs W⟩
  tVarB _ _ _ _ h := BC.Ty.eq_variants_of_substLifetimes_tuD σ h
  tAdtFields _ _ _ αsT _ := ⟨αsT.map (Option.map σ),
    by simp only [BC.Ty.substLifetimes, List.map_ofOpt_rename_tuD],
    BC.TypeDecl.fieldTypes_substLifetimes rfl⟩

/-- **A lifetime substitution keeps the anchors, and renames the loans and the borrow heads.** -/
theorem Value.nodeHeads_substLifetimes_tuD (σ : Lifetime → Lifetime) :
    Value.NodeHeadsTuD (Value.substLifetimes σ) (BC.Ty.substLifetimes σ) σ where
  hdrF T n αs θ₀ τs vs ηs ζ φ := ⟨αs.map (Option.map σ), θ₀.substLifetimes σ,
    τs.map (BC.Ty.substLifetimes σ), ηs.map σ, ζ.map σ, φ,
    by simp [Value.substLifetimes], fun T_d => by
      have h := BC.TypeDecl.fieldTypesExists_substLifetimes (T_d := T_d) (n := n) (αs := αs) (τs := τs)
        (γs := ηs.map some) (σ := σ) rfl
      rwa [List.map_map, show (Option.map σ ∘ some) = (some ∘ σ) from rfl, ← List.map_map] at h⟩
  hdrB _ _ _ _ _ _ _ _ _ he hs := by
    obtain ⟨hd₀, τs₀, vs₀, ηs₀, ζ₀, φ₀, rfl, hsome⟩ := Value.eq_adt_of_substLifetimes_tuD σ he
    rw [← hsome] at hs
    obtain ⟨⟨αs, θ₀⟩, rfl⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨αs, θ₀, τs₀, vs₀, ηs₀, ζ₀, φ₀, rfl⟩
  arbF α _ β τ_f _ := ⟨α.map σ, β.map σ, τ_f.substLifetimes σ, by simp [Value.substLifetimes]⟩
  arbB _ _ _ _ _ _ h := Value.eq_arb_of_substLifetimes_tuD σ h
  arlF α τ_p τ_c β _ _ := ⟨α.map σ, τ_p.substLifetimes σ, τ_c.substLifetimes σ, β.map σ,
    by simp [Value.substLifetimes]⟩
  arlB _ _ _ _ _ _ _ h := Value.eq_arl_of_substLifetimes_tuD σ h
  mbHead ℓ _ _ p0 p _ := ⟨ℓ, p0.substLifetimes σ, p.substLifetimes σ,
    by simp [Value.substLifetimes]⟩
  loanF x α₀ h := by
    rcases h with (⟨vis, ℓ, α, τ_f, τs, hr⟩ | ⟨α, v, τ_f, τs, hr⟩) |
      ⟨ℓ, a₀, α, τp, vc, vis, b₀, β, τf, τs, hr, ha⟩
    · obtain rfl := Read.det hr (.base rfl rfl)
      exact .inl (.inl ⟨vis, ℓ, σ α, τ_f.substLifetimes σ, τs.map (BC.Ty.substLifetimes σ),
        .base rfl (by simp [Value.substLifetimes])⟩)
    · obtain rfl := Read.det hr (.base rfl rfl)
      exact .inl (.inr ⟨σ α, v.substLifetimes σ, τ_f.substLifetimes σ,
        τs.map (BC.Ty.substLifetimes σ), .base rfl (by simp [Value.substLifetimes])⟩)
    · obtain rfl := Read.det hr (.base rfl rfl)
      refine .inr ⟨ℓ, σ a₀, α.map σ, τp.substLifetimes σ, vc.substLifetimes σ, vis, σ b₀,
        β.map σ, τf.substLifetimes σ, τs.map (BC.Ty.substLifetimes σ),
        .base rfl (by simp [Value.substLifetimes]), ?_⟩
      rcases ha with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
  loanB x α₀ h := by
    rcases h with (⟨vis, ℓ, α, τ_f, τs, hr⟩ | ⟨α, v, τ_f, τs, hr⟩) |
      ⟨ℓ, a₀, α, τp, vc, vis, b₀, β, τf, τs, hr, ha⟩
    · obtain ⟨α₀', α', τ_f', τs', rfl, rfl⟩ :=
        Value.eq_mutLoan_of_substLifetimes_tuD σ (Read.det hr (.base rfl rfl)).symm
      exact ⟨α₀', .inl (.inl ⟨vis, ℓ, α', τ_f', τs', .base rfl rfl⟩), rfl⟩
    · obtain ⟨α₀', α', w', τ_f', τs', rfl, rfl⟩ :=
        Value.eq_vml_of_substLifetimes_tuD σ (Read.det hr (.base rfl rfl)).symm
      exact ⟨α₀', .inl (.inr ⟨α', w', τ_f', τs', .base rfl rfl⟩), rfl⟩
    · obtain ⟨a₀', α', τp', w₀, b₀', β', τf', τs', rfl, rfl, rfl⟩ :=
        Value.eq_liveRes_of_substLifetimes_tuD σ (Read.det hr (.base rfl rfl)).symm
      rcases ha with rfl | rfl
      · exact ⟨a₀', .inr ⟨ℓ, a₀', α', τp', w₀, vis, b₀', β', τf', τs', .base rfl rfl, .inl rfl⟩,
          rfl⟩
      · exact ⟨b₀', .inr ⟨ℓ, a₀', α', τp', w₀, vis, b₀', β', τf', τs', .base rfl rfl, .inr rfl⟩,
          rfl⟩
  foldF _ _ h τs vs _ ζ φ := ⟨h.map fun x => (x.1.map (Option.map σ), x.2.substLifetimes σ),
    τs.map (BC.Ty.substLifetimes σ), vs.map (Value.substLifetimes σ), ζ.map σ, φ,
    by simp [Value.substLifetimes]⟩
  foldB _ _ _ _ _ _ _ _ _ he := by
    obtain ⟨hd₀, τs₀, vs₀, ηs₀, ζ₀, φ₀, rfl, -⟩ := Value.eq_adt_of_substLifetimes_tuD σ he
    simp only [Value.substLifetimes, Value.adt.injEq] at he
    exact ⟨hd₀, τs₀, vs₀, ηs₀, ζ₀, φ₀, rfl, he.2.2.2.2.2.2.1.symm⟩

end BorrowCheck.LLBCA

end
