/-
  BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.ExtTypeSubstRec — extended subtyping and
  extended forgettability under a substitution of the type variables by closed types
  (`ExtSubtype.substTy_all`), at a fixed extended lifetime context.

  The type variables are only read by ExtSubtype-Refl (through `no_forbidden`) and
  ExtForgettable-Var; the substituted types must have no forbidden lifetime and, outside the
  `fnptr` mode, be extended-forgettable in the contexts reached (`TyForgetOk`). The function-pointer
  rule replaces the dead lifetimes of the substituted types too, and its fresh lifetimes may
  occur in them: the premises are first substituted with `replace_dead(Γ, γ, θ)`, then renamed
  along the re-choice of `LftMorph.fnPtr_inst_step` (with the identity morphism) by
  `ExtSubtype.inst_all`. Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Instantiation.ExtTypeSubst
public import BorrowCheck.BC.Proofs.ExtMonoMu

@[expose] public section

namespace BorrowCheck.BC

open Classical

private theorem lifetimes_of_live' {Ξ : LftCtx} {x : Lifetime} (hx : x ∈ Ξ.live) :
    x ∈ Ξ.lifetimes := by
  simp only [LftCtx.lifetimes, Finset.mem_union]
  exact Or.inl (Or.inl hx)

/-- The dead lifetimes of the substituted types erased to `∅` (`replace_dead` cannot tell
    them apart). -/
private noncomputable def killDeadOpt (Ξ : LftCtx) (o : Option Lifetime) : Option Lifetime :=
  if LftDead Ξ o then none else o

private theorem substDead_killDeadOpt (Ξ : LftCtx) (γ : Lifetime) (v : Value) :
    (v.mapOptLifetimes (killDeadOpt Ξ)).mapOptLifetimes (Ξ.substDead γ) =
      v.mapOptLifetimes (Ξ.substDead γ) := by
  rw [Value.mapOptLifetimes_comp]
  apply Value.mapOptLifetimes_congr
  · simp [killDeadOpt, LftCtx.substDead, LftDead.empty]
  · intro x _
    by_cases hd : LftDead Ξ (some x)
    · simp [killDeadOpt, LftCtx.substDead, hd, LftDead.empty]
    · simp [killDeadOpt, hd]

private theorem allLifetimes_killDeadOpt (Ξ : LftCtx) (v : Value) {x : Lifetime}
    (hx : x ∈ (v.mapOptLifetimes (killDeadOpt Ξ)).allLifetimes) : x ∈ Ξ.live := by
  rcases allLifetimes_mapOpt_preimage v hx with h | ⟨y, -, h⟩
  · simp [killDeadOpt, LftDead.empty] at h
  · by_cases hd : LftDead Ξ (some y)
    · simp [killDeadOpt, hd] at h
    · simp only [killDeadOpt, hd, if_false, Option.some.injEq] at h
      subst h
      by_contra hn
      exact hd (.mem hn)

/-- **Extended subtyping and extended forgettability under a type substitution.** -/
theorem ExtSubtype.substTy_all {D : DeclCtx} {Δ Δ_d : TyVarCtx} (hD : D.WellFormed) :
    (∀ {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {τ τ' : Value}
      (_ : ExtSubtype D Δ_d Γ Α m τ τ'), τ.WellFormed D Δ_d → τ'.WellFormed D Δ_d → Γ.Good →
      ∀ θ : String → Value, (∀ a, (θ a).ClosedIn []) → (∀ a, Γ.NoForbidden (θ a)) →
      (m ≠ .fnptr → TyForgetOk D Δ Δ_d θ Γ) →
      ExtSubtype D Δ Γ Α m (τ.subst ⟨id, θ⟩) (τ'.subst ⟨id, θ⟩)) ∧
    (∀ {Γ : ExtLftCtx} {μ : Option Lifetime} {Α : LftSet} {inside : Bool} {τ : Value}
      (_ : ExtForgettable D Δ_d Γ μ Α inside τ), τ.WellFormed D Δ_d → Γ.Good →
      Γ.NotForbidden μ → ∀ θ : String → Value, (∀ a, (θ a).ClosedIn []) →
      (∀ a, Γ.NoForbidden (θ a)) → TyForgetOk D Δ Δ_d θ Γ →
      ExtForgettable D Δ Γ μ Α inside (τ.subst ⟨id, θ⟩)) := by
  have nfm : ∀ {Γ Γ₂ : ExtLftCtx} {θ : String → Value}, Γ₂.forbidden ⊆ Γ.forbidden →
      (∀ a, Γ.NoForbidden (θ a)) → ∀ a, Γ₂.NoForbidden (θ a) :=
    fun hF h a => ExtLftCtx.noForbidden_mono hF (h a)
  have cp : ∀ {θ : String → Value} {a b : Value}, (∀ x, (θ x).ClosedIn []) →
      a.WellFormed D Δ_d → Compat D a b →
      Compat D (a.subst ⟨id, θ⟩) (b.subst ⟨id, θ⟩) :=
    fun hθ ha h => LLBCA.Call.compat_subst_of_closed hD hθ ha.arityOk h
  refine ⟨@ExtSubtype.recAll D Δ_d
      (fun Γ Α m τ τ' _ => τ.WellFormed D Δ_d → τ'.WellFormed D Δ_d → Γ.Good →
        ∀ θ : String → Value, (∀ a, (θ a).ClosedIn []) → (∀ a, Γ.NoForbidden (θ a)) →
        (m ≠ .fnptr → TyForgetOk D Δ Δ_d θ Γ) →
        ExtSubtype D Δ Γ Α m (τ.subst ⟨id, θ⟩) (τ'.subst ⟨id, θ⟩))
      (fun Γ m p τ τ' _ => τ.WellFormed D Δ_d → τ'.WellFormed D Δ_d → Γ.Good →
        ∀ θ : String → Value, (∀ a, (θ a).ClosedIn []) → (∀ a, Γ.NoForbidden (θ a)) →
        (m ≠ .fnptr → TyForgetOk D Δ Δ_d θ Γ) →
        ExtSubtypeV D Δ Γ m p (τ.subst ⟨id, θ⟩) (τ'.subst ⟨id, θ⟩))
      (fun Γ μ Α inside τ _ => τ.WellFormed D Δ_d → Γ.Good → Γ.NotForbidden μ →
        ∀ θ : String → Value, (∀ a, (θ a).ClosedIn []) → (∀ a, Γ.NoForbidden (θ a)) →
        TyForgetOk D Δ Δ_d θ Γ → ExtForgettable D Δ Γ μ Α inside (τ.subst ⟨id, θ⟩))
      ?refl ?literalValue ?transRule ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
      ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight
      ?shrLoan ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft
      ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct
      ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?sharedShrLoanLeft ?sharedBot
      ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate ?mutBorrowExists
      ?sharedMutLoanExists ?sharedResLoanExists ?sharedResBorrowExists
      ?sharedAdtStructView ?sharedConsAdtView ?covariant ?contravariant ?invariant ?fVar
      ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
      ?fResBorrow ?fResLoan ?fAdt ?fCons ?fConsExists ?fStruct ?fSymbolic ?fIfThenElse,
    @ExtForgettable.recAll D Δ_d
      (fun Γ Α m τ τ' _ => τ.WellFormed D Δ_d → τ'.WellFormed D Δ_d → Γ.Good →
        ∀ θ : String → Value, (∀ a, (θ a).ClosedIn []) → (∀ a, Γ.NoForbidden (θ a)) →
        (m ≠ .fnptr → TyForgetOk D Δ Δ_d θ Γ) →
        ExtSubtype D Δ Γ Α m (τ.subst ⟨id, θ⟩) (τ'.subst ⟨id, θ⟩))
      (fun Γ m p τ τ' _ => τ.WellFormed D Δ_d → τ'.WellFormed D Δ_d → Γ.Good →
        ∀ θ : String → Value, (∀ a, (θ a).ClosedIn []) → (∀ a, Γ.NoForbidden (θ a)) →
        (m ≠ .fnptr → TyForgetOk D Δ Δ_d θ Γ) →
        ExtSubtypeV D Δ Γ m p (τ.subst ⟨id, θ⟩) (τ'.subst ⟨id, θ⟩))
      (fun Γ μ Α inside τ _ => τ.WellFormed D Δ_d → Γ.Good → Γ.NotForbidden μ →
        ∀ θ : String → Value, (∀ a, (θ a).ClosedIn []) → (∀ a, Γ.NoForbidden (θ a)) →
        TyForgetOk D Δ Δ_d θ Γ → ExtForgettable D Δ Γ μ Α inside (τ.subst ⟨id, θ⟩))
      ?refl ?literalValue ?transRule ?mutBorrow ?shrBorrow ?mutLoan ?resBorrow
      ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight
      ?shrLoan ?shrLoanSubsumed ?box ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft
      ?mutLoanRight ?mutLoanSame ?shrLoanRight ?tuple ?adt ?cons ?consAdt ?adtStruct
      ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?sharedShrLoanLeft ?sharedBot
      ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate ?mutBorrowExists
      ?sharedMutLoanExists ?sharedResLoanExists ?sharedResBorrowExists
      ?sharedAdtStructView ?sharedConsAdtView ?covariant ?contravariant ?invariant ?fVar
      ?fBox ?fLit ?fShrBorrow ?fBot ?fFnPtr ?fTuple ?fMutLoan ?fShrLoan ?fMutBorrow
      ?fResBorrow ?fResLoan ?fAdt ?fCons ?fConsExists ?fStruct ?fSymbolic ?fIfThenElse⟩
  case refl =>
    intro _ _ _ _ _ _ he₀ he₁ hnf _ _ _ θ hθc hθF _
    subst he₀ he₁
    exact .refl rfl rfl (ExtLftCtx.noForbidden_subst_id hθc hθF hnf)
  case literalValue =>
    intro Γ Α m _ _ lit he₀ he₁ _ _ _ θ _ _ _
    subst he₀ he₁
    simpa [Value.subst, Literal.Val.toType] using
      (ExtSubtype.literalValue (D := D) (Δ := Δ) (Γ := Γ) (Α := Α) (lit := lit) (m := m) rfl rfl)
  case transRule =>
    intro Γ _ m _ _ _ h₀ _ ih₀ ih₁ hw hw' hg θ hθc hθF hT
    have hw₁ := h₀.wf_fwd hD hw
    have hF := (ExtLftCtx.forbidden_seal Γ).le
    exact .transRule (ih₀ hw hw₁ hg.sealed θ hθc (nfm hF hθF) fun hm => (hT hm).mono hg.below_seal)
      (ih₁ hw₁ hw' hg.sealed θ hθc (nfm hF hθF) fun hm => (hT hm).mono hg.below_seal)
  case mutBorrow =>
    intro Γ _ m _ _ _ _ _ _ _ _ he₀ he₁ hge hnf _ _ ihp ihc hw hw' hg θ hθc hθF hT
    subst he₀ he₁
    rw [Value.WellFormed.mutBorrow_iff] at hw hw'
    have hp := ihp hw'.2.1 hw.2.1 hg.sealed θ hθc (nfm (ExtLftCtx.forbidden_seal Γ).le hθF)
      (fun hm => (hT (ExtSubtypeMode.ne_fnptr_of_strict hm)).mono hg.below_seal)
    have hc := ihc hw.2.2.1 hw'.2.2.1 hg θ hθc hθF
      (fun hm => hT (ExtSubtypeMode.ne_fnptr_of_strict hm))
    simp only [Value.subst, optLftVar_map_rename_id]
    exact .mutBorrow rfl rfl hge hnf hp hc
  case shrBorrow =>
    intro Γ _ m _ _ _ _ _ _ he₀ he₁ hge hnf _ ih hw hw' hg θ hθc hθF hT
    subst he₀ he₁
    rw [Value.WellFormed.shrBorrow_iff] at hw hw'
    have h := ih hw.1 hw'.1 hg.sealed θ hθc (nfm (ExtLftCtx.forbidden_seal Γ).le hθF)
      (fun hm => (hT (ExtSubtypeMode.ne_fnptr_of_share hm)).mono hg.below_seal)
    simp only [Value.subst, optLftVar_map_rename_id]
    exact .shrBorrow rfl rfl hge hnf h
  case mutLoan =>
    intro Γ _ m _ _ _ _ _ _ he₀ he₁ hle hnf _ ih hw hw' hg θ hθc hθF hT
    subst he₀ he₁
    rw [Value.WellFormed.mutLoan_iff] at hw hw'
    have h := ih hw.1 hw'.1 hg.sealed θ hθc (nfm (ExtLftCtx.forbidden_seal Γ).le hθF)
      (fun hm => (hT (ExtSubtypeMode.ne_fnptr_of_strict hm)).mono hg.below_seal)
    simp only [Value.subst, optLftVar_map_rename_id]
    exact .mutLoan rfl rfl hle hnf h
  case resBorrow =>
    intro Γ _ m _ _ _ _ _ _ _ _ _ _ he₀ he₁ hle hge hnf _ _ ihp ihf hw hw' hg θ hθc hθF hT
    subst he₀ he₁
    rw [Value.WellFormed.resBorrow_iff] at hw hw'
    have hF := nfm (ExtLftCtx.forbidden_seal Γ).le hθF
    have hp := ihp hw.2.1 hw'.2.1 hg.sealed θ hθc hF
      (fun hm => (hT (ExtSubtypeMode.ne_fnptr_of_strict hm)).mono hg.below_seal)
    have hf := ihf hw'.2.2.1 hw.2.2.1 hg.sealed θ hθc hF
      (fun hm => (hT (ExtSubtypeMode.ne_fnptr_of_strict hm)).mono hg.below_seal)
    simp only [Value.subst, optLftVar_map_rename_id]
    exact .resBorrow rfl rfl hle hge hnf hp hf
  case resBorrowActivate =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hne hdead hnf _ _ _ θ _ _ _
    subst he₀ he₁
    simp only [Value.subst, optLftVar_map_rename_id]
    exact .resBorrowActivate rfl rfl hne hdead hnf
  case resBorrowRight =>
    intro _ _ _ _ _ _ _ _ _ he₀ he₁ hnf _ _ _ θ _ _ _
    subst he₀ he₁
    simp only [Value.subst, optLftVar_map_rename_id]
    exact .resBorrowRight rfl rfl hnf
  case resLoan =>
    intro Γ _ m _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hge hle hnf _ _ _ ihp ihc ihf hw hw' hg θ hθc hθF
      hT
    subst he₀ he₁
    rw [Value.WellFormed.resLoan_iff] at hw hw'
    have hF := nfm (ExtLftCtx.forbidden_seal Γ).le hθF
    have hp := ihp hw'.2.2.1 hw.2.2.1 hg.sealed θ hθc hF
      (fun hm => (hT (ExtSubtypeMode.ne_fnptr_of_strict hm)).mono hg.below_seal)
    have hc := ihc hw.2.2.2.1 hw'.2.2.2.1 hg θ hθc hθF
      (fun hm => hT (ExtSubtypeMode.ne_fnptr_of_strict hm))
    have hf := ihf hw.2.2.2.2.1 hw'.2.2.2.2.1 hg.sealed θ hθc hF
      (fun hm => (hT (ExtSubtypeMode.ne_fnptr_of_strict hm)).mono hg.below_seal)
    simp only [Value.subst, optLftVar_map_rename_id]
    exact .resLoan rfl rfl hge hle hnf hp hc hf
  case resLoanActivate =>
    intro Γ _ m _ _ _ _ _ _ _ _ _ he₀ he₁ hne hdead hle hnf hcf _ _ ihF ihf hw hw' hg θ hθc hθF hT
    subst he₀ he₁
    rw [Value.WellFormed.resLoan_iff] at hw
    rw [Value.WellFormed.mutLoan_iff] at hw'
    have hF := ihF (Value.WellFormed.mutBorrow_iff.mpr
      ⟨hw.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.2.1⟩) hg (fun _ h => by cases h) θ hθc hθF (hT hne)
    have hf := ihf hw.2.2.2.2.1 hw'.1 hg.sealed θ hθc (nfm (ExtLftCtx.forbidden_seal Γ).le hθF)
      (fun hm => (hT (ExtSubtypeMode.ne_fnptr_of_strict hm)).mono hg.below_seal)
    simp only [Value.subst, optLftVar_map_rename_id] at hF ⊢
    exact .resLoanActivate rfl rfl hne hdead hle hnf (cp hθc hw.2.2.2.1 hcf) hF hf
  case resLoanDeadRight =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hne hdead hnf hnfp hnfc hpc hcf _ hw' _ θ hθc hθF _
    subst he₀ he₁
    rw [Value.WellFormed.resLoan_iff] at hw'
    simp only [Value.subst, optLftVar_map_rename_id]
    exact .resLoanDeadRight rfl rfl hne hdead hnf (ExtLftCtx.noForbidden_subst_id hθc hθF hnfp)
      (ExtLftCtx.noForbidden_subst_id hθc hθF hnfc) (cp hθc hw'.2.2.1 hpc)
      (cp hθc hw'.2.2.2.1 hcf)
  case shrLoan =>
    intro Γ _ m _ _ α β _ _ he₀ he₁ hle hnf _ ih hw hw' hg θ hθc hθF hT
    subst he₀ he₁
    rw [Value.WellFormed.shrLoan_iff] at hw hw'
    have h := ih hw.1 hw'.1 (hg.restrict α) θ hθc
      (nfm (ExtLftCtx.forbidden_restrict Γ α).le hθF) (fun hm => (hT hm).mono (hg.below_restrict α))
    simp only [Value.subst, optLftVar_map_rename_id]
    exact .shrLoan rfl rfl hle hnf h
  case shrLoanSubsumed =>
    intro Γ _ m _ _ α _ _ _ he₀ he₁ hne hβ hle hnf _ ih hw hw' hg θ hθc hθF hT
    subst he₀ he₁
    rw [Value.WellFormed.shrLoan_iff] at hw
    have h := ih hw.1 hw' (hg.restrict α) θ hθc
      (nfm (ExtLftCtx.forbidden_restrict Γ α).le hθF) (fun hm => (hT hm).mono (hg.below_restrict α))
    simp only [Value.subst, optLftVar_map_rename_id]
    exact .shrLoanSubsumed rfl rfl hne hβ hle hnf h
  case box =>
    intro _ _ _ _ _ _ _ he₀ he₁ _ ih hw hw' hg θ hθc hθF hT
    subst he₀ he₁
    rw [Value.WellFormed.box_iff] at hw hw'
    simp only [Value.subst]
    exact .box rfl rfl (ih hw hw' hg θ hθc hθF hT)
  case bot =>
    intro _ _ m _ _ τ _ he₀ he₁ _ hcp hfn ihF hw hw' hg θ hθc hθF hT
    subst he₀ he₁
    rw [Value.WellFormed.bot_iff] at hw'
    have hcp' := cp hθc hw' hcp
    by_cases hm : m = .fnptr
    · obtain ⟨τ'', rfl⟩ := hfn hm
      subst hm
      have hb : (Value.bot τ'').subst ⟨id, θ⟩ = .bot (τ''.subst ⟨id, θ⟩) := by
        simp [Value.subst]
      simp only [Value.subst] at hcp' ⊢
      exact .bot rfl rfl (.bot rfl) hcp' (fun _ => ⟨_, rfl⟩)
    · have hF := ihF hw hg (fun _ h => by cases h) θ hθc hθF (hT hm)
      simp only [Value.subst]
      exact .bot rfl rfl hF hcp' (fun h => absurd h hm)
  case mutLoanDeadLeft =>
    intro _ _ m _ _ _ _ _ he₀ he₁ hne hdead _ ih hw hw' hg θ hθc hθF hT
    subst he₀ he₁
    rw [Value.WellFormed.mutLoan_iff] at hw
    have h := ih hw.1 hw' hg θ hθc hθF (fun hm => hT (ExtSubtypeMode.ne_fnptr_of_strict hm))
    simp only [Value.subst, optLftVar_map_rename_id]
    exact .mutLoanDeadLeft rfl rfl hne hdead h
  case shrLoanDeadLeft =>
    intro Γ _ m _ _ α _ _ he₀ he₁ hne hdead _ ih hw hw' hg θ hθc hθF hT
    subst he₀ he₁
    rw [Value.WellFormed.shrLoan_iff] at hw
    have h := ih hw.1 hw' (hg.restrict α) θ hθc
      (nfm (ExtLftCtx.forbidden_restrict Γ α).le hθF) (fun hm => (hT hm).mono (hg.below_restrict α))
    simp only [Value.subst, optLftVar_map_rename_id]
    exact .shrLoanDeadLeft rfl rfl hne hdead h
  case mutLoanRight =>
    intro Γ _ m _ _ α _ _ he₀ he₁ hne hnf _ _ ih ihF hw hw' hg θ hθc hθF hT
    subst he₀ he₁
    rw [Value.WellFormed.mutLoan_iff] at hw'
    have hFk : (Γ.seal.kill α).forbidden ⊆ Γ.forbidden :=
      (ExtLftCtx.forbidden_kill_subset _ α).trans (ExtLftCtx.forbidden_seal Γ).le
    have h := ih hw hw'.1 (hg.sealed.kill α) θ hθc (nfm hFk hθF)
      (fun _ => (hT hne).mono (hg.below_sealKill α))
    have hF := ihF hw hg (fun _ h => by cases h) θ hθc hθF (hT hne)
    simp only [Value.subst, optLftVar_map_rename_id]
    exact .mutLoanRight rfl rfl hne hnf h hF
  case mutLoanSame =>
    intro Γ _ m _ _ _ _ _ he₀ he₁ hnf _ ih hw hw' hg θ hθc hθF hT
    subst he₀ he₁
    rw [Value.WellFormed.mutLoan_iff] at hw'
    have h := ih hw hw'.1 hg.sealed θ hθc (nfm (ExtLftCtx.forbidden_seal Γ).le hθF)
      (fun hm => (hT (ExtSubtypeMode.ne_fnptr_of_strict hm)).mono hg.below_seal)
    simp only [Value.subst, optLftVar_map_rename_id]
    exact .mutLoanSame rfl rfl hnf h
  case shrLoanRight =>
    intro Γ _ m _ _ α _ _ he₀ he₁ hnf _ ih hw hw' hg θ hθc hθF hT
    subst he₀ he₁
    rw [Value.WellFormed.shrLoan_iff] at hw'
    have h := ih hw hw'.1 (hg.restrict α) θ hθc
      (nfm (ExtLftCtx.forbidden_restrict Γ α).le hθF) (fun hm => (hT hm).mono (hg.below_restrict α))
    simp only [Value.subst, optLftVar_map_rename_id]
    exact .shrLoanRight rfl rfl hnf h
  case tuple =>
    intro Γ _ m _ _ τs τs' Γs he₀ he₁ hlen hsplit hlenΓ _ ih hw hw' hg θ hθc hθF hT
    subst he₀ he₁
    rw [Value.WellFormed.tuple_iff] at hw hw'
    simp only [Value.subst]
    refine .tuple rfl rfl (by simpa using hlen) hsplit (by simpa using hlenΓ) (fun i hi => ?_)
    have hi₀ : i < τs.length := by simpa using hi
    have h := ih i hi₀ (hw _ (List.getElem_mem hi₀)) (hw' _ (List.getElem_mem _))
      (hg.split hsplit i (by omega)) θ hθc (nfm (hsplit.forbidden_subset i (by omega)) hθF)
      (fun hm => (hT hm).mono (hg.below_split hsplit i (by omega)))
    simpa only [List.getElem_map] using h
  case adt =>
    intro Γ _ m _ _ _ T_d αs _ τs τs' he₀ he₁ hd hlenα hlenτ hcomp hnfα hnfτ _ ih hw hw' hg θ hθc
      hθF hT
    subst he₀ he₁
    rw [Value.WellFormed.adt_iff] at hw hw'
    simp only [Value.subst, optLftVar_map_rename_id, List.map_id']
    refine .adt rfl rfl hd hlenα (by simpa using hlenτ) hcomp hnfα (fun j hj => ?_)
      (fun j hj => ?_)
    · have hj₀ : j < τs.length := by simpa using hj
      simpa only [List.getElem_map] using
        (⟨ExtLftCtx.noForbidden_subst_id hθc hθF (hnfτ j hj₀).1,
          ExtLftCtx.noForbidden_subst_id hθc hθF (hnfτ j hj₀).2⟩ :
          Γ.NoForbidden _ ∧ Γ.NoForbidden _)
    · have hj₀ : j < τs.length := by simpa using hj
      have h := ih j hj₀ (hw.2.1 _ (List.getElem_mem hj₀)) (hw'.2.1 _ (List.getElem_mem _))
        hg.sealed θ hθc (nfm (ExtLftCtx.forbidden_seal Γ).le hθF)
        (fun hm => (hT (ExtSubtypeMode.ne_fnptr_of_extAdtMode hm)).mono hg.below_seal)
      simpa only [List.getElem_map] using h
  case cons =>
    intro Γ _ m _ _ _ _ τs τs' υs υs' Γs he₀ he₁ hlenτ hcp hlenυ hsplit hlenΓ _ ih hw hw' hg θ hθc
      hθF hT
    subst he₀ he₁
    rw [Value.WellFormed.cons_iff] at hw hw'
    simp only [Value.subst]
    refine .cons rfl rfl (by simpa using hlenτ) (fun j hj => ?_) (by simpa using hlenυ) hsplit
      (by simpa using hlenΓ) (fun k hk => ?_)
    · have hj₀ : j < τs.length := by simpa using hj
      simpa only [List.getElem_map] using
        cp hθc (hw.1 _ (List.getElem_mem hj₀)) (hcp j hj₀)
    · have hk₀ : k < υs.length := by simpa using hk
      have h := ih k hk₀ (hw.2.2 _ (List.getElem_mem hk₀)) (hw'.2.2 _ (List.getElem_mem _))
        (hg.split hsplit k (by omega)) θ hθc (nfm (hsplit.forbidden_subset k (by omega)) hθF)
        (fun hm => (hT hm).mono (hg.below_split hsplit k (by omega)))
      simpa only [List.getElem_map] using h
  case consAdt =>
    intro Γ _ m _ _ T T_d n αs' τs τs' υs τf γs Γs he₀ he₁ hd hlenα hlenτ hcp hn hlenγ hsub hnodup
      hnfα hnfτ hf hlenυ hsplit hlenΓ _ ih hw hw' hg θ hθc hθF hT
    subst he₀ he₁
    rw [Value.WellFormed.cons_iff] at hw
    have hw'' := hw'
    rw [Value.WellFormed.adt_iff] at hw''
    obtain ⟨⟨T_d', hd', -, hlenT⟩, hτs', -⟩ := hw''
    have hf' : T_d.fieldTypes n αs' (τs'.map (Value.subst ⟨id, θ⟩)) (γs.map some) =
        τf.map (Value.subst ⟨id, θ⟩) := by
      rw [← hf, hd.unique hd', TypeDecl.fieldTypes_subst_id hD hd' (by omega)]
    have hgW := hg.withExists_diff γs.toFinset
    have hFk : ∀ k (hk : k < Γs.length), Γs[k].forbidden ⊆ Γ.forbidden := fun k hk =>
      (hsplit.forbidden_subset k hk).trans (ExtLftCtx.forbidden_withExists_diff_subset Γ _)
    simp only [Value.subst, optLftVar_map_rename_id, List.map_id']
    refine .consAdt rfl rfl hd hlenα (by simpa using hlenτ) (fun j hj => ?_) hn hlenγ hsub hnodup
      hnfα (fun j hj => ?_) hf' (by simpa using hlenυ) hsplit (by simpa using hlenΓ)
      (fun k hk hk' => ?_)
    · have hj₀ : j < τs.length := by simpa using hj
      simpa only [List.getElem_map] using cp hθc (hw.1 _ (List.getElem_mem hj₀)) (hcp j hj₀)
    · have hj₀ : j < τs'.length := by simpa using hj
      simpa only [List.getElem_map] using ExtLftCtx.noForbidden_subst_id hθc hθF (hnfτ j hj₀)
    · have hk₀ : k < υs.length := by simpa using hk
      have hk₁ : k < τf.length := by simpa using hk'
      have hwf : τf[k].WellFormed D Δ_d := by
        subst hf
        exact TypeDecl.fieldTypes_wellFormed hD hd hw' k hk₁
      have h := ih k hk₀ hk₁ (hw.2.2 _ (List.getElem_mem hk₀)) hwf
        (hgW.split hsplit k (by omega)) θ hθc (nfm (hFk k (by omega)) hθF)
        (fun hm => (hT hm).mono ((hg.below_withExists _).trans
          (hgW.below_split hsplit k (by omega))))
      simpa only [List.getElem_map] using h
  case adtStruct =>
    intro Γ _ m _ _ T T_d αs τs τs' υs τf γs Γs he₀ he₁ hd hlenα hctor hlenτ hcp hlenγ hsub hnodup
      hnfα hnfτ hf hlenυ hsplit hlenΓ _ ih hw hw' hg θ hθc hθF hT
    subst he₀ he₁
    rw [Value.WellFormed.cons_iff] at hw'
    have hw'' := hw
    rw [Value.WellFormed.adt_iff] at hw''
    obtain ⟨⟨T_d', hd', -, hlenT⟩, hτs, -⟩ := hw''
    have hf' : T_d.fieldTypes 0 αs (τs.map (Value.subst ⟨id, θ⟩)) (γs.map some) =
        τf.map (Value.subst ⟨id, θ⟩) := by
      rw [← hf, hd.unique hd', TypeDecl.fieldTypes_subst_id hD hd' (by omega)]
    have hgW := hg.withExists_diff γs.toFinset
    have hFk : ∀ k (hk : k < Γs.length), Γs[k].forbidden ⊆ Γ.forbidden := fun k hk =>
      (hsplit.forbidden_subset k hk).trans (ExtLftCtx.forbidden_withExists_diff_subset Γ _)
    simp only [Value.subst, optLftVar_map_rename_id, List.map_id']
    refine .adtStruct rfl rfl hd hlenα hctor (by simpa using hlenτ) (fun j hj => ?_) hlenγ hsub
      hnodup hnfα (fun j hj => ?_) hf' (by simpa using hlenυ) hsplit (by simpa using hlenΓ)
      (fun k hk hk' => ?_)
    · have hj₀ : j < τs.length := by simpa using hj
      simpa only [List.getElem_map] using cp hθc (hτs _ (List.getElem_mem hj₀)) (hcp j hj₀)
    · have hj₀ : j < τs.length := by simpa using hj
      simpa only [List.getElem_map] using ExtLftCtx.noForbidden_subst_id hθc hθF (hnfτ j hj₀)
    · have hk₀ : k < υs.length := by simpa using hk
      have hk₁ : k < τf.length := by simpa using hk'
      have hwf : τf[k].WellFormed D Δ_d := by
        subst hf
        exact TypeDecl.fieldTypes_wellFormed hD hd hw k hk₁
      have h := ih k hk₀ hk₁ hwf (hw'.2.2 _ (List.getElem_mem hk₀))
        (hgW.split hsplit k (by omega)) θ hθc (nfm (hFk k (by omega)) hθF)
        (fun hm => (hT hm).mono ((hg.below_withExists _).trans
          (hgW.below_split hsplit k (by omega))))
      simpa only [List.getElem_map] using h
  case fnPtr =>
    intro Γ _ _ _ _ _ τ_fn τ'_fn γ δ n n' C C' τs τs' τ τ' βs ιs hnf₀ hnf₁ hγ hΓ₁ hv₀ hv₁ hlen
      hfr hC' hΓ₂ hδ hΓ₃ hιlen hιlive hC hsat _ _ ihargs ihret hw hw' hg θ hθc hθF _
    subst hΓ₁ hΓ₂ hΓ₃
    unfold Value.replaceDead at hv₀ hv₁
    -- the substituted types with their dead lifetimes erased, and replaced by `γ`
    set θk : String → Value := fun a => (θ a).mapOptLifetimes (killDeadOpt Γ.ctx) with hθk
    set θ₂ : String → Value := fun a => (θ a).mapOptLifetimes (Γ.ctx.substDead γ) with hθ₂
    have hθkc : ∀ a, (θk a).ClosedIn [] := fun a =>
      (Value.closedIn_mapOptLifetimes_iff _ _).mpr (hθc a)
    have hθ₂c : ∀ a, (θ₂ a).ClosedIn [] := fun a =>
      (Value.closedIn_mapOptLifetimes_iff _ _).mpr (hθc a)
    have hθk₂ : ∀ g : Lifetime, (fun a => (θk a).mapOptLifetimes (Γ.ctx.substDead g)) =
        fun a => (θ a).mapOptLifetimes (Γ.ctx.substDead g) := fun g => by
      funext a
      exact substDead_killDeadOpt Γ.ctx g (θ a)
    have hθklive : ∀ a, ∀ x ∈ (θk a).allLifetimes, x ∈ Γ.ctx.live := fun a x hx =>
      allLifetimes_killDeadOpt Γ.ctx (θ a) hx
    -- the replaced pointers, before and after substitution
    have hsub_rd : ∀ (v : Value) (g : Lifetime),
        (v.subst ⟨id, θk⟩).mapOptLifetimes (Γ.ctx.substDead g) =
          (v.mapOptLifetimes (Γ.ctx.substDead g)).subst
            ⟨id, fun a => (θ a).mapOptLifetimes (Γ.ctx.substDead g)⟩ := fun v g => by
      rw [Value.subst_mapOptLifetimes hθkc, hθk₂ g]
    have hsub_rd' : ∀ (v : Value) (g : Lifetime),
        (v.subst ⟨id, θ⟩).mapOptLifetimes (Γ.ctx.substDead g) =
          (v.subst ⟨id, θk⟩).mapOptLifetimes (Γ.ctx.substDead g) := fun v g => by
      rw [Value.subst_mapOptLifetimes hθc, hsub_rd]
    have hfn : ∀ {k : Nat} {C₀ : List LftVarConstraint} {us : List Value} {u : Value},
        (Value.fnPtr k C₀ us u).subst ⟨id, θ₂⟩ =
          .fnPtr k C₀ (us.map (Value.subst ⟨id, θ₂⟩)) (u.subst ⟨id, θ₂⟩) := by
      intro k C₀ us u
      simp only [Value.subst, Subst.shift_id_of_closed hθ₂c, lftVarConstraints_rename_id]
    have hv₀' : (τ_fn.subst ⟨id, θk⟩).mapOptLifetimes (Γ.ctx.substDead γ) =
        .fnPtr n C (τs.map (Value.subst ⟨id, θ₂⟩)) (τ.subst ⟨id, θ₂⟩) := by
      rw [hsub_rd, hv₀]
      exact hfn
    have hv₁' : (τ'_fn.subst ⟨id, θk⟩).mapOptLifetimes (Γ.ctx.substDead γ) =
        .fnPtr n' C' (τs'.map (Value.subst ⟨id, θ₂⟩)) (τ'.subst ⟨id, θ₂⟩) := by
      rw [hsub_rd, hv₁]
      exact hfn
    -- freshness of the source choices for the erased substitution
    have hsubk : ∀ (v : Value) {x : Lifetime}, x ∉ v.allLifetimes → x ∉ Γ.ctx.live →
        x ∉ (v.subst ⟨id, θk⟩).allLifetimes := fun v x hx hl hm => by
      rcases Value.mem_allLifetimes_subst_id hθkc v hm with h | ⟨a, h⟩
      · exact hx h
      · exact hl (hθklive a x h)
    have hsub₃ : ∀ {A A' : Finset Lifetime} (B C : Finset Lifetime), A ⊆ A' →
        A ∪ B ∪ C ⊆ A' ∪ B ∪ C := fun B C hA =>
      Finset.union_subset_union (Finset.union_subset_union hA subset_rfl) subset_rfl
    have hγ₀ : γ ∉ Γ.ctx.lifetimes ∪ τ_fn.allLifetimes ∪ τ'_fn.allLifetimes := fun h =>
      hγ (hsub₃ _ _ (Finset.subset_union_left (s₂ := Γ.consumed)) h)
    have hγl : γ ∉ Γ.ctx.live := fun h => hγ₀ (Finset.mem_union_left _
      (Finset.mem_union_left _ (lifetimes_of_live' h)))
    have hγk : γ ∉ Γ.ctx.lifetimes ∪ (τ_fn.subst ⟨id, θk⟩).allLifetimes ∪
        (τ'_fn.subst ⟨id, θk⟩).allLifetimes := by
      simp only [Finset.mem_union, not_or] at hγ₀ ⊢
      exact ⟨⟨hγ₀.1.1, hsubk τ_fn hγ₀.1.2 hγl⟩, hsubk τ'_fn hγ₀.2 hγl⟩
    have hγZ : γ ∉ Γ.forbidden := by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact hγl (hg.1 h)
      · exact hγ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right Γ.ctx.lifetimes h)))
    have hlivefb : ∀ x ∈ Γ.ctx.live, x ∈ (Γ.ctx.freshBelow γ).lifetimes := fun x hx =>
      lifetimes_of_live' (by simp [LftCtx.freshBelow, hx])
    have hfr₀ : Fresh n' βs ((Γ.ctx.freshBelow γ).lifetimes ∪ (τ_fn.subst ⟨id, θk⟩).allLifetimes ∪
        (τ'_fn.subst ⟨id, θk⟩).allLifetimes) := Fresh.of_forall hfr.1 hfr.2.1 fun β hβ hmem => by
      have hβΓ : β ∉ (Γ.ctx.freshBelow γ).lifetimes := fun h =>
        hfr.not_mem hβ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ h)))
      have hβl : β ∉ Γ.ctx.live := fun h => hβΓ (hlivefb β h)
      simp only [Finset.mem_union] at hmem
      rcases hmem with (h | h) | h
      · exact hβΓ h
      · exact hsubk τ_fn (fun h' => hfr.not_mem hβ (Finset.mem_union_left _
          (Finset.mem_union_right _ h'))) hβl h
      · exact hsubk τ'_fn (fun h' => hfr.not_mem hβ (Finset.mem_union_right _ h')) hβl h
    have hβZ : ∀ β ∈ βs, β ∉ Γ.forbidden := fun β hβ hmem => hfr.not_mem hβ
      (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right ((Γ.ctx.freshBelow γ).lifetimes) hmem)))
    obtain ⟨C₁, τs₁, τ₁, hτ'fn⟩ := Value.eq_fnPtr_of_mapOptLifetimes hv₁
    have hv₁c := hv₁
    rw [hτ'fn] at hv₁c
    simp only [Value.mapOptLifetimes, Value.fnPtr.injEq] at hv₁c
    obtain ⟨-, hC'eq, -, -⟩ := hv₁c
    have hlivext : ∀ x ∈ Γ.ctx.live, x ∈ ((Γ.ctx.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some) C')).lifetimes := fun x hx => by
      rw [← hC'eq] at hC' ⊢
      exact lifetimes_of_live' (LftCtx.mem_extend_replaced_live hC'
        (Or.inl (by simp [LftCtx.freshBelow, hx])))
    have hδ₀ : δ ∉ ((Γ.ctx.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some) C')).lifetimes ∪
        (τ_fn.subst ⟨id, θk⟩).allLifetimes ∪ (τ'_fn.subst ⟨id, θk⟩).allLifetimes := fun hmem => by
      have hδΓ : δ ∉ ((Γ.ctx.freshBelow γ).extend βs
          (LftVarConstraint.openFree (βs.map some) C')).lifetimes := fun h =>
        hδ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
      have hδl : δ ∉ Γ.ctx.live := fun h => hδΓ (hlivext δ h)
      simp only [Finset.mem_union] at hmem
      rcases hmem with (h | h) | h
      · exact hδΓ h
      · exact hsubk τ_fn (fun h' => hδ (Finset.mem_union_left _ (Finset.mem_union_right _ h')))
          hδl h
      · exact hsubk τ'_fn (fun h' => hδ (Finset.mem_union_right _ h')) hδl h
    have hδZ : δ ∉ Γ.forbidden := fun hmem => hδ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right (((Γ.ctx.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some) C')).lifetimes) hmem)))
    have hm : LftMorph (Option.map id) Γ.ctx Γ.ctx := by
      rw [Option.map_id]
      exact LftMorph.of_ctxLe (Ctx.Le.refl _)
    set W := Γ.forbidden ∪ (τ_fn.subst ⟨id, θ⟩).allLifetimes ∪
      (τ'_fn.subst ⟨id, θ⟩).allLifetimes with hW
    obtain ⟨γ', δ', βs', σ₂, C₂, C₂', τs₂, τs₂', τ₂, τ₂', hγ', hw₀, hw₁, hfr', hcl', hδ', hm₂,
      hlive', hclι, hsat', hlen₀, hlen₁, hτs', hτs, hτ', hτ, hγ'Z₀, hδ'Z₀, hβ'Z₀, hσ₂Z⟩ :=
      hm.fnPtr_inst_step hγk hv₀' hv₁' hfr₀ hC' hδ₀ hιlive hsat hγZ hβZ hδZ W
    rw [Value.substLifetimes_id] at hw₀ hw₁ hγ' hfr' hδ'
    -- the target pointers
    have hw₀' : Value.replaceDead Γ.ctx γ' (τ_fn.subst ⟨id, θ⟩) = .fnPtr n C₂ τs₂ τ₂ := by
      unfold Value.replaceDead
      rw [hsub_rd']
      exact hw₀
    have hw₁' : Value.replaceDead Γ.ctx γ' (τ'_fn.subst ⟨id, θ⟩) = .fnPtr n' C₂' τs₂' τ₂' := by
      unfold Value.replaceDead
      rw [hsub_rd']
      exact hw₁
    have hsplit₃ : ∀ {x : Lifetime} {A Y B C : Finset Lifetime}, x ∈ A ∪ Y ∪ B ∪ C →
        x ∈ A ∪ B ∪ C ∨ x ∈ Y := fun hmem => by
      rcases Finset.mem_union.mp hmem with h | h
      · rcases Finset.mem_union.mp h with h | h
        · rcases Finset.mem_union.mp h with h | h
          · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _ h))
          · exact Or.inr h
        · exact Or.inl (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      · exact Or.inl (Finset.mem_union_right _ h)
    have hγ'' : γ' ∉ Γ.lifetimes ∪ (τ_fn.subst ⟨id, θ⟩).allLifetimes ∪
        (τ'_fn.subst ⟨id, θ⟩).allLifetimes := fun hmem => by
      have hZW : γ' ∉ Γ.forbidden ∪ W := hγ'Z₀
      simp only [hW, Finset.mem_union, not_or] at hZW
      simp only [ExtLftCtx.lifetimes, Finset.mem_union] at hmem
      rcases hmem with ((h | h) | h) | h
      · exact hγ' (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      · exact hZW.1 (Finset.mem_union_right _ h)
      · exact hZW.2.1.2 h
      · exact hZW.2.2 h
    have hfr'' : Fresh n' βs' ((Γ.seal.freshBelow γ').lifetimes ∪
        (τ_fn.subst ⟨id, θ⟩).allLifetimes ∪ (τ'_fn.subst ⟨id, θ⟩).allLifetimes) :=
      Fresh.of_forall hfr'.1 hfr'.2.1 fun β hβ hmem => by
        have hZW : β ∉ Γ.forbidden ∪ W := hβ'Z₀ β hβ
        simp only [hW, Finset.mem_union, not_or] at hZW
        rcases hsplit₃ (A := (Γ.ctx.freshBelow γ').lifetimes) (Y := Γ.forbidden) hmem with h | h
        · simp only [Finset.mem_union] at h
          rcases h with (h | h) | h
          · exact hfr'.not_mem hβ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
          · exact hZW.2.1.2 h
          · exact hZW.2.2 h
        · exact hZW.1 h
    have hδ'' : δ' ∉ ((Γ.seal.freshBelow γ').extend βs'
        (LftVarConstraint.openFree (βs'.map some) C₂')).lifetimes ∪
        (τ_fn.subst ⟨id, θ⟩).allLifetimes ∪ (τ'_fn.subst ⟨id, θ⟩).allLifetimes := fun hmem => by
      have hZW : δ' ∉ Γ.forbidden ∪ W := hδ'Z₀
      simp only [hW, Finset.mem_union, not_or] at hZW
      rcases hsplit₃ (A := ((Γ.ctx.freshBelow γ').extend βs'
        (LftVarConstraint.openFree (βs'.map some) C₂')).lifetimes) (Y := Γ.forbidden) hmem
        with h | h
      · simp only [Finset.mem_union] at h
        rcases h with (h | h) | h
        · exact hδ' (Finset.mem_union_left _ (Finset.mem_union_left _ h))
        · exact hZW.2.1.2 h
        · exact hZW.2.2 h
      · exact hZW.1 h
    -- the renaming of the premise contexts
    have hI₃ : ExtLftCtx.InstOk σ₂ (((Γ.seal.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ)
        (((Γ.seal.freshBelow γ').extend βs'
          (LftVarConstraint.openFree (βs'.map some) C₂')).freshBelow δ') := by
      refine ExtLftCtx.InstOk.of_sealed hm₂
        (by simp [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal])
        (by simp [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal]) ?_
      simp only [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal]
      intro x hx
      by_contra hxZ
      rcases hσ₂Z x hxZ with h | ⟨y, hy, h⟩
      · rw [h] at hx
        exact hγ'Z₀ (Finset.mem_union_left _ hx)
      · rw [h] at hx
        exact hy hx
    -- the premises
    have hgin : (((Γ.seal.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ).Good :=
      ExtLftCtx.Good.of_exists_empty (by simp [ExtLftCtx.freshBelow, ExtLftCtx.extend,
        ExtLftCtx.seal])
    have hθ₂F : ∀ a, (((Γ.seal.freshBelow γ).extend βs
        (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ).NoForbidden (θ₂ a) := by
      intro a
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
      simp only [ExtLftCtx.freshBelow, ExtLftCtx.extend, ExtLftCtx.seal, ExtLftCtx.forbidden,
        Finset.empty_inter, Finset.empty_union] at hx₂
      rcases Value.mem_lifetimes_mapOpt _ (θ a) hx₁ with h | ⟨y, hy, h⟩
      · simp only [LftCtx.substDead, LftDead.empty, if_true, Option.some.injEq] at h
        subst h
        exact hγZ hx₂
      · unfold LftCtx.substDead at h
        split_ifs at h with hd
        · simp only [Option.some.injEq] at h
          subst h
          exact hγZ hx₂
        · simp only [Option.some.injEq] at h
          subst h
          exact Finset.notMem_empty y (hθF a ▸ Finset.mem_inter.mpr ⟨hy, hx₂⟩)
    have hwfn : ∀ {v : Value} {k : Nat} {C₀ : List LftVarConstraint} {us : List Value} {u : Value},
        v.WellFormed D Δ_d → v.mapOptLifetimes (Γ.ctx.substDead γ) = .fnPtr k C₀ us u →
        ∀ (bs : List Lifetime), bs.length = k →
          (∀ u' ∈ us, (u'.openBody (bs.map some)).WellFormed D Δ_d) ∧
          (u.openBody (bs.map some)).WellFormed D Δ_d := by
      intro v k C₀ us u hv he bs hbs
      have h := Value.wellFormed_mapOptLifetimes hD (Γ.ctx.substDead γ) hv
      rw [he] at h
      obtain ⟨-, h₁, h₂⟩ := Value.WellFormed.fnPtr_at hD h hbs
      exact ⟨h₁, h₂⟩
    have hopen : ∀ (x : Value) (bs : List Lifetime),
        (x.openBody (bs.map some)).subst ⟨id, θ₂⟩ =
          (x.subst ⟨id, θ₂⟩).openBody (bs.map some) := fun x bs => by
      have h := Value.subst_openLft (σ := ⟨id, θ₂⟩) hθ₂c (bs.map some) x 0
      simpa [Value.openBody, List.map_map, Function.comp_def] using h
    refine .fnPtr (ιs := ιs.map σ₂) (ExtLftCtx.noForbidden_subst_id hθc hθF hnf₀)
      (ExtLftCtx.noForbidden_subst_id hθc hθF hnf₁) hγ'' rfl hw₀' hw₁'
      (by rw [hlen₀, hlen₁, List.length_map, List.length_map]; exact hlen) hfr''
      hcl' rfl hδ'' rfl (by rw [List.length_map]; exact hιlen) hlive' (hclι hC) hsat' ?_ ?_
    · intro k hk
      have hk₀ : k < τs.length := by simp at hlen₀; omega
      have hk₁ : k < τs'.length := by simp at hlen₀ hlen₁; omega
      have ih := ihargs k hk₀ ((hwfn hw' hv₁ βs hfr.1).1 _ (List.getElem_mem hk₁))
        ((hwfn hw hv₀ ιs hιlen).1 _ (List.getElem_mem hk₀)) hgin θ₂ hθ₂c hθ₂F
        (fun h => absurd rfl h)
      rw [hopen, hopen] at ih
      have ih' := (ExtSubtype.inst_all hD).1 ih (fun h => absurd rfl h) (fun _ h => by cases h)
        σ₂ _ ∅ hI₃ (.empty_image _ _)
      have e₁ := hτs' k (by simpa using hk₁) (by simp at hlen₁; omega)
      have e₀ := hτs k (by simpa using hk₀) (by simp at hlen₀ ⊢; omega)
      simp only [List.getElem_map] at e₁ e₀
      rw [e₁, e₀] at ih'
      exact ih'
    · have ih := ihret ((hwfn hw hv₀ ιs hιlen).2) ((hwfn hw' hv₁ βs hfr.1).2) hgin θ₂ hθ₂c hθ₂F
        (fun h => absurd rfl h)
      rw [hopen, hopen] at ih
      have ih' := (ExtSubtype.inst_all hD).1 ih (fun h => absurd rfl h) (fun _ h => by cases h)
        σ₂ _ ∅ hI₃ (.empty_image _ _)
      rw [hτ, hτ'] at ih'
      exact ih'
  case symbolicElim =>
    intro _ _ _ _ _ _ _ he₀ he₁ hne _ _ _ θ _ _ _
    subst he₀ he₁
    simp only [Value.subst]
    exact .symbolicElim rfl rfl hne
  case symbolicSubtype =>
    intro _ _ _ _ _ _ _ _ he₀ he₁ hne _ ih _ _ hg θ hθc hθF hT
    subst he₀ he₁
    have h := ih (Value.WellFormed.lit_iff.mpr trivial) (Value.WellFormed.lit_iff.mpr trivial) hg θ
      hθc hθF hT
    simp only [Value.subst] at h ⊢
    exact .symbolicSubtype rfl rfl hne h
  case ifThenElse =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih₀ ih₁ hw hw' hg θ hθc hθF hT
    subst he₀ he₁
    rw [Value.WellFormed.ifThenElse_iff] at hw hw'
    simp only [Value.subst]
    exact .ifThenElse rfl rfl (ih₀ hw.2.1 hw'.2.1 hg θ hθc hθF hT)
      (ih₁ hw.2.2 hw'.2.2 hg θ hθc hθF hT)
  case sharedShrLoanLeft =>
    intro Γ _ m _ _ α _ _ he₀ he₁ hsh _ ih hw hw' hg θ hθc hθF hT
    subst he₀ he₁
    rw [Value.WellFormed.shrLoan_iff] at hw
    have h := ih hw.1 hw' (hg.restrict α) θ hθc
      (nfm (ExtLftCtx.forbidden_restrict Γ α).le hθF) (fun hm => (hT hm).mono (hg.below_restrict α))
    simp only [Value.subst, optLftVar_map_rename_id]
    exact .sharedShrLoanLeft rfl rfl hsh h
  case sharedBot =>
    intro _ _ _ _ _ _ _ he₀ he₁ hsh hcp hw _ _ θ hθc _ _
    subst he₀ he₁
    have hcp' := cp hθc hw hcp
    simp only [Value.subst] at hcp' ⊢
    exact .sharedBot rfl rfl hsh hcp'
  case sharedMutLoanRight =>
    intro Γ _ m _ _ α _ _ he₀ he₁ hsh hnf _ ih hw hw' hg θ hθc hθF hT
    subst he₀ he₁
    rw [Value.WellFormed.mutLoan_iff] at hw'
    have hFk : (Γ.seal.kill α).forbidden ⊆ Γ.forbidden :=
      (ExtLftCtx.forbidden_kill_subset _ α).trans (ExtLftCtx.forbidden_seal Γ).le
    have h := ih hw hw'.1 (hg.sealed.kill α) θ hθc (nfm hFk hθF)
      (fun _ => (hT hsh.ne_fnptr).mono (hg.below_sealKill α))
    simp only [Value.subst, optLftVar_map_rename_id]
    exact .sharedMutLoanRight rfl rfl hsh hnf h
  case sharedResLoan =>
    intro Γ _ m _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hsh hge hle hnf hp _ _ ihc ihf hw hw' hg θ hθc hθF
      hT
    subst he₀ he₁
    rw [Value.WellFormed.resLoan_iff] at hw hw'
    have hc := ihc hw.2.2.2.1 hw'.2.2.2.1 hg θ hθc hθF (fun _ => hT hsh.ne_fnptr)
    have hf := ihf hw.2.2.2.2.1 hw'.2.2.2.2.1 hg.sealed θ hθc
      (nfm (ExtLftCtx.forbidden_seal Γ).le hθF) (fun _ => (hT hsh.ne_fnptr).mono hg.below_seal)
    simp only [Value.subst, optLftVar_map_rename_id]
    exact .sharedResLoan rfl rfl hsh hge hle hnf (cp hθc hw.2.2.1 hp) hc hf
  case sharedResLoanActivate =>
    intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hsh hdead hnf hpc hcf hw _ _ θ hθc _ _
    subst he₀ he₁
    rw [Value.WellFormed.resLoan_iff] at hw
    simp only [Value.subst, optLftVar_map_rename_id]
    exact .sharedResLoanActivate rfl rfl hsh hdead hnf (cp hθc hw.2.2.1 hpc)
      (cp hθc hw.2.2.2.1 hcf)
  case mutBorrowExists =>
    intro Γ _ m _ _ ρ _ _ _ _ _ _ he₀ he₁ hmρ hge hnf hcp _ ihc hw hw' hg θ hθc hθF hT
    subst he₀ he₁ hmρ
    rw [Value.WellFormed.mutBorrow_iff] at hw hw'
    have hc := ihc hw.2.2.1 hw'.2.2.1 hg θ hθc hθF
      (fun _ => hT (ExtSubtypeMode.isShared_sharedExists ρ).ne_fnptr)
    simp only [Value.subst, optLftVar_map_rename_id]
    exact .mutBorrowExists rfl rfl rfl hge hnf (cp hθc hw.2.1 hcp) hc
  case sharedMutLoanExists =>
    intro Γ _ m _ _ ρ _ _ _ _ he₀ he₁ hmρ hle hnf _ ih hw hw' hg θ hθc hθF hT
    subst he₀ he₁ hmρ
    rw [Value.WellFormed.mutLoan_iff] at hw hw'
    have h := ih hw.1 hw'.1 hg.sealed θ hθc (nfm (ExtLftCtx.forbidden_seal Γ).le hθF)
      (fun _ => (hT (ExtSubtypeMode.isShared_sharedExists ρ).ne_fnptr).mono hg.below_seal)
    simp only [Value.subst, optLftVar_map_rename_id]
    exact .sharedMutLoanExists rfl rfl rfl hle hnf h
  case sharedResLoanExists =>
    intro Γ _ m _ _ ρ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hge hle hnf hcp _ _ ihc ihf hw hw' hg θ hθc
      hθF hT
    subst he₀ he₁ hmρ
    rw [Value.WellFormed.resLoan_iff] at hw hw'
    have hne := (ExtSubtypeMode.isShared_sharedExists ρ).ne_fnptr
    have hc := ihc hw.2.2.2.1 hw'.2.2.2.1 hg θ hθc hθF (fun _ => hT hne)
    have hf := ihf hw.2.2.2.2.1 hw'.2.2.2.2.1 hg.sealed θ hθc
      (nfm (ExtLftCtx.forbidden_seal Γ).le hθF) (fun _ => (hT hne).mono hg.below_seal)
    simp only [Value.subst, optLftVar_map_rename_id]
    exact .sharedResLoanExists rfl rfl rfl hge hle hnf (cp hθc hw.2.2.1 hcp) hc hf
  case sharedResBorrowExists =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hmρ hle hge hnf hcp hcf hw _ _ θ hθc _ _
    subst he₀ he₁ hmρ
    rw [Value.WellFormed.resBorrow_iff] at hw
    simp only [Value.subst, optLftVar_map_rename_id]
    exact .sharedResBorrowExists rfl rfl rfl hle hge hnf (cp hθc hw.2.1 hcp)
      (cp hθc hw.2.2.1 hcf)
  case sharedAdtStructView =>
    intro _ _ _ _ _ ρ _ T_d αs τs τf he₀ he₁ hmρ hd hctor hsv hlenα hlenτ hnfα hnfτ hnfρ hf _ _ _ θ
      hθc hθF _
    subst he₀ he₁ hmρ hf
    have hf' := TypeDecl.fieldTypes_subst_id (θ := θ) (n := 0) (αs := αs) (τs := τs)
      (γs := T_d.existsArgs 0 ρ) hD hd (by omega)
    simp only [Value.subst, optLftVar_map_rename_id, List.map_id']
    rw [hf']
    exact .sharedAdtStructView rfl rfl rfl hd hctor hsv hlenα (by simpa using hlenτ) hnfα
      (fun j hj => by
        simpa only [List.getElem_map] using
          ExtLftCtx.noForbidden_subst_id hθc hθF (hnfτ j (by simpa using hj))) hnfρ rfl
  case sharedConsAdtView =>
    intro Γ _ m _ _ ρ T T_d n αs' τs τs' υs τf Γs he₀ he₁ hmρ hd hn hlenα hlenτ hcp hnfα hnfτ hnfρ
      hf hlenυ hsplit hlenΓ _ ih hw hw' hg θ hθc hθF hT
    subst he₀ he₁ hmρ
    rw [Value.WellFormed.cons_iff] at hw
    have hw'' := hw'
    rw [Value.WellFormed.adt_iff] at hw''
    obtain ⟨⟨T_d', hd', -, hlenT⟩, -, -⟩ := hw''
    have hf' : T_d.fieldTypes n αs' (τs'.map (Value.subst ⟨id, θ⟩)) (T_d.existsArgs n ρ) =
        τf.map (Value.subst ⟨id, θ⟩) := by
      rw [← hf, hd.unique hd', TypeDecl.fieldTypes_subst_id hD hd' (by omega)]
    have hne := (ExtSubtypeMode.isShared_sharedExists ρ).ne_fnptr
    simp only [Value.subst, optLftVar_map_rename_id, List.map_id']
    refine .sharedConsAdtView rfl rfl rfl hd hn hlenα (by simpa using hlenτ) (fun j hj => ?_) hnfα
      (fun j hj => ?_) hnfρ hf' (by simpa using hlenυ) hsplit (by simpa using hlenΓ)
      (fun k hk hk' => ?_)
    · have hj₀ : j < τs.length := by simpa using hj
      simpa only [List.getElem_map] using cp hθc (hw.1 _ (List.getElem_mem hj₀)) (hcp j hj₀)
    · simpa only [List.getElem_map] using
        ExtLftCtx.noForbidden_subst_id hθc hθF (hnfτ j (by simpa using hj))
    · have hk₀ : k < υs.length := by simpa using hk
      have hk₁ : k < τf.length := by simpa using hk'
      have hwf : τf[k].WellFormed D Δ_d := by
        subst hf
        exact TypeDecl.fieldTypes_wellFormed hD hd hw' k hk₁
      have h := ih k hk₀ hk₁ (hw.2.2 _ (List.getElem_mem hk₀)) hwf
        (hg.split hsplit k (by omega)) θ hθc (nfm (hsplit.forbidden_subset k (by omega)) hθF)
        (fun _ => (hT hne).mono (hg.below_split hsplit k (by omega)))
      simpa only [List.getElem_map] using h
  case covariant =>
    intro _ _ _ _ _ ih hw hw' hg θ hθc hθF hT
    exact .covariant (ih hw hw' hg θ hθc hθF hT)
  case contravariant =>
    intro _ _ _ _ _ ih hw hw' hg θ hθc hθF hT
    exact .contravariant (ih hw' hw hg θ hθc hθF hT)
  case invariant =>
    intro _ _ _ _ _ _ ih₁ ih₂ hw hw' hg θ hθc hθF hT
    exact .invariant (ih₁ hw hw' hg θ hθc hθF hT) (ih₂ hw' hw hg θ hθc hθF hT)
  case fVar =>
    intro _ _ _ _ _ _ hv htv _ hg hμ θ _ _ hT
    subst hv
    simp only [Value.subst]
    exact hT.apply hg htv hμ _ _
  case fBox =>
    intro _ _ _ _ _ _ hv _ ih hw hg hμ θ hθc hθF hT
    subst hv
    rw [Value.WellFormed.box_iff] at hw
    simp only [Value.subst]
    exact .box rfl (ih hw hg hμ θ hθc hθF hT)
  case fLit =>
    intro _ _ _ _ _ _ hv _ _ _ θ _ _ _
    subst hv
    simp only [Value.subst]
    exact .lit rfl
  case fShrBorrow =>
    intro _ _ _ _ _ _ _ hv hnf _ _ _ θ hθc hθF _
    subst hv
    have h := ExtLftCtx.noForbidden_subst_id hθc hθF hnf
    simp only [Value.subst, optLftVar_map_rename_id] at h ⊢
    exact .shrBorrow rfl h
  case fBot =>
    intro _ _ _ _ _ _ hv _ _ _ θ _ _ _
    subst hv
    simp only [Value.subst]
    exact .bot rfl
  case fFnPtr =>
    intro _ _ _ _ _ _ _ _ _ hv hnf _ _ _ θ hθc hθF _
    subst hv
    have h := ExtLftCtx.noForbidden_subst_id hθc hθF hnf
    simp only [Value.subst, Subst.shift_id_of_closed hθc, lftVarConstraints_rename_id] at h ⊢
    exact .fnPtr rfl h
  case fTuple =>
    intro Γ _ _ _ _ τs Γs hv hsplit hlenΓ _ ih hw hg hμ θ hθc hθF hT
    subst hv
    rw [Value.WellFormed.tuple_iff] at hw
    simp only [Value.subst]
    refine .tuple rfl hsplit (by simpa using hlenΓ) (fun i hi => ?_)
    have hi₀ : i < τs.length := by simpa using hi
    have h := ih i hi₀ (hw _ (List.getElem_mem hi₀)) (hg.split hsplit i (by omega))
      (hμ.mono (hsplit.forbidden_subset i (by omega))) θ hθc
      (nfm (hsplit.forbidden_subset i (by omega)) hθF)
      ((hT).mono (hg.below_split hsplit i (by omega)))
    simpa only [List.getElem_map] using h
  case fMutLoan =>
    intro Γ _ _ _ _ _ _ hv hnf _ hor ih hw hg hμ θ hθc hθF hT
    subst hv
    rw [Value.WellFormed.mutLoan_iff] at hw
    have h := ih hw.1 hg.sealed (hμ.mono (ExtLftCtx.forbidden_seal Γ).le) θ hθc
      (nfm (ExtLftCtx.forbidden_seal Γ).le hθF) (hT.mono hg.below_seal)
    simp only [Value.subst, optLftVar_map_rename_id]
    exact .mutLoan rfl hnf h hor
  case fShrLoan =>
    intro Γ _ _ _ _ β _ hv hnf _ hor ih hw hg hμ θ hθc hθF hT
    subst hv
    rw [Value.WellFormed.shrLoan_iff] at hw
    have h := ih hw.1 (hg.restrict β) (hμ.mono (ExtLftCtx.forbidden_restrict Γ β).le) θ hθc
      (nfm (ExtLftCtx.forbidden_restrict Γ β).le hθF) (hT.mono (hg.below_restrict β))
    simp only [Value.subst, optLftVar_map_rename_id]
    exact .shrLoan rfl hnf h hor
  case fMutBorrow =>
    intro Γ _ _ _ _ β _ _ hv hnf _ _ ihs ihf hw hg _ θ hθc hθF hT
    subst hv
    rw [Value.WellFormed.mutBorrow_iff] at hw
    have hs := ihs hw.2.2.1 hw.2.1 (hg.kill β) θ hθc
      (nfm (ExtLftCtx.forbidden_kill_subset Γ β) hθF) (fun _ => hT.mono (hg.below_kill β))
    have hf := ihf hw.2.2.1 hg hnf θ hθc hθF hT
    simp only [Value.subst, optLftVar_map_rename_id]
    exact .mutBorrow rfl hnf hs hf
  case fResBorrow =>
    intro _ _ _ _ _ _ _ _ _ hv _ ih hw hg hμ θ hθc hθF hT
    subst hv
    rw [Value.WellFormed.resBorrow_iff] at hw
    have h := ih (Value.WellFormed.mutBorrow_iff.mpr
      ⟨Compat.symm hw.1, hw.2.2.1, hw.2.1, hw.2.2.2.2⟩) hg hμ θ hθc hθF hT
    simp only [Value.subst, optLftVar_map_rename_id] at h ⊢
    exact .resBorrow rfl h
  case fResLoan =>
    intro _ _ _ _ _ _ _ _ _ _ hv _ _ ih₁ ih₂ hw hg hμ θ hθc hθF hT
    subst hv
    rw [Value.WellFormed.resLoan_iff] at hw
    have h₁ := ih₁ (Value.WellFormed.mutBorrow_iff.mpr
      ⟨hw.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.2.1⟩) hg hμ θ hθc hθF hT
    have h₂ := ih₂ (Value.WellFormed.mutLoan_iff.mpr ⟨hw.2.2.2.2.1, hw.2.2.2.2.2.2⟩) hg hμ θ hθc
      hθF hT
    simp only [Value.subst, optLftVar_map_rename_id] at h₁ h₂ ⊢
    exact .resLoan rfl h₁ h₂
  case fAdt =>
    intro Γ _ _ _ _ _ _ _ τs hv hd hlenα hlenτ hnfα hnfτ hlft _ ih hw hg _ θ hθc hθF hT
    subst hv
    rw [Value.WellFormed.adt_iff] at hw
    simp only [Value.subst, optLftVar_map_rename_id, List.map_id']
    refine .adt rfl hd hlenα (by simpa using hlenτ) hnfα (fun j hj => ?_) hlft (fun j hj hfj => ?_)
    · simpa only [List.getElem_map] using
        ExtLftCtx.noForbidden_subst_id hθc hθF (hnfτ j (by simpa using hj))
    · have hj₀ : j < τs.length := by simpa using hj
      have h := ih j hj₀ hfj (hw.2.1 _ (List.getElem_mem hj₀)) hg.sealed (fun _ h => by cases h) θ
        hθc (nfm (ExtLftCtx.forbidden_seal Γ).le hθF) (hT.mono hg.below_seal)
      simpa only [List.getElem_map] using h
  case fCons =>
    intro Γ _ _ _ _ _ _ _ _ υs Γs hv hd hlenτ hn hlenυ hsplit hlenΓ _ ih hw hg hμ θ hθc hθF hT
    subst hv
    rw [Value.WellFormed.cons_iff] at hw
    simp only [Value.subst]
    refine .cons rfl hd (by simpa using hlenτ) hn (by simpa using hlenυ) hsplit
      (by simpa using hlenΓ) (fun k hk => ?_)
    have hk₀ : k < υs.length := by simpa using hk
    have h := ih k hk₀ (hw.2.2 _ (List.getElem_mem hk₀)) (hg.split hsplit k (by omega))
      (hμ.mono (hsplit.forbidden_subset k (by omega))) θ hθc
      (nfm (hsplit.forbidden_subset k (by omega)) hθF)
      (hT.mono (hg.below_split hsplit k (by omega)))
    simpa only [List.getElem_map] using h
  case fConsExists =>
    intro Γ _ α _ _ _ _ _ _ _ υs γs Γs hv hd hlenτ hn hlenυ hlenγ hsub hnodup hΓ hsplit hlenΓ _ ih
      hw hg hμ θ hθc hθF hT
    subst hv hΓ
    rw [Value.WellFormed.cons_iff] at hw
    have hgC := hg.consExists hμ (γs := γs)
    have hFC : ((Γ.withExists (Γ.exists \ γs.toFinset)).extendC
        (LftOptConstraint.leEach α γs)).forbidden ⊆ Γ.forbidden :=
      (ExtLftCtx.forbidden_extendC_subset _ _).trans
        (ExtLftCtx.forbidden_withExists_diff_subset Γ _)
    simp only [Value.subst]
    refine .consExists rfl hd (by simpa using hlenτ) hn (by simpa using hlenυ) hlenγ hsub hnodup
      rfl hsplit (by simpa using hlenΓ) (fun k hk => ?_)
    have hk₀ : k < υs.length := by simpa using hk
    have hF := (hsplit.forbidden_subset k (by omega)).trans hFC
    have h := ih k hk₀ (hw.2.2 _ (List.getElem_mem hk₀)) (hgC.split hsplit k (by omega))
      (hμ.mono hF) θ hθc (nfm hF hθF)
      (hT.mono ((hg.below_consExists hμ γs).trans (hgC.below_split hsplit k (by omega))))
    simpa only [List.getElem_map] using h
  case fStruct =>
    intro Γ _ _ _ _ _ T_d αs' τs τf Γs hv hd hlenα hlenτ hone hnoex hnfα hnfτ hf hsplit hlenΓ _ ih hw
      hg hμ θ hθc hθF hT
    subst hv
    have hτf : ∀ k (hk : k < τf.length), τf[k].WellFormed D Δ_d := by
      subst hf
      exact TypeDecl.fieldTypes_wellFormed hD hd hw
    have hf' : T_d.fieldTypes 0 αs' (τs.map (Value.subst ⟨id, θ⟩)) [] =
        τf.map (Value.subst ⟨id, θ⟩) := by
      rw [← hf, TypeDecl.fieldTypes_subst_id hD hd (by omega)]
    simp only [Value.subst, optLftVar_map_rename_id, List.map_id']
    refine .struct rfl hd hlenα (by simpa using hlenτ) hone hnoex hnfα (fun j hj => ?_) hf' hsplit
      hlenΓ (fun k hk hk' => ?_)
    · simpa only [List.getElem_map] using
        ExtLftCtx.noForbidden_subst_id hθc hθF (hnfτ j (by simpa using hj))
    · have hk₁ : k < τf.length := by simpa using hk'
      have h := ih k hk hk₁ (hτf k hk₁) (hg.split hsplit k hk)
        (hμ.mono (hsplit.forbidden_subset k hk)) θ hθc (nfm (hsplit.forbidden_subset k hk) hθF)
        (hT.mono (hg.below_split hsplit k hk))
      simpa only [List.getElem_map] using h
  case fSymbolic =>
    intro _ _ _ _ _ _ _ hv _ _ _ θ _ _ _
    subst hv
    simp only [Value.subst]
    exact .symbolic rfl
  case fIfThenElse =>
    intro _ _ _ _ _ _ _ _ hv _ _ ih₀ ih₁ hw hg hμ θ hθc hθF hT
    subst hv
    rw [Value.WellFormed.ifThenElse_iff] at hw
    simp only [Value.subst]
    exact .ifThenElse rfl (ih₀ hw.2.1 hg hμ θ hθc hθF hT) (ih₁ hw.2.2 hg hμ θ hθc hθF hT)

/-! ### Forgettable type arguments of a caller -/

/-- **A type forgettable in the caller stays forgettable in the reached extended contexts**:
    `θ a` is forgettable in the plain caller context `Γ_c` whose orderings hold in `Γ`, and
    every lifetime of `θ a` is live in `Γ_c` or dead in `Γ`, and not forbidden in `Γ`. The
    caller-dead lifetimes are sent to fresh dead lifetimes of the reached context, the
    derivation is instantiated (`ExtSubtype.inst_all`), and the innermost forgotten borrow is
    moved from `∅` (`ExtForgettable.none_mu`). -/
theorem TyForgetOk.of_caller {D : DeclCtx} {Δ Δ_d : TyVarCtx} (hD : D.WellFormed)
    {Γ_c : LftCtx} {Γ : ExtLftCtx} {θ : String → Value}
    (hord : ∀ c ∈ Γ_c.constraints, LftLe Γ.ctx (some c.shorter) (some c.longer))
    (hlive : ∀ x ∈ Γ_c.live, x ∉ Γ.forbidden)
    (hθ : ∀ a, TyVarForget Δ_d a →
      Forgettable D Δ Γ_c ∅ false (θ a) ∧ (θ a).WellFormed D Δ ∧
        ∀ x ∈ (θ a).allLifetimes, (x ∈ Γ_c.live ∨ x ∉ Γ.ctx.live) ∧ x ∉ Γ.forbidden) :
    TyForgetOk D Δ Δ_d θ Γ := by
  intro Γ₂ hB a ha μ Α inside hμ
  obtain ⟨hle, hF, hg₂⟩ := hB
  obtain ⟨hf, hw, hY⟩ := hθ a ha
  set S := Γ₂.ctx.lifetimes ∪ Γ₂.forbidden with hS
  set T := S \ Γ_c.live with hT
  have hxs : Fresh T.toList.length T.toList Γ_c.live := by
    refine ⟨rfl, Finset.nodup_toList T, ?_⟩
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
    rw [List.mem_toFinset, Finset.mem_toList] at hx₁
    exact (Finset.mem_sdiff.mp hx₁).2 hx₂
  obtain ⟨ys, hylen, hynd, hys⟩ := Lifetime.exists_fresh_list (S ∪ Γ_c.live ∪ T) T.toList.length
  have hys' : Fresh T.toList.length ys Γ_c.live := by
    refine ⟨hylen, hynd, ?_⟩
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
    exact hys x (List.mem_toFinset.mp hx₁) (by simp [hx₂])
  obtain ⟨ρ, hρ, hρfix, -⟩ := hxs.exists_perm_supp hys'
  let f : Lifetime → Lifetime := fun x => if x ∈ T then ρ x else x
  have hfT : ∀ x ∈ T, f x ∈ ys := fun x hx => by
    simp only [f, hx, if_true]
    rw [← hρ]
    exact List.mem_map_of_mem (Finset.mem_toList.mpr hx)
  have hfnT : ∀ x, x ∉ T → f x = x := fun x hx => by simp only [f, hx, if_false]
  have hysS : ∀ y ∈ ys, y ∉ S := fun y hy h => hys y hy (by simp [h])
  have hP3 : ∀ x, f x ∈ S → x ∈ Γ_c.live := fun x hx => by
    by_cases hxT : x ∈ T
    · exact absurd hx (hysS _ (hfT x hxT))
    · rw [hfnT x hxT] at hx
      by_contra hn
      exact hxT (Finset.mem_sdiff.mpr ⟨hx, hn⟩)
  have hlive₂ : ∀ x, x ∈ Γ₂.ctx.live → x ∈ S := fun x hx =>
    Finset.mem_union_left _ (by simp only [LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hx))
  have hliveT : ∀ x ∈ Γ_c.live, x ∉ T := fun x hx h => (Finset.mem_sdiff.mp h).2 hx
  have hm : LftMorph (Option.map f) Γ_c Γ₂.ctx := by
    refine ⟨fun k hk => ?_, fun x hx => ?_, rfl, ?_⟩
    · have hl := Γ_c.liveValid k hk
      simp only [Option.map_some, hfnT _ (hliveT _ hl.1), hfnT _ (hliveT _ hl.2)]
      exact hle.lftLe (hord k hk)
    · simp only [Option.map_some]
      refine .mem fun h => hx ?_
      exact hP3 x (hlive₂ _ h)
    · refine ⟨T ∪ ys.toFinset, fun x hx => ?_⟩
      simp only [Finset.mem_union, List.mem_toFinset, not_or] at hx
      refine ⟨by simp only [Option.map_some, hfnT x hx.1], fun o ho => ?_⟩
      rcases o with _ | y
      · cases ho
      · simp only [Option.map_some, Option.some.injEq] at ho
        by_cases hyT : y ∈ T
        · exact absurd (ho ▸ hfT y hyT) hx.2
        · rw [hfnT y hyT] at ho
          rw [ho]
  have hnF : ∀ x, f x ∉ Γ₂.forbidden := fun x hx => by
    have hxl := hP3 x (Finset.mem_union_right _ hx)
    rw [hfnT x (hliveT x hxl)] at hx
    exact hlive x hxl (hF hx)
  have hI : ExtLftCtx.InstOk f (.ext Γ_c) Γ₂ :=
    { morph := hm
      exists_map := fun x hx => absurd hx (Finset.notMem_empty x)
      consumed_refl := fun x hx => absurd (Finset.mem_union_right _ hx) (hnF x)
      exists_refl := fun x hx => absurd (Finset.mem_union_left _ hx) (hnF x)
      inj := fun x hx => absurd hx (Finset.notMem_empty x)
      live := hg₂.1
      onlyBelow := fun x hx => absurd hx (Finset.notMem_empty x)
      disj := hg₂.2.1
      src_live := Finset.empty_subset _ }
  have hfix : (θ a).substLifetimes f = θ a := by
    apply Value.substLifetimes_eq_self
    intro x hx
    apply hfnT x
    intro hxT
    obtain ⟨hxS, hxc⟩ := Finset.mem_sdiff.mp hxT
    rcases (hY x hx).1 with h | h
    · exact hxc h
    · rcases Finset.mem_union.mp hxS with hxS | hxS
      · cases hle.2 x h with
        | mem hn => exact hn (LftCtx.mem_live_of_mem_lifetimes hxS)
      · exact (hY x hx).2 (hF hxS)
  have hext := (ExtSubtype.inst_all hD).2 hf.toExt hw (fun _ h => by cases h) f Γ₂ Α hI
    (.empty_image _ _)
  rw [hfix] at hext
  simp only [Option.map_none] at hext
  have hin : ExtForgettable D Δ Γ₂ none Α inside (θ a) := by
    cases inside with
    | false => exact hext
    | true => exact hext.inside_true
  refine ExtForgettable.none_mu hD hw (fun x hx hc =>
    Finset.notMem_empty x (hg₂.2.1 ▸ Finset.mem_inter.mpr ⟨hx, hc⟩)) ?_ hin
  intro x hx hle'
  have he := (hg₂.2.2 x hx).le_eq (hg₂.1 hx) hle' rfl
  exact hμ x he (Finset.mem_union_left _ hx)

/-! ### Environments -/

/-- The target of an instantiation whose bindable lifetimes are images is good. -/
theorem ExtLftCtx.InstOk.good_of_image {f : Lifetime → Lifetime} {Γ Γ' : ExtLftCtx}
    (h : ExtLftCtx.InstOk f Γ Γ') (himg : Γ'.exists ⊆ Γ.exists.image f) : Γ'.Good := by
  refine ⟨h.live, h.disj, fun y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (himg hy)
  exact h.onlyBelow x hx

/-- **Extended environment subtyping along an instantiation followed by a type
    substitution.** -/
theorem ExtEnvSubtype.instSubst {D : DeclCtx} {Δ Δ_d : TyVarCtx} (hD : D.WellFormed)
    {Γ₁ Γ₁' : ExtLftCtx} {f : Lifetime → Lifetime} (hI : ExtLftCtx.InstOk f Γ₁ Γ₁')
    {Ω Ω' : Env} (hs : ExtEnvSubtype D Δ_d Γ₁ Ω Ω')
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ_d)
    (θ : String → Value) (hθc : ∀ a, (θ a).ClosedIn []) (hθF : ∀ a, Γ₁'.NoForbidden (θ a))
    (hT : TyForgetOk D Δ Δ_d θ Γ₁') :
    ExtEnvSubtype D Δ Γ₁'
      ⟨Ω.bindings.map (fun p => (p.1, (p.2.substLifetimes f).subst ⟨id, θ⟩))⟩
      ⟨Ω'.bindings.map (fun p => (p.1, (p.2.substLifetimes f).subst ⟨id, θ⟩))⟩ := by
  obtain ⟨Γs, hsplit, hl₁, hl₂, hall⟩ := hs
  obtain ⟨hsplit', hI'⟩ := hI.split hsplit
  refine ⟨Γs.map (ExtLftCtx.splitImage f Γ₁'), hsplit', by simp [hl₁], by simp [hl₂],
    fun i hi => ?_⟩
  have hi₀ : i < Γs.length := by simpa using hi
  obtain ⟨x, τ, τ', h₁, h₂, hsub⟩ := hall i hi₀
  refine ⟨x, (τ.substLifetimes f).subst ⟨id, θ⟩, (τ'.substLifetimes f).subst ⟨id, θ⟩,
    by simp [h₁], by simp [h₂], ?_⟩
  have hwτ : τ.WellFormed D Δ_d := hw _ (List.mem_of_getElem? h₁)
  have hwτ' := hsub.wf_fwd hD hwτ
  have hIi := hI' i hi₀
  have h1 := (ExtSubtype.inst_all hD).1 hsub (fun _ => ⟨hwτ, hwτ'⟩) (fun _ h => by cases h) f _ ∅
    hIi (.empty_image _ _)
  have hgood : (ExtLftCtx.splitImage f Γ₁' Γs[i]).Good :=
    hIi.good_of_image (fun y hy => hy)
  have hFi : (ExtLftCtx.splitImage f Γ₁' Γs[i]).forbidden ⊆ Γ₁'.forbidden := by
    have := hsplit'.forbidden_subset i (by simpa using hi₀)
    simpa only [List.getElem_map] using this
  have hB : Γ₁'.Below (ExtLftCtx.splitImage f Γ₁' Γs[i]) := ⟨Ctx.Le.refl _, hFi, hgood⟩
  have h2 := (ExtSubtype.substTy_all (Δ := Δ) hD).1 h1 (hwτ.substLifetimes f)
    (hwτ'.substLifetimes f) hgood θ hθc (fun a => ExtLftCtx.noForbidden_mono hFi (hθF a))
    (fun _ => hT.mono hB)
  simpa only [List.getElem_map, ExtSubtypeMode.substLifetimes] using h2

end BorrowCheck.BC

end
