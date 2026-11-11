module

public import BorrowCheck.LLBCA.Proofs.Typing.TransportForgettableBackward
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A forgettable BC mutable loan has a forgettable view: the view is below the
    loan by Subtype-MutableLoan-Right. Needed because `toBC`'s hidden-ML case
    erases the loan wrapper, leaving only that view in the BC image. -/
private theorem bcForgettable_mutLoan_inv {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool} {β : Option Lifetime}
    {τ : BC.Ty}
    (h : BC.Forgettable D Δ Γ Α inside (.mutLoan β τ)) :
    BC.Forgettable D Δ Γ Α inside τ :=
  .subtype (.mutLoanRightOld rfl rfl (.refl)) h

/-- `ForgetFoldHeadersBC D Δ Γ`: every Forget-MB fold (`cons = false`, `φ = true`) forgettable in
    `Γ` has a BC-forgettable folded header. Forgettable-Adt guards that premise by `¬φ`, so it does
    not hold in general (crate G7c, `reports/bc3-assess-g7.md` §3.2). -/
def ForgetFoldHeadersBC (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) : Prop :=
  ∀ (Α : BC.LftSet) (inside : Bool) (T : String) (n : Nat) (αs? : Option AdtHeader)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime),
    Forgettable D Δ Γ Α inside (.adt T n false αs? τs vs ηs ζ true) →
    ∃ αs θ₀, αs? = some (αs, θ₀) ∧
      BC.Forgettable D Δ.toBC Γ Α inside (.adt T (αs.map BC.LftVar.ofOpt) τs)

/-- For a consistent source whose Forget-MB folds have BC-forgettable headers
    (`ForgetFoldHeadersBC`), annotated forgettability implies BC-image forgettability. A hidden
    mutable view exposes the forgettable future payload. The WF ambient index and context are
    independent of the forgettability ones (the well-formedness is only used for the shapes of the
    values), as visible shared-loan descent requires. -/
theorem Forgettable.toBC_of_headers {Δ : TyVarCtx}
    {Γ Γwf : BC.LftCtx} {Α Αwf : BC.LftSet}
    {inside allowDead : Bool} {v : Value}
    (hforget : Forgettable D Δ Γ Α inside v)
    (hwf : v.WellFormed D Δ Γwf Αwf allowDead) (hhdr : ForgetFoldHeadersBC D Δ Γ) :
    BC.Forgettable D Δ.toBC Γ Α inside v.toBC := by
  revert Αwf allowDead
  apply Forgettable.recFixed (t := hforget)
    (motive := fun Α inside v =>
      ∀ (Αwf : BC.LftSet) (allowDead : Bool), v.WellFormed D Δ Γwf Αwf allowDead →
        BC.Forgettable D Δ.toBC Γ Α inside v.toBC)
  case fnPtr =>
      intro Α inside v f τs τ_fn τ_fn_0 hv Αwf allowDead hwf
      subst hv
      obtain ⟨n, C, τs', τ', hτ⟩ := hwf.fnPtr_shape
      simp only [Value.toBC]
      exact .fnPtr hτ
  case ifThenElse =>
      intro Α inside source v s b τ_i_0 τ he hf hτ ih Αwf allowDead hwf
      subst source
      have hv := ih Αwf allowDead hwf.1
      cases b with
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]
          exact .ifThenElse rfl hτ hv
      | true =>
          simp only [Value.toBC, ↓reduceIte]
          exact .ifThenElse rfl hv hτ
  case lit =>
      intro Α inside source q lv he Αwf allowDead hwf
      subst source
      cases q with
      | none =>
          simp only [Value.toBC]
          exact .lit rfl
      | some tag =>
          obtain ⟨s, vis⟩ := tag
          cases vis with
          | false =>
              simp only [Value.toBC]
              exact .lit rfl
          | true =>
              simp only [Value.toBC]
              exact .symbolic rfl
  case var =>
      intros
      subst_vars
      simp only [Value.toBC]
      exact .var rfl (by assumption)
  case tuple =>
      intros
      subst_vars
      rename_i inside vs hcomponents ih Αwf allowDead hwf
      simp only [Value.toBC]
      exact .tuple rfl (fun i hi => by
        simpa only [List.getElem_map] using
          ih i (by simpa using hi) _ _ (Values.WellFormed.get hwf i (by simpa using hi)))
  case mutBorrow =>
      intros
      subst_vars
      rename_i inside current ℓ β₀ β τ_p hsub hinner ih Αwf allowDead hwf
      simp only [Value.toBC]
      exact .mutBorrow rfl hsub (ih _ _ hwf.2.2.2.1)
  case deadMutBorrow =>
      intros
      subst_vars
      simp only [Value.toBC]
      assumption
  case mutLoan =>
      intros
      subst_vars
      rename_i inside vis ℓ β₀ β τ_f τ_seq hbc Αwf allowDead hwf
      cases vis with
      | true =>
          /- `toBC`'s visible-ML case: the BC image is the latest future view wrapped
             in a BC mutable loan, which is exactly what Forgettable-MutableLoan
             already provides. -/
          simp only [Value.toBC]
          exact hbc
      | false =>
          /- `toBC`'s hidden-ML case: the loan vanishes from the BC view, so the image
             is the latest future view alone; strip the wrapper by inverting BC's
             Forgettable-MutableLoan. -/
          simp only [Value.toBC]
          exact bcForgettable_mutLoan_inv (β := some _) hbc
  case cyclicMutLoan =>
      intros
      subst_vars
      rename_i inside vis ℓ _ β τ_f τ_seq hbc Αwf allowDead hwf
      cases vis with
      | true =>
          /- `toBC`'s visible-CML case: the BC image is the latest future view
             wrapped in a BC mutable loan, which is exactly what
             Forgettable-CyclicMutableLoan already provides. -/
          simp only [Value.toBC]
          exact hbc
      | false =>
          /- `toBC`'s hidden-CML case: the loan vanishes from the BC view, so
             the image is the latest future view alone; strip the wrapper by
             inverting BC's Forgettable-MutableLoan. -/
          simp only [Value.toBC]
          exact bcForgettable_mutLoan_inv hbc
  case cyclicMutBorrow =>
      intros
      subst_vars
      rename_i hsub hforget Αwf allowDead hwf
      /- `toBC`'s CMB case: BC sees a mutable borrow at the borrow's own
         (dead) lifetime over the stored types, so `Forgettable-MutableBorrow`
         applies directly: its give-back premise is checked in `Γ.kill β`, which
         is weaker than the `τ_c ≤ τ_p` that `Forgettable-CyclicMutableBorrow`
         supplies in `Γ`, and its recursive premise is the cyclic rule's own
         `Forgettable τ_c`. -/
      simp only [Value.toBC]
      exact .mutBorrow rfl (hsub.kill_mono _) hforget.change_alpha_inside
  case pinnedMutBorrow =>
      intros
      subst_vars
      rename_i hsub hforget Αwf allowDead hwf
      /- BC sees `&β mut (τ_p | τ_c)`: `Forgettable-MutableBorrow` at its current view. -/
      simp only [Value.toBC]
      exact .mutBorrow rfl (by simpa only [BC.LftVar.toFree?_bind_free] using hsub)
        (by simpa only [BC.LftVar.toFree?_bind_free] using hforget.change_alpha_inside)
  case virtualMutLoan =>
      intros
      subst_vars
      simp only [Value.toBC]
      assumption
  case fakeMutLoan =>
      intros
      subst_vars
      rename_i hv hinner ih Αwf allowDead hwf
      simp only [Value.toBC]
      exact .mutLoan rfl (ih _ _ hwf) hv
  case shrLoan =>
      intros
      subst_vars
      rename_i vis ℓ β hguard hinner ih Αwf allowDead hwf
      cases vis with
      | true =>
          /- `toBC`'s visible-SL case: BC sees the loan, so `Forgettable-SharedLoan`
             applies and its side condition is exactly the one the LLBCα rule
             supplies at `vis = true`. -/
          simp only [Value.toBC]
          exact .shrLoanOld rfl (ih _ _ hwf.2) (hguard rfl)
      | false =>
          /- `toBC`'s hidden-SL case: the loan vanishes from the BC view, so
             forgetting the value is forgetting its payload. -/
          simp only [Value.toBC]
          exact ih _ _ hwf.2
  case shrBorrow =>
      intros
      subst_vars
      simp only [Value.toBC]
      exact .shrBorrow rfl
  case deadShrBorrow =>
      intros
      subst_vars
      simp only [Value.toBC]
      exact .shrBorrow rfl
  case resLoan =>
      intro Α inside v current res vis ℓ α₀ β₀ α β p f ts hv ht hf hfuture ih Αwf allowDead hwf
      subst v
      cases res with
      | true =>
          simp only [Value.toBC]
          exact .resLoan rfl (.mutBorrow rfl ht (ih _ _ hwf.2.2.2.1)) hfuture
      | false =>
          cases vis with
          | true => simpa only [Value.toBC] using hfuture
          | false => simpa only [Value.toBC] using bcForgettable_mutLoan_inv hfuture
  case resBorrow =>
      intro Α inside res v ℓ α₀ α β₀ β p f₀ f ts hv hbc Αwf allowDead hwf
      subst v
      cases res with
      | false => simpa only [Value.toBC] using hbc
      | true =>
          simp only [Value.toBC]
          exact .resBorrow (α := some α) rfl hbc
  case activatedResLoan =>
      intros
      subst_vars
      rename_i hbc hi ih Αwf allowDead hwf
      simpa only [Value.toBC] using hbc
  case activatedResBorrow =>
      intros
      subst_vars
      rename_i hbc hi ih Αwf allowDead hwf
      simpa only [Value.toBC] using hbc
  case cyclicResLoan =>
      intro Α inside v current vis ℓ _ β₀ β f ts hv hbc Αwf allowDead hwf
      subst v
      cases vis with
      | true => simpa only [Value.toBC] using hbc
      | false => simpa only [Value.toBC] using bcForgettable_mutLoan_inv (β := some _) hbc
  case cyclicResBorrow =>
      intros
      subst_vars
      rename_i hbc Αwf allowDead hwf
      simpa only [Value.toBC] using hbc
  case box =>
      intros
      subst_vars
      rename_i hinner ih Αwf allowDead hwf
      simp only [Value.toBC]
      exact .box rfl (ih _ _ hwf)
  case bot =>
      intros
      subst_vars
      simp only [Value.toBC]
      exact .bot rfl
  case adt =>
      intros
      rename_i inside v T T_d n cons αs τs vs ηs ζ φ Γ_h
        hv hd hshape hlenτ hm hlenvs hclause hΓh hfields ih Αwf allowDead hwf
      subst hv
      -- the value names its constructor, so it converts to `BC.Ty.cons`
      -- exactly when it is seen as a constructor application
      cases hc : cons with
      | true =>
          subst hc
          obtain ⟨-, -, -, -, -, -, hcons, -, -, -, -, hvsW, -⟩ := hwf
          obtain ⟨rfl, rfl, -⟩ := hcons rfl
          have hΓ : Γ_h = Γ := by
            rw [hΓh]
            simp only [Option.toList_none, List.flatMap_nil, BC.LftCtx.extend_nil_nil]
          simp only [Value.toBC]
          exact .cons rfl hd hlenτ hm (by simpa using hlenvs) (fun k hk => by
            simpa only [List.getElem_map] using
              ih k (by simpa using hk) hΓ _ _ (Values.WellFormed.get hvsW k (by simpa using hk)))
      | false =>
          subst hc
          cases hφ : φ with
          | true =>
              subst hφ
              obtain ⟨lfts, θ₀, hsome, hbc⟩ := hhdr _ _ T n αs τs vs ηs ζ
                (.adt rfl hd hshape hlenτ hm hlenvs hclause hΓh hfields)
              subst hsome
              simpa only [Value.toBC, coeLft_eq_map] using hbc
          | false =>
              -- a folded ADT converts to `BC.Ty.adt` and `LLBCα.Forgettable-Adt`
              -- carries the BC judgement for exactly that type
              obtain ⟨lfts, θ₀, hsome, _, hbc⟩ := hclause ⟨rfl, hφ⟩
              subst αs
              simpa only [Value.toBC, coeLft_eq_map] using hbc

/-- `Forgettable.toBC_of_headers` without the header premise. -/
theorem Forgettable.toBC {Δ : TyVarCtx}
    {Γ Γwf : BC.LftCtx} {Α Αwf : BC.LftSet}
    {inside allowDead : Bool} {v : Value}
    (hforget : Forgettable D Δ Γ Α inside v)
    (hwf : v.WellFormed D Δ Γwf Αwf allowDead) :
    BC.Forgettable D Δ.toBC Γ Α inside v.toBC :=
  hforget.toBC_of_headers hwf
    /- TODO(selfref): P15 / S4 / G-7. FALSE as stated (crate G7c, `reports/bc3-assess-g7.md`
       §3.2): a value folded by Reorg-Forget-MutableBorrow (`φ`) carries no BC evidence for the
       forgettability of its folded header (Forgettable-Adt guards that premise by `¬φ`), and BC's
       Forgettable-Adt needs `AdtLftForgettable` and the declared forget clause. Kept only for its
       callers, none of which can supply `ForgetFoldHeadersBC`; each must move to
       `Forgettable.toBC_of_headers` or stop using BC-image forgettability
       (`reports/bc3-migrate-P2.md` Round 68, w2):
       - G-7: `HardStep` `hcmbForget` bottom branch: descend in LLBCα
         (`Forgettable.mutLoanLatest_of_read`) with "anchor dead or anchor-closed"
         (`Value.AnchorClosed`);
       - S4 (`reports/bc3-assess-s4-beta.md`; Round 69 caller list): `CyclicSnapshotLocal`,
         `CyclicFoldsOk`, `ViewUpdatePreserve`, `ForgetReach` (w2); `CallPtr` (w1); `HardStep`,
         `Preserve`, `ReservedActivation`, `EndShrBorrowsEnv`,
         `TransformReservedCyclicActivateShared` (w3). -/
    sorry

/-- An LLBCα lifetime, read as a BC lifetime variable, is locally closed. -/
theorem lftVar_LC_ofOpt (a : Option Lifetime) (A : List Nat) :
    BC.LftVar.ClosedIn A (BC.LftVar.ofOpt a) := by
  cases a with
  | none => trivial
  | some _ => trivial

/-- An LLBCα lifetime, lifted monadically to a BC lifetime variable, is
    locally closed. -/
theorem lftVar_LC_bind (a : Option Lifetime) (A : List Nat) :
    BC.LftVar.ClosedIn A (do let x ← a; pure (BC.LftVar.free x)) := by
  cases a with
  | none => trivial
  | some _ => trivial

/-- A BC mutable loan of a latest future view that is forgettable outside an
    indirection has a dead lifetime and a forgettable view. -/
theorem bcForgettable_mutLoanLatest_inv {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {α : Option Lifetime} {τ_f : BC.Ty}
    {τs : List BC.Ty} (hD : D.WellFormed) (hf : τ_f.WellFormed D Δ)
    (hτs : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (h : BC.Forgettable D Δ Γ Α false
      (.mutLoan (α >>= fun a => pure (BC.LftVar.free a)) (latestFuture τ_f τs))) :
    BC.LftDead Γ α ∧ BC.Forgettable D Δ Γ Α false (latestFuture τ_f τs) := by
  have hh := h.forgetHead hD (BC.Ty.WellFormed.mutLoan_iff.mpr
    ⟨latestFuture_bcWellFormed hf hτs, lftVar_LC_bind _ _⟩)
  simp only [BC.ForgetHead, BC.LftVar.toFree?_bind_free, Bool.false_eq_true, false_or] at hh
  exact ⟨hh.1, hh.2.1⟩

/-- `bcForgettable_mutLoanLatest_inv` at any position: the view is forgettable
    (Subtype-MutableLoan-Right) and the lifetime is dead outside an indirection. -/
theorem bcForgettable_mutLoanLatest_inside_inv {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool} {α : Option Lifetime} {τ_f : BC.Ty}
    {τs : List BC.Ty} (hD : D.WellFormed) (hf : τ_f.WellFormed D Δ)
    (hτs : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (h : BC.Forgettable D Δ Γ Α inside
      (.mutLoan (α >>= fun a => pure (BC.LftVar.free a)) (latestFuture τ_f τs))) :
    BC.Forgettable D Δ Γ Α inside (latestFuture τ_f τs) ∧
      (inside = true ∨ BC.LftDead Γ α) := by
  refine ⟨.subtype (.mutLoanRightOld rfl rfl (.refl)) h, ?_⟩
  cases inside with
  | true => exact Or.inl rfl
  | false => exact Or.inr (bcForgettable_mutLoanLatest_inv hD hf hτs h).1

theorem Forgettable.of_toBC {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool} {allowDead : Bool}
    {v : Value} {τ : BC.Ty}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    {Γv : BC.LftCtx} (hval : v.AllValidLifetimes Γv)
    (hto : v.toBC = τ)
    (hforget : BC.Forgettable D Δ.toBC Γ Α inside τ)
    (hHL : v.HiddenLive Γ) (hanc : v.AnchorsDead Γ) :
    Forgettable D Δ Γ Α inside v :=
  transportForgettableBackward hD hwf hval hto hforget hHL hanc

/-- `Forgettable.of_toBC` at `inside = true`, where the forgettability index is inert (the value
    may be well formed at any index `Α'`), with the fold-context premises: the hidden lifetimes
    live and `Value.FoldsOk` at `inside = true` (at the well-formedness index). -/
theorem Forgettable.of_toBC_inside_folds {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α Α' : BC.LftSet} {allowDead : Bool}
    {v : Value} {τ : BC.Ty}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α' allowDead)
    {Γv : BC.LftCtx} (hval : v.AllValidLifetimes Γv)
    (hto : v.toBC = τ)
    (hforget : BC.Forgettable D Δ.toBC Γ Α true τ)
    (hHL : v.HiddenLive Γ) (hfo : v.FoldsOk D Δ Γ Α' true) :
    Forgettable D Δ Γ Α true v :=
  (transportForgettableBackwardFolds hD hwf hval hto hforget.change_alpha_inside hHL
    hfo).change_alpha_inside

end BorrowCheck.LLBCA

end
