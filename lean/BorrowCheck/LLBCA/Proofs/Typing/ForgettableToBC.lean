module

public import BorrowCheck.LLBCA.Proofs.Typing.TransportForgettableBackward
public import BorrowCheck.BC.Proofs.ExtSubtypingErase

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A forgettable BC mutable loan has a forgettable view: the view is below the
    loan by Subtype-MutableLoan-Same. Needed because `toBC`'s hidden-ML case
    erases the loan wrapper, leaving only that view in the BC image. -/
private theorem bcForgettable_mutLoan_inv {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool} {β : Option Lifetime}
    {τ : BC.Value}
    (h : BC.Forgettable D Δ Γ Α inside (.mutLoan β τ)) :
    BC.Forgettable D Δ Γ Α inside τ :=
  .subtype (.mutLoanSame rfl rfl (.refl rfl)) h

/-- No ADT value read in `v` carries a non-empty hidden list (proof-only). -/
def Value.NoHiddenLists (v : Value) : Prop :=
  ∀ (Pi : PathElems) (T : String) (n : Nat) (cons : Bool)
    (αs? : Option (List (Option Lifetime))) (τs : List BC.Value) (υs : List Value)
    (ηs : List Lifetime) (τ_h_0? : Option BC.Value),
    Read v Pi (.adt T n cons αs? τs υs ηs τ_h_0?) → ηs = []

/-- `Value.NoHiddenLists` passes to every value read below. -/
theorem Value.NoHiddenLists.read {v w : Value} {P : PathElems} (h : v.NoHiddenLists)
    (hr : Read v P w) : w.NoHiddenLists :=
  fun Pi T n cons αs? τs υs ηs τ_h_0? hw => h (P ++ Pi) T n cons αs? τs υs ηs τ_h_0? (hr.append hw)

/-- A value without hidden lists has `lists(v) = ∅`. -/
theorem Value.NoHiddenLists.hiddenLists_eq {v : Value} (h : v.NoHiddenLists) :
    v.hiddenLists = ∅ := by
  have hS : {η | ∃ (Pi : PathElems) (T : String) (n : Nat) (cons : Bool)
      (αs? : Option (List (Option Lifetime))) (τs : List BC.Value) (υs : List Value)
      (ηs : List Lifetime) (τ_h_0? : Option BC.Value),
      Read v Pi (.adt T n cons αs? τs υs ηs τ_h_0?) ∧ η ∈ ηs} = ∅ := by
    ext η
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨Pi, T, n, cons, αs?, τs, υs, ηs, τ_h_0?, hr, hη⟩
    rw [h Pi T n cons αs? τs υs ηs τ_h_0? hr] at hη
    exact List.not_mem_nil hη
  unfold Value.hiddenLists
  simp only [hS, Set.finite_empty, ↓reduceDIte, Set.Finite.toFinset_empty]

/-- The kill-step of LLBCα forgettability (Forgettable-MutableBorrow,
    Forgettable-ReservedLoan): a plain step followed by a hide-only extended step,
    read as BC's plain kill-step when `lists(v) = ∅` (`BC.ExtSubtype.erase`). -/
private theorem killStep_toBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {v : Value} {H : Finset Lifetime} {τ_c τ : BC.Value} (hl : H = ∅)
    (hpre : BC.Subtype D Δ.toBC Γ₀ ∅ v.toBC τ_c)
    (h : BC.ExtSubtype D Δ.toBC ⟨Γ₀, H, ∅, ∅⟩ ∅ .regular τ_c τ) :
    BC.Subtype D Δ.toBC Γ₀ ∅ v.toBC τ :=
  hpre.trans (h.erase hl rfl)

/-- BC forgettability of the content of a forgotten borrow, assumed in
    `Γ ∪ {β^? ≤ η | η ∈ H}`, holds in `Γ` when `H = ∅`. -/
private theorem forget_extendC_toBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {β : Option Lifetime} {v : Value} {H : Finset Lifetime} (hl : H = ∅)
    (h : BC.Forgettable D Δ.toBC (Γ.extendC (LftOptConstraint.leSet β H)) Α true
      v.toBC) :
    BC.Forgettable D Δ.toBC Γ Α true v.toBC := by
  have he : ∀ Γ₀ : BC.LftCtx, Γ₀.extend [] [] = Γ₀ := by
    intro Γ₀
    cases Γ₀
    simp [BC.LftCtx.extend, BC.LftCtx.killSet]
  rw [hl] at h
  simpa only [LftCtx.toLftCtx_extendC, LftOptConstraint.leSet, Finset.toList_empty,
    List.map_nil, he] using h

/-- For a consistent source without hidden lists, annotated forgettability implies
    BC-image forgettability. A hidden mutable view exposes the forgettable future
    payload. The WF ambient index is independent of the forgettability index, as
    visible shared-loan descent requires; the WF context is independent of the
    forgettability context (only the shapes recorded by well-formedness are used). -/
theorem Forgettable.toBC_of_noHiddenLists {Δ : TyVarCtx}
    {Γ Γw : LftCtx} {Α Αwf : BC.LftSet}
    {inside allowDead : Bool} {v : Value}
    (hforget : Forgettable D Δ Γ Α inside v)
    (hwf : v.WellFormed D Δ Γw Αwf allowDead) (hnl : v.NoHiddenLists) :
    BC.Forgettable D Δ.toBC Γ Α inside v.toBC := by
  suffices H : v.NoHiddenLists → ∀ (Γw : LftCtx) (Αwf : BC.LftSet) (allowDead : Bool),
      v.WellFormed D Δ Γw Αwf allowDead → BC.Forgettable D Δ.toBC Γ Α inside v.toBC from
    H hnl Γw Αwf allowDead hwf
  clear hwf hnl
  apply Forgettable.rec (t := hforget)
    (motive_1 := fun _ _ _ _ _ _ => True)
    (motive_2 := fun Γ Α inside v _ => v.NoHiddenLists →
      ∀ (Γw : LftCtx) (Αwf : BC.LftSet) (allowDead : Bool), v.WellFormed D Δ Γw Αwf allowDead →
        BC.Forgettable D Δ.toBC Γ Α inside v.toBC)
  case literalValue => intros; trivial
  case symbolicElim => intros; trivial
  case symbolicSubtype => intros; trivial
  case ifThenElse => intros; trivial
  case fnPtr => intros; trivial
  case fnPtr =>
      intro Γ Α inside v f τs τ_fn τ_fn_0 hv hnl Γw Αwf allowDead hwf
      subst hv
      obtain ⟨n, C, τs', τ', hτ⟩ := hwf.fnPtr_shape
      simp only [Value.toBC]
      exact .fnPtr hτ
  case ifThenElse =>
      intro Γ Α inside source v s b τ_i_0 τ he hf hτ ih hnl Γw Αwf allowDead hwf
      subst source
      have hv := ih (hnl.read (.ifThenElse rfl rfl (.base rfl rfl))) Γw Αwf allowDead hwf.1
      cases b with
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]
          exact .ifThenElse rfl hτ hv
      | true =>
          simp only [Value.toBC, ↓reduceIte]
          exact .ifThenElse rfl hv hτ
  case refl => intros; trivial
  case transRule => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case mutLoan => intros; trivial
  case cyclicMutLoan => intros; trivial
  case cyclicMutBorrow => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case virtualMutLoanDeadLeft => intros; trivial
  case fakeMutLoanDeadLeft => intros; trivial
  case shrLoan => intros; trivial
  case shrLoanDeadLeft => intros; trivial
  case box => intros; trivial
  case tuple => intros; trivial
  case bot => intros; trivial
  case botBotEmpty => intros; trivial
  case botBotValue => intros; trivial
  case virtualMutLoanRight => intros; trivial
  case fakeMutLoanRight => intros; trivial
  case shrLoanRight => intros; trivial
  case adt => intros; trivial
  case resLoan => intros; trivial
  case resBorrow => intros; trivial
  case cyclicResLoan => intros; trivial
  case cyclicResBorrow => intros; trivial
  case activatedResLoan => intros; trivial
  case activatedResBorrow => intros; trivial
  case activatedResLoanLeft => intros; trivial
  case activatedResBorrowLeft => intros; trivial
  case activatedResLoanRight => intros; trivial
  case activatedResBorrowRight => intros; trivial
  case lit =>
      intro Γ Α inside source q lv he hnl Γw Αwf allowDead hwf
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
      rename_i inside vs hcomponents ih Γw Αwf allowDead hnl hwf
      simp only [Value.toBC]
      exact .tuple rfl (fun i hi => by
        simpa only [List.getElem_map] using
          ih i (by simpa using hi)
            (hnl.read (.fieldTuple rfl (List.getElem?_eq_getElem (by simpa using hi)) rfl
              (.base rfl rfl)))
            _ _ _ (Values.WellFormed.get hwf i (by simpa using hi)))
  case mutBorrow =>
      intros
      subst_vars
      rename_i hHl hpre hsub hinner ih Γw Αwf allowDead hnl hwf
      simp only [Value.toBC]
      have hnlc := hnl.read (.derefMutBorrow rfl rfl (.base rfl rfl))
      have hH := Finset.subset_empty.mp (hHl.trans hnlc.hiddenLists_eq.subset)
      exact .mutBorrow rfl
        (killStep_toBC hH (by rw [← LftCtx.toLftCtx_kill]; exact hpre)
          (by rw [← LftCtx.toLftCtx_kill]; exact hsub))
        (forget_extendC_toBC hH (ih hnlc _ _ _ hwf.2.2.2.1))
  case deadMutBorrow =>
      intros
      subst_vars
      simp only [Value.toBC]
      assumption
  case mutLoan =>
      intros
      subst_vars
      rename_i inside vis ℓ β₀ β τ_f τ_seq hbc Γw Αwf allowDead hnl hwf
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
      rename_i inside vis ℓ _ β τ_f τ_seq hbc Γw Αwf allowDead hnl hwf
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
      rename_i hsub hforget Γw Αwf allowDead hnl hwf
      /- `toBC`'s CMB case: BC sees a mutable borrow at the borrow's own
         (dead) lifetime over the stored types, so `Forgettable-MutableBorrow`
         applies directly: its give-back premise is checked in `Γ.kill β`, which
         is weaker than the `τ_c ≤ τ_p` that `Forgettable-CyclicMutableBorrow`
         supplies in `Γ`, and its recursive premise is the cyclic rule's own
         `Forgettable τ_c`. -/
      simp only [Value.toBC]
      exact .mutBorrow rfl (hsub.kill_mono _) hforget.change_alpha_inside
  case virtualMutLoan =>
      intros
      subst_vars
      simp only [Value.toBC]
      assumption
  case fakeMutLoan =>
      intros
      subst_vars
      rename_i hv hinner ih Γw Αwf allowDead hnl hwf
      simp only [Value.toBC]
      exact .mutLoan rfl (ih (hnl.read (.fakeMutLoan rfl rfl (.base rfl rfl))) _ _ _ hwf) hv
  case shrLoan =>
      intros
      subst_vars
      rename_i vis ℓ β hguard hinner ih Γw Αwf allowDead hnl hwf
      cases vis with
      | true =>
          /- `toBC`'s visible-SL case: BC sees the loan, so `Forgettable-SharedLoan`
             applies and its side condition is exactly the one the LLBCα rule
             supplies at `vis = true`. -/
          simp only [Value.toBC]
          exact .shrLoan rfl (ih (hnl.read (.shrLoan rfl rfl (.base rfl rfl))) _ _ _ hwf.2) (hguard rfl)
      | false =>
          /- `toBC`'s hidden-SL case: the loan vanishes from the BC view, so
             forgetting the value is forgetting its payload. -/
          simp only [Value.toBC]
          exact ih (hnl.read (.shrLoan rfl rfl (.base rfl rfl))) _ _ _ hwf.2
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
      intro Γ Α inside v current res vis ℓ α₀ β₀ α β p τ_c f ts H hv _ hHl hpre ht hf hfuture ih hnl
        Γw Αwf allowDead hwf
      subst v
      cases res with
      | true =>
          simp only [Value.toBC]
          have hnlc := hnl.read (.resLoan rfl rfl (.base rfl rfl))
          have hH := Finset.subset_empty.mp (hHl.trans hnlc.hiddenLists_eq.subset)
          exact .resLoan rfl (.mutBorrow rfl
            (killStep_toBC hH (by rw [← LftCtx.toLftCtx_kill]; exact hpre)
              (by rw [← LftCtx.toLftCtx_kill]; exact ht))
            (forget_extendC_toBC hH (ih hnlc _ _ _ hwf.2.2.2.1)))
            hfuture
      | false =>
          cases vis with
          | true => simpa only [Value.toBC] using hfuture
          | false => simpa only [Value.toBC] using bcForgettable_mutLoan_inv hfuture
  case resBorrow =>
      intro Γ Α inside res v ℓ α₀ α β₀ β p f₀ f ts hv hbc hnl Γw Αwf allowDead hwf
      subst v
      cases res with
      | false => simpa only [Value.toBC] using hbc
      | true =>
          simp only [Value.toBC]
          exact .resBorrow (α := some α) rfl hbc
  case activatedResLoan =>
      intros
      subst_vars
      rename_i hbc hi ih Γw Αwf allowDead hnl hwf
      simpa only [Value.toBC] using hbc
  case activatedResBorrow =>
      intros
      subst_vars
      rename_i hbc hi ih Γw Αwf allowDead hnl hwf
      simpa only [Value.toBC] using hbc
  case cyclicResLoan =>
      intro Γ Α inside v current vis ℓ _ β₀ β f ts hv hbc hnl Γw Αwf allowDead hwf
      subst v
      cases vis with
      | true => simpa only [Value.toBC] using hbc
      | false => simpa only [Value.toBC] using bcForgettable_mutLoan_inv (β := some _) hbc
  case cyclicResBorrow =>
      intros
      subst_vars
      rename_i hbc Γw Αwf allowDead hnl hwf
      simpa only [Value.toBC] using hbc
  case box =>
      intros
      subst_vars
      rename_i hinner ih Γw Αwf allowDead hnl hwf
      simp only [Value.toBC]
      exact .box rfl (ih (hnl.read (.derefBox rfl rfl (.base rfl rfl))) _ _ _ hwf)
  case bot =>
      intros
      subst_vars
      simp only [Value.toBC]
      exact .bot rfl
  case adt =>
      intros
      rename_i inside v T T_d n cons αs τs vs ηs τ_h_0?
        hv hd hshape hlenτ hm hlenvs hclause hfields ih hnl Γw Αwf allowDead hwf
      subst hv
      -- the value names its constructor, so it converts to `BC.Value.cons`
      -- exactly when it is seen as a constructor application
      cases hc : cons with
      | true =>
          subst hc
          simp only [Value.toBC]
          exact .cons rfl hd hlenτ hm (by simpa using hlenvs) (fun k hk => by
            simpa only [List.getElem_map] using
              ih k (by simpa using hk)
                (hnl.read (.fieldAdt rfl (List.getElem?_eq_getElem (by simpa using hk)) rfl
                  (.base rfl rfl)))
                _ _ _ (Values.WellFormed.get hwf.1 k (by simpa using hk)))
      | false =>
          subst hc
          -- a folded ADT converts to `BC.Value.adt` and `LLBCα.Forgettable-Adt`
          -- carries the BC judgement for exactly that type
          obtain ⟨lfts, hsome, _, hbc⟩ := hclause rfl
          subst αs
          simpa only [Value.toBC, coeLft_eq_map] using hbc

/-- For a consistent source, annotated forgettability implies BC-image
    forgettability; see `Forgettable.toBC_of_noHiddenLists` for the case without
    hidden lists. -/
theorem Forgettable.toBC {Δ : TyVarCtx}
    {Γ Γw : LftCtx} {Α Αwf : BC.LftSet}
    {inside allowDead : Bool} {v : Value}
    (hforget : Forgettable D Δ Γ Α inside v)
    (hwf : v.WellFormed D Δ Γw Αwf allowDead) :
    BC.Forgettable D Δ.toBC Γ Α inside v.toBC := by
  by_cases hnl : v.NoHiddenLists
  · exact hforget.toBC_of_noHiddenLists hwf hnl
  · -- TODO(selfref): O6 with hidden lists, Forgettable-MutableBorrow / -ReservedLoan may fold forgotten applications with their lists (hide-only kill-step in `⟨kill(Γ, β^?), lists(v_c), ∅, ∅⟩`) and assume `β^? ≤ η` for `η ∈ lists(v_c)`; plain BC forgettability cannot fold an existential constructor and lacks these constraints, so the conclusion should be BC `ExtForgettable` (report-proof-w3a-o7.md §3, F1).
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
    {Γ : BC.LftCtx} {Α : BC.LftSet} {α : Option Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value} (hD : D.WellFormed) (hf : τ_f.WellFormed D Δ)
    (hτs : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (h : BC.Forgettable D Δ Γ Α false
      (.mutLoan (α >>= fun a => pure (BC.LftVar.free a)) (latestFuture τ_f τs))) :
    BC.LftDead Γ α ∧ BC.Forgettable D Δ Γ Α false (latestFuture τ_f τs) := by
  have hh := h.forgetHead hD (BC.Value.WellFormed.mutLoan_iff.mpr
    ⟨latestFuture_bcWellFormed hf hτs, lftVar_LC_bind _ _⟩)
  simp only [BC.ForgetHead, BC.LftVar.toFree?_bind_free, Bool.false_eq_true, false_or] at hh
  exact ⟨hh.1, hh.2.1⟩

/-- `bcForgettable_mutLoanLatest_inv` at any position: the view is forgettable
    (Subtype-MutableLoan-Same) and the lifetime is dead outside an indirection. -/
theorem bcForgettable_mutLoanLatest_inside_inv {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool} {α : Option Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value} (hD : D.WellFormed) (hf : τ_f.WellFormed D Δ)
    (hτs : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (h : BC.Forgettable D Δ Γ Α inside
      (.mutLoan (α >>= fun a => pure (BC.LftVar.free a)) (latestFuture τ_f τs))) :
    BC.Forgettable D Δ Γ Α inside (latestFuture τ_f τs) ∧
      (inside = true ∨ BC.LftDead Γ α) := by
  refine ⟨.subtype (.mutLoanSame rfl rfl (.refl rfl)) h, ?_⟩
  cases inside with
  | true => exact Or.inl rfl
  | false => exact Or.inr (bcForgettable_mutLoanLatest_inv hD hf hτs h).1

theorem Forgettable.of_toBC {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {inside : Bool} {allowDead : Bool}
    {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α allowDead)
    {Γv : BC.LftCtx} (hval : v.AllValidLifetimes Γv)
    (hto : v.toBC = τ)
    (hforget : BC.Forgettable D Δ.toBC Γ Α inside τ) :
    Forgettable D Δ Γ Α inside v := by
  exact transportForgettableBackward hD hwf hval hto hforget

/-- At `inside = true` the forgettability index is inert, so the value may be
    well formed at any index `Α'`. -/
theorem Forgettable.of_toBC_inside {Δ : TyVarCtx}
    {Γ : LftCtx} {Α Α' : BC.LftSet} {allowDead : Bool}
    {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α' allowDead)
    {Γv : BC.LftCtx} (hval : v.AllValidLifetimes Γv)
    (hto : v.toBC = τ)
    (hforget : BC.Forgettable D Δ.toBC Γ Α true τ) :
    Forgettable D Δ Γ Α true v :=
  (transportForgettableBackward hD hwf hval hto
    hforget.change_alpha_inside).change_alpha_inside


end BorrowCheck.LLBCA

end
