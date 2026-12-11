module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ImageInv
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SpineImage
public import BorrowCheck.LLBCA.Proofs.Typing.TransportForgettableBackward
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.HeaderNorm

/-!
# Demoting a reserved loan with a current (R27.14, D1/D2)

* **D2, `BC.SubtypeTF.resLoan_future_inv`**: a trans-free derivation from the BC view
  `RL(α, τ_p, τ_c, β, τ_f)` of a reserved loan with a current reaches, through the target's loan
  wrappers, either Subtype-ReservedLoan-Left (with its intermediate `e` and its loan-future
  subderivation `mut_loan β τ_f ≤ i`), or a reserved-loan type (refl / Subtype-ReservedLoan, the
  "RL-RL" case), or a `⊥`. The RL-RL case is not vacuous: a reborrow's promise can record the
  reserved-loan type (crate `W1PCrateRR`, `reports/bc3-w1-p1-callerks.md` Checkpoint 10), so the
  `Value.NoResLoanWrap` lemmas below are partial.
* **`BC.SubtypeTF.demote_leaf`**: when no reserved-loan type is on the target's wrapper chain, the
  demoted view `mut_loan β τ_f` is below the same target.
* **D1, `Value.demote_of_fieldTyping`**: from the RL's own Subtype-ReservedLoan-Left data at index
  `∅`, the LLBCα Subtype-ReservedLoan step to `res′ = false`, `α′ = ∅` is derivable, and its
  `res = false` WF premises hold.
* After the demotion the node blocks pinnability and leaves loan spines.

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- **D2: the inversion at a reserved loan with a current.** -/
theorem SubtypeTF.resLoan_future_inv {D : DeclCtx} {Δ : TyVarCtx} {Θ₀ : LftCtx}
    {α β : Option Lifetime} {τ_p τ_c τ_f : Ty} :
    ∀ (m : Nat) (Γ : LftCtx) (Α : LftSet) (t : Ty), sizeOf t < m → CtxBelow Θ₀ Γ →
      SubtypeTF D Δ Γ Α (.resLoan α τ_p τ_c β τ_f) t →
      ∃ (Γ' : LftCtx) (Α' : LftSet) (i : Ty), CtxBelow Θ₀ Γ' ∧ Ty.LoanWrap t i ∧
        ((∃ e, Subtype D Δ Γ' (LftSet.filterLe Γ' α Α') τ_c e ∧ Compat D τ_c e ∧
            Forgettable D Δ Γ' ∅ false (.mutBorrow none τ_p e) ∧
            SubtypeTF D Δ Γ' Α' (.mutLoan β τ_f) i) ∨
          (∃ α' τ'_p τ'_c β' τ'_f, i = .resLoan α' τ'_p τ'_c β' τ'_f) ∨
          (∃ τ_b, i = .bot τ_b) ∨
          (∃ (β' : Option Lifetime) (p' c' : Ty), i = .mutBorrow β' p' c' ∧ LftDead Γ' β') ∨
          ∃ (β' : Option Lifetime) (τ' : Ty), i = .shrBorrow β' τ' ∧ LftDead Γ' β') := by
  intro m
  induction m with
  | zero => intro _ _ _ hlt; omega
  | succ m ih =>
    intro Γ Α t hlt hΓ h
    cases h with
    | refl he =>
        subst he
        exact ⟨Γ, Α, _, hΓ, .self, .inr (.inl ⟨_, _, _, _, _, rfl⟩)⟩
    | resLoan h0 h1 hge hle hp hc hf hw =>
        subst h1
        exact ⟨Γ, Α, _, hΓ, .self, .inr (.inl ⟨_, _, _, _, _, rfl⟩)⟩
    | resLoanLeft h0 hc₁ hc₂ hsub hce hforg hml hwp =>
        simp only [Ty.resLoan.injEq] at h0
        obtain ⟨e0, rfl, rfl, e1, rfl⟩ := h0
        have e0' := congrArg LftVar.toFree? e0
        have e1' := congrArg LftVar.toFree? e1
        simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e0' e1'
        subst e0' e1'
        exact ⟨Γ, Α, _, hΓ, .self, .inl ⟨_, hsub, hce, hforg, hml⟩⟩
    | mutLoanRightForget h0 h1 hsub hf =>
        subst h1
        obtain ⟨Γ', Α', i, hΓ', hw, hi⟩ := ih _ Α _
          (by simp only [Ty.mutLoan.sizeOf_spec] at hlt; omega) (hΓ.kill _) (h0 ▸ hsub)
        exact ⟨Γ', Α', i, hΓ', .mutLoan hw, hi⟩
    | mutLoanRight h0 h1 hsub =>
        subst h1
        obtain ⟨Γ', Α', i, hΓ', hw, hi⟩ := ih _ Α _
          (by simp only [Ty.mutLoan.sizeOf_spec] at hlt; omega) hΓ (h0 ▸ hsub)
        exact ⟨Γ', Α', i, hΓ', .mutLoan hw, hi⟩
    | shrLoanRight h0 h1 hsub =>
        subst h1
        obtain ⟨Γ', Α', i, hΓ', hw, hi⟩ := ih _ _ _
          (by simp only [Ty.shrLoan.sizeOf_spec] at hlt; omega) hΓ (h0 ▸ hsub)
        exact ⟨Γ', Α', i, hΓ', .shrLoan hw, hi⟩
    | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
        rename_i α' _ _ _ _
        subst h1
        obtain ⟨Γ', Α', i, hΓ', hw, hi⟩ := ih _ Α _
          (by
            simp only [Ty.resLoan.sizeOf_spec, Ty.mutLoan.sizeOf_spec] at hlt ⊢
            have := sizeOf_optLftVar_pos (α' : Option LftVar)
            omega) hΓ hsub
        exact ⟨Γ', Α', i, hΓ', .resLoan hw, hi⟩
    | resBorrowRight h1 hsub hw₁ =>
        rename_i α' _ _ _
        subst h1
        obtain ⟨Γ', Α', i, hΓ', hw, hi⟩ := ih _ Α _
          (by
            simp only [Ty.resBorrow.sizeOf_spec, Ty.mutBorrow.sizeOf_spec] at hlt ⊢
            have := sizeOf_optLftVar_pos (α' : Option LftVar)
            omega) hΓ hsub
        exact ⟨Γ', Α', i, hΓ', .resBorrow hw, hi⟩
    | bot h0 h1 hf hc hw =>
        subst h1
        exact ⟨Γ, Α, _, hΓ, .self, .inr (.inr (.inl ⟨_, rfl⟩))⟩
    | mutBorrowDeadRight h1 hd =>
        subst h1
        exact ⟨Γ, Α, _, hΓ, .self, .inr (.inr (.inr (.inl ⟨_, _, _, rfl, hd⟩)))⟩
    | shrBorrowDeadRight h1 hd =>
        subst h1
        exact ⟨Γ, Α, _, hΓ, .self, .inr (.inr (.inr (.inr ⟨_, _, rfl, hd⟩)))⟩
    | _ => simp only [reduceCtorEq] at *

/-- No reserved-loan type on the target's wrapper chain. This excludes the RL-RL case of D2, which
    does occur (`W1PCrateRR`), so lemmas assuming it are partial. -/
def Ty.NoResLoanWrap (t : Ty) : Prop :=
  ∀ i, Ty.LoanWrap t i → ∀ α' τ'_p τ'_c β' τ'_f, i ≠ .resLoan α' τ'_p τ'_c β' τ'_f

theorem Ty.NoResLoanWrap.mutLoan {α : Option LftVar} {t : Ty}
    (h : Ty.NoResLoanWrap (.mutLoan α t)) : Ty.NoResLoanWrap t :=
  fun i hw => h i (.mutLoan hw)

theorem Ty.NoResLoanWrap.shrLoan {α : Option LftVar} {t : Ty}
    (h : Ty.NoResLoanWrap (.shrLoan α t)) : Ty.NoResLoanWrap t :=
  fun i hw => h i (.shrLoan hw)

theorem Ty.NoResLoanWrap.resBorrow {α β : Option LftVar} {τ_p τ_f : Ty}
    (h : Ty.NoResLoanWrap (.resBorrow α τ_p β τ_f)) :
    Ty.NoResLoanWrap (.mutBorrow β τ_f τ_p) :=
  fun i hw => h i (.resBorrow hw)

/-- **D2, the crossed-form transfer at the node**: a derivation from the reserved loan's view to a
    target with no reserved-loan type on its wrapper chain gives one from the demoted view
    `mut_loan β τ_f`. -/
theorem SubtypeTF.demote_leaf {D : DeclCtx} {Δ : TyVarCtx} {α β : Option Lifetime}
    {τ_p τ_c τ_f : Ty} (hD : D.WellFormed)
    (hwf : (Ty.resLoan α τ_p τ_c β τ_f).WellFormed D Δ) :
    ∀ (m : Nat) (Γ : LftCtx) (Α : LftSet) (t : Ty), sizeOf t < m → Ty.NoResLoanWrap t →
      SubtypeTF D Δ Γ Α (.resLoan α τ_p τ_c β τ_f) t → SubtypeTF D Δ Γ Α (.mutLoan β τ_f) t := by
  obtain ⟨hpc, hpf, -, -, -⟩ := Ty.WellFormed.resLoan_iff.mp hwf
  have hcf : Compat D τ_c τ_f := .trans (.symm hpc) hpf
  intro m
  induction m with
  | zero => intro _ _ _ hlt; omega
  | succ m ih =>
    intro Γ Α t hlt hno h
    cases h with
    | refl he =>
        exact absurd he.symm (hno _ .self _ _ _ _ _)
    | resLoan h0 h1 hge hle hp hc hf hw =>
        exact absurd h1 (hno _ .self _ _ _ _ _)
    | resLoanLeft h0 hc₁ hc₂ hsub hce hforg hml hwp =>
        simp only [Ty.resLoan.injEq] at h0
        obtain ⟨-, rfl, rfl, e1, rfl⟩ := h0
        have e1' := congrArg LftVar.toFree? e1
        simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e1'
        subst e1'
        exact hml
    | mutLoanRightForget h0 h1 hsub hf =>
        subst h0 h1
        have hh := hf.forgetHead hD hwf
        simp only [ForgetHead, LftVar.toFree?_bind_free] at hh
        obtain ⟨-, -, hff, -⟩ := hh
        exact .mutLoanRightForget rfl rfl
          (ih _ _ _ (by simp only [Ty.mutLoan.sizeOf_spec] at hlt; omega) hno.mutLoan hsub)
          (.mutLoan rfl hff (.inl rfl))
    | mutLoanRight h0 h1 hsub =>
        subst h0 h1
        exact .mutLoanRight rfl rfl
          (ih _ _ _ (by simp only [Ty.mutLoan.sizeOf_spec] at hlt; omega) hno.mutLoan hsub)
    | shrLoanRight h0 h1 hsub =>
        subst h0 h1
        exact .shrLoanRight rfl rfl
          (ih _ _ _ (by simp only [Ty.shrLoan.sizeOf_spec] at hlt; omega) hno.shrLoan hsub)
    | resLoanRight h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
        exact absurd h1 (hno _ .self _ _ _ _ _)
    | resBorrowRight h1 hsub hw₁ =>
        rename_i α' _ _ _
        subst h1
        exact .resBorrowRight rfl
          (ih _ _ _ (by
            simp only [Ty.resBorrow.sizeOf_spec, Ty.mutBorrow.sizeOf_spec] at hlt ⊢
            have := sizeOf_optLftVar_pos (α' : Option LftVar)
            omega) hno.resBorrow hsub) hw₁
    | bot h0 h1 hf hc hw =>
        subst h0 h1
        have hh := hf.forgetHead hD hwf
        simp only [ForgetHead, LftVar.toFree?_bind_free] at hh
        obtain ⟨-, hcond, hff, -⟩ := hh
        refine .bot rfl rfl (.mutLoan rfl hff hcond) ?_ hw
        have hbc : Compat D _ τ_c := .trans hc (.resLoan (τ := τ_c) rfl hpc hcf (.reflOld rfl))
        exact .trans (.trans hbc hcf) (.symm (.mutLoan rfl (.reflOld rfl)))
    | mutBorrowDeadRight h1 hd hf hpc' hc =>
        have hh := hf.forgetHead hD hwf
        simp only [ForgetHead, LftVar.toFree?_bind_free] at hh
        obtain ⟨-, hcond, hff, -⟩ := hh
        have hbc : Compat D τ_c _ :=
          .trans (.symm (.resLoan (τ := τ_c) rfl hpc hcf (.reflOld rfl))) hc
        exact .mutBorrowDeadRight h1 hd (.mutLoan rfl hff hcond) hpc'
          (.trans (.mutLoan rfl (.reflOld rfl)) (.trans (.symm hcf) hbc))
    | shrBorrowDeadRight h1 hd hf hc =>
        have hh := hf.forgetHead hD hwf
        simp only [ForgetHead, LftVar.toFree?_bind_free] at hh
        obtain ⟨-, hcond, hff, -⟩ := hh
        have hbc : Compat D τ_c _ :=
          .trans (.symm (.resLoan (τ := τ_c) rfl hpc hcf (.reflOld rfl))) hc
        exact .shrBorrowDeadRight h1 hd (.mutLoan rfl hff hcond)
          (.trans (.mutLoan rfl (.reflOld rfl)) (.trans (.symm hcf) hbc))
    | _ => simp only [reduceCtorEq] at *

/-- The image condition of a demotion: no reserved-loan type on the target's image. -/
abbrev DemoteImgOK (D : DeclCtx) (α β : Option Lifetime) (τ_p τ_c τ_f : Ty) :
    Ty → Ty → Ty → Prop :=
  ImgOK D (fun _ => False) (.resLoan α τ_p τ_c β τ_f) (.mutLoan β τ_f) Ty.NoResLoanWrap

/-- **D2 along a spine path**: a derivation from a value containing the reserved loan's view at a
    spine path gives one from the demoted value, when the target has no reserved-loan type on the
    image (`DemoteImgOK`). For fold field re-checks this holds when the type arguments carry no
    reserved-loan type; it can fail for promises chosen by Rv-MutableBorrow (`W1PCrateRR`). -/
theorem SubtypeTF.demotePath {D : DeclCtx} {Δ : TyVarCtx} {Θ₀ : LftCtx} (hD : D.WellFormed)
    {α β : Option Lifetime} {τ_p τ_c τ_f : Ty} {σ σ' : Ty}
    (hp : Ty.SpinePath (fun σ σ' p => DemoteImgOK D α β τ_p τ_c τ_f σ σ' p) (fun _ => ¬ False)
      (fun _ _ _ => False) (.resLoan α τ_p τ_c β τ_f) (.mutLoan β τ_f) σ σ')
    (hwf : σ.WellFormed D Δ) {Θ : LftCtx} {Α : LftSet} {τ : Ty} (hΘ : CtxBelow Θ₀ Θ)
    (hτ : σ ≠ σ' → DemoteImgOK D α β τ_p τ_c τ_f σ σ' τ) (h : SubtypeTF D Δ Θ Α σ τ) :
    SubtypeTF D Δ Θ Α σ' τ := by
  by_cases hσ : σ = σ'
  · exact hσ ▸ h
  have hwu := hp.wf_leaf hσ hwf
  have hBad : BadUp Θ₀ (fun _ => False) := ⟨id, fun _ _ _ h _ => h⟩
  have hne : Ty.resLoan α τ_p τ_c β τ_f ≠ Ty.mutLoan β τ_f := fun he => by cases he
  have hTg : SpineTgt D (fun _ => False) (DemoteImgOK D α β τ_p τ_c τ_f) := ImgOK.spineTgt
  obtain ⟨hpc, hpf, -, -, -⟩ := Ty.WellFormed.resLoan_iff.mp hwu
  have hcf : Compat D τ_c τ_f := .trans (.symm hpc) hpf
  have hcu : Compat D (.resLoan α τ_p τ_c β τ_f) (.mutLoan β τ_f) :=
    .resLoan rfl hpc hcf (.trans hcf (.symm (.mutLoan rfl (.reflOld rfl))))
  have hR : (∀ Θ', CtxBelow Θ₀ Θ' → DemoteImgOK D α β τ_p τ_c τ_f (.resLoan α τ_p τ_c β τ_f)
      (.mutLoan β τ_f) (.resLoan α τ_p τ_c β τ_f) → ∀ Α',
        SubtypeTF D Δ Θ' Α' (.mutLoan β τ_f) (.resLoan α τ_p τ_c β τ_f)) :=
    fun _ _ hu _ => absurd rfl (hu.leaf hne _ .self _ _ _ _ _)
  have hB : SpineRecB D Δ Θ₀ (fun _ => False) (.resLoan α τ_p τ_c β τ_f) (.mutLoan β τ_f) := by
    intro Θ' Α' inside _ _ hf
    have hh := hf.forgetHead hD hwu
    simp only [ForgetHead, LftVar.toFree?_bind_free] at hh
    obtain ⟨-, hcond, hff, -⟩ := hh
    exact .mutLoan rfl hff hcond
  exact SubtypeTF.spinePathT hD hBad hTg hcu hR hB
    (fun Θ' Α' τ' _ _ _ hne' hτ' h' =>
      SubtypeTF.demote_leaf hD hwu (sizeOf τ' + 1) Θ' Α' τ' (Nat.lt_succ_self _)
        (hτ'.leaf hne') h')
    (fun _ _ _ (h : False) => h.elim) hp hwf hΘ (fun _ _ h => h) hτ h

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- **D1: the demotion step at a reserved loan with a current.** From the RL's own
    Subtype-ReservedLoan-Left data at index `∅` in `Γ` (`σ ≤ e`, `Forgettable(&∅ mut (τ_p | e))`),
    the LLBCα Subtype-ReservedLoan to `res′ = false`, `α′ = ∅`, `vis′ = true` is derivable, with
    its `res = false` WF premises `σ ≤ τ_p` (BC) and `Forgettable ∅ true v_c` (LLBCα). -/
theorem Value.demote_of_fieldTyping {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value} {vis : Bool}
    {ad : Bool} (hwfc : v_c.WellFormed D Δ Γ ∅ ad) {Γv : LftCtx} (hval : v_c.AllValidLifetimes Γv)
    (hHL : v_c.HiddenLive Γ) (hanc : v_c.AnchorsDead Γ)
    (hseq : subtypeSequence D Δ Γ Α τ_f τs) (hwp : τ_p.WellFormed D Δ.toBC)
    {e : BC.Ty} (hsub : BC.Subtype D Δ.toBC Γ ∅ v_c.toBC e) (hce : BC.Compat D v_c.toBC e)
    (hpc : BC.Compat D τ_p v_c.toBC)
    (hforg : BC.Forgettable D Δ.toBC Γ ∅ false (.mutBorrow none τ_p e)) :
    Subtype D Δ Γ Α Λ (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs)
        (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs) ∧
      BC.Subtype D Δ.toBC Γ ∅ v_c.toBC τ_p ∧ Forgettable D Δ Γ ∅ true v_c := by
  have hpe : BC.Compat D τ_p e := .trans hpc hce
  have hwm : (BC.Ty.mutBorrow none τ_p e).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hpe, hwp, hpe.wf_fwd hD hwp, by simp [BC.LftVar.ClosedIn]⟩
  obtain ⟨hep, hfe⟩ := BC.Forgettable.mutBorrow_inv (β := none) hD hwm hforg
  have hcp : BC.Subtype D Δ.toBC Γ ∅ v_c.toBC τ_p := hsub.trans hep
  have hfc : BC.Forgettable D Δ.toBC Γ ∅ true v_c.toBC := BC.Forgettable.of_subtype hsub hfe
  have hfl : Forgettable D Δ Γ ∅ true v_c :=
    transportForgettableBackward hD hwfc hval rfl hfc hHL hanc
  refine ⟨.resLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl) (.reflOld rfl) (.refl rfl) (List.prefix_refl _)
    hseq (fun _ => (.emptyDead rfl)) (fun _ => hfl) (fun _ => hcp) (fun h => by cases h), hcp, hfl⟩

/-- After the demotion the node blocks pinnability. -/
theorem Value.pinBlocks_resLoan_false {H : Lifetime → Prop} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value} {vis : Bool} :
    (Value.resLoan false ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).PinBlocks H := by
  simp [Value.PinBlocks]

/-- After the demotion no loan spine crosses the node. -/
theorem Value.not_loanSpineAlong_resLoan_false {act : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value} {vis : Bool}
    {e : PathElem} {P : PathElems} :
    ¬ (Value.resLoan false ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).LoanSpineAlong act (e :: P) := by
  simp [Value.LoanSpineAlong]

/-- The demoted node's BC view is the reserved loan's future. -/
theorem Value.toBC_resLoan_demoted {ℓ : LoanId} {α₀ β₀ : Lifetime} {α : Option Lifetime}
    {β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value} :
    (Value.resLoan false ℓ α₀ α τ_p v_c true β₀ β τ_f τs).toBC =
      .mutLoan β (latestFuture τ_f τs) := by
  simp [Value.toBC]

/-- **A write below a header barrier keeps the BC view of the root** (a demoted node inside a
    folded value or an activated content is invisible). -/
theorem Write.toBC_below_barrier {root out K new : Value} {Q P : PathElems} {e₀ : PathElem}
    (hK : Read root Q K) (hKb : K.HeaderBarrier) (hw : Write root (Q ++ e₀ :: P) new out) :
    out.toBC = root.toBC := by
  obtain ⟨K₀, K₀', hrK, hwK, hwo⟩ := Write.split hw
  cases Read.det hrK hK
  obtain ⟨-, K₁', -, -, hwK₁⟩ := Write.split (π₀ := [e₀]) (π₁ := P) hwK
  exact Write.toBC_congr hwo hrK (Write.toBC_container hKb.1 hwK₁)

end BorrowCheck.LLBCA

end
