module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ActBotRows382
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidDropPassA379

@[expose] public section

/-! # V1-R4: the nested activated node of the descent, dispatched (round m382B)

Proof-only. Round m379B's descent at an activated site (`Env.actDropStep_m379B`) asks, at a node
`M` of the content's path that is itself an activated node (the hook `hact`), for a strict step
of V1's order. Here the trans-free rule relating `M`'s view (its header `res_loan(α, τ_p, τ_c, β,
τ_f)` / `res_borrow(α, τ_p, β, τ_f)`) to the descent's target is dispatched:

* Subtype-Refl: impossible (the target would reflect the subject);
* Subtype-Bot: the descent's `⊥` row at `M` (the hook `bot`);
* Subtype-MutableBorrow / -SharedBorrow-Dead-Right: the Dead-Right mode at `M` itself (round
  m379B's `Env.ActDrActRow_m379B`);
* Subtype-MutableLoan-RightForget: WRAP-V at `M` (the hook `wrap`);
* the target peels (-MutableLoan-Right, -SharedLoan-Right, -ReservedLoan-Right,
  -ReservedBorrow-Right): the descent's induction hypothesis at a smaller target;
* every rule whose source is another head: impossible;
* left open (`Env.ActNodeOpen_m382B`): the two congruences Subtype-ReservedLoan /
  -ReservedBorrow (G1b-INT proper) and the two focused activations Subtype-ReservedLoan-Left /
  -ReservedBorrow-Left.

`Env.actDropStep_m382B` is round m379B's `Env.actDropStep_m379B` with the open shapes narrowed
(`Env.ActBotStopOpen_m382B`, `Env.ActDrArlOpen_m382B`, `Env.ActNodeOpen_m382B`). -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-- The view of an activated node is a reserved-loan or a reserved-borrow type. -/
theorem Value.IsActNode_m379B.view_m382B {M : Value} (hM : M.IsActNode_m379B) {X : BC.Ty}
    (h0 : M.toBC = X)
    (h1 : ∀ (α : Option BC.LftVar) (τp τc : BC.Ty) (β : Option BC.LftVar) (τf : BC.Ty),
      X ≠ .resLoan α τp τc β τf)
    (h2 : ∀ (α : Option BC.LftVar) (τp : BC.Ty) (β : Option BC.LftVar) (τf : BC.Ty),
      X ≠ .resBorrow α τp β τf) : False := by
  cases M with
  | activatedResLoan α τp τc β τf w =>
      simp only [Value.toBC] at h0
      exact h1 _ _ _ _ _ h0.symm
  | activatedResBorrow α τp β τf w =>
      simp only [Value.toBC] at h0
      exact h2 _ _ _ _ h0.symm
  | lit | var | tuple | variants | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | virtualMutLoan | cyclicResBorrow | resLoan | cyclicResLoan | box | adt | bot | fnPtr
  | ifThenElse => exact hM.elim

/-- An activated node holds no live reservation (`Value.HoldsLiveRes` does not look into an
    activated node). -/
theorem Value.IsActNode_m379B.not_holds_m382B {M : Value} (hM : M.IsActNode_m379B) :
    ¬ M.HoldsLiveRes := by
  cases M with
  | activatedResLoan | activatedResBorrow => simp [Value.HoldsLiveRes]
  | lit | var | tuple | variants | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | virtualMutLoan | cyclicResBorrow | resLoan | cyclicResLoan | box | adt | bot | fnPtr
  | ifThenElse => exact hM.elim

/-- Proof-only (round m389B): **the congruence roots of a focused activation at an ARL** — the
    continuation `mut_loan β τ_f ≤ t` of Subtype-ReservedLoan-Left is Subtype-Refl,
    Subtype-MutableLoan or Subtype-MutableLoan-Dead-Left at its root. Every other root is rerouted
    by the dispatch to the same rule at the node (`Env.leftRerouteL_m389B`). -/
def Env.LeftRootL_m389B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (Αn : BC.LftSet)
    (β : Option Lifetime) (τf t : BC.Ty) : Prop :=
  t = .mutLoan (BC.LftVar.ofOpt β) τf ∨
    (∃ (β' : Option Lifetime) (t' : BC.Ty), t = .mutLoan (BC.LftVar.ofOpt β') t' ∧
      BC.LftLe Γ β β' ∧ BC.SubtypeTF D Δ Γ Αn τf t') ∨
    (BC.LftDead Γ β ∧ BC.SubtypeTF D Δ Γ Αn τf t)

/-- Proof-only (round m389B): **the congruence roots of a focused activation at an ARB** — the
    continuation `&β mut (τ_f | τ_p) ≤ t` of Subtype-ReservedBorrow-Left is Subtype-Refl or
    Subtype-MutableBorrow at its root (every other root is rerouted, `Env.leftRerouteB_m389B`). -/
def Env.LeftRootB_m389B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (Αn : BC.LftSet)
    (β : Option Lifetime) (τf τp t : BC.Ty) : Prop :=
  t = .mutBorrow (BC.LftVar.ofOpt β) τf τp ∨
    ∃ (β' : Option Lifetime) (τ'f τ'c : BC.Ty), t = .mutBorrow (BC.LftVar.ofOpt β') τ'f τ'c ∧
      BC.LftGe Γ β β' ∧ BC.SubtypeTF D Δ Γ ∅ τ'f τf ∧
      BC.SubtypeTF D Δ Γ (BC.LftSet.filterLe Γ β Αn) τp τ'c ∧ τ'f.WellFormed D Δ

/-- Proof-only (round m382B): **the open rules at a nested activated node** of the descent at the
    site `S` (a state at the node `M`): `M` is an activated reserved loan related to the target by
    Subtype-ReservedLoan (G1b-INT) or Subtype-ReservedLoan-Left (focused activation), or an
    activated reserved borrow related by Subtype-ReservedBorrow (G1b-INT's ARB twin) or
    Subtype-ReservedBorrow-Left. Each is given the descent's induction hypotheses. -/
def Env.ActNodeOpen_m382B (G : Prop) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (i : Nat) (S : Env.DSite_m379B D Δ Ω i) (P : PathElems) (a : Lifetime) (u : Value)
    (b : Bool := false) : Prop :=
  ∀ (R : PathElems) (R' : BC.PathElems) (M : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescIHLtG_m379B b false G D Δ Γ Ω i S P a u Rrest →
    (∀ t', sizeOf t' < sizeOf t → Env.DescIHG_m379B b false G D Δ Γ Ω i S P a u Rrest t') →
    Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' M Rrest π t Αn Γw →
    ((∃ (α : Option Lifetime) (τp τc : BC.Ty) (β : Option Lifetime) (τf : BC.Ty) (w : Value),
        M = .activatedResLoan α τp τc β τf w ∧
        ((∃ (α' β' : Option Lifetime) (τ'p τ'c τ'f : BC.Ty),
            t = .resLoan α' τ'p τ'c β' τ'f ∧ BC.LftGe (Env.hctx Γ Ω) α α' ∧
            BC.LftLe (Env.hctx Γ Ω) β β' ∧ BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ τ'p τp ∧
            BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn) τc τ'c ∧
            BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn τf τ'f ∧ τ'p.WellFormed D Δ.toBC) ∨
          (∃ e : BC.Ty, BC.Compat D τp τc ∧ BC.Compat D τc τf ∧
            BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn) τc e ∧
            BC.Compat D τc e ∧
            BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τp e) ∧
            BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (.mutLoan (BC.LftVar.ofOpt β) τf) t ∧
            τp.WellFormed D Δ.toBC ∧ Env.LeftRootL_m389B D Δ.toBC (Env.hctx Γ Ω) Αn β τf t))) ∨
      (∃ (α : Option Lifetime) (τp : BC.Ty) (β : Option Lifetime) (τf : BC.Ty) (w : Value),
        M = .activatedResBorrow α τp β τf w ∧
        ((∃ (α' β' : Option Lifetime) (τ'p τ'f : BC.Ty),
            t = .resBorrow α' τ'p β' τ'f ∧ BC.LftLe (Env.hctx Γ Ω) α α' ∧
            BC.LftGe (Env.hctx Γ Ω) β β' ∧
            BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) β Αn) τp τ'p ∧
            BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ τ'f τf ∧ τ'f.WellFormed D Δ.toBC) ∨
          (BC.LftDead (Env.hctx Γ Ω) α ∧
            BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (.mutBorrow (BC.LftVar.ofOpt β) τf τp) t ∧
            Env.LeftRootB_m389B D Δ.toBC (Env.hctx Γ Ω) Αn β τf τp t)))) →
    G

/-! ## Rerouting a focused activation whose continuation is not a congruence (round m389B) -/

/-- Round m389B: Subtype-ReservedLoan-Left at an ARL header, rebuilt in a weaker context and at a
    larger index for another continuation. -/
theorem BC.resLoanLeftNode_m389B {Δ : BC.TyVarCtx} {Γ Γ' : BC.LftCtx} {Α Α' : BC.LftSet}
    {α β : Option Lifetime} {τp τc τf e X : BC.Ty} (hΓ : BC.Ctx.Le Γ Γ') (hΑ : Α ⊆ Α')
    (hpc : BC.Compat D τp τc) (hcf : BC.Compat D τc τf)
    (hce : BC.Subtype D Δ Γ (BC.LftSet.filterLe Γ α Α) τc e) (hce' : BC.Compat D τc e)
    (hF : BC.Forgettable D Δ Γ ∅ false (.mutBorrow none τp e))
    (hK : BC.SubtypeTF D Δ Γ' Α' (.mutLoan (BC.LftVar.ofOpt β) τf) X)
    (hwp : τp.WellFormed D Δ) :
    BC.SubtypeTF D Δ Γ' Α' (.resLoan (BC.LftVar.ofOpt α) τp τc (BC.LftVar.ofOpt β) τf) X :=
  .resLoanLeft (α := α) (β := β) (by simp only [BC.LftVar.monadLift_eq_ofOpt]) hpc hcf
    (BC.Subtype.retarget_alpha (hce.mono hΓ)
      (BC.AlphaRetarget.filterLe_ctxLe hΓ (BC.AlphaRetarget.of_subset hΑ)))
    hce' (hF.mono hΓ) (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hK) hwp

/-- Round m389B: an ARL header related by Subtype-ReservedLoan-Left is forgettable (at any flag)
    wherever its activated form is: its current is below the promise in `kill α` (`τ_c ≤ e` at
    `filterLe α`, whose members die with `α`; `e ≤ τ_p`) and forgettable inside. -/
theorem BC.resLoanLeftForget_m389B (hD : D.WellFormed) {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {ins : Bool} {α β : Option Lifetime} {τp τc τf e : BC.Ty}
    (hwp : τp.WellFormed D Δ) (hwc : τc.WellFormed D Δ) (hpc : BC.Compat D τp τc)
    (hce : BC.Subtype D Δ Γ (BC.LftSet.filterLe Γ α Α) τc e) (hce' : BC.Compat D τc e)
    (hF : BC.Forgettable D Δ Γ ∅ false (.mutBorrow none τp e))
    (hfl : BC.Forgettable D Δ Γ Α ins (.mutLoan (BC.LftVar.ofOpt β) τf)) :
    BC.Forgettable D Δ Γ Α ins (.resLoan (BC.LftVar.ofOpt α) τp τc (BC.LftVar.ofOpt β) τf) := by
  have hwe : e.WellFormed D Δ := BC.SubtypeM.wf_fwd hce hD hwc
  have hh := hF.forgetHead hD
    (BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hpc.trans hce', hwp, hwe, by simp [BC.LftVar.ClosedIn]⟩)
  simp only [BC.ForgetHead] at hh
  obtain ⟨hep, hfe⟩ := hh
  have hep' : BC.Subtype D Δ Γ ∅ e τp := hep
  have hcp : BC.Subtype D Δ (Γ.killOpt α) ∅ τc τp :=
    BC.SubtypeM.trans
      (BC.Subtype.retarget_alpha (hce.mono (BC.Ctx.Le.kill_self Γ α)) (fun x hx => by
        obtain ⟨-, hle, -⟩ := BC.LftSet.mem_filterLe.mp hx
        exact .inl ((BC.LftDead.killed Γ α).leDead (hle.kill_mono α))))
      (hep'.mono (BC.Ctx.Le.kill_self Γ α))
  have hfc : BC.Forgettable D Δ Γ (BC.LftSet.filterLe Γ α Α) true τc :=
    .subtype hce hfe.change_alpha_inside
  exact .resLoan (α := α) (β := β) (τ_p := τp) (τ_c := τc) (τ_f := τf)
    (by simp only [BC.LftVar.monadLift_eq_ofOpt]) (.mutBorrow (β := α) rfl hcp hfc) (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hfl)

/-- Round m389B: the view of an ARL is compatible with whatever its activated form is. -/
theorem BC.resLoanLeftCompat_m389B {α β : Option Lifetime} {τp τc τf X : BC.Ty}
    (hpc : BC.Compat D τp τc) (hcf : BC.Compat D τc τf)
    (h : BC.Compat D (.mutLoan (BC.LftVar.ofOpt β) τf) X) :
    BC.Compat D (.resLoan (BC.LftVar.ofOpt α) τp τc (BC.LftVar.ofOpt β) τf) X :=
  .resLoan (α := α) (β := β) (by simp only [BC.LftVar.monadLift_eq_ofOpt]) hpc hcf
    (hcf.trans ((BC.Compat.mutLoan (α := β) (by rw [BC.LftVar.monadLift_eq_ofOpt]) .refl).symm.trans
      h))

/-- **A focused activation at a nested ARL, rerouted** (round m389B): at a state of the descent at
    the node `M = ARL(α, τ_p, τ_c, β, τ_f, w)` related by Subtype-ReservedLoan-Left, a continuation
    `mut_loan β τ_f ≤ t` whose root is not a congruence is the same root rule at `M` itself:
    RightForget → WRAP-V at `M` (hook `wrap`), a target peel → the induction hypothesis at a smaller
    target, Subtype-Bot → the `⊥` row at `M`, a Dead-Right rule → the Dead-Right mode at `M`
    (`hdr`); the congruence roots go to `hO` (`Env.LeftRootL_m389B`). -/
theorem Env.leftRerouteL_m389B (hD : D.WellFormed) {b : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {S : Env.DSite_m379B D Δ Ω i} {P : PathElems} {a : Lifetime} {u : Value}
    (hk : Env.DescHooksG_m379B b false G D Δ Γ Ω i S P a u) (hun : u.LandNode_m62D a)
    {R : PathElems} {R' : BC.PathElems} {α β : Option Lifetime} {τp τc τf : BC.Ty} {w : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.DescIHG_m379B b false G D Δ Γ Ω i S P a u Rrest t')
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R'
      (.activatedResLoan α τp τc β τf w) Rrest π t Αn Γw)
    (hdr : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false
        (Value.activatedResLoan α τp τc β τf w).toBC →
      BC.Compat D (Value.activatedResLoan α τp τc β τf w).toBC t →
      (∀ T, BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false T → T.WellFormed D Δ.toBC →
        BC.Compat D T t → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn T t) → G)
    {e : BC.Ty} (hpc : BC.Compat D τp τc) (hcf : BC.Compat D τc τf)
    (hce : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn) τc e)
    (hce' : BC.Compat D τc e)
    (hF : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τp e))
    (hml : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (.mutLoan (BC.LftVar.ofOpt β) τf) t)
    (hwp : τp.WellFormed D Δ.toBC)
    (hO : Env.LeftRootL_m389B D Δ.toBC (Env.hctx Γ Ω) Αn β τf t → G) : G := by
  set Γh := Env.hctx Γ Ω
  have hvw : (Value.activatedResLoan α τp τc β τf w).toBC =
      .resLoan (BC.LftVar.ofOpt α) τp τc (BC.LftVar.ofOpt β) τf := by
    simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt]
  have hwM : (BC.Ty.resLoan (BC.LftVar.ofOpt α) τp τc (BC.LftVar.ofOpt β) τf).WellFormed D
      Δ.toBC := hvw ▸ (hst.1.read_toBC hst.2.1).wellFormed S.hfwf
  obtain ⟨-, -, -, hwc, -, -, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hwM
  have hnode : ∀ {Γ' : BC.LftCtx} {Α' : BC.LftSet} {X : BC.Ty}, BC.Ctx.Le Γh Γ' → Αn ⊆ Α' →
      BC.SubtypeTF D Δ.toBC Γ' Α' (.mutLoan (BC.LftVar.ofOpt β) τf) X →
      BC.SubtypeTF D Δ.toBC Γ' Α' (Value.activatedResLoan α τp τc β τf w).toBC X :=
    fun hΓ hΑ hK => hvw ▸ BC.resLoanLeftNode_m389B hΓ hΑ hpc hcf hce hce' hF hK hwp
  have hfM : ∀ {ins : Bool}, BC.Forgettable D Δ.toBC Γh Αn ins (.mutLoan (BC.LftVar.ofOpt β) τf) →
      BC.Forgettable D Δ.toBC Γh Αn ins (Value.activatedResLoan α τp τc β τf w).toBC :=
    fun h => hvw ▸ BC.resLoanLeftForget_m389B hD hwp hwc hpc hce hce' hF h
  have hcM : ∀ {X : BC.Ty}, BC.Compat D (.mutLoan (BC.LftVar.ofOpt β) τf) X →
      BC.Compat D (Value.activatedResLoan α τp τc β τf w).toBC X :=
    fun h => hvw ▸ BC.resLoanLeftCompat_m389B hpc hcf h
  have hcM' : BC.Compat D (Value.activatedResLoan α τp τc β τf w).toBC
      (.mutLoan (BC.LftVar.ofOpt β) τf) := hcM .refl
  have hnr : ¬ (Value.activatedResLoan α τp τc β τf w).HoldsLiveRes :=
    Value.IsActNode_m379B.not_holds_m382B trivial
  cases hml with
  | refl h0 => exact hO (.inl h0.symm)
  | @mutLoan _ _ _ _ α₁ β₁ τ₁ τ₁' h0 h1 hle hsub =>
      simp only [BC.Ty.mutLoan.injEq] at h0
      obtain ⟨hα₁, rfl⟩ := h0
      have hα' := congrArg BC.LftVar.toFree? hα₁
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at hα'
      subst hα'
      exact hO (.inr (.inl ⟨β₁, τ₁', by rw [h1, BC.LftVar.monadLift_eq_ofOpt], hle, hsub⟩))
  | @mutLoanDeadLeft _ _ _ _ α₁ τ₁ τ₁' h0 h1 hd hsub =>
      simp only [BC.Ty.mutLoan.injEq] at h0
      obtain ⟨hα₁, rfl⟩ := h0
      have hα' := congrArg BC.LftVar.toFree? hα₁
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at hα'
      subst hα'
      subst h1
      exact hO (.inr (.inr ⟨hd, hsub⟩))
  | mutLoanRightForget h0 h1 hsub hf =>
      subst h0
      exact Env.descRightForgetG_m379B hst ihT hk hun h1
        (hnode (BC.Ctx.Le.kill_self _ _) subset_rfl hsub) (hfM hf)
  | mutLoanRight h0 h1 hsub =>
      subst h0
      exact Env.descPeelMutG_m379B hst ihT h1 (hnode (BC.Ctx.Le.refl _) subset_rfl hsub)
  | shrLoanRight h0 h1 hsub =>
      subst h0
      exact Env.descPeelShrG_m379B hst ihT h1
        (hnode (BC.Ctx.Le.refl _) (Finset.subset_insert _ _) hsub)
  | resLoanRight h1 hd hpc' hcf' hsub hwp' hwc' =>
      exact Env.descPeelResLoanG_m379B hst ihT h1 hd hpc' hcf'
        (hnode (BC.Ctx.Le.refl _) subset_rfl hsub) hwp' hwc'
  | resBorrowRight h1 hsub hwf =>
      exact Env.descPeelResBorrowG_m379B hst ihT h1 (hnode (BC.Ctx.Le.refl _) subset_rfl hsub) hwf
  | bot h0 h1 hf hc hwb =>
      subst h0
      exact Env.descBotG_m379B hst hk hnr h1 (hfM hf) (hc.trans hcM'.symm) hwb
  | mutBorrowDeadRight h1 hd hf hpc' hc =>
      subst h1
      exact hdr (hfM hf) (hcM hc) fun T hT _ hcT => .mutBorrowDeadRight rfl hd hT hpc' hcT
  | shrBorrowDeadRight h1 hd hf hc =>
      subst h1
      exact hdr (hfM hf) (hcM hc) fun T hT _ hcT => .shrBorrowDeadRight rfl hd hT hcT
  | literalValue h0 => cases h0
  | symbolicElim h0 => cases h0
  | symbolicSubtype h0 => cases h0
  | ifThenElse h0 => cases h0
  | symbolicLeft h0 => cases h0
  | mutBorrow h0 => cases h0
  | shrBorrow h0 => cases h0
  | shrLoan h0 => cases h0
  | resLoan h0 => cases h0
  | resBorrow h0 => cases h0
  | resLoanLeft h0 => cases h0
  | resBorrowLeft h0 => cases h0
  | shrLoanSubsumed h0 => cases h0
  | box h0 => cases h0
  | tuple h0 => cases h0
  | shrLoanDeadLeft h0 => cases h0
  | adt h0 => cases h0
  | cons h0 => cases h0
  | consAdt _ h0 => cases h0
  | adtStruct _ h0 => cases h0
  | adtStructAdt _ h0 => cases h0
  | fnPtr h0 => cases h0
  | variants h0 => cases h0
  | consVariants h0 => cases h0
  | variantsAdt h0 => cases h0
  | adtVariants h0 => cases h0
  | variantsStruct h0 => cases h0
  | variantsCons h0 => cases h0

/-- **A focused activation at a nested ARB, rerouted** (round m389B): the ARB twin of
    `Env.leftRerouteL_m389B` (the activation's continuation `&β mut (τ_f | τ_p) ≤ t`; the
    congruence roots go to `hO`, `Env.LeftRootB_m389B`). -/
theorem Env.leftRerouteB_m389B {b : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {S : Env.DSite_m379B D Δ Ω i} {P : PathElems} {a : Lifetime} {u : Value}
    (hk : Env.DescHooksG_m379B b false G D Δ Γ Ω i S P a u) (hun : u.LandNode_m62D a)
    {R : PathElems} {R' : BC.PathElems} {α β : Option Lifetime} {τp τf : BC.Ty} {w : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.DescIHG_m379B b false G D Δ Γ Ω i S P a u Rrest t')
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R'
      (.activatedResBorrow α τp β τf w) Rrest π t Αn Γw)
    (hdr : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false
        (Value.activatedResBorrow α τp β τf w).toBC →
      BC.Compat D (Value.activatedResBorrow α τp β τf w).toBC t →
      (∀ T, BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false T → T.WellFormed D Δ.toBC →
        BC.Compat D T t → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn T t) → G)
    (hd : BC.LftDead (Env.hctx Γ Ω) α)
    (hmb : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (.mutBorrow (BC.LftVar.ofOpt β) τf τp) t)
    (hO : Env.LeftRootB_m389B D Δ.toBC (Env.hctx Γ Ω) Αn β τf τp t → G) : G := by
  set Γh := Env.hctx Γ Ω
  have hvw : (Value.activatedResBorrow α τp β τf w).toBC =
      .resBorrow (BC.LftVar.ofOpt α) τp (BC.LftVar.ofOpt β) τf := by
    simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt]
  have hnode : ∀ {Γ' : BC.LftCtx} {Α' : BC.LftSet} {X : BC.Ty}, BC.Ctx.Le Γh Γ' →
      BC.SubtypeTF D Δ.toBC Γ' Α' (.mutBorrow (BC.LftVar.ofOpt β) τf τp) X →
      BC.SubtypeTF D Δ.toBC Γ' Α' (Value.activatedResBorrow α τp β τf w).toBC X :=
    fun hΓ hK => hvw ▸ .resBorrowLeft (α := α) (β := β) (τ_p := τp) (τ_f := τf)
      (by simp only [BC.LftVar.monadLift_eq_ofOpt]) (hΓ.lftDead hd)
      (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hK)
  have hfM : ∀ {ins : Bool},
      BC.Forgettable D Δ.toBC Γh Αn ins (.mutBorrow (BC.LftVar.ofOpt β) τf τp) →
      BC.Forgettable D Δ.toBC Γh Αn ins (Value.activatedResBorrow α τp β τf w).toBC :=
    fun h => hvw ▸ .resBorrow (α := α) (β := β) (τ_p := τp) (τ_f := τf)
      (by simp only [BC.LftVar.monadLift_eq_ofOpt])
      (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using h)
  have hcM : ∀ {X : BC.Ty}, BC.Compat D (.mutBorrow (BC.LftVar.ofOpt β) τf τp) X →
      BC.Compat D (Value.activatedResBorrow α τp β τf w).toBC X :=
    fun h => hvw ▸ .resBorrow (α := α) (β := β) (τ_p := τp) (τ_f := τf)
      (by simp only [BC.LftVar.monadLift_eq_ofOpt])
      (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using h)
  have hnr : ¬ (Value.activatedResBorrow α τp β τf w).HoldsLiveRes :=
    Value.IsActNode_m379B.not_holds_m382B trivial
  cases hmb with
  | refl h0 => exact hO (.inl h0.symm)
  | @mutBorrow _ _ _ _ α₁ β₁ τ₁ τ₁' τ₂ τ₂' h0 h1 hge hp hc hw =>
      simp only [BC.Ty.mutBorrow.injEq] at h0
      obtain ⟨hα₁, rfl, rfl⟩ := h0
      have hα' := congrArg BC.LftVar.toFree? hα₁
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at hα'
      subst hα'
      exact hO (.inr ⟨β₁, τ₁', τ₂', by rw [h1, BC.LftVar.monadLift_eq_ofOpt], hge, hp, hc, hw⟩)
  | mutLoanRightForget h0 h1 hsub hf =>
      subst h0
      exact Env.descRightForgetG_m379B hst ihT hk hun h1 (hnode (BC.Ctx.Le.kill_self _ _) hsub)
        (hfM hf)
  | mutLoanRight h0 h1 hsub =>
      subst h0
      exact Env.descPeelMutG_m379B hst ihT h1 (hnode (BC.Ctx.Le.refl _) hsub)
  | shrLoanRight h0 h1 hsub =>
      subst h0
      exact Env.descPeelShrG_m379B hst ihT h1 (hnode (BC.Ctx.Le.refl _) hsub)
  | resLoanRight h1 hd' hpc' hcf' hsub hwp' hwc' =>
      exact Env.descPeelResLoanG_m379B hst ihT h1 hd' hpc' hcf' (hnode (BC.Ctx.Le.refl _) hsub)
        hwp' hwc'
  | resBorrowRight h1 hsub hwf =>
      exact Env.descPeelResBorrowG_m379B hst ihT h1 (hnode (BC.Ctx.Le.refl _) hsub) hwf
  | bot h0 h1 hf hc hwb =>
      subst h0
      exact Env.descBotG_m379B hst hk hnr h1 (hfM hf) (hc.trans (hcM .refl).symm) hwb
  | mutBorrowDeadRight h1 hd' hf hpc' hc =>
      subst h1
      exact hdr (hfM hf) (hcM hc) fun T hT _ hcT => .mutBorrowDeadRight rfl hd' hT hpc' hcT
  | shrBorrowDeadRight h1 hd' hf hc =>
      subst h1
      exact hdr (hfM hf) (hcM hc) fun T hT _ hcT => .shrBorrowDeadRight rfl hd' hT hcT
  | literalValue h0 => cases h0
  | symbolicElim h0 => cases h0
  | symbolicSubtype h0 => cases h0
  | ifThenElse h0 => cases h0
  | symbolicLeft h0 => cases h0
  | shrBorrow h0 => cases h0
  | mutLoan h0 => cases h0
  | shrLoan h0 => cases h0
  | resLoan h0 => cases h0
  | resBorrow h0 => cases h0
  | resLoanLeft h0 => cases h0
  | resBorrowLeft h0 => cases h0
  | shrLoanSubsumed h0 => cases h0
  | box h0 => cases h0
  | tuple h0 => cases h0
  | mutLoanDeadLeft h0 => cases h0
  | shrLoanDeadLeft h0 => cases h0
  | adt h0 => cases h0
  | cons h0 => cases h0
  | consAdt _ h0 => cases h0
  | adtStruct _ h0 => cases h0
  | adtStructAdt _ h0 => cases h0
  | fnPtr h0 => cases h0
  | variants h0 => cases h0
  | consVariants h0 => cases h0
  | variantsAdt h0 => cases h0
  | adtVariants h0 => cases h0
  | variantsStruct h0 => cases h0
  | variantsCons h0 => cases h0

/-- **The nested activated node of the descent, dispatched** (proved): at a state of the descent
    whose node `M` is an activated node, the rule relating `M`'s view to the target is a `⊥` row
    (hook `bot`), the Dead-Right mode at `M` (`hdrAct`), WRAP-V (hook `wrap`), a target peel (the
    induction hypothesis `ihT`), an impossible rule, or one of the open rules of
    `Env.ActNodeOpen_m382B`. -/
theorem Env.actNodeG_m382B (hD : D.WellFormed) {b : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat}
    {S : Env.DSite_m379B D Δ Ω i} {P : PathElems} {a : Lifetime} {u : Value}
    (hk : Env.DescHooksG_m379B b false G D Δ Γ Ω i S P a u) (hun : u.LandNode_m62D a)
    (hdrAct : ∀ (t : BC.Ty) (V : Value) (R : PathElems) (R' : BC.PathElems) (Α' : BC.LftSet)
      (Rrest : PathElems) (π : List HStep_m61D), V.IsActNode_m379B →
      SpineToA_m363I V Rrest π u → P = S.Q ++ (R ++ Rrest) →
      Env.DRModeG_m379B b D Δ Γ Ω i S t V R R' Α' → G)
    (hO : Env.ActNodeOpen_m382B G D Δ Γ Ω i S P a u b)
    {R : PathElems} {R' : BC.PathElems} {M : Value} {Rrest : PathElems} {π : List HStep_m61D}
    {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (ihR : Env.DescIHLtG_m379B b false G D Δ Γ Ω i S P a u Rrest)
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.DescIHG_m379B b false G D Δ Γ Ω i S P a u Rrest t')
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' M Rrest π t Αn Γw)
    (hM : M.IsActNode_m379B) : G := by
  have hnr := hM.not_holds_m382B
  have hsub := hst.2.2.2.2.1
  have hne1 : ∀ {X : BC.Ty}, M.toBC = X → (∀ (α : Option BC.LftVar) (τp τc : BC.Ty)
      (β : Option BC.LftVar) (τf : BC.Ty), X ≠ .resLoan α τp τc β τf) →
      (∀ (α : Option BC.LftVar) (τp : BC.Ty) (β : Option BC.LftVar) (τf : BC.Ty),
        X ≠ .resBorrow α τp β τf) → G :=
    fun h0 h1 h2 => (hM.view_m382B h0 h1 h2).elim
  /- the Dead-Right mode at `M` itself, from a Dead-Right rule at `M` -/
  have hdr : ∀ (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false M.toBC)
      (hc : BC.Compat D M.toBC t)
      (hT : ∀ T, BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false T → T.WellFormed D Δ.toBC →
        BC.Compat D T t → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn T t), G := by
    intro hf hc hT
    obtain ⟨hpath, hread, hP, hsp, -, hreb, htw, -, -, -, -, -⟩ := id hst
    exact hdrAct t M R R' Αn Rrest π hM hsp hP ⟨hpath, hread, hnr, hf, hc.toShape,
      fun T σ' hr hTf hTw hTs => hreb T σ' hr
        (hT T hTf hTw (BC.Compat.ofShape hTw htw (hTs.trans hc.toShape)))⟩
  cases hsub with
  | refl he => exact (Env.descReflG_m379B hst he).elim
  | literalValue h0 => exact hne1 h0 (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
  | symbolicElim h0 => exact hne1 h0 (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
  | symbolicSubtype h0 =>
      exact hne1 h0 (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
  | ifThenElse h0 => exact hne1 h0 (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
  | symbolicLeft h0 => exact hne1 h0 (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
  | mutBorrow h0 => exact hne1 h0 (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
  | shrBorrow h0 => exact hne1 h0 (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
  | mutLoan h0 => exact hne1 h0 (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
  | shrLoan h0 => exact hne1 h0 (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
  | @resLoan _ _ _ _ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f h0 h1 hα hβ hp hc hf hwp =>
      cases M with
      | activatedResLoan α₀ τp₀ τc₀ β₀ τf₀ w =>
          simp only [Value.toBC, BC.Ty.resLoan.injEq] at h0
          obtain ⟨hα₀, rfl, rfl, hβ₀, rfl⟩ := h0
          have hα' := congrArg BC.LftVar.toFree? hα₀
          have hβ' := congrArg BC.LftVar.toFree? hβ₀
          simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at hα' hβ'
          subst hα' hβ'
          exact hO R R' _ Rrest π t Αn Γw ihR ihT hst (.inl ⟨α₀, τp₀, τc₀, β₀, τf₀, w, rfl,
            .inl ⟨α', β', τ'_p, τ'_c, τ'_f, h1, hα, hβ, hp, hc, hf, hwp⟩⟩)
      | activatedResBorrow => simp [Value.toBC] at h0
      | lit | var | tuple | variants | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
      | cyclicMutBorrow | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
      | resBorrow | virtualMutLoan | cyclicResBorrow | resLoan | cyclicResLoan | box | adt | bot
      | fnPtr | ifThenElse => exact hM.elim
  | @resBorrow _ _ _ _ α α' β β' τ_p τ'_p τ_f τ'_f h0 h1 hα hβ hp hf hwf =>
      cases M with
      | activatedResBorrow α₀ τp₀ β₀ τf₀ w =>
          simp only [Value.toBC, BC.Ty.resBorrow.injEq] at h0
          obtain ⟨hα₀, rfl, hβ₀, rfl⟩ := h0
          have hα' := congrArg BC.LftVar.toFree? hα₀
          have hβ' := congrArg BC.LftVar.toFree? hβ₀
          simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at hα' hβ'
          subst hα' hβ'
          exact hO R R' _ Rrest π t Αn Γw ihR ihT hst (.inr ⟨α₀, τp₀, β₀, τf₀, w, rfl,
            .inl ⟨α', β', τ'_p, τ'_f, h1, hα, hβ, hp, hf, hwf⟩⟩)
      | activatedResLoan => simp [Value.toBC] at h0
      | lit | var | tuple | variants | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
      | cyclicMutBorrow | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
      | resBorrow | virtualMutLoan | cyclicResBorrow | resLoan | cyclicResLoan | box | adt | bot
      | fnPtr | ifThenElse => exact hM.elim
  | @resLoanLeft _ _ _ _ α β τ_p τ_c τ_f e h0 hpc hcf hce hce' hF hml hwp =>
      cases M with
      | activatedResLoan α₀ τp₀ τc₀ β₀ τf₀ w =>
          simp only [Value.toBC, BC.Ty.resLoan.injEq] at h0
          obtain ⟨hα, rfl, rfl, hβ, rfl⟩ := h0
          have hα' := congrArg BC.LftVar.toFree? hα
          have hβ' := congrArg BC.LftVar.toFree? hβ
          simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at hα' hβ'
          subst hα' hβ'
          have hml' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn
              (.mutLoan (BC.LftVar.ofOpt β₀) τf₀) t := by
            simpa only [BC.LftVar.monadLift_eq_ofOpt] using hml
          exact Env.leftRerouteL_m389B hD hk hun ihT hst hdr hpc hcf hce hce' hF hml' hwp
            fun hroot => hO R R' _ Rrest π t Αn Γw ihR ihT hst (.inl ⟨α₀, τp₀, τc₀, β₀, τf₀, w, rfl,
              .inr ⟨e, hpc, hcf, hce, hce', hF, hml', hwp, hroot⟩⟩)
      | activatedResBorrow => simp [Value.toBC] at h0
      | lit | var | tuple | variants | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
      | cyclicMutBorrow | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
      | resBorrow | virtualMutLoan | cyclicResBorrow | resLoan | cyclicResLoan | box | adt | bot
      | fnPtr | ifThenElse => exact hM.elim
  | @resBorrowLeft _ _ _ _ α β τ_p τ_f h0 hd hmb =>
      cases M with
      | activatedResBorrow α₀ τp₀ β₀ τf₀ w =>
          simp only [Value.toBC, BC.Ty.resBorrow.injEq] at h0
          obtain ⟨hα, rfl, hβ, rfl⟩ := h0
          have hα' := congrArg BC.LftVar.toFree? hα
          have hβ' := congrArg BC.LftVar.toFree? hβ
          simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at hα' hβ'
          subst hα' hβ'
          have hmb' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn
              (.mutBorrow (BC.LftVar.ofOpt β₀) τf₀ τp₀) t := by
            simpa only [BC.LftVar.monadLift_eq_ofOpt] using hmb
          exact Env.leftRerouteB_m389B hk hun ihT hst hdr hd hmb'
            fun hroot => hO R R' _ Rrest π t Αn Γw ihR ihT hst (.inr ⟨α₀, τp₀, β₀, τf₀, w, rfl,
              .inr ⟨hd, hmb', hroot⟩⟩)
      | activatedResLoan => simp [Value.toBC] at h0
      | lit | var | tuple | variants | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
      | cyclicMutBorrow | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
      | resBorrow | virtualMutLoan | cyclicResBorrow | resLoan | cyclicResLoan | box | adt | bot
      | fnPtr | ifThenElse => exact hM.elim
  | resLoanRight h1 hd hpc hcf hsub' hwp hwc =>
      exact Env.descPeelResLoanG_m379B hst ihT h1 hd hpc hcf hsub' hwp hwc
  | resBorrowRight h1 hsub' hwf => exact Env.descPeelResBorrowG_m379B hst ihT h1 hsub' hwf
  | shrLoanSubsumed h0 =>
      exact hne1 h0 (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
  | box h0 => exact hne1 h0 (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
  | tuple h0 => exact hne1 h0 (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
  | bot h0 h1 hf hc hwb =>
      subst h0
      exact Env.descBotG_m379B hst hk hnr h1 hf hc hwb
  | mutBorrowDeadRight h1 hd hf hpc hc =>
      subst h1
      exact hdr hf hc fun T hT hTw hcT => .mutBorrowDeadRight rfl hd hT hpc hcT
  | shrBorrowDeadRight h1 hd hf hc =>
      subst h1
      exact hdr hf hc fun T hT _ hcT => .shrBorrowDeadRight rfl hd hT hcT
  | mutLoanDeadLeft h0 =>
      exact hne1 h0 (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
  | shrLoanDeadLeft h0 =>
      exact hne1 h0 (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
  | mutLoanRightForget h0 h1 hsub' hf =>
      subst h0
      exact Env.descRightForgetG_m379B hst ihT hk hun h1 hsub' hf
  | mutLoanRight h0 h1 hsub' =>
      subst h0
      exact Env.descPeelMutG_m379B hst ihT h1 hsub'
  | shrLoanRight h0 h1 hsub' =>
      subst h0
      exact Env.descPeelShrG_m379B hst ihT h1 hsub'
  | adt h0 => exact hne1 h0 (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
  | cons h0 => exact hne1 h0 (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
  | consAdt _ h0 => exact hne1 h0 (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
  | adtStruct _ h0 => exact hne1 h0 (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
  | adtStructAdt _ h0 =>
      exact hne1 h0 (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
  | fnPtr h0 => exact hne1 h0 (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
  | variants h0 =>
      exact hne1 h0 (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
  | consVariants h0 =>
      exact hne1 h0 (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
  | variantsAdt h0 =>
      exact hne1 h0 (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
  | adtVariants h0 =>
      exact hne1 h0 (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
  | variantsStruct h0 =>
      exact hne1 h0 (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
  | variantsCons h0 =>
      exact hne1 h0 (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)

/-! ## The cover of an activated drop, with the open shapes narrowed -/

/-- Proof-only (round m382B): **the open shapes at an activated site**, narrowed from round
    m379B's five: the `⊥` row's open stops (`Env.ActBotStopOpen_m382B`), the Dead-Right mode at an
    ARL (`Env.ActDrArlOpen_m382B`), a nested fold (G1a), a live reservation in content, and the
    open rules at a nested activated node (`Env.ActNodeOpen_m382B`). -/
def Env.ActShapes_m382B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat)
    (S : Env.DSite_m379B D Δ Ω i) (P : PathElems) (a : Lifetime) (u : Value) : Prop :=
  Env.ActBotStopOpen_m382B D Δ Γ Ω i S P a u ∧ Env.ActDrArlOpen_m382B D Δ Γ Ω i S P u ∧
    (∀ (R : PathElems) (R' : BC.PathElems) (M : Value) (Rrest : PathElems)
      (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
      Env.DescIHLtG_m379B false false
        (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) D Δ Γ Ω i S P a u Rrest →
      Env.DescStateG_m379B false false D Δ Γ Ω i S P a u R R' M Rrest π t Αn Γw →
      (∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (φ : Bool), M = .adt T n false hd τs vs ηs none φ) →
      Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) ∧
    (∀ (R : PathElems) (R' : BC.PathElems) (M : Value) (Rrest : PathElems)
      (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
      Env.DescIHLtG_m379B false false
        (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) D Δ Γ Ω i S P a u Rrest →
      Env.DescStateG_m379B false false D Δ Γ Ω i S P a u R R' M Rrest π t Αn Γw →
      M.HoldsLiveRes → Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) ∧
    Env.ActNodeOpen_m382B (Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω) D Δ Γ Ω
      i S P a u

/-- **The cover of an activated drop** (proved, from the narrowed shapes): round m379B's
    `Env.actDropStep_m379B` with its `bot` row from `Env.actBotRowOf_m382B`, its Dead-Right row
    at an activated node from `Env.actDrActRowOf_m382B`, and its `hact` from the dispatch
    `Env.actNodeG_m382B`. -/
theorem Env.actDropStep_m382B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {P : PathElems}
    {a : Lifetime} {u : Value} (hb : Ω.bindings[i]? = some (.named x, root))
    (hi : i < Ω.curFrame.bindings.length) (ha : a ∈ Ω.hidden) (hsp : root.FoldedSpineAlong P)
    (hun : u.LandNode_m62D a)
    (hdrop : Value.ActDropA_m363I D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a)
    (hO : ∀ (Q₀ : PathElems) (N c : Value) (τt : BC.Ty) (hQ₀ : root.FoldedSpineAlong Q₀)
      (hrN : Read root Q₀ N) (hN : Value.ActSite_m363I N c τt),
      Env.ActShapes_m382B D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN) P a u) :
    Env.StepLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D D Δ Γ Ω := by
  refine Env.actDropStep_m379B hs hb hi ha hsp hun hdrop fun Q₀ N c τt hQ₀ hrN hN => ?_
  obtain ⟨hbs, hdl, hfold, hres, hnode⟩ := hO Q₀ N c τt hQ₀ hrN hN
  have hbot := Env.actBotRowOf_m382B hs hi hb hQ₀ hrN hN ha hsp hun hbs
  have hdrAct := Env.actDrActRowOf_m382B hs hi hb hQ₀ hrN hN hdl
  have hk := Env.actHooks_m379B hs hi hb hQ₀ hrN hN ha hsp hun hbot hdrAct
  exact ⟨hbot, hdrAct, hfold, hres, fun R R' M Rrest π t Αn Γw ihR ihT hst hM =>
    Env.actNodeG_m382B hs.1.declsWf hk hun hdrAct hnode ihR ihT hst hM⟩

/-- **The activated half of the pass's cover from the narrowed shapes** (proved). -/
theorem Env.actDropCover_m382B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    (hO : ∀ (i : Nat) (x : String) (root : Value) (hb : Ω.bindings[i]? = some (.named x, root))
      (hi : i < Ω.curFrame.bindings.length) (P : PathElems) (a : Lifetime) (u : Value),
      a ∈ Ω.hidden → root.FoldedSpineAlong P → u.LandNode_m62D a →
      ∀ (Q₀ : PathElems) (N c : Value) (τt : BC.Ty) (hQ₀ : root.FoldedSpineAlong Q₀)
        (hrN : Read root Q₀ N) (hN : Value.ActSite_m363I N c τt),
        Env.ActShapes_m382B D Δ Γ Ω i (Env.actDSite_m379B hs hi hb hQ₀ hrN hN) P a u) :
    Env.ActDropCover_m379B D Δ Γ Ω :=
  fun i x root P a u hi hb ha hsp hun hdrop =>
    Env.actDropStep_m382B hs hb hi ha hsp hun hdrop (hO i x root hb hi P a u ha hsp hun)

end BorrowCheck.LLBCA

end
