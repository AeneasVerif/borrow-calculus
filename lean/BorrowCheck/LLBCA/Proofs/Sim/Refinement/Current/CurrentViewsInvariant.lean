module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Current.CurrentViewsEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.RefinementViewSat
public import BorrowCheck.LLBCA.Proofs.RetargetSharedUnique

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A logical read transports along a current-view refinement, to a related value. -/
theorem HiddenLogicalRead.currentViews {D : BC.DeclCtx} {Γ_s : BC.LftCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (henv : Env.CurrentViews D Γ_s Ω Ω') {«λ» : Lifetime} {a a' r : Value}
    (h : HiddenLogicalRead Γ Ω «λ» a r) (ha : CurrentViews D Γ_s a a') :
    ∃ r', HiddenLogicalRead Γ Ω' «λ» a' r' ∧ CurrentViews D Γ_s r r' := by
  have hseg : ∀ {a a' r : Value} {P : PathElems}, CurrentViews D Γ_s a a' → Read a P r →
      HiddenPathConds Γ «λ» a P →
      ∃ P' r', Read a' P' r' ∧ HiddenPathConds Γ «λ» a' P' ∧ CurrentViews D Γ_s r r' := by
    intro a a' r P hR hread hP
    obtain ⟨hcmb, hcrl, hmb, hrl⟩ := hP
    obtain ⟨u, hu, hrel_u⟩ := hR.read hread
    refine ⟨P, u, hu, ⟨?_, ?_, ?_, ?_⟩, hrel_u⟩
    case refine_1 =>
      intro P₁ P₂ ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hP hb
      obtain ⟨b, hb₀, hrel_b⟩ := hR.read_back hb
      have he := hrel_b.symm.invert
      rw [he] at hb₀
      exact hcmb P₁ P₂ ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hP hb₀
    case refine_2 =>
      intro P₁ P₂ vis' ℓ' Α_c β₀ β τ_f τs' v_c hP hb
      obtain ⟨b, hb₀, hrel_b⟩ := hR.read_back hb
      have he := hrel_b.symm.invert
      rw [he] at hb₀
      exact hcrl P₁ P₂ vis' ℓ' Α_c β₀ β τ_f τs' v_c hP hb₀
    case refine_3 =>
      intro P₁ P₂ ℓ' α₀ α τ_p_0 τ_p v_c hP hb
      obtain ⟨b, hb₀, hrel_b⟩ := hR.read_back hb
      obtain ⟨c', rfl, -⟩ := hrel_b.symm.invert
      exact hmb P₁ P₂ ℓ' α₀ α τ_p_0 τ_p c' hP hb₀
    case refine_4 =>
      intro P₁ P₂ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs' hP hb
      obtain ⟨b, hb₀, hrel_b⟩ := hR.read_back hb
      have he := hrel_b.symm.invert
      rw [he] at hb₀
      exact hrl P₁ P₂ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs' hP hb₀
  have hcml : ∀ {vis : Bool} {ℓ : LoanId} {Α : BC.LftSet} {α : Option Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value} {w' : Value},
      CurrentViews D Γ_s (.cyclicMutLoan vis ℓ Α α τ_f τs) w' →
      ∃ vis' Α' α' τ_f' τs', w' = .cyclicMutLoan vis' ℓ Α' α' τ_f' τs' :=
    fun {vis _ Α α τ_f τs _} hR => ⟨vis, Α, α, τ_f, τs, hR.invert⟩
  have hcmb : ∀ {π : Path} {ℓ : LoanId} {Α : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value},
      EnvRead Ω π (.cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c) →
      ∃ π' Α' β' τ_p_0' τ_p' τ_c_0' τ_c' v_c',
        EnvRead Ω' π' (.cyclicMutBorrow ℓ Α' β' τ_p_0' τ_p' τ_c_0' τ_c' v_c') ∧
        CurrentViews D Γ_s v_c v_c' := by
    intro π ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c hb
    obtain ⟨w, hw, hrel⟩ := henv.read hb
    have he : w = .cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c := hrel.invert
    subst he
    exact ⟨π, Α, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hw, CurrentViews.refl v_c⟩
  have hcrb : ∀ {ℓ : LoanId} {Α : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_f_0 τ_f τ_p : BC.Value} {τs : List BC.Value} {w' : Value},
      CurrentViews D Γ_s (.cyclicResBorrow ℓ Α β₀ β τ_f_0 τ_f τ_p τs) w' →
      ∃ Α' β' τ_f_0' τ_f' τ_p' τs', w' = .cyclicResBorrow ℓ Α' (id β₀) β' τ_f_0' τ_f' τ_p' τs' :=
    fun {_ Α _ β τ_f_0 τ_f τ_p τs _} hR => ⟨Α, β, τ_f_0, τ_f, τ_p, τs, hR.invert⟩
  have hcrl : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {Α : BC.LftSet} {β₀ β : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value} {v_c : Value},
      EnvRead Ω π (.cyclicResLoan vis ℓ Α β₀ β τ_f τs v_c) →
      ∃ π' vis' Α' β' τ_f' τs' v_c',
        EnvRead Ω' π' (.cyclicResLoan vis' ℓ Α' (id β₀) β' τ_f' τs' v_c') ∧
        CurrentViews D Γ_s v_c v_c' := by
    intro π vis ℓ Α β₀ β τ_f τs v_c hl
    obtain ⟨w, hw, hrel⟩ := henv.read hl
    have he : w = .cyclicResLoan vis ℓ Α β₀ β τ_f τs v_c := hrel.invert
    subst he
    exact ⟨π, vis, Α, β, τ_f, τs, v_c, hw, CurrentViews.refl v_c⟩
  exact h.transport id (CurrentViews D Γ_s) (CurrentViews D Γ_s) (fun _ h => h) hseg hcml hcmb
    hcrb hcrl ha

/-- The positional bounds of a shared loan are kept by a current-view refinement, at the loan
    read at the same place. -/
theorem Value.BoundAtLoan.currentViews {D : BC.DeclCtx} {Γ_s : BC.LftCtx} {Ω Ω' : Env}
    (henv : Env.CurrentViews D Γ_s Ω Ω')
    (huniq : ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
      EnvRead Ω π v → EnvRead Ω π' v' → v.loanId = some ℓ → v'.loanId = some ℓ → π' = π)
    {U : List (Option Lifetime)} {π_l : Path} {vis : Bool} {ℓ : LoanId} {β : Option Lifetime}
    {c d : Value} (hl : EnvRead Ω π_l (.shrLoan vis ℓ β c))
    (hl' : EnvRead Ω' π_l (.shrLoan vis ℓ β d))
    (h : Value.BoundAtLoan Ω U (.shrLoan vis ℓ β c)) :
    Value.BoundAtLoan Ω' U (.shrLoan vis ℓ β d) := by
  obtain ⟨π_o, vis_o, ℓ_o, ρ_o, w, hr, hρo, hlog⟩ := h
  obtain ⟨o', hr', hrel⟩ := henv.read hr
  obtain ⟨w', rfl, -⟩ := hrel.invert
  refine ⟨π_o, vis_o, ℓ_o, ρ_o, w', hr', hρo, fun Γ ρ hρ => ?_⟩
  obtain ⟨x, hx, hRx⟩ := (hlog Γ ρ hρ).currentViews henv hrel
  obtain ⟨d', rfl, -⟩ := hRx.invert
  obtain ⟨π', hπ'⟩ := hx.envRead hr'
  obtain ⟨y, hy, hRy⟩ := henv.read_back hπ'
  obtain ⟨y', rfl, -⟩ := hRy.symm.invert
  have hπ : π' = π_l := huniq hl hy rfl rfl
  subst hπ
  rw [EnvRead.det hπ' hl'] at hx
  exact hx

/-- Current refinement preserves global linkage from checked output bindings.
    Cyclic retained values are equal, so their ordinary typing contracts are
    reused unchanged, rather than inferred from compatible BC views. -/
theorem Env.CurrentViews.wellFormed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_s : LftCtx} {Ω Ω' : Env}
    (hΩ : Env.CurrentViews D Γ_s Ω Ω') (hwf : Env.WellFormed D Δ Γ Ω)
    (hbindings : ∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ Γ ∅ false)
    (hmb : ∀ p ∈ Ω'.bindings, p.2.MutBorrowLinked D Δ Γ Ω)
    (hsb : ∀ p ∈ Ω'.bindings, p.2.SharedBorrowLinked D Δ Γ Ω) :
    Env.WellFormed D Δ Γ Ω' := by
  refine {
    declsWf := hwf.declsWf
    tyVarsWf := hwf.tyVarsWf
    bindingsWf := hbindings
    mlToMb := ?_
    mbToMl := ?_
    cmlToCmb := ?_
    cmbToCml := ?_
    rlToRb := ?_
    rbToRl := ?_
    crlToCrb := ?_
    crbToCrl := ?_
    loanUnique := hΩ.loanUnique hwf
    borrowUnique := hΩ.borrowUnique hwf
    symbolicAgreement := fun hr hr' => by
      obtain ⟨old, ho, hrel⟩ := hΩ.read_back hr
      obtain ⟨old', ho', hrel'⟩ := hΩ.read_back hr'
      rw [hrel.symm.invert] at ho
      rw [hrel'.symm.invert] at ho'
      exact hwf.symbolicAgreement ho ho'
    symbolicConditionalAgreement := fun hr hr' => by
      obtain ⟨old, ho, hrel⟩ := hΩ.read_back hr
      obtain ⟨old', ho', hrel'⟩ := hΩ.read_back hr'
      rw [hrel.symm.invert] at ho
      rw [hrel'.symm.invert] at ho'
      exact hwf.symbolicConditionalAgreement ho ho'
    conditionalAgreement := fun hr hr' => by
      obtain ⟨old, ho, hrel⟩ := hΩ.read_back hr
      obtain ⟨old', ho', hrel'⟩ := hΩ.read_back hr'
      rw [hrel.symm.invert] at ho
      rw [hrel'.symm.invert] at ho'
      exact hwf.conditionalAgreement ho ho'
    sbToSl := ?_
    cmbContent := by
      intro π ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c hb
      obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
      have heq := hrel.symm.invert
      rw [heq] at hb₀
      obtain ⟨π_l, vis, α, τ_f, τs, hl, ht⟩ := hwf.cmbContent hb₀
      obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
      have heq := hloan.invert
      subst loan
      exact ⟨π_l, vis, α, τ_f, τs, hl', ht⟩
    crlContent := by
      intro π vis ℓ Α_c b₀ β f ts c hl
      obtain ⟨old, hl₀, hrel⟩ := hΩ.read_back hl
      rw [hrel.symm.invert] at hl₀
      obtain ⟨π_b, β_b, f_b_0, f_b, p, ts_b, hb, ht⟩ := hwf.crlContent hl₀
      obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
      rw [hborrow.invert] at hb'
      exact ⟨π_b, β_b, f_b_0, f_b, p, ts_b, hb', ht⟩ }
  · intro π vis ℓ α₀ α τ_f τs hl
    obtain ⟨old, hl₀, hrel⟩ := hΩ.read_back hl
    have heq := hrel.symm.invert
    rw [heq] at hl₀
    obtain ⟨π_b, β₀, β, τ_p_0, τ_p, c, hb, hpair⟩ := hwf.mlToMb hl₀
    obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
    obtain ⟨d, rfl, hd⟩ := hborrow.invert
    exact ⟨π_b, β₀, β, τ_p_0, τ_p, d, hb', hpair⟩
  · intro π ℓ α₀ α τ_p_0 τ_p c hb
    cases hb with
    | base hlook hr =>
        obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook
        obtain ⟨π_l, vis, β₀, β, τ_f, τs, hl, hpair⟩ := hmb (b, _) hmem hr
        obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
        have heq := hloan.invert
        subst loan
        exact ⟨π_l, vis, β₀, β, τ_f, τs, hl', hpair⟩
  · intro π vis ℓ Α_c α τ_f τs hl
    obtain ⟨old, hl₀, hrel⟩ := hΩ.read_back hl
    have heq := hrel.symm.invert
    rw [heq] at hl₀
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, c, hb, ht⟩ := hwf.cmlToCmb hl₀
    obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
    have heq := hborrow.invert
    subst borrow
    exact ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, c, hb', ht⟩
  · intro π ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    have heq := hrel.symm.invert
    rw [heq] at hb₀
    obtain ⟨π_l, vis, α, τ_f, τs, hl, ht⟩ := hwf.cmbToCml hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    have heq := hloan.invert
    subst loan
    exact ⟨π_l, vis, α, τ_f, τs, hl', ht⟩
  · intro π res vis ℓ a₀ b₀ β α p f ts c hl
    obtain ⟨old, hl₀, hrel⟩ := hΩ.read_back hl
    rw [hrel.symm.invert] at hl₀
    obtain ⟨π_b, res_b, α_b, β_b, p_b, f_b_0, f_b, ts_b, hb, hp, hf⟩ := hwf.rlToRb hl₀
    obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
    rw [hborrow.invert] at hb'
    exact ⟨π_b, res_b, α_b, β_b, p_b, f_b_0, f_b, ts_b, hb', hp, hf⟩
  · intro π res_b ℓ a₀ α b₀ β p f₀ f ts hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    rw [hrel.symm.invert] at hb₀
    obtain ⟨π_l, res, vis, α_l, β_l, p_l, f_l, ts_l, c, hl, hp, hf⟩ := hwf.rbToRl hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    rw [hloan.invert] at hl'
    exact ⟨π_l, res, vis, α_l, β_l, p_l, f_l, ts_l, c, hl', hp, hf⟩
  · intro π vis ℓ Α_c b₀ β f ts c hl
    obtain ⟨old, hl₀, hrel⟩ := hΩ.read_back hl
    rw [hrel.symm.invert] at hl₀
    obtain ⟨π_b, β_b, f_b_0, f_b, p, ts_b, hb, ht, hf⟩ := hwf.crlToCrb hl₀
    obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
    rw [hborrow.invert] at hb'
    exact ⟨π_b, β_b, f_b_0, f_b, p, ts_b, hb', ht, hf⟩
  · intro π ℓ Α_c b₀ β f₀ f p ts hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    rw [hrel.symm.invert] at hb₀
    obtain ⟨π_l, vis, β_l, f_l, ts_l, c, hl, ht, hf⟩ := hwf.crbToCrl hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    rw [hloan.invert] at hl'
    exact ⟨π_l, vis, β_l, f_l, ts_l, c, hl', ht, hf⟩
  · intro π ℓ α₀ τ₀ α τ hb
    cases hb with
    | base hlook hr =>
        obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook
        obtain ⟨π_l, vis, β, c, hl, hle, U, hαU, hU, ht⟩ := hsb (b, _) hmem hr
        obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
        obtain ⟨d, rfl, hd⟩ := hloan.invert
        have hwout₀ := Env.wellFormed_read_at (hD := hwf.declsWf) hwf.bindingsWf
          (hl.append (.shrLoan rfl rfl (.base rfl rfl)))
        have hwout₁ := Env.wellFormed_read_at (hD := hwf.declsWf) hbindings
          (hl'.append (.shrLoan rfl rfl (.base rfl rfl)))
        exact ⟨π_l, vis, β, d, hl', hle, U, hαU, hU.currentViews hΩ hwf.loanUnique hl hl',
          ht.map (fun _ hs => hd.satBelow hs) (fun _ hs => hd.satBelowBound hs)
            (fun _ _ h => hd.sharedSubtype hwf.declsWf hwout₀ hwout₁ h)⟩

theorem Env.CurrentViews.closedCycles
    {D : BC.DeclCtx} {Γ_s : LftCtx} {Ω Ω' : Env}
    (hΩ : Env.CurrentViews D Γ_s Ω Ω') (hc : Env.ClosedCycles Ω) :
    Env.ClosedCycles Ω' := by
  constructor
  · intro π vis ℓ Α_c α τ_f τs hl
    obtain ⟨old, hl₀, hrel⟩ := hΩ.read_back hl
    rw [hrel.symm.invert] at hl₀
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, c, hb, hprefix⟩ := hc.1 hl₀
    obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
    rw [hborrow.invert] at hb'
    exact ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, c, hb', hprefix⟩
  · intro π ℓ Α_c b₀ β f₀ f p ts hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    rw [hrel.symm.invert] at hb₀
    obtain ⟨π_l, vis, β_l, f_l, ts_l, c, hl, hprefix⟩ := hc.2 hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    rw [hloan.invert] at hl'
    exact ⟨π_l, vis, β_l, f_l, ts_l, c, hl', hprefix⟩

/-- A current-view refinement keeps every `OuterSharedLoans` walk: it keeps the runtime
    constructors and the metadata the walk inspects, relates the children, and leaves the
    cyclic values unchanged. -/
theorem OuterSharedLoans.currentViews {D : BC.DeclCtx} {Γ_s : BC.LftCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (henv : Env.CurrentViews D Γ_s Ω Ω')
    {Α Α' : BC.LftSet} {π π' : Path} {v : Value} {P : Projs}
    (h : OuterSharedLoans Γ Ω Α π v P Α' π') :
    ∀ {w : Value}, CurrentViews D Γ_s v w → OuterSharedLoans Γ Ω' Α π w P Α' π' := by
  induction h with
  | base hP =>
      intro w _
      exact .base hP
  | ifThenElse hv _ ih =>
      intro w hw
      subst hv
      have hw' := hw.invert
      rw [hw']
      exact .ifThenElse rfl (ih (CurrentViews.refl _))
  | derefBox hv hP _ ih =>
      intro w hw
      subst hv
      obtain ⟨d, rfl, hd⟩ := hw.invert
      exact .derefBox rfl hP (ih hd)
  | derefMutBorrow hv hP _ ih =>
      intro w hw
      subst hv
      obtain ⟨d, rfl, hd⟩ := hw.invert
      exact .derefMutBorrow rfl hP (ih hd)
  | enterSharedLoan hv _ ih =>
      intro w hw
      subst hv
      obtain ⟨d, rfl, hd⟩ := hw.invert
      exact .enterSharedLoan rfl (ih hd)
  | enterVirtualMutLoan hv _ ih =>
      intro w hw
      subst hv
      have hw' := hw.invert
      rw [hw']
      exact .enterVirtualMutLoan rfl (ih (CurrentViews.refl _))
  | enterFakeMutLoan hv _ ih =>
      intro w hw
      subst hv
      obtain ⟨d, rfl, hd⟩ := hw.invert
      exact .enterFakeMutLoan rfl (ih hd)
  | cyclicMutLoan hv hb _ ih =>
      intro w hw
      subst hv
      have hw' := hw.invert
      rw [hw']
      obtain ⟨b', hb', hrel⟩ := henv.read hb
      have hb'' := hrel.invert
      rw [hb''] at hb'
      exact .cyclicMutLoan rfl hb' (ih (CurrentViews.refl _))
  | cyclicResBorrow hv hP hl _ ih =>
      intro w hw
      subst hv
      have hw' := hw.invert
      rw [hw']
      obtain ⟨l', hl', hrel⟩ := henv.read hl
      have hl'' := hrel.invert
      rw [hl''] at hl'
      exact .cyclicResBorrow rfl hP hl' (ih (CurrentViews.refl _))
  | enterVirtualBottom hv _ ih =>
      intro w hw
      subst hv
      have hw' := hw.invert
      rw [hw']
      exact .enterVirtualBottom rfl (ih (CurrentViews.refl _))
  | enterActivatedResBorrow hv _ ih =>
      intro w hw
      subst hv
      have hw' := hw.invert
      rw [hw']
      exact .enterActivatedResBorrow rfl (ih (CurrentViews.refl _))
  | enterResLoan hv _ ih =>
      intro w hw
      subst hv
      have hw' := hw.invert
      rw [hw']
      exact .enterResLoan rfl (ih (CurrentViews.refl _))
  | enterActivatedResLoan hv _ ih =>
      intro w hw
      subst hv
      have hw' := hw.invert
      rw [hw']
      exact .enterActivatedResLoan rfl (ih (CurrentViews.refl _))
  | enterGhost hv _ ih =>
      intro w hw
      subst hv
      have hw' := hw.invert
      rw [hw']
      exact .enterGhost rfl (ih (CurrentViews.refl _))
  | @fieldTuple _ _ _ _ _ _ _ i _ _ hv hget hP _ ih =>
      intro w hw
      subst hv
      obtain ⟨ds, rfl, hds⟩ := hw.invert
      have hi := hds.getElem? i
      rw [hget] at hi
      cases hd : ds[i]? with
      | none =>
          rw [hd] at hi
          cases hi
      | some d =>
          rw [hd] at hi
          cases hi with
          | some hrel => exact .fieldTuple rfl hd hP (ih hrel)
  | @fieldAdt _ _ _ _ _ _ _ _ cons _ _ _ _ f _ _ hv hget hP _ ih =>
      intro w hw
      subst hv
      cases cons with
      | false =>
          have hw' := hw.invert
          rw [hw']
          exact .fieldAdt rfl hget hP (ih (CurrentViews.refl _))
      | true =>
          obtain ⟨ds, rfl, hds⟩ := hw.invert
          have hi := hds.getElem? f
          rw [hget] at hi
          cases hd : ds[f]? with
          | none =>
              rw [hd] at hi
              cases hi
          | some d =>
              rw [hd] at hi
              cases hi with
              | some hrel => exact .fieldAdt rfl hd hP (ih hrel)

/-- A current-view refinement keeps `cyclic_sets_covered`: its cyclic values are those of
    the source at the same places, and the anchor walks carry over
    (`OuterSharedLoans.currentViews`). -/
theorem CyclicSetsCovered.currentViews {D : BC.DeclCtx} {Γ_s : BC.LftCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (henv : Env.CurrentViews D Γ_s Ω Ω') (h : CyclicSetsCovered Γ Ω) :
    CyclicSetsCovered Γ Ω' := by
  have hback : ∀ {π : Path} {w : Value}, w.IsCyclic → EnvRead Ω' π w → EnvRead Ω π w := by
    intro π w hc hw
    obtain ⟨v, hv, hrel⟩ := henv.read_back hw
    have he := hrel.symm.invert
    cases w with
    | cyclicMutBorrow => rw [he] at hv; exact hv
    | cyclicMutLoan => rw [he] at hv; exact hv
    | cyclicResLoan => rw [he] at hv; exact hv
    | cyclicResBorrow => rw [he] at hv; exact hv
    | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | virtualMutLoan | fakeMutLoan
    | shrLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow | resLoan
    | activatedResLoan | box | adt | bot | fnPtr | ifThenElse | ghost => exact hc.elim
  constructor
  · intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c π_l vis α τ_f τs hb hl
    obtain ⟨π_src, v_src, P_src, Α_l, hsrc, hwalk, hcov⟩ :=
      h.1 π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c π_l vis α τ_f τs (hback trivial hb)
        (hback trivial hl)
    obtain ⟨w_src, hw_src, hrel⟩ := henv.read hsrc
    exact ⟨π_src, w_src, P_src, Α_l, hw_src, hwalk.currentViews henv hrel, hcov⟩
  · intro π_l vis ℓ Α_c β₀ β τ_f τs v_c π_b β_b τ_b_0 τ_b τ_p τs' hl hb
    obtain ⟨π_src, v_src, P_src, Α_b, hsrc, hwalk, hcov⟩ :=
      h.2 π_l vis ℓ Α_c β₀ β τ_f τs v_c π_b β_b τ_b_0 τ_b τ_p τs' (hback trivial hl)
        (hback trivial hb)
    obtain ⟨w_src, hw_src, hrel⟩ := henv.read hsrc
    exact ⟨π_src, w_src, P_src, Α_b, hw_src, hwalk.currentViews henv hrel, hcov⟩

/-- The anonymous bindings of a current-view refinement are related ones. -/
theorem Env.CurrentViews.anon {D : BC.DeclCtx} {Γ_s : BC.LftCtx} {Ω Ω' : Env} {v₀ : Value}
    (henv : Env.CurrentViews D Γ_s Ω Ω') (hm : (.anon, v₀) ∈ Ω.bindings) :
    ∃ w₀, (.anon, w₀) ∈ Ω'.bindings ∧ LLBCA.CurrentViews D Γ_s v₀ w₀ := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  have hp := henv i
  rw [hi] at hp
  cases hw : Ω'.bindings[i]? with
  | none => rw [hw] at hp; cases hp
  | some y =>
      rw [hw] at hp
      obtain ⟨hb, hrel⟩ := Option.rel_some_some.mp hp
      obtain ⟨b, w₀⟩ := y
      simp only at hb hrel
      subst hb
      exact ⟨w₀, List.mem_of_getElem? hw, hrel⟩

/-- A current-view refinement keeps `hidden_constraints_valid`: the justifying root (shared
    loan, anonymous binding or bottom), the ADT value below it and the mutable borrows /
    reserved loans on the way are read at the same places with the same lifetimes. -/
theorem HiddenConstraintsValid.currentViews {D : BC.DeclCtx} {Γ_s : BC.LftCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (henv : Env.CurrentViews D Γ_s Ω Ω') (h : HiddenConstraintsValid Γ Ω) :
    HiddenConstraintsValid Γ Ω' := by
  intro c hc
  obtain ⟨v₀, v, ⟨T, n, cons, αs?, τs, vs, ηs, rfl, hη⟩, hroot, hlog⟩ := h c hc
  obtain ⟨w₀, hroot', hrel₀⟩ : ∃ w₀, HiddenRoot Γ Ω' c.shorter w₀ ∧ LLBCA.CurrentViews D Γ_s v₀ w₀ := by
    cases hroot with
    | sharedLoan hr hle =>
        obtain ⟨w, hw, hrel⟩ := henv.read hr
        obtain ⟨w_l, rfl, hrel_l⟩ := hrel.invert
        exact ⟨w_l, .sharedLoan hw hle, hrel_l⟩
    | anon hm =>
        obtain ⟨w₀, hm', hrel⟩ := henv.anon hm
        exact ⟨w₀, .anon hm', hrel⟩
    | bot hr =>
        obtain ⟨w, hw, hrel⟩ := henv.read hr
        have he : w = _ := hrel.invert
        subst he
        exact ⟨v₀, .bot hw, LLBCA.CurrentViews.refl _⟩
  obtain ⟨x, hx, hRx⟩ := hlog.currentViews henv hrel₀
  obtain ⟨ws, rfl, -⟩ := hRx.adt
  exact ⟨w₀, _, ⟨T, n, cons, αs?, τs, ws, ηs, rfl, hη⟩, hroot', hx⟩

end BorrowCheck.LLBCA

end
