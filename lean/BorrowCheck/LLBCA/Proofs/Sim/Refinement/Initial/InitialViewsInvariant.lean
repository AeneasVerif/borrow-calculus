module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Initial.InitialViewsPlace
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.RefinementViewSat
public import BorrowCheck.LLBCA.Proofs.RetargetSharedUnique
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenMove

@[expose] public section

namespace BorrowCheck.LLBCA

theorem InitialViews.loan_eq
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v w : Value} {ℓ : LoanId}
    (h : InitialViews D Δ Γ v w) (hl : w.toMutOrCyclicLoan = some ℓ)
    (hleaf : ∀ e, w.childAt e = none) : v = w := by
  unfold InitialViews at h
  split at h
  case h_18 => exact h
  case h_12 | h_15 => have he := hleaf .loan; cases he
  case h_13 | h_14 | h_16 => cases hl
  case h_1 | h_2 | h_3 | h_4 | h_5 | h_6 | h_7 | h_17 | h_8 | h_9 | h_10 | h_11 =>
      cases hl

theorem InitialViews.cyclicBorrow_back
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v w : Value} {ℓ : LoanId} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value}
    (h : InitialViews D Δ Γ v (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c w)) :
    ∃ c, v = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c ∧ InitialViews D Δ Γ c w :=
  h.invert_back

theorem InitialViews.hasType
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {v w : Value} {τ : BC.Value}
    (h : InitialViews D Δ Γ v w)
    (ht : HasType D Δ Γ Α v τ) : HasType D Δ Γ Α w τ :=
  h.hasType_exact ht

/-- A logical read transports along an initial-view refinement, to a related value. -/
theorem HiddenLogicalRead.initialViews {D : BC.DeclCtx} {Δ : TyVarCtx} {Γv : LftCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (henv : Env.InitialViews D Δ Γv Ω Ω') {«λ» : Lifetime}
    {a a' r : Value} (h : HiddenLogicalRead Γ Ω «λ» a r) (ha : InitialViews D Δ Γv a a') :
    ∃ r', HiddenLogicalRead Γ Ω' «λ» a' r' ∧ InitialViews D Δ Γv r r' := by
  have hseg : ∀ {a a' r : Value} {P : PathElems}, InitialViews D Δ Γv a a' → Read a P r →
      HiddenPathConds Γ «λ» a P →
      ∃ P' r', Read a' P' r' ∧ HiddenPathConds Γ «λ» a' P' ∧ InitialViews D Δ Γv r r' := by
    intro a a' r P hR hread hP
    obtain ⟨hmb, hrl⟩ := hP
    obtain ⟨u, hu, hrel_u⟩ := hR.read hread
    refine ⟨P, u, hu, ⟨?_, ?_⟩, hrel_u⟩
    case refine_1 =>
      intro P₁ P₂ ℓ' α₀ α τ_p_0 τ_p v_c hP hb
      obtain ⟨b, hb₀, hrel_b⟩ := hR.read_back hb
      obtain ⟨c', rfl, -⟩ := hrel_b.invert_back
      exact hmb P₁ P₂ ℓ' α₀ α τ_p_0 τ_p c' hP hb₀
    case refine_2 =>
      intro P₁ P₂ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs' hP hb
      obtain ⟨b, hb₀, hrel_b⟩ := hR.read_back hb
      obtain ⟨c', rfl, -⟩ := hrel_b.invert_back
      exact hrl P₁ P₂ res ℓ' α₀ α τ_p c' vis' β₀ β τ_f τs' hP hb₀
  have hcml : ∀ {vis : Bool} {ℓ : LoanId} {Α : BC.LftSet} {α : Option Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value} {w' : Value},
      InitialViews D Δ Γv (.cyclicMutLoan vis ℓ Α α τ_f τs) w' →
      ∃ vis' Α' α' τ_f' τs', w' = .cyclicMutLoan vis' ℓ Α' α' τ_f' τs' :=
    fun {vis _ Α α τ_f τs _} hR => ⟨vis, Α, α, τ_f, τs, hR.invert⟩
  have hcmb : ∀ {π : Path} {ℓ : LoanId} {Α : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value},
      EnvRead Ω π (.cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c) →
      ∃ π' Α' β' τ_p_0' τ_p' τ_c_0' τ_c' v_c',
        EnvRead Ω' π' (.cyclicMutBorrow ℓ Α' β' τ_p_0' τ_p' τ_c_0' τ_c' v_c') ∧
        InitialViews D Δ Γv v_c v_c' := by
    intro π ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c hb
    obtain ⟨w, hw, hrel⟩ := henv.read hb
    obtain ⟨d, rfl, hd⟩ := hrel.invert
    exact ⟨π, Α, β, τ_p_0, τ_p, τ_c_0, τ_c, d, hw, hd⟩
  have hcrb : ∀ {ℓ : LoanId} {Α : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
      {τ_f_0 τ_f τ_p : BC.Value} {τs : List BC.Value} {w' : Value},
      InitialViews D Δ Γv (.cyclicResBorrow ℓ Α β₀ β τ_f_0 τ_f τ_p τs) w' →
      ∃ Α' β' τ_f_0' τ_f' τ_p' τs', w' = .cyclicResBorrow ℓ Α' (id β₀) β' τ_f_0' τ_f' τ_p' τs' :=
    fun {_ Α _ β τ_f_0 τ_f τ_p τs _} hR => ⟨Α, β, τ_f_0, τ_f, τ_p, τs, hR.invert⟩
  have hcrl : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {Α : BC.LftSet} {β₀ β : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value} {v_c : Value},
      EnvRead Ω π (.cyclicResLoan vis ℓ Α β₀ β τ_f τs v_c) →
      ∃ π' vis' Α' β' τ_f' τs' v_c',
        EnvRead Ω' π' (.cyclicResLoan vis' ℓ Α' (id β₀) β' τ_f' τs' v_c') ∧
        InitialViews D Δ Γv v_c v_c' := by
    intro π vis ℓ Α β₀ β τ_f τs v_c hl
    obtain ⟨w, hw, hrel⟩ := henv.read hl
    obtain ⟨d, rfl, hd⟩ := hrel.invert
    exact ⟨π, vis, Α, β, τ_f, τs, d, hw, hd⟩
  exact h.transport id (InitialViews D Δ Γv) (InitialViews D Δ Γv) (fun _ h => h) hseg hcml
    hcmb hcrb hcrl ha

/-- The positional bounds of a shared loan are kept by an initial-view refinement, at the loan
    read at the same place. -/
theorem Value.BoundAtLoan.initialViews {D : BC.DeclCtx} {Δ : TyVarCtx} {Γv : LftCtx}
    {Ω Ω' : Env} (henv : Env.InitialViews D Δ Γv Ω Ω')
    (huniq : ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
      EnvRead Ω π v → EnvRead Ω π' v' → v.loanId = some ℓ → v'.loanId = some ℓ → π' = π)
    {U : List (Option Lifetime)} {π_l : Path} {vis : Bool} {ℓ : LoanId}
    {β : Option Lifetime} {c d : Value} (hl : EnvRead Ω π_l (.shrLoan vis ℓ β c))
    (hl' : EnvRead Ω' π_l (.shrLoan vis ℓ β d))
    (h : Value.BoundAtLoan Ω U (.shrLoan vis ℓ β c)) :
    Value.BoundAtLoan Ω' U (.shrLoan vis ℓ β d) := by
  obtain ⟨π_o, vis_o, ℓ_o, ρ_o, w, hr, hρo, hlog⟩ := h
  obtain ⟨o', hr', hrel⟩ := henv.read hr
  obtain ⟨w', rfl, -⟩ := hrel.invert
  refine ⟨π_o, vis_o, ℓ_o, ρ_o, w', hr', hρo, fun Γ ρ hρ => ?_⟩
  obtain ⟨x, hx, hRx⟩ := (hlog Γ ρ hρ).initialViews henv hrel
  obtain ⟨d', rfl, -⟩ := hRx.invert
  obtain ⟨π', hπ'⟩ := hx.envRead hr'
  obtain ⟨y, hy, hRy⟩ := henv.read_back hπ'
  obtain ⟨y', rfl, -⟩ := hRy.invert_back
  have hπ : π' = π_l := huniq hl hy rfl rfl
  subst hπ
  rw [EnvRead.det hπ' hl'] at hx
  exact hx

/-- Source-environment checks for each target binding suffice for global
    linkage after initial refinements. Only local target WF is assumed. -/
theorem Env.InitialViews.wellFormed
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (hΩ : Env.InitialViews D Δ Γ Ω Ω') (hwf : Env.WellFormed D Δ Γ Ω)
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
    sbToSl := ?_
    symbolicAgreement := fun hr hr' => by
      obtain ⟨old, ho, hrel⟩ := hΩ.read_back hr
      rw [hrel.invert_back] at ho
      obtain ⟨old', ho', hrel'⟩ := hΩ.read_back hr'
      rw [hrel'.invert_back] at ho'
      exact hwf.symbolicAgreement ho ho'
    symbolicConditionalAgreement := fun hr hr' => by
      obtain ⟨old, ho, hrel⟩ := hΩ.read_back hr
      rw [hrel.invert_back] at ho
      obtain ⟨old', ho', hrel'⟩ := hΩ.read_back hr'
      obtain ⟨child, he, hc⟩ := hrel'.invert_back
      rw [he] at ho'
      exact hwf.symbolicConditionalAgreement ho ho'
    conditionalAgreement := fun hr hr' => by
      obtain ⟨old, ho, hrel⟩ := hΩ.read_back hr
      obtain ⟨child, he, hc⟩ := hrel.invert_back
      rw [he] at ho
      obtain ⟨old', ho', hrel'⟩ := hΩ.read_back hr'
      obtain ⟨child', he', hc'⟩ := hrel'.invert_back
      rw [he'] at ho'
      exact hwf.conditionalAgreement ho ho'
    cmbContent := by
      intro π ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c hb
      obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
      obtain ⟨d, rfl, hd⟩ := hrel.cyclicBorrow_back
      obtain ⟨π_l, vis, α, τ_f, τs, hl, ht⟩ := hwf.cmbContent hb₀
      obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
      have heq := hloan.invert
      subst loan
      exact ⟨π_l, vis, α, τ_f, τs, hl', hd.hasType ht⟩
    crlContent := by
      intro π vis ℓ Α_c b₀ β f ts c hl
      obtain ⟨old, hl₀, hrel⟩ := hΩ.read_back hl
      obtain ⟨c₀, rfl, hc⟩ := hrel.invert_back
      obtain ⟨π_b, β_b, f_b_0, f_b, p, ts_b, hb, ht⟩ := hwf.crlContent hl₀
      obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
      have heq := hborrow.invert
      subst borrow
      exact ⟨π_b, β_b, f_b_0, f_b, p, ts_b, hb', hc.hasType ht⟩ }
  · intro π vis ℓ α₀ α τ_f τs hl
    obtain ⟨old, hl₀, hrel⟩ := hΩ.read_back hl
    have heq := hrel.loan_eq rfl (fun _ => rfl)
    subst old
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
    have heq := hrel.loan_eq rfl (fun _ => rfl)
    subst old
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, c, hb, ht⟩ := hwf.cmlToCmb hl₀
    obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
    obtain ⟨d, rfl, -⟩ := hborrow.invert
    exact ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, d, hb', ht⟩
  · intro π ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    obtain ⟨d, rfl, -⟩ := hrel.cyclicBorrow_back
    obtain ⟨π_l, vis, α, τ_f, τs, hl, ht⟩ := hwf.cmbToCml hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    have heq := hloan.invert
    subst loan
    exact ⟨π_l, vis, α, τ_f, τs, hl', ht⟩
  · intro π res vis ℓ a₀ b₀ β α p f ts c hl
    obtain ⟨old, hl₀, hrel⟩ := hΩ.read_back hl
    obtain ⟨c₀, rfl, hc⟩ := hrel.invert_back
    obtain ⟨π_b, res_b, α_b, β_b, p_b, f_b_0, f_b, ts_b, hb, hp, hf⟩ := hwf.rlToRb hl₀
    obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
    have heq := hborrow.invert
    subst borrow
    exact ⟨π_b, res_b, α_b, β_b, p_b, f_b_0, f_b, ts_b, hb', hp, hf⟩
  · intro π res_b ℓ a₀ α b₀ β p f₀ f ts hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    have heq : old = .resBorrow res_b ℓ a₀ α p ts b₀ β f₀ f := hrel.invert_back
    subst old
    obtain ⟨π_l, res, vis, α_l, β_l, p_l, f_l, ts_l, c, hl, hp, hf⟩ := hwf.rbToRl hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    obtain ⟨c', rfl, hc⟩ := hloan.invert
    exact ⟨π_l, res, vis, α_l, β_l, p_l, f_l, ts_l, c', hl', hp, hf⟩
  · intro π vis ℓ Α_c b₀ β f ts c hl
    obtain ⟨old, hl₀, hrel⟩ := hΩ.read_back hl
    obtain ⟨c₀, rfl, hc⟩ := hrel.invert_back
    obtain ⟨π_b, β_b, f_b_0, f_b, p, ts_b, hb, ht, hf⟩ := hwf.crlToCrb hl₀
    obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
    have heq := hborrow.invert
    subst borrow
    obtain ⟨τ_c, htc, hcc⟩ := ht
    exact ⟨π_b, β_b, f_b_0, f_b, p, ts_b, hb', ⟨τ_c, hc.hasType htc, hcc⟩, hf⟩
  · intro π ℓ Α_c b₀ β f₀ f p ts hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    have heq : old = .cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts := hrel.invert_back
    subst old
    obtain ⟨π_l, vis, β_l, f_l, ts_l, c, hl, ht, hf⟩ := hwf.crbToCrl hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    obtain ⟨c', rfl, hc⟩ := hloan.invert
    obtain ⟨τ_c, htc, hcc⟩ := ht
    exact ⟨π_l, vis, β_l, f_l, ts_l, c', hl', ⟨τ_c, hc.hasType htc, hcc⟩, hf⟩
  · intro π ℓ α₀ τ₀ α τ hb
    cases hb with
    | base hlook hr =>
        obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook
        obtain ⟨π_l, vis, β, c, hl, hle, U, hαU, hU, ht⟩ := hsb (b, _) hmem hr
        obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
        obtain ⟨d, rfl, hd⟩ := hloan.invert
        have hwout := Env.wellFormed_read_at (hD := hwf.declsWf) hbindings
          (hl'.append (.shrLoan rfl rfl (.base rfl rfl)))
        exact ⟨π_l, vis, β, d, hl', hle, U, hαU, hU.initialViews hΩ hwf.loanUnique hl hl',
          ht.map (fun _ hs => hd.satBelow hs) (fun _ hs => hd.satBelowBound hs)
            (fun _ hle h => (hd.mono hle).sharedSubtypeB
              (BC.ExtSubtypeMode.isShared_sharedExists _) hwout h)⟩

theorem Env.InitialViews.closedCycles
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    (hΩ : Env.InitialViews D Δ Γ Ω Ω') (hc : Env.ClosedCycles Ω) :
    Env.ClosedCycles Ω' := by
  constructor
  · intro π vis ℓ Α_c α τ_f τs hl
    obtain ⟨old, hl₀, hrel⟩ := hΩ.read_back hl
    have heq := hrel.loan_eq rfl (fun _ => rfl)
    subst old
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, c, hb, hprefix⟩ := hc.1 hl₀
    obtain ⟨borrow, hb', hborrow⟩ := hΩ.read hb
    obtain ⟨d, rfl, hd⟩ := hborrow.invert
    exact ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, d, hb', hprefix⟩
  · intro π ℓ Α_c b₀ β f₀ f p ts hb
    obtain ⟨old, hb₀, hrel⟩ := hΩ.read_back hb
    have heq : old = .cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts := hrel.invert_back
    subst old
    obtain ⟨π_l, vis, β_l, f_l, ts_l, c, hl, hprefix⟩ := hc.2 hb₀
    obtain ⟨loan, hl', hloan⟩ := hΩ.read hl
    obtain ⟨c', rfl, hc'⟩ := hloan.invert
    exact ⟨π_l, vis, β_l, f_l, ts_l, c', hl', hprefix⟩

/-- An initial-view refinement keeps every `OuterSharedLoans` walk: it keeps the runtime
    constructors and the metadata the walk inspects (visibility and lifetimes of shared
    loans, initial lifetimes of mutable borrows and reserved loans, the stored cyclic sets),
    and relates the children. -/
theorem OuterSharedLoans.initialViews {D : BC.DeclCtx} {Δ : TyVarCtx} {Γv Γ : LftCtx}
    {Ω Ω' : Env} (henv : Env.InitialViews D Δ Γv Ω Ω')
    {Α Α' : BC.LftSet} {π π' : Path} {v : Value} {P : Projs}
    (h : OuterSharedLoans Γ Ω Α π v P Α' π') :
    ∀ {w : Value}, InitialViews D Δ Γv v w → OuterSharedLoans Γ Ω' Α π w P Α' π' := by
  induction h with
  | base hP =>
      intro w _
      exact .base hP
  | ifThenElse hv _ ih =>
      intro w hw
      subst hv
      obtain ⟨d, rfl, hd⟩ := hw.invert
      exact .ifThenElse rfl (ih hd)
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
      obtain ⟨d, rfl, hd⟩ := hw.invert
      exact .enterVirtualMutLoan rfl (ih hd)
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
      obtain ⟨d, rfl, hd⟩ := hrel.invert
      exact .cyclicMutLoan rfl hb' (ih hd)
  | cyclicResBorrow hv hP hl _ ih =>
      intro w hw
      subst hv
      have hw' := hw.invert
      rw [hw']
      obtain ⟨l', hl', hrel⟩ := henv.read hl
      obtain ⟨d, rfl, hd⟩ := hrel.invert
      exact .cyclicResBorrow rfl hP hl' (ih hd)
  | enterVirtualBottom hv _ ih =>
      intro w hw
      subst hv
      obtain ⟨d, rfl, hd⟩ := hw.invert
      exact .enterVirtualBottom rfl (ih hd)
  | enterActivatedResBorrow hv _ ih =>
      intro w hw
      subst hv
      obtain ⟨d, rfl, hd⟩ := hw.invert
      exact .enterActivatedResBorrow rfl (ih hd)
  | enterResLoan hv _ ih =>
      intro w hw
      subst hv
      obtain ⟨d, rfl, hd⟩ := hw.invert
      exact .enterResLoan rfl (ih hd)
  | enterActivatedResLoan hv _ ih =>
      intro w hw
      subst hv
      obtain ⟨d, rfl, hd⟩ := hw.invert
      exact .enterActivatedResLoan rfl (ih hd)
  | enterGhost hv _ ih =>
      intro w hw
      subst hv
      obtain ⟨d, rfl, hd⟩ := hw.invert
      exact .enterGhost rfl (ih hd)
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
  | @fieldAdt _ _ _ _ _ _ _ _ _ _ _ _ _ f _ _ hv hget hP _ ih =>
      intro w hw
      subst hv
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

/-- An initial-view refinement keeps `cyclic_sets_covered`: its pairs are those of the
    source at the same places with the same stored sets, and the anchor walks carry over
    (`OuterSharedLoans.initialViews`). -/
theorem CyclicSetsCovered.initialViews {D : BC.DeclCtx} {Δ : TyVarCtx} {Γv Γ : LftCtx}
    {Ω Ω' : Env} (henv : Env.InitialViews D Δ Γv Ω Ω') (h : CyclicSetsCovered Γ Ω) :
    CyclicSetsCovered Γ Ω' := by
  constructor
  · intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c π_l vis α τ_f τs hb hl
    obtain ⟨b₀, hb₀, hbrel⟩ := henv.read_back hb
    obtain ⟨c, rfl, -⟩ := hbrel.invert_back
    obtain ⟨l₀, hl₀, hlrel⟩ := henv.read_back hl
    have hl₀' := hlrel.invert_back
    rw [hl₀'] at hl₀
    obtain ⟨π_src, v_src, P_src, Α_l, hsrc, hwalk, hcov⟩ :=
      h.1 π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c π_l vis α τ_f τs hb₀ hl₀
    obtain ⟨w_src, hw_src, hrel⟩ := henv.read hsrc
    exact ⟨π_src, w_src, P_src, Α_l, hw_src, hwalk.initialViews henv hrel, hcov⟩
  · intro π_l vis ℓ Α_c β₀ β τ_f τs v_c π_b β_b τ_b_0 τ_b τ_p τs' hl hb
    obtain ⟨l₀, hl₀, hlrel⟩ := henv.read_back hl
    obtain ⟨c, rfl, -⟩ := hlrel.invert_back
    obtain ⟨b₀, hb₀, hbrel⟩ := henv.read_back hb
    have hb₀' := hbrel.invert_back
    rw [hb₀'] at hb₀
    obtain ⟨π_src, v_src, P_src, Α_b, hsrc, hwalk, hcov⟩ :=
      h.2 π_l vis ℓ Α_c β₀ β τ_f τs c π_b β_b τ_b_0 τ_b τ_p τs' hl₀ hb₀
    obtain ⟨w_src, hw_src, hrel⟩ := henv.read hsrc
    exact ⟨π_src, w_src, P_src, Α_b, hw_src, hwalk.initialViews henv hrel, hcov⟩

/-- An initial-view refinement keeps the reserved borrows (same paths, same headers). -/
theorem InitialViews.rbsWithin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {c d : Value}
    (h : InitialViews D Δ Γ c d) : d.RBsWithin c := by
  intro P res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hr
  obtain ⟨y, hy, hrel⟩ := h.read_back hr
  have he : y = _ := hrel.invert_back
  subst he
  exact ⟨P, res, ℓ, α, τ_p, τ_s, β₀, β, τ_f_0, τ_f, rfl, hy⟩

/-- An initial-view refinement keeps `hidden_wf`: it keeps the ADT values (headers and hidden
    lists) at the same places, the hidden lifetimes of every binding and the BC views. -/
theorem HiddenWf.initialViews {D : BC.DeclCtx} {Δ : TyVarCtx} {Γv Γ : LftCtx}
    {Ω Ω' : Env} (henv : Env.InitialViews D Δ Γv Ω Ω') (h : HiddenWf D Γ Ω) :
    HiddenWf D Γ Ω' := by
  obtain ⟨hdecl, ⟨hnodup, hdisj, hsub⟩, hnamed, hrbs, hfv⟩ := h
  have back : ∀ {π : Path} {T n cons αs? τs vs ηs},
      EnvRead Ω' π (.adt T n cons αs? τs vs ηs) →
        ∃ vs₀, EnvRead Ω π (.adt T n cons αs? τs vs₀ ηs) := by
    intro π T n cons αs? τs vs ηs hr
    obtain ⟨v, hv, hrel⟩ := henv.read_back hr
    obtain ⟨cs, rfl, -⟩ := hrel.invert_back
    exact ⟨cs, hv⟩
  refine ⟨fun π T n cons αs? τs vs ηs hr => ?_, ⟨fun π T n cons αs? τs vs ηs hr => ?_,
    fun π π' T T' n n' cons cons' αs? αs'? τs τs' vs vs' ηs ηs' hr hr' hne => ?_, ?_⟩, ?_, ?_,
    Env.HiddenFutureViews.of_shells (h := hfv) fun {σ x} hr hx => ?_⟩
  rotate_right
  · obtain ⟨x₀, hx₀, hrel⟩ := henv.read_back hr
    cases x with
    | mutLoan | cyclicMutLoan | resBorrow | cyclicResBorrow =>
        have he : x₀ = _ := hrel.invert_back
        exact ⟨σ, x₀, hx₀, .same he.symm⟩
    | mutBorrow ℓ a₀ α p₀ p d =>
        obtain ⟨c, rfl, hc⟩ := hrel.invert_back
        exact ⟨σ, _, hx₀, .mutBorrow rfl rfl hc.rbsWithin⟩
    | cyclicMutBorrow ℓ Α_c β p₀ p t₀ t d =>
        obtain ⟨c, rfl, hc⟩ := hrel.invert_back
        exact ⟨σ, _, hx₀, .cyclicMutBorrow rfl rfl hc.rbsWithin⟩
    | virtualMutLoan a₀ α d f ts =>
        obtain ⟨c, rfl, hc⟩ := hrel.invert_back
        exact ⟨σ, _, hx₀, .virtualMutLoan rfl rfl hc.rbsWithin⟩
    | resLoan res ℓ a₀ α p d vis b₀ β f ts =>
        obtain ⟨c, rfl, hc⟩ := hrel.invert_back
        exact ⟨σ, _, hx₀, .resLoan rfl rfl hc.rbsWithin⟩
    | cyclicResLoan vis ℓ Α_c b₀ β f ts d =>
        obtain ⟨c, rfl, hc⟩ := hrel.invert_back
        exact ⟨σ, _, hx₀, .cyclicResLoan rfl rfl hc.rbsWithin⟩
    | activatedResBorrow α p β f d =>
        obtain ⟨c, rfl, hc⟩ := hrel.invert_back
        exact ⟨σ, _, hx₀, .activatedResBorrow rfl rfl (Or.inl rfl) hc.rbsWithin⟩
    | lit | var | tuple | deadMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
    | activatedResLoan | ghost | box | adt | bot | fnPtr | ifThenElse => exact hx.elim
  · obtain ⟨vs₀, hr₀⟩ := back hr
    exact hdecl π T n cons αs? τs vs₀ ηs hr₀
  · obtain ⟨vs₀, hr₀⟩ := back hr
    exact hnodup π T n cons αs? τs vs₀ ηs hr₀
  · obtain ⟨vs₀, hr₀⟩ := back hr
    obtain ⟨vs₀', hr₀'⟩ := back hr'
    exact hdisj π π' T T' n n' cons cons' αs? αs'? τs τs' vs₀ vs₀' ηs ηs' hr₀ hr₀' hne
  · refine Env.hiddenOf_toFinset_subset_iff.mpr (fun i w hl' => ?_)
    obtain ⟨v, hl, hrel⟩ := henv.lookup_back hl'
    rw [hrel.hiddenOf_eq]
    exact Env.hiddenOf_toFinset_subset_iff.mp hsub i v hl
  · intro x w hm
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    have hp := henv i
    rw [hi] at hp
    cases hget : Ω.bindings[i]? with
    | none =>
        rw [hget] at hp
        cases hp
    | some entry =>
        obtain ⟨b, v⟩ := entry
        rw [hget] at hp
        cases hp with
        | some hp =>
            obtain ⟨hb, hrel⟩ := hp
            simp only at hb hrel
            subst hb
            rw [hrel.toBC_eq]
            exact hnamed x v (List.mem_of_getElem? hget)
  · intro π res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hr
    obtain ⟨v, hv, hrel⟩ := henv.read_back hr
    have he : v = _ := hrel.invert_back
    subst he
    exact hrbs π res ℓ α₀ α τ_p τ_s β₀ β τ_f_0 τ_f hv

/-- An initial-view refinement keeps `hidden_constraints_valid`: the justifying shared loan,
    the ADT value below it and the mutable borrows / reserved loans on the way are read at
    the same places with the same lifetimes. -/
theorem HiddenConstraintsValid.initialViews {D : BC.DeclCtx} {Δ : TyVarCtx} {Γv Γ : LftCtx}
    {Ω Ω' : Env} (henv : Env.InitialViews D Δ Γv Ω Ω') (h : HiddenConstraintsValid Γ Ω) :
    HiddenConstraintsValid Γ Ω' := by
  intro c hc
  obtain ⟨π_l, vis, ℓ, ρ, v_l, v, hr, hle, ⟨T, n, cons, αs?, τs, vs, ηs, rfl, hη⟩, hlog⟩ := h c hc
  obtain ⟨w, hw, hrel⟩ := henv.read hr
  obtain ⟨w_l, rfl, hrel_l⟩ := hrel.invert
  obtain ⟨x, hx, hRx⟩ := hlog.initialViews henv hrel_l
  obtain ⟨ws, rfl, -⟩ := hRx.invert
  exact ⟨π_l, vis, ℓ, ρ, w_l, _, hw, hle, ⟨T, n, cons, αs?, τs, ws, ηs, rfl, hη⟩, hx⟩

end BorrowCheck.LLBCA

end
