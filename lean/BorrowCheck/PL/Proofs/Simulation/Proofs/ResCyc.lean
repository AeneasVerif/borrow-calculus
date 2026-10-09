module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.SkelRel

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Making a reserved loan cyclic (`Reorg-ReservedBorrow-Cyclic`)

The node step turns `RL ℓ₀ w τ` into `CRL ℓ₀ τ w'` and `RB ℓ₀ τ` into
`CRB ℓ₀ τ`. Both loans use the `loan` path element, so the skeleton is
unchanged. -/

variable {ℓ₀ : LLBC.LoanId}

/-- The node step of `Reorg-ReservedBorrow-Cyclic` for loan `ℓ₀`. -/
def ResStep (ℓ₀ : LLBC.LoanId) (v v' : LLBC.Value) : Prop :=
  (∃ w w' τ, v = .resLoan ℓ₀ w τ ∧ v' = .cyclicResLoan ℓ₀ τ w') ∨
    (∃ τ, v = .resBorrow ℓ₀ τ ∧ v' = .cyclicResBorrow ℓ₀ τ)

theorem ResStep.nodeStep (D : BC.DeclCtx) : NodeStep D (ResStep ℓ₀) where
  childPath := by
    rintro v v' (⟨w, w', τ, rfl, rfl⟩ | ⟨τ, rfl, rfl⟩) i
    · cases i with
      | zero => rfl
      | succ i => rfl
    · cases i with
      | zero => rfl
      | succ i => rfl
  layout := by
    rintro v v' (⟨w, w', τ, rfl, rfl⟩ | ⟨τ, rfl, rfl⟩) _ τ₀ hτ₀
    · exact ⟨τ₀, by simpa [LLBC.Value.layout] using hτ₀, .refl rfl⟩
    · exact ⟨τ₀, by simpa [LLBC.Value.layout] using hτ₀, .refl rfl⟩
  localLayout := by
    rintro v v' (⟨w, w', τ, rfl, rfl⟩ | ⟨τ, rfl, rfl⟩) ⟨_, hch⟩ hloc
    · exact (hch 0 (by simp [children])).compatible hloc
    · trivial
  loan := by
    rintro v v' (⟨w, w', τ, rfl, rfl⟩ | ⟨τ, rfl, rfl⟩)
    · rfl
    · rfl
  exclusive := by
    rintro v v' (⟨w, w', τ, rfl, rfl⟩ | ⟨τ, rfl, rfl⟩)
    · rfl
    · rfl
  exclusiveLoan := by
    rintro v v' (⟨w, w', τ, rfl, rfl⟩ | ⟨τ, rfl, rfl⟩)
    · rfl
    · rfl
  currentId := by
    rintro v v' (⟨w, w', τ, rfl, rfl⟩ | ⟨τ, rfl, rfl⟩)
    · rfl
    · rfl
  hasField := by
    rintro v v' (⟨w, w', τ, rfl, rfl⟩ | ⟨τ, rfl, rfl⟩) i
    · exact ⟨not_hasField_of (fun _ h => by cases h) (fun _ _ _ _ h => by cases h),
        not_hasField_of (fun _ h => by cases h) (fun _ _ _ _ h => by cases h)⟩
    · exact ⟨not_hasField_of (fun _ h => by cases h) (fun _ _ _ _ h => by cases h),
        not_hasField_of (fun _ h => by cases h) (fun _ _ _ _ h => by cases h)⟩
  transparentLoan := by
    rintro v v' (⟨w, w', τ, rfl, rfl⟩ | ⟨τ, rfl, rfl⟩)
    · exact iff_of_true (Or.inr (Or.inr ⟨_, _, _, rfl⟩)) (Or.inr (Or.inl ⟨_, _, _, rfl⟩))
    · exact iff_of_false
        (not_transparentLoan_of (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
        (fun _ _ _ h => by cases h))
        (not_transparentLoan_of (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
        (fun _ _ _ h => by cases h))
  concrete := by
    rintro v v' (⟨w, w', τ, rfl, rfl⟩ | ⟨τ, rfl, rfl⟩) h
    · exact h.elim
    · trivial
  notPinned := by
    rintro v v' (⟨w, w', τ, rfl, rfl⟩ | ⟨τ, rfl, rfl⟩)
    · exact ⟨id, id⟩
    · exact ⟨id, id⟩
  notShrBorrow := by
    rintro v v' (⟨w, w', τ, rfl, rfl⟩ | ⟨τ, rfl, rfl⟩) ℓ' τ' h
    · cases h
    · cases h

/-- `v'` is `v` with some reserved loans and borrows `ℓ₀` made cyclic. -/
abbrev ResCyc (ℓ₀ : LLBC.LoanId) : LLBC.Value → LLBC.Value → Prop :=
  Skel (ResStep ℓ₀) NoJump

/-- `v` is neither `RL ℓ₀ w τ` nor `RB ℓ₀ τ`. -/
def NoRes (ℓ₀ : LLBC.LoanId) (v : LLBC.Value) : Prop :=
  (∀ w τ, v ≠ .resLoan ℓ₀ w τ) ∧ (∀ τ, v ≠ .resBorrow ℓ₀ τ)

/-! ## Node inversions -/

theorem ResStep.resLoan_node {ℓ : LLBC.LoanId} {w v' : LLBC.Value} {τ : BC.Value}
    (h : NodeCase (ResStep ℓ₀) NoJump (.resLoan ℓ w τ) v') :
    ℓ = ℓ₀ ∧ ∃ w', v' = .cyclicResLoan ℓ τ w' ∧ ResCyc ℓ₀ w w' := by
  obtain ⟨hN, hlen, hch⟩ := h
  rcases hN with ⟨w₁, w', τ₁, hv, hv'⟩ | ⟨τ₁, hv, _⟩
  · cases hv
    subst hv'
    exact ⟨rfl, w', rfl, hch 0 (by simp [children])⟩
  · cases hv

theorem ResStep.resBorrow_node {ℓ : LLBC.LoanId} {v' : LLBC.Value} {τ : BC.Value}
    (h : NodeCase (ResStep ℓ₀) NoJump (.resBorrow ℓ τ) v') :
    ℓ = ℓ₀ ∧ v' = .cyclicResBorrow ℓ τ := by
  obtain ⟨hN, _⟩ := h
  rcases hN with ⟨w₁, w', τ₁, hv, _⟩ | ⟨τ₁, hv, hv'⟩
  · cases hv
  · cases hv
    exact ⟨rfl, hv'⟩

theorem ResStep.not_cyclicResLoan {ℓ : LLBC.LoanId} {w v' : LLBC.Value} {τ : BC.Value}
    (h : ResStep ℓ₀ (.cyclicResLoan ℓ τ w) v') : False := by
  rcases h with ⟨_, _, _, hv, _⟩ | ⟨_, hv, _⟩
  · cases hv
  · cases hv

theorem ResStep.not_cyclicResBorrow {ℓ : LLBC.LoanId} {v' : LLBC.Value} {τ : BC.Value}
    (h : ResStep ℓ₀ (.cyclicResBorrow ℓ τ) v') : False := by
  rcases h with ⟨_, _, _, hv, _⟩ | ⟨_, hv, _⟩
  · cases hv
  · cases hv

theorem ResCyc.resLoan_bwd {ℓ : LLBC.LoanId} {w' x : LLBC.Value} {τ : BC.Value}
    (h : ResCyc ℓ₀ x (.resLoan ℓ w' τ)) : ∃ w, x = .resLoan ℓ w τ := by
  cases h with
  | refl hv => exact ⟨w', hv.symm⟩
  | jump hJ => exact hJ.elim
  | node hN =>
      rcases hN with ⟨_, _, _, _, hv'⟩ | ⟨_, _, hv'⟩
      · cases hv'
      · cases hv'
  | resLoan hv hv' =>
      cases hv'
      exact ⟨_, hv⟩
  | tuple _ hv' | adt _ hv' | mutBorrow _ hv' | cyclicMutBorrow _ hv' | shrLoan _ hv'
  | cyclicResLoan _ hv' | box _ hv' =>
      cases hv'

theorem ResCyc.resBorrow_bwd {ℓ : LLBC.LoanId} {x : LLBC.Value} {τ : BC.Value}
    (h : ResCyc ℓ₀ x (.resBorrow ℓ τ)) : x = .resBorrow ℓ τ := by
  cases h with
  | refl hv => exact hv.symm
  | jump hJ => exact hJ.elim
  | node hN =>
      rcases hN with ⟨_, _, _, _, hv'⟩ | ⟨_, _, hv'⟩
      · cases hv'
      · cases hv'
  | tuple _ hv' | adt _ hv' | mutBorrow _ hv' | cyclicMutBorrow _ hv' | shrLoan _ hv'
  | resLoan _ hv' | cyclicResLoan _ hv' | box _ hv' =>
      cases hv'

/-! ## Obligations -/

theorem ResCyc.linked {D : BC.DeclCtx} {v_l v'_l v_b v'_b : LLBC.Value}
    (hl : ResCyc ℓ₀ v_l v'_l) (hb : ResCyc ℓ₀ v_b v'_b) (hnl : NoRes ℓ₀ v'_l)
    (hnb : NoRes ℓ₀ v'_b) (h : Linked D v_l v_b) : Linked D v'_l v'_b := by
  have hns := ResStep.nodeStep (ℓ₀ := ℓ₀) D
  cases h with
  | mutLoan hvl hvb hc =>
      subst hvl hvb
      rcases hb.mutBorrow_fwd hns with ⟨w', hb', hw⟩ | hJ
      · rcases hl.mutLoan_fwd hns with hl' | hJ
        · exact .mutLoan hl' hb' (hw.compatible hns hc)
        · exact hJ.elim
      · exact hJ.elim
  | cyclicMutLoan hvl hvb hc =>
      subst hvl hvb
      rcases hb.cyclicMutBorrow_fwd hns with ⟨w', hb', hw⟩ | hJ
      · rcases hl.cyclicMutLoan_fwd hns with hl' | hJ
        · exact .cyclicMutLoan hl' hb' (hw.compatible hns hc)
        · exact hJ.elim
      · exact hJ.elim
  | resLoan hvl hvb hτ hc =>
      subst hvl hvb
      rcases hl.resLoan_fwd with ⟨w', hl', hw⟩ | hnc | hJ
      · rcases hb.resBorrow_fwd with hb' | hnc | hJ
        · exact .resLoan hl' hb' hτ (hw.compatible hns hc)
        · obtain ⟨hℓ, _⟩ := ResStep.resBorrow_node hnc
          subst hℓ
          exact absurd hl' (hnl.1 _ _)
        · exact hJ.elim
      · obtain ⟨hℓ, w', hl', hw⟩ := ResStep.resLoan_node hnc
        subst hℓ
        rcases hb.resBorrow_fwd with hb' | hnc' | hJ
        · exact absurd hb' (hnb.2 _)
        · exact .cyclicResLoan hl' (ResStep.resBorrow_node hnc').2 hτ (hw.compatible hns hc)
        · exact hJ.elim
      · exact hJ.elim
  | cyclicResLoan hvl hvb hτ hc =>
      subst hvl hvb
      rcases hl.cyclicResLoan_fwd with ⟨w', hl', hw⟩ | ⟨hN, _⟩ | hJ
      · rcases hb.cyclicResBorrow_fwd with hb' | ⟨hN, _⟩ | hJ
        · exact .cyclicResLoan hl' hb' hτ (hw.compatible hns hc)
        · exact hN.not_cyclicResBorrow.elim
        · exact hJ.elim
      · exact hN.not_cyclicResLoan.elim
      · exact hJ.elim

/-- Rebuilding the relation at a node made cyclic: `Rel-ReservedLoan` becomes
    `Rel-CyclicReservedLoan` and `Rel-ReservedBorrow` becomes
    `Rel-CyclicReservedBorrow`. -/
theorem ResCyc.relNode {D : BC.DeclCtx} {H : Heap} {σ : IdSubst} {Ω Ω' : LLBC.Env}
    (hΩ : EnvSkel (ResStep ℓ₀) NoJump Ω Ω') (hside : ∀ ρ v, LLBC.EnvRead Ω' ρ v → NoRes ℓ₀ v)
    {n : Nat} {π : Path} {v_l : Value} {X X' : LLBC.Value}
    (hnc : NodeCase (ResStep ℓ₀) NoJump X X') (hnd : SideDeep (NoRes ℓ₀) X')
    (h : RelF (SkelM D H Ω' σ (ResStep ℓ₀) NoJump (NoRes ℓ₀))
      (SkelMS D H Ω' σ (ResStep ℓ₀) NoJump (NoRes ℓ₀)) D H Ω σ n π v_l X) :
    Rel D H Ω' σ n π v_l X' := by
  have hns := ResStep.nodeStep (ℓ₀ := ℓ₀) D
  have hX := hnc.1
  rcases hX with ⟨w, w', τ, hX, hX'⟩ | ⟨τ, hX, hX'⟩
  · subst hX
    obtain ⟨_, w'', hX'', hw⟩ := ResStep.resLoan_node hnc
    subst hX''
    cases h with
    | zero hm => exact .zero hm
    | resLoan hm hr hσ hrel hc =>
        cases hr
        have he : ResCyc ℓ₀ (.resLoan ℓ₀ w τ) (.cyclicResLoan ℓ₀ τ w'') :=
          .node hnc.1 hnc.2.1 hnc.2.2
        exact .cyclicResLoan hm rfl hσ
          (hrel _ hw (hnd.read (.cyclicResLoan rfl rfl (.base rfl rfl))))
          (hc.layRel (he.layRel hns (fun h => (h : False).elim)))
    | literal _ _ hr | fnPtr _ _ hr | tuple _ _ hr | adt _ _ hr | bottom _ hr | shrLoan _ hr | mutLoan _ hr
    | mutBorrow _ _ hr | shrBorrow _ _ hr | resBorrow _ _ hr | cyclicMutLoan _ hr
    | cyclicMutBorrow _ hr | cyclicResLoan _ hr | cyclicResBorrow _ _ hr | box _ _ hr =>
        cases hr
  · subst hX hX'
    cases h with
    | zero hm => exact .zero hm
    | resBorrow hm hl hr hσ hloan hheap hcompat hrel hc =>
        cases hr
        obtain ⟨w', hloan', hw⟩ := hΩ.read_fwd hns.childPath hloan
        rcases hw.resLoan_fwd with ⟨v_r', hw', _⟩ | hnc' | hJ
        · subst hw'
          exact absurd rfl ((hside _ _ hloan').1 _ _)
        · obtain ⟨_, v_r', hw', hv⟩ := ResStep.resLoan_node hnc'
          subst hw'
          have he : ResCyc ℓ₀ (.resBorrow ℓ₀ τ) (.cyclicResBorrow ℓ₀ τ) :=
            .node hnc.1 hnc.2.1 hnc.2.2
          exact .cyclicResBorrow hm hl rfl hσ hloan' hheap hcompat
            (hrel _ hv ((SideDeep.ofEnv hside hloan').read
              (.cyclicResLoan rfl rfl (.base rfl rfl))))
            (hc.layRel (he.layRel hns (fun h => (h : False).elim)))
        · exact hJ.elim
    | literal _ _ hr | fnPtr _ _ hr | tuple _ _ hr | adt _ _ hr | bottom _ hr | shrLoan _ hr | mutLoan _ hr
    | mutBorrow _ _ hr | shrBorrow _ _ hr | resLoan _ hr | cyclicMutLoan _ hr
    | cyclicMutBorrow _ hr | cyclicResLoan _ hr | cyclicResBorrow _ _ hr | box _ _ hr =>
        cases hr

/-- `Reorg-ReservedBorrow-Cyclic` preserves the simulation invariant. -/
theorem sim_resCyc {D : BC.DeclCtx} {S : State} {Ω Ω' : LLBC.Env} {π_l : LLBC.Path}
    {Pi_b : LLBC.PathElems} {v_c v'_c : LLBC.Value} {τ_l τ_b : BC.Value}
    (hl : LLBC.EnvRead Ω π_l (.resLoan ℓ₀ v_c τ_l))
    (hb : LLBC.Read v_c Pi_b (.resBorrow ℓ₀ τ_b))
    (hwv : LLBC.Write v_c Pi_b (.cyclicResBorrow ℓ₀ τ_b) v'_c)
    (hw : LLBC.EnvWrite Ω π_l (.cyclicResLoan ℓ₀ τ_l v'_c) Ω')
    (hinv : EnvInv D Ω ∧ S.Closed ∧ ∃ σ : IdSubst, Separated S.env Ω σ ∧
      ∀ n, EnvRel D S.heap Ω σ n S.env Ω) :
    EnvInv D Ω' ∧ S.Closed ∧ ∃ σ : IdSubst, Separated S.env Ω' σ ∧
      ∀ n, EnvRel D S.heap Ω' σ n S.env Ω' := by
  obtain ⟨henv, hclosed, σ, hsep, hrel⟩ := hinv
  have hns := ResStep.nodeStep (ℓ₀ := ℓ₀) D
  have hvc : ResCyc ℓ₀ v_c v'_c :=
    Write.skel hwv hb (.node (Or.inr ⟨τ_b, rfl, rfl⟩) rfl (fun i hi => by simp [children] at hi))
  have hΩ : EnvSkel (ResStep ℓ₀) NoJump Ω Ω' :=
    EnvWrite.skel hl hw (.node (Or.inl ⟨v_c, v'_c, τ_l, rfl, rfl⟩) rfl (fun i hi => by
      simp only [children, List.length_singleton, Nat.lt_one_iff] at hi
      subst hi
      exact hvc))
  have hnew : LLBC.EnvRead Ω' π_l (.cyclicResLoan ℓ₀ τ_l v'_c) := EnvWrite.read_self hw
  have hno : ∀ ρ v, LLBC.EnvRead Ω' ρ v → NoRes ℓ₀ v := by
    intro ρ v hr
    constructor
    · intro w τ hv
      subst hv
      obtain ⟨x, hx, hex⟩ := hΩ.read_bwd hns.childPath hr
      obtain ⟨w₀, hx'⟩ := ResCyc.resLoan_bwd hex
      subst hx'
      have hρ := henv.loanUnique _ _ _ _ ℓ₀ hx hl rfl rfl
      subst hρ
      cases LLBC.EnvRead.deterministic hr hnew
    · intro τ hv
      subst hv
      obtain ⟨x, hx, hex⟩ := hΩ.read_bwd hns.childPath hr
      have hx' := ResCyc.resBorrow_bwd hex
      subst hx'
      have hold : LLBC.EnvRead Ω (π_l ++ (LLBC.PathElem.loan :: Pi_b)) (.resBorrow ℓ₀ τ_b) :=
        hl.append (.resLoan rfl rfl hb)
      have hρ := henv.exclusiveUnique _ _ _ _ ℓ₀ hx hold rfl rfl
      subst hρ
      have hnew' : LLBC.EnvRead Ω' (π_l ++ (LLBC.PathElem.loan :: Pi_b))
          (.cyclicResBorrow ℓ₀ τ_b) :=
        hnew.append (.cyclicResLoan rfl rfl (Write.read_self hwv))
      cases LLBC.EnvRead.deterministic hr hnew'
  have hnd : ∀ i v, Ω'.lookup i = some v → SideDeep (NoRes ℓ₀) v := by
    intro i v hv Q w hQ
    exact hno ⟨i, Q⟩ w (.base hv hQ)
  refine ⟨henv.skel hns (NoRes ℓ₀) hΩ hno
      (fun hl hb hnl hnb hlink => ResCyc.linked hl hb hnl hnb hlink),
    hclosed, σ, hsep.skel hns hΩ, fun n => ?_⟩
  refine EnvRel.skel (fun h => Rel.skel hns hΩ hno ?_ ?_
    (fun hnc hnd' hf => ResCyc.relNode hΩ hno hnc hnd' hf) h) (hrel n) _ hΩ hnd
  · intro ℓ v w' τ τ_r hnc hs
    obtain ⟨hℓ, _⟩ := ResStep.resLoan_node hnc
    subst hℓ
    exact hs.2 τ_r rfl
  · intro ℓ v w' τ τ_r hnc _
    exact hnc.1.not_cyclicResLoan

end BorrowCheck.PL.Sim

end
