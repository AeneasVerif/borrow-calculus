module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.Borrow
public import BorrowCheck.PL.Proofs.Simulation.Proofs.MoveRoot

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Reserved borrows (`Rv-ReservedBorrow`)

The reserved loan is created in two steps: the shared-borrow step writes `SL ℓ v_c`
at `π` and pushes the root `SB ℓ τ` (`VInv.shrBorrowStep`'s construction), then a
relabelling turns `SL ℓ v_c` into `RL ℓ v_c τ` and the root into `RB ℓ τ`. Paths are
unchanged: both loans are transparent with child path `loan`, and the roots are leaves.
The old environment `Ω₁ = Ω_s, tmp ↦ SB ℓ τ` and the new one `Ω₂ = Ω', tmp ↦ RB ℓ τ`
are related path by path: below the root by `RbRel` (the jump `SL ℓ v_c ↦ RL ℓ v_c τ`),
at the root by `SB ℓ τ ↦ RB ℓ τ`. -/

variable {D : BC.DeclCtx}

/-! ## LLBC writes -/

theorem llbcWrite_exists {v x w : LLBC.Value} {P : LLBC.PathElems} (h : LLBC.Read v P x) :
    ∃ v', LLBC.Write v P w v' := by
  induction h with
  | base hP _ =>
      subst hP
      exact ⟨w, .base rfl rfl⟩
  | derefBox hv hP _ ih =>
      obtain ⟨v', hv'⟩ := ih
      exact ⟨_, .derefBox hv hP rfl hv'⟩
  | mutBorrow hv hP _ ih =>
      obtain ⟨v', hv'⟩ := ih
      exact ⟨_, .mutBorrow hv hP rfl hv'⟩
  | shrLoan hv hP _ ih =>
      obtain ⟨v', hv'⟩ := ih
      exact ⟨_, .shrLoan hv hP rfl hv'⟩
  | cyclicMutBorrow hv hP _ ih =>
      obtain ⟨v', hv'⟩ := ih
      exact ⟨_, .cyclicMutBorrow hv hP rfl hv'⟩
  | resLoan hv hP _ ih =>
      obtain ⟨v', hv'⟩ := ih
      exact ⟨_, .resLoan hv hP rfl hv'⟩
  | cyclicResLoan hv hP _ ih =>
      obtain ⟨v', hv'⟩ := ih
      exact ⟨_, .cyclicResLoan hv hP rfl hv'⟩
  | fieldTuple hv hf hP _ ih =>
      obtain ⟨v', hv'⟩ := ih
      exact ⟨_, .fieldTuple hv hf hP rfl hv'⟩
  | fieldAdt hv hf hP _ ih =>
      obtain ⟨v', hv'⟩ := ih
      exact ⟨_, .fieldAdt hv hf hP rfl hv'⟩

theorem llbcWrite_twice {v a b v₁ v₂ : LLBC.Value} {P : LLBC.PathElems}
    (h : LLBC.Write v P a v₁) : LLBC.Write v₁ P b v₂ → LLBC.Write v P b v₂ := by
  induction h generalizing v₂ with
  | base hP hv =>
      subst hP hv
      intro h'
      cases h' with
      | base _ hv' => exact .base rfl hv'
      | derefBox _ hP' | mutBorrow _ hP' | shrLoan _ hP' | cyclicMutBorrow _ hP' | resLoan _ hP'
      | cyclicResLoan _ hP' | fieldTuple _ _ hP' | fieldAdt _ _ hP' => cases hP'
  | derefBox hv hP hv₁ _ ih =>
      subst hv hP hv₁
      intro h'
      cases h' with
      | derefBox hv' hP' hv₂ hw' =>
          cases hv'
          cases hP'
          exact .derefBox rfl rfl hv₂ (ih hw')
      | base hP' => cases hP'
      | mutBorrow hv' | shrLoan hv' | cyclicMutBorrow hv' | resLoan hv' | cyclicResLoan hv'
      | fieldTuple hv' | fieldAdt hv' => cases hv'
  | mutBorrow hv hP hv₁ _ ih =>
      subst hv hP hv₁
      intro h'
      cases h' with
      | mutBorrow hv' hP' hv₂ hw' =>
          cases hv'
          cases hP'
          exact .mutBorrow rfl rfl hv₂ (ih hw')
      | base hP' => cases hP'
      | derefBox hv' | shrLoan hv' | cyclicMutBorrow hv' | resLoan hv' | cyclicResLoan hv'
      | fieldTuple hv' | fieldAdt hv' => cases hv'
  | shrLoan hv hP hv₁ _ ih =>
      subst hv hP hv₁
      intro h'
      cases h' with
      | shrLoan hv' hP' hv₂ hw' =>
          cases hv'
          cases hP'
          exact .shrLoan rfl rfl hv₂ (ih hw')
      | base hP' => cases hP'
      | derefBox hv' | mutBorrow hv' | cyclicMutBorrow hv' | resLoan hv' | cyclicResLoan hv'
      | fieldTuple hv' | fieldAdt hv' => cases hv'
  | cyclicMutBorrow hv hP hv₁ _ ih =>
      subst hv hP hv₁
      intro h'
      cases h' with
      | cyclicMutBorrow hv' hP' hv₂ hw' =>
          cases hv'
          cases hP'
          exact .cyclicMutBorrow rfl rfl hv₂ (ih hw')
      | base hP' => cases hP'
      | derefBox hv' | mutBorrow hv' | shrLoan hv' | resLoan hv' | cyclicResLoan hv'
      | fieldTuple hv' | fieldAdt hv' => cases hv'
  | resLoan hv hP hv₁ _ ih =>
      subst hv hP hv₁
      intro h'
      cases h' with
      | resLoan hv' hP' hv₂ hw' =>
          cases hv'
          cases hP'
          exact .resLoan rfl rfl hv₂ (ih hw')
      | base hP' => cases hP'
      | derefBox hv' | mutBorrow hv' | shrLoan hv' | cyclicMutBorrow hv' | cyclicResLoan hv'
      | fieldTuple hv' | fieldAdt hv' => cases hv'
  | cyclicResLoan hv hP hv₁ _ ih =>
      subst hv hP hv₁
      intro h'
      cases h' with
      | cyclicResLoan hv' hP' hv₂ hw' =>
          cases hv'
          cases hP'
          exact .cyclicResLoan rfl rfl hv₂ (ih hw')
      | base hP' => cases hP'
      | derefBox hv' | mutBorrow hv' | shrLoan hv' | cyclicMutBorrow hv' | resLoan hv'
      | fieldTuple hv' | fieldAdt hv' => cases hv'
  | fieldTuple hv hf hP hv₁ _ ih =>
      subst hv hP hv₁
      intro h'
      cases h' with
      | fieldTuple hv' hf' hP' hv₂ hw' =>
          cases hv'
          cases hP'
          have hfl : _ < _ := (List.getElem?_eq_some_iff.mp hf).1
          rw [List.getElem?_set_self hfl] at hf'
          cases hf'
          subst hv₂
          exact .fieldTuple rfl hf rfl (by rw [List.set_set]) (ih hw')
      | base hP' => cases hP'
      | derefBox hv' | mutBorrow hv' | shrLoan hv' | cyclicMutBorrow hv' | resLoan hv'
      | cyclicResLoan hv' | fieldAdt hv' => cases hv'
  | fieldAdt hv hf hP hv₁ _ ih =>
      subst hv hP hv₁
      intro h'
      cases h' with
      | fieldAdt hv' hf' hP' hv₂ hw' =>
          cases hv'
          cases hP'
          have hfl : _ < _ := (List.getElem?_eq_some_iff.mp hf).1
          rw [List.getElem?_set_self hfl] at hf'
          cases hf'
          subst hv₂
          exact .fieldAdt rfl hf rfl (by rw [List.set_set]) (ih hw')
      | base hP' => cases hP'
      | derefBox hv' | mutBorrow hv' | shrLoan hv' | cyclicMutBorrow hv' | resLoan hv'
      | cyclicResLoan hv' | fieldTuple hv' => cases hv'
theorem llbcWrite_det {v w v₁ : LLBC.Value} {P : LLBC.PathElems} (h : LLBC.Write v P w v₁) :
    ∀ {v₂ : LLBC.Value}, LLBC.Write v P w v₂ → v₁ = v₂ := by
  induction h with
  | base hP hv =>
      subst hP hv
      intro v₂ h'
      cases h' with
      | base _ hv' => exact hv'.symm
      | derefBox _ hP' | mutBorrow _ hP' | shrLoan _ hP' | cyclicMutBorrow _ hP' | resLoan _ hP'
      | cyclicResLoan _ hP' | fieldTuple _ _ hP' | fieldAdt _ _ hP' => cases hP'
  | derefBox hv hP hv₁ _ ih =>
      subst hv hP hv₁
      intro v₂ h'
      cases h' with
      | derefBox hv' hP' hv₂ hw' =>
          cases hv'
          cases hP'
          subst hv₂
          rw [ih hw']
      | base hP' => cases hP'
      | mutBorrow hv' | shrLoan hv' | cyclicMutBorrow hv' | resLoan hv' | cyclicResLoan hv'
      | fieldTuple hv' | fieldAdt hv' => cases hv'
  | mutBorrow hv hP hv₁ _ ih =>
      subst hv hP hv₁
      intro v₂ h'
      cases h' with
      | mutBorrow hv' hP' hv₂ hw' =>
          cases hv'
          cases hP'
          subst hv₂
          rw [ih hw']
      | base hP' => cases hP'
      | derefBox hv' | shrLoan hv' | cyclicMutBorrow hv' | resLoan hv' | cyclicResLoan hv'
      | fieldTuple hv' | fieldAdt hv' => cases hv'
  | shrLoan hv hP hv₁ _ ih =>
      subst hv hP hv₁
      intro v₂ h'
      cases h' with
      | shrLoan hv' hP' hv₂ hw' =>
          cases hv'
          cases hP'
          subst hv₂
          rw [ih hw']
      | base hP' => cases hP'
      | derefBox hv' | mutBorrow hv' | cyclicMutBorrow hv' | resLoan hv' | cyclicResLoan hv'
      | fieldTuple hv' | fieldAdt hv' => cases hv'
  | cyclicMutBorrow hv hP hv₁ _ ih =>
      subst hv hP hv₁
      intro v₂ h'
      cases h' with
      | cyclicMutBorrow hv' hP' hv₂ hw' =>
          cases hv'
          cases hP'
          subst hv₂
          rw [ih hw']
      | base hP' => cases hP'
      | derefBox hv' | mutBorrow hv' | shrLoan hv' | resLoan hv' | cyclicResLoan hv'
      | fieldTuple hv' | fieldAdt hv' => cases hv'
  | resLoan hv hP hv₁ _ ih =>
      subst hv hP hv₁
      intro v₂ h'
      cases h' with
      | resLoan hv' hP' hv₂ hw' =>
          cases hv'
          cases hP'
          subst hv₂
          rw [ih hw']
      | base hP' => cases hP'
      | derefBox hv' | mutBorrow hv' | shrLoan hv' | cyclicMutBorrow hv' | cyclicResLoan hv'
      | fieldTuple hv' | fieldAdt hv' => cases hv'
  | cyclicResLoan hv hP hv₁ _ ih =>
      subst hv hP hv₁
      intro v₂ h'
      cases h' with
      | cyclicResLoan hv' hP' hv₂ hw' =>
          cases hv'
          cases hP'
          subst hv₂
          rw [ih hw']
      | base hP' => cases hP'
      | derefBox hv' | mutBorrow hv' | shrLoan hv' | cyclicMutBorrow hv' | resLoan hv'
      | fieldTuple hv' | fieldAdt hv' => cases hv'
  | fieldTuple hv hf hP hv₁ _ ih =>
      subst hv hP hv₁
      intro v₂ h'
      cases h' with
      | fieldTuple hv' hf' hP' hv₂ hw' =>
          cases hv'
          cases hP'
          rw [hf] at hf'
          cases hf'
          subst hv₂
          rw [ih hw']
      | base hP' => cases hP'
      | derefBox hv' | mutBorrow hv' | shrLoan hv' | cyclicMutBorrow hv' | resLoan hv'
      | cyclicResLoan hv' | fieldAdt hv' => cases hv'
  | fieldAdt hv hf hP hv₁ _ ih =>
      subst hv hP hv₁
      intro v₂ h'
      cases h' with
      | fieldAdt hv' hf' hP' hv₂ hw' =>
          cases hv'
          cases hP'
          rw [hf] at hf'
          cases hf'
          subst hv₂
          rw [ih hw']
      | base hP' => cases hP'
      | derefBox hv' | mutBorrow hv' | shrLoan hv' | cyclicMutBorrow hv' | resLoan hv'
      | cyclicResLoan hv' | fieldTuple hv' => cases hv'

/-- Writing `ML` over the reserved loan written at the same path is writing `ML`. -/
theorem EnvWrite.resThenMut {Ω Ω_r Ω' : LLBC.Env} {π : LLBC.Path} {a b : LLBC.Value}
    (hr : LLBC.EnvWrite Ω π a Ω_r) (hw : LLBC.EnvWrite Ω π b Ω') : LLBC.EnvWrite Ω_r π b Ω' := by
  cases hr with
  | @base v₀ v₁ hl hwr he =>
      subst he
      cases hw with
      | @base v₀' v' hl' hwr' he' =>
          rw [hl] at hl'
          cases hl'
          obtain ⟨v₂, hv₂⟩ := llbcWrite_exists (w := b) (Write.read_self hwr)
          have hdet := llbcWrite_det (llbcWrite_twice hwr hv₂) hwr'
          subst hdet he'
          refine .base (lookup_update_self hl) hv₂ ?_
          apply Env.ext_elems
          rw [update_elems, update_elems, update_elems, List.modify_modify_eq]
          congr 1
          funext e
          cases e with
          | binding b u => rfl
          | frame => rfl

theorem EnvWrite.root {Ω : LLBC.Env} {b : LLBC.Binder} {x y : LLBC.Value} :
    LLBC.EnvWrite (Ω.cons b x) ⟨0, []⟩ y (Ω.cons b y) := by
  refine .base (v := x) (by simp [LLBC.Env.lookup, LLBC.Env.cons]) (.base rfl rfl) ?_
  apply Env.ext_elems
  rw [update_elems]
  rfl

/-- The jump of the relabelling below the root. -/
def RbJ (ℓ : LLBC.LoanId) (v_c : LLBC.Value) (τ : BC.Value) (u u' : LLBC.Value) : Prop :=
  u = .shrLoan ℓ v_c ∧ u' = .resLoan ℓ v_c τ

/-- The relation between old and new values below the root. -/
abbrev RbRel (ℓ : LLBC.LoanId) (v_c : LLBC.Value) (τ : BC.Value) :
    LLBC.Value → LLBC.Value → Prop :=
  Skel NoNode (RbJ ℓ v_c τ)

/-- The relation between old and new values at a common path: below the root, a
    congruence step of `RbRel` or the jump; at the root, `SB ℓ τ ↦ RB ℓ τ`. -/
def RbB (ℓ : LLBC.LoanId) (v_c : LLBC.Value) (τ : BC.Value) (w w' : LLBC.Value) : Prop :=
  SkelRoot (RbRel ℓ v_c τ) w w' ∨ RbJ ℓ v_c τ w w' ∨ (w = .shrBorrow ℓ τ ∧ w' = .resBorrow ℓ τ)

section Values

variable {ℓ : LLBC.LoanId} {v_c : LLBC.Value} {τ : BC.Value}

theorem RbRel.childRel {v v' : LLBC.Value} (h : RbRel ℓ v_c τ v v') :
    (∃ hlen : (children v).length = (children v').length,
      ∀ i (hi : i < (children v).length),
        RbRel ℓ v_c τ ((children v)[i]) ((children v')[i]'(hlen ▸ hi))) ∧
      ∀ i, childPath v' i = childPath v i := by
  rcases h.cases_root with hroot | ⟨hN, _⟩ | ⟨hv, hv'⟩
  · exact hroot.childRel (fun _ => .refl rfl)
  · exact (hN : False).elim
  · subst hv hv'
    refine ⟨⟨rfl, fun i _ => .refl rfl⟩, fun i => ?_⟩
    cases i with
    | zero => rfl
    | succ i => rfl

theorem RbRel.read_bwd {v v' x' : LLBC.Value} {Q : LLBC.PathElems}
    (he : RbRel ℓ v_c τ v v') (hr : LLBC.Read v' Q x') :
    ∃ x, LLBC.Read v Q x ∧ RbRel ℓ v_c τ x x' := by
  induction Q generalizing v v' x' with
  | nil =>
      have hx := read_nil_inv hr
      subst hx
      exact ⟨v, .base rfl rfl, he⟩
  | cons e Q ih =>
      obtain ⟨i, hi, hc, hr'⟩ := read_cons_inv hr
      obtain ⟨⟨hlen, hch⟩, hcpv⟩ := RbRel.childRel he
      have hi' : i < (children v).length := hlen ▸ hi
      obtain ⟨x, hx, hxx⟩ := ih (hch i hi') hr'
      exact ⟨x, read_cons hi' ((hcpv i).symm.trans hc) hx, hxx⟩

theorem RbRel.read_fwd {v v' x : LLBC.Value} {Q : LLBC.PathElems}
    (he : RbRel ℓ v_c τ v v') (hr : LLBC.Read v Q x) :
    ∃ x', LLBC.Read v' Q x' ∧ RbRel ℓ v_c τ x x' := by
  induction Q generalizing v v' x with
  | nil =>
      have hx := read_nil_inv hr
      subst hx
      exact ⟨v', .base rfl rfl, he⟩
  | cons e Q ih =>
      obtain ⟨i, hi, hc, hr'⟩ := read_cons_inv hr
      obtain ⟨⟨hlen, hch⟩, hcpv⟩ := RbRel.childRel he
      obtain ⟨x', hx', hxx⟩ := ih (hch i hi) hr'
      exact ⟨x', read_cons (hlen ▸ hi) ((hcpv i).trans hc) hx', hxx⟩

theorem RbRel.envRead_bwd {Ω Ω' : LLBC.Env} (h : EnvSkel NoNode (RbJ ℓ v_c τ) Ω Ω')
    {ρ : LLBC.Path} {w' : LLBC.Value} (hr : LLBC.EnvRead Ω' ρ w') :
    ∃ w, LLBC.EnvRead Ω ρ w ∧ RbRel ℓ v_c τ w w' := by
  cases hr with
  | base hl hread =>
      obtain ⟨v, hl', hv⟩ := elemsSkel_lookup_bwd h hl
      obtain ⟨w, hread', hw⟩ := RbRel.read_bwd hv hread
      exact ⟨w, .base hl' hread', hw⟩

theorem RbRel.envRead_fwd {Ω Ω' : LLBC.Env} (h : EnvSkel NoNode (RbJ ℓ v_c τ) Ω Ω')
    {ρ : LLBC.Path} {w : LLBC.Value} (hr : LLBC.EnvRead Ω ρ w) :
    ∃ w', LLBC.EnvRead Ω' ρ w' ∧ RbRel ℓ v_c τ w w' := by
  cases hr with
  | base hl hread =>
      obtain ⟨v', hl', hv⟩ := elemsSkel_lookup_fwd h hl
      obtain ⟨w', hread', hw⟩ := RbRel.read_fwd hv hread
      exact ⟨w', .base hl' hread', hw⟩

theorem RbRel.rbB {w w' : LLBC.Value} (h : RbRel ℓ v_c τ w w') : RbB ℓ v_c τ w w' := by
  rcases h.cases_root with hroot | ⟨hN, _⟩ | hJ
  · exact .inl hroot
  · exact (hN : False).elim
  · exact .inr (.inl hJ)

theorem RbB.loan_eq {w w' : LLBC.Value} (h : RbB ℓ v_c τ w w') : loan w' = loan w := by
  rcases h with hroot | ⟨hv, hv'⟩ | ⟨hv, hv'⟩
  · cases hroot with
    | refl hv => rw [hv]
    | tuple hv hv' | adt hv hv' | mutBorrow hv hv' | cyclicMutBorrow hv hv' | shrLoan hv hv'
    | resLoan hv hv' | cyclicResLoan hv hv' | box hv hv' =>
        subst hv hv'
        rfl
  · subst hv hv'
    rfl
  · subst hv hv'
    rfl

theorem RbB.hasField_bwd {w w' : LLBC.Value} {i : Nat} (h : RbB ℓ v_c τ w w')
    (hf : HasField w' i) : HasField w i := by
  rcases h with hroot | ⟨_, hv'⟩ | ⟨_, hv'⟩
  · cases hroot with
    | refl hv =>
        subst hv
        exact hf
    | tuple hv hv' hlen =>
        subst hv hv'
        rcases hf with ⟨vs', hv', hi⟩ | ⟨T, c, τs, vs', hv', hi⟩
        · cases hv'
          exact .inl ⟨_, rfl, hlen ▸ hi⟩
        · cases hv'
    | adt hv hv' hlen =>
        subst hv hv'
        rcases hf with ⟨vs', hv', hi⟩ | ⟨T, c, τs, vs', hv', hi⟩
        · cases hv'
        · cases hv'
          exact .inr ⟨_, _, _, _, rfl, hlen ▸ hi⟩
    | mutBorrow _ hv' | cyclicMutBorrow _ hv' | shrLoan _ hv' | resLoan _ hv'
    | cyclicResLoan _ hv' | box _ hv' =>
        subst hv'
        exact absurd hf (not_hasField_of (fun _ h => by cases h) (fun _ _ _ _ h => by cases h))
  · subst hv'
    exact absurd hf (not_hasField_of (fun _ h => by cases h) (fun _ _ _ _ h => by cases h))
  · subst hv'
    exact absurd hf (not_hasField_of (fun _ h => by cases h) (fun _ _ _ _ h => by cases h))

theorem RbB.hasField_fwd {w w' : LLBC.Value} {i : Nat} (h : RbB ℓ v_c τ w w')
    (hf : HasField w i) : HasField w' i := by
  rcases h with hroot | ⟨hv, _⟩ | ⟨hv, _⟩
  · cases hroot with
    | refl hv =>
        subst hv
        exact hf
    | tuple hv hv' hlen =>
        subst hv hv'
        rcases hf with ⟨vs, hv, hi⟩ | ⟨T, c, τs, vs, hv, hi⟩
        · cases hv
          exact .inl ⟨_, rfl, hlen ▸ hi⟩
        · cases hv
    | adt hv hv' hlen =>
        subst hv hv'
        rcases hf with ⟨vs, hv, hi⟩ | ⟨T, c, τs, vs, hv, hi⟩
        · cases hv
        · cases hv
          exact .inr ⟨_, _, _, _, rfl, hlen ▸ hi⟩
    | mutBorrow hv | cyclicMutBorrow hv | shrLoan hv | resLoan hv | cyclicResLoan hv | box hv =>
        subst hv
        exact absurd hf (not_hasField_of (fun _ h => by cases h) (fun _ _ _ _ h => by cases h))
  · subst hv
    exact absurd hf (not_hasField_of (fun _ h => by cases h) (fun _ _ _ _ h => by cases h))
  · subst hv
    exact absurd hf (not_hasField_of (fun _ h => by cases h) (fun _ _ _ _ h => by cases h))

theorem RbB.transparentLoan_bwd {w w' : LLBC.Value} (h : RbB ℓ v_c τ w w')
    (ht : TransparentLoan w') : TransparentLoan w := by
  rcases h with hroot | ⟨hv, _⟩ | ⟨_, hv'⟩
  · cases hroot with
    | refl hv =>
        subst hv
        exact ht
    | shrLoan hv => exact .inl ⟨_, _, hv⟩
    | resLoan hv => exact .inr (.inl ⟨_, _, _, hv⟩)
    | cyclicResLoan hv => exact .inr (.inr ⟨_, _, _, hv⟩)
    | tuple _ hv' | adt _ hv' | mutBorrow _ hv' | cyclicMutBorrow _ hv' | box _ hv' =>
        subst hv'
        exact absurd ht (not_transparentLoan_of (fun _ _ h => by cases h)
          (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
  · exact .inl ⟨_, _, hv⟩
  · subst hv'
    exact absurd ht (not_transparentLoan_of (fun _ _ h => by cases h)
      (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h))

theorem RbB.transparentLoan_fwd {w w' : LLBC.Value} (h : RbB ℓ v_c τ w w')
    (ht : TransparentLoan w) : TransparentLoan w' := by
  rcases h with hroot | ⟨_, hv'⟩ | ⟨hv, _⟩
  · cases hroot with
    | refl hv =>
        subst hv
        exact ht
    | shrLoan _ hv' => exact .inl ⟨_, _, hv'⟩
    | resLoan _ hv' => exact .inr (.inl ⟨_, _, _, hv'⟩)
    | cyclicResLoan _ hv' => exact .inr (.inr ⟨_, _, _, hv'⟩)
    | tuple hv | adt hv | mutBorrow hv | cyclicMutBorrow hv | box hv =>
        subst hv
        exact absurd ht (not_transparentLoan_of (fun _ _ h => by cases h)
          (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
  · exact .inr (.inl ⟨_, _, _, hv'⟩)
  · subst hv
    exact absurd ht (not_transparentLoan_of (fun _ _ h => by cases h)
      (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h))

theorem RbB.concreteCell_bwd {w w' : LLBC.Value} (h : RbB ℓ v_c τ w w')
    (hc : ConcreteCell w') : ConcreteCell w := by
  rcases h with hroot | ⟨_, hv'⟩ | ⟨hv, _⟩
  · cases hroot with
    | refl hv =>
        subst hv
        exact hc
    | tuple hv | adt hv | mutBorrow hv | cyclicMutBorrow hv | box hv =>
        subst hv
        trivial
    | shrLoan _ hv' | resLoan _ hv' | cyclicResLoan _ hv' =>
        subst hv'
        exact hc.elim
  · subst hv'
    exact hc.elim
  · subst hv
    trivial

theorem RbB.read_bwd {w w' x' : LLBC.Value} {e : LLBC.PathElem} (h : RbB ℓ v_c τ w w')
    (hr : LLBC.Read w' [e] x') : ∃ x, LLBC.Read w [e] x := by
  rcases h with hroot | ⟨hv, hv'⟩ | ⟨_, hv'⟩
  · exact hroot.read_bwd (fun _ => .refl rfl) hr
  · subst hv hv'
    obtain ⟨i, hi, hc, _⟩ := read_cons_inv hr
    simp only [children, List.length_singleton, Nat.lt_one_iff] at hi
    subst hi
    simp only [childPath, Option.some.injEq] at hc
    subst hc
    exact ⟨_, .shrLoan rfl rfl (.base rfl rfl)⟩
  · subst hv'
    obtain ⟨i, hi, _⟩ := read_cons_inv hr
    simp [children] at hi

theorem RbB.read_fwd {w w' x : LLBC.Value} {e : LLBC.PathElem} (h : RbB ℓ v_c τ w w')
    (hr : LLBC.Read w [e] x) : ∃ x', LLBC.Read w' [e] x' := by
  rcases h with hroot | ⟨hv, hv'⟩ | ⟨hv, _⟩
  · obtain ⟨⟨hlen, _⟩, hcp⟩ := hroot.childRel (fun _ => .refl rfl)
    obtain ⟨j, hj, hcj, _⟩ := read_cons_inv hr
    exact ⟨_, read_cons (hlen ▸ hj) ((hcp j).trans hcj) (.base rfl rfl)⟩
  · subst hv hv'
    obtain ⟨i, hi, hc, _⟩ := read_cons_inv hr
    simp only [children, List.length_singleton, Nat.lt_one_iff] at hi
    subst hi
    simp only [childPath, Option.some.injEq] at hc
    subst hc
    exact ⟨_, .resLoan rfl rfl (.base rfl rfl)⟩
  · subst hv
    obtain ⟨i, hi, _⟩ := read_cons_inv hr
    simp [children] at hi

end Values

theorem RbB.root_of_new {ℓ : LLBC.LoanId} {v_c : LLBC.Value} {τ : BC.Value} {w w' : LLBC.Value}
    (h : RbB ℓ v_c τ w w') (hne : w' ≠ .resLoan ℓ v_c τ) (hne' : w' ≠ .resBorrow ℓ τ) :
    SkelRoot (RbRel ℓ v_c τ) w w' := by
  rcases h with hroot | ⟨_, hv'⟩ | ⟨_, hv'⟩
  · exact hroot
  · exact absurd hv' hne
  · exact absurd hv' hne'

theorem RbB.root_of_old {ℓ : LLBC.LoanId} {v_c : LLBC.Value} {τ : BC.Value} {w w' : LLBC.Value}
    (h : RbB ℓ v_c τ w w') (hne : w ≠ .shrLoan ℓ v_c) (hne' : w ≠ .shrBorrow ℓ τ) :
    SkelRoot (RbRel ℓ v_c τ) w w' := by
  rcases h with hroot | ⟨hv, _⟩ | ⟨hv, _⟩
  · exact hroot
  · exact absurd hv hne
  · exact absurd hv hne'

theorem RbB.exclusive' {ℓ : LLBC.LoanId} {v_c : LLBC.Value} {τ : BC.Value} {w w' : LLBC.Value}
    (he : RbB ℓ v_c τ w w') {ℓ' : LLBC.LoanId} (hl : exclusive w' = some ℓ') :
    exclusive w = some ℓ' ∨ (w = .shrBorrow ℓ τ ∧ ℓ' = ℓ) := by
  rcases he with hroot | ⟨_, hv'⟩ | ⟨hv, hv'⟩
  · cases hroot with
    | refl hv =>
        subst hv
        exact .inl hl
    | tuple hv hv' | adt hv hv' | mutBorrow hv hv' | cyclicMutBorrow hv hv' | shrLoan hv hv'
    | resLoan hv hv' | cyclicResLoan hv hv' | box hv hv' =>
        subst hv hv'
        exact .inl hl
  · subst hv'
    cases hl
  · subst hv hv'
    cases hl
    exact .inr ⟨rfl, rfl⟩

theorem read_leaf {x y : LLBC.Value} {X : LLBC.PathElems} (h : LLBC.Read x X y)
    (hc : children x = []) : X = [] ∧ y = x := by
  cases X with
  | nil => exact ⟨rfl, read_nil_inv h⟩
  | cons e X =>
      obtain ⟨i, hi, _⟩ := read_cons_inv h
      simp [hc] at hi

/-! ## The setup -/

/-- The facts of the relabelling: `Ω_s` holds `SL ℓ v_c` at `π` and `Ω'` holds
    `RL ℓ v_c τ` there instead; `Ω_s` has no shared borrow of `ℓ`. -/
structure RbSetup (D : BC.DeclCtx) (Ω_s Ω' : LLBC.Env) (tmp : String) (π : LLBC.Path)
    (ℓ : LLBC.LoanId) (v_c : LLBC.Value) (τ : BC.Value) : Prop where
  inv : EnvInv D (Ω_s.cons (.named tmp) (.shrBorrow ℓ τ))
  sl : LLBC.EnvRead Ω_s π (.shrLoan ℓ v_c)
  w : LLBC.EnvWrite Ω_s π (.resLoan ℓ v_c τ) Ω'
  noSB : ∀ ρ τ', ¬ LLBC.EnvRead Ω_s ρ (.shrBorrow ℓ τ')
  hc : v_c.Compatible D τ
  wf : ∀ b v, (b, v) ∈ Ω'.bindings → LayoutWf D v

namespace RbSetup

variable {Ω_s Ω' : LLBC.Env} {tmp : String} {π : LLBC.Path} {ℓ : LLBC.LoanId}
  {v_c : LLBC.Value} {τ : BC.Value}

theorem skel (h : RbSetup D Ω_s Ω' tmp π ℓ v_c τ) : EnvSkel NoNode (RbJ ℓ v_c τ) Ω_s Ω' :=
  EnvWrite.skel h.sl h.w (.jump ⟨rfl, rfl⟩)

theorem newRL (h : RbSetup D Ω_s Ω' tmp π ℓ v_c τ) :
    LLBC.EnvRead Ω' π (.resLoan ℓ v_c τ) :=
  EnvWrite.read_self h.w

theorem hjl (h : RbSetup D Ω_s Ω' tmp π ℓ v_c τ) {u u' : LLBC.Value} (hJ : RbJ ℓ v_c τ u u') :
    LayRel D u u' := by
  obtain ⟨hu, hu'⟩ := hJ
  subst hu hu'
  intro τ₀ hτ₀
  obtain ⟨τ_c, hτc, hcc⟩ := h.hc
  have hτc' : v_c.layout D = some τ_c := hτc
  have hτ₀' : v_c.layout D = some τ₀ := by simpa [LLBC.Value.layout] using hτ₀
  rw [hτc'] at hτ₀'
  cases hτ₀'
  exact ⟨τ, by simp [LLBC.Value.layout], hcc⟩

theorem bwd (h : RbSetup D Ω_s Ω' tmp π ℓ v_c τ) {ρ : LLBC.Path} {w' : LLBC.Value}
    (hr : LLBC.EnvRead (Ω'.cons (.named tmp) (.resBorrow ℓ τ)) ρ w') :
    ∃ w, LLBC.EnvRead (Ω_s.cons (.named tmp) (.shrBorrow ℓ τ)) ρ w ∧ RbB ℓ v_c τ w w' := by
  rcases EnvRead.cons_cases hr with ⟨X, rfl, hX⟩ | ⟨ρ₀, rfl, h₀⟩
  · obtain ⟨rfl, rfl⟩ := read_leaf hX rfl
    exact ⟨_, root_read _ _ _, .inr (.inr ⟨rfl, rfl⟩)⟩
  · obtain ⟨w, hw, he⟩ := RbRel.envRead_bwd h.skel h₀
    exact ⟨w, hw.shift, RbRel.rbB he⟩

theorem fwd (h : RbSetup D Ω_s Ω' tmp π ℓ v_c τ) {ρ : LLBC.Path} {w : LLBC.Value}
    (hr : LLBC.EnvRead (Ω_s.cons (.named tmp) (.shrBorrow ℓ τ)) ρ w) :
    ∃ w', LLBC.EnvRead (Ω'.cons (.named tmp) (.resBorrow ℓ τ)) ρ w' ∧ RbB ℓ v_c τ w w' := by
  rcases EnvRead.cons_cases hr with ⟨X, rfl, hX⟩ | ⟨ρ₀, rfl, h₀⟩
  · obtain ⟨rfl, rfl⟩ := read_leaf hX rfl
    exact ⟨_, root_read _ _ _, .inr (.inr ⟨rfl, rfl⟩)⟩
  · obtain ⟨w', hw', he⟩ := RbRel.envRead_fwd h.skel h₀
    exact ⟨w', hw'.shift, RbRel.rbB he⟩

/-- The only loan `ℓ` of the old environment is the shared loan at `π`. -/
theorem loanAt (h : RbSetup D Ω_s Ω' tmp π ℓ v_c τ) {ρ : LLBC.Path} {w : LLBC.Value}
    (hr : LLBC.EnvRead (Ω_s.cons (.named tmp) (.shrBorrow ℓ τ)) ρ w) (hl : loan w = some ℓ) :
    ρ = shift π ∧ w = .shrLoan ℓ v_c := by
  have he := h.inv.loanUnique _ _ _ _ ℓ hr h.sl.shift hl rfl
  subst he
  exact ⟨rfl, LLBC.EnvRead.deterministic hr h.sl.shift⟩

theorem noExclLoan (h : RbSetup D Ω_s Ω' tmp π ℓ v_c τ) {ρ : LLBC.Path} {w : LLBC.Value}
    (hr : LLBC.EnvRead (Ω_s.cons (.named tmp) (.shrBorrow ℓ τ)) ρ w)
    (hl : exclusiveLoan w = some ℓ) : False := by
  obtain ⟨_, hw⟩ := h.loanAt hr (exclusiveLoan_loan hl)
  subst hw
  cases hl

theorem noExcl (h : RbSetup D Ω_s Ω' tmp π ℓ v_c τ) {ρ : LLBC.Path} {w : LLBC.Value}
    (hr : LLBC.EnvRead (Ω_s.cons (.named tmp) (.shrBorrow ℓ τ)) ρ w)
    (hl : exclusive w = some ℓ) : False := by
  obtain ⟨ρ_l, v_l, hl', hlink⟩ := h.inv.exclusiveLinked _ w ℓ hr hl
  obtain ⟨ℓ', hxl, _, hxb⟩ := hlink.ids
  rw [hl] at hxb
  cases hxb
  exact h.noExclLoan hl' hxl

theorem sbRoot (h : RbSetup D Ω_s Ω' tmp π ℓ v_c τ) {ρ : LLBC.Path} {τ' : BC.Value}
    (hr : LLBC.EnvRead (Ω_s.cons (.named tmp) (.shrBorrow ℓ τ)) ρ (.shrBorrow ℓ τ')) :
    ρ = ⟨0, []⟩ := by
  rcases EnvRead.cons_cases hr with ⟨X, rfl, hX⟩ | ⟨ρ₀, rfl, h₀⟩
  · obtain ⟨rfl, _⟩ := read_leaf hX rfl
    rfl
  · exact (h.noSB _ _ h₀).elim

theorem layoutWf (h : RbSetup D Ω_s Ω' tmp π ℓ v_c τ) (b : LLBC.Binder) (v : LLBC.Value)
    (hm : (b, v) ∈ (Ω'.cons (.named tmp) (.resBorrow ℓ τ)).bindings) : LayoutWf D v := by
  simp only [LLBC.Env.cons, LLBC.Env.bindings, List.filterMap_cons, List.mem_cons,
    Prod.mk.injEq] at hm
  rcases hm with ⟨_, rfl⟩ | hm
  · exact .intro ⟨.mutBorrow LLBC.erasedLifetime τ τ, by simp [LLBC.Value.layout]⟩
      (fun _ hu => by cases hu) trivial
  · exact h.wf b v hm

theorem loanUnique (h : RbSetup D Ω_s Ω' tmp π ℓ v_c τ) (ρ ρ' : LLBC.Path) (v v' : LLBC.Value)
    (ℓ' : LLBC.LoanId) (hr : LLBC.EnvRead (Ω'.cons (.named tmp) (.resBorrow ℓ τ)) ρ v)
    (hr' : LLBC.EnvRead (Ω'.cons (.named tmp) (.resBorrow ℓ τ)) ρ' v')
    (hl : loan v = some ℓ') (hl' : loan v' = some ℓ') : ρ = ρ' := by
  obtain ⟨w, hw, he⟩ := h.bwd hr
  obtain ⟨w', hw', he'⟩ := h.bwd hr'
  rw [he.loan_eq] at hl
  rw [he'.loan_eq] at hl'
  exact h.inv.loanUnique _ _ _ _ ℓ' hw hw' hl hl'

theorem envInv (h : RbSetup D Ω_s Ω' tmp π ℓ v_c τ)
    (hacyc : ∀ ℓ' k, BorrowDep (Ω'.cons (.named tmp) (.resBorrow ℓ τ)) ℓ' ℓ' k → 0 < k) :
    EnvInv D (Ω'.cons (.named tmp) (.resBorrow ℓ τ)) where
  layoutWf := h.layoutWf
  loanUnique := h.loanUnique
  exclusiveUnique ρ₁ ρ₂ u₁ u₂ ℓ' hr₁ hr₂ hl₁ hl₂ := by
    obtain ⟨w₁, hw₁, he₁⟩ := h.bwd hr₁
    obtain ⟨w₂, hw₂, he₂⟩ := h.bwd hr₂
    rcases RbB.exclusive' he₁ hl₁ with hx₁ | ⟨hw₁e, hℓ₁⟩
    · rcases RbB.exclusive' he₂ hl₂ with hx₂ | ⟨_, hℓ₂⟩
      · exact h.inv.exclusiveUnique _ _ _ _ ℓ' hw₁ hw₂ hx₁ hx₂
      · subst hℓ₂
        exact (h.noExcl hw₁ hx₁).elim
    · subst hℓ₁ hw₁e
      rcases RbB.exclusive' he₂ hl₂ with hx₂ | ⟨hw₂e, _⟩
      · exact (h.noExcl hw₂ hx₂).elim
      · subst hw₂e
        rw [h.sbRoot hw₁, h.sbRoot hw₂]
  exclusiveLoanLinked ρ v_l ℓ' hr hl := by
    obtain ⟨w, hw, he⟩ := h.bwd hr
    rcases he with hroot | ⟨hv, hv'⟩ | ⟨_, hv'⟩
    · have hl₀ := Agree.exclusiveLoan (D := D) (N := NoNode) (J := RbJ ℓ v_c τ) (.inl hroot) hl
      obtain ⟨ρ_b, v_b, hb, hlink⟩ := h.inv.exclusiveLoanLinked _ w ℓ' hw hl₀
      obtain ⟨v_b', hb', heb⟩ := h.fwd hb
      obtain ⟨ℓ₀, _, _, hxb⟩ := hlink.ids
      have hroot_b := heb.root_of_old (fun he => by subst he; cases hxb)
        (fun he => by subst he; cases hxb)
      exact ⟨ρ_b, v_b', hb', Linked.skelRoot (NoNode.nodeStep D) h.hjl hroot hroot_b hlink⟩
    · subst hv hv'
      exact ⟨⟨0, []⟩, _, root_read _ _ _, .resLoan rfl rfl (.refl rfl) h.hc⟩
    · subst hv'
      cases hl
  exclusiveLinked ρ v_b ℓ' hr hl := by
    obtain ⟨w, hw, he⟩ := h.bwd hr
    rcases he with hroot | ⟨_, hv'⟩ | ⟨hv, hv'⟩
    · have hl₀ := Agree.exclusive (D := D) (N := NoNode) (J := RbJ ℓ v_c τ) (.inl hroot) hl
      obtain ⟨ρ_l, v_l, hl', hlink⟩ := h.inv.exclusiveLinked _ w ℓ' hw hl₀
      obtain ⟨v_l', hl'', hel⟩ := h.fwd hl'
      obtain ⟨ℓ₀, hxl, _, _⟩ := hlink.ids
      have hroot_l := hel.root_of_old (fun he => by subst he; cases hxl)
        (fun he => by subst he; cases hxl)
      exact ⟨ρ_l, v_l', hl'', Linked.skelRoot (NoNode.nodeStep D) h.hjl hroot_l hroot hlink⟩
    · subst hv'
      cases hl
    · subst hv hv'
      cases hl
      exact ⟨shift π, _, h.newRL.shift, .resLoan rfl rfl (.refl rfl) h.hc⟩
  shrBorrowLoan ρ_b ρ_l ℓ' τ' v_l hb hl hloan := by
    obtain ⟨w_b, hw_b, he_b⟩ := h.bwd hb
    have hrb := he_b.root_of_new (fun he => by cases he) (fun he => by cases he)
    have hwb : w_b = .shrBorrow ℓ' τ' :=
      Agree.shrBorrow (D := D) (N := NoNode) (J := RbJ ℓ v_c τ) (.inl hrb)
    subst hwb
    have hℓ : ℓ' ≠ ℓ := by
      intro he
      subst he
      have h0 := h.sbRoot hw_b
      subst h0
      cases LLBC.EnvRead.deterministic hb (root_read _ _ _)
    obtain ⟨w_l, hw_l, he_l⟩ := h.bwd hl
    have hloan₀ : loan w_l = some ℓ' := by
      rw [← he_l.loan_eq]
      exact hloan
    obtain ⟨x, hx, hcx⟩ := h.inv.shrBorrowLoan _ _ ℓ' τ' w_l hw_b hw_l hloan₀
    subst hx
    have hrl := he_l.root_of_old (fun he => by cases he; exact hℓ rfl) (fun he => by cases he)
    obtain ⟨x', hx', hc'⟩ :=
      (Agree.ops (NoNode.nodeStep D) h.hjl).shrLoan (Or.inl hrl) hloan
    exact ⟨x', hx', hc' τ' hcx⟩
  boxUnique ρ₁ ρ₂ b u₁ u₂ hr₁ hr₂ := by
    obtain ⟨w₁, hw₁, he₁⟩ := h.bwd hr₁
    obtain ⟨w₂, hw₂, he₂⟩ := h.bwd hr₂
    obtain ⟨x₁, hx₁, _⟩ := Agree.box (D := D) (N := NoNode) (J := RbJ ℓ v_c τ)
      (.inl (he₁.root_of_new (fun he => by cases he) (fun he => by cases he)))
    obtain ⟨x₂, hx₂, _⟩ := Agree.box (D := D) (N := NoNode) (J := RbJ ℓ v_c τ)
      (.inl (he₂.root_of_new (fun he => by cases he) (fun he => by cases he)))
    subst hx₁ hx₂
    exact h.inv.boxUnique _ _ _ _ _ hw₁ hw₂
  acyclic := hacyc

end RbSetup

/-! ## Acyclicity -/

theorem current_excl {u c : LLBC.Value} {a : LLBC.LoanId} (h : current u = some (a, c)) :
    exclusive u = some a ∨ exclusiveLoan u = some a := by
  cases u with
  | mutBorrow | cyclicMutBorrow =>
      simp only [current, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      exact .inl rfl
  | resLoan | cyclicResLoan =>
      simp only [current, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      exact .inr rfl
  | lit | tuple | mutLoan | cyclicMutLoan | resBorrow | cyclicResBorrow | shrLoan | shrBorrow
  | box | adt | bot | fnPtr => cases h

section Acyclic

variable {Ω₁ : LLBC.Env} {ℓ : LLBC.LoanId} {v_c : LLBC.Value}

/-- In the old environment, `a` reaches the shared loan `SL ℓ v_c` at zero weight. -/
def RbTo (Ω₁ : LLBC.Env) (ℓ : LLBC.LoanId) (v_c : LLBC.Value) (a : LLBC.LoanId) : Prop :=
  ∃ a' ρ_h u c Pi, (a = a' ∨ BorrowDep Ω₁ a a' 0) ∧ LLBC.EnvRead Ω₁ ρ_h u ∧
    current u = some (a', c) ∧ LLBC.Read c Pi (.shrLoan ℓ v_c) ∧ pathDerefCount Pi = 0

/-- In the old environment, the content `v_c` of the shared loan reaches `b` at zero
    weight. -/
def RbFrom (Ω₁ : LLBC.Env) (v_c : LLBC.Value) (b : LLBC.LoanId) : Prop :=
  ∃ b' Pi w, LLBC.Read v_c Pi w ∧ exclusiveLoan w = some b' ∧ pathDerefCount Pi = 0 ∧
    (b' = b ∨ BorrowDep Ω₁ b' b 0)

theorem RbTo.dep {a c : LLBC.LoanId} (hd : BorrowDep Ω₁ a c 0) (ht : RbTo Ω₁ ℓ v_c c) :
    RbTo Ω₁ ℓ v_c a := by
  obtain ⟨a', ρ_h, u, x, Pi, hc, hr, hcur, hP, hd0⟩ := ht
  refine ⟨a', ρ_h, u, x, Pi, .inr ?_, hr, hcur, hP, hd0⟩
  rcases hc with rfl | hc
  · exact hd
  · exact .trans hd hc rfl

theorem RbFrom.dep {b c : LLBC.LoanId} (hf : RbFrom Ω₁ v_c c) (hd : BorrowDep Ω₁ c b 0) :
    RbFrom Ω₁ v_c b := by
  obtain ⟨b', Pi, w, hP, hex, hd0, hc⟩ := hf
  refine ⟨b', Pi, w, hP, hex, hd0, .inr ?_⟩
  rcases hc with rfl | hc
  · exact hd
  · exact .trans hc hd rfl

theorem rb_compose {a b : LLBC.LoanId} (ht : RbTo Ω₁ ℓ v_c a) (hf : RbFrom Ω₁ v_c b) :
    BorrowDep Ω₁ a b 0 := by
  obtain ⟨a', ρ_h, u, x, Pi, hc, hr, hcur, hP, hd0⟩ := ht
  obtain ⟨b', Pi', w, hP', hex, hd0', hc'⟩ := hf
  have hedge : BorrowDep Ω₁ a' b' 0 :=
    .loan hr hcur (hP.append (.shrLoan rfl rfl hP')) hex
      (by rw [pathDerefCount_append, pathDerefCount_cons, hd0, hd0']; rfl)
  have hleft : BorrowDep Ω₁ a b' 0 := by
    rcases hc with rfl | hc
    · exact hedge
    · exact .trans hc hedge rfl
  rcases hc' with rfl | hc'
  · exact hleft
  · exact .trans hleft hc' rfl

end Acyclic

namespace RbSetup

variable {Ω_s Ω' : LLBC.Env} {tmp : String} {π : LLBC.Path} {ℓ : LLBC.LoanId}
  {v_c : LLBC.Value} {τ : BC.Value}

theorem acycKey (h : RbSetup D Ω_s Ω' tmp π ℓ v_c τ) (a b : LLBC.LoanId) (k : Nat)
    (hd : BorrowDep (Ω'.cons (.named tmp) (.resBorrow ℓ τ)) a b k) : k = 0 →
    (a ≠ ℓ → b ≠ ℓ → BorrowDep (Ω_s.cons (.named tmp) (.shrBorrow ℓ τ)) a b 0) ∧
    (a ≠ ℓ → b = ℓ → RbTo (Ω_s.cons (.named tmp) (.shrBorrow ℓ τ)) ℓ v_c a) ∧
    (a = ℓ → b ≠ ℓ → RbFrom (Ω_s.cons (.named tmp) (.shrBorrow ℓ τ)) v_c b) ∧
    (a = ℓ → b = ℓ → ∃ y, RbTo (Ω_s.cons (.named tmp) (.shrBorrow ℓ τ)) ℓ v_c y ∧
      RbFrom (Ω_s.cons (.named tmp) (.shrBorrow ℓ τ)) v_c y) := by
  induction hd with
  | borrow _ _ _ _ hk =>
      intro h0
      omega
  | @loan a b k ρ_h Pi u' c' w' hread hcur hpath hex hk =>
      intro h0
      subst h0
      obtain ⟨u, hu, he⟩ := h.bwd hread
      rcases he with hroot | ⟨hv, hv'⟩ | ⟨_, hv'⟩
      · obtain ⟨c, hcur₀, hcc⟩ :=
          Agree.current (D := D) (N := NoNode) (J := RbJ ℓ v_c τ) (.inl hroot) hcur
        have ha : a ≠ ℓ := by
          intro ha
          subst ha
          rcases current_excl hcur₀ with hx | hx
          · exact h.noExcl hu hx
          · exact h.noExclLoan hu hx
        obtain ⟨e, hre⟩ := current_read hcur₀
        obtain ⟨w, hw, hww⟩ := RbRel.read_bwd hcc hpath
        rcases hww.cases_root with hrw | ⟨hN, _⟩ | ⟨hw1, hw2⟩
        · have hex₀ := Agree.exclusiveLoan (D := D) (N := NoNode) (J := RbJ ℓ v_c τ)
            (.inl hrw) hex
          have hb : b ≠ ℓ := by
            intro hb
            subst hb
            exact h.noExclLoan ((hu.append hre).append hw) hex₀
          exact ⟨fun _ _ => .loan hu hcur₀ hw hex₀ hk, fun _ hb' => absurd hb' hb,
            fun ha' => absurd ha' ha, fun ha' => absurd ha' ha⟩
        · exact (hN : False).elim
        · subst hw1 hw2
          cases hex
          exact ⟨fun _ hb => absurd rfl hb, fun _ _ => ⟨a, ρ_h, u, c, Pi, .inl rfl, hu, hcur₀, hw,
            hk.symm⟩, fun ha' => absurd ha' ha, fun ha' => absurd ha' ha⟩
      · subst hv hv'
        simp only [current, Option.some.injEq, Prod.mk.injEq] at hcur
        obtain ⟨hℓa, hc'⟩ := hcur
        subst hℓa hc'
        have hb : b ≠ ℓ := by
          intro hb
          rw [hb] at hex
          have hrw : LLBC.EnvRead (Ω'.cons (.named tmp) (.resBorrow ℓ τ))
              (ρ_h ++ (LLBC.PathElem.loan :: Pi)) w' := hread.append (.resLoan rfl rfl hpath)
          have he := h.loanUnique _ _ _ _ ℓ hrw hread (exclusiveLoan_loan hex) rfl
          have hlen : (ρ_h.projs ++ LLBC.PathElem.loan :: Pi).length = ρ_h.projs.length :=
            congrArg (fun p : LLBC.Path => p.projs.length) he
          simp at hlen
        exact ⟨fun ha => absurd rfl ha, fun ha => absurd rfl ha,
          fun _ _ => ⟨b, Pi, w', hpath, hex, hk.symm, .inl rfl⟩, fun _ hb' => absurd hb' hb⟩
      · subst hv'
        cases hcur
  | @trans a c b n k m _ _ hn ih₁ ih₂ =>
      intro h0
      obtain ⟨i₁, i₂, i₃, i₄⟩ := ih₁ (by omega)
      obtain ⟨j₁, j₂, j₃, j₄⟩ := ih₂ (by omega)
      refine ⟨fun ha hb => ?_, fun ha hb => ?_, fun ha hb => ?_, fun ha hb => ?_⟩
      · by_cases hc : c = ℓ
        · exact rb_compose (i₂ ha hc) (j₃ hc hb)
        · exact .trans (i₁ ha hc) (j₁ hc hb) rfl
      · by_cases hc : c = ℓ
        · exact i₂ ha hc
        · exact RbTo.dep (i₁ ha hc) (j₂ hc hb)
      · by_cases hc : c = ℓ
        · exact j₃ hc hb
        · exact RbFrom.dep (i₃ ha hc) (j₁ hc hb)
      · by_cases hc : c = ℓ
        · exact i₄ ha hc
        · exact ⟨c, j₂ hc hb, i₃ ha hc⟩

theorem acyclic (h : RbSetup D Ω_s Ω' tmp π ℓ v_c τ) (x : LLBC.LoanId) (k : Nat)
    (hd : BorrowDep (Ω'.cons (.named tmp) (.resBorrow ℓ τ)) x x k) : 0 < k := by
  by_contra hk
  obtain ⟨i₁, -, -, i₄⟩ := h.acycKey x x k hd (by omega)
  by_cases hx : x = ℓ
  · obtain ⟨y, ht, hf⟩ := i₄ hx hx
    exact absurd (h.inv.acyclic y 0 (rb_compose ht hf)) (Nat.lt_irrefl 0)
  · exact absurd (h.inv.acyclic x 0 (i₁ hx hx)) (Nat.lt_irrefl 0)

end RbSetup

/-! ## Locations, reachability and separation -/

theorem ElemSkel.toTrue {N J : LLBC.Value → LLBC.Value → Prop} {e e' : LLBC.EnvElem}
    (h : ElemSkel N J e e') : ElemSkel NoNode (fun _ _ => True) e e' := by
  cases h with
  | frame h1 h2 => exact .frame h1 h2
  | binding h1 h2 _ => exact .binding h1 h2 (.jump trivial)

namespace RbSetup

variable {Ω_s Ω' : LLBC.Env} {tmp : String} {π : LLBC.Path} {ℓ : LLBC.LoanId}
  {v_c : LLBC.Value} {τ : BC.Value}

theorem elemsTrue (h : RbSetup D Ω_s Ω' tmp π ℓ v_c τ) :
    List.Forall₂ (ElemSkel NoNode (fun _ _ => True))
      (Ω_s.cons (.named tmp) (.shrBorrow ℓ τ)).elems
      (Ω'.cons (.named tmp) (.resBorrow ℓ τ)).elems :=
  .cons (.binding rfl rfl (.jump trivial)) (h.skel.imp fun _ _ he => ElemSkel.toTrue he)

theorem mbBwd (h : RbSetup D Ω_s Ω' tmp π ℓ v_c τ) {ρ : LLBC.Path} {ℓ' : LLBC.LoanId}
    {x' : LLBC.Value} (hr : LLBC.EnvRead (Ω'.cons (.named tmp) (.resBorrow ℓ τ)) ρ
      (.mutBorrow ℓ' x')) :
    ∃ x, LLBC.EnvRead (Ω_s.cons (.named tmp) (.shrBorrow ℓ τ)) ρ (.mutBorrow ℓ' x) := by
  obtain ⟨w, hw, he⟩ := h.bwd hr
  obtain ⟨x, hx⟩ := (he.root_of_new (fun he => by cases he) (fun he => by cases he)).mutBorrow_bwd
  subst hx
  exact ⟨x, hw⟩

theorem cmbBwd (h : RbSetup D Ω_s Ω' tmp π ℓ v_c τ) {ρ : LLBC.Path} {ℓ' : LLBC.LoanId}
    {τ' : BC.Value} {x' : LLBC.Value}
    (hr : LLBC.EnvRead (Ω'.cons (.named tmp) (.resBorrow ℓ τ)) ρ (.cyclicMutBorrow ℓ' τ' x')) :
    ∃ x, LLBC.EnvRead (Ω_s.cons (.named tmp) (.shrBorrow ℓ τ)) ρ (.cyclicMutBorrow ℓ' τ' x) := by
  obtain ⟨w, hw, he⟩ := h.bwd hr
  obtain ⟨x, hx⟩ :=
    (he.root_of_new (fun he => by cases he) (fun he => by cases he)).cyclicMutBorrow_bwd
  subst hx
  exact ⟨x, hw⟩

theorem leafBwd (h : RbSetup D Ω_s Ω' tmp π ℓ v_c τ) {ρ : LLBC.Path} {x : LLBC.Value}
    (hr : LLBC.EnvRead (Ω'.cons (.named tmp) (.resBorrow ℓ τ)) ρ x) (hc : children x = [])
    (ht : ∀ vs, x ≠ .tuple vs) (ha : ∀ T c τs vs, x ≠ .adt T c τs vs)
    (hne : x ≠ .resLoan ℓ v_c τ) (hne' : x ≠ .resBorrow ℓ τ) :
    LLBC.EnvRead (Ω_s.cons (.named tmp) (.shrBorrow ℓ τ)) ρ x := by
  obtain ⟨w, hw, he⟩ := h.bwd hr
  rw [← (he.root_of_new hne hne').eq_of_leaf hc ht ha]
  exact hw

theorem leafFwd (h : RbSetup D Ω_s Ω' tmp π ℓ v_c τ) {ρ : LLBC.Path} {x : LLBC.Value}
    (hr : LLBC.EnvRead (Ω_s.cons (.named tmp) (.shrBorrow ℓ τ)) ρ x) (hc : children x = [])
    (hne : x ≠ .shrBorrow ℓ τ) :
    LLBC.EnvRead (Ω'.cons (.named tmp) (.resBorrow ℓ τ)) ρ x := by
  obtain ⟨w', hw', he⟩ := h.fwd hr
  rw [(he.root_of_old (fun he => by subst he; simp [children] at hc) hne).leaf_fwd hc] at hw'
  exact hw'

theorem mbFwd (h : RbSetup D Ω_s Ω' tmp π ℓ v_c τ) {ρ : LLBC.Path} {ℓ' : LLBC.LoanId}
    {x : LLBC.Value}
    (hr : LLBC.EnvRead (Ω_s.cons (.named tmp) (.shrBorrow ℓ τ)) ρ (.mutBorrow ℓ' x)) :
    ∃ x', LLBC.EnvRead (Ω'.cons (.named tmp) (.resBorrow ℓ τ)) ρ (.mutBorrow ℓ' x') := by
  obtain ⟨w', hw', he⟩ := h.fwd hr
  obtain ⟨x', hx', _⟩ := (he.root_of_old (fun he => by cases he) (fun he => by cases he)).mutBorrow_fwd
    (fun _ => .refl rfl)
  subst hx'
  exact ⟨x', hw'⟩

theorem cmbFwd (h : RbSetup D Ω_s Ω' tmp π ℓ v_c τ) {ρ : LLBC.Path} {ℓ' : LLBC.LoanId}
    {τ' : BC.Value} {x : LLBC.Value}
    (hr : LLBC.EnvRead (Ω_s.cons (.named tmp) (.shrBorrow ℓ τ)) ρ (.cyclicMutBorrow ℓ' τ' x)) :
    ∃ x', LLBC.EnvRead (Ω'.cons (.named tmp) (.resBorrow ℓ τ)) ρ (.cyclicMutBorrow ℓ' τ' x') := by
  obtain ⟨w', hw', he⟩ := h.fwd hr
  obtain ⟨x', hx', _⟩ :=
    (he.root_of_old (fun he => by cases he) (fun he => by cases he)).cyclicMutBorrow_fwd
      (fun _ => .refl rfl)
  subst hx'
  exact ⟨x', hw'⟩

theorem locBwd (h : RbSetup D Ω_s Ω' tmp π ℓ v_c τ) {Ω_l : Env} {σ : IdSubst} {ρ : LLBC.Path}
    {q : Path} (hl : Loc Ω_l (Ω'.cons (.named tmp) (.resBorrow ℓ τ)) σ ρ q) :
    Loc Ω_l (Ω_s.cons (.named tmp) (.shrBorrow ℓ τ)) σ ρ q := by
  induction hl with
  | binder hm hρ hπ => exact .binder (hm.skel_bwd h.elemsTrue) hρ hπ
  | loan hread hloan hσ =>
      obtain ⟨w, hw, he⟩ := h.bwd hread
      rw [he.loan_eq] at hloan
      exact .loan hw hloan hσ
  | mutBorrow hread hσ hρ =>
      obtain ⟨x, hx⟩ := h.mbBwd hread
      exact .mutBorrow hx hσ hρ
  | cyclicMutBorrow hread hσ hρ =>
      obtain ⟨x, hx⟩ := h.cmbBwd hread
      exact .cyclicMutBorrow hx hσ hρ
  | box hread hσ hρ hπ =>
      obtain ⟨w, hw, he⟩ := h.bwd hread
      obtain ⟨x, hx, _⟩ := Agree.box (D := D) (N := NoNode) (J := RbJ ℓ v_c τ)
        (.inl (he.root_of_new (fun he => by cases he) (fun he => by cases he)))
      subst hx
      exact .box hw hσ hρ hπ
  | field _ hread hf hρ hπ ih =>
      obtain ⟨w, hw, he⟩ := h.bwd hread
      exact .field ih hw (he.hasField_bwd hf) hρ hπ
  | transparentLoan _ hread ht hρ ih =>
      obtain ⟨w, hw, he⟩ := h.bwd hread
      exact .transparentLoan ih hw (he.transparentLoan_bwd ht) hρ

theorem inPlaceFwd (h : RbSetup D Ω_s Ω' tmp π ℓ v_c τ) {ρ ρ' : LLBC.Path} {Pi : PathElems}
    (hin : InPlace (Ω_s.cons (.named tmp) (.shrBorrow ℓ τ)) ρ Pi ρ') :
    InPlace (Ω'.cons (.named tmp) (.resBorrow ℓ τ)) ρ Pi ρ' := by
  induction hin with
  | base hPi hρ => exact .base hPi hρ
  | field hread hf _ hPi ih =>
      obtain ⟨w', hw', he⟩ := h.fwd hread
      exact .field hw' (he.hasField_fwd hf) ih hPi
  | transparentLoan hread ht _ ih =>
      obtain ⟨w', hw', he⟩ := h.fwd hread
      exact .transparentLoan hw' (he.transparentLoan_fwd ht) ih
  | mutLoan hl hb _ ih =>
      obtain ⟨x', hx'⟩ := h.mbFwd hb
      exact .mutLoan (h.leafFwd hl rfl (fun he => by cases he)) hx' ih
  | cyclicMutLoan hl hb _ ih =>
      obtain ⟨x', hx'⟩ := h.cmbFwd hb
      exact .cyclicMutLoan (h.leafFwd hl rfl (fun he => by cases he)) hx' ih

theorem separated (h : RbSetup D Ω_s Ω' tmp π ℓ v_c τ) {Ω_l : Env} {σ : IdSubst}
    (hsep : Separated Ω_l (Ω_s.cons (.named tmp) (.shrBorrow ℓ τ)) σ) :
    Separated Ω_l (Ω'.cons (.named tmp) (.resBorrow ℓ τ)) σ where
  locUnique ρ q q' hl hl' := hsep.locUnique ρ q q' (h.locBwd hl) (h.locBwd hl')
  inPlace ρ ρ' q Pi v v' hl hl' hr hr' hc hc' := by
    obtain ⟨w, hw, he⟩ := h.bwd hr
    obtain ⟨w', hw', he'⟩ := h.bwd hr'
    exact h.inPlaceFwd (hsep.inPlace _ _ q Pi w w' (h.locBwd hl) (h.locBwd hl') hw hw'
      (he.concreteCell_bwd hc) (he'.concreteCell_bwd hc'))
  boxFresh := hsep.boxFresh
  blocksDistinct := hsep.blocksDistinct

theorem reachBwd (h : RbSetup D Ω_s Ω' tmp π ℓ v_c τ) {ρ : LLBC.Path}
    (hr : Reach (Ω'.cons (.named tmp) (.resBorrow ℓ τ)) ρ) :
    Reach (Ω_s.cons (.named tmp) (.shrBorrow ℓ τ)) ρ := by
  induction hr with
  | root hget hρ =>
      obtain ⟨v, hget'⟩ := EnvSkel.get_bwd h.elemsTrue hget
      exact .root hget' hρ
  | child _ hread hstep he hρ ih =>
      obtain ⟨w, hw, hb⟩ := h.bwd hread
      obtain ⟨x, hx⟩ := hb.read_bwd hstep
      exact .child ih hw hx he hρ
  | mutLoan _ hl hb hρ ih =>
      obtain ⟨x, hx⟩ := h.mbBwd hb
      exact .mutLoan ih (h.leafBwd hl rfl (fun _ he => by cases he)
        (fun _ _ _ _ he => by cases he) (fun he => by cases he) (fun he => by cases he)) hx hρ
  | cyclicMutLoan _ hl hb hρ ih =>
      obtain ⟨x, hx⟩ := h.cmbBwd hb
      exact .cyclicMutLoan ih (h.leafBwd hl rfl (fun _ he => by cases he)
        (fun _ _ _ _ he => by cases he) (fun he => by cases he) (fun he => by cases he)) hx hρ
  | shrBorrow _ hb hl hρ ih =>
      obtain ⟨w, hw, he⟩ := h.bwd hl
      obtain ⟨x, hx⟩ :=
        (he.root_of_new (fun he => by cases he) (fun he => by cases he)).shrLoan_bwd
      subst hx
      exact .shrBorrow ih (h.leafBwd hb rfl (fun _ he => by cases he)
        (fun _ _ _ _ he => by cases he) (fun he => by cases he) (fun he => by cases he)) hw hρ
  | @resBorrow ρ₀ ρ_l ρ' ℓ' τ' τ_f x _ hb hl hρ ih =>
      obtain ⟨w_b, hw_b, he_b⟩ := h.bwd hb
      obtain ⟨w_l, hw_l, he_l⟩ := h.bwd hl
      rcases he_b with hrb | ⟨_, hv'⟩ | ⟨hv, hv'⟩
      · have hwb := hrb.eq_of_leaf rfl (fun _ he => by cases he) (fun _ _ _ _ he => by cases he)
        subst hwb
        rcases he_l with hrl | ⟨hv, hv'⟩ | ⟨_, hv'⟩
        · obtain ⟨y, hy⟩ := hrl.resLoan_bwd
          subst hy
          exact .resBorrow ih hw_b hw_l hρ
        · cases hv'
          exact (h.noExcl hw_b rfl).elim
        · cases hv'
      · cases hv'
      · cases hv'
        subst hv
        rcases he_l with hrl | ⟨hv, hv'⟩ | ⟨_, hv'⟩
        · obtain ⟨y, hy⟩ := hrl.resLoan_bwd
          subst hy
          obtain ⟨_, he⟩ := h.loanAt hw_l rfl
          cases he
        · subst hv
          exact .shrBorrow ih hw_b hw_l hρ
        · cases hv'
  | cyclicResBorrow _ hb hl hρ ih =>
      obtain ⟨w, hw, he⟩ := h.bwd hl
      obtain ⟨y, hy⟩ :=
        (he.root_of_new (fun he => by cases he) (fun he => by cases he)).cyclicResLoan_bwd
      subst hy
      exact .cyclicResBorrow ih (h.leafBwd hb rfl (fun _ he => by cases he)
        (fun _ _ _ _ he => by cases he) (fun he => by cases he) (fun he => by cases he)) hw hρ

end RbSetup

/-! ## Local conditions and the relation -/

theorem HeapRead.swap {H₀ : Heap} {φ : BlockId} {b₁ b₂ : Block} {q : Path} {v : Value}
    (hq : q.id_block ≠ φ) (h : HeapRead (H₀.update φ b₁) q v) :
    HeapRead (H₀.update φ b₂) q v :=
  (HeapRead.update_ne hq).mpr ((HeapRead.update_ne hq).mp h)

theorem LocalOK.swap {H₀ : Heap} {φ : BlockId} {b₁ b₂ : Block} {Ω : LLBC.Env} {σ : IdSubst}
    {q : Path} {v_l : Value} {v_r : LLBC.Value}
    (hp : ∀ π' τ', v_l = .ptr π' τ' → π'.id_block ≠ φ)
    (hok : LocalOK D (H₀.update φ b₁) Ω σ q v_l v_r) :
    LocalOK D (H₀.update φ b₂) Ω σ q v_l v_r := by
  obtain ⟨hlc, hshape⟩ := hok
  refine ⟨hlc, ?_⟩
  cases v_r with
  | mutBorrow ℓ w =>
      obtain ⟨π', τ', v', hvl, hs, hread⟩ := hshape
      exact ⟨π', τ', v', hvl, hs, HeapRead.swap (hp _ _ hvl) hread⟩
  | shrBorrow ℓ τ_r =>
      obtain ⟨π', τ', hvl, hs, htgt⟩ := hshape
      refine ⟨π', τ', hvl, hs, fun ρ_l w hsl => ?_⟩
      obtain ⟨v', hv', hc⟩ := htgt ρ_l w hsl
      exact ⟨v', HeapRead.swap (hp _ _ hvl) hv', hc⟩
  | resBorrow ℓ τ_r =>
      obtain ⟨π', τ', v', hvl, hs, hread, hc, hrl⟩ := hshape
      exact ⟨π', τ', v', hvl, hs, HeapRead.swap (hp _ _ hvl) hread, hc, hrl⟩
  | cyclicResBorrow ℓ τ_r =>
      obtain ⟨π', τ', v', hvl, hs, hread, hc, hrl⟩ := hshape
      exact ⟨π', τ', v', hvl, hs, HeapRead.swap (hp _ _ hvl) hread, hc, hrl⟩
  | box b w =>
      obtain ⟨i, τ', v', hvl, hs, hread⟩ := hshape
      exact ⟨i, τ', v', hvl, hs, HeapRead.swap (hp _ _ hvl) hread⟩
  | lit => exact hshape
  | fnPtr => exact hshape
  | tuple => exact hshape
  | adt => exact hshape
  | bot => exact hshape
  | shrLoan => exact hshape
  | mutLoan => exact hshape
  | resLoan => exact hshape
  | cyclicMutLoan => exact hshape
  | cyclicMutBorrow => exact hshape
  | cyclicResLoan => exact hshape

namespace RbSetup

variable {Ω_s Ω' : LLBC.Env} {tmp : String} {π : LLBC.Path} {ℓ : LLBC.LoanId}
  {v_c : LLBC.Value} {τ : BC.Value}

theorem localOK (h : RbSetup D Ω_s Ω' tmp π ℓ v_c τ) {S : State} {φ : BlockId} {σ : IdSubst}
    {b₁ : Block} {π_p : Path} {v_p : Value} {τ_p : BC.Value} (hcl : S.Closed)
    (hsep : Separated (.binding tmp φ :: S.env) (Ω_s.cons (.named tmp) (.shrBorrow ℓ τ)) σ)
    (hrel : ∀ n, EnvRel D (S.heap.update φ b₁) (Ω_s.cons (.named tmp) (.shrBorrow ℓ τ)) σ n
      (.binding tmp φ :: S.env) (Ω_s.cons (.named tmp) (.shrBorrow ℓ τ)))
    (hblk : ∀ ρ q, Loc (.binding tmp φ :: S.env) (Ω_s.cons (.named tmp) (.shrBorrow ℓ τ)) σ ρ q →
      q.id_block = φ → ρ.pos = 0)
    (hφ : φ ∉ S.heap.dom) (hσℓ : σ.loan ℓ = some π_p) (hvp : HeapRead S.heap π_p v_p)
    (hτp : v_p.HasLayout D τ_p) (hpτ : BC.Compat D τ_p τ) :
    ∀ ρ q, Reach (Ω'.cons (.named tmp) (.resBorrow ℓ τ)) ρ →
      Loc (.binding tmp φ :: S.env) (Ω'.cons (.named tmp) (.resBorrow ℓ τ)) σ ρ q →
      ∃ v_r v_l, LLBC.EnvRead (Ω'.cons (.named tmp) (.resBorrow ℓ τ)) ρ v_r ∧
        HeapRead (S.heap.update φ (.value (.ptr π_p (.mutBorrow none τ_p τ_p)))) q v_l ∧
        LocalOK D (S.heap.update φ (.value (.ptr π_p (.mutBorrow none τ_p τ_p))))
          (Ω'.cons (.named tmp) (.resBorrow ℓ τ)) σ q v_l v_r := by
  intro ρ q hreach hloc
  have hl₁ := h.locBwd hloc
  obtain ⟨v_r₁, v_l, hrd₁, hh₁, hok, _⟩ := Reach.localOK h.inv hsep hrel (h.reachBwd hreach) hl₁
  obtain ⟨v_r₂, hrd₂, he⟩ := h.fwd hrd₁
  have hl0 : Loc (.binding tmp φ :: S.env) (Ω_s.cons (.named tmp) (.shrBorrow ℓ τ)) σ
      ⟨0, []⟩ ⟨φ, []⟩ := .binder (.here rfl rfl rfl) rfl rfl
  have hpπ : π_p.id_block ≠ φ := fun he => hφ (he ▸ hvp.mem_dom)
  by_cases hq : q.id_block = φ
  · have hpos := hblk _ _ hl₁ hq
    obtain ⟨i, X⟩ := ρ
    change i = 0 at hpos
    subst hpos
    obtain ⟨rfl, rfl⟩ := read_leaf (EnvRead.cons_zero.mp hrd₂) rfl
    have hq' := hsep.locUnique _ _ _ hl₁ hl0
    subst hq'
    refine ⟨_, _, hrd₂, .base rfl (Heap.lookup_update_self _ _ _) (.empty rfl rfl), ?_, ?_⟩
    · exact ⟨.mutBorrow none τ_p τ_p, .mutBorrow LLBC.erasedLifetime τ τ,
        by simp [Value.layout], by simp [LLBC.Value.layout], .mutBorrow (α := none) rfl rfl hpτ hpτ⟩
    · exact ⟨π_p, _, v_p, rfl, hσℓ, (HeapRead.update_ne hpπ).mpr hvp, ⟨τ_p, hτp, hpτ⟩,
        shift π, v_c, τ, h.newRL.shift⟩
  · have hh₀ : HeapRead S.heap q v_l := (HeapRead.update_ne hq).mp hh₁
    have hp : ∀ π' τ', v_l = .ptr π' τ' → π'.id_block ≠ φ := by
      intro π' τ' hvl he
      subst hvl
      have hm : π'.id_block ∈ (Value.ptr π' τ').ids := by simp [Value.ids_ptr]
      exact hφ (he ▸ PL.HeapRead.ids_subset hcl.2 hh₀ hm)
    refine ⟨v_r₂, v_l, hrd₂, (HeapRead.update_ne hq).mpr hh₀, ?_⟩
    rcases he with hroot | ⟨hv, hv'⟩ | ⟨hv, _⟩
    · have hok' := hok.transport (Ω' := Ω'.cons (.named tmp) (.resBorrow ℓ τ)) (σ' := σ) hroot
        (Skel.layRel (NoNode.nodeStep D) h.hjl hroot.toSkel) (fun _ _ hs => hs) (fun _ _ hs => hs)
        (fun _ _ ρ_b _ _ hb => by
          obtain ⟨x', hx'⟩ := h.mbFwd hb
          exact ⟨ρ_b, x', hx'⟩)
        (fun _ _ ρ_b _ _ _ hb => by
          obtain ⟨x', hx'⟩ := h.cmbFwd hb
          exact ⟨ρ_b, _, x', hx'⟩)
        (fun _ _ ρ_l _ _ _ hl => by
          obtain ⟨x, hx, hex⟩ := h.fwd hl
          obtain ⟨u', hu', _⟩ := (hex.root_of_old (fun he => by cases he)
            (fun he => by cases he)).resLoan_fwd (fun _ => .refl rfl)
          subst hu'
          exact ⟨ρ_l, u', _, hx⟩)
        (fun _ _ ρ_l _ _ _ hl => by
          obtain ⟨x, hx, hex⟩ := h.fwd hl
          obtain ⟨u', hu', _⟩ := (hex.root_of_old (fun he => by cases he)
            (fun he => by cases he)).cyclicResLoan_fwd (fun _ => .refl rfl)
          subst hu'
          exact ⟨ρ_l, _, u', hx⟩)
        (fun _ _ ρ_l _ _ hl => by
          obtain ⟨x, hx, hex⟩ := h.bwd hl
          obtain ⟨u, hu⟩ := (hex.root_of_new (fun he => by cases he)
            (fun he => by cases he)).shrLoan_bwd
          subst hu
          exact ⟨ρ_l, u, hx⟩)
      exact LocalOK.swap hp hok'
    · subst hv hv'
      exact ⟨hok.1.layRel (h.hjl ⟨rfl, rfl⟩), hok.2⟩
    · subst hv
      have h0 := h.sbRoot hrd₁
      subst h0
      exact absurd (congrArg Path.id_block (hsep.locUnique _ _ _ hl₁ hl0)) hq

end RbSetup

/-! ## The reserved-borrow step -/

theorem VInv.resBorrowStep {S : State} {tmp : String} {Ω Ω' : LLBC.Env} (hcl : S.Closed)
    {σ : IdSubst} (hn : NInv D S.heap S.env Ω σ) {π : LLBC.Path} {π_p : Path}
    {v_c : LLBC.Value} {v_p : Value} {ℓ : LLBC.LoanId} {τ τ_p : BC.Value}
    (hv : LLBC.EnvRead Ω π v_c) (hreach : Reach Ω π) (hloc : Loc S.env Ω σ π π_p)
    (hvp : HeapRead S.heap π_p v_p) (hlay : LayoutCompat D v_p v_c) (hτp : v_p.HasLayout D τ_p)
    (hfresh : Ω.FreshLoan ℓ) (hc : v_c.Compatible D τ)
    (hw : LLBC.EnvWrite Ω π (.resLoan ℓ v_c τ) Ω') :
    ∃ φ, φ ∉ S.heap.dom ∧
      VInv D S tmp (S.heap.update φ (.value (.ptr π_p (.mutBorrow none τ_p τ_p))))
        [.binding tmp φ] (Ω'.cons (.named tmp) (.resBorrow ℓ τ)) := by
  obtain ⟨Ω_s, hws⟩ : ∃ Ω_s, LLBC.EnvWrite Ω π (.shrLoan ℓ v_c) Ω_s := by
    cases hw with
    | @base v₀ _ hl _ _ =>
        have h0 : LLBC.EnvRead Ω ⟨π.pos, []⟩ v₀ := .base hl (.base rfl rfl)
        have hrd' : LLBC.EnvRead Ω ((⟨π.pos, []⟩ : LLBC.Path) ++ π.projs) v_c := hv
        obtain ⟨v₁, hv₁⟩ := llbcWrite_exists (w := .shrLoan ℓ v_c) (EnvRead.split h0 hrd')
        exact ⟨_, .base hl hv₁ rfl⟩
  have hF : FSetup D Ω Ω_s π ℓ v_c := ⟨hn.env, hv, hfresh, hws⟩
  have hσℓ : σ.loan ℓ = none := by
    cases hσ : σ.loan ℓ with
    | none => rfl
    | some p =>
        exfalso
        obtain ⟨ρ, u, _, hu, hl⟩ := hn.used ℓ p hσ
        rcases hl with hl | hl
        · exact hF.not_old hu (loan_mem_loans hl)
        · exact hF.not_old hu (borrowOf_mem_loans hl)
  have henv' := hF.envInv
  have hsep' := hF.separated hn.sep
  have hrel' := hF.envRel hn.sep hn.rel hσℓ
  have hn' := NInv.of henv' hsep' hrel' hcl.1
  have hreachπ : Reach Ω_s π := (hF.reach_fwd hreach).2 rfl
  have hreachL : Reach Ω_s (π ++ [LLBC.PathElem.loan]) := by
    have := (hF.reach_fwd hreach).1
    rwa [lG_self] at this
  have hused : Used Ω_s ℓ := ⟨π, _, hreachπ, hF.newSL, .inl rfl⟩
  have hσ' : (normσ Ω_s (freshσ S.env Ω σ π ℓ)).loan ℓ = some π_p := by
    rw [normσ_loan_of_used hused]
    exact freshσ_self_of_loc hn.sep hloc
  have hpτ : BC.Compat D τ_p τ := by
    obtain ⟨τl, τr, hlv, hlr, hc₁⟩ := hlay
    obtain ⟨τc, hτc, hc₂⟩ := hc
    have hτc' : v_c.layout D = some τc := hτc
    rw [hτp] at hlv
    cases hlv
    rw [hlr] at hτc'
    cases hτc'
    exact .trans hc₁ hc₂
  have hsl : ∀ ρ_l x, LLBC.EnvRead Ω_s ρ_l x → loan x = some ℓ →
      ρ_l = π ∧ x = .shrLoan ℓ v_c := by
    intro ρ_l x hx hlo
    have he := henv'.loanUnique _ _ _ _ ℓ hx hF.newSL hlo rfl
    subst he
    exact ⟨rfl, LLBC.EnvRead.deterministic hx hF.newSL⟩
  have hsb : ∀ {X : LLBC.PathElems} {ℓ' : LLBC.LoanId} {τ' : BC.Value},
      LLBC.Read (.shrBorrow ℓ τ) X (.shrBorrow ℓ' τ') → ℓ' = ℓ ∧ τ' = τ := by
    intro X ℓ' τ' hX
    obtain ⟨_, hx⟩ := read_leaf hX rfl
    cases hx
    exact ⟨rfl, rfl⟩
  obtain ⟨φ, hφ⟩ := fresh_block S.heap.dom
  obtain ⟨henv₁, hsep₁, hrel₁⟩ := NInv.push (tmp := tmp) hn' hφ (w := .shrBorrow ℓ τ)
    (v_l := .ptr π_p (.shrBorrow none τ_p)) (.shrBorrow rfl)
    (.intro ⟨.shrBorrow LLBC.erasedLifetime τ, by simp [LLBC.Value.layout]⟩
      (fun _ hu => by cases hu) trivial)
    (.shrBorrow (n := 0) rfl rfl rfl hσ' (fun ρ_l v_r hsl' => by
        obtain ⟨_, hx⟩ := hsl _ _ hsl' rfl
        cases hx
        exact .intro hvp ⟨τ_p, hτp, hpτ⟩ (.zero rfl))
      ⟨.shrBorrow none τ_p, .shrBorrow LLBC.erasedLifetime τ, by simp [Value.layout],
        by simp [LLBC.Value.layout], .shrBorrow (α := none) rfl rfl hpτ⟩)
    (fun X ℓ' τ' hX ρ_l x hx hlo => by
      obtain ⟨rfl, rfl⟩ := hsb hX
      obtain ⟨_, rfl⟩ := hsl _ _ hx hlo
      exact ⟨v_c, rfl, hc⟩)
    (fun X ℓ' τ' hX ρ_l u hu => by
      obtain ⟨rfl, rfl⟩ := hsb hX
      obtain ⟨rfl, _⟩ := hsl _ _ hu rfl
      exact hreachL)
  have hnoSB : ∀ ρ τ', ¬ LLBC.EnvRead Ω_s ρ (.shrBorrow ℓ τ') := by
    intro ρ τ' hr
    rcases hF.bw hr with ⟨_, he⟩ | ⟨R, _, hu⟩ | ⟨_, u₀, hu₀, hroot⟩
    · cases he
    · exact hF.not_old hu (borrowOf_mem_loans rfl)
    · have he := hroot.eq_of_leaf rfl (fun _ h => by cases h) (fun _ _ _ _ h => by cases h)
      subst he
      exact hF.not_old hu₀ (borrowOf_mem_loans rfl)
  have hwf' : ∀ b u, (b, u) ∈ Ω'.bindings → LayoutWf D u := by
    have hwfc := hn.env.layoutWf_read hv
    obtain ⟨τ_c, hτc, hcc⟩ := hc
    have hjl : ∀ {u u' : LLBC.Value}, (u = v_c ∧ u' = .resLoan ℓ v_c τ) → LayRel D u u' := by
      intro u u' hJ
      obtain ⟨hu, hu'⟩ := hJ
      subst hu hu'
      intro τ₀ hτ₀
      have hτc' : u.layout D = some τ_c := hτc
      rw [hτc'] at hτ₀
      cases hτ₀
      exact ⟨τ, by simp [LLBC.Value.layout], hcc⟩
    have hjw : ∀ {u u' : LLBC.Value}, (u = v_c ∧ u' = .resLoan ℓ v_c τ) → LayoutWf D u' := by
      intro u u' hJ
      obtain ⟨_, hu'⟩ := hJ
      subst hu'
      refine .intro ⟨τ, by simp [LLBC.Value.layout]⟩ (fun x hx => ?_) ⟨τ_c, hτc, hcc⟩
      simp only [children, List.mem_singleton] at hx
      subst hx
      exact hwfc
    have hsk : EnvSkel NoNode (fun u u' => u = v_c ∧ u' = .resLoan ℓ v_c τ) Ω Ω' :=
      EnvWrite.skel hv hw (.jump ⟨rfl, rfl⟩)
    intro b u hm
    obtain ⟨u₀, hu₀, he⟩ := elemsSkel_bindings_bwd hsk hm
    exact he.layoutWf (NoNode.nodeStep D) hjl hjw (hn.env.layoutWf b u₀ hu₀)
  have hR : RbSetup D Ω_s Ω' tmp π ℓ v_c τ :=
    ⟨henv₁, hF.newSL, EnvWrite.resThenMut hws hw, hnoSB, hc, hwf'⟩
  have henv₂ := hR.envInv hR.acyclic
  have hsep₂ := hR.separated hsep₁
  have hblk : ∀ ρ q, Loc (.binding tmp φ :: S.env) (Ω_s.cons (.named tmp) (.shrBorrow ℓ τ))
      (normσ Ω_s (freshσ S.env Ω σ π ℓ)) ρ q → q.id_block = φ → ρ.pos = 0 := by
    intro ρ q hl hq
    rcases Loc.push_cases (.shrBorrow rfl) hl with ⟨Xl, rfl, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
    · rfl
    · exact absurd (hq ▸ hn'.dom _ _ h₀) hφ
  have hal : Aligned (.binding tmp φ :: S.env) (Ω'.cons (.named tmp) (.resBorrow ℓ τ)).elems :=
    Aligned.ofSkel ((hrel₁ 1).aligned) hR.elemsTrue
  have hrel₂ := EnvRel.ofLocal henv₂ hal (hR.localOK hcl hsep₁ hrel₁ hblk hφ hσ' hvp hτp hpτ)
  refine ⟨φ, hφ, ⟨hcl, fun i hi => ?_, fun x i hm => ?_, fun hm => ?_, fun i hi => ?_,
    fun i w' hw' => ?_, henv₂, _, hsep₂, hrel₂⟩⟩
  · rw [Heap.lookup_update_ne _ _ (fun he : i = φ => hφ (he ▸ hi))]
  · simp only [List.mem_cons, EnvElem.binding.injEq, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨rfl, hφ, Heap.mem_dom_update.mpr (.inl rfl)⟩
  · simp at hm
  · rcases Heap.mem_dom_update.mp hi with rfl | hi
    · exact .inr ⟨tmp, List.mem_cons_self ..⟩
    · exact .inl hi
  · by_cases hi : i = φ
    · subst hi
      rw [Heap.lookup_update_self] at hw'
      cases hw'
      intro j hj
      simp only [Value.ids_ptr, Finset.mem_singleton] at hj
      subst hj
      exact hvp.mem_dom
    · rw [Heap.lookup_update_ne _ _ hi] at hw'
      exact hcl.2 i w' hw'

end BorrowCheck.PL.Sim

end
