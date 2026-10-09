module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.Local
public import BorrowCheck.PL.Proofs.Simulation.Proofs.LoanEnd

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # A fresh shared loan (`Reorg-SharedLoan-Fresh`)

`v` at `π` becomes `SL ℓ v` with `ℓ` fresh. Old and new values are related by
`Skel NoNode (FJump ℓ v)`; the content moves from `π` to `π ++ [loan]` (`lG`) and
back (`lF`). The new substitution maps `ℓ` to the PL location of `π`, if any. -/

/-- The jump step of the rule. -/
def FJump (ℓ : LLBC.LoanId) (v : LLBC.Value) (u u' : LLBC.Value) : Prop :=
  u = v ∧ u' = .shrLoan ℓ v

/-- The relation of the rule. -/
abbrev FRel (ℓ : LLBC.LoanId) (v : LLBC.Value) : LLBC.Value → LLBC.Value → Prop :=
  Skel NoNode (FJump ℓ v)

/-- The premises of the rule together with the old invariant. -/
structure FSetup (D : BC.DeclCtx) (Ω Ω' : LLBC.Env) (π : LLBC.Path) (ℓ : LLBC.LoanId)
    (v : LLBC.Value) : Prop where
  inv : EnvInv D Ω
  hv : LLBC.EnvRead Ω π v
  fresh : Ω.FreshLoan ℓ
  w : LLBC.EnvWrite Ω π (.shrLoan ℓ v) Ω'

variable {D : BC.DeclCtx} {Ω Ω' : LLBC.Env} {π : LLBC.Path} {ℓ : LLBC.LoanId} {v : LLBC.Value}

/-! ## Basic facts -/

theorem loan_mem_loans {w : LLBC.Value} {ℓ' : LLBC.LoanId} (h : loan w = some ℓ') :
    ℓ' ∈ w.loans := by
  cases w with
  | mutLoan | cyclicMutLoan | shrLoan | resLoan | cyclicResLoan =>
      cases h
      simp [LLBC.Value.loans]
  | lit | tuple | mutBorrow | cyclicMutBorrow | resBorrow | cyclicResBorrow | shrBorrow | box
  | adt | bot | fnPtr =>
      cases h

theorem Write.loan_eq {u₀ w u : LLBC.Value} {R : LLBC.PathElems} (hw : LLBC.Write u₀ R w u)
    (hne : R ≠ []) : loan u = loan u₀ := by
  cases hw with
  | base hR => exact absurd hR hne
  | derefBox hv _ hv' | mutBorrow hv _ hv' | shrLoan hv _ hv' | cyclicMutBorrow hv _ hv'
  | resLoan hv _ hv' | cyclicResLoan hv _ hv' =>
      subst hv hv'
      rfl
  | fieldTuple hv _ _ hv' | fieldAdt hv _ _ hv' =>
      subst hv hv'
      rfl

theorem FSetup.not_old (h : FSetup D Ω Ω' π ℓ v) {ρ : LLBC.Path} {w : LLBC.Value}
    (hr : LLBC.EnvRead Ω ρ w) : ℓ ∉ w.loans :=
  fun hm => h.fresh (EnvRead.loans_sub hr ℓ hm)

theorem FSetup.newSL (h : FSetup D Ω Ω' π ℓ v) : LLBC.EnvRead Ω' π (.shrLoan ℓ v) :=
  EnvWrite.read_self h.w

theorem FSetup.ne_of (h : FSetup D Ω Ω' π ℓ v) {ρ : LLBC.Path} {u : LLBC.Value}
    (hr : LLBC.EnvRead Ω' ρ u) (hu : u ≠ .shrLoan ℓ v) : ρ ≠ π := by
  intro he
  subst ρ
  exact hu (LLBC.EnvRead.deterministic hr h.newSL)

theorem FSetup.hjl (_ : FSetup D Ω Ω' π ℓ v) {u u' : LLBC.Value} (hJ : FJump ℓ v u u') :
    LayRel D u u' := by
  obtain ⟨hu, hu'⟩ := hJ
  subst hu hu'
  intro τ hτ
  exact ⟨τ, by simp [LLBC.Value.layout, hτ], .refl rfl⟩

theorem FSetup.hjw (h : FSetup D Ω Ω' π ℓ v) {u u' : LLBC.Value} (hJ : FJump ℓ v u u') :
    LayoutWf D u' := by
  obtain ⟨hu, hu'⟩ := hJ
  subst hu hu'
  have hwf := h.inv.layoutWf_read h.hv
  obtain ⟨τ, hτ⟩ : ∃ τ, u.layout D = some τ := by
    cases hwf with
    | intro hl _ _ => exact hl
  refine .intro ⟨τ, by simp [LLBC.Value.layout, hτ]⟩ ?_ trivial
  intro w hw
  simp only [children, List.mem_singleton] at hw
  subst hw
  exact hwf

/-! ## Reads -/

theorem FSetup.above (h : FSetup D Ω Ω' π ℓ v) {ρ : LLBC.Path} {u₀ u : LLBC.Value}
    {R : LLBC.PathElems} (h0 : LLBC.EnvRead Ω ρ u₀) (hR : π = ρ ++ R) (hne : R ≠ [])
    (hw : LLBC.Write u₀ R (.shrLoan ℓ v) u) : SkelRoot (FRel ℓ v) u₀ u := by
  have hr : LLBC.Read u₀ R v := EnvRead.split h0 (hR ▸ h.hv)
  rcases (Write.skel hw hr (.jump ⟨rfl, rfl⟩) : FRel ℓ v u₀ u).cases_root with
    hroot | ⟨hN, _⟩ | ⟨_, hu⟩
  · exact hroot
  · exact (hN : False).elim
  · exfalso
    have hl : loan u₀ = some ℓ := by
      rw [← Write.loan_eq hw hne, hu]
      rfl
    exact h.not_old h0 (loan_mem_loans hl)

/-- Classification of the reads of the new environment. -/
theorem FSetup.bw (h : FSetup D Ω Ω' π ℓ v) {ρ : LLBC.Path} {u : LLBC.Value}
    (hr : LLBC.EnvRead Ω' ρ u) :
    (ρ = π ∧ u = .shrLoan ℓ v) ∨
      (∃ R : LLBC.PathElems, ρ = π ++ [LLBC.PathElem.loan] ++ R ∧ LLBC.EnvRead Ω (π ++ R) u) ∨
      (¬ π.IsPrefix ρ ∧ ∃ u₀, LLBC.EnvRead Ω ρ u₀ ∧ SkelRoot (FRel ℓ v) u₀ u) := by
  rcases EnvWrite.read_new h.w hr with ⟨R, hρ, hR⟩ | ⟨u₀, hu₀, hc⟩
  · subst hρ
    rcases read_shrLoan_inv' hR with ⟨hR', hu⟩ | ⟨R', hR', hv'⟩
    · subst hR'
      refine Or.inl ⟨?_, hu⟩
      exact Path.append_nil π
    · subst hR'
      refine Or.inr (Or.inl ⟨R', ?_, h.hv.append hv'⟩)
      rw [Path.append_assoc]
      rfl
  · rcases hc with ⟨R, hR, hne, hw'⟩ | ⟨hu, hd⟩
    · exact Or.inr (Or.inr ⟨not_isPrefix_of_strict hR hne, u₀, hu₀, h.above hu₀ hR hne hw'⟩)
    · subst hu
      exact Or.inr (Or.inr ⟨hd.1, u, hu₀, .refl rfl⟩)

/-- Old reads survive, moved by `lG`. -/
theorem FSetup.fw (h : FSetup D Ω Ω' π ℓ v) {ρ : LLBC.Path} {u₀ : LLBC.Value}
    (hr : LLBC.EnvRead Ω ρ u₀) : ∃ u, LLBC.EnvRead Ω' (lG π ρ) u ∧ SkelRoot (FRel ℓ v) u₀ u := by
  by_cases hp : π.IsPrefix ρ
  · have hρ := Path.eq_append_of_isPrefix hp
    have hR : LLBC.Read v (ρ.projs.drop π.projs.length) u₀ := EnvRead.split h.hv (hρ ▸ hr)
    rw [hρ, lG_append]
    have hnew := h.newSL.append (LLBC.Read.shrLoan rfl rfl hR)
    rw [show π ++ (LLBC.PathElem.loan :: ρ.projs.drop π.projs.length) =
      π ++ [LLBC.PathElem.loan] ++ ρ.projs.drop π.projs.length by rw [Path.append_assoc]; rfl]
      at hnew
    exact ⟨u₀, hnew, .refl rfl⟩
  · rw [lG_of_not hp]
    obtain ⟨u, hu, hc⟩ := EnvWrite.read_old h.w hr hp
    rcases hc with ⟨R, hR, hne, hw'⟩ | ⟨hu', _⟩
    · exact ⟨u, hu, h.above hr hR hne hw'⟩
    · subst hu'
      exact ⟨u, hu, .refl rfl⟩

/-- Every new read other than the fresh loan maps back along `lF`. -/
theorem FSetup.hbwd (h : FSetup D Ω Ω' π ℓ v) {ρ : LLBC.Path} {u : LLBC.Value}
    (hr : LLBC.EnvRead Ω' ρ u) (hne : ρ ≠ π) :
    ∃ u₀, LLBC.EnvRead Ω (lF π ρ) u₀ ∧ SkelRoot (FRel ℓ v) u₀ u := by
  rcases h.bw hr with ⟨hρ, _⟩ | ⟨R, hρ, hu⟩ | ⟨hp, u₀, hu₀, hroot⟩
  · exact absurd hρ hne
  · subst hρ
    rw [lF_append]
    exact ⟨u, hu, .refl rfl⟩
  · rw [lF_of_not hp]
    exact ⟨u₀, hu₀, hroot⟩

theorem FSetup.lG_lF (h : FSetup D Ω Ω' π ℓ v) {ρ : LLBC.Path} {u : LLBC.Value}
    (hr : LLBC.EnvRead Ω' ρ u) (hne : ρ ≠ π) : lG π (lF π ρ) = ρ := by
  rcases h.bw hr with ⟨hρ, _⟩ | ⟨R, hρ, _⟩ | ⟨hp, _⟩
  · exact absurd hρ hne
  · subst hρ
    rw [lF_append, lG_append]
  · rw [lF_of_not hp, lG_of_not hp]

theorem FSetup.inj (h : FSetup D Ω Ω' π ℓ v) {ρ₁ ρ₂ : LLBC.Path} {u₁ u₂ : LLBC.Value}
    (h₁ : LLBC.EnvRead Ω' ρ₁ u₁) (h₂ : LLBC.EnvRead Ω' ρ₂ u₂) (hne₁ : ρ₁ ≠ π) (hne₂ : ρ₂ ≠ π)
    (he : lF π ρ₁ = lF π ρ₂) : ρ₁ = ρ₂ := by
  rw [← h.lG_lF h₁ hne₁, ← h.lG_lF h₂ hne₂, he]

/-! ## Environment invariant -/

theorem FSetup.envSkel (h : FSetup D Ω Ω' π ℓ v) : EnvSkel NoNode (FJump ℓ v) Ω Ω' :=
  EnvWrite.skel h.hv h.w (.jump ⟨rfl, rfl⟩)

theorem FSetup.ops (h : FSetup D Ω Ω' π ℓ v) : AgreeOps D (Agree D NoNode (FJump ℓ v)) :=
  Agree.ops (NoNode.nodeStep D) h.hjl

/-- Reading through a rewritten value: the same path without the inserted `loan`. -/
theorem FSetup.read_through {x x' w' : LLBC.Value} {Pi : LLBC.PathElems}
    (hs : FRel ℓ v x x') (hr : LLBC.Read x' Pi w') :
    (∃ Pi' w, LLBC.Read x Pi' w ∧ Agree D NoNode (FJump ℓ v) w w' ∧
      pathDerefCount Pi' = pathDerefCount Pi) ∨ w' = .shrLoan ℓ v := by
  induction Pi generalizing x x' with
  | nil =>
      have hw := read_nil_inv hr
      subst hw
      rcases hs.cases_root with hroot | ⟨hN, _⟩ | ⟨_, hx'⟩
      · exact Or.inl ⟨[], x, .base rfl rfl, Or.inl hroot, rfl⟩
      · exact (hN : False).elim
      · exact Or.inr hx'
  | cons e Q ih =>
      rcases hs.cases_root with hroot | ⟨hN, _⟩ | ⟨hx, hx'⟩
      · obtain ⟨⟨hlen, hch⟩, hcp⟩ := hroot.childRel (fun _ => .refl rfl)
        obtain ⟨j, hj, hcj, hr'⟩ := read_cons_inv hr
        have hj' : j < (children x).length := hlen ▸ hj
        have hcj' : childPath x j = some e := (hcp j).symm.trans hcj
        rcases ih (hch j hj') hr' with ⟨Q', w, hw, hag, hd⟩ | hw'
        · refine Or.inl ⟨e :: Q', w, read_cons hj' hcj' hw, hag, ?_⟩
          rw [pathDerefCount_cons, pathDerefCount_cons, hd]
        · exact Or.inr hw'
      · exact (hN : False).elim
      · subst hx hx'
        obtain ⟨i, hi, hc, hr'⟩ := read_cons_inv hr
        simp only [children, List.length_singleton, Nat.lt_one_iff] at hi
        subst hi
        simp only [childPath, Option.some.injEq] at hc
        subst hc
        refine Or.inl ⟨Q, w', hr', Or.inl (.refl rfl), ?_⟩
        rw [pathDerefCount_cons]
        simp [derefCount]

theorem FSetup.hdep (h : FSetup D Ω Ω' π ℓ v) (ℓ₁ ℓ₂ : LLBC.LoanId) (k : Nat)
    (hd : BorrowDep Ω' ℓ₁ ℓ₂ k) : BorrowDep Ω ℓ₁ ℓ₂ k := by
  induction hd with
  | borrow hread hcur hpath hexcl hk =>
      have hne := h.ne_of hread (fun he => by subst he; cases hcur)
      obtain ⟨v_b, hv_b, hroot⟩ := h.hbwd hread hne
      obtain ⟨x, hcur', hx⟩ := Agree.current (D := D) (N := NoNode) (Or.inl hroot) hcur
      rcases FSetup.read_through (D := D) hx hpath with ⟨Pi', w, hw, hag', hd⟩ | hw'
      · exact .borrow hv_b hcur' hw (hag'.exclusive hexcl) (by rw [hk, hd])
      · subst hw'
        cases hexcl
  | loan hread hcur hpath hexcl hk =>
      have hne := h.ne_of hread (fun he => by subst he; cases hcur)
      obtain ⟨v_b, hv_b, hroot⟩ := h.hbwd hread hne
      obtain ⟨x, hcur', hx⟩ := Agree.current (D := D) (N := NoNode) (Or.inl hroot) hcur
      rcases FSetup.read_through (D := D) hx hpath with ⟨Pi', w, hw, hag', hd⟩ | hw'
      · exact .loan hv_b hcur' hw (hag'.exclusiveLoan hexcl) (by rw [hk, hd])
      · subst hw'
        cases hexcl
  | trans _ _ hn ih₁ ih₂ => exact .trans ih₁ ih₂ hn

/-- A new read holding a loan is the fresh loan, or maps back to an old read
    holding the same (old) loan. -/
theorem FSetup.loanAt (h : FSetup D Ω Ω' π ℓ v) {ρ : LLBC.Path} {u : LLBC.Value}
    {ℓ' : LLBC.LoanId} (hr : LLBC.EnvRead Ω' ρ u) (hl : loan u = some ℓ') :
    (ρ = π ∧ ℓ' = ℓ) ∨
      (ρ ≠ π ∧ ℓ' ≠ ℓ ∧ ∃ u₀, LLBC.EnvRead Ω (lF π ρ) u₀ ∧ SkelRoot (FRel ℓ v) u₀ u) := by
  by_cases hρ : ρ = π
  · subst ρ
    cases LLBC.EnvRead.deterministic hr h.newSL
    cases hl
    exact Or.inl ⟨rfl, rfl⟩
  · obtain ⟨u₀, hu₀, hroot⟩ := h.hbwd hr hρ
    have hl₀ := h.ops.loan (Or.inl hroot) hl
    refine Or.inr ⟨hρ, fun he => ?_, u₀, hu₀, hroot⟩
    subst he
    exact h.not_old hu₀ (loan_mem_loans hl₀)

theorem FSetup.envInv (h : FSetup D Ω Ω' π ℓ v) : EnvInv D Ω' where
  layoutWf b u hm := by
    obtain ⟨u₀, hu₀, he⟩ := elemsSkel_bindings_bwd h.envSkel hm
    exact he.layoutWf (NoNode.nodeStep D) h.hjl h.hjw (h.inv.layoutWf b u₀ hu₀)
  loanUnique ρ₁ ρ₂ u₁ u₂ ℓ' hr₁ hr₂ hl₁ hl₂ := by
    rcases h.loanAt hr₁ hl₁ with ⟨hρ₁, hℓ₁⟩ | ⟨hne₁, hℓ₁, u₀₁, hu₀₁, hroot₁⟩
    · rcases h.loanAt hr₂ hl₂ with ⟨hρ₂, _⟩ | ⟨_, hℓ₂, _⟩
      · rw [hρ₁, hρ₂]
      · exact absurd hℓ₁ hℓ₂
    · rcases h.loanAt hr₂ hl₂ with ⟨_, hℓ₂⟩ | ⟨hne₂, _, u₀₂, hu₀₂, hroot₂⟩
      · exact absurd hℓ₂ hℓ₁
      · exact h.inj hr₁ hr₂ hne₁ hne₂ (h.inv.loanUnique _ _ _ _ ℓ' hu₀₁ hu₀₂
          (h.ops.loan (Or.inl hroot₁) hl₁) (h.ops.loan (Or.inl hroot₂) hl₂))
  exclusiveUnique ρ₁ ρ₂ u₁ u₂ ℓ' hr₁ hr₂ hl₁ hl₂ := by
    have hne₁ := h.ne_of hr₁ (fun he => by subst he; cases hl₁)
    have hne₂ := h.ne_of hr₂ (fun he => by subst he; cases hl₂)
    obtain ⟨u₀₁, hu₀₁, hroot₁⟩ := h.hbwd hr₁ hne₁
    obtain ⟨u₀₂, hu₀₂, hroot₂⟩ := h.hbwd hr₂ hne₂
    exact h.inj hr₁ hr₂ hne₁ hne₂ (h.inv.exclusiveUnique _ _ _ _ ℓ' hu₀₁ hu₀₂
      (h.ops.exclusive (Or.inl hroot₁) hl₁) (h.ops.exclusive (Or.inl hroot₂) hl₂))
  exclusiveLoanLinked ρ v_l ℓ' hr hl := by
    have hne := h.ne_of hr (fun he => by subst he; cases hl)
    obtain ⟨u₀, hu₀, hroot⟩ := h.hbwd hr hne
    obtain ⟨ρ_b, v_b, hb, hlink⟩ :=
      h.inv.exclusiveLoanLinked _ u₀ ℓ' hu₀ (h.ops.exclusiveLoan (Or.inl hroot) hl)
    obtain ⟨u_b, hu_b, hroot_b⟩ := h.fw hb
    exact ⟨_, u_b, hu_b, Linked.skelRoot (NoNode.nodeStep D) h.hjl hroot hroot_b hlink⟩
  exclusiveLinked ρ v_b ℓ' hr hl := by
    have hne := h.ne_of hr (fun he => by subst he; cases hl)
    obtain ⟨u₀, hu₀, hroot⟩ := h.hbwd hr hne
    obtain ⟨ρ_l, v_l, hl', hlink⟩ :=
      h.inv.exclusiveLinked _ u₀ ℓ' hu₀ (h.ops.exclusive (Or.inl hroot) hl)
    obtain ⟨u_l, hu_l, hroot_l⟩ := h.fw hl'
    exact ⟨_, u_l, hu_l, Linked.skelRoot (NoNode.nodeStep D) h.hjl hroot_l hroot hlink⟩
  shrBorrowLoan ρ_b ρ_l ℓ' τ v_l hrb hrl hl := by
    have hneb := h.ne_of hrb (fun he => by cases he)
    obtain ⟨u₀, hu₀, hroot⟩ := h.hbwd hrb hneb
    have hu₀' := h.ops.shrBorrow (Or.inl hroot)
    subst hu₀'
    rcases h.loanAt hrl hl with ⟨_, hℓ⟩ | ⟨_, _, u₁, hu₁, hroot₁⟩
    · subst hℓ
      exact absurd (by simp [LLBC.Value.loans]) (h.not_old hu₀)
    · obtain ⟨x, hx, hc⟩ :=
        h.inv.shrBorrowLoan _ _ ℓ' τ u₁ hu₀ hu₁ (h.ops.loan (Or.inl hroot₁) hl)
      subst hx
      obtain ⟨x', hx', hc'⟩ := h.ops.shrLoan (Or.inl hroot₁) hl
      exact ⟨x', hx', hc' τ hc⟩
  boxUnique ρ₁ ρ₂ b u₁ u₂ hr₁ hr₂ := by
    have hne₁ := h.ne_of hr₁ (fun he => by cases he)
    have hne₂ := h.ne_of hr₂ (fun he => by cases he)
    obtain ⟨u₀₁, hu₀₁, hroot₁⟩ := h.hbwd hr₁ hne₁
    obtain ⟨u₀₂, hu₀₂, hroot₂⟩ := h.hbwd hr₂ hne₂
    obtain ⟨x₁, hx₁⟩ := h.ops.box (Or.inl hroot₁)
    obtain ⟨x₂, hx₂⟩ := h.ops.box (Or.inl hroot₂)
    subst hx₁ hx₂
    exact h.inj hr₁ hr₂ hne₁ hne₂ (h.inv.boxUnique _ _ _ _ _ hu₀₁ hu₀₂)
  acyclic ℓ' k hd := h.inv.acyclic ℓ' k (h.hdep ℓ' ℓ' k hd)

/-! ## The substitution -/

/-- σ with the fresh loan mapped to the PL location of `π`, if any. -/
noncomputable def freshσ (Ω_l : Env) (Ω : LLBC.Env) (σ : IdSubst) (π : LLBC.Path)
    (ℓ : LLBC.LoanId) : IdSubst where
  box := σ.box
  loan ℓ' := open Classical in
    if ℓ' = ℓ then (if h : ∃ p, Loc Ω_l Ω σ π p then some (Classical.choose h) else none)
    else σ.loan ℓ'
  box_inj := σ.box_inj

section Fresh

variable {Ω_l : Env} {σ : IdSubst}

theorem freshσ_ne {ℓ' : LLBC.LoanId} (hne : ℓ' ≠ ℓ) :
    (freshσ Ω_l Ω σ π ℓ).loan ℓ' = σ.loan ℓ' := by
  simp [freshσ, hne]

theorem freshσ_self_some {p : Path} (h : (freshσ Ω_l Ω σ π ℓ).loan ℓ = some p) :
    Loc Ω_l Ω σ π p := by
  simp only [freshσ, if_true] at h
  by_cases hex : ∃ p, Loc Ω_l Ω σ π p
  · rw [dif_pos hex] at h
    cases h
    exact Classical.choose_spec hex
  · rw [dif_neg hex] at h
    cases h

theorem freshσ_self_of_loc (hsep : Separated Ω_l Ω σ) {p : Path} (hl : Loc Ω_l Ω σ π p) :
    (freshσ Ω_l Ω σ π ℓ).loan ℓ = some p := by
  have hex : ∃ p, Loc Ω_l Ω σ π p := ⟨p, hl⟩
  simp only [freshσ, if_true]
  rw [dif_pos hex, hsep.locUnique _ _ _ (Classical.choose_spec hex) hl]

/-! ## Storage separation -/

theorem locSnoc_lF {ρ : LLBC.Path} (hne : ρ ≠ π) {e : LLBC.PathElem} {q : Path}
    (hq : Loc Ω_l Ω σ (lF π ρ ++ [e]) q) : Loc Ω_l Ω σ (lF π (ρ ++ [e])) q := by
  rw [lF_snoc (Or.inr hne)]
  exact hq

theorem FSetup.hloc (h : FSetup D Ω Ω' π ℓ v) (ρ' : LLBC.Path) (q : Path)
    (hl : Loc Ω_l Ω' (freshσ Ω_l Ω σ π ℓ) ρ' q) : Loc Ω_l Ω σ (lF π ρ') q := by
  induction hl with
  | @binder ρ q x id_block i hm hρ hπ =>
      subst hρ
      have hnp : ¬ π.IsPrefix ⟨i, []⟩ ∨ π = ⟨i, []⟩ := by
        by_cases hp : π.IsPrefix ⟨i, []⟩
        · right
          obtain ⟨j, P⟩ := π
          obtain ⟨hpos, R, hR⟩ := hp
          simp only at hpos hR
          subst hpos
          rw [List.append_eq_nil_iff] at hR
          rw [hR.1]
        · exact Or.inl hp
      have hold : Loc Ω_l Ω σ ⟨i, []⟩ q := .binder (hm.skel_bwd h.envSkel) rfl hπ
      rcases hnp with hp | hp
      · rw [lF_of_not hp]
        exact hold
      · rw [← hp, lF_self]
        rw [← hp] at hold
        exact hold
  | @loan ρ q u ℓ' hread hloan hσ' =>
      rcases h.loanAt hread hloan with ⟨hρ, hℓ⟩ | ⟨hne, hℓ, u₀, hu₀, hroot⟩
      · subst hρ hℓ
        rw [lF_self]
        exact freshσ_self_some hσ'
      · rw [freshσ_ne hℓ] at hσ'
        exact .loan hu₀ (h.ops.loan (Or.inl hroot) hloan) hσ'
  | @mutBorrow ρ ρ' q ℓ' w hread hσ' hρ =>
      subst hρ
      have hne := h.ne_of hread (fun he => by cases he)
      obtain ⟨u₀, hu₀, hroot⟩ := h.hbwd hread hne
      obtain ⟨x, hx, _⟩ := Agree.mutBorrow (D := D) (Or.inl hroot)
      subst hx
      have hℓ : ℓ' ≠ ℓ := fun he => by
        subst he
        exact h.not_old hu₀ (by simp [LLBC.Value.loans])
      rw [freshσ_ne hℓ] at hσ'
      exact locSnoc_lF hne (.mutBorrow hu₀ hσ' rfl)
  | @cyclicMutBorrow ρ ρ' q ℓ' τ w hread hσ' hρ =>
      subst hρ
      have hne := h.ne_of hread (fun he => by cases he)
      obtain ⟨u₀, hu₀, hroot⟩ := h.hbwd hread hne
      obtain ⟨x, hx, _⟩ := Agree.cyclicMutBorrow (D := D) (Or.inl hroot)
      subst hx
      have hℓ : ℓ' ≠ ℓ := fun he => by
        subst he
        exact h.not_old hu₀ (by simp [LLBC.Value.loans])
      rw [freshσ_ne hℓ] at hσ'
      exact locSnoc_lF hne (.cyclicMutBorrow hu₀ hσ' rfl)
  | box hread hσ' hρ hπ =>
      subst hρ
      have hne := h.ne_of hread (fun he => by cases he)
      obtain ⟨u₀, hu₀, hroot⟩ := h.hbwd hread hne
      obtain ⟨x, hx⟩ := h.ops.box (Or.inl hroot)
      subst hx
      exact locSnoc_lF hne (.box hu₀ hσ' rfl hπ)
  | field _ hread hf hρ hπ ih =>
      subst hρ hπ
      have hne := h.ne_of hread (fun he => by
        subst he
        exact not_hasField_of (fun _ h => by cases h) (fun _ _ _ _ h => by cases h) hf)
      obtain ⟨u₀, hu₀, hroot⟩ := h.hbwd hread hne
      exact locSnoc_lF hne (.field ih hu₀ (Agree.hasField (D := D) (Or.inl hroot) hf) rfl rfl)
  | @transparentLoan ρ ρ' q u _ hread ht hρ ih =>
      subst hρ
      by_cases hne : ρ = π
      · subst ρ
        rw [lF_self']
        rw [lF_self] at ih
        exact ih
      · obtain ⟨u₀, hu₀, hroot⟩ := h.hbwd hread hne
        exact locSnoc_lF hne
          (.transparentLoan ih hu₀ (Agree.transparentLoan (D := D) (Or.inl hroot) ht) rfl)

/-- A step into `π` from its parent continues through the fresh loan. -/
theorem FSetup.inStep (h : FSetup D Ω Ω' π ℓ v) {a : LLBC.Path} {e : LLBC.PathElem}
    {Pi : PathElems} {x : LLBC.Path} (hin : InPlace Ω' (lG π (a ++ [e])) Pi x) :
    InPlace Ω' (lG π a ++ [e]) Pi x := by
  rcases reloc_snoc π (π ++ [LLBC.PathElem.loan]) a e with he | he
  · rw [show lG π (a ++ [e]) = lG π a ++ [e] from he] at hin
    exact hin
  · have hp : ¬ π.IsPrefix a := by
      rw [← he]
      exact not_snoc_isPrefix a e
    rw [lG_of_not hp, he]
    rw [he, lG_self] at hin
    exact .transparentLoan h.newSL (.inl ⟨_, _, rfl⟩) hin

theorem FSetup.inPlaceFwd (h : FSetup D Ω Ω' π ℓ v) {a b : LLBC.Path} {Pi : PathElems}
    (hin : InPlace Ω a Pi b) : InPlace Ω' (lG π a) Pi (lG π b) := by
  induction hin with
  | base hPi hρ =>
      subst hρ
      exact .base hPi rfl
  | @field a b Pi Pi' u i hread hf _ hPi ih =>
      obtain ⟨u', hu', hroot⟩ := h.fw hread
      exact .field hu' (hroot.hasField_fwd hf) (h.inStep ih) hPi
  | @transparentLoan a b Pi u hread ht _ ih =>
      obtain ⟨u', hu', hroot⟩ := h.fw hread
      exact .transparentLoan hu' (hroot.transparentLoan_fwd ht) (h.inStep ih)
  | @mutLoan a ρ_b b Pi ℓ' τ w hloan hborrow _ ih =>
      obtain ⟨u₁, hu₁, hroot₁⟩ := h.fw hloan
      obtain ⟨u₂, hu₂, hroot₂⟩ := h.fw hborrow
      have hu₁' := hroot₁.leaf_fwd rfl
      subst hu₁'
      obtain ⟨w', hw', _⟩ := hroot₂.mutBorrow_fwd (fun _ => (.refl rfl : FRel ℓ v _ _))
      subst hw'
      exact .mutLoan hu₁ hu₂ (h.inStep ih)
  | @cyclicMutLoan a ρ_b b Pi ℓ' τ τ_b' w hloan hborrow _ ih =>
      obtain ⟨u₁, hu₁, hroot₁⟩ := h.fw hloan
      obtain ⟨u₂, hu₂, hroot₂⟩ := h.fw hborrow
      have hu₁' := hroot₁.leaf_fwd rfl
      subst hu₁'
      obtain ⟨w', hw', _⟩ := hroot₂.cyclicMutBorrow_fwd (fun _ => (.refl rfl : FRel ℓ v _ _))
      subst hw'
      exact .cyclicMutLoan hu₁ hu₂ (h.inStep ih)

theorem FSetup.separated (h : FSetup D Ω Ω' π ℓ v) (hsep : Separated Ω_l Ω σ) :
    Separated Ω_l Ω' (freshσ Ω_l Ω σ π ℓ) where
  locUnique ρ q q' hl hl' := hsep.locUnique _ _ _ (h.hloc ρ q hl) (h.hloc ρ q' hl')
  inPlace ρ₁ ρ₂ q Pi u₁ u₂ hl₁ hl₂ hr₁ hr₂ hc₁ hc₂ := by
    have hne₁ := h.ne_of hr₁ (fun he => by subst he; exact hc₁)
    have hne₂ := h.ne_of hr₂ (fun he => by subst he; exact hc₂)
    obtain ⟨u₀₁, hu₀₁, hroot₁⟩ := h.hbwd hr₁ hne₁
    obtain ⟨u₀₂, hu₀₂, hroot₂⟩ := h.hbwd hr₂ hne₂
    have hin := hsep.inPlace _ _ q Pi u₀₁ u₀₂ (h.hloc _ _ hl₁) (h.hloc _ _ hl₂) hu₀₁ hu₀₂
      (h.ops.concreteCell (Or.inl hroot₁) hc₁) (h.ops.concreteCell (Or.inl hroot₂) hc₂)
    have := h.inPlaceFwd hin
    rwa [h.lG_lF hr₁ hne₁, h.lG_lF hr₂ hne₂] at this
  boxFresh := hsep.boxFresh
  blocksDistinct := hsep.blocksDistinct

end Fresh

/-! ## The relation, rebuilt from local conditions -/

theorem borrowOf_mem_loans {w : LLBC.Value} {ℓ' : LLBC.LoanId} (h : borrowOf w = some ℓ') :
    ℓ' ∈ w.loans := by
  cases w with
  | mutBorrow | shrBorrow | resBorrow | cyclicResBorrow =>
      cases h
      simp [LLBC.Value.loans]
  | lit | tuple | mutLoan | cyclicMutLoan | cyclicMutBorrow | resLoan | cyclicResLoan | shrLoan
  | box | adt | bot | fnPtr =>
      cases h

theorem FSetup.reach_bwd (h : FSetup D Ω Ω' π ℓ v) {ρ : LLBC.Path} (hr : Reach Ω' ρ) :
    Reach Ω (lF π ρ) := by
  induction hr with
  | @root ρ i x v' hget hρ =>
      subst hρ
      obtain ⟨v₀, hget₀⟩ := EnvSkel.get_bwd h.envSkel hget
      have hnp : ¬ (π ++ [LLBC.PathElem.loan]).IsPrefix ⟨i, []⟩ := by
        rintro ⟨_, R, hR⟩
        change (π.projs ++ [LLBC.PathElem.loan]) ++ R = [] at hR
        simp at hR
      rw [show lF π ⟨i, []⟩ = ⟨i, []⟩ from reloc_of_not hnp]
      exact .root hget₀ rfl
  | @child ρ ρ' u w e _ hread hstep he hρ ih =>
      subst hρ
      by_cases hne : ρ = π
      · subst ρ
        cases LLBC.EnvRead.deterministic hread h.newSL
        rcases read_shrLoan_inv' hstep with ⟨h1, _⟩ | ⟨R', hR', _⟩
        · cases h1
        · cases hR'
          rw [lF_self']
          rw [lF_self] at ih
          exact ih
      · obtain ⟨u₀, hu₀, hroot⟩ := h.hbwd hread hne
        obtain ⟨x, hx⟩ := hroot.read_bwd (fun _ => .refl rfl) hstep
        rw [lF_snoc (Or.inr hne)]
        exact .child ih hu₀ hx he rfl
  | mutLoan _ hread hb hρ ih =>
      subst hρ
      have hne := h.ne_of hread (fun he => by cases he)
      have hneb := h.ne_of hb (fun he => by cases he)
      obtain ⟨u₀, hu₀, hroot⟩ := h.hbwd hread hne
      have hu₀' := hroot.eq_of_leaf rfl (fun _ h => by cases h) (fun _ _ _ _ h => by cases h)
      subst hu₀'
      obtain ⟨u₁, hu₁, hroot₁⟩ := h.hbwd hb hneb
      obtain ⟨x, hx⟩ := hroot₁.mutBorrow_bwd
      subst hx
      rw [lF_snoc (Or.inr hneb)]
      exact .mutLoan ih hu₀ hu₁ rfl
  | cyclicMutLoan _ hread hb hρ ih =>
      subst hρ
      have hne := h.ne_of hread (fun he => by cases he)
      have hneb := h.ne_of hb (fun he => by cases he)
      obtain ⟨u₀, hu₀, hroot⟩ := h.hbwd hread hne
      have hu₀' := hroot.eq_of_leaf rfl (fun _ h => by cases h) (fun _ _ _ _ h => by cases h)
      subst hu₀'
      obtain ⟨u₁, hu₁, hroot₁⟩ := h.hbwd hb hneb
      obtain ⟨x, hx⟩ := hroot₁.cyclicMutBorrow_bwd
      subst hx
      rw [lF_snoc (Or.inr hneb)]
      exact .cyclicMutLoan ih hu₀ hu₁ rfl
  | @shrBorrow ρ ρ_l ρ' ℓ' τ w _ hread hl hρ ih =>
      subst hρ
      have hne := h.ne_of hread (fun he => by cases he)
      obtain ⟨u₀, hu₀, hroot⟩ := h.hbwd hread hne
      have hu₀' := hroot.eq_of_leaf rfl (fun _ h => by cases h) (fun _ _ _ _ h => by cases h)
      subst hu₀'
      have hℓ : ℓ' ≠ ℓ := fun he => by
        subst he
        exact h.not_old hu₀ (by simp [LLBC.Value.loans])
      have hnel := h.ne_of hl (fun he => by cases he; exact hℓ rfl)
      obtain ⟨u₁, hu₁, hroot₁⟩ := h.hbwd hl hnel
      obtain ⟨x, hx⟩ := hroot₁.shrLoan_bwd
      subst hx
      rw [lF_snoc (Or.inr hnel)]
      exact .shrBorrow ih hu₀ hu₁ rfl
  | resBorrow _ hread hl hρ ih =>
      subst hρ
      have hne := h.ne_of hread (fun he => by cases he)
      have hnel := h.ne_of hl (fun he => by cases he)
      obtain ⟨u₀, hu₀, hroot⟩ := h.hbwd hread hne
      have hu₀' := hroot.eq_of_leaf rfl (fun _ h => by cases h) (fun _ _ _ _ h => by cases h)
      subst hu₀'
      obtain ⟨u₁, hu₁, hroot₁⟩ := h.hbwd hl hnel
      obtain ⟨x, hx⟩ := hroot₁.resLoan_bwd
      subst hx
      rw [lF_snoc (Or.inr hnel)]
      exact .resBorrow ih hu₀ hu₁ rfl
  | cyclicResBorrow _ hread hl hρ ih =>
      subst hρ
      have hne := h.ne_of hread (fun he => by cases he)
      have hnel := h.ne_of hl (fun he => by cases he)
      obtain ⟨u₀, hu₀, hroot⟩ := h.hbwd hread hne
      have hu₀' := hroot.eq_of_leaf rfl (fun _ h => by cases h) (fun _ _ _ _ h => by cases h)
      subst hu₀'
      obtain ⟨u₁, hu₁, hroot₁⟩ := h.hbwd hl hnel
      obtain ⟨x, hx⟩ := hroot₁.cyclicResLoan_bwd
      subst hx
      rw [lF_snoc (Or.inr hnel)]
      exact .cyclicResBorrow ih hu₀ hu₁ rfl

section Rel

variable {Ω_l : Env} {σ : IdSubst} {H : Heap}

theorem FSetup.localOK (h : FSetup D Ω Ω' π ℓ v) (hsep : Separated Ω_l Ω σ)
    (hrel : ∀ n, EnvRel D H Ω σ n Ω_l Ω) (hσℓ : σ.loan ℓ = none) (ρ' : LLBC.Path) (q : Path)
    (hr : Reach Ω' ρ') (hl : Loc Ω_l Ω' (freshσ Ω_l Ω σ π ℓ) ρ' q) :
    ∃ v_r v_l, LLBC.EnvRead Ω' ρ' v_r ∧ HeapRead H q v_l ∧
      LocalOK D H Ω' (freshσ Ω_l Ω σ π ℓ) q v_l v_r := by
  obtain ⟨u, hu⟩ := hr.read
  obtain ⟨u₀, v_l, hu₀, hh, hok, _⟩ :=
    Reach.localOK h.inv hsep hrel (h.reach_bwd hr) (h.hloc ρ' q hl)
  refine ⟨u, v_l, hu, hh, ?_⟩
  by_cases hne : ρ' = π
  · subst ρ'
    cases LLBC.EnvRead.deterministic hu h.newSL
    rw [lF_self] at hu₀
    cases LLBC.EnvRead.deterministic hu₀ h.hv
    obtain ⟨⟨τ₁, τ₂, h₁, h₂, hc⟩, _⟩ := hok
    refine ⟨⟨τ₁, τ₂, h₁, by simp [LLBC.Value.layout, h₂], hc⟩, ?_⟩
    have hlo : Loc Ω_l Ω σ π q := by
      have := h.hloc π q hl
      rwa [lF_self] at this
    exact freshσ_self_of_loc hsep hlo
  · obtain ⟨u₁, hu₁, hroot⟩ := h.hbwd hu hne
    cases LLBC.EnvRead.deterministic hu₀ hu₁
    have hR : ∀ u, FRel ℓ v u u := fun _ => .refl rfl
    refine hok.transport hroot (Skel.layRel (NoNode.nodeStep D) h.hjl hroot.toSkel)
      ?_ (fun _ _ h => h) ?_ ?_ ?_ ?_ ?_
    · intro ℓ' p hp
      have hℓ : ℓ' ≠ ℓ := fun he => by
        subst he
        rw [hσℓ] at hp
        cases hp
      rw [freshσ_ne hℓ]
      exact hp
    · intro ℓ' τ ρ_b w _ hb
      obtain ⟨w', hw', hroot'⟩ := h.fw hb
      obtain ⟨u', hu', _⟩ := hroot'.mutBorrow_fwd hR
      subst hu'
      exact ⟨_, _, hw'⟩
    · intro ℓ' τ ρ_b τ_b w _ hb
      obtain ⟨w', hw', hroot'⟩ := h.fw hb
      obtain ⟨u', hu', _⟩ := hroot'.cyclicMutBorrow_fwd hR
      subst hu'
      exact ⟨_, _, _, hw'⟩
    · intro ℓ' τ ρ_l w τ_f _ hl'
      obtain ⟨w', hw', hroot'⟩ := h.fw hl'
      obtain ⟨u', hu', _⟩ := hroot'.resLoan_fwd hR
      subst hu'
      exact ⟨_, _, _, hw'⟩
    · intro ℓ' τ ρ_l τ_f w _ hl'
      obtain ⟨w', hw', hroot'⟩ := h.fw hl'
      obtain ⟨u', hu', _⟩ := hroot'.cyclicResLoan_fwd hR
      subst hu'
      exact ⟨_, _, _, hw'⟩
    · intro ℓ' τ ρ_l w hu' hsl
      subst hu'
      have hℓ : ℓ' ≠ ℓ := fun he => by
        subst he
        exact h.not_old hu₀ (by simp [LLBC.Value.loans])
      have hnel := h.ne_of hsl (fun he => by cases he; exact hℓ rfl)
      obtain ⟨u₂, hu₂, hroot₂⟩ := h.hbwd hsl hnel
      obtain ⟨x, hx⟩ := hroot₂.shrLoan_bwd
      subst hx
      exact ⟨_, _, hu₂⟩

theorem FSetup.envRel (h : FSetup D Ω Ω' π ℓ v) (hsep : Separated Ω_l Ω σ)
    (hrel : ∀ n, EnvRel D H Ω σ n Ω_l Ω) (hσℓ : σ.loan ℓ = none) :
    ∀ n, EnvRel D H Ω' (freshσ Ω_l Ω σ π ℓ) n Ω_l Ω' :=
  EnvRel.ofLocal h.envInv ((hrel 1).aligned.ofSkel h.envSkel)
    (fun ρ' q hr hl => h.localOK hsep hrel hσℓ ρ' q hr hl)

end Rel

/-! ## The reorganization -/

/-- `Reorg-SharedLoan-Fresh` preserves the simulation invariant. -/
theorem sim_shrLoanFresh {S : State} (hv : LLBC.EnvRead Ω π v) (hfresh : Ω.FreshLoan ℓ)
    (hw : LLBC.EnvWrite Ω π (.shrLoan ℓ v) Ω')
    (hinv : EnvInv D Ω ∧ S.Closed ∧ ∃ σ : IdSubst, Separated S.env Ω σ ∧
      ∀ n, EnvRel D S.heap Ω σ n S.env Ω) :
    EnvInv D Ω' ∧ S.Closed ∧ ∃ σ : IdSubst, Separated S.env Ω' σ ∧
      ∀ n, EnvRel D S.heap Ω' σ n S.env Ω' := by
  obtain ⟨henv, hclosed, σ₀, hsep₀, hrel₀⟩ := hinv
  have h : FSetup D Ω Ω' π ℓ v := ⟨henv, hv, hfresh, hw⟩
  have hsep := hsep₀.normσ
  have hrel : ∀ n, EnvRel D S.heap Ω (normσ Ω σ₀) n S.env Ω := fun n => (hrel₀ n).normσ [] rfl
  have hσℓ : (normσ Ω σ₀).loan ℓ = none := by
    cases hσ : (normσ Ω σ₀).loan ℓ with
    | none => rfl
    | some p =>
        exfalso
        obtain ⟨⟨ρ, u, _, hu, hl⟩, _⟩ := normσ_loan_some hσ
        rcases hl with hl | hl
        · exact h.not_old hu (loan_mem_loans hl)
        · exact h.not_old hu (borrowOf_mem_loans hl)
  exact ⟨h.envInv, hclosed, _, h.separated hsep, h.envRel hsep hrel hσℓ⟩

end BorrowCheck.PL.Sim

end
