module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.ResEnd

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Making a mutable borrow cyclic (`Reorg-MutableBorrow-Cyclic`)

`MB ℓ v` at `π_b` becomes `CMB ℓ τ_b v'`, where `v'` is `v` with its `ML ℓ τ_l`
at `Pi_l` replaced by `CML ℓ τ_l`. Old and new values are related by
`Skel NoNode (CJump …)`; paths below `π_b` swap their `*` for `cycle` (`cF`), and
back along `cG`. -/

/-- The jump steps of the rule. -/
def CJump (ℓ : LLBC.LoanId) (v v' : LLBC.Value) (τ_l τ_b : BC.Value) (u u' : LLBC.Value) :
    Prop :=
  (u = .mutBorrow ℓ v ∧ u' = .cyclicMutBorrow ℓ τ_b v') ∨
    (u = .mutLoan ℓ τ_l ∧ u' = .cyclicMutLoan ℓ τ_l)

/-- The loan jump alone. -/
def CJumpL (ℓ : LLBC.LoanId) (τ_l : BC.Value) (u u' : LLBC.Value) : Prop :=
  u = .mutLoan ℓ τ_l ∧ u' = .cyclicMutLoan ℓ τ_l

/-- The relation of the rule. -/
abbrev CRel (ℓ : LLBC.LoanId) (v v' : LLBC.Value) (τ_l τ_b : BC.Value) :
    LLBC.Value → LLBC.Value → Prop :=
  Skel NoNode (CJump ℓ v v' τ_l τ_b)

/-- Root agreement: a congruence or one of the two jumps. -/
def CAgree (D : BC.DeclCtx) (ℓ : LLBC.LoanId) (v v' : LLBC.Value) (τ_l τ_b : BC.Value)
    (w w' : LLBC.Value) : Prop :=
  Agree D NoNode (CJump ℓ v v' τ_l τ_b) w w' ∨ CJump ℓ v v' τ_l τ_b w w'

/-- The premises of the rule together with the old invariant. -/
structure CSetup (D : BC.DeclCtx) (Ω Ω' : LLBC.Env) (π_b : LLBC.Path) (Pi_l : LLBC.PathElems)
    (ℓ : LLBC.LoanId) (v v' : LLBC.Value) (τ_l τ_b : BC.Value) : Prop where
  inv : EnvInv D Ω
  hb : LLBC.EnvRead Ω π_b (.mutBorrow ℓ v)
  hr : LLBC.Read v Pi_l (.mutLoan ℓ τ_l)
  hw : LLBC.Write v Pi_l (.cyclicMutLoan ℓ τ_l) v'
  lay : (LLBC.Value.mutBorrow ℓ v).HasLayout D τ_b
  w2 : LLBC.EnvWrite Ω π_b (.cyclicMutBorrow ℓ τ_b v') Ω'

/-- New path ↦ old path. -/
noncomputable abbrev cG (π_b : LLBC.Path) : LLBC.Path → LLBC.Path :=
  reloc (π_b ++ [LLBC.PathElem.cycle]) (π_b ++ [LLBC.PathElem.deref])

/-- Old path ↦ new path. -/
noncomputable abbrev cF (π_b : LLBC.Path) : LLBC.Path → LLBC.Path :=
  reloc (π_b ++ [LLBC.PathElem.deref]) (π_b ++ [LLBC.PathElem.cycle])

theorem Skel.monoJ {N J J' : LLBC.Value → LLBC.Value → Prop}
    (hJ : ∀ {a b : LLBC.Value}, J a b → J' a b) {v v' : LLBC.Value} (h : Skel N J v v') :
    Skel N J' v v' := by
  induction h with
  | refl hv => exact .refl hv
  | jump hj => exact .jump (hJ hj)
  | node hN hlen _ ih => exact .node hN hlen ih
  | tuple hv hv' hlen _ ih => exact .tuple hv hv' hlen ih
  | adt hv hv' hlen _ ih => exact .adt hv hv' hlen ih
  | mutBorrow hv hv' _ ih => exact .mutBorrow hv hv' ih
  | cyclicMutBorrow hv hv' _ ih => exact .cyclicMutBorrow hv hv' ih
  | shrLoan hv hv' _ ih => exact .shrLoan hv hv' ih
  | resLoan hv hv' _ ih => exact .resLoan hv hv' ih
  | cyclicResLoan hv hv' _ ih => exact .cyclicResLoan hv hv' ih
  | box hv hv' _ ih => exact .box hv hv' ih

variable {D : BC.DeclCtx} {Ω Ω' : LLBC.Env} {π_b : LLBC.Path} {Pi_l : LLBC.PathElems}
  {ℓ : LLBC.LoanId} {v v' : LLBC.Value} {τ_l τ_b : BC.Value}

/-! ## Paths -/

theorem cG_cons (R : LLBC.PathElems) :
    cG π_b (π_b ++ (LLBC.PathElem.cycle :: R)) = π_b ++ (LLBC.PathElem.deref :: R) := by
  have h1 : π_b ++ (LLBC.PathElem.cycle :: R) = π_b ++ [LLBC.PathElem.cycle] ++ R := by
    rw [Path.append_assoc]
    rfl
  have h2 : π_b ++ (LLBC.PathElem.deref :: R) = π_b ++ [LLBC.PathElem.deref] ++ R := by
    rw [Path.append_assoc]
    rfl
  rw [h1, h2]
  exact reloc_append _ _ R

theorem cF_cons (R : LLBC.PathElems) :
    cF π_b (π_b ++ (LLBC.PathElem.deref :: R)) = π_b ++ (LLBC.PathElem.cycle :: R) := by
  have h1 : π_b ++ (LLBC.PathElem.deref :: R) = π_b ++ [LLBC.PathElem.deref] ++ R := by
    rw [Path.append_assoc]
    rfl
  have h2 : π_b ++ (LLBC.PathElem.cycle :: R) = π_b ++ [LLBC.PathElem.cycle] ++ R := by
    rw [Path.append_assoc]
    rfl
  rw [h1, h2]
  exact reloc_append _ _ R

theorem cG_self : cG π_b (π_b ++ [LLBC.PathElem.cycle]) = π_b ++ [LLBC.PathElem.deref] :=
  reloc_self _ _

theorem cF_self : cF π_b (π_b ++ [LLBC.PathElem.deref]) = π_b ++ [LLBC.PathElem.cycle] :=
  reloc_self _ _

theorem cG_of_not {ρ : LLBC.Path} (h : ¬ π_b.IsPrefix ρ) : cG π_b ρ = ρ :=
  reloc_of_not (fun hp => h (Path.isPrefix_of_append hp))

theorem cF_of_not {ρ : LLBC.Path} (h : ¬ π_b.IsPrefix ρ) : cF π_b ρ = ρ :=
  reloc_of_not (fun hp => h (Path.isPrefix_of_append hp))

theorem cG_b : cG π_b π_b = π_b := reloc_of_not (not_snoc_isPrefix π_b _)

theorem cF_b : cF π_b π_b = π_b := reloc_of_not (not_snoc_isPrefix π_b _)

theorem cG_root (i : Nat) : cG π_b ⟨i, []⟩ = ⟨i, []⟩ := by
  apply reloc_root
  show π_b.projs ++ [LLBC.PathElem.cycle] ≠ []
  simp

theorem cG_snoc {ρ : LLBC.Path} {e : LLBC.PathElem} (h : e ≠ .cycle ∨ ρ ≠ π_b) :
    cG π_b (ρ ++ [e]) = cG π_b ρ ++ [e] :=
  reloc_snoc_ne rfl h

theorem cF_snoc {ρ : LLBC.Path} {e : LLBC.PathElem} (h : e ≠ .deref ∨ ρ ≠ π_b) :
    cF π_b (ρ ++ [e]) = cF π_b ρ ++ [e] :=
  reloc_snoc_ne rfl h

/-! ## Basic facts -/

theorem CJump.no_reads {a b x y : LLBC.Value} {e : LLBC.PathElem} {Q : LLBC.PathElems}
    (hJ : CJump ℓ v v' τ_l τ_b a b) (ha : LLBC.Read a (e :: Q) x)
    (hb : LLBC.Read b (e :: Q) y) : False := by
  rcases hJ with ⟨ha', hb'⟩ | ⟨ha', _⟩
  · subst ha' hb'
    obtain ⟨i, hi, hc, _⟩ := read_cons_inv ha
    obtain ⟨j, hj, hc', _⟩ := read_cons_inv hb
    simp only [children, List.length_singleton, Nat.lt_one_iff] at hi hj
    subst hi hj
    simp only [childPath, Option.some.injEq] at hc hc'
    rw [← hc] at hc'
    cases hc'
  · subst ha'
    obtain ⟨i, hi, _⟩ := read_cons_inv ha
    simp [children] at hi

theorem CSetup.hvvL (h : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b) :
    Skel NoNode (CJumpL ℓ τ_l) v v' :=
  Write.skel h.hw h.hr (.jump ⟨rfl, rfl⟩)

theorem CSetup.hvv (h : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b) : CRel ℓ v v' τ_l τ_b v v' :=
  h.hvvL.monoJ (fun hj => Or.inr hj)

theorem CSetup.newB (h : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b) :
    LLBC.EnvRead Ω' π_b (.cyclicMutBorrow ℓ τ_b v') :=
  EnvWrite.read_self h.w2

theorem CSetup.newV (h : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b) :
    LLBC.EnvRead Ω' (π_b ++ [LLBC.PathElem.cycle]) v' :=
  h.newB.append (.cyclicMutBorrow rfl rfl (.base rfl rfl))

theorem CSetup.newL (h : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b) :
    LLBC.EnvRead Ω' (π_b ++ (LLBC.PathElem.cycle :: Pi_l)) (.cyclicMutLoan ℓ τ_l) :=
  h.newB.append (.cyclicMutBorrow rfl rfl (Write.read_self h.hw))

theorem CSetup.oldL (h : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b) :
    LLBC.EnvRead Ω (π_b ++ (LLBC.PathElem.deref :: Pi_l)) (.mutLoan ℓ τ_l) :=
  h.hb.append (.mutBorrow rfl rfl h.hr)

theorem CSetup.compat (h : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b) : v.Compatible D τ_l := by
  obtain ⟨ρ', v_l, hr, hlink⟩ := h.inv.exclusiveLinked π_b _ ℓ h.hb rfl
  cases hlink with
  | mutLoan hvl hvb hc =>
      cases hvb
      subst hvl
      have hρ := h.inv.loanUnique _ _ _ _ ℓ hr h.oldL rfl rfl
      subst hρ
      cases LLBC.EnvRead.deterministic hr h.oldL
      exact hc
  | cyclicMutLoan _ hvb | resLoan _ hvb | cyclicResLoan _ hvb => cases hvb

theorem CSetup.hjlL (_ : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b) {u u' : LLBC.Value}
    (hJ : CJumpL ℓ τ_l u u') : LayRel D u u' := by
  obtain ⟨hu, hu'⟩ := hJ
  subst hu hu'
  intro τ hτ
  simp only [LLBC.Value.layout, Option.some.injEq] at hτ
  subst hτ
  exact ⟨_, by simp [LLBC.Value.layout], .refl rfl⟩

theorem CSetup.layRel_vv (h : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b) : LayRel D v v' :=
  h.hvvL.layRel (NoNode.nodeStep D) h.hjlL

theorem CSetup.hjl (h : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b) {u u' : LLBC.Value}
    (hJ : CJump ℓ v v' τ_l τ_b u u') : LayRel D u u' := by
  rcases hJ with ⟨hu, hu'⟩ | hJ
  · subst hu hu'
    intro τ hτ
    have hl : LLBC.Value.layout D (.mutBorrow ℓ v) = some τ_b := h.lay
    rw [hl] at hτ
    cases hτ
    exact ⟨τ_b, by simp [LLBC.Value.layout], .refl rfl⟩
  · exact h.hjlL hJ

theorem CSetup.wf_v' (h : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b) : LayoutWf D v' := by
  have hv : LayoutWf D v :=
    (h.inv.layoutWf_read h.hb).read (.mutBorrow rfl rfl (.base rfl rfl))
  refine h.hvvL.layoutWf (NoNode.nodeStep D) h.hjlL ?_ hv
  intro u u' hJ
  obtain ⟨_, hu'⟩ := hJ
  subst hu'
  refine .intro ⟨τ_l, by simp [LLBC.Value.layout]⟩ ?_ trivial
  intro w hw
  simp [children] at hw

theorem CSetup.hjw (h : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b) {u u' : LLBC.Value}
    (hJ : CJump ℓ v v' τ_l τ_b u u') : LayoutWf D u' := by
  rcases hJ with ⟨_, hu'⟩ | ⟨_, hu'⟩
  · subst hu'
    have hv : LayoutWf D v :=
      (h.inv.layoutWf_read h.hb).read (.mutBorrow rfl rfl (.base rfl rfl))
    obtain ⟨τ_v, hτ_v⟩ : ∃ τ, v.layout D = some τ := by
      cases hv with
      | intro hlay => exact hlay
    have hl : LLBC.Value.layout D (.mutBorrow ℓ v) = some τ_b := h.lay
    simp only [LLBC.Value.layout, hτ_v, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Option.some.injEq] at hl
    obtain ⟨τ', hτ', hc⟩ := h.layRel_vv τ_v hτ_v
    refine .intro ⟨τ_b, by simp [LLBC.Value.layout]⟩ ?_ ?_
    · intro w hw
      simp only [children, List.mem_singleton] at hw
      subst hw
      exact h.wf_v'
    · exact ⟨LLBC.erasedLifetime, τ_v, τ_v, by rw [← hl]; exact .refl rfl, .refl rfl, τ', hτ',
        .symm hc⟩
  · subst hu'
    refine .intro ⟨τ_l, by simp [LLBC.Value.layout]⟩ ?_ trivial
    intro w hw
    simp [children] at hw

/-! ## Reads in the new environment -/

theorem cAfter {u₁ w u₂ u₀ x : LLBC.Value} {P : LLBC.PathElems}
    (hw : LLBC.Write u₁ P w u₂) (hs : CRel ℓ v v' τ_l τ_b u₀ u₁) (hr₀ : LLBC.Read u₀ P x)
    (hr₁ : LLBC.Read u₁ P x) (hx : CRel ℓ v v' τ_l τ_b x w) :
    CRel ℓ v v' τ_l τ_b u₀ u₂ ∧ (P ≠ [] → SkelRoot (CRel ℓ v v' τ_l τ_b) u₀ u₂) :=
  Skel.after (fun h => (h : False).elim) (fun hJ ha hb => CJump.no_reads hJ ha hb) hw hs hr₀
    hr₁ hx

/-- Reads of the new content `v'`. -/
theorem CSetup.vbw (h : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b) {R : LLBC.PathElems}
    {u : LLBC.Value} (hr : LLBC.Read v' R u) :
    (R = Pi_l ∧ u = .cyclicMutLoan ℓ τ_l) ∨
      (¬ Pi_l <+: R ∧ ∃ u₀, LLBC.Read v R u₀ ∧ SkelRoot (CRel ℓ v v' τ_l τ_b) u₀ u) := by
  rcases Write.read_new h.hw hr with ⟨R', hR, hR'⟩ | ⟨u₀, hu₀, hc⟩
  · cases R' with
    | nil =>
        rw [List.append_nil] at hR
        exact Or.inl ⟨hR, read_nil_inv hR'⟩
    | cons e R'' =>
        obtain ⟨i, hi, _⟩ := read_cons_inv hR'
        simp [children] at hi
  · rcases hc with ⟨R', hR', hne, hw'⟩ | ⟨hu, hd⟩
    · have hl₀ : LLBC.Read u₀ R' (.mutLoan ℓ τ_l) := by
        obtain ⟨m, hm, hm'⟩ := Read.split (hR' ▸ h.hr)
        cases LLBC.Read.deterministic hm hu₀
        exact hm'
      refine Or.inr ⟨?_, u₀, hu₀, (cAfter hw' (.refl rfl) hl₀ hl₀ (.jump (Or.inr ⟨rfl, rfl⟩))).2 hne⟩
      intro hp
      obtain ⟨S, hS⟩ := hp
      rw [hR', List.append_assoc] at hS
      have := congrArg List.length hS
      simp only [List.length_append] at this
      exact hne (List.eq_nil_of_length_eq_zero (by omega))
    · subst hu
      exact Or.inr ⟨hd.1, u, hu₀, .refl rfl⟩

/-- Old reads of `v` away from the loan survive in `v'`. -/
theorem CSetup.vfw (h : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b) {R : LLBC.PathElems}
    {u₀ : LLBC.Value} (hr : LLBC.Read v R u₀) (hnp : ¬ Pi_l <+: R) :
    ∃ u, LLBC.Read v' R u ∧ SkelRoot (CRel ℓ v v' τ_l τ_b) u₀ u := by
  obtain ⟨u, hu, hc⟩ := Write.read_old h.hw hr hnp
  rcases hc with ⟨R', hR', hne, hw'⟩ | ⟨hu', _⟩
  · have hl₀ : LLBC.Read u₀ R' (.mutLoan ℓ τ_l) := by
      obtain ⟨m, hm, hm'⟩ := Read.split (hR' ▸ h.hr)
      cases LLBC.Read.deterministic hm hr
      exact hm'
    exact ⟨u, hu, (cAfter hw' (.refl rfl) hl₀ hl₀ (.jump (Or.inr ⟨rfl, rfl⟩))).2 hne⟩
  · subst hu'
    exact ⟨u, hu, .refl rfl⟩

/-- Classification of the reads of the new environment. -/
theorem CSetup.bw (h : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b) {ρ : LLBC.Path}
    {u : LLBC.Value} (hr : LLBC.EnvRead Ω' ρ u) :
    (ρ = π_b ∧ u = .cyclicMutBorrow ℓ τ_b v') ∨
      (ρ = π_b ++ (LLBC.PathElem.cycle :: Pi_l) ∧ u = .cyclicMutLoan ℓ τ_l) ∨
      (∃ R, ρ = π_b ++ (LLBC.PathElem.cycle :: R) ∧ ¬ Pi_l <+: R ∧
        ∃ u₀, LLBC.Read v R u₀ ∧ SkelRoot (CRel ℓ v v' τ_l τ_b) u₀ u) ∨
      (¬ π_b.IsPrefix ρ ∧ ∃ u₀, LLBC.EnvRead Ω ρ u₀ ∧ SkelRoot (CRel ℓ v v' τ_l τ_b) u₀ u) := by
  rcases EnvWrite.read_new h.w2 hr with ⟨R, hρ, hR⟩ | ⟨u₀, hu₀, hc⟩
  · subst hρ
    cases R with
    | nil =>
        rw [Path.append_nil]
        exact Or.inl ⟨rfl, read_nil_inv hR⟩
    | cons e R =>
        obtain ⟨i, hi, hc, hr'⟩ := read_cons_inv hR
        simp only [children, List.length_singleton, Nat.lt_one_iff] at hi hr'
        subst hi
        simp only [childPath, Option.some.injEq] at hc
        subst hc
        rcases h.vbw hr' with ⟨hR', hu⟩ | ⟨hnp, u₀, hu₀, hroot⟩
        · subst hR'
          exact Or.inr (Or.inl ⟨rfl, hu⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨R, rfl, hnp, u₀, hu₀, hroot⟩))
  · rcases hc with ⟨R, hR, hne, hw'⟩ | ⟨hu, hd⟩
    · have hb₀ : LLBC.Read u₀ R (.mutBorrow ℓ v) := EnvRead.split hu₀ (hR ▸ h.hb)
      exact Or.inr (Or.inr (Or.inr ⟨not_isPrefix_of_strict hR hne, u₀, hu₀,
        (cAfter hw' (.refl rfl) hb₀ hb₀ (.jump (Or.inl ⟨rfl, rfl⟩))).2 hne⟩))
    · subst hu
      exact Or.inr (Or.inr (Or.inr ⟨hd.1, u, hu₀, .refl rfl⟩))

/-- Old reads other than the ended borrow and its loan survive, moved by `cF`. -/
theorem CSetup.fw (h : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b) {ρ : LLBC.Path}
    {u₀ : LLBC.Value} (hr : LLBC.EnvRead Ω ρ u₀) (hnb : u₀ ≠ .mutBorrow ℓ v)
    (hnl : u₀ ≠ .mutLoan ℓ τ_l) :
    ∃ u, LLBC.EnvRead Ω' (cF π_b ρ) u ∧ SkelRoot (CRel ℓ v v' τ_l τ_b) u₀ u := by
  by_cases hpb : π_b.IsPrefix ρ
  · have hρ := Path.eq_append_of_isPrefix hpb
    have hR : LLBC.Read (.mutBorrow ℓ v) (ρ.projs.drop π_b.projs.length) u₀ :=
      EnvRead.split h.hb (hρ ▸ hr)
    cases hR' : ρ.projs.drop π_b.projs.length with
    | nil =>
        rw [hR'] at hR
        exact absurd (read_nil_inv hR) hnb
    | cons e R =>
        rw [hR'] at hR
        obtain ⟨i, hi, hc, hr'⟩ := read_cons_inv hR
        simp only [children, List.length_singleton, Nat.lt_one_iff] at hi hr'
        subst hi
        simp only [childPath, Option.some.injEq] at hc
        subst hc
        have hnp : ¬ Pi_l <+: R := by
          intro hp
          obtain ⟨S, hS⟩ := hp
          subst hS
          obtain ⟨m, hm, hm'⟩ := Read.split hr'
          cases LLBC.Read.deterministic hm h.hr
          cases S with
          | nil => exact hnl (read_nil_inv hm')
          | cons e S =>
              obtain ⟨i, hi, _⟩ := read_cons_inv hm'
              simp [children] at hi
        obtain ⟨u, hu, hroot⟩ := h.vfw hr' hnp
        rw [hρ, hR', cF_cons]
        exact ⟨u, h.newB.append (.cyclicMutBorrow rfl rfl hu), hroot⟩
  · rw [cF_of_not hpb]
    obtain ⟨u, hu, hc⟩ := EnvWrite.read_old h.w2 hr hpb
    rcases hc with ⟨R, hR, hne, hw'⟩ | ⟨hu', _⟩
    · have hb₀ : LLBC.Read u₀ R (.mutBorrow ℓ v) := EnvRead.split hr (hR ▸ h.hb)
      exact ⟨u, hu, (cAfter hw' (.refl rfl) hb₀ hb₀ (.jump (Or.inl ⟨rfl, rfl⟩))).2 hne⟩
    · subst hu'
      exact ⟨u, hu, .refl rfl⟩

theorem CSetup.cF_cG (h : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b) {ρ : LLBC.Path}
    {u : LLBC.Value} (hr : LLBC.EnvRead Ω' ρ u) : cF π_b (cG π_b ρ) = ρ := by
  rcases h.bw hr with ⟨hρ, _⟩ | ⟨hρ, _⟩ | ⟨R, hρ, _⟩ | ⟨hpb, _⟩
  · subst hρ
    rw [cG_b, cF_b]
  · subst hρ
    rw [cG_cons, cF_cons]
  · subst hρ
    rw [cG_cons, cF_cons]
  · rw [cG_of_not hpb, cF_of_not hpb]

theorem CSetup.hinj (h : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b) (ρ₁ ρ₂ : LLBC.Path)
    (w₁ w₂ : LLBC.Value) (h₁ : LLBC.EnvRead Ω' ρ₁ w₁) (h₂ : LLBC.EnvRead Ω' ρ₂ w₂)
    (he : cG π_b ρ₁ = cG π_b ρ₂) : ρ₁ = ρ₂ := by
  have := congrArg (cF π_b) he
  rwa [h.cF_cG h₁, h.cF_cG h₂] at this

theorem CSetup.eq_b (h : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b) {ρ : LLBC.Path}
    {u : LLBC.Value} (hr : LLBC.EnvRead Ω' ρ u) (he : cG π_b ρ = π_b) : ρ = π_b := by
  have := h.cF_cG hr
  rw [he, cF_b] at this
  exact this.symm

theorem CSetup.eq_l (h : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b) {ρ : LLBC.Path}
    {u : LLBC.Value} (hr : LLBC.EnvRead Ω' ρ u)
    (he : cG π_b ρ = π_b ++ (LLBC.PathElem.deref :: Pi_l)) :
    ρ = π_b ++ (LLBC.PathElem.cycle :: Pi_l) := by
  have := h.cF_cG hr
  rw [he, cF_cons] at this
  exact this.symm

/-- Every new read maps back along `cG` to an old read with root agreement. -/
theorem CSetup.hbwd (h : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b) (ρ' : LLBC.Path)
    (w' : LLBC.Value) (hr : LLBC.EnvRead Ω' ρ' w') :
    ∃ w, LLBC.EnvRead Ω (cG π_b ρ') w ∧ CAgree D ℓ v v' τ_l τ_b w w' := by
  rcases h.bw hr with ⟨hρ, hu⟩ | ⟨hρ, hu⟩ | ⟨R, hρ, _, u₀, hu₀, hroot⟩ | ⟨hpb, u₀, hu₀, hroot⟩
  · subst hρ hu
    rw [cG_b]
    exact ⟨_, h.hb, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · subst hρ hu
    rw [cG_cons]
    exact ⟨_, h.oldL, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  · subst hρ
    rw [cG_cons]
    exact ⟨u₀, h.hb.append (.mutBorrow rfl rfl hu₀), Or.inl (Or.inl hroot)⟩
  · rw [cG_of_not hpb]
    exact ⟨u₀, hu₀, Or.inl (Or.inl hroot)⟩

theorem CAgree.ops (hjl : ∀ {u u' : LLBC.Value}, CJump ℓ v v' τ_l τ_b u u' → LayRel D u u') :
    AgreeOps D (CAgree D ℓ v v' τ_l τ_b) where
  loan h hl := by
    rcases h with h | ⟨_, hw'⟩ | ⟨hw, hw'⟩
    · exact (Agree.ops (NoNode.nodeStep D) hjl).loan h hl
    · subst hw'
      cases hl
    · subst hw hw'
      exact hl
  exclusive h hl := by
    rcases h with h | ⟨hw, hw'⟩ | ⟨_, hw'⟩
    · exact (Agree.ops (NoNode.nodeStep D) hjl).exclusive h hl
    · subst hw hw'
      exact hl
    · subst hw'
      cases hl
  exclusiveLoan h hl := by
    rcases h with h | ⟨_, hw'⟩ | ⟨hw, hw'⟩
    · exact (Agree.ops (NoNode.nodeStep D) hjl).exclusiveLoan h hl
    · subst hw'
      cases hl
    · subst hw hw'
      exact hl
  shrBorrow h := by
    rcases h with h | ⟨_, hw'⟩ | ⟨_, hw'⟩
    · exact (Agree.ops (NoNode.nodeStep D) hjl).shrBorrow h
    · cases hw'
    · cases hw'
  box h := by
    rcases h with h | ⟨_, hw'⟩ | ⟨_, hw'⟩
    · exact (Agree.ops (NoNode.nodeStep D) hjl).box h
    · cases hw'
    · cases hw'
  shrLoan h hl := by
    rcases h with h | ⟨hw, _⟩ | ⟨hw, _⟩
    · exact (Agree.ops (NoNode.nodeStep D) hjl).shrLoan h hl
    · cases hw
    · cases hw
  concreteCell h hc := by
    rcases h with h | ⟨hw, _⟩ | ⟨_, hw'⟩
    · exact (Agree.ops (NoNode.nodeStep D) hjl).concreteCell h hc
    · subst hw
      trivial
    · subst hw'
      exact hc.elim

/-! ## Environment invariant -/

theorem CSetup.envSkel (h : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b) :
    EnvSkel NoNode (CJump ℓ v v' τ_l τ_b) Ω Ω' :=
  EnvWrite.skel h.hb h.w2 (.jump (Or.inl ⟨rfl, rfl⟩))

theorem CSetup.hwf (h : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b) (b : LLBC.Binder)
    (u' : LLBC.Value) (hm : (b, u') ∈ Ω'.bindings) : LayoutWf D u' := by
  obtain ⟨u, hu, he⟩ := elemsSkel_bindings_bwd h.envSkel hm
  exact he.layoutWf (NoNode.nodeStep D) h.hjl h.hjw (h.inv.layoutWf b u hu)

theorem CSetup.compat' (h : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b) : v'.Compatible D τ_l :=
  h.layRel_vv.compatible h.compat

theorem CSetup.hlinkL (h : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b) (ρ : LLBC.Path)
    (v_l v'_l : LLBC.Value) (ρ_b : LLBC.Path) (v_b : LLBC.Value) (ℓ' : LLBC.LoanId)
    (hr' : LLBC.EnvRead Ω' ρ v'_l) (hex : exclusiveLoan v'_l = some ℓ')
    (hr : LLBC.EnvRead Ω (cG π_b ρ) v_l) (hag : CAgree D ℓ v v' τ_l τ_b v_l v'_l)
    (hb : LLBC.EnvRead Ω ρ_b v_b) (hlink : Linked D v_l v_b) :
    ∃ ρ'_b v'_b, LLBC.EnvRead Ω' ρ'_b v'_b ∧ Linked D v'_l v'_b := by
  have hml : v'_l = .cyclicMutLoan ℓ τ_l → ∃ ρ'_b v'_b, LLBC.EnvRead Ω' ρ'_b v'_b ∧
      Linked D v'_l v'_b := fun he => ⟨π_b, _, h.newB, .cyclicMutLoan he rfl h.compat'⟩
  rcases hag with (hroot | ⟨_, hN, _⟩ | ⟨τ, hbot, _⟩) | ⟨_, hw'⟩ | ⟨_, hw'⟩
  · obtain ⟨ℓ₁, _, hll, heb⟩ := hlink.ids
    by_cases hne : ℓ₁ = ℓ
    · subst hne
      have hρ := h.eq_l hr' (h.inv.loanUnique _ _ _ _ ℓ₁ hr h.oldL hll rfl)
      subst hρ
      exact hml (LLBC.EnvRead.deterministic hr' h.newL)
    · obtain ⟨u, hu, hroot_b⟩ := h.fw hb
        (fun hx => by subst hx; exact hne (Option.some.inj heb).symm)
        (fun hx => by subst hx; cases heb)
      exact ⟨_, u, hu, Linked.skelRoot (NoNode.nodeStep D) h.hjl hroot hroot_b hlink⟩
  · exact (hN : False).elim
  · subst hbot
    cases hex
  · subst hw'
    cases hex
  · exact hml hw'

theorem CSetup.hlinkB (h : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b) (ρ : LLBC.Path)
    (v_b v'_b : LLBC.Value) (ρ_l : LLBC.Path) (v_l : LLBC.Value) (ℓ' : LLBC.LoanId)
    (hr' : LLBC.EnvRead Ω' ρ v'_b) (hex : exclusive v'_b = some ℓ')
    (hr : LLBC.EnvRead Ω (cG π_b ρ) v_b) (hag : CAgree D ℓ v v' τ_l τ_b v_b v'_b)
    (hl : LLBC.EnvRead Ω ρ_l v_l) (hlink : Linked D v_l v_b) :
    ∃ ρ'_l v'_l, LLBC.EnvRead Ω' ρ'_l v'_l ∧ Linked D v'_l v'_b := by
  have hmb : v'_b = .cyclicMutBorrow ℓ τ_b v' → ∃ ρ'_l v'_l, LLBC.EnvRead Ω' ρ'_l v'_l ∧
      Linked D v'_l v'_b := fun he => ⟨_, _, h.newL, .cyclicMutLoan rfl he h.compat'⟩
  rcases hag with (hroot | ⟨_, hN, _⟩ | ⟨τ, hbot, _⟩) | ⟨_, hw'⟩ | ⟨_, hw'⟩
  · obtain ⟨ℓ₁, _, hll, heb⟩ := hlink.ids
    by_cases hne : ℓ₁ = ℓ
    · subst hne
      have hρ := h.eq_b hr' (h.inv.exclusiveUnique _ _ _ _ ℓ₁ hr h.hb heb rfl)
      subst hρ
      exact hmb (LLBC.EnvRead.deterministic hr' h.newB)
    · obtain ⟨u, hu, hroot_l⟩ := h.fw hl
        (fun hx => by subst hx; cases hll)
        (fun hx => by subst hx; exact hne (Option.some.inj hll).symm)
      exact ⟨_, u, hu, Linked.skelRoot (NoNode.nodeStep D) h.hjl hroot_l hroot hlink⟩
  · exact (hN : False).elim
  · subst hbot
    cases hex
  · exact hmb hw'
  · subst hw'
    cases hex

theorem pathDerefCount_cons (e : LLBC.PathElem) (X : LLBC.PathElems) :
    pathDerefCount (e :: X) = derefCount e + pathDerefCount X := by
  simp [pathDerefCount]

/-- Reading through a rewritten value: the same path with `cycle` for `*` at the
    new cyclic borrow. -/
theorem CSetup.read_through (h : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b) {x x' w' : LLBC.Value}
    {Pi : LLBC.PathElems} (hs : CRel ℓ v v' τ_l τ_b x x') (hr : LLBC.Read x' Pi w') :
    ∃ Pi' w, LLBC.Read x Pi' w ∧ CAgree D ℓ v v' τ_l τ_b w w' ∧
      pathDerefCount Pi' = pathDerefCount Pi := by
  induction Pi generalizing x x' with
  | nil =>
      have hw := read_nil_inv hr
      subst hw
      rcases hs.cases_root with hroot | ⟨hN, _⟩ | hJ
      · exact ⟨[], x, .base rfl rfl, Or.inl (Or.inl hroot), rfl⟩
      · exact (hN : False).elim
      · exact ⟨[], x, .base rfl rfl, Or.inr hJ, rfl⟩
  | cons e Q ih =>
      rcases hs.cases_root with hroot | ⟨hN, _⟩ | hJ
      · obtain ⟨⟨hlen, hch⟩, hcp⟩ := hroot.childRel (fun _ => .refl rfl)
        obtain ⟨j, hj, hcj, hr'⟩ := read_cons_inv hr
        have hj' : j < (children x).length := hlen ▸ hj
        have hcj' : childPath x j = some e := (hcp j).symm.trans hcj
        obtain ⟨Q', w, hw, hag, hd⟩ := ih (hch j hj') hr'
        refine ⟨e :: Q', w, read_cons hj' hcj' hw, hag, ?_⟩
        rw [pathDerefCount_cons, pathDerefCount_cons, hd]
      · exact (hN : False).elim
      · rcases hJ with ⟨hx, hx'⟩ | ⟨_, hx'⟩
        · subst hx hx'
          obtain ⟨i, hi, hc, hr'⟩ := read_cons_inv hr
          simp only [children, List.length_singleton, Nat.lt_one_iff] at hi hr'
          subst hi
          simp only [childPath, Option.some.injEq] at hc
          subst hc
          obtain ⟨Q', w, hw, hag, hd⟩ := ih h.hvv hr'
          refine ⟨LLBC.PathElem.deref :: Q', w, .mutBorrow rfl rfl hw, hag, ?_⟩
          rw [pathDerefCount_cons, pathDerefCount_cons, hd]
          rfl
        · subst hx'
          obtain ⟨i, hi, _⟩ := read_cons_inv hr
          simp [children] at hi

/-- A new current value comes from an old current value. -/
theorem CSetup.current_bwd (h : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b) {ρ : LLBC.Path}
    {v_b x' : LLBC.Value} {ℓ₁ : LLBC.LoanId} (hr : LLBC.EnvRead Ω' ρ v_b)
    (hcur : current v_b = some (ℓ₁, x')) :
    ∃ ρ₀ v₀ x, LLBC.EnvRead Ω ρ₀ v₀ ∧ current v₀ = some (ℓ₁, x) ∧
      CRel ℓ v v' τ_l τ_b x x' := by
  obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hr
  rcases hag with hag | ⟨hw₀, hw'⟩ | ⟨_, hw'⟩
  · obtain ⟨x, hcur', hx⟩ := hag.current hcur
    exact ⟨_, _, x, hw, hcur', hx⟩
  · subst hw₀ hw'
    simp only [Sim.current, Option.some.injEq, Prod.mk.injEq] at hcur
    obtain ⟨hℓ, hx⟩ := hcur
    subst hℓ hx
    exact ⟨_, _, v, hw, rfl, h.hvv⟩
  · subst hw'
    cases hcur

theorem CSetup.hdep (h : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b) (ℓ₁ ℓ₂ : LLBC.LoanId)
    (k : Nat) (hd : BorrowDep Ω' ℓ₁ ℓ₂ k) : BorrowDep Ω ℓ₁ ℓ₂ k := by
  have hops := CAgree.ops (D := D) h.hjl
  induction hd with
  | borrow hread hcur hpath hexcl hk =>
      obtain ⟨_, _, x, hv₀, hcur', hx⟩ := h.current_bwd hread hcur
      obtain ⟨Pi', w, hw, hag', hd⟩ := h.read_through hx hpath
      exact .borrow hv₀ hcur' hw (hops.exclusive hag' hexcl) (by rw [hk, hd])
  | loan hread hcur hpath hexcl hk =>
      obtain ⟨_, _, x, hv₀, hcur', hx⟩ := h.current_bwd hread hcur
      obtain ⟨Pi', w, hw, hag', hd⟩ := h.read_through hx hpath
      exact .loan hv₀ hcur' hw (hops.exclusiveLoan hag' hexcl) (by rw [hk, hd])
  | trans _ _ hn ih₁ ih₂ => exact .trans ih₁ ih₂ hn

theorem CSetup.envInv (h : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b) : EnvInv D Ω' :=
  EnvInv.corr (CAgree.ops h.hjl) (cG π_b) h.inv h.hwf h.hbwd h.hinj h.hlinkL h.hlinkB h.hdep

/-! ## The relation -/

/-- No new value is a mutable loan of `ℓ`. -/
def CSide (ℓ : LLBC.LoanId) (u : LLBC.Value) : Prop := ∀ τ, u ≠ .mutLoan ℓ τ

theorem CSetup.hside (h : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b) (ρ : LLBC.Path)
    (u : LLBC.Value) (hr : LLBC.EnvRead Ω' ρ u) : CSide ℓ u := by
  intro τ hu
  subst hu
  obtain ⟨w, hw, hag⟩ := h.hbwd ρ _ hr
  have hρ := h.eq_l hr (h.inv.loanUnique _ _ _ _ ℓ hw h.oldL
    ((CAgree.ops (D := D) h.hjl).loan hag rfl) rfl)
  subst hρ
  cases LLBC.EnvRead.deterministic hr h.newL

theorem CSetup.relNode (h : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b) {H : Heap}
    {σ : IdSubst} {n : Nat} {π : Path} {v_l : Value} {X X' : LLBC.Value}
    (hst : Step NoNode (CJump ℓ v v' τ_l τ_b) X X') (_ : SideDeep (CSide ℓ) X')
    (hf : RelF (SkelM D H Ω' σ NoNode (CJump ℓ v v' τ_l τ_b) (CSide ℓ))
      (SkelMS D H Ω' σ NoNode (CJump ℓ v v' τ_l τ_b) (CSide ℓ)) D H Ω σ n π v_l X) :
    Rel D H Ω' σ n π v_l X' := by
  rcases hst with ⟨hN, _⟩ | hJ
  · exact (hN : False).elim
  rcases hJ with ⟨hX, hX'⟩ | ⟨hX, hX'⟩
  · subst hX hX'
    cases hf with
    | zero hm => exact .zero hm
    | mutBorrow hm _ hr _ _ _ hc =>
        cases hr
        obtain ⟨τ₁, τ₂, h₁, h₂, hcomp⟩ := hc
        have hl : LLBC.Value.layout D (.mutBorrow ℓ v) = some τ_b := h.lay
        rw [hl] at h₂
        cases h₂
        exact .cyclicMutBorrow hm rfl ⟨τ₁, h₁, hcomp⟩
          ⟨τ₁, τ_b, h₁, by simp [LLBC.Value.layout], hcomp⟩
    | literal _ _ hr | fnPtr _ _ hr | tuple _ _ hr | adt _ _ hr | bottom _ hr | shrLoan _ hr | mutLoan _ hr
    | shrBorrow _ _ hr | resLoan _ hr | resBorrow _ _ hr | cyclicMutLoan _ hr
    | cyclicMutBorrow _ hr | cyclicResLoan _ hr | cyclicResBorrow _ _ hr | box _ _ hr =>
        cases hr
  · subst hX hX'
    cases hf with
    | zero hm => exact .zero hm
    | mutLoan hm hr hσ hborrow hM hc =>
        cases hr
        have hρ := h.inv.exclusiveUnique _ _ _ _ ℓ hborrow h.hb rfl rfl
        subst hρ
        cases LLBC.EnvRead.deterministic hborrow h.hb
        exact .cyclicMutLoan hm rfl hσ h.newB
          ((hM v' h.hvv (SideDeep.ofEnv h.hside h.newV)).mono _ (Nat.le_succ _))
          (hc.layRel (h.hjl (Or.inr ⟨rfl, rfl⟩)))
    | literal _ _ hr | fnPtr _ _ hr | tuple _ _ hr | adt _ _ hr | bottom _ hr | shrLoan _ hr
    | mutBorrow _ _ hr | shrBorrow _ _ hr | resLoan _ hr | resBorrow _ _ hr
    | cyclicMutLoan _ hr | cyclicMutBorrow _ hr | cyclicResLoan _ hr
    | cyclicResBorrow _ _ hr | box _ _ hr =>
        cases hr

theorem CSetup.rel (h : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b) {H : Heap} {σ : IdSubst}
    {n : Nat} {π : Path} {v_l : Value} {X : LLBC.Value} (hr : Rel D H Ω σ n π v_l X) :
    SkelM D H Ω' σ NoNode (CJump ℓ v v' τ_l τ_b) (CSide ℓ) n π v_l X := by
  have hR : ∀ u, CRel ℓ v v' τ_l τ_b u u := fun _ => .refl rfl
  refine Rel.corr (NoNode.nodeStep D) h.hjl h.hside ?_ ?_ ?_ ?_ ?_
    (fun hst hnd hf => h.relNode hst hnd hf) hr
  · intro ρ ℓ' u τ hb hs
    have hne : ℓ' ≠ ℓ := fun he => hs τ (by rw [he])
    obtain ⟨w', hw', hroot⟩ := h.fw hb (fun hx => by cases hx; exact hne rfl)
      (fun hx => by cases hx)
    obtain ⟨u', hu', hs'⟩ := hroot.mutBorrow_fwd hR
    subst hu'
    exact ⟨_, u', hw', hs'⟩
  · intro ρ ℓ' u τ_b' τ hb _
    obtain ⟨w', hw', hroot⟩ := h.fw hb (fun hx => by cases hx) (fun hx => by cases hx)
    obtain ⟨u', hu', hs'⟩ := hroot.cyclicMutBorrow_fwd hR
    subst hu'
    exact ⟨_, u', hw', hs'⟩
  · intro ρ ℓ' u τ_f τ hl _
    obtain ⟨w', hw', hroot⟩ := h.fw hl (fun hx => by cases hx) (fun hx => by cases hx)
    obtain ⟨u', hu', hs'⟩ := hroot.resLoan_fwd hR
    subst hu'
    exact ⟨_, u', hw', hs'⟩
  · intro ρ ℓ' u τ_f τ hl _
    obtain ⟨w', hw', hroot⟩ := h.fw hl (fun hx => by cases hx) (fun hx => by cases hx)
    obtain ⟨u', hu', hs'⟩ := hroot.cyclicResLoan_fwd hR
    subst hu'
    exact ⟨_, u', hw', hs'⟩
  · intro ρ' ℓ' u' hl
    obtain ⟨w, hw, hag⟩ := h.hbwd ρ' _ hl
    rcases hag with hag | ⟨_, hw'⟩ | ⟨_, hw'⟩
    · obtain ⟨u, hu, hs'⟩ := hag.shrLoan
      subst hu
      exact ⟨_, u, hw, hs'⟩
    · cases hw'
    · cases hw'

theorem CSetup.envRel (h : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b) {H : Heap} {σ : IdSubst}
    {m : Nat} {Ω_l : Env} (hrel : EnvRel D H Ω σ m Ω_l Ω) : EnvRel D H Ω' σ m Ω_l Ω' :=
  EnvRel.skel (fun hr => h.rel hr) hrel Ω' h.envSkel
    (fun i _ hv Q w hQ => h.hside ⟨i, Q⟩ w (.base hv hQ))

/-! ## Storage separation -/

variable {Ω_l : Env} {σ : IdSubst}

theorem CSetup.hloc (h : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b) (ρ' : LLBC.Path) (π : Path)
    (hloc : Loc Ω_l Ω' σ ρ' π) : Loc Ω_l Ω σ (cG π_b ρ') π := by
  have hops := CAgree.ops (D := D) h.hjl
  induction hloc with
  | binder hm hρ hπ =>
      subst hρ
      rw [cG_root]
      exact .binder (hm.skel_bwd h.envSkel) rfl hπ
  | loan hread hloan hσ' =>
      obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hread
      exact .loan hw (hops.loan hag hloan) hσ'
  | mutBorrow hread hσ' hρ =>
      subst hρ
      obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hread
      rcases hag with hag | ⟨_, hw'⟩ | ⟨_, hw'⟩
      · obtain ⟨x, hx, _⟩ := hag.mutBorrow
        subst hx
        rw [cG_snoc (Or.inl (by simp))]
        exact .mutBorrow hw hσ' rfl
      · cases hw'
      · cases hw'
  | @cyclicMutBorrow ρ_b ρ π ℓ' τ' u hread hσ' hρ =>
      subst hρ
      obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hread
      rcases hag with hag | ⟨hw₀, hw'⟩ | ⟨_, hw'⟩
      · obtain ⟨x, hx, _⟩ := hag.cyclicMutBorrow
        subst hx
        have hne : ρ_b ≠ π_b := by
          intro he
          subst he
          rw [cG_b] at hw
          cases LLBC.EnvRead.deterministic h.hb hw
        rw [cG_snoc (Or.inr hne)]
        exact .cyclicMutBorrow hw hσ' rfl
      · cases hw'
        subst hw₀
        have hρ := h.eq_b hread (h.inv.exclusiveUnique _ _ _ _ ℓ hw h.hb rfl rfl)
        subst hρ
        rw [cG_self]
        exact .mutBorrow h.hb hσ' rfl
      · cases hw'
  | box hread hσ' hρ hπ =>
      subst hρ
      obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hread
      obtain ⟨x, hx⟩ := hops.box hag
      subst hx
      rw [cG_snoc (Or.inl (by simp))]
      exact .box hw hσ' rfl hπ
  | @field ρ₀ ρ₁ π₀ π₁ u i _ hread hf hρ hπ ih =>
      subst hρ hπ
      obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hread
      have hf' : HasField w i := by
        rcases hag with hag | ⟨_, hw'⟩ | ⟨_, hw'⟩
        · exact hag.hasField hf
        · subst hw'
          exact absurd hf (not_hasField_of (fun _ h => by cases h) (fun _ _ _ _ h => by cases h))
        · subst hw'
          exact absurd hf (not_hasField_of (fun _ h => by cases h) (fun _ _ _ _ h => by cases h))
      rw [cG_snoc (Or.inl (by simp))]
      exact .field ih hw hf' rfl rfl
  | transparentLoan _ hread ht hρ ih =>
      subst hρ
      obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hread
      have ht' : TransparentLoan w := by
        rcases hag with hag | ⟨_, hw'⟩ | ⟨_, hw'⟩
        · exact hag.transparentLoan ht
        · subst hw'
          exact absurd ht (not_transparentLoan_of (fun _ _ h => by cases h)
            (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
        · subst hw'
          exact absurd ht (not_transparentLoan_of (fun _ _ h => by cases h)
            (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h))
      rw [cG_snoc (Or.inl (by simp))]
      exact .transparentLoan ih hw ht' rfl

theorem CSetup.inPlaceFwd (h : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b) {a b : LLBC.Path}
    {Pi : PathElems} (hin : InPlace Ω a Pi b) :
    InPlace Ω' (cF π_b a) Pi (cF π_b b) := by
  induction hin with
  | base hPi hρ =>
      subst hρ
      exact .base hPi rfl
  | @field a b Pi Pi' u i hread hf _ hPi ih =>
      obtain ⟨u', hu', hroot⟩ := h.fw hread
        (fun he => by
          subst he
          exact not_hasField_of (fun _ h => by cases h) (fun _ _ _ _ h => by cases h) hf)
        (fun he => by
          subst he
          exact not_hasField_of (fun _ h => by cases h) (fun _ _ _ _ h => by cases h) hf)
      rw [cF_snoc (Or.inl (by simp))] at ih
      exact .field hu' (hroot.hasField_fwd hf) ih hPi
  | @transparentLoan a b Pi u hread ht _ ih =>
      obtain ⟨u', hu', hroot⟩ := h.fw hread
        (fun he => by
          subst he
          exact not_transparentLoan_of (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
            (fun _ _ _ h => by cases h) ht)
        (fun he => by
          subst he
          exact not_transparentLoan_of (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
            (fun _ _ _ h => by cases h) ht)
      rw [cF_snoc (Or.inl (by simp))] at ih
      exact .transparentLoan hu' (hroot.transparentLoan_fwd ht) ih
  | @mutLoan a ρ_b b Pi ℓ' τ w hloan hborrow _ ih =>
      by_cases hℓ : ℓ' = ℓ
      · subst hℓ
        have ha := h.inv.loanUnique _ _ _ _ ℓ' hloan h.oldL rfl rfl
        have hb' := h.inv.exclusiveUnique _ _ _ _ ℓ' hborrow h.hb rfl rfl
        subst ha hb'
        cases LLBC.EnvRead.deterministic hloan h.oldL
        rw [cF_self] at ih
        rw [cF_cons]
        exact .cyclicMutLoan h.newL h.newB ih
      · obtain ⟨u₁, hu₁, hroot₁⟩ := h.fw hloan (fun hx => by cases hx)
          (fun hx => by cases hx; exact hℓ rfl)
        obtain ⟨u₂, hu₂, hroot₂⟩ := h.fw hborrow (fun hx => by cases hx; exact hℓ rfl)
          (fun hx => by cases hx)
        have hu₁' := hroot₁.leaf_fwd rfl
        subst hu₁'
        obtain ⟨w', hw', _⟩ :=
          hroot₂.mutBorrow_fwd (fun _ => (.refl rfl : CRel ℓ v v' τ_l τ_b _ _))
        subst hw'
        have hne : ρ_b ≠ π_b := by
          intro he
          subst he
          cases LLBC.EnvRead.deterministic hborrow h.hb
          exact hℓ rfl
        rw [cF_snoc (Or.inr hne)] at ih
        exact .mutLoan hu₁ hu₂ ih
  | @cyclicMutLoan a ρ_b b Pi ℓ' τ τ_b' w hloan hborrow _ ih =>
      obtain ⟨u₁, hu₁, hroot₁⟩ := h.fw hloan (fun hx => by cases hx) (fun hx => by cases hx)
      obtain ⟨u₂, hu₂, hroot₂⟩ := h.fw hborrow (fun hx => by cases hx) (fun hx => by cases hx)
      have hu₁' := hroot₁.leaf_fwd rfl
      subst hu₁'
      obtain ⟨w', hw', _⟩ :=
        hroot₂.cyclicMutBorrow_fwd (fun _ => (.refl rfl : CRel ℓ v v' τ_l τ_b _ _))
      subst hw'
      rw [cF_snoc (Or.inl (by simp))] at ih
      exact .cyclicMutLoan hu₁ hu₂ ih

theorem CSetup.separated (h : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b)
    (hsep : Separated Ω_l Ω σ) : Separated Ω_l Ω' σ :=
  Separated.corr (CAgree.ops h.hjl) (cG π_b) hsep h.hbwd
    (fun ρ' π hl => h.hloc ρ' π hl)
    (fun ρ₁ ρ₂ Pi _ _ h₁ h₂ hin => by
      have := h.inPlaceFwd hin
      rwa [h.cF_cG h₁, h.cF_cG h₂] at this)

/-! ## The reorganization -/

/-- `Reorg-MutableBorrow-Cyclic` preserves the simulation invariant. -/
theorem sim_mbCyc {S : State} (hb : LLBC.EnvRead Ω π_b (.mutBorrow ℓ v))
    (hr : LLBC.Read v Pi_l (.mutLoan ℓ τ_l)) (hw : LLBC.Write v Pi_l (.cyclicMutLoan ℓ τ_l) v')
    (hlay : (LLBC.Value.mutBorrow ℓ v).HasLayout D τ_b)
    (hw2 : LLBC.EnvWrite Ω π_b (.cyclicMutBorrow ℓ τ_b v') Ω')
    (hinv : EnvInv D Ω ∧ S.Closed ∧ ∃ σ : IdSubst, Separated S.env Ω σ ∧
      ∀ n, EnvRel D S.heap Ω σ n S.env Ω) :
    EnvInv D Ω' ∧ S.Closed ∧ ∃ σ : IdSubst, Separated S.env Ω' σ ∧
      ∀ n, EnvRel D S.heap Ω' σ n S.env Ω' := by
  obtain ⟨henv, hclosed, σ, hsep, hrel⟩ := hinv
  have h : CSetup D Ω Ω' π_b Pi_l ℓ v v' τ_l τ_b := ⟨henv, hb, hr, hw, hlay, hw2⟩
  exact ⟨h.envInv, hclosed, σ, h.separated hsep, fun n => h.envRel (hrel n)⟩

end BorrowCheck.PL.Sim

end
