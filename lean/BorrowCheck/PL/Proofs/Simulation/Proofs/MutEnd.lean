module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.Move

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Ending a mutable borrow (`Reorg-MutableBorrow`)

`MB ℓ v` at `π_b` becomes `⊥ τ_b` and `ML ℓ τ_l` at `π_l` becomes `v`. Old and
new values are related by `Skel NoNode (MBJump ℓ v τ_l τ_b)`; paths move along
`mbG` (new ↦ old) and `mbF` (old ↦ new): the moved subtree goes from
`π_b ++ [*]` to `π_l`. -/

/-- The jump steps of `Reorg-MutableBorrow`. -/
def MBJump (ℓ : LLBC.LoanId) (v : LLBC.Value) (τ_l τ_b : BC.Value) (u u' : LLBC.Value) :
    Prop :=
  (u = .mutBorrow ℓ v ∧ u' = .bot τ_b) ∨ (u = .mutLoan ℓ τ_l ∧ u' = v)

/-- New path ↦ old path. -/
noncomputable def mbG (π_b π_l : LLBC.Path) (ρ : LLBC.Path) : LLBC.Path :=
  open Classical in
  if π_l.IsPrefix ρ then π_b ++ (LLBC.PathElem.deref :: ρ.projs.drop π_l.projs.length) else ρ

/-- Old path ↦ new path. -/
noncomputable def mbF (π_b π_l : LLBC.Path) (ρ : LLBC.Path) : LLBC.Path :=
  open Classical in
  if (π_b ++ [LLBC.PathElem.deref]).IsPrefix ρ then
    π_l ++ ρ.projs.drop (π_b.projs.length + 1)
  else ρ

/-- The premises of `Reorg-MutableBorrow` together with the old invariant. -/
structure MBSetup (D : BC.DeclCtx) (Ω Ω₁ Ω' : LLBC.Env) (π_b π_l : LLBC.Path)
    (ℓ : LLBC.LoanId) (v : LLBC.Value) (τ_l τ_b : BC.Value) : Prop where
  inv : EnvInv D Ω
  hb : LLBC.EnvRead Ω π_b (.mutBorrow ℓ v)
  hl : LLBC.EnvRead Ω π_l (.mutLoan ℓ τ_l)
  disj : π_b.Disjoint π_l
  lay : (LLBC.Value.mutBorrow ℓ v).HasLayout D τ_b
  w1 : LLBC.EnvWrite Ω π_b (.bot τ_b) Ω₁
  w2 : LLBC.EnvWrite Ω₁ π_l v Ω'

/-! ## Paths -/

theorem mbG_append (π_b π_l : LLBC.Path) (R : LLBC.PathElems) :
    mbG π_b π_l (π_l ++ R) = π_b ++ (LLBC.PathElem.deref :: R) := by
  unfold mbG
  rw [if_pos (Path.isPrefix_append π_l R)]
  show π_b ++ (LLBC.PathElem.deref :: (π_l.projs ++ R).drop π_l.projs.length) = _
  simp

theorem mbG_self (π_b π_l : LLBC.Path) : mbG π_b π_l π_l = π_b ++ [LLBC.PathElem.deref] := by
  have := mbG_append π_b π_l []
  rwa [Path.append_nil] at this

theorem mbG_of_not {π_b π_l ρ : LLBC.Path} (h : ¬ π_l.IsPrefix ρ) : mbG π_b π_l ρ = ρ := by
  unfold mbG
  rw [if_neg h]

theorem mbF_append (π_b π_l : LLBC.Path) (R : LLBC.PathElems) :
    mbF π_b π_l (π_b ++ (LLBC.PathElem.deref :: R)) = π_l ++ R := by
  unfold mbF
  have hp : (π_b ++ [LLBC.PathElem.deref]).IsPrefix (π_b ++ (LLBC.PathElem.deref :: R)) := by
    have := Path.isPrefix_append (π_b ++ [LLBC.PathElem.deref]) R
    rwa [Path.append_assoc] at this
  rw [if_pos hp]
  show π_l ++ (π_b.projs ++ LLBC.PathElem.deref :: R).drop (π_b.projs.length + 1) = _
  simp

theorem mbF_self (π_b π_l : LLBC.Path) : mbF π_b π_l (π_b ++ [LLBC.PathElem.deref]) = π_l := by
  have := mbF_append π_b π_l []
  rwa [Path.append_nil] at this

theorem mbF_of_not' {π_b π_l ρ : LLBC.Path}
    (h : ¬ (π_b ++ [LLBC.PathElem.deref]).IsPrefix ρ) : mbF π_b π_l ρ = ρ := by
  unfold mbF
  rw [if_neg h]

theorem mbF_of_not {π_b π_l ρ : LLBC.Path} (h : ¬ π_b.IsPrefix ρ) : mbF π_b π_l ρ = ρ := by
  apply mbF_of_not'
  intro hp
  obtain ⟨hpos, R, hR⟩ := hp
  refine h ⟨hpos, ⟨LLBC.PathElem.deref :: R, ?_⟩⟩
  rw [← hR]
  show π_b.projs ++ LLBC.PathElem.deref :: R = (π_b.projs ++ [LLBC.PathElem.deref]) ++ R
  simp

/-! ## Basic facts -/

variable {D : BC.DeclCtx} {Ω Ω₁ Ω' : LLBC.Env} {π_b π_l : LLBC.Path} {ℓ : LLBC.LoanId}
  {v : LLBC.Value} {τ_l τ_b : BC.Value}

theorem MBJump.no_reads {a b x y : LLBC.Value} {e : LLBC.PathElem} {Q : LLBC.PathElems}
    (hJ : MBJump ℓ v τ_l τ_b a b) (ha : LLBC.Read a (e :: Q) x) (hb : LLBC.Read b (e :: Q) y) :
    False := by
  rcases hJ with ⟨_, hb'⟩ | ⟨ha', _⟩
  · subst hb'
    obtain ⟨i, hi, _⟩ := read_cons_inv hb
    simp [children] at hi
  · subst ha'
    obtain ⟨i, hi, _⟩ := read_cons_inv ha
    simp [children] at hi

theorem MBSetup.hl₁ (h : MBSetup D Ω Ω₁ Ω' π_b π_l ℓ v τ_l τ_b) :
    LLBC.EnvRead Ω₁ π_l (.mutLoan ℓ τ_l) := by
  have hnp : ¬ π_b.IsPrefix π_l := h.disj.1
  obtain ⟨u, hu, hcase⟩ := EnvWrite.read_old h.w1 h.hl hnp
  rcases hcase with ⟨R, hR, _, _⟩ | ⟨hu', _⟩
  · have hp : π_l.IsPrefix π_b := by
      rw [hR]
      exact Path.isPrefix_append π_l R
    exact absurd hp h.disj.2
  · subst hu'
    exact hu

theorem MBSetup.newL (h : MBSetup D Ω Ω₁ Ω' π_b π_l ℓ v τ_l τ_b) : LLBC.EnvRead Ω' π_l v :=
  EnvWrite.read_self h.w2

theorem MBSetup.newB (h : MBSetup D Ω Ω₁ Ω' π_b π_l ℓ v τ_l τ_b) :
    LLBC.EnvRead Ω' π_b (.bot τ_b) := by
  have h₁ : LLBC.EnvRead Ω₁ π_b (.bot τ_b) := EnvWrite.read_self h.w1
  obtain ⟨u, hu, hcase⟩ := EnvWrite.read_old h.w2 h₁ h.disj.2
  rcases hcase with ⟨R, hR, _, _⟩ | ⟨hu', _⟩
  · have hp : π_b.IsPrefix π_l := by
      rw [hR]
      exact Path.isPrefix_append π_b R
    exact absurd hp h.disj.1
  · subst hu'
    exact hu

/-- `v` is compatible with the type of its loan. -/
theorem MBSetup.compat (h : MBSetup D Ω Ω₁ Ω' π_b π_l ℓ v τ_l τ_b) : v.Compatible D τ_l := by
  obtain ⟨ρ', v_l, hr, hlink⟩ := h.inv.exclusiveLinked π_b _ ℓ h.hb rfl
  cases hlink with
  | mutLoan hvl hvb hc =>
      cases hvb
      subst hvl
      have hρ := h.inv.loanUnique _ _ _ _ ℓ hr h.hl rfl rfl
      subst hρ
      cases LLBC.EnvRead.deterministic hr h.hl
      exact hc
  | cyclicMutLoan _ hvb | resLoan _ hvb | cyclicResLoan _ hvb => cases hvb

theorem MBSetup.hjl (h : MBSetup D Ω Ω₁ Ω' π_b π_l ℓ v τ_l τ_b) {u u' : LLBC.Value}
    (hJ : MBJump ℓ v τ_l τ_b u u') : LayRel D u u' := by
  rcases hJ with ⟨hu, hu'⟩ | ⟨hu, hu'⟩
  · subst hu hu'
    intro τ hτ
    have hl : LLBC.Value.layout D (.mutBorrow ℓ v) = some τ_b := h.lay
    rw [hl] at hτ
    cases hτ
    exact ⟨τ_b, by simp [LLBC.Value.layout], .refl rfl⟩
  · subst hu hu'
    intro τ hτ
    simp only [LLBC.Value.layout, Option.some.injEq] at hτ
    subst hτ
    obtain ⟨τ_v, hτ_v, hc⟩ := h.compat
    exact ⟨τ_v, hτ_v, .symm hc⟩

theorem MBSetup.hjw (h : MBSetup D Ω Ω₁ Ω' π_b π_l ℓ v τ_l τ_b) {u u' : LLBC.Value}
    (hJ : MBJump ℓ v τ_l τ_b u u') : LayoutWf D u' := by
  rcases hJ with ⟨_, hu'⟩ | ⟨_, hu'⟩
  · subst hu'
    refine .intro ⟨τ_b, by simp [LLBC.Value.layout]⟩ ?_ trivial
    intro w hw
    simp [children] at hw
  · subst hu'
    exact (h.inv.layoutWf_read h.hb).read (.mutBorrow rfl rfl (.base rfl rfl))

/-! ## Reads in the new environment -/

/-- The relation of `Reorg-MutableBorrow`. -/
abbrev MBRel (ℓ : LLBC.LoanId) (v : LLBC.Value) (τ_l τ_b : BC.Value) :
    LLBC.Value → LLBC.Value → Prop :=
  Skel NoNode (MBJump ℓ v τ_l τ_b)

theorem mbAfter {u₁ w u₂ u₀ x : LLBC.Value} {P : LLBC.PathElems}
    (hw : LLBC.Write u₁ P w u₂) (hs : MBRel ℓ v τ_l τ_b u₀ u₁) (hr₀ : LLBC.Read u₀ P x)
    (hr₁ : LLBC.Read u₁ P x) (hx : MBRel ℓ v τ_l τ_b x w) :
    MBRel ℓ v τ_l τ_b u₀ u₂ ∧ (P ≠ [] → SkelRoot (MBRel ℓ v τ_l τ_b) u₀ u₂) :=
  Skel.after (fun h => (h : False).elim) (fun hJ ha hb => MBJump.no_reads hJ ha hb) hw hs hr₀
    hr₁ hx

/-- The value at a path strictly above the writes. -/
theorem MBSetup.combine (h : MBSetup D Ω Ω₁ Ω' π_b π_l ℓ v τ_l τ_b) {ρ : LLBC.Path}
    {u₀ u₁ u : LLBC.Value} (h0 : LLBC.EnvRead Ω ρ u₀) (h1 : LLBC.EnvRead Ω₁ ρ u₁)
    (c1 : (∃ R, π_b = ρ ++ R ∧ R ≠ [] ∧ LLBC.Write u₀ R (.bot τ_b) u₁) ∨
      (u₁ = u₀ ∧ π_b.Disjoint ρ))
    (c2 : (∃ R, π_l = ρ ++ R ∧ R ≠ [] ∧ LLBC.Write u₁ R v u) ∨ (u = u₁ ∧ π_l.Disjoint ρ)) :
    SkelRoot (MBRel ℓ v τ_l τ_b) u₀ u := by
  have jb : MBRel ℓ v τ_l τ_b (.mutBorrow ℓ v) (.bot τ_b) := .jump (Or.inl ⟨rfl, rfl⟩)
  have jl : MBRel ℓ v τ_l τ_b (.mutLoan ℓ τ_l) v := .jump (Or.inr ⟨rfl, rfl⟩)
  rcases c1 with ⟨R₁, hR₁, hne₁, hw₁⟩ | ⟨hu₁, _⟩
  · have hb' : LLBC.Read u₀ R₁ (.mutBorrow ℓ v) := EnvRead.split h0 (hR₁ ▸ h.hb)
    have hs₁ := mbAfter hw₁ (.refl rfl) hb' hb' jb
    rcases c2 with ⟨R₂, hR₂, hne₂, hw₂⟩ | ⟨hu, _⟩
    · have hl₀ : LLBC.Read u₀ R₂ (.mutLoan ℓ τ_l) := EnvRead.split h0 (hR₂ ▸ h.hl)
      have hl₁ : LLBC.Read u₁ R₂ (.mutLoan ℓ τ_l) := EnvRead.split h1 (hR₂ ▸ h.hl₁)
      exact (mbAfter hw₂ hs₁.1 hl₀ hl₁ jl).2 hne₂
    · subst hu
      exact hs₁.2 hne₁
  · subst hu₁
    rcases c2 with ⟨R₂, hR₂, hne₂, hw₂⟩ | ⟨hu, _⟩
    · have hl₀ : LLBC.Read u₁ R₂ (.mutLoan ℓ τ_l) := EnvRead.split h0 (hR₂ ▸ h.hl)
      exact (mbAfter hw₂ (.refl rfl) hl₀ hl₀ jl).2 hne₂
    · subst hu
      exact .refl rfl

/-- Classification of the reads of the new environment. -/
theorem MBSetup.bw (h : MBSetup D Ω Ω₁ Ω' π_b π_l ℓ v τ_l τ_b) {ρ : LLBC.Path}
    {u : LLBC.Value} (hr : LLBC.EnvRead Ω' ρ u) :
    (∃ R, ρ = π_l ++ R ∧ LLBC.Read v R u) ∨ (ρ = π_b ∧ u = .bot τ_b) ∨
      (¬ π_l.IsPrefix ρ ∧ ¬ π_b.IsPrefix ρ ∧
        ∃ u₀, LLBC.EnvRead Ω ρ u₀ ∧ SkelRoot (MBRel ℓ v τ_l τ_b) u₀ u) := by
  rcases EnvWrite.read_new h.w2 hr with ⟨R, hρ, hR⟩ | ⟨u₁, hu₁, c2⟩
  · exact Or.inl ⟨R, hρ, hR⟩
  · have hpl : ¬ π_l.IsPrefix ρ := by
      rcases c2 with ⟨R, hR, hne, _⟩ | ⟨_, hd⟩
      · exact not_isPrefix_of_strict hR hne
      · exact hd.1
    rcases EnvWrite.read_new h.w1 hu₁ with ⟨R', hρ', hR'⟩ | ⟨u₀, hu₀, c1⟩
    · cases R' with
      | nil =>
          have hu₁' := read_nil_inv hR'
          subst hu₁'
          have hρ'' : ρ = π_b := by simpa using hρ'
          rcases c2 with ⟨R, hR, _, _⟩ | ⟨hu, _⟩
          · have hp : π_b.IsPrefix π_l := by
              rw [hR, hρ'']
              exact Path.isPrefix_append _ _
            exact absurd hp h.disj.1
          · exact Or.inr (Or.inl ⟨hρ'', hu⟩)
      | cons e R' =>
          obtain ⟨i, hi, _⟩ := read_cons_inv hR'
          simp [children] at hi
    · have hpb : ¬ π_b.IsPrefix ρ := by
        rcases c1 with ⟨R, hR, hne, _⟩ | ⟨_, hd⟩
        · exact not_isPrefix_of_strict hR hne
        · exact hd.1
      exact Or.inr (Or.inr ⟨hpl, hpb, u₀, hu₀, h.combine hu₀ hu₁ c1 c2⟩)

/-- Old reads other than the ended borrow and loan survive, moved by `mbF`. -/
theorem MBSetup.fw (h : MBSetup D Ω Ω₁ Ω' π_b π_l ℓ v τ_l τ_b) {ρ : LLBC.Path}
    {u₀ : LLBC.Value} (hr : LLBC.EnvRead Ω ρ u₀) (hnb : ∀ x, u₀ ≠ .mutBorrow ℓ x)
    (hnl : ∀ τ, u₀ ≠ .mutLoan ℓ τ) :
    ∃ u, LLBC.EnvRead Ω' (mbF π_b π_l ρ) u ∧ SkelRoot (MBRel ℓ v τ_l τ_b) u₀ u := by
  by_cases hpb : π_b.IsPrefix ρ
  · have hρ := Path.eq_append_of_isPrefix hpb
    have hR : LLBC.Read (.mutBorrow ℓ v) (ρ.projs.drop π_b.projs.length) u₀ :=
      EnvRead.split h.hb (hρ ▸ hr)
    cases hR' : ρ.projs.drop π_b.projs.length with
    | nil =>
        rw [hR'] at hR
        exact absurd (read_nil_inv hR) (hnb v)
    | cons e R =>
        rw [hR'] at hR
        obtain ⟨i, hi, hc, hr'⟩ := read_cons_inv hR
        simp only [children, List.length_singleton, Nat.lt_one_iff] at hi
        subst hi
        simp only [childPath, Option.some.injEq] at hc
        subst hc
        rw [hρ, hR', mbF_append]
        exact ⟨u₀, h.newL.append hr', .refl rfl⟩
  · by_cases hpl : π_l.IsPrefix ρ
    · have hρ := Path.eq_append_of_isPrefix hpl
      have hR : LLBC.Read (.mutLoan ℓ τ_l) (ρ.projs.drop π_l.projs.length) u₀ :=
        EnvRead.split h.hl (hρ ▸ hr)
      cases hR' : ρ.projs.drop π_l.projs.length with
      | nil =>
          rw [hR'] at hR
          exact absurd (read_nil_inv hR) (hnl τ_l)
      | cons e R =>
          rw [hR'] at hR
          obtain ⟨i, hi, _⟩ := read_cons_inv hR
          simp [children] at hi
    · rw [mbF_of_not hpb]
      obtain ⟨u₁, hu₁, c1⟩ := EnvWrite.read_old h.w1 hr hpb
      obtain ⟨u, hu, c2⟩ := EnvWrite.read_old h.w2 hu₁ hpl
      exact ⟨u, hu, h.combine hr hu₁ c1 c2⟩

/-! ## The path maps on new reads -/

theorem mbG_ne_l (h : MBSetup D Ω Ω₁ Ω' π_b π_l ℓ v τ_l τ_b) (ρ : LLBC.Path) :
    mbG π_b π_l ρ ≠ π_l := by
  by_cases hp : π_l.IsPrefix ρ
  · rw [Path.eq_append_of_isPrefix hp, mbG_append]
    intro he
    have : π_b.IsPrefix π_l := by
      rw [← he]
      exact Path.isPrefix_append _ _
    exact h.disj.1 this
  · rw [mbG_of_not hp]
    intro he
    subst he
    exact hp ⟨rfl, List.prefix_refl _⟩

theorem mbG_eq_b {ρ : LLBC.Path} (he : mbG π_b π_l ρ = π_b) : ρ = π_b := by
  by_cases hp : π_l.IsPrefix ρ
  · rw [Path.eq_append_of_isPrefix hp, mbG_append] at he
    have h2 : (π_b.projs ++ LLBC.PathElem.deref :: ρ.projs.drop π_l.projs.length).length =
        π_b.projs.length := congrArg (fun π : LLBC.Path => π.projs.length) he
    simp only [List.length_append, List.length_cons] at h2
    omega
  · rwa [mbG_of_not hp] at he

theorem MBSetup.mbF_mbG (h : MBSetup D Ω Ω₁ Ω' π_b π_l ℓ v τ_l τ_b) {ρ : LLBC.Path}
    {u : LLBC.Value} (hr : LLBC.EnvRead Ω' ρ u) : mbF π_b π_l (mbG π_b π_l ρ) = ρ := by
  rcases h.bw hr with ⟨R, hρ, _⟩ | ⟨hρ, _⟩ | ⟨hpl, hpb, _⟩
  · subst ρ
    rw [mbG_append, mbF_append]
  · subst ρ
    rw [mbG_of_not h.disj.2]
    apply mbF_of_not'
    intro hp
    obtain ⟨_, R, hR⟩ := hp
    have := congrArg List.length hR
    simp only [List.length_append] at this
    have h1 : (π_b ++ [LLBC.PathElem.deref]).projs.length = π_b.projs.length + 1 := by
      show (π_b.projs ++ _).length = _
      simp
    omega
  · rw [mbG_of_not hpl, mbF_of_not hpb]

/-- Every new read maps back along `mbG` to an old read with root agreement. -/
theorem MBSetup.hbwd (h : MBSetup D Ω Ω₁ Ω' π_b π_l ℓ v τ_l τ_b) (ρ' : LLBC.Path)
    (w' : LLBC.Value) (hr : LLBC.EnvRead Ω' ρ' w') :
    ∃ w, LLBC.EnvRead Ω (mbG π_b π_l ρ') w ∧ Agree D NoNode (MBJump ℓ v τ_l τ_b) w w' := by
  rcases h.bw hr with ⟨R, hρ, hR⟩ | ⟨hρ, hu⟩ | ⟨hpl, _, u₀, hu₀, hroot⟩
  · subst ρ'
    rw [mbG_append]
    exact ⟨w', h.hb.append (.mutBorrow rfl rfl hR), Or.inl (.refl rfl)⟩
  · subst ρ' hu
    rw [mbG_of_not h.disj.2]
    exact ⟨_, h.hb, Or.inr (Or.inr ⟨τ_b, rfl, trivial⟩)⟩
  · rw [mbG_of_not hpl]
    exact ⟨u₀, hu₀, Or.inl hroot⟩

theorem MBSetup.hinj (h : MBSetup D Ω Ω₁ Ω' π_b π_l ℓ v τ_l τ_b) (ρ₁ ρ₂ : LLBC.Path)
    (w₁ w₂ : LLBC.Value) (h₁ : LLBC.EnvRead Ω' ρ₁ w₁) (h₂ : LLBC.EnvRead Ω' ρ₂ w₂)
    (he : mbG π_b π_l ρ₁ = mbG π_b π_l ρ₂) : ρ₁ = ρ₂ := by
  have := congrArg (mbF π_b π_l) he
  rwa [h.mbF_mbG h₁, h.mbF_mbG h₂] at this

/-! ## Environment invariant -/

theorem MBSetup.envSkel (h : MBSetup D Ω Ω₁ Ω' π_b π_l ℓ v τ_l τ_b) :
    EnvSkel NoNode (MBJump ℓ v τ_l τ_b) Ω Ω' := by
  have hΩ₁ : EnvSkel NoNode (MBJump ℓ v τ_l τ_b) Ω Ω₁ :=
    EnvWrite.skel h.hb h.w1 (.jump (Or.inl ⟨rfl, rfl⟩))
  exact EnvWrite.skel_after (fun h => (h : False).elim)
    (fun hJ ha hb => MBJump.no_reads hJ ha hb) hΩ₁ h.hl h.hl₁ h.w2 (.jump (Or.inr ⟨rfl, rfl⟩))

theorem MBSetup.hwf (h : MBSetup D Ω Ω₁ Ω' π_b π_l ℓ v τ_l τ_b) (b : LLBC.Binder)
    (v' : LLBC.Value) (hm : (b, v') ∈ Ω'.bindings) : LayoutWf D v' := by
  obtain ⟨u, hu, he⟩ := elemsSkel_bindings_bwd h.envSkel hm
  exact he.layoutWf (NoNode.nodeStep D) h.hjl h.hjw (h.inv.layoutWf b u hu)

/-- The old value at `mbG ρ` is never the ended loan. -/
theorem MBSetup.loan_ne (h : MBSetup D Ω Ω₁ Ω' π_b π_l ℓ v τ_l τ_b) {ρ : LLBC.Path}
    {w : LLBC.Value} (hr : LLBC.EnvRead Ω (mbG π_b π_l ρ) w) : loan w ≠ some ℓ := by
  intro hl
  exact mbG_ne_l h ρ (h.inv.loanUnique _ _ _ _ ℓ hr h.hl hl rfl)

/-- The old value at `mbG ρ` is the ended borrow only at `π_b`, where the new
    value is bottom. -/
theorem MBSetup.exclusive_ne (h : MBSetup D Ω Ω₁ Ω' π_b π_l ℓ v τ_l τ_b) {ρ : LLBC.Path}
    {w w' : LLBC.Value} (hr : LLBC.EnvRead Ω (mbG π_b π_l ρ) w) (hr' : LLBC.EnvRead Ω' ρ w')
    (hex : exclusive w' ≠ none) : exclusive w ≠ some ℓ := by
  intro hx
  have hρ := mbG_eq_b (h.inv.exclusiveUnique _ _ _ _ ℓ hr h.hb hx rfl)
  subst hρ
  cases LLBC.EnvRead.deterministic hr' h.newB
  exact hex rfl

theorem MBSetup.hlinkL (h : MBSetup D Ω Ω₁ Ω' π_b π_l ℓ v τ_l τ_b) (ρ : LLBC.Path)
    (v_l v'_l : LLBC.Value) (ρ_b : LLBC.Path) (v_b : LLBC.Value) (ℓ' : LLBC.LoanId)
    (_ : LLBC.EnvRead Ω' ρ v'_l) (hex : exclusiveLoan v'_l = some ℓ')
    (hr : LLBC.EnvRead Ω (mbG π_b π_l ρ) v_l)
    (hag : Agree D NoNode (MBJump ℓ v τ_l τ_b) v_l v'_l) (hb : LLBC.EnvRead Ω ρ_b v_b)
    (hlink : Linked D v_l v_b) :
    ∃ ρ'_b v'_b, LLBC.EnvRead Ω' ρ'_b v'_b ∧ Linked D v'_l v'_b := by
  rcases hag with hroot | ⟨_, hN, _⟩ | ⟨τ, hbot, _⟩
  · obtain ⟨ℓ₁, hel, hll, heb⟩ := hlink.ids
    have hne : ℓ₁ ≠ ℓ := by
      intro he
      subst he
      exact h.loan_ne hr hll
    obtain ⟨u, hu, hroot_b⟩ := h.fw hb
      (fun x hx => by subst hx; exact hne (Option.some.inj heb.symm))
      (fun τ hx => by subst hx; cases heb)
    exact ⟨_, u, hu, Linked.skelRoot (NoNode.nodeStep D) h.hjl hroot hroot_b hlink⟩
  · exact (hN : False).elim
  · subst hbot
    cases hex

theorem MBSetup.hlinkB (h : MBSetup D Ω Ω₁ Ω' π_b π_l ℓ v τ_l τ_b) (ρ : LLBC.Path)
    (v_b v'_b : LLBC.Value) (ρ_l : LLBC.Path) (v_l : LLBC.Value) (ℓ' : LLBC.LoanId)
    (hr' : LLBC.EnvRead Ω' ρ v'_b) (hex : exclusive v'_b = some ℓ')
    (hr : LLBC.EnvRead Ω (mbG π_b π_l ρ) v_b)
    (hag : Agree D NoNode (MBJump ℓ v τ_l τ_b) v_b v'_b) (hl : LLBC.EnvRead Ω ρ_l v_l)
    (hlink : Linked D v_l v_b) :
    ∃ ρ'_l v'_l, LLBC.EnvRead Ω' ρ'_l v'_l ∧ Linked D v'_l v'_b := by
  rcases hag with hroot | ⟨_, hN, _⟩ | ⟨τ, hbot, _⟩
  · obtain ⟨ℓ₁, _, hll, heb⟩ := hlink.ids
    have hne : ℓ₁ ≠ ℓ := by
      intro he
      subst he
      exact h.exclusive_ne hr hr' (by rw [hex]; exact Option.some_ne_none _) heb
    obtain ⟨u, hu, hroot_l⟩ := h.fw hl
      (fun x hx => by subst hx; cases hll)
      (fun τ hx => by subst hx; exact hne (Option.some.inj hll.symm))
    exact ⟨_, u, hu, Linked.skelRoot (NoNode.nodeStep D) h.hjl hroot_l hroot hlink⟩
  · exact (hN : False).elim
  · subst hbot
    cases hex

/-- Reading through a rewritten value: either the same path in the old value,
    or a path that crosses the moved subtree. -/
theorem MBSetup.read_through (h : MBSetup D Ω Ω₁ Ω' π_b π_l ℓ v τ_l τ_b) {x x' w' : LLBC.Value}
    {Pi : LLBC.PathElems} (hs : MBRel ℓ v τ_l τ_b x x') (hr : LLBC.Read x' Pi w') :
    (∃ w, LLBC.Read x Pi w ∧ Agree D NoNode (MBJump ℓ v τ_l τ_b) w w') ∨
      (∃ P₁ X, Pi = P₁ ++ X ∧ LLBC.Read x P₁ (.mutLoan ℓ τ_l) ∧ LLBC.Read v X w') := by
  induction Pi generalizing x x' with
  | nil =>
      have hw := read_nil_inv hr
      subst hw
      rcases hs.cases_root with hroot | ⟨hN, _⟩ | hJ
      · exact Or.inl ⟨x, .base rfl rfl, Or.inl hroot⟩
      · exact (hN : False).elim
      · rcases hJ with ⟨hx, hx'⟩ | ⟨hx, hx'⟩
        · subst hx hx'
          exact Or.inl ⟨_, .base rfl rfl, Or.inr (Or.inr ⟨τ_b, rfl, trivial⟩)⟩
        · subst hx hx'
          exact Or.inr ⟨[], [], rfl, .base rfl rfl, .base rfl rfl⟩
  | cons e Q ih =>
      rcases hs.cases_root with hroot | ⟨hN, _⟩ | hJ
      · obtain ⟨⟨hlen, hch⟩, hcp⟩ := hroot.childRel (fun _ => .refl rfl)
        obtain ⟨j, hj, hcj, hr'⟩ := read_cons_inv hr
        have hj' : j < (children x).length := hlen ▸ hj
        have hcj' : childPath x j = some e := (hcp j).symm.trans hcj
        rcases ih (hch j hj') hr' with ⟨w, hw, hag⟩ | ⟨P₁, X, hQ, hP₁, hX⟩
        · exact Or.inl ⟨w, read_cons hj' hcj' hw, hag⟩
        · exact Or.inr ⟨e :: P₁, X, by simp [hQ], read_cons hj' hcj' hP₁, hX⟩
      · exact (hN : False).elim
      · rcases hJ with ⟨_, hx'⟩ | ⟨hx, hx'⟩
        · subst hx'
          obtain ⟨i, hi, _⟩ := read_cons_inv hr
          simp [children] at hi
        · subst hx hx'
          exact Or.inr ⟨[], e :: Q, rfl, .base rfl rfl, hr⟩

theorem MBSetup.hdep (h : MBSetup D Ω Ω₁ Ω' π_b π_l ℓ v τ_l τ_b) (ℓ₁ ℓ₂ : LLBC.LoanId) (k : Nat)
    (hd : BorrowDep Ω' ℓ₁ ℓ₂ k) : BorrowDep Ω ℓ₁ ℓ₂ k := by
  induction hd with
  | borrow hread hcur hpath hexcl hk =>
      obtain ⟨v_b, hv_b, hag⟩ := h.hbwd _ _ hread
      obtain ⟨x, hcur', hx⟩ := hag.current hcur
      rcases h.read_through hx hpath with ⟨w, hw, hag'⟩ | ⟨P₁, X, hPi, hP₁, hX⟩
      · exact .borrow hv_b hcur' hw (hag'.exclusive hexcl) hk
      · refine .trans (.loan hv_b hcur' hP₁ rfl rfl) (.borrow h.hb rfl hX hexcl rfl) ?_
        rw [hk, hPi, pathDerefCount_append]
        omega
  | loan hread hcur hpath hexcl hk =>
      obtain ⟨v_b, hv_b, hag⟩ := h.hbwd _ _ hread
      obtain ⟨x, hcur', hx⟩ := hag.current hcur
      rcases h.read_through hx hpath with ⟨w, hw, hag'⟩ | ⟨P₁, X, hPi, hP₁, hX⟩
      · exact .loan hv_b hcur' hw (hag'.exclusiveLoan hexcl) hk
      · refine .trans (.loan hv_b hcur' hP₁ rfl rfl) (.loan h.hb rfl hX hexcl rfl) ?_
        rw [hk, hPi, pathDerefCount_append]
  | trans _ _ hn ih₁ ih₂ => exact .trans ih₁ ih₂ hn

theorem MBSetup.envInv (h : MBSetup D Ω Ω₁ Ω' π_b π_l ℓ v τ_l τ_b) : EnvInv D Ω' :=
  EnvInv.corr (Agree.ops (NoNode.nodeStep D) h.hjl) (mbG π_b π_l) h.inv h.hwf h.hbwd
    h.hinj h.hlinkL h.hlinkB h.hdep

/-! ## The relation -/

/-- No new value is the ended loan or borrow. -/
def MBSide (ℓ : LLBC.LoanId) (u : LLBC.Value) : Prop :=
  (∀ τ, u ≠ .mutLoan ℓ τ) ∧ (∀ x, u ≠ .mutBorrow ℓ x)

theorem MBSetup.hside (h : MBSetup D Ω Ω₁ Ω' π_b π_l ℓ v τ_l τ_b) (ρ : LLBC.Path)
    (u : LLBC.Value) (hr : LLBC.EnvRead Ω' ρ u) : MBSide ℓ u := by
  obtain ⟨w, hw, hag⟩ := h.hbwd ρ u hr
  constructor
  · intro τ hu
    subst hu
    exact h.loan_ne hw (hag.loan rfl)
  · intro x hu
    subst hu
    exact h.exclusive_ne hw hr (Option.some_ne_none _) (hag.exclusive rfl)

theorem MBSetup.relNode (h : MBSetup D Ω Ω₁ Ω' π_b π_l ℓ v τ_l τ_b) {H : Heap} {σ : IdSubst}
    {n : Nat} {π : Path} {v_l : Value} {X X' : LLBC.Value}
    (hst : Step NoNode (MBJump ℓ v τ_l τ_b) X X') (hnd : SideDeep (MBSide ℓ) X')
    (hf : RelF (SkelM D H Ω' σ NoNode (MBJump ℓ v τ_l τ_b) (MBSide ℓ))
      (SkelMS D H Ω' σ NoNode (MBJump ℓ v τ_l τ_b) (MBSide ℓ)) D H Ω σ n π v_l X) :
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
        exact .bottom hm rfl ⟨τ₁, h₁, hcomp⟩ ⟨τ₁, τ_b, h₁, by simp [LLBC.Value.layout], hcomp⟩
    | literal _ _ hr | fnPtr _ _ hr | tuple _ _ hr | adt _ _ hr | bottom _ hr | shrLoan _ hr | mutLoan _ hr
    | shrBorrow _ _ hr | resLoan _ hr | resBorrow _ _ hr | cyclicMutLoan _ hr
    | cyclicMutBorrow _ hr | cyclicResLoan _ hr | cyclicResBorrow _ _ hr | box _ _ hr =>
        cases hr
  · subst hX hX'
    cases hf with
    | zero hm => exact .zero hm
    | mutLoan hm hr _ hborrow hrel _ =>
        cases hr
        have hρ := h.inv.exclusiveUnique _ _ _ _ ℓ hborrow h.hb rfl rfl
        subst hρ
        cases LLBC.EnvRead.deterministic hborrow h.hb
        subst hm
        exact hrel _ (.refl rfl) hnd
    | literal _ _ hr | fnPtr _ _ hr | tuple _ _ hr | adt _ _ hr | bottom _ hr | shrLoan _ hr
    | mutBorrow _ _ hr | shrBorrow _ _ hr | resLoan _ hr | resBorrow _ _ hr
    | cyclicMutLoan _ hr | cyclicMutBorrow _ hr | cyclicResLoan _ hr
    | cyclicResBorrow _ _ hr | box _ _ hr =>
        cases hr

theorem MBSetup.rel (h : MBSetup D Ω Ω₁ Ω' π_b π_l ℓ v τ_l τ_b) {H : Heap} {σ : IdSubst}
    {n : Nat} {π : Path} {v_l : Value} {X : LLBC.Value} (hr : Rel D H Ω σ n π v_l X) :
    SkelM D H Ω' σ NoNode (MBJump ℓ v τ_l τ_b) (MBSide ℓ) n π v_l X := by
  have hR : ∀ u, MBRel ℓ v τ_l τ_b u u := fun _ => .refl rfl
  refine Rel.corr (NoNode.nodeStep D) h.hjl h.hside ?_ ?_ ?_ ?_ ?_
    (fun hst hnd hf => h.relNode hst hnd hf) hr
  · intro ρ ℓ' u τ hb hs
    have hne : ℓ' ≠ ℓ := fun he => hs.1 τ (by rw [he])
    obtain ⟨w', hw', hroot⟩ := h.fw hb (fun x hx => by cases hx; exact hne rfl)
      (fun τ hx => by cases hx)
    obtain ⟨u', hu', hs'⟩ := hroot.mutBorrow_fwd hR
    subst hu'
    exact ⟨_, u', hw', hs'⟩
  · intro ρ ℓ' u τ_b' τ hb _
    obtain ⟨w', hw', hroot⟩ := h.fw hb (fun x hx => by cases hx) (fun τ hx => by cases hx)
    obtain ⟨u', hu', hs'⟩ := hroot.cyclicMutBorrow_fwd hR
    subst hu'
    exact ⟨_, u', hw', hs'⟩
  · intro ρ ℓ' u τ_f τ hl _
    obtain ⟨w', hw', hroot⟩ := h.fw hl (fun x hx => by cases hx) (fun τ hx => by cases hx)
    obtain ⟨u', hu', hs'⟩ := hroot.resLoan_fwd hR
    subst hu'
    exact ⟨_, u', hw', hs'⟩
  · intro ρ ℓ' u τ_f τ hl _
    obtain ⟨w', hw', hroot⟩ := h.fw hl (fun x hx => by cases hx) (fun τ hx => by cases hx)
    obtain ⟨u', hu', hs'⟩ := hroot.cyclicResLoan_fwd hR
    subst hu'
    exact ⟨_, u', hw', hs'⟩
  · intro ρ' ℓ' u' hl
    obtain ⟨w, hw, hag⟩ := h.hbwd ρ' _ hl
    obtain ⟨u, hu, hs'⟩ := hag.shrLoan
    subst hu
    exact ⟨_, u, hw, hs'⟩

theorem MBSetup.envRel (h : MBSetup D Ω Ω₁ Ω' π_b π_l ℓ v τ_l τ_b) {H : Heap} {σ : IdSubst}
    {m : Nat} {Ω_l : Env} (hrel : EnvRel D H Ω σ m Ω_l Ω) : EnvRel D H Ω' σ m Ω_l Ω' :=
  EnvRel.skel (fun hr => h.rel hr) hrel Ω' h.envSkel
    (fun i _ hv Q w hQ => h.hside ⟨i, Q⟩ w (.base hv hQ))

/-! ## Storage separation (when the ended loan has a substitution) -/

theorem mbG_snoc (π_b π_l ρ : LLBC.Path) (e : LLBC.PathElem) :
    mbG π_b π_l (ρ ++ [e]) = mbG π_b π_l ρ ++ [e] ∨
      (mbG π_b π_l ρ = ρ ∧ ρ ++ [e] = π_l ∧ mbG π_b π_l
      (ρ ++ [e]) = π_b ++ [LLBC.PathElem.deref]) := by
  by_cases hp : π_l.IsPrefix ρ
  · left
    have hρ := Path.eq_append_of_isPrefix hp
    rw [hρ, Path.append_assoc, mbG_append, mbG_append]
    show π_b ++ _ = (π_b ++ _) ++ [e]
    rw [Path.append_assoc]
    simp
  · by_cases hp' : π_l.IsPrefix (ρ ++ [e])
    · right
      have hpos : π_l.pos = ρ.pos := hp'.1
      have hpr := prefix_snoc hp'.2 (fun h' => hp ⟨hpos, h'⟩)
      have heq : ρ ++ [e] = π_l := by
        obtain ⟨i, P⟩ := π_l
        obtain ⟨j, Q⟩ := ρ
        simp only at hpos hpr
        subst hpos hpr
        rfl
      refine ⟨mbG_of_not hp, heq, ?_⟩
      rw [heq]
      have := mbG_append π_b π_l []
      simpa using this
    · left
      rw [mbG_of_not hp, mbG_of_not hp']

theorem mbF_snoc (π_b π_l a : LLBC.Path) (e : LLBC.PathElem) :
    mbF π_b π_l (a ++ [e]) = mbF π_b π_l a ++ [e] ∨ (a = π_b ∧ e = LLBC.PathElem.deref) := by
  by_cases hp : (π_b ++ [LLBC.PathElem.deref]).IsPrefix a
  · left
    have ha := Path.eq_append_of_isPrefix hp
    rw [ha, Path.append_assoc]
    have h1 : π_b ++ [LLBC.PathElem.deref] ++ (a.projs.drop
        (π_b ++ [LLBC.PathElem.deref]).projs.length ++ [e]) =
        π_b ++ (LLBC.PathElem.deref :: (a.projs.drop
            (π_b ++ [LLBC.PathElem.deref]).projs.length ++ [e])) := by
      rw [Path.append_assoc]
      rfl
    have h2 : π_b ++ [LLBC.PathElem.deref] ++ a.projs.drop
        (π_b ++ [LLBC.PathElem.deref]).projs.length =
        π_b ++ (LLBC.PathElem.deref :: a.projs.drop
            (π_b ++ [LLBC.PathElem.deref]).projs.length) := by
      rw [Path.append_assoc]
      rfl
    rw [h1, h2, mbF_append, mbF_append, Path.append_assoc]
  · by_cases hp' : (π_b ++ [LLBC.PathElem.deref]).IsPrefix (a ++ [e])
    · right
      have hpos : (π_b ++ [LLBC.PathElem.deref]).pos = a.pos := hp'.1
      have hpr := prefix_snoc hp'.2 (fun h' => hp ⟨hpos, h'⟩)
      have hpr' : π_b.projs ++ [LLBC.PathElem.deref] = a.projs ++ [e] := hpr
      obtain ⟨h1, h2⟩ := List.append_inj' hpr' rfl
      simp only [List.cons.injEq, and_true] at h2
      refine ⟨?_, h2.symm⟩
      obtain ⟨i, P⟩ := π_b
      obtain ⟨j, Q⟩ := a
      simp only at hpos h1
      subst hpos h1
      rfl
    · left
      rw [mbF_of_not' hp, mbF_of_not' hp']

variable {Ω_l : Env} {σ : IdSubst}

/-- Old locations of the loan are locations of the borrowed place. -/
def MBRedirect (Ω_l : Env) (Ω : LLBC.Env) (σ : IdSubst) (π_b π_l : LLBC.Path) : Prop :=
  ∀ q, Loc Ω_l Ω σ π_l q → Loc Ω_l Ω σ (π_b ++ [LLBC.PathElem.deref]) q

theorem MBSetup.locRedirect (h : MBSetup D Ω Ω₁ Ω' π_b π_l ℓ v τ_l τ_b)
    (hsep : Separated Ω_l Ω σ) {p : Path} (hσ : σ.loan ℓ = some p) :
    MBRedirect Ω_l Ω σ π_b π_l := by
  intro q hq
  have hp : Loc Ω_l Ω σ π_l p := .loan h.hl rfl hσ
  have := hsep.locUnique _ _ _ hq hp
  subst this
  exact .mutBorrow h.hb hσ rfl

theorem MBSetup.locSnoc (hred : MBRedirect Ω_l Ω σ π_b π_l) {ρ : LLBC.Path}
    {e : LLBC.PathElem} {q : Path} (hq : Loc Ω_l Ω σ (mbG π_b π_l ρ ++ [e]) q) :
    Loc Ω_l Ω σ (mbG π_b π_l (ρ ++ [e])) q := by
  rcases mbG_snoc π_b π_l ρ e with he | ⟨hg, hl', hg'⟩
  · rw [he]
    exact hq
  · rw [hg'] at *
    rw [hg, hl'] at hq
    exact hred _ hq

theorem MBSetup.hloc (h : MBSetup D Ω Ω₁ Ω' π_b π_l ℓ v τ_l τ_b)
    (hred : MBRedirect Ω_l Ω σ π_b π_l) (ρ' : LLBC.Path) (π : Path)
    (hloc : Loc Ω_l Ω' σ ρ' π) : Loc Ω_l Ω σ (mbG π_b π_l ρ') π := by
  induction hloc with
  | @binder ρ π x id_block i hm hρ hπ =>
      have hold : Loc Ω_l Ω σ ρ π := .binder (hm.skel_bwd h.envSkel) hρ hπ
      subst hρ
      by_cases hp : π_l.IsPrefix ⟨i, []⟩
      · have hl' : π_l = ⟨i, []⟩ := by
          obtain ⟨i', P⟩ := π_l
          obtain ⟨hpos, R, hR⟩ := hp
          simp only at hpos hR
          subst hpos
          rw [List.append_eq_nil_iff] at hR
          rw [hR.1]
        have hred' := hred _ (by rw [hl']; exact hold)
        rw [← hl', mbG_self]
        exact hred'
      · rw [mbG_of_not hp]
        exact hold
  | loan hread hloan hσ' =>
      obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hread
      exact .loan hw (hag.loan hloan) hσ'
  | mutBorrow hread hσ' hρ =>
      subst hρ
      obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hread
      obtain ⟨x, hx, _⟩ := hag.mutBorrow
      subst hx
      exact MBSetup.locSnoc hred (.mutBorrow hw hσ' rfl)
  | cyclicMutBorrow hread hσ' hρ =>
      subst hρ
      obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hread
      obtain ⟨x, hx, _⟩ := hag.cyclicMutBorrow
      subst hx
      exact MBSetup.locSnoc hred (.cyclicMutBorrow hw hσ' rfl)
  | box hread hσ' hρ hπ =>
      subst hρ
      obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hread
      obtain ⟨x, hx, _⟩ := hag.box
      subst hx
      exact MBSetup.locSnoc hred (.box hw hσ' rfl hπ)
  | field _ hread hf hρ hπ ih =>
      subst hρ hπ
      obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hread
      exact MBSetup.locSnoc hred (.field ih hw (hag.hasField hf) rfl rfl)
  | transparentLoan _ hread ht hρ ih =>
      subst hρ
      obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hread
      exact MBSetup.locSnoc hred (.transparentLoan ih hw (hag.transparentLoan ht) rfl)

theorem MBSetup.inPlaceFwd (h : MBSetup D Ω Ω₁ Ω' π_b π_l ℓ v τ_l τ_b) {a b : LLBC.Path}
    {Pi : PathElems} (hin : InPlace Ω a Pi b) :
    InPlace Ω' (mbF π_b π_l a) Pi (mbF π_b π_l b) := by
  induction hin with
  | base hPi hρ =>
      subst hρ
      exact .base hPi rfl
  | @field a b Pi Pi' u i hread hf _ hPi ih =>
      have hnb : ∀ x, u ≠ .mutBorrow ℓ x := fun x hx => by
        subst hx
        exact not_hasField_of (fun _ h => by cases h) (fun _ _ _ _ h => by cases h) hf
      have hnl : ∀ τ, u ≠ .mutLoan ℓ τ := fun τ hx => by
        subst hx
        exact not_hasField_of (fun _ h => by cases h) (fun _ _ _ _ h => by cases h) hf
      obtain ⟨u', hu', hroot⟩ := h.fw hread hnb hnl
      rcases mbF_snoc π_b π_l a (.field i) with he | ⟨_, he⟩
      · rw [he] at ih
        exact .field hu' (hroot.hasField_fwd hf) ih hPi
      · cases he
  | @transparentLoan a b Pi u hread ht _ ih =>
      have hnb : ∀ x, u ≠ .mutBorrow ℓ x := fun x hx => by
        subst hx
        exact not_transparentLoan_of (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
          (fun _ _ _ h => by cases h) ht
      have hnl : ∀ τ, u ≠ .mutLoan ℓ τ := fun τ hx => by
        subst hx
        exact not_transparentLoan_of (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
          (fun _ _ _ h => by cases h) ht
      obtain ⟨u', hu', hroot⟩ := h.fw hread hnb hnl
      rcases mbF_snoc π_b π_l a .loan with he | ⟨_, he⟩
      · rw [he] at ih
        exact .transparentLoan hu' (hroot.transparentLoan_fwd ht) ih
      · cases he
  | @mutLoan a ρ_b b Pi ℓ' τ w hloan hborrow _ ih =>
      by_cases hℓ : ℓ' = ℓ
      · subst hℓ
        have ha := h.inv.loanUnique _ _ _ _ ℓ' hloan h.hl rfl rfl
        have hb' := h.inv.exclusiveUnique _ _ _ _ ℓ' hborrow h.hb rfl rfl
        subst a ρ_b
        rw [mbF_self] at ih
        rw [mbF_of_not h.disj.1]
        exact ih
      · obtain ⟨u₁, hu₁, hroot₁⟩ := h.fw hloan (fun x hx => by cases hx)
          (fun τ hx => by cases hx; exact hℓ rfl)
        obtain ⟨u₂, hu₂, hroot₂⟩ := h.fw hborrow (fun x hx => by cases hx; exact hℓ rfl)
          (fun τ hx => by cases hx)
        have hu₁' := hroot₁.leaf_fwd rfl
        subst hu₁'
        obtain ⟨w', hw', _⟩ := hroot₂.mutBorrow_fwd (fun _ => (.refl rfl : MBRel ℓ v τ_l τ_b _ _))
        subst hw'
        rcases mbF_snoc π_b π_l ρ_b .deref with he | ⟨hρ, _⟩
        · rw [he] at ih
          exact .mutLoan hu₁ hu₂ ih
        · subst hρ
          cases LLBC.EnvRead.deterministic hborrow h.hb
          exact absurd rfl hℓ
  | @cyclicMutLoan a ρ_b b Pi ℓ' τ τ_b' w hloan hborrow _ ih =>
      obtain ⟨u₁, hu₁, hroot₁⟩ := h.fw hloan (fun x hx => by cases hx) (fun τ hx => by cases hx)
      obtain ⟨u₂, hu₂, hroot₂⟩ := h.fw hborrow (fun x hx => by cases hx) (fun τ hx => by cases hx)
      have hu₁' := hroot₁.leaf_fwd rfl
      subst hu₁'
      obtain ⟨w', hw', _⟩ :=
        hroot₂.cyclicMutBorrow_fwd (fun _ => (.refl rfl : MBRel ℓ v τ_l τ_b _ _))
      subst hw'
      rcases mbF_snoc π_b π_l ρ_b .cycle with he | ⟨_, he⟩
      · rw [he] at ih
        exact .cyclicMutLoan hu₁ hu₂ ih
      · cases he

theorem MBSetup.separated (h : MBSetup D Ω Ω₁ Ω' π_b π_l ℓ v τ_l τ_b)
    (hsep : Separated Ω_l Ω σ) (hred : MBRedirect Ω_l Ω σ π_b π_l) : Separated Ω_l Ω' σ :=
  Separated.corr (Agree.ops (NoNode.nodeStep D) h.hjl) (mbG π_b π_l) hsep h.hbwd
    (fun ρ' π hl => h.hloc hred ρ' π hl)
    (fun ρ₁ ρ₂ Pi _ _ h₁ h₂ hin => by
      have := h.inPlaceFwd hin
      rwa [h.mbF_mbG h₁, h.mbF_mbG h₂] at this)

/-! ## The reorganization -/

/-- `Reorg-MutableBorrow` preserves the simulation invariant. -/
theorem sim_mbEnd {S : State} (hb : LLBC.EnvRead Ω π_b (.mutBorrow ℓ v))
    (hl : LLBC.EnvRead Ω π_l (.mutLoan ℓ τ_l)) (hdisj : π_b.Disjoint π_l)
    (hlay : (LLBC.Value.mutBorrow ℓ v).HasLayout D τ_b)
    (hw1 : LLBC.EnvWrite Ω π_b (.bot τ_b) Ω₁) (hw2 : LLBC.EnvWrite Ω₁ π_l v Ω')
    (hinv : EnvInv D Ω ∧ S.Closed ∧ ∃ σ : IdSubst, Separated S.env Ω σ ∧
      ∀ n, EnvRel D S.heap Ω σ n S.env Ω) :
    EnvInv D Ω' ∧ S.Closed ∧ ∃ σ : IdSubst, Separated S.env Ω' σ ∧
      ∀ n, EnvRel D S.heap Ω' σ n S.env Ω' := by
  obtain ⟨henv, hclosed, σ₀, hsep₀, hrel₀⟩ := hinv
  have h : MBSetup D Ω Ω₁ Ω' π_b π_l ℓ v τ_l τ_b := ⟨henv, hb, hl, hdisj, hlay, hw1, hw2⟩
  refine ⟨h.envInv, hclosed, normσ Ω σ₀, ?_, fun n => h.envRel ((hrel₀ n).normσ [] rfl)⟩
  have hsep := hsep₀.normσ
  have hred : MBRedirect S.env Ω (normσ Ω σ₀) π_b π_l := by
    cases hσ : (normσ Ω σ₀).loan ℓ with
    | some p => exact h.locRedirect hsep hσ
    | none =>
        intro q hq
        obtain ⟨p, hp⟩ := hq.normσ_loan henv hrel₀ hl rfl
        rw [hσ] at hp
        cases hp
  exact h.separated hsep hred

end BorrowCheck.PL.Sim

end
