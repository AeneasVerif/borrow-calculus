module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.LoanEnd

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Ending a cyclic reserved borrow (`Reorg-CyclicReservedBorrow-End`)

`CRL ℓ τ_l v_c` at `π` becomes `v'_c`, where `v'_c` is `v_c` with its
`CRB ℓ τ_b` at `Pi_b` replaced by `⊥ τ_bot`. As in `Reorg-SharedLoan` the content
moves from `π ++ [loan]` to `π` (`lF`, `lG`); the inner bottom is the bottom case
of `Agree`. -/

/-- The jump steps of the rule. -/
def KJump (ℓ : LLBC.LoanId) (v_c v'_c : LLBC.Value) (τ_l τ_b τ_bot : BC.Value)
    (u u' : LLBC.Value) : Prop :=
  (u = .cyclicResLoan ℓ τ_l v_c ∧ u' = v'_c) ∨ (u = .cyclicResBorrow ℓ τ_b ∧ u' = .bot τ_bot)

/-- The inner jump alone. -/
def KJumpB (ℓ : LLBC.LoanId) (τ_b τ_bot : BC.Value) (u u' : LLBC.Value) : Prop :=
  u = .cyclicResBorrow ℓ τ_b ∧ u' = .bot τ_bot

/-- The relation of the rule. -/
abbrev KRel (ℓ : LLBC.LoanId) (v_c v'_c : LLBC.Value) (τ_l τ_b τ_bot : BC.Value) :
    LLBC.Value → LLBC.Value → Prop :=
  Skel NoNode (KJump ℓ v_c v'_c τ_l τ_b τ_bot)

/-- The premises of the rule together with the old invariant. -/
structure KSetup (D : BC.DeclCtx) (Ω Ω' : LLBC.Env) (π : LLBC.Path) (Pi_b : LLBC.PathElems)
    (ℓ : LLBC.LoanId) (v_c v'_c : LLBC.Value) (τ_l τ_b τ_bot : BC.Value) : Prop where
  inv : EnvInv D Ω
  hl : LLBC.EnvRead Ω π (.cyclicResLoan ℓ τ_l v_c)
  hrb : LLBC.Read v_c Pi_b (.cyclicResBorrow ℓ τ_b)
  lay : (LLBC.Value.cyclicResBorrow ℓ τ_b).HasLayout D τ_bot
  hwi : LLBC.Write v_c Pi_b (.bot τ_bot) v'_c
  w : LLBC.EnvWrite Ω π v'_c Ω'

theorem SkelRoot.monoR {R R' : LLBC.Value → LLBC.Value → Prop}
    (hR : ∀ {a b : LLBC.Value}, R a b → R' a b) {u u' : LLBC.Value} (h : SkelRoot R u u') :
    SkelRoot R' u u' := by
  cases h with
  | refl hv => exact .refl hv
  | tuple hv hv' hlen hch => exact .tuple hv hv' hlen (fun i hi => hR (hch i hi))
  | adt hv hv' hlen hch => exact .adt hv hv' hlen (fun i hi => hR (hch i hi))
  | mutBorrow hv hv' hw => exact .mutBorrow hv hv' (hR hw)
  | cyclicMutBorrow hv hv' hw => exact .cyclicMutBorrow hv hv' (hR hw)
  | shrLoan hv hv' hw => exact .shrLoan hv hv' (hR hw)
  | resLoan hv hv' hw => exact .resLoan hv hv' (hR hw)
  | cyclicResLoan hv hv' hw => exact .cyclicResLoan hv hv' (hR hw)
  | box hv hv' hw => exact .box hv hv' (hR hw)

variable {D : BC.DeclCtx} {Ω Ω' : LLBC.Env} {π : LLBC.Path} {Pi_b : LLBC.PathElems}
  {ℓ : LLBC.LoanId} {v_c v'_c : LLBC.Value} {τ_l τ_b τ_bot : BC.Value}

/-! ## The content -/

theorem KJumpB.no_reads {a b x y : LLBC.Value} {e : LLBC.PathElem} {Q : LLBC.PathElems}
    (hJ : KJumpB ℓ τ_b τ_bot a b) (ha : LLBC.Read a (e :: Q) x) (_ : LLBC.Read b (e :: Q) y) :
    False := by
  obtain ⟨ha', _⟩ := hJ
  subst ha'
  obtain ⟨i, hi, _⟩ := read_cons_inv ha
  simp [children] at hi

theorem KSetup.toK {u u' : LLBC.Value}
    (h : SkelRoot (Skel NoNode (KJumpB ℓ τ_b τ_bot)) u u') :
    SkelRoot (KRel ℓ v_c v'_c τ_l τ_b τ_bot) u u' :=
  h.monoR (fun hs => hs.monoJ (fun hj => Or.inr hj))

theorem KSetup.hvv (h : KSetup D Ω Ω' π Pi_b ℓ v_c v'_c τ_l τ_b τ_bot) :
    KRel ℓ v_c v'_c τ_l τ_b τ_bot v_c v'_c :=
  (Write.skel h.hwi h.hrb (.jump ⟨rfl, rfl⟩ : Skel NoNode (KJumpB ℓ τ_b τ_bot) _ _)).monoJ
    (fun hj => Or.inr hj)

/-- Reads of the new content. -/
theorem KSetup.vbw (h : KSetup D Ω Ω' π Pi_b ℓ v_c v'_c τ_l τ_b τ_bot) {R : LLBC.PathElems}
    {u : LLBC.Value} (hr : LLBC.Read v'_c R u) :
    ∃ u₀, LLBC.Read v_c R u₀ ∧ Agree D NoNode (KJump ℓ v_c v'_c τ_l τ_b τ_bot) u₀ u := by
  rcases Write.read_new h.hwi hr with ⟨R', hR, hR'⟩ | ⟨u₀, hu₀, hc⟩
  · cases R' with
    | nil =>
        rw [List.append_nil] at hR
        subst hR
        rw [read_nil_inv hR']
        exact ⟨_, h.hrb, Or.inr (Or.inr ⟨τ_bot, rfl, trivial⟩)⟩
    | cons e R'' =>
        obtain ⟨i, hi, _⟩ := read_cons_inv hR'
        simp [children] at hi
  · rcases hc with ⟨R', hR', hne, hw'⟩ | ⟨hu, _⟩
    · have hb₀ : LLBC.Read u₀ R' (.cyclicResBorrow ℓ τ_b) := by
        obtain ⟨m, hm, hm'⟩ := Read.split (hR' ▸ h.hrb)
        cases LLBC.Read.deterministic hm hu₀
        exact hm'
      have := (Skel.after (fun h => (h : False).elim)
        (fun hJ ha hb => KJumpB.no_reads hJ ha hb) hw' (.refl rfl) hb₀ hb₀
        (.jump ⟨rfl, rfl⟩ : Skel NoNode (KJumpB ℓ τ_b τ_bot) _ _)).2 hne
      exact ⟨u₀, hu₀, Or.inl (KSetup.toK this)⟩
    · subst hu
      exact ⟨u, hu₀, Or.inl (.refl rfl)⟩

/-- Old reads of the content away from the borrow survive. -/
theorem KSetup.vfw (h : KSetup D Ω Ω' π Pi_b ℓ v_c v'_c τ_l τ_b τ_bot) {R : LLBC.PathElems}
    {u₀ : LLBC.Value} (hr : LLBC.Read v_c R u₀) (hnb : u₀ ≠ .cyclicResBorrow ℓ τ_b) :
    ∃ u, LLBC.Read v'_c R u ∧ SkelRoot (KRel ℓ v_c v'_c τ_l τ_b τ_bot) u₀ u := by
  have hnp : ¬ Pi_b <+: R := by
    intro hp
    obtain ⟨S, hS⟩ := hp
    subst hS
    obtain ⟨m, hm, hm'⟩ := Read.split hr
    cases LLBC.Read.deterministic hm h.hrb
    cases S with
    | nil => exact hnb (read_nil_inv hm')
    | cons e S =>
        obtain ⟨i, hi, _⟩ := read_cons_inv hm'
        simp [children] at hi
  obtain ⟨u, hu, hc⟩ := Write.read_old h.hwi hr hnp
  rcases hc with ⟨R', hR', hne, hw'⟩ | ⟨hu', _⟩
  · have hb₀ : LLBC.Read u₀ R' (.cyclicResBorrow ℓ τ_b) := by
      obtain ⟨m, hm, hm'⟩ := Read.split (hR' ▸ h.hrb)
      cases LLBC.Read.deterministic hm hr
      exact hm'
    have := (Skel.after (fun h => (h : False).elim)
      (fun hJ ha hb => KJumpB.no_reads hJ ha hb) hw' (.refl rfl) hb₀ hb₀
      (.jump ⟨rfl, rfl⟩ : Skel NoNode (KJumpB ℓ τ_b τ_bot) _ _)).2 hne
    exact ⟨u, hu, KSetup.toK this⟩
  · subst hu'
    exact ⟨u, hu, .refl rfl⟩

theorem KSetup.oldB (h : KSetup D Ω Ω' π Pi_b ℓ v_c v'_c τ_l τ_b τ_bot) :
    LLBC.EnvRead Ω (π ++ (LLBC.PathElem.loan :: Pi_b)) (.cyclicResBorrow ℓ τ_b) :=
  h.hl.append (.cyclicResLoan rfl rfl h.hrb)

theorem KSetup.newV (h : KSetup D Ω Ω' π Pi_b ℓ v_c v'_c τ_l τ_b τ_bot) :
    LLBC.EnvRead Ω' π v'_c := EnvWrite.read_self h.w

theorem KSetup.newBot (h : KSetup D Ω Ω' π Pi_b ℓ v_c v'_c τ_l τ_b τ_bot) :
    LLBC.EnvRead Ω' (π ++ Pi_b) (.bot τ_bot) :=
  h.newV.append (Write.read_self h.hwi)

theorem KSetup.hjlB (h : KSetup D Ω Ω' π Pi_b ℓ v_c v'_c τ_l τ_b τ_bot) {u u' : LLBC.Value}
    (hJ : KJumpB ℓ τ_b τ_bot u u') : LayRel D u u' := by
  obtain ⟨hu, hu'⟩ := hJ
  subst hu hu'
  intro τ hτ
  have hl : LLBC.Value.layout D (.cyclicResBorrow ℓ τ_b) = some τ_bot := h.lay
  rw [hl] at hτ
  cases hτ
  exact ⟨τ_bot, by simp [LLBC.Value.layout], .refl rfl⟩

theorem KSetup.hjwB (_ : KSetup D Ω Ω' π Pi_b ℓ v_c v'_c τ_l τ_b τ_bot) {u u' : LLBC.Value}
    (hJ : KJumpB ℓ τ_b τ_bot u u') : LayoutWf D u' := by
  obtain ⟨_, hu'⟩ := hJ
  subst hu'
  refine .intro ⟨τ_bot, by simp [LLBC.Value.layout]⟩ ?_ trivial
  intro w hw
  simp [children] at hw

theorem KSetup.layRel_vv (h : KSetup D Ω Ω' π Pi_b ℓ v_c v'_c τ_l τ_b τ_bot) :
    LayRel D v_c v'_c :=
  (Write.skel h.hwi h.hrb (.jump ⟨rfl, rfl⟩ : Skel NoNode (KJumpB ℓ τ_b τ_bot) _ _)).layRel
    (NoNode.nodeStep D) h.hjlB

theorem KSetup.wf_v'c (h : KSetup D Ω Ω' π Pi_b ℓ v_c v'_c τ_l τ_b τ_bot) : LayoutWf D v'_c :=
  (Write.skel h.hwi h.hrb (.jump ⟨rfl, rfl⟩ : Skel NoNode (KJumpB ℓ τ_b τ_bot) _ _)).layoutWf
    (NoNode.nodeStep D) h.hjlB h.hjwB
    ((h.inv.layoutWf_read h.hl).read (.cyclicResLoan rfl rfl (.base rfl rfl)))

theorem KSetup.hjl (h : KSetup D Ω Ω' π Pi_b ℓ v_c v'_c τ_l τ_b τ_bot) {u u' : LLBC.Value}
    (hJ : KJump ℓ v_c v'_c τ_l τ_b τ_bot u u') : LayRel D u u' := by
  rcases hJ with ⟨hu, hu'⟩ | hJ
  · subst hu hu'
    intro τ hτ
    simp only [LLBC.Value.layout, Option.some.injEq] at hτ
    subst hτ
    have hwf := h.inv.layoutWf_read h.hl
    have hloc : v_c.Compatible D τ_l := by
      cases hwf with
      | intro _ _ hlocal => exact hlocal
    exact (h.layRel_vv.compatible hloc).imp (fun _ ⟨h1, h2⟩ => ⟨h1, .symm h2⟩)
  · exact h.hjlB hJ

theorem KSetup.hjw (h : KSetup D Ω Ω' π Pi_b ℓ v_c v'_c τ_l τ_b τ_bot) {u u' : LLBC.Value}
    (hJ : KJump ℓ v_c v'_c τ_l τ_b τ_bot u u') : LayoutWf D u' := by
  rcases hJ with ⟨_, hu'⟩ | hJ
  · subst hu'
    exact h.wf_v'c
  · exact h.hjwB hJ

/-! ## Reads in the new environment -/

/-- The value at a path strictly above the write. -/
theorem KSetup.above (h : KSetup D Ω Ω' π Pi_b ℓ v_c v'_c τ_l τ_b τ_bot) {ρ : LLBC.Path}
    {u₀ u : LLBC.Value} {R : LLBC.PathElems} (h0 : LLBC.EnvRead Ω ρ u₀) (hR : π = ρ ++ R)
    (hne : R ≠ []) (hw : LLBC.Write u₀ R v'_c u) :
    SkelRoot (KRel ℓ v_c v'_c τ_l τ_b τ_bot) u₀ u := by
  have hr : LLBC.Read u₀ R (.cyclicResLoan ℓ τ_l v_c) := EnvRead.split h0 (hR ▸ h.hl)
  rcases (Write.skel hw hr (.jump (Or.inl ⟨rfl, rfl⟩)) :
      KRel ℓ v_c v'_c τ_l τ_b τ_bot u₀ u).cases_root with
    hroot | ⟨hN, _⟩ | (⟨hu₀, _⟩ | ⟨hu₀, _⟩)
  · exact hroot
  · exact (hN : False).elim
  · subst hu₀
    have hρ := h.inv.loanUnique _ _ _ _ ℓ h0 h.hl rfl rfl
    subst hρ
    exact absurd hR.symm (Path.append_ne_self hne)
  · subst hu₀
    obtain ⟨e₁, R₁, hR₁⟩ := List.exists_cons_of_ne_nil hne
    subst hR₁
    obtain ⟨i, hi, _⟩ := read_cons_inv hr
    simp [children] at hi

/-- Classification of the reads of the new environment. -/
theorem KSetup.bw (h : KSetup D Ω Ω' π Pi_b ℓ v_c v'_c τ_l τ_b τ_bot) {ρ : LLBC.Path}
    {u : LLBC.Value} (hr : LLBC.EnvRead Ω' ρ u) :
    (∃ R, ρ = π ++ R ∧ LLBC.Read v'_c R u) ∨
      (¬ π.IsPrefix ρ ∧ ∃ u₀, LLBC.EnvRead Ω ρ u₀ ∧
        SkelRoot (KRel ℓ v_c v'_c τ_l τ_b τ_bot) u₀ u) := by
  rcases EnvWrite.read_new h.w hr with ⟨R, hρ, hR⟩ | ⟨u₀, hu₀, hc⟩
  · exact Or.inl ⟨R, hρ, hR⟩
  · rcases hc with ⟨R, hR, hne, hw'⟩ | ⟨hu, hd⟩
    · exact Or.inr ⟨not_isPrefix_of_strict hR hne, u₀, hu₀, h.above hu₀ hR hne hw'⟩
    · subst hu
      exact Or.inr ⟨hd.1, u, hu₀, .refl rfl⟩

/-- Old reads other than the ended loan and borrow survive, moved by `lF`. -/
theorem KSetup.fw (h : KSetup D Ω Ω' π Pi_b ℓ v_c v'_c τ_l τ_b τ_bot) {ρ : LLBC.Path}
    {u₀ : LLBC.Value} (hr : LLBC.EnvRead Ω ρ u₀) (hnl : u₀ ≠ .cyclicResLoan ℓ τ_l v_c)
    (hnb : u₀ ≠ .cyclicResBorrow ℓ τ_b) :
    ∃ u, LLBC.EnvRead Ω' (lF π ρ) u ∧ SkelRoot (KRel ℓ v_c v'_c τ_l τ_b τ_bot) u₀ u := by
  by_cases hp : π.IsPrefix ρ
  · have hρ := Path.eq_append_of_isPrefix hp
    have hR : LLBC.Read (.cyclicResLoan ℓ τ_l v_c) (ρ.projs.drop π.projs.length) u₀ :=
      EnvRead.split h.hl (hρ ▸ hr)
    rcases read_resLo_inv (c := true) hR with ⟨_, hu⟩ | ⟨R', hR', hv⟩
    · exact absurd hu hnl
    · obtain ⟨u, hu, hroot⟩ := h.vfw hv hnb
      rw [hρ, hR']
      have he : π ++ (LLBC.PathElem.loan :: R') = π ++ [LLBC.PathElem.loan] ++ R' := by
        rw [Path.append_assoc]
        rfl
      rw [he, lF_append]
      exact ⟨u, h.newV.append hu, hroot⟩
  · rw [lF_of_not hp]
    obtain ⟨u, hu, hc⟩ := EnvWrite.read_old h.w hr hp
    rcases hc with ⟨R, hR, hne, hw'⟩ | ⟨hu', _⟩
    · exact ⟨u, hu, h.above hr hR hne hw'⟩
    · subst hu'
      exact ⟨u, hu, .refl rfl⟩

/-- Every new read maps back along `lG` to an old read with root agreement. -/
theorem KSetup.hbwd (h : KSetup D Ω Ω' π Pi_b ℓ v_c v'_c τ_l τ_b τ_bot) (ρ' : LLBC.Path)
    (w' : LLBC.Value) (hr : LLBC.EnvRead Ω' ρ' w') :
    ∃ w, LLBC.EnvRead Ω (lG π ρ') w ∧ Agree D NoNode (KJump ℓ v_c v'_c τ_l τ_b τ_bot) w w' := by
  rcases h.bw hr with ⟨R, hρ, hR⟩ | ⟨hp, u₀, hu₀, hroot⟩
  · subst hρ
    obtain ⟨u₀, hu₀, hag⟩ := h.vbw hR
    rw [lG_append, Path.append_assoc]
    exact ⟨u₀, h.hl.append (.cyclicResLoan rfl rfl hu₀), hag⟩
  · rw [lG_of_not hp]
    exact ⟨u₀, hu₀, Or.inl hroot⟩

theorem KSetup.hinj (_ : KSetup D Ω Ω' π Pi_b ℓ v_c v'_c τ_l τ_b τ_bot) (ρ₁ ρ₂ : LLBC.Path)
    (w₁ w₂ : LLBC.Value) (_ : LLBC.EnvRead Ω' ρ₁ w₁) (_ : LLBC.EnvRead Ω' ρ₂ w₂)
    (he : lG π ρ₁ = lG π ρ₂) : ρ₁ = ρ₂ := by
  have := congrArg (lF π) he
  rwa [lF_lG, lF_lG] at this

/-! ## Environment invariant -/

theorem KSetup.envSkel (h : KSetup D Ω Ω' π Pi_b ℓ v_c v'_c τ_l τ_b τ_bot) :
    EnvSkel NoNode (KJump ℓ v_c v'_c τ_l τ_b τ_bot) Ω Ω' :=
  EnvWrite.skel h.hl h.w (.jump (Or.inl ⟨rfl, rfl⟩))

theorem KSetup.hwf (h : KSetup D Ω Ω' π Pi_b ℓ v_c v'_c τ_l τ_b τ_bot) (b : LLBC.Binder)
    (u' : LLBC.Value) (hm : (b, u') ∈ Ω'.bindings) : LayoutWf D u' := by
  obtain ⟨u, hu, he⟩ := elemsSkel_bindings_bwd h.envSkel hm
  exact he.layoutWf (NoNode.nodeStep D) h.hjl h.hjw (h.inv.layoutWf b u hu)

theorem KSetup.hlinkL (h : KSetup D Ω Ω' π Pi_b ℓ v_c v'_c τ_l τ_b τ_bot) (ρ : LLBC.Path)
    (v_l v'_l : LLBC.Value) (ρ_b : LLBC.Path) (v_b : LLBC.Value) (ℓ' : LLBC.LoanId)
    (_ : LLBC.EnvRead Ω' ρ v'_l) (hex : exclusiveLoan v'_l = some ℓ')
    (hr : LLBC.EnvRead Ω (lG π ρ) v_l)
    (hag : Agree D NoNode (KJump ℓ v_c v'_c τ_l τ_b τ_bot) v_l v'_l)
    (hb : LLBC.EnvRead Ω ρ_b v_b) (hlink : Linked D v_l v_b) :
    ∃ ρ'_b v'_b, LLBC.EnvRead Ω' ρ'_b v'_b ∧ Linked D v'_l v'_b := by
  rcases hag with hroot | ⟨_, hN, _⟩ | ⟨τ, hbot, _⟩
  · obtain ⟨ℓ₁, _, hll, heb⟩ := hlink.ids
    obtain ⟨u, hu, hroot_b⟩ := h.fw hb (fun hx => by subst hx; cases heb)
      (fun hx => by
        subst hx
        cases heb
        exact lG_ne ρ (h.inv.loanUnique _ _ _ _ ℓ hr h.hl hll rfl))
    exact ⟨_, u, hu, Linked.skelRoot (NoNode.nodeStep D) h.hjl hroot hroot_b hlink⟩
  · exact (hN : False).elim
  · subst hbot
    cases hex

theorem KSetup.hlinkB (h : KSetup D Ω Ω' π Pi_b ℓ v_c v'_c τ_l τ_b τ_bot) (ρ : LLBC.Path)
    (v_b v'_b : LLBC.Value) (ρ_l : LLBC.Path) (v_l : LLBC.Value) (ℓ' : LLBC.LoanId)
    (hr' : LLBC.EnvRead Ω' ρ v'_b) (hex : exclusive v'_b = some ℓ')
    (hr : LLBC.EnvRead Ω (lG π ρ) v_b)
    (hag : Agree D NoNode (KJump ℓ v_c v'_c τ_l τ_b τ_bot) v_b v'_b)
    (hl : LLBC.EnvRead Ω ρ_l v_l) (hlink : Linked D v_l v_b) :
    ∃ ρ'_l v'_l, LLBC.EnvRead Ω' ρ'_l v'_l ∧ Linked D v'_l v'_b := by
  rcases hag with hroot | ⟨_, hN, _⟩ | ⟨τ, hbot, _⟩
  · obtain ⟨ℓ₁, hel, _, heb⟩ := hlink.ids
    obtain ⟨u, hu, hroot_l⟩ := h.fw hl
      (fun hx => by
        subst hx
        cases hel
        have hρ := h.inv.exclusiveUnique _ _ _ _ ℓ hr h.oldB heb rfl
        have hρ' : ρ = π ++ Pi_b := by
          have := lF_lG (π := π) ρ
          rw [hρ, show π ++ (LLBC.PathElem.loan :: Pi_b) = π ++ [LLBC.PathElem.loan] ++ Pi_b by
            rw [Path.append_assoc]; rfl, lF_append] at this
          exact this.symm
        subst hρ'
        cases LLBC.EnvRead.deterministic hr' h.newBot
        cases hex)
      (fun hx => by subst hx; cases hel)
    exact ⟨_, u, hu, Linked.skelRoot (NoNode.nodeStep D) h.hjl hroot_l hroot hlink⟩
  · exact (hN : False).elim
  · subst hbot
    cases hex

/-- Reading through a rewritten value: the same path with `loan` inserted at the
    ended loan. -/
theorem KSetup.read_through (h : KSetup D Ω Ω' π Pi_b ℓ v_c v'_c τ_l τ_b τ_bot)
    {x x' w' : LLBC.Value} {Pi : LLBC.PathElems}
    (hs : KRel ℓ v_c v'_c τ_l τ_b τ_bot x x') (hr : LLBC.Read x' Pi w') :
    ∃ Pi' w, LLBC.Read x Pi' w ∧ Agree D NoNode (KJump ℓ v_c v'_c τ_l τ_b τ_bot) w w' ∧
      pathDerefCount Pi' = pathDerefCount Pi := by
  induction Pi generalizing x x' with
  | nil =>
      have hw := read_nil_inv hr
      subst hw
      rcases hs.cases_root with hroot | ⟨hN, _⟩ | (⟨hx, hx'⟩ | ⟨hx, hx'⟩)
      · exact ⟨[], x, .base rfl rfl, Or.inl hroot, rfl⟩
      · exact (hN : False).elim
      · subst x
        subst w'
        obtain ⟨u₀, hu₀, hag⟩ := h.vbw (.base rfl rfl : LLBC.Read v'_c [] v'_c)
        exact ⟨[LLBC.PathElem.loan], u₀, .cyclicResLoan rfl rfl hu₀, hag,
          by simp [pathDerefCount, derefCount]⟩
      · subst x
        subst w'
        exact ⟨[], _, .base rfl rfl, Or.inr (Or.inr ⟨τ_bot, rfl, trivial⟩), rfl⟩
  | cons e Q ih =>
      rcases hs.cases_root with hroot | ⟨hN, _⟩ | (⟨hx, hx'⟩ | ⟨_, hx'⟩)
      · obtain ⟨⟨hlen, hch⟩, hcp⟩ := hroot.childRel (fun _ => .refl rfl)
        obtain ⟨j, hj, hcj, hr'⟩ := read_cons_inv hr
        have hj' : j < (children x).length := hlen ▸ hj
        have hcj' : childPath x j = some e := (hcp j).symm.trans hcj
        obtain ⟨Q', w, hw, hag, hd⟩ := ih (hch j hj') hr'
        refine ⟨e :: Q', w, read_cons hj' hcj' hw, hag, ?_⟩
        rw [pathDerefCount_cons, pathDerefCount_cons, hd]
      · exact (hN : False).elim
      · subst x x'
        obtain ⟨u₀, hu₀, hag⟩ := h.vbw hr
        refine ⟨LLBC.PathElem.loan :: e :: Q, u₀, .cyclicResLoan rfl rfl hu₀, hag, ?_⟩
        rw [pathDerefCount_cons]
        simp [derefCount]
      · subst hx'
        obtain ⟨i, hi, _⟩ := read_cons_inv hr
        simp [children] at hi

theorem KSetup.hdep (h : KSetup D Ω Ω' π Pi_b ℓ v_c v'_c τ_l τ_b τ_bot) (ℓ₁ ℓ₂ : LLBC.LoanId)
    (k : Nat) (hd : BorrowDep Ω' ℓ₁ ℓ₂ k) : BorrowDep Ω ℓ₁ ℓ₂ k := by
  induction hd with
  | borrow hread hcur hpath hexcl hk =>
      obtain ⟨v_b, hv_b, hag⟩ := h.hbwd _ _ hread
      obtain ⟨x, hcur', hx⟩ := hag.current hcur
      obtain ⟨Pi', w, hw, hag', hd⟩ := h.read_through hx hpath
      exact .borrow hv_b hcur' hw (hag'.exclusive hexcl) (by rw [hk, hd])
  | loan hread hcur hpath hexcl hk =>
      obtain ⟨v_b, hv_b, hag⟩ := h.hbwd _ _ hread
      obtain ⟨x, hcur', hx⟩ := hag.current hcur
      obtain ⟨Pi', w, hw, hag', hd⟩ := h.read_through hx hpath
      exact .loan hv_b hcur' hw (hag'.exclusiveLoan hexcl) (by rw [hk, hd])
  | trans _ _ hn ih₁ ih₂ => exact .trans ih₁ ih₂ hn

theorem KSetup.envInv (h : KSetup D Ω Ω' π Pi_b ℓ v_c v'_c τ_l τ_b τ_bot) : EnvInv D Ω' :=
  EnvInv.corr (Agree.ops (NoNode.nodeStep D) h.hjl) (lG π) h.inv h.hwf h.hbwd h.hinj
    h.hlinkL h.hlinkB h.hdep

/-! ## The relation -/

/-- No new value is a cyclic reserved borrow of `ℓ`. -/
def KSide (ℓ : LLBC.LoanId) (u : LLBC.Value) : Prop := ∀ τ, u ≠ .cyclicResBorrow ℓ τ

theorem KSetup.hside (h : KSetup D Ω Ω' π Pi_b ℓ v_c v'_c τ_l τ_b τ_bot) (ρ : LLBC.Path)
    (u : LLBC.Value) (hr : LLBC.EnvRead Ω' ρ u) : KSide ℓ u := by
  intro τ hu
  subst hu
  obtain ⟨w, hw, hag⟩ := h.hbwd ρ _ hr
  have hρ := h.inv.exclusiveUnique _ _ _ _ ℓ hw h.oldB (hag.exclusive rfl) rfl
  have hρ' : ρ = π ++ Pi_b := by
    have := lF_lG (π := π) ρ
    rw [hρ, show π ++ (LLBC.PathElem.loan :: Pi_b) = π ++ [LLBC.PathElem.loan] ++ Pi_b by
      rw [Path.append_assoc]; rfl, lF_append] at this
    exact this.symm
  subst hρ'
  cases LLBC.EnvRead.deterministic hr h.newBot

theorem KSetup.relNode (h : KSetup D Ω Ω' π Pi_b ℓ v_c v'_c τ_l τ_b τ_bot) {H : Heap}
    {σ : IdSubst} {n : Nat} {π_l : Path} {v_l : Value} {X X' : LLBC.Value}
    (hst : Step NoNode (KJump ℓ v_c v'_c τ_l τ_b τ_bot) X X') (_ : SideDeep (KSide ℓ) X')
    (hf : RelF (SkelM D H Ω' σ NoNode (KJump ℓ v_c v'_c τ_l τ_b τ_bot) (KSide ℓ))
      (SkelMS D H Ω' σ NoNode (KJump ℓ v_c v'_c τ_l τ_b τ_bot) (KSide ℓ)) D H Ω σ n π_l v_l X) :
    Rel D H Ω' σ n π_l v_l X' := by
  rcases hst with ⟨hN, _⟩ | (⟨hX, hX'⟩ | ⟨hX, hX'⟩)
  · exact (hN : False).elim
  · subst hX hX'
    cases hf with
    | zero hm => exact .zero hm
    | cyclicResLoan hm hr _ hM _ =>
        cases hr
        subst hm
        exact hM _ h.hvv (SideDeep.ofEnv h.hside h.newV)
    | literal _ _ hr | fnPtr _ _ hr | tuple _ _ hr | adt _ _ hr | bottom _ hr | mutLoan _ hr
    | mutBorrow _ _ hr | shrBorrow _ _ hr | resLoan _ hr | resBorrow _ _ hr
    | cyclicMutLoan _ hr | cyclicMutBorrow _ hr | shrLoan _ hr
    | cyclicResBorrow _ _ hr | box _ _ hr =>
        cases hr
  · subst hX hX'
    cases hf with
    | zero hm => exact .zero hm
    | cyclicResBorrow hm _ hr _ _ _ _ _ hc =>
        cases hr
        obtain ⟨τ₁, τ₂, h₁, h₂, hcomp⟩ := hc
        have hl : LLBC.Value.layout D (.cyclicResBorrow ℓ τ_b) = some τ_bot := h.lay
        rw [hl] at h₂
        cases h₂
        exact .bottom hm rfl ⟨τ₁, h₁, hcomp⟩ ⟨τ₁, τ_bot, h₁, by simp [LLBC.Value.layout], hcomp⟩
    | literal _ _ hr | fnPtr _ _ hr | tuple _ _ hr | adt _ _ hr | bottom _ hr | mutLoan _ hr
    | mutBorrow _ _ hr | shrBorrow _ _ hr | resLoan _ hr | resBorrow _ _ hr
    | cyclicMutLoan _ hr | cyclicMutBorrow _ hr | shrLoan _ hr
    | cyclicResLoan _ hr | box _ _ hr =>
        cases hr

theorem KSetup.rel (h : KSetup D Ω Ω' π Pi_b ℓ v_c v'_c τ_l τ_b τ_bot) {H : Heap}
    {σ : IdSubst} {n : Nat} {π_l : Path} {v_l : Value} {X : LLBC.Value}
    (hr : Rel D H Ω σ n π_l v_l X) :
    SkelM D H Ω' σ NoNode (KJump ℓ v_c v'_c τ_l τ_b τ_bot) (KSide ℓ) n π_l v_l X := by
  have hR : ∀ u, KRel ℓ v_c v'_c τ_l τ_b τ_bot u u := fun _ => .refl rfl
  refine Rel.corr (NoNode.nodeStep D) h.hjl h.hside ?_ ?_ ?_ ?_ ?_
    (fun hst hnd hf => h.relNode hst hnd hf) hr
  · intro ρ ℓ' u τ hb _
    obtain ⟨w', hw', hroot⟩ := h.fw hb (fun hx => by cases hx) (fun hx => by cases hx)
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
  · intro ρ ℓ' u τ_f τ hl hs
    have hne : ℓ' ≠ ℓ := fun he => hs τ (by rw [he])
    obtain ⟨w', hw', hroot⟩ := h.fw hl (fun hx => by cases hx; exact hne rfl)
      (fun hx => by cases hx)
    obtain ⟨u', hu', hs'⟩ := hroot.cyclicResLoan_fwd hR
    subst hu'
    exact ⟨_, u', hw', hs'⟩
  · intro ρ' ℓ' u' hl
    obtain ⟨w, hw, hag⟩ := h.hbwd ρ' _ hl
    obtain ⟨u, hu, hs'⟩ := hag.shrLoan
    subst hu
    exact ⟨_, u, hw, hs'⟩

theorem KSetup.envRel (h : KSetup D Ω Ω' π Pi_b ℓ v_c v'_c τ_l τ_b τ_bot) {H : Heap}
    {σ : IdSubst} {m : Nat} {Ω_l : Env} (hrel : EnvRel D H Ω σ m Ω_l Ω) :
    EnvRel D H Ω' σ m Ω_l Ω' :=
  EnvRel.skel (fun hr => h.rel hr) hrel Ω' h.envSkel
    (fun i _ hv Q w hQ => h.hside ⟨i, Q⟩ w (.base hv hQ))

/-! ## Storage separation -/

variable {Ω_l : Env} {σ : IdSubst}

theorem KSetup.locSnoc (h : KSetup D Ω Ω' π Pi_b ℓ v_c v'_c τ_l τ_b τ_bot) {ρ : LLBC.Path}
    {e : LLBC.PathElem} {q : Path} (hq : Loc Ω_l Ω σ (lG π ρ ++ [e]) q) :
    Loc Ω_l Ω σ (lG π (ρ ++ [e])) q := by
  rcases reloc_snoc π (π ++ [LLBC.PathElem.loan]) ρ e with he | he
  · rw [show lG π (ρ ++ [e]) = lG π ρ ++ [e] from he]
    exact hq
  · have hp : ¬ π.IsPrefix ρ := by
      rw [← he]
      exact not_snoc_isPrefix ρ e
    rw [lG_of_not hp, he] at hq
    rw [he, lG_self]
    exact .transparentLoan hq h.hl (Or.inr (Or.inr ⟨_, _, _, rfl⟩)) rfl

theorem KSetup.hloc (h : KSetup D Ω Ω' π Pi_b ℓ v_c v'_c τ_l τ_b τ_bot) (ρ' : LLBC.Path)
    (q : Path) (hloc : Loc Ω_l Ω' σ ρ' q) : Loc Ω_l Ω σ (lG π ρ') q := by
  induction hloc with
  | @binder ρ q x id_block i hm hρ hπ =>
      subst hρ
      have hold : Loc Ω_l Ω σ ⟨i, []⟩ q := .binder (hm.skel_bwd h.envSkel) rfl hπ
      by_cases hp : π.IsPrefix ⟨i, []⟩
      · have hπi : π = ⟨i, []⟩ := by
          obtain ⟨j, P⟩ := π
          obtain ⟨hpos, R, hR⟩ := hp
          simp only at hpos hR
          subst hpos
          rw [List.append_eq_nil_iff] at hR
          rw [hR.1]
        rw [← hπi, lG_self]
        rw [← hπi] at hold
        exact .transparentLoan hold h.hl (Or.inr (Or.inr ⟨_, _, _, rfl⟩)) rfl
      · rw [lG_of_not hp]
        exact hold
  | loan hread hloan hσ' =>
      obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hread
      exact .loan hw (hag.loan hloan) hσ'
  | mutBorrow hread hσ' hρ =>
      subst hρ
      obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hread
      obtain ⟨x, hx, _⟩ := hag.mutBorrow
      subst hx
      exact h.locSnoc (.mutBorrow hw hσ' rfl)
  | cyclicMutBorrow hread hσ' hρ =>
      subst hρ
      obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hread
      obtain ⟨x, hx, _⟩ := hag.cyclicMutBorrow
      subst hx
      exact h.locSnoc (.cyclicMutBorrow hw hσ' rfl)
  | box hread hσ' hρ hπ =>
      subst hρ
      obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hread
      obtain ⟨x, hx, _⟩ := hag.box
      subst hx
      exact h.locSnoc (.box hw hσ' rfl hπ)
  | field _ hread hf hρ hπ ih =>
      subst hρ hπ
      obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hread
      exact h.locSnoc (.field ih hw (hag.hasField hf) rfl rfl)
  | transparentLoan _ hread ht hρ ih =>
      subst hρ
      obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hread
      exact h.locSnoc (.transparentLoan ih hw (hag.transparentLoan ht) rfl)

theorem KSetup.inPlaceFwd (h : KSetup D Ω Ω' π Pi_b ℓ v_c v'_c τ_l τ_b τ_bot) {a b : LLBC.Path}
    {Pi : PathElems} (hin : InPlace Ω a Pi b) : InPlace Ω' (lF π a) Pi (lF π b) := by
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
      rw [lF_snoc (Or.inl (by simp))] at ih
      exact .field hu' (hroot.hasField_fwd hf) ih hPi
  | @transparentLoan a b Pi u hread ht _ ih =>
      by_cases hu : u = .cyclicResLoan ℓ τ_l v_c
      · subst hu
        have ha := h.inv.loanUnique _ _ _ _ ℓ hread h.hl rfl rfl
        subst ha
        rw [lF_self'] at ih
        rw [lF_self]
        exact ih
      · obtain ⟨u', hu', hroot⟩ := h.fw hread hu (fun he => by
          subst he
          exact not_transparentLoan_of (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
            (fun _ _ _ h => by cases h) ht)
        have hne : a ≠ π := by
          intro he
          subst he
          exact hu (LLBC.EnvRead.deterministic hread h.hl)
        rw [lF_snoc (Or.inr hne)] at ih
        exact .transparentLoan hu' (hroot.transparentLoan_fwd ht) ih
  | @mutLoan a ρ_b b Pi ℓ' τ w hloan hborrow _ ih =>
      obtain ⟨u₁, hu₁, hroot₁⟩ := h.fw hloan (fun hx => by cases hx) (fun hx => by cases hx)
      obtain ⟨u₂, hu₂, hroot₂⟩ := h.fw hborrow (fun hx => by cases hx) (fun hx => by cases hx)
      have hu₁' := hroot₁.leaf_fwd rfl
      subst hu₁'
      obtain ⟨w', hw', _⟩ :=
        hroot₂.mutBorrow_fwd (fun _ => (.refl rfl : KRel ℓ v_c v'_c τ_l τ_b τ_bot _ _))
      subst hw'
      rw [lF_snoc (Or.inl (by simp))] at ih
      exact .mutLoan hu₁ hu₂ ih
  | @cyclicMutLoan a ρ_b b Pi ℓ' τ τ_b' w hloan hborrow _ ih =>
      obtain ⟨u₁, hu₁, hroot₁⟩ := h.fw hloan (fun hx => by cases hx) (fun hx => by cases hx)
      obtain ⟨u₂, hu₂, hroot₂⟩ := h.fw hborrow (fun hx => by cases hx) (fun hx => by cases hx)
      have hu₁' := hroot₁.leaf_fwd rfl
      subst hu₁'
      obtain ⟨w', hw', _⟩ :=
        hroot₂.cyclicMutBorrow_fwd (fun _ => (.refl rfl : KRel ℓ v_c v'_c τ_l τ_b τ_bot _ _))
      subst hw'
      rw [lF_snoc (Or.inl (by simp))] at ih
      exact .cyclicMutLoan hu₁ hu₂ ih

theorem KSetup.separated (h : KSetup D Ω Ω' π Pi_b ℓ v_c v'_c τ_l τ_b τ_bot)
    (hsep : Separated Ω_l Ω σ) : Separated Ω_l Ω' σ :=
  Separated.corr (Agree.ops (NoNode.nodeStep D) h.hjl) (lG π) hsep h.hbwd
    (fun ρ' q hl => h.hloc ρ' q hl)
    (fun ρ₁ ρ₂ Pi _ _ _ _ hin => by
      have := h.inPlaceFwd hin
      rwa [lF_lG, lF_lG] at this)

/-! ## The reorganization -/

/-- `Reorg-CyclicReservedBorrow-End` preserves the simulation invariant. -/
theorem sim_crbEnd {S : State} (hl : LLBC.EnvRead Ω π (.cyclicResLoan ℓ τ_l v_c))
    (hrb : LLBC.Read v_c Pi_b (.cyclicResBorrow ℓ τ_b))
    (hlay : (LLBC.Value.cyclicResBorrow ℓ τ_b).HasLayout D τ_bot)
    (hwi : LLBC.Write v_c Pi_b (.bot τ_bot) v'_c) (hw : LLBC.EnvWrite Ω π v'_c Ω')
    (hinv : EnvInv D Ω ∧ S.Closed ∧ ∃ σ : IdSubst, Separated S.env Ω σ ∧
      ∀ n, EnvRel D S.heap Ω σ n S.env Ω) :
    EnvInv D Ω' ∧ S.Closed ∧ ∃ σ : IdSubst, Separated S.env Ω' σ ∧
      ∀ n, EnvRel D S.heap Ω' σ n S.env Ω' := by
  obtain ⟨henv, hclosed, σ, hsep, hrel⟩ := hinv
  have h : KSetup D Ω Ω' π Pi_b ℓ v_c v'_c τ_l τ_b τ_bot := ⟨henv, hl, hrb, hlay, hwi, hw⟩
  exact ⟨h.envInv, hclosed, σ, h.separated hsep, fun n => h.envRel (hrel n)⟩

end BorrowCheck.PL.Sim

end
