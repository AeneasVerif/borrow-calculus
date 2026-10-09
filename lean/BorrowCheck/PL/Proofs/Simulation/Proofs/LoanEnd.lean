module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.MBCyc

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Ending a shared loan (`Reorg-SharedLoan`)

`SL ℓ v` at `π` becomes `v`. Old and new values are related by
`Skel NoNode (LJump ℓ v)`; the content moves from `π ++ [loan]` to `π` (`lF`),
and back along `lG`. Shared borrows of `ℓ` dangle afterwards. -/

/-- The jump step of the rule. -/
def LJump (ℓ : LLBC.LoanId) (v : LLBC.Value) (u u' : LLBC.Value) : Prop :=
  u = .shrLoan ℓ v ∧ u' = v

/-- The relation of the rule. -/
abbrev LRel (ℓ : LLBC.LoanId) (v : LLBC.Value) : LLBC.Value → LLBC.Value → Prop :=
  Skel NoNode (LJump ℓ v)

/-- The premises of the rule together with the old invariant. -/
structure LSetup (D : BC.DeclCtx) (Ω Ω' : LLBC.Env) (π : LLBC.Path) (ℓ : LLBC.LoanId)
    (v : LLBC.Value) : Prop where
  inv : EnvInv D Ω
  hl : LLBC.EnvRead Ω π (.shrLoan ℓ v)
  w : LLBC.EnvWrite Ω π v Ω'

/-- New path ↦ old path. -/
noncomputable abbrev lG (π : LLBC.Path) : LLBC.Path → LLBC.Path :=
  reloc π (π ++ [LLBC.PathElem.loan])

/-- Old path ↦ new path. -/
noncomputable abbrev lF (π : LLBC.Path) : LLBC.Path → LLBC.Path :=
  reloc (π ++ [LLBC.PathElem.loan]) π

variable {D : BC.DeclCtx} {Ω Ω' : LLBC.Env} {π : LLBC.Path} {ℓ : LLBC.LoanId} {v : LLBC.Value}

/-! ## Paths -/

theorem lG_append (R : LLBC.PathElems) : lG π (π ++ R) = π ++ [LLBC.PathElem.loan] ++ R :=
  reloc_append _ _ R

theorem lG_self : lG π π = π ++ [LLBC.PathElem.loan] := reloc_self _ _

theorem lG_of_not {ρ : LLBC.Path} (h : ¬ π.IsPrefix ρ) : lG π ρ = ρ := reloc_of_not h

theorem lF_append (R : LLBC.PathElems) : lF π (π ++ [LLBC.PathElem.loan] ++ R) = π ++ R :=
  reloc_append _ _ R

theorem lF_self' : lF π (π ++ [LLBC.PathElem.loan]) = π := reloc_self _ _

theorem lF_of_not {ρ : LLBC.Path} (h : ¬ π.IsPrefix ρ) : lF π ρ = ρ :=
  reloc_of_not (fun hp => h (Path.isPrefix_of_append hp))

theorem lF_self : lF π π = π := reloc_of_not (not_snoc_isPrefix π _)

theorem lF_lG (ρ : LLBC.Path) : lF π (lG π ρ) = ρ := by
  apply reloc_inv
  by_cases hp : π.IsPrefix ρ
  · exact Or.inl hp
  · exact Or.inr (fun hp' => hp (Path.isPrefix_of_append hp'))

theorem lG_ne (ρ : LLBC.Path) : lG π ρ ≠ π := by
  by_cases hp : π.IsPrefix ρ
  · rw [Path.eq_append_of_isPrefix hp, lG_append, Path.append_assoc]
    exact Path.append_ne_self (by simp)
  · rw [lG_of_not hp]
    intro he
    subst he
    exact hp ⟨rfl, List.prefix_refl _⟩

theorem lF_snoc {ρ : LLBC.Path} {e : LLBC.PathElem} (h : e ≠ .loan ∨ ρ ≠ π) :
    lF π (ρ ++ [e]) = lF π ρ ++ [e] :=
  reloc_snoc_ne rfl h

/-! ## Basic facts -/

theorem read_shrLoan_inv' {R : LLBC.PathElems} {u : LLBC.Value}
    (h : LLBC.Read (.shrLoan ℓ v) R u) :
    (R = [] ∧ u = .shrLoan ℓ v) ∨ ∃ R', R = LLBC.PathElem.loan :: R' ∧ LLBC.Read v R' u := by
  cases R with
  | nil => exact Or.inl ⟨rfl, read_nil_inv h⟩
  | cons e R' =>
      obtain ⟨i, hi, hc, hr⟩ := read_cons_inv h
      simp only [children, List.length_singleton, Nat.lt_one_iff] at hi hr
      subst hi
      simp only [childPath, Option.some.injEq] at hc
      subst hc
      exact Or.inr ⟨R', rfl, hr⟩

theorem LSetup.newV (h : LSetup D Ω Ω' π ℓ v) : LLBC.EnvRead Ω' π v := EnvWrite.read_self h.w

theorem LSetup.hjl (_ : LSetup D Ω Ω' π ℓ v) {u u' : LLBC.Value} (hJ : LJump ℓ v u u') :
    LayRel D u u' := by
  obtain ⟨hu, hu'⟩ := hJ
  subst hu hu'
  intro τ hτ
  have hτ' : u'.layout D = some τ := by simpa [LLBC.Value.layout] using hτ
  exact ⟨τ, hτ', .refl rfl⟩

theorem LSetup.hjw (h : LSetup D Ω Ω' π ℓ v) {u u' : LLBC.Value} (hJ : LJump ℓ v u u') :
    LayoutWf D u' := by
  obtain ⟨_, hu'⟩ := hJ
  subst hu'
  exact (h.inv.layoutWf_read h.hl).read (.shrLoan rfl rfl (.base rfl rfl))

/-- The value at a path strictly above the write. -/
theorem LSetup.above (h : LSetup D Ω Ω' π ℓ v) {ρ : LLBC.Path} {u₀ u : LLBC.Value}
    {R : LLBC.PathElems} (h0 : LLBC.EnvRead Ω ρ u₀) (hR : π = ρ ++ R) (hne : R ≠ [])
    (hw : LLBC.Write u₀ R v u) : SkelRoot (LRel ℓ v) u₀ u := by
  have hr : LLBC.Read u₀ R (.shrLoan ℓ v) := EnvRead.split h0 (hR ▸ h.hl)
  rcases (Write.skel hw hr (.jump ⟨rfl, rfl⟩) : LRel ℓ v u₀ u).cases_root with
    hroot | ⟨hN, _⟩ | ⟨hu₀, _⟩
  · exact hroot
  · exact (hN : False).elim
  · subst hu₀
    have hρ := h.inv.loanUnique _ _ _ _ ℓ h0 h.hl rfl rfl
    subst hρ
    exact absurd hR.symm (Path.append_ne_self hne)

/-- Classification of the reads of the new environment. -/
theorem LSetup.bw (h : LSetup D Ω Ω' π ℓ v) {ρ : LLBC.Path} {u : LLBC.Value}
    (hr : LLBC.EnvRead Ω' ρ u) :
    (∃ R, ρ = π ++ R ∧ LLBC.Read v R u) ∨
      (¬ π.IsPrefix ρ ∧ ∃ u₀, LLBC.EnvRead Ω ρ u₀ ∧ SkelRoot (LRel ℓ v) u₀ u) := by
  rcases EnvWrite.read_new h.w hr with ⟨R, hρ, hR⟩ | ⟨u₀, hu₀, hc⟩
  · exact Or.inl ⟨R, hρ, hR⟩
  · rcases hc with ⟨R, hR, hne, hw'⟩ | ⟨hu, hd⟩
    · exact Or.inr ⟨not_isPrefix_of_strict hR hne, u₀, hu₀, h.above hu₀ hR hne hw'⟩
    · subst hu
      exact Or.inr ⟨hd.1, u, hu₀, .refl rfl⟩

/-- Old reads other than the ended loan survive, moved by `lF`. -/
theorem LSetup.fw (h : LSetup D Ω Ω' π ℓ v) {ρ : LLBC.Path} {u₀ : LLBC.Value}
    (hr : LLBC.EnvRead Ω ρ u₀) (hnl : u₀ ≠ .shrLoan ℓ v) :
    ∃ u, LLBC.EnvRead Ω' (lF π ρ) u ∧ SkelRoot (LRel ℓ v) u₀ u := by
  by_cases hp : π.IsPrefix ρ
  · have hρ := Path.eq_append_of_isPrefix hp
    have hR : LLBC.Read (.shrLoan ℓ v) (ρ.projs.drop π.projs.length) u₀ :=
      EnvRead.split h.hl (hρ ▸ hr)
    rcases read_shrLoan_inv' hR with ⟨_, hu⟩ | ⟨R', hR', hv⟩
    · exact absurd hu hnl
    · rw [hρ, hR']
      have he : π ++ (LLBC.PathElem.loan :: R') = π ++ [LLBC.PathElem.loan] ++ R' := by
        rw [Path.append_assoc]
        rfl
      rw [he, lF_append]
      exact ⟨u₀, h.newV.append hv, .refl rfl⟩
  · rw [lF_of_not hp]
    obtain ⟨u, hu, hc⟩ := EnvWrite.read_old h.w hr hp
    rcases hc with ⟨R, hR, hne, hw'⟩ | ⟨hu', _⟩
    · exact ⟨u, hu, h.above hr hR hne hw'⟩
    · subst hu'
      exact ⟨u, hu, .refl rfl⟩

/-- Every new read maps back along `lG` to an old read with root agreement. -/
theorem LSetup.hbwd (h : LSetup D Ω Ω' π ℓ v) (ρ' : LLBC.Path) (w' : LLBC.Value)
    (hr : LLBC.EnvRead Ω' ρ' w') :
    ∃ w, LLBC.EnvRead Ω (lG π ρ') w ∧ Agree D NoNode (LJump ℓ v) w w' := by
  rcases h.bw hr with ⟨R, hρ, hR⟩ | ⟨hp, u₀, hu₀, hroot⟩
  · subst hρ
    rw [lG_append, Path.append_assoc]
    exact ⟨w', h.hl.append (.shrLoan rfl rfl hR), Or.inl (.refl rfl)⟩
  · rw [lG_of_not hp]
    exact ⟨u₀, hu₀, Or.inl hroot⟩

theorem LSetup.hinj (_ : LSetup D Ω Ω' π ℓ v) (ρ₁ ρ₂ : LLBC.Path) (w₁ w₂ : LLBC.Value)
    (_ : LLBC.EnvRead Ω' ρ₁ w₁) (_ : LLBC.EnvRead Ω' ρ₂ w₂) (he : lG π ρ₁ = lG π ρ₂) :
    ρ₁ = ρ₂ := by
  have := congrArg (lF π) he
  rwa [lF_lG, lF_lG] at this

/-! ## Environment invariant -/

theorem LSetup.envSkel (h : LSetup D Ω Ω' π ℓ v) : EnvSkel NoNode (LJump ℓ v) Ω Ω' :=
  EnvWrite.skel h.hl h.w (.jump ⟨rfl, rfl⟩)

theorem LSetup.hwf (h : LSetup D Ω Ω' π ℓ v) (b : LLBC.Binder) (u' : LLBC.Value)
    (hm : (b, u') ∈ Ω'.bindings) : LayoutWf D u' := by
  obtain ⟨u, hu, he⟩ := elemsSkel_bindings_bwd h.envSkel hm
  exact he.layoutWf (NoNode.nodeStep D) h.hjl h.hjw (h.inv.layoutWf b u hu)

theorem LSetup.hlinkL (h : LSetup D Ω Ω' π ℓ v) (ρ : LLBC.Path)
    (v_l v'_l : LLBC.Value) (ρ_b : LLBC.Path) (v_b : LLBC.Value) (ℓ' : LLBC.LoanId)
    (_ : LLBC.EnvRead Ω' ρ v'_l) (hex : exclusiveLoan v'_l = some ℓ')
    (_ : LLBC.EnvRead Ω (lG π ρ) v_l) (hag : Agree D NoNode (LJump ℓ v) v_l v'_l)
    (hb : LLBC.EnvRead Ω ρ_b v_b) (hlink : Linked D v_l v_b) :
    ∃ ρ'_b v'_b, LLBC.EnvRead Ω' ρ'_b v'_b ∧ Linked D v'_l v'_b := by
  rcases hag with hroot | ⟨_, hN, _⟩ | ⟨τ, hbot, _⟩
  · obtain ⟨ℓ₁, _, _, heb⟩ := hlink.ids
    obtain ⟨u, hu, hroot_b⟩ := h.fw hb (fun hx => by subst hx; cases heb)
    exact ⟨_, u, hu, Linked.skelRoot (NoNode.nodeStep D) h.hjl hroot hroot_b hlink⟩
  · exact (hN : False).elim
  · subst hbot
    cases hex

theorem LSetup.hlinkB (h : LSetup D Ω Ω' π ℓ v) (ρ : LLBC.Path)
    (v_b v'_b : LLBC.Value) (ρ_l : LLBC.Path) (v_l : LLBC.Value) (ℓ' : LLBC.LoanId)
    (_ : LLBC.EnvRead Ω' ρ v'_b) (hex : exclusive v'_b = some ℓ')
    (_ : LLBC.EnvRead Ω (lG π ρ) v_b) (hag : Agree D NoNode (LJump ℓ v) v_b v'_b)
    (hl : LLBC.EnvRead Ω ρ_l v_l) (hlink : Linked D v_l v_b) :
    ∃ ρ'_l v'_l, LLBC.EnvRead Ω' ρ'_l v'_l ∧ Linked D v'_l v'_b := by
  rcases hag with hroot | ⟨_, hN, _⟩ | ⟨τ, hbot, _⟩
  · obtain ⟨ℓ₁, hel, _, _⟩ := hlink.ids
    obtain ⟨u, hu, hroot_l⟩ := h.fw hl (fun hx => by subst hx; cases hel)
    exact ⟨_, u, hu, Linked.skelRoot (NoNode.nodeStep D) h.hjl hroot_l hroot hlink⟩
  · exact (hN : False).elim
  · subst hbot
    cases hex

/-- Reading through a rewritten value: the same path with `loan` inserted at the
    ended loan. -/
theorem LSetup.read_through {x x' w' : LLBC.Value} {Pi : LLBC.PathElems}
    (hs : LRel ℓ v x x') (hr : LLBC.Read x' Pi w') :
    ∃ Pi' w, LLBC.Read x Pi' w ∧ Agree D NoNode (LJump ℓ v) w w' ∧
      pathDerefCount Pi' = pathDerefCount Pi := by
  induction Pi generalizing x x' with
  | nil =>
      have hw := read_nil_inv hr
      subst hw
      rcases hs.cases_root with hroot | ⟨hN, _⟩ | ⟨hx, hx'⟩
      · exact ⟨[], x, .base rfl rfl, Or.inl hroot, rfl⟩
      · exact (hN : False).elim
      · subst x
        subst w'
        exact ⟨[LLBC.PathElem.loan], v, .shrLoan rfl rfl (.base rfl rfl), Or.inl (.refl rfl),
          by simp [pathDerefCount, derefCount]⟩
  | cons e Q ih =>
      rcases hs.cases_root with hroot | ⟨hN, _⟩ | ⟨hx, hx'⟩
      · obtain ⟨⟨hlen, hch⟩, hcp⟩ := hroot.childRel (fun _ => .refl rfl)
        obtain ⟨j, hj, hcj, hr'⟩ := read_cons_inv hr
        have hj' : j < (children x).length := hlen ▸ hj
        have hcj' : childPath x j = some e := (hcp j).symm.trans hcj
        obtain ⟨Q', w, hw, hag, hd⟩ := ih (hch j hj') hr'
        refine ⟨e :: Q', w, read_cons hj' hcj' hw, hag, ?_⟩
        rw [pathDerefCount_cons, pathDerefCount_cons, hd]
      · exact (hN : False).elim
      · subst x x'
        refine ⟨LLBC.PathElem.loan :: e :: Q, w', .shrLoan rfl rfl hr, Or.inl (.refl rfl), ?_⟩
        rw [pathDerefCount_cons]
        simp [derefCount]

theorem LSetup.hdep (h : LSetup D Ω Ω' π ℓ v) (ℓ₁ ℓ₂ : LLBC.LoanId) (k : Nat)
    (hd : BorrowDep Ω' ℓ₁ ℓ₂ k) : BorrowDep Ω ℓ₁ ℓ₂ k := by
  induction hd with
  | borrow hread hcur hpath hexcl hk =>
      obtain ⟨v_b, hv_b, hag⟩ := h.hbwd _ _ hread
      obtain ⟨x, hcur', hx⟩ := hag.current hcur
      obtain ⟨Pi', w, hw, hag', hd⟩ := LSetup.read_through (D := D) hx hpath
      exact .borrow hv_b hcur' hw (hag'.exclusive hexcl) (by rw [hk, hd])
  | loan hread hcur hpath hexcl hk =>
      obtain ⟨v_b, hv_b, hag⟩ := h.hbwd _ _ hread
      obtain ⟨x, hcur', hx⟩ := hag.current hcur
      obtain ⟨Pi', w, hw, hag', hd⟩ := LSetup.read_through (D := D) hx hpath
      exact .loan hv_b hcur' hw (hag'.exclusiveLoan hexcl) (by rw [hk, hd])
  | trans _ _ hn ih₁ ih₂ => exact .trans ih₁ ih₂ hn

theorem LSetup.envInv (h : LSetup D Ω Ω' π ℓ v) : EnvInv D Ω' :=
  EnvInv.corr (Agree.ops (NoNode.nodeStep D) h.hjl) (lG π) h.inv h.hwf h.hbwd h.hinj
    h.hlinkL h.hlinkB h.hdep

/-! ## The relation -/

/-- No side condition is needed. -/
def LSide (_ : LLBC.Value) : Prop := True

theorem LSetup.relNode (_ : LSetup D Ω Ω' π ℓ v) {H : Heap} {σ : IdSubst} {n : Nat}
    {π_l : Path} {v_l : Value} {X X' : LLBC.Value}
    (hst : Step NoNode (LJump ℓ v) X X') (_ : SideDeep LSide X')
    (hf : RelF (SkelM D H Ω' σ NoNode (LJump ℓ v) LSide)
      (SkelMS D H Ω' σ NoNode (LJump ℓ v) LSide) D H Ω σ n π_l v_l X) :
    Rel D H Ω' σ n π_l v_l X' := by
  rcases hst with ⟨hN, _⟩ | ⟨hX, hX'⟩
  · exact (hN : False).elim
  · subst hX hX'
    cases hf with
    | zero hm => exact .zero hm
    | shrLoan hm hr _ hM _ =>
        cases hr
        subst hm
        exact hM _ (.refl rfl) (fun _ _ _ => trivial)
    | literal _ _ hr | fnPtr _ _ hr | tuple _ _ hr | adt _ _ hr | bottom _ hr | mutLoan _ hr
    | mutBorrow _ _ hr | shrBorrow _ _ hr | resLoan _ hr | resBorrow _ _ hr
    | cyclicMutLoan _ hr | cyclicMutBorrow _ hr | cyclicResLoan _ hr
    | cyclicResBorrow _ _ hr | box _ _ hr =>
        cases hr

theorem LSetup.rel (h : LSetup D Ω Ω' π ℓ v) {H : Heap} {σ : IdSubst} {n : Nat}
    {π_l : Path} {v_l : Value} {X : LLBC.Value} (hr : Rel D H Ω σ n π_l v_l X) :
    SkelM D H Ω' σ NoNode (LJump ℓ v) LSide n π_l v_l X := by
  have hR : ∀ u, LRel ℓ v u u := fun _ => .refl rfl
  refine Rel.corr (NoNode.nodeStep D) h.hjl (fun _ _ _ => trivial) ?_ ?_ ?_ ?_ ?_
    (fun hst hnd hf => h.relNode hst hnd hf) hr
  · intro ρ ℓ' u τ hb _
    obtain ⟨w', hw', hroot⟩ := h.fw hb (fun hx => by cases hx)
    obtain ⟨u', hu', hs'⟩ := hroot.mutBorrow_fwd hR
    subst hu'
    exact ⟨_, u', hw', hs'⟩
  · intro ρ ℓ' u τ_b' τ hb _
    obtain ⟨w', hw', hroot⟩ := h.fw hb (fun hx => by cases hx)
    obtain ⟨u', hu', hs'⟩ := hroot.cyclicMutBorrow_fwd hR
    subst hu'
    exact ⟨_, u', hw', hs'⟩
  · intro ρ ℓ' u τ_f τ hl _
    obtain ⟨w', hw', hroot⟩ := h.fw hl (fun hx => by cases hx)
    obtain ⟨u', hu', hs'⟩ := hroot.resLoan_fwd hR
    subst hu'
    exact ⟨_, u', hw', hs'⟩
  · intro ρ ℓ' u τ_f τ hl _
    obtain ⟨w', hw', hroot⟩ := h.fw hl (fun hx => by cases hx)
    obtain ⟨u', hu', hs'⟩ := hroot.cyclicResLoan_fwd hR
    subst hu'
    exact ⟨_, u', hw', hs'⟩
  · intro ρ' ℓ' u' hl
    obtain ⟨w, hw, hag⟩ := h.hbwd ρ' _ hl
    obtain ⟨u, hu, hs'⟩ := hag.shrLoan
    subst hu
    exact ⟨_, u, hw, hs'⟩

theorem LSetup.envRel (h : LSetup D Ω Ω' π ℓ v) {H : Heap} {σ : IdSubst} {m : Nat}
    {Ω_l : Env} (hrel : EnvRel D H Ω σ m Ω_l Ω) : EnvRel D H Ω' σ m Ω_l Ω' :=
  EnvRel.skel (fun hr => h.rel hr) hrel Ω' h.envSkel (fun _ _ _ _ _ _ => trivial)

/-! ## Storage separation -/

variable {Ω_l : Env} {σ : IdSubst}

theorem LSetup.locSnoc (h : LSetup D Ω Ω' π ℓ v) {ρ : LLBC.Path} {e : LLBC.PathElem}
    {q : Path} (hq : Loc Ω_l Ω σ (lG π ρ ++ [e]) q) : Loc Ω_l Ω σ (lG π (ρ ++ [e])) q := by
  rcases reloc_snoc π (π ++ [LLBC.PathElem.loan]) ρ e with he | he
  · rw [show lG π (ρ ++ [e]) = lG π ρ ++ [e] from he]
    exact hq
  · have hp : ¬ π.IsPrefix ρ := by
      rw [← he]
      exact not_snoc_isPrefix ρ e
    rw [lG_of_not hp, he] at hq
    rw [he, lG_self]
    exact .transparentLoan hq h.hl (Or.inl ⟨_, _, rfl⟩) rfl

theorem LSetup.hloc (h : LSetup D Ω Ω' π ℓ v) (ρ' : LLBC.Path) (q : Path)
    (hloc : Loc Ω_l Ω' σ ρ' q) : Loc Ω_l Ω σ (lG π ρ') q := by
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
        exact .transparentLoan hold h.hl (Or.inl ⟨_, _, rfl⟩) rfl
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

theorem LSetup.inPlaceFwd (h : LSetup D Ω Ω' π ℓ v) {a b : LLBC.Path} {Pi : PathElems}
    (hin : InPlace Ω a Pi b) : InPlace Ω' (lF π a) Pi (lF π b) := by
  induction hin with
  | base hPi hρ =>
      subst hρ
      exact .base hPi rfl
  | @field a b Pi Pi' u i hread hf _ hPi ih =>
      obtain ⟨u', hu', hroot⟩ := h.fw hread (fun he => by
        subst he
        exact not_hasField_of (fun _ h => by cases h) (fun _ _ _ _ h => by cases h) hf)
      rw [lF_snoc (Or.inl (by simp))] at ih
      exact .field hu' (hroot.hasField_fwd hf) ih hPi
  | @transparentLoan a b Pi u hread ht _ ih =>
      by_cases hu : u = .shrLoan ℓ v
      · subst hu
        have ha := h.inv.loanUnique _ _ _ _ ℓ hread h.hl rfl rfl
        subst ha
        rw [lF_self'] at ih
        rw [lF_self]
        exact ih
      · obtain ⟨u', hu', hroot⟩ := h.fw hread hu
        have hne : a ≠ π := by
          intro he
          subst he
          exact hu (LLBC.EnvRead.deterministic hread h.hl)
        rw [lF_snoc (Or.inr hne)] at ih
        exact .transparentLoan hu' (hroot.transparentLoan_fwd ht) ih
  | @mutLoan a ρ_b b Pi ℓ' τ w hloan hborrow _ ih =>
      obtain ⟨u₁, hu₁, hroot₁⟩ := h.fw hloan (fun hx => by cases hx)
      obtain ⟨u₂, hu₂, hroot₂⟩ := h.fw hborrow (fun hx => by cases hx)
      have hu₁' := hroot₁.leaf_fwd rfl
      subst hu₁'
      obtain ⟨w', hw', _⟩ := hroot₂.mutBorrow_fwd (fun _ => (.refl rfl : LRel ℓ v _ _))
      subst hw'
      rw [lF_snoc (Or.inl (by simp))] at ih
      exact .mutLoan hu₁ hu₂ ih
  | @cyclicMutLoan a ρ_b b Pi ℓ' τ τ_b' w hloan hborrow _ ih =>
      obtain ⟨u₁, hu₁, hroot₁⟩ := h.fw hloan (fun hx => by cases hx)
      obtain ⟨u₂, hu₂, hroot₂⟩ := h.fw hborrow (fun hx => by cases hx)
      have hu₁' := hroot₁.leaf_fwd rfl
      subst hu₁'
      obtain ⟨w', hw', _⟩ := hroot₂.cyclicMutBorrow_fwd (fun _ => (.refl rfl : LRel ℓ v _ _))
      subst hw'
      rw [lF_snoc (Or.inl (by simp))] at ih
      exact .cyclicMutLoan hu₁ hu₂ ih

theorem LSetup.separated (h : LSetup D Ω Ω' π ℓ v) (hsep : Separated Ω_l Ω σ) :
    Separated Ω_l Ω' σ :=
  Separated.corr (Agree.ops (NoNode.nodeStep D) h.hjl) (lG π) hsep h.hbwd
    (fun ρ' q hl => h.hloc ρ' q hl)
    (fun ρ₁ ρ₂ Pi _ _ _ _ hin => by
      have := h.inPlaceFwd hin
      rwa [lF_lG, lF_lG] at this)

/-! ## The reorganization -/

/-- `Reorg-SharedLoan` preserves the simulation invariant. -/
theorem sim_shrLoan {S : State} (hl : LLBC.EnvRead Ω π (.shrLoan ℓ v))
    (hw : LLBC.EnvWrite Ω π v Ω')
    (hinv : EnvInv D Ω ∧ S.Closed ∧ ∃ σ : IdSubst, Separated S.env Ω σ ∧
      ∀ n, EnvRel D S.heap Ω σ n S.env Ω) :
    EnvInv D Ω' ∧ S.Closed ∧ ∃ σ : IdSubst, Separated S.env Ω' σ ∧
      ∀ n, EnvRel D S.heap Ω' σ n S.env Ω' := by
  obtain ⟨henv, hclosed, σ, hsep, hrel⟩ := hinv
  have h : LSetup D Ω Ω' π ℓ v := ⟨henv, hl, hw⟩
  exact ⟨h.envInv, hclosed, σ, h.separated hsep, fun n => h.envRel (hrel n)⟩

end BorrowCheck.PL.Sim

end
