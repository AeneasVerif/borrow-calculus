module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.Owned

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Freeing a box (`Eval-Free`)

LLBC replaces `box b v` at `ρ` by `⊥ τ_bot` and pushes `v` as an anonymous
binding; PL frees the block of the box. Old and new values are related by
`Skel NoNode (FrJump b v τ_bot)`; paths move along `frG` (new ↦ old) and `frF`
(old ↦ new). The freed block holds only the in-place region of `v`, which the
new environment no longer reaches (`Separated.owned`). -/

/-- The jump step of the rule. -/
def FrJump (b : LLBC.BoxId) (v : LLBC.Value) (τ_bot : BC.Value) (u u' : LLBC.Value) : Prop :=
  u = .box b v ∧ u' = .bot τ_bot

/-- The relation of the rule. -/
abbrev FrRel (b : LLBC.BoxId) (v : LLBC.Value) (τ_bot : BC.Value) :
    LLBC.Value → LLBC.Value → Prop :=
  Skel NoNode (FrJump b v τ_bot)

/-- The LLBC premises of the rule together with the old invariant. -/
structure FrSetup (D : BC.DeclCtx) (Ω Ω₁ : LLBC.Env) (ρ : LLBC.Path) (b : LLBC.BoxId)
    (v : LLBC.Value) (τ_bot : BC.Value) : Prop where
  inv : EnvInv D Ω
  hb : LLBC.EnvRead Ω ρ (.box b v)
  hov : LLBC.Overwritable Ω v
  hcomp : (LLBC.Value.box b v).Compatible D τ_bot
  w : LLBC.EnvWrite Ω ρ (.bot τ_bot) Ω₁

/-- New path ↦ old path. -/
def frG (ρ : LLBC.Path) : LLBC.Path → LLBC.Path
  | ⟨0, X⟩ => ρ ++ (LLBC.PathElem.deref :: X)
  | ⟨i + 1, P⟩ => ⟨i, P⟩

/-- Old path ↦ new path. -/
noncomputable def frF (ρ : LLBC.Path) (ρ' : LLBC.Path) : LLBC.Path :=
  open Classical in
  if (ρ ++ [LLBC.PathElem.deref]).IsPrefix ρ' then
    ⟨0, ρ'.projs.drop (ρ.projs.length + 1)⟩
  else ⟨ρ'.pos + 1, ρ'.projs⟩

variable {D : BC.DeclCtx} {Ω Ω₁ : LLBC.Env} {ρ : LLBC.Path} {b : LLBC.BoxId}
  {v : LLBC.Value} {τ_bot : BC.Value}

/-! ## Paths -/

theorem frG_snoc (ρ ρ' : LLBC.Path) (e : LLBC.PathElem) :
    frG ρ (ρ' ++ [e]) = frG ρ ρ' ++ [e] := by
  obtain ⟨i, P⟩ := ρ'
  cases i with
  | zero =>
      show ρ ++ (LLBC.PathElem.deref :: (P ++ [e])) = ρ ++ (LLBC.PathElem.deref :: P) ++ [e]
      rw [Sim.Path.append_assoc]
      rfl
  | succ i => rfl

theorem frF_append (ρ : LLBC.Path) (X : LLBC.PathElems) :
    frF ρ (ρ ++ (LLBC.PathElem.deref :: X)) = ⟨0, X⟩ := by
  unfold frF
  have hp : (ρ ++ [LLBC.PathElem.deref]).IsPrefix (ρ ++ (LLBC.PathElem.deref :: X)) := by
    have := Path.isPrefix_append (ρ ++ [LLBC.PathElem.deref]) X
    rwa [Sim.Path.append_assoc] at this
  rw [if_pos hp]
  show (⟨0, (ρ.projs ++ LLBC.PathElem.deref :: X).drop (ρ.projs.length + 1)⟩ : LLBC.Path) = _
  simp

theorem frF_of_not {ρ ρ' : LLBC.Path} (h : ¬ (ρ ++ [LLBC.PathElem.deref]).IsPrefix ρ') :
    frF ρ ρ' = ⟨ρ'.pos + 1, ρ'.projs⟩ := by
  unfold frF
  rw [if_neg h]

theorem frF_snoc (ρ a : LLBC.Path) (e : LLBC.PathElem) :
    frF ρ (a ++ [e]) = frF ρ a ++ [e] ∨ (a = ρ ∧ e = LLBC.PathElem.deref) := by
  by_cases hp : (ρ ++ [LLBC.PathElem.deref]).IsPrefix a
  · left
    have ha := Path.eq_append_of_isPrefix hp
    rw [Sim.Path.append_assoc] at ha
    rw [ha, Sim.Path.append_assoc]
    rw [show ρ ++ (([LLBC.PathElem.deref] ++
        a.projs.drop (ρ ++ [LLBC.PathElem.deref]).projs.length) ++ [e]) =
        ρ ++ (LLBC.PathElem.deref :: (a.projs.drop (ρ ++ [LLBC.PathElem.deref]).projs.length ++
          [e])) from rfl]
    rw [show ρ ++ ([LLBC.PathElem.deref] ++
        a.projs.drop (ρ ++ [LLBC.PathElem.deref]).projs.length) =
        ρ ++ (LLBC.PathElem.deref :: a.projs.drop (ρ ++ [LLBC.PathElem.deref]).projs.length)
        from rfl]
    rw [frF_append, frF_append]
    rfl
  · by_cases hp' : (ρ ++ [LLBC.PathElem.deref]).IsPrefix (a ++ [e])
    · right
      have hpos : (ρ ++ [LLBC.PathElem.deref]).pos = a.pos := hp'.1
      have hpr := prefix_snoc hp'.2 (fun h' => hp ⟨hpos, h'⟩)
      have hpr' : ρ.projs ++ [LLBC.PathElem.deref] = a.projs ++ [e] := hpr
      obtain ⟨h1, h2⟩ := List.append_inj' hpr' rfl
      simp only [List.cons.injEq, and_true] at h2
      refine ⟨?_, h2.symm⟩
      obtain ⟨i, P⟩ := ρ
      obtain ⟨j, Q⟩ := a
      simp only at hpos h1
      subst hpos h1
      rfl
    · left
      rw [frF_of_not hp, frF_of_not hp']
      rfl

theorem InReg.of_snoc {ρ₀ a : LLBC.Path} {e : LLBC.PathElem} (h : InReg ρ₀ (a ++ [e]))
    (hne : a ++ [e] ≠ ρ₀) : InReg ρ₀ a := by
  obtain ⟨X, hX, hρ⟩ := h
  rcases List.eq_nil_or_concat X with hX' | ⟨X', e', hX'⟩
  · subst hX'
    rw [Sim.Path.append_nil] at hρ
    exact absurd hρ hne
  · subst hX'
    rw [List.concat_eq_append, ← Sim.Path.append_assoc] at hρ
    obtain ⟨ha, _⟩ := Path.snoc_inj hρ
    exact ⟨X', fun e' he' => hX e' (by simp [he']), ha⟩

/-! ## Basic facts -/

theorem FrSetup.hjl (h : FrSetup D Ω Ω₁ ρ b v τ_bot) {u u' : LLBC.Value}
    (hJ : FrJump b v τ_bot u u') : LayRel D u u' := by
  obtain ⟨hu, hu'⟩ := hJ
  subst hu hu'
  intro τ hτ
  obtain ⟨τ', hτ', hc⟩ := h.hcomp
  have hτ'' : (LLBC.Value.box b v).layout D = some τ' := hτ'
  rw [hτ] at hτ''
  cases hτ''
  exact ⟨τ_bot, by simp [LLBC.Value.layout], hc⟩

theorem FrSetup.hjw (_ : FrSetup D Ω Ω₁ ρ b v τ_bot) {u u' : LLBC.Value}
    (hJ : FrJump b v τ_bot u u') : LayoutWf D u' := by
  obtain ⟨_, hu'⟩ := hJ
  subst hu'
  exact .intro ⟨τ_bot, by simp [LLBC.Value.layout]⟩ (fun w hw => by simp [children] at hw) trivial

theorem FrSetup.envSkel (h : FrSetup D Ω Ω₁ ρ b v τ_bot) :
    EnvSkel NoNode (FrJump b v τ_bot) Ω Ω₁ :=
  EnvWrite.skel h.hb h.w (.jump ⟨rfl, rfl⟩)

theorem FrSetup.above (h : FrSetup D Ω Ω₁ ρ b v τ_bot) {ρ₁ : LLBC.Path} {u₀ u : LLBC.Value}
    {R : LLBC.PathElems} (h0 : LLBC.EnvRead Ω ρ₁ u₀) (hR : ρ = ρ₁ ++ R) (hne : R ≠ [])
    (hw : LLBC.Write u₀ R (.bot τ_bot) u) : SkelRoot (FrRel b v τ_bot) u₀ u := by
  have hr : LLBC.Read u₀ R (.box b v) := EnvRead.split h0 (hR ▸ h.hb)
  rcases (Write.skel hw hr (.jump ⟨rfl, rfl⟩) : FrRel b v τ_bot u₀ u).cases_root with
    hroot | ⟨hN, _⟩ | ⟨hu₀, _⟩
  · exact hroot
  · exact (hN : False).elim
  · subst hu₀
    have hρ := h.inv.boxUnique _ _ _ _ _ h0 h.hb
    subst hρ
    exact absurd hR.symm (Path.append_ne_self hne)

/-- Classification of the reads of the new environment. -/
theorem FrSetup.bw (h : FrSetup D Ω Ω₁ ρ b v τ_bot) {ρ' : LLBC.Path} {u : LLBC.Value}
    (hr : LLBC.EnvRead (Ω₁.pushAnon v) ρ' u) :
    (∃ X, ρ' = ⟨0, X⟩ ∧ LLBC.Read v X u) ∨ (ρ' = ⟨ρ.pos + 1, ρ.projs⟩ ∧ u = .bot τ_bot) ∨
      (∃ i P, ρ' = ⟨i + 1, P⟩ ∧ ¬ ρ.IsPrefix ⟨i, P⟩ ∧
        ∃ u₀, LLBC.EnvRead Ω ⟨i, P⟩ u₀ ∧ SkelRoot (FrRel b v τ_bot) u₀ u) := by
  obtain ⟨i, X⟩ := ρ'
  cases i with
  | zero => exact .inl ⟨X, rfl, EnvRead.pushAnon_zero.mp hr⟩
  | succ i =>
      have hr₁ := EnvRead.pushAnon_succ.mp hr
      rcases EnvWrite.read_new h.w hr₁ with ⟨R, hρ, hR⟩ | ⟨u₀, hu₀, hc⟩
      · cases R with
        | nil =>
            cases read_nil_inv hR
            rw [Sim.Path.append_nil] at hρ
            subst hρ
            exact .inr (.inl ⟨rfl, rfl⟩)
        | cons e R' =>
            obtain ⟨j, hj, _⟩ := read_cons_inv hR
            simp [children] at hj
      · rcases hc with ⟨R, hR, hne, hw'⟩ | ⟨hu, hd⟩
        · exact .inr (.inr ⟨i, X, rfl, not_isPrefix_of_strict hR hne, u₀, hu₀,
            h.above hu₀ hR hne hw'⟩)
        · subst hu
          exact .inr (.inr ⟨i, X, rfl, hd.1, u, hu₀, .refl rfl⟩)

/-- Every new read maps back along `frG` with root agreement. -/
theorem FrSetup.hbwd (h : FrSetup D Ω Ω₁ ρ b v τ_bot) (ρ' : LLBC.Path) (u : LLBC.Value)
    (hr : LLBC.EnvRead (Ω₁.pushAnon v) ρ' u) :
    ∃ u₀, LLBC.EnvRead Ω (frG ρ ρ') u₀ ∧ Agree D NoNode (FrJump b v τ_bot) u₀ u := by
  rcases h.bw hr with ⟨X, hρ, hX⟩ | ⟨hρ, hu⟩ | ⟨i, P, hρ, _, u₀, hu₀, hroot⟩
  · subst hρ
    exact ⟨u, h.hb.append (.derefBox rfl rfl hX), Or.inl (.refl rfl)⟩
  · subst hρ hu
    exact ⟨_, h.hb, Or.inr (Or.inr ⟨τ_bot, rfl, trivial⟩)⟩
  · subst hρ
    exact ⟨u₀, hu₀, Or.inl hroot⟩

/-- Old reads other than the freed box survive, moved by `frF`. -/
theorem FrSetup.fw (h : FrSetup D Ω Ω₁ ρ b v τ_bot) {ρ₀ : LLBC.Path} {u₀ : LLBC.Value}
    (hr : LLBC.EnvRead Ω ρ₀ u₀) (hnb : u₀ ≠ .box b v) :
    ∃ u, LLBC.EnvRead (Ω₁.pushAnon v) (frF ρ ρ₀) u ∧ SkelRoot (FrRel b v τ_bot) u₀ u := by
  by_cases hp : (ρ ++ [LLBC.PathElem.deref]).IsPrefix ρ₀
  · have hρ := Path.eq_append_of_isPrefix hp
    rw [Sim.Path.append_assoc] at hρ
    have hR : LLBC.Read (.box b v) (LLBC.PathElem.deref ::
        ρ₀.projs.drop (ρ ++ [LLBC.PathElem.deref]).projs.length) u₀ :=
      EnvRead.split h.hb (hρ ▸ hr)
    obtain ⟨j, hj, hc, hr'⟩ := read_cons_inv hR
    simp only [children, List.length_singleton, Nat.lt_one_iff] at hj
    subst hj
    rw [hρ]
    rw [show ρ ++ ([LLBC.PathElem.deref] ++
        ρ₀.projs.drop (ρ ++ [LLBC.PathElem.deref]).projs.length) =
        ρ ++ (LLBC.PathElem.deref :: ρ₀.projs.drop (ρ ++ [LLBC.PathElem.deref]).projs.length)
        from rfl, frF_append]
    exact ⟨u₀, EnvRead.pushAnon_zero.mpr hr', .refl rfl⟩
  · by_cases hp' : ρ.IsPrefix ρ₀
    · exfalso
      have hρ := Path.eq_append_of_isPrefix hp'
      have hR : LLBC.Read (.box b v) (ρ₀.projs.drop ρ.projs.length) u₀ :=
        EnvRead.split h.hb (hρ ▸ hr)
      cases hR' : ρ₀.projs.drop ρ.projs.length with
      | nil =>
          rw [hR'] at hR
          exact hnb (read_nil_inv hR)
      | cons e R =>
          rw [hR'] at hR hρ
          obtain ⟨j, hj, hc, _⟩ := read_cons_inv hR
          simp only [children, List.length_singleton, Nat.lt_one_iff] at hj
          subst hj
          simp only [childPath, Option.some.injEq] at hc
          subst hc
          apply hp
          rw [hρ]
          have := Path.isPrefix_append (ρ ++ [LLBC.PathElem.deref]) R
          rwa [Sim.Path.append_assoc] at this
    · rw [frF_of_not hp]
      obtain ⟨u, hu, hc⟩ := EnvWrite.read_old h.w hr hp'
      refine ⟨u, EnvRead.pushAnon_succ.mpr hu, ?_⟩
      rcases hc with ⟨R, hR, hne, hw'⟩ | ⟨hu', _⟩
      · exact h.above hr hR hne hw'
      · subst hu'
        exact .refl rfl

theorem FrSetup.frF_frG (h : FrSetup D Ω Ω₁ ρ b v τ_bot) {ρ' : LLBC.Path} {u : LLBC.Value}
    (hr : LLBC.EnvRead (Ω₁.pushAnon v) ρ' u) : frF ρ (frG ρ ρ') = ρ' := by
  rcases h.bw hr with ⟨X, hρ, _⟩ | ⟨hρ, _⟩ | ⟨i, P, hρ, hnp, _⟩
  · subst hρ
    exact frF_append ρ X
  · subst hρ
    show frF ρ ρ = _
    rw [frF_of_not (not_snoc_isPrefix ρ _)]
  · subst hρ
    show frF ρ ⟨i, P⟩ = _
    rw [frF_of_not (fun hp => hnp (Path.isPrefix_of_append hp))]

/-! ## Environment invariant -/

theorem FrSetup.read_through {x x' w' : LLBC.Value} {Pi : LLBC.PathElems}
    (hs : FrRel b v τ_bot x x') (hr : LLBC.Read x' Pi w') :
    ∃ w, LLBC.Read x Pi w ∧ Agree D NoNode (FrJump b v τ_bot) w w' := by
  induction Pi generalizing x x' with
  | nil =>
      have hw := read_nil_inv hr
      subst hw
      rcases hs.cases_root with hroot | ⟨hN, _⟩ | ⟨hx, hx'⟩
      · exact ⟨x, .base rfl rfl, Or.inl hroot⟩
      · exact (hN : False).elim
      · subst hx hx'
        exact ⟨_, .base rfl rfl, Or.inr (Or.inr ⟨τ_bot, rfl, trivial⟩)⟩
  | cons e Q ih =>
      rcases hs.cases_root with hroot | ⟨hN, _⟩ | ⟨_, hx'⟩
      · obtain ⟨⟨hlen, hch⟩, hcp⟩ := hroot.childRel (fun _ => .refl rfl)
        obtain ⟨j, hj, hcj, hr'⟩ := read_cons_inv hr
        have hj' : j < (children x).length := hlen ▸ hj
        have hcj' : childPath x j = some e := (hcp j).symm.trans hcj
        obtain ⟨w, hw, hag⟩ := ih (hch j hj') hr'
        exact ⟨w, read_cons hj' hcj' hw, hag⟩
      · exact (hN : False).elim
      · subst hx'
        obtain ⟨j, hj, _⟩ := read_cons_inv hr
        simp [children] at hj

theorem FrSetup.hdep (h : FrSetup D Ω Ω₁ ρ b v τ_bot) (ℓ₁ ℓ₂ : LLBC.LoanId) (k : Nat)
    (hd : BorrowDep (Ω₁.pushAnon v) ℓ₁ ℓ₂ k) : BorrowDep Ω ℓ₁ ℓ₂ k := by
  induction hd with
  | borrow hread hcur hpath hexcl hk =>
      obtain ⟨v_b, hv_b, hag⟩ := h.hbwd _ _ hread
      obtain ⟨x, hcur', hx⟩ := hag.current hcur
      obtain ⟨w, hw, hag'⟩ := FrSetup.read_through (D := D) hx hpath
      exact .borrow hv_b hcur' hw (hag'.exclusive hexcl) hk
  | loan hread hcur hpath hexcl hk =>
      obtain ⟨v_b, hv_b, hag⟩ := h.hbwd _ _ hread
      obtain ⟨x, hcur', hx⟩ := hag.current hcur
      obtain ⟨w, hw, hag'⟩ := FrSetup.read_through (D := D) hx hpath
      exact .loan hv_b hcur' hw (hag'.exclusiveLoan hexcl) hk
  | trans _ _ hn ih₁ ih₂ => exact .trans ih₁ ih₂ hn

theorem FrSetup.hwf (h : FrSetup D Ω Ω₁ ρ b v τ_bot) (b' : LLBC.Binder) (u : LLBC.Value)
    (hm : (b', u) ∈ (Ω₁.pushAnon v).bindings) : LayoutWf D u := by
  simp only [LLBC.Env.pushAnon, LLBC.Env.cons, LLBC.Env.bindings, List.filterMap_cons,
    List.mem_cons, Prod.mk.injEq] at hm
  rcases hm with ⟨_, rfl⟩ | hm
  · exact (h.inv.layoutWf_read h.hb).read (.derefBox rfl rfl (.base rfl rfl))
  · obtain ⟨u₀, hu₀, he⟩ := elemsSkel_bindings_bwd h.envSkel hm
    exact he.layoutWf (NoNode.nodeStep D) h.hjl h.hjw (h.inv.layoutWf b' u₀ hu₀)

theorem FrSetup.hlinkL (h : FrSetup D Ω Ω₁ ρ b v τ_bot) (ρ' : LLBC.Path)
    (v_l v'_l : LLBC.Value) (ρ_b : LLBC.Path) (v_b : LLBC.Value) (ℓ' : LLBC.LoanId)
    (_ : LLBC.EnvRead (Ω₁.pushAnon v) ρ' v'_l) (hex : exclusiveLoan v'_l = some ℓ')
    (_ : LLBC.EnvRead Ω (frG ρ ρ') v_l) (hag : Agree D NoNode (FrJump b v τ_bot) v_l v'_l)
    (hb : LLBC.EnvRead Ω ρ_b v_b) (hlink : Linked D v_l v_b) :
    ∃ ρ'_b v'_b, LLBC.EnvRead (Ω₁.pushAnon v) ρ'_b v'_b ∧ Linked D v'_l v'_b := by
  rcases hag with hroot | ⟨_, hN, _⟩ | ⟨τ, hbot, _⟩
  · obtain ⟨ℓ₁, _, _, heb⟩ := hlink.ids
    obtain ⟨u, hu, hroot_b⟩ := h.fw hb (fun hx => by subst hx; cases heb)
    exact ⟨_, u, hu, Linked.skelRoot (NoNode.nodeStep D) h.hjl hroot hroot_b hlink⟩
  · exact (hN : False).elim
  · subst hbot
    cases hex

theorem FrSetup.hlinkB (h : FrSetup D Ω Ω₁ ρ b v τ_bot) (ρ' : LLBC.Path)
    (v_b v'_b : LLBC.Value) (ρ_l : LLBC.Path) (v_l : LLBC.Value) (ℓ' : LLBC.LoanId)
    (_ : LLBC.EnvRead (Ω₁.pushAnon v) ρ' v'_b) (hex : exclusive v'_b = some ℓ')
    (_ : LLBC.EnvRead Ω (frG ρ ρ') v_b) (hag : Agree D NoNode (FrJump b v τ_bot) v_b v'_b)
    (hl : LLBC.EnvRead Ω ρ_l v_l) (hlink : Linked D v_l v_b) :
    ∃ ρ'_l v'_l, LLBC.EnvRead (Ω₁.pushAnon v) ρ'_l v'_l ∧ Linked D v'_l v'_b := by
  rcases hag with hroot | ⟨_, hN, _⟩ | ⟨τ, hbot, _⟩
  · obtain ⟨ℓ₁, hel, _, _⟩ := hlink.ids
    obtain ⟨u, hu, hroot_l⟩ := h.fw hl (fun hx => by subst hx; cases hel)
    exact ⟨_, u, hu, Linked.skelRoot (NoNode.nodeStep D) h.hjl hroot_l hroot hlink⟩
  · exact (hN : False).elim
  · subst hbot
    cases hex

theorem FrSetup.envInv (h : FrSetup D Ω Ω₁ ρ b v τ_bot) : EnvInv D (Ω₁.pushAnon v) :=
  EnvInv.corr (Agree.ops (NoNode.nodeStep D) h.hjl) (frG ρ) h.inv h.hwf h.hbwd
    (fun ρ₁ ρ₂ _ _ h₁ h₂ he => by
      have := congrArg (frF ρ) he
      rwa [h.frF_frG h₁, h.frF_frG h₂] at this)
    h.hlinkL h.hlinkB h.hdep

/-! ## Storage separation -/

section Sep

variable {Ω_l : Env} {σ : IdSubst}

theorem FrSetup.hloc (h : FrSetup D Ω Ω₁ ρ b v τ_bot) (ρ' : LLBC.Path) (q : Path)
    (hl : Loc Ω_l (Ω₁.pushAnon v) σ ρ' q) : Loc Ω_l Ω σ (frG ρ ρ') q := by
  induction hl with
  | binder hm hρ hπ =>
      subst hρ
      cases hm with
      | here _ h2 => cases h2
      | frame _ h2 => cases h2
      | binder _ h2 => cases h2
      | anon h2 hm' hi =>
          cases h2
          subst hi
          exact .binder (hm'.skel_bwd h.envSkel) rfl hπ
  | loan hread hloan hσ' =>
      obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hread
      exact .loan hw (hag.loan hloan) hσ'
  | mutBorrow hread hσ' hρ =>
      subst hρ
      obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hread
      obtain ⟨x, hx, _⟩ := hag.mutBorrow
      subst hx
      rw [frG_snoc]
      exact .mutBorrow hw hσ' rfl
  | cyclicMutBorrow hread hσ' hρ =>
      subst hρ
      obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hread
      obtain ⟨x, hx, _⟩ := hag.cyclicMutBorrow
      subst hx
      rw [frG_snoc]
      exact .cyclicMutBorrow hw hσ' rfl
  | box hread hσ' hρ hπ =>
      subst hρ
      obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hread
      obtain ⟨x, hx, _⟩ := hag.box
      subst hx
      rw [frG_snoc]
      exact .box hw hσ' rfl hπ
  | field _ hread hf hρ hπ ih =>
      subst hρ hπ
      obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hread
      rw [frG_snoc]
      exact .field ih hw (hag.hasField hf) rfl rfl
  | transparentLoan _ hread ht hρ ih =>
      subst hρ
      obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hread
      rw [frG_snoc]
      exact .transparentLoan ih hw (hag.transparentLoan ht) rfl

theorem FrSetup.inPlaceFwd (h : FrSetup D Ω Ω₁ ρ b v τ_bot) {a c : LLBC.Path}
    {Pi : PathElems} (hin : InPlace Ω a Pi c) :
    InPlace (Ω₁.pushAnon v) (frF ρ a) Pi (frF ρ c) := by
  induction hin with
  | base hPi hρ =>
      subst hρ
      exact .base hPi rfl
  | @field a c Pi Pi' u i hread hf _ hPi ih =>
      obtain ⟨u', hu', hroot⟩ := h.fw hread (fun he => by
        subst he
        exact not_hasField_of (fun _ h => by cases h) (fun _ _ _ _ h => by cases h) hf)
      rcases frF_snoc ρ a (.field i) with he | ⟨_, he⟩
      · rw [he] at ih
        exact .field hu' (hroot.hasField_fwd hf) ih hPi
      · cases he
  | @transparentLoan a c Pi u hread ht _ ih =>
      obtain ⟨u', hu', hroot⟩ := h.fw hread (fun he => by
        subst he
        exact not_transparentLoan_of (fun _ _ h => by cases h) (fun _ _ _ h => by cases h)
          (fun _ _ _ h => by cases h) ht)
      rcases frF_snoc ρ a .loan with he | ⟨_, he⟩
      · rw [he] at ih
        exact .transparentLoan hu' (hroot.transparentLoan_fwd ht) ih
      · cases he
  | @mutLoan a ρ_b c Pi ℓ' τ w hloan hborrow _ ih =>
      obtain ⟨u₁, hu₁, hroot₁⟩ := h.fw hloan (fun hx => by cases hx)
      obtain ⟨u₂, hu₂, hroot₂⟩ := h.fw hborrow (fun hx => by cases hx)
      have hu₁' := hroot₁.leaf_fwd rfl
      subst hu₁'
      obtain ⟨w', hw', _⟩ := hroot₂.mutBorrow_fwd (fun _ => (.refl rfl : FrRel b v τ_bot _ _))
      subst hw'
      rcases frF_snoc ρ ρ_b .deref with he | ⟨hρ, _⟩
      · rw [he] at ih
        exact .mutLoan hu₁ hu₂ ih
      · subst hρ
        cases LLBC.EnvRead.deterministic hborrow h.hb
  | @cyclicMutLoan a ρ_b c Pi ℓ' τ τ_b' w hloan hborrow _ ih =>
      obtain ⟨u₁, hu₁, hroot₁⟩ := h.fw hloan (fun hx => by cases hx)
      obtain ⟨u₂, hu₂, hroot₂⟩ := h.fw hborrow (fun hx => by cases hx)
      have hu₁' := hroot₁.leaf_fwd rfl
      subst hu₁'
      obtain ⟨w', hw', _⟩ :=
        hroot₂.cyclicMutBorrow_fwd (fun _ => (.refl rfl : FrRel b v τ_bot _ _))
      subst hw'
      rcases frF_snoc ρ ρ_b .cycle with he | ⟨_, he⟩
      · rw [he] at ih
        exact .cyclicMutLoan hu₁ hu₂ ih
      · cases he

theorem FrSetup.separated (h : FrSetup D Ω Ω₁ ρ b v τ_bot) (hsep : Separated Ω_l Ω σ) :
    Separated Ω_l (Ω₁.pushAnon v) σ :=
  Separated.corr (Agree.ops (NoNode.nodeStep D) h.hjl) (frG ρ) hsep h.hbwd
    (fun ρ' q hl => h.hloc ρ' q hl)
    (fun ρ₁ ρ₂ Pi _ _ h₁ h₂ hin => by
      have := h.inPlaceFwd hin
      rwa [h.frF_frG h₁, h.frF_frG h₂] at this)

end Sep

/-! ## The relation, rebuilt from local conditions -/

/-- The new environment never reaches the in-place region of the freed
    content. -/
theorem FrSetup.notIn (h : FrSetup D Ω Ω₁ ρ b v τ_bot) {ρ' : LLBC.Path}
    (hr : Reach (Ω₁.pushAnon v) ρ') : ∀ X, ρ' = ⟨0, X⟩ → IPElems X → False := by
  induction hr with
  | root hget hρ =>
      intro X hρX _
      rw [hρ] at hρX
      cases hρX
      simp [LLBC.Env.pushAnon, LLBC.Env.cons] at hget
  | @child ρ₁ ρ₂ u w e _ _ _ _ hρ ih =>
      intro X hρX hX
      subst hρ
      obtain ⟨i, P⟩ := ρ₁
      cases hρX
      exact ih P rfl (fun e' he' => hX e' (by simp [he']))
  | @mutLoan _ ρ_b _ _ _ _ _ _ _ hρ =>
      intro X hρX hX
      subst hρ
      obtain ⟨i, P⟩ := ρ_b
      cases hρX
      exact (hX _ (by simp) : IPElem LLBC.PathElem.deref)
  | @cyclicMutLoan _ ρ_b _ _ _ _ _ _ _ _ hρ =>
      intro X hρX hX
      subst hρ
      obtain ⟨i, P⟩ := ρ_b
      cases hρX
      exact (hX _ (by simp) : IPElem LLBC.PathElem.cycle)
  | @shrBorrow ρ₁ ρ_l ρ₂ ℓ τ w _ hread hl hρ =>
      intro X hρX hX
      subst hρ
      obtain ⟨i, P⟩ := ρ_l
      cases hρX
      have hP : IPElems P := fun e' he' => hX e' (by simp [he'])
      have hv := EnvRead.pushAnon_zero.mp hl
      rcases (h.hov.read_ip hv hP).inv with hc | ⟨ℓ', w', hw', hno, _⟩
      · exact hc
      · cases hw'
        obtain ⟨w₀, hw₀, hag⟩ := h.hbwd _ _ hread
        cases hag.shrBorrow
        exact hno _ _ hw₀
  | @resBorrow ρ₁ ρ_l ρ₂ ℓ τ τ_f w _ _ hl hρ =>
      intro X hρX hX
      subst hρ
      obtain ⟨i, P⟩ := ρ_l
      cases hρX
      have hP : IPElems P := fun e' he' => hX e' (by simp [he'])
      rcases (h.hov.read_ip (EnvRead.pushAnon_zero.mp hl) hP).inv with hc | ⟨_, _, hw', _⟩
      · exact hc
      · cases hw'
  | @cyclicResBorrow ρ₁ ρ_l ρ₂ ℓ τ τ_f w _ _ hl hρ =>
      intro X hρX hX
      subst hρ
      obtain ⟨i, P⟩ := ρ_l
      cases hρX
      have hP : IPElems P := fun e' he' => hX e' (by simp [he'])
      rcases (h.hov.read_ip (EnvRead.pushAnon_zero.mp hl) hP).inv with hc | ⟨_, _, hw', _⟩
      · exact hc
      · cases hw'

theorem FrSetup.reach_bwd (h : FrSetup D Ω Ω₁ ρ b v τ_bot) {ρ' : LLBC.Path}
    (hr : Reach (Ω₁.pushAnon v) ρ') : Reach Ω (frG ρ ρ') := by
  induction hr with
  | @root ρ₂ i x v' hget hρ =>
      subst hρ
      cases i with
      | zero => simp [LLBC.Env.pushAnon, LLBC.Env.cons] at hget
      | succ i =>
          simp only [LLBC.Env.pushAnon, LLBC.Env.cons, List.getElem?_cons_succ] at hget
          obtain ⟨v₀, hget₀⟩ := EnvSkel.get_bwd h.envSkel hget
          exact .root hget₀ rfl
  | child _ hread hstep he hρ ih =>
      subst hρ
      obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hread
      obtain ⟨x, hx⟩ := hag.read_bwd hstep
      rw [frG_snoc]
      exact .child ih hw hx he rfl
  | mutLoan _ hread hb hρ ih =>
      subst hρ
      obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hread
      have hw' := hag.eq_of_leaf rfl (fun _ h => by cases h) (fun _ _ _ _ h => by cases h)
        (fun _ h => by cases h)
      subst hw'
      obtain ⟨wb, hwb, hagb⟩ := h.hbwd _ _ hb
      obtain ⟨x, hx, _⟩ := hagb.mutBorrow
      subst hx
      rw [frG_snoc]
      exact .mutLoan ih hw hwb rfl
  | cyclicMutLoan _ hread hb hρ ih =>
      subst hρ
      obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hread
      have hw' := hag.eq_of_leaf rfl (fun _ h => by cases h) (fun _ _ _ _ h => by cases h)
        (fun _ h => by cases h)
      subst hw'
      obtain ⟨wb, hwb, hagb⟩ := h.hbwd _ _ hb
      obtain ⟨x, hx, _⟩ := hagb.cyclicMutBorrow
      subst hx
      rw [frG_snoc]
      exact .cyclicMutLoan ih hw hwb rfl
  | shrBorrow _ hread hl hρ ih =>
      subst hρ
      obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hread
      have hw' := hag.shrBorrow
      subst hw'
      obtain ⟨wl, hwl, hagl⟩ := h.hbwd _ _ hl
      obtain ⟨x, hx, _⟩ := hagl.shrLoan
      subst hx
      rw [frG_snoc]
      exact .shrBorrow ih hw hwl rfl
  | resBorrow _ hread hl hρ ih =>
      subst hρ
      obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hread
      have hw' := hag.eq_of_leaf rfl (fun _ h => by cases h) (fun _ _ _ _ h => by cases h)
        (fun _ h => by cases h)
      subst hw'
      obtain ⟨wl, hwl, hagl⟩ := h.hbwd _ _ hl
      obtain ⟨x, hx⟩ := hagl.resLoan_bwd
      subst hx
      rw [frG_snoc]
      exact .resBorrow ih hw hwl rfl
  | cyclicResBorrow _ hread hl hρ ih =>
      subst hρ
      obtain ⟨w, hw, hag⟩ := h.hbwd _ _ hread
      have hw' := hag.eq_of_leaf rfl (fun _ h => by cases h) (fun _ _ _ _ h => by cases h)
        (fun _ h => by cases h)
      subst hw'
      obtain ⟨wl, hwl, hagl⟩ := h.hbwd _ _ hl
      obtain ⟨x, hx⟩ := hagl.cyclicResLoan_bwd
      subst hx
      rw [frG_snoc]
      exact .cyclicResBorrow ih hw hwl rfl

/-- Storage chains ending in the region of the box content start there. -/
theorem FrSetup.chain_back (h : FrSetup D Ω Ω₁ ρ b v τ_bot) {a m : LLBC.Path}
    (hc : Relation.ReflTransGen (SStep Ω) a m) (hm : InReg (ρ ++ [LLBC.PathElem.deref]) m) :
    InReg (ρ ++ [LLBC.PathElem.deref]) a := by
  induction hc using Relation.ReflTransGen.head_induction_on with
  | refl => exact hm
  | head hs _ ih =>
      cases hs with
      | loan _ _ hb' =>
          subst hb'
          refine ih.of_snoc fun he => ?_
          obtain ⟨_, he'⟩ := Path.snoc_inj he
          cases he'
      | mutLoan _ hborrow hb' =>
          subst hb'
          obtain ⟨hρ, _⟩ := Path.snoc_inj (ih.eq_of_snoc (fun h => h))
          subst hρ
          cases LLBC.EnvRead.deterministic hborrow h.hb
      | cyclicMutLoan _ _ hb' =>
          subst hb'
          obtain ⟨_, he⟩ := Path.snoc_inj (ih.eq_of_snoc (fun h => h))
          cases he

section Rel

variable {Ω_l : Env} {σ : IdSubst} {H : Heap}

/-- Reached locations of the new environment are not stored in the freed
    block. -/
theorem FrSetup.notFreed (h : FrSetup D Ω Ω₁ ρ b v τ_bot) (hsep : Separated Ω_l Ω σ)
    (hσl : ∀ m q X ℓ, Loc Ω_l Ω σ m q → LLBC.EnvRead Ω m X → loan X = some ℓ →
      ∃ p, σ.loan ℓ = some p)
    {id_block : BlockId} (hσb : σ.box b = some id_block) {ρ' : LLBC.Path} {q : Path}
    (hr : Reach (Ω₁.pushAnon v) ρ') (hl : Loc Ω_l (Ω₁.pushAnon v) σ ρ' q) :
    q.id_block ≠ id_block := by
  intro hq
  obtain ⟨u, hu⟩ := hr.read
  obtain ⟨u₀, hu₀, _⟩ := h.hbwd _ _ hu
  have hl₀ : Loc Ω_l Ω σ (frG ρ ρ') ((⟨id_block, []⟩ : Path) ++ q.projs) := by
    have := h.hloc ρ' q hl
    obtain ⟨i, P⟩ := q
    simp only at hq
    subst hq
    exact this
  obtain ⟨m, hc, hm⟩ := Separated.owned h.inv hsep hσl
    (h.hb.append (.derefBox rfl rfl (.base rfl rfl))) h.hov (.box h.hb hσb rfl rfl) _ _ _ hl₀ hu₀
  obtain ⟨X, hX, hρ⟩ := h.chain_back hc hm
  rcases h.bw hu with ⟨X', hρ', _⟩ | ⟨hρ', _⟩ | ⟨i, P, hρ', hnp, _⟩
  · subst hρ'
    have hXX : X' = X := by
      rw [Sim.Path.append_assoc] at hρ
      change ρ ++ (LLBC.PathElem.deref :: X') = ρ ++ (LLBC.PathElem.deref :: X) at hρ
      exact (List.cons.inj (Path.append_inj hρ)).2
    subst hXX
    exact h.notIn hr X' rfl hX
  · subst hρ'
    have hlen := congrArg (fun π : LLBC.Path => π.projs.length) hρ
    simp only [frG] at hlen
    change ρ.projs.length = (ρ.projs ++ [LLBC.PathElem.deref] ++ X).length at hlen
    simp at hlen
  · subst hρ'
    apply hnp
    change (ρ).IsPrefix (frG ρ ⟨i + 1, P⟩)
    rw [hρ, Sim.Path.append_assoc]
    exact Path.isPrefix_append _ _

theorem FrSetup.localOK (h : FrSetup D Ω Ω₁ ρ b v τ_bot) (hsep : Separated Ω_l Ω σ)
    (hrel : ∀ n, EnvRel D H Ω σ n Ω_l Ω)
    (hσl : ∀ m q X ℓ, Loc Ω_l Ω σ m q → LLBC.EnvRead Ω m X → loan X = some ℓ →
      ∃ p, σ.loan ℓ = some p)
    {id_block : BlockId} (hσb : σ.box b = some id_block) (ρ' : LLBC.Path) (q : Path)
    (hr : Reach (Ω₁.pushAnon v) ρ') (hl : Loc Ω_l (Ω₁.pushAnon v) σ ρ' q) :
    ∃ v_r v_l, LLBC.EnvRead (Ω₁.pushAnon v) ρ' v_r ∧
      HeapRead (H.update id_block .freed) q v_l ∧
      LocalOK D (H.update id_block .freed) (Ω₁.pushAnon v) σ q v_l v_r := by
  obtain ⟨u, hu⟩ := hr.read
  obtain ⟨u₀, v_l, hu₀, hh, hok, _⟩ :=
    Reach.localOK h.inv hsep hrel (h.reach_bwd hr) (h.hloc ρ' q hl)
  refine ⟨u, v_l, hu, (HeapRead.update_ne (h.notFreed hsep hσl hσb hr hl)).mpr hh, ?_⟩
  have hok' : ∀ (q' : Path) (ρ'' : LLBC.Path), Reach (Ω₁.pushAnon v) ρ'' →
      Loc Ω_l (Ω₁.pushAnon v) σ ρ'' q' → ∀ v', HeapRead H q' v' →
      HeapRead (H.update id_block .freed) q' v' :=
    fun q' ρ'' hr'' hl'' _ hh' => (HeapRead.update_ne (h.notFreed hsep hσl hσb hr'' hl'')).mpr hh'
  have htr : ∀ {u₀ : LLBC.Value}, LLBC.EnvRead Ω (frG ρ ρ') u₀ → LocalOK D H Ω σ q v_l u₀ →
      SkelRoot (FrRel b v τ_bot) u₀ u →
      LocalOK D (H.update id_block .freed) (Ω₁.pushAnon v) σ q v_l u := by
    intro u₀ hu₀ hok hroot
    have hR : ∀ u, FrRel b v τ_bot u u := fun _ => .refl rfl
    refine hok.transportH hroot (Skel.layRel (NoNode.nodeStep D) h.hjl hroot.toSkel)
      (fun _ _ h => h) (fun _ _ h => h) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro ℓ' τ ρ_b w _ hb
      obtain ⟨w', hw', hroot'⟩ := h.fw hb (fun hx => by cases hx)
      obtain ⟨u', hu', _⟩ := hroot'.mutBorrow_fwd hR
      subst hu'
      exact ⟨_, _, hw'⟩
    · intro ℓ' τ ρ_b τ_b w _ hb
      obtain ⟨w', hw', hroot'⟩ := h.fw hb (fun hx => by cases hx)
      obtain ⟨u', hu', _⟩ := hroot'.cyclicMutBorrow_fwd hR
      subst hu'
      exact ⟨_, _, _, hw'⟩
    · intro ℓ' τ ρ_l w τ_f _ hl'
      obtain ⟨w', hw', hroot'⟩ := h.fw hl' (fun hx => by cases hx)
      obtain ⟨u', hu', _⟩ := hroot'.resLoan_fwd hR
      subst hu'
      exact ⟨_, _, _, hw'⟩
    · intro ℓ' τ ρ_l τ_f w _ hl'
      obtain ⟨w', hw', hroot'⟩ := h.fw hl' (fun hx => by cases hx)
      obtain ⟨u', hu', _⟩ := hroot'.cyclicResLoan_fwd hR
      subst hu'
      exact ⟨_, _, _, hw'⟩
    · intro ℓ' τ ρ_l w _ hsl
      obtain ⟨w₀, hw₀, hag⟩ := h.hbwd _ _ hsl
      obtain ⟨x, hx, _⟩ := hag.shrLoan
      subst hx
      exact ⟨_, _, hw₀⟩
    · intro ℓ' w π' v' hu' hσ' hh'
      subst hu'
      obtain ⟨w', hw', _⟩ := hroot.mutBorrow_fwd hR
      subst hw'
      have hrd : LLBC.Read (.mutBorrow ℓ' w') [.deref] w' := .mutBorrow rfl rfl (.base rfl rfl)
      exact hok' π' _ (.child hr hu hrd (by simp) rfl) (.mutBorrow hu hσ' rfl) v' hh'
    · intro ℓ' τ π' v' ρ_l w hu' hσ' hsl hh'
      subst hu'
      have hu'' := hroot.leaf_fwd rfl
      subst hu''
      exact hok' π' _ (.shrBorrow hr hu hsl rfl)
        (.transparentLoan (.loan hsl rfl hσ') hsl (.inl ⟨_, _, rfl⟩) rfl) v' hh'
    · intro ℓ' τ π' v' hu' hσ' hh'
      subst hu'
      have hu'' := hroot.leaf_fwd rfl
      subst hu''
      obtain ⟨ρ_l, v_l', hl', hlink⟩ := h.inv.exclusiveLinked _ _ ℓ' hu₀ rfl
      cases hlink with
      | resLoan h1 h2 _ _ =>
          subst h1
          cases h2
          obtain ⟨w', hw', hroot'⟩ := h.fw hl' (fun hx => by cases hx)
          obtain ⟨x', hx', _⟩ := hroot'.resLoan_fwd hR
          subst hx'
          exact hok' π' _ (.resBorrow hr hu hw' rfl)
            (.transparentLoan (.loan hw' rfl hσ') hw' (.inr (.inl ⟨_, _, _, rfl⟩)) rfl) v' hh'
      | mutLoan _ h2 | cyclicMutLoan _ h2 | cyclicResLoan _ h2 => cases h2
    · intro ℓ' τ π' v' hu' hσ' hh'
      subst hu'
      have hu'' := hroot.leaf_fwd rfl
      subst hu''
      obtain ⟨ρ_l, v_l', hl', hlink⟩ := h.inv.exclusiveLinked _ _ ℓ' hu₀ rfl
      cases hlink with
      | cyclicResLoan h1 h2 _ _ =>
          subst h1
          cases h2
          obtain ⟨w', hw', hroot'⟩ := h.fw hl' (fun hx => by cases hx)
          obtain ⟨x', hx', _⟩ := hroot'.cyclicResLoan_fwd hR
          subst hx'
          exact hok' π' _ (.cyclicResBorrow hr hu hw' rfl)
            (.transparentLoan (.loan hw' rfl hσ') hw' (.inr (.inr ⟨_, _, _, rfl⟩)) rfl) v' hh'
      | mutLoan _ h2 | cyclicMutLoan _ h2 | resLoan _ h2 => cases h2
    · intro b' w i v' hu' hσ' hh'
      subst hu'
      obtain ⟨w', hw', _⟩ : ∃ w', u = .box b' w' ∧ FrRel b v τ_bot w w' := by
        cases hroot with
        | refl hv => exact ⟨w, hv, .refl rfl⟩
        | box hv hv' hw =>
            cases hv
            exact ⟨_, hv', hw⟩
        | tuple hv | adt hv | mutBorrow hv | cyclicMutBorrow hv | shrLoan hv | resLoan hv
        | cyclicResLoan hv => cases hv
      subst hw'
      have hrd : LLBC.Read (.box b' w') [.deref] w' := .derefBox rfl rfl (.base rfl rfl)
      exact hok' ⟨i, []⟩ _ (.child hr hu hrd (by simp) rfl) (.box hu hσ' rfl rfl) v' hh'
  rcases h.bw hu with ⟨X, hρ, hX⟩ | ⟨hρ, hu'⟩ | ⟨i, P, hρ, _, u₁, hu₁, hroot⟩
  · subst hρ
    have hold : LLBC.EnvRead Ω (frG ρ ⟨0, X⟩) u := h.hb.append (.derefBox rfl rfl hX)
    cases LLBC.EnvRead.deterministic hu₀ hold
    exact htr hold hok (.refl rfl)
  · subst hρ hu'
    change LLBC.EnvRead Ω ρ u₀ at hu₀
    cases LLBC.EnvRead.deterministic hu₀ h.hb
    obtain ⟨⟨τ₁, τ₂, h₁, h₂, hc⟩, _⟩ := hok
    obtain ⟨τ', hτ', hc'⟩ := h.hcomp
    have hτ'' : (LLBC.Value.box b v).layout D = some τ' := hτ'
    rw [h₂] at hτ''
    cases hτ''
    exact ⟨⟨τ₁, τ_bot, h₁, by simp [LLBC.Value.layout], .trans hc hc'⟩, ⟨τ₁, h₁, .trans hc hc'⟩⟩
  · subst hρ
    change LLBC.EnvRead Ω ⟨i, P⟩ u₀ at hu₀
    cases LLBC.EnvRead.deterministic hu₀ hu₁
    exact htr hu₁ hok hroot

theorem FrSetup.envRel (h : FrSetup D Ω Ω₁ ρ b v τ_bot) (hsep : Separated Ω_l Ω σ)
    (hrel : ∀ n, EnvRel D H Ω σ n Ω_l Ω)
    (hσl : ∀ m q X ℓ, Loc Ω_l Ω σ m q → LLBC.EnvRead Ω m X → loan X = some ℓ →
      ∃ p, σ.loan ℓ = some p)
    {id_block : BlockId} (hσb : σ.box b = some id_block) :
    ∀ n, EnvRel D (H.update id_block .freed) (Ω₁.pushAnon v) σ n Ω_l (Ω₁.pushAnon v) :=
  EnvRel.ofLocal h.envInv (.anon ((hrel 1).aligned.ofSkel h.envSkel) rfl)
    (fun ρ' q hr hl => h.localOK hsep hrel hσl hσb ρ' q hr hl)

end Rel

/-! ## The statement -/

theorem State.Closed.free {S : State} (h : S.Closed) {id_block : BlockId}
    (hid : id_block ∈ S.heap.dom) : State.Closed ⟨S.heap.update id_block .freed, S.env⟩ := by
  obtain ⟨henv, hheap⟩ := h
  have hdom := Heap.dom_update_of_mem (blk := .freed) hid
  refine ⟨fun x j hm => ?_, fun j w hw => ?_⟩
  · show j ∈ (S.heap.update id_block .freed).dom
    rw [hdom]
    exact henv x j hm
  · show w.ids ⊆ (S.heap.update id_block .freed).dom
    rw [hdom]
    by_cases hj : j = id_block
    · subst hj
      simp at hw
    · rw [show (S.heap.update id_block .freed).lookup j = S.heap.lookup j from
        Heap.lookup_update_ne _ _ hj] at hw
      exact hheap j w hw

/-- `Eval-Free` preserves the simulation invariant. -/
theorem sim_free {S : State} {Ω Ω₁ : LLBC.Env} {n : Nat} {p : BC.Place}
    {v : LLBC.Value} {id_box : LLBC.BoxId} {ρ : LLBC.Path} {τ_bot : BC.Value}
    (hinv : EnvInv D Ω ∧ S.Closed ∧ ∃ σ : IdSubst, Separated S.env Ω σ ∧
      ∀ n, EnvRel D S.heap Ω σ n S.env Ω)
    (hplace : LLBC.Place Ω p .mut (.box id_box v) ρ)
    (hover : LLBC.Overwritable Ω v)
    (hcompat : (LLBC.Value.box id_box v).Compatible D τ_bot)
    (hwrite : LLBC.EnvWrite Ω ρ (.bot τ_bot) Ω₁) :
    ∃ S', PL.EvalStmt D S n (.free p) (.state .unit S') ∧
      EnvInv D (Ω₁.pushAnon v) ∧ S'.Closed ∧ ∃ σ : IdSubst,
        Separated S'.env (Ω₁.pushAnon v) σ ∧
        ∀ n, EnvRel D S'.heap (Ω₁.pushAnon v) σ n S'.env (Ω₁.pushAnon v) := by
  obtain ⟨henv, hclosed, σ₀, hsep₀, hrel₀⟩ := hinv
  have hsep := hsep₀.normσ
  have hrel : ∀ n, EnvRel D S.heap Ω (normσ Ω σ₀) n S.env Ω := fun n => (hrel₀ n).normσ [] rfl
  have hσl : ∀ m q X ℓ, Loc S.env Ω (normσ Ω σ₀) m q → LLBC.EnvRead Ω m X →
      loan X = some ℓ → ∃ p, (normσ Ω σ₀).loan ℓ = some p :=
    fun _ _ _ _ hl hX hℓ => hl.normσ_loan henv hrel₀ hX hℓ
  obtain ⟨w_l, π, hpl, hw⟩ := Place.sim (σ := normσ Ω σ₀) henv hrel hplace
  obtain ⟨id_block, τ, v_t, hwl, hσb, hheap, _⟩ := (hw 1).box_inv
  subst hwl
  have hlookup : ∃ v₀, S.heap.lookup id_block = some (.value v₀) := by
    cases hheap with
    | base hπ hl _ =>
        cases hπ
        exact ⟨_, hl⟩
  obtain ⟨v₀, hv₀⟩ := hlookup
  have h : FrSetup D Ω Ω₁ ρ id_box v τ_bot :=
    ⟨henv, hplace.read_at_output, hover, hcompat, hwrite⟩
  refine ⟨⟨S.heap.update id_block .freed, S.env⟩,
    PL.EvalStmt.free rfl hpl hv₀ (fun x => hsep.boxFresh _ _ x hσb) rfl rfl, h.envInv,
    State.Closed.free hclosed (Heap.mem_dom_of_lookup hv₀), normσ Ω σ₀, h.separated hsep,
    h.envRel hsep hrel hσl hσb⟩

end BorrowCheck.PL.Sim

end
