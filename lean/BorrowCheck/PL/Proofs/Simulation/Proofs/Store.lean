module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.Virtual

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Storing a pending root into its destination (`Eval-Assign`, `Call-Body-Return`)

The old environment is `Ω₁.cons (named tmp) v`: the pending result `v` is a
virtual named root at position 0. The destination `ρ` of `Ω₁` holds `v_dest`.
The new environment is `Ω₂.pushAnon v_dest` where `Ω₂` writes `v` at `ρ`: both
environments have the same positions, and the subtrees at `⟨0, []⟩` and at
`shift ρ` are swapped (`swp ρ`, an involution). -/

variable {D : BC.DeclCtx}

/-! ## The swap of the root and the destination -/

/-- New path ↦ old path (and back): swap the subtrees at `⟨0, []⟩` and
    `shift ρ`. -/
noncomputable def swp (ρ : LLBC.Path) (x : LLBC.Path) : LLBC.Path :=
  open Classical in
  if x.pos = 0 then reloc ⟨0, []⟩ (shift ρ) x else reloc (shift ρ) ⟨0, []⟩ x

theorem swp_zero (ρ : LLBC.Path) (X : LLBC.PathElems) : swp ρ ⟨0, X⟩ = shift ρ ++ X := by
  unfold swp
  rw [if_pos rfl]
  exact reloc_append ⟨0, []⟩ (shift ρ) X

theorem swp_below (ρ : LLBC.Path) (R : LLBC.PathElems) : swp ρ (shift (ρ ++ R)) = ⟨0, R⟩ := by
  unfold swp
  rw [if_neg (show (shift (ρ ++ R)).pos ≠ 0 from Nat.succ_ne_zero _), shift_append]
  exact reloc_append (shift ρ) ⟨0, []⟩ R

theorem swp_shift_of_not {ρ ρ₁ : LLBC.Path} (h : ¬ ρ.IsPrefix ρ₁) :
    swp ρ (shift ρ₁) = shift ρ₁ := by
  unfold swp
  rw [if_neg (show (shift ρ₁).pos ≠ 0 from Nat.succ_ne_zero _)]
  exact reloc_of_not fun hp => h ⟨Nat.succ.inj hp.1, hp.2⟩

theorem swp_swp (ρ x : LLBC.Path) : swp ρ (swp ρ x) = x := by
  obtain ⟨i, X⟩ := x
  cases i with
  | zero =>
      rw [swp_zero, ← shift_append, swp_below]
  | succ i =>
      by_cases hp : ρ.IsPrefix ⟨i, X⟩
      · have hx := Path.eq_append_of_isPrefix hp
        change swp ρ (swp ρ (shift (⟨i, X⟩ : LLBC.Path))) = shift (⟨i, X⟩ : LLBC.Path)
        rw [hx, swp_below, swp_zero, shift_append]
      · change swp ρ (swp ρ (shift (⟨i, X⟩ : LLBC.Path))) = shift (⟨i, X⟩ : LLBC.Path)
        rw [swp_shift_of_not hp, swp_shift_of_not hp]

theorem swp_snoc (ρ x : LLBC.Path) (e : LLBC.PathElem) (hne : x ++ [e] ≠ shift ρ) :
    swp ρ (x ++ [e]) = swp ρ x ++ [e] := by
  obtain ⟨i, X⟩ := x
  cases i with
  | zero =>
      change swp ρ ⟨0, X ++ [e]⟩ = swp ρ ⟨0, X⟩ ++ [e]
      rw [swp_zero, swp_zero, Path.append_assoc]
  | succ i =>
      change swp ρ (shift ((⟨i, X⟩ : LLBC.Path) ++ [e])) = swp ρ (shift (⟨i, X⟩ : LLBC.Path)) ++ [e]
      by_cases hp : ρ.IsPrefix ⟨i, X⟩
      · have hx := Path.eq_append_of_isPrefix hp
        rw [hx, Path.append_assoc, swp_below, swp_below]
        rfl
      · by_cases hp' : ρ.IsPrefix ((⟨i, X⟩ : LLBC.Path) ++ [e])
        · exfalso
          apply hne
          have hpr := prefix_snoc hp'.2 (fun h' => hp ⟨hp'.1, h'⟩)
          obtain ⟨j, P⟩ := ρ
          have hj : j = i := hp'.1
          subst hj
          change shift (⟨j, X ++ [e]⟩ : LLBC.Path) = shift (⟨j, P⟩ : LLBC.Path)
          rw [← hpr]
        · rw [swp_shift_of_not hp, swp_shift_of_not hp']
          rfl

theorem swp_inj {ρ a c : LLBC.Path} (h : swp ρ a = swp ρ c) : a = c := by
  have := congrArg (swp ρ) h
  rwa [swp_swp, swp_swp] at this

/-! ## The setup -/

/-- The jump of the rewrite: the destination's old value becomes `v`. -/
def WJ (v_dest v u u' : LLBC.Value) : Prop := u = v_dest ∧ u' = v

/-- The value relation of the rewrite. -/
abbrev WRel (v_dest v : LLBC.Value) : LLBC.Value → LLBC.Value → Prop :=
  Skel NoNode (WJ v_dest v)

/-- The LLBC premises of a swap of the root and `ρ`, together with the old
    invariant: the root's value `v` is written at `ρ`, whose old value `v_dest`
    becomes the new root, bound by `b₀` (a phantom parameter of the statements). -/
structure WBase (D : BC.DeclCtx) (Ω₁ Ω₂ : LLBC.Env) (tmp : String) (b₀ : LLBC.Binder)
    (ρ : LLBC.Path) (v v_dest : LLBC.Value) : Prop where
  inv : EnvInv D (Ω₁.cons (.named tmp) v)
  hd : LLBC.EnvRead Ω₁ ρ v_dest
  hcomp : LLBC.ValuesCompatible D v v_dest
  w : LLBC.EnvWrite Ω₁ ρ v Ω₂

/-- The LLBC premises of the store together with the old invariant. -/
structure WSetup (D : BC.DeclCtx) (Ω₁ Ω₂ : LLBC.Env) (tmp : String) (ρ : LLBC.Path)
    (v v_dest : LLBC.Value) : Prop where
  inv : EnvInv D (Ω₁.cons (.named tmp) v)
  hd : LLBC.EnvRead Ω₁ ρ v_dest
  hov : LLBC.Overwritable (Ω₁.cons (.named tmp) v) v_dest
  hcomp : LLBC.ValuesCompatible D v v_dest
  w : LLBC.EnvWrite Ω₁ ρ v Ω₂

variable {Ω₁ Ω₂ : LLBC.Env} {tmp : String} {ρ : LLBC.Path} {v v_dest : LLBC.Value}
  {b₀ : LLBC.Binder}

theorem WSetup.base (h : WSetup D Ω₁ Ω₂ tmp ρ v v_dest) : WBase D Ω₁ Ω₂ tmp .anon ρ v v_dest :=
  ⟨h.inv, h.hd, h.hcomp, h.w⟩

theorem WBase.hjl (h : WBase D Ω₁ Ω₂ tmp b₀ ρ v v_dest) {u u' : LLBC.Value}
    (hJ : WJ v_dest v u u') : LayRel D u u' := by
  obtain ⟨hu, hu'⟩ := hJ
  subst u u'
  intro τ hτ
  obtain ⟨τ_v, τ_w, hv, hw, hc⟩ := h.hcomp
  have hw' : v_dest.layout D = some τ_w := hw
  rw [hτ] at hw'
  cases hw'
  exact ⟨τ_v, hv, .symm hc⟩

theorem root_read (Ω₁ : LLBC.Env) (tmp : String) (v : LLBC.Value) :
    LLBC.EnvRead (Ω₁.cons (.named tmp) v) ⟨0, []⟩ v :=
  EnvRead.cons_zero.mpr (.base rfl rfl)

theorem WBase.hjw (h : WBase D Ω₁ Ω₂ tmp b₀ ρ v v_dest) {u u' : LLBC.Value}
    (hJ : WJ v_dest v u u') : LayoutWf D u' := by
  obtain ⟨_, hu'⟩ := hJ
  subst u'
  exact h.inv.layoutWf_read (root_read Ω₁ tmp _)

/-- A write strictly below a location of `Ω₁` keeps the root of its value. -/
theorem WBase.above (h : WBase D Ω₁ Ω₂ tmp b₀ ρ v v_dest) {ρ₁ : LLBC.Path} {u₀ u : LLBC.Value}
    {R : LLBC.PathElems} (h0 : LLBC.EnvRead Ω₁ ρ₁ u₀) (hR : ρ = ρ₁ ++ R) (hne : R ≠ [])
    (hw : LLBC.Write u₀ R v u) : SkelRoot (WRel v_dest v) u₀ u := by
  have hr : LLBC.Read u₀ R v_dest := EnvRead.split h0 (hR ▸ h.hd)
  rcases (Write.skel hw hr (.jump ⟨rfl, rfl⟩) : WRel v_dest v u₀ u).cases_root with
    hroot | ⟨hN, _⟩ | ⟨hu₀, _⟩
  · exact hroot
  · exact (hN : False).elim
  · subst hu₀
    exact absurd (Read.self_nil hr) hne

/-- Classification of the reads of the new environment. -/
theorem WBase.bw (h : WBase D Ω₁ Ω₂ tmp b₀ ρ v v_dest) {ρ' : LLBC.Path} {u : LLBC.Value}
    (hr : LLBC.EnvRead (Ω₂.cons b₀ v_dest) ρ' u) :
    (∃ X, ρ' = ⟨0, X⟩ ∧ LLBC.Read v_dest X u) ∨
      (∃ X, ρ' = shift (ρ ++ X) ∧ LLBC.Read v X u) ∨
      (∃ ρ₁, ρ' = shift ρ₁ ∧ ¬ ρ.IsPrefix ρ₁ ∧
        ∃ u₀, LLBC.EnvRead Ω₁ ρ₁ u₀ ∧ SkelRoot (WRel v_dest v) u₀ u) := by
  rcases EnvRead.cons_cases (b := b₀) hr with ⟨X, hX, hXr⟩ | ⟨ρ₁, rfl, h₁⟩
  · exact .inl ⟨X, hX, hXr⟩
  · rcases EnvWrite.read_new h.w h₁ with ⟨R, hρ, hR⟩ | ⟨u₀, hu₀, hc⟩
    · exact .inr (.inl ⟨R, by rw [hρ], hR⟩)
    · rcases hc with ⟨R, hR, hne, hw'⟩ | ⟨hu, hd⟩
      · exact .inr (.inr ⟨ρ₁, rfl, not_isPrefix_of_strict hR hne, u₀, hu₀,
          h.above hu₀ hR hne hw'⟩)
      · subst hu
        exact .inr (.inr ⟨ρ₁, rfl, hd.1, u, hu₀, .refl rfl⟩)

/-- Every old read moves along `swp` to a new read with root agreement. -/
theorem WBase.fw (h : WBase D Ω₁ Ω₂ tmp b₀ ρ v v_dest) {ρ₀ : LLBC.Path} {u₀ : LLBC.Value}
    (hr : LLBC.EnvRead (Ω₁.cons (.named tmp) v) ρ₀ u₀) :
    ∃ u, LLBC.EnvRead (Ω₂.cons b₀ v_dest) (swp ρ ρ₀) u ∧ SkelRoot (WRel v_dest v) u₀ u := by
  rcases EnvRead.cons_cases hr with ⟨X, rfl, hX⟩ | ⟨ρ₁, rfl, h₁⟩
  · rw [swp_zero, ← shift_append]
    exact ⟨u₀, ((EnvWrite.read_self h.w).append hX).shift, .refl rfl⟩
  · by_cases hp : ρ.IsPrefix ρ₁
    · have hx := Path.eq_append_of_isPrefix hp
      rw [hx] at h₁ ⊢
      rw [swp_below]
      exact ⟨u₀, EnvRead.cons_zero.mpr (EnvRead.split h.hd h₁), .refl rfl⟩
    · rw [swp_shift_of_not hp]
      obtain ⟨u, hu, hc⟩ := EnvWrite.read_old h.w h₁ hp
      refine ⟨u, hu.shift, ?_⟩
      rcases hc with ⟨R, hR, hne, hw'⟩ | ⟨hu', _⟩
      · exact h.above h₁ hR hne hw'
      · subst hu'
        exact .refl rfl

/-- Every new read maps back along `swp` with root agreement. -/
theorem WBase.hbwd (h : WBase D Ω₁ Ω₂ tmp b₀ ρ v v_dest) (ρ' : LLBC.Path) (u : LLBC.Value)
    (hr : LLBC.EnvRead (Ω₂.cons b₀ v_dest) ρ' u) :
    ∃ u₀, LLBC.EnvRead (Ω₁.cons (.named tmp) v) (swp ρ ρ') u₀ ∧
      Agree D NoNode (WJ v_dest v) u₀ u := by
  rcases h.bw hr with ⟨X, rfl, hX⟩ | ⟨X, rfl, hX⟩ | ⟨ρ₁, rfl, hnp, u₀, hu₀, hroot⟩
  · rw [swp_zero, ← shift_append]
    exact ⟨u, (h.hd.append hX).shift, .inl (.refl rfl)⟩
  · rw [swp_below]
    exact ⟨u, EnvRead.cons_zero.mpr hX, .inl (.refl rfl)⟩
  · rw [swp_shift_of_not hnp]
    exact ⟨u₀, hu₀.shift, .inl hroot⟩

/-! ## The environment invariant, except acyclicity -/

theorem WBase.hwf (h : WBase D Ω₁ Ω₂ tmp b₀ ρ v v_dest) (b : LLBC.Binder) (u : LLBC.Value)
    (hm : (b, u) ∈ (Ω₂.cons b₀ v_dest).bindings) : LayoutWf D u := by
  simp only [LLBC.Env.cons, LLBC.Env.bindings, List.filterMap_cons,
    List.mem_cons, Prod.mk.injEq] at hm
  rcases hm with ⟨_, rfl⟩ | hm
  · exact h.inv.layoutWf_read h.hd.shift
  · obtain ⟨u₀, hu₀, he⟩ := elemsSkel_bindings_bwd
      (EnvWrite.skel h.hd h.w (.jump ⟨rfl, rfl⟩) : EnvSkel NoNode (WJ v_dest v) Ω₁ Ω₂) hm
    refine he.layoutWf (NoNode.nodeStep D) h.hjl h.hjw (h.inv.layoutWf b u₀ ?_)
    simp only [LLBC.Env.cons, LLBC.Env.bindings, List.filterMap_cons, List.mem_cons]
    exact .inr hu₀

theorem WBase.hlinkL (h : WBase D Ω₁ Ω₂ tmp b₀ ρ v v_dest) (ρ' : LLBC.Path)
    (v_l v'_l : LLBC.Value) (ρ_b : LLBC.Path) (v_b : LLBC.Value) (ℓ' : LLBC.LoanId)
    (_ : LLBC.EnvRead (Ω₂.cons b₀ v_dest) ρ' v'_l) (hex : exclusiveLoan v'_l = some ℓ')
    (_ : LLBC.EnvRead (Ω₁.cons (.named tmp) v) (swp ρ ρ') v_l)
    (hag : Agree D NoNode (WJ v_dest v) v_l v'_l)
    (hb : LLBC.EnvRead (Ω₁.cons (.named tmp) v) ρ_b v_b) (hlink : Linked D v_l v_b) :
    ∃ ρ'_b v'_b, LLBC.EnvRead (Ω₂.cons b₀ v_dest) ρ'_b v'_b ∧ Linked D v'_l v'_b := by
  rcases hag with hroot | ⟨_, hN, _⟩ | ⟨τ, hbot, _⟩
  · obtain ⟨u, hu, hroot_b⟩ := h.fw hb
    exact ⟨_, u, hu, Linked.skelRoot (NoNode.nodeStep D) h.hjl hroot hroot_b hlink⟩
  · exact (hN : False).elim
  · subst hbot
    cases hex

theorem WBase.hlinkB (h : WBase D Ω₁ Ω₂ tmp b₀ ρ v v_dest) (ρ' : LLBC.Path)
    (v_b v'_b : LLBC.Value) (ρ_l : LLBC.Path) (v_l : LLBC.Value) (ℓ' : LLBC.LoanId)
    (_ : LLBC.EnvRead (Ω₂.cons b₀ v_dest) ρ' v'_b) (hex : exclusive v'_b = some ℓ')
    (_ : LLBC.EnvRead (Ω₁.cons (.named tmp) v) (swp ρ ρ') v_b)
    (hag : Agree D NoNode (WJ v_dest v) v_b v'_b)
    (hl : LLBC.EnvRead (Ω₁.cons (.named tmp) v) ρ_l v_l) (hlink : Linked D v_l v_b) :
    ∃ ρ'_l v'_l, LLBC.EnvRead (Ω₂.cons b₀ v_dest) ρ'_l v'_l ∧ Linked D v'_l v'_b := by
  rcases hag with hroot | ⟨_, hN, _⟩ | ⟨τ, hbot, _⟩
  · obtain ⟨u, hu, hroot_l⟩ := h.fw hl
    exact ⟨_, u, hu, Linked.skelRoot (NoNode.nodeStep D) h.hjl hroot_l hroot hlink⟩
  · exact (hN : False).elim
  · subst hbot
    cases hex

/-- `EnvInv` of the new environment, given its acyclicity. -/
theorem WBase.envInv (h : WBase D Ω₁ Ω₂ tmp b₀ ρ v v_dest)
    (hacyc : ∀ ℓ k, BorrowDep (Ω₂.cons b₀ v_dest) ℓ ℓ k → 0 < k) :
    EnvInv D (Ω₂.cons b₀ v_dest) :=
  EnvInv.corrA (Agree.ops (NoNode.nodeStep D) h.hjl) (swp ρ) h.inv h.hwf h.hbwd
    (fun _ _ _ _ _ _ he => swp_inj he) h.hlinkL h.hlinkB hacyc

/-! ### The store instances -/

theorem WSetup.hjl (h : WSetup D Ω₁ Ω₂ tmp ρ v v_dest) {u u' : LLBC.Value}
    (hJ : WJ v_dest v u u') : LayRel D u u' :=
  h.base.hjl hJ

theorem WSetup.above (h : WSetup D Ω₁ Ω₂ tmp ρ v v_dest) {ρ₁ : LLBC.Path} {u₀ u : LLBC.Value}
    {R : LLBC.PathElems} (h0 : LLBC.EnvRead Ω₁ ρ₁ u₀) (hR : ρ = ρ₁ ++ R) (hne : R ≠ [])
    (hw : LLBC.Write u₀ R v u) : SkelRoot (WRel v_dest v) u₀ u :=
  h.base.above h0 hR hne hw

theorem WSetup.bw (h : WSetup D Ω₁ Ω₂ tmp ρ v v_dest) {ρ' : LLBC.Path} {u : LLBC.Value}
    (hr : LLBC.EnvRead (Ω₂.pushAnon v_dest) ρ' u) :
    (∃ X, ρ' = ⟨0, X⟩ ∧ LLBC.Read v_dest X u) ∨
      (∃ X, ρ' = shift (ρ ++ X) ∧ LLBC.Read v X u) ∨
      (∃ ρ₁, ρ' = shift ρ₁ ∧ ¬ ρ.IsPrefix ρ₁ ∧
        ∃ u₀, LLBC.EnvRead Ω₁ ρ₁ u₀ ∧ SkelRoot (WRel v_dest v) u₀ u) :=
  h.base.bw hr

theorem WSetup.fw (h : WSetup D Ω₁ Ω₂ tmp ρ v v_dest) {ρ₀ : LLBC.Path} {u₀ : LLBC.Value}
    (hr : LLBC.EnvRead (Ω₁.cons (.named tmp) v) ρ₀ u₀) :
    ∃ u, LLBC.EnvRead (Ω₂.pushAnon v_dest) (swp ρ ρ₀) u ∧ SkelRoot (WRel v_dest v) u₀ u :=
  h.base.fw hr

theorem WSetup.hbwd (h : WSetup D Ω₁ Ω₂ tmp ρ v v_dest) (ρ' : LLBC.Path) (u : LLBC.Value)
    (hr : LLBC.EnvRead (Ω₂.pushAnon v_dest) ρ' u) :
    ∃ u₀, LLBC.EnvRead (Ω₁.cons (.named tmp) v) (swp ρ ρ') u₀ ∧
      Agree D NoNode (WJ v_dest v) u₀ u :=
  h.base.hbwd ρ' u hr

theorem WSetup.envInv (h : WSetup D Ω₁ Ω₂ tmp ρ v v_dest)
    (hacyc : ∀ ℓ k, BorrowDep (Ω₂.pushAnon v_dest) ℓ ℓ k → 0 < k) :
    EnvInv D (Ω₂.pushAnon v_dest) :=
  h.base.envInv hacyc

/-! ## Acyclicity

A new zero-weight dependency that does not cross into the stored value is an old
one. A crossing dependency starts at a loan whose σ entry is outside the pending
block `φ` (its borrow content is located above the destination, whose PL location is
outside `φ`) and ends at a loan of the stored value, whose σ entry is in `φ`. Old
zero-weight dependencies keep σ entries in `φ` (`locUnique`), so no zero-weight cycle
can use a crossing dependency. -/

theorem pathDerefCount_append' (P Q : LLBC.PathElems) :
    pathDerefCount (P ++ Q) = pathDerefCount P + pathDerefCount Q := by
  simp [pathDerefCount]

/-- PL projection of a zero-weight LLBC path: fields are kept, loans dropped. -/
def plOf : LLBC.PathElems → PathElems
  | [] => []
  | .field i :: P => .field i :: plOf P
  | _ :: P => plOf P

theorem TransparentLoan.of_read {u m : LLBC.Value} (h : LLBC.Read u [.loan] m) :
    TransparentLoan u := by
  cases h with
  | base hP => cases hP
  | shrLoan hv _ _ => exact .inl ⟨_, _, hv⟩
  | resLoan hv _ _ => exact .inr (.inl ⟨_, _, _, hv⟩)
  | cyclicResLoan hv _ _ => exact .inr (.inr ⟨_, _, _, hv⟩)
  | derefBox _ hP | mutBorrow _ hP | cyclicMutBorrow _ hP | fieldTuple _ _ hP
  | fieldAdt _ _ hP => cases hP

/-- Locations along a zero-weight path. -/
theorem Loc.zeroPath {Ω_l : Env} {Ω : LLBC.Env} {σ : IdSubst} (P : LLBC.PathElems) :
    ∀ {a : LLBC.Path} {q : Path} {w : LLBC.Value}, Loc Ω_l Ω σ a q →
      LLBC.EnvRead Ω (a ++ P) w → pathDerefCount P = 0 → Loc Ω_l Ω σ (a ++ P) (q ++ plOf P) := by
  induction P with
  | nil =>
      intro a q w hl _ _
      rw [Sim.Path.append_nil]
      show Loc Ω_l Ω σ a (q ++ ([] : PathElems))
      rw [PPath.append_nil]
      exact hl
  | cons e P ih =>
      intro a q w hl hr hd
      rw [pathDerefCount_cons] at hd
      have hr' : LLBC.EnvRead Ω (a ++ [e] ++ P) w := by
        rw [Sim.Path.append_assoc]
        exact hr
      obtain ⟨u, hu, hux⟩ := EnvRead.prefix hr
      obtain ⟨m, hm, _⟩ := Read.split (P := [e]) hux
      cases e with
      | field i =>
          have := ih (.field hl hu (HasField.of_read hm) rfl rfl) hr' (by omega)
          rw [Sim.Path.append_assoc, PPath.append_assoc] at this
          exact this
      | loan =>
          have := ih (.transparentLoan hl hu (TransparentLoan.of_read hm) rfl) hr' (by omega)
          rw [Sim.Path.append_assoc] at this
          exact this
      | deref => simp [derefCount] at hd
      | cycle => simp [derefCount] at hd

theorem swp_append (ρ x : LLBC.Path) (P : LLBC.PathElems)
    (hP : ∀ P₁ P₂, P = P₁ ++ P₂ → P₁ ≠ [] → x ++ P₁ ≠ shift ρ) :
    swp ρ (x ++ P) = swp ρ x ++ P := by
  induction P using List.reverseRecOn with
  | nil => rw [Sim.Path.append_nil, Sim.Path.append_nil]
  | append_singleton Q e ih =>
      have hQ : swp ρ (x ++ Q) = swp ρ x ++ Q :=
        ih fun P₁ P₂ hP₁ hne => hP P₁ (P₂ ++ [e]) (by rw [hP₁, List.append_assoc]) hne
      rw [← Sim.Path.append_assoc, swp_snoc _ _ _ (by
        rw [Sim.Path.append_assoc]
        exact hP (Q ++ [e]) [] (by simp) (by simp)), hQ, Sim.Path.append_assoc]

theorem current_read {u c : LLBC.Value} {ℓ : LLBC.LoanId} (h : current u = some (ℓ, c)) :
    ∃ e, LLBC.Read u [e] c := by
  cases u with
  | mutBorrow ℓ' w =>
      simp only [current, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      exact ⟨_, .mutBorrow rfl rfl (.base rfl rfl)⟩
  | cyclicMutBorrow ℓ' τ w =>
      simp only [current, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      exact ⟨_, .cyclicMutBorrow rfl rfl (.base rfl rfl)⟩
  | resLoan ℓ' w τ =>
      simp only [current, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      exact ⟨_, .resLoan rfl rfl (.base rfl rfl)⟩
  | cyclicResLoan ℓ' τ w =>
      simp only [current, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      exact ⟨_, .cyclicResLoan rfl rfl (.base rfl rfl)⟩
  | lit | tuple | mutLoan | cyclicMutLoan | resBorrow | cyclicResBorrow | shrLoan | shrBorrow
  | box | adt | bot | fnPtr => cases h

theorem current_read_eq {u c x : LLBC.Value} {ℓ : LLBC.LoanId} {e : LLBC.PathElem}
    (h : current u = some (ℓ, c)) (hr : LLBC.Read u [e] x) : x = c := by
  obtain ⟨j, hj, _, hx⟩ := read_cons_inv hr
  have hch := current_children h
  simp only [hch, List.length_singleton, Nat.lt_one_iff] at hj
  subst hj
  rw [read_nil_inv hx]
  simp [hch]

/-- The content of a borrow-like holder is located at the σ entry of its loan. -/
theorem Loc.content {Ω_l : Env} {Ω : LLBC.Env} {σ : IdSubst} {ρ_h : LLBC.Path}
    {u c : LLBC.Value} {ℓ : LLBC.LoanId} {e : LLBC.PathElem} {p : Path}
    (hu : LLBC.EnvRead Ω ρ_h u) (hc : current u = some (ℓ, c)) (hr : LLBC.Read u [e] c)
    (hp : σ.loan ℓ = some p) : Loc Ω_l Ω σ (ρ_h ++ [e]) p := by
  cases u with
  | mutBorrow ℓ' w =>
      simp only [current, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      cases hr with
      | mutBorrow hv hP _ =>
          cases hP
          exact .mutBorrow hu hp rfl
      | base hP | derefBox hv | shrLoan hv | cyclicMutBorrow hv | resLoan hv | cyclicResLoan hv
      | fieldTuple hv | fieldAdt hv => first | cases hP | cases hv
  | cyclicMutBorrow ℓ' τ w =>
      simp only [current, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      cases hr with
      | cyclicMutBorrow hv hP _ =>
          cases hP
          exact .cyclicMutBorrow hu hp rfl
      | base hP | derefBox hv | shrLoan hv | mutBorrow hv | resLoan hv | cyclicResLoan hv
      | fieldTuple hv | fieldAdt hv => first | cases hP | cases hv
  | resLoan ℓ' w τ =>
      simp only [current, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      cases hr with
      | resLoan hv hP _ =>
          cases hP
          exact .transparentLoan (.loan hu rfl hp) hu (.inr (.inl ⟨_, _, _, rfl⟩)) rfl
      | base hP | derefBox hv | shrLoan hv | mutBorrow hv | cyclicMutBorrow hv | cyclicResLoan hv
      | fieldTuple hv | fieldAdt hv => first | cases hP | cases hv
  | cyclicResLoan ℓ' τ w =>
      simp only [current, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      cases hr with
      | cyclicResLoan hv hP _ =>
          cases hP
          exact .transparentLoan (.loan hu rfl hp) hu (.inr (.inr ⟨_, _, _, rfl⟩)) rfl
      | base hP | derefBox hv | shrLoan hv | mutBorrow hv | cyclicMutBorrow hv | resLoan hv
      | fieldTuple hv | fieldAdt hv => first | cases hP | cases hv
  | lit | tuple | mutLoan | cyclicMutLoan | resBorrow | cyclicResBorrow | shrLoan | shrBorrow
  | box | adt | bot | fnPtr => cases hc

theorem exclusiveLoan_loan {w : LLBC.Value} {ℓ : LLBC.LoanId} (h : exclusiveLoan w = some ℓ) :
    loan w = some ℓ := by
  cases w with
  | mutLoan | cyclicMutLoan | resLoan | cyclicResLoan => exact h
  | lit | tuple | mutBorrow | cyclicMutBorrow | resBorrow | cyclicResBorrow | shrLoan
  | shrBorrow | box | adt | bot | fnPtr => cases h

section Acyclic

variable {Ω_l : Env} {σ : IdSubst} {φ : BlockId}

/-- The σ entry of `ℓ` is in the pending block. -/
def InPend (σ : IdSubst) (φ : BlockId) (ℓ : LLBC.LoanId) : Prop :=
  ∃ p, σ.loan ℓ = some p ∧ p.id_block = φ

/-- Old zero-weight dependencies keep σ entries in the pending block. -/
theorem InPend.dep (hsep : Separated Ω_l Ω σ)
    (hσl : ∀ m q X ℓ, Loc Ω_l Ω σ m q → LLBC.EnvRead Ω m X → Sim.loan X = some ℓ →
      ∃ p, σ.loan ℓ = some p)
    {ℓ ℓ' : LLBC.LoanId} {k : Nat} (hd : BorrowDep Ω ℓ ℓ' k) (hk : k = 0)
    (hp : InPend σ φ ℓ) : InPend σ φ ℓ' := by
  induction hd with
  | borrow _ _ _ _ hk' =>
      subst hk
      omega
  | @loan ℓ₁ ℓ₂ k₁ ρ_h Pi v_b c w hread hcur hpath hex hk' =>
      subst hk
      obtain ⟨p, hσp, hpφ⟩ := hp
      obtain ⟨e, he⟩ := current_read hcur
      have hcl : Loc Ω_l Ω σ (ρ_h ++ [e]) p := Loc.content hread hcur he hσp
      have hcr : LLBC.EnvRead Ω (ρ_h ++ [e]) c := hread.append he
      have htr : LLBC.EnvRead Ω (ρ_h ++ [e] ++ Pi) w := hcr.append hpath
      have hlt := Loc.zeroPath Pi hcl htr hk'.symm
      obtain ⟨p', hp'⟩ := hσl _ _ _ _ hlt htr (exclusiveLoan_loan hex)
      have := hsep.locUnique _ _ _ hlt (.loan htr (exclusiveLoan_loan hex) hp')
      refine ⟨p', hp', ?_⟩
      rw [← this]
      exact hpφ
  | trans _ _ hn ih₁ ih₂ =>
      subst hk
      exact ih₂ (by omega) (ih₁ (by omega) hp)

end Acyclic

theorem swp_of_not {ρ x : LLBC.Path} (hpos : x.pos ≠ 0) (h : ¬ (shift ρ).IsPrefix x) :
    swp ρ x = x := by
  unfold swp
  rw [if_neg hpos]
  exact reloc_of_not h

section AcyclicW

variable {Ω_l : Env} {σ : IdSubst} {φ : BlockId} {π : Path}

/-- The new environment of the store is acyclic. -/
theorem WBase.acyclic (h : WBase D Ω₁ Ω₂ tmp b₀ ρ v v_dest)
    (hsep : Separated (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ)
    (hσl : ∀ m q X ℓ, Loc (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ m q →
      LLBC.EnvRead (Ω₁.cons (.named tmp) v) m X → Sim.loan X = some ℓ → ∃ p, σ.loan ℓ = some p)
    (hπ : Loc (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ (shift ρ) π)
    (hπφ : π.id_block ≠ φ) :
    ∀ ℓ k, BorrowDep (Ω₂.cons b₀ v_dest) ℓ ℓ k → 0 < k := by
  have key : ∀ ℓ ℓ' k, BorrowDep (Ω₂.cons b₀ v_dest) ℓ ℓ' k → k = 0 →
      BorrowDep (Ω₁.cons (.named tmp) v) ℓ ℓ' 0 ∨ (InPend σ φ ℓ' ∧ ¬ InPend σ φ ℓ) := by
    intro ℓ ℓ' k hd
    induction hd with
    | borrow _ _ _ _ hk =>
        intro h0
        omega
    | @loan ℓ₁ ℓ₂ k₁ ρ_h Pi u_h c w hread hcur hpath hex hk =>
        intro h0
        subst h0
        obtain ⟨e, he⟩ := current_read hcur
        have hcr : LLBC.EnvRead (Ω₂.cons b₀ v_dest) (ρ_h ++ [e]) c := hread.append he
        have htr : LLBC.EnvRead (Ω₂.cons b₀ v_dest) (ρ_h ++ [e] ++ Pi) w := hcr.append hpath
        by_cases hx : ∃ P₁ P₂, Pi = P₁ ++ P₂ ∧ ρ_h ++ [e] ++ P₁ = shift ρ
        · obtain ⟨P₁, P₂, hPi, hP₁⟩ := hx
          have hd₀ : pathDerefCount P₁ + pathDerefCount P₂ = 0 := by
            rw [← pathDerefCount_append', ← hPi]
            exact hk.symm
          refine .inr ⟨?_, ?_⟩
          · have ht : ρ_h ++ [e] ++ Pi = shift (ρ ++ P₂) := by
              rw [hPi, ← Sim.Path.append_assoc, hP₁, shift_append]
            obtain ⟨w₀, hw₀, hag⟩ := h.hbwd _ _ htr
            rw [ht, swp_below] at hw₀
            have hex₀ := hag.exclusiveLoan hex
            have hl0 : Loc (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ ⟨0, []⟩ ⟨φ, []⟩ :=
              .binder (.here rfl rfl rfl) rfl rfl
            have hlt := Loc.zeroPath P₂ hl0 (w := w₀) hw₀ (by omega)
            obtain ⟨p', hp'⟩ := hσl _ _ _ _ hlt hw₀ (exclusiveLoan_loan hex₀)
            have he' := hsep.locUnique _ _ _ hlt (.loan hw₀ (exclusiveLoan_loan hex₀) hp')
            refine ⟨p', hp', ?_⟩
            rw [← he']
            rfl
          · rintro ⟨p, hp, hpφ⟩
            have hshift : shift ρ = ρ_h ++ (e :: P₁) := by
              rw [← hP₁, Sim.Path.append_assoc]
              rfl
            have hnp : ¬ (shift ρ).IsPrefix ρ_h := not_isPrefix_of_strict hshift (by simp)
            have hpos : ρ_h.pos ≠ 0 := by
              have := congrArg LLBC.Path.pos hshift
              simp only [shift] at this
              change ρ.pos + 1 = ρ_h.pos at this
              omega
            obtain ⟨u₀, hu₀, hag⟩ := h.hbwd _ _ hread
            rw [swp_of_not hpos hnp] at hu₀
            obtain ⟨c₀, hcur₀, _⟩ := hag.current hcur
            have hold : LLBC.EnvRead (Ω₁.cons (.named tmp) v) (ρ_h ++ [e] ++ P₁) v_dest := by
              rw [hP₁]
              exact h.hd.shift
            obtain ⟨m, hm, _⟩ := EnvRead.prefix hold
            have hre : LLBC.Read u₀ [e] m := EnvRead.split hu₀ hm
            have hmc := current_read_eq hcur₀ hre
            subst hmc
            have hcl := Loc.content hu₀ hcur₀ hre hp (Ω_l := .binding tmp φ :: Ω_l)
            have hlt := Loc.zeroPath P₁ hcl hold (by omega)
            rw [hP₁] at hlt
            have he' := hsep.locUnique _ _ _ hlt hπ
            apply hπφ
            rw [← he', ← hpφ]
            rfl
        · have hcne : ρ_h ++ [e] ≠ shift ρ := fun he' =>
            hx ⟨[], Pi, rfl, by rw [Sim.Path.append_nil]; exact he'⟩
          have hsc : swp ρ (ρ_h ++ [e]) = swp ρ ρ_h ++ [e] := swp_snoc _ _ _ hcne
          have hst : swp ρ (ρ_h ++ [e] ++ Pi) = swp ρ (ρ_h ++ [e]) ++ Pi :=
            swp_append _ _ _ (fun P₁ P₂ hPi _ he' => hx ⟨P₁, P₂, hPi, he'⟩)
          obtain ⟨u₀, hu₀, hag⟩ := h.hbwd _ _ hread
          obtain ⟨c₀, hcur₀, _⟩ := hag.current hcur
          obtain ⟨w₀, hw₀, hagw⟩ := h.hbwd _ _ htr
          obtain ⟨m, hm, _⟩ := h.hbwd _ _ hcr
          rw [hst, hsc] at hw₀
          rw [hsc] at hm
          have hre : LLBC.Read u₀ [e] m := EnvRead.split hu₀ hm
          have hmc := current_read_eq hcur₀ hre
          subst hmc
          exact .inl (.loan hu₀ hcur₀ (EnvRead.split hm hw₀) (hagw.exclusiveLoan hex) hk)
    | trans _ _ hn ih₁ ih₂ =>
        intro h0
        rcases ih₁ (by omega) with h₁ | ⟨hp₁, hn₁⟩
        · rcases ih₂ (by omega) with h₂ | ⟨hp₂, hn₂⟩
          · exact .inl (.trans h₁ h₂ rfl)
          · exact .inr ⟨hp₂, fun hp => hn₂ (InPend.dep hsep hσl h₁ rfl hp)⟩
        · rcases ih₂ (by omega) with h₂ | ⟨_, hn₂⟩
          · exact .inr ⟨InPend.dep hsep hσl h₂ rfl hp₁, hn₁⟩
          · exact absurd hp₁ hn₂
  intro ℓ k hd
  by_contra hk
  rcases key ℓ ℓ k hd (by omega) with h₀ | ⟨hp, hn⟩
  · exact absurd (h.inv.acyclic ℓ 0 h₀) (Nat.lt_irrefl 0)
  · exact hn hp

theorem WSetup.acyclic (h : WSetup D Ω₁ Ω₂ tmp ρ v v_dest)
    (hsep : Separated (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ)
    (hσl : ∀ m q X ℓ, Loc (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ m q →
      LLBC.EnvRead (Ω₁.cons (.named tmp) v) m X → Sim.loan X = some ℓ → ∃ p, σ.loan ℓ = some p)
    (hπ : Loc (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ (shift ρ) π)
    (hπφ : π.id_block ≠ φ) :
    ∀ ℓ k, BorrowDep (Ω₂.pushAnon v_dest) ℓ ℓ k → 0 < k :=
  h.base.acyclic hsep hσl hπ hπφ

end AcyclicW

/-! ## Locations after the store -/

/-- PL locations in the pending block `φ` move below the destination `π`. -/
def rl (φ : BlockId) (π q : Path) : Path := if q.id_block = φ then π ++ q.projs else q

theorem rl_of_ne {φ : BlockId} {π q : Path} (h : q.id_block ≠ φ) : rl φ π q = q := by
  unfold rl
  rw [if_neg h]

theorem rl_of_eq {φ : BlockId} {π : Path} (Y : PathElems) : rl φ π ⟨φ, Y⟩ = π ++ Y := by
  unfold rl
  rw [if_pos rfl]

theorem rl_append (φ : BlockId) (π q : Path) (P : PathElems) :
    rl φ π (q ++ P) = rl φ π q ++ P := by
  unfold rl
  have hb : (q ++ P).id_block = q.id_block := rfl
  by_cases h : q.id_block = φ
  · rw [hb, if_pos h, if_pos h]
    exact (PPath.append_assoc π q.projs P).symm
  · rw [hb, if_neg h, if_neg h]

/-- σ with the loans located in `φ` moved below `π`. -/
def relσ (σ : IdSubst) (φ : BlockId) (π : Path) : IdSubst where
  box := σ.box
  loan ℓ := (σ.loan ℓ).map (rl φ π)
  box_inj := σ.box_inj

theorem relσ_loan {σ : IdSubst} {φ : BlockId} {π q : Path} {ℓ : LLBC.LoanId}
    (h : (relσ σ φ π).loan ℓ = some q) : ∃ q₀, σ.loan ℓ = some q₀ ∧ q = rl φ π q₀ := by
  obtain ⟨q₀, h₀, he⟩ := Option.map_eq_some_iff.mp h
  exact ⟨q₀, h₀, he.symm⟩

theorem swp_anc {ρ x : LLBC.Path} {e : LLBC.PathElem} (h : x ++ [e] = shift ρ) : swp ρ x = x := by
  refine swp_of_not ?_ ?_
  · have := congrArg LLBC.Path.pos h
    change x.pos = ρ.pos + 1 at this
    omega
  · exact not_isPrefix_of_strict h.symm (by simp)

theorem swp_self (ρ : LLBC.Path) : swp ρ (shift ρ) = ⟨0, []⟩ := by
  have := swp_below ρ []
  rwa [Sim.Path.append_nil] at this

theorem MatchedBinder.mem {x : String} {id_block : BlockId} {Ω_l : Env}
    {es : List LLBC.EnvElem} {i : Nat} (h : MatchedBinder x id_block Ω_l es i) :
    EnvElem.binding x id_block ∈ Ω_l := by
  induction h with
  | here hl =>
      subst hl
      exact List.mem_cons_self ..
  | frame hl _ _ _ ih =>
      subst hl
      exact List.mem_cons_of_mem _ ih
  | binder hl _ _ _ ih =>
      subst hl
      exact List.mem_cons_of_mem _ ih
  | anon _ _ _ ih => exact ih

section Locs

variable {Ω_l : Env} {σ : IdSubst} {φ : BlockId} {π : Path}

/-- Any old location of the destination maps, through `rl`, to the location of the
    pending root. -/
theorem WSetup.enter (hsep : Separated (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ)
    (hπ : Loc (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ (shift ρ) π)
    (hπφ : π.id_block ≠ φ) {q₀' : Path}
    (h' : Loc (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ (shift ρ) q₀') :
    ∃ q₀, Loc (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ (swp ρ (shift ρ)) q₀ ∧
      rl φ π q₀' = rl φ π q₀ := by
  cases hsep.locUnique _ _ _ h' hπ
  refine ⟨⟨φ, []⟩, by rw [swp_self]; exact .binder (.here rfl rfl rfl) rfl rfl, ?_⟩
  rw [rl_of_ne hπφ, rl_of_eq, PPath.append_nil]

/-- Every new location is the relocation of the old location at the swapped
    path. -/
theorem WSetup.loc_bwd (h : WSetup D Ω₁ Ω₂ tmp ρ v v_dest)
    (hsep : Separated (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ)
    (hπ : Loc (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ (shift ρ) π)
    (hπφ : π.id_block ≠ φ) {ρ' : LLBC.Path} {q : Path}
    (hl : Loc Ω_l (Ω₂.pushAnon v_dest) (relσ σ φ π) ρ' q) :
    ∃ q₀, Loc (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ (swp ρ ρ') q₀ ∧
      q = rl φ π q₀ := by
  have hφΩ : ∀ x i, EnvElem.binding x i ∈ Ω_l → i ≠ φ := by
    intro x i hm hi
    subst hi
    have hnd := hsep.blocksDistinct
    rw [List.filterMap_cons] at hnd
    exact (List.nodup_cons.mp hnd).1 (List.mem_filterMap.mpr ⟨_, hm, rfl⟩)
  have hbox : ∀ b i, σ.box b = some i → i ≠ φ := by
    intro b i hb hi
    subst hi
    exact hsep.boxFresh b _ tmp hb (List.mem_cons_self ..)
  induction hl with
  | @binder ρ₀ q₀ x id_block i hm hρ hq =>
      subst hρ hq
      cases hm with
      | here h1 h2 => cases h2
      | frame h1 h2 => cases h2
      | binder h1 h2 => cases h2
      | @anon _ _ Ω'_r _ i' v_r h2 hm' hi =>
          cases h2
          subst hi
          have hm₀ : MatchedBinder x id_block Ω_l Ω₁.elems i' :=
            hm'.skel_bwd (EnvWrite.skel h.hd h.w (.jump ⟨rfl, rfl⟩) :
              EnvSkel NoNode (WJ v_dest v) Ω₁ Ω₂)
          have hold : Loc (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ
              (shift ⟨i', []⟩) ⟨id_block, []⟩ := .binder (.binder rfl rfl hm₀ rfl) rfl rfl
          by_cases hp : ρ.IsPrefix ⟨i', []⟩
          · have hρ : ρ = ⟨i', []⟩ := by
              obtain ⟨hpos, hpr⟩ := hp
              obtain ⟨j, P⟩ := ρ
              simp only at hpos hpr
              subst hpos
              rw [List.prefix_nil.mp hpr]
            subst hρ
            obtain ⟨q₀, hq₀, he⟩ := WSetup.enter hsep hπ hπφ hold
            refine ⟨q₀, hq₀, ?_⟩
            rw [← he, rl_of_ne (hφΩ _ _ (hm₀.mem))]
          · refine ⟨_, by rw [show (⟨i' + 1, []⟩ : LLBC.Path) = shift ⟨i', []⟩ from rfl,
              swp_shift_of_not hp]; exact hold, ?_⟩
            rw [rl_of_ne (hφΩ _ _ (hm₀.mem))]
  | loan hread hloan hσ =>
      obtain ⟨q₀, hq₀, hq⟩ := relσ_loan hσ
      obtain ⟨u₀, hu₀, hag⟩ := h.hbwd _ _ hread
      exact ⟨q₀, .loan hu₀ (hag.loan hloan) hq₀, hq⟩
  | @mutBorrow ρ_b ρ' q ℓ w hread hσ hρ =>
      subst hρ
      obtain ⟨q₀, hq₀, hq⟩ := relσ_loan hσ
      obtain ⟨u₀, hu₀, hag⟩ := h.hbwd _ _ hread
      obtain ⟨x, hx, _⟩ := hag.mutBorrow
      subst hx
      by_cases he : ρ_b ++ [LLBC.PathElem.deref] = shift ρ
      · rw [swp_anc he] at hu₀
        rw [he]
        have hl' : Loc (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ
            (ρ_b ++ [LLBC.PathElem.deref]) q₀ := .mutBorrow hu₀ hq₀ rfl
        rw [he] at hl'
        obtain ⟨q₁, hq₁, he'⟩ := WSetup.enter hsep hπ hπφ hl'
        exact ⟨q₁, hq₁, hq.trans he'⟩
      · rw [swp_snoc _ _ _ he]
        exact ⟨q₀, .mutBorrow hu₀ hq₀ rfl, hq⟩
  | @cyclicMutBorrow ρ_b ρ' q ℓ τ w hread hσ hρ =>
      subst hρ
      obtain ⟨q₀, hq₀, hq⟩ := relσ_loan hσ
      obtain ⟨u₀, hu₀, hag⟩ := h.hbwd _ _ hread
      obtain ⟨x, hx, _⟩ := hag.cyclicMutBorrow
      subst hx
      by_cases he : ρ_b ++ [LLBC.PathElem.cycle] = shift ρ
      · rw [swp_anc he] at hu₀
        rw [he]
        have hl' : Loc (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ
            (ρ_b ++ [LLBC.PathElem.cycle]) q₀ := .cyclicMutBorrow hu₀ hq₀ rfl
        rw [he] at hl'
        obtain ⟨q₁, hq₁, he'⟩ := WSetup.enter hsep hπ hπφ hl'
        exact ⟨q₁, hq₁, hq.trans he'⟩
      · rw [swp_snoc _ _ _ he]
        exact ⟨q₀, .cyclicMutBorrow hu₀ hq₀ rfl, hq⟩
  | @box ρ_b ρ' q b w i hread hσ₁ hρ hq =>
      subst hρ hq
      have hσ : σ.box b = some i := hσ₁
      obtain ⟨u₀, hu₀, hag⟩ := h.hbwd _ _ hread
      obtain ⟨x, hx, _⟩ := hag.box
      subst hx
      by_cases he : ρ_b ++ [LLBC.PathElem.deref] = shift ρ
      · rw [swp_anc he] at hu₀
        rw [he]
        have hl' : Loc (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ
            (ρ_b ++ [LLBC.PathElem.deref]) ⟨i, []⟩ := .box hu₀ hσ rfl rfl
        rw [he] at hl'
        obtain ⟨q₁, hq₁, he'⟩ := WSetup.enter hsep hπ hπφ hl'
        refine ⟨q₁, hq₁, ?_⟩
        rw [← he', rl_of_ne (hbox _ _ hσ)]
      · rw [swp_snoc _ _ _ he]
        exact ⟨_, .box hu₀ hσ rfl rfl, by rw [rl_of_ne (hbox _ _ hσ)]⟩
  | @field ρ₁ ρ₂ q₁ q₂ u i _ hread hf hρ hq ih =>
      subst hρ hq
      obtain ⟨q₀, hq₀, hq⟩ := ih
      obtain ⟨u₀, hu₀, hag⟩ := h.hbwd _ _ hread
      by_cases he : ρ₁ ++ [LLBC.PathElem.field i] = shift ρ
      · rw [swp_anc he] at hq₀ hu₀
        rw [he]
        have hl' : Loc (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ
            (ρ₁ ++ [LLBC.PathElem.field i]) (q₀ ++ [PathElem.field i]) :=
          .field hq₀ hu₀ (hag.hasField hf) rfl rfl
        rw [he] at hl'
        obtain ⟨q₂, hq₂, he'⟩ := WSetup.enter hsep hπ hπφ hl'
        refine ⟨q₂, hq₂, ?_⟩
        rw [← he', hq, rl_append]
      · rw [swp_snoc _ _ _ he]
        exact ⟨_, .field hq₀ hu₀ (hag.hasField hf) rfl rfl, by rw [hq, rl_append]⟩
  | @transparentLoan ρ₁ ρ₂ q₁ u _ hread ht hρ ih =>
      subst hρ
      obtain ⟨q₀, hq₀, hq⟩ := ih
      obtain ⟨u₀, hu₀, hag⟩ := h.hbwd _ _ hread
      by_cases he : ρ₁ ++ [LLBC.PathElem.loan] = shift ρ
      · rw [swp_anc he] at hq₀ hu₀
        rw [he]
        have hl' : Loc (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ
            (ρ₁ ++ [LLBC.PathElem.loan]) q₀ := .transparentLoan hq₀ hu₀ (hag.transparentLoan ht) rfl
        rw [he] at hl'
        obtain ⟨q₂, hq₂, he'⟩ := WSetup.enter hsep hπ hπφ hl'
        exact ⟨q₂, hq₂, hq.trans he'⟩
      · rw [swp_snoc _ _ _ he]
        exact ⟨_, .transparentLoan hq₀ hu₀ (hag.transparentLoan ht) rfl, hq⟩

end Locs

/-! ## In-place paths around the destination -/

theorem ConcreteCell.loan {u : LLBC.Value} (h : ConcreteCell u) : loan u = none := by
  cases u with
  | mutLoan | cyclicMutLoan | shrLoan | resLoan | cyclicResLoan => exact h.elim
  | lit | tuple | mutBorrow | cyclicMutBorrow | resBorrow | cyclicResBorrow | shrBorrow
  | box | adt | bot | fnPtr => rfl

theorem IPElems.deref_zero {X : LLBC.PathElems} (h : IPElems X) : pathDerefCount X = 0 := by
  induction X with
  | nil => rfl
  | cons e X ih =>
      rw [pathDerefCount_cons, ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))]
      have he := h e (List.mem_cons_self ..)
      cases e with
      | field => rfl
      | loan => rfl
      | deref => exact he.elim
      | cycle => exact he.elim

theorem plOf_cons_field (i : Nat) (X : LLBC.PathElems) :
    plOf (.field i :: X) = .field i :: plOf X := rfl

theorem plOf_cons_loan (X : LLBC.PathElems) : plOf (.loan :: X) = plOf X := rfl

section InReg

variable {Ω : LLBC.Env} {Ω₀ : LLBC.Env} {x : LLBC.Path} {u₀ : LLBC.Value}

/-- In-place paths from the region of an overwritable value stay in the region, along
    its fields and loans. -/
theorem InPlace.inRegPath (hx : LLBC.EnvRead Ω x u₀) (hov : LLBC.Overwritable Ω₀ u₀)
    {a b : LLBC.Path} {P : PathElems} (hin : InPlace Ω a P b) (ha : InReg x a) :
    ∃ X, IPElems X ∧ b = a ++ X ∧ P = plOf X := by
  induction hin with
  | base hP hρ =>
      subst hP hρ
      exact ⟨[], .nil, by rw [Sim.Path.append_nil], rfl⟩
  | @field a c Pi Pi' u i _ _ _ hPi ih =>
      subst hPi
      obtain ⟨X, hX, hb, hP⟩ := ih (ha.snoc trivial)
      refine ⟨.field i :: X, ?_, by rw [hb, Sim.Path.append_assoc]; rfl, by rw [hP]; rfl⟩
      intro e he
      rcases List.mem_cons.mp he with he | he
      · rw [he]
        trivial
      · exact hX e he
  | transparentLoan _ _ _ ih =>
      obtain ⟨X, hX, hb, hP⟩ := ih (ha.snoc trivial)
      refine ⟨.loan :: X, ?_, by rw [hb, Sim.Path.append_assoc]; rfl, hP⟩
      intro e he
      rcases List.mem_cons.mp he with he | he
      · rw [he]
        trivial
      · exact hX e he
  | mutLoan hread =>
      obtain ⟨L, hL, rfl⟩ := ha
      rcases (hov.read_ip (EnvRead.split hx hread) hL).inv with hc | ⟨_, _, hw, _⟩
      · exact hc.elim
      · cases hw
  | cyclicMutLoan hread =>
      obtain ⟨L, hL, rfl⟩ := ha
      rcases (hov.read_ip (EnvRead.split hx hread) hL).inv with hc | ⟨_, _, hw, _⟩
      · exact hc.elim
      · cases hw

/-- An in-place path from outside the region of an overwritable value into the
    region passes through its root. -/
theorem InPlace.split (hx : LLBC.EnvRead Ω x u₀) (hov : LLBC.Overwritable Ω₀ u₀)
    {a b : LLBC.Path} {P : PathElems} (hin : InPlace Ω a P b) (ha : ¬ InReg x a)
    (hb : InReg x b) :
    ∃ P₁ X, InPlace Ω a P₁ x ∧ IPElems X ∧ b = x ++ X ∧ P = P₁ ++ plOf X := by
  induction hin with
  | base hP hρ =>
      subst hρ
      exact (ha hb).elim
  | @field a c Pi Pi' u i hread hf hrest hPi ih =>
      subst hPi
      by_cases he : a ++ [LLBC.PathElem.field i] = x
      · obtain ⟨X, hX, hbX, hP⟩ := InPlace.inRegPath hx hov hrest (he ▸ InReg.self x)
        refine ⟨[.field i], X, .field hread hf (.base rfl he.symm) rfl, hX, by rw [hbX, he], ?_⟩
        rw [hP]
        rfl
      · have ha' : ¬ InReg x (a ++ [LLBC.PathElem.field i]) :=
          fun h' => ha (InReg.of_snoc h' he)
        obtain ⟨P₁, X, hin₁, hX, hbX, hP⟩ := ih ha' hb
        exact ⟨.field i :: P₁, X, .field hread hf hin₁ rfl, hX, hbX, by rw [hP]; rfl⟩
  | @transparentLoan a c Pi u hread ht hrest ih =>
      by_cases he : a ++ [LLBC.PathElem.loan] = x
      · obtain ⟨X, hX, hbX, hP⟩ := InPlace.inRegPath hx hov hrest (he ▸ InReg.self x)
        exact ⟨[], X, .transparentLoan hread ht (.base rfl he.symm), hX, by rw [hbX, he], hP⟩
      · have ha' : ¬ InReg x (a ++ [LLBC.PathElem.loan]) := fun h' => ha (InReg.of_snoc h' he)
        obtain ⟨P₁, X, hin₁, hX, hbX, hP⟩ := ih ha' hb
        exact ⟨P₁, X, .transparentLoan hread ht hin₁, hX, hbX, hP⟩
  | @mutLoan a ρ_b c Pi ℓ τ w hl hbr hrest ih =>
      by_cases he : ρ_b ++ [LLBC.PathElem.deref] = x
      · obtain ⟨X, hX, hbX, hP⟩ := InPlace.inRegPath hx hov hrest (he ▸ InReg.self x)
        exact ⟨[], X, .mutLoan hl hbr (.base rfl he.symm), hX, by rw [hbX, he], hP⟩
      · have ha' : ¬ InReg x (ρ_b ++ [LLBC.PathElem.deref]) :=
          fun h' => he (h'.eq_of_snoc (fun h => h))
        obtain ⟨P₁, X, hin₁, hX, hbX, hP⟩ := ih ha' hb
        exact ⟨P₁, X, .mutLoan hl hbr hin₁, hX, hbX, hP⟩
  | @cyclicMutLoan a ρ_b c Pi ℓ τ τ_b w hl hbr hrest ih =>
      by_cases he : ρ_b ++ [LLBC.PathElem.cycle] = x
      · obtain ⟨X, hX, hbX, hP⟩ := InPlace.inRegPath hx hov hrest (he ▸ InReg.self x)
        exact ⟨[], X, .cyclicMutLoan hl hbr (.base rfl he.symm), hX, by rw [hbX, he], hP⟩
      · have ha' : ¬ InReg x (ρ_b ++ [LLBC.PathElem.cycle]) :=
          fun h' => he (h'.eq_of_snoc (fun h => h))
        obtain ⟨P₁, X, hin₁, hX, hbX, hP⟩ := ih ha' hb
        exact ⟨P₁, X, .cyclicMutLoan hl hbr hin₁, hX, hbX, hP⟩

end InReg

/-- Old in-place paths avoiding the region of the destination (except possibly
    ending at the destination) are new in-place paths. -/
theorem WSetup.inPlaceFwd (h : WSetup D Ω₁ Ω₂ tmp ρ v v_dest) {a b : LLBC.Path}
    {P : PathElems} (hin : InPlace (Ω₁.cons (.named tmp) v) a P b)
    (ha : ¬ InReg (shift ρ) a) :
    (¬ InReg (shift ρ) b → InPlace (Ω₂.pushAnon v_dest) (swp ρ a) P (swp ρ b)) ∧
      (b = shift ρ → InPlace (Ω₂.pushAnon v_dest) (swp ρ a) P (shift ρ)) := by
  have hx := h.hd.shift (b := .named tmp) (w := v)
  have hR : ∀ u, WRel v_dest v u u := fun _ => .refl rfl
  induction hin with
  | base hP hρ =>
      subst hP hρ
      refine ⟨fun _ => .base rfl rfl, fun hb => ?_⟩
      subst hb
      exact (ha (InReg.self _)).elim
  | @field a c Pi Pi' u i hread hf hrest hPi ih =>
      subst hPi
      obtain ⟨u', hu', hroot⟩ := h.fw hread
      by_cases he : a ++ [LLBC.PathElem.field i] = shift ρ
      · have hsa := swp_anc he
        refine ⟨fun hb => ?_, fun hb => ?_⟩
        · exact (hb (InPlace.inReg hrest (he ▸ InReg.self _) ⟨_, he ▸ hx, h.hov⟩)).elim
        · subst hb
          obtain ⟨X, _, hbX, hP⟩ := InPlace.inRegPath hx h.hov hrest (he ▸ InReg.self _)
          have hX : X = [] := by
            rw [he] at hbX
            exact Path.append_inj (hbX.symm.trans (Sim.Path.append_nil _).symm)
          subst hX
          rw [hP]
          rw [hsa] at hu' ⊢
          exact .field hu' (hroot.hasField_fwd hf) (.base rfl he.symm) rfl
      · have ha' : ¬ InReg (shift ρ) (a ++ [LLBC.PathElem.field i]) :=
          fun h' => ha (InReg.of_snoc h' he)
        rw [swp_snoc _ _ _ he] at ih
        obtain ⟨ih₁, ih₂⟩ := ih ha'
        exact ⟨fun hb => .field hu' (hroot.hasField_fwd hf) (ih₁ hb) rfl,
          fun hb => .field hu' (hroot.hasField_fwd hf) (ih₂ hb) rfl⟩
  | @transparentLoan a c Pi u hread ht hrest ih =>
      obtain ⟨u', hu', hroot⟩ := h.fw hread
      by_cases he : a ++ [LLBC.PathElem.loan] = shift ρ
      · have hsa := swp_anc he
        refine ⟨fun hb => ?_, fun hb => ?_⟩
        · exact (hb (InPlace.inReg hrest (he ▸ InReg.self _) ⟨_, he ▸ hx, h.hov⟩)).elim
        · subst hb
          obtain ⟨X, _, hbX, hP⟩ := InPlace.inRegPath hx h.hov hrest (he ▸ InReg.self _)
          have hX : X = [] := by
            rw [he] at hbX
            exact Path.append_inj (hbX.symm.trans (Sim.Path.append_nil _).symm)
          subst hX
          rw [hP]
          rw [hsa] at hu' ⊢
          exact .transparentLoan hu' (hroot.transparentLoan_fwd ht) (.base rfl he.symm)
      · have ha' : ¬ InReg (shift ρ) (a ++ [LLBC.PathElem.loan]) :=
          fun h' => ha (InReg.of_snoc h' he)
        rw [swp_snoc _ _ _ he] at ih
        obtain ⟨ih₁, ih₂⟩ := ih ha'
        exact ⟨fun hb => .transparentLoan hu' (hroot.transparentLoan_fwd ht) (ih₁ hb),
          fun hb => .transparentLoan hu' (hroot.transparentLoan_fwd ht) (ih₂ hb)⟩
  | @mutLoan a ρ_b c Pi ℓ τ w hl hbr hrest ih =>
      obtain ⟨u₁, hu₁, hroot₁⟩ := h.fw hl
      obtain ⟨u₂, hu₂, hroot₂⟩ := h.fw hbr
      have hu₁' := hroot₁.leaf_fwd rfl
      subst hu₁'
      obtain ⟨w', hw', _⟩ := hroot₂.mutBorrow_fwd hR
      subst hw'
      by_cases he : ρ_b ++ [LLBC.PathElem.deref] = shift ρ
      · refine ⟨fun hb => ?_, fun hb => ?_⟩
        · exact (hb (InPlace.inReg hrest (he ▸ InReg.self _) ⟨_, he ▸ hx, h.hov⟩)).elim
        · subst hb
          obtain ⟨X, _, hbX, hP⟩ := InPlace.inRegPath hx h.hov hrest (he ▸ InReg.self _)
          have hX : X = [] := by
            rw [he] at hbX
            exact Path.append_inj (hbX.symm.trans (Sim.Path.append_nil _).symm)
          subst hX
          rw [hP]
          rw [swp_anc he] at hu₂
          exact .mutLoan hu₁ hu₂ (.base rfl he.symm)
      · have ha' : ¬ InReg (shift ρ) (ρ_b ++ [LLBC.PathElem.deref]) :=
          fun h' => he (h'.eq_of_snoc (fun h => h))
        rw [swp_snoc _ _ _ he] at ih
        obtain ⟨ih₁, ih₂⟩ := ih ha'
        exact ⟨fun hb => .mutLoan hu₁ hu₂ (ih₁ hb), fun hb => .mutLoan hu₁ hu₂ (ih₂ hb)⟩
  | @cyclicMutLoan a ρ_b c Pi ℓ τ τ_b w hl hbr hrest ih =>
      obtain ⟨u₁, hu₁, hroot₁⟩ := h.fw hl
      obtain ⟨u₂, hu₂, hroot₂⟩ := h.fw hbr
      have hu₁' := hroot₁.leaf_fwd rfl
      subst hu₁'
      obtain ⟨w', hw', _⟩ := hroot₂.cyclicMutBorrow_fwd hR
      subst hw'
      by_cases he : ρ_b ++ [LLBC.PathElem.cycle] = shift ρ
      · refine ⟨fun hb => ?_, fun hb => ?_⟩
        · exact (hb (InPlace.inReg hrest (he ▸ InReg.self _) ⟨_, he ▸ hx, h.hov⟩)).elim
        · subst hb
          obtain ⟨X, _, hbX, hP⟩ := InPlace.inRegPath hx h.hov hrest (he ▸ InReg.self _)
          have hX : X = [] := by
            rw [he] at hbX
            exact Path.append_inj (hbX.symm.trans (Sim.Path.append_nil _).symm)
          subst hX
          rw [hP]
          rw [swp_anc he] at hu₂
          exact .cyclicMutLoan hu₁ hu₂ (.base rfl he.symm)
      · have ha' : ¬ InReg (shift ρ) (ρ_b ++ [LLBC.PathElem.cycle]) :=
          fun h' => he (h'.eq_of_snoc (fun h => h))
        rw [swp_snoc _ _ _ he] at ih
        obtain ⟨ih₁, ih₂⟩ := ih ha'
        exact ⟨fun hb => .cyclicMutLoan hu₁ hu₂ (ih₁ hb),
          fun hb => .cyclicMutLoan hu₁ hu₂ (ih₂ hb)⟩

/-! ## Storage separation after the store -/

/-- The new environment never reaches the in-place region of the overwritten
    value. -/
theorem WSetup.notIn (h : WSetup D Ω₁ Ω₂ tmp ρ v v_dest) {ρ' : LLBC.Path}
    (hr : Reach (Ω₂.pushAnon v_dest) ρ') : ∀ X, ρ' = ⟨0, X⟩ → IPElems X → False := by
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
      have hv : LLBC.Read v_dest P (.shrLoan ℓ w) := EnvRead.cons_zero.mp hl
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
      rcases (h.hov.read_ip (EnvRead.cons_zero.mp hl) hP).inv with hc | ⟨_, _, hw', _⟩
      · exact hc
      · cases hw'
  | @cyclicResBorrow ρ₁ ρ_l ρ₂ ℓ τ τ_f w _ _ hl hρ =>
      intro X hρX hX
      subst hρ
      obtain ⟨i, P⟩ := ρ_l
      cases hρX
      have hP : IPElems P := fun e' he' => hX e' (by simp [he'])
      rcases (h.hov.read_ip (EnvRead.cons_zero.mp hl) hP).inv with hc | ⟨_, _, hw', _⟩
      · exact hc
      · cases hw'

section SepW

variable {Ω_l : Env} {σ : IdSubst} {φ : BlockId} {π : Path}

/-- No new location is in the in-place region of the overwritten value. -/
theorem WSetup.notLoc (h : WSetup D Ω₁ Ω₂ tmp ρ v v_dest)
    (hinv' : EnvInv D (Ω₂.pushAnon v_dest)) {X : LLBC.PathElems} {q : Path}
    (hl : Loc Ω_l (Ω₂.pushAnon v_dest) (normσ (Ω₂.pushAnon v_dest) (relσ σ φ π)) ⟨0, X⟩ q)
    (hX : IPElems X) : False := by
  rcases hl.normσ_reach hinv' with hr | ⟨Y, ℓ, hY, hℓ, hu⟩
  · exact h.notIn hr X rfl hX
  · have hYr : LLBC.Read v_dest X Y := EnvRead.cons_zero.mp hY
    rcases (h.hov.read_ip hYr hX).inv with hc | ⟨ℓ', w', hw', hno, _⟩
    · rw [hc.loan] at hℓ
      cases hℓ
    · subst hw'
      cases hℓ
      obtain ⟨ρ'', y, hreach, hread, hy⟩ := hu
      rcases hy with hy | hy
      · have he := hinv'.loanUnique _ _ _ _ _ hread hY hy rfl
        subst he
        exact h.notIn hreach X rfl hX
      · rcases borrowOf_cases hy with hex | ⟨τ, hsb⟩
        · obtain ⟨ρ_l, v_l, hl', hlink⟩ := hinv'.exclusiveLinked _ _ _ hread hex
          obtain ⟨ℓ₁, hel, hll, heb⟩ := hlink.ids
          rw [hex] at heb
          cases heb
          have he := hinv'.loanUnique _ _ _ _ _ hl' hY hll rfl
          subst he
          cases LLBC.EnvRead.deterministic hl' hY
          cases hel
        · subst hsb
          obtain ⟨w₀, hw₀, hag⟩ := h.hbwd _ _ hread
          cases hag.shrBorrow
          exact hno _ _ hw₀

theorem WSetup.notInReg (h : WSetup D Ω₁ Ω₂ tmp ρ v v_dest)
    (hinv' : EnvInv D (Ω₂.pushAnon v_dest)) {ρ' : LLBC.Path} {q : Path}
    (hl : Loc Ω_l (Ω₂.pushAnon v_dest) (normσ (Ω₂.pushAnon v_dest) (relσ σ φ π)) ρ' q) :
    ¬ InReg (shift ρ) (swp ρ ρ') := by
  rintro ⟨X, hX, hx⟩
  have hρ' : ρ' = ⟨0, X⟩ := by
    have := congrArg (swp ρ) hx
    rwa [swp_swp, ← shift_append, swp_below] at this
  subst hρ'
  exact h.notLoc hinv' hl hX

/-- Old locations of the overwritten region are located below `π`. -/
theorem inReg_block
    (hsep : Separated (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ)
    (hπ : Loc (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ (shift ρ) π)
    {m : LLBC.Path} {x : LLBC.Value} {q : Path} (hm : InReg (shift ρ) m)
    (hx : LLBC.EnvRead (Ω₁.cons (.named tmp) v) m x)
    (hl : Loc (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ m q) :
    q.id_block = π.id_block := by
  obtain ⟨X, hX, rfl⟩ := hm
  have := Loc.zeroPath X hπ hx hX.deref_zero
  rw [hsep.locUnique _ _ _ hl this]
  rfl

/-- An old concrete location stored below `π` is in the region of the overwritten
    value. -/
theorem WSetup.owned (h : WSetup D Ω₁ Ω₂ tmp ρ v v_dest)
    (hsep : Separated (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ)
    (hσl : ∀ m q X ℓ, Loc (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ m q →
      LLBC.EnvRead (Ω₁.cons (.named tmp) v) m X → Sim.loan X = some ℓ → ∃ p, σ.loan ℓ = some p)
    (hπ : Loc (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ (shift ρ) π)
    {m : LLBC.Path} {x : LLBC.Value} {Y : PathElems}
    (hl : Loc (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ m (π ++ Y))
    (hx : LLBC.EnvRead (Ω₁.cons (.named tmp) v) m x) (hc : ConcreteCell x) :
    InReg (shift ρ) m := by
  obtain ⟨m', hch, hm'⟩ := Separated.owned h.inv hsep hσl h.hd.shift h.hov hπ m Y x hl hx
  rcases Relation.ReflTransGen.cases_head hch with he | ⟨c, hs, _⟩
  · subst he
    exact hm'
  · exfalso
    cases hs with
    | loan hr ht _ =>
        cases LLBC.EnvRead.deterministic hr hx
        rcases ht with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
        · exact hc
        · exact hc
        · exact hc
    | mutLoan hr _ _ =>
        cases LLBC.EnvRead.deterministic hr hx
        exact hc
    | cyclicMutLoan hr _ _ =>
        cases LLBC.EnvRead.deterministic hr hx
        exact hc

/-- Storage separation of the new state. -/
theorem WSetup.separated (h : WSetup D Ω₁ Ω₂ tmp ρ v v_dest)
    (hsep : Separated (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ)
    (hσl : ∀ m q X ℓ, Loc (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ m q →
      LLBC.EnvRead (Ω₁.cons (.named tmp) v) m X → Sim.loan X = some ℓ → ∃ p, σ.loan ℓ = some p)
    (hπ : Loc (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ (shift ρ) π)
    (hπφ : π.id_block ≠ φ) (hinv' : EnvInv D (Ω₂.pushAnon v_dest)) :
    Separated Ω_l (Ω₂.pushAnon v_dest) (normσ (Ω₂.pushAnon v_dest) (relσ σ φ π)) where
  locUnique ρ' q q' hl hl' := by
    obtain ⟨q₀, h₀, rfl⟩ := h.loc_bwd hsep hπ hπφ hl.of_normσ
    obtain ⟨q₀', h₀', rfl⟩ := h.loc_bwd hsep hπ hπφ hl'.of_normσ
    rw [hsep.locUnique _ _ _ h₀ h₀']
  inPlace ρa ρb q Pi va vb hla hlb hra hrb hca hcb := by
    obtain ⟨q₀, h₀, hq₀⟩ := h.loc_bwd hsep hπ hπφ hla.of_normσ
    obtain ⟨q₁, h₁, hq₁⟩ := h.loc_bwd hsep hπ hπφ hlb.of_normσ
    obtain ⟨ua, hua, haga⟩ := h.hbwd _ _ hra
    obtain ⟨ub, hub, hagb⟩ := h.hbwd _ _ hrb
    have hca₀ := haga.concreteCell hca
    have hcb₀ := hagb.concreteCell hcb
    have hna := h.notInReg hinv' hla
    have hnb := h.notInReg hinv' hlb
    have hfwd : ∀ {P : PathElems}, InPlace (Ω₁.cons (.named tmp) v) (swp ρ ρa) P (swp ρ ρb) →
        InPlace (Ω₂.pushAnon v_dest) ρa P ρb := by
      intro P hin
      have := (h.inPlaceFwd hin hna).1 hnb
      rwa [swp_swp, swp_swp] at this
    obtain ⟨φ₀, Y₀⟩ := q₀
    obtain ⟨φ₁, Y₁⟩ := q₁
    by_cases hφ₀ : φ₀ = φ
    · subst hφ₀
      rw [rl_of_eq] at hq₀
      subst hq₀
      by_cases hφ₁ : φ₁ = φ₀
      · subst hφ₁
        rw [rl_of_eq] at hq₁
        have hY : Y₁ = Y₀ ++ Pi := by
          have := congrArg Path.projs hq₁
          change π.projs ++ Y₀ ++ Pi = π.projs ++ Y₁ at this
          rw [List.append_assoc] at this
          exact (List.append_cancel_left this).symm
        subst hY
        exact hfwd (hsep.inPlace _ _ _ Pi _ _ h₀ h₁ hua hub hca₀ hcb₀)
      · rw [rl_of_ne hφ₁] at hq₁
        rw [PPath.append_assoc] at hq₁
        rw [← hq₁] at h₁
        exact absurd (h.owned hsep hσl hπ h₁ hub hcb₀) hnb
    · rw [rl_of_ne hφ₀] at hq₀
      subst hq₀
      by_cases hφ₁ : φ₁ = φ
      · subst hφ₁
        rw [rl_of_eq] at hq₁
        have hblk : φ₀ = π.id_block := congrArg Path.id_block hq₁
        have hpr : Y₀ ++ Pi = π.projs ++ Y₁ := congrArg Path.projs hq₁
        rcases List.append_eq_append_iff.mp hpr with ⟨a', hπa, hPi⟩ | ⟨c', hYc, hY₁⟩
        · -- the old path goes through the destination
          obtain ⟨L, c_d, hL, hrd, hcd, hld⟩ := h.hov.root h.hd.shift hπ
          have hq₀π : (⟨φ₀, Y₀⟩ : Path) ++ a' = π := by
            show (⟨φ₀, Y₀ ++ a'⟩ : Path) = ⟨π.id_block, π.projs⟩
            rw [hπa, ← hblk]
          have hold := hsep.inPlace _ _ ⟨φ₀, Y₀⟩ a' _ _ h₀ (by rw [hq₀π]; exact hld) hua hrd
            hca₀ hcd
          obtain ⟨P₁, X, hin₁, _, hXL, ha'⟩ := InPlace.split h.hd.shift h.hov hold hna ⟨L, hL, rfl⟩
          have hXL' : X = L := (Path.append_inj hXL).symm
          subst hXL'
          have hplL : plOf X = [] := by
            have := hsep.locUnique _ _ _ hld (Loc.zeroPath X hπ hrd hL.deref_zero)
            have h2 : π.projs.length = (π.projs ++ plOf X).length :=
              congrArg (fun q : Path => q.projs.length) this
            rw [List.length_append] at h2
            exact List.eq_nil_of_length_eq_zero (by omega)
          rw [hplL, List.append_nil] at ha'
          subst ha'
          have hp₁ := (h.inPlaceFwd hin₁ hna).2 rfl
          rw [swp_swp] at hp₁
          obtain ⟨c_v, x_v, hinv, hrv, hcv, hlv⟩ := Loc.concreteRoot h.inv hsep hσl ⟨0, []⟩
            (.binder (.here rfl rfl rfl) rfl rfl) (root_read Ω₁ tmp v)
          have hcvn : ¬ InReg (shift ρ) c_v := fun hm =>
            hπφ (inReg_block hsep hπ hm hrv hlv).symm
          have h0n : ¬ InReg (shift ρ) (⟨0, []⟩ : LLBC.Path) := by
            rintro ⟨X', _, hX'⟩
            have := congrArg LLBC.Path.pos hX'
            simp [shift] at this
          have hp₂ := (h.inPlaceFwd hinv h0n).1 hcvn
          rw [swp_zero, Sim.Path.append_nil] at hp₂
          have hold₃ := hsep.inPlace _ _ ⟨φ₁, []⟩ Y₁ _ _ hlv h₁ hrv hub hcv hcb₀
          have hp₃ := (h.inPlaceFwd hold₃ hcvn).1 hnb
          rw [swp_swp] at hp₃
          have := hp₁.trans (hp₂.trans hp₃)
          rw [hPi]
          simpa using this
        · have hq₀' : (⟨φ₀, Y₀⟩ : Path) = π ++ c' := by
            rw [hblk, hYc]
            rfl
          rw [hq₀'] at h₀
          exact absurd (h.owned hsep hσl hπ h₀ hua hca₀) hna
      · rw [rl_of_ne hφ₁] at hq₁
        rw [← hq₁] at h₁
        exact hfwd (hsep.inPlace _ _ _ Pi _ _ h₀ h₁ hua hub hca₀ hcb₀)
  boxFresh b i x hb hm := by
    have hb' : σ.box b = some i := (normσ_box_some hb).2
    exact hsep.boxFresh b i x hb' (List.mem_cons_of_mem _ hm)
  blocksDistinct := by
    have hnd := hsep.blocksDistinct
    rw [List.filterMap_cons] at hnd
    exact (List.nodup_cons.mp hnd).2

end SepW

/-! ## Reached locations after the store -/

theorem swp_root_reach (Ω₁ : LLBC.Env) (tmp : String) (v : LLBC.Value) (ρ : LLBC.Path) :
    Reach (Ω₁.cons (.named tmp) v) (swp ρ (shift ρ)) := by
  rw [swp_self]
  exact .root (x := tmp) (v := v) (by simp [LLBC.Env.cons]) rfl

/-- Reached locations of the new environment are reached in the old one at the
    swapped path, provided the old destination is reached when the new root is named. -/
theorem WBase.reach_bwd (h : WBase D Ω₁ Ω₂ tmp b₀ ρ v v_dest)
    (h0 : ∀ x, b₀ = .named x → Reach (Ω₁.cons (.named tmp) v) (shift ρ)) {ρ' : LLBC.Path}
    (hr : Reach (Ω₂.cons b₀ v_dest) ρ') : Reach (Ω₁.cons (.named tmp) v) (swp ρ ρ') := by
  induction hr with
  | @root ρ₂ i x v' hget hρ =>
      subst hρ
      cases i with
      | zero =>
          simp only [LLBC.Env.cons, List.getElem?_cons_zero, Option.some.injEq,
            LLBC.EnvElem.binding.injEq] at hget
          rw [swp_zero, Sim.Path.append_nil]
          exact h0 x hget.1
      | succ i =>
          simp only [LLBC.Env.cons, List.getElem?_cons_succ] at hget
          obtain ⟨v₀, hget₀⟩ := EnvSkel.get_bwd
            (EnvWrite.skel h.hd h.w (.jump ⟨rfl, rfl⟩) : EnvSkel NoNode (WJ v_dest v) Ω₁ Ω₂) hget
          by_cases hp : ρ.IsPrefix ⟨i, []⟩
          · have hρ : ρ = ⟨i, []⟩ := by
              obtain ⟨hpos, hpr⟩ := hp
              obtain ⟨j, P⟩ := ρ
              simp only at hpos hpr
              subst hpos
              rw [List.prefix_nil.mp hpr]
            subst hρ
            exact swp_root_reach Ω₁ tmp v _
          · rw [show (⟨i + 1, []⟩ : LLBC.Path) = shift ⟨i, []⟩ from rfl, swp_shift_of_not hp]
            exact .root (x := x) (v := v₀) (by simp [LLBC.Env.cons, hget₀]) rfl
  | @child ρ₁ ρ₂ u w e _ hread hstep he hρ ih =>
      subst hρ
      by_cases hs : ρ₁ ++ [e] = shift ρ
      · rw [hs]
        exact swp_root_reach Ω₁ tmp v _
      · obtain ⟨u₀, hu₀, hag⟩ := h.hbwd _ _ hread
        obtain ⟨x, hx⟩ := hag.read_bwd hstep
        rw [swp_snoc _ _ _ hs]
        exact .child ih hu₀ hx he rfl
  | @mutLoan ρ₁ ρ_b ρ₂ ℓ τ w _ hread hb hρ ih =>
      subst hρ
      by_cases hs : ρ_b ++ [LLBC.PathElem.deref] = shift ρ
      · rw [hs]
        exact swp_root_reach Ω₁ tmp v _
      · obtain ⟨u₀, hu₀, hag⟩ := h.hbwd _ _ hread
        have hu' := hag.eq_of_leaf rfl (fun _ h => by cases h) (fun _ _ _ _ h => by cases h)
          (fun _ h => by cases h)
        subst hu'
        obtain ⟨wb, hwb, hagb⟩ := h.hbwd _ _ hb
        obtain ⟨x, hx, _⟩ := hagb.mutBorrow
        subst hx
        rw [swp_snoc _ _ _ hs]
        exact .mutLoan ih hu₀ hwb rfl
  | @cyclicMutLoan ρ₁ ρ_b ρ₂ ℓ τ τ_b w _ hread hb hρ ih =>
      subst hρ
      by_cases hs : ρ_b ++ [LLBC.PathElem.cycle] = shift ρ
      · rw [hs]
        exact swp_root_reach Ω₁ tmp v _
      · obtain ⟨u₀, hu₀, hag⟩ := h.hbwd _ _ hread
        have hu' := hag.eq_of_leaf rfl (fun _ h => by cases h) (fun _ _ _ _ h => by cases h)
          (fun _ h => by cases h)
        subst hu'
        obtain ⟨wb, hwb, hagb⟩ := h.hbwd _ _ hb
        obtain ⟨x, hx, _⟩ := hagb.cyclicMutBorrow
        subst hx
        rw [swp_snoc _ _ _ hs]
        exact .cyclicMutLoan ih hu₀ hwb rfl
  | @shrBorrow ρ₁ ρ_l ρ₂ ℓ τ w _ hread hl hρ ih =>
      subst hρ
      by_cases hs : ρ_l ++ [LLBC.PathElem.loan] = shift ρ
      · rw [hs]
        exact swp_root_reach Ω₁ tmp v _
      · obtain ⟨u₀, hu₀, hag⟩ := h.hbwd _ _ hread
        have hu' := hag.shrBorrow
        subst hu'
        obtain ⟨wl, hwl, hagl⟩ := h.hbwd _ _ hl
        obtain ⟨x, hx, _⟩ := hagl.shrLoan
        subst hx
        rw [swp_snoc _ _ _ hs]
        exact .shrBorrow ih hu₀ hwl rfl
  | @resBorrow ρ₁ ρ_l ρ₂ ℓ τ τ_f w _ hread hl hρ ih =>
      subst hρ
      by_cases hs : ρ_l ++ [LLBC.PathElem.loan] = shift ρ
      · rw [hs]
        exact swp_root_reach Ω₁ tmp v _
      · obtain ⟨u₀, hu₀, hag⟩ := h.hbwd _ _ hread
        have hu' := hag.eq_of_leaf rfl (fun _ h => by cases h) (fun _ _ _ _ h => by cases h)
          (fun _ h => by cases h)
        subst hu'
        obtain ⟨wl, hwl, hagl⟩ := h.hbwd _ _ hl
        obtain ⟨x, hx⟩ := hagl.resLoan_bwd
        subst hx
        rw [swp_snoc _ _ _ hs]
        exact .resBorrow ih hu₀ hwl rfl
  | @cyclicResBorrow ρ₁ ρ_l ρ₂ ℓ τ τ_f w _ hread hl hρ ih =>
      subst hρ
      by_cases hs : ρ_l ++ [LLBC.PathElem.loan] = shift ρ
      · rw [hs]
        exact swp_root_reach Ω₁ tmp v _
      · obtain ⟨u₀, hu₀, hag⟩ := h.hbwd _ _ hread
        have hu' := hag.eq_of_leaf rfl (fun _ h => by cases h) (fun _ _ _ _ h => by cases h)
          (fun _ h => by cases h)
        subst hu'
        obtain ⟨wl, hwl, hagl⟩ := h.hbwd _ _ hl
        obtain ⟨x, hx⟩ := hagl.cyclicResLoan_bwd
        subst hx
        rw [swp_snoc _ _ _ hs]
        exact .cyclicResBorrow ih hu₀ hwl rfl

theorem WSetup.reach_bwd (h : WSetup D Ω₁ Ω₂ tmp ρ v v_dest) {ρ' : LLBC.Path}
    (hr : Reach (Ω₂.pushAnon v_dest) ρ') : Reach (Ω₁.cons (.named tmp) v) (swp ρ ρ') :=
  h.base.reach_bwd (fun _ he => by cases he) hr

end BorrowCheck.PL.Sim

end
