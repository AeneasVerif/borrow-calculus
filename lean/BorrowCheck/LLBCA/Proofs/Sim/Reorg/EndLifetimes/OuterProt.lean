module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.Wrap
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Stage7Env

/-!
# Outer-frame protection at the End exit (design v17 R15)

L7.2 (`Env.HiddenPinned2`) at the exit of `Reorg-EndLifetimes`, in the outer frames
(`reports/bc3-hcs-design-v17.md` Revision 15):
- **persistence** (R15.2): a hidden lifetime reached from a frozen lifetime (`Env.frz`) before the
  phase is still reached from it after the phase, the closing drop of the hidden shared loans and
  the post-phase wrap (`Env.outerProt_persist`). The phase kills no frozen lifetime, and its only
  step that drops anchor pairs, the closing End, drops those whose anchor dies. Hence it stays
  protected (`Env.outerProt_exit`);
- **outer dead pins** (R15.1, a simulation policy): Reorg-PinDeadMutableBorrow reads any path, and
  the live form of `frozen_kill_steps` is its premise at an invisible dead borrow in every frame.
  `end_pins_outer` pins every invisible dead borrow of an outer frame with a hidden, unprotected
  initial lifetime, and keeps L7.2 up to the pending exit pins (`Env.HiddenPinned2Pending`);
- **assembly**: `Env.HiddenPinned2Pending.of_outer` gives the pending form of L7.2 from the
  visible outer borrows (`Env.OuterPinned`), the outer dead pins and the outer live borrows
  (`Env.OuterLivePinned`), or its pending form (`Env.HiddenPinned2Pending.of_outerPending`,
  `Env.OuterLivePending`), which the live pass of every frame establishes (`end_pins_exit_carry_of`,
  `EndLifetimes/ExitLive.lean`; design v17 R17.5).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### Persistence -/

/-- **The lift of the lifetime-ending judgement keeps the hidden lifetimes reached from its live
    lifetimes**: along an anchor path from a live lifetime every anchor is live or hidden, so the
    End keeps every pair of the path (`Env.EndLifetimes.mem_anchors`). -/
theorem Env.EndLifetimes.reach_subset {D : BC.DeclCtx} {K : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.EndLifetimes D K Ω Ω') {Z : Finset Lifetime} (hZ : Z ⊆ K.live) :
    Ω.reach Z ⊆ Ω'.reach Z := by
  have step : ∀ {a b : Lifetime}, Env.AnchorStep Ω a b → a ∈ (Env.hctx K Ω).live →
      Env.AnchorStep Ω' a b :=
    fun hs ha => ⟨h.mem_anchors.mpr ⟨hs.1, ha⟩, (h.mem_hidden _).mpr hs.2⟩
  have hlive : ∀ {a b : Lifetime}, Env.AnchorStep Ω a b → b ∈ (Env.hctx K Ω).live :=
    fun hs => Finset.mem_union_right _ (List.mem_toFinset.mpr hs.2)
  have key : ∀ a b, Relation.TransGen (Env.AnchorStep Ω) a b → a ∈ (Env.hctx K Ω).live →
      Relation.TransGen (Env.AnchorStep Ω') a b := by
    intro a b hab
    induction hab using Relation.TransGen.head_induction_on with
    | single hs => exact fun ha => .single (step hs ha)
    | head hs _ ih => exact fun ha => .head (step hs ha) (ih (hlive hs))
  intro η hη
  obtain ⟨ζ, hζ, hr⟩ := Env.mem_reach.mp hη
  exact Env.mem_reach.mpr ⟨ζ, hζ, key ζ η hr (Finset.mem_union_left _ (hZ hζ))⟩

/-- A batch of shared-borrow ends is a `ReorgEnd` run. -/
theorem ShrEnvEnd.reorgEnd {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx} {Ω Ω' : Env}
    (h : ShrEnvEnd K Ω Ω') : ReorgEnd D Δ K Ω Ω' := by
  induction h with
  | refl => exact .refl
  | tail _ hlast ih =>
      cases hlast with
      | kill hread hdead hwrite => exact .tail ih (.shrBorrowKill hread hdead hwrite)

/-- The anchor pairs of `Ω` with the hidden shared loans at `∅` dropped are those of `Ω`. -/
theorem Env.anchors_dropDeadHidden (Ω : Env) : Ω.dropDeadHidden.anchors = Ω.anchors := by
  simp only [Env.anchors, Env.folds_dropDeadHidden]

/-- **Persistence of frozen protection across the End exit** (design v17 R15.2): a hidden lifetime
    reached from a frozen lifetime of `Γ` before the batch of shared-borrow ends is still reached
    from it after the phase steps (which keep the anchor pairs, `ReorgEnd.anchors_iff`), the
    closing End (which keeps the pairs with a live anchor; the frozen lifetimes are live in
    `kill(Γ, Α)`), the closing drop of the hidden shared loans, and the post-phase wrap (which
    permutes the anchor pairs). -/
theorem Env.outerProt_persist {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ K : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω₀ Ω_b Ω_f Ω Ω_w : Env}
    (hbatch : ShrEnvEnd K Ω₀ Ω_b) (hsteps : ReorgEnd.Checked D Δ K Ω_b Ω_f)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω)
    (hfr : Γ.frozen ⊆ (Γ.kill Alpha).live)
    (hwa : Ω_w.anchors.Perm Ω.dropDeadHidden.anchors) :
    Env.frz Γ Ω₀ ⊆ Env.frz Γ Ω_w := by
  have h₁ : Env.frz Γ Ω₀ ⊆ Env.frz Γ Ω_b :=
    Env.frz_mono_of_anchors subset_rfl fun p hp =>
      ((ShrEnvEnd.reorgEnd (D := D) (Δ := Δ) hbatch).anchors_iff p).mpr hp
  have h₂ : Env.frz Γ Ω_b ⊆ Env.frz Γ Ω_f :=
    Env.frz_mono_of_anchors subset_rfl fun p hp => (hsteps.toReorgEnd.anchors_iff p).mpr hp
  have h₃ : Env.frz Γ Ω_f ⊆ Env.frz Γ Ω := hend.reach_subset hfr
  have h₄ : Env.frz Γ Ω ⊆ Env.frz Γ Ω_w :=
    Env.frz_mono_of_anchors subset_rfl fun p hp => by
      rw [hwa.mem_iff, Env.anchors_dropDeadHidden]
      exact hp
  exact h₁.trans (h₂.trans (h₃.trans h₄))

/-- **Frozen protection at the phase entry is protection at the End exit** (R15.2): with the
    frozen lifetimes kept by the End (`NoOutliveFrozen`), they are live in `kill(Γ, Α)`. -/
theorem Env.outerProt_exit {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ K : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω₀ Ω_b Ω_f Ω Ω_w : Env}
    (hbatch : ShrEnvEnd K Ω₀ Ω_b) (hsteps : ReorgEnd.Checked D Δ K Ω_b Ω_f)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω) (hno : BC.NoOutliveFrozen Γ Alpha)
    (hwa : Ω_w.anchors.Perm Ω.dropDeadHidden.anchors) :
    Env.frz Γ Ω₀ ⊆ Env.prot (Γ.endLifetimes Alpha) Ω_w := by
  have hfr : Γ.frozen ⊆ (Γ.kill Alpha).live := by
    rw [← hno.killSet_frozen]
    exact (Γ.kill Alpha).frozenLive
  exact (Env.outerProt_persist hbatch hsteps hend hfr hwa).trans (Env.reach_mono hfr)

/-- **Protection at the phase entry, in the killed context, is protection at the End exit**: the
    phase steps and the shared-borrow batch keep the anchor pairs, the closing End keeps those
    with a live anchor, and the closing drop of the hidden shared loans keeps them all. -/
theorem Env.prot_endExit {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ K : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω₀ Ω_b Ω_f Ω : Env}
    (hbatch : ShrEnvEnd K Ω₀ Ω_b) (hsteps : ReorgEnd.Checked D Δ K Ω_b Ω_f)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω) :
    Env.prot (Γ.kill Alpha) Ω₀ ⊆ Env.prot (Γ.endLifetimes Alpha) Ω.dropDeadHidden := by
  have h₁ : Env.prot (Γ.kill Alpha) Ω₀ ⊆ Env.prot (Γ.kill Alpha) Ω_b :=
    Env.prot_mono_of_anchors subset_rfl fun p hp =>
      ((ShrEnvEnd.reorgEnd (D := D) (Δ := Δ) hbatch).anchors_iff p).mpr hp
  have h₂ : Env.prot (Γ.kill Alpha) Ω_b ⊆ Env.prot (Γ.kill Alpha) Ω_f :=
    Env.prot_mono_of_anchors subset_rfl fun p hp => (hsteps.toReorgEnd.anchors_iff p).mpr hp
  have h₃ : Env.prot (Γ.kill Alpha) Ω_f ⊆ Env.prot (Γ.kill Alpha) Ω :=
    hend.reach_subset subset_rfl
  have h₄ : Env.prot (Γ.kill Alpha) Ω ⊆ Env.prot (Γ.endLifetimes Alpha) Ω.dropDeadHidden :=
    Env.prot_mono_of_anchors subset_rfl fun p hp => by
      rw [Env.anchors_dropDeadHidden]
      exact hp
  exact h₁.trans (h₂.trans (h₃.trans h₄))

/-- **Protection at the phase entry, in the killed context, is protection at the start of the
    exit pass** (round m197A, ported from m194I's `Tests/M194IFzScratch.lean`,
    `reports/bc3-wI-m194.md` cp. 2): `Env.prot_endExit`, then the wrap's permutation of the anchor
    pairs. The hypotheses of `Env.outerProt_exit` minus `NoOutliveFrozen`; its conclusion's source
    set `Env.prot (Γ.kill Alpha) Ω₀` contains `Env.frz Γ Ω₀` under `NoOutliveFrozen`
    (`Env.frz_subset_protKill_m194I`). -/
theorem Env.protKill_exit_m194I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ K : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω₀ Ω_b Ω_f Ω Ω_w : Env}
    (hbatch : ShrEnvEnd K Ω₀ Ω_b) (hsteps : ReorgEnd.Checked D Δ K Ω_b Ω_f)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω)
    (hwa : Ω_w.anchors.Perm Ω.dropDeadHidden.anchors) :
    Env.prot (Γ.kill Alpha) Ω₀ ⊆ Env.prot (Γ.endLifetimes Alpha) Ω_w :=
  (Env.prot_endExit hbatch hsteps hend).trans
    (Env.prot_mono_of_anchors subset_rfl fun _ hp => hwa.mem_iff.mpr hp)

/-- The walk's `Fz` of `Env.protKill_exit_m194I` contains today's `Env.frz Γ Ω` (round m197A,
    from m194I's scratch). -/
theorem Env.frz_subset_protKill_m194I {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hno : BC.NoOutliveFrozen Γ Alpha) : Env.frz Γ Ω ⊆ Env.prot (Γ.kill Alpha) Ω := by
  have hfr : Γ.frozen ⊆ (Γ.kill Alpha).live := by
    rw [← hno.killSet_frozen]
    exact (Γ.kill Alpha).frozenLive
  exact Env.reach_mono hfr

/-- **R1′** (design v17 R15.5′, `reports/bc3-assess-g19.md` §3; gap G-19): every mutable borrow at
    a visible path of a named binding of the current frame with a hidden initial lifetime has it
    protected in the killed context `K = kill(Γ, Α)`, i.e. without the dying lifetimes. It
    replaces the false R1 ("no anchor with a dying shorter end survives"). At the fresh-lifetime
    End of Eval-CallPtr-Body-Return it is argued from the persistence of the caller's frozen
    protection (`Env.outerProt_persist`) for the pre-call borrows, and from the all-live output
    type for the returned ones. -/
def Env.VisibleHiddenProt (K : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (x : String) (root : Value) (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    (BC.Binder.named x, root) ∈ Ω.curFrame.bindings → root.VisibleAlong P →
    Read root P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → α₀ ∈ Ω.hidden →
    α₀ ∈ Env.prot K Ω

/-- **R1′ makes the "visible at the entry" case of V9 vacuous** (`reports/bc3-migrate-P3.md`
    Round 71, Checkpoint 1, case 2): a mutable borrow at a visible path of a named entry binding
    with a hidden initial lifetime stays protected at the End exit. -/
theorem Env.VisibleHiddenProt.prot_exit {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ K : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω₀ Ω_b Ω_f Ω : Env}
    (hR1' : Env.VisibleHiddenProt (Γ.kill Alpha) Ω₀)
    (hbatch : ShrEnvEnd K Ω₀ Ω_b) (hsteps : ReorgEnd.Checked D Δ K Ω_b Ω_f)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω)
    {x : String} {v : Value} {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : (BC.Binder.named x, v) ∈ Ω₀.curFrame.bindings) (hva : v.VisibleAlong P)
    (hr : Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hα₀ : α₀ ∈ Ω.dropDeadHidden.hidden) :
    α₀ ∈ Env.prot (Γ.endLifetimes Alpha) Ω.dropDeadHidden := by
  have hh : α₀ ∈ Ω₀.hidden := by
    rw [Env.hidden_dropDeadHidden, hend.mem_hidden, hsteps.toReorgEnd.hidden_iff,
      (ShrEnvEnd.reorgEnd (D := D) (Δ := Δ) hbatch).hidden_iff] at hα₀
    exact hα₀
  exact Env.prot_endExit hbatch hsteps hend (hR1' x v P ℓ α₀ α τ_p_0 τ_p w hv hva hr hh)

/-- **R1′ under a non-endable root** (`reports/bc3-audit-r1.md` §2.4): R1′ in `K = kill(Γ, Α)`
    whenever some named binding of the current frame is not endable in `K`. Only the relaxed
    endability of the fresh-lifetime End of Eval-CallPtr-Body-Return (`Env.EndableOrNoHard`) has
    such roots; R1′ itself is false at a regular End in reachable states
    (`reports/bc3-migrate-P3.md` Round 73), where this premise is vacuous
    (`Endable.visibleHiddenProtIfHard`). -/
def Env.VisibleHiddenProtIfHard (D : BC.DeclCtx) (Δ : TyVarCtx) (K : BC.LftCtx) (Ω : Env) :
    Prop :=
  (∃ (x : String) (v : Value), (BC.Binder.named x, v) ∈ Ω.curFrame.bindings ∧
    ¬ v.Endable D Δ K) → Env.VisibleHiddenProt K Ω

/-- At a regular End every named root is endable, so `Env.VisibleHiddenProtIfHard` is vacuous. -/
theorem Endable.visibleHiddenProtIfHard {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx}
    {Ω : Env} (h : Endable D Δ K Ω) : Env.VisibleHiddenProtIfHard D Δ K Ω :=
  fun ⟨_, _, hm, hne⟩ => absurd (h hm) hne

/-! ### Outer dead pins (R15.1) -/

/-- **L7.2 up to the pending exit pins across a write of a pinning blocker** that is not itself a
    mutable borrow (a pin), in any frame (`Env.HiddenPinned2.writeBlocker`): a borrow at a
    pinnable position of the target is a borrow at the same position of the source, which the
    write does not enter, and pinnable there; the frames, the hidden lifetimes, the chains and the
    protected lifetimes are those of the source. -/
theorem Env.HiddenPinned2Pending.writeBlocker {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {nt : Value} (h : Env.HiddenPinned2Pending Γ Ω) (hw : EnvWrite Ω π nt Ω')
    (hblk : ∀ H, nt.PinBlocks H)
    (hroot : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hh : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (ha : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) :
    Env.HiddenPinned2Pending Γ Ω' := by
  have hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
    obtain ⟨-, -, hΩ'⟩ := hw
    subst hΩ'
    rw [Env.curFrame_bindings_length_update]
  have hprot : Env.prot Γ Ω' = Env.prot Γ Ω := Env.prot_congr_perm rfl ha
  obtain ⟨a, Q⟩ := π
  rintro ⟨k, P⟩ ℓ α₀ α τ_p_0 τ_p w ⟨hl, hrd⟩ ⟨x, root, hb, hal⟩ hhid hnp hout
  have hv₀ : _ = root := Option.some.inj (hl.symm.trans (by simp [Env.lookup, hb]))
  subst hv₀
  rw [Env.chain_congr_perm (Ω := Ω') (Ω' := Ω) hh ha] at hal
  have hr' : EnvRead Ω' ⟨k, P⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := .base hl hrd
  obtain ⟨root₀, hb₀⟩ := hw.named_getElem? hb
  have hl₀ : Ω.lookup k = some root₀ := by simp [Env.lookup, hb₀]
  have hnotBelow : ∀ S : PathElems, k = a → P = Q ++ S → False := by
    intro S hk hP
    subst hk hP
    rcases EnvWrite.read_cases hw hr' with ⟨hd, -⟩ | ⟨S', hS', hrS⟩ | ⟨S', hS', hne, -⟩
    · exact hd.1 ⟨rfl, ⟨S, rfl⟩⟩
    · obtain ⟨-, h2⟩ := Path.mk_eq_append.mp hS'
      have hS : S = S' := List.append_cancel_left h2
      subst hS
      cases S with
      | nil => exact hroot _ _ _ _ _ _ (Read.det hrS (.base rfl rfl)).symm
      | cons e S'' =>
          have hnt : EnvRead Ω' ⟨k, Q⟩ nt := hw.read_written
          cases hnt with
          | base hl' hrq =>
              rw [hl] at hl'
              cases hl'
              exact hal Q e S'' nt rfl hrq (hblk _)
    · obtain ⟨-, h2⟩ := Path.mk_eq_append.mp hS'
      have := congrArg List.length h2
      simp only [List.length_append] at this
      exact hne (List.eq_nil_of_length_eq_zero (by omega))
  obtain ⟨α₁, τ₁, w₁, hr₀⟩ : ∃ α₁ τ₁ w₁,
      EnvRead Ω ⟨k, P⟩ (.mutBorrow ℓ α₀ α₁ τ_p_0 τ₁ w₁) := by
    rcases EnvWrite.read_cases hw hr' with ⟨-, hr⟩ | ⟨S', hS', -⟩ | ⟨S', -, hne, old, hold, hW⟩
    · exact ⟨α, τ_p, w, hr⟩
    · obtain ⟨hk, hP⟩ := Path.mk_eq_append.mp hS'
      exact (hnotBelow S' hk hP).elim
    · obtain ⟨e, S'', rfl⟩ := List.exists_cons_of_ne_nil hne
      obtain ⟨w₁, rfl⟩ := (Write.head_cons hW).2 _ _ _ _ _ _ rfl
      exact ⟨α, τ_p, w₁, hold⟩
  have hout₀ : Ω.OutsideCurFrame ⟨k, P⟩ := by
    unfold Env.OutsideCurFrame at hout ⊢
    omega
  exact h ⟨k, P⟩ ℓ α₀ α₁ τ_p_0 τ₁ w₁ hr₀
    ⟨x, root₀, hb₀, hw.pinnableAlong_off hl hl₀ hnotBelow hrd hal⟩ ((hh α₀).mp hhid)
    (by rw [← hprot]; exact hnp) hout₀

/-- The outer live pins are not pending: no live mutable borrow of an outer frame at a position
    pinnable for its hidden initial lifetime has it unprotected (the live half of
    `Env.HiddenPinned2Pending` in the outer frames). -/
def Env.OuterLivePending (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π : Path) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) → Ω.PinnablePath α₀ π → α₀ ∈ Ω.hidden →
      α₀ ∉ Env.prot Γ Ω → ¬ Ω.OutsideCurFrame π

/-- `Env.OuterLivePending` across a write of a pinning blocker that is not itself a mutable borrow
    (a pin), as `Env.HiddenPinned2Pending.writeBlocker`. -/
theorem Env.OuterLivePending.writeBlocker {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {nt : Value} (h : Env.OuterLivePending Γ Ω) (hw : EnvWrite Ω π nt Ω')
    (hblk : ∀ H, nt.PinBlocks H)
    (hroot : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hh : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (ha : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) :
    Env.OuterLivePending Γ Ω' := by
  have hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
    obtain ⟨-, -, hΩ'⟩ := hw
    subst hΩ'
    rw [Env.curFrame_bindings_length_update]
  have hprot : Env.prot Γ Ω' = Env.prot Γ Ω := Env.prot_congr_perm rfl ha
  obtain ⟨a, Q⟩ := π
  rintro ⟨k, P⟩ ℓ α₀ α τ_p_0 τ_p w ⟨hl, hrd⟩ ⟨x, root, hb, hal⟩ hhid hnp hout
  have hv₀ : _ = root := Option.some.inj (hl.symm.trans (by simp [Env.lookup, hb]))
  subst hv₀
  rw [Env.chain_congr_perm (Ω := Ω') (Ω' := Ω) hh ha] at hal
  have hr' : EnvRead Ω' ⟨k, P⟩ (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) := .base hl hrd
  obtain ⟨root₀, hb₀⟩ := hw.named_getElem? hb
  have hl₀ : Ω.lookup k = some root₀ := by simp [Env.lookup, hb₀]
  have hnotBelow : ∀ S : PathElems, k = a → P = Q ++ S → False := by
    intro S hk hP
    subst hk hP
    rcases EnvWrite.read_cases hw hr' with ⟨hd, -⟩ | ⟨S', hS', hrS⟩ | ⟨S', hS', hne, -⟩
    · exact hd.1 ⟨rfl, ⟨S, rfl⟩⟩
    · obtain ⟨-, h2⟩ := Path.mk_eq_append.mp hS'
      have hS : S = S' := List.append_cancel_left h2
      subst hS
      cases S with
      | nil => exact hroot _ _ _ _ _ _ (Read.det hrS (.base rfl rfl)).symm
      | cons e S'' =>
          have hnt : EnvRead Ω' ⟨k, Q⟩ nt := hw.read_written
          cases hnt with
          | base hl' hrq =>
              rw [hl] at hl'
              cases hl'
              exact hal Q e S'' nt rfl hrq (hblk _)
    · obtain ⟨-, h2⟩ := Path.mk_eq_append.mp hS'
      have := congrArg List.length h2
      simp only [List.length_append] at this
      exact hne (List.eq_nil_of_length_eq_zero (by omega))
  obtain ⟨τ₁, w₁, hr₀⟩ : ∃ τ₁ w₁,
      EnvRead Ω ⟨k, P⟩ (.mutBorrow ℓ α₀ (some α) τ_p_0 τ₁ w₁) := by
    rcases EnvWrite.read_cases hw hr' with ⟨-, hr⟩ | ⟨S', hS', -⟩ | ⟨S', -, hne, old, hold, hW⟩
    · exact ⟨τ_p, w, hr⟩
    · obtain ⟨hk, hP⟩ := Path.mk_eq_append.mp hS'
      exact (hnotBelow S' hk hP).elim
    · obtain ⟨e, S'', rfl⟩ := List.exists_cons_of_ne_nil hne
      obtain ⟨w₁, rfl⟩ := (Write.head_cons hW).2 _ _ _ _ _ _ rfl
      exact ⟨τ_p, w₁, hold⟩
  have hout₀ : Ω.OutsideCurFrame ⟨k, P⟩ := by
    unfold Env.OutsideCurFrame at hout ⊢
    omega
  exact h ⟨k, P⟩ ℓ α₀ α τ_p_0 τ₁ w₁ hr₀
    ⟨x, root₀, hb₀, hw.pinnableAlong_off hl hl₀ hnotBelow hrd hal⟩ ((hh α₀).mp hhid)
    (by rw [← hprot]; exact hnp) hout₀

/-- A write at a position BC does not see transports every binding (`Call.FrameTransport`): the
    written root keeps its BC view and its initial lifetimes
    (`Write.outer_eq_of_not_visibleAlong`). -/
theorem Call.FrameTransport.of_envWrite_invisible {Ω Ω' : Env} {π : Path} {new : Value}
    (hw : EnvWrite Ω π new Ω') (hnv : ¬ Ω.VisiblePath π) : Call.FrameTransport Ω Ω' := by
  cases hw with
  | @base root target hl hwr hΩ =>
      subst Ω'
      obtain ⟨⟨b, w₀⟩, hg, heq⟩ := Option.map_eq_some_iff.mp hl
      change w₀ = root at heq
      subst w₀
      refine ⟨(Env.frames_update _ _ _).symm, ?_⟩
      rw [Env.bindings_update _ _ _ hg]
      apply List.forall₂_iff_get.mpr
      refine ⟨by simp, ?_⟩
      intro i hi hi'
      simp only [List.get_eq_getElem]
      by_cases hpos : i = π.pos
      · subst i
        simp only [List.getElem_set_self]
        rw [(List.getElem?_eq_some_iff.mp hg).2]
        refine ⟨rfl, fun hb => ?_⟩
        have hvis : ¬ root.VisibleAlong π.projs := by
          cases b with
          | anon => exact absurd rfl hb
          | named x => exact fun hva => hnv ⟨x, root, hg, hva⟩
        obtain ⟨hto, hin⟩ := hwr.outer_eq_of_not_visibleAlong hvis
        exact ⟨Call.ViewImage.of_eq hto, hin⟩
      · simp only [List.getElem_set_ne (Ne.symm hpos)]
        exact Call.NamedImage.refl _

/-- **The outer dead pins after Reorg-EndLifetimes** (design v17 R15.1, a simulation policy; no
    rule change), by induction on the number of dead mutable borrows: while an invisible dead
    mutable borrow of an outer frame at a pin path has a hidden, unprotected initial lifetime, pin
    it (Reorg-PinDeadMutableBorrow reads any path), with the live form of `frozen_kill_steps` as
    its premise outside folded values hiding its chain
    (`Env.SimInvariantPending.pinPremise_invisibleDead`, every frame). Each pin keeps
    `sim_inv` with pins pending, the pin premises, the BC image, the hidden lifetimes, the anchor
    pairs and L7.2 up to the pending exit pins, and carries the caller kill-steps for any tracked
    sets (`Call.Env.KillCarry.pin`: the pin keeps the BC view, design v17 R18.1). -/
theorem end_pins_outer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    ∀ (n : Nat) (Ω : Env), Ω.deadMbCount = n →
      Env.SimInvariantPending D Δ Γ Ω → Env.EndPinPremises D Δ Γ Ω →
      ∃ Ω₁, Reorg D Δ Γ Ω Γ Ω₁ ∧ Env.SimInvariantPending D Δ Γ Ω₁ ∧
        Env.EndPinPremises D Δ Γ Ω₁ ∧ Ω₁.toBC = Ω.toBC ∧ Ω₁.hidden = Ω.hidden ∧
        Ω₁.anchors.Perm Ω.anchors ∧ Env.ExitOuterDeadPinned Γ Ω₁ ∧
        (Env.HiddenPinned2Pending Γ Ω → Env.HiddenPinned2Pending Γ Ω₁) ∧
        (Env.OuterLivePending Γ Ω → Env.OuterLivePending Γ Ω₁) ∧
        Ω₁.openMbCount ≤ Ω.openMbCount ∧ Call.FrameTransport Ω.outFrames Ω₁.outFrames ∧
        (∀ {ρ : Path} {name : String} {w : Value},
          EnvRead Ω₁ ρ (.var name w) → EnvRead Ω ρ (.var name w)) ∧
        (∀ (L Φ : Nat → Finset Lifetime) (Ξ : BC.LftCtx), Call.Env.KillCarry D Δ L Φ Ξ Ω Ξ Ω₁) ∧
        ∀ K : Env → Prop, Env.PinStable Γ K → K Ω → K Ω₁ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Ω hn hinv hpre
  by_cases hdone : Env.ExitOuterDeadPinned Γ Ω
  · exact ⟨Ω, .refl, hinv, hpre, rfl, rfl, .refl _, hdone, id, id, le_rfl,
      Call.FrameTransport.refl _, id, fun _ _ Ξ => Call.Env.KillCarry.refl Ξ Ω, fun _ _ => id⟩
  · simp only [Env.ExitOuterDeadPinned, not_forall] at hdone
    obtain ⟨π, x, root, ℓ, α₀, τ_p_0, τ_p, v_c, hget, hrr, hpa, hal, hnv, -, hα₀, hnp⟩ := hdone
    have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
    have hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := .base hl hrr
    have hnvis : ¬ Ω.VisiblePath π := by
      rintro ⟨x', root', hget', hva⟩
      rw [hget] at hget'
      cases hget'
      exact hnv hva
    have hsub : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v_c.toBC τ_p :=
      hinv.pinPremise_invisibleDead hr hnvis hα₀ hnp
        (Env.PinnablePath.not_insideFoldedHidingChain ⟨x, root, hget, hal⟩)
    obtain ⟨out, hwv⟩ := read_write_exists hrr (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c)
    have hw : EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c)
        (Ω.update π.pos out) := .base hl hwv rfl
    obtain ⟨hr₁, hinv₁, hto₁⟩ :=
      hinv.pinDeadMutBorrow hget hrr hpa hsub hw (.inr hnv)
        (fun π_b ℓ' a₀ p₀ p w hrb hvb ha hnp => by
          obtain ⟨hcb, -⟩ := hinv.hiddenPinnedPending π_b _ hrb hvb a₀
            (by simp [Value.ownInitLfts]) ha hnp
          exact hpre hrb hvb hcb ha hnp)
    have hlt' := EnvWrite.deadMbCount_pin hget hrr hw
    obtain ⟨Ω₁, hr₂, hinv₂, hpre₂, hto₂, hhid₂, hanc₂, hdone₂, hp2₂, hol₂, hom₂, hft₂, hvar₂,
      hkc₂, hk₂⟩ := ih _ (hn ▸ hlt') _ rfl hinv₁ (hpre.pin hget hrr hpa hw)
    have hom₁ := EnvWrite.openMbCount_pin hget hrr hpa hw
    have hhid₁ : (Ω.update π.pos out).hidden = Ω.hidden :=
      EnvWrite.hidden_eq hw (.base hl hrr) (by simp only [Value.hidden])
    have hanc₁ : (Ω.update π.pos out).anchors.Perm Ω.anchors :=
      EnvWrite.anchors_perm_of_anchorList_eq hw (.base hl hrr)
        (by simp only [Value.anchorList, Value.folds])
    have hblk : ∀ H, (Value.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c).PinBlocks H := by
      intro H
      simp [Value.PinBlocks]
    have hnmb : ∀ ℓ' a₀ a τ₀ τ₁ w₁,
        Value.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c ≠ .mutBorrow ℓ' a₀ a τ₀ τ₁ w₁ := by
      intro ℓ' a₀ a τ₀ τ₁ w₁ heq
      cases heq
    refine ⟨Ω₁, hr₁.trans hr₂, hinv₂, hpre₂, hto₂.trans hto₁, hhid₂.trans hhid₁,
      hanc₂.trans hanc₁, hdone₂, fun hp2 => hp2₂ (hp2.writeBlocker hw hblk hnmb
        (fun a => by rw [hhid₁]) (fun q => hanc₁.mem_iff)),
      fun hol => hol₂ (hol.writeBlocker hw hblk hnmb
        (fun a => by rw [hhid₁]) (fun q => hanc₁.mem_iff)), by omega,
      (Call.FrameTransport.of_envWrite_invisible hw hnvis).outFrames.trans hft₂, fun hx => ?_,
      fun L Φ Ξ => (Call.Env.KillCarry.pin hr hw (fun b r hg => by
          rw [hget] at hg
          cases hg
          exact hnv) hhid₁ (fun q => hanc₁.mem_iff)).trans (hkc₂ L Φ Ξ),
      fun K hK hk => hk₂ K hK (hK hinv.hiddenWf hget hrr hpa hw hk)⟩
    rcases EnvWrite.keepPin_read_back hl hrr hpa hw pin_childAt (hvar₂ hx) with ⟨_, he⟩ | hx₀ |
      ⟨e, S, y, -, -, -, hwy, hy⟩
    · cases he
    · exact hx₀
    · rw [hwy.pinSpineHead_eq (by simp)] at hy
      simp [Value.pinSpineHead] at hy

/-! ### Assembly -/

/-- The outer live borrows are protected: every unpinned live mutable borrow of an outer frame at a
    pin path of a named binding with a hidden initial lifetime has it protected. -/
def Env.OuterLivePinned (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), Ω.bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) → root.PinAlong π.projs →
    Ω.OutsideCurFrame π → α₀ ∈ Ω.hidden → α₀ ∈ Env.prot Γ Ω

/-- **L7.2 up to the pending exit pins from the outer frames** (R15.2): an outer borrow at a
    position pinnable for its hidden initial lifetime is at a pin path (`var_frozen`). If it is
    visible, `hidden_pinned` with pins pending protects its initial lifetime; if it is invisible
    and dead, the outer dead pins are done; if it is live, `Env.OuterLivePinned`. -/
theorem Env.HiddenPinned2Pending.of_outer {Γ : BC.LftCtx} {Ω : Env}
    (hpp : Ω.HiddenPinnedPending Γ) (hvf : Env.VarPayloadsFrozen Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hdead : Env.ExitOuterDeadPinned Γ Ω) (hlive : Env.OuterLivePinned Γ Ω) :
    Env.HiddenPinned2Pending Γ Ω := by
  intro π ℓ α₀ α τ_p_0 τ_p w hr hp hh hnp hout
  obtain ⟨x, root, hget, hal⟩ := hp
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hrr : Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    cases hr with
    | base hl' hr' =>
        rw [hl] at hl'
        cases hl'
        exact hr'
  have hnf : α₀ ∉ Γ.frozen := fun hf => by
    have h' : α₀ ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh, by simp [BC.LftCtx.lifetimes, hf]⟩
    rw [hhw.2.1] at h'
    simp at h'
  have hvar : PathElem.var ∉ π.projs := hvf.envRead_no_var hr (fun hfz => hnf hfz.1)
  have hpa : root.PinAlong π.projs := Value.PinnableAlong.pinAlong hrr hal hvar
  by_cases hva : root.VisibleAlong π.projs
  · exact (hpp π _ hr ⟨x, root, hget, hva⟩ α₀ (by simp [Value.ownInitLfts]) hh hnp).1 hout
  · cases α with
    | none => exact hnp (hdead π x root ℓ α₀ τ_p_0 τ_p w hget hrr hpa hal hva hout hh)
    | some a => exact hnp (hlive π x root ℓ α₀ a τ_p_0 τ_p w hget hrr hpa hout hh)

/-- The outer live borrows whose hidden initial lifetime was not frozen-protected at the entry of
    the phase (`Env.frz Γ₀ Ω₀`) are protected: the **arrivals** of R15.2. A borrow that was at an
    outer pin path at the phase entry had its initial lifetime frozen-protected there (R15.2's
    carry, established at the call entry); a borrow of this predicate's subject is therefore a
    callee give-back into an outer loan, or one that was blocked or in the current frame at the
    phase entry. -/
def Env.OuterLiveArrivalsPinned (Γ₀ Γ : BC.LftCtx) (Ω₀ Ω : Env) : Prop :=
  ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), Ω.bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) → root.PinAlong π.projs →
    Ω.OutsideCurFrame π → α₀ ∈ Ω.hidden → α₀ ∉ Env.frz Γ₀ Ω₀ → α₀ ∈ Env.prot Γ Ω

/-- **The outer live borrows are protected at the End exit up to the arrivals** (R15.2): an
    initial lifetime frozen-protected at the phase entry is protected at the exit
    (`Env.outerProt_exit`). -/
theorem Env.OuterLiveArrivalsPinned.outerLivePinned {Γ₀ Γ : BC.LftCtx} {Ω₀ Ω : Env}
    (harr : Env.OuterLiveArrivalsPinned Γ₀ Γ Ω₀ Ω) (hfrz : Env.frz Γ₀ Ω₀ ⊆ Env.prot Γ Ω) :
    Env.OuterLivePinned Γ Ω := by
  intro π x root ℓ α₀ α τ_p_0 τ_p w hget hrr hpa hout hh
  by_cases hf : α₀ ∈ Env.frz Γ₀ Ω₀
  · exact hfrz hf
  · exact harr π x root ℓ α₀ α τ_p_0 τ_p w hget hrr hpa hout hh hf

/-- **L7.2 up to the pending exit pins from the outer frames, pending form of the live half**: as
    `Env.HiddenPinned2Pending.of_outer`, with the outer live borrows given by
    `Env.OuterLivePending`. -/
theorem Env.HiddenPinned2Pending.of_outerPending {Γ : BC.LftCtx} {Ω : Env}
    (hpp : Ω.HiddenPinnedPending Γ) (hvf : Env.VarPayloadsFrozen Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hdead : Env.ExitOuterDeadPinned Γ Ω) (hlive : Env.OuterLivePending Γ Ω) :
    Env.HiddenPinned2Pending Γ Ω := by
  intro π ℓ α₀ α τ_p_0 τ_p w hr hp hh hnp hout
  cases α with
  | some a => exact hlive π ℓ α₀ a τ_p_0 τ_p w hr hp hh hnp hout
  | none =>
      obtain ⟨x, root, hget, hal⟩ := hp
      have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
      have hrr : Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) := by
        cases hr with
        | base hl' hr' =>
            rw [hl] at hl'
            cases hl'
            exact hr'
      have hnf : α₀ ∉ Γ.frozen := fun hf => by
        have h' : α₀ ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh, by simp [BC.LftCtx.lifetimes, hf]⟩
        rw [hhw.2.1] at h'
        simp at h'
      have hvar : PathElem.var ∉ π.projs := hvf.envRead_no_var hr (fun hfz => hnf hfz.1)
      have hpa : root.PinAlong π.projs := Value.PinnableAlong.pinAlong hrr hal hvar
      by_cases hva : root.VisibleAlong π.projs
      · exact (hpp π _ hr ⟨x, root, hget, hva⟩ α₀ (by simp [Value.ownInitLfts]) hh hnp).1 hout
      · exact hnp (hdead π x root ℓ α₀ τ_p_0 τ_p w hget hrr hpa hal hva hout hh)

end BorrowCheck.LLBCA

end
