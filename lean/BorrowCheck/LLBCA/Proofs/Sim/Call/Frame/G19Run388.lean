module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.G19Head391

/-!
# The G19 forms of the CallPtr `End {γ}` from two facts (round m388A)

`reports/bc3-wA-m388.md`. The TC-K residual reads, at the relaxed `End {γ}` after a call through a
function pointer, the G19 forms of its phase start (`ReorgEnd.G19RunForms_m384A`): at every state of
every checked End run, a non-visible mutable borrow of a named current-frame root that is not
endable, outside every entry cover, whose initial lifetime is hidden and unprotected in
`kill(Γ, Α)`, has its kill-step at its view. This file proves them from two facts:

* `ReorgEnd.G19Entry_m388A` (**E1**, P-call / R-e of `reports/bc3-wI-m378.md`): at the phase start,
  such a borrow whose initial lifetime was protected only through `Α` has its kill-step at its view;
* `ReorgEnd.G19Land_m388A` (**DF**, LD′ of `reports/bc3-wA-m380.md` cp. 5): at every state of a
  checked End run, a give-back-receiving node with a dead hard lifetime at a named current-frame
  position that is not endable at the phase start and not below an entry cover lies below a node
  whose BC view is forgettable, or below a forgettability source.

The landed borrows below a forgettable node have their kill-steps at their views
(`Env.forgCover_killForm_m388A`, the forgettability transported back to the value and
Forgettable-MutableBorrow, as in `Env.killAtViewN_of_write_m221I`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- The batch of hard shared borrows is a run of `ReorgEnd` steps (copy of `FksExit`'s private
    `ShrEnvEnd.toReorgEnd'`). -/
private theorem ShrEnvEnd.toReorgEnd_m388A {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : ShrEnvEnd Γ Ω Ω') : ReorgEnd D Δ Γ Ω Ω' := by
  induction h with
  | refl => exact .refl
  | tail _ hlast ih =>
      cases hlast with
      | kill hr hd hw => exact .tail ih (.shrBorrowKill hr hd hw)

/-! ### F: the kill-step below a forgettable node -/

/-- **A mutable borrow below a node whose BC view is forgettable has its kill-step at its view**
    (round m388A, F): at a state of the run (`Env.StateFactsM21`), a mutable borrow read below a node
    `c` whose BC view is forgettable in the phase context `Ξ`, with an initial lifetime not frozen in
    `Ξ`: below a forgettability source on its path by K1 (`Env.killForm_sourceOnPath_m369I`);
    otherwise `c`'s forgettability is transported back to the value
    (`transportForgettableBackward`) and Forgettable-MutableBorrow gives the kill-step
    (`Forgettable.killStep_or_pinnedAnchored`), a `var` payload on the way being frozen and a pinned
    anchored fold having a dead anchor (`hidden_wf_end`, no bottom on a forget-free path). -/
theorem Env.forgCover_killForm_m388A {Ξ : BC.LftCtx} {t : Env}
    (hft : Env.StateFactsM21 D Δ Ξ t) {pos : Nat} {Q R : PathElems} {c : Value}
    (hc : EnvRead t ⟨pos, Q⟩ c) {Α : BC.LftSet} {inside : Bool}
    (hf : BC.Forgettable D Δ.toBC Ξ Α inside c.toBC)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead t ⟨pos, Q ++ R⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnf : α₀ ∉ Ξ.frozen ∨ ∃ a, α = some a ∧ a ∉ Ξ.frozen) :
    HasType D Δ (Ξ.killOpt α) ∅ w τ_p := by
  obtain ⟨hwf, -, hid, ⟨Γ₀, A₀, Ω_r, heq, hri⟩, -⟩ := hft
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨b, root, hget, hrd⟩ := EnvRead.iff_bindings.mp hr
  have hmem : (b, root) ∈ t.bindings := List.mem_of_getElem? hget
  have hrc : Read root Q c := by
    obtain ⟨b', root', hget', hrd'⟩ := EnvRead.iff_bindings.mp hc
    rw [hget] at hget'
    cases hget'
    exact hrd'
  have hwfb : ∀ p ∈ t.bindings, p.2.WellFormed D Δ Ξ ∅ true := by
    have h := hwf.bindingsWf
    rwa [hid] at h
  have hwr := hwfb _ hmem
  /- a forgettability source on the path: K1 -/
  by_cases hsrc : root.SourceOnPath_m369I (Q ++ R)
  · have h := Env.killForm_sourceOnPath_m369I hwf hget hsrc hrd
    rw [hid] at h
    exact h
  have hff : root.ForgetFreeAlong (Q ++ R) := by
    rcases Read.forgetFree_cover hrd with h | ⟨Q₁, e₁, R₁, z, s, hP, hz, hzs, -⟩
    · exact h
    · exact absurd ⟨Q₁, e₁, R₁, z, s, hP, hz, hzs⟩ hsrc
  have hbotQ : PathElem.bot ∉ Q := hff.left_of_append.bot_not_mem_m44 hrc
  have hanc : root.AnchorsDead Ξ := by
    rw [heq]
    exact hri.hiddenWf.2.2.2.1 b root hmem
  have hlive : ∀ η ∈ root.hidden, η ∈ Ξ.live := fun η hη => by
    rw [← hid]
    exact (Env.hctx_live_mem_iff Ξ t η).2 (.inr (List.mem_flatMap.mpr ⟨_, hmem, hη⟩))
  have hac : root.AnchorClosed Ξ := by
    rw [← hid]
    exact Env.anchorClosed_of_mem (b := b) hmem
  have hcont : root.AnchorsContained Ξ := by
    rw [heq]
    exact hri.hiddenWf.2.2.2.2 b root hmem
  have hwc := hwr.read_at hrc hD
  have hvalc : c.AllValidLifetimes (Env.hctx Γ₀ t) :=
    (hri.allValid _ hmem).read hrc
  have hHLc : c.HiddenLive Ξ := fun η hη => hlive η (hrc.hidden_subset η hη)
  have hADc : c.AnchorsDead Ξ := hanc.read hbotQ hrc
  have hbt : BC.Forgettable D Δ.toBC Ξ Α true c.toBC := by
    cases inside
    · exact hf.inside_true
    · exact hf
  have hft := transportForgettableBackward hD hwc hvalc rfl hbt.change_alpha_inside hHLc hADc
  have hR : Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    obtain ⟨m, hm, hmR⟩ := Read.split hrd
    obtain rfl := Read.det hm hrc
    exact hmR
  rcases Forgettable.killStep_or_pinnedAnchored hD hwr hlive hac hcont hrc
      (.inl ⟨_, _, hft⟩) hR with hk | ⟨Q', e, R', y, d, hP, hQ', hyd, hdR, hb⟩
  · exact hk
  · exfalso
    rcases hb with ⟨name, rfl⟩ | hpin
    · have hfr := (hri.varFrozen _ hmem hQ').read hdR
      simp only [Value.Frozen] at hfr
      rcases hnf with hnf | ⟨a, rfl, hnf⟩
      · apply hnf
        rw [heq]
        exact Env.frozen_subset_hctx _ t (by rw [hri.group.killSet_frozen]; exact hfr.1)
      · apply hnf
        rw [heq]
        exact Env.frozen_subset_hctx _ t (by rw [hri.group.killSet_frozen]; exact hfr.2.1)
    · obtain ⟨T, n, cons, αs, τs, υs, ηs, z, φ, rfl, hz, -⟩ := hpin
      have hbot' : PathElem.bot ∉ Q' := by
        have hff' : root.ForgetFreeAlong (Q' ++ e :: R') := by rw [← hP]; exact hff
        exact hff'.left_of_append.bot_not_mem_m44 hQ'
      have hdead := (hanc.read hbot' hQ').1
      exact BC.LftDead.not_live hdead hz

/-! ### The two facts -/

/-- Proof-only (round m388A): **a forgettable ancestor-or-self**: the node read at a prefix of `π`
    in `s` has a BC view forgettable in `Ξ`. -/
def Env.ForgCov_m388A (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (s : Env) (π : Path) :
    Prop :=
  ∃ (Q R : PathElems) (c : Value) (Α : BC.LftSet) (inside : Bool), π.projs = Q ++ R ∧
    EnvRead s ⟨π.pos, Q⟩ c ∧ BC.Forgettable D Δ.toBC Ξ Α inside c.toBC

/-- Proof-only (round m388A): **the receiving node `v` at `π` of a landing step of `s`**, with its
    dying lifetime or its broken cycle: the mutable or virtual mutable loan of MutableBorrow-Kill /
    PinnedMutableBorrow-Kill / VirtualMutableLoan, the cyclic mutable loan of CyclicMutableBorrow
    (its cyclic borrow beside it), the reserved borrow of ReservedBorrow-Activate, the cyclic reserved
    borrow of CyclicReservedBorrow (its cyclic reserved loan beside it), the cyclic reserved loan of
    CyclicReservedBorrow-MutReturn. -/
def Env.LandSite_m388A (Ξ : BC.LftCtx) (s : Env) (π : Path) : Value → Prop
  | .mutLoan _ _ α₀ _ _ _ => BC.LftDead Ξ (some α₀)
  | .virtualMutLoan α₀ _ _ _ _ => BC.LftDead Ξ (some α₀)
  | .cyclicMutLoan _ ℓ Α_c _ _ _ => ∃ (π_b : Path) (β : Option Lifetime) (τ_p_0 τ_p τ_c_0 τ_c : BC.Ty)
      (v_c : Value), EnvRead s π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) ∧
      Path.Disjoint π_b π
  | .resBorrow _ _ α₀ _ _ _ _ _ _ _ => BC.LftDead Ξ (some α₀)
  | .cyclicResBorrow ℓ Α_c β₀ _ _ _ _ _ => ∃ (π_l : Path) (vis : Bool) (β : Lifetime)
      (τ_f : BC.Ty) (τs : List BC.Ty) (v_c : Value),
      EnvRead s π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c) ∧ Path.Disjoint π_l π
  | .cyclicResLoan _ _ _ β₀ _ _ _ _ => BC.LftDead Ξ (some β₀)
  | _ => False

/-- Proof-only (round m388A): **DF, LD′ at the landings of the End run** (`reports/bc3-wA-m380.md`
    cp. 5, `reports/bc3-wI-m378.md` cp. 1–3): at every state of a checked run of the phase from `Ω`,
    the receiving node of a landing step (`Env.LandSite_m388A`) at a current-frame position of a
    named root that is not endable at `Ω` and not below an entry cover
    (`ReorgEnd.EntryCovered_m380A`) has a forgettable ancestor-or-self (`Env.ForgCov_m388A`). At the
    CallPtr `End {γ}`: a dying loan of a named caller root outside `π_dest` is a caller loan whose
    lifetime the callee revealed (and possibly collapsed onto `γ`, crate LDX) or a landed one, below
    the `⊥` of its typed container's bound; a broken cycle lies in landed content (the cycles are
    closed at the entry, `Env.ClosedCycles`, and a cycle breaks only when a dying borrow between the
    cyclic borrow and its loan gives back), below its landing site. Round m391A (DF′): the state is
    well formed (every use is at the source of a checked step), and the cover may also be a
    forgettability source strictly above the site (`Env.SrcAbove_m391A`; closed by K1,
    `Env.srcAbove_killForm_m391A`) — the entry gives no forgettable ancestor below a source. -/
def ReorgEnd.G19LandAt_m391A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ {Ω_b s : Env}, ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b →
    ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b s →
    Env.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) s true →
    ∀ (π : Path) (v : Value), EnvRead s π v →
    Env.LandSite_m388A (Env.hctx (Γ.kill Alpha) Ω) s π v →
    π.pos < Ω.curFrame.bindings.length →
    (∃ (x : String) (r : Value), Ω.curFrame.bindings[π.pos]? = some (.named x, r) ∧
      ¬ r.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω)) →
    ¬ ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω π →
    Env.ForgCov_m388A D Δ (Env.hctx (Γ.kill Alpha) Ω) s π ∨ Env.SrcAbove_m391A s π

/-- Proof-only (round m388A; round m391A: DF′): **DF′ at a phase start** satisfying the simulation
    invariant whose ended set keeps the frozen lifetimes (`ReorgEnd.G19LandAt_m391A`). -/
def ReorgEnd.G19Land_m388A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  Env.SimInvariant D Δ Γ [] Ω → BC.NoOutliveFrozen Γ Alpha →
    (∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live) →
    ReorgEnd.G19LandAt_m391A D Δ Γ Alpha Ω

/-- Proof-only (round m388A): **E1, the G19-L entry fact** (m377I's `Env.G19KillIfHard_m377I`,
    P-call and R-e of `reports/bc3-wI-m378.md`, with the slice's root conditions): at the phase start,
    a mutable borrow of a named current-frame root that is not endable, not below an entry cover,
    whose initial lifetime is hidden and protected in `Γ` but not in `kill(Γ, Α)`, off the folds
    hiding its chain, has its kill-step at its view in the phase context. -/
def ReorgEnd.G19Entry_m388A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ (π : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → π.pos < Ω.curFrame.bindings.length →
    (∃ (x : String) (r : Value), Ω.curFrame.bindings[π.pos]? = some (.named x, r) ∧
      ¬ r.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω)) →
    ¬ ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω π →
    α₀ ∈ Ω.hidden → α₀ ∈ Env.prot Γ Ω → α₀ ∉ Env.prot (Γ.kill Alpha) Ω →
    ¬ Ω.InsideFoldedHidingChain π α₀ →
    HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω).killOpt α) ∅ w τ_p

/-! ### The cover across a landing step -/

/-- **A forgettable ancestor-or-self is kept by a lowering write at it or beside it.** -/
theorem Env.ForgCov_m388A.write {Ξ : BC.LftCtx} {X X' : Env} {π_w π : Path} {old new : Value}
    (h : Env.ForgCov_m388A D Δ Ξ X π) (hr : EnvRead X π_w old) (hw : EnvWrite X π_w new X')
    (hvw : Env.VariantsWf D Δ X) (hlow : ∀ Α, BC.Subtype D Δ.toBC Ξ Α new.toBC old.toBC)
    (hpos : π_w = π ∨ Path.Disjoint π_w π) : Env.ForgCov_m388A D Δ Ξ X' π := by
  obtain ⟨Q, R, c, Α, inside, hπ, hc, hf⟩ := h
  by_cases hp : π_w.pos = π.pos
  · cases hw with
    | @base v v' hl hwr hΩ =>
        have hrv : Read v π_w.projs old := (EnvRead.root_iff_m380A hl).mp hr
        rw [hp] at hl
        have hl' : X'.lookup π.pos = some v' := by
          rw [hΩ, hp]
          exact Env.lookup_update_self hl
        have hrc : Read v Q c := (EnvRead.root_iff_m380A hl).mp hc
        have hn : ¬ ∃ e T, Q = π_w.projs ++ e :: T := by
          rintro ⟨e, T, hQ⟩
          rcases hpos with rfl | hd
          · have hlen := congrArg List.length hπ
            rw [hQ] at hlen
            simp only [List.length_append, List.length_cons] at hlen
            omega
          · exact hd.1 ⟨hp, ⟨e :: T ++ R, by rw [hπ, hQ]; simp⟩⟩
        obtain ⟨c', hc', h | ⟨T, hT, hwT⟩⟩ := Write.read_fwd_m380A hwr hrc hn
        · subst h
          exact ⟨Q, R, c', Α, inside, hπ, (EnvRead.root_iff_m380A hl').mpr hc', hf⟩
        · have hco : Read c T old := by
            rw [hT] at hrv
            obtain ⟨m, hm, hmT⟩ := Read.split hrv
            obtain rfl := Read.det hm hrc
            exact hmT
          exact ⟨Q, R, c', Α, inside, hπ, (EnvRead.root_iff_m380A hl').mpr hc',
            BC.Forgettable.of_subtype (hwT.subtype_back_le hco hlow ((hvw.root hl).read hrc) Α) hf⟩
  · exact ⟨Q, R, c, Α, inside, hπ,
      (hw.read_disjoint (p' := ⟨π.pos, Q⟩) (Path.disjoint_of_pos_ne hp)).mpr hc, hf⟩

/-- **F at a covered landing**: a mutable borrow of the landed value, below a forgettable
    ancestor-or-self of the landing site at the target state, has its kill-step at its view. -/
theorem Env.ForgCov_m388A.killForm {Ξ : BC.LftCtx} {t : Env} {π : Path}
    (hft : Env.StateFactsM21 D Δ Ξ t) (h : Env.ForgCov_m388A D Δ Ξ t π) {S : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead t (π ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnf : α₀ ∉ Ξ.frozen ∨ ∃ a, α = some a ∧ a ∉ Ξ.frozen) :
    HasType D Δ (Ξ.killOpt α) ∅ w τ_p := by
  obtain ⟨Q, R, c, Α, inside, hπ, hc, hf⟩ := h
  have hr' : EnvRead t ⟨π.pos, Q ++ (R ++ S)⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    have he : π ++ S = ⟨π.pos, Q ++ (R ++ S)⟩ := by
      obtain ⟨p, P⟩ := π
      change (⟨p, P ++ S⟩ : Path) = ⟨p, Q ++ (R ++ S)⟩
      change P = Q ++ R at hπ
      rw [hπ, List.append_assoc]
    rw [← he]
    exact hr
  exact Env.forgCover_killForm_m388A hft hc hf hr' hnf

/-! ### A landing of the run outside the evidence positions -/

/-- An entry cover above a path is one above every extension of it. -/
theorem ReorgEnd.EntryCovered_m380A.append_m388A {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {π : Path} (h : ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω π) (S : PathElems) :
    ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω (π ++ S) := by
  obtain ⟨Q, P, hπ, hc⟩ := h
  exact ⟨Q, P ++ S, by simp [hπ], hc⟩

/-- A hidden initial lifetime unprotected in `kill(Γ, Α)` is not frozen in the phase context. -/
theorem ReorgEnd.notFrozen_m388A {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hhw : Env.HiddenWf Γ Ω) {α₀ : Lifetime} (hα₀ : α₀ ∈ Ω.hidden)
    (hunp : α₀ ∉ Env.prot (Γ.kill Alpha) Ω) : α₀ ∉ (Env.hctx (Γ.kill Alpha) Ω).frozen := by
  classical
  intro hfz
  rcases Env.hctx_frozen_sub_prot hfz with h | h
  · exact hhw.not_live α₀ hα₀ (Finset.filter_subset _ _ ((Γ.kill Alpha).frozenLive h))
  · exact hunp h

/-- **A landed borrow outside the evidence positions has its kill-step at its view** (round m388A,
    DF + F): the landing site `π_w` (the receiving node `v` of a run state `s`) is a current-frame
    position of a named root outside `S` — hence not endable — and outside the entry covers, so DF
    gives it a forgettable ancestor-or-self at `s`; the step's writes keep it (`hcarry`) and F closes
    the landed borrow at the target state `t`. -/
theorem ReorgEnd.g19LandForm_m388A {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω_b : Env}
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hL : ReorgEnd.G19LandAt_m391A D Δ Γ Alpha Ω)
    {S : Set Nat}
    (hS : ∀ {pos : Nat} {x : String} {v : Value}, Ω.curFrame.bindings[pos]? = some (.named x, v) →
      v.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω) → pos ∈ S)
    {s t : Env} (hs : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b s)
    (hwfs : Env.WellFormed D Δ (Env.hctx (Γ.kill Alpha) Ω) s true)
    {π_w : Path} {v : Value} (hrv : EnvRead s π_w v)
    (hdr : Env.LandSite_m388A (Env.hctx (Γ.kill Alpha) Ω) s π_w v)
    (hcarry : Env.ForgCov_m388A D Δ (Env.hctx (Γ.kill Alpha) Ω) s π_w ∨ Env.SrcAbove_m391A s π_w →
      Env.ForgCov_m388A D Δ (Env.hctx (Γ.kill Alpha) Ω) t π_w ∨ Env.SrcAbove_m391A t π_w)
    (hft : Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) t) {S_t : PathElems}
    (hO : ¬ (Ω.OutsideCurFrame (π_w ++ S_t) ∨ ReorgEnd.EvCovPos_m380A D Δ Γ Alpha Ω S (π_w ++ S_t)))
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead t (π_w ++ S_t) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnf : α₀ ∉ (Env.hctx (Γ.kill Alpha) Ω).frozen ∨
      ∃ a, α = some a ∧ a ∉ (Env.hctx (Γ.kill Alpha) Ω).frozen) :
    HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω).killOpt α) ∅ w τ_p := by
  classical
  have hlt : π_w.pos < Ω.curFrame.bindings.length := by
    have h : ¬ Ω.OutsideCurFrame (π_w ++ S_t) := fun h' => hO (.inl h')
    unfold Env.OutsideCurFrame at h
    simp only [Path.append_pos] at h
    omega
  have hnR : ¬ ReorgEnd.EvRootPos_m371A Ω S (π_w ++ S_t) := fun h => hO (.inr (.inl h))
  have hroot : ∃ (x : String) (r : Value), Ω.curFrame.bindings[π_w.pos]? = some (.named x, r) ∧
      ¬ r.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω) := by
    obtain ⟨⟨b, r⟩, hget⟩ : ∃ p, Ω.curFrame.bindings[π_w.pos]? = some p :=
      Option.isSome_iff_exists.mp (by simp [hlt])
    have hget' : Ω.bindings[π_w.pos]? = some (b, r) := by
      rw [← Env.curFrame_bindings_getElem? hlt]
      exact hget
    cases b with
    | anon =>
        exact absurd ⟨by simpa using hlt, fun b' r' h => by
          simp only [Path.append_pos] at h
          rw [hget'] at h
          cases h
          exact .inl rfl⟩ hnR
    | named x =>
        refine ⟨x, r, hget, fun he => hnR ⟨by simpa using hlt, fun b' r' h => ?_⟩⟩
        exact .inr (by simpa using hS hget he)
  have hnce : ¬ ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω π_w := fun h =>
    hO (.inr (.inr ⟨by simpa using hlt, h.append_m388A S_t⟩))
  rcases hcarry (hL hbatch hs hwfs π_w v hrv hdr hlt hroot hnce) with h | h
  · exact h.killForm hft hr hnf
  · exact Env.srcAbove_killForm_m391A hft h hr

/-! ### The lowering writes of the landing steps (as in `DirectReorgEnd.writes_m380A`) -/

private theorem cyclicGiveBack_eq_m388A {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α_l : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {v_f : Value}
    (hto : v_f.toBC = latestFuture τ_f τs) :
    (if vis then Value.fakeMutLoan α_l v_f else v_f).toBC =
      (Value.cyclicMutLoan vis ℓ Α_c α_l τ_f τs).toBC := by
  cases vis with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto]
  | true => simp only [↓reduceIte, Value.toBC, hto]

private theorem resActBorrow_eq_m388A {res_b : Bool} {ℓ : LoanId} {α₀ α_b β₀ : Lifetime}
    {β_b : Option Lifetime} {τ_p_b τ_f_b_0 τ_f_b : BC.Ty} {τ_s_b : List BC.Ty}
    {v_p : Value} (hto : v_p.toBC = latestFuture τ_p_b τ_s_b) :
    (if res_b then
        Value.activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p)
      else .mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p).toBC =
      (Value.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b).toBC := by
  cases res_b with
  | true => simp [Value.toBC]
  | false => simp [Value.toBC, hto]

private theorem cycResLoan_eq_m388A {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β₀ β : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value} :
    (Value.mutLoan vis ℓ β₀ β τ_f τs).toBC = (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c).toBC := by
  cases vis with
  | false => simp [Value.toBC]
  | true => simp [Value.toBC]

/-! ### The moving off-rest at the G19 landings -/

section OffU
variable {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω_b : Env}

/-- **A moving off-rest off the outer and evidence positions** (round m388A): for a class `C` whose
    members off the outer positions have an initial lifetime not frozen in the phase context, every
    landing field of `Env.ClassKillFormsMovingRestOff_m231B` asks a landed member at a current-frame
    position outside `ReorgEnd.EvCovPos_m380A`; it has its kill-step at its view by DF + F
    (`ReorgEnd.g19LandForm_m388A`), the step's first write (if any) being beside the landing site and
    both writes lowering. -/
theorem ReorgEnd.g19Off_m388A (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hL : ReorgEnd.G19LandAt_m391A D Δ Γ Alpha Ω) {S : Set Nat}
    (hS : ∀ {pos : Nat} {x : String} {v : Value}, Ω.curFrame.bindings[pos]? = some (.named x, v) →
      v.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω) → pos ∈ S)
    {H : Lifetime → Prop} {C : Env → Path → Lifetime → Option Lifetime → Prop}
    (hnf : ∀ {x : Env} {ρ : Path} {β₀ : Lifetime} {β : Option Lifetime}, C x ρ β₀ β →
      ¬ Ω.OutsideCurFrame ρ →
      β₀ ∉ (Env.hctx (Γ.kill Alpha) Ω).frozen ∨
        ∃ a, β = some a ∧ a ∉ (Env.hctx (Γ.kill Alpha) Ω).frozen) :
    Env.ClassKillFormsMovingRestOff_m231B D Δ (Env.hctx (Γ.kill Alpha) Ω) H
      (Env.AndStateNfrM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) C
        (fun x => Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) x ∧
          ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b x))
      (fun s => (ReorgEnd.KSReach D Δ Γ Alpha Ω s ∧
          Env.OuterFramesFrozen (Env.hctx Γ Ω) s) ∧
        Env.PhaseSrcM6 D Δ (Env.hctx (Γ.kill Alpha) Ω) s ∧
        (Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) s ∧
          ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b s))
      (fun ρ => Ω.OutsideCurFrame ρ ∨ ReorgEnd.EvCovPos_m380A D Δ Γ Alpha Ω S ρ) := by
  classical
  refine { mutBorrowKill := ?_, virtualMutLoan := ?_, pinnedMutBorrowKill := ?_,
           cyclicMutBorrow := ?_, resBorrowActivate := ?_, cyclicResBorrow := ?_,
           cyclicResBorrowMutReturn := ?_ }
  · intro s Ω₁ t π_b π_l vis_l ℓ α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v_f Α_l hwf hΞ hR hO hrb hrl
      hdisj hα₀ hα' hw₁ hseq hw₂ S_t ℓ' β₀ β σ_0 σ w' hnP hr hvis hc hn
    have hoff := fun h => hnP (.inr h)
    obtain ⟨Αb, hvb⟩ := hwf.readValue_ext hΞ hrb
    have hlb : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) Α
        (Value.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) v_c.toBC none).toBC
        (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c).toBC := fun _ => by
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe (hα₀.leDead hvb.1)) (.reflOld rfl) (.reflOld rfl)
    have hrl₁ := (hw₁.read_disjoint hdisj).mpr hrl
    refine ReorgEnd.g19LandForm_m388A hbatch hL hS hR.2.2.2 hwf hrl hα₀ (fun h => ?_) hc.2.1.1
      hoff ((EnvWrite.read_written hw₂).append hr) (hnf hc.1 fun h => hoff (.inl h))
    rcases h with h | h
    · exact .inl ((h.write hrb hw₁ hwf.variantsWf hlb (.inr hdisj)).write hrl₁ hw₂
        (hw₁.variantsWf hwf.variantsWf (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)))
        (Value.giveBackLe_mutLoan_m44 hseq.toBC_latest (hα'.imp (·.2) (·.2))) (.inl rfl))
    · exact .inr ((h.carry hw₁ hrb hdisj.not_strict_m391A).carry hw₂ hrl₁
        (Path.not_strict_self_m391A _))
  · intro s t π_l α₀ α α' v v_f τ_f τs Α_l hwf hΞ hR hO hr hα₀ hα' hseq hw S_t ℓ' β₀ β σ_0 σ w'
      hnP hr' hvis hc hn
    have hoff := fun h => hnP (.inr h)
    exact ReorgEnd.g19LandForm_m388A hbatch hL hS hR.2.2.2 hwf hr hα₀
      (fun h => h.imp (fun h => h.write hr hw hwf.variantsWf (Value.giveBackLe_virtualMutLoan_m44
          hseq.toBC_latest (hα'.imp (·.2) (·.2))) (.inl rfl))
        (fun h => h.carry hw hr (Path.not_strict_self_m391A _))) hc.2.1.1 hoff
      ((EnvWrite.read_written hw).append hr') (hnf hc.1 fun h => hoff (.inl h))
  · intro s Ω₁ t π_b π_l vis_l ℓ α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v_f Α_l hwf hΞ hR hO hrb
      hrl hdisj hα₀ hα' hw₁ hseq hw₂ S_t ℓ' β₀ β' σ_0 σ w' hnP hr hvis hc hn
    have hoff := fun h => hnP (.inr h)
    obtain ⟨Αb, hvb⟩ := hwf.readValue_ext hΞ hrb
    have hlb : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) Α
        (Value.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) τ_c none).toBC
        (Value.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c).toBC := fun _ => by
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hvb.2.2.2.2.2.2) (.reflOld rfl) (.reflOld rfl)
    have hrl₁ := (hw₁.read_disjoint hdisj).mpr hrl
    refine ReorgEnd.g19LandForm_m388A hbatch hL hS hR.2.2.2 hwf hrl hα₀ (fun h => ?_) hc.2.1.1
      hoff ((EnvWrite.read_written hw₂).append hr) (hnf hc.1 fun h => hoff (.inl h))
    rcases h with h | h
    · exact .inl ((h.write hrb hw₁ hwf.variantsWf hlb (.inr hdisj)).write hrl₁ hw₂
        (hw₁.variantsWf hwf.variantsWf (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)))
        (Value.giveBackLe_mutLoan_m44 hseq.toBC_latest (hα'.imp (·.2) (·.2))) (.inl rfl))
    · exact .inr ((h.carry hw₁ hrb hdisj.not_strict_m391A).carry hw₂ hrl₁
        (Path.not_strict_self_m391A _))
  · intro s Ω₁ t π_b π_l vis_l ℓ Α_c α_l β τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c v_f Α_l hwf hΞ hR hO hrb
      hrl hdisj hw₁ hseq hw₂ S_t ℓ' β₀ β' σ_0 σ w' hnP hr hvis hc hn
    obtain ⟨Αb, hvb⟩ := hwf.readValue_ext hΞ hrb
    have hlb : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) Α
        (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).toBC
        (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c).toBC := fun _ => by
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hvb.2.1) (.reflOld rfl) (.reflOld rfl)
    have hrl₁ := (hw₁.read_disjoint hdisj).mpr hrl
    refine ReorgEnd.g19LandForm_m388A hbatch hL hS hR.2.2.2 hwf hrl
      ⟨π_b, _, _, _, _, _, _, hrb, hdisj⟩ (fun h => ?_) hc.2.1.1 hnP
      ((EnvWrite.read_written hw₂).append hr) (hnf hc.1 fun h => hnP (.inl h))
    rcases h with h | h
    · exact .inl ((h.write hrb hw₁ hwf.variantsWf hlb (.inr hdisj)).write hrl₁ hw₂
        (hw₁.variantsWf hwf.variantsWf (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)))
        (fun _ => .reflOld (cyclicGiveBack_eq_m388A hseq.toBC_latest)) (.inl rfl))
    · exact .inr ((h.carry hw₁ hrb hdisj.not_strict_m391A).carry hw₂ hrl₁
        (Path.not_strict_self_m391A _))
  · intro s Ω₁ t π_l π_b res_l res_b vis ℓ α₀ α_b β₀ α_l β_b β_l τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b
      τ_s_l τ_s_b v_c v_p Α_b nl hwf hΞ hR hO hrl hrb hα₀ hdisj hseq hno hnlw heq hnlH hnlh hw₁ hw₂
      S_t ℓ' β₀' β' σ_0 σ w' hnP hr hvis hc hn
    have hoff := fun h => hnP (.inr h)
    have hrb₁ := (hw₁.read_disjoint hdisj).mpr hrb
    exact ReorgEnd.g19LandForm_m388A hbatch hL hS hR.2.2.2 hwf hrb hα₀
      (fun h => h.imp (fun h => (h.write hrl hw₁ hwf.variantsWf (fun _ => .reflOld heq) (.inr hdisj)).write
          hrb₁ hw₂ (hw₁.variantsWf hwf.variantsWf hnlw) (fun _ => .reflOld (resActBorrow_eq_m388A hseq.toBC_latest)) (.inl rfl))
        (fun h => (h.carry hw₁ hrl hdisj.not_strict_m391A).carry hw₂ hrb₁
          (Path.not_strict_self_m391A _)))
      hc.2.1.1 hoff ((EnvWrite.read_written hw₂).append hr) (hnf hc.1 fun h => hoff (.inl h))
  · intro s Ω₁ t π_l π_b vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c v_p Α_b hwf hΞ hR hO hrl
      hrb hdisj hseq hw₁ hw₂ S_t ℓ' β₀' β' σ_0 σ w' hnP hr hvis hc hn
    have hoff := fun h => hnP (.inr h)
    have hrb₁ := (hw₁.read_disjoint hdisj).mpr hrb
    exact ReorgEnd.g19LandForm_m388A hbatch hL hS hR.2.2.2 hwf hrb
      ⟨π_l, _, _, _, _, _, hrl, hdisj⟩
      (fun h => h.imp (fun h => (h.write hrl hw₁ hwf.variantsWf (fun _ => .reflOld cycResLoan_eq_m388A)
          (.inr hdisj)).write hrb₁ hw₂ (hw₁.variantsWf hwf.variantsWf Value.VariantsWf.mutLoan)
          (fun _ => .reflOld (by simp [Value.toBC, hseq.toBC_latest])) (.inl rfl))
        (fun h => (h.carry hw₁ hrl hdisj.not_strict_m391A).carry hw₂ hrb₁
          (Path.not_strict_self_m391A _)))
      hc.2.1.1 hoff ((EnvWrite.read_written hw₂).append hr) (hnf hc.1 fun h => hoff (.inl h))
  · intro s t π_l vis ℓ Α_c β₀ β_l τ_f τs v_c v_p v_f Α_l hwf hΞ hR hO hrl hβ₀ hseq hw S_t ℓ' β₀'
      β σ_0 σ w' hnP hr hvis hc hn
    have hoff := fun h => hnP (.inr h)
    exact ReorgEnd.g19LandForm_m388A hbatch hL hS hR.2.2.2 hwf hrl hβ₀
      (fun h => h.imp (fun h => h.write hrl hw hwf.variantsWf (Value.giveBackLe_mutReturn_m44 hseq.toBC_latest
          (BC.LftLe.endLft_left _)) (.inl rfl))
        (fun h => h.carry hw hrl (Path.not_strict_self_m391A _)))
      hc.2.1.1 hoff ((EnvWrite.read_written hw).append hr) (hnf hc.1 fun h => hoff (.inl h))

end OffU

/-- The current-frame members of Route K's dead-view class have a non-frozen initial lifetime. -/
theorem ReorgEnd.KSClassFD_m376A.notFrozen_m388A {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} (hhw : Env.HiddenWf Γ Ω) {x : Env} {ρ : Path} {β₀ : Lifetime}
    {β : Option Lifetime} (hc : ReorgEnd.KSClassFD_m376A Γ Alpha Ω x ρ β₀ β)
    (ho : ¬ Ω.OutsideCurFrame ρ) : β₀ ∉ (Env.hctx (Γ.kill Alpha) Ω).frozen := by
  classical
  rcases hc.1 with h | ⟨h, -, -⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp h
    exact ReorgEnd.notFrozen_m388A hhw (List.mem_toFinset.mp h1)
      fun hp => h2 (Env.prot_mono Ω (Finset.filter_subset _ _) hp)
  · exact absurd h ho

/-! ### The L part of the slice: its class -/

/-- Proof-only (round m388A): **the G19-L class of the phase start `Ω₀`**: a borrow whose initial
    lifetime is hidden, protected in `Γ` but not in `kill(Γ, Α)` (protected through `Α` only), at a
    current-frame position, off the folds of the state hiding its chain. -/
def ReorgEnd.G19ClassL_m388A (Γ : BC.LftCtx) (Alpha : Finset Lifetime) (Ω₀ : Env) :
    Env → Path → Lifetime → Option Lifetime → Prop :=
  fun u π α₀ _ => (α₀ ∈ Ω₀.hidden ∧ α₀ ∈ Env.prot Γ Ω₀ ∧ α₀ ∉ Env.prot (Γ.kill Alpha) Ω₀) ∧
    ¬ Ω₀.OutsideCurFrame π ∧ ¬ ∃ η ∈ insert α₀ (Env.chain Ω₀ α₀), u.InsideFoldedHiding π η

/-- Proof-only (round m388A): the filter of the G19-L run: every hidden lifetime of the phase start
    (the class's members are asked visible or not). -/
def ReorgEnd.G19HidL_m388A (Ω₀ : Env) : Lifetime → Prop := fun a => a ∈ Ω₀.hidden

theorem ReorgEnd.G19ClassL_m388A.back (Γ : BC.LftCtx) (Alpha : Finset Lifetime) (Ω₀ x y : Env) :
    Env.ClassBackM231 (ReorgEnd.G19ClassL_m388A Γ Alpha Ω₀) x y :=
  fun _ _ _ hg h => ⟨h.1, h.2.1, fun ⟨η, hη, hi⟩ => h.2.2 ⟨η, hη, hg η hi⟩⟩

theorem ReorgEnd.G19ClassL_m388A.move {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω₀ : Env}
    {s t : Env} {ρ_s ρ_t : Path} (hpos : ρ_s.pos = ρ_t.pos)
    (hfold : ∀ η, s.InsideFoldedHiding ρ_s η → t.InsideFoldedHiding ρ_t η)
    {β₀ : Lifetime} {β β' : Option Lifetime}
    (h : ReorgEnd.G19ClassL_m388A Γ Alpha Ω₀ t ρ_t β₀ β) :
    ReorgEnd.G19ClassL_m388A Γ Alpha Ω₀ s ρ_s β₀ β' := by
  refine ⟨h.1, ?_, fun ⟨η, hη, hi⟩ => h.2.2 ⟨η, hη, hfold η hi⟩⟩
  have h2 := h.2.1
  unfold Env.OutsideCurFrame at h2 ⊢
  rw [hpos]
  exact h2

theorem ReorgEnd.G19ClassL_m388A.notFrozen {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} (hhw : Env.HiddenWf Γ Ω) {x : Env} {ρ : Path} {β₀ : Lifetime}
    {β : Option Lifetime} (hc : ReorgEnd.G19ClassL_m388A Γ Alpha Ω x ρ β₀ β) :
    β₀ ∉ (Env.hctx (Γ.kill Alpha) Ω).frozen :=
  ReorgEnd.notFrozen_m388A hhw hc.1.1 hc.1.2.2

/-! ### The L part: the forms at the evidence positions (twins of `ReorgEnd.ksE_form_m371A` and
`ReorgEnd.ksCover_form_m380A` for a hidden initial lifetime unprotected in `kill(Γ, Α)`) -/

section EvL
variable {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω_b : Env}

/-- **K1 / W / CE at an evidence position** (round m388A): at a state `t` of the run, a mutable
    borrow at a position of `ReorgEnd.EvCovPos_m380A` whose initial lifetime is hidden and
    unprotected in `kill(Γ, Α)`, off the folds of `t` hiding its chain, has its kill-step at its
    view: K1 below an anonymous root, W's closure below a root of `S`, CE below an entry cover. -/
theorem ReorgEnd.evForm_m388A (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b) {S : Set Nat}
    (hSE : S ⊆ Env.endableRootPos D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω)
    {t : Env} (hft : Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) t)
    (hct : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b t)
    {ρ : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hα₀ : α₀ ∈ Ω.hidden ∧ α₀ ∉ Env.prot (Γ.kill Alpha) Ω)
    (hex : ¬ ∃ η ∈ insert α₀ (Env.chain Ω α₀), t.InsideFoldedHiding ρ η)
    (hE : ReorgEnd.EvCovPos_m380A D Δ Γ Alpha Ω S ρ)
    (hr : EnvRead t ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω).killOpt α) ∅ w τ_p := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hup : Env.UpWf Γ Ω := by simpa [Env.consAnonList] using hinv.upWf
  have hKΞ : (Env.hctx Γ Ω).kill (Alpha.filter (· ∉ Ω.hidden)) = Env.hctx (Γ.kill Alpha) Ω :=
    Env.hctx_killSet_filter hhw.not_live hgroup hup hup_live
  have htr : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω t :=
    (ShrEnvEnd.toReorgEnd_m388A (D := D) (Δ := Δ) hbatch).trans hct.toReorgEnd
  obtain ⟨hwft, hanont, hclt, ⟨Γ₀, A₀, Ω_r, heq, hri⟩, -⟩ := hft
  have hAD : ∀ p ∈ t.bindings, p.2.AnchorsDead (Env.hctx (Γ.kill Alpha) Ω) :=
    fun p hp => heq ▸ hri.hiddenWf.2.2.2.1 p.1 p.2 hp
  have hwfΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  have hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) α (some α₀) := by
    intro ρ ℓ α₀ τ₀ α τ hr
    obtain ⟨Α, hv⟩ := hwfΩ.toWellFormed.readValue_hctx hr
    exact hle.lftLe hv.1
  rcases hE with hE | ⟨hlt₀, hce⟩
  · obtain ⟨b, root, hb, hrd⟩ := EnvRead.iff_bindings.mp hr
    have hsh : Env.ShapeBack Ω t := Env.ShapeBack.of_reorgEnd htr
    obtain ⟨r₀, hb₀⟩ := hsh.1 _ b root hb
    have hlt : ρ.pos < t.curFrame.bindings.length := by
      have h2 := hsh.2
      have h1 := hE.1
      omega
    cases b with
    | anon =>
        have h := Env.killForm_anon_m369I hwft (by rw [hclt]; exact hanont) hb hrd
        rw [hclt] at h
        exact h
    | named y =>
        have hS : ρ.pos ∈ S := by
          rcases hE.2 _ r₀ hb₀ with h | h
          · cases h
          · exact h
        have hsrct : Env.SourceAt D Δ (Env.hctx Γ Ω) Γ (Alpha.filter (· ∉ Ω.hidden)) S t :=
          Env.SourceAt.checked hKΞ hct
            (Env.SourceAt.shrEnvEnd_m371A hKΞ hsb hbatch (hinv.sourceAtScoped_m371A hgroup hup_live hSE)
              hwfΩ.toWellFormed.variantsWf)
        rcases ReorgEnd.evidenceRoot_core_m371A hhw hgroup hup hup_live hwft hclt hAD hsrct
            (ReorgEnd.hidden_iff htr) hr hα₀.1 hα₀.2 hb hS hlt with hk | ⟨-, hex'⟩
        · exact hk
        · exact absurd hex' hex
  · obtain ⟨Q, P, hπ, hcov, -⟩ := hce
    obtain ⟨-, c, hcr, hsrc⟩ :=
      Env.CoverAt_m380A.checked hKΞ hct (Env.CoverAt_m380A.shrEnvEnd hKΞ hsb hbatch hcov
        hwfΩ.toWellFormed.variantsWf)
    have hrc : Read c P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
      have hr' : EnvRead t ⟨ρ.pos, Q ++ P⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
        rw [← hπ]; exact hr
      obtain ⟨c', hc', hrc'⟩ := EnvRead.split hr'
      obtain rfl := EnvRead.det hc' hcr
      exact hrc'
    rcases ReorgEnd.evidenceCover_core_m377I hhw hgroup hup hup_live hwft hclt hAD (ReorgEnd.hidden_iff htr) hcr
        hsrc hrc hα₀.1 hα₀.2 with hk | ⟨-, hex'⟩
    · exact hk
    · have hρ : (⟨ρ.pos, Q ++ P⟩ : Path) = ρ := by rw [← hπ]
      rw [hρ] at hex'
      exact absurd hex' hex

end EvL

/-! ### The L part: the class run -/

section RunL
variable {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω_b : Env}

/-- **The position facts off the evidence positions** (round m388A): a current-frame position of the
    phase start outside `ReorgEnd.EvCovPos_m380A` is in a named root outside `S` (hence not
    endable) and not below an entry cover. -/
theorem ReorgEnd.offEvPos_m388A {S : Set Nat}
    (hS : ∀ {pos : Nat} {x : String} {v : Value}, Ω.curFrame.bindings[pos]? = some (.named x, v) →
      v.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω) → pos ∈ S)
    {ρ : Path} (hlt : ρ.pos < Ω.curFrame.bindings.length)
    (hE : ¬ ReorgEnd.EvCovPos_m380A D Δ Γ Alpha Ω S ρ) :
    (∃ (x : String) (r : Value), Ω.curFrame.bindings[ρ.pos]? = some (.named x, r) ∧
      ¬ r.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω)) ∧
      ¬ ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω ρ := by
  refine ⟨?_, fun h => hE (.inr ⟨hlt, h⟩)⟩
  obtain ⟨⟨b, r⟩, hget⟩ : ∃ p, Ω.curFrame.bindings[ρ.pos]? = some p :=
    Option.isSome_iff_exists.mp (by simp [hlt])
  have hget' : Ω.bindings[ρ.pos]? = some (b, r) := by
    rw [← Env.curFrame_bindings_getElem? hlt]
    exact hget
  cases b with
  | anon =>
      exact absurd (.inl ⟨hlt, fun b' r' h => by
        rw [hget'] at h
        cases h
        exact .inl rfl⟩) hE
  | named x =>
      exact ⟨x, r, hget, fun he => hE (.inl ⟨hlt, fun b' r' h => .inr (hS hget he)⟩)⟩

/-- **An in-place move pulls the G19-L class back** (round m388A): a member at the target of a
    move whose source is not formed (`Env.FormedAtM21`) is a member at the source, where the run's
    forms hold (`hn` excludes it). -/
theorem ReorgEnd.g19LTransfer_m388A {s t : Env}
    (hs : Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) s)
    (hG : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b s) {ρ_s ρ_t : Path}
    {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value}
    (hr : EnvRead s ρ_s (.mutBorrow ℓ β₀ β σ_0 σ w)) (hpos : ρ_s.pos = ρ_t.pos)
    (hfold : ∀ η, s.InsideFoldedHiding ρ_s η → t.InsideFoldedHiding ρ_t η)
    (hC : Env.AndStateNfrM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) (ReorgEnd.G19ClassL_m388A Γ Alpha Ω)
      (fun x => Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) x ∧
        ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b x) t ρ_t β₀ β)
    (hn : ¬ (((¬ s.VisiblePath ρ_s ∨ ReorgEnd.G19HidL_m388A Ω β₀) ∧
      Env.AndStateNfrM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) (ReorgEnd.G19ClassL_m388A Γ Alpha Ω)
        (fun x => Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) x ∧
          ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b x) s ρ_s β₀ β) ∨
      Env.FoldSealAtM18 D s ρ_s)) :
    HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω).killOpt β) ∅ w σ := by
  by_cases hfr : Env.FormedAtM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) s ρ_s
  · exact hs.formedKill_m21 hfr hr
  · exact absurd (.inl ⟨.inr hC.1.1.1, hC.1.move hpos hfold, ⟨hs, hG⟩, hfr⟩) hn

/-- **The moving rest of the G19-L class** (round m388A): the in-place moves pull the class back
    (`ReorgEnd.g19LTransfer_m388A`); a landed member is at a current-frame position (the class
    reads it), where it has its form at an evidence position (`ReorgEnd.evForm_m388A`) and by DF + F
    elsewhere (`ReorgEnd.g19Off_m388A`). -/
theorem ReorgEnd.g19LRest_m388A (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hL : ReorgEnd.G19LandAt_m391A D Δ Γ Alpha Ω) {S : Set Nat}
    (hS : ∀ {pos : Nat} {x : String} {v : Value}, Ω.curFrame.bindings[pos]? = some (.named x, v) →
      v.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω) → pos ∈ S)
    (hSE : S ⊆ Env.endableRootPos D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω) :
    Env.ClassKillFormsMovingRest D Δ (Env.hctx (Γ.kill Alpha) Ω) (ReorgEnd.G19HidL_m388A Ω)
      (Env.AndStateNfrM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) (ReorgEnd.G19ClassL_m388A Γ Alpha Ω)
        (fun x => Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) x ∧
          ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b x))
      (fun s => (ReorgEnd.KSReach D Δ Γ Alpha Ω s ∧
          Env.OuterFramesFrozen (Env.hctx Γ Ω) s) ∧
        Env.PhaseSrcM6 D Δ (Env.hctx (Γ.kill Alpha) Ω) s ∧
        (Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) s ∧
          ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b s)) := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hcur := ReorgEnd.g19Off_m388A (H := ReorgEnd.G19HidL_m388A Ω)
    (C := ReorgEnd.G19ClassL_m388A Γ Alpha Ω) hbatch hL hS fun hc _ => .inl (hc.notFrozen hhw)
  refine { mutBorrowKill := ?_, virtualMutLoan := ?_, mutBorrowCyclic := ?_,
           pinnedMutBorrowKill := ?_, pinnedMutBorrowCyclic := ?_, cyclicMutBorrow := ?_,
           resBorrowActivate := ?_, resBorrowCyclic := ?_, cyclicResBorrow := ?_,
           cyclicResBorrowMutReturn := ?_ }
  · intro s Ω₁ t π_b π_l vis_l ℓ α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v_f Α_l hwf hΞ hR hO hrb hrl
      hdisj hα₀ hα' hw₁ hseq hw₂ S_t ℓ' β₀ β σ_0 σ w' hnP hr hvis hc hn
    by_cases hE : ReorgEnd.EvCovPos_m380A D Δ Γ Alpha Ω S (π_l ++ S_t)
    · exact ReorgEnd.evForm_m388A hinv hgroup hup_live hbatch hSE hc.2.1.1 hc.2.1.2
        ⟨hc.1.1.1, hc.1.1.2.2⟩ hc.1.2.2 hE ((EnvWrite.read_written hw₂).append hr)
    · exact hcur.mutBorrowKill hwf hΞ hR hO hrb hrl hdisj hα₀ hα' hw₁ hseq hw₂ S_t ℓ' β₀ β σ_0 σ
        w' (not_or_intro hnP (not_or_intro hc.1.2.1 hE)) hr hvis hc hn
  · intro s t π_l α₀ α α' v v_f τ_f τs Α_l hwf hΞ hR hO hr hα₀ hα' hseq hw S_t ℓ' β₀ β σ_0 σ w'
      hnP hr' hvis hc hn
    by_cases hE : ReorgEnd.EvCovPos_m380A D Δ Γ Alpha Ω S (π_l ++ S_t)
    · exact ReorgEnd.evForm_m388A hinv hgroup hup_live hbatch hSE hc.2.1.1 hc.2.1.2
        ⟨hc.1.1.1, hc.1.1.2.2⟩ hc.1.2.2 hE ((EnvWrite.read_written hw).append hr')
    · exact hcur.virtualMutLoan hwf hΞ hR hO hr hα₀ hα' hseq hw S_t ℓ' β₀ β σ_0 σ w'
        (not_or_intro hnP (not_or_intro hc.1.2.1 hE)) hr' hvis hc hn
  · intro s t π_b π_l vis_l ℓ Α_c α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v'_c _ _ hR _ hrb hrl _ _
      hwc hw S ℓ' β₀ β σ_0 σ w hrS hC hn
    exact ReorgEnd.g19LTransfer_m388A (ρ_s := π_b ++ (PathElem.deref :: S))
      (ρ_t := π_b ++ (PathElem.cycle :: S)) hR.2.2.1 hR.2.2.2
      (hrb.append (Read.cons_iff.mpr ⟨v_c, rfl, hrS⟩)) rfl
      (EnvWrite.ifhMove_m231B (Q := [PathElem.cycle]) hrb rfl
        (fun _ _ _ _ _ _ _ _ h => by cases h) hw (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
        (EnvRead.loan_in_content_m6 hrb rfl hrl) hwc
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ _ _ h => by cases h) S) hC hn
  · intro s Ω₁ t π_b π_l vis_l ℓ α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v_f Α_l hwf hΞ hR hO hrb
      hrl hdisj hα₀ hα' hw₁ hseq hw₂ S_t ℓ' β₀ β' σ_0 σ w' hnP hr hvis hc hn
    by_cases hE : ReorgEnd.EvCovPos_m380A D Δ Γ Alpha Ω S (π_l ++ S_t)
    · exact ReorgEnd.evForm_m388A hinv hgroup hup_live hbatch hSE hc.2.1.1 hc.2.1.2
        ⟨hc.1.1.1, hc.1.1.2.2⟩ hc.1.2.2 hE ((EnvWrite.read_written hw₂).append hr)
    · exact hcur.pinnedMutBorrowKill hwf hΞ hR hO hrb hrl hdisj hα₀ hα' hw₁ hseq hw₂ S_t ℓ' β₀ β'
        σ_0 σ w' (not_or_intro hnP (not_or_intro hc.1.2.1 hE)) hr hvis hc hn
  · intro s t π_b π_l vis_l ℓ Α_c α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v'_c _ _ hR _ hrb hrl _
      _ hwc hw S ℓ' β₀ β' σ_0 σ w hrS hC hn
    exact ReorgEnd.g19LTransfer_m388A (ρ_s := π_b ++ (PathElem.deref :: S))
      (ρ_t := π_b ++ (PathElem.cycle :: S)) hR.2.2.1 hR.2.2.2
      (hrb.append (Read.cons_iff.mpr ⟨v_c, rfl, hrS⟩)) rfl
      (EnvWrite.ifhMove_m231B (Q := [PathElem.cycle]) hrb rfl
        (fun _ _ _ _ _ _ _ _ h => by cases h) hw (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
        (EnvRead.loan_in_content_m6 hrb rfl hrl) hwc
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ _ _ h => by cases h) S) hC hn
  · intro s Ω₁ t π_b π_l vis_l ℓ Α_c α_l β τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c v_f Α_l hwf hΞ hR hO hrb
      hrl hdisj hw₁ hseq hw₂ S_t ℓ' β₀ β' σ_0 σ w' hnP hr hvis hc hn
    by_cases hE : ReorgEnd.EvCovPos_m380A D Δ Γ Alpha Ω S (π_l ++ S_t)
    · exact ReorgEnd.evForm_m388A hinv hgroup hup_live hbatch hSE hc.2.1.1 hc.2.1.2
        ⟨hc.1.1.1, hc.1.1.2.2⟩ hc.1.2.2 hE ((EnvWrite.read_written hw₂).append hr)
    · exact hcur.cyclicMutBorrow hwf hΞ hR hO hrb hrl hdisj hw₁ hseq hw₂ S_t ℓ' β₀ β' σ_0 σ w'
        (not_or_intro hc.1.2.1 hE) hr hvis hc hn
  · intro s Ω₁ t π_l π_b res_l res_b vis ℓ α₀ α_b β₀ α_l β_b β_l τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b
      τ_s_l τ_s_b v_c v_p Α_b nl hwf hΞ hR hO hrl hrb hα₀ hdisj hseq hno hnlw heq hnlH hnlh hw₁ hw₂
      S_t ℓ' β₀' β' σ_0 σ w' hnP hr hvis hc hn
    by_cases hE : ReorgEnd.EvCovPos_m380A D Δ Γ Alpha Ω S (π_b ++ S_t)
    · exact ReorgEnd.evForm_m388A hinv hgroup hup_live hbatch hSE hc.2.1.1 hc.2.1.2
        ⟨hc.1.1.1, hc.1.1.2.2⟩ hc.1.2.2 hE ((EnvWrite.read_written hw₂).append hr)
    · exact hcur.resBorrowActivate hwf hΞ hR hO hrl hrb hα₀ hdisj hseq hno hnlw heq hnlH hnlh hw₁ hw₂
        S_t ℓ' β₀' β' σ_0 σ w' (not_or_intro hnP (not_or_intro hc.1.2.1 hE)) hr hvis hc hn
  · intro s t π_l nv _ _ hR _ _ hw oldL v_c hro hch S_t S ℓ' β₀ β σ_0 σ w hrS hQ hC hn
    obtain ⟨Q, Pi_b, old, nb, v'_c, rfl, hrp, hleaf, hollnf, hwi, hQ'⟩ := hQ
    exact ReorgEnd.g19LTransfer_m388A (ρ_s := π_l ++ (PathElem.loan :: S))
      (ρ_t := π_l ++ (Q ++ S)) hR.2.2.1 hR.2.2.2
      (hro.append (Read.cons_iff.mpr ⟨v_c, hch, hrS⟩)) rfl
      (EnvWrite.ifhMove_m231B hro hch
        (fun _ _ _ _ _ _ _ _ h => by subst h; simp [Value.childAt] at hch) hw hQ' hrp hwi
        hleaf hollnf S) hC hn
  · intro s Ω₁ t π_l π_b vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c v_p Α_b hwf hΞ hR hO hrl
      hrb hdisj hseq hw₁ hw₂ S_t ℓ' β₀' β' σ_0 σ w' hnP hr hvis hc hn
    by_cases hE : ReorgEnd.EvCovPos_m380A D Δ Γ Alpha Ω S (π_b ++ S_t)
    · exact ReorgEnd.evForm_m388A hinv hgroup hup_live hbatch hSE hc.2.1.1 hc.2.1.2
        ⟨hc.1.1.1, hc.1.1.2.2⟩ hc.1.2.2 hE ((EnvWrite.read_written hw₂).append hr)
    · exact hcur.cyclicResBorrow hwf hΞ hR hO hrl hrb hdisj hseq hw₁ hw₂ S_t ℓ' β₀' β' σ_0 σ w'
        (not_or_intro hnP (not_or_intro hc.1.2.1 hE)) hr hvis hc hn
  · intro s t π_l vis ℓ Α_c β₀ β_l τ_f τs v_c v_p v_f Α_l hwf hΞ hR hO hrl hβ₀ hseq hw S_t ℓ' β₀'
      β σ_0 σ w' hnP hr hvis hc hn
    by_cases hE : ReorgEnd.EvCovPos_m380A D Δ Γ Alpha Ω S (π_l ++ S_t)
    · exact ReorgEnd.evForm_m388A hinv hgroup hup_live hbatch hSE hc.2.1.1 hc.2.1.2
        ⟨hc.1.1.1, hc.1.1.2.2⟩ hc.1.2.2 hE ((EnvWrite.read_written hw).append hr)
    · exact hcur.cyclicResBorrowMutReturn hwf hΞ hR hO hrl hβ₀ hseq hw S_t ℓ' β₀' β σ_0 σ w'
        (not_or_intro hnP (not_or_intro hc.1.2.1 hE)) hr hvis hc hn

end RunL

/-! ### The L part: the run from the batch's end, and its entry -/

section EntryL
variable {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω_b : Env}

/-- **A class run from the end of the shared-borrow batch** (round m388A; twin of
    `ReorgEnd.startClassFormsRestSF_run_m371A` whose entry is given at `Ω_b` instead of `Ω`). -/
theorem ReorgEnd.classRunFromB_m388A {H : Lifetime → Prop} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b) {s : Env}
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b s)
    {G : Env → Prop}
    (hF : ∀ {x : Env}, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b x →
      ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) x s →
      Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) x ∧ G x)
    {C : Env → Path → Lifetime → Option Lifetime → Prop}
    (hCb : ∀ x y, Env.ClassBackM231 C x y)
    (hCn : ∀ x y ρ α₀ α, BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) α →
      (∀ η, x.InsideFoldedHiding ρ η → y.InsideFoldedHiding ρ η) → C y ρ α₀ none → C x ρ α₀ α)
    (hentry : Env.ClassKillFormsH D Δ (Env.hctx (Γ.kill Alpha) Ω) H C Ω_b)
    (hSl : Env.SlotFormsM10 D Δ)
    (hrest : Env.ClassKillFormsMovingRest D Δ (Env.hctx (Γ.kill Alpha) Ω) H
      (Env.AndStateNfrM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) C
        (fun x => Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) x ∧ G x))
      (fun s => (ReorgEnd.KSReach D Δ Γ Alpha Ω s ∧
          Env.OuterFramesFrozen (Env.hctx Γ Ω) s) ∧
        Env.PhaseSrcM6 D Δ (Env.hctx (Γ.kill Alpha) Ω) s ∧
        (Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) s ∧ G s))) :
    Env.ClassKillFormsH D Δ (Env.hctx (Γ.kill Alpha) Ω) H C s := by
  have hmv := Env.ClassKillFormsMoving.of_rest_m21 (K := Γ.kill Alpha) hSl
    (fun _ h => ⟨h.1.1.1, h.1.1.2.1, h.2.1⟩) (fun _ h => h.2.2)
    (fun hx _ _ _ _ _ _ _ hfr hr => Env.StateFactsM21.formedKill_m21 hx.1 hfr hr)
    (fun _ => hCb _ _) hrest
  exact Env.ClassKillFormsH.trace_m21 (fun _ => hCb _ _)
    (fun _ ρ _ α₀ α _ _ _ _ hd g h => hCn _ _ ρ α₀ α hd g h) hmv
    hsteps (fun h => ⟨ReorgEnd.ksReach_run_m45 hinv hgroup hup_live hbatch h,
      ReorgEnd.Checked.outerFramesFrozen_m223A hinv hgroup hup_live hbatch h⟩) hF hentry

/-- Proof-only (round m388A): **the part of the G19-L class that E1 covers**: a member in a named
    root of the phase start that is not endable there, not below an entry cover. -/
def ReorgEnd.G19ClassE_m388A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω₀ : Env) : Env → Path → Lifetime → Option Lifetime → Prop :=
  fun u π α₀ α => ReorgEnd.G19ClassL_m388A Γ Alpha Ω₀ u π α₀ α ∧
    (∃ (x : String) (r : Value), Ω₀.curFrame.bindings[π.pos]? = some (.named x, r) ∧
      ¬ r.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω₀)) ∧
    ¬ ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω₀ π

/-- **The entry of the G19-L run at the batch's end** (round m388A): a member below an anonymous
    root or below a forgettability source has its form by K1, one at an evidence position by
    `ReorgEnd.evForm_m388A`; the others are in the part E1 covers, whose forms at the phase start
    are carried across the batch (`Env.ClassKillFormsH.shrEnvEnd`). -/
theorem ReorgEnd.g19LEntry_m388A (hE1 : ReorgEnd.G19Entry_m388A D Δ Γ Alpha Ω)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b) {S : Set Nat}
    (hS : ∀ {pos : Nat} {x : String} {v : Value}, Ω.curFrame.bindings[pos]? = some (.named x, v) →
      v.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω) → pos ∈ S)
    (hSE : S ⊆ Env.endableRootPos D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω)
    (hFb : Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b) :
    Env.ClassKillFormsH D Δ (Env.hctx (Γ.kill Alpha) Ω) (ReorgEnd.G19HidL_m388A Ω)
      (ReorgEnd.G19ClassL_m388A Γ Alpha Ω) Ω_b := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hwfΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  have hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) α (some α₀) := by
    intro ρ ℓ α₀ τ₀ α τ hr
    obtain ⟨Α, hv⟩ := hwfΩ.toWellFormed.readValue_hctx hr
    exact hle.lftLe hv.1
  /- E1 at the phase start, carried across the batch -/
  have hE0 : Env.ClassKillFormsH D Δ (Env.hctx (Γ.kill Alpha) Ω) (ReorgEnd.G19HidL_m388A Ω)
      (ReorgEnd.G19ClassE_m388A D Δ Γ Alpha Ω) Ω := by
    intro π ℓ α₀ α τ_p_0 τ_p w hr _ hc
    obtain ⟨hcL, hroot, hnce⟩ := hc
    have hlt : π.pos < Ω.curFrame.bindings.length := by
      have h := hcL.2.1
      unfold Env.OutsideCurFrame at h
      omega
    exact hE1 π ℓ α₀ α τ_p_0 τ_p w hr hlt hroot hnce hcL.1.1 hcL.1.2.1 hcL.1.2.2
      (Env.not_ifhChain_m231B hcL.2.2)
  have hEb := hE0.shrEnvEnd hbatch hwfΩ.toWellFormed.variantsWf hsb fun _ ρ a o hg h =>
    ⟨ReorgEnd.G19ClassL_m388A.back Γ Alpha Ω _ _ ρ a o hg h.1, h.2⟩
  intro π ℓ α₀ α τ_p_0 τ_p w hr hvis hc
  obtain ⟨hwfb, hanonb, hclb, -⟩ := id hFb
  obtain ⟨b, root, hb, hrd⟩ := EnvRead.iff_bindings.mp hr
  cases b with
  | anon =>
      have h := Env.killForm_anon_m369I hwfb (by rw [hclb]; exact hanonb) hb hrd
      rw [hclb] at h
      exact h
  | named y =>
      by_cases hsrc : root.SourceOnPath_m369I π.projs
      · have h := Env.killForm_sourceOnPath_m369I hwfb hb hsrc hrd
        rw [hclb] at h
        exact h
      have hlt : π.pos < Ω.curFrame.bindings.length := by
        have h := hc.2.1
        unfold Env.OutsideCurFrame at h
        omega
      by_cases hE : ReorgEnd.EvCovPos_m380A D Δ Γ Alpha Ω S π
      · exact ReorgEnd.evForm_m388A hinv hgroup hup_live hbatch hSE hFb .refl ⟨hc.1.1, hc.1.2.2⟩ hc.2.2 hE
          hr
      · obtain ⟨hroot, hnce⟩ := ReorgEnd.offEvPos_m388A hS hlt hE
        exact hEb π ℓ α₀ α τ_p_0 τ_p w hr hvis ⟨hc, hroot, hnce⟩

end EntryL

/-! ### The G19 forms from E1 and DF -/

/-- **The G19 forms of a phase start from E1 and DF** (round m388A, step (1) of
    `reports/bc3-wA-m384.md`): a subject of the G19 slice (`ReorgEnd.TckOpenSlice`) is
    * in the **U** class (`α₀` unprotected in `Γ` at the phase start): a member of Route K's
      dead-view class whose off-rest at the outer and evidence positions holds by DF + F
      (`ReorgEnd.g19Off_m388A`), contradicting `hRK`;
    * in the **L** class (`α₀` protected in `Γ` only through `Α`): a member of the G19-L class, whose
      run (`ReorgEnd.classRunFromB_m388A`, entry `ReorgEnd.g19LEntry_m388A` from E1, rest
      `ReorgEnd.g19LRest_m388A` from DF) gives the kill-step at the view at the run state. -/
theorem ReorgEnd.g19RunForms_m388A {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hE1 : ReorgEnd.G19Entry_m388A D Δ Γ Alpha Ω) (hL : ReorgEnd.G19Land_m388A D Δ Γ Alpha Ω) :
    ReorgEnd.G19RunForms_m384A D Δ Γ Alpha Ω := by
  classical
  intro Ω_b Ω_f Ω'_r hinv hbatch hsteps hinvf hSl S hS hSE u X hu₀ hu₁ hX π ℓ α₀ α τ_p_0 τ_p w
    hr _ _ hcls _ _ hgroup _ _ _ _ _ hRK _ _ hslice
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have htr : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω u :=
    (ShrEnvEnd.toReorgEnd_m388A (D := D) (Δ := Δ) hbatch).trans hu₀.toReorgEnd
  have hD : D.WellFormed := hinvf.wellFormed.declsWf
  have htrace : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_f :=
    (ShrEnvEnd.toReorgEnd_m388A (D := D) (Δ := Δ) hbatch).trans hsteps.toReorgEnd
  have hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live := fun c hc =>
    hinvf.upWf.2 c ((ReorgEnd.upConstraints_eq htrace).symm ▸ hc)
  /- the clauses from the kill-step at the view (as in `ReorgEnd.tckResidual_core`) -/
  have hest : HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω).killOpt α) ∅ w τ_p →
      Env.EstClausesV_m303I D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω u π α₀ α τ_p w := by
    intro hv₀
    obtain ⟨hwfu, -, hclu⟩ := hu₁.stateFacts hinvf (ReorgEnd.hctx_eq htrace).symm
    obtain ⟨b, root, hb, hrd⟩ := EnvRead.iff_bindings.mp hr
    have hwb := hwfu.bindingsWf _ (List.mem_of_getElem? hb)
    rw [hclu] at hwb
    obtain ⟨Α, hv⟩ := hwb.read hrd hD
    exact ⟨Env.estPair_of_killStep_m107B hv.1 hv₀, fun _ => hv₀⟩
  obtain ⟨hlt, hα₀h, hα₀u, -⟩ := hslice
  have hsh : Env.ShapeBack Ω u := Env.ShapeBack.of_reorgEnd htr
  have hin : ¬ Ω.OutsideCurFrame π := by
    unfold Env.OutsideCurFrame
    rw [← hsh.2]
    omega
  have hchain : Env.chain u α₀ = Env.chain Ω α₀ :=
    Env.chain_congr_perm (fun b => ReorgEnd.hidden_iff htr b) (ReorgEnd.anchors_iff htr) α₀
  rcases hcls with ⟨hcL, hnc⟩ | ⟨hcU | ⟨hout, -⟩, hexU⟩
  · /- L: the G19-L class run -/
    obtain ⟨hh, hn⟩ := Finset.mem_sdiff.mp hcL
    have hpr : α₀ ∈ Env.prot Γ Ω \ Env.prot (Γ.kill Alpha) u := by
      by_contra hpr
      exact hn (Finset.mem_sdiff.mpr ⟨hh, hpr⟩)
    have hpΓ : α₀ ∈ Env.prot Γ Ω := (Finset.mem_sdiff.mp hpr).1
    have hcu : ReorgEnd.G19ClassL_m388A Γ Alpha Ω u π α₀ α := by
      refine ⟨⟨hα₀h, hpΓ, hα₀u⟩, hin, fun hex => hnc ?_⟩
      rw [Env.ifhChain_iff_m231B, hchain]
      exact hex
    have hF : ∀ {x : Env}, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b x →
        ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) x u →
        Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) x ∧
          ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b x := fun h₀ hx =>
      ⟨ReorgEnd.Checked.stateFactsM44 hinv hbatch h₀ (hx.trans hu₁) hinvf, h₀⟩
    have hrun := ReorgEnd.classRunFromB_m388A (H := ReorgEnd.G19HidL_m388A Ω) hinv hgroup hup_live hbatch
      hu₀ hF (C := ReorgEnd.G19ClassL_m388A Γ Alpha Ω)
      (ReorgEnd.G19ClassL_m388A.back Γ Alpha Ω)
      (fun _ _ _ _ _ _ g h => ReorgEnd.G19ClassL_m388A.move rfl g h)
      (ReorgEnd.g19LEntry_m388A hE1 hinv hgroup hup_live hbatch hS hSE
        (ReorgEnd.Checked.stateFactsM44 hinv hbatch .refl hsteps hinvf))
      hSl (ReorgEnd.g19LRest_m388A hinv hgroup hup_live hbatch (hL hinv hgroup hup_live) hS hSE)
    exact hest (hrun π ℓ α₀ α τ_p_0 τ_p w hr (.inr hα₀h) hcu)
  · /- U: Route K's off-rest holds, against `hRK` -/
    exfalso
    have hcFD : ReorgEnd.KSClassFD_m376A Γ Alpha Ω u π α₀ α := by
      refine ⟨.inl ?_, hexU⟩
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hcU
      exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr ((hX α₀).mp (List.mem_toFinset.mp h1)), h2⟩
    exact hRK ⟨hSl, ReorgEnd.g19Off_m388A hbatch (hL hinv hgroup hup_live) hS
      (fun hc ho => .inl (hc.notFrozen_m388A hhw ho)), hcFD⟩
  · exfalso
    unfold Env.OutsideCurFrame at hout
    omega

/-! ### The view-disjunct G19 forms (`ReorgEnd.G19ViewRunForms`) -/

/-- Proof-only: **view-disjunct E1 at the phase start** — a mutable borrow of a non-endable named
    current-frame root, off the entry covers, whose hidden view `a` is protected in `Γ` only
    through `Alpha` (`a ∈ prot Γ Ω \ prot (Γ.kill Alpha) Ω`), off the folds hiding `a`'s chain,
    has its kill-step at `some a` in `kill(Γ, Alpha)^Ω`. -/
def ReorgEnd.G19ViewEntry (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω : Env) : Prop :=
  ∀ (π : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → π.pos < Ω.curFrame.bindings.length →
    (∃ (x : String) (r : Value), Ω.curFrame.bindings[π.pos]? = some (.named x, r) ∧
      ¬ r.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω)) →
    ¬ ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω π →
    a ∈ Ω.hidden → a ∈ Env.prot Γ Ω → a ∉ Env.prot (Γ.kill Alpha) Ω →
    ¬ Ω.InsideFoldedHidingChain π a →
    HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω).killOpt (some a)) ∅ w τ_p

/-- Proof-only: **the view-disjunct G19 class**: a current-frame mutable borrow whose view `some a`
    is hidden, distinct from `α₀`, unprotected in `kill(Γ, Alpha)`, off the folds of `u` hiding
    `a`'s chain. -/
def ReorgEnd.G19ViewClass (Γ : BC.LftCtx) (Alpha : Finset Lifetime) (Ω₀ : Env) :
    Env → Path → Lifetime → Option Lifetime → Prop :=
  fun u π α₀ α => ∃ a, α = some a ∧ a ≠ α₀ ∧
    (a ∈ Ω₀.hidden ∧ a ∉ Env.prot (Γ.kill Alpha) Ω₀) ∧
    ¬ Ω₀.OutsideCurFrame π ∧ ¬ ∃ η ∈ insert a (Env.chain Ω₀ a), u.InsideFoldedHiding π η

theorem ReorgEnd.G19ViewClass.back (Γ : BC.LftCtx) (Alpha : Finset Lifetime) (Ω₀ x y : Env) :
    Env.ClassBackM231 (ReorgEnd.G19ViewClass Γ Alpha Ω₀) x y :=
  fun _ _ _ hg ⟨a, hα, hne, ha, hin, hifc⟩ =>
    ⟨a, hα, hne, ha, hin, fun ⟨η, hη, hi⟩ => hifc ⟨η, hη, hg η hi⟩⟩

theorem ReorgEnd.G19ViewClass.move {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω₀ : Env}
    {s t : Env} {ρ_s ρ_t : Path} (hpos : ρ_s.pos = ρ_t.pos)
    (hfold : ∀ η, s.InsideFoldedHiding ρ_s η → t.InsideFoldedHiding ρ_t η)
    {β₀ : Lifetime} {β : Option Lifetime}
    (h : ReorgEnd.G19ViewClass Γ Alpha Ω₀ t ρ_t β₀ β) :
    ReorgEnd.G19ViewClass Γ Alpha Ω₀ s ρ_s β₀ β := by
  obtain ⟨a, hα, hne, ha, hin, hifc⟩ := h
  refine ⟨a, hα, hne, ha, ?_, fun ⟨η, hη, hi⟩ => hifc ⟨η, hη, hfold η hi⟩⟩
  unfold Env.OutsideCurFrame at hin ⊢
  rw [hpos]
  exact hin

/-- View-disjunct twin of `Env.killStep_of_coverEvidenceScoped_m377I` when the view `some a` is not
    frozen in `Ξ`. -/
private theorem Env.killStep_of_coverEvidenceScoped_view {Δ : TyVarCtx} {Γ Γs Ξ : BC.LftCtx}
    {Alpha : Finset Lifetime} {u : Env}
    (hK : Γ.kill Alpha = Ξ) (hwfK : Env.WellFormed D Δ Ξ u true) (hcl : Env.hctx Ξ u = Ξ)
    (hAD : ∀ p ∈ u.bindings, p.2.AnchorsDead Ξ)
    {pos : Nat} {Q : PathElems} {c : Value} (henv : EnvRead u ⟨pos, Q⟩ c)
    (hsrc : BCValueEndableSource D Δ Γ Γs Alpha c.toBC)
    {P : PathElems} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : Read c P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hnf : a ∉ Ξ.frozen) :
    HasType D Δ (Ξ.killOpt (some a)) ∅ w τ_p ∨
      ∃ b' : Option Lifetime, ¬ BC.LftDead Ξ b' ∧ BC.LftGe Ξ (some a) b' ∧
        ∀ z, b' = some z → BC.LftLive Γs z ∨ u.InsideFoldedHiding ⟨pos, Q ++ P⟩ z := by
  subst hK
  have hD := hwfK.declsWf
  have hwfb : ∀ p ∈ u.bindings, p.2.WellFormed D Δ (Γ.kill Alpha) ∅ true := by
    have h := hwfK.bindingsWf
    rwa [hcl] at h
  have henvT : EnvRead u ⟨pos, Q ++ P⟩ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := henv.append hr
  have hw := Env.wellFormed_read_at hwfb henvT hD
  have hwc := Env.wellFormed_read_at hwfb henv hD
  have hclK : BC.Ctx.Le (Env.hctx (Γ.kill Alpha) u) (Γ.kill Alpha) := by
    rw [hcl]; exact BC.Ctx.Le.refl _
  have hmode := Env.readMode hwfK hclK (by rw [hcl]) (fun b v hm => hAD (b, v) hm)
  obtain ⟨Γe', hsc, hev⟩ := Value.EvS_m371A.readOf hwfK (BC.Ctx.Le.refl _) (subset_refl _) hclK
    hmode (fun η hη => hcl ▸ Env.hidden_not_dead_hctx η hη) henv hwc
    (.inr (.inl hsrc)) hr
  rcases hev with ⟨Αf, inside, Γf, hle', hf⟩ | hs | ⟨Γw, Α, hfr, -, hfz⟩
  · cases hf with
    | mutBorrow htarget hsub _ =>
        injection htarget
        subst_vars
        exact .inl (hsub.mono (hle'.kill _))
    | _ => simp only [reduceCtorEq] at *
  · rcases BCValueEndableSource.killStep_or_live_valid_m371A hD
        (by simpa only [Value.toBC] using (hw.weak hD).toBCWF)
        (by simpa only [Value.toBC] using (hw.weak hD).toBC_closed)
        (by simpa only [Value.toBC] using hs) with hk | ⟨b', hnd, hge, hlv⟩
    · exact .inl hk
    · refine .inr ⟨b', hnd, hge, fun z hz => ?_⟩
      rcases hsc z (hlv z hz) with h | h
      · exact .inl h
      · exact .inr (by simpa using h)
  · exact absurd (hfr hfz.2.1) hnf

/-- View-disjunct twin of `ReorgEnd.evForm_m388A` at an evidence/cover position. -/
private theorem ReorgEnd.evFormView {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω_b : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b) {S : Set Nat}
    (hSE : S ⊆ Env.endableRootPos D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω)
    {t : Env} (hft : Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) t)
    (hct : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b t)
    {ρ : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (ha : a ∈ Ω.hidden ∧ a ∉ Env.prot (Γ.kill Alpha) Ω)
    (hex : ¬ ∃ η ∈ insert a (Env.chain Ω a), t.InsideFoldedHiding ρ η)
    (hE : ReorgEnd.EvCovPos_m380A D Δ Γ Alpha Ω S ρ)
    (hr : EnvRead t ρ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) :
    HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω).killOpt (some a)) ∅ w τ_p := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hup : Env.UpWf Γ Ω := by simpa [Env.consAnonList] using hinv.upWf
  have hKΞ : (Env.hctx Γ Ω).kill (Alpha.filter (· ∉ Ω.hidden)) = Env.hctx (Γ.kill Alpha) Ω :=
    Env.hctx_killSet_filter hhw.not_live hgroup hup hup_live
  have hhwK : Ω.hidden.toFinset ∩ (Γ.kill Alpha).lifetimes = ∅ :=
    Finset.eq_empty_of_forall_notMem fun z hz => by
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
      have hm : z ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
        Finset.mem_inter.mpr ⟨h1, killSet_lifetimes_subset Γ Alpha h2⟩
      rw [hhw.2.1] at hm
      exact Finset.notMem_empty z hm
  have htr : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω t :=
    (ShrEnvEnd.toReorgEnd_m388A (D := D) (Δ := Δ) hbatch).trans hct.toReorgEnd
  obtain ⟨hwft, hanont, hclt, ⟨Γ₀, A₀, Ω_r, heq, hri⟩, -⟩ := hft
  have hAD : ∀ p ∈ t.bindings, p.2.AnchorsDead (Env.hctx (Γ.kill Alpha) Ω) :=
    fun p hp => heq ▸ hri.hiddenWf.2.2.2.1 p.1 p.2 hp
  have hwfΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  have hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) α (some α₀) := by
    intro ρ ℓ α₀ τ₀ α τ hr'
    obtain ⟨Α, hv⟩ := hwfΩ.toWellFormed.readValue_hctx hr'
    exact hle.lftLe hv.1
  have ha_nfr : a ∉ (Env.hctx (Γ.kill Alpha) Ω).frozen := ReorgEnd.notFrozen_m388A hhw ha.1 ha.2
  rcases hE with hE | ⟨hlt₀, hce⟩
  · obtain ⟨b, root, hb, hrd⟩ := EnvRead.iff_bindings.mp hr
    have hsh : Env.ShapeBack Ω t := Env.ShapeBack.of_reorgEnd htr
    obtain ⟨r₀, hb₀⟩ := hsh.1 _ b root hb
    have hlt : ρ.pos < t.curFrame.bindings.length := by
      have h2 := hsh.2
      have h1 := hE.1
      omega
    cases b with
    | anon =>
        have h := Env.killForm_anon_m369I hwft (by rw [hclt]; exact hanont) hb hrd
        rw [hclt] at h
        exact h
    | named y =>
        have hS : ρ.pos ∈ S := by
          rcases hE.2 _ r₀ hb₀ with h | h
          · cases h
          · exact h
        have hsrct : Env.SourceAt D Δ (Env.hctx Γ Ω) Γ (Alpha.filter (· ∉ Ω.hidden)) S t :=
          Env.SourceAt.checked hKΞ hct
            (Env.SourceAt.shrEnvEnd_m371A hKΞ hsb hbatch (hinv.sourceAtScoped_m371A hgroup hup_live hSE)
              hwfΩ.toWellFormed.variantsWf)
        have hgetC : t.curFrame.bindings[ρ.pos]? = some (.named y, root) := by
          rw [Env.curFrame_bindings_getElem? hlt]; exact hb
        rcases Env.killStep_of_rootEvidenceScoped_m371A hKΞ hwft hclt hAD hb (hsrct hS hgetC)
            hrd (.inr ⟨a, rfl, ha_nfr⟩) with hk | ⟨b', hnd, hge, hsc⟩
        · exact hk
        · exact absurd (ReorgEnd.witness_exempt_m369I hhwK (ReorgEnd.hidden_iff htr)
            (BC.LftLe.reflOld rfl) hnd hge
            (fun z hz hzu => (hsc z hz).resolve_left fun hl =>
              hhw.not_live z ((ReorgEnd.hidden_iff htr z).mp hzu) hl)
            ha.1 ha.2) hex
  · obtain ⟨Q, P, hπ, hcov, -⟩ := hce
    obtain ⟨-, c, hcr, hsrc⟩ :=
      Env.CoverAt_m380A.checked hKΞ hct (Env.CoverAt_m380A.shrEnvEnd hKΞ hsb hbatch hcov
        hwfΩ.toWellFormed.variantsWf)
    have hrc : Read c P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
      have hr' : EnvRead t ⟨ρ.pos, Q ++ P⟩ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
        rw [← hπ]; exact hr
      obtain ⟨c', hc', hrc'⟩ := EnvRead.split hr'
      obtain rfl := EnvRead.det hc' hcr
      exact hrc'
    rcases Env.killStep_of_coverEvidenceScoped_view hKΞ hwft hclt hAD hcr hsrc hrc ha_nfr with
        hk | ⟨b', hnd, hge, hsc⟩
    · exact hk
    · have hex' := ReorgEnd.witness_exempt_m369I hhwK (ReorgEnd.hidden_iff htr)
        (BC.LftLe.reflOld rfl) hnd hge
        (fun z hz hzu => (hsc z hz).resolve_left fun hl =>
          hhw.not_live z ((ReorgEnd.hidden_iff htr z).mp hzu) hl)
        ha.1 ha.2
      have hρ : (⟨ρ.pos, Q ++ P⟩ : Path) = ρ := by rw [← hπ]
      rw [hρ] at hex'
      exact absurd hex' hex

/-- A mutable borrow whose view is hidden in `s` cannot sit at a visible path of `s`. -/
private theorem Env.not_visiblePath_of_hiddenView {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω_b s : Env} (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hs : Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) s)
    (hG : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b s)
    {ρ : Path} {ℓ : LoanId} {β₀ a : Lifetime} {σ_0 σ : BC.Ty} {w : Value}
    (hr : EnvRead s ρ (.mutBorrow ℓ β₀ (some a) σ_0 σ w)) (ha : a ∈ Ω.hidden) :
    ¬ s.VisiblePath ρ := by
  rintro ⟨x, root, hb, hvis⟩
  obtain ⟨-, -, -, ⟨Γ₀, A₀, Ω_r, -, hri⟩, -⟩ := hs
  have htr : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω s :=
    (ShrEnvEnd.toReorgEnd_m388A (D := D) (Δ := Δ) hbatch).trans hG.toReorgEnd
  have has : a ∈ s.hidden := (ReorgEnd.hidden_iff htr a).mpr ha
  obtain ⟨b', root', hb', hrd⟩ := EnvRead.iff_bindings.mp hr
  rw [hb] at hb'
  cases hb'
  have hm : a ∈ root.toBC.lifetimes :=
    Read.toBC_lifetimes_subset hrd hvis (by simp [Value.toBC, BC.Ty.lifetimes])
  have hinter : a ∈ s.hidden.toFinset ∩ root.toBC.lifetimes :=
    Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr has, hm⟩
  rw [hri.hiddenWf.2.2.1 x root (List.mem_of_getElem? hb)] at hinter
  exact Finset.notMem_empty a hinter

private theorem ReorgEnd.g19ViewTransfer {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω_b s t : Env} (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hs : Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) s)
    (hG : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b s) {ρ_s ρ_t : Path}
    {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value}
    (hr : EnvRead s ρ_s (.mutBorrow ℓ β₀ β σ_0 σ w)) (hpos : ρ_s.pos = ρ_t.pos)
    (hfold : ∀ η, s.InsideFoldedHiding ρ_s η → t.InsideFoldedHiding ρ_t η)
    (hC : Env.AndStateNfrM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) (ReorgEnd.G19ViewClass Γ Alpha Ω)
      (fun x => Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) x ∧
        ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b x) t ρ_t β₀ β)
    (hn : ¬ (((¬ s.VisiblePath ρ_s ∨ False) ∧
      Env.AndStateNfrM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) (ReorgEnd.G19ViewClass Γ Alpha Ω)
        (fun x => Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) x ∧
          ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b x) s ρ_s β₀ β) ∨
      Env.FoldSealAtM18 D s ρ_s)) :
    HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω).killOpt β) ∅ w σ := by
  by_cases hfr : Env.FormedAtM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) s ρ_s
  · exact hs.formedKill_m21 hfr hr
  · obtain ⟨a, rfl, -, ⟨hah, -⟩, -⟩ := hC.1
    exact absurd (.inl ⟨.inl (Env.not_visiblePath_of_hiddenView hbatch hs hG hr hah),
      hC.1.move hpos hfold, ⟨hs, hG⟩, hfr⟩) hn

private theorem ReorgEnd.g19ViewRest {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω_b : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hL : ReorgEnd.G19LandAt_m391A D Δ Γ Alpha Ω) {S : Set Nat}
    (hS : ∀ {pos : Nat} {x : String} {v : Value}, Ω.curFrame.bindings[pos]? = some (.named x, v) →
      v.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω) → pos ∈ S)
    (hSE : S ⊆ Env.endableRootPos D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω) :
    Env.ClassKillFormsMovingRest D Δ (Env.hctx (Γ.kill Alpha) Ω) (fun _ => False)
      (Env.AndStateNfrM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) (ReorgEnd.G19ViewClass Γ Alpha Ω)
        (fun x => Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) x ∧
          ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b x))
      (fun s => (ReorgEnd.KSReach D Δ Γ Alpha Ω s ∧
          Env.OuterFramesFrozen (Env.hctx Γ Ω) s) ∧
        Env.PhaseSrcM6 D Δ (Env.hctx (Γ.kill Alpha) Ω) s ∧
        (Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) s ∧
          ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b s)) := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hcur := ReorgEnd.g19Off_m388A (H := fun _ => False)
    (C := ReorgEnd.G19ViewClass Γ Alpha Ω) hbatch hL hS
    fun ⟨a, hα, _, ⟨hah, hanp⟩, _⟩ _ => .inr ⟨a, hα, ReorgEnd.notFrozen_m388A hhw hah hanp⟩
  refine { mutBorrowKill := ?_, virtualMutLoan := ?_, mutBorrowCyclic := ?_,
           pinnedMutBorrowKill := ?_, pinnedMutBorrowCyclic := ?_, cyclicMutBorrow := ?_,
           resBorrowActivate := ?_, resBorrowCyclic := ?_, cyclicResBorrow := ?_,
           cyclicResBorrowMutReturn := ?_ }
  · intro s Ω₁ t π_b π_l vis_l ℓ α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v_f Α_l hwf hΞ hR hO hrb hrl
      hdisj hα₀ hα' hw₁ hseq hw₂ S_t ℓ' β₀ β σ_0 σ w' hnP hr hvis hc hn
    by_cases hE : ReorgEnd.EvCovPos_m380A D Δ Γ Alpha Ω S (π_l ++ S_t)
    · obtain ⟨a, rfl, -, ha, -, hifc⟩ := hc.1
      exact ReorgEnd.evFormView hinv hgroup hup_live hbatch hSE hc.2.1.1 hc.2.1.2 ha hifc hE
        ((EnvWrite.read_written hw₂).append hr)
    · exact hcur.mutBorrowKill hwf hΞ hR hO hrb hrl hdisj hα₀ hα' hw₁ hseq hw₂ S_t ℓ' β₀ β σ_0 σ
        w' (not_or_intro hnP (not_or_intro hc.1.choose_spec.2.2.2.1 hE)) hr hvis hc hn
  · intro s t π_l α₀ α α' v v_f τ_f τs Α_l hwf hΞ hR hO hr hα₀ hα' hseq hw S_t ℓ' β₀ β σ_0 σ w'
      hnP hr' hvis hc hn
    by_cases hE : ReorgEnd.EvCovPos_m380A D Δ Γ Alpha Ω S (π_l ++ S_t)
    · obtain ⟨a, rfl, -, ha, -, hifc⟩ := hc.1
      exact ReorgEnd.evFormView hinv hgroup hup_live hbatch hSE hc.2.1.1 hc.2.1.2 ha hifc hE
        ((EnvWrite.read_written hw).append hr')
    · exact hcur.virtualMutLoan hwf hΞ hR hO hr hα₀ hα' hseq hw S_t ℓ' β₀ β σ_0 σ w'
        (not_or_intro hnP (not_or_intro hc.1.choose_spec.2.2.2.1 hE)) hr' hvis hc hn
  · intro s t π_b π_l vis_l ℓ Α_c α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v'_c _ _ hR _ hrb hrl _ _
      hwc hw S ℓ' β₀ β σ_0 σ w hrS hC hn
    exact ReorgEnd.g19ViewTransfer hbatch (ρ_s := π_b ++ (PathElem.deref :: S))
      (ρ_t := π_b ++ (PathElem.cycle :: S)) hR.2.2.1 hR.2.2.2
      (hrb.append (Read.cons_iff.mpr ⟨v_c, rfl, hrS⟩)) rfl
      (EnvWrite.ifhMove_m231B (Q := [PathElem.cycle]) hrb rfl
        (fun _ _ _ _ _ _ _ _ h => by cases h) hw (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
        (EnvRead.loan_in_content_m6 hrb rfl hrl) hwc
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ _ _ h => by cases h) S) hC hn
  · intro s Ω₁ t π_b π_l vis_l ℓ α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v_f Α_l hwf hΞ hR hO hrb
      hrl hdisj hα₀ hα' hw₁ hseq hw₂ S_t ℓ' β₀ β' σ_0 σ w' hnP hr hvis hc hn
    by_cases hE : ReorgEnd.EvCovPos_m380A D Δ Γ Alpha Ω S (π_l ++ S_t)
    · obtain ⟨a, rfl, -, ha, -, hifc⟩ := hc.1
      exact ReorgEnd.evFormView hinv hgroup hup_live hbatch hSE hc.2.1.1 hc.2.1.2 ha hifc hE
        ((EnvWrite.read_written hw₂).append hr)
    · exact hcur.pinnedMutBorrowKill hwf hΞ hR hO hrb hrl hdisj hα₀ hα' hw₁ hseq hw₂ S_t ℓ' β₀ β'
        σ_0 σ w' (not_or_intro hnP (not_or_intro hc.1.choose_spec.2.2.2.1 hE)) hr hvis hc hn
  · intro s t π_b π_l vis_l ℓ Α_c α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v'_c _ _ hR _ hrb hrl _
      _ hwc hw S ℓ' β₀ β' σ_0 σ w hrS hC hn
    exact ReorgEnd.g19ViewTransfer hbatch (ρ_s := π_b ++ (PathElem.deref :: S))
      (ρ_t := π_b ++ (PathElem.cycle :: S)) hR.2.2.1 hR.2.2.2
      (hrb.append (Read.cons_iff.mpr ⟨v_c, rfl, hrS⟩)) rfl
      (EnvWrite.ifhMove_m231B (Q := [PathElem.cycle]) hrb rfl
        (fun _ _ _ _ _ _ _ _ h => by cases h) hw (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
        (EnvRead.loan_in_content_m6 hrb rfl hrl) hwc
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ _ _ h => by cases h) S) hC hn
  · intro s Ω₁ t π_b π_l vis_l ℓ Α_c α_l β τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c v_f Α_l hwf hΞ hR hO hrb
      hrl hdisj hw₁ hseq hw₂ S_t ℓ' β₀ β' σ_0 σ w' hnP hr hvis hc hn
    by_cases hE : ReorgEnd.EvCovPos_m380A D Δ Γ Alpha Ω S (π_l ++ S_t)
    · obtain ⟨a, rfl, -, ha, -, hifc⟩ := hc.1
      exact ReorgEnd.evFormView hinv hgroup hup_live hbatch hSE hc.2.1.1 hc.2.1.2 ha hifc hE
        ((EnvWrite.read_written hw₂).append hr)
    · exact hcur.cyclicMutBorrow hwf hΞ hR hO hrb hrl hdisj hw₁ hseq hw₂ S_t ℓ' β₀ β' σ_0 σ w'
        (not_or_intro hc.1.choose_spec.2.2.2.1 hE) hr hvis hc hn
  · intro s Ω₁ t π_l π_b res_l res_b vis ℓ α₀ α_b β₀ α_l β_b β_l τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b
      τ_s_l τ_s_b v_c v_p Α_b nl hwf hΞ hR hO hrl hrb hα₀ hdisj hseq hno hnlw heq hnlH hnlh hw₁ hw₂
      S_t ℓ' β₀' β' σ_0 σ w' hnP hr hvis hc hn
    by_cases hE : ReorgEnd.EvCovPos_m380A D Δ Γ Alpha Ω S (π_b ++ S_t)
    · obtain ⟨a, rfl, -, ha, -, hifc⟩ := hc.1
      exact ReorgEnd.evFormView hinv hgroup hup_live hbatch hSE hc.2.1.1 hc.2.1.2 ha hifc hE
        ((EnvWrite.read_written hw₂).append hr)
    · exact hcur.resBorrowActivate hwf hΞ hR hO hrl hrb hα₀ hdisj hseq hno hnlw heq hnlH hnlh hw₁ hw₂
        S_t ℓ' β₀' β' σ_0 σ w' (not_or_intro hnP (not_or_intro hc.1.choose_spec.2.2.2.1 hE)) hr hvis hc hn
  · intro s t π_l nv _ _ hR _ _ hw oldL v_c hro hch S_t S ℓ' β₀ β σ_0 σ w hrS hQ hC hn
    obtain ⟨Q, Pi_b, old, nb, v'_c, rfl, hrp, hleaf, hollnf, hwi, hQ'⟩ := hQ
    exact ReorgEnd.g19ViewTransfer hbatch (ρ_s := π_l ++ (PathElem.loan :: S))
      (ρ_t := π_l ++ (Q ++ S)) hR.2.2.1 hR.2.2.2
      (hro.append (Read.cons_iff.mpr ⟨v_c, hch, hrS⟩)) rfl
      (EnvWrite.ifhMove_m231B hro hch
        (fun _ _ _ _ _ _ _ _ h => by subst h; simp [Value.childAt] at hch) hw hQ' hrp hwi
        hleaf hollnf S) hC hn
  · intro s Ω₁ t π_l π_b vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c v_p Α_b hwf hΞ hR hO hrl
      hrb hdisj hseq hw₁ hw₂ S_t ℓ' β₀' β' σ_0 σ w' hnP hr hvis hc hn
    by_cases hE : ReorgEnd.EvCovPos_m380A D Δ Γ Alpha Ω S (π_b ++ S_t)
    · obtain ⟨a, rfl, -, ha, -, hifc⟩ := hc.1
      exact ReorgEnd.evFormView hinv hgroup hup_live hbatch hSE hc.2.1.1 hc.2.1.2 ha hifc hE
        ((EnvWrite.read_written hw₂).append hr)
    · exact hcur.cyclicResBorrow hwf hΞ hR hO hrl hrb hdisj hseq hw₁ hw₂ S_t ℓ' β₀' β' σ_0 σ w'
        (not_or_intro hnP (not_or_intro hc.1.choose_spec.2.2.2.1 hE)) hr hvis hc hn
  · intro s t π_l vis ℓ Α_c β₀ β_l τ_f τs v_c v_p v_f Α_l hwf hΞ hR hO hrl hβ₀ hseq hw S_t ℓ' β₀'
      β σ_0 σ w' hnP hr hvis hc hn
    by_cases hE : ReorgEnd.EvCovPos_m380A D Δ Γ Alpha Ω S (π_l ++ S_t)
    · obtain ⟨a, rfl, -, ha, -, hifc⟩ := hc.1
      exact ReorgEnd.evFormView hinv hgroup hup_live hbatch hSE hc.2.1.1 hc.2.1.2 ha hifc hE
        ((EnvWrite.read_written hw).append hr)
    · exact hcur.cyclicResBorrowMutReturn hwf hΞ hR hO hrl hβ₀ hseq hw S_t ℓ' β₀' β σ_0 σ w'
        (not_or_intro hnP (not_or_intro hc.1.choose_spec.2.2.2.1 hE)) hr hvis hc hn

private def ReorgEnd.G19ViewClassE (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω₀ : Env) : Env → Path → Lifetime → Option Lifetime → Prop :=
  fun u π α₀ α => ReorgEnd.G19ViewClass Γ Alpha Ω₀ u π α₀ α ∧
    (∃ (x : String) (r : Value), Ω₀.curFrame.bindings[π.pos]? = some (.named x, r) ∧
      ¬ r.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω₀)) ∧
    ¬ ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω₀ π

private theorem ReorgEnd.g19ViewEntry_batch {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω_b : Env}
    (hE1V : ReorgEnd.G19ViewEntry D Δ Γ Alpha Ω)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b) {S : Set Nat}
    (hS : ∀ {pos : Nat} {x : String} {v : Value}, Ω.curFrame.bindings[pos]? = some (.named x, v) →
      v.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω) → pos ∈ S)
    (hSE : S ⊆ Env.endableRootPos D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω)
    (hFb : Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b) :
    Env.ClassKillFormsH D Δ (Env.hctx (Γ.kill Alpha) Ω) (fun _ => False)
      (ReorgEnd.G19ViewClass Γ Alpha Ω) Ω_b := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hwfΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  have hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) α (some α₀) := by
    intro ρ ℓ α₀ τ₀ α τ hr
    obtain ⟨Α, hv⟩ := hwfΩ.toWellFormed.readValue_hctx hr
    exact hle.lftLe hv.1
  have hE0 : Env.ClassKillFormsH D Δ (Env.hctx (Γ.kill Alpha) Ω) (fun _ => False)
      (ReorgEnd.G19ViewClassE D Δ Γ Alpha Ω) Ω := by
    intro π ℓ α₀ α τ_p_0 τ_p w hr hvis hc
    rcases hvis with hnv | hf
    · obtain ⟨⟨a, rfl, hne, ⟨hah, hanp⟩, hin, hifc⟩, hroot, hnce⟩ := hc
      have hlt : π.pos < Ω.curFrame.bindings.length := by
        unfold Env.OutsideCurFrame at hin
        omega
      by_cases haΓ : a ∈ Env.prot Γ Ω
      · exact hE1V π ℓ α₀ a τ_p_0 τ_p w hr hlt hroot hnce hah haΓ hanp
          (Env.not_ifhChain_m231B hifc)
      · have hfvh : Env.FksViewHidUnprot_m112D D Δ Γ Ω := by
          simpa only [Env.consAnonList_nil] using hinv.fksViewHidUnprot
        exact HasType.mono (hle.kill (some a))
          (hfvh π ℓ α₀ a τ_p_0 τ_p w hr hnv hne
            (.inr ⟨List.mem_toFinset.mpr hah, haΓ, Env.not_ifhChain_m231B hifc⟩))
    · exact hf.elim
  have hEb := hE0.shrEnvEnd hbatch hwfΩ.toWellFormed.variantsWf hsb fun _ ρ a o hg h =>
    ⟨ReorgEnd.G19ViewClass.back Γ Alpha Ω _ _ ρ a o hg h.1, h.2⟩
  intro π ℓ α₀ α τ_p_0 τ_p w hr hvis hc
  obtain ⟨hwfb, hanonb, hclb, -⟩ := id hFb
  obtain ⟨b, root, hb, hrd⟩ := EnvRead.iff_bindings.mp hr
  cases b with
  | anon =>
      have h := Env.killForm_anon_m369I hwfb (by rw [hclb]; exact hanonb) hb hrd
      rw [hclb] at h
      exact h
  | named y =>
      by_cases hsrc : root.SourceOnPath_m369I π.projs
      · have h := Env.killForm_sourceOnPath_m369I hwfb hb hsrc hrd
        rw [hclb] at h
        exact h
      obtain ⟨a, rfl, hne, ha, hin, hifc⟩ := hc
      have hlt : π.pos < Ω.curFrame.bindings.length := by
        unfold Env.OutsideCurFrame at hin
        omega
      by_cases hE : ReorgEnd.EvCovPos_m380A D Δ Γ Alpha Ω S π
      · exact ReorgEnd.evFormView hinv hgroup hup_live hbatch hSE hFb .refl ha hifc hE hr
      · obtain ⟨hroot, hnce⟩ := ReorgEnd.offEvPos_m388A hS hlt hE
        exact hEb π ℓ α₀ (some a) τ_p_0 τ_p w hr hvis
          ⟨⟨a, rfl, hne, ha, hin, hifc⟩, hroot, hnce⟩

/-- **The view-disjunct G19 forms (`ReorgEnd.G19ViewRunForms`) from `G19ViewEntry` and DF**:
    identical class-run architecture to `ReorgEnd.g19RunForms_m388A`, closing both `a ∈ prot Γ Ω`
    (via `hE1V`) and `a ∉ prot Γ Ω` (via `hinv.fksViewHidUnprot`). -/
theorem ReorgEnd.g19ViewRunForms {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hE1V : ReorgEnd.G19ViewEntry D Δ Γ Alpha Ω) (hL : ReorgEnd.G19Land_m388A D Δ Γ Alpha Ω) :
    ReorgEnd.G19ViewRunForms D Δ Γ Alpha Ω := by
  classical
  intro Ω_b Ω_f Ω'_r hinv hbatch hsteps hinvf π ℓ α₀ a τ_p_0 τ_p w hr hnv hlt haΩ hanpΩ hne
    haex _
  have hgroup : BC.NoOutliveFrozen Γ Alpha := hinvf.group
  have htrace : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_f :=
    (ShrEnvEnd.toReorgEnd_m388A (D := D) (Δ := Δ) hbatch).trans hsteps.toReorgEnd
  have hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live := fun c hc =>
    hinvf.upWf.2 c ((ReorgEnd.upConstraints_eq htrace).symm ▸ hc)
  have hsh : Env.ShapeBack Ω Ω_f := Env.ShapeBack.of_reorgEnd htrace
  have hin : ¬ Ω.OutsideCurFrame π := by
    unfold Env.OutsideCurFrame
    rw [← hsh.2]
    omega
  have hchain : Env.chain Ω_f a = Env.chain Ω a :=
    Env.chain_congr_perm (fun b => ReorgEnd.hidden_iff htrace b) (ReorgEnd.anchors_iff htrace) a
  have hcu : ReorgEnd.G19ViewClass Γ Alpha Ω Ω_f π α₀ (some a) := by
    refine ⟨a, rfl, hne, ⟨haΩ, hanpΩ⟩, hin, fun hex => haex ?_⟩
    rw [Env.ifhChain_iff_m231B, hchain]
    exact hex
  let S : Set Nat := Env.endableRootPos D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω
  have hS : ∀ {pos : Nat} {x : String} {v : Value}, Ω.curFrame.bindings[pos]? = some (.named x, v) →
      v.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω) → pos ∈ S := fun hm he => ⟨_, _, hm, he⟩
  have hF : ∀ {x : Env}, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b x →
      ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) x Ω_f →
      Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) x ∧
        ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b x := fun h₀ hx =>
    ⟨ReorgEnd.Checked.stateFactsM44 hinv hbatch h₀ hx hinvf, h₀⟩
  have hrun := ReorgEnd.classRunFromB_m388A (H := fun _ => False) hinv hgroup hup_live hbatch
    hsteps hF (C := ReorgEnd.G19ViewClass Γ Alpha Ω)
    (ReorgEnd.G19ViewClass.back Γ Alpha Ω)
    (fun _ _ _ _ _ _ _ ⟨_, h, _⟩ => by cases h)
    (ReorgEnd.g19ViewEntry_batch hE1V hinv hgroup hup_live hbatch hS (fun _ h => h)
      (ReorgEnd.Checked.stateFactsM44 hinv hbatch .refl hsteps hinvf))
    Env.slotForms_m44
    (ReorgEnd.g19ViewRest hinv hgroup hup_live hbatch (hL hinv hgroup hup_live) hS (fun _ h => h))
  exact hrun π ℓ α₀ (some a) τ_p_0 τ_p w hr (.inl hnv) hcu

end BorrowCheck.LLBCA
