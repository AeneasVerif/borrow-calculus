module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.WalkCovStart463
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Finish
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Finish

/-!
# The destination region's cover at the walk's start (round m463B, item 3)

`reports/bc3-wB-m463.md`, item 3 (m459I's R5c, `reports/bc3-wI-m459.md` cp. 5). The entry cover of
the CallPtr `End {γ}` (`ReorgEnd.EntryCovered_m380A`, strengthened in round m463B with
`ReorgEnd.EntryVis_m463B`: the cover's node lies at a VISIBLE path, below an all-live
well-formed type `T`) is carried:

* along the End run (`Env.VisLive_m463B.checked` / `.shrEnvEnd`): every write is a lowering
  (`Value.LowKeep_m380A`), and a write at a cover node strictly above the path keeps its visible
  children (the round-m463B conjunct of `LowKeep`);
* across the metadata End: the run's exit stores no dead lifetime, so the node's BC view is the BC
  End of the old one (`Value.EndLifetimes.toBC_clean`), below the End of `T`, which is `T`
  (`BC.Ty.EndLifetimes.refl_of_noLifetime`); visibility is kept
  (`Value.EndLifetimes.visibleAlong_iff`);
* across the closing drop: BC views kept, the path shortened at erased hidden shared loans
  (`DropCorr.read_prefix_fwd_vis_m463B`).

At the walk's start the node is dead-good (`T` is endable, (GD) `BC.Ty.DeadGood_m256A.down`), at a
visible prefix of every subject below it: G_vis. This closes the row `covRest`.

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck

open private Value.noLifetimeFor_read from BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Finish

variable {D : BC.DeclCtx}

/-! ### The carried cover -/

/-- Proof-only (round m463B): **a visible cover below `T`** at `(pos, Q)` of `Ω`: every node
    strictly above `⟨pos, Q⟩` is a cover node in `Ξ`, the root's path `Q` is visible, and the node
    at `⟨pos, Q⟩` has its BC view below `T` (at `∅`, in `Ξ`). -/
def Env.VisLive_m463B (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx) (T : BC.Ty) (pos : Nat)
    (Q : PathElems) (Ω : Env) : Prop :=
  (∀ Q₁ e Q₂, Q = Q₁ ++ e :: Q₂ → ∃ n, EnvRead Ω ⟨pos, Q₁⟩ n ∧ n.CoverNode_m380A Ξ) ∧
    (∃ r, EnvRead Ω ⟨pos, []⟩ r ∧ r.VisibleAlong Q) ∧
    ∃ c, EnvRead Ω ⟨pos, Q⟩ c ∧ BC.Subtype D Δ.toBC Ξ ∅ c.toBC T

section
variable {Δ : TyVarCtx} {Ξ : BC.LftCtx} {T : BC.Ty} {pos : Nat} {Q : PathElems}

/-- The root read at the empty path is the lookup. -/
theorem EnvRead.nil_lookup_m463B {Ω : Env} {pos : Nat} {r : Value} (h : EnvRead Ω ⟨pos, []⟩ r) :
    Ω.lookup pos = some r := by
  cases h with
  | base hl hrd =>
      obtain rfl := Read.det hrd (.base rfl rfl)
      exact hl

/-- **A lowering write keeping cover nodes and their visible children keeps a visible cover.** -/
theorem Env.VisLive_m463B.write {Ω Ω' : Env} {π : Path} {old new : Value}
    (h : Env.VisLive_m463B D Δ Ξ T pos Q Ω) (hr : EnvRead Ω π old)
    (hw : EnvWrite Ω π new Ω') (hlk : Value.LowKeep_m380A D Δ Ξ Ξ old new) :
    Env.VisLive_m463B D Δ Ξ T pos Q Ω' := by
  obtain ⟨hpath, ⟨r, hrr, hvis⟩, c, hc, hsub⟩ := h
  have hl := hrr.nil_lookup_m463B
  by_cases hpos : π.pos = pos
  · cases hw with
    | @base v v' hl₀ hwr hΩ =>
        rw [hpos, hl] at hl₀
        cases hl₀
        have hl' : Ω'.lookup pos = some v' := by
          rw [hΩ, hpos]
          exact Env.lookup_update_self hl
        have hrd : Read r π.projs old := by
          have hr' : EnvRead Ω ⟨pos, π.projs⟩ old := by rw [← hpos]; exact hr
          exact (EnvRead.root_iff_m380A hl).mp hr'
        obtain ⟨hp', c', hc', hsub'⟩ := Value.coverWrite_m380A hwr hrd hlk
          (fun Q₁ e Q₂ hQ => by
            obtain ⟨n, hn, hcn⟩ := hpath Q₁ e Q₂ hQ
            exact ⟨n, (EnvRead.root_iff_m380A hl).mp hn, hcn⟩)
          ((EnvRead.root_iff_m380A hl).mp hc)
        refine ⟨fun Q₁ e Q₂ hQ => ?_, ⟨v', .base hl' (.base rfl rfl), ?_⟩, c',
          (EnvRead.root_iff_m380A hl').mpr hc', BC.Subtype.trans (hsub' ∅) hsub⟩
        · obtain ⟨n, hn, hcn⟩ := hp' Q₁ e Q₂ hQ
          exact ⟨n, (EnvRead.root_iff_m380A hl').mpr hn, hcn⟩
        · by_cases hs : ∃ e S, Q = π.projs ++ e :: S
          · obtain ⟨e, S, rfl⟩ := hs
            obtain ⟨n, hn, hcn⟩ := hpath π.projs e S rfl
            obtain rfl := Read.det ((EnvRead.root_iff_m380A hl).mp hn) hrd
            obtain ⟨-, -, hvc⟩ := hlk.2 hcn
            obtain ⟨hv₁, hv₂⟩ := (Read.visibleAlong_append hrd _).mp hvis
            refine (Read.visibleAlong_append hwr.readback _).mpr ⟨?_, ?_⟩
            · exact (hwr.visibleAlong_iff π.projs fun e' S' h' => by
                have := congrArg List.length h'
                simp at this).mpr hv₁
            · obtain ⟨d, hd, hdS⟩ := Value.visibleAlong_cons.mp hv₂
              exact Value.visibleAlong_cons.mpr ⟨d, (hvc e).trans hd, hdS⟩
          · exact (hwr.visibleAlong_iff Q fun e S h => hs ⟨e, S, h⟩).mpr hvis
  · have hd : ∀ R, Path.Disjoint π ⟨pos, R⟩ := fun R => Path.disjoint_of_pos_ne hpos
    refine ⟨fun Q₁ e Q₂ hQ => ?_, ⟨r, (hw.read_disjoint (hd [])).mpr hrr, hvis⟩, c,
      (hw.read_disjoint (hd Q)).mpr hc, hsub⟩
    obtain ⟨n, hn, hcn⟩ := hpath Q₁ e Q₂ hQ
    exact ⟨n, (hw.read_disjoint (hd Q₁)).mpr hn, hcn⟩

/-- Enlarging the sets stored in cyclic values keeps a visible cover. -/
theorem Env.VisLive_m463B.of_cyclicSetsEq {Ω Ω' : Env}
    (h : Env.VisLive_m463B D Δ Ξ T pos Q Ω) (heq : Env.CyclicSetsEq Ω Ω') :
    Env.VisLive_m463B D Δ Ξ T pos Q Ω' := by
  obtain ⟨hpath, ⟨r, hrr, hvis⟩, c, hc, hsub⟩ := h
  refine ⟨fun Q₁ e Q₂ hQ => ?_, ?_, ?_⟩
  · obtain ⟨n, hn, hcn⟩ := hpath Q₁ e Q₂ hQ
    obtain ⟨n', hn', he⟩ := hn.cyclicSetsEq heq
    refine ⟨n', hn', ?_⟩
    rw [← Value.coverNode_eraseCyclicSets_m380A, ← he, Value.coverNode_eraseCyclicSets_m380A]
    exact hcn
  · obtain ⟨r', hr', he⟩ := hrr.cyclicSetsEq heq
    refine ⟨r', hr', ?_⟩
    rw [← Value.visibleAlong_eraseCyclicSets, ← he, Value.visibleAlong_eraseCyclicSets]
    exact hvis
  · obtain ⟨c', hc', he⟩ := hc.cyclicSetsEq heq
    refine ⟨c', hc', ?_⟩
    rwa [← Value.toBC_eraseCyclicSets c', ← he, Value.toBC_eraseCyclicSets]

/-- **A visible cover across one `DirectReorgEnd` step** of the phase context `Ξ = kill(Γs, Α)`. -/
theorem Env.VisLive_m463B.step {Γs : BC.LftCtx} {Alpha : Finset Lifetime} {s t : Env}
    (hK : Γs.kill Alpha = Ξ) (hwf : Env.WellFormed D Δ Ξ s true) (hΞs : Env.hctx Ξ s = Ξ)
    (h : Env.VisLive_m463B D Δ Ξ T pos Q s) (hstep : DirectReorgEnd D Δ Ξ s t) :
    Env.VisLive_m463B D Δ Ξ T pos Q t := by
  rcases DirectReorgEnd.writes_m380A (Γ := Γs) hK hwf hΞs hstep with
    heq | ⟨π, o, n, hr, hw, hlk⟩ | ⟨π₁, o₁, n₁, s₁, π₂, o₂, n₂, hr₁, hw₁, hlk₁, hr₂, hw₂, hlk₂⟩
  · exact h.of_cyclicSetsEq heq
  · rw [hK] at hlk
    exact h.write hr hw hlk
  · rw [hK] at hlk₁ hlk₂
    exact (h.write hr₁ hw₁ hlk₁).write hr₂ hw₂ hlk₂

/-- **A visible cover along a checked trace** of the phase context `Ξ = kill(Γs, Α)`. -/
theorem Env.VisLive_m463B.checked {Γs : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env}
    (hK : Γs.kill Alpha = Ξ) (hs : ReorgEnd.Checked D Δ Ξ Ω Ω')
    (h : Env.VisLive_m463B D Δ Ξ T pos Q Ω) : Env.VisLive_m463B D Δ Ξ T pos Q Ω' := by
  induction hs with
  | refl => exact h
  | @tail b c _ hlast ih =>
      obtain ⟨hwf, -, hstep, Γ₀, A₀, Ω_r, heq, -⟩ := hlast
      have hΞs : Env.hctx Ξ b = Ξ := by
        rw [heq]
        exact Env.hctx_idem _ _
      exact ih.step hK hwf hΞs hstep

/-- **A visible cover across the batch of hard shared borrows**: each step writes a dead shared
    borrow over a shared borrow (no cover node), lowering its view. -/
theorem Env.VisLive_m463B.shrEnvEnd {Ω Ω' : Env}
    (hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) → BC.LftLe Ξ α (some α₀))
    (hs : ShrEnvEnd Ξ Ω Ω') (h : Env.VisLive_m463B D Δ Ξ T pos Q Ω) :
    Env.VisLive_m463B D Δ Ξ T pos Q Ω' := by
  induction hs with
  | refl => exact h
  | @tail b c hprefix hlast ih =>
      cases hlast with
      | kill hr hd hw =>
          refine ih.write hr hw ⟨fun _ => ?_, fun h => h.elim⟩
          simp only [Value.toBC]
          exact .shrBorrow rfl rfl
            (.deadLe (hd.leDead (hsb _ _ _ _ _ _ (ShrEnvEnd.shrBorrow_read_back hprefix hr))))
            (.reflOld rfl)

/-- **A visible cover across the metadata End** (round m463B): at a state storing no dead
    lifetime (the End run's exit), the node's BC view after the End is the BC End of its old view
    (`Value.EndLifetimes.toBC_clean`), below the End of the all-live `T`, which is `T` itself
    (`BC.Ty.EndLifetimes.refl_of_noLifetime`, `BC.Subtype.endLifetimes`); the path stays visible
    (`Value.EndLifetimes.visibleAlong_iff`). -/
theorem Env.VisLive_m463B.endLifetimes {Γk : BC.LftCtx} {Ω Ω' : Env} (hD : D.WellFormed)
    (h : Env.VisLive_m463B D Δ Ξ T pos Q Ω) (hend : Env.EndLifetimes D Γk Ω Ω')
    (hΞ : Env.hctx Γk Ω = Ξ) (hnone : Ω.noLifetimeFor Γk)
    (hwf : ∀ p ∈ Ω.bindings, p.2.WeakWellFormed D Δ)
    (hT : T.LiveLifetimes Ξ) (hTw : T.WellFormed D Δ.toBC) :
    ∃ r c, EnvRead Ω' ⟨pos, []⟩ r ∧ r.VisibleAlong Q ∧ Read r Q c ∧
      BC.Subtype D Δ.toBC Ξ ∅ c.toBC T := by
  obtain ⟨-, ⟨r, hrr, hvis⟩, c, hc, hsub⟩ := h
  have hl := hrr.nil_lookup_m463B
  obtain ⟨r', hrr', hrel⟩ := Env.EndLifetimes.read_left hend hrr
  have hrc : Read r Q c := (EnvRead.root_iff_m380A hl).mp hc
  obtain ⟨c', hc', hcrel⟩ := Value.EndLifetimes.read_left hrel hrc
  obtain ⟨p, hp, hroot⟩ : ∃ p, Ω.bindings[pos]? = some p ∧ p.2 = r := by
    simp only [Env.lookup] at hl
    obtain ⟨p, hp, hpr⟩ := Option.map_eq_some_iff.mp hl
    exact ⟨p, hp, hpr⟩
  have hnr : r.noLifetimeFor (Env.hctx Γk Ω) := hroot ▸ hnone p (List.mem_of_getElem? hp)
  have hnc : c.noLifetimeFor (Env.hctx Γk Ω) := Value.noLifetimeFor_read hnr hrc
  have hbc : c.toBC.EndLifetimes D (Env.hctx Γk Ω) c'.toBC := hcrel.toBC_clean hnc
  rw [hΞ] at hbc
  have hwr : r.WeakWellFormed D Δ := hroot ▸ hwf p (List.mem_of_getElem? hp)
  have hwc : c.toBC.WellFormed D Δ.toBC := (hwr.read hrc).toBCWF
  have h₀ : c.toBC.EndLifetimes D (Ξ.kill ∅) c'.toBC := by
    rw [BC.LftCtx.killSet_empty]; exact hbc
  have h₁ : T.EndLifetimes D (Ξ.kill ∅) T := by
    rw [BC.LftCtx.killSet_empty]
    exact BC.Ty.EndLifetimes.refl_of_noLifetime hD
      (BC.Ty.ValidLifetimes.noLifetimeFor_of_closed _ hT.allValid hTw.closed) hTw
  have hs' := BC.Subtype.endLifetimes hD hsub hwc h₀ h₁ hTw.closed
  rw [BC.LftCtx.killSet_empty] at hs'
  exact ⟨r', c', hrr', (Value.EndLifetimes.visibleAlong_iff hrel).mp hvis, hc', hs'⟩

/-- Forward along a drop correspondence, a node at a VISIBLE prefix of the source path has an
    image with the same BC view at a visible prefix of the target path (the visible twin of
    `DropCorr.read_prefix_fwd`). -/
theorem DropCorr.read_prefix_fwd_vis_m463B {v t : Value} {Q' Q : PathElems}
    (h : DropCorr v t Q' Q) :
    ∀ {A B : PathElems} {w : Value}, Q' = A ++ B → Read v A w → v.VisibleAlong A →
      ∃ A' B' w', Q = A' ++ B' ∧ Read t A' w' ∧ w'.toBC = w.toBC ∧ t.VisibleAlong A' := by
  induction h with
  | @nil v =>
      intro A B w hAB hw _
      obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.mp hAB.symm
      obtain rfl : w = v := Read.det hw (.base rfl rfl)
      exact ⟨[], [], _, rfl, .base rfl rfl, Value.toBC_dropDeadHidden _, trivial⟩
  | @same v Q =>
      intro A B w hAB hw hv
      exact ⟨A, B, w, hAB, hw, rfl, hv⟩
  | @erase ℓ w₀ Q' Q _ ih =>
      intro A B w hAB hw hv
      cases A with
      | nil =>
          obtain rfl : w = _ := Read.det hw (.base rfl rfl)
          exact ⟨[], Q, _, rfl, .base rfl rfl, by
            simp [Value.toBC, Value.toBC_dropDeadHidden], trivial⟩
      | cons e A =>
          simp only [List.cons_append, List.cons.injEq] at hAB
          obtain ⟨rfl, rfl⟩ := hAB
          obtain ⟨c, hc, hcw⟩ := Read.cons_iff.mp hw
          cases hc
          exact ih rfl hcw hv
  | @step v c d e Q' Q hne hc hd _ ih =>
      intro A B w hAB hw hv
      cases A with
      | nil =>
          obtain rfl : w = v := Read.det hw (.base rfl rfl)
          exact ⟨[], e :: Q, _, rfl, .base rfl rfl, Value.toBC_dropDeadHidden _, trivial⟩
      | cons e' A =>
          simp only [List.cons_append, List.cons.injEq] at hAB
          obtain ⟨rfl, rfl⟩ := hAB
          obtain ⟨c', hc', hcw⟩ := Read.cons_iff.mp hw
          obtain rfl : c' = c := Option.some.inj (hc'.symm.trans hc)
          obtain ⟨c'', hvc, hvA⟩ := Value.visibleAlong_cons.mp hv
          obtain rfl : c'' = c' := Option.some.inj
            ((Value.childAt_of_visibleChildAt hvc).symm.trans hc')
          obtain ⟨A', B', w', hQ, hw', hto, hvt⟩ := ih rfl hcw hvA
          have hs := Value.dropDeadHidden_visibleChildAt_isSome hne e
          obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.mp (hs.trans (by simp [hvc]))
          obtain rfl : d' = d := Option.some.inj
            ((Value.childAt_of_visibleChildAt hd').symm.trans hd)
          exact ⟨e :: A', B', w', by simp [hQ], Read.cons_iff.mpr ⟨d', hd, hw'⟩, hto,
            Value.visibleAlong_cons.mpr ⟨d', hd', hvt⟩⟩

end

/-! ### The destination region at the walk's start -/

/-- **The destination region's cover at the walk's start** (round m463B, item 3; round m466B: stated
    for any subject read at the binding `root`, `ReorgEnd.destCovG_m466B`; the former row
    `covRest`): a subject of the walk's cover at the walk's start, at a relevant position below the
    destination's entry cover (read through the closing drop), has a visible dead-good node above
    it (G_vis); round m537A (P5a): and a visible res-good one (R_vis), both in the trigger cover's
    form `Env.TrigCovAt_m466B`. The entry cover (`ReorgEnd.EntryVis_m463B`: a visible node below an all-live WF
    `T`) is carried along the End run, across the metadata End and the closing drop
    (`Env.VisLive_m463B`); `T` is endable, so the node is dead-good ((GD)). -/
theorem ReorgEnd.destCovG_m466B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω_f Ω' : Env} {Ω_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hchecked : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω_f)
    (hif : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω_f) (hnone : Ω_f.noLifetimeFor (Γ.kill Alpha))
    (hmetadata : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω')
    (hstart : Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden)
    (π : Path) (x : String) (root : Value)
    (hget : Ω'.dropDeadHidden.bindings[π.pos]? = some (.named x, root))
    (_hR : ReorgEnd.RelPos_m391A D Δ Γ Alpha Ω π.pos)
    (hEC : Env.ECDrop_m451A Ω' (ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω) π) :
    Env.TrigCovAt_m466B D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω'.dropDeadHidden) root π.projs := by
  classical
  have hwfΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfΩ.declsWf
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hKΞ : (Env.hctx Γ Ω).kill (Alpha.filter (· ∉ Ω.hidden)) = Env.hctx (Γ.kill Alpha) Ω :=
    Env.hctx_killSet_filter hhw.not_live hgroup
  have hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) :=
    Env.endHardShrBorrows_shr (fun _ hα => BC.LftDead.dead rfl hα) Ω
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1)
  have hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) α (some α₀) := by
    intro ρ ℓ α₀ τ₀ α τ hr
    obtain ⟨Α, hv⟩ := hwfΩ.toWellFormed.readValue_hctx hr
    exact hle.lftLe hv.1
  have htr : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_f :=
    (ShrEnvEnd.reorgEnd hbatch).trans hchecked.toReorgEnd
  have hΞf : Env.hctx (Γ.kill Alpha) Ω_f = Env.hctx (Γ.kill Alpha) Ω := ReorgEnd.hctx_eq htr
  have hΞ : Env.hctx (Γ.endLifetimes Alpha) Ω'.dropDeadHidden = Env.hctx (Γ.kill Alpha) Ω := by
    rw [Env.hctx_dropDeadHidden]
    exact hmetadata.hctx_eq.trans hΞf
  obtain ⟨b, r, P₀, hgetr, hcorr, Q, P, hP₀, hcov, r₀, c₀, T, hl₀, hv₀, hrc₀, hsub₀, hT, hTw⟩ :=
    hEC
  have hV : Env.VisLive_m463B D Δ (Env.hctx (Γ.kill Alpha) Ω) T π.pos Q Ω :=
    ⟨hcov.1, ⟨r₀, .base hl₀ (.base rfl rfl), hv₀⟩, c₀, .base hl₀ hrc₀, hsub₀⟩
  have hVf := (hV.shrEnvEnd hsb hbatch).checked hKΞ hchecked
  obtain ⟨r', c', hrr', hvr', hrc', hsub'⟩ := hVf.endLifetimes hD hmetadata hΞf hnone
    (fun p hp => (hif.wellFormed.bindingsWf p hp).weak hD) hT hTw
  have hlr : Ω'.lookup π.pos = some r := by simp [Env.lookup, hgetr]
  obtain rfl : r' = r := by
    have := hrr'.nil_lookup_m463B
    rw [hlr] at this
    exact (Option.some.inj this).symm
  obtain ⟨A', B', w', hπ, hw', hto, hvt⟩ :=
    hcorr.read_prefix_fwd_vis_m463B (A := Q) (B := P) hP₀ hrc' hvr'
  have hroot : root = r'.dropDeadHidden := by
    simp only [Env.bindings_dropDeadHidden, List.getElem?_map, hgetr, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hget
    exact hget.2.symm
  subst hroot
  have hwfs : Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden := by
    simpa [Env.consAnonList] using hstart.core.wellFormedAndLive
  have hmem : (BC.Binder.named x, r'.dropDeadHidden) ∈ Ω'.dropDeadHidden.bindings :=
    List.mem_of_getElem? hget
  have hwfw : w'.toBC.WellFormed D Δ.toBC :=
    (((hwfs.bindingsWf _ hmem).weak hD).read hw').toBCWF
  have hdgT : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) T :=
    BC.Ty.Endable.deadGood_m256A hD (BC.Ty.LiveLifetimes.endable T hTw hT) hTw
  have hdg := BC.Ty.DeadGood_m256A.down hD (hto ▸ hsub') hwfw hdgT
  /- round m537A (P5a, m534I cp. 2): `T` is res-good too, and res-goodness is down-closed (R_vis) -/
  have hrgT : BC.Ty.ResGood_m504B D Δ.toBC (Env.hctx (Γ.kill Alpha) Ω) T :=
    BC.Ty.Endable.resGood_m504B hD (BC.Ty.LiveLifetimes.endable T hTw hT) hTw
  have hrg := BC.Ty.ResGood_m504B.down hD (hto ▸ hsub') hwfw hrgT
  exact ⟨⟨A', B', w', hπ, hvt, hw', hΞ ▸ hdg⟩, ⟨A', B', w', hπ, hvt, hw', hΞ ▸ hrg⟩⟩

/-- **The destination region's cover for a subject of the walk's cover** (round m463B; since round
    m466B the corollary of `ReorgEnd.destCovG_m466B`, which reads the subject's binding only). -/
theorem ReorgEnd.destCov_m463B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω_f Ω' : Env} {Ω_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hchecked : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω_f)
    (hif : Env.ReorgInvariant D Δ Γ Alpha Ω_r Ω_f) (hnone : Ω_f.noLifetimeFor (Γ.kill Alpha))
    (hmetadata : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω')
    (hstart : Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden)
    {E : String → Prop} (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ α : Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value)
    (hs : Env.CovSubj_m437A (Γ.endLifetimes Alpha) E Ω'.dropDeadHidden π x root ℓ α₀ α τ_p_0 τ_p w)
    (hR : ReorgEnd.RelPos_m391A D Δ Γ Alpha Ω π.pos)
    (hEC : Env.ECDrop_m451A Ω' (ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω) π) :
    Env.CovAt_m437A D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω'.dropDeadHidden) root π.projs α τ_p w :=
  .inr (ReorgEnd.destCovG_m466B (Ω_r := Ω_r) hinv hgroup hchecked hif hnone hmetadata hstart π x
    root hs.2.2.1 hR hEC).1

end BorrowCheck.LLBCA

end
