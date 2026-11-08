module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnchorsContained
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Pin
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype

/-!
# Reorg-Subtype at a named binding that keeps its BC view

A Reorg-Subtype step that rewrites one named binding `x` into a subtype with the *same* BC view
and no new initial lifetime keeps `sim_inv`, given `frozen_kill_steps` of the result. This is the
step policy P needs inside a folded value before it is exposed (Reorg-Unfold, the Eval-Match
reveals, the exposure G1 of `Reorg/Subtype.lean`, `reports/bc3-r10w2-unfold.md` Checkpoint 3):
the subtyping only rewrites fields of a folded value, which BC does not see.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **A view-preserving Reorg-Subtype at a named binding keeps `sim_inv`.** The new value `out`
    of the named binding `x` is an LLBCα subtype of the old one with the same BC view and no new
    initial lifetime; it is valid, well formed and linked; `frozen_kill_steps` and
    `outer_revealed_covered` hold of the result. The latter is not a consequence of the
    subtyping when `x` is outside the current frame: Subtype-Adt subtypes the fields of a folded
    value pointwise, which can raise a cover above every forgettable view
    (`reports/bc3-assess-orc-subtype.md` §2.1); each caller supplies it
    (`Env.SimInvariant.subtypeAt`: current frame; `Env.SimInvariant.lowerLive`:
    `BC.Forgettable.lowerCur`). -/
theorem Env.SimInvariant.subtypeNamed {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    {i : Nat} {x : String} {old out : Value}
    (hget : Ω.bindings[i]? = some (.named x, old))
    (hsub : Subtype D Δ (Env.wfCtx Γ Ω) ∅ Ω.loanSet old out)
    (halOut : Value.AllValidLifetimes (Env.wfCtx Γ Ω) out)
    (hwfOut : Value.WellFormed D Δ (Env.wfCtx Γ Ω) ∅ out)
    (hmutOut : out.MutBorrowLinked D Δ (Env.wfCtx Γ Ω) Ω)
    (hsharedOut : out.SharedBorrowLinked D Δ (Env.wfCtx Γ Ω) Ω)
    (hto : out.toBC = old.toBC) (hinit : out.initLfts ⊆ old.initLfts)
    (hfks : Env.FrozenKillSteps D Δ Γ (Ω.update i out))
    (horc : Env.OuterRevealedCovered D Δ Γ (Ω.update i out)) :
    Reorg D Δ Γ Ω Γ (Ω.update i out) ∧ Env.SimInvariant D Δ Γ [] (Ω.update i out) ∧
      (Ω.update i out).toBC = Ω.toBC := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hinv.core.wellFormedAndLive
  have hD := hwf.declsWf
  have hhw : Env.HiddenWf Γ Ω := hinv.hiddenWf
  have hl : Ω.lookup i = some old := by simp [Env.lookup, hget]
  have hbindings := RetargetedBindings.updateNamed hwf hget rfl hsub halOut hwfOut hmutOut
    hsharedOut
  have hbind : (Ω.update i out).bindings = Ω.bindings.set i (.named x, out) :=
    Env.bindings_update Ω i out hget
  have hmem {b : BC.Binder} {v : Value} (h : (b, v) ∈ (Ω.update i out).bindings) :
      (b, v) ∈ Ω.bindings ∨ (b = .named x ∧ v = out) := by
    rw [hbind] at h
    rcases List.mem_or_eq_of_mem_set h with h | h
    · exact .inl h
    · simp only [Prod.mk.injEq] at h
      exact .inr h
  have hmem₀ : (BC.Binder.named x, old) ∈ Ω.bindings := List.mem_of_getElem? hget
  obtain ⟨hhid, hval, hhw'⟩ := hbindings.hiddenWf_selfref hhw
  have hheq : (Ω.update i out).hidden = Ω.hidden := hbindings.hidden_eq
  have hhw'' : Env.HiddenWf Γ (Ω.update i out) := hhw' fun y v' hv a ha => by
    rcases hmem hv with hv | ⟨-, rfl⟩
    · intro hah
      have h : a ∈ Ω.hidden.toFinset ∩ v'.toBC.lifetimes :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hah, ha⟩
      rw [hhw.2.2.1 y v' hv] at h
      simp at h
    · intro hah
      rw [hto] at ha
      have h : a ∈ Ω.hidden.toFinset ∩ old.toBC.lifetimes :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hah, ha⟩
      rw [hhw.2.2.1 x old hmem₀] at h
      simp at h
  have hfrozen : Env.OuterFrozen Γ (Ω.update i out) :=
    ((hinv.core.outerFrozen.stored : Env.OuterFramesFrozen (Env.hctx Γ Ω) Ω).update hl
      (fun h a ha => by
        rcases Finset.mem_union.mp ha with ha | ha
        · rw [hto] at ha
          exact h (Finset.mem_union_left _ ha)
        · exact h (Finset.mem_union_right _ (hinit ha)))).toOuterFrozen
      (Env.hctx_frozen_mono_of_anchors subset_rfl
        (Ω' := Ω.update i out) (fun p hp => by rw [hbindings.anchors_eq]; exact hp))
  obtain ⟨hcore, hcc, hacyc, hhw3⟩ :=
    hbindings.coreFacts_of_shrink hD hwf.mono_allowDead hinv.core.anonDroppable
      hinv.closedCycles hinv.borrowDepAcyclic hhw.not_live hhid hval hhw'' hfrozen
  have hpl := hbindings.pinnedLinks hD hwf hinv.pinnedLinks
  have hhp : (Ω.update i out).HiddenPinned Γ := by
    refine (hinv.hiddenPinned : Ω.HiddenPinned Γ).transport (fun a => by rw [hheq]; rfl)
      (fun y v hv => ?_)
    rcases hmem hv with hv | ⟨hy, rfl⟩
    · exact ⟨v, hv, subset_rfl⟩
    · injection hy with hy
      subst hy
      exact ⟨old, hmem₀, hinit⟩
  refine ⟨Reorg.single (DirectReorg.subtype rfl
      (hbindings.envSubtype (Env.frames_update Ω i out).symm) hval),
    ⟨hcore, hcc, hacyc, hhw3, hhp, hpl, Env.frozenKillStepsHeld_zero.mpr hfks, horc,
      Env.AnchorsContained.update hinv.anchorsContained hl (fun a => by rw [hheq])
        (fun p hp => by rw [hsub.anchorList_eq]; exact hp) hsub.anchors.2⟩,
    Env.toBC_update_of_toBC hl hto⟩

/-- The clauses of `frozen_kill_steps` at the mutable borrows read at `π ++ S` (`S` possibly
    empty) of `Ω`. -/
def Env.FrozenKillStepsBelow (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (π : Path) : Prop :=
  ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Value)
    (w : Value),
    EnvRead Ω (π ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ ¬ Ω.VisiblePath (π ++ S) ∧
    (α₀ ∈ Ω.hidden.toFinset \ Env.protW Γ Ω ∨
      (Ω.OutsideCurFrame (π ++ S) ∧ α₀ ∉ Γ.frozen ∪ Ω.hidden.toFinset)) ∧
    (α = none ∨ ¬ Ω.InsideFoldedHidingChain (π ++ S) α₀) →
    (α = none ∨ Ω.InsideFoldedNotHiding (π ++ S) α₀ → HasType D Δ (Env.wfCtx Γ Ω) ∅ w τ_p) ∧
    (α ≠ none → HasType D Δ ((Env.wfCtx Γ Ω).kill (some α₀)) ∅ w τ_p)

/-- `Env.FrozenKillStepsBelow` with no protected lifetime and empty anchor chains. -/
def Env.FrozenKillStepsBelowPre (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (π : Path) : Prop :=
  ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Value)
    (w : Value),
    EnvRead Ω (π ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ ¬ Ω.VisiblePath (π ++ S) ∧
    (α₀ ∈ Ω.hidden ∨ (Ω.OutsideCurFrame (π ++ S) ∧ α₀ ∉ Γ.frozen)) ∧
    (α = none ∨ ¬ Ω.InsideFoldedHiding (π ++ S) α₀) →
    (α = none ∨ Ω.InsideFoldedNotHiding (π ++ S) α₀ → HasType D Δ (Env.wfCtx Γ Ω) ∅ w τ_p) ∧
    (α ≠ none → HasType D Δ ((Env.wfCtx Γ Ω).kill (some α₀)) ∅ w τ_p)

/-- `Env.FrozenKillStepsBelow` with no protected lifetime and empty anchor chains. Read off the
    bodies of `Env.protW` and `Env.chainW`. -/
theorem Env.FrozenKillStepsBelow.iff_pre {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {π : Path} :
    Env.FrozenKillStepsBelow D Δ Γ Ω π ↔ Env.FrozenKillStepsBelowPre D Δ Γ Ω π := by
  unfold Env.FrozenKillStepsBelow Env.FrozenKillStepsBelowPre
  simp only [Env.frozenKillCond_iff_pre, Env.InsideFoldedHidingChain.iff_pre]

/-- **`frozen_kill_steps` across a write that keeps the BC view of the written node**: outside
    the written node the clauses are those of the source (an ancestor mutable borrow keeps the
    BC view of its content); at and below it they are given. -/
theorem Env.FrozenKillSteps.write_sameView {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hfks : Env.FrozenKillSteps D Δ Γ Ω) {π : Path} {root old new out : Value}
    (hl : Ω.lookup π.pos = some root) (hold : Read root π.projs old)
    (hw : Write root π.projs new out) (hto : new.toBC = old.toBC)
    (hhid : (Ω.update π.pos out).hidden = Ω.hidden)
    (hW : Env.wfCtx Γ (Ω.update π.pos out) = Env.wfCtx Γ Ω)
    (hin : Env.FrozenKillStepsBelow D Δ Γ (Ω.update π.pos out) π) :
    Env.FrozenKillSteps D Δ Γ (Ω.update π.pos out) := by
  rw [Env.FrozenKillSteps.iff_pre] at hfks ⊢
  rw [Env.FrozenKillStepsBelow.iff_pre] at hin
  have hew : EnvWrite Ω π new (Ω.update π.pos out) := .base hl hw rfl
  have hout' : ∀ ρ : Path,
      ((Ω.update π.pos out).OutsideCurFrame ρ ↔ Ω.OutsideCurFrame ρ) := by
    intro ρ
    unfold Env.OutsideCurFrame
    rw [Env.curFrame_bindings_length_update]
  rintro π_b ℓ a₀ a p₀ p w ⟨hx, hnv, hcond, hfold⟩
  by_cases hbelow : ∃ S : PathElems, π_b = π ++ S
  · obtain ⟨S, rfl⟩ := hbelow
    exact hin S ℓ a₀ a p₀ p w ⟨hx, hnv, hcond, hfold⟩
  have hρ : ∀ (e : PathElem) (S : PathElems), π_b ≠ π ++ (e :: S) :=
    fun e S h => hbelow ⟨e :: S, h⟩
  rw [hhid] at hcond
  rw [hW]
  have hcond₀ : a₀ ∈ Ω.hidden ∨ (Ω.OutsideCurFrame π_b ∧ a₀ ∉ Γ.frozen) :=
    hcond.imp_right fun h => ⟨(hout' _).mp h.1, h.2⟩
  have hnv₀ : ¬ Ω.VisiblePath π_b := fun h => hnv ((hew.visiblePath_iff _ hρ).mpr h)
  have hfold₀ : a = none ∨ ¬ Ω.InsideFoldedHiding π_b a₀ :=
    hfold.imp_right fun hn hi => hn ((hew.insideFoldedHiding_iff _ hρ).mpr hi)
  have hnh : a = none ∨ (Ω.update π.pos out).InsideFoldedNotHiding π_b a₀ →
      a = none ∨ Ω.InsideFoldedNotHiding π_b a₀ :=
    fun h => h.imp_right (hew.insideFoldedNotHiding_iff _ hρ).mp
  obtain ⟨pos_b, R⟩ := π_b
  cases hx with
  | base hlx hrx =>
      by_cases hpos : π.pos = pos_b
      · subst hpos
        rw [Env.lookup_update_self hl] at hlx
        cases hlx
        rcases hw.read_cases hrx with ⟨-, hr₀⟩ | ⟨S, hRS, -⟩ | ⟨S, hS, hSne, y, hy, hwy⟩
        · exact (hfks ⟨π.pos, R⟩ ℓ a₀ a p₀ p w ⟨.base hl hr₀, hnv₀, hcond₀, hfold₀⟩).imp
            (fun h hα => h (hnh hα)) id
        · exact absurd ⟨S, by subst hRS; rfl⟩ hbelow
        · cases S with
          | nil => exact absurd rfl hSne
          | cons e S =>
              obtain ⟨w₀, rfl, hw₀, rfl⟩ := Write.cons_inv_mutBorrow hwy
              have hread₀ : Read w₀ S old := by
                have h := hold
                rw [hS] at h
                obtain ⟨m, hm₁, hm₂⟩ := h.split
                have := hm₁.det hy
                subst this
                obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hm₂
                simp only [Value.childAt, Option.some.injEq] at hce
                subst hce
                exact hcs
              have hto₀ : w.toBC = w₀.toBC := hw₀.toBC_congr hread₀ hto
              obtain ⟨hn₀, hs₀⟩ :=
                hfks ⟨π.pos, R⟩ ℓ a₀ a p₀ p w₀ ⟨.base hl hy, hnv₀, hcond₀, hfold₀⟩
              refine ⟨fun ha => ?_, fun ha => ?_⟩
              · unfold HasType
                rw [hto₀]
                exact hn₀ (hnh ha)
              · unfold HasType
                rw [hto₀]
                exact hs₀ ha
      · rw [Env.lookup_update_ne hpos] at hlx
        exact (hfks ⟨pos_b, R⟩ ℓ a₀ a p₀ p w ⟨.base hlx hrx, hnv₀, hcond₀, hfold₀⟩).imp
          (fun h hα => h (hnh hα)) id

/-- **A view-preserving Reorg-Subtype at a node of a named binding keeps `sim_inv`.** The node
    `old`, read along a writable path `π` of a named binding, is replaced by an LLBCα subtype
    `new` with the same BC view, at least as well formed, and with no initial lifetime that the
    binding does not already have; `frozen_kill_steps` is given at and below `π`, and `π` is in
    the current frame (a reveal goes through a mutable place). Typical use:
    `old` is a folded ADT value and `new` the same value with its fields subtyped (policy P
    before an exposure). -/
theorem Env.SimInvariant.subtypeAt {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    {π : Path} {x : String} {root old new out : Value}
    (hget : Ω.bindings[π.pos]? = some (.named x, root))
    (hwr : WriteRead root π.projs old) (hpa : root.PinAlong π.projs)
    (hw : Write root π.projs new out)
    (hsub : Subtype D Δ (Env.wfCtx Γ Ω)
      (Value.alphaAt (Env.wfCtx Γ Ω) ∅ root π.projs) Ω.loanSet old new)
    (hnv : Value.AllValidLifetimes (Env.wfCtx Γ Ω) new)
    (hto : new.toBC = old.toBC)
    (hnode : ∀ Α ad, old.WellFormed D Δ (Env.wfCtx Γ Ω) Α ad →
      new.WellFormed D Δ (Env.wfCtx Γ Ω) Α ad)
    (hinit : new.initLfts ⊆ root.initLfts)
    (hin : Env.FrozenKillStepsBelow D Δ Γ (Ω.update π.pos out) π)
    (hcur : π.pos < Ω.curFrame.bindings.length) :
    Reorg D Δ Γ Ω Γ (Ω.update π.pos out) ∧ Env.SimInvariant D Δ Γ [] (Ω.update π.pos out) ∧
      (Ω.update π.pos out).toBC = Ω.toBC := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hinv.core.wellFormedAndLive
  have hD := hwf.declsWf
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hmem₀ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hrwf : root.WellFormed D Δ (Env.wfCtx Γ Ω) ∅ := hwf.bindingsWf _ hmem₀
  have hrval : root.AllValidLifetimes (Env.wfCtx Γ Ω) :=
    Value.AllValidLifetimes.wfCtx_iff.mpr (Value.AllValidLifetimes.hctx_iff.mp (hwf.allLive _ hmem₀))
  have hrsub : Subtype D Δ (Env.wfCtx Γ Ω) ∅ Ω.loanSet root out :=
    hwr.subtype_write hD hnv hw hrwf (Env.loanSet_subset_of_mem_bindings hmem₀) hsub
      (fun _ _ => by rw [hto]; exact .refl rfl) hrval
      (fun η hη => (Env.wfCtx_live_iff Γ Ω η).mpr
        ((BC.LftCtx.extend_nil_live Γ Ω.hidden η).mp (Env.hiddenLive_of_lookup hl Γ η hη)))
  have hread : EnvRead Ω ⟨π.pos, []⟩ root := .base hl (.base rfl rfl)
  obtain ⟨hmb, hsb⟩ := hrsub.linked (hwf.mutBorrowLinked_wfCtx_of_envRead hread)
    (hwf.sharedBorrowLinked_wfCtx_of_envRead hread)
  have hrto : out.toBC = root.toBC := hw.toBC_congr hwr.toRead hto
  have hrinit : out.initLfts ⊆ root.initLfts := fun a ha => by
    rcases Finset.mem_union.mp (hw.initLfts_subset_new ha) with h | h
    · exact h
    · exact hinit h
  have hwfOut : out.WellFormed D Δ (Env.wfCtx Γ Ω) ∅ :=
    Value.WellFormed.write_pinAlong hw hto hnode hrwf hwr.toRead hpa
  have hheq : (Ω.update π.pos out).hidden = Ω.hidden :=
    (RetargetedBindings.updateNamed hwf hget rfl hrsub (hrval.write hw hnv) hwfOut hmb
      hsb).hidden_eq
  have hW : Env.wfCtx Γ (Ω.update π.pos out) = Env.wfCtx Γ Ω :=
    Env.wfCtx_congr (Env.hctx_congr (fun a => by rw [hheq])
      (Env.anchors_update_iff hl (fun p => by rw [hrsub.anchorList_eq])))
  have horc : Env.OuterRevealedCovered D Δ Γ (Ω.update π.pos out) :=
    (by simpa only [Env.consAnonList_nil] using hinv.outerRevealedCovered :
      Env.OuterRevealedCovered D Δ Γ Ω).envWrite_of_lt_wfCtx (.base hl hw rfl) hcur
      (fun a => by rw [hheq]) hW
  exact hinv.subtypeNamed hget hrsub (hrval.write hw hnv) hwfOut hmb hsb hrto
    hrinit (hinv.frozenKillSteps.1.write_sameView hl hwr.toRead hw hto hheq hW hin) horc

/-- **Reorg-Subtype inside a folded value keeps `sim_inv`** (policy P before Reorg-Unfold, the
    Eval-Match reveals and the exposure G1, `reports/bc3-r10w2-unfold.md` Checkpoint 3). The
    folded value at the writable pin path `π` of a named binding keeps its header (constructor,
    lifetime and type arguments, hidden lifetimes, anchor), hence its BC view, and its fields
    are replaced by an LLBCα subtype; the new value is at least as well formed and valid,
    `frozen_kill_steps` holds at and below `π`, and `π` is in the current frame. Composed with `Env.SimInvariant.pinDeadMutBorrow`
    (which accepts folded-field paths), this gives the order lower → pin → fit. -/
theorem Env.SimInvariant.subtypeInsideFolded {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    {π : Path} {x : String} {root out : Value}
    {T : String} {n : Nat} {αs : Option AdtHeader} {τs : List BC.Value}
    {υs υs' : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hget : Ω.bindings[π.pos]? = some (.named x, root))
    (hwr : WriteRead root π.projs (.adt T n false αs τs υs ηs ζ φ))
    (hpa : root.PinAlong π.projs)
    (hw : Write root π.projs (.adt T n false αs τs υs' ηs ζ φ) out)
    (hsub : Subtype D Δ (Env.wfCtx Γ Ω)
      (Value.alphaAt (Env.wfCtx Γ Ω) ∅ root π.projs) Ω.loanSet
      (.adt T n false αs τs υs ηs ζ φ) (.adt T n false αs τs υs' ηs ζ φ))
    (hnv : Value.AllValidLifetimes (Env.wfCtx Γ Ω) (.adt T n false αs τs υs' ηs ζ φ))
    (hnode : ∀ Α ad,
      (Value.adt T n false αs τs υs ηs ζ φ).WellFormed D Δ (Env.wfCtx Γ Ω) Α ad →
      (Value.adt T n false αs τs υs' ηs ζ φ).WellFormed D Δ (Env.wfCtx Γ Ω) Α ad)
    (hin : Env.FrozenKillStepsBelow D Δ Γ (Ω.update π.pos out) π)
    (hcur : π.pos < Ω.curFrame.bindings.length) :
    Reorg D Δ Γ Ω Γ (Ω.update π.pos out) ∧ Env.SimInvariant D Δ Γ [] (Ω.update π.pos out) ∧
      (Ω.update π.pos out).toBC = Ω.toBC :=
  hinv.subtypeAt hget hwr hpa hw hsub hnv
    (by
      cases αs with
      | none => simp only [Value.toBC]
      | some a => obtain ⟨a, θ₀⟩ := a; simp only [Value.toBC]) hnode
    (by simp [Value.initLfts]) hin hcur

end BorrowCheck.LLBCA

end
