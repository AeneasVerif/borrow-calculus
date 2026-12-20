module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.GiveBackH302

/-!
# The reach-tracked forms along the checked End run (round m302A, R1 of `reports/bc3-wA-m297.md`)

Phase 1 of a callee's End for the gated reach-tracked forms (`Env.RFormsG_m297A`): the class
"outside the current frame of the entry, initial lifetime in `S`, with a view"
(`ReorgEnd.RClass_m302A`) at the kill-step context `ReorgEnd.rK_m302A Ξ H` (the run context
killed at the view when it is in `H`, at the initial lifetime otherwise), carried by
`Env.KillFormsAtH_m226B.trace` (the sixteen lowering rules and EnlargeCyclicSets proved there,
MutableBorrow-Keep vacuous: its borrow has view `∅`) and the ten moving rules
(`ReorgEnd.rMoving_m302A`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only (round m302A): **the reach-tracked class at the entry `Ω₀` of an End run**: in the
    frames of `Ω₀` below depth `k` (round m342B; depth `0`: outside the current frame), initial
    lifetime in `S`, with a view. -/
def ReorgEnd.RClass_m302A (Ω₀ : Env) (k : Nat) (S : Finset Lifetime) :
    Path → Lifetime → Option Lifetime → Prop :=
  fun π α₀ α => Call.Env.outOffset (k + 1) Ω₀ ≤ π.pos ∧ α₀ ∈ S ∧ α ≠ none

/-- Proof-only (round m302A): **the kill-step context of a reach-tracked subject**: `Ξ` killed at
    `Env.rSel_m297A H α₀ a` (its view `a` when `a ∈ H`, its initial lifetime otherwise). -/
noncomputable def ReorgEnd.rK_m302A (Ξ : BC.LftCtx) (H : Finset Lifetime) :
    Lifetime → Option Lifetime → BC.LftCtx :=
  fun α₀ α => Ξ.killOpt (α.map (Env.rSel_m297A H α₀))

section RRun302

variable {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω_b Ω_f : Env}
  {Ω'_r : BC.Env}

/-- **The ten moving rules of the checked End run for the reach-tracked class** (round m302A, R1
    of `reports/bc3-wA-m297.md` cp. 6; the twin of `ReorgEnd.ksaMoving_of_rest_m226B`): the
    landed members of the four give-backs and of the three give-back twins of m218 take their
    kill-step at the view from `Call.Env.GiveBackFormsH_m302A` (the give-back forms at a hidden
    initial lifetime: every subject's initial lifetime is in `S`, hidden at the entry, and the
    run keeps the hidden lifetimes), hence the clause at `Env.rSel_m297A H α₀ a`
    (`HasType.kill_le` when it is the initial lifetime); the three in-place moves move no visible
    outer subject (the moved node's dying initial lifetime would be frozen at a visible outer
    position, `outer_frozen`, hence live). No hypothesis beyond `S ⊆ hidden(Ω)`, no row. -/
theorem ReorgEnd.rMoving_m302A {k : Nat}
    {K : Lifetime → Option Lifetime → BC.LftCtx} {C : Path → Lifetime → Option Lifetime → Prop}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (hK : ∀ α₀ α, BC.Ctx.Le (Env.hctx (Γ.kill Alpha) Ω) (K α₀ α))
    (hC : ∀ π α₀ α, C π α₀ α → Call.Env.outOffset (k + 1) Ω ≤ π.pos ∧ α₀ ∈ Ω.hidden ∧ α ≠ none)
    (hCpos : ∀ π π' α₀ α, π'.pos = π.pos → C π α₀ α → C π' α₀ α)
    (hland_cb : ∀ α₀ a τ_p w, BC.LftLe (Env.hctx (Γ.kill Alpha) Ω) (some a) (some α₀) →
      HasType D Δ ((Env.hctx (Γ.kill Alpha) Ω).killOpt (some a)) ∅ w τ_p →
      HasType D Δ (K α₀ (some a)) ∅ w τ_p) :
    Env.KillFormsAtMoving_m226B D Δ (Env.hctx (Γ.kill Alpha) Ω) K C
      (fun s t => ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b s ∧
        ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) s t ∧
        ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) t Ω_f) := by
  classical
  set Ξ := Env.hctx (Γ.kill Alpha) Ω with hΞdef
  have hgroup : BC.NoOutliveFrozen Γ Alpha := hinvf.group
  /- the facts at the two ends of a step of the run, the anchor chains it keeps, and the frame
     of a member of the class -/
  have hfacts : ∀ {s t : Env}, ReorgEnd.Checked D Δ Ξ Ω_b s → ReorgEnd.Checked D Δ Ξ s t →
      ReorgEnd.Checked D Δ Ξ t Ω_f →
      Env.StateFactsM21 D Δ Ξ s ∧ Env.StateFactsM21 D Δ Ξ t ∧
        (∀ α₀, Env.chain t α₀ = Env.chain s α₀) ∧
        t.curFrame.bindings.length = Ω.curFrame.bindings.length := by
    intro s t hpre hst hpost
    have htr : ReorgEnd D Δ Ξ s t := hst.toReorgEnd
    refine ⟨ReorgEnd.Checked.stateFactsM44 hinv hbatch hpre (hst.trans hpost) hinvf,
      ReorgEnd.Checked.stateFactsM44 hinv hbatch (hpre.trans hst) hpost hinvf,
      Env.chain_congr_perm (fun x => ReorgEnd.hidden_iff htr x)
        (fun p => ReorgEnd.anchors_iff htr p), ?_⟩
    rw [(hpre.trans hst).curFrameLen_m45, hbatch.curFrameLen_m45]
  have hland : ∀ {t : Env} {π_l : Path} {nv : Value} {S : PathElems} {ℓ' : LoanId}
      {β₀ : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value},
      Env.StateFactsM21 D Δ Ξ t → EnvRead t π_l nv →
      Read nv S (.mutBorrow ℓ' β₀ β σ_0 σ w) → β ≠ none →
      HasType D Δ (Ξ.killOpt β) ∅ w σ → HasType D Δ (K β₀ β) ∅ w σ := by
    intro t π_l nv S ℓ' β₀ β σ_0 σ w ht hr hrS hβ hk
    obtain ⟨b, rfl⟩ := Option.ne_none_iff_exists'.mp hβ
    obtain ⟨Α, hv⟩ := ht.1.readValue_ext ht.2.2.1 (EnvRead.append hr hrS)
    exact hland_cb β₀ b σ w hv.1 hk
  have hslice : ∀ {s t : Env} {π_l : Path} {nv : Value} {S' : PathElems} {ℓ' : LoanId}
      {β₀ : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value},
      ReorgEnd.Checked D Δ Ξ Ω_b t →
      Env.StateFactsM21 D Δ Ξ s → Env.StateFactsM21 D Δ Ξ t →
      t.curFrame.bindings.length = Ω.curFrame.bindings.length →
      Read nv S' (.mutBorrow ℓ' β₀ β σ_0 σ w) →
      C (π_l ++ S') β₀ β →
      Call.Env.GBSliceH_m302A D Δ Ξ s t π_l nv S' := by
    intro s t π_l nv S' ℓ' β₀ β σ_0 σ w hpt hs ht hlen hrS hc
    obtain ⟨hout₀, hβh, -⟩ := hC _ _ _ hc
    have hout : Ω.OutsideCurFrame (π_l ++ S') :=
      le_trans (Env.curFrame_le_outOffset_m342 k Ω) hout₀
    have htr : ReorgEnd D Δ Ξ Ω t := (ShrEnvEnd.reorgEnd hbatch).trans hpt.toReorgEnd
    refine ⟨hs, ht, ?_, ℓ', β₀, β, σ_0, σ, w, hrS, .inr (.inl ((ReorgEnd.hidden_iff htr β₀).mpr hβh))⟩
    unfold Env.OutsideCurFrame at hout ⊢
    rw [hlen]
    exact hout
  /- the source of a step: outer frames frozen in the entry context, the entry's frame length -/
  /- the in-place moves (round m302A): a borrow below the moved node at an outer position is not
     visible — the moved node's dying initial lifetime would be frozen at a visible outer
     position (`outer_frozen`), hence live in the run context -/
  have hvisD : ∀ {s : Env}, ReorgEnd.Checked D Δ Ξ Ω_b s → ReorgEnd.Checked D Δ Ξ s Ω_f →
      ∀ {π : Path} {v : Value}
      {a₀ : Lifetime}, EnvRead s π v → a₀ ∈ v.initLfts → BC.LftDead Ξ (some a₀) →
      Ω.OutsideCurFrame π → ∀ P : PathElems, ¬ s.VisiblePath (π ++ P) := by
    intro s hpre hpost π v a₀ hr hai hd hout P hvp
    obtain ⟨x, root, hget, hva⟩ := hvp
    have hget' : s.bindings[π.pos]? = some (.named x, root) := hget
    have hva' : root.VisibleAlong (π.projs ++ P) := hva
    have htr_f : ReorgEnd D Δ Ξ Ω Ω_f :=
      (ShrEnvEnd.reorgEnd hbatch).trans (hpre.trans hpost).toReorgEnd
    have hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live := fun c hc =>
      hinvf.upWf.2 c ((ReorgEnd.upConstraints_eq htr_f).symm ▸ hc)
    have hOF := ReorgEnd.Checked.outerFramesFrozen_m223A hinv hgroup hup_live hbatch hpre
    obtain ⟨b, root', hb, hrd⟩ := EnvRead.iff_bindings.mp hr
    rw [hget'] at hb
    cases hb
    have hout' : s.OutsideCurFrame π := by
      unfold Env.OutsideCurFrame at hout ⊢
      rw [hpre.curFrameLen_m45, hbatch.curFrameLen_m45]
      exact hout
    have hmem : (BC.Binder.named x, root) ∈ s.outFrames.bindings :=
      Env.mem_outFrames_bindings_iff.mpr ⟨π.pos, hout', hget'⟩
    have ha : a₀ ∈ root.initLfts :=
      Read.initLfts_subset hrd (Value.VisibleAlong.of_append hva') hai
    have hfz := hOF x root hmem (Finset.mem_union_right _ ha)
    rw [Env.hctx_frozen] at hfz
    have hl : a₀ ∈ Ξ.live := by
      rcases Finset.mem_union.mp hfz with h | h
      · exact (Env.hctx_live_mem_iff _ Ω a₀).2 (.inl (hgroup.frozen_live h))
      · exact (Env.hctx_live_mem_iff _ Ω a₀).2
          (.inr (List.mem_toFinset.mp (Env.frz_subset_hidden Γ Ω h)))
    cases hd with
    | emptyDead h => cases h
    | dead h hn => cases h; exact hn hl
  /- a pinned borrow's content is not visible (round m302A) -/
  have hvisP : ∀ {s : Env} {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c : BC.Ty} {v_c : Value},
      EnvRead s π (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c) → ∀ S' : PathElems,
      ¬ s.VisiblePath (π ++ (PathElem.deref :: S')) := by
    intro s π ℓ α₀ β τ_p_0 τ_p τ_c v_c hr S' hvp
    obtain ⟨x, root, hget, hva⟩ := hvp
    have hget' : s.bindings[π.pos]? = some (.named x, root) := hget
    have hva' : root.VisibleAlong (π.projs ++ PathElem.deref :: S') := hva
    obtain ⟨b, root', hb, hrd⟩ := EnvRead.iff_bindings.mp hr
    rw [hget'] at hb
    cases hb
    exact Value.visibleAlong_append_read hva' hrd
  have hcyc : ∀ {v'_c : Value} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} (S_t : PathElems) (ℓ' : LoanId) (β₀ : Lifetime)
      (β' : Option Lifetime) (σ_0 σ : BC.Ty) (w : Value),
      Read (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v'_c) S_t
        (.mutBorrow ℓ' β₀ β' σ_0 σ w) →
      ∃ S, S_t = [PathElem.cycle] ++ S ∧ Read v'_c S (.mutBorrow ℓ' β₀ β' σ_0 σ w) := by
    intro v'_c ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c S_t ℓ' β₀ β' σ_0 σ w hrS
    cases S_t with
    | nil => cases Read.det hrS (.base rfl rfl)
    | cons e S =>
        obtain ⟨d, hd, hdS⟩ := Read.cons_iff.mp hrS
        cases e with
        | cycle =>
            simp only [Value.childAt, Option.some.injEq] at hd
            subst hd
            exact ⟨S, rfl, hdS⟩
        | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at hd
  have hcml : ∀ {vis_l : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α'_l : Option Lifetime}
      {τ_f : BC.Ty} {τs : List BC.Ty}, (Value.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs).NoMB := by
    intro vis_l ℓ Α_c α'_l τ_f τs S ℓ' β₀ β σ_0 σ w h
    cases S with
    | nil => cases Read.det h (.base rfl rfl)
    | cons e S =>
        obtain ⟨d, hd, -⟩ := Read.cons_iff.mp h
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd
  have hml : ∀ {vis_l : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α₀ α_l : Lifetime}
      {α'_l : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty},
      (α'_l = some α_l ∨ α'_l = none) → ∀ Α', BC.Subtype D Δ.toBC Ξ Α'
        (Value.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs).toBC
        (Value.mutLoan vis_l ℓ α₀ α_l τ_f τs).toBC := by
    intro vis_l ℓ Α_c α₀ α_l α'_l τ_f τs hsplit _
    cases vis_l with
    | false => exact .reflOld (by simp only [Value.toBC])
    | true =>
        simp only [Value.toBC]
        rcases hsplit with rfl | rfl
        · exact .mutLoan (α := some α_l) (β := some α_l) rfl rfl (.reflOld rfl) (.reflOld rfl)
        · exact .mutLoan (α := none) (β := some α_l) rfl rfl (.deadLe (.emptyDead rfl))
            (.reflOld rfl)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- MutableBorrow-Kill
    intro s Ω₁ t π_b π_l vis_l ℓ α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v_f Α_l hwf hΞ hR hO hrb hrl
      hdisj hα₀ hα' hw₁ hseq hw₂ hhid
    obtain ⟨hpre, hst, hpost⟩ := hR
    obtain ⟨hs, ht, hch, hlen⟩ := hfacts hpre hst hpost
    obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hrb
    refine hO.write2_giveBack (hvw := hwf.variantsWf)
      (hvn₁ := (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))) hK hch hrb hw₁ (fun _ => ?_)
      (fun e => by cases e with | _ => rfl) (fun _ _ _ _ _ _ h => by cases h)
      ((hw₁.read_disjoint hdisj).mpr hrl) hw₂
      (Value.giveBackLe_mutLoan_m226B hseq.toBC_latest (hα'.imp (·.2) (·.2))) ?_
    · simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe (hα₀.leDead hv.1)) (.reflOld rfl) (.reflOld rfl)
    · intro S ℓ' β₀ β σ_0 σ w hrS _ hc _
      exact hland ht hw₂.read_written hrS (hC _ _ _ hc).2.2
        (Call.Env.GBSliceH_m302A.mutBorrowKill_m44 Call.Env.giveBackFormsH_m302A hwf hΞ hrb hrl hdisj hα₀ hα'
          hw₁ hseq hw₂ hhid (hslice (hpre.trans hst) hs ht hlen hrS hc) hrS)
  · -- VirtualMutableLoan
    intro s t π_l α₀ α α' v v_f τ_f τs Α_l hwf hΞ hR hO hr hα₀ hα' hseq hw hhid
    obtain ⟨hpre, hst, hpost⟩ := hR
    obtain ⟨hs, ht, hch, hlen⟩ := hfacts hpre hst hpost
    refine hO.write_giveBack (hvw := hwf.variantsWf) hK hch hr hw
      (Value.giveBackLe_virtualMutLoan_m44 hseq.toBC_latest (hα'.imp (·.2) (·.2))) ?_
    intro S ℓ' β₀ β σ_0 σ w hrS _ hc _
    exact hland ht hw.read_written hrS (hC _ _ _ hc).2.2
      (Call.Env.GBSliceH_m302A.virtualMutLoan_m44 Call.Env.giveBackFormsH_m302A hr hα₀ hα' hseq hw hhid
        (hslice (hpre.trans hst) hs ht hlen hrS hc) hrS)
  · -- MutableBorrow-Cyclic (m229B: the members move from `deref` to `cycle`)
    intro s t π_b π_l vis_l ℓ Α_c α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v'_c hwf hΞ hR hO hrb hrl
      hα₀ hα' hwc hw
    obtain ⟨hpre, hst, hpost⟩ := hR
    obtain ⟨-, -, hch, -⟩ := hfacts hpre hst hpost
    obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hrb
    have hri : Read v_c π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) := hrb.child_read rfl hrl
    have hsubl := hml (vis_l := vis_l) (ℓ := ℓ) (Α_c := Α_c) (α₀ := α₀) (τ_f := τ_f) (τs := τs)
      (hα'.imp (·.2) (·.2))
    have hle := hwc.subtype_back_le hri hsubl ((hwf.variantsWf _ _ hrb).child (e := .deref) rfl)
    refine hO.write_move_m229B (hvw := hwf.variantsWf) hK hch hrb (e_s := .deref) rfl (fun _ _ _ _ _ _ _ _ h => by cases h)
      hw (fun _ => ?_) (Q := [.cycle]) (Read.cons_iff.mpr ⟨v'_c, rfl, .base rfl rfl⟩) hcyc
      hri hwc hcml (fun e => by cases e with | _ => rfl) (fun _ _ _ _ _ _ _ _ h => by cases h)
      hsubl (fun S' _ _ _ _ _ _ _ hc => hvisD hpre (hst.trans hpost) hrb (by simp [Value.initLfts]) hα₀
        (le_trans (Env.curFrame_le_outOffset_m342 k Ω) (hC _ _ _ hc).1) (.deref :: S'))
      (fun S' _ _ h => hCpos (π_b ++ ([.cycle] ++ S')) (π_b ++ .deref :: S') _ _ rfl h)
    simp only [Value.toBC]
    exact .mutBorrow rfl rfl (.deadLe (hα₀.leDead hv.1)) (.reflOld rfl) (hle _)
  · -- PinnedMutableBorrow-Kill
    intro s Ω₁ t π_b π_l vis_l ℓ α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v_f Α_l hwf hΞ hR hO hrb
      hrl hdisj hα₀ hα' hw₁ hseq hw₂ hhid
    obtain ⟨hpre, hst, hpost⟩ := hR
    obtain ⟨hs, ht, hch, hlen⟩ := hfacts hpre hst hpost
    obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hrb
    refine hO.write2_giveBack (hvw := hwf.variantsWf)
      (hvn₁ := (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))) hK hch hrb hw₁ (fun _ => ?_)
      (fun e => by cases e with | _ => rfl) (fun _ _ _ _ _ _ h => by cases h)
      ((hw₁.read_disjoint hdisj).mpr hrl) hw₂
      (Value.giveBackLe_mutLoan_m226B hseq.toBC_latest (hα'.imp (·.2) (·.2))) ?_
    · simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hv.2.2.2.2.2.2) (.reflOld rfl) (.reflOld rfl)
    · intro S ℓ' β₀ β' σ_0 σ w hrS _ hc _
      exact hland ht hw₂.read_written hrS (hC _ _ _ hc).2.2
        (Call.Env.GBSliceH_m302A.pinnedMutBorrowKill_m44 Call.Env.giveBackFormsH_m302A hwf hΞ hrb hrl hdisj hα₀
          hα' hw₁ hseq hw₂ hhid (hslice (hpre.trans hst) hs ht hlen hrS hc) hrS)
  · -- PinnedMutableBorrow-Cyclic (m229B: as MutableBorrow-Cyclic)
    intro s t π_b π_l vis_l ℓ Α_c α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v'_c hwf hΞ hR hO hrb
      hrl hα₀ hα' hwc hw
    obtain ⟨hpre, hst, hpost⟩ := hR
    obtain ⟨-, -, hch, -⟩ := hfacts hpre hst hpost
    obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hrb
    have hri : Read v_c π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) := hrb.child_read rfl hrl
    refine hO.write_move_m229B (hvw := hwf.variantsWf) hK hch hrb (e_s := .deref) rfl (fun _ _ _ _ _ _ _ _ h => by cases h)
      hw (fun _ => ?_) (Q := [.cycle]) (Read.cons_iff.mpr ⟨v'_c, rfl, .base rfl rfl⟩) hcyc
      hri hwc hcml (fun e => by cases e with | _ => rfl) (fun _ _ _ _ _ _ _ _ h => by cases h)
      (hml (Α_c := Α_c) (hα'.imp (·.2) (·.2)))
      (fun S' _ _ _ _ _ _ _ _ => hvisP hrb S')
      (fun S' _ _ h => hCpos (π_b ++ ([.cycle] ++ S')) (π_b ++ .deref :: S') _ _ rfl h)
    simp only [Value.toBC]
    exact .mutBorrow rfl rfl (.deadLe hv.2.2.2.2.2.2) (.reflOld rfl) (.reflOld rfl)
  · -- CyclicMutableBorrow (m229B: the give-back twin `Env.GBSliceM44.cyclicMutBorrow_m218I`)
    intro s Ω₁ t π_b π_l vis_l ℓ Α_c α_l β τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c v_f Α_l hwf hΞ hR hO
      hrb hrl hdisj hw₁ hseq hw₂
    obtain ⟨hpre, hst, hpost⟩ := hR
    obtain ⟨hs, ht, hch, hlen⟩ := hfacts hpre hst hpost
    obtain ⟨Α, hv⟩ := hwf.readValue_hctx hrb
    rw [hΞ] at hv
    have hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden :=
      Call.Env.hidden_two_writes_m218I hrb hw₁ ((hw₁.read_disjoint hdisj).mpr hrl) hw₂ (by
        cases vis_l with | false | true => simp [Value.hidden, hseq.hidden_eq])
    refine hO.write2_giveBack (hvw := hwf.variantsWf)
      (hvn₁ := (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl))) hK hch hrb hw₁ (fun _ => ?_)
      (fun e => by cases e with | _ => rfl) (fun _ _ _ _ _ _ h => by cases h)
      ((hw₁.read_disjoint hdisj).mpr hrl) hw₂
      (Value.giveBack_cyclicMutLoan_le hseq.toBC_latest) ?_
    · simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe (And.left (And.right hv))) (.reflOld rfl) (.reflOld rfl)
    · intro S ℓ' β₀ β' σ_0 σ w hrS _ hc _
      exact hland ht hw₂.read_written hrS (hC _ _ _ hc).2.2
        (Call.Env.GBSliceH_m302A.cyclicMutBorrow_m218I Call.Env.giveBackFormsH_m302A hwf hΞ hrb hrl hdisj
          hw₁ hseq hw₂ hhid (hslice (hpre.trans hst) hs ht hlen hrS hc) hrS)
  · -- ReservedBorrow-Activate (m229B: the twin `Env.GBSliceM44.resBorrowActivate_m218I`)
    intro s Ω₁ t π_l π_b res_l res_b vis ℓ α₀ α_b β₀ α_l β_b β_l τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b
      τ_s_l τ_s_b v_c v_p Α_b nl hwf hΞ hR hO hrl hrb hα₀ hdisj hseq hno hnlw heq hnlH hnlh hw₁ hw₂
    obtain ⟨hpre, hst, hpost⟩ := hR
    obtain ⟨hs, ht, hch, hlen⟩ := hfacts hpre hst hpost
    have hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden :=
      Call.Env.hidden_two_writes_m218I hrl hw₁ ((hw₁.read_disjoint hdisj).mpr hrb) hw₂ (by
        cases res_b with
        | false | true => simp [Value.hidden, hseq.hidden_eq, hnlh])
    refine hO.write2_giveBackNoMB_m229B (hvw := hwf.variantsWf)
      (hvn₁ := hnlw) hK hch hrl hw₁ (fun _ => .reflOld heq) hno
      ((hw₁.read_disjoint hdisj).mpr hrb) hw₂
      (fun _ => .reflOld (Value.resActivate_borrow hseq.toBC_latest)) ?_
    intro S ℓ' β₀' β' σ_0 σ w hrS _ hc _
    exact hland ht hw₂.read_written hrS (hC _ _ _ hc).2.2
      (Call.Env.GBSliceH_m302A.resBorrowActivate_m218I Call.Env.giveBackFormsH_m302A hΞ hrl hrb hα₀ hdisj
        hseq heq hnlw hnlH hw₁ hw₂ hhid (hslice (hpre.trans hst) hs ht hlen hrS hc) hrS)
  · -- ReservedBorrow-Cyclic (m229B: the members move from `loan` to below the new wrappers)
    intro s t π_l nv hwf _ hR hO hex hw
    obtain ⟨res_l, vis, ℓ, α₀, β₀, α_l, β_l, τ_p_l, τ_f_l, τ_s_l, v_c, hrl, hd₀, hbc,
      Q, Pi_b, old, nb, v'_c, hro, hleaf, hnf, hwc, hno, hnbc, hQ, hm⟩ := hex
    obtain ⟨hpre, hst, hpost⟩ := hR
    obtain ⟨-, -, hch, -⟩ := hfacts hpre hst hpost
    exact hO.write_move_m229B (hvw := hwf.variantsWf) hK hch hrl (e_s := .loan) rfl (fun _ _ _ _ _ _ _ _ h => by cases h)
      hw (fun _ => .reflOld hbc) hQ hm hro hwc hno hleaf hnf (fun _ => .reflOld hnbc)
      (fun S' _ _ _ _ _ _ _ hc => hvisD hpre (hst.trans hpost) hrl (by simp [Value.initLfts]) hd₀
        (le_trans (Env.curFrame_le_outOffset_m342 k Ω) (hC _ _ _ hc).1) (.loan :: S'))
      (fun S' _ _ h => hCpos (π_l ++ (Q ++ S')) (π_l ++ .loan :: S') _ _ rfl h)
  · -- CyclicReservedBorrow (m229B: the twin `Env.GBSliceM44.cyclicResBorrow_m218I`)
    intro s Ω₁ t π_l π_b vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c v_p Α_b hwf hΞ hR hO
      hrl hrb hdisj hseq hw₁ hw₂
    obtain ⟨hpre, hst, hpost⟩ := hR
    obtain ⟨hs, ht, hch, hlen⟩ := hfacts hpre hst hpost
    have hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden :=
      Call.Env.hidden_two_writes_m218I hrl hw₁ ((hw₁.read_disjoint hdisj).mpr hrb) hw₂ (by
        simp [Value.hidden, hseq.hidden_eq])
    refine hO.write2_giveBack (hvw := hwf.variantsWf)
      (hvn₁ := Value.VariantsWf.mutLoan) hK hch hrl hw₁ (fun _ => ?_)
      (fun e => by cases e with | _ => rfl) (fun _ _ _ _ _ _ h => by cases h)
      ((hw₁.read_disjoint hdisj).mpr hrb) hw₂
      (fun _ => .reflOld (Value.cyclicResBorrow_mutBorrow hseq.toBC_latest)) ?_
    · cases vis with
      | false | true =>
          simp only [Value.toBC]
          exact .reflOld rfl
    · intro S ℓ' β₀' β' σ_0 σ w hrS _ hc _
      exact hland ht hw₂.read_written hrS (hC _ _ _ hc).2.2
        (Call.Env.GBSliceH_m302A.cyclicResBorrow_m218I Call.Env.giveBackFormsH_m302A hrl hrb hdisj hseq hw₁
          hw₂ hhid (hslice (hpre.trans hst) hs ht hlen hrS hc) hrS)
  · -- CyclicReservedBorrow-MutReturn
    intro s t π_l vis ℓ Α_c β₀ β_l τ_f τs v_c v_p v_f Α_l hwf hΞ hR hO hrl hβ₀ hseq hw hhid
    obtain ⟨hpre, hst, hpost⟩ := hR
    obtain ⟨hs, ht, hch, hlen⟩ := hfacts hpre hst hpost
    refine hO.write_giveBack (hvw := hwf.variantsWf) hK hch hrl hw
      (Value.giveBackLe_mutReturn_m44 hseq.toBC_latest (BC.LftLe.endLft_left _)) ?_
    intro S ℓ' β₀' β σ_0 σ w hrS _ hc _
    exact hland ht hw.read_written hrS (hC _ _ _ hc).2.2
      (Call.Env.GBSliceH_m302A.cyclicResBorrowMutReturn_m44 Call.Env.giveBackFormsH_m302A hrl hβ₀ hseq hw hhid
        (hslice (hpre.trans hst) hs ht hlen hrS hc) hrS)
/-- **R1: the gated reach-tracked forms across phase 1 of an End** (the batch of hard shared
    borrows and the checked run; round m302A): from the forms at the End's entry in a context
    weaker than the run context (`hΘ`, e.g. `Env.hctx Γ Ω`), the forms at the run's last state in
    the run context `Env.hctx (Γ.kill Α) Ω` (`= Env.hctx (Γ.kill Α) Ω_f`), the subjects `S` hidden
    at the entry and the selector set `H` fixed. `Env.KillFormsAtH_m226B` at the class
    `ReorgEnd.RClass_m302A Ω S` and the contexts `ReorgEnd.rK_m302A`: entry by `hΘ`, the batch by
    `Env.KillFormsAtH_m226B.shrEnvEnd`, the run by `Env.KillFormsAtH_m226B.trace` with the moving
    rules `ReorgEnd.rMoving_m302A` (MutableBorrow-Keep vacuous: its borrow has view `∅`); the
    current frame's length is kept by the run. No row. -/
theorem ReorgEnd.rFormsG_runExit_m302A {k : Nat} {S H : Finset Lifetime} {Θ : BC.LftCtx}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f) (hSh : ∀ x ∈ S, x ∈ Ω.hidden)
    (hΘ : BC.Ctx.Le Θ (Env.hctx (Γ.kill Alpha) Ω))
    (hoff : Call.Env.outOffset (k + 1) Ω_f = Call.Env.outOffset (k + 1) Ω)
    (h : Env.RFormsG_m297A D Δ k S H Θ Ω) :
    Env.RFormsG_m297A D Δ k S H (Env.hctx (Γ.kill Alpha) Ω_f) Ω_f := by
  classical
  set Ξ := Env.hctx (Γ.kill Alpha) Ω with hΞ
  have htr : ReorgEnd D Δ Ξ Ω Ω_f :=
    (ShrEnvEnd.reorgEnd (D := D) (Δ := Δ) hbatch).trans hsteps.toReorgEnd
  have hctxf : Env.hctx (Γ.kill Alpha) Ω_f = Ξ := ReorgEnd.hctx_eq (D := D) (Δ := Δ) htr
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live := fun c hc =>
    hinvf.upWf.2 c ((ReorgEnd.upConstraints_eq htr).symm ▸ hc)
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) Ξ :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1) (fun c hc _ => hup_live c hc)
  have hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe Ξ α (some α₀) := by
    intro ρ ℓ α₀ τ₀ α τ hr
    obtain ⟨Α, hv⟩ := hwf.toWellFormed.readValue_hctx hr
    exact hle.lftLe hv.1
  refine ⟨?_, ?_⟩
  · have hK₁ : ∀ (α₀ : Lifetime) (α : Option Lifetime), BC.Ctx.Le Ξ (Ξ.killOpt (some α₀)) :=
      fun α₀ _ => BC.Ctx.Le.kill_self Ξ (some α₀)
    have hentry₁ : Env.KillFormsAtH_m226B D Δ (fun α₀ _ => Ξ.killOpt (some α₀))
        (ReorgEnd.RClass_m302A Ω k S) Ω := by
      intro π ℓ α₀ α τ_p_0 τ_p w hr hnv hc hfc
      obtain ⟨hout, hS, hα⟩ := hc
      obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp hα
      exact HasType.mono (hΘ.kill _) (h.1 π ℓ α₀ a τ_p_0 τ_p w hr hnv hout hS hfc)
    have hb₁ := hentry₁.shrEnvEnd hbatch hwf.toWellFormed.variantsWf hK₁ hsb
    have hrun₁ := Env.KillFormsAtH_m226B.trace hK₁
      (fun _ _ _ _ _ _ _ _ _ hc => absurd rfl hc.2.2)
      (ReorgEnd.rMoving_m302A (k := k) hinv hbatch hinvf hK₁
        (fun _ _ _ hc => ⟨hc.1, hSh _ hc.2.1, hc.2.2⟩)
        (fun _ _ _ _ hp hc => ⟨hp ▸ hc.1, hc.2⟩)
        (fun _ _ _ _ hvl hk => HasType.kill_le hk hvl))
      hsteps (fun hx hxy hyu => ⟨hx, hxy, hyu⟩) hb₁
    intro π ℓ α₀ a τ_p_0 τ_p w hr hnv hout hS hfc
    have hout' : Call.Env.outOffset (k + 1) Ω ≤ π.pos := by rwa [hoff] at hout
    rw [hctxf]
    exact hrun₁ π ℓ α₀ (some a) τ_p_0 τ_p w hr hnv ⟨hout', hS, Option.some_ne_none a⟩ hfc
  · let C₂ : Env → Path → Lifetime → Option Lifetime → Prop :=
      fun _ π _ α => Call.Env.outOffset (k + 1) Ω ≤ π.pos ∧ ∃ a, α = some a ∧ a ∈ S
    let G₂ : Env → Prop := fun x => ReorgEnd.Checked D Δ Ξ Ω_b x
    have hF : ∀ {x : Env}, ReorgEnd.Checked D Δ Ξ Ω_b x →
        ReorgEnd.Checked D Δ Ξ x Ω_f → Env.StateFactsM21 D Δ Ξ x ∧ G₂ x := fun h₀ hx =>
      ⟨ReorgEnd.Checked.stateFactsM44 hinv hbatch h₀ hx hinvf, h₀⟩
    have hslice₂ : ∀ {s t : Env} {π_l : Path} {nv : Value} {S' : PathElems} {ℓ' : LoanId}
        {β₀ : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value},
        Env.StateFactsM21 D Δ Ξ s →
        Read nv S' (.mutBorrow ℓ' β₀ β σ_0 σ w) →
        Env.AndStateNfrM21 D Δ Ξ C₂ (fun x => Env.StateFactsM21 D Δ Ξ x ∧ G₂ x)
          t (π_l ++ S') β₀ β →
        Call.Env.GBSliceH_m302A D Δ Ξ s t π_l nv S' := by
      intro s t π_l nv S' ℓ' β₀ β σ_0 σ w hs hrS hc
      obtain ⟨⟨hout₀, a, rfl, haS⟩, ⟨ht, hchk⟩, -⟩ := hc
      have htr_t : ReorgEnd D Δ Ξ Ω t := (ShrEnvEnd.reorgEnd hbatch).trans hchk.toReorgEnd
      have hlen : t.curFrame.bindings.length = Ω.curFrame.bindings.length := by
        rw [hchk.curFrameLen_m45, hbatch.curFrameLen_m45]
      have hout : t.OutsideCurFrame (π_l ++ S') := by
        unfold Env.OutsideCurFrame
        rw [hlen]
        exact le_trans (Env.curFrame_le_outOffset_m342 k Ω) hout₀
      have hah : a ∈ t.hidden := (ReorgEnd.hidden_iff htr_t a).mpr (hSh a haS)
      exact ⟨hs, ht, hout, ℓ', β₀, some a, σ_0, σ, w, hrS, .inr (.inr ⟨a, rfl, hah⟩)⟩
    have htrans₂ : ∀ {s t : Env} {ρ_s ρ_t : Path},
        (Env.StateFactsM21 D Δ Ξ s ∧ G₂ s) → ρ_s.pos = ρ_t.pos →
        ∀ {ℓ' : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value},
        EnvRead s ρ_s (.mutBorrow ℓ' β₀ β σ_0 σ w) →
        Env.AndStateNfrM21 D Δ Ξ C₂ (fun x => Env.StateFactsM21 D Δ Ξ x ∧ G₂ x) t ρ_t β₀ β →
        ¬ (((¬ s.VisiblePath ρ_s ∨ False) ∧
          Env.AndStateNfrM21 D Δ Ξ C₂ (fun x => Env.StateFactsM21 D Δ Ξ x ∧ G₂ x) s ρ_s β₀ β) ∨
          Env.FoldSealAtM18 D s ρ_s) →
        HasType D Δ (Ξ.killOpt β) ∅ w σ := by
      intro s t ρ_s ρ_t ⟨hs, hchks⟩ hpos ℓ' β₀ β σ_0 σ w hr hC hn
      by_cases hfr : Env.FormedAtM21 D Δ Ξ s ρ_s
      · exact hs.formedKill_m21 hfr hr
      · exfalso
        obtain ⟨⟨hout₀, a, rfl, haS⟩, -, -⟩ := hC
        have hCs : Env.AndStateNfrM21 D Δ Ξ C₂ (fun x => Env.StateFactsM21 D Δ Ξ x ∧ G₂ x)
            s ρ_s β₀ (some a) :=
          ⟨⟨hpos ▸ hout₀, a, rfl, haS⟩, ⟨hs, hchks⟩, hfr⟩
        have hvis : s.VisiblePath ρ_s := by
          by_contra hnv
          exact hn (.inl ⟨.inl hnv, hCs⟩)
        obtain ⟨x, root, hget, hva⟩ := hvis
        obtain ⟨b, root', hb, hrd⟩ := EnvRead.iff_bindings.mp hr
        rw [hget] at hb
        cases hb
        obtain ⟨_, _, _, ⟨_, _, _, _, hri⟩, _⟩ := hs
        have htr_s : ReorgEnd D Δ Ξ Ω s := (ShrEnvEnd.reorgEnd hbatch).trans hchks.toReorgEnd
        have ha_mem : a ∈ root.toBC.lifetimes :=
          Read.toBC_lifetimes_subset hrd hva (by simp [Value.toBC, BC.Ty.lifetimes])
        have hah : a ∈ s.hidden := (ReorgEnd.hidden_iff htr_s a).mpr (hSh a haS)
        have hin : a ∈ s.hidden.toFinset ∩ root.toBC.lifetimes :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hah, ha_mem⟩
        rw [hri.hiddenWf.2.2.1 x root (List.mem_of_getElem? hget)] at hin
        exact Finset.notMem_empty a hin
    have hrest₂ : Env.ClassKillFormsMovingRest D Δ Ξ (fun _ => False)
        (Env.AndStateNfrM21 D Δ Ξ C₂ (fun x => Env.StateFactsM21 D Δ Ξ x ∧ G₂ x))
        (fun s => (ReorgEnd.KSReach D Δ Γ Alpha Ω s ∧ Env.OuterFramesFrozen (Env.hctx Γ Ω) s) ∧
          Env.PhaseSrcM6 D Δ Ξ s ∧ (Env.StateFactsM21 D Δ Ξ s ∧ G₂ s)) := by
      refine { mutBorrowKill := ?_, virtualMutLoan := ?_, mutBorrowCyclic := ?_,
               pinnedMutBorrowKill := ?_, pinnedMutBorrowCyclic := ?_, cyclicMutBorrow := ?_,
               resBorrowActivate := ?_, resBorrowCyclic := ?_, cyclicResBorrow := ?_,
               cyclicResBorrowMutReturn := ?_ }
      · intro s Ω₁ t π_b π_l vis_l ℓ α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v_f Α_l hwf hΞ hR _ hrb
          hrl hdisj hα₀ hα' hw₁ hseq hw₂ S_t ℓ' β₀ β σ_0 σ w' _ hr _ hc _
        have hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden :=
          Call.Env.hidden_two_writes_m218I hrb hw₁ ((hw₁.read_disjoint hdisj).mpr hrl) hw₂ (by
            cases vis_l with | false | true => simp [Value.hidden, hseq.hidden_eq])
        exact Call.Env.GBSliceH_m302A.mutBorrowKill_m44 Call.Env.giveBackFormsH_m302A hwf hΞ hrb hrl
          hdisj hα₀ hα' hw₁ hseq hw₂ hhid (hslice₂ hR.2.2.1 hr hc) hr
      · intro s t π_l α₀ α α' v v_f τ_f τs Α_l _ _ hR _ hrl hα₀ hα' hseq hw S_t ℓ' β₀ β σ_0 σ w'
          _ hr _ hc _
        have hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden := fun a ha => by
          rw [hw.hidden_mem_iff_of_eq hrl (by simp [Value.hidden, hseq.hidden_eq])]
          exact ha
        exact Call.Env.GBSliceH_m302A.virtualMutLoan_m44 Call.Env.giveBackFormsH_m302A hrl hα₀ hα'
          hseq hw hhid (hslice₂ hR.2.2.1 hr hc) hr
      · intro s t π_b π_l vis_l ℓ Α_c α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v'_c _ _ hR _ hrb _ _ _ _
          _ S ℓ' β₀ β σ_0 σ w hrS hC hn
        exact htrans₂ (ρ_s := π_b ++ .deref :: S) (ρ_t := π_b ++ .cycle :: S) hR.2.2 rfl
          (hrb.append (Read.cons_iff.mpr ⟨v_c, rfl, hrS⟩)) hC hn
      · intro s Ω₁ t π_b π_l vis_l ℓ α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v_f Α_l hwf hΞ hR _ hrb
          hrl hdisj hα₀ hα' hw₁ hseq hw₂ S_t ℓ' β₀ β' σ_0 σ w' _ hr _ hc _
        have hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden :=
          Call.Env.hidden_two_writes_m218I hrb hw₁ ((hw₁.read_disjoint hdisj).mpr hrl) hw₂ (by
            cases vis_l with | false | true => simp [Value.hidden, hseq.hidden_eq])
        exact Call.Env.GBSliceH_m302A.pinnedMutBorrowKill_m44 Call.Env.giveBackFormsH_m302A hwf hΞ
          hrb hrl hdisj hα₀ hα' hw₁ hseq hw₂ hhid (hslice₂ hR.2.2.1 hr hc) hr
      · intro s t π_b π_l vis_l ℓ Α_c α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v'_c _ _ hR _ hrb _ _
          _ _ _ S ℓ' β₀ β' σ_0 σ w hrS hC hn
        exact htrans₂ (ρ_s := π_b ++ .deref :: S) (ρ_t := π_b ++ .cycle :: S) hR.2.2 rfl
          (hrb.append (Read.cons_iff.mpr ⟨v_c, rfl, hrS⟩)) hC hn
      · intro s Ω₁ t π_b π_l vis_l ℓ Α_c α_l β τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c v_f Α_l hwf hΞ hR _
          hrb hrl hdisj hw₁ hseq hw₂ S_t ℓ' β₀ β' σ_0 σ w' _ hr _ hc _
        have hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden :=
          Call.Env.hidden_two_writes_m218I hrb hw₁ ((hw₁.read_disjoint hdisj).mpr hrl) hw₂ (by
            cases vis_l with | false | true => simp [Value.hidden, hseq.hidden_eq])
        exact Call.Env.GBSliceH_m302A.cyclicMutBorrow_m218I Call.Env.giveBackFormsH_m302A hwf hΞ
          hrb hrl hdisj hw₁ hseq hw₂ hhid (hslice₂ hR.2.2.1 hr hc) hr
      · intro s Ω₁ t π_l π_b res_l res_b vis ℓ α₀ α_b β₀ α_l β_b β_l τ_p_l τ_f_l τ_p_b τ_f_b_0
          τ_f_b τ_s_l τ_s_b v_c v_p Α_b nl _ hΞ hR _ hrl hrb hα₀ hdisj hseq _ hnlw heq hnlH hnlh
          hw₁ hw₂ S_t ℓ' β₀' β' σ_0 σ w' _ hr _ hc _
        have hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden :=
          Call.Env.hidden_two_writes_m218I hrl hw₁ ((hw₁.read_disjoint hdisj).mpr hrb) hw₂ (by
            cases res_b with | false | true => simp [Value.hidden, hseq.hidden_eq, hnlh])
        exact Call.Env.GBSliceH_m302A.resBorrowActivate_m218I Call.Env.giveBackFormsH_m302A hΞ hrl
          hrb hα₀ hdisj hseq heq hnlw hnlH hw₁ hw₂ hhid (hslice₂ hR.2.2.1 hr hc) hr
      · intro s t π_l nv _ _ hR _ _ _ oldL v_c hro hch S_t S ℓ' β₀ β σ_0 σ w hrS hQ hC hn
        obtain ⟨Q, _, _, _, _, rfl, -⟩ := hQ
        exact htrans₂ (ρ_s := π_l ++ .loan :: S) (ρ_t := π_l ++ (Q ++ S)) hR.2.2 rfl
          (hro.append (Read.cons_iff.mpr ⟨v_c, hch, hrS⟩)) hC hn
      · intro s Ω₁ t π_l π_b vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c v_p Α_b _ _ hR _ hrl
          hrb hdisj hseq hw₁ hw₂ S_t ℓ' β₀' β' σ_0 σ w' _ hr _ hc _
        have hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden :=
          Call.Env.hidden_two_writes_m218I hrl hw₁ ((hw₁.read_disjoint hdisj).mpr hrb) hw₂ (by
            simp [Value.hidden, hseq.hidden_eq])
        exact Call.Env.GBSliceH_m302A.cyclicResBorrow_m218I Call.Env.giveBackFormsH_m302A hrl hrb
          hdisj hseq hw₁ hw₂ hhid (hslice₂ hR.2.2.1 hr hc) hr
      · intro s t π_l vis ℓ Α_c β₀ β_l τ_f τs v_c v_p v_f Α_l _ _ hR _ hrl hβ₀ hseq hw S_t ℓ' β₀'
          β σ_0 σ w' _ hr _ hc _
        have hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden := fun a ha =>
          (ReorgEnd.hidden_iff ((ShrEnvEnd.reorgEnd hbatch).trans hc.2.1.2.toReorgEnd) a).mpr
            ((ReorgEnd.hidden_iff ((ShrEnvEnd.reorgEnd hbatch).trans hR.2.2.2.toReorgEnd) a).mp ha)
        exact Call.Env.GBSliceH_m302A.cyclicResBorrowMutReturn_m44 Call.Env.giveBackFormsH_m302A
          hrl hβ₀ hseq hw hhid (hslice₂ hR.2.2.1 hr hc) hr
    have hentry₂ : Env.ClassKillForms D Δ Ξ C₂ Ω := by
      intro π ℓ α₀ α τ_p_0 τ_p w hr hnv hc
      obtain ⟨hout, a, rfl, haS⟩ := hc
      exact HasType.mono (hΘ.kill _) (h.2 π ℓ α₀ a τ_p_0 τ_p w hr (hnv.resolve_right id) hout haS)
    have hrun₂ := ReorgEnd.startClassFormsRestSF_run_m371A hinv hinvf.group hup_live hbatch hsteps
      hF (fun _ _ => Env.ClassBackM231.of_ungated fun _ _ _ hc => hc)
      (fun _ _ _ _ _ _ _ hc => by obtain ⟨-, a, ha, -⟩ := hc; cases ha)
      hentry₂ Env.slotForms_m44 hrest₂
    intro π ℓ α₀ a τ_p_0 τ_p w hr hnv hout haS
    have hout' : Call.Env.outOffset (k + 1) Ω ≤ π.pos := by rwa [hoff] at hout
    rw [hctxf]
    exact hrun₂ π ℓ α₀ (some a) τ_p_0 τ_p w hr (.inl hnv) ⟨hout', a, rfl, haS⟩

end RRun302

end BorrowCheck.LLBCA

end
