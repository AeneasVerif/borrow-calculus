module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedFree312
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MembersRun229
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MembersUnexposed
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Finish

/-!
# The tracked-free fact across the End's runtime cleanup, metadata End and dead-hidden cleanup
(round m312A, `reports/bc3-wA-m312.md`)

The twins of P3-N's End transports (`Call/Frame/MembersRun229.lean`,
`Env.TrackedUnexposed.giveBackC_m210C`) for `Env.TrackedFree_m312A`, so that the fact holds at the
start of the post-phase walk when it holds at the End's entry:
* writes: `.envWrite_m312A` (a node naming nothing at an exposed position), `.envWrite_leaf_m312A`,
  `.envWrite_same_m312A` (a same-children rewrite naming no more), `.slotWrite_m312A` (a given-back
  value at a slot landed chain-free; the arrival is landed, `Value.LandedFreeD.arrival_tuD`, with
  the former row `Env.P3DTransportOpen.outerSlotRobust` (deleted, round m430A) at a live reservation, exactly as P3-N's
  `Env.TrackedUnexposed.slotWrite`);
* `.giveBackC_m312A`, `DirectReorgEnd.trackedFree_m312A`, `ReorgEnd.Checked.trackedFree_m312A`,
  `.shrEnvEnd_m312A`, **`.endRun_m312A`** (the End's runtime cleanup);
* **`.endLifetimes_m312A`** (the metadata End names no new lifetime) and
  **`.dropDeadHidden_m312A`** (the removal of shared loan nodes);
* **`.walkStart_m312A`**: the three composed, from the End's entry to the walk's start.

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open private BC.Ty.EndLifetimes.lifetimes_subset from BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Finish

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-! ### Nodes naming nothing at an exposed position -/

/-- A node with no folded spine below it and naming nothing. -/
theorem Value.BuryingLeaf_m312A.of_noSpine_m312A {x : Value}
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hxN : ∀ a, ¬ x.SpineNames_m312A a) :
    x.BuryingLeaf_m312A :=
  ⟨fun X v a hr hn hsp => by
    cases X with
    | nil =>
        obtain rfl := Read.det hr (.base rfl rfl)
        exact absurd hn (hxN a)
    | cons e Y => exact absurd hsp (hxS e Y),
   Value.not_holds_of_noSpine_m284A hxS⟩

/-- An activated reserved loan: below it a folded spine enters its content. -/
theorem Value.buryingLeaf_arl_m312A {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty} {c : Value} :
    (Value.activatedResLoan α τ_p τ_c β τ_f c).BuryingLeaf_m312A := by
  refine ⟨fun X v a hr hn hsp => ?_, by simp [Value.HoldsLiveRes]⟩
  cases X with
  | nil =>
      obtain rfl := Read.det hr (.base rfl rfl)
      simp [Value.SpineNames_m312A] at hn
  | cons e X =>
      cases e with
      | loan => exact ⟨[], X, _, rfl, .base rfl rfl, .inr ⟨α, τ_p, τ_c, β, τ_f, c, rfl⟩⟩
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong] at hsp

/-- An activated reserved borrow: below it a folded spine enters its content. -/
theorem Value.buryingLeaf_arb_m312A {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {c : Value} :
    (Value.activatedResBorrow α τ_p β τ_f c).BuryingLeaf_m312A := by
  refine ⟨fun X v a hr hn hsp => ?_, by simp [Value.HoldsLiveRes]⟩
  cases X with
  | nil =>
      obtain rfl := Read.det hr (.base rfl rfl)
      simp [Value.SpineNames_m312A] at hn
  | cons e X =>
      cases e with
      | loan => exact ⟨[], X, _, rfl, .base rfl rfl, .inl ⟨α, τ_p, β, τ_f, c, rfl⟩⟩
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong] at hsp

/-- A fake loan over a node naming nothing at an exposed position. -/
theorem Value.BuryingLeaf_m312A.fakeMutLoan_m312A {γ : Option Lifetime} {y : Value}
    (h : y.BuryingLeaf_m312A) : (Value.fakeMutLoan γ y).BuryingLeaf_m312A := by
  obtain ⟨hy, hyH⟩ := h
  refine ⟨fun X v a hr hn hsp => ?_, by simpa [Value.HoldsLiveRes] using hyH⟩
  cases X with
  | nil =>
      obtain rfl := Read.det hr (.base rfl rfl)
      simp [Value.SpineNames_m312A] at hn
  | cons e X =>
      cases e with
      | loan =>
          have hr' : Read y X v := by
            obtain ⟨c', hc, hrc⟩ := Read.cons_iff.mp hr
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact hrc
          have hsp' : y.FoldedSpineAlong X := by simpa [Value.FoldedSpineAlong] using hsp
          exact (hy X v a hr' hn hsp').under_m312A
            (Read.cons_iff.mpr ⟨y, by simp [Value.childAt], .base rfl rfl⟩)
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong] at hsp

/-- A conditional choice between two nodes naming nothing at an exposed position. -/
theorem Value.BuryingLeaf_m312A.ite_m312A {c : Prop} [Decidable c] {x y : Value}
    (hx : x.BuryingLeaf_m312A) (hy : y.BuryingLeaf_m312A) :
    (if c then x else y).BuryingLeaf_m312A := by
  by_cases hc : c
  · rw [if_pos hc]
    exact hx
  · rw [if_neg hc]
    exact hy

/-- A node naming a lifetime is no link. -/
theorem Value.not_isLink_of_spineNames_m312A {v : Value} {a : Lifetime}
    (h : v.SpineNames_m312A a) : ¬ v.IsLink_m288I := by
  cases v with
  | shrLoan | fakeMutLoan | ifThenElse => simp [Value.SpineNames_m312A] at h
  | _ => exact fun hl => by simp [Value.IsLink_m288I] at hl

/-! ### Environment writes -/

/-- **The fact across the write of a node naming nothing at an exposed position.** -/
theorem Env.TrackedFree_m312A.envWrite_m312A {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π : Path} {x : Value} (h : Env.TrackedFree_m312A D L Φ Ω) (hw : EnvWrite Ω π x Ω')
    (hx : x.BuryingLeaf_m312A) : Env.TrackedFree_m312A D L Φ Ω' := by
  obtain ⟨p, W⟩ := π
  cases hw with
  | @base root out hl hwr hΩ =>
  obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
  change root₀ = root at hroot
  subst hroot hΩ
  exact h.directWrite_m312A hget hwr hx

/-- The fact across a leaf write (no folded spine below, naming nothing). -/
theorem Env.TrackedFree_m312A.envWrite_leaf_m312A {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π : Path} {x : Value} (h : Env.TrackedFree_m312A D L Φ Ω) (hw : EnvWrite Ω π x Ω')
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hxN : ∀ a, ¬ x.SpineNames_m312A a) :
    Env.TrackedFree_m312A D L Φ Ω' :=
  h.envWrite_m312A hw (.of_noSpine_m312A hxS hxN)

/-- **The fact across a same-children rewrite naming no more** (the twin of
    `Env.TrackedUnexposed.envWrite_same`). -/
theorem Env.TrackedFree_m312A.envWrite_same_m312A {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π : Path} {u x : Value} (h : Env.TrackedFree_m312A D L Φ Ω)
    (hN : ∀ a, x.SpineNames_m312A a → u.SpineNames_m312A a)
    (hr : EnvRead Ω π u) (hw : EnvWrite Ω π x Ω') (hc : ∀ e, x.childAt e = u.childAt e)
    (hS : ∀ Y, x.FoldedSpineAlong Y → u.FoldedSpineAlong Y)
    (hH : Value.WalkHeadEqTuD u x) (hA : Value.AnchorHeadEqTuD u x) :
    Env.TrackedFree_m312A D L Φ Ω' := by
  obtain ⟨p, W⟩ := π
  cases hw with
  | @base root out hl hwr hΩ =>
  cases hr with
  | base hl' hrd =>
  rw [hl] at hl'
  cases hl'
  obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
  change root₀ = root at hroot
  subst hroot hΩ
  refine h.update_m312A hget fun _ _ _ _ S v' a hrr hn _ _ hx => ?_
  obtain ⟨y, hy, hcase⟩ := Write.read_back_sameChildren_m146D hrd hwr hc hrr
  refine ⟨S, y, hy, ?_, hx.write_back_same_m23 hrd hwr hS hH hA⟩
  rcases hcase with rfl | ⟨-, rfl, rfl⟩ | ⟨e, Z, -, hwy⟩
  · exact hn
  · exact hN a hn
  · exact Write.spineNames_back_m312A hwy hn

/-- **The fact across the write of a given-back value at a slot landed chain-free** (`hslot`; the
    twin of `Env.TrackedUnexposed.slotWrite`, with the same former residue
    `Env.P3DTransportOpen.outerSlotRobust` (deleted, round m430A) for the arrival's deep `⊥` at a live reservation; round
    m328B: the slot premise `hsafe` instead, `Value.BelowBotD.arrivalT_m328B`). -/
theorem Env.TrackedFree_m312A.slotWrite_m312A {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π_l : Path} {x : Value} (h : Env.TrackedFree_m312A D L Φ Ω) (hw : EnvWrite Ω π_l x Ω')
    (hslot : ∀ k x root, Call.Env.outOffset (k + 1) Ω ≤ π_l.pos →
      Ω.bindings[π_l.pos]? = some (.named x, root) → root.LandedFreeD D π_l.projs)
    (hsafe : Env.SlotSafeAt_m328B D Ω π_l x) :
    Env.TrackedFree_m312A D L Φ Ω' := by
  obtain ⟨p, W⟩ := π_l
  cases hw with
  | @base root out hl hwr hΩ =>
  obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
  change root₀ = root at hroot
  subst hroot hΩ
  obtain ⟨n, -, hrn, -, -⟩ := Write.split (π₀ := W) (π₁ := []) (by rw [List.append_nil]; exact hwr)
  refine h.update_m312A hget fun k x' hbx hk S v' a hr hnm _ _ hx => ?_
  subst hbx
  have hfree := hslot k x' root₀ hk hget
  by_cases hWS : W <+: S
  · exfalso
    obtain ⟨X, rfl⟩ := hWS
    obtain ⟨m, hm, hmX⟩ := Read.split hr
    obtain rfl := Read.det hm hwr.readback
    have hbb : root₀.FoldedSpineAlong W → ¬ root₀.InArlArbContent W → root₀.BelowBotD D W →
        out.BelowBotD D (W ++ X) := fun hsp hna hbb₀ =>
      Value.BelowBotD.arrivalT_m328B (hsafe k x' root₀ hk hget) hwr ⟨_, hmX⟩ hsp hna hbb₀
    rcases hfree.arrival_tuD hwr hrn hbb with hns | hbd | harl
    · exact hns hx.1
    · exact hx.2.1 hbd
    · exact hx.2.2 harl
  · obtain ⟨v, hrv, hcase⟩ := Write.read_back_nonext hwr hrn (fun T he => hWS ⟨T, he.symm⟩) hr
    have hnv : v.SpineNames_m312A a := by
      rcases hcase with rfl | ⟨T, hT, hwT, -⟩
      · exact hnm
      · cases T with
        | nil => exact absurd ⟨[], by simpa using hT⟩ hWS
        | cons e T => exact Write.spineNames_back_m312A hwT hnm
    exact ⟨S, v, hrv, hnv, hx.write_back_slot_m284A hwr hrn hWS
      ⟨v, hrv, Value.not_isLink_of_spineNames_m312A hnv⟩⟩

/-! ### The End's runtime cleanup -/

/-- **The fact across a give-back from the run-carried slot fact** (the twin of
    `Env.TrackedUnexposed.giveBackC_m210C`, the same case split). -/
theorem Env.TrackedFree_m312A.giveBackC_m312A {G : BC.LftCtx}
    {L Φ : Nat → Finset Lifetime} {a b : Env}
    (hg : DirectReorgEnd.GiveBack D Δ G a b)
    (hP : Env.TrackedFree_m312A D L Φ a) (hdl : Env.DyingOuterLanded D G a)
    (hG : ∀ α₀, α₀ ∉ G.live → α₀ ∉ a.hidden) (hsl : Env.SoftSlotsC_m210C D a)
    (hds : Env.DyingOuterSafe_m328B D G a) :
    Env.TrackedFree_m312A D L Φ b := by
  have hleaf : ∀ {Ω₁ : Env} {π : Path} {α : Option Lifetime} {τ₁ τ₂ τ₃ τ₄ : BC.Ty},
      EnvWrite a π (.deadMutBorrow α τ₁ τ₂ τ₃ τ₄ none) Ω₁ → Env.TrackedFree_m312A D L Φ Ω₁ :=
    fun hw => hP.envWrite_leaf_m312A hw (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
      (fun _ h => by simp [Value.SpineNames_m312A] at h)
  have hmutLoan : ∀ {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty},
      (Value.mutLoan vis ℓ α₀ α τ_f τs).BuryingLeaf_m312A := fun {_ _ _ _ _ _} =>
    .of_noSpine_m312A (fun e _ h => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong] at h)
      (fun _ h => by simp [Value.SpineNames_m312A] at h)
  have hcyc : ∀ {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Ty}
      {τs : List BC.Ty} {v_c : Value},
      (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c).BuryingLeaf_m312A := fun {_ _ _ _ _ _ _ _} =>
    .of_noSpine_m312A (fun e _ h => by
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong] at h)
      (fun _ h => by simp [Value.SpineNames_m312A] at h)
  cases hg with
  | mutBorrowKill _ hl hdisj hdead _ hw₁ _ _ _ hw₂ =>
      exact (hleaf hw₁).slotWrite_m312A hw₂ (Env.slot_envWrite_tuD hw₁ hdisj
        (hdl.slot_tuD hG hl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩)) hdead))
        ((hds.slotDead_m328B hl (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))) hdead).envWrite_m328B hw₁ hdisj hl fun h => h.elim)
  | pinnedMutBorrowKill _ hl hdisj hdead _ hw₁ _ _ _ hw₂ =>
      exact (hleaf hw₁).slotWrite_m312A hw₂ (Env.slot_envWrite_tuD hw₁ hdisj
        (hdl.slot_tuD hG hl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩)) hdead))
        ((hds.slotDead_m328B hl (.inl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩))) hdead).envWrite_m328B hw₁ hdisj hl fun h => h.elim)
  | virtualMutLoan hl hdead _ _ _ _ hw =>
      exact hP.slotWrite_m312A hw (hdl.slot_tuD hG hl (.inl (.inr ⟨_, _, _, _, .base rfl rfl⟩))
        hdead) (hds.slotDead_m328B hl (.inl (.inl (.inr ⟨_, _, _, _, .base rfl rfl⟩))) hdead)
  | cyclicMutBorrow _ hl hdisj hw₁ _ _ _ hw₂ =>
      exact (hleaf hw₁).slotWrite_m312A hw₂ (Env.slot_envWrite_tuD hw₁ hdisj
        (hsl.slot hl (.inl ⟨_, _, _, _, _, _, rfl⟩))) ((hds.slot_m328B hl trivial).envWrite_m328B hw₁ hdisj hl fun h => h.elim)
  | cyclicResBorrowMutReturn hl _ hβ₀ _ _ _ _ _ _ _ hw =>
      exact hP.slotWrite_m312A hw (hdl.softSlot_m130I hG hl rfl hβ₀) (hds.slotDead_m328B hl (.inr rfl) hβ₀)
  | resBorrowCyclic _ _ _ _ _ _ _ _ hvl hv'l hv''l hw =>
      subst hvl hv'l hv''l
      exact hP.envWrite_m312A hw (.ite_m312A Value.buryingLeaf_arl_m312A
        (.ite_m312A (.fakeMutLoan_m312A hcyc) hcyc))
  | resBorrowActivate _ hb hdead hdisj _ _ _ hvb hv'b _ _ hvl hv'l hv''l hw₁ hw₂ =>
      subst hvl hv'l hv''l hv'b
      have hP₁ := hP.envWrite_m312A hw₁ (.ite_m312A Value.buryingLeaf_arl_m312A
        (.ite_m312A (.fakeMutLoan_m312A hmutLoan) hmutLoan))
      split at hw₂
      · exact hP₁.envWrite_m312A hw₂ Value.buryingLeaf_arb_m312A
      · rename_i hres
        have hres' := Bool.eq_false_iff.mpr hres
        subst hres'
        exact hP₁.slotWrite_m312A hw₂ (Env.slot_envWrite_tuD hw₁ hdisj
          (hsl.slot hb (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩)))
          (Value.not_holds_ite_m284A (fun h => h)
            (Value.not_holds_ite_m284A (fun h => h) (fun h => h))))
          (.of_not_topHolds (by rw [hvb]; exact Value.not_topHolds_m328B (fun h => h) rfl))
  | cyclicResBorrow _ hb hdisj _ _ _ hw₁ hw₂ =>
      exact (hP.envWrite_m312A hw₁ hmutLoan).slotWrite_m312A hw₂
        (Env.slot_envWrite_tuD hw₁ hdisj (hsl.slot hb (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩))))
        (.of_not_topHolds (Value.not_topHolds_m328B (fun h => h) rfl))

/-- The fact across the enlargement of the cyclic sets: leaf writes. -/
theorem Env.TrackedFree_m312A.enlargeCyclicSets_m312A {L Φ : Nat → Finset Lifetime}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (hP3 : Env.TrackedFree_m312A D L Φ Ω)
    (h : EnlargeCyclicSets Γ Ω Ω') : Env.TrackedFree_m312A D L Φ Ω' := by
  induction h with
  | refl => exact hP3
  | tail _ hs ih =>
      cases hs with
      | mutable _ _ _ _ hw₁ hw₂ =>
          exact (ih.envWrite_leaf_m312A hw₁
            (fun e Y h => by
              cases e with
              | deref | loan | bot | var | cycle | field _ | ifThenElse =>
                  simp [Value.FoldedSpineAlong] at h)
            (fun _ h => by simp [Value.SpineNames_m312A] at h)).envWrite_leaf_m312A hw₂
            (fun e Y h => by
              cases e with
              | deref | loan | bot | var | cycle | field _ | ifThenElse =>
                  simp [Value.FoldedSpineAlong] at h)
            (fun _ h => by simp [Value.SpineNames_m312A] at h)
      | reserved _ _ _ _ hw₁ hw₂ =>
          exact (ih.envWrite_leaf_m312A hw₁
            (fun e Y h => by
              cases e with
              | deref | loan | bot | var | cycle | field _ | ifThenElse =>
                  simp [Value.FoldedSpineAlong] at h)
            (fun _ h => by simp [Value.SpineNames_m312A] at h)).envWrite_leaf_m312A hw₂
            (fun e Y h => by
              cases e with
              | deref | loan | bot | var | cycle | field _ | ifThenElse =>
                  simp [Value.FoldedSpineAlong] at h)
            (fun _ h => by simp [Value.SpineNames_m312A] at h)

/-- **The fact across one End-phase step** (the twin of `DirectReorgEnd.trackedUnexposed_m229B`,
    the same case split), given the fact across it when it is a give-back (`hgb`). -/
theorem DirectReorgEnd.trackedFree_m312A {L Φ : Nat → Finset Lifetime}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : DirectReorgEnd D Δ Γ Ω Ω')
    (hgb : DirectReorgEnd.GiveBack D Δ Γ Ω Ω' →
      Env.TrackedFree_m312A D L Φ Ω → Env.TrackedFree_m312A D L Φ Ω')
    (hP3 : Env.TrackedFree_m312A D L Φ Ω) : Env.TrackedFree_m312A D L Φ Ω' := by
  cases h with
  | deadMutBorrow _ hw =>
      exact hP3.envWrite_leaf_m312A hw
        (fun e Y h => by
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.FoldedSpineAlong] at h)
        (fun _ h => by simp [Value.SpineNames_m312A] at h)
  | pinnedMutBorrowReset _ _ hw =>
      exact hP3.envWrite_leaf_m312A hw
        (fun e Y h => by
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.FoldedSpineAlong] at h)
        (fun _ h => by simp [Value.SpineNames_m312A] at h)
  | deadShrBorrow _ hw =>
      exact hP3.envWrite_leaf_m312A hw
        (fun e Y h => by
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.FoldedSpineAlong] at h)
        (fun _ h => by simp [Value.SpineNames_m312A] at h)
  | shrBorrowKeep _ _ _ hw =>
      exact hP3.envWrite_leaf_m312A hw
        (fun e Y h => by
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.FoldedSpineAlong] at h)
        (fun _ h => by simp [Value.SpineNames_m312A] at h)
  | shrBorrowKill _ _ hw =>
      exact hP3.envWrite_leaf_m312A hw
        (fun e Y h => by
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.FoldedSpineAlong] at h)
        (fun _ h => by simp [Value.SpineNames_m312A] at h)
  | shrLoan hr _ hw =>
      exact hP3.envWrite_same_m312A (fun _ h => by simp [Value.SpineNames_m312A] at h) hr hw (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
          (fun Y h => by
            cases Y with
            | nil => trivial
            | cons e Y =>
                cases e with
                | loan => simpa [Value.FoldedSpineAlong] using h
                | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (by
            refine (Value.headEq_of_inert_m23 ?_ ?_ Value.inert_shrLoan_tuD Value.inert_shrLoan_tuD ?_).1
            · exact PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl
            · intro e
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp [Value.FoldedSpineAlong]
            · exact Iff.rfl)
          (by
            refine (Value.headEq_of_inert_m23 ?_ ?_ Value.inert_shrLoan_tuD Value.inert_shrLoan_tuD ?_).2
            · exact PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl
            · intro e
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp [Value.FoldedSpineAlong]
            · exact Iff.rfl)
  | mutBorrowKeep hr _ _ hw =>
      exact hP3.envWrite_same_m312A (fun _ h => by simp [Value.SpineNames_m312A] at h) hr hw (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
          (fun Y h => by
            cases Y with
            | nil => trivial
            | cons e Y =>
                cases e with
                | deref => simpa [Value.FoldedSpineAlong] using h
                | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          Value.walkHeadEq_mutBorrow_tuD
          Value.anchorHeadEq_mutBorrow_tuD
  | mutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      exact hgb (.mutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10) hP3
  | virtualMutLoan h1 h2 h3 h4 h5 h6 h7 =>
      exact hgb (.virtualMutLoan h1 h2 h3 h4 h5 h6 h7) hP3
  | fakeMutLoan hr _ hw =>
      exact hP3.envWrite_same_m312A (fun _ h => by simp [Value.SpineNames_m312A] at h) hr hw (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
          (fun Y h => by
            cases Y with
            | nil => trivial
            | cons e Y =>
                cases e with
                | loan => simpa [Value.FoldedSpineAlong] using h
                | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          (by
            refine (Value.headEq_of_inert_m23 ?_ ?_ Value.inert_fakeMutLoan_tuD Value.inert_fakeMutLoan_tuD ?_).1
            · exact PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl
            · intro e
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp [Value.FoldedSpineAlong]
            · exact Iff.rfl)
          (by
            refine (Value.headEq_of_inert_m23 ?_ ?_ Value.inert_fakeMutLoan_tuD Value.inert_fakeMutLoan_tuD ?_).2
            · exact PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl
            · intro e
              cases e with
              | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp [Value.FoldedSpineAlong]
            · exact Iff.rfl)
  | cyclicMutBorrowKeep _ hw =>
      exact hP3.envWrite_leaf_m312A hw
        (fun e Y h => by
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.FoldedSpineAlong] at h)
        (fun _ h => by simp [Value.SpineNames_m312A] at h)
  | cyclicMutLoan _ _ hw =>
      exact hP3.envWrite_leaf_m312A hw
        (fun e Y h => by
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.FoldedSpineAlong] at h)
        (fun _ h => by simp [Value.SpineNames_m312A] at h)
  | mutBorrowCyclic _ _ _ _ _ hw =>
      exact hP3.envWrite_leaf_m312A hw
        (fun e Y h => by
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.FoldedSpineAlong] at h)
        (fun _ h => by simp [Value.SpineNames_m312A] at h)
  | pinnedMutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      exact hgb (.pinnedMutBorrowKill h1 h2 h3 h4 h5 h6 h7 h8 h9 h10) hP3
  | pinnedMutBorrowCyclic _ _ _ _ _ hw =>
      exact hP3.envWrite_leaf_m312A hw
        (fun e Y h => by
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.FoldedSpineAlong] at h)
        (fun _ h => by simp [Value.SpineNames_m312A] at h)
  | cyclicMutBorrow h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact hgb (.cyclicMutBorrow h1 h2 h3 h4 h5 h6 h7 h8) hP3
  | resBorrowKeep _ _ _ hw =>
      exact hP3.envWrite_leaf_m312A hw
        (fun e Y h => by
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.FoldedSpineAlong] at h)
        (fun _ h => by simp [Value.SpineNames_m312A] at h)
  | resBorrowActivate h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 =>
      exact hgb (.resBorrowActivate h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16) hP3
  | resBorrowCyclic h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
      exact hgb (.resBorrowCyclic h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12) hP3
  | cyclicResBorrow h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact hgb (.cyclicResBorrow h1 h2 h3 h4 h5 h6 h7 h8) hP3
  | cyclicResBorrowMutReturn h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      exact hgb (.cyclicResBorrowMutReturn h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11) hP3
  | cyclicResBorrowKeep _ _ _ hw =>
      exact hP3.envWrite_leaf_m312A hw
        (fun e Y h => by
          cases e with
          | deref | loan | bot | var | cycle | field _ | ifThenElse =>
              simp [Value.FoldedSpineAlong] at h)
        (fun _ h => by simp [Value.SpineNames_m312A] at h)
  | activatedResBorrow hr _ _ hw =>
      exact hP3.envWrite_same_m312A (fun _ h => by simp [Value.SpineNames_m312A] at h) hr hw (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
          (fun Y h => by
            cases Y with
            | nil => trivial
            | cons e Y =>
                cases e with
                | loan => simpa [Value.FoldedSpineAlong] using h
                | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          Value.headEq_activatedResBorrow_tuD.1
          Value.headEq_activatedResBorrow_tuD.2
  | @resLoanKeep _ res _ _ _ _ _ _ _ _ _ _ hr _ _ hw =>
      cases res with
      | false =>
          exact hP3.envWrite_same_m312A (fun _ h => by simp [Value.SpineNames_m312A] at h) hr hw (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
              (fun Y h => by
            cases Y with
            | nil => trivial
            | cons e Y =>
                cases e with
                | deref | loan | bot | var | cycle | field _ | ifThenElse =>
                    simp [Value.FoldedSpineAlong] at h)
              Value.headEq_resLoan_tuD.1
              Value.headEq_resLoan_tuD.2.1
      | true =>
          exact hP3.envWrite_same_m312A (fun _ h => by simpa only [Value.SpineNames_m312A] using h) hr hw (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
              (fun Y h => by
            cases Y with
            | nil => trivial
            | cons e Y =>
                cases e with
                | loan => simpa [Value.FoldedSpineAlong] using h
                | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
              Value.headEq_resLoan_tuD.1
              Value.headEq_resLoan_tuD.2.1
  | activatedResLoan hr _ _ hw =>
      exact hP3.envWrite_same_m312A (fun _ h => by simp [Value.SpineNames_m312A] at h) hr hw (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
          (fun Y h => by
            cases Y with
            | nil => trivial
            | cons e Y =>
                cases e with
                | loan => simpa [Value.FoldedSpineAlong] using h
                | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h)
          Value.headEq_activatedResLoan_tuD.1
          Value.headEq_activatedResLoan_tuD.2
  | enlargeCyclicSets he =>
      exact hP3.enlargeCyclicSets_m312A he

/-- The fact across the End phase's runtime cleanup, given the fact across its give-backs. -/
theorem ReorgEnd.Checked.trackedFree_m312A {L Φ : Nat → Finset Lifetime}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : ReorgEnd.Checked D Δ Γ Ω Ω')
    (hgb : ∀ a b, ReorgEnd.Checked D Δ Γ Ω a → DirectReorgEnd.GiveBack D Δ Γ a b →
      Env.TrackedFree_m312A D L Φ a → Env.TrackedFree_m312A D L Φ b)
    (hP3 : Env.TrackedFree_m312A D L Φ Ω) : Env.TrackedFree_m312A D L Φ Ω' := by
  induction h with
  | refl => exact hP3
  | tail hprefix hlast ih =>
      exact hlast.2.2.1.trackedFree_m312A (fun hg => hgb _ _ hprefix hg) ih

/-- The fact across the ending of the hard shared borrows: leaf writes. -/
theorem Env.TrackedFree_m312A.shrEnvEnd_m312A {L Φ : Nat → Finset Lifetime} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hP3 : Env.TrackedFree_m312A D L Φ Ω) (h : ShrEnvEnd Γ Ω Ω') :
    Env.TrackedFree_m312A D L Φ Ω' := by
  induction h with
  | refl => exact hP3
  | tail _ hs ih =>
      cases hs with
      | kill _ _ hw =>
          exact ih.envWrite_leaf_m312A hw
            (fun e Y h => by
              cases e with
              | deref | loan | bot | var | cycle | field _ | ifThenElse =>
                  simp [Value.FoldedSpineAlong] at h)
            (fun _ h => by simp [Value.SpineNames_m312A] at h)

/-- **The fact along the End's runtime cleanup, the give-backs discharged** (the twin of
    `Env.TrackedUnexposed.endRun_m229B`, the same premises). -/
theorem Env.TrackedFree_m312A.endRun_m312A {Γ : BC.LftCtx}
    {L Φ : Nat → Finset Lifetime} {Alpha : Finset Lifetime} {Ω Ω_f : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω_f)
    (hS : Env.EndRunSafe_m328B D Δ Γ Alpha Ω)
    (hP : Env.TrackedFree_m312A D L Φ Ω) : Env.TrackedFree_m312A D L Φ Ω_f := by
  have hC : ∀ a b, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) a →
      DirectReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) a b →
      Env.ChainSubTuD a b :=
    fun _ _ _ hs => hs.chainSub_zero_m219A
  have hLL : Env.LoansLandedOuter D Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.loansLandedOuter
  have hshr := Env.endHardShrBorrows_shr (Γ := Env.hctx (Γ.kill Alpha) Ω)
    (fun _ hα => BC.LftDead.dead rfl hα) Ω
  have hdl₀ : Env.DyingOuterLanded D (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) :=
    ((Env.P3D.of_landing_tuD (Env.DyingOuterLanded.of_loansLanded hLL hgroup)).shrEnvEnd hshr).2
  refine hsteps.trackedFree_m312A (fun a b ha hg hPa => ?_) (hP.shrEnvEnd_m312A hshr)
  obtain ⟨hdla, hsla⟩ := ha.dyingSoftC_m284A hC hS ⟨hdl₀, Env.SoftSlotsC_m210C.endEntry_m284A hinv⟩
  have hctxa : Env.hctx (Γ.kill Alpha) a = Env.hctx (Γ.kill Alpha) Ω :=
    ReorgEnd.hctx_eq ((ShrEnvEnd.reorgEnd (D := D) (Δ := Δ) hshr).trans ha.toReorgEnd)
  have hGh : ∀ α₀, α₀ ∉ (Env.hctx (Γ.kill Alpha) Ω).live → α₀ ∉ a.hidden := fun α₀ hα hh =>
    hα (by
      rw [← hctxa, Env.hctx_live_mem_iff]
      exact .inr hh)
  exact hPa.giveBackC_m312A hg hdla hGh hsla (hS a ha)

/-! ### The metadata End and the dead-hidden cleanup -/

/-- **The fact across a step keeping the frame offsets**, from a pointwise pull-back (the twin of
    `Env.TrackedUnexposed.of_pointwise`, at the same family). -/
theorem Env.TrackedFree_m312A.of_pointwise_m312A {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    (h : Env.TrackedFree_m312A D L Φ Ω)
    (hoff : ∀ d, Call.Env.outOffset d Ω' = Call.Env.outOffset d Ω)
    (hback : ∀ (k j : Nat) (x : String) (v' : Value), Call.Env.outOffset (k + 1) Ω ≤ j →
      Ω'.bindings[j]? = some (.named x, v') →
      ∀ (S : PathElems) (y' : Value) (a : Lifetime), Read v' S y' → y'.SpineNames_m312A a →
        a ∈ L k → a ∉ Φ k → v'.ExposedMB D S →
        ∃ (v : Value) (S₀ : PathElems) (y : Value), Ω.bindings[j]? = some (.named x, v) ∧
          Read v S₀ y ∧ y.SpineNames_m312A a ∧ v.ExposedMB D S₀) :
    Env.TrackedFree_m312A D L Φ Ω' := by
  intro d π x root y' a ho hb hr hn hL hΦ hx
  have hj := Env.outsideCurFrame_iterate_tuD ho
  rw [hoff, hoff] at hj
  rw [Call.Env.iterate_outFrames_getElem?, hoff] at hb
  obtain ⟨v, S₀, y, hb₀, hr₀, hn₀, hx₀⟩ := hback d _ x root hj hb π.projs y' a hr hn hL hΦ hx
  exact h.at_m312A hj hb₀ hr₀ hn₀ hL hΦ hx₀

/-- **The metadata End names no new lifetime**: a node's spine-level name was already a name of its
    source (a lifetime argument is ended to `∅` or kept, a type argument's lifetimes only shrink,
    `BC.Ty.EndLifetimes.lifetimes_subset`). -/
theorem Value.EndLifetimes.spineNames_back_m312A {Γ : BC.LftCtx} {v v' : Value}
    (h : Value.EndLifetimes D Γ v v') {a : Lifetime} (hn : v'.SpineNames_m312A a) :
    v.SpineNames_m312A a := by
  cases h with
  | adt hv hv' hlenα hα hlenτ hτ =>
      subst hv hv'
      rcases hn with hαs | ⟨τ, hτm, hτa⟩
      · left
        obtain ⟨i, hi, hiq⟩ := List.getElem_of_mem hαs
        rw [hα i (by omega)] at hiq
        simp only [BC.LftCtx.endLft] at hiq
        split at hiq
        · cases hiq
        · rw [← hiq]
          exact List.getElem_mem _
      · right
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτm
        exact ⟨_, List.getElem_mem (show j < _ by omega),
          BC.Ty.EndLifetimes.lifetimes_subset (hτ j (by omega)) hτa⟩
  | @resLoan v v' v_c v'_c res =>
      subst_vars
      cases res with
      | true => exact hn
      | false => simp [Value.SpineNames_m312A] at hn
  | lit _ hv' | var _ hv' | mutLoan _ hv' | cyclicMutLoan _ hv' | fakeMutLoan _ hv'
  | shrLoan _ hv' | shrBorrow _ hv' | deadShrBorrowNone _ hv' | deadShrBorrowSome _ hv'
  | resBorrow _ hv' | activatedResBorrow _ hv' | cyclicResBorrow _ hv' | activatedResLoan _ hv'
  | cyclicResLoan _ hv' | box _ hv' | botNone _ hv' | botSome _ hv' | tuple _ hv'
  | mutBorrow _ hv' | deadMutBorrowNone _ hv' | deadMutBorrowSome _ hv' | cyclicMutBorrow _ hv'
  | pinnedMutBorrow _ hv' | virtualMutLoan _ hv' | cons _ hv' | fnPtr _ hv' | ifThenElse _ hv'
  | variants _ hv' =>
      subst hv'
      simp [Value.SpineNames_m312A] at hn

/-- **The fact across the metadata End** (the twin of `Env.TrackedUnexposed.endLifetimes_m229B`). -/
theorem Env.TrackedFree_m312A.endLifetimes_m312A {L Φ : Nat → Finset Lifetime} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hP3 : Env.TrackedFree_m312A D L Φ Ω) (h : Env.EndLifetimes D Γ Ω Ω') :
    Env.TrackedFree_m312A D L Φ Ω' := by
  have hoff : ∀ d, Call.Env.outOffset d Ω' = Call.Env.outOffset d Ω := fun d =>
    Call.Env.outOffset_of_frames d h.1
  refine hP3.of_pointwise_m312A hoff fun k j x v' _ hb S y' a hr hn _ _ hx => ?_
  obtain ⟨⟨b₀, v⟩, hsrc, hb₀, hR⟩ := List.Forall₂.exists_of_getElem?_right h.2.1 hb
  simp only at hb₀
  subst hb₀
  obtain ⟨r, hr₀, hrel⟩ := hR.read_back_tu _ hr
  exact ⟨v, S, r, hsrc, hr₀, hrel.spineNames_back_m312A hn,
    hx.of_endLifetimes_m23 hR⟩

/-- A node written strictly below keeps its spine-level names (forward). -/
theorem Write.spineNames_fwd_m312A {v x v' : Value} {e : PathElem} {W : PathElems}
    (hw : Write v (e :: W) x v') {a : Lifetime} (h : v.SpineNames_m312A a) :
    v'.SpineNames_m312A a := by
  obtain ⟨c, c', -, -, rfl⟩ := Write.cons_tuD hw
  exact Value.spineNames_setChildTuD_m312A.mpr h

/-- **An exposed naming node pulls back across the removal of a shared loan node** (the twin of
    `Value.SlRemoveTuD.p3nBack_m237A`). -/
theorem Value.SlRemoveTuD.tfBack_m312A {big small : Value} (h : Value.SlRemoveTuD big small)
    {S : PathElems} {y : Value} {a : Lifetime} (hm : Read small S y) (hn : y.SpineNames_m312A a)
    (hx : small.ExposedMB D S) :
    ∃ S' y', Read big S' y' ∧ y'.SpineNames_m312A a ∧ big.ExposedMB D S' := by
  obtain ⟨W, m, vis, ℓ', α', hr, hw⟩ := h
  obtain ⟨S', hS, hcan⟩ := PathElems.ShiftTuD.exists_tuD W S
  have hne : S = W → S' ≠ W := by
    rintro rfl he
    obtain ⟨Y, -, hY⟩ := hcan (List.prefix_refl S)
    have := congrArg List.length (hY.symm.trans he)
    simp at this
  obtain ⟨y', hy', hcase⟩ := Read.slFwd_tuD hr hw hm hS hne
  refine ⟨S', y', hy', ?_, hx.slFwd_m24 hr hw hS hcan⟩
  rcases hcase with rfl | ⟨Z, hZ, hwZ⟩
  · exact hn
  · cases Z with
    | nil => exact absurd rfl hZ
    | cons e Z => exact Write.spineNames_fwd_m312A hwZ hn

/-- An exposed naming node pulls back across removals of shared loan nodes. -/
theorem Value.tfBack_slRemove_rtg_m312A {a b : Value}
    (h : Relation.ReflTransGen Value.SlRemoveTuD a b) :
    ∀ {S : PathElems} {y : Value} {c : Lifetime}, Read b S y → y.SpineNames_m312A c →
      b.ExposedMB D S → ∃ S₀ y₀, Read a S₀ y₀ ∧ y₀.SpineNames_m312A c ∧ a.ExposedMB D S₀ := by
  induction h with
  | refl => exact fun hm hn hx => ⟨_, _, hm, hn, hx⟩
  | tail _ hbc ih =>
      intro S y c hm hn hx
      obtain ⟨S', y', hm', hn', hx'⟩ := hbc.tfBack_m312A hm hn hx
      exact ih hm' hn' hx'

/-- **The fact across the dead-hidden cleanup** (the twin of
    `Env.TrackedUnexposed.dropDeadHidden_m237A`). -/
theorem Env.TrackedFree_m312A.dropDeadHidden_m312A {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (hP3 : Env.TrackedFree_m312A D L Φ Ω) : Env.TrackedFree_m312A D L Φ Ω.dropDeadHidden := by
  have hoff : ∀ d, Call.Env.outOffset d Ω.dropDeadHidden = Call.Env.outOffset d Ω := fun d =>
    Call.Env.outOffset_of_frames d (Env.frames_dropDeadHidden Ω).symm
  refine hP3.of_pointwise_m312A hoff fun k j x v' _ hb S y' a hr hn _ _ hx => ?_
  rw [Env.bindings_dropDeadHidden, List.getElem?_map] at hb
  obtain ⟨⟨b, v⟩, hsrc, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨S₀, y₀, hr₀, hn₀, hx₀⟩ := Value.tfBack_slRemove_rtg_m312A (Value.dropDeadHidden_chain_tuD v) hr hn hx
  exact ⟨v, S₀, y₀, hsrc, hr₀, hn₀, hx₀⟩

/-- **The fact at the start of the post-phase walk from the End's entry** (B8,
    `reorganization_endLifetimes_caller_framed_of`): across the End's runtime cleanup, the metadata
    End and the dead-hidden cleanup. -/
theorem Env.TrackedFree_m312A.walkStart_m312A {Γ : BC.LftCtx}
    {L Φ : Nat → Finset Lifetime} {Alpha : Finset Lifetime} {Ω Ω_f Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω_f)
    (hS : Env.EndRunSafe_m328B D Δ Γ Alpha Ω)
    (hmetadata : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω')
    (hP : Env.TrackedFree_m312A D L Φ Ω) : Env.TrackedFree_m312A D L Φ Ω'.dropDeadHidden :=
  ((hP.endRun_m312A hinv hgroup hsteps hS).endLifetimes_m312A hmetadata).dropDeadHidden_m312A

end BorrowCheck.LLBCA

end
