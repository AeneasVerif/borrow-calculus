module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MembersUnexposed
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterUnexposedCollapse

/-!
# The stored conjunct `outer_unexposed` and its carried form (round m244B, m238I's R1)

Port of investigator m238I's kernel-checked scratch (`reports/bc3-wI-m238.md` cp. 2, 4, 5;
`Tests/M238IStatementsScratch.lean` of tree `w4`). The field `outerUnexposed` of
`Env.SimInvariant` is `Env.MembersUnexposed_m210C D Γ (Env.consAnonList held Ω)`
(`outer_unexposed(𝒟, Γ, Ω)`, `doc/Proofs/llbca.typ`); until every producer supplies it, the
builders default it to the temporary row `Env.SimKitOpen.outerUnexposed_m238I` (rounds R2–R6 of
m238 remove it). This file:
- the carried form `Env.OuterUnexposed_m238I` (P3-N at the live set, closed under the anchor reach,
  per-depth exempt sets) and its link with the stored form (`Env.outerUnexposed_frozen_iff_m238I`,
  `.toInv`, `.toCarry_m238I`);
- what the call entry reads: P3-NL at the top-level family (`toLive_m238I`) and **the conclusion
  of the former row `Env.P3DTransportOpen.p3CallEntry`** (`p3CallEntry_m238I`, and
  `Env.SimInvariant.p3CallEntry_m244B` from the field: the row is deleted, round m244B);
- establishment (`of_noOuterMutBorrow_m238I` — the wrapper; a call body's entry is
  `freeze_m238I`, `Environment/MembersUnexposedBasic.lean`) and the generic transport of a step keeping the frames
  below the current one (`of_outFrames_m238I`); the all-`⊥` outer frames of crate KGL
  (`of_outerAllBot_m238I`); the base of the per-depth landing carry
  (`Env.LoansLandedOuter.toD_m238I`).
The collapse (former row `p3CollapseTracked_m55A`) is `Call/Frame/OuterUnexposedCollapse.lean`.
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-! ### The carried form and the stored form -/

/-- **P3-NLR** (m238I): P3-N at the live set of the current context, closed under the anchor
    reach, with per-depth exempt sets `Φ`. The carried form (bodies). -/
def Env.OuterUnexposed_m238I (D : BC.DeclCtx) (Γ : BC.LftCtx) (Φ : Nat → Finset Lifetime)
    (Ω : Env) : Prop :=
  Env.TrackedUnexposedR_m210C D (fun _ => Γ.live) Φ Ω

/-- The stored form is the carried form at `Φ = fun _ => Γ.frozen`. -/
theorem Env.outerUnexposed_frozen_iff_m238I {Γ : BC.LftCtx} {Ω : Env} :
    Env.OuterUnexposed_m238I D Γ (fun _ => Γ.frozen) Ω ↔ Env.MembersUnexposed_m210C D Γ Ω := by
  constructor
  · intro h
    exact Env.TrackedUnexposedR_m210C.members h rfl rfl
  · intro h k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr htr
    have hmem : ∀ a, (a ∈ Γ.live ∪ Ω.reach Γ.live ∧ a ∉ Γ.frozen ∪ Ω.reach Γ.frozen) →
        a ∈ Env.memLfts_m210C Γ Ω := fun a ha => Finset.mem_sdiff.mpr ha
    refine h.atDepth_m244B ho hb hr ?_
    rcases htr with h₀ | ⟨a, ha, h₁⟩
    · exact .inl (hmem _ h₀)
    · exact .inr ⟨a, ha, hmem _ h₁⟩

/-- **The carried form gives the stored form** under the gate `Φ k ⊆ Γ.frozen` (inside a body the
    conjunct is read off the carry). -/
theorem Env.OuterUnexposed_m238I.toInv {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.OuterUnexposed_m238I D Γ Φ Ω) (hΦ : ∀ k, Φ k ⊆ Γ.frozen) :
    Env.MembersUnexposed_m210C D Γ Ω :=
  Env.outerUnexposed_frozen_iff_m238I.mp <|
    Env.TrackedUnexposed.mono h (fun _ => subset_rfl) fun k =>
      Finset.union_subset_union (hΦ k) (Env.reach_mono (hΦ k))

/-- **The stored form gives the carried form at the top-level family** (`statement_sim`'s
    instance `Φ = fun _ => Γ.frozen`). -/
theorem Env.MembersUnexposed_m210C.toCarry_m238I {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.MembersUnexposed_m210C D Γ Ω) :
    Env.OuterUnexposed_m238I D Γ (fun _ => Γ.frozen) Ω :=
  Env.outerUnexposed_frozen_iff_m238I.mpr h

/-! ### What the call entry reads -/

/-- **P3-NL from the stored form**: P3-N at the live set, exempt set `Γ.frozen`, at every depth
    (`hidden_wf`: a hidden lifetime is not live, so the frozen-reached ones are not live). -/
theorem Env.MembersUnexposed_m210C.toLive_m238I {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.MembersUnexposed_m210C D Γ Ω) (hhw : Env.HiddenWf Γ Ω) :
    Env.TrackedUnexposed D (fun _ => Γ.live) (fun _ => Γ.frozen) Ω :=
  Env.TrackedUnexposed.tracked_mono (Env.outerUnexposed_frozen_iff_m238I.mpr h)
    fun _ a ha hn => ⟨Finset.mem_union_left _ ha, fun hm => by
      rcases Finset.mem_union.mp hm with hm | hm
      · exact hn hm
      · exact hhw.not_live a (List.mem_toFinset.mp (Env.reach_subset_hidden Ω _ hm)) ha⟩

/-- **The conclusion of the former row `Env.P3DTransportOpen.p3CallEntry`, from the stored form**
    at the caller's state `Ω`, for every `Φ_b` (m238I). -/
theorem Env.MembersUnexposed_m210C.p3CallEntry_m238I {Γ : BC.LftCtx} {Ω Ω_args Ω_e : Env}
    {Φ_b : Nat → Finset Lifetime} (h : Env.MembersUnexposed_m210C D Γ Ω)
    (hhw : Env.HiddenWf Γ Ω) (hargs_out : Ω_args.outFrames = Ω.outFrames)
    (he_out : Ω_e.outFrames = Ω_args) :
    Env.TrackedUncrossableX D (fun k => if k = 0 then ∅ else Γ.live \ Γ.frozen) Φ_b Ω_e :=
  (Env.TrackedUnexposed.callEntry (L_b := fun k => if k = 0 then ∅ else Γ.live \ Γ.frozen)
    (Φ_b := Φ_b) (h.toLive_m238I hhw) hargs_out he_out
    (fun k a ha _ => by
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false] at ha
      exact Finset.mem_sdiff.mp ha)
    fun _ _ _ _ _ _ _ _ _ _ _ _ htr => by
      rcases htr with ⟨h, -⟩ | ⟨_, -, h, -⟩
      · simp at h
      · simp at h).toX

/-- **The former row `p3CallEntry`, from the field `outerUnexposed`** (round m244B): P3-X at the
    entry of a call body, at the depths `k + 1`, for the caller's live non-frozen lifetimes. -/
theorem Env.SimInvariant.p3CallEntry_m244B {Γ : BC.LftCtx} {Ω Ω_args Ω_e : Env}
    {Φ_b : Nat → Finset Lifetime} (hi : Env.SimInvariant D Δ Γ [] Ω)
    (hargs_out : Ω_args.outFrames = Ω.outFrames) (he_out : Ω_e.outFrames = Ω_args) :
    Env.TrackedUncrossableX D (fun k => if k = 0 then ∅ else Γ.live \ Γ.frozen) Φ_b Ω_e := by
  have hM : Env.MembersUnexposed_m210C D Γ Ω := by
    simpa only [Env.consAnonList_nil] using hi.outerUnexposed
  have hhw : Env.HiddenWf Γ Ω := by
    simpa only [Env.consAnonList_nil] using hi.hiddenWf
  exact hM.p3CallEntry_m238I hhw hargs_out he_out

/-! ### Establishment: the wrapper and a call entry -/

/-- **The stored form at an environment whose frames below the current one hold no mutable
    borrow** (the wrapper environment: one frame, no borrow). -/
theorem Env.MembersUnexposed_m210C.of_noOuterMutBorrow_m238I {Γ : BC.LftCtx} {Ω : Env}
    (h : ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
      (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value), Ω.OutsideCurFrame π →
      Ω.bindings[π.pos]? = some (.named x, root) →
      ¬ Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    Env.MembersUnexposed_m210C D Γ Ω :=
  Env.membersUnexposed_iff_m210C.mpr fun π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr _ =>
    absurd hr (h π x root ℓ α₀ α τ_p_0 τ_p w ho hb)

/- `Env.MembersUnexposed_m210C.of_live_frozen_m238I` and `.freeze_m238I` (a call body's entry):
   `Environment/MembersUnexposedBasic.lean` (low, for the producers). -/

/-! ### The landing carry has its base in the stored clause -/

/-- The per-depth landing clause at the top-level exempt sets, from the stored `loans_landed`. -/
theorem Env.LoansLandedOuter.toD_m238I {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.LoansLandedOuter D Γ Ω) : Env.OuterLoansLandedD D (fun _ => Γ.frozen) Ω := by
  intro k π x root α₀ ho hb hs hn
  have ho' : Ω.curFrame.bindings.length ≤ Call.Env.outOffset k Ω + π.pos := by
    have h₁ := Env.outsideCurFrame_iterate_tuD ho
    have h₂ := Env.curFrame_length_le_outOffset_tuD Ω k
    omega
  have hb' : Ω.bindings[Call.Env.outOffset k Ω + π.pos]? = some (.named x, root) := by
    rw [← Env.iterate_outFrames_getElem?]
    exact hb
  exact h _ x root π.projs α₀ hb' hs ho' (.inr hn)

/-! ### Preservation: the generic current-frame transport, and the all-`⊥` outer frames of KGL -/

/-- **A step keeping the frames below the current one** keeps the stored form when the member
    lifetimes do not grow. -/
theorem Env.MembersUnexposed_m210C.of_outFrames_m238I {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.MembersUnexposed_m210C D Γ Ω) (hout : Ω'.outFrames = Ω.outFrames)
    (hM : Env.memLfts_m210C Γ' Ω' ⊆ Env.memLfts_m210C Γ Ω) :
    Env.MembersUnexposed_m210C D Γ' Ω' :=
  h.of_tracked (fun _ _ hp => hp.of_outFrames_eq hout) hM

/-- **Crate KGL's states**: when every named binding below the current frame is a `⊥` value, the
    stored form holds in every context (no outer borrow is on a folded spine). -/
theorem Env.MembersUnexposed_m210C.of_outerAllBot_m238I {Γ : BC.LftCtx} {Ω : Env}
    (h : ∀ x root, (BC.Binder.named x, root) ∈ Ω.outFrames.bindings → ∃ o τ, root = .bot o τ) :
    Env.MembersUnexposed_m210C D Γ Ω :=
  Env.membersUnexposed_iff_m210C.mpr fun π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr _ hx => by
    rw [Env.bindings_eq_curFrame_append, List.getElem?_append_right ho] at hb
    have hmem : (BC.Binder.named x, root) ∈ Ω.outFrames.bindings := by
      rw [Env.outFrames_bindings]
      exact List.mem_of_getElem? hb
    obtain ⟨o, τ, rfl⟩ := h x root hmem
    cases hP : π.projs with
    | nil =>
        rw [hP] at hr
        cases Read.det hr (.base rfl rfl)
    | cons e P =>
        rw [hP] at hr
        have hsp : Value.FoldedSpineAlong _ π.projs := And.left hx
        rw [hP] at hsp
        obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
        cases o with
        | none =>
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp [Value.childAt] at hc
        | some c' => exact Value.FoldedSpineAlong.not_blocker_m156C hsp (.inl ⟨τ, rfl⟩)

end BorrowCheck.LLBCA

end
