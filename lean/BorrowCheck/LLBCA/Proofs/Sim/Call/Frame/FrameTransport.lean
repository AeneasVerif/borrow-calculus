module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Support.SupportedPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.PreparationFrame
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.MetadataChoice
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ExitP3X
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.G19Entry384

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Proof-only: the BC view of an environment up to the layout annotations of its values. -/
def BCEnvSkel (Ω : BC.Env) : List (String × BC.Ty) :=
  Ω.bindings.map fun p => (p.1, BC.Ty.skel p.2)

private theorem bindingsToBC_of_namedImage {xs ys : List (Binder × Value)}
    (h : List.Forall₂ NamedImage xs ys) :
    (bindingsToBC ys).map (fun p => (p.1, BC.Ty.skel p.2)) =
      (bindingsToBC xs).map (fun p => (p.1, BC.Ty.skel p.2)) := by
  induction h with
  | nil => rfl
  | @cons p q ps qs hpq _ ih =>
      obtain ⟨b, v⟩ := p
      obtain ⟨b', w⟩ := q
      obtain ⟨hb, hnamed⟩ := hpq
      simp only at hb
      subst hb
      cases b with
      | anon => simpa [bindingsToBC] using ih
      | named x =>
          have hto := (hnamed (by simp)).1.skel
          simp only at hto
          simp only [bindingsToBC, List.filterMap_cons, List.map_cons] at ih ⊢
          rw [hto, ih]

private theorem related_curFrame_bindings {R : (Binder × Value) → (Binder × Value) → Prop} :
    ∀ {es es' : List EnvElem}, (Env.mk es ∅).frames = (Env.mk es' ∅).frames →
      List.Forall₂ R (Env.mk es ∅).bindings (Env.mk es' ∅).bindings →
      List.Forall₂ R (Env.mk es ∅).curFrame.bindings (Env.mk es' ∅).curFrame.bindings
  | [], [], _, _ => .nil
  | [], _ :: _, hf, _ => by simp [Env.frames] at hf
  | _ :: _, [], hf, _ => by simp [Env.frames] at hf
  | .frame :: _, .frame :: _, _, _ => .nil
  | .frame :: _, .binding _ _ :: _, hf, _ => by simp [Env.frames] at hf
  | .binding _ _ :: _, .frame :: _, hf, _ => by simp [Env.frames] at hf
  | .binding _ _ :: es, .binding _ _ :: es', hf, hr => by
      cases hr with
      | cons hhead htail =>
          exact .cons hhead (related_curFrame_bindings (es := es) (es' := es')
            (by simpa [Env.frames] using hf) htail)

/-- The current frames have the same BC view up to layout annotations. -/
theorem FrameTransport.toBC_skel {Ω Ω' : Env} (h : FrameTransport Ω Ω') :
    BCEnvSkel Ω'.toBC = BCEnvSkel Ω.toBC := by
  cases Ω with
  | mk es _ =>
      cases Ω' with
      | mk es' _ =>
          simp only [Env.toBC, BCEnvSkel]
          exact bindingsToBC_of_namedImage (related_curFrame_bindings h.frames h.bindings)

/-- A checked root replacement keeps the hidden list of every binding. -/
theorem CheckBinding.forall₂_hidden {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {v' : Value}
    (h : CheckBinding D Δ Γ Ω i v') :
    List.Forall₂ (fun p q : Binder × Value => q.2.hidden = p.2.hidden)
      Ω.bindings (Ω.update i v').bindings := by
  obtain ⟨b, old, hget, -, -, -, -, -, -, hh, -, -⟩ := h
  rw [Env.bindings_update Ω i v' hget]
  exact forall₂_hidden_set hget hh

/-- A checked refinement step keeps the hidden list of every binding. -/
theorem DirectRefine.forall₂_hidden {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : DirectRefine D Δ Γ Ω Ω') :
    List.Forall₂ (fun p q : Binder × Value => q.2.hidden = p.2.hidden)
      Ω.bindings Ω'.bindings := by
  cases h with
  | physical hlook _ _ _ hcheck hw =>
      rw [hw.root_eq hlook]
      exact CheckBinding.forall₂_hidden hcheck
  | initial hlook _ _ _ _ hcheck hw =>
      rw [hw.root_eq hlook]
      exact CheckBinding.forall₂_hidden hcheck
  | current hlook _ _ _ _ _ hcheck hw =>
      rw [hw.root_eq hlook]
      exact CheckBinding.forall₂_hidden hcheck
  | cyclic hlook _ hcheck _ _ _ hw =>
      rw [hw.root_eq hlook]
      exact CheckBinding.forall₂_hidden hcheck

/-- Checked refinement keeps the hidden list of every binding. -/
theorem Refine.forall₂_hidden {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Refine D Δ Γ Ω Ω') :
    List.Forall₂ (fun p q : Binder × Value => q.2.hidden = p.2.hidden)
      Ω.bindings Ω'.bindings := by
  induction h with
  | refl he =>
      rw [he]
      exact forall₂_hidden_refl _
  | step hd _ ih => exact forall₂_hidden_trans (DirectRefine.forall₂_hidden hd) ih

private theorem forall₂_of_getElem?_rel {R : Binder × Value → Binder × Value → Prop} :
    ∀ {xs ys : List (Binder × Value)}, (∀ i : Nat, Option.Rel R xs[i]? ys[i]?) →
      List.Forall₂ R xs ys
  | [], [], _ => .nil
  | x :: xs, y :: ys, h => by
      have h0 := h 0
      simp only [List.getElem?_cons_zero] at h0
      cases h0 with
      | some hxy => exact .cons hxy (forall₂_of_getElem?_rel fun i => h (i + 1))
  | [], y :: ys, h => by
      have h0 := h 0
      simp only [List.getElem?_nil, List.getElem?_cons_zero] at h0
      cases h0
  | x :: xs, [], h => by
      have h0 := h 0
      simp only [List.getElem?_nil, List.getElem?_cons_zero] at h0
      cases h0

private theorem optionRel_map {α : Type} {R S : α → α → Prop} {a b : Option α}
    (h : Option.Rel R a b) (f : ∀ x y, R x y → S x y) : Option.Rel S a b := by
  cases h with
  | none => exact .none
  | some hr => exact .some (f _ _ hr)

private theorem optionRel_zip₃ {α : Type} {R₁ R₂ R₃ S : α → α → Prop} {a b : Option α}
    (h₁ : Option.Rel R₁ a b) (h₂ : Option.Rel R₂ a b) (h₃ : Option.Rel R₃ a b)
    (f : ∀ x y, R₁ x y → R₂ x y → R₃ x y → S x y) : Option.Rel S a b := by
  cases h₁ with
  | none => exact .none
  | some hr₁ =>
      cases h₂ with
      | some hr₂ =>
          cases h₃ with
          | some hr₃ => exact .some (f _ _ hr₁ hr₂ hr₃)

private theorem optionRel_trans {α : Type} {R₁ R₂ S : α → α → Prop} {a b c : Option α}
    (h₁ : Option.Rel R₁ a b) (h₂ : Option.Rel R₂ b c)
    (f : ∀ x y z, R₁ x y → R₂ y z → S x z) : Option.Rel S a c := by
  cases h₁ with
  | none =>
      cases h₂ with
      | none => exact .none
  | some hr₁ =>
      cases h₂ with
      | some hr₂ => exact .some (f _ _ _ hr₁ hr₂)

/-- A match preparation keeps the initial lifetimes of every binding: initial-view refinement
    only lowers shared-borrow initial views, and cyclic refinement keeps the BC view and the
    shared-loan visibility along the spines (`CyclicRepr.initLfts_eq`). -/
theorem preparation_initLfts {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : MatchPreparation D Δ Γ Ω Ω') :
    ∀ i : Nat, Option.Rel (fun p q : Binder × Value => q.2.initLfts = p.2.initLfts)
      Ω.bindings[i]? Ω'.bindings[i]? := by
  induction h with
  | initial h =>
      exact fun i => optionRel_map (h.views i) fun _ _ hr => InitialViews.initLfts_eq hr.2
  | cyclic h =>
      exact fun i => optionRel_zip₃ (h.views i) (h.spineVis i) (h.images i)
        fun _ _ hr hs hi => CyclicRepr.initLfts_eq hr.2 hs hi.2
  | trans h₁ h₂ ih₁ ih₂ =>
      exact fun i => optionRel_trans (ih₁ i) (ih₂ i) fun _ _ _ hr hr' => hr'.trans hr

theorem preparation_frameTransport {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : SupportedMatchPreparation D Δ Γ Ω Ω') :
    FrameTransport Ω Ω' :=
  ⟨(refine_frames h.preparation.refinement).symm,
    forall₂_of_getElem?_rel fun i =>
      optionRel_zip₃ (preparation_bindingImages h.preparation i)
        (preparation_initLfts h.preparation i) (preparation_initLfts h.preparation i)
        fun _ _ himg hinit _ => ⟨himg.1, fun _ => ⟨ViewImage.of_eq himg.2, hinit⟩⟩⟩

theorem cleanup_frameTransport {Ω Ω' : Env}
    (h : Ω'.outFrames = Ω.outFrames.dropDeadHidden) :
    FrameTransport Ω.outFrames Ω'.outFrames := by
  rw [h]
  exact FrameTransport.dropDeadHidden Ω.outFrames

/-- `Env.EndPinsExitCarry` from the End-exit live steps carrying the caller kill-steps, run with
    BC's `endable` of the roots in `E` (`Env.KillCarry.endPinsExitOF`, w3 rounds 20c–21: the
    final kit from the outer forms at the pass's entry, no `kitTODO`), with P3-X transported
    across the exit pins. Round m118A: the carry for the families with ACT-TU⁺ at the pass's entry
    (the split step contract `Env.ExitLiveStepCarryE_m115I`); round m133A: for the families with
    P3-X at the pass's entry (design KEEP, no threaded fact). -/
theorem Env.EndPinsExitCarry.of_stepCarry {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx}
    {F : Finset Lifetime} {E : String → Prop}
    (hlc : Env.ExitLiveStepCarryE_m115I D Δ Γ E (fun _ _ => True))
    (hpin : Env.PinStable Γ (Env.CurAnchHard_m205B Γ E))
    (hF : F ⊆ Γ.frozen) : Env.EndPinsExitCarry D Δ Γ₀ F Γ E := by
  intro Ω hpend hpre hk hou hnf hmb hrb hlo hplo hks hfv hp2v hend hvars hof Fz hfz hosv hcr hcov
  obtain ⟨Ω₁, hr, hs, hto, hft, hhid, hv, hkc, htu, hanc, htuN, hrf, hS, hup⟩ :=
    Env.KillCarry.endPinsExitOF (Γ₀ := Γ₀) (F := F) hlc hpin hF (fun _ _ _ => trivial) Ω hpend hpre
      hk hou hnf hmb hrb hlo hplo hks hfv hp2v hend hvars hof Fz hfz hosv hcr hcov
  exact ⟨Ω₁, hr, hs, hto, hft, hhid, hv,
    fun L Φ hL hP3 => hkc L Φ (fun k a ha => ⟨hL k ha, trivial⟩) hP3, htu, hanc, htuN, hrf, hS,
    hup⟩

/-- The lifetime-ending reorganization from the relaxed endability (the fresh-lifetime End of
    Eval-CallPtr-Body-Return), with the caller-image facts. Under a non-endable root, the pin
    premises need R1′ (`hR1'`) and `hdying` (`Env.DyingLoansIfHard`, `reports/bc3-inv-g19.md`
    §3.2), and the walk of the exit pass the current frame's anchor form (`hca`,
    `Env.CurAnchIfHard_m201I`, round m205B, plan 7c′ step E). -/
theorem reorganization_endLifetimes_frameTransport_of
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {Alpha : Finset Lifetime} {Ω : Env} {Ω_r : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hendable : Env.EndableOrNoHard D Δ (Γ.kill Alpha)
      (Env.hctx (Γ.kill Alpha) Ω) Ω)
    (hend : BC.Env.EndLifetimes D (Γ.kill Alpha) Ω.toBC Ω_r)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀)
    (hR1' : Env.VisibleHiddenProtIfHard D Δ (Γ.kill Alpha) Ω)
    (hdying : Env.DyingLoansIfHard D Δ (Γ.kill Alpha) Ω)
    (hca : Env.CurAnchIfHard_m201I D Δ (Γ.kill Alpha) Ω)
    (hG19 : ReorgEnd.G19RunIfHard_m384A D Δ Γ Alpha Ω)
    (hPin : ReorgEnd.PinIfHard_m447A D Δ Γ Alpha Ω) :
    ∃ Ω', Reorg D Δ Γ Ω (Γ.endLifetimes Alpha) Ω' ∧
      Env.SimInvariant D Δ (Γ.endLifetimes Alpha) [] Ω' ∧ Ω'.toBC = Ω_r ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport Ω.outFrames Ω'.outFrames ∧
      (∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) → (∀ k, Γ₀.frozen ⊆ Φ k) →
          Env.TrackedUnexposed D L Φ Ω →
          Env.KillCarry D Δ L Φ Γ Ω (Γ.endLifetimes Alpha) Ω' ∧
            Env.TrackedUnexposed D L Φ Ω') ∧
      Env.NCarryR_m262B D Γ.frozen Ω Ω' ∧ (∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) ∧
      (∀ L : Finset Lifetime, L ⊆ Γ.frozen →
        Env.RCarryG_m342 D Δ L Γ Ω (Γ.endLifetimes Alpha) Ω') ∧
      Env.SynCarry_m372B Γ.frozen Ω Ω' ∧
      Ω'.upConstraints = Ω.upConstraints ∧
      (∀ p ∈ Ω'.anchors, p ∈ Ω.anchors) :=
  reorganization_endLifetimes_caller_framed_of hf hinv hgroup hup_live hendable hend hvars
    (fun E => Env.EndPinsExitCarry.of_stepCarry
      (Env.exitLiveStepCarryE_all E (Env.curAnchPassStable_m211B _ _ _ E))
      (Env.curAnchHard_pinStable_m211B _ E)
      (by rw [BC.LftCtx.endLifetimes, hgroup.killSet_frozen])) hR1' hdying hca hG19 hPin

/-- **The lifetime-ending reorganization from BC's endability**, with the caller-image facts (the
    regular End): BC's `endable(kill(Γ, Α), toBC Ω)` (`hall`) gives the relaxed endability of the
    roots (`Env.SimInvariant.endableOrNoHard_of_toBC`) and LLBCα endability
    (`Env.SimInvariant.endable_of_toBC`), which gives the pin premises R1′ and `hdying`
    (`Endable.visibleHiddenProtIfHard`, `Endable.dyingLoansIfHard`); then
    `reorganization_endLifetimes_frameTransport_of`.
    The run reaches `Ω'` with `sim_inv` at `Γ.endLifetimes Alpha`, the BC image `Ω_r`, the var
    payloads frozen in `Γ₀`, the outer frames transported, and the caller kill steps carried for
    every tracked family `L ⊆ Γ.frozen` outside per-depth frozen sets `Φ ⊇ Γ₀.frozen`. Open
    dependencies (rounds 31–32, `getUsedConstants` walk): those of B8
    (`Env.TrackedUncrossable.endPhase_TODO`'s docstring) and of the exit pins' carry
    (round m120A: `Env.actTUExitStable_m118A`, the former `Env.exitStep_outerKillCarry_TODO`, is
    proved; round m133A: no fact is threaded, the activated WRAP / ActNORM carries read the row
    `crossGapTracked_m131A`, deleted in round m213A: they read the kept form), `Env.ExitWrapVStep.carry_TODO`,
    `Env.exitLive_arlOther_TODO`, `Env.arlPath_deadClause_adtRest_TODO` and w3's exit-walk
    residues `Env.exitLiveWalk_actOther_res`, `exitLiveWalk_arlNonStruct_crossOther`,
    `exitLiveWalk_arlNonStruct_crossWrapRes`, `exitLiveWalk_arlNormCross`,
    `exitLiveWalk_folded_otherRes`. -/
theorem reorganization_endLifetimes_frameTransport
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {Alpha : Finset Lifetime} {Ω : Env} {Ω_r : BC.Env}
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hall : BC.Env.Endable D Δ.toBC (Γ.kill Alpha) Ω.toBC)
    (hend : BC.Env.EndLifetimes D (Γ.kill Alpha) Ω.toBC Ω_r)
    (hvars : ∀ b ∈ Ω.bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∃ Ω', Reorg D Δ Γ Ω (Γ.endLifetimes Alpha) Ω' ∧
      Env.SimInvariant D Δ (Γ.endLifetimes Alpha) [] Ω' ∧ Ω'.toBC = Ω_r ∧
      (∀ b ∈ Ω'.bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      FrameTransport Ω.outFrames Ω'.outFrames ∧
      (∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) → (∀ k, Γ₀.frozen ⊆ Φ k) →
          Env.TrackedUnexposed D L Φ Ω →
          Env.KillCarry D Δ L Φ Γ Ω (Γ.endLifetimes Alpha) Ω' ∧
            Env.TrackedUnexposed D L Φ Ω') ∧
      Env.NCarryR_m262B D Γ.frozen Ω Ω' ∧ (∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) ∧
      (∀ L : Finset Lifetime, L ⊆ Γ.frozen →
        Env.RCarryG_m342 D Δ L Γ Ω (Γ.endLifetimes Alpha) Ω') ∧
      Env.SynCarry_m372B Γ.frozen Ω Ω' ∧
      Ω'.upConstraints = Ω.upConstraints ∧
      (∀ p ∈ Ω'.anchors, p ∈ Ω.anchors) :=
  have hE : Endable D Δ (Γ.kill Alpha) Ω := Env.SimInvariant.endable_of_toBC
    (by simpa [Env.consAnonList] using hinv.core.wellFormedAndLive) hgroup hinv.varFrozen hall
  reorganization_endLifetimes_frameTransport_of hf hinv hgroup hup_live
    (hinv.endableOrNoHard_of_toBC hgroup hall) hend hvars
    (Endable.visibleHiddenProtIfHard hE) (Endable.dyingLoansIfHard hE)
    (Endable.curAnchIfHard_m201I hE) (Endable.g19RunIfHard_m384A hinv hgroup hup_live hE)
    (Endable.pinIfHard_m447A hinv hgroup hup_live hE)

end BorrowCheck.LLBCA.Call
