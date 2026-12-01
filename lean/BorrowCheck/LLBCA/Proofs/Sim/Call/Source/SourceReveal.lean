module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.RenamingFrame
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Statements.MatchFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableRename
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXRename
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CarryR262Subst
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedFreeReveal315
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RCarryReveal342
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SynReveal372
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SynSubst372
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step


/-!
# A reveal with its caller-frame transport

`reveal_sim` (`Reorg/Step.lean`) together with the transport of the frames below the current
one, which a reveal in a function body needs (`SourceResult`): the normalization renames them up
to their layout annotations (`rename_caller_frameTransportOn`), policy P rewrites the matched
binding only, and the plain unfold writes in the current frame. To be replaced by an export of
`reveal_sim` (w3).
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

open private bindings_toBC_allValid from BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step

variable {D : BC.DeclCtx}

/-- `reveal_sim`, with the transport of the caller frames. -/
theorem reveal_sim_framed {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {η : Equiv.Perm SymbolicId}
    {p : BC.Place} {i_r i_l n : Nat} {Pi : BC.PathElems} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {υs : List Value}
    {ηs γs : List Lifetime} {φ : Bool} {Ω_r' : BC.Env} {Φ : Nat → Finset Lifetime}
    (hD : D.WellFormed)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds η) p .mut
      (.adt T (αs.map BC.LftVar.ofOpt) τs) ⟨i_r, Pi⟩)
    (hT : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hpl : Place Γ Ω p .mut
      (.adt T n false (some (αs, θ₀)) (τs.map (BC.Ty.substSymbolicIds η.symm)) υs ηs none φ)
      ⟨i_l, BC.PathElems.toLLBCA Pi⟩)
    (hm : Ω.MutablePath ⟨i_l, BC.PathElems.toLLBCA Pi⟩
      (.adt T n false (some (αs, θ₀)) (τs.map (BC.Ty.substSymbolicIds η.symm)) υs ηs none φ))
    (hu : Ω.UnfoldedPath ⟨i_l, BC.PathElems.toLLBCA Pi⟩)
    (hbot : PathElem.bot ∉ BC.PathElems.toLLBCA Pi) (hnd : ηs.Nodup)
    (hfresh : BC.Fresh ηs.length γs Γ.lifetimes)
    (hwrite : BC.Env.Write (Ω.toBCWithSymbolicIds η) ⟨i_r, Pi⟩
      (.cons T n τs (T_d.fieldTypesExists n αs τs (γs.map some))) Ω_r') :
    ∃ (Ω₀ Ω₁ : Env) (θ₁ : BC.Ty) (τs₁ : List BC.Ty) (υs₀ : List Value) (φ₀ : Bool),
      Reorg D Δ Γ Ω Γ Ω₀ ∧ Env.SimInvariantFit D Δ Γ Ω₀ ⟨i_l, BC.PathElems.toLLBCA Pi⟩ γs ∧
      Place Γ Ω₀ p .mut (.adt T n false (some (αs, θ₁)) τs₁ υs₀ γs none φ₀)
        ⟨i_l, BC.PathElems.toLLBCA Pi⟩ ∧
      Ω₀.MutablePath ⟨i_l, BC.PathElems.toLLBCA Pi⟩
        (.adt T n false (some (αs, θ₁)) τs₁ υs₀ γs none φ₀) ∧
      Ω₀.UnfoldedPath ⟨i_l, BC.PathElems.toLLBCA Pi⟩ ∧
      EnvWrite Ω₀ ⟨i_l, BC.PathElems.toLLBCA Pi⟩ (.adt T n true none τs₁ υs₀ [] none false) Ω₁ ∧
      Env.SimInvariant D Δ (Γ.extend γs []) [] Ω₁ ∧
      BC.Env.Subtype D Δ.toBC (Γ.extend γs []) (Ω₁.toBCWithSymbolicIds η) Ω_r' ∧
      BC.Env.ValidLifetimes (Γ.extend γs []) Ω_r' ∧
      (∀ Γ₀ : BC.LftCtx, (∀ a ∈ Γ₀.frozen, a ∈ Γ.lifetimes) →
        (∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) →
        ∀ b ∈ Ω₁.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      FrameTransportOn Γ.frozen Ω.outFrames Ω₁.outFrames ∧
      (∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) → Env.TrackedUnexposed D L Φ Ω
          → Env.KillCarry D Δ L Φ Γ Ω (Γ.extend γs []) Ω₁) ∧
      (∀ L Φ : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) →
        Env.TrackedUnexposed D L Φ Ω → Env.TrackedUnexposed D L Φ Ω₁) ∧
      Env.NCarryR_m262B D Γ.frozen Ω Ω₁ ∧ Env.RCarryB_m342 D Δ Γ.frozen Γ Ω (Γ.extend γs []) Ω₁ ∧
      Env.SynCarry_m372B Γ.frozen Ω Ω₁ := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hw : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hcons ▸ hinv.hiddenWf
  have hva := BC.Ty.ValidLifetimes_adt.mp (access_toBCWithSymbolicIds_valid η hw hhw hacc)
  -- BC's result has valid lifetimes in `Γ ∪ {γ⃗, ∅}`
  have hall : BC.Env.ValidLifetimes (Γ.extend γs []) Ω_r' := by
    have hΓγ : ∀ a, BC.LftLive Γ a → BC.LftLive (Γ.extend γs []) a :=
      fun a ha => (BC.LftCtx.extend_nil_live _ _ a).mpr (.inl ha)
    have hroot : BC.Env.ValidLifetimes (Γ.extend γs []) (Ω.toBCWithSymbolicIds η) := by
      intro x τ hq
      obtain ⟨r, hr, he⟩ := List.mem_map.mp hq
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact BC.Ty.ValidLifetimes.monoLive hΓγ
        ((allValidLifetimes_substSymbolicIds η Γ r.2).mpr (bindings_toBC_allValid hw hhw r.1 r.2 hr))
    have hnew : (BC.Ty.cons T n τs
        (T_d.fieldTypesExists n αs τs (γs.map some))).ValidLifetimes (Γ.extend γs []) :=
      BC.Ty.ValidLifetimes_cons.mpr fun υ hυ =>
        BC.TypeDecl.fieldTypesExists_allLive
          (fun α hα => by
            have h := BC.LftValidV_ofOpt.mp (hva.1 _ (List.mem_map_of_mem hα))
            cases α with
            | none => exact Or.inl rfl
            | some a => exact BC.LftValid_some.mpr (hΓγ a (BC.LftValid_some.mp h)))
          (fun τ hτ => BC.Ty.ValidLifetimes.monoLive hΓγ (hva.2 τ hτ)) n
          (fun γ hγ => by
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hγ
            exact BC.LftValid_some.mpr ((BC.LftCtx.extend_nil_live _ _ a).mpr (.inr ha))) hυ
    exact bcEnvWrite_allValid hwrite hroot hnew
  -- the normalization
  obtain ⟨ρ, hinjρ, hρΓ, hΓρ, hmap, hr₁, hinvn, -⟩ :=
    reveal_normalize hinv (place_envRead hpl) hnd hfresh Env.exposedSubstBack_m258B
  have hpl₁ := Place.substLifetimes_of_injective ρ hinjρ hΓρ hpl
  simp only [Value.substLifetimes, Option.map_some, Option.map_none, hmap] at hpl₁
  have hm₁ := Env.mutablePath_substLifetimes ρ hm
  simp only [Value.substLifetimes, Option.map_some, Option.map_none, hmap] at hm₁
  have hu₁ := Env.unfoldedPath_substLifetimes ρ hu
  have hαρ : (αs.map fun α => α.map ρ) = αs := by
    conv_rhs => rw [← List.map_id αs]
    apply List.map_congr_left
    intro α hα
    have h := BC.LftValidV_ofOpt.mp (hva.1 _ (List.mem_map_of_mem hα))
    cases α with
    | none => rfl
    | some a => simp [hρΓ a (BC.LftCtx.live_sub_lifetimes _ a (BC.LftValid_some.mp h))]
  rw [hαρ] at hpl₁ hm₁
  have hτ₁ : ((τs.map (BC.Ty.substSymbolicIds η.symm)).map
      (BC.Ty.substLifetimes ρ)).map (BC.Ty.substSymbolicIds η) =
      τs.map (BC.Ty.substLifetimes ρ) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro τ _
    simp only [Function.comp_apply]
    rw [symbolicIds_lifetimes_commute, substSymbolicIds_perm_symm]
  /- round m306B (DRF-R, `reports/bc3-wI-m299.md`): DEAD-RIGHT-F at the reveal — a maximal run
     of guarded outer DEAD-RIGHT-F steps (`Env.revealDrf_maxRun_m306B`), keeping `sim_inv`, the
     view, the hidden lifetimes, the anchor pairs, the current frame (so the place), and carrying
     the caller-frame facts, the kill carry, P3-N and its N half (`Env.RevealDrfCarry_m306B`) -/
  have hcurn := Env.lt_curFrame_length_of_findVarPos
    (hpl₁.findVarPos_of_closed hinvn.closedCycles)
  /- round m310B (KD7): the run also takes the RELAXED steps whose crossed hard initial lifetimes
     are frozen in the family `Φ` of the kill carry concluded below
     (`Env.revealDrfU_maxRun_m310B`; at a call's body family `Φ 0` holds the caller lifetimes not
     fresh at the call, e.g. KD7's crossed reservation's `{a, c}`); round m325B: or HIDDEN (C1,
     KD9H), and the steps under the m176C guard (C2, KD10), whose kill carry reads P3-N at the
     source — hence the P3-N premise of the kill-carry conclusion -/
  obtain ⟨Ωd, hrund, -⟩ := Env.revealDrfU_maxRun_m310B (Φ := Φ) hinvn
  obtain ⟨hrdf, hinvd, htod, hhidd, hancd, hcurd, hfrd, hkd, hXd, hNd⟩ :=
    Env.RevealDrfCarryF_m310B.ofRun hinvn hrund
  have hctxd : Env.hctx Γ Ωd = Env.hctx Γ (Ω.substLifetimes ρ) :=
    Env.hctx_congr (fun a => by rw [hhidd]) hancd
  have hpld := hpl₁.congrCur_m306B hinvn.closedCycles hcurd hctxd
  have hmd := hm₁.congrCur_m306B hcurd hcurn
  have hud := hu₁.congrCur_m306B hcurd hcurn
  -- policy P
  obtain ⟨Ω₀, υs₀, φ₀, hr₀, hinv₀, hview₀, hpl₀, hm₀, hu₀, hH₁, hH₂, hout₀, hhid₀, hanc₀,
    hvars₀, hk₀, hdo₀, hdoK₀, hdoV₀, hdoH₀, -⟩ :=
    reveal_fit_prepare_kitO hinvd hpld hmd hud hbot
  -- the plain unfold
  obtain ⟨root, hl, hrd⟩ : ∃ root, Ω₀.lookup i_l = some root ∧
      Read root (BC.PathElems.toLLBCA Pi) (.adt T n false (some (αs, θ₀.substLifetimes ρ))
        ((τs.map (BC.Ty.substSymbolicIds η.symm)).map (BC.Ty.substLifetimes ρ)) υs₀ γs none
          φ₀) := by
    cases place_envRead hpl₀ with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  obtain ⟨out, hwv⟩ := read_write_exists hrd (.adt T n true none
    ((τs.map (BC.Ty.substSymbolicIds η.symm)).map (BC.Ty.substLifetimes ρ)) υs₀ [] none false)
  have hw₁ : EnvWrite Ω₀ ⟨i_l, BC.PathElems.toLLBCA Pi⟩ (.adt T n true none
      ((τs.map (BC.Ty.substSymbolicIds η.symm)).map (BC.Ty.substLifetimes ρ)) υs₀ [] none false)
      (Ω₀.update i_l out) := .base hl hwv rfl
  have hγh : ∀ a ∈ γs, a ∈ Ω₀.hidden := fun a ha =>
    (place_envRead hpl₀).hidden_subset a (by simp [Value.hidden, ha])
  have hsub := unfold_bcEnvSubtype hD hinv hinv₀.core (hview₀.trans htod) hρΓ hacc hT hn hwrite
    hτ₁ hpl₀ hm₀ hu₀ hγh hH₁ hw₁
  have hcc₀ : Ω₀.ClosedCycles := hinv₀.core.closedCycles
  have hcur := Env.lt_curFrame_length_of_findVarPos (hpl₀.findVarPos_of_closed hcc₀)
  /- round m262B: the N half — the normalization is an injective renaming fixing the frozen
     lifetimes (`Env.NCarryR_m262B.substLifetimes_fix_m262B`); policy P and the plain unfold keep
     the frames below and the anchor pairs -/
  have hNR : Env.NCarryR_m262B D Γ.frozen Ω (Ω₀.update i_l out) := by
    have hanc₁ : (Ω₀.update i_l out).anchors.Perm Ω₀.anchors :=
      EnvWrite.anchors_perm_of_anchorList_eq hw₁ (.base hl hrd) (by
        simp [Value.anchorList, Value.folds, foldAnchors])
    exact (((Env.NCarryR_m262B.substLifetimes_fix_m262B hinjρ fun a ha =>
      hρΓ a (BC.LftCtx.live_sub_lifetimes _ a (Γ.frozenLive ha))).trans (hNd _)).trans
      (Env.NCarryR_m262B.of_anchorsEq_m262B (fun _ _ h => h.of_outFrames_eq hout₀) hanc₀)).trans
      (Env.NCarryR_m262B.of_anchorsEq_m262B
        (fun _ _ h => h.of_outFrames_eq (write_outFrames_current hcur hw₁))
        fun p => hanc₁.mem_iff)
  /- round m342B: the reach-tracked carry — the normalization (an injective renaming fixing `Γ`),
     the DEAD-RIGHT-F run (`Env.revealDrfRun_rCarryF_m342`), policy P (frames below kept) and the
     plain unfold (current frame, `γ⃗` revealed into the context) -/
  have hYU : ∀ a ∈ (Ω₀.update i_l out).hidden, a ∈ Ω₀.hidden := by
    intro a ha
    rcases EnvWrite.hidden_mem hw₁ a ha with h | h
    · exact h
    · refine (place_envRead hpl₀).hidden_subset a ?_
      simp only [Value.hidden, List.nil_append] at h ⊢
      exact List.mem_append_right _ h
  have hancU : (Ω₀.update i_l out).anchors.Perm Ω₀.anchors :=
    EnvWrite.anchors_perm_of_anchorList_eq hw₁ (.base hl hrd) (by
      simp [Value.anchorList, Value.folds, foldAnchors])
  have hleU : BC.Ctx.Le (Env.hctx Γ.thaw Ω₀)
      (Env.hctx (Γ.extend γs []).thaw (Ω₀.update i_l out)) := by
    refine Env.hctx_le (BC.Ctx.Le.thaw_extend_of_live
      (fun c hc => BC.LftCtx.mem_extend_nil_constraints.mpr hc) fun x hx => ?_)
      fun _ _ h _ => .inl (hancU.mem_iff.mpr h)
    rcases hx with hx | hx
    · rcases (BC.LftCtx.extend_nil_live Γ γs x).1 hx with h | h
      · exact .inl h
      · exact .inr (hγh x h)
    · exact .inr (hYU x hx)
  have hRB : Env.RCarryB_m342 D Δ Γ.frozen Γ Ω (Γ.extend γs []) (Ω₀.update i_l out) := by
    have hfixρ : ∀ a ∈ Γ.frozen, ρ a = a := fun a ha =>
      hρΓ a (BC.LftCtx.live_sub_lifetimes _ a (Γ.frozenLive ha))
    have hR₁ := Env.RCarryB_m342.substInj_m342 (D := D) (Δ := Δ) (Ξ := Γ) (Ω := Ω) ρ hinjρ hfixρ
    rw [hΓρ] at hR₁
    refine hR₁.trans_m342 (Env.NCarryR_m262B.substLifetimes_fix_m262B hinjρ hfixρ)
      (.ofF_m342 fun L => ?_)
    exact ((Env.revealDrfRun_rCarryF_m342 hinvn hrund L).trans
      (Env.RCarryF_m297A.of_outFrames hout₀ (fun q hq => (hanc₀ q).mp hq) hhid₀
        (Env.hctx_le_of_anchors hhid₀ fun q hq => (hanc₀ q).mpr hq))).trans
      (Env.RCarryF_m297A.of_outFrames (write_outFrames_current hcur hw₁)
        (fun q hq => hancU.mem_iff.mp hq) hYU hleU)
  /- round m372B (goal 3): the per-depth clauses — the normalization (a renaming fixing `Γ`), the
     DEAD-RIGHT-F run (dead-borrow leaves), policy P and the plain unfold (the frames below and the
     anchor pairs kept) -/
  have hSy : Env.SynCarry_m372B Γ.frozen Ω (Ω₀.update i_l out) :=
    (Env.SynCarry_m372B.substLifetimes_m372B ρ fun a ha =>
      hρΓ a (BC.LftCtx.live_sub_lifetimes _ a (Γ.frozenLive ha))).trans
      (((Env.revealDrfRun_synStep_m372B hinvn hrund).trans
        ((Env.SynStep_m372B.of_outFramesAnc_m372B hout₀ fun q hq => (hanc₀ q).mpr hq).trans
          (Env.SynStep_m372B.of_outFramesAnc_m372B (write_outFrames_current hcur hw₁)
            fun q hq => hancU.mem_iff.mpr hq))).toCarry _)
  refine ⟨Ω₀, _, _, _, υs₀, φ₀, hr₁.trans (hrdf.trans hr₀), hinv₀, hpl₀, hm₀, hu₀, hw₁,
    unfold_plain_sim_fit hinv₀ hpl₀ hm₀ hu₀ hbot hw₁ hH₁ hH₂ hk₀ hdo₀ hdoK₀ hdoV₀ hdoH₀
      /- round m252B: `outer_unexposed` after the reveal, from `sim_inv` at the normalized state
         (round m306B: after its DEAD-RIGHT-F run) -/
      (hinvd.unfoldMembers_m252B hpld hout₀ hanc₀ (place_envRead hpl₀) hcur hw₁)
      /- round m354A: `outer_nf_syn` at the fit state, from the normalized state's (policy P keeps
         the frames below and the anchor pairs; anchor-pair targets are hidden) -/
      (hinvd.outerNFSyn_nil_m354A.of_outFramesHid_m354A (congrArg Env.bindings hout₀) subset_rfl
        fun _ _ h hη => Env.chain_of_hidden (fun p hp => (hanc₀ p).mpr hp)
          (fun y z hyz _ => Env.mem_hidden_of_mem_anchors ((hanc₀ (y, z)).mpr hyz)) h hη)
      /- round m367B: `outer_mb_syn` likewise (`frz` kept with the anchor pairs) -/
      (hinvd.outerMbSyn_nil_m367B.of_outFramesHid_m367B (congrArg Env.bindings hout₀) subset_rfl
        (Env.frz_mono_of_anchors subset_rfl fun p hp => (hanc₀ p).mpr hp)
        fun _ _ h hη => Env.chain_of_hidden (fun p hp => (hanc₀ p).mpr hp)
          (fun y z hyz _ => Env.mem_hidden_of_mem_anchors ((hanc₀ (y, z)).mpr hyz)) h hη)
      hinv₀.rbHiddenEq, hsub, hall,
    ?_, ?_, ?_, ?_, hNR, hRB, hSy⟩
  rotate_right
  · /- P3 (round 19): the normalization is an injective renaming fixing `Γ ⊇ L k`
       (`Env.TrackedUncrossable.substLifetimes_fix`); policy P keeps the outer frames, and the
       plain unfold writes in the current frame -/
    intro L Φ hL hP3
    have h₁ := hP3.substLifetimes_fix_m262B (σ := ρ) hinjρ fun k a ha =>
      hρΓ a (BC.LftCtx.live_sub_lifetimes _ a (Γ.frozenLive (hL k ha)))
    exact ((hXd L Φ h₁).of_outFrames_eq hout₀).of_outFrames_eq (write_outFrames_current hcur hw₁)
  rotate_left
  · refine (rename_caller_frameTransportOn hinv hinjρ (fun a ha => hρΓ a (by
      simp [BC.LftCtx.lifetimes, ha]))).trans ?_
    rw [write_outFrames_current hcur hw₁, hout₀]
    exact hfrd.2.toOn _
  · /- the normalization is an injective renaming fixing `Γ`; policy P and the plain unfold
       keep the outer frames, without new hidden lifetimes -/
    intro L hL hP3
    have hLΓ : ∀ k, ∀ a ∈ L k, ρ a = a := fun k a ha =>
      hρΓ a (BC.LftCtx.live_sub_lifetimes _ a (Γ.frozenLive (hL k ha)))
    /- round m325B (C1, C2): the run's kill carry at a family avoiding the hidden lifetimes
       (`Env.HiddenWf.frozenFam_m313C`) and under P3-N at the normalized state -/
    have hP3n := hP3.substLifetimes_fix_m262B (σ := ρ) hinjρ fun k a ha => hLΓ k a ha
    have hLh : ∀ d, ∀ a ∈ L d, a ∉ (Ω.substLifetimes ρ).hidden :=
      (show Env.HiddenWf Γ (Ω.substLifetimes ρ) by
        simpa [Env.consAnonList] using hinvn.hiddenWf).frozenFam_m313C hL
    have hk₁ := Env.KillCarry.substLifetimes (D := D) (Δ := Δ) (Φ := Φ) (Ξ := Γ) (Ω := Ω) ρ hinjρ hLΓ
    rw [hΓρ] at hk₁
    have hY : ∀ a ∈ (Ω₀.update i_l out).hidden, a ∈ Ω₀.hidden := by
      intro a ha
      rcases EnvWrite.hidden_mem hw₁ a ha with h | h
      · exact h
      · refine (place_envRead hpl₀).hidden_subset a ?_
        simp only [Value.hidden, List.nil_append] at h ⊢
        exact List.mem_append_right _ h
    /- the unfolded value has no fold anchor (`ζ = none`): the plain unfold keeps the anchor
       pairs -/
    have hanc₁ : (Ω₀.update i_l out).anchors.Perm Ω₀.anchors :=
      EnvWrite.anchors_perm_of_anchorList_eq hw₁ (.base hl hrd) (by
        simp [Value.anchorList, Value.folds, foldAnchors])
    refine ((hk₁.trans (hkd L hLh hP3n)).trans
      (Env.KillCarry.of_outFrames_eq hout₀ hhid₀ fun q hq => (hanc₀ q).mpr hq)).trans
      (Env.KillCarry.of_outFrames_ctx (write_outFrames_current hcur hw₁)
        (Env.hctx_le (BC.Ctx.Le.thaw_extend_of_live
          (fun c hc => BC.LftCtx.mem_extend_nil_constraints.mpr hc) fun x hx => ?_)
          fun _ _ h _ => .inl (hanc₁.mem_iff.mpr h))
        (fun _ hp => hanc₁.mem_iff.mpr hp) fun _ _ _ _ _ _ _ _ _ ha hn => absurd (hY _ ha) hn)
    rcases hx with hx | hx
    · rcases (BC.LftCtx.extend_nil_live Γ γs x).1 hx with h | h
      · exact .inl h
      · exact .inr (hγh x h)
    · exact .inr (hY x hx)
  intro Γ₀ hΓ₀ hv
  exact Env.varsFrozen_unfoldWrite (place_envRead hpl₀) hw₁
    (BC.PathElems.var_not_mem_toLLBCA Pi)
    (hvars₀ Γ₀ (hfrd.1 Γ₀
      (Env.varsFrozen_substLifetimes_perm ρ (fun a ha => hρΓ a (hΓ₀ a ha)) hv)))

end BorrowCheck.LLBCA.Call

end
