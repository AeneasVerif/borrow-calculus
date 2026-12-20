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

open private bindings_toBC_allValid upHidShortcut_substLifetimes_inj
  from BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step

variable {D : BC.DeclCtx}

/-- `reveal_sim`, with the transport of the caller frames. -/
theorem reveal_sim_framed {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {η : Equiv.Perm SymbolicId}
    {p : BC.Place} {i_r i_l n : Nat} {Pi : BC.PathElems} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {υs : List Value}
    {ηs γs : List Lifetime} {φ : Bool} {Ω_r' : BC.Env} {Φ : Nat → Finset Lifetime}
    (hD : D.WellFormed)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hupHid : Env.UpHidShortcut Γ Ω)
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
      let U := Ω₀.upConstraints.filter fun c => c.shorter ∈ γs.toFinset
      let Γ_u := extendUp Γ γs U
      let Ω_u := Ω₁.withUp (Ω₀.upConstraints \ U)
      Reorg D Δ Γ Ω Γ Ω₀ ∧ Env.SimInvariantFit D Δ Γ Ω₀ ⟨i_l, BC.PathElems.toLLBCA Pi⟩ γs ∧
      Place Γ Ω₀ p .mut (.adt T n false (some (αs, θ₁)) τs₁ υs₀ γs none φ₀)
        ⟨i_l, BC.PathElems.toLLBCA Pi⟩ ∧
      Ω₀.MutablePath ⟨i_l, BC.PathElems.toLLBCA Pi⟩
        (.adt T n false (some (αs, θ₁)) τs₁ υs₀ γs none φ₀) ∧
      Ω₀.UnfoldedPath ⟨i_l, BC.PathElems.toLLBCA Pi⟩ ∧
      EnvWrite Ω₀ ⟨i_l, BC.PathElems.toLLBCA Pi⟩ (.adt T n true none τs₁ υs₀ [] none false) Ω₁ ∧
      Env.SimInvariant D Δ Γ_u [] Ω_u ∧
      BC.Env.Subtype D Δ.toBC Γ_u (Ω_u.toBCWithSymbolicIds η) Ω_r' ∧
      BC.Env.ValidLifetimes Γ_u Ω_r' ∧
      (∀ Γ₀ : BC.LftCtx, (∀ a ∈ Γ₀.frozen, a ∈ Γ.lifetimes) →
        (∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) →
        ∀ b ∈ Ω_u.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      FrameTransportOn Γ.frozen Ω.outFrames Ω_u.outFrames ∧
      (∀ L : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) → Env.TrackedUnexposed D L Φ Ω
          → Env.KillCarry D Δ L Φ Γ Ω Γ_u Ω_u) ∧
      (∀ L Φ : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) →
        Env.TrackedUnexposed D L Φ Ω → Env.TrackedUnexposed D L Φ Ω_u) ∧
      Env.NCarryR_m262B D Γ.frozen Ω Ω_u ∧ Env.RCarryB_m342 D Δ Γ.frozen Γ Ω Γ_u Ω_u ∧
      Env.SynCarry_m372B Γ.frozen Ω Ω_u ∧
      (∃ ρ : Lifetime → Lifetime, Function.Injective ρ ∧ (∀ a ∈ Γ.lifetimes, ρ a = a) ∧
        Ω₀.upConstraints = (Ω.substLifetimes ρ).upConstraints ∧
        (∀ x ∈ Ω₀.hidden, x ∈ (Ω.substLifetimes ρ).hidden) ∧
        (∀ q ∈ Ω₀.anchors, q ∈ (Ω.substLifetimes ρ).anchors)) := by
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
  have hupHid_n : Env.UpHidShortcut Γ (Ω.substLifetimes ρ) := by
    have h := upHidShortcut_substLifetimes_inj hinjρ (hcons ▸ hinv.upWf) hupHid
    rwa [hΓρ] at h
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
  have hupd : Ωd.upConstraints = (Ω.substLifetimes ρ).upConstraints := hfrd.upConstraints_eq
  have hctxd : Env.hctx Γ Ωd = Env.hctx Γ (Ω.substLifetimes ρ) :=
    Env.hctx_congr (fun a => by rw [hhidd]) hancd hupd
  have hpld := hpl₁.congrCur_m306B hinvn.closedCycles hcurd hctxd
  have hmd := hm₁.congrCur_m306B hcurd hcurn
  have hud := hu₁.congrCur_m306B hcurd hcurn
  -- policy P
  obtain ⟨Ω₀, υs₀, φ₀, hr₀, hinv₀, hview₀, hpl₀, hm₀, hu₀, hH₁, hH₂, hout₀, hhid₀, hanc₀,
    hvars₀, hk₀, hdo₀, hdoK₀, hdoV₀, hdoH₀, -, hup₀_eq, hup_υ₀⟩ :=
    reveal_fit_prepare_kitO hinvd hpld hmd hud hbot
  have hup₀_n : Ω₀.upConstraints = (Ω.substLifetimes ρ).upConstraints := hup₀_eq.trans hupd
  have hhid₀_n : ∀ x ∈ Ω₀.hidden, x ∈ (Ω.substLifetimes ρ).hidden := fun x hx =>
    hhidd ▸ hhid₀ x hx
  have hanc₀_n : ∀ q ∈ Ω₀.anchors, q ∈ (Ω.substLifetimes ρ).anchors := fun q hq =>
    (hancd q).mp ((hanc₀ q).mp hq)
  have hupHid₀ : Env.UpHidShortcut Γ Ω₀ := fun β hβ c hc hr => by
    rw [hup₀_n] at hc ⊢
    exact hupHid_n β (hhid₀_n β hβ) c hc (Env.reach_mono_of_anchors subset_rfl hanc₀_n hr)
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
  have hsub := unfold_bcEnvSubtype hD hinv hinv₀.core hinv₀.upWf hupHid₀ (hview₀.trans htod) hρΓ
    hacc hT hn hwrite hτ₁ hpl₀ hm₀ hu₀ hγh hH₁ hw₁
  let U := Ω₀.upConstraints.filter fun c => c.shorter ∈ γs.toFinset
  let Γ_u := extendUp Γ γs U
  let Ω_u := (Ω₀.update i_l out).withUp (Ω₀.upConstraints \ U)
  have hU_valid : ∀ c ∈ U, c.shorter ∈ γs.toFinset ∧ c.longer ∈ Γ.live := fun c hc => by
    obtain ⟨hc₀, hcs⟩ := Finset.mem_filter.mp hc
    exact ⟨hcs, (hinv₀.upWf.1 c hc₀).2⟩
  have hall_u : BC.Env.ValidLifetimes Γ_u Ω_r' := by
    intro x τ hm
    exact BC.Ty.ValidLifetimes.monoLive (fun a ha => by
      change a ∈ Γ_u.live
      rw [extendUp_live hU_valid, Finset.mem_union, List.mem_toFinset]
      exact (BC.LftCtx.extend_nil_live Γ γs a).mp ha) (hall x τ hm)
  have hcc₀ : Ω₀.ClosedCycles := hinv₀.core.closedCycles
  have hcur := Env.lt_curFrame_length_of_findVarPos (hpl₀.findVarPos_of_closed hcc₀)
  /- round m262B: the N half — the normalization is an injective renaming fixing the frozen
     lifetimes (`Env.NCarryR_m262B.substLifetimes_fix_m262B`); policy P and the plain unfold keep
     the frames below and the anchor pairs -/
  have houtU : Ω_u.outFrames = Ω₀.outFrames := by
    change (Ω₀.update i_l out).outFrames = Ω₀.outFrames
    exact write_outFrames_current hcur hw₁
  have hNR : Env.NCarryR_m262B D Γ.frozen Ω Ω_u := by
    have hanc₁ : Ω_u.anchors.Perm Ω₀.anchors := by
      change (Ω₀.update i_l out).anchors.Perm Ω₀.anchors
      exact EnvWrite.anchors_perm_of_anchorList_eq hw₁ (.base hl hrd) (by
        simp [Value.anchorList, Value.folds, foldAnchors])
    exact (((Env.NCarryR_m262B.substLifetimes_fix_m262B hinjρ fun a ha =>
      hρΓ a (BC.LftCtx.live_sub_lifetimes _ a (Γ.frozenLive ha))).trans (hNd _)).trans
      (Env.NCarryR_m262B.of_anchorsEq_m262B (fun _ _ h => h.of_outFrames_eq hout₀) hanc₀)).trans
      (Env.NCarryR_m262B.of_anchorsEq_m262B
        (fun _ _ h => h.of_outFrames_eq houtU)
        fun p => hanc₁.mem_iff)
  /- round m342B: the reach-tracked carry — the normalization (an injective renaming fixing `Γ`),
     the DEAD-RIGHT-F run (`Env.revealDrfRun_rCarryF_m342`), policy P (frames below kept) and the
     plain unfold (current frame, `γ⃗` revealed into the context) -/
  have hYU : ∀ a ∈ Ω_u.hidden, a ∈ Ω₀.hidden := by
    intro a ha
    rcases EnvWrite.hidden_mem hw₁ a ha with h | h
    · exact h
    · refine (place_envRead hpl₀).hidden_subset a ?_
      simp only [Value.hidden, List.nil_append] at h ⊢
      exact List.mem_append_right _ h
  have hancU : Ω_u.anchors.Perm Ω₀.anchors := by
    change (Ω₀.update i_l out).anchors.Perm Ω₀.anchors
    exact EnvWrite.anchors_perm_of_anchorList_eq hw₁ (.base hl hrd) (by
      simp [Value.anchorList, Value.folds, foldAnchors])
  have hmemH : ∀ a, a ∈ Ω₀.hidden ↔ a ∈ (Ω₀.update i_l out).hidden ∨ a ∈ γs := fun a => by
    have hp := hw₁.hidden_perm (place_envRead hpl₀)
    constructor
    · intro ha
      have hm' : a ∈ (Ω₀.update i_l out).hidden ++
          (Value.adt T n false (some (αs, θ₀.substLifetimes ρ))
            ((τs.map (BC.Ty.substSymbolicIds η.symm)).map (BC.Ty.substLifetimes ρ))
            υs₀ γs none φ₀).hidden := by
        rw [hp.mem_iff]; exact List.mem_append_left _ ha
      rcases List.mem_append.mp hm' with h1 | h2
      · exact .inl h1
      · simp only [Value.hidden, List.mem_append] at h2
        rcases h2 with hγ | hυ
        · exact .inr hγ
        · have hm2 : a ∈ Ω₀.hidden ++
              (Value.adt T n true none
                ((τs.map (BC.Ty.substSymbolicIds η.symm)).map (BC.Ty.substLifetimes ρ))
                υs₀ [] none false).hidden := List.mem_append_right _ (by simp [Value.hidden, hυ])
          rw [← hp.mem_iff] at hm2
          rcases List.mem_append.mp hm2 with h1 | h2
          · exact .inl h1
          · exact .inl (Env.mem_hidden_of_lookup (Env.lookup_update_self hl) a
              (hwv.readback.hidden_subset a (by simp [Value.hidden, hυ])))
    · rintro (h1 | h2)
      · exact hYU a h1
      · exact hγh a h2
  have hfU : (γs, (none : Option Lifetime)) ∈ Ω₀.folds := by
    obtain ⟨⟨b, r⟩, hget, he⟩ := Option.map_eq_some_iff.mp hl
    cases he
    exact Env.mem_folds_of_mem_bindings (List.mem_of_getElem? hget)
      (hrd.folds_subset _ (by simp [Value.folds]))
  have hthaw_eq : Γ_u.thaw = extendUp Γ.thaw γs U := by
    apply BC.LftCtx.ext
    · change (extendUp Γ γs U).live = (extendUp Γ.thaw γs U).live
      rw [extendUp_live hU_valid, extendUp_live (Γ := Γ.thaw) hU_valid]; rfl
    · change (∅ : Finset Lifetime) = (extendUp Γ.thaw γs U).frozen
      rw [extendUp_frozen (Γ := Γ.thaw) hU_valid]; rfl
    · ext c
      change c ∈ (extendUp Γ γs U).constraints ↔ c ∈ (extendUp Γ.thaw γs U).constraints
      rw [mem_extendUp_constraints hU_valid, mem_extendUp_constraints (Γ := Γ.thaw) hU_valid]; rfl
  have hleU : BC.Ctx.Le (Env.hctx Γ.thaw Ω₀) (Env.hctx Γ_u.thaw Ω_u) := by
    rw [hthaw_eq]
    dsimp only [Ω_u, U]
    rw [extendUp_hctx_eq (Γ := Γ.thaw) (Ω' := Ω₀.update i_l out)
      (hinv₀.core.hiddenWf.of_live fun _ h => h)
      (Env.UpWf.of_live_constraints_eq (Γ₁ := Γ) (Γ₂ := Γ.thaw) rfl rfl hinv₀.upWf)
      hfU hmemH (fun p => hancU.mem_iff)]
    exact BC.Ctx.Le.refl _
  have hup_d₀ : ∀ c ∈ Ωd.upConstraints, c.shorter ∈ Ωd.hidden → c.longer ∈ Γ.live →
      c.longer ∉ Ωd.hidden →
      BC.LftLe (Env.hctx Γ.thaw Ω₀) (some c.shorter) (some c.longer) := fun c hc _ hcl hcnh =>
    Env.lftLe_hctx_of_mem_up (hup₀_eq.symm ▸ hc)
      (List.mem_toFinset.mp (hinv₀.upWf.1 c (hup₀_eq.symm ▸ hc)).1) hcl
      (fun hm => hcnh (hhid₀ _ hm))
  have hRB : Env.RCarryB_m342 D Δ Γ.frozen Γ Ω Γ_u Ω_u := by
    have hfixρ : ∀ a ∈ Γ.frozen, ρ a = a := fun a ha =>
      hρΓ a (BC.LftCtx.live_sub_lifetimes _ a (Γ.frozenLive ha))
    have hR₁ := Env.RCarryB_m342.substInj_m342 (D := D) (Δ := Δ) (Ξ := Γ) (Ω := Ω) ρ hinjρ hfixρ
    rw [hΓρ] at hR₁
    refine hR₁.trans_m342 (Env.NCarryR_m262B.substLifetimes_fix_m262B hinjρ hfixρ)
      (.ofF_m342 fun L => ?_)
    exact ((Env.revealDrfRun_rCarryF_m342 hinvn hrund L).trans
      (Env.RCarryF_m297A.of_outFrames hout₀ (fun q hq => (hanc₀ q).mp hq) hhid₀
        (Env.hctx_le_of_anchors hhid₀ (fun q hq => (hanc₀ q).mpr hq) hup_d₀))).trans
      (Env.RCarryF_m297A.of_outFrames houtU
        (fun q hq => hancU.mem_iff.mp hq) hYU hleU)
  /- round m372B (goal 3): the per-depth clauses — the normalization (a renaming fixing `Γ`), the
     DEAD-RIGHT-F run (dead-borrow leaves), policy P and the plain unfold (the frames below and the
     anchor pairs kept) -/
  have hSy : Env.SynCarry_m372B Γ.frozen Ω Ω_u :=
    (Env.SynCarry_m372B.substLifetimes_m372B ρ fun a ha =>
      hρΓ a (BC.LftCtx.live_sub_lifetimes _ a (Γ.frozenLive ha))).trans
      (((Env.revealDrfRun_synStep_m372B hinvn hrund).trans
        ((Env.SynStep_m372B.of_outFramesAnc_m372B hout₀ fun q hq => (hanc₀ q).mpr hq).trans
          (Env.SynStep_m372B.of_outFramesAnc_m372B houtU
            fun q hq => hancU.mem_iff.mpr hq))).toCarry _)
  refine ⟨Ω₀, _, _, _, υs₀, φ₀, hr₁.trans (hrdf.trans hr₀), hinv₀, hpl₀, hm₀, hu₀, hw₁,
    unfold_plain_sim_fit hinv₀ hpl₀ hm₀ hu₀ hbot hw₁ hH₁ hH₂ hk₀ hdo₀ hdoK₀ hdoV₀ hdoH₀
      /- round m252B: `outer_unexposed` after the reveal, from `sim_inv` at the normalized state
         (round m306B: after its DEAD-RIGHT-F run) -/
      (hinvd.unfoldMembers_m252B hpld hout₀ hanc₀ (place_envRead hpl₀) hcur hw₁)
      /- round m354A: `outer_nf_syn` at the fit state, from the normalized state's (policy P keeps
         the frames below and the anchor pairs; anchor-pair targets are hidden) -/
      (hinvd.outerNFSyn_nil_m354A.of_outFramesHid_m354A (congrArg Env.bindings hout₀) subset_rfl
        (Env.frz_mono_of_anchors subset_rfl fun p hp => (hanc₀ p).mpr hp)
        fun _ _ h hη => Env.chain_of_hidden (fun p hp => (hanc₀ p).mpr hp)
          (fun y z hyz _ => Env.mem_hidden_of_mem_anchors ((hanc₀ (y, z)).mpr hyz)) h hη)
      /- round m367B: `outer_mb_syn` likewise (`frz` kept with the anchor pairs) -/
      (hinvd.outerMbSyn_nil_m367B.of_outFramesHid_m367B (congrArg Env.bindings hout₀) subset_rfl
        (Env.frz_mono_of_anchors subset_rfl fun p hp => (hanc₀ p).mpr hp)
        fun _ _ h hη => Env.chain_of_hidden (fun p hp => (hanc₀ p).mpr hp)
          (fun y z hyz _ => Env.mem_hidden_of_mem_anchors ((hanc₀ (y, z)).mpr hyz)) h hη)
      hinv₀.rbHiddenEq hupHid₀ (fun c hc => hup_υ₀ c (Finset.mem_sdiff.mp hc).1),
    hsub, hall_u,
    ?_, ?_, ?_, ?_, hNR, hRB, hSy, ⟨ρ, hinjρ, hρΓ, hup₀_n, hhid₀_n, hanc₀_n⟩⟩
  rotate_right
  · /- P3 (round 19): the normalization is an injective renaming fixing `Γ ⊇ L k`
       (`Env.TrackedUncrossable.substLifetimes_fix`); policy P keeps the outer frames, and the
       plain unfold writes in the current frame -/
    intro L Φ hL hP3
    have h₁ := hP3.substLifetimes_fix_m262B (σ := ρ) hinjρ fun k a ha =>
      hρΓ a (BC.LftCtx.live_sub_lifetimes _ a (Γ.frozenLive (hL k ha)))
    exact ((hXd L Φ h₁).of_outFrames_eq hout₀).of_outFrames_eq houtU
  rotate_left
  · refine (rename_caller_frameTransportOn hinv hinjρ (fun a ha => hρΓ a (by
      simp [BC.LftCtx.lifetimes, ha]))).trans ?_
    change FrameTransportOn Γ.frozen (Ω.substLifetimes ρ).outFrames (Ω₀.update i_l out).outFrames
    rw [write_outFrames_current hcur hw₁, hout₀]
    exact hfrd.2.1.toOn _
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
    refine ((hk₁.trans (hkd L hLh hP3n)).trans
      (Env.KillCarry.of_outFrames_eq hout₀ hhid₀ (fun q hq => (hanc₀ q).mpr hq) hup_d₀)).trans
      (Env.KillCarry.of_outFrames_ctx houtU hleU
        (fun _ hp => hancU.mem_iff.mpr hp) fun _ _ _ _ _ _ _ _ _ ha hn => absurd (hYU _ ha) hn)
  intro Γ₀ hΓ₀ hv
  exact show ∀ b ∈ (Ω₀.update i_l out).bindings, ∀ {P name w}, Read b.2 P (.var name w) →
      w.Frozen Γ₀ from
    Env.varsFrozen_unfoldWrite (place_envRead hpl₀) hw₁
      (BC.PathElems.var_not_mem_toLLBCA Pi)
      (hvars₀ Γ₀ (hfrd.1 Γ₀
        (Env.varsFrozen_substLifetimes_perm ρ (fun a ha => hρΓ a (hΓ₀ a ha)) hv)))

end BorrowCheck.LLBCA.Call

end
