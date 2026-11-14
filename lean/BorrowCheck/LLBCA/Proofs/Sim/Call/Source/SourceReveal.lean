module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Step
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.RenamingFrame
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Statements.MatchFraming
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableRename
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
theorem reveal_sim_framed {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {η : Equiv.Perm SymbolId}
    {p : BC.Place} {i_r i_l n : Nat} {Pi : BC.PathElems} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {θ₀ : BC.Value} {τs : List BC.Value} {υs : List Value}
    {ηs γs : List Lifetime} {φ : Bool} {Ω_r' : BC.Env} (hD : D.WellFormed)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.EnvAccess Γ (Ω.toBCWithSymbols η) p .mut
      (.adt T (αs.map BC.LftVar.ofOpt) τs) ⟨i_r, Pi⟩)
    (hT : D.HasTypeDecl T T_d) (hn : n < T_d.constructors.length)
    (hpl : Place Γ Ω p .mut
      (.adt T n false (some (αs, θ₀)) (τs.map (BC.Value.substSymbols η.symm)) υs ηs none φ)
      ⟨i_l, BC.PathElems.toLLBCA Pi⟩)
    (hm : Ω.MutablePath ⟨i_l, BC.PathElems.toLLBCA Pi⟩
      (.adt T n false (some (αs, θ₀)) (τs.map (BC.Value.substSymbols η.symm)) υs ηs none φ))
    (hu : Ω.UnfoldedPath ⟨i_l, BC.PathElems.toLLBCA Pi⟩)
    (hbot : PathElem.bot ∉ BC.PathElems.toLLBCA Pi) (hnd : ηs.Nodup)
    (hfresh : BC.Fresh ηs.length γs Γ.lifetimes)
    (hwrite : BC.EnvWrite (Ω.toBCWithSymbols η) ⟨i_r, Pi⟩
      (.cons T n τs (T_d.fieldTypes n αs τs (γs.map some))) Ω_r') :
    ∃ (Ω₀ Ω₁ : Env) (θ₁ : BC.Value) (τs₁ : List BC.Value) (υs₀ : List Value) (φ₀ : Bool),
      Reorg D Δ Γ Ω Γ Ω₀ ∧ Env.SimInvariantFit D Δ Γ Ω₀ ⟨i_l, BC.PathElems.toLLBCA Pi⟩ γs ∧
      Place Γ Ω₀ p .mut (.adt T n false (some (αs, θ₁)) τs₁ υs₀ γs none φ₀)
        ⟨i_l, BC.PathElems.toLLBCA Pi⟩ ∧
      Ω₀.MutablePath ⟨i_l, BC.PathElems.toLLBCA Pi⟩
        (.adt T n false (some (αs, θ₁)) τs₁ υs₀ γs none φ₀) ∧
      Ω₀.UnfoldedPath ⟨i_l, BC.PathElems.toLLBCA Pi⟩ ∧
      EnvWrite Ω₀ ⟨i_l, BC.PathElems.toLLBCA Pi⟩ (.adt T n true none τs₁ υs₀ [] none false) Ω₁ ∧
      Env.SimInvariant D Δ (Γ.extend γs []) [] Ω₁ ∧
      BC.EnvSubtype D Δ.toBC (Γ.extend γs []) (Ω₁.toBCWithSymbols η) Ω_r' ∧
      BC.Env.AllValidLifetimes (Γ.extend γs []) Ω_r' ∧
      (∀ Γ₀ : BC.LftCtx, (∀ a ∈ Γ₀.frozen, a ∈ Γ.lifetimes) →
        (∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) →
        ∀ b ∈ Ω₁.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      FrameTransportOn Γ.frozen Ω.outFrames Ω₁.outFrames ∧
      (∀ L Φ : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen)
          → Env.KillCarry D Δ L Φ Γ Ω (Γ.extend γs []) Ω₁) ∧
      ∀ L Φ : Nat → Finset Lifetime, (∀ k, L k ⊆ Γ.frozen) →
        Env.TrackedUncrossable D L Φ Ω → Env.TrackedUncrossable D L Φ Ω₁ := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hw : Env.WellFormedAndLive D Δ Γ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hcons ▸ hinv.hiddenWf
  have hva := BC.Value.AllValidLifetimes_adt.mp (access_toBCWithSymbols_valid η hw hhw hacc)
  -- BC's result has valid lifetimes in `Γ ∪ {γ⃗, ∅}`
  have hall : BC.Env.AllValidLifetimes (Γ.extend γs []) Ω_r' := by
    have hΓγ : ∀ a, BC.LftLive Γ a → BC.LftLive (Γ.extend γs []) a :=
      fun a ha => (BC.LftCtx.extend_nil_live _ _ a).mpr (.inl ha)
    have hroot : BC.Env.AllValidLifetimes (Γ.extend γs []) (Ω.toBCWithSymbols η) := by
      intro q hq
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      exact BC.Value.AllValidLifetimes.monoLive hΓγ
        ((allValidLifetimes_substSymbols η Γ r.2).mpr (bindings_toBC_allValid hw hhw r hr))
    have hnew : (BC.Value.cons T n τs
        (T_d.fieldTypes n αs τs (γs.map some))).AllValidLifetimes (Γ.extend γs []) :=
      BC.Value.AllValidLifetimes_cons.mpr fun υ hυ =>
        BC.TypeDecl.fieldTypes_allLive hD hT
          (fun α hα => by
            have h := BC.LftLiveOptV_ofOpt.mp (hva.1 _ (List.mem_map_of_mem hα))
            cases α with
            | none => trivial
            | some a => exact hΓγ a h)
          (fun τ hτ => BC.Value.AllValidLifetimes.monoLive hΓγ (hva.2 τ hτ)) n
          (fun γ hγ => by
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hγ
            exact (BC.LftCtx.extend_nil_live _ _ a).mpr (.inr ha)) hυ
    exact bcEnvWrite_allValid hwrite hroot hnew
  -- the normalization
  obtain ⟨ρ, hinjρ, hρΓ, hΓρ, hmap, hr₁, hinvn, -⟩ :=
    reveal_normalize hinv (place_envRead hpl) hnd hfresh
  have hpl₁ := Place.substLifetimes_of_injective ρ hinjρ hΓρ hpl
  simp only [Value.substLifetimes, Option.map_some, Option.map_none, hmap] at hpl₁
  have hm₁ := Env.mutablePath_substLifetimes ρ hm
  simp only [Value.substLifetimes, Option.map_some, Option.map_none, hmap] at hm₁
  have hu₁ := Env.unfoldedPath_substLifetimes ρ hu
  have hαρ : (αs.map fun α => α.map ρ) = αs := by
    conv_rhs => rw [← List.map_id αs]
    apply List.map_congr_left
    intro α hα
    have h := BC.LftLiveOptV_ofOpt.mp (hva.1 _ (List.mem_map_of_mem hα))
    cases α with
    | none => rfl
    | some a => simp [hρΓ a (BC.LftCtx.live_sub_lifetimes _ a h)]
  rw [hαρ] at hpl₁ hm₁
  have hτ₁ : ((τs.map (BC.Value.substSymbols η.symm)).map
      (BC.Value.substLifetimes ρ)).map (BC.Value.substSymbols η) =
      τs.map (BC.Value.substLifetimes ρ) := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro τ _
    simp only [Function.comp_apply]
    rw [symbols_lifetimes_commute, substSymbols_perm_symm]
  -- policy P
  obtain ⟨Ω₀, υs₀, φ₀, hr₀, hinv₀, hview₀, hpl₀, hm₀, hu₀, hH₁, hH₂, hout₀, hhid₀, hanc₀,
    hvars₀, hk₀, hdo₀, hdoK₀, hdoV₀⟩ :=
    reveal_fit_prepare_kitO hinvn hpl₁ hm₁ hu₁ hbot
  -- the plain unfold
  obtain ⟨root, hl, hrd⟩ : ∃ root, Ω₀.lookup i_l = some root ∧
      Read root (BC.PathElems.toLLBCA Pi) (.adt T n false (some (αs, θ₀.substLifetimes ρ))
        ((τs.map (BC.Value.substSymbols η.symm)).map (BC.Value.substLifetimes ρ)) υs₀ γs none
          φ₀) := by
    cases place_envRead hpl₀ with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  obtain ⟨out, hwv⟩ := read_write_exists hrd (.adt T n true none
    ((τs.map (BC.Value.substSymbols η.symm)).map (BC.Value.substLifetimes ρ)) υs₀ [] none false)
  have hw₁ : EnvWrite Ω₀ ⟨i_l, BC.PathElems.toLLBCA Pi⟩ (.adt T n true none
      ((τs.map (BC.Value.substSymbols η.symm)).map (BC.Value.substLifetimes ρ)) υs₀ [] none false)
      (Ω₀.update i_l out) := .base hl hwv rfl
  have hγh : ∀ a ∈ γs, a ∈ Ω₀.hidden := fun a ha =>
    (place_envRead hpl₀).hidden_subset a (by simp [Value.hidden, ha])
  have hsub := unfold_bcEnvSubtype hD hinv hinv₀.core (hview₀.trans rfl) hρΓ hacc hT hn hwrite hτ₁
    hpl₀ hm₀ hu₀ hγh hH₁ hw₁
  have hcc₀ : Ω₀.ClosedCycles := hinv₀.core.closedCycles
  have hcur := Env.lt_curFrame_length_of_findVarPos (hpl₀.findVarPos_of_closed hcc₀)
  refine ⟨Ω₀, _, _, _, υs₀, φ₀, hr₁.trans hr₀, hinv₀, hpl₀, hm₀, hu₀, hw₁,
    unfold_plain_sim_fit hinv₀ hpl₀ hm₀ hu₀ hbot hw₁ hH₁ hH₂ hk₀ hdo₀ hdoK₀ hdoV₀, hsub, hall,
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · /- P3 (round 19): the normalization is an injective renaming fixing `Γ ⊇ L k`
       (`Env.TrackedUncrossable.substLifetimes_fix`); policy P keeps the outer frames, and the
       plain unfold writes in the current frame -/
    intro L Φ hL hP3
    have h₁ := hP3.substLifetimes_fix (σ := ρ) hinjρ fun k a ha =>
      hρΓ a (BC.LftCtx.live_sub_lifetimes _ a (Γ.frozenLive (hL k ha)))
    exact (h₁.of_outFrames_eq hout₀).of_outFrames_eq (write_outFrames_current hcur hw₁)
  rotate_left
  · refine (rename_caller_frameTransportOn hinv hinjρ (fun a ha => hρΓ a (by
      simp [BC.LftCtx.lifetimes, ha]))).trans ?_
    rw [write_outFrames_current hcur hw₁, hout₀]
    exact .refl _
  · /- the normalization is an injective renaming fixing `Γ`; policy P and the plain unfold
       keep the outer frames, without new hidden lifetimes -/
    intro L Φ hL
    have hLΓ : ∀ k, ∀ a ∈ L k, ρ a = a := fun k a ha =>
      hρΓ a (BC.LftCtx.live_sub_lifetimes _ a (Γ.frozenLive (hL k ha)))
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
    refine (hk₁.trans (Env.KillCarry.of_outFrames_eq hout₀ hhid₀ hanc₀)).trans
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
    (hvars₀ Γ₀ (Env.varsFrozen_substLifetimes_perm ρ (fun a ha => hρΓ a (hΓ₀ a ha)) hv))

end BorrowCheck.LLBCA.Call

end
