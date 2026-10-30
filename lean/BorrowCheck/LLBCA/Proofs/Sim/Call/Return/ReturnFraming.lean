module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.HiddenFrameTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.Pop
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ContextRestoration

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem popFrame_outFrames (Ω : Env) :
    Ω.popFrame.outFrames = Ω.outFrames.outFrames := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b v => exact ih

theorem popFrame_var_frozen_held {Γ₀ : BC.LftCtx} {held : List Value} {Ω : Env}
    (hvars : ∀ b ∈ (Env.consAnonList held Ω).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∀ b ∈ (Env.consAnonList held Ω.popFrame).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀ := by
  have he : (Env.consAnonList held Ω.popFrame).bindings.map Prod.snd =
      (Env.consAnonList held Ω).bindings.map Prod.snd := by
    simpa [Env.bindings_consAnonList, List.map_map] using
      congrArg (fun vs => held ++ vs) (popFrame_values Ω)
  intro p hp P name w hr
  have hm : p.2 ∈ (Env.consAnonList held Ω).bindings.map Prod.snd := by
    rw [← he]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  obtain ⟨q, hq, hval⟩ := List.mem_map.mp hm
  rw [← hval] at hr
  exact hvars q hq hr

/-- `with_hidden(Γ, Γ_b)` exists, and BC sees the caller context `toBC(Γ)` in it, when the
    callee kept every lifetime BC sees in the caller frozen (so none of them became
    hidden). -/
theorem LftCtx.withHidden_exists {Γ Γ_b : LftCtx}
    (hfr : Γ.toBC.live ⊆ Γ_b.frozen) :
    ∃ Γ_r : LftCtx, Γ_r.IsWithHidden Γ Γ_b ∧ Γ_r.toBC = Γ.toBC := by
  have hnh : ∀ α ∈ Γ.toBC.live, α ∉ Γ_b.hidden := by
    intro α hα hh
    have hm := Finset.mem_inter.mpr ⟨hh, hfr hα⟩
    rw [Γ_b.hiddenFrozen] at hm
    exact Finset.notMem_empty _ hm
  have hfl : Γ.frozen ⊆ Γ.toBC.live := Γ.toBC.frozenLive
  let L := (Γ.live \ Γ.hidden) ∪ Γ_b.hidden
  let C := Γ.toBC.constraints ∪ Γ_b.hconstraints.filter (fun c => c.shorter ∈ L)
  have hCv : ∀ c ∈ C, c.shorter ∈ L ∧ c.longer ∈ L := by
    intro c hc
    rcases Finset.mem_union.mp hc with hc | hc
    · exact ⟨Finset.mem_union_left _ (Γ.toBC.liveValid c hc).1,
        Finset.mem_union_left _ (Γ.toBC.liveValid c hc).2⟩
    · obtain ⟨hc, hs⟩ := Finset.mem_filter.mp hc
      exact ⟨hs, Finset.mem_union_right _ (Finset.mem_filter.mp hc).2⟩
  let Γ_r : LftCtx :=
    { live := L
      frozen := Γ.frozen
      constraints := C
      frozenLive := fun _ hα => Finset.mem_union_left _ (hfl hα)
      liveValid := hCv
      hidden := Γ_b.hidden
      hiddenLive := Finset.subset_union_right
      hiddenFrozen := by
        apply Finset.eq_empty_of_forall_notMem
        intro α hα
        obtain ⟨hh, hf⟩ := Finset.mem_inter.mp hα
        exact hnh α (hfl hf) hh
      hiddenConstraints := by
        intro c hc hs
        rcases Finset.mem_union.mp hc with hc | hc
        · exact absurd hs (hnh _ (Γ.toBC.liveValid c hc).1)
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2 }
  refine ⟨Γ_r, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  apply BC.LftCtx.ext
  · ext α
    simp only [LftCtx.toBC, Γ_r, L, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hn⟩
      · exact h
      · exact absurd h hn
    · intro h
      exact ⟨Or.inl h, hnh α (Finset.mem_sdiff.mpr h)⟩
  · rfl
  · ext c
    simp only [LftCtx.toBC, Γ_r, C]
    constructor
    · intro h
      obtain ⟨hc, hs, hl⟩ := Finset.mem_filter.mp h
      rcases Finset.mem_union.mp hc with hc | hc
      · exact hc
      · exact absurd (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2 hl
    · intro h
      have hv := Γ.toBC.liveValid c h
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ h, hnh _ hv.1, hnh _ hv.2⟩

/-- An ordering of `toBC(Γ)` from a lifetime live in `toBC(Γ)` holds in `with_hidden(Γ, Γ')`,
    which keeps the constraints of `toBC(Γ)`. -/
theorem LftCtx.IsWithHidden.lftLe_of_toBC {Γ Γ' Γ_r : LftCtx} (hr : Γ_r.IsWithHidden Γ Γ')
    {x z : Option BC.Lifetime} (h : BC.LftLe Γ.toBC x z) (hx : ¬ BC.LftDead Γ.toBC x) :
    BC.LftLe Γ_r x z := by
  obtain ⟨-, -, hcon, -⟩ := hr
  induction h with
  | refl he => exact .refl he
  | assum hc =>
      refine .assum ?_
      rw [hcon]
      exact Finset.mem_union_left _ hc
  | trans h₁ _ ih₁ ih₂ => exact .trans (ih₁ hx) (ih₂ (fun hd => hx (hd.leDead h₁)))
  | deadLe hd => exact absurd hd hx

/-- Type-variable well-formedness survives the return to `with_hidden(Γ, Γ')`: the frozen
    lifetimes are those of `Γ`, and an ordering of `Γ` between frozen lifetimes (which are not
    hidden) only uses constraints of `toBC(Γ)`, which `with_hidden(Γ, Γ')` keeps. -/
theorem _root_.BorrowCheck.LLBCA.TyVarCtx.WellFormed.withHidden {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' Γ_r : LftCtx}
    (hty : TyVarCtx.WellFormed D Δ Γ) (hr : Γ_r.IsWithHidden Γ Γ') :
    TyVarCtx.WellFormed D Δ Γ_r := by
  have hfr : Γ_r.frozen = Γ.frozen := hr.2.1
  have hnh : ∀ {α}, α ∈ Γ.frozen → α ∉ Γ.hidden := fun hα hh => by
    have hm := Finset.mem_inter.mpr ⟨hh, hα⟩
    rw [Γ.hiddenFrozen] at hm
    exact Finset.notMem_empty _ hm
  have hfrozenCtx : BC.Ctx.Le Γ.frozenOnly Γ_r.frozenOnly := by
    constructor
    · intro c hc
      obtain ⟨hs, hl, hle⟩ := BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mp hc
      have hsl : c.shorter ∈ Γ.live := Γ.frozenLive hs
      have hbc := LftLe.toBC_of_not_hidden hle hsl (hnh hs)
        (fun z hz => by cases hz; exact hnh hl)
      refine BC.LftLe.assum (BorrowCheck.BC.LftCtx.mem_constraints_frozenOnly.mpr
        ⟨by rw [hfr]; exact hs, by rw [hfr]; exact hl, LftCtx.IsWithHidden.lftLe_of_toBC hr hbc ?_⟩)
      intro hd
      cases hd with
      | mem hn => exact hn (Finset.mem_sdiff.mpr ⟨hsl, hnh hs⟩)
    · intro γ hnot
      refine BC.LftDead.mem (fun h => hnot ?_)
      change γ ∈ Γ_r.frozen at h
      change γ ∈ Γ.frozen
      rwa [hfr] at h
  exact hty.withLifetimes
    (fun h => BC.Value.AllFrozen.mono (Γ := Γ.toLftCtx) (Γ' := Γ_r.toLftCtx)
      (fun _ hγ => by rw [hfr]; exact hγ) (hty.frozen h))
    (fun hc => by
      obtain ⟨τ, hl, hf⟩ := hty.forget hc
      exact ⟨τ, hl, hf.mono hfrozenCtx⟩)

/-- The body context `Γ_b` at the return and `with_hidden(Γ, Γ_b)` are mutual weakenings when
    the callee returns in a context included in `freeze(toBC(Γ))` (`hΓ`) which keeps every
    lifetime BC sees in the caller frozen (`hfr`) and derives the caller constraints (`hcon`):
    both have the live lifetimes `toBC(Γ).live ∪ Γ_b.hidden`, the constraints of `Γ_b` between
    lifetimes which are not hidden are derivable in `toBC(Γ)`, and its hidden constraints are
    kept. -/
theorem LftCtx.IsWithHidden.ctxLe {Γ Γ_b Γ_r : LftCtx} (hr : Γ_r.IsWithHidden Γ Γ_b)
    (hΓ : Γ_b.toBC.Le Γ.toBC.freeze)
    (hfr : Γ.toBC.live ⊆ Γ_b.frozen)
    (hcon : ∀ c ∈ Γ.toBC.constraints, BC.LftLe Γ_b.toBC (some c.shorter) (some c.longer)) :
    BC.Ctx.Le Γ_b Γ_r ∧ BC.Ctx.Le Γ_r Γ_b := by
  have hL : Γ_r.live = (Γ.live \ Γ.hidden) ∪ Γ_b.hidden := hr.1
  have hC : Γ_r.constraints = Γ.toBC.constraints ∪
      Γ_b.hconstraints.filter (fun c => c.shorter ∈ (Γ.live \ Γ.hidden) ∪ Γ_b.hidden) :=
    hr.2.2.1
  have hnhF : ∀ α ∈ Γ.toBC.live, α ∉ Γ_b.hidden := by
    intro α hα hh
    have hm := Finset.mem_inter.mpr ⟨hh, hfr hα⟩
    rw [Γ_b.hiddenFrozen] at hm
    exact Finset.notMem_empty _ hm
  have hvis : ∀ x ∈ Γ_b.live, x ∉ Γ_b.hidden → x ∈ Γ.toBC.live :=
    fun x hx hh => hΓ.1 x (Finset.mem_sdiff.mpr ⟨hx, hh⟩)
  have hliveR : ∀ x, x ∈ Γ_r.live ↔ x ∈ Γ_b.live := by
    intro x
    rw [hL]
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact Γ_b.frozenLive (hfr hx)
      · exact Γ_b.hiddenLive hx
    · intro hx
      by_cases hh : x ∈ Γ_b.hidden
      · exact Finset.mem_union_right _ hh
      · exact Finset.mem_union_left _ (hvis x hx hh)
  have hback : BC.Ctx.Le Γ.toBC.freeze Γ.toBC :=
    ⟨fun _ hc => .assum hc, fun _ hn => .mem hn⟩
  refine ⟨⟨fun c hc => ?_, fun x hx => .mem (fun hl => hx ((hliveR x).mp hl))⟩,
    ⟨fun c hc => ?_, fun x hx => .mem (fun hl => hx ((hliveR x).mpr hl))⟩⟩
  · by_cases hlh : c.longer ∈ Γ_b.hidden
    case pos =>
      refine .assum ?_
      rw [hC]
      refine Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hc, hlh⟩, ?_⟩)
      rw [← hL]
      exact (hliveR _).mpr (Γ_b.liveValid c hc).1
    case neg =>
      have hsh : c.shorter ∉ Γ_b.hidden := fun hs => hlh (Γ_b.hiddenConstraints c hc hs)
      have hbc : BC.LftLe Γ_b.toBC (some c.shorter) (some c.longer) :=
        .assum (Finset.mem_filter.mpr ⟨hc, hsh, hlh⟩)
      have hsv : c.shorter ∈ Γ.toBC.live := hvis _ (Γ_b.liveValid c hc).1 hsh
      refine LftCtx.IsWithHidden.lftLe_of_toBC hr
        (hback.lftLe (hΓ.2.2 _ _ hbc)) (fun hd => ?_)
      cases hd with
      | mem hn => exact hn hsv
  · rw [hC] at hc
    rcases Finset.mem_union.mp hc with hc | hc
    case inl =>
      exact LftLe.of_toBC_not_hidden (hnhF _ (Γ.toBC.liveValid c hc).1) (hcon c hc)
    case inr =>
      exact .assum (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1

/-- The return restoration: the callee may have changed the hidden lifetimes, so the caller
    continues in `with_hidden(Γ, Γ_b)`, in which BC sees `toBC(Γ)`. -/
theorem restore_call_return_withHidden
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Γ Γ_b : LftCtx}
    {held : List Value} {saved Ω_r : Env}
    (hΓ : Γ_b.toBC.Le Γ.toBC.freeze)
    (hfr : Γ.toBC.live ⊆ Γ_b.frozen)
    (hcon : ∀ c ∈ Γ.toBC.constraints, BC.LftLe Γ_b.toBC (some c.shorter) (some c.longer))
    (hf : Γ₀.frozen ⊆ Γ.frozen)
    (hty : TyVarCtx.WellFormed D Δ Γ)
    (hvars : ∀ b ∈ (Env.consAnonList held Ω_r).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ_b.hidden))
    (hframe : HFrameTransport Γ.hidden Γ_b.hidden saved Ω_r.outFrames)
    (houter : Env.OuterFramesFrozen Γ saved)
    (hinv : Env.SimInvariant D Δ Γ_b held Ω_r)
    (hd : ∀ p ∈ Ω_r.curFrame.bindings, Forgettable₀ D Δ (.ext Γ_b) ∅ false p.2) :
    ∃ Γ_r : LftCtx, Γ_r.IsWithHidden Γ Γ_b ∧ Γ_r.toBC = Γ.toBC ∧
      Env.SimInvariant D Δ Γ_r held Ω_r.popFrame ∧
      Ω_r.popFrame.toBC = saved.toBC ∧
      HFrameTransport Γ.hidden Γ_r.hidden saved.outFrames Ω_r.popFrame.outFrames ∧
      (∀ b ∈ (Env.consAnonList held Ω_r.popFrame).bindings, ∀ {P name w},
        Read b.2 P (.var name w) → w.Frozen (payloadBase Γ₀ Γ_r.hidden)) := by
  obtain ⟨Γ_r, hr, hrBC⟩ := LftCtx.withHidden_exists hfr
  have hi := popFrame_invariant_held hinv hd
  have hv := popFrame_var_frozen_held hvars
  have hi' : Env.SimInvariant D Δ Γ_r held Ω_r.popFrame := by
    -- `Γ_b` and `Γ_r` are mutual weakenings with the same hidden lifetimes, and the hidden
    -- constraints of `Γ_r` are hidden constraints of `Γ_b`.
    have hH : Γ_r.hidden = Γ_b.hidden := hr.2.2.2
    have hfrR : Γ_r.frozen = Γ.frozen := hr.2.1
    obtain ⟨hc, hc'⟩ := LftCtx.IsWithHidden.ctxLe hr hΓ hfr hcon
    have hvars' : ∀ p ∈ (Env.consAnonList held Ω_r.popFrame).bindings, ∀ {P name w},
        Read p.2 P (.var name w) → w.FrozenValue Γ_r := by
      intro p hp P name w hrd
      have h := hv p hp hrd
      rw [← hH] at h
      exact h.payloadBase_frozenValue (by rw [hfrR]; exact hf)
    have houter' : Env.OuterFramesFrozen Γ_r Ω_r.popFrame := by
      unfold Env.OuterFramesFrozen
      rw [popFrame_outFrames]
      have hft : HFrameTransport Γ.hidden Γ_r.hidden saved Ω_r.outFrames := by
        rw [hH]
        exact hframe
      exact hft.outerFramesFrozen (by rw [hfrR]) houter
    refine ⟨⟨wellFormedAndLive_restore hc hc' hH (hty.withHidden hr) hvars'
        hi.core.wellFormedAndLive,
      Env.AnonDroppable.mono hc hc' hi.core.anonDroppable, houter'⟩, hi.closedCycles,
      hi.borrowDepAcyclic, hi.hiddenWf.mono hH, ?_, ?_,
      hi.shcClosed.congr (fun _ _ => ⟨hc.lftLe, hc'.lftLe⟩) hH⟩
    · intro c hcm
      obtain ⟨hcR, hlong⟩ := Finset.mem_filter.mp hcm
      rw [hH] at hlong
      have hcb : c ∈ Γ_b.hconstraints := by
        have hC : Γ_r.constraints = Γ.toBC.constraints ∪
            Γ_b.hconstraints.filter
              (fun c => c.shorter ∈ (Γ.live \ Γ.hidden) ∪ Γ_b.hidden) := hr.2.2.1
        rw [hC] at hcR
        rcases Finset.mem_union.mp hcR with hcR | hcR
        case inl =>
          have hm := Finset.mem_inter.mpr ⟨hlong, hfr (Γ.toBC.liveValid c hcR).2⟩
          rw [Γ_b.hiddenFrozen] at hm
          exact absurd hm (Finset.notMem_empty _)
        case inr => exact (Finset.mem_filter.mp hcR).1
      obtain ⟨π_l, vis, ℓ, ρ, v_l, v, hrd, hle', hadt, hlog⟩ :=
        hi.hiddenConstraintsValid c hcb
      exact ⟨π_l, vis, ℓ, ρ, v_l, v, hrd, hc.lftLe hle', hadt, hlog.mono hc⟩
    · refine hi.cyclicSetsCovered.mono hc hH (fun _ hd => hc'.lftDead hd) ?_
      intro α hα
      by_contra hn
      cases hc'.2 α hn with
      | mem hm => exact hm hα
  refine ⟨Γ_r, hr, hrBC, hi', (popFrame_image Ω_r).trans hframe.toBC_eq, ?_,
    payloads_frozen_hidden_mono hr.2.2.2.symm.subset hv⟩
  rw [popFrame_outFrames]
  exact hframe.outFrames.trans
    (HFrameTransport.of_plain (FrameTransport.refl _) hr.2.2.2.symm.subset)

end BorrowCheck.LLBCA.Call
