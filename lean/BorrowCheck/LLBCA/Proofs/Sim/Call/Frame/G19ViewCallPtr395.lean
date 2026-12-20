module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.G19ViewKS395
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.InitProtCallPtr
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.G19Route
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.OuterProt
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.KillStepBlocked
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ViewFact88

/-!
# E1 at the CallPtr `End {γ}` for the borrows with a view (round m395A)

`reports/bc3-wA-m395.md`. A G19-L subject of E1 (`ReorgEnd.G19Entry_m388A`) in a named binding of
the caller's frame after the call, with a view `some a`: its initial lifetime `α₀` is hidden and
reached from `γ` only; the view is below `α₀`, so it is hidden, or (passing the live anchor of
`α₀`'s chain, which is `γ`) it is `γ` itself — no constraint of `Γ.freshBelow γ ∪ hidden(Ωr)` has
`γ` on its longer side (`Env.lftLe_freshBelow_m395A`). Visible subjects are excluded by
`hidden_pinned` through the call (`Env.VisibleHiddenProt`), subjects below a forgettability source
are closed by K1, and the others lie below a typed container at a visible path, where the
depth-0 view kill-steps of the call (`Call.CallerViewKS_m395A` at `F = {γ}`) give the kill-step at
the view (`Call.g19SomeView_m395A`). Proof-only.
-/

@[expose] public section

open scoped Classical

namespace BorrowCheck.LLBCA

/-- **Below `γ` in `Γ.freshBelow γ ∪ hidden(Ω)`, only `γ` and the dead lifetimes**: `γ` is fresh
    for `Γ` and not hidden, so no constraint of the context has `γ` on its longer side. -/
theorem Env.lftLe_freshBelow_m395A {Γ : BC.LftCtx} {γ : Lifetime} (hγ : γ ∉ Γ.live)
    {Ω : Env} (hγh : γ ∉ Ω.hidden) (hγu : ∀ c ∈ Ω.upConstraints, c.longer ≠ γ)
    {a : Option Lifetime}
    (h : BC.LftLe (Env.hctx (Γ.freshBelow γ) Ω) a (some γ)) :
    a = some γ ∨ BC.LftDead (Env.hctx (Γ.freshBelow γ) Ω) a := by
  rcases lftLe_last_cases_m88B h with heq | hd | ⟨ζ, β', hβ, hc, -⟩
  · exact .inl heq
  · exact .inr hd
  · obtain rfl : γ = β' := Option.some.inj hβ
    exfalso
    rcases Env.mem_hctx_constraints.mp hc with hc | ⟨ha, -⟩ | ⟨hcu, -, -, -⟩
    · rcases Finset.mem_union.mp hc with hc | hc
      · exact hγ (Γ.liveValid _ hc).2
      · obtain ⟨l, hl, hle⟩ := Finset.mem_image.mp hc
        simp only [BC.LftConstraint.mk.injEq] at hle
        exact hγ (hle.2 ▸ hl)
    · exact hγh (Env.mem_hidden_of_mem_anchors ha)
    · exact hγu ⟨ζ, γ⟩ hcu rfl

/-- **Above a hidden lifetime in `Γ_out^Ω`**: every lifetime above `a ∈ Ω.hidden`
    is either in `a`'s forward anchor chain (`a = b ∨ TransGen (ChainStep Ω) a b`) or rooted at
    `Z = (Γ_out.kill Alpha).live`, provided all up-constraints target `(Γ_out.kill Alpha).live`. -/
theorem Env.lftLe_kill_hidden_or_rooted {Γ_out : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} (hnl : ∀ x ∈ Ω.hidden, x ∉ Γ_out.live)
    (hup : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ_out.kill Alpha).live)
    {α β : Option Lifetime} (hle : BC.LftLe (Env.hctx Γ_out Ω) α β) :
    ∀ {a : Lifetime}, α = some a → a ∈ Ω.hidden →
      ∃ b, β = some b ∧
        ((a = b ∨ Relation.TransGen (Env.ChainStep Ω) a b) ∨
          b ∈ (Γ_out.kill Alpha).live ∪ Ω.reach (Γ_out.kill Alpha).live) := by
  have hsub : (Γ_out.kill Alpha).live ⊆ Γ_out.live := fun _ h => (Finset.mem_filter.mp h).1
  induction hle with
  | refl heq =>
      intro a hα _
      exact ⟨a, heq.symm.trans hα, .inl (.inl rfl)⟩
  | assum hc =>
      intro a hα ha
      cases hα
      rcases Env.mem_hctx_constraints.mp hc with hc | ⟨hanc, -⟩ | ⟨hcu, -, -, -⟩
      · exact absurd (Γ_out.liveValid _ hc).1 (hnl _ ha)
      · exact ⟨_, rfl, .inl (.inr (.single ⟨hanc, ha⟩))⟩
      · exact ⟨_, rfl, .inr (Finset.mem_union_left _ (hup _ hcu))⟩
  | @trans _ _ _ _ hle₂ ih₁ ih₂ =>
      intro a hα ha
      obtain ⟨m, hm, h1 | h2⟩ := ih₁ hα ha
      · have hmh : m ∈ Ω.hidden := by
          rcases h1 with rfl | h1
          · exact ha
          · rcases Relation.TransGen.tail'_iff.mp h1 with ⟨c, -, hc⟩
            exact Env.mem_hidden_of_mem_anchors hc.1
        obtain ⟨b, hb, hb1 | hb2⟩ := ih₂ hm hmh
        · refine ⟨b, hb, .inl ?_⟩
          rcases h1 with rfl | h1
          · exact hb1
          · rcases hb1 with rfl | hb1
            · exact .inr h1
            · exact .inr (h1.trans hb1)
        · exact ⟨b, hb, .inr hb2⟩
      · obtain ⟨b, hb, hbr⟩ := Call.Env.lftLe_hctx_rooted (Z := (Γ_out.kill Alpha).live)
          hsub (Call.LftCtx.kill_constraints_closed Γ_out Alpha) hnl hup hle₂ m hm h2
        exact ⟨b, hb, .inr hbr⟩
  | deadLe hd =>
      intro a hα ha
      exfalso
      cases hd with
      | dead he hn =>
          obtain rfl := Option.some.inj (hα.symm.trans he)
          exact hn ((Env.hctx_live_mem_iff Γ_out Ω _).2 (.inr ha))
      | emptyDead he => cases hα.symm.trans he

end BorrowCheck.LLBCA

namespace BorrowCheck.LLBCA.Call

/-- A well-formed typed container blocking a child `toBC` does not convert is a content container
    (copy of the private `Value.IsTypedContainer.isContentContainer_of_blocked` of `CallPtr.lean`). -/
theorem Value.IsTypedContainer.isContentContainer_of_blocked_m395A {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ : BC.LftCtx} {y c : Value}
    {e : PathElem} (h : y.IsTypedContainer) (hc : y.childAt e = some c)
    (hv : y.visibleChildAt e = none) (hwfy : ∃ Α, y.WellFormed D Δ Γ Α true) :
    y.IsContentContainer := by
  cases y with
  | variants T n τs vs V =>
      obtain ⟨Α, hw⟩ := hwfy
      have hn : n < V.length := hw.variants_lt_length_ksb
      simp only [Value.IsTypedContainer] at h
      omega
  | adt T n cons =>
      cases cons with
      | false => trivial
      | true => cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp_all [Value.childAt, Value.visibleChildAt]
  | pinnedMutBorrow | cyclicMutBorrow | activatedResLoan | activatedResBorrow => trivial
  | _ => simp [Value.IsTypedContainer] at h

/-- **E1 at a named binding of the caller's frame, for a borrow with a view**, generalized to
    post-call context `Γ_out` and `Γ_kill = Γ_out.kill {γ}` with `Γ_l.live ⊆ Γ_kill.live`. -/
theorem g19SomeView_m395A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_l Γ_out Γ₀ : BC.LftCtx} {γ : Lifetime}
    {Ωr : Env} {x : String} {u' : Value} {pos : Nat}
    (hl_kill : Γ_l.live ⊆ (Γ_out.kill {γ}).live)
    (hup : ∀ c ∈ Ωr.upConstraints, c.longer ∈ (Γ_out.kill {γ}).live)
    (hwf : Env.WellFormed D Δ Γ_out Ωr false)
    (hhw : Env.HiddenWf Γ_out Ωr)
    (hfvh : Env.FksViewHidUnprot_m112D D Δ Γ_out Ωr)
    (hle : BC.Ctx.Le (Env.hctx Γ_out Ωr) (Env.hctx (Γ_out.kill {γ}) Ωr))
    (hVHP : Env.VisibleHiddenProt (Γ_out.kill {γ}) Ωr)
    (hget : Ωr.curFrame.bindings[pos]? = some (.named x, u'))
    (hval : u'.AllValidLifetimes (Γ_out.extend Ωr.hidden []))
    (hvar : ∀ {P : PathElems} {name : String} {w : Value}, Read u' P (.var name w) → w.Frozen Γ₀)
    (hfz : Γ₀.frozen ⊆ Γ_out.live)
    (hcont : ∀ {Q₀ : PathElems} {e : PathElem} {R : PathElems} {y d : Value},
      u'.VisibleAlong Q₀ → Read u' Q₀ y → y.IsContentContainer → y.childAt e = some d →
      ¬ ReorgEnd.EntryCovered_m380A D Δ Γ_out {γ} Ωr ⟨pos, Q₀ ++ e :: R⟩ →
      ∀ ℓ α₀ a τ_p_0 τ_p w, Read d R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      (a ∈ ({γ} : Finset Lifetime) ∨ a ∈ Ωr.reach {γ} ∨
        a ∈ Γ_out.live \ (Γ_l.freshBelow γ).live ∨
        (a ∈ Ωr.hidden ∧ a ∈ Env.prot Γ_out Ωr ∧ a ∉ Ωr.reach (Γ_l.freshBelow γ).live ∧ a ≠ α₀)) →
      HasType D Δ ((Env.hctx Γ_out Ωr).killOpt (some a)) ∅ w τ_p)
    (hcont_self : ∀ {Q₀ : PathElems} {e : PathElem} {R : PathElems} {y d : Value},
      u'.VisibleAlong Q₀ → Read u' Q₀ y → y.IsContentContainer → y.childAt e = some d →
      ¬ ReorgEnd.EntryCovered_m380A D Δ Γ_out {γ} Ωr ⟨pos, Q₀ ++ e :: R⟩ →
      ∀ ℓ α₀ τ_p_0 τ_p w, Read d R (.mutBorrow ℓ α₀ (some α₀) τ_p_0 τ_p w) →
      ¬ y.InsideFoldedHidingIn α₀ (Env.chain Ωr α₀) (e :: R) →
      α₀ ∈ Ωr.hidden → α₀ ∈ Env.prot Γ_out Ωr → α₀ ∉ Ωr.reach (Γ_l.freshBelow γ).live →
      HasType D Δ ((Env.hctx Γ_out Ωr).killOpt (some α₀)) ∅ w τ_p) :
    ∀ {P : PathElems} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value},
      Read u' P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      ¬ ReorgEnd.EntryCovered_m380A D Δ Γ_out {γ} Ωr ⟨pos, P⟩ →
      α₀ ∈ Ωr.hidden → α₀ ∈ Env.prot Γ_out Ωr → α₀ ∉ Env.prot (Γ_out.kill {γ}) Ωr →
      ¬ Ωr.InsideFoldedHidingChain ⟨pos, P⟩ α₀ →
      HasType D Δ ((Env.hctx (Γ_out.kill {γ}) Ωr).killOpt (some a)) ∅ w τ_p := by
  intro P ℓ α₀ a τ_p_0 τ_p w hr hnce hh hprot_out hnp hifc
  have hlt : pos < Ωr.curFrame.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hgetR : Ωr.bindings[pos]? = some (.named x, u') := by
    rw [← Env.curFrame_bindings_getElem? hlt]
    exact hget
  have hmem : (BC.Binder.named x, u') ∈ Ωr.curFrame.bindings := List.mem_of_getElem? hget
  have hl : Ωr.lookup pos = some u' := by simp [Env.lookup, hgetR]
  have hkill_sub : (Γ_out.kill {γ}).live ⊆ Γ_out.live := fun _ h => (Finset.mem_filter.mp h).1
  have hnd : ∀ {b : Lifetime}, BC.LftDead (Env.hctx Γ_out Ωr) (some b) → b ≠ a := by
    intro b hd hba
    subst hba
    have hv := (hval.read hr).2.1
    rcases hv with hv | hv
    · cases hv
    · have hl' : b ∈ (Env.hctx Γ_out Ωr).live := (Env.hctx_live_iff _ _ b).2 hv
      exact hd.not_live hl'
  have hcls : ((a ∈ ({γ} : Finset Lifetime) ∨ a ∈ Ωr.reach {γ} ∨
        a ∈ Γ_out.live \ (Γ_l.freshBelow γ).live ∨
        (a ∈ Ωr.hidden ∧ a ∈ Env.prot Γ_out Ωr ∧ a ∉ Ωr.reach (Γ_l.freshBelow γ).live ∧ a ≠ α₀)) ∨
      (a = α₀ ∧ a ∈ Ωr.hidden ∧ a ∈ Env.prot Γ_out Ωr ∧ a ∉ Ωr.reach (Γ_l.freshBelow γ).live)) ∨
      HasType D Δ ((Env.hctx (Γ_out.kill {γ}) Ωr).killOpt (some a)) ∅ w τ_p := by
    have hvl := hwf.viewLe_m88B (EnvRead.base (π := ⟨pos, P⟩) hl hr)
    by_cases ha : a ∈ Ωr.hidden
    · by_cases ha_kill : a ∈ Env.prot (Γ_out.kill {γ}) Ωr
      · exfalso
        obtain ⟨z, hz, hzm⟩ := Env.lftLe_hctx_rooted hkill_sub
          (LftCtx.kill_constraints_closed Γ_out {γ}) hhw.not_live hup hvl a rfl
          (Finset.mem_union_right _ ha_kill)
        cases hz
        rcases Finset.mem_union.mp hzm with h | h
        · exact hhw.not_live α₀ hh (hkill_sub h)
        · exact hnp h
      · by_cases ha_out : a ∈ Env.prot Γ_out Ωr
        · by_cases haγ : a ∈ Ωr.reach {γ}
          · exact .inl (.inl (.inr (.inl haγ)))
          · have ha_nfrz : a ∉ Ωr.reach (Γ_l.freshBelow γ).live := by
              intro hrf
              obtain ⟨ζ, hζ, ht⟩ := Env.mem_reach.mp hrf
              rcases Finset.mem_insert.mp hζ with rfl | hζ
              · exact haγ (Env.mem_reach.mpr ⟨ζ, Finset.mem_singleton_self _, ht⟩)
              · exact ha_kill (Env.mem_reach.mpr ⟨ζ, hl_kill hζ, ht⟩)
            by_cases hne : a = α₀
            · exact .inl (.inr ⟨hne, ha, ha_out, ha_nfrz⟩)
            · exact .inl (.inl (.inr (.inr (.inr ⟨ha, ha_out, ha_nfrz, hne⟩))))
        · right
          have hne : a ≠ α₀ := fun he => ha_out (he ▸ hprot_out)
          have hnv : ¬ Ωr.VisiblePath ⟨pos, P⟩ := by
            rintro ⟨x', v', hb', hvis'⟩
            rw [hgetR] at hb'
            cases hb'
            have hm : a ∈ u'.toBC.lifetimes :=
              Read.toBC_lifetimes_subset hr hvis' (by simp [Value.toBC, BC.Ty.lifetimes])
            exact hhw.not_mem_named (List.mem_of_getElem? hgetR) a hm ha
          have ha_ch : a ∈ Ωr.chain α₀ := by
            obtain ⟨b, hb, hb1 | hb2⟩ := Env.lftLe_kill_hidden_or_rooted hhw.not_live hup hvl rfl ha
            · cases hb
              rcases hb1 with rfl | ht
              · exact absurd rfl hne
              · exact Env.mem_chain.mpr ht
            · cases hb
              exfalso
              rcases Finset.mem_union.mp hb2 with h | h
              · exact hhw.not_live α₀ hh (hkill_sub h)
              · exact hnp h
          have ha_ifc : ¬ Ωr.InsideFoldedHidingChain ⟨pos, P⟩ a := by
            intro hia
            apply hifc
            rcases hia with ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hrf, hm⟩
            refine ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hrf, ?_⟩
            rcases hm with hm | ⟨η, hη, hc⟩
            · exact .inr ⟨a, hm, ha_ch⟩
            · exact .inr ⟨η, hη, Env.mem_chain.mpr
                ((Env.mem_chain.mp hc).trans (Env.mem_chain.mp ha_ch))⟩
          exact HasType.mono (hle.kill (some a))
            (hfvh ⟨pos, P⟩ ℓ α₀ a τ_p_0 τ_p w (.base hl hr) hnv hne
              (.inr ⟨List.mem_toFinset.mpr ha, ha_out, ha_ifc⟩))
    · left
      left
      rcases Env.hctx_lftLe_nonHidden_g19 hhw.2.1 hvl a rfl ha with hd | ⟨y, hy, hyh, -⟩ |
          ⟨ζ, hζ, -, hle', η, hη, ht⟩
      · exact absurd rfl (hnd hd)
      · cases hy
        exact absurd hh hyh
      · cases hη
        have hζ_nk : ζ ∉ (Γ_out.kill {γ}).live := fun hζk =>
          hnp (Env.mem_reach.mpr ⟨ζ, hζk, ht⟩)
        have ha_nk : a ∉ (Γ_out.kill {γ}).live := by
          intro hak
          obtain ⟨z, hz, hzm⟩ := Env.lftLe_hctx_rooted hkill_sub
            (LftCtx.kill_constraints_closed Γ_out {γ}) hhw.not_live hup hle' a rfl
            (Finset.mem_union_left _ hak)
          cases hz
          rcases Finset.mem_union.mp hzm with h | h
          · exact hζ_nk h
          · exact hhw.not_live ζ (List.mem_toFinset.mp (Env.reach_subset_hidden Ωr _ h)) hζ
        have ha_out : a ∈ Γ_out.live := by
          have hv := (hval.read hr).2.1
          rcases hv with hv | hv
          · cases hv
          · exact ((BC.LftCtx.extend_nil_live Γ_out Ωr.hidden a).mp hv).resolve_right ha
        by_cases haγ : a = γ
        · exact .inl (Finset.mem_singleton.mpr haγ)
        · refine .inr (.inr (.inl (Finset.mem_sdiff.mpr ⟨ha_out, fun hm => ?_⟩)))
          rcases Finset.mem_insert.mp hm with rfl | hm
          · exact haγ rfl
          · exact ha_nk (hl_kill hm)
  rcases hcls with hcls | hdone
  swap
  · exact hdone
  by_cases hsrc : u'.SourceOnPath_m369I P
  · exact HasType.mono (hle.kill (some a)) (Env.killForm_sourceOnPath_m369I hwf hgetR hsrc hr)
  rcases Read.visibleAlong_cover' hr with hvis | ⟨Q₀, e, R, y, d, rfl, hQv, hy, hyd, hyv, hdR⟩
  · exact absurd (hVHP x u' P ℓ α₀ (some a) τ_p_0 τ_p w hmem hvis hr hh) hnp
  have hfe : y.forgetSourceAt e = none := by
    cases hc : y.forgetSourceAt e with
    | none => rfl
    | some c => exact absurd ⟨Q₀, e, R, y, c, rfl, hy, hc⟩ hsrc
  rcases Value.visibleBlocked_cases hyd hyv with ⟨name, rfl⟩ | htc |
      ⟨α₀', α', τ_f, τs, rfl⟩ | ⟨ℓ', α₀', α', τ_p', vis, β₀, β, τ_f, τs, rfl⟩ |
      ⟨vis, ℓ', Α_c, β₀, β, τ_f, τs, rfl⟩ | ⟨τ, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · exfalso
    have hfr := (hvar hy).read hdR
    exact hhw.not_live α₀ hh (hfz hfr.1)
  · have hct := Value.IsTypedContainer.isContentContainer_of_blocked_m395A htc hyd hyv
      (hwf.readValue_hctx (EnvRead.base (π := ⟨pos, Q₀⟩) hl hy))
    rcases hcls with hcls | ⟨rfl, ha_h, ha_p, ha_nfrz⟩
    · exact HasType.mono (hle.kill (some a))
        (hcont hQv hy hct hyd hnce ℓ α₀ a τ_p_0 τ_p w hdR hcls)
    · have hnh : ¬ y.InsideFoldedHidingIn a (Env.chain Ωr a) (e :: R) := fun hi =>
        hifc (Env.insideFoldedHidingChain_iff_value.mpr
          ⟨_, u', hgetR, (Value.InsideFoldedHidingIn.append_iff hy hQv).mpr hi⟩)
      exact HasType.mono (hle.kill (some a))
        (hcont_self hQv hy hct hyd hnce ℓ a τ_p_0 τ_p w hdR hnh ha_h ha_p ha_nfrz)
  · cases e with
    | loan => simp [Value.forgetSourceAt] at hfe
    | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hyd
  · cases e with
    | loan => simp [Value.forgetSourceAt] at hfe
    | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hyd
  · cases e with
    | loan => simp [Value.forgetSourceAt] at hfe
    | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hyd
  · cases e with
    | bot => simp [Value.forgetSourceAt] at hfe
    | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hyd
  · cases e with
    | bot => simp [Value.forgetSourceAt] at hfe
    | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hyd
  · cases e with
    | bot => simp [Value.forgetSourceAt] at hfe
    | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hyd

/-- **View-disjunct E1 at a named binding of the caller's frame**, generalized to post-call
    context `Γ_out` and `Γ_kill = Γ_out.kill {γ}`. -/
theorem g19ViewEntry_m395A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_l Γ_out Γ₀ : BC.LftCtx} {γ : Lifetime}
    {Ωr : Env} {x : String} {u' : Value} {pos : Nat}
    (hl_kill : Γ_l.live ⊆ (Γ_out.kill {γ}).live)
    (hwf : Env.WellFormed D Δ Γ_out Ωr false)
    (hhw : Env.HiddenWf Γ_out Ωr)
    (hle : BC.Ctx.Le (Env.hctx Γ_out Ωr) (Env.hctx (Γ_out.kill {γ}) Ωr))
    (hget : Ωr.curFrame.bindings[pos]? = some (.named x, u'))
    (hvar : ∀ {P : PathElems} {name : String} {w : Value}, Read u' P (.var name w) → w.Frozen Γ₀)
    (hfz : Γ₀.frozen ⊆ Γ_out.live)
    (hcont : ∀ {Q₀ : PathElems} {e : PathElem} {R : PathElems} {y d : Value},
      u'.VisibleAlong Q₀ → Read u' Q₀ y → y.IsContentContainer → y.childAt e = some d →
      ¬ ReorgEnd.EntryCovered_m380A D Δ Γ_out {γ} Ωr ⟨pos, Q₀ ++ e :: R⟩ →
      ∀ ℓ α₀ a τ_p_0 τ_p w, Read d R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      (a ∈ ({γ} : Finset Lifetime) ∨ a ∈ Ωr.reach {γ} ∨
        a ∈ Γ_out.live \ (Γ_l.freshBelow γ).live ∨
        (a ∈ Ωr.hidden ∧ a ∈ Env.prot Γ_out Ωr ∧ a ∉ Ωr.reach (Γ_l.freshBelow γ).live ∧ a ≠ α₀)) →
      HasType D Δ ((Env.hctx Γ_out Ωr).killOpt (some a)) ∅ w τ_p)
    (hcont_self : ∀ {Q₀ : PathElems} {e : PathElem} {R : PathElems} {y d : Value},
      u'.VisibleAlong Q₀ → Read u' Q₀ y → y.IsContentContainer → y.childAt e = some d →
      ¬ ReorgEnd.EntryCovered_m380A D Δ Γ_out {γ} Ωr ⟨pos, Q₀ ++ e :: R⟩ →
      ∀ ℓ α₀ τ_p_0 τ_p w, Read d R (.mutBorrow ℓ α₀ (some α₀) τ_p_0 τ_p w) →
      ¬ y.InsideFoldedHidingIn α₀ (Env.chain Ωr α₀) (e :: R) →
      α₀ ∈ Ωr.hidden → α₀ ∈ Env.prot Γ_out Ωr → α₀ ∉ Ωr.reach (Γ_l.freshBelow γ).live →
      HasType D Δ ((Env.hctx Γ_out Ωr).killOpt (some α₀)) ∅ w τ_p) :
    ∀ {P : PathElems} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value},
      Read u' P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      ¬ ReorgEnd.EntryCovered_m380A D Δ Γ_out {γ} Ωr ⟨pos, P⟩ →
      a ∈ Ωr.hidden → a ∈ Env.prot Γ_out Ωr → a ∉ Env.prot (Γ_out.kill {γ}) Ωr →
      ¬ Ωr.InsideFoldedHidingChain ⟨pos, P⟩ a →
      HasType D Δ ((Env.hctx (Γ_out.kill {γ}) Ωr).killOpt (some a)) ∅ w τ_p := by
  intro P ℓ α₀ a τ_p_0 τ_p w hr hnce ha ha_out ha_nk hifc
  have hlt : pos < Ωr.curFrame.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hgetR : Ωr.bindings[pos]? = some (.named x, u') := by
    rw [← Env.curFrame_bindings_getElem? hlt]
    exact hget
  have hl : Ωr.lookup pos = some u' := by simp [Env.lookup, hgetR]
  by_cases hsrc : u'.SourceOnPath_m369I P
  · exact HasType.mono (hle.kill (some a)) (Env.killForm_sourceOnPath_m369I hwf hgetR hsrc hr)
  rcases Read.visibleAlong_cover' hr with hvis | ⟨Q₀, e, R, y, d, rfl, hQv, hy, hyd, hyv, hdR⟩
  · exfalso
    have hm : a ∈ u'.toBC.lifetimes :=
      Read.toBC_lifetimes_subset hr hvis (by simp [Value.toBC, BC.Ty.lifetimes])
    exact hhw.not_mem_named (List.mem_of_getElem? hgetR) a hm ha
  have hfe : y.forgetSourceAt e = none := by
    cases hc : y.forgetSourceAt e with
    | none => rfl
    | some c => exact absurd ⟨Q₀, e, R, y, c, rfl, hy, hc⟩ hsrc
  rcases Value.visibleBlocked_cases hyd hyv with ⟨name, rfl⟩ | htc |
      ⟨α₀', α', τ_f, τs, rfl⟩ | ⟨ℓ', α₀', α', τ_p', vis, β₀, β, τ_f, τs, rfl⟩ |
      ⟨vis, ℓ', Α_c, β₀, β, τ_f, τs, rfl⟩ | ⟨τ, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · exfalso
    have hfr := (hvar hy).read hdR
    exact hhw.not_live a ha (hfz hfr.2.1)
  · have hct := Value.IsTypedContainer.isContentContainer_of_blocked_m395A htc hyd hyv
      (hwf.readValue_hctx (EnvRead.base (π := ⟨pos, Q₀⟩) hl hy))
    by_cases haγ : a ∈ Ωr.reach {γ}
    · exact HasType.mono (hle.kill (some a))
        (hcont hQv hy hct hyd hnce ℓ α₀ a τ_p_0 τ_p w hdR (.inr (.inl haγ)))
    · have ha_nfrz : a ∉ Ωr.reach (Γ_l.freshBelow γ).live := by
        intro hrf
        obtain ⟨ζ, hζ, ht⟩ := Env.mem_reach.mp hrf
        rcases Finset.mem_insert.mp hζ with rfl | hζ
        · exact haγ (Env.mem_reach.mpr ⟨ζ, Finset.mem_singleton_self _, ht⟩)
        · exact ha_nk (Env.mem_reach.mpr ⟨ζ, hl_kill hζ, ht⟩)
      by_cases hne : a = α₀
      · subst hne
        have hnh : ¬ y.InsideFoldedHidingIn a (Env.chain Ωr a) (e :: R) := fun hi =>
          hifc (Env.insideFoldedHidingChain_iff_value.mpr
            ⟨_, u', hgetR, (Value.InsideFoldedHidingIn.append_iff hy hQv).mpr hi⟩)
        exact HasType.mono (hle.kill (some a))
          (hcont_self hQv hy hct hyd hnce ℓ a τ_p_0 τ_p w hdR hnh ha ha_out ha_nfrz)
      · exact HasType.mono (hle.kill (some a))
          (hcont hQv hy hct hyd hnce ℓ α₀ a τ_p_0 τ_p w hdR
            (.inr (.inr (.inr ⟨ha, ha_out, ha_nfrz, hne⟩))))
  · cases e with
    | loan => simp [Value.forgetSourceAt] at hfe
    | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hyd
  · cases e with
    | loan => simp [Value.forgetSourceAt] at hfe
    | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hyd
  · cases e with
    | loan => simp [Value.forgetSourceAt] at hfe
    | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hyd
  · cases e with
    | bot => simp [Value.forgetSourceAt] at hfe
    | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hyd
  · cases e with
    | bot => simp [Value.forgetSourceAt] at hfe
    | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hyd
  · cases e with
    | bot => simp [Value.forgetSourceAt] at hfe
    | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hyd

end BorrowCheck.LLBCA.Call

end
