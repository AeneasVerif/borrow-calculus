module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FrozenForgetTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.Normalize

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem killOpt_fixed {Γ : BC.LftCtx} {α : Option Lifetime}
    (h : BC.LftLiveOpt Γ α) : Γ.killOpt α = α := by
  cases α with
  | none => rfl
  | some α =>
      change BC.LftLive Γ α at h
      simp [BC.LftCtx.killOpt, h]

private theorem killOpt_dead {Γ Ξ : BC.LftCtx} {α : Option Lifetime}
    (h : BC.LftDead Γ α) : BC.LftDead Ξ (Γ.killOpt α) := by
  cases h with
  | empty => exact .empty
  | @mem α hn =>
      change ¬ BC.LftLive Γ α at hn
      simpa [BC.LftCtx.killOpt, hn] using (BC.LftDead.empty (Γ := Ξ))

private theorem caller_lifetime_morphism {Γ Ξ : BC.LftCtx}
    (horder : ∀ c ∈ Γ.constraints, BC.LftLe Ξ (some c.shorter) (some c.longer)) :
    FrozenForget.LftMorphism Γ.killOpt Γ Ξ := by
  refine ⟨rfl, ?_, fun h => killOpt_dead h⟩
  intro α β h
  induction h with
  | refl he => exact .refl (congrArg Γ.killOpt he)
  | @assum α β hc =>
      have hends := Γ.liveValid ⟨α, β⟩ hc
      simpa only [killOpt_fixed (Γ := Γ) (α := some α) hends.1,
        killOpt_fixed (Γ := Γ) (α := some β) hends.2] using horder ⟨α, β⟩ hc
  | trans h₁ h₂ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd => exact .deadLe (killOpt_dead hd)

private theorem dead_argument_lifetime {Γ Ξ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hfrozen : Γ.live ⊆ Ξ.frozen) (hgroup : BC.EndableLifetimeCtx Ξ Alpha)
    {α : Option Lifetime} (hl : BC.LftLiveOpt Γ α)
    (hd : BC.LftDead (Ξ.killSet Alpha) α) : α = none := by
  cases α with
  | none => rfl
  | some α => exact (hd.not_live (hgroup.frozen_live (hfrozen hl))).elim

private theorem pending_argument_back {Γ Ξ : BC.LftCtx} {Alpha : Finset Lifetime}
    {αs : List (Option Lifetime)}
    (hfrozen : Γ.live ⊆ Ξ.frozen) (hgroup : BC.EndableLifetimeCtx Ξ Alpha)
    (hl : ∀ α ∈ αs, BC.LftLiveOpt Γ α)
    (hp : BC.AdtLftPending (Ξ.killSet Alpha) αs) :
    BC.AdtLftPending (Γ.killSet ∅) αs := by
  obtain ⟨i, hi, hd⟩ := hp
  refine ⟨i, hi, ?_⟩
  rw [dead_argument_lifetime hfrozen hgroup (hl _ (List.getElem_mem hi)) hd]
  exact .empty

private theorem endable_selected_transport {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ Ξ : BC.LftCtx} {τs : List BC.Value} {bs : List Bool}
    (h : ∀ τ ∈ τs, τ.Endable D Δ Γ → τ.Endable D Δ Ξ)
    (he : BC.Values.EndableSel D Δ Γ τs bs) :
    BC.Values.EndableSel D Δ Ξ τs bs := by
  induction τs generalizing bs with
  | nil => trivial
  | cons τ τs ih =>
      cases bs with
      | nil => trivial
      | cons b bs =>
          exact ⟨fun hb => h τ (List.mem_cons_self ..) (he.1 hb),
            ih (fun υ hυ => h υ (List.mem_cons_of_mem _ hυ)) he.2⟩

/-- Caller-context endability remains valid during callee-local ending:
the caller's live lifetimes stay frozen, and its constraints remain entailed.
No new give-back obligation is imposed on a live caller borrow. -/
theorem type_argument_endable {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ Ξ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hD : D.WellFormed)
    (horder : ∀ c ∈ Γ.constraints, BC.LftLe Ξ (some c.shorter) (some c.longer))
    (hfrozen : Γ.live ⊆ Ξ.frozen) (hgroup : BC.EndableLifetimeCtx Ξ Alpha) :
    ∀ {τ : BC.Value}, τ.WellFormed D Δ → τ.AllValidLifetimes Γ →
      τ.Endable D Δ Γ → τ.Endable D Δ (Ξ.killSet Alpha) := by
  have hmk : FrozenForget.LftMorphism Γ.killOpt Γ (Ξ.killSet Alpha) :=
    caller_lifetime_morphism
      (fun c hc => (BC.Ctx.Le.killSet_self Ξ Alpha).lftLe (horder c hc))
  intro τ
  induction τ using BC.Value.induct with
  | lit l => intro hw hl he; trivial
  | var a => intro hw hl he; trivial
  | tuple τs ih =>
      intro hw hl he
      simp only [BC.Value.WellFormed, BC.Value.AllValidLifetimes] at hw hl
      apply BC.Values.EndableAll.of_mem
      intro τ ht
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
      exact ih _ (List.getElem_mem hi) (hw _ (List.getElem_mem hi))
        (BC.Values.AllValidLifetimes.get hl i hi) (BC.Values.EndableAll.get he i hi)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro hw hl he
      simp only [BC.Value.WellFormed, BC.Value.AllValidLifetimes] at hw hl
      refine ⟨?_, ihc hw.2.2 hl.2.2 he.2⟩
      intro hd
      have hnone := dead_argument_lifetime hfrozen hgroup hl.1 hd
      have hd' : BC.LftDead Γ α := by
        rw [hnone]
        exact .empty
      have hs : BC.Subtype D Δ Γ ∅ τ_c τ_p := he.1 hd'
      simpa only [Finset.image_empty] using
        FrozenForget.subtype_morphism hD hs _ hmk hw.2.2 hw.2.1 hw.2.2 hw.2.1
          (BC.KillRel.of_allLive hl.2.2) (BC.KillRel.of_allLive hl.2.1)
  | shrBorrow α τ ih => intro hw hl he; trivial
  | mutLoan α τ ih =>
      intro hw hl he
      simp only [BC.Value.WellFormed, BC.Value.AllValidLifetimes] at hw hl
      exact ih hw hl.2 he
  | shrLoan α τ ih =>
      intro hw hl he
      simp only [BC.Value.WellFormed, BC.Value.AllValidLifetimes] at hw hl
      exact ih hw hl.2 he
  | box τ ih =>
      intro hw hl he
      simp only [BC.Value.WellFormed, BC.Value.AllValidLifetimes] at hw hl
      exact ih hw hl he
  | adt T αs τs ih =>
      intro hw hl he
      simp only [BC.Value.WellFormed, BC.Value.AllValidLifetimes] at hw hl
      have hmap : αs.map Γ.killOpt = αs := by
        apply List.ext_getElem
        · simp
        · intro i hi hi'
          simp only [List.getElem_map]
          exact killOpt_fixed (hl.1 _ (List.getElem_mem hi'))
      obtain ⟨T_c, hc, hconstraints⟩ := he.1
      obtain ⟨T_d, hd, hselected, hforget⟩ := he.2
      refine ⟨⟨T_c, hc, ?_⟩, T_d, hd, ?_, ?_⟩
      · intro hp c hc
        have hp' : BC.AdtLftPending Γ αs := by
          simpa only [killSet_empty] using pending_argument_back hfrozen hgroup hl.1 hp
        have hs := hconstraints hp' c hc
        have ht := hmk.le hs
        simpa only [BC.TypeDecl.lftArg_map (f := Γ.killOpt) rfl, hmap] using ht
      · apply endable_selected_transport ?_ hselected
        intro τ hτ
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ
        exact ih _ (List.getElem_mem hi) (hw.2 _ (List.getElem_mem hi))
          (BC.Values.AllValidLifetimes.get hl.2 i hi)
      · intro hp C hC j hj inside hvar
        have hp' : BC.AdtLftPending Γ αs := by
          simpa only [killSet_empty] using pending_argument_back hfrozen hgroup hl.1 hp
        have hs : BC.Forgettable D Δ Γ ∅ inside τs[j] :=
          hforget hp' C hC j hj inside hvar
        have hwτ := hw.2 _ (List.getElem_mem hj)
        have hlτ := BC.Values.AllValidLifetimes.get hl.2 j hj
        simpa only [Finset.image_empty] using
          FrozenForget.forgettable_morphism hD hs _ hmk hwτ hwτ (BC.KillRel.of_allLive hlτ)
  | cons T n αs τs υs ihτ ihυ =>
      intro hw hl he
      simp only [BC.Value.WellFormed, BC.Value.AllValidLifetimes] at hw hl
      apply BC.Values.EndableAll.of_mem
      intro υ hυ
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hυ
      exact ihυ _ (List.getElem_mem hi) (hw.2.2 _ (List.getElem_mem hi))
        (BC.Values.AllValidLifetimes.get hl.2.2 i hi) (BC.Values.EndableAll.get he i hi)
  | bot τ ih => intro hw hl he; trivial

theorem type_argument_endable_freeze {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {τ : BC.Value} (hD : D.WellFormed)
    (hw : τ.WellFormed D Δ) (hl : τ.AllValidLifetimes Γ) (he : τ.Endable D Δ Γ) :
    τ.Endable D Δ Γ.freeze := by
  simpa only [killSet_empty] using
    type_argument_endable (Γ := Γ) (Ξ := Γ.freeze) hD (fun _ hc => .assum hc)
      (fun _ hα => Finset.mem_union_left _ hα) (endable_empty Γ.freeze) hw hl he

theorem type_argument_forgettable {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ Ξ : BC.LftCtx} {τ : BC.Value} {inside : Bool} (hD : D.WellFormed)
    (horder : ∀ c ∈ Γ.constraints, BC.LftLe Ξ (some c.shorter) (some c.longer))
    (hw : τ.WellFormed D Δ) (hl : τ.AllValidLifetimes Γ)
    (hf : BC.Forgettable D Δ Γ ∅ inside τ) :
    BC.Forgettable D Δ Ξ ∅ inside τ := by
  simpa only [Finset.image_empty] using
    FrozenForget.forgettable_morphism hD hf Ξ (caller_lifetime_morphism horder)
      hw hw (BC.KillRel.of_allLive hl)

end BorrowCheck.LLBCA.Call

end
