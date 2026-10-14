module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FrozenForgetTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.Normalize
public import BorrowCheck.BC.Proofs.HR.TrivEq

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem killOpt_fixed {Γ : BC.LftCtx} {α : Option BC.LftVar}
    (h : BC.LftValidOrBound Γ α) : Γ.killOpt α = α :=
  BC.endLifetime_eq_self_of_validOrBound h

private theorem killOpt_dead {Γ Ξ : BC.LftCtx} {α : Option BC.LftVar}
    (h : BC.LftDead Γ α) : BC.LftDead Ξ (Γ.killOpt α) := by
  cases h with
  | empty =>
      rw [BC.LftCtx.killOpt_none]
      exact .empty
  | @mem α hn =>
      simpa only [BC.LftCtx.killOpt, BC.endLifetime, if_pos (BC.LftDead.mem hn)] using
        (BC.LftDead.empty (Γ := Ξ))

private theorem caller_lifetime_morphism {Γ Ξ : BC.LftCtx}
    (horder : ∀ c ∈ Γ.constraints, BC.LftLe Ξ (some c.shorter) (some c.longer)) :
    FrozenForget.LftMorphism (FrozenForget.killOptFree Γ) Γ Ξ := by
  refine ⟨by simp only [FrozenForget.killOptFree, ite_self], ?_, ?_⟩
  · intro α β h
    rw [FrozenForget.mapFree_killOptFree, FrozenForget.mapFree_killOptFree]
    induction h with
    | refl he => exact .refl (congrArg Γ.killOpt he)
    | @assum α β hc =>
        have hends := Γ.liveValid ⟨α, β⟩ hc
        rw [killOpt_fixed (Γ := Γ) (α := some (.free α)) hends.1,
          killOpt_fixed (Γ := Γ) (α := some (.free β)) hends.2]
        exact horder ⟨α, β⟩ hc
    | trans h₁ h₂ ih₁ ih₂ => exact .trans ih₁ ih₂
    | deadLe hd => exact .deadLe (killOpt_dead hd)
  · intro α h
    rw [FrozenForget.mapFree_killOptFree]
    exact killOpt_dead h

private theorem dead_argument_lifetime {Γ Ξ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hfrozen : Γ.live ⊆ Ξ.frozen) (hgroup : BC.EndableLifetimeCtx Ξ Alpha)
    {α : Option BC.LftVar} (hl : BC.LftValidOrBound Γ α)
    (hd : BC.LftDead (Ξ.killSet Alpha) α) : α = none := by
  cases hd with
  | empty => rfl
  | @mem α hn =>
      have hl' : BC.LftLive Γ α := hl
      exact ((BC.LftDead.mem hn).not_live (hgroup.frozen_live (hfrozen hl'))).elim

private theorem pending_argument_back {Γ Ξ : BC.LftCtx} {Alpha : Finset Lifetime}
    {αs : List (Option BC.LftVar)}
    (hfrozen : Γ.live ⊆ Ξ.frozen) (hgroup : BC.EndableLifetimeCtx Ξ Alpha)
    (hl : ∀ α ∈ αs, BC.LftValidOrBound Γ α)
    (hp : BC.AdtLftPending (Ξ.killSet Alpha) αs) :
    BC.AdtLftPending (Γ.killSet ∅) αs := by
  obtain ⟨i, hi, hd⟩ := hp
  refine ⟨i, hi, ?_⟩
  rw [dead_argument_lifetime hfrozen hgroup (hl _ (List.getElem_mem hi)) hd]
  exact .empty

/-- Transport of a caller subtyping obligation whose lifetimes are all valid
    to a context related by a kill morphism. -/
private theorem subtype_transport {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ Γ_f : BC.LftCtx} (hD : D.WellFormed)
    (hm : FrozenForget.LftMorphism (FrozenForget.killOptFree Γ) Γ Γ_f)
    {a b : BC.Value} (hs : BC.Subtype D Δ Γ ∅ a b)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (hla : a.AllValidLifetimes Γ) (hlb : b.AllValidLifetimes Γ) :
    BC.Subtype D Δ Γ_f ∅ a b := by
  /- Through `killOutside`, which only changes the layout annotations of these
     valid types (`TrivEquivalent`). -/
  have hwa' := BC.Value.wellFormed_killOutside hD (Γ' := Γ) hwa
  have hwb' := BC.Value.wellFormed_killOutside hD (Γ' := Γ) hwb
  have hs' := FrozenForget.subtype_morphism hD hs _ hm hwa hwb hwa' hwb'
    (BC.KillRel.killOutside Γ a) (BC.KillRel.killOutside Γ b)
  rw [Finset.image_empty] at hs'
  have ha := (BC.Value.TrivEquivalent.of_killRel a (BC.KillRel.killOutside Γ a) hla hwa.2
    hwa'.2).subtypeRec hD Δ Γ_f ∅ hwa.1.toLCv hwa.2 hwa'.2
  have hb := (BC.Value.TrivEquivalent.of_killRel b (BC.KillRel.killOutside Γ b) hlb hwb.2
    hwb'.2).subtypeRec hD Δ Γ_f ∅ hwb.1.toLCv hwb.2 hwb'.2
  exact (ha.1.trans hs').trans hb.2

/-- `subtype_transport` for forgettability. -/
private theorem forgettable_transport {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ Γ_f : BC.LftCtx} (hD : D.WellFormed)
    (hm : FrozenForget.LftMorphism (FrozenForget.killOptFree Γ) Γ Γ_f)
    {inside : Bool} {τ : BC.Value} (hf : BC.Forgettable D Δ Γ ∅ inside τ)
    (hw : τ.WellFormed D Δ) (hl : τ.AllValidLifetimes Γ) :
    BC.Forgettable D Δ Γ_f ∅ inside τ := by
  have hw' := BC.Value.wellFormed_killOutside hD (Γ' := Γ) hw
  have hf' := FrozenForget.forgettable_morphism hD hf _ hm hw hw' (BC.KillRel.killOutside Γ τ)
  rw [Finset.image_empty] at hf'
  exact BC.Forgettable.of_subtypeRecV hD hw.2 hw.1.toLCv
    ((BC.Value.TrivEquivalent.of_killRel τ (BC.KillRel.killOutside Γ τ) hl hw.2
      hw'.2).subtypeRec hD Δ Γ_f ∅ hw.1.toLCv hw.2 hw'.2).1 hf'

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
  have hmk : FrozenForget.LftMorphism (FrozenForget.killOptFree Γ) Γ (Ξ.killSet Alpha) :=
    caller_lifetime_morphism
      (fun c hc => (BC.Ctx.Le.killSet_self Ξ Alpha).lftLe (horder c hc))
  intro τ
  induction τ using BC.Value.induct with
  | symbolic s τ => intro hw hl he; trivial
  | ifThenElse s left right ihl ihr =>
      intro hw hl he
      replace hw := BC.Value.WellFormed.ifThenElse_iff.mp hw
      exact ⟨ihl hw.2.1 hl.1 he.1, ihr hw.2.2 hl.2 he.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro hw hl he
      replace hw := BC.Value.WellFormed.resLoan_iff.mp hw
      simp only [BC.Value.AllValidLifetimes] at hl
      refine ⟨ihc hw.2.2.2.1 hl.2.2.2.1 he.1,
        ihf hw.2.2.2.2.1 hl.2.2.2.2 he.2.1, ?_⟩
      intro hd
      have hnone := dead_argument_lifetime hfrozen hgroup hl.1 hd
      have hd' : BC.LftDead Γ α := by rw [hnone]; exact .empty
      have hmb : (BC.Value.mutBorrow α p c).WellFormed D Δ :=
        BC.Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.2.1⟩
      have hbot : (BC.Value.bot (.mutBorrow α p c)).WellFormed D Δ :=
        BC.Value.WellFormed.bot_iff.mpr hmb
      have hmbLive : (BC.Value.mutBorrow α p c).AllValidLifetimes Γ :=
        ⟨hl.1, hl.2.2.1, hl.2.2.2.1⟩
      have hbotLive : (BC.Value.bot (.mutBorrow α p c)).AllValidLifetimes Γ := trivial
      exact subtype_transport hD hmk (he.2.2 hd') hmb hbot hmbLive hbotLive
  | resBorrow α p β f ihp ihf =>
      intro hw hl he
      replace hw := BC.Value.WellFormed.resBorrow_iff.mp hw
      simp only [BC.Value.AllValidLifetimes] at hl
      refine ⟨ihp hw.2.1 hl.2.2.1 he.1, ?_⟩
      intro hd
      have hnone := dead_argument_lifetime hfrozen hgroup hl.2.1 hd
      have hd' : BC.LftDead Γ β := by rw [hnone]; exact .empty
      exact subtype_transport hD hmk (he.2 hd') hw.2.1 hw.2.2.1 hl.2.2.1 hl.2.2.2
  | lit l => intro hw hl he; trivial
  | var a => intro hw hl he; trivial
  | tuple τs ih =>
      intro hw hl he
      replace hw := BC.Value.WellFormed.tuple_iff.mp hw
      simp only [BC.Value.AllValidLifetimes] at hl
      apply BC.Values.EndableAll.of_mem
      intro τ ht
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
      exact ih _ (List.getElem_mem hi) (hw _ (List.getElem_mem hi))
        (BC.Values.AllValidLifetimes.get hl i hi) (BC.Values.EndableAll.get he i hi)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro hw hl he
      replace hw := BC.Value.WellFormed.mutBorrow_iff.mp hw
      simp only [BC.Value.AllValidLifetimes] at hl
      refine ⟨?_, ihc hw.2.2.1 hl.2.2 he.2⟩
      intro hd
      have hnone := dead_argument_lifetime hfrozen hgroup hl.1 hd
      have hd' : BC.LftDead Γ α := by
        rw [hnone]
        exact .empty
      have hs : BC.Subtype D Δ Γ ∅ τ_c τ_p := he.1 hd'
      exact subtype_transport hD hmk hs hw.2.2.1 hw.2.1 hl.2.2 hl.2.1
  | shrBorrow α τ ih => intro hw hl he; trivial
  | mutLoan α τ ih =>
      intro hw hl he
      simp only [BC.Value.AllValidLifetimes] at hl
      exact ih (BC.Value.WellFormed.mutLoan_iff.mp hw).1 hl.2 he
  | shrLoan α τ ih =>
      intro hw hl he
      simp only [BC.Value.AllValidLifetimes] at hl
      exact ih (BC.Value.WellFormed.shrLoan_iff.mp hw).1 hl.2 he
  | box τ ih =>
      intro hw hl he
      simp only [BC.Value.AllValidLifetimes] at hl
      exact ih (BC.Value.WellFormed.box_iff.mp hw) hl he
  | adt T αs τs ih =>
      intro hw hl he
      simp only [BC.Value.AllValidLifetimes] at hl
      obtain ⟨T_d, hd, he⟩ := he
      refine ⟨T_d, hd, ?_⟩
      by_cases hp : BC.AdtLftPending (Ξ.killSet Alpha) αs
      · rw [if_pos hp]
        have hp' : BC.AdtLftPending Γ αs := by
          simpa only [killSet_empty] using pending_argument_back hfrozen hgroup hl.1 hp
        rw [if_pos hp'] at he
        exact forgettable_transport hD hmk he hw hl
      · rw [if_neg hp]
        have hp' : ¬ BC.AdtLftPending Γ αs := by
          rintro ⟨i, hi, hd⟩
          have hnone : αs[i] = none := by
            cases hα : αs[i] with
            | none => rfl
            | some α =>
                rw [hα] at hd
                have hαvalid := hl.1 _ (List.getElem_mem hi)
                rw [hα] at hαvalid
                cases hd with
                | mem hn => exact (hn hαvalid).elim
          apply hp
          refine ⟨i, hi, ?_⟩
          rw [hnone]
          exact .empty
        rw [if_neg hp'] at he
        apply endable_selected_transport ?_ he
        intro τ hτ
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ
        exact ih _ (List.getElem_mem hi)
          ((BC.Value.WellFormed.adt_iff.mp hw).2.1 _ (List.getElem_mem hi))
          (BC.Values.AllValidLifetimes.get hl.2 i hi)
  | cons T n τs υs ihτ ihυ =>
      intro hw hl he
      replace hw := BC.Value.WellFormed.cons_iff.mp hw
      simp only [BC.Value.AllValidLifetimes] at hl
      apply BC.Values.EndableAll.of_mem
      intro υ hυ
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hυ
      exact ihυ _ (List.getElem_mem hi) (hw.2.2 _ (List.getElem_mem hi))
        (BC.Values.AllValidLifetimes.get hl i hi) (BC.Values.EndableAll.get he i hi)
  | bot τ ih => intro hw hl he; trivial
  | fnPtr n C τs τ ihs ih => intro hw hl he; trivial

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
    BC.Forgettable D Δ Ξ ∅ inside τ :=
  forgettable_transport hD (caller_lifetime_morphism horder) hf hw hl

end BorrowCheck.LLBCA.Call

end
