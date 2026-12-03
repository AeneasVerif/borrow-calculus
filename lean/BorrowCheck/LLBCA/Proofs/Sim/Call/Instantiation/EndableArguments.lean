module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FrozenForgetTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.Normalize
public import BorrowCheck.BC.Proofs.SymbolsSubtyping
public import BorrowCheck.BC.Proofs.KillLifetimes

@[expose] public section

namespace BorrowCheck.LLBCA.Call


private theorem killOptFree_dead {Γ Ξ : BC.LftCtx} {α : Option Lifetime}
    (h : BC.LftDead Γ α) : BC.LftDead Ξ (FrozenForget.killOptFree Γ α) := by
  simp only [FrozenForget.killOptFree, if_pos h]
  exact .emptyDead rfl

private theorem caller_lifetime_morphism {Γ Ξ : BC.LftCtx}
    (horder : ∀ c ∈ Γ.constraints, BC.LftLe Ξ (some c.shorter) (some c.longer)) :
    FrozenForget.LftMorphism (FrozenForget.killOptFree Γ) Γ Ξ := by
  refine ⟨by simp only [FrozenForget.killOptFree, ite_self], ?_, ?_⟩
  · intro α β h
    induction h with
    | refl he => exact .reflOld (congrArg _ he)
    | @assum α β hc =>
        have hends := Γ.liveValid ⟨α, β⟩ hc
        have hfix : ∀ x, x ∈ Γ.live → FrozenForget.killOptFree Γ (some x) = some x :=
          fun x hx => if_neg (fun hd => hd.not_live hx)
        rw [hfix α hends.1, hfix β hends.2]
        exact horder ⟨α, β⟩ hc
    | trans h₁ h₂ ih₁ ih₂ => exact .trans ih₁ ih₂
    | deadLe hd => exact .deadLe (killOptFree_dead hd)
  · intro α h
    exact killOptFree_dead h

/-- Transport of a caller subtyping obligation whose lifetimes are all valid
    to a context related by a kill morphism. -/
private theorem subtype_transport {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ Γ_f : BC.LftCtx} (hD : D.WellFormed)
    (hm : FrozenForget.LftMorphism (FrozenForget.killOptFree Γ) Γ Γ_f)
    {a b : BC.Ty} (hs : BC.Subtype D Δ Γ ∅ a b)
    (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (hla : a.ValidLifetimes Γ) (hlb : b.ValidLifetimes Γ) :
    BC.Subtype D Δ Γ_f ∅ a b := by
  /- Through `killOutside`, which is the identity on these valid types. -/
  have hwa' : (a.killOutside Γ).WellFormed D Δ := by
    rw [BC.Ty.killOutside_eq_of_valid hla]
    exact hwa
  have hwb' : (b.killOutside Γ).WellFormed D Δ := by
    rw [BC.Ty.killOutside_eq_of_valid hlb]
    exact hwb
  have hs' := FrozenForget.subtype_morphism hD hs _ hm hwa hwb hwa' hwb'
    (BC.KillRel.killOutside Γ a) (BC.KillRel.killOutside Γ b)
  rw [Finset.image_empty, BC.Ty.killOutside_eq_of_valid hla,
    BC.Ty.killOutside_eq_of_valid hlb] at hs'
  exact hs'

/-- `subtype_transport` for forgettability. -/
private theorem forgettable_transport {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ Γ_f : BC.LftCtx} (hD : D.WellFormed)
    (hm : FrozenForget.LftMorphism (FrozenForget.killOptFree Γ) Γ Γ_f)
    {inside : Bool} {τ : BC.Ty} (hf : BC.Forgettable D Δ Γ ∅ inside τ)
    (hw : τ.WellFormed D Δ) (hl : τ.ValidLifetimes Γ) :
    BC.Forgettable D Δ Γ_f ∅ inside τ := by
  have hw' : (τ.killOutside Γ).WellFormed D Δ := by
    rw [BC.Ty.killOutside_eq_of_valid hl]
    exact hw
  have hf' := FrozenForget.forgettable_morphism hD hf _ hm hw hw' (BC.KillRel.killOutside Γ τ)
  rw [Finset.image_empty, BC.Ty.killOutside_eq_of_valid hl] at hf'
  exact hf'

/-- Caller-context endability remains valid during callee-local ending:
the caller's live lifetimes stay frozen, and its constraints remain entailed.
No new give-back obligation is imposed on a live caller borrow. -/
theorem type_argument_endable {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ Ξ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hD : D.WellFormed)
    (horder : ∀ c ∈ Γ.constraints, BC.LftLe Ξ (some c.shorter) (some c.longer))
    (hfrozen : Γ.live ⊆ Ξ.frozen) (hgroup : BC.NoOutliveFrozen Ξ Alpha) :
    ∀ {τ : BC.Ty}, τ.WellFormed D Δ → τ.ValidLifetimes Γ →
      τ.Endable D Δ Γ → τ.Endable D Δ (Ξ.kill Alpha) := by
  have hmk : FrozenForget.LftMorphism (FrozenForget.killOptFree Γ) Γ (Ξ.kill Alpha) :=
    caller_lifetime_morphism
      (fun c hc => (BC.Ctx.Le.killSet_self Ξ Alpha).lftLe (horder c hc))
  -- A lifetime valid in `Γ` dies in the ending context only if it is `∅`.
  have hback : ∀ {α : Option Lifetime}, BC.LftValid Γ α →
      BC.LftDead (Ξ.kill Alpha) α → BC.LftDead Γ α := by
    intro α hlive hd
    cases α with
    | none => exact .emptyDead rfl
    | some a =>
        exact (hd.not_live (hgroup.frozen_live (hfrozen (BC.LftValid_some.mp hlive)))).elim
  have hliveOf : ∀ {α : Option Lifetime},
      BC.LftValidV Γ (α >>= fun a => pure (BC.LftVar.free a)) → BC.LftValid Γ α := by
    intro α h
    rwa [BC.LftVar.monadLift_eq_ofOpt, BC.LftValidV_ofOpt] at h
  intro τ hw hl he
  revert hw hl
  induction he with
  | lit hv => intro _ _; exact .lit hv
  | var hv => intro _ _; exact .var hv
  | shrBorrow hv => intro _ _; exact .shrBorrow hv
  | bot hv => intro _ _; exact .bot hv
  | fnPtr hv => intro _ _; exact .fnPtr hv
  | symbolic hv => intro _ _; exact .symbolic hv
  | tuple hv _ ih =>
      intro hw hl
      subst hv
      have hws := BC.Ty.WellFormed.tuple_iff.mp hw
      have hls := BC.Ty.ValidLifetimes_tuple.mp hl
      exact .tuple rfl (fun i hi => ih i hi (hws _ (List.getElem_mem hi))
        (hls _ (List.getElem_mem hi)))
  | ifThenElse hv _ _ ih₀ ih₁ =>
      intro hw hl
      subst hv
      have hws := BC.Ty.WellFormed.ifThenElse_iff.mp hw
      have hls := BC.Ty.ValidLifetimes_ifThenElse.mp hl
      exact .ifThenElse rfl (ih₀ hws.2.1 hls.1) (ih₁ hws.2.2 hls.2)
  | mutBorrow hv hsub _ ih =>
      intro hw hl
      subst hv
      obtain ⟨_, hwp, hwc, _⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hw
      obtain ⟨hα, hlp, hlc⟩ := BC.Ty.ValidLifetimes_mutBorrow.mp hl
      exact .mutBorrow rfl
        (fun hd => subtype_transport hD hmk (hsub (hback (hliveOf hα) hd)) hwc hwp hlc hlp)
        (ih hwc hlc)
  | mutLoan hv _ ih =>
      intro hw hl
      subst hv
      exact .mutLoan rfl (ih (BC.Ty.WellFormed.mutLoan_iff.mp hw).1
        (BC.Ty.ValidLifetimes_mutLoan.mp hl).2)
  | shrLoan hv _ ih =>
      intro hw hl
      subst hv
      exact .shrLoan rfl (ih (BC.Ty.WellFormed.shrLoan_iff.mp hw).1
        (BC.Ty.ValidLifetimes_shrLoan.mp hl).2)
  | box hv _ ih =>
      intro hw hl
      subst hv
      exact .box rfl (ih (BC.Ty.WellFormed.box_iff.mp hw)
        (BC.Ty.ValidLifetimes_box.mp hl))
  | resBorrow hv _ hsub ih =>
      intro hw hl
      subst hv
      obtain ⟨_, hwp, hwf, _⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hw
      obtain ⟨_, hβ, hlp, hlf⟩ := BC.Ty.ValidLifetimes_resBorrow.mp hl
      exact .resBorrow rfl (ih hwp hlp)
        (fun hd => subtype_transport hD hmk (hsub (hback (hliveOf hβ) hd)) hwp hwf hlp hlf)
  | resLoan hv _ _ hsub ihc ihf =>
      intro hw hl
      subst hv
      obtain ⟨hpc, _, hwp, hwc, hwf, hαc, _⟩ := BC.Ty.WellFormed.resLoan_iff.mp hw
      obtain ⟨hα, _, hlp, hlc, hlf⟩ := BC.Ty.ValidLifetimes_resLoan.mp hl
      have hwm := BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hpc, hwp, hwc, hαc⟩
      exact .resLoan rfl (ihc hwc hlc) (ihf hwf hlf)
        (fun hd => subtype_transport hD hmk (hsub (hback (hliveOf hα) hd)) hwm
          (BC.Ty.WellFormed.bot_iff.mpr hwm)
          (BC.Ty.ValidLifetimes_mutBorrow.mpr ⟨hα, hlp, hlc⟩)
          (BC.Ty.ValidLifetimes_bot.mpr trivial))
  | @adtPending _ T T_d αs τs hv hd hpend hforg =>
      intro hw hl
      subst hv
      by_cases hp : BC.AdtLftPending (Ξ.kill Alpha) αs
      · exact .adtPending rfl hd hp (forgettable_transport hD hmk hforg hw hl)
      · -- a pending argument in `Γ` is `∅` (the arguments are valid), hence pending after ending
        obtain ⟨i, hi, hdi⟩ := hpend
        have hαs := (BC.Ty.ValidLifetimes_adt.mp hl).1
        have hlive : BC.LftValid Γ αs[i] :=
          BC.LftValidV_ofOpt.mp (hαs _ (List.mem_map_of_mem (List.getElem_mem hi)))
        exact (hp ⟨i, hi, by
          cases hα : αs[i] with
          | none => exact .emptyDead rfl
          | some a =>
              rw [hα] at hdi hlive
              exact (hdi.not_live (BC.LftValid_some.mp hlive)).elim⟩).elim
  | @adt _ T T_d αs τs hv hd hnp _ ih =>
      intro hw hl
      subst hv
      by_cases hp : BC.AdtLftPending (Ξ.kill Alpha) αs
      · -- a pending argument after ending was already dead (`∅`) in `Γ`
        obtain ⟨i, hi, hdi⟩ := hp
        have hαs := (BC.Ty.ValidLifetimes_adt.mp hl).1
        have hlive : BC.LftValid Γ αs[i] :=
          BC.LftValidV_ofOpt.mp (hαs _ (List.mem_map_of_mem (List.getElem_mem hi)))
        exact (hnp ⟨i, hi, hback hlive hdi⟩).elim
      · have hws := (BC.Ty.WellFormed.adt_iff.mp hw).2.1
        have hls := (BC.Ty.ValidLifetimes_adt.mp hl).2
        exact .adt rfl hd hp (fun j hj hsel => ih j hj hsel (hws _ (List.getElem_mem hj))
          (hls _ (List.getElem_mem hj)))
  | cons hv _ ih =>
      intro hw hl
      subst hv
      have hws := (BC.Ty.WellFormed.cons_iff.mp hw).2.2
      have hls := BC.Ty.ValidLifetimes_cons.mp hl
      exact .cons rfl (fun k hk => ih k hk (hws _ (List.getElem_mem hk))
        (hls _ (List.getElem_mem hk)))
  | variants hv _ ih =>
      intro hw hl
      subst hv
      have hws := (BC.Ty.WellFormed.variants_inv hw).2
      have hls := BC.Ty.ValidLifetimes_variants.mp hl
      exact .variants rfl (fun n υs hn k hk => ih n υs hn k hk (hws n υs hn k hk)
        (hls υs (BC.Variants.lookup_mem hn) _ (List.getElem_mem hk)))

theorem type_argument_endable_freeze {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {τ : BC.Ty} (hD : D.WellFormed)
    (hw : τ.WellFormed D Δ) (hl : τ.ValidLifetimes Γ) (he : τ.Endable D Δ Γ) :
    τ.Endable D Δ Γ.freeze := by
  simpa only [killSet_empty] using
    type_argument_endable (Γ := Γ) (Ξ := Γ.freeze) hD (fun _ hc => .assum hc)
      (fun _ hα => Finset.mem_union_left _ hα) (noOutliveFrozen_empty Γ.freeze) hw hl he


theorem type_argument_forgettable {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ Ξ : BC.LftCtx} {τ : BC.Ty} {inside : Bool} (hD : D.WellFormed)
    (horder : ∀ c ∈ Γ.constraints, BC.LftLe Ξ (some c.shorter) (some c.longer))
    (hw : τ.WellFormed D Δ) (hl : τ.ValidLifetimes Γ)
    (hf : BC.Forgettable D Δ Γ ∅ inside τ) :
    BC.Forgettable D Δ Ξ ∅ inside τ :=
  forgettable_transport hD (caller_lifetime_morphism horder) hf hw hl

end BorrowCheck.LLBCA.Call

end
