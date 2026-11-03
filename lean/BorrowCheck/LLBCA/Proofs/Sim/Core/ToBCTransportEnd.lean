/-
  BorrowCheck.LLBCA.Proofs.Sim.Core.ToBCTransportEnd — BC's Reorg-EndLifetimes in the
  BC view `toBC(Γ)` of an LLBC^α lifetime context, ending `Α`, seen in `Γ.toLftCtx`,
  where it ends `Α ∖ hidden(Γ)`: the hidden lifetimes of `Α` are dead in `toBC(Γ)` and
  kill nothing there (they are unconstrained), so
  `toBC(kill(Γ, Α ∖ hidden(Γ))) = kill(toBC(Γ), Α)`, and `no_outlive_frozen`,
  endability and lifetime ending of an environment avoiding the hidden lifetimes (in
  `lifetimes_nl`) agree between the two contexts. Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Core.ToBCTransport
public import BorrowCheck.BC.Proofs.EndLifetimesNl

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (Lifetime LftConstraint LftLive LftLe LftDead LftAvoids)

/-- `Γ.toLftCtx` has the constraints of `toBC(Γ)` and fewer dead lifetimes. -/
theorem LftCtx.HiddenCtxWf.lftLe_toBC {Γ : LftCtx} (h : Γ.HiddenCtxWf)
    {a b : Option Lifetime} (hle : LftLe Γ.toLftCtx a b) : LftLe Γ.toBC a b := by
  induction hle with
  | refl he => exact .refl he
  | assum hc => exact .assum (by rw [h.toBC_constraints]; exact hc)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd =>
      refine .deadLe ?_
      cases hd with
      | empty => exact .empty
      | mem hx => exact .mem fun hl => hx (h.live hl)

/-- A live lifetime with no constraint is below nothing but itself. -/
theorem LftLe.eq_of_unconstrained {Γ : BC.LftCtx} {η : Lifetime} (hη : LftLive Γ η)
    (hc : ∀ c ∈ Γ.constraints, c.shorter ≠ η) {a b : Option Lifetime} (hle : LftLe Γ a b) :
    a = some η → b = some η := by
  induction hle with
  | refl he => intro ha; exact he ▸ ha
  | assum hm =>
      intro ha
      injection ha with ha
      exact absurd ha (hc _ hm)
  | trans _ _ ih₁ ih₂ => intro ha; exact ih₂ (ih₁ ha)
  | deadLe hd =>
      intro ha
      subst ha
      exact absurd hd (fun hd => (BC.LftDead.not_live hd) hη)

/-- The seeds `Α ∖ hidden(Γ)` kill, in `Γ.toLftCtx`, exactly the non-hidden live lifetimes
    that the seeds `Α` kill in `toBC(Γ)`. -/
theorem LftCtx.HiddenCtxWf.killed_iff {Γ : LftCtx} (h : Γ.HiddenCtxWf)
    (Alpha : Finset Lifetime) {β : Lifetime} (hβ : β ∈ Γ.live) (hβh : β ∉ Γ.hidden) :
    (∃ α ∈ Alpha \ Γ.hidden, LftLe Γ.toLftCtx (some β) (some α)) ↔
      ∃ α ∈ Alpha, LftLe Γ.toBC (some β) (some α) := by
  constructor
  · rintro ⟨α, hα, hle⟩
    exact ⟨α, (Finset.mem_sdiff.mp hα).1, h.lftLe_toBC hle⟩
  · rintro ⟨α, hα, hle⟩
    have hβl : LftLive Γ.toBC β := h.toBC_live_iff.mpr ⟨hβ, hβh⟩
    have hαh : α ∉ Γ.hidden := fun hαh =>
      BC.LftDead.not_live
        ((BC.LftDead.mem (h.hidden_not_toBC_live α hαh)).leDead hle) hβl
    refine ⟨α, Finset.mem_sdiff.mpr ⟨hα, hαh⟩, h.lftLe hle ?_⟩
    intro z hz he
    cases he
    exact hβh hz

/-- The seeds `Α ∖ hidden(Γ)` kill no hidden lifetime. -/
theorem LftCtx.HiddenCtxWf.hidden_not_killed {Γ : LftCtx} (h : Γ.HiddenCtxWf)
    (Alpha : Finset Lifetime) {η : Lifetime} (hη : η ∈ Γ.hidden) :
    ¬ ∃ α ∈ Alpha \ Γ.hidden, LftLe Γ.toLftCtx (some η) (some α) := by
  rintro ⟨α, hα, hle⟩
  have he := LftLe.eq_of_unconstrained (h.1 hη)
    (fun c hc he => (h.2.2 c.shorter c.longer hc).1 (he ▸ hη)) hle rfl
  injection he with he
  exact (Finset.mem_sdiff.mp hα).2 (he ▸ hη)

/-- Killing `Α ∖ hidden(Γ)` keeps every hidden lifetime. -/
theorem LftCtx.HiddenCtxWf.killSet_hidden {Γ : LftCtx} (h : Γ.HiddenCtxWf)
    (Alpha : Finset Lifetime) : (Γ.killSet (Alpha \ Γ.hidden)).hidden = Γ.hidden := by
  change Γ.hidden ∩ (Γ.toLftCtx.killSet (Alpha \ Γ.hidden)).live = Γ.hidden
  refine Finset.inter_eq_left.mpr fun η hη => ?_
  simp only [BC.LftCtx.killSet, Finset.mem_filter]
  exact ⟨h.1 hη, h.hidden_not_killed Alpha hη⟩

theorem LftCtx.HiddenCtxWf.killSet {Γ : LftCtx} (h : Γ.HiddenCtxWf)
    (Alpha : Finset Lifetime) : (Γ.killSet (Alpha \ Γ.hidden)).HiddenCtxWf := by
  rw [LftCtx.HiddenCtxWf, h.killSet_hidden Alpha]
  refine ⟨fun η hη => ?_, ?_, fun a b hab => ?_⟩
  · change η ∈ (Γ.toLftCtx.killSet (Alpha \ Γ.hidden)).live
    simp only [BC.LftCtx.killSet, Finset.mem_filter]
    exact ⟨h.1 hη, h.hidden_not_killed Alpha hη⟩
  · rw [← Finset.subset_empty, ← h.2.1]
    refine Finset.inter_subset_inter_left ?_
    intro x hx
    change x ∈ (Γ.toLftCtx.killSet (Alpha \ Γ.hidden)).frozen at hx
    simp only [BC.LftCtx.killSet, Finset.mem_filter] at hx
    exact hx.1
  · change (⟨a, b⟩ : LftConstraint) ∈ (Γ.toLftCtx.killSet (Alpha \ Γ.hidden)).constraints at hab
    simp only [BC.LftCtx.killSet, Finset.mem_filter] at hab
    exact h.2.2 a b hab.1

/-- **`toBC(kill(Γ, Α ∖ hidden(Γ))) = kill(toBC(Γ), Α)`.** -/
theorem LftCtx.HiddenCtxWf.toBC_killSet {Γ : LftCtx} (h : Γ.HiddenCtxWf)
    (Alpha : Finset Lifetime) :
    (Γ.killSet (Alpha \ Γ.hidden)).toBC = Γ.toBC.killSet Alpha := by
  have h' := h.killSet Alpha
  have hH := h.killSet_hidden Alpha
  apply bcLftCtx_ext
  · rw [h'.toBC_live, hH]
    ext β
    change β ∈ (Γ.toLftCtx.killSet (Alpha \ Γ.hidden)).live \ Γ.hidden ↔
      β ∈ (Γ.toBC.killSet Alpha).live
    simp only [BC.LftCtx.killSet, Finset.mem_sdiff, Finset.mem_filter, h.toBC_live]
    constructor
    · rintro ⟨⟨hβ, hk⟩, hβh⟩
      exact ⟨⟨hβ, hβh⟩, fun hk' => hk (by
        simpa only [Finset.mem_sdiff] using (h.killed_iff Alpha hβ hβh).mpr hk')⟩
    · rintro ⟨⟨hβ, hβh⟩, hk⟩
      exact ⟨⟨hβ, fun hk' => hk ((h.killed_iff Alpha hβ hβh).mp (by
        simpa only [Finset.mem_sdiff] using hk'))⟩, hβh⟩
  · rw [h'.toBC_frozen]
    ext β
    change β ∈ (Γ.toLftCtx.killSet (Alpha \ Γ.hidden)).frozen ↔ β ∈ (Γ.toBC.killSet Alpha).frozen
    simp only [BC.LftCtx.killSet, Finset.mem_filter, h.toBC_frozen]
    refine and_congr_right fun hβ => not_congr (h.killed_iff Alpha (Γ.frozenLive hβ) ?_)
    intro hβh
    have hm : β ∈ Γ.hidden ∩ Γ.frozen := Finset.mem_inter.mpr ⟨hβh, hβ⟩
    rw [h.2.1] at hm
    exact Finset.notMem_empty β hm
  · rw [h'.toBC_constraints]
    ext c
    change c ∈ (Γ.toLftCtx.killSet (Alpha \ Γ.hidden)).constraints ↔
      c ∈ (Γ.toBC.killSet Alpha).constraints
    simp only [BC.LftCtx.killSet, Finset.mem_filter, h.toBC_constraints]
    refine and_congr_right fun hc => not_congr ?_
    have hv := Γ.liveValid c hc
    have hnh := h.2.2 c.shorter c.longer hc
    have hs := h.killed_iff Alpha hv.1 hnh.1
    have hl := h.killed_iff Alpha hv.2 hnh.2
    constructor
    · rintro ⟨γ, hγ, hle | hle⟩
      · obtain ⟨γ', hγ', hle'⟩ := hs.mp ⟨γ, hγ, hle⟩
        exact ⟨γ', hγ', Or.inl hle'⟩
      · obtain ⟨γ', hγ', hle'⟩ := hl.mp ⟨γ, hγ, hle⟩
        exact ⟨γ', hγ', Or.inr hle'⟩
    · rintro ⟨γ, hγ, hle | hle⟩
      · obtain ⟨γ', hγ', hle'⟩ := hs.mpr ⟨γ, hγ, hle⟩
        exact ⟨γ', hγ', Or.inl hle'⟩
      · obtain ⟨γ', hγ', hle'⟩ := hl.mpr ⟨γ, hγ, hle⟩
        exact ⟨γ', hγ', Or.inr hle'⟩

/-- `no_outlive_frozen(toBC(Γ), Α)` gives `no_outlive_frozen(Γ, Α ∖ hidden(Γ))`. -/
theorem LftCtx.HiddenCtxWf.noOutliveFrozen {Γ : LftCtx} (h : Γ.HiddenCtxWf)
    {Alpha : Finset Lifetime} (hg : BC.NoOutliveFrozen Γ.toBC Alpha) :
    BC.NoOutliveFrozen Γ.toLftCtx (Alpha \ Γ.hidden) := by
  rintro ⟨α, hα, hd⟩
  have h' := h.killSet Alpha
  have hαh : α ∉ Γ.hidden := fun hαh => by
    have hm : α ∈ Γ.hidden ∩ Γ.frozen := Finset.mem_inter.mpr ⟨hαh, hα⟩
    rw [h.2.1] at hm
    exact Finset.notMem_empty α hm
  refine hg ⟨α, by rw [h.toBC_frozen]; exact hα, .mem fun hl => ?_⟩
  rw [← h.toBC_killSet Alpha] at hl
  exact BC.LftDead.not_live hd (h'.live hl)

private theorem bcAvoids_of_sub {Z : Finset Lifetime} {τ τ' : BC.Value} (h : BCAvoids Z τ)
    (hs : ∀ x ∈ τ'.lifetimes, x ∈ τ.lifetimes) : BCAvoids Z τ' :=
  fun z hz hm => h z hz (hs z hm)

private theorem mem_foldl_of_mem {τs : List BC.Value} {τ : BC.Value} (hτ : τ ∈ τs)
    {x : Lifetime} (hx : x ∈ τ.lifetimes) : x ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ :=
  BC.Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨τ, hτ, hx⟩)

/-- **Endability along a weakening except on `Z`** with the same dead lifetimes outside `Z`,
    for a well-formed closed type avoiding `Z` (in `lifetimes_nl`). -/
theorem bcEndable_of_leExcept {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Z : Finset Lifetime} {Γ₁ Γ₂ : BC.LftCtx}
    (hle : BC.Ctx.LeExcept Z Γ₁ Γ₂) (hZ : ∀ z ∈ Z, z ∉ Γ₁.live)
    (hback : ∀ a, LftDead Γ₂ a → LftDead Γ₁ a)
    {τ : BC.Value} (h : τ.Endable D Δ Γ₁) (hw : τ.WellFormedL D Δ) (hc : τ.Closed)
    (hτ : BCAvoids Z τ) : τ.Endable D Δ Γ₂ := by
  have hb := subtypeBlock_leExcept_nl (Δ := Δ) hD hle hZ
  induction h with
  | lit hv => exact .lit hv
  | var hv => exact .var hv
  | @tuple v τs hv hs ih =>
      subst hv
      simp only [BC.Value.WellFormedL.tuple_iff] at hw
      simp only [BC.Value.Closed, BC.Value.ClosedIn, BC.Values.LC_iff] at hc
      refine .tuple rfl fun i hi => ih i hi (hw _ (List.getElem_mem hi))
        (hc _ (List.getElem_mem hi)) (bcAvoids_of_sub hτ fun x hx => ?_)
      simp only [BC.Value.lifetimes]
      exact mem_foldl_of_mem (List.getElem_mem hi) hx
  | @mutBorrow v α τ_p τ_c hv hd hs ih =>
      subst hv
      simp only [BC.Value.WellFormedL.mutBorrow_iff] at hw
      simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
      have hp : BCAvoids Z τ_p := bcAvoids_of_sub hτ fun x hx => by
        simp only [BC.Value.lifetimes, Finset.mem_union]; exact Or.inl (Or.inr hx)
      have hcv : BCAvoids Z τ_c := bcAvoids_of_sub hτ fun x hx => by
        simp only [BC.Value.lifetimes, Finset.mem_union]; exact Or.inr hx
      exact .mutBorrow rfl
        (fun hdead => hb.2.1 (hd (hback _ hdead)) hw.2.2 hc.2.2 hcv hp BC.LftSet.lifetimes_empty)
        (ih hw.2.2 hc.2.2 hcv)
  | shrBorrow hv => exact .shrBorrow hv
  | @mutLoan v α τ' hv hs ih =>
      subst hv
      simp only [BC.Value.WellFormedL.mutLoan_iff] at hw
      simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
      exact .mutLoan rfl (ih hw hc.2 (bcAvoids_of_sub hτ fun x hx => by
        simp only [BC.Value.lifetimes, Finset.mem_union]; exact Or.inr hx))
  | @shrLoan v α τ' hv hs ih =>
      subst hv
      simp only [BC.Value.WellFormedL.shrLoan_iff] at hw
      simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
      exact .shrLoan rfl (ih hw hc.2 (bcAvoids_of_sub hτ fun x hx => by
        simp only [BC.Value.lifetimes, Finset.mem_union]; exact Or.inr hx))
  | @resBorrow v α β τ_p τ_f hv hp hd ih =>
      subst hv
      simp only [BC.Value.WellFormedL.resBorrow_iff] at hw
      simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
      have hpv : BCAvoids Z τ_p := bcAvoids_of_sub hτ fun x hx => by
        simp only [BC.Value.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl (Or.inr hx))
      have hfv : BCAvoids Z τ_f := bcAvoids_of_sub hτ fun x hx => by
        simp only [BC.Value.lifetimes, Finset.mem_union]; exact Or.inr hx
      exact .resBorrow rfl (ih hw.2.1 hc.2.1 hpv)
        (fun hdead => hb.2.1 (hd (hback _ hdead)) hw.2.1 hc.2.1 hpv hfv BC.LftSet.lifetimes_empty)
  | @resLoan v α β τ_p τ_c τ_f hv hsc hsf hd ihc ihf =>
      subst hv
      simp only [BC.Value.WellFormedL.resLoan_iff] at hw
      simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
      have hcv : BCAvoids Z τ_c := bcAvoids_of_sub hτ fun x hx => by
        simp only [BC.Value.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl (Or.inr hx))
      have hfv : BCAvoids Z τ_f := bcAvoids_of_sub hτ fun x hx => by
        simp only [BC.Value.lifetimes, Finset.mem_union]; exact Or.inr hx
      refine .resLoan rfl (ihc hw.2.2.2.1 hc.2.2.1 hcv) (ihf hw.2.2.2.2 hc.2.2.2.2 hfv) ?_
      intro hdead
      have hwm : (BC.Value.mutBorrow (α >>= fun a => pure (BC.LftVar.free a)) τ_p τ_c).WellFormedL
          D Δ :=
        BC.Value.WellFormedL.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.1, hw.2.2.2.1⟩
      have hcm : (BC.Value.mutBorrow (α >>= fun a => pure (BC.LftVar.free a)) τ_p τ_c).Closed :=
        ⟨hc.1, hc.2.1, hc.2.2.1⟩
      refine hb.2.1 (hd (hback _ hdead)) hwm hcm (bcAvoids_of_sub hτ fun x hx => ?_)
        (fun z _ hm => by simp [BC.Value.lifetimes] at hm) BC.LftSet.lifetimes_empty
      simp only [BC.Value.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with (hx | hx) | hx
      · exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
      · exact Or.inl (Or.inl (Or.inr hx))
  | @box v τ' hv hs ih =>
      subst hv
      simp only [BC.Value.WellFormedL.box_iff] at hw
      simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
      exact .box rfl (ih hw hc (bcAvoids_of_sub hτ fun x hx => by
        simpa only [BC.Value.lifetimes] using hx))
  | bot hv => exact .bot hv
  | fnPtr hv => exact .fnPtr hv
  | @adtPending v T T_d αs τs hv hdecl hp hf =>
      subst hv
      refine .adtPending rfl hdecl ?_ (hb.2.2 hf hw hc hτ BC.LftSet.lifetimes_empty)
      obtain ⟨i, hi, hd⟩ := hp
      refine ⟨i, hi, hle.lftDead hd ?_⟩
      intro z hz he
      refine hτ z hz ?_
      simp only [BC.Value.lifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap]
      refine Or.inl ⟨BC.LftVar.ofOpt αs[i], List.mem_map_of_mem (List.getElem_mem hi), ?_⟩
      simp [he, BC.LftVar.ofOpt, BC.LftVar.toFree?]
  | @adt v T T_d αs τs hv hdecl hnp hsel ih =>
      subst hv
      refine .adt rfl hdecl (fun ⟨i, hi, hd⟩ => hnp ⟨i, hi, hback _ hd⟩) fun j hj hfj => ?_
      exact ih j hj hfj ((BC.Value.WellFormedL.adt_iff.mp hw).2 _ (List.getElem_mem hj))
        (BC.Values.LC_iff.mp hc.2 _ (List.getElem_mem hj))
        (bcAvoids_of_sub hτ fun x hx => by
          simp only [BC.Value.lifetimes, Finset.mem_union]
          exact Or.inr (mem_foldl_of_mem (List.getElem_mem hj) hx))
  | @cons v T n τs υs hv hs ih =>
      subst hv
      refine .cons rfl fun k hk => ?_
      exact ih k hk ((BC.Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk))
        (BC.Values.LC_iff.mp hc.2 _ (List.getElem_mem hk))
        (bcAvoids_of_sub hτ fun x hx => by
          simp only [BC.Value.lifetimes]
          exact mem_foldl_of_mem (List.getElem_mem hk) hx)
  | symbolic hv => exact .symbolic hv
  | @ifThenElse v s τ₀ τ₁ hv h₀ h₁ ih₀ ih₁ =>
      subst hv
      simp only [BC.Value.WellFormedL.ifThenElse_iff] at hw
      simp only [BC.Value.Closed, BC.Value.ClosedIn] at hc
      exact .ifThenElse rfl
        (ih₀ hw.2.1 hc.1 (bcAvoids_of_sub hτ fun x hx => by
          simp only [BC.Value.lifetimes, Finset.mem_union]; exact Or.inl hx))
        (ih₁ hw.2.2 hc.2 (bcAvoids_of_sub hτ fun x hx => by
          simp only [BC.Value.lifetimes, Finset.mem_union]; exact Or.inr hx))

/-- Endability in `toBC(Γ)` gives endability in `Γ.toLftCtx`, for an environment whose
    bindings are well formed, closed, and avoid the hidden lifetimes. -/
theorem LftCtx.HiddenCtxWf.endable {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Γ : LftCtx} (h : Γ.HiddenCtxWf) {Ω : BC.Env} (hE : BC.Endable D Δ Γ.toBC Ω)
    (hw : ∀ p ∈ Ω.bindings, p.2.WellFormedL D Δ ∧ p.2.Closed) (hΩ : BCEnvAvoids Γ.hidden Ω) :
    BC.Endable D Δ Γ.toLftCtx Ω := by
  intro p hp
  refine bcEndable_of_leExcept hD h.leExcept h.hidden_not_toBC_live (fun a hd => ?_) (hE p hp)
    (hw p hp).1 (hw p hp).2 (hΩ p hp)
  cases hd with
  | empty => exact .empty
  | mem hx => exact .mem fun hl => hx (h.live hl)

/-- Lifetime ending in `toBC(Γ)` is lifetime ending in `Γ.toLftCtx`, for an environment
    avoiding the hidden lifetimes. -/
theorem LftCtx.HiddenCtxWf.envEndLifetimes {D : BC.DeclCtx} {Γ : LftCtx} (h : Γ.HiddenCtxWf)
    {Ω Ω' : BC.Env} (hE : BC.Env.EndLifetimes D Γ.toBC Ω Ω') (hΩ : BCEnvAvoids Γ.hidden Ω) :
    BC.Env.EndLifetimes D Γ.toLftCtx Ω Ω' := by
  unfold BC.Env.EndLifetimes at hE ⊢
  unfold BCEnvAvoids at hΩ
  generalize Ω.bindings = ps at hE hΩ
  generalize Ω'.bindings = qs at hE
  induction hE with
  | nil => exact .nil
  | @cons p q ps qs hpq _ ih =>
      refine .cons ⟨hpq.1, hpq.2.congr_agree_nl _ fun x hx => ?_⟩
        (ih fun r hr => hΩ r (List.mem_cons_of_mem _ hr))
      have hxh : x ∉ Γ.hidden := fun hxh => hΩ p (List.mem_cons_self ..) x hxh hx
      constructor
      · exact fun hl => (h.toBC_live_iff.mp hl).1
      · exact fun hl => h.toBC_live_iff.mpr ⟨hl, hxh⟩

end BorrowCheck.LLBCA

end
