module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodyContext
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
import BorrowCheck.Tactics.Termination

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem values_wf_of_get {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (h : ∀ i (hi : i < vs.length), vs[i].WellFormed D Δ Γ Α allowDead) :
    Values.WellFormed D Δ Γ Α vs allowDead := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp), ih (fun i hi => h (i + 1) (by simp; omega))⟩

/-- Weakening the context only drops members of a lifetime filter that became dead. -/
private theorem filterLe_ctx_restore {Γ Γ' : BC.LftCtx} (hΓ : BC.Ctx.Le Γ Γ')
    {μ : Option Lifetime} {Α : BC.LftSet} :
    ∀ β ∈ BC.LftSet.filterLe Γ μ Α,
      BC.LftDead Γ' β ∨ ∃ γ ∈ BC.LftSet.filterLe Γ' μ Α, BC.LftLe Γ' β γ := by
  intro β hβ
  rcases BC.LftSet.filterLe_ctxLe hΓ β hβ with hm | hd
  · exact Or.inr ⟨β, hm, BC.LftLe.refl rfl⟩
  · exact Or.inl hd


/-- RC-11: a protection context mutually weakening `Γ'`, with the same ghosts, whose frozen
    anchors are frozen in `Γ'`, protects in `Γ'` (the return: the anchors of the body context are
    the caller's anchors frozen in the caller). -/
theorem ProtT.of_equiv {Γ Γ' : LLBCA.LftCtx} (hΓ : BC.Ctx.Le Γ Γ') (hΓ' : BC.Ctx.Le Γ' Γ)
    (hanc : ∀ g r, r ∈ Γ.frozen → (g, r) ∈ Γ.anchors → r ∈ Γ'.frozen) (hA : AnchorT Γ Γ')
    {G G' : Finset Lifetime} : ProtT Γ Γ' G G' := by
  refine ⟨fun r hl => ?_, fun G₀ _ hne r hr ha hk => ?_⟩
  · by_contra hn
    exact (hΓ.2 r hn).not_live hl
  · obtain ⟨g, hg⟩ := hne
    refine ⟨hanc g r hr (ha g (Finset.mem_inter.mp hg).1),
      fun g' hg' => hA g' r hr (ha g' (Finset.mem_inter.mp hg').1), ?_⟩
    rw [BC.LftLive.killSet_iff] at hk ⊢
    refine ⟨?_, fun ⟨g', hg', hle⟩ => hk.2 ⟨g', (Finset.mem_inter.mp hg').1, hΓ'.lftLe hle⟩⟩
    by_contra hn
    exact (hΓ'.2 r hn).not_live hk.1

section ReturnTransport

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LLBCA.LftCtx}

/-- A link `±Γ` read in a mutually weakening context whose frozen anchors stay frozen. -/
theorem _root_.BorrowCheck.LLBCA.SubtypeMixed.pm_return (hΓ : BC.Ctx.Le Γ Γ') (hΓ' : BC.Ctx.Le Γ' Γ)
    (hgh : Γ.ghosts = Γ'.ghosts)
    (hanc : ∀ g r, r ∈ Γ.frozen → (g, r) ∈ Γ.anchors → r ∈ Γ'.frozen) (hA : AnchorT Γ Γ')
    {Α : BC.LftSet} {τ τ' : BC.Value} (h : SubtypeMixed D Δ Γ Γ.ghosts (.pm Γ) Α τ τ') :
    SubtypeMixed D Δ Γ' Γ'.ghosts (.pm Γ') Α τ τ' :=
  h.transport_pol hΓ (KillSubPol.of_killSub (KillSub.of_le_sub hΓ hgh.subset))
    (AlphaRetargetIn.refl _ _) ⟨Γ', rfl, ProtT.of_equiv hΓ hΓ' hanc hA, hgh ▸ subset_rfl⟩

/-- The shared views read at `±Γ` (RC-18), as `SubtypeMixed.pm_return`. -/
theorem _root_.BorrowCheck.LLBCA.SharedSubtypeMixed.pm_return (hΓ : BC.Ctx.Le Γ Γ')
    (hΓ' : BC.Ctx.Le Γ' Γ) (hgh : Γ.ghosts = Γ'.ghosts)
    (hanc : ∀ g r, r ∈ Γ.frozen → (g, r) ∈ Γ.anchors → r ∈ Γ'.frozen) (hA : AnchorT Γ Γ')
    {τ τ' : BC.Value} (h : SharedSubtypeMixed D Δ Γ Γ.ghosts (.pm Γ) τ τ') :
    SharedSubtypeMixed D Δ Γ' Γ'.ghosts (.pm Γ') τ τ' :=
  h.transport_pol hΓ (KillSub.of_le_sub hΓ hgh.subset)
    ⟨Γ', rfl, ProtT.of_equiv hΓ hΓ' hanc hA, hgh ▸ subset_rfl⟩

/-- RC-8 payload links (read in `kill(Γ, α)`, protected in `Γ`), as `SubtypeMixed.pm_return`. -/
theorem _root_.BorrowCheck.LLBCA.SubtypeMixed.pm_kill_return (hΓ : BC.Ctx.Le Γ Γ') (hΓ' : BC.Ctx.Le Γ' Γ)
    (hgh : Γ.ghosts = Γ'.ghosts)
    (hanc : ∀ g r, r ∈ Γ.frozen → (g, r) ∈ Γ.anchors → r ∈ Γ'.frozen) (hA : AnchorT Γ Γ')
    {α : Option Lifetime} {Α : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeMixed D Δ (Γ.kill α) (Γ.kill α).ghosts (.pm Γ) Α τ τ') :
    SubtypeMixed D Δ (Γ'.kill α) (Γ'.kill α).ghosts (.pm Γ') Α τ τ' :=
  have hGk : (Γ'.kill α).ghosts ⊆ (Γ.kill α).ghosts :=
    LftCtx.ghosts_kill_anti hΓ (hgh ▸ subset_rfl) α
  h.transport_pol (hΓ.kill α) (KillSubPol.of_killSub (KillSub.of_le_dead (hΓ.kill α)
    ((GhostsDropDead.of_sub (Γ' := Γ'.toLftCtx) hgh.subset).kill α)))
    (AlphaRetargetIn.refl _ _) ⟨Γ', rfl, ProtT.of_equiv hΓ hΓ' hanc hA, hGk⟩

theorem subtypeSequence.return (hΓ : BC.Ctx.Le Γ Γ') (hΓ' : BC.Ctx.Le Γ' Γ)
    (hgh : Γ.ghosts = Γ'.ghosts)
    (hanc : ∀ g r, r ∈ Γ.frozen → (g, r) ∈ Γ.anchors → r ∈ Γ'.frozen) (hA : AnchorT Γ Γ')
    {Α : BC.LftSet} {τ_f : BC.Value} {τs : List BC.Value}
    (h : subtypeSequence D Δ Γ Α τ_f τs) : subtypeSequence D Δ Γ' Α τ_f τs := by
  induction τs generalizing τ_f with
  | nil => trivial
  | cons τ τs ih => exact ⟨h.1.pm_return hΓ hΓ' hgh hanc hA, ih h.2⟩

/-- Shared views (their pins read at `+Γ`), as `SubtypeMixed.pm_return`. -/
theorem _root_.BorrowCheck.LLBCA.SharedSubtypeVT.return (hD : D.WellFormed) (hΓ : BC.Ctx.Le Γ Γ') (hΓ' : BC.Ctx.Le Γ' Γ)
    (hg : BC.Ctx.Le Γ.killGhosts Γ'.killGhosts) (hgh : Γ.ghosts = Γ'.ghosts)
    (hanc : ∀ g r, r ∈ Γ.frozen → (g, r) ∈ Γ.anchors → r ∈ Γ'.frozen) (hA : AnchorT Γ Γ')
    {v : Value} {τ : BC.Value} (h : SharedSubtypeVT D Δ Γ v τ) : SharedSubtypeVT D Δ Γ' v τ :=
  SharedSubtypeVTP.mono_gen (fun X X' => X'.ghosts ⊆ Γ'.ghosts ∧ X'.ghosts ⊆ X.ghosts ∧
      GhostsDropDead X'.toLftCtx X.ghosts X'.ghosts)
    (fun α hle hP => ⟨(LftCtx.ghosts_kill_sub _ α).trans hP.1,
      LftCtx.ghosts_kill_anti hle hP.2.1 α, hP.2.2.kill α⟩)
    (fun hle _ hP hpin => PinProt.mono hD hle hP.2.2 (ProtT.of_equiv hΓ hΓ' hanc hA)
      hP.2.1 hg hgh.subset (fun h => nomatch h) hpin)
    (fun hle _ hP hs => hs.transport_pm hle hP.2.2 hP.2.1 (ProtT.of_equiv hΓ hΓ' hanc hA))
    hΓ hg ⟨subset_rfl, hgh ▸ subset_rfl, GhostsDropDead.of_sub hgh.subset⟩ h

/-- Function pointers (their pins read at `+Γ`), as `Value.WellFormed.fnPtr_mono_equiv`. -/
theorem Value.WellFormed.fnPtr_return (hD : D.WellFormed) {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hΓ'Γ : BC.Ctx.Le Γ' Γ)
    (hg : BC.Ctx.Le Γ.killGhosts Γ'.killGhosts) (hgh : Γ.ghosts = Γ'.ghosts)
    (hanc : ∀ g r, r ∈ Γ.frozen → (g, r) ∈ Γ.anchors → r ∈ Γ'.frozen) (hA : AnchorT Γ Γ')
    (hwf : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ' Α allowDead := by
  obtain ⟨f_d, hf, -⟩ := id hwf
  have hstar := Value.WellFormed.fnPtr_star hf hwf
  have hdead : ∀ α : Option Lifetime, BC.LftDead Γ' α ↔ BC.LftDead Γ α := by
    intro α
    constructor
    · intro hd
      cases hd with
      | mem hn => exact hΓ'Γ.2 _ hn
      | empty => exact .empty
    · intro hd
      cases hd with
      | mem hn => exact hΓΓ'.2 _ hn
      | empty => exact .empty
  have hend : BC.Value.endDeadLifetimes Γ' = BC.Value.endDeadLifetimes Γ := by
    funext τ
    simp only [BC.Value.endDeadLifetimes, hdead]
  have hp : ProtT Γ Γ' Γ.ghosts Γ'.ghosts := ProtT.of_equiv hΓΓ' hΓ'Γ hanc hA
  refine Value.WellFormed.fnPtr_of_star hf hwf
    (PinProt.mono hD hΓΓ' (GhostsDropDead.of_sub hgh.subset) hp (hgh ▸ subset_rfl) hg hgh.subset
      (fun _ α hd => (hdead α).mp hd) hwf.fnPtr_pin.1)
    (fun n C₀ τs_fn τ' heq j τ_j hj hF => hF.mono hΓΓ' (fun x hx => ?_) (fun x hx => ?_)) ?_
    (PinProt.mono hD hΓΓ' (GhostsDropDead.of_sub hgh.subset) hp (hgh ▸ subset_rfl) hg hgh.subset
      (fun _ α hd => (hdead α).mp hd) hwf.fnPtr_pinVisible)
  · exact Finset.mem_union_right _ (BC.Values.mem_foldl_allLifetimes_iff.mpr
      (Or.inr ⟨τ_j, List.mem_of_getElem? hj, hx⟩))
  · subst heq
    simp only [BC.Value.allLifetimes, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl hx))
  rw [hend]
  exact hstar.mono_equiv hΓΓ' hΓ'Γ

/-- The forgettability read at `±Γ` (RC-16a), as `SubtypeMixed.pm_return`. -/
theorem _root_.BorrowCheck.LLBCA.ForgettablePol.pm_return (hΓ : BC.Ctx.Le Γ Γ')
    (hΓ' : BC.Ctx.Le Γ' Γ)
    (hgh : Γ.ghosts = Γ'.ghosts)
    (hanc : ∀ g r, r ∈ Γ.frozen → (g, r) ∈ Γ.anchors → r ∈ Γ'.frozen) (hA : AnchorT Γ Γ')
    {Α : BC.LftSet} {inside : Bool} {v : Value} (h : ForgettablePol D Δ Γ (.pm Γ) Α inside v) :
    ForgettablePol D Δ Γ' (.pm Γ') Α inside v :=
  ForgettablePol.transport (ε := .pm Γ) hΓ (KillSub.of_le_sub hΓ hgh.subset)
    ⟨Γ', rfl, ProtT.of_equiv hΓ hΓ' hanc hA, hgh ▸ subset_rfl⟩ h

end ReturnTransport

/-- Context transport needs no global frozen-set inclusion when each opaque
payload retains its own frozen evidence at the target context. -/
theorem value_wf_return {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LLBCA.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value} (hD : D.WellFormed)
    (hΓ : BC.Ctx.Le Γ Γ') (hΓ' : BC.Ctx.Le Γ' Γ) (hgh : Γ.ghosts = Γ'.ghosts)
    (hanc : ∀ g r, r ∈ Γ.frozen → (g, r) ∈ Γ.anchors → r ∈ Γ'.frozen)
    (hvars : ∀ {P name w}, Read v P (.var name w) → w.Frozen Γ')
    (h : v.WellFormed D Δ Γ Α allowDead)
    (hA : AnchorT Γ Γ' := by anchorT_tac) :
    v.WellFormed D Δ Γ' Α allowDead := by
  have hdead : ∀ α, BC.LftDead Γ' α → BC.LftDead Γ α := fun _ hd => hΓ'.lftDead hd
  have hg : BC.Ctx.Le Γ.killGhosts Γ'.killGhosts := by
    rw [LftCtx.killGhosts_def, LftCtx.killGhosts_def, ← hgh]
    exact hΓ.killSet _
  cases v with
  | ifThenElse s b child τ_i_0 other =>
      exact ⟨value_wf_return hD hΓ hΓ' hgh hanc (fun hr => hvars (.ifThenElse rfl rfl hr)) h.1, h.2.1,
        h.2.2.1, h.2.2.2.1.mono hΓ hg, h.2.2.2.2⟩
  | resLoan res ℓ a₀ α p current vis b₀ β f ts =>
      obtain ⟨ha, hb, hab, hc, hcp, hpf, hseq, hh, hvis, hp, hf, hts⟩ := h
      refine ⟨hΓ.lftLe ha, hΓ.lftLe hb, hΓ.lftLe hab,
        (value_wf_return hD hΓ hΓ' hgh hanc (fun hr => hvars (.resLoan rfl rfl hr)) hc).change_alpha
          (filterLe_ctx_restore hΓ),
        hcp, hpf, subtypeSequence.return hΓ hΓ' hgh hanc hA hseq, ?_, (fun hv => hΓ.lftDead (hvis hv)), hp, hf, hts⟩
      intro hv
      obtain ⟨hd, ht, hforget⟩ := hh hv
      exact ⟨hΓ.lftDead hd, ht.pm_return hΓ hΓ' hgh hanc hA, hforget.pm_return hΓ hΓ' hgh hanc hA⟩
  | resBorrow res_b ℓ a₀ α p ts b₀ β f₀ f =>
      exact ⟨hΓ.lftLe h.1, hΓ.lftLe h.2.1, hΓ.lftLe h.2.2.1,
        fun hr => hΓ.lftDead (h.2.2.2.1 hr),
        (subtypeSequence.return hΓ hΓ' hgh hanc hA h.2.2.2.2.1).retarget_alpha (filterLe_ctx_restore hΓ), h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1.pm_return hΓ hΓ' hgh hanc hA, h.2.2.2.2.2.2.2⟩
  | cyclicResLoan vis ℓ Α_c b₀ β f ts current =>
      exact ⟨hΓ.lftLe h.1, fun hv => hΓ.lftDead (h.2.1 hv), subtypeSequence.return hΓ hΓ' hgh hanc hA h.2.2.1,
        value_wf_return hD hΓ hΓ' hgh hanc (fun hr => hvars (.cyclicResLoan rfl rfl hr)) h.2.2.2.1,
        h.2.2.2.2.1.pm_return hΓ hΓ' hgh hanc hA, h.2.2.2.2.2⟩
  | cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts =>
      exact ⟨hΓ.lftLe h.1,
        (CyclicCover.mono hΓ (fun _ => hdead) h.2.1).retarget (filterLe_ctx_restore hΓ),
        h.2.2.1, h.2.2.2.1.pm_return hΓ hΓ' hgh hanc hA,
        (subtypeSequence.return hΓ hΓ' hgh hanc hA h.2.2.2.2.1).retarget_alpha (filterLe_ctx_restore hΓ), h.2.2.2.2.2⟩
  | activatedResLoan α p c β f current =>
      exact ⟨hΓ.lftDead h.1, h.2.1,
        value_wf_return hD hΓ hΓ' hgh hanc (fun hr => hvars (.activatedResLoan rfl rfl hr)) h.2.2.1,
        h.2.2.2.pm_return hΓ hΓ' hgh hanc hA⟩
  | activatedResBorrow α p β f current =>
      exact ⟨h.1,
        value_wf_return hD hΓ hΓ' hgh hanc (fun hr => hvars (.activatedResBorrow rfl rfl hr)) h.2.1,
        h.2.2.pm_return hΓ hΓ' hgh hanc hA⟩
  | lit q l => trivial
  | fnPtr f τs τ_fn => exact Value.WellFormed.fnPtr_return hD hΓ hΓ' hg hgh hanc hA h
  | var name v =>
      obtain ⟨τ, ht, hw, htype, hf, hwt, hforget⟩ := h
      have hw' := value_wf_return hD hΓ hΓ' hgh hanc (fun hr => hvars (.var rfl rfl hr)) hw
      exact ⟨τ, ht, hw', htype.mono hΓ hg, hvars (.base rfl rfl), hwt,
        fun hi => (hforget hi).mono hΓ hg⟩
  | tuple vs =>
      apply values_wf_of_get
      intro i hi
      exact value_wf_return hD hΓ hΓ' hgh hanc
        (fun hr => hvars (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl hr))
        (Values.WellFormed.get h i hi)
  | mutLoan vis ℓ α₀ α τ_f τs =>
      exact ⟨hΓ.lftLe h.1, fun hv => hΓ.lftDead (h.2.1 hv),
        subtypeSequence.return hΓ hΓ' hgh hanc hA h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
      exact ⟨hΓ.lftLe h.1, h.2.1, h.2.2.1.mono hΓ hg,
        (value_wf_return hD hΓ hΓ' hgh hanc (fun hr => hvars (.derefMutBorrow rfl rfl hr))
          h.2.2.2.1).change_alpha (filterLe_ctx_restore hΓ), h.2.2.2.2⟩
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
      exact ⟨h.1, hΓ.lftDead h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.mono hΓ hg,
        h.2.2.2.2.2.1.mono hΓ hg, h.2.2.2.2.2.2⟩
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      exact ⟨fun hv => hΓ.lftDead (h.1 hv), CyclicCover.mono hΓ (fun _ => hdead) h.2.1,
        subtypeSequence.return hΓ hΓ' hgh hanc hA h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
      exact ⟨h.1, hΓ.lftDead h.2.1, h.2.2.1.pm_return hΓ hΓ' hgh hanc hA,
        value_wf_return hD hΓ hΓ' hgh hanc (fun hr => hvars (.cyclicMutBorrow rfl rfl hr))
          h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1.mono hΓ hg,
        h.2.2.2.2.2.2.2.1.mono hΓ hg, h.2.2.2.2.2.2.2.2⟩
  | virtualMutLoan α₀ α v τ_f τs =>
      exact ⟨value_wf_return hD hΓ hΓ' hgh hanc (fun hr => hvars (.virtualMutLoan rfl rfl hr)) h.1,
        hΓ.lftLe h.2.1,
        h.2.2.1.pm_kill_return hΓ hΓ' hgh hanc hA, subtypeSequence.return hΓ hΓ' hgh hanc hA h.2.2.2.1,
        h.2.2.2.2.1.pm_return hΓ hΓ' hgh hanc hA, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩
  | fakeMutLoan α v =>
      change v.WellFormed D Δ Γ Α allowDead at h
      change v.WellFormed D Δ Γ' Α allowDead
      exact value_wf_return hD hΓ hΓ' hgh hanc (fun hr => hvars (.fakeMutLoan rfl rfl hr)) h
  | shrLoan vis ℓ α v =>
      refine ⟨?_, value_wf_return hD hΓ hΓ' hgh hanc (fun hr => hvars (.shrLoan rfl rfl hr)) h.2⟩
      intro hv
      rcases h.1 hv with hd | ⟨γ, hγ, hl, hn⟩
      · exact Or.inl ⟨hd.1, hΓ.lftDead hd.2⟩
      · exact Or.inr ⟨γ, hγ, hΓ.lftLe hl, fun hd => hn (hdead γ hd)⟩
  | shrBorrow ℓ α₀ τ₀ α τ =>
      exact ⟨hΓ.lftLe h.1, h.2.1.pm_return hΓ hΓ' hgh hanc hA, h.2.2.1, h.2.2.2⟩
  | deadShrBorrow α τ₀ τ =>
      exact ⟨hΓ.lftDead h.1, h.2.1, h.2.2.1.pm_return hΓ hΓ' hgh hanc hA, h.2.2.2⟩
  | box v =>
      change v.WellFormed D Δ Γ Α allowDead at h
      change v.WellFormed D Δ Γ' Α allowDead
      exact value_wf_return hD hΓ hΓ' hgh hanc (fun hr => hvars (.derefBox rfl rfl hr)) h
  | adt T n cons αs τs vs =>
      obtain ⟨⟨T_d, hd, hshape, hα, hτ, hmlt, hfields⟩, hvs, hwt⟩ := h
      refine ⟨⟨T_d, hd, hshape, hα, hτ, hmlt, ?_⟩, ?_, hwt⟩
      · dsimp only
        intro τf he
        obtain ⟨hlen, hc, ht⟩ := hfields τf he
        exact ⟨hlen, hc, fun hcons i hi hi' => (ht hcons i hi hi').pm_return hΓ hΓ' hgh hanc hA⟩
      · apply values_wf_of_get
        intro i hi
        exact value_wf_return hD hΓ hΓ' hgh hanc
          (fun hr => hvars (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl hr))
          (hvs.get i hi)
  | bot v τ =>
      cases v with
      | none => exact h
      | some v =>
          exact ⟨h.1.pm_return hΓ hΓ' hgh hanc hA, h.2.1,
            value_wf_return hD hΓ hΓ' hgh hanc (fun hr => hvars (.bot rfl rfl hr)) h.2.2.1,
            h.2.2.2⟩
termination_by sizeOf v
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    first
      | decreasing_tactic
      | have hs := List.sizeOf_lt_of_mem (List.getElem_mem hi)
        simp only [Value.tuple.sizeOf_spec, Value.adt.sizeOf_spec]
        omega

/-- All cross-frame linkage transports with semantic context order; only
opaque payloads and the unchanged concretization require frozen provenance. -/
theorem wellFormedAndLive_return {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LLBCA.LftCtx} {Ω : Env}
    (hΓ : BC.Ctx.Le Γ Γ') (hΓ' : BC.Ctx.Le Γ' Γ) (hgh : Γ.ghosts = Γ'.ghosts)
    (hanc : ∀ g r, r ∈ Γ.frozen → (g, r) ∈ Γ.anchors → r ∈ Γ'.frozen)
    (hty : TyVarCtx.WellFormed D Δ Γ')
    (hvars : ∀ p ∈ Ω.bindings, ∀ {P name w}, Read p.2 P (.var name w) → w.Frozen Γ')
    (h : Env.WellFormedAndLive D Δ Γ Ω)
    (hA : AnchorT Γ Γ' := by anchorT_tac) :
    Env.WellFormedAndLive D Δ Γ' Ω := by
  have hg : BC.Ctx.Le Γ.killGhosts Γ'.killGhosts := by
    rw [LftCtx.killGhosts_def, LftCtx.killGhosts_def, ← hgh]
    exact hΓ.killSet _
  have hlive : ∀ α, BC.LftLive Γ α → BC.LftLive Γ' α := by
    intro α ha
    by_contra hn
    cases hΓ'.2 α hn with
    | mem hd => exact hd ha
  refine
    { declsWf := h.declsWf
      tyVarsWf := hty
      bindingsWf := fun p hp => value_wf_return h.declsWf hΓ hΓ' hgh hanc (hvars p hp)
        (h.bindingsWf p hp)
      symbolicAgreement := h.symbolicAgreement
      symbolicConditionalAgreement := h.symbolicConditionalAgreement
      conditionalAgreement := h.conditionalAgreement
      mlToMb := ?_
      mbToMl := ?_
      cmlToCmb := ?_
      cmbToCml := ?_
      rlToRb := by
        intro π res vis ℓ a₀ b₀ b α p f ts current hr
        obtain ⟨π_b, res_b, a_b, b_b, p_b, f_b₀, f_b, ts_b, hb, hp, hf⟩ := h.rlToRb hr
        exact ⟨π_b, res_b, a_b, b_b, p_b, f_b₀, f_b, ts_b, hb, hp.pm_return hΓ hΓ' hgh hanc hA, hf.pm_return hΓ hΓ' hgh hanc hA⟩
      rbToRl := by
        intro π res_b ℓ a₀ α b₀ β p f_0 f ts hr
        obtain ⟨π_l, res, vis, a_l, b_l, p_l, f_l, ts_l, current, hl, hp, hf⟩ := h.rbToRl hr
        exact ⟨π_l, res, vis, a_l, b_l, p_l, f_l, ts_l, current, hl, hp.pm_return hΓ hΓ' hgh hanc hA, hf.pm_return hΓ hΓ' hgh hanc hA⟩
      crlToCrb := by
        intro π vis ℓ A b₀ β f ts current hr
        obtain ⟨π_b, b_b, f_b₀, f_b, p, ts_b, hb, ht, hf⟩ := h.crlToCrb hr
        exact ⟨π_b, b_b, f_b₀, f_b, p, ts_b, hb, ht.pm_return hΓ hΓ' hgh hanc hA, hf.pm_return hΓ hΓ' hgh hanc hA⟩
      crbToCrl := by
        intro π ℓ A b₀ β f_0 f p ts hr
        obtain ⟨π_l, vis, b_l, f_l, ts_l, current, hl, ht, hf⟩ := h.crbToCrl hr
        exact ⟨π_l, vis, b_l, f_l, ts_l, current, hl, ht.pm_return hΓ hΓ' hgh hanc hA, hf.pm_return hΓ hΓ' hgh hanc hA⟩
      loanUnique := h.loanUnique
      borrowUnique := h.borrowUnique
      sbToSl := ?_
      allLive := fun p hp => Value.AllValidLifetimes.monoLive hlive (h.allLive p hp) }
  · intro π vis ℓ α₀ α τ_f τs hr
    obtain ⟨π', β₀, β, τ_p₀, τ_p, v, hr', hrel⟩ := h.mlToMb hr
    exact ⟨π', β₀, β, τ_p₀, τ_p, v, hr', hrel.1, hrel.2.pm_return hΓ hΓ' hgh hanc hA⟩
  · intro π ℓ α₀ α τ_p₀ τ_p v hr
    obtain ⟨π', vis, β₀, β, τ_f, τs, hr', hrel⟩ := h.mbToMl hr
    exact ⟨π', vis, β₀, β, τ_f, τs, hr', hrel.1, hrel.2.pm_return hΓ hΓ' hgh hanc hA⟩
  · intro π vis ℓ A α τ_f τs hr
    obtain ⟨π', β, τ_p_0, τ_p, τ_c_0, τ_c, v, hr', ht⟩ := h.cmlToCmb hr
    exact ⟨π', β, τ_p_0, τ_p, τ_c_0, τ_c, v, hr', ht.pm_return hΓ hΓ' hgh hanc hA⟩
  · intro π ℓ A β τ_p_0 τ_p τ_c_0 τ_c v hr
    obtain ⟨π', vis, α, τ_f, τs, hr', ht⟩ := h.cmbToCml hr
    exact ⟨π', vis, α, τ_f, τs, hr', ht.pm_return hΓ hΓ' hgh hanc hA⟩
  · intro π ℓ α₀ τ₀ α τ hr
    obtain ⟨π_l, vis, β, v_l, hr', hl, hs⟩ := h.sbToSl hr
    exact ⟨π_l, vis, β, v_l, hr', hΓ.lftLe hl,
      hs.return h.declsWf hΓ hΓ' hg hgh hanc hA⟩

/-- Restore the full held invariant without discarding the selected result
or any original-context frozen obligation. The provenance inputs must be
established by the selected realization, not inferred from an arbitrary body. -/
theorem simInvariant_return {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LLBCA.LftCtx} {held : List Value} {Ω : Env}
    (hΓ : BC.Ctx.Le Γ Γ') (hΓ' : BC.Ctx.Le Γ' Γ) (hgh : Γ.ghosts = Γ'.ghosts)
    (hanc : ∀ g r, r ∈ Γ.frozen → (g, r) ∈ Γ.anchors → r ∈ Γ'.frozen)
    (hty : TyVarCtx.WellFormed D Δ Γ')
    (hvars : ∀ p ∈ (Env.consAnonList held Ω).bindings,
      ∀ {P name w}, Read p.2 P (.var name w) → w.Frozen Γ')
    (houter : Env.OuterFramesFrozen Γ' Ω) (hgf : Γ'.GhostsFrozen)
    (h : Env.SimInvariant D Δ Γ held Ω)
    (hA : AnchorT Γ Γ' := by anchorT_tac) :
    Env.SimInvariant D Δ Γ' held Ω := by
  exact ⟨⟨wellFormedAndLive_return hΓ hΓ' hgh hanc hty hvars
    h.core.wellFormedAndLive,
    fun hmem hb => (h.core.anonDroppable hmem hb).pm_return hΓ hΓ' hgh hanc hA, houter⟩, h.closedCycles,
    h.borrowDepAcyclic, hgf⟩

/-- Original caller well-formedness supplies frozen provenance for every
opaque payload, including payloads inside a held argument. -/
theorem var_payload_frozen_of_wf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v w : Value} {P : PathElems} {name : String}
    (hw : v.WellFormed D Δ Γ Α allowDead) (hr : Read v P (.var name w)) :
    w.Frozen Γ := by
  obtain ⟨Α', hv⟩ := hw.read hr
  obtain ⟨τ, ht, hv, htype, hf, hwt, hforget⟩ := hv
  exact hf

/-- Return-context inclusion gives the semantic order needed by restoration,
but deliberately makes no false assertion about frozen-set inclusion. The body
context also derives the constraints of the caller (`hcon`), so the two contexts
derive the same orderings. -/
theorem return_context_transport {Γ_b Γ : BC.LftCtx} (h : Γ_b.Le Γ.freeze)
    (hcon : ∀ c ∈ Γ.constraints, BC.LftLe Γ_b (some c.shorter) (some c.longer)) :
    BC.Ctx.Le Γ_b Γ ∧ BC.Ctx.Le Γ Γ_b := by
  have hl : ∀ α, BC.LftLive Γ_b α ↔ BC.LftLive Γ α :=
    fun α => lftCtx_le_live_iff h α
  have hback : BC.Ctx.Le Γ.freeze Γ :=
    ⟨fun _ hc => .assum hc, fun _ hn => .mem hn⟩
  refine ⟨⟨?_, ?_⟩, hcon, ?_⟩
  · intro c hc
    have he := h.2.2 (some c.shorter) (some c.longer) (.assum hc)
    exact hback.lftLe he
  · intro α hn
    exact .mem (fun ha => hn ((hl α).mpr ha))
  · intro α hn
    exact .mem (fun ha => hn ((hl α).mp ha))

/-- Once a selected body retains opaque-payload and outer-frame provenance,
return restores the original caller context while keeping arbitrary held
values and their counted dependency graph unchanged. -/
theorem return_restore_held {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_b Γ : LLBCA.LftCtx}
    {held : List Value} {Ω : Env}
    (hΓ : Γ_b.Le Γ.freeze)
    (hcon : ∀ c ∈ Γ.constraints, BC.LftLe Γ_b (some c.shorter) (some c.longer))
    (hty : TyVarCtx.WellFormed D Δ Γ)
    (hvars : ∀ p ∈ (Env.consAnonList held Ω).bindings,
      ∀ {P name w}, Read p.2 P (.var name w) → w.Frozen Γ)
    (houter : Env.OuterFramesFrozen Γ Ω) (hgf : Γ.GhostsFrozen)
    (h : Env.SimInvariant D Δ Γ_b held Ω) :
    Env.SimInvariant D Δ Γ held Ω := by
  obtain ⟨hc, hc'⟩ := return_context_transport hΓ.toBC hcon
  /- RC-11: the anchors of the body context are those of `freeze(Γ)`, the caller's anchors
     frozen in the caller (`Γ_b ≤ freeze(Γ)`), so every protection of the restored links stays a
     protection in the caller context (`ProtT.of_equiv`). -/
  have hanc : ∀ g r, r ∈ Γ_b.frozen → (g, r) ∈ Γ_b.anchors → r ∈ Γ.frozen := fun g r _ ha => by
    rw [hΓ.anchors] at ha
    exact (Finset.mem_filter.mp ha).2.2
  have hA : AnchorT Γ_b Γ := fun g r _ ha => by
    rw [hΓ.anchors] at ha
    exact (Finset.mem_filter.mp ha).1
  exact simInvariant_return hc hc' hΓ.ghosts hanc hty hvars houter hgf h hA

end BorrowCheck.LLBCA.Call

end
