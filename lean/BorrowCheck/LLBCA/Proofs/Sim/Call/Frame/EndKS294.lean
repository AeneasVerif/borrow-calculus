module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.KSaGiveBack226
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MembersWalk252
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkCarry191
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkAL

/-!
# The kill-step half of the End kit at the walk exit (round m294A, END-KS)

Round END-KS of `reports/bc3-wI-m281.md` (§3, plan round 4): the kill-step half of the End kit
(`Env.SimKitKS`: F-OUT2, P2-K-W, P2-K-H) at the exit of the post-phase walk, from `sim_inv` at the
End's entry, without the row `Env.SimKitOpen.bridge`.

* **Phase 1, P2-K-H** (`ReorgEnd.outerProtKillFormsH_exit_m294A`): Route K at the outer protected
  class `ReorgEnd.KSClassAF_m107B` (entry `ReorgEnd.ksClassAF_entry_m287A` from the stored P2-K-W
  and P2-K-H, run `ReorgEnd.startClassFormsRestS_run_m231B`, moving rest
  `Env.ClassKillFormsMovingRest.af_m231B`), then the exit-class step: a P2-K-H subject at the end
  of the run is an entry subject of the class (hidden lifetimes, anchors and the current frame are
  kept by the run, `kill(Γ, Α)` has `Γ`'s frozen lifetimes and fewer live ones, a hidden view is
  not frozen). With it, `ReorgEnd.simKitKS_walkStart_m226B` is reached:
  `ReorgEnd.simKitKS_walkStart_m294A`.
* **The post-phase walk** (`Env.SimKitKS.postWalk_m294A`): every subject of the three clauses is a
  member (`Env.memLfts_m210C` tracks its initial lifetime, or its live, non-frozen view), so one
  carry serves the three (`Env.SimKitKS.stepM_m294A` from `Env.KSSource_m294A`, "every outer,
  non-visible member of the target comes from the source with its typings in every killed
  context, its fold exemption and its frame"). Each walk step rewrites a fold anchor; off it the
  step is a write whose BC view does not change (`Env.ksSource_of_write_m294A`); below it the
  borrow is the source's (`EnvWrite.anchorBack_m183A`, `EnvWrite.fieldInsert_back_m163B`) unless
  the step's path crosses it:
  - W, ARL-LIFT: a crossed member is impossible — the member fact (`outer_unexposed`, carried
    along the walk, `Env.MembersUnexposed_m210C.postWalkStep_m252B`) makes a member on a folded
    spine of an outer binding buried, `Env.CrossedUnburied` (a conjunct of both steps) makes a
    crossed borrow unburied, and the step's path is a folded spine
    (`Value.RaiseWrap.foldedSpine_m294A`, the loan spine of ARL-LIFT);
  - gated DEAD-RIGHT-F: the gate (`Env.DrStepGated_m20w3`, widened in this round to the members,
    `Env.DrMemberSel_m294A`) gives the crossing fact (`Env.PostWalkStepDRG.anchorM_m294A`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

section EndKS294

variable {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω Ω_b Ω_f : Env}
  {Ω'_r : BC.Env}

/-- **P2-K-H at the end of the checked End run, from `sim_inv` at the entry** (round m294A; the
    hypothesis `hH` of `ReorgEnd.simKitKS_walkStart_m226B`): Route K at
    `ReorgEnd.KSClassAF_m107B` carries the kill-step at the view of every member of the outer
    protected class (at a view that is not frozen) from the entry to `Ω_f`; a P2-K-H subject of
    `Ω_f` in `kill(Γ, Α)` is such a member — outside the current frame of the entry (the run keeps
    its length), `α₀` hidden at the entry (the run keeps the hidden lifetimes), protected in `Γ`
    at the entry (`kill(Γ, Α)` has fewer live lifetimes, the run keeps the anchor pairs), neither
    frozen nor frozen-reached in `Γ` at the entry (`kill(Γ, Α)` has `Γ`'s frozen lifetimes,
    `BC.NoOutliveFrozen`), off the folds of `Ω_f` hiding its chain at the entry (the chains are
    those of `Ω_f`), at a hidden, hence not frozen, view (`hidden_wf`). No row. -/
theorem ReorgEnd.outerProtKillFormsH_exit_m294A
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f) :
    Env.OuterProtKillFormsH_m281I D Δ (Γ.kill Alpha) Ω_f := by
  classical
  have hgroup : BC.NoOutliveFrozen Γ Alpha := hinvf.group
  have hSl : Env.SlotFormsM10 D Δ := Env.slotForms_m44
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hF : ∀ {x : Env}, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b x →
      ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) x Ω_f →
      Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) x := fun h₀ hx =>
    ReorgEnd.Checked.stateFactsM44 hinv hbatch h₀ hx hinvf
  have hK : Env.ClassKillForms D Δ (Env.hctx (Γ.kill Alpha) Ω) (ReorgEnd.KSClassAF_m107B Γ Ω)
      Ω_f :=
    ReorgEnd.startClassFormsRestS_run_m231B hinv hgroup hbatch hsteps hF
      (ReorgEnd.KSClassAF_m107B.back_m231B Γ Ω)
      (fun x y ρ a α hd g h => ⟨ReorgEnd.KSClassA.back_m231B Γ Ω x y ρ a none g h.1, by
        cases α with
        | none => exact .inl rfl
        | some a => exact .inr (.inr ⟨a, rfl, ReorgEnd.dead_not_frozen_m107B hgroup hd⟩)⟩)
      (ReorgEnd.ksClassAF_entry_m287A hinv) hSl (Env.ClassKillFormsMovingRest.af_m231B hSl.2.2)
  have htr : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_f :=
    (ShrEnvEnd.reorgEnd hbatch).trans hsteps.toReorgEnd
  have hhid : ∀ x, x ∈ Ω_f.hidden ↔ x ∈ Ω.hidden := ReorgEnd.hidden_iff htr
  have hanc : ∀ p, p ∈ Ω_f.anchors ↔ p ∈ Ω.anchors := ReorgEnd.anchors_iff htr
  have hlen : Ω_f.curFrame.bindings.length = Ω.curFrame.bindings.length := by
    rw [hsteps.curFrameLen_m45, hbatch.curFrameLen_m45]
  have hfrz : Env.frz (Γ.kill Alpha) Ω_f = Env.frz Γ Ω := by
    unfold Env.frz
    rw [hgroup.killSet_frozen]
    exact Finset.Subset.antisymm
      (Env.reach_mono_of_anchors subset_rfl fun p h => (hanc p).mp h)
      (Env.reach_mono_of_anchors subset_rfl fun p h => (hanc p).mpr h)
  intro π ℓ α₀ a τ_p_0 τ_p w hr h1 h2 h3 h4 h5 h6 h7 h8
  rw [ReorgEnd.hctx_eq htr]
  refine hK π ℓ α₀ (some a) τ_p_0 τ_p w hr (.inl h3)
    ⟨⟨?_, ?_, ?_, ?_, ?_⟩, .inr (.inr ⟨a, rfl, ?_⟩)⟩
  · unfold Env.OutsideCurFrame at h2 ⊢
    rwa [hlen] at h2
  · exact List.mem_toFinset.mpr ((hhid α₀).mp (List.mem_toFinset.mp h4))
  · exact Env.prot_mono_of_anchors (Finset.filter_subset _ _) (fun p h => (hanc p).mp h) h5
  · rwa [hgroup.killSet_frozen, hfrz] at h6
  · intro ⟨η, hη, hi⟩
    refine h1 ((Env.ifhChain_iff_m231B Ω_f π α₀).mpr ⟨η, ?_, hi⟩)
    rwa [← Env.chain_congr_perm (fun x => (hhid x).symm) (fun p => (hanc p).symm) α₀]
  · intro hf
    have hl : a ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ((hhid a).mp (List.mem_toFinset.mp h7)),
        Finset.mem_union_right _ hf⟩
    rw [hhw.2.1] at hl
    exact Finset.notMem_empty a hl

/-- **The kill-step half of the End kit at the start of the post-phase walk, from `sim_inv` at the
    End's entry** (round m294A): `ReorgEnd.simKitKS_walkStart_m226B` with its P2-K-H hypothesis
    discharged by `ReorgEnd.outerProtKillFormsH_exit_m294A`. No row. -/
theorem ReorgEnd.simKitKS_walkStart_m294A {Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω') :
    Env.SimKitKS D Δ (Γ.endLifetimes Alpha) [] Ω'.dropDeadHidden :=
  ReorgEnd.simKitKS_walkStart_m226B hinv hbatch hsteps hinvf
    (ReorgEnd.outerProtKillFormsH_exit_m294A hinv hbatch hsteps hinvf) hend

end EndKS294

/-! ### The walk -/

section WalkKS294

variable {Δ : TyVarCtx}

/-- Proof-only (round m294A): **where the outer, non-visible members of `Ω₁` come from**: every
    live mutable borrow of `Ω₁` outside the current frame and not visible, whose initial lifetime
    or view is a member lifetime of `(Γ, Ω)` (`Env.memLfts_m210C`), is a borrow of `Ω` (at `q₀`)
    with the same loan, lifetimes and promise, whose content's typings in every killed context of
    `Γ^Ω` carry to the new content, which does not leave a fold hiding the chain of its initial
    lifetime, outside the current frame and not visible. -/
def Env.KSSource_m294A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω₁ : Env) : Prop :=
  ∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω₁ q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → Ω₁.OutsideCurFrame q →
    ¬ Ω₁.VisiblePath q → (α₀ ∈ Env.memLfts_m210C Γ Ω ∨ a ∈ Env.memLfts_m210C Γ Ω) →
    ∃ (q₀ : Path) (w₀ : Value), EnvRead Ω q₀ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) ∧
      (∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w₀ τ_p →
        HasType D Δ ((Env.hctx Γ Ω).killOpt b) ∅ w τ_p) ∧
      (Ω.InsideFoldedHidingChain q₀ α₀ → Ω₁.InsideFoldedHidingChain q α₀) ∧
      Ω.OutsideCurFrame q₀ ∧ ¬ Ω.VisiblePath q₀

/-- **The kill-step kit across a step whose outer members come from the source** (round m294A;
    the member twin of `Env.SimKitKS.stepV_m216A`): the hidden lifetimes and anchor pairs kept, a
    subject of F-OUT2 or P2-K-H is tracked by its initial lifetime (protected, neither frozen nor
    frozen-reached), one of P2-K-W by its view (live, `hview`: not hidden; not frozen; not
    frozen-reached, `frz ⊆ hidden`). -/
theorem Env.SimKitKS.stepM_m294A {Γ : BC.LftCtx} {Ω Ω₁ : Env}
    (h : Env.SimKitKS D Δ Γ [] Ω) (hsrc : Env.KSSource_m294A D Δ Γ Ω Ω₁)
    (hhid : Ω₁.hidden = Ω.hidden) (hanc : Ω₁.anchors = Ω.anchors)
    (hview : ∀ (q : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω₁ q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → a ∈ Γ.live ∨ a ∈ Ω₁.hidden) :
    Env.SimKitKS D Δ Γ [] Ω₁ := by
  have hctx : Env.hctx Γ Ω₁ = Env.hctx Γ Ω :=
    Env.hctx_congr (fun x => by rw [hhid]) (fun p => by rw [hanc])
  have hprot : Env.prot Γ Ω₁ = Env.prot Γ Ω := Env.prot_congr_perm rfl fun p => by rw [hanc]
  have hfrz : Env.frz Γ Ω₁ = Env.frz Γ Ω := Env.frz_congr_perm_cE2 fun p => by rw [hanc]
  have hA : Env.OuterProtKillForms D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using h.outerProtKillForms
  have hB : Env.FksViewKillProt D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using h.fksViewKillProt
  have hH : Env.OuterProtKillFormsH_m281I D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using h.outerProtKillFormsH
  have hmemA : ∀ α₀, α₀ ∈ Env.prot Γ Ω → α₀ ∉ Γ.frozen ∪ Env.frz Γ Ω →
      α₀ ∈ Env.memLfts_m210C Γ Ω := fun _ hp hn =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hp, hn⟩
  have hA₁ : Env.OuterProtKillForms D Δ Γ Ω₁ := by
    intro q ℓ α₀ a τ0 τp w hr h1 h2 h3 h4 h5 h6
    rw [hprot] at h5
    rw [hfrz] at h6
    obtain ⟨q₀, w₀, hr₀, key, hifhc, hout, hnv⟩ :=
      hsrc q ℓ α₀ a τ0 τp w hr h2 h3 (.inl (hmemA α₀ h5 h6))
    rw [hctx]
    exact key _ (hA q₀ ℓ α₀ a τ0 τp w₀ hr₀ (fun hc => h1 (hifhc hc)) hout hnv
      (by rwa [hhid] at h4) h5 h6)
  have hB₁ : Env.FksViewKillProt D Δ Γ Ω₁ := by
    intro q ℓ α₀ a τ0 τp w hr h1 h2 h3 h4 h5
    have ha : a ∈ Env.memLfts_m210C Γ Ω := by
      have hl : a ∈ Γ.live := (hview q ℓ α₀ a τ0 τp w hr).resolve_right
        fun hm => h4 (List.mem_toFinset.mpr hm)
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hl, fun hm => ?_⟩
      rcases Finset.mem_union.mp hm with hf | hf
      · exact h5 hf
      · exact h4 (by rw [hhid]; exact Env.frz_subset_hidden Γ Ω hf)
    obtain ⟨q₀, w₀, hr₀, key, -, hout, hnv⟩ := hsrc q ℓ α₀ a τ0 τp w hr h2 h1 (.inr ha)
    rw [hctx]
    exact key _ (hB q₀ ℓ α₀ a τ0 τp w₀ hr₀ hnv hout (by rwa [hhid] at h3) (by rwa [hhid] at h4)
      h5)
  have hH₁ : Env.OuterProtKillFormsH_m281I D Δ Γ Ω₁ := by
    intro q ℓ α₀ a τ0 τp w hr h1 h2 h3 h4 h5 h6 h7 h8
    rw [hprot] at h5
    rw [hfrz] at h6
    obtain ⟨q₀, w₀, hr₀, key, hifhc, hout, hnv⟩ :=
      hsrc q ℓ α₀ a τ0 τp w hr h2 h3 (.inl (hmemA α₀ h5 h6))
    rw [hctx]
    exact key _ (hH q₀ ℓ α₀ a τ0 τp w₀ hr₀ (fun hc => h1 (hifhc hc)) hout hnv
      (by rwa [hhid] at h4) h5 h6 (by rwa [hhid] at h7) h8)
  exact ⟨by simpa only [Env.consAnonList_nil] using hA₁,
    by simpa only [Env.consAnonList_nil] using hB₁,
    by simpa only [Env.consAnonList_nil] using hH₁⟩

/-- **The sources across a write whose BC view does not rise** (round m294A; the source twin of
    `Call.Env.CallerKillStepsV.write_le_below`): off the written path a borrow is unchanged
    (visibility and the fold exemption by `EnvWrite.visiblePath_iff` /
    `EnvWrite.insideFoldedHiding_iff`, the chains kept), a borrow above it has a lower content
    (`Write.subtype_back_le`), a borrow below it is given (`hin`). -/
theorem Env.ksSource_of_write_m294A {Γ : BC.LftCtx} {E E' : Env} {π : Path} {old new : Value}
    (hr : EnvRead E π old) (hw : EnvWrite E π new E')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Γ E) Α new.toBC old.toBC)
    (hvw : Env.VariantsWf D Δ E ∨ new.toBC = old.toBC)
    (hh : E'.hidden = E.hidden) (ha : E'.anchors = E.anchors)
    (hin : ∀ (S : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead E' (π ++ S) (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → E'.OutsideCurFrame (π ++ S) →
      ¬ E'.VisiblePath (π ++ S) →
      (α₀ ∈ Env.memLfts_m210C Γ E ∨ a ∈ Env.memLfts_m210C Γ E) →
      ∃ (q₀ : Path) (w₀ : Value), EnvRead E q₀ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) ∧
        (∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ E).killOpt b) ∅ w₀ τ_p →
          HasType D Δ ((Env.hctx Γ E).killOpt b) ∅ w τ_p) ∧
        (E.InsideFoldedHidingChain q₀ α₀ → E'.InsideFoldedHidingChain (π ++ S) α₀) ∧
        E.OutsideCurFrame q₀ ∧ ¬ E.VisiblePath q₀) :
    Env.KSSource_m294A D Δ Γ E E' := by
  have hlen : E'.curFrame.bindings.length = E.curFrame.bindings.length :=
    Call.EnvWrite.curFrame_length_eq hw
  intro q ℓ α₀ a τ_p_0 τ_p w hx hout hnv hmem
  by_cases hbelow : ∃ S : PathElems, q = π ++ S
  · obtain ⟨S, rfl⟩ := hbelow
    exact hin S ℓ α₀ a τ_p_0 τ_p w hx hout hnv hmem
  have hρ : ∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S) :=
    fun e S he => hbelow ⟨e :: S, he⟩
  have hout₀ : E.OutsideCurFrame q := by
    unfold Env.OutsideCurFrame at hout ⊢
    rwa [hlen] at hout
  have hnv₀ : ¬ E.VisiblePath q := fun hv => hnv ((hw.visiblePath_iff _ hρ).mpr hv)
  have hch : ∀ η ∈ Env.chain E α₀, η ∈ Env.chain E' α₀ := fun η hη => by
    rwa [Env.chain_congr_perm (Ω := E) (Ω' := E') (fun x => by rw [hh]) (fun p => by rw [ha])
      α₀] at hη
  have hifh : E.InsideFoldedHidingChain q α₀ → E'.InsideFoldedHidingChain q α₀ :=
    Env.InsideFoldedHidingChain.transport hch fun β hi =>
      (hw.insideFoldedHiding_iff q hρ).mpr hi
  rcases EnvWrite.read_cases hw hx with ⟨-, hx₀⟩ | ⟨S, hS, -⟩ | ⟨S, hS, hSne, y, hy, hwy⟩
  · exact ⟨q, w, hx₀, fun _ h => h, hifh, hout₀, hnv₀⟩
  · exact absurd ⟨S, hS⟩ hbelow
  · cases S with
    | nil => exact absurd rfl hSne
    | cons e S =>
        obtain ⟨w₀, rfl, hw₀, rfl⟩ := Write.cons_inv_mutBorrow hwy
        have hread₀ : Read w₀ S old := by
          obtain ⟨πp, πP⟩ := π
          obtain ⟨bp, bP⟩ := q
          have hpos : πp = bp := congrArg Path.pos hS
          have hprojs : πP = bP ++ PathElem.deref :: S := congrArg Path.projs hS
          subst hpos hprojs
          obtain ⟨m, hm, hmr⟩ := EnvRead.split hr
          obtain rfl := EnvRead.det hm hy
          obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hmr
          simp only [Value.childAt, Option.some.injEq] at hce
          subst hce
          exact hcs
        have hle : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Γ E) Α w.toBC w₀.toBC := by
          rcases hvw with hvw | heq
          · exact hw₀.subtype_back_le hread₀ hsub ((hvw _ _ hy).child (e := .deref) rfl)
          · exact fun _ => .reflOld (Write.toBC_congr hw₀ hread₀ heq)
        refine ⟨q, w₀, hy, fun b h₀ => ?_, hifh, hout₀, hnv₀⟩
        unfold HasType at h₀ ⊢
        exact ((hle ∅).mono (BC.Ctx.Le.kill_self _ _)).trans h₀

variable {T : String} {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty} {vs vs' : List Value}
  {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}

/-- **The sources below a rewritten fold anchor** (round m294A): a borrow below the anchor is one
    of the source (`EnvWrite.anchorBack_m183A`), with its content unless the rewrite's path crosses
    it; a crossed member at an outer anchor is given (`hcr`). -/
theorem Env.ksSourceBelow_anchor_m294A {Γ : BC.LftCtx} {E E' : Env} {p : Nat} {Q Pf : PathElems}
    (hr : EnvRead E ⟨p, Q⟩ (.adt T n false hd τs vs ηs ζ φ))
    (hw : EnvWrite E ⟨p, Q⟩ (.adt T n false hd τs vs' ηs ζ φ) E')
    (hmc : Value.MbCorr (.adt T n false hd τs vs ηs ζ φ) (.adt T n false hd τs vs' ηs ζ φ) Pf)
    (hvb : Value.VisBack_m183A (.adt T n false hd τs vs ηs ζ φ) (.adt T n false hd τs vs' ηs ζ φ)
      Pf)
    (hh : E'.hidden = E.hidden) (ha : E'.anchors = E.anchors)
    (hcr : E.curFrame.bindings.length ≤ p → ∀ (S P₂ : PathElems) (ℓ : LoanId) (α₀ a : Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w₀ w : Value), Pf = S ++ .deref :: P₂ →
      Read (.adt T n false hd τs vs ηs ζ φ) S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) →
      Read (.adt T n false hd τs vs' ηs ζ φ) S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      (α₀ ∈ Env.memLfts_m210C Γ E ∨ a ∈ Env.memLfts_m210C Γ E) →
      ∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ E).killOpt b) ∅ w₀ τ_p →
        HasType D Δ ((Env.hctx Γ E).killOpt b) ∅ w τ_p)
    (S : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value)
    (hx : EnvRead E' ((⟨p, Q⟩ : Path) ++ S) (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hout : E'.OutsideCurFrame ((⟨p, Q⟩ : Path) ++ S))
    (hmem : α₀ ∈ Env.memLfts_m210C Γ E ∨ a ∈ Env.memLfts_m210C Γ E) :
    ∃ (q₀ : Path) (w₀ : Value), EnvRead E q₀ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) ∧
      (∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ E).killOpt b) ∅ w₀ τ_p →
        HasType D Δ ((Env.hctx Γ E).killOpt b) ∅ w τ_p) ∧
      (E.InsideFoldedHidingChain q₀ α₀ → E'.InsideFoldedHidingChain ((⟨p, Q⟩ : Path) ++ S) α₀) ∧
      E.OutsideCurFrame q₀ ∧ ¬ E.VisiblePath q₀ := by
  obtain ⟨S₀, w₀, hx₀, hnv₀, hout₀, hIFH, -, hcase⟩ :=
    Call.EnvWrite.anchorBack_m183A hr hw hmc hvb hx
  have hch : ∀ η ∈ Env.chain E α₀, η ∈ Env.chain E' α₀ := fun η hη => by
    rwa [Env.chain_congr_perm (Ω := E) (Ω' := E') (fun x => by rw [hh]) (fun p => by rw [ha])
      α₀] at hη
  refine ⟨_, w₀, hx₀, ?_, Env.InsideFoldedHidingChain.transport hch hIFH, hout₀ hout, hnv₀⟩
  rcases hcase with rfl | ⟨P₂, hP, hr₁, hr₂⟩
  · exact fun _ h => h
  · have hi : E.curFrame.bindings.length ≤ p := by
      have h' := hout
      unfold Env.OutsideCurFrame at h'
      rw [Call.EnvWrite.curFrame_length_eq hw] at h'
      exact h'
    exact hcr hi S P₂ ℓ α₀ a τ_p_0 τ_p w₀ w hP hr₁ hr₂ hmem

/-- **The sources below a folded value whose field has a node inserted at depth** (round m294A;
    ARL-LIFT): a borrow below the anchor is one of the source (`EnvWrite.fieldInsert_back_m163B`),
    with its content unless the inserted node's path crosses it; a crossed member at an outer
    anchor is given (`hcr`). -/
theorem Env.ksSourceBelow_insert_m294A {Γ : BC.LftCtx} {E E' : Env} {p k : Nat}
    {Q P R : PathElems} {c nd f' : Value} (hk : k < vs.length)
    (hr : EnvRead E ⟨p, Q⟩ (.adt T n false hd τs vs ηs ζ φ))
    (hw : EnvWrite E ⟨p, Q⟩ (.adt T n false hd τs (vs.set k f') ηs ζ φ) E')
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P nd f') (hnd : Read nd R c)
    (hb : ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), Read nd S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ∃ T', S = R ++ T' ∧ Read c T' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnv : ∀ T', ¬ nd.VisibleAlongUpToFolded (R ++ T'))
    (hh : E'.hidden = E.hidden) (ha : E'.anchors = E.anchors)
    (hcr : E.curFrame.bindings.length ≤ p → ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ a : Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w₀ w : Value), P = P₁ ++ .deref :: P₂ →
      Read vs[k] P₁ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) → Write w₀ P₂ nd w →
      (α₀ ∈ Env.memLfts_m210C Γ E ∨ a ∈ Env.memLfts_m210C Γ E) →
      ∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ E).killOpt b) ∅ w₀ τ_p →
        HasType D Δ ((Env.hctx Γ E).killOpt b) ∅ w τ_p)
    (S : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value)
    (hx : EnvRead E' ((⟨p, Q⟩ : Path) ++ S) (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hout : E'.OutsideCurFrame ((⟨p, Q⟩ : Path) ++ S))
    (hnvis : ¬ E'.VisiblePath ((⟨p, Q⟩ : Path) ++ S))
    (hmem : α₀ ∈ Env.memLfts_m210C Γ E ∨ a ∈ Env.memLfts_m210C Γ E) :
    ∃ (q₀ : Path) (w₀ : Value), EnvRead E q₀ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) ∧
      (∀ b : Option Lifetime, HasType D Δ ((Env.hctx Γ E).killOpt b) ∅ w₀ τ_p →
        HasType D Δ ((Env.hctx Γ E).killOpt b) ∅ w τ_p) ∧
      (E.InsideFoldedHidingChain q₀ α₀ → E'.InsideFoldedHidingChain ((⟨p, Q⟩ : Path) ++ S) α₀) ∧
      E.OutsideCurFrame q₀ ∧ ¬ E.VisiblePath q₀ := by
  obtain ⟨S', w₀, hx₀, hnv₀, hout₀, hIFH, -, hcase, -⟩ :=
    Call.EnvWrite.fieldInsert_back_m163B hk hr hw hrc hwP hnd hb hnv hx hnvis
  have hch : ∀ η ∈ Env.chain E α₀, η ∈ Env.chain E' α₀ := fun η hη => by
    rwa [Env.chain_congr_perm (Ω := E) (Ω' := E') (fun x => by rw [hh]) (fun p => by rw [ha])
      α₀] at hη
  refine ⟨_, w₀, hx₀, ?_, Env.InsideFoldedHidingChain.transport hch hIFH, hout₀ hout, hnv₀⟩
  rcases hcase with rfl | ⟨P₁, P₂, hP, hr₁, hw₁⟩
  · exact fun _ h => h
  · have hi : E.curFrame.bindings.length ≤ p := by
      have h' := hout
      unfold Env.OutsideCurFrame at h'
      rw [Call.EnvWrite.curFrame_length_eq hw] at h'
      exact h'
    exact hcr hi P₁ P₂ ℓ α₀ a τ_p_0 τ_p w₀ w hP hr₁ hw₁ hmem

/-- **A walk raise's path is a folded spine of the anchor** (round m294A): a loan spine in a field
    (`Value.LoanSpineAlong.foldedSpine`), then, at a chain step, the inner raise's path below the
    inner fold. -/
theorem Value.RaiseWrap.foldedSpine_m294A {Γ : BC.LftCtx} {Α : BC.LftSet} {K K' c : Value}
    {P : PathElems} {lf : Value.WrapLeaf} (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) :
    K.FoldedSpineAlong P := by
  induction h with
  | leafBot hk _ _ _ _ hP =>
      exact ⟨_, List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine _ hP⟩
  | leafVml hk _ _ _ _ hP =>
      exact ⟨_, List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine _ hP⟩
  | leafRes hk _ _ _ _ hP =>
      exact ⟨_, List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine _ hP⟩
  | leafArl hk _ _ _ _ hP =>
      exact ⟨_, List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine _ hP⟩
  | step hk _ _ _ _ hR hrK _ _ _ _ _ ih =>
      exact ⟨_, List.getElem?_eq_getElem hk, (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr
        ⟨Value.LoanSpineAlong.foldedSpine _ hR, ih⟩⟩

/-- **No member is crossed by a W or ARL-LIFT step at an outer binding** (round m294A; the member
    form of `Env.CrossedUnburied.noMemberU_m243A`): a crossed borrow on a folded spine of an outer
    binding is unburied (`Env.CrossedUnburied`), a member there is not exposed (the member fact). -/
theorem Env.MembersUnexposed_m210C.notCrossed_m294A {Γ : BC.LftCtx} {E : Env} {p : Nat}
    {x : String} {root : Value} {Pleaf : PathElems} (hmu : Env.MembersUnexposed_m210C D Γ E)
    (hget : E.bindings[p]? = some (.named x, root)) (hi : E.curFrame.bindings.length ≤ p)
    (hu : Env.CrossedUnburied D E p root Pleaf) {P₁ P₂ : PathElems} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} (hP : Pleaf = P₁ ++ .deref :: P₂)
    (hr : Read root P₁ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hsp : root.FoldedSpineAlong P₁)
    (hmem : α₀ ∈ Env.memLfts_m210C Γ E ∨ a ∈ Env.memLfts_m210C Γ E) : False := by
  obtain ⟨h1, h2⟩ := hu P₁ P₂ ℓ α₀ (some a) τ_p_0 τ_p w hP hr hi
  exact Env.membersUnexposed_iff_m210C.mp hmu ⟨p, P₁⟩ x root ℓ α₀ (some a) τ_p_0 τ_p w hi hget hr
    (hmem.imp id fun ha => ⟨a, rfl, ha⟩) ⟨hsp, h1, h2⟩

/-- **The sources across a W step of the post-phase walk** (round m294A): the anchor rewrite, its
    crossed members impossible (`Env.MembersUnexposed_m210C.notCrossed_m294A`; the raise's path is
    a folded spine, `Value.RaiseWrap.foldedSpine_m294A`). -/
theorem Env.PostWalkStepW.ksSource_m294A {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω Ω' : Env} (hmu : Env.MembersUnexposed_m210C D Γ Ω)
    (hs : Env.PostWalkStepW D Δ Γ Tr Ω Ω') (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors) : Env.KSSource_m294A D Δ Γ Ω Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', ηs, ζ, φ, P, c, lf, hget, hQ, hrK, hrw,
    -, -, -, -, hcu, -, -, hwK, rfl, -⟩ := hs
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrE : EnvRead Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) := .base hl hrK
  have hwE : EnvWrite Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs' ηs ζ φ) (Ω.update i out) :=
    .base hl hwK rfl
  refine Env.ksSource_of_write_m294A hrE hwE
    (fun _ => by rw [Value.toBC_fold_content _ vs]; exact BC.Subtype.refl' _)
    (.inr (by rw [Value.toBC_fold_content _ vs])) hh ha
    fun S ℓ α₀ a τ_p_0 τ_p w hx hout _ hmem =>
      Env.ksSourceBelow_anchor_m294A hrE hwE hrw.mbCorr hrw.visBack_m183A hh ha
        (fun hi S₁ P₂ ℓ₁ α₁ a₁ τ₁ τ₂ w₁ w₂ hP hr₁ _ hmem₁ => False.elim ?_) S ℓ α₀ a τ_p_0 τ_p w hx
        hout hmem
  have hsp : root.FoldedSpineAlong (Q ++ S₁) := by
    have hK := hrw.foldedSpine_m294A
    rw [hP] at hK
    exact (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr
      ⟨hQ, Value.FoldedSpineAlong.of_append_m21 hK⟩
  exact hmu.notCrossed_m294A hget hi hcu (P₁ := Q ++ S₁) (P₂ := P₂)
    (by rw [hP, List.append_assoc]) (hrK.append hr₁) hsp hmem₁

/-- **The sources across a gated DEAD-RIGHT-F step** (round m294A): the anchor rewrite
    (`Env.PostWalkStepDRG.anchorM_m294A`), a crossed member at an outer anchor retyped by the
    gate's crossing fact (its selection `Env.DrMemberSel_m294A`) in every killed context. -/
theorem Env.PostWalkStepDRG.ksSource_m294A {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω Ω' : Env} (hs : Env.PostWalkStepDRG D Δ Γ Tr Ω Ω') (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors) : Env.KSSource_m294A D Δ Γ Ω Ω' := by
  obtain ⟨i, x, root, out, Q, Pf, T, n, hd, τs, vs, vs', ηs, ζ, φ, hget, hrK, hwK, hmc, hvb, -,
    hcr, rfl⟩ := hs.anchorM_m294A
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrE : EnvRead Ω ⟨i, Q⟩ (.adt T n false hd τs vs ηs ζ φ) := .base hl hrK
  have hwE : EnvWrite Ω ⟨i, Q⟩ (.adt T n false hd τs vs' ηs ζ φ) (Ω.update i out) :=
    .base hl hwK rfl
  exact Env.ksSource_of_write_m294A hrE hwE
    (fun _ => by rw [Value.toBC_fold_content _ vs]; exact BC.Subtype.refl' _)
    (.inr (by rw [Value.toBC_fold_content _ vs])) hh ha
    fun S ℓ α₀ a τ_p_0 τ_p w hx hout _ hmem =>
      Env.ksSourceBelow_anchor_m294A hrE hwE hmc hvb hh ha
        (fun hi S₁ P₂ ℓ₁ α₁ a₁ τ₁ τ₂ w₁ w₂ hP hr₁ hr₂ hmem₁ b h₀ =>
          hcr S₁ P₂ ℓ₁ α₁ (some a₁) τ₁ τ₂ w₁ w₂ hP hr₁ hr₂
            (.inr ⟨hi, .inl (hmem₁.imp id fun ha₁ => ⟨a₁, rfl, ha₁⟩)⟩) _ (BC.Ctx.Le.kill_self _ _) h₀)
        S ℓ α₀ a τ_p_0 τ_p w hx hout hmem

/-- **The sources across an ARL-LIFT step** (round m294A): the insertion below the anchor, its
    crossed members impossible (`Env.MembersUnexposed_m210C.notCrossed_m294A`; the path is a loan
    spine of the field). -/
theorem Env.PostWalkStepAL_m140D.ksSource_m294A {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω Ω' : Env} (hmu : Env.MembersUnexposed_m210C D Γ Ω)
    (hs : Env.PostWalkStepAL_m140D D Δ Γ Tr Ω Ω') (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors) : Env.KSSource_m294A D Δ Γ Ω Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, Ls, α', β', τ_p', τ_c',
    X, f', -, hget, hQ, hrK, hwK, -, -, hsp, hrN, hwP, -, -, -, -, hcu, -, -, rfl, -⟩ := hs
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrE : EnvRead Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) := .base hl hrK
  have hwE : EnvWrite Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
      (Ω.update i out) := .base hl hwK rfl
  refine Env.ksSource_of_write_m294A hrE hwE
    (fun _ => by rw [Value.toBC_fold_content _ vs]; exact BC.Subtype.refl' _)
    (.inr (by rw [Value.toBC_fold_content _ vs])) hh ha
    fun S ℓ α₀ a τ_p_0 τ_p w hx hout hnvis hmem =>
      Env.ksSourceBelow_insert_m294A hk hrE hwE hrN hwP
        (Value.arlLift_read_m163B Ls α' β' τ_p' τ_c' X N)
        (fun _ _ _ _ _ _ _ hS => Value.arlLift_mutBorrow_m163B hS)
        (Value.arlLift_not_visibleUpToFolded_m163B Ls α' β' τ_p' τ_c' X N) hh ha
        (fun hi P₁ P₂ ℓ₁ α₁ a₁ τ₁ τ₂ w₁ w₂ hP hr₁ _ hmem₁ => False.elim ?_) S ℓ α₀ a τ_p_0 τ_p w
        hx hout hnvis hmem
  have hrf : Read (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P₁)
      (.mutBorrow ℓ₁ α₁ (some a₁) τ₁ τ₂ w₁) :=
    Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hr₁⟩
  have hfs : root.FoldedSpineAlong (Q ++ .field k :: P₁) := by
    have hP' := Value.LoanSpineAlong.foldedSpine P hsp
    rw [hP] at hP'
    exact (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr
      ⟨hQ, ⟨_, List.getElem?_eq_getElem hk, Value.FoldedSpineAlong.of_append_m21 hP'⟩⟩
  exact hmu.notCrossed_m294A hget hi hcu (P₁ := Q ++ .field k :: P₁) (P₂ := P₂)
    (by rw [hP]; simp) (hrK.append hrf) hfs hmem₁

/-- **The sources across an AWc step** (round m332A; round m423B: AWc): a current-frame update
    keeping the root's BC view (`Env.ksSource_of_write_m294A` at the root), no outer borrow below
    it. -/
theorem Env.PostWalkStepAWc_m419I.ksSource_m332A {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hs : Env.PostWalkStepAWc_m419I D Δ Γ Ω Ω') (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors) : Env.KSSource_m294A D Δ Γ Ω Ω' := by
  obtain ⟨i, x, root, out, hget, hi, hto, rfl⟩ := hs.rootData
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  refine Env.ksSource_of_write_m294A (π := ⟨i, []⟩) (.base hl (.base rfl rfl))
    (.base hl (.base rfl rfl) rfl) (fun _ => by rw [hto]; exact BC.Subtype.refl' _) (.inr hto) hh ha
    fun S ℓ α₀ a τ_p_0 τ_p w _ hout _ _ => absurd hout ?_
  unfold Env.OutsideCurFrame
  rw [Env.curFrame_bindings_length_update]
  exact Nat.not_le.mpr hi

/-- **The sources across a RAISE-DR step** (round m391A): as AW, a current-frame update keeping
    the root's BC view (`Env.ksSource_of_write_m294A` at the root), no outer borrow below it. -/
theorem Env.PostWalkStepRD_m385I.ksSource_m391A {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω Ω' : Env} (hs : Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω') (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors) : Env.KSSource_m294A D Δ Γ Ω Ω' := by
  obtain ⟨i, x, root, out, hget, hi, hto, rfl⟩ := hs.rootData
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  refine Env.ksSource_of_write_m294A (π := ⟨i, []⟩) (.base hl (.base rfl rfl))
    (.base hl (.base rfl rfl) rfl) (fun _ => by rw [hto]; exact BC.Subtype.refl' _) (.inr hto) hh ha
    fun S ℓ α₀ a τ_p_0 τ_p w _ hout _ _ => absurd hout ?_
  unfold Env.OutsideCurFrame
  rw [Env.curFrame_bindings_length_update]
  exact Nat.not_le.mpr hi

/-- **The sources across an FF-NORM step** (round m605B): as RAISE-DR, a current-frame update keeping
    the root's BC view (`Env.ksSource_of_write_m294A` at the root), no outer borrow below it. -/
theorem Env.PostWalkStepFF_m605B.ksSource_m605B {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hs : Env.PostWalkStepFF_m605B D Δ Γ Ω Ω') (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors) : Env.KSSource_m294A D Δ Γ Ω Ω' := by
  obtain ⟨i, x, root, out, hget, hi, hto, rfl⟩ := hs.rootData
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  refine Env.ksSource_of_write_m294A (π := ⟨i, []⟩) (.base hl (.base rfl rfl))
    (.base hl (.base rfl rfl) rfl) (fun _ => by rw [hto]; exact BC.Subtype.refl' _) (.inr hto) hh ha
    fun S ℓ α₀ a τ_p_0 τ_p w _ hout _ _ => absurd hout ?_
  unfold Env.OutsideCurFrame
  rw [Env.curFrame_bindings_length_update]
  exact Nat.not_le.mpr hi

/-- **The sources across an RC-W step** (round m620A): as FF-NORM, a current-frame update keeping
    the root's BC view (`Env.ksSource_of_write_m294A` at the root), no outer borrow below it. -/
theorem Env.PostWalkStepRC_m620A.ksSource_m620A {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hs : Env.PostWalkStepRC_m620A D Δ Γ Ω Ω') (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors) : Env.KSSource_m294A D Δ Γ Ω Ω' := by
  obtain ⟨i, x, root, out, hget, hi, hto, rfl⟩ := hs.rootData
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  refine Env.ksSource_of_write_m294A (π := ⟨i, []⟩) (.base hl (.base rfl rfl))
    (.base hl (.base rfl rfl) rfl) (fun _ => by rw [hto]; exact BC.Subtype.refl' _) (.inr hto) hh ha
    fun S ℓ α₀ a τ_p_0 τ_p w _ hout _ _ => absurd hout ?_
  unfold Env.OutsideCurFrame
  rw [Env.curFrame_bindings_length_update]
  exact Nat.not_le.mpr hi

/-- **The sources across a step of the post-phase walk** (round m294A): W, gated DEAD-RIGHT-F,
    ARL-LIFT, AW (round m332A), the hidden lifetimes and anchor pairs kept (`Env.PostWalkStep.carry`). -/
theorem Env.PostWalkStep.ksSource_m294A {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω) (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω)
    (hmu : Env.MembersUnexposed_m210C D Γ Ω) (hs : Env.PostWalkStep D Δ Γ Tr Ω Ω') :
    Env.KSSource_m294A D Δ Γ Ω Ω' := by
  obtain ⟨-, -, -, -, hh, ha, -⟩ := hs.carry hinv hfks
  rcases hs with hW | hDR | hAL | hAW | hRD | hFF | hRC
  · exact hW.ksSource_m294A hmu hh ha
  · exact hDR.ksSource_m294A hh ha
  · exact hAL.ksSource_m294A hmu hh ha
  · exact hAW.ksSource_m332A hh ha
  · exact hRD.ksSource_m391A hh ha
  · exact hFF.ksSource_m605B hh ha
  · exact hRC.ksSource_m620A hh ha

/-- **The kill-step half of the End kit across a step of the post-phase walk** (round m294A). -/
theorem Env.SimKitKS.postWalkStep_m294A {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω) (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω)
    (hmu : Env.MembersUnexposed_m210C D Γ Ω) (hs : Env.PostWalkStep D Δ Γ Tr Ω Ω')
    (h : Env.SimKitKS D Δ Γ [] Ω) : Env.SimKitKS D Δ Γ [] Ω' := by
  obtain ⟨-, hinv₁, -, -, hh, ha, -⟩ := hs.carry hinv hfks
  have hwf : Env.WellFormedAndLive D Δ Γ Ω' := by
    simpa only [Env.consAnonList_nil] using hinv₁.core.wellFormedAndLive
  exact h.stepM_m294A (hs.ksSource_m294A hinv hfks hmu) hh ha
    (fun q ℓ α₀ a τ_p_0 τ_p w hr => hwf.view_live_m210C q ℓ α₀ a τ_p_0 τ_p w hr)

/-- **The kill-step half of the End kit along the post-phase walk** (round m294A), with the member
    fact carried alongside (`Env.MembersUnexposed_m210C.postWalkStep_m252B`). No row. -/
theorem Env.SimKitKS.postWalk_m294A {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω Ω_w : Env} (hwalk : Relation.ReflTransGen (Env.PostWalkStep D Δ Γ Tr) Ω Ω_w)
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω)
    (hmu : Env.MembersUnexposed_m210C D Γ Ω) (h : Env.SimKitKS D Δ Γ [] Ω) :
    Env.SimKitKS D Δ Γ [] Ω_w := by
  have key : Env.SimKitKS D Δ Γ [] Ω_w ∧ Env.MembersUnexposed_m210C D Γ Ω_w := by
    induction hwalk with
    | refl => exact ⟨h, hmu⟩
    | tail hpre hstep ih =>
        obtain ⟨-, hinv₁, hfks₁, -⟩ := Env.postWalk_carry hpre hinv hfks
        obtain ⟨-, -, -, -, -, ha₁, -⟩ := hstep.carry hinv₁ hfks₁
        exact ⟨ih.1.postWalkStep_m294A hinv₁ hfks₁ ih.2 hstep,
          ih.2.postWalkStep_m252B hstep ha₁⟩
  exact key.1

/-- **The kill-step half of the End kit at the exit of the post-phase walk, from `sim_inv` at the
    End's entry, with no row** (round m294A, END-KS): the walk start
    (`ReorgEnd.simKitKS_walkStart_m294A`) carried along the walk (`Env.SimKitKS.postWalk_m294A`,
    the member fact at the walk start `hmu` — B8 has it from
    `Env.MembersUnexposed_m210C.endExit_m237A`). -/
theorem Env.SimKitKS.walkExit_m294A {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Tr : Nat → Lifetime → Prop} {Ω Ω_b Ω_f Ω' Ω_w : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω')
    (hstart : Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden ∧
      Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) Ω'.dropDeadHidden)
    (hmu : Env.MembersUnexposed_m210C D (Γ.endLifetimes Alpha) Ω'.dropDeadHidden)
    (hwalk : Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha) Tr)
      Ω'.dropDeadHidden Ω_w) :
    Env.SimKitKS D Δ (Γ.endLifetimes Alpha) [] Ω_w :=
  Env.SimKitKS.postWalk_m294A hwalk hstart.1 hstart.2 hmu
    (ReorgEnd.simKitKS_walkStart_m294A hinv hbatch hsteps hinvf hend)

end WalkKS294


end BorrowCheck.LLBCA

end
