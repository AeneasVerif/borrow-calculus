module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkArb346
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.DeadGood403
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Est.EstBelow
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldFieldDesc
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.GVisDG491

/-!
# R-XF: DEAD-GOOD crossing facts inside an activated content (round m431B)

`reports/bc3-wB-m431.md`; design m419I (`reports/bc3-wI-m419.md` cp. 4, R-XF), corrected by m421C
(`reports/bc3-wC-m421.md` C4–C6) and m422I (`reports/bc3-wI-m422.md` cp. 3–4: the anchor trichotomy, IDX).
At a failing current-frame ARB-direct subject `M` (the premises of the row
`Env.ProgressOpen.arbCurStep_m323I`), the loan-aware lockstep (`Value.DrCongrL_m301B`) of the activated
node's stored typing `&β mut (τ_f | τ_p₁)` is run along the WHOLE content path to `M`, not only to the
outermost hidden-unprotected crossing (round m346B / m423B). The crossing fact of a wrap below a
hidden-unprotected borrow `X` comes from DEAD-GOOD (`Env.DeadGoodW_m403I`, at every revealable
position: `Env.DeadGoodW_m403I.arbStored_m431B`):

* `X` is passed by the congruence at a target node `&γ mut (p | c'')` with `p ≤ σ_X`; `γ ≤ view(X)`, the
  view is `∅` or hidden-unprotected (`Env.viewUnprot_m431B`), so a NON-hidden `γ` is DEAD (the anchor
  lemma `Env.anchorDead_m431B`, from m422I's trichotomy `Env.anchorTri_m431B`);
* DEAD-GOOD gives the dead clause `c'' ≤ p`; the rewritten content is below `c''` at the filtered index,
  which is EMPTY when the index names no hidden lifetime (IDX, `Env.filterLe_empty_m431B`);
* so `X` keeps (R) in every context above `Γ^Ω` (`Env.ArbContentXF_m431B.of_lockstep`, the walk's
  crossing fact by `Env.CrossFactW_m419I.of_arbX_m431B`).

The lockstep is EXTENDED through the loan-Right layers of the target (C4 (ii) of m421C:
Subtype-MutableLoan-Right, -SharedLoan-Right, -ReservedLoan-Right at a dead reservation,
-ReservedBorrow-Right; `BC.Ty.PeelR_m431B`, peeled maximally at every stop, `BC.Ty.peelMaxP_m431B`):
`Value.LockX_m431B` joins segments of m301B's `Value.DrCongrL_m301B` at peeled nodes, and its inversion
`Value.drInvX_m431B` replaces `Value.drInv_m301B` (m421C's crate LL: the loan image `⌊∅ mut X⌋` at `M`
peels to the Dead-Right image `X`).

At `M` itself a congruence image sits at a dead node with a dead clause: DG-3 gives (R), refuted by the
row's `hnt`. The dispatch `Env.SimInvariantCore.arbCurStepX_m431B` produces an AWc step
(`Env.ExitWrapDRStepActC_m419I.of_arbLeafX_m431B`) or the narrowed residue `Env.ArbCurResidueX_m431B`:
CR (no DEAD-GOOD at the root), HDR / IDX (the stored typing or the index names a hidden lifetime:
BC-invisible activated borrows only), or a stuck lockstep (`Value.ArbStuckX_m431B`: a non-peelable loan
image at `M` — Subtype-MutableLoan-RightForget —, a stop above `M`).

Proof-side; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

open Classical in
/-- **Anchor trichotomy** (m422I's `Env.anchorTri_m422I`, kernel-checked in its scratch; ported):
    a lifetime `b ≤ x₀` in `Γ^Ω`, `x₀` hidden and unprotected, is dead, or a hidden lifetime equal
    to `x₀` or in its anchor chain. -/
theorem Env.anchorTri_m431B {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Ω.hidden.toFinset ∩ Γ.lifetimes = ∅) {b : Option Lifetime} {x₀ : Lifetime}
    (hle : BC.LftLe (Env.hctx Γ Ω) b (some x₀)) (hx : x₀ ∈ Ω.hidden)
    (hxp : x₀ ∉ Env.prot Γ Ω) :
    BC.LftDead (Env.hctx Γ Ω) b ∨
      ∃ b', b = some b' ∧ b' ∈ Ω.hidden ∧ (b' = x₀ ∨ b' ∈ Env.chain Ω x₀) := by
  by_cases hd : BC.LftDead (Env.hctx Γ Ω) b
  · exact .inl hd
  · right
    obtain ⟨b', rfl⟩ : ∃ b', b = some b' := by
      cases b with
      | none => exact absurd (.emptyDead rfl) hd
      | some b' => exact ⟨b', rfl⟩
    by_cases hb : b' ∉ Ω.hidden ∨ b' ∈ Env.prot Γ Ω
    · obtain ⟨-, z', hz', hi⟩ := Env.hctx_lftLe_inv hhw hle hd b' rfl hb
      cases hz'
      rcases hi with hi | hi
      · exact absurd hx hi
      · exact absurd hi hxp
    · push Not at hb
      exact ⟨b', rfl, hb.1, Env.hctx_lftLe_hidden_chain hhw hle hb.1 hx hxp⟩

/-- Proof-only (round m431B): **an index naming no hidden lifetime or upward-constraint upper
    bound.** -/
def Env.HidFreeIdx_m431B (Γ : BC.LftCtx) (Ω : Env) (Α : BC.LftSet) : Prop :=
  ∀ g, some g ∈ Α → g ∉ Ω.hidden ∧ ∀ c ∈ Ω.upConstraints, ¬ BC.LftLe Γ (some c.longer) (some g)

/-- The view of a crossed borrow with a hidden unprotected initial lifetime: empty, or hidden and
    unprotected (`Env.WellFormedAndLive.view_unprot_m107B`). -/
def Env.ViewUnprot_m431B (Γ : BC.LftCtx) (Ω : Env) (α : Option Lifetime) : Prop :=
  α = none ∨ ∃ a, α = some a ∧ a ∈ Ω.hidden ∧ a ∉ Env.prot Γ Ω

theorem Env.viewUnprot_m431B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {π : Path} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hh : α₀ ∈ Ω.hidden)
    (hnp : α₀ ∉ Env.prot Γ Ω) : Env.ViewUnprot_m431B Γ Ω α := by
  cases α with
  | none => exact .inl rfl
  | some a => exact .inr ⟨a, rfl, hwf.view_unprot_m107B hhw hr hh hnp⟩

/-- **The anchor lemma** (round m431B; m419I's "a target region below a hidden-unprotected view
    is dead", C5 of `reports/bc3-wC-m421.md`): a NON-hidden lifetime below a view that is empty or
    hidden and unprotected is dead in `Γ^Ω` (`Env.anchorTri_m431B`). -/
theorem Env.anchorDead_m431B {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Ω.hidden.toFinset ∩ Γ.lifetimes = ∅) {α γ : Option Lifetime}
    (hv : Env.ViewUnprot_m431B Γ Ω α) (hle : BC.LftLe (Env.hctx Γ Ω) γ α)
    (hγ : ∀ g, γ = some g → g ∉ Ω.hidden) : BC.LftDead (Env.hctx Γ Ω) γ := by
  rcases hv with rfl | ⟨a, rfl, ha, hap⟩
  · exact BC.LftDead.leDead (.emptyDead rfl) hle
  · rcases Env.anchorTri_m431B hhw hle ha hap with hd | ⟨b, rfl, hb, -⟩
    · exact hd
    · exact absurd hb (hγ b rfl)

/-- **The filter of a hidden-free index is hidden-free** (`Env.hctx_lftLe_hidden_up` and
    `Env.hctx_lftLe_reflect`). -/
theorem Env.HidFreeIdx_m431B.filterLe {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Ω.hidden.toFinset ∩ Γ.lifetimes = ∅) (hup : Env.UpWf Γ Ω) {Α : BC.LftSet}
    (h : Env.HidFreeIdx_m431B Γ Ω Α) (α : Option Lifetime) :
    Env.HidFreeIdx_m431B Γ Ω (BC.LftSet.filterLe (Env.hctx Γ Ω) α Α) := by
  have hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live := fun x hx hl => by
    have hm : x ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hx, Finset.mem_union_left _ hl⟩
    rw [hhw] at hm
    exact Finset.notMem_empty x hm
  intro g hg
  cases α with
  | none => simp [BC.LftSet.filterLe] at hg
  | some a =>
      simp only [BC.LftSet.filterLe, Finset.mem_image, Finset.mem_filter, Option.some.injEq] at hg
      obtain ⟨γ, ⟨-, -, b, hb, hγb⟩, rfl⟩ := hg
      refine ⟨fun hgh => ?_, fun c hcu hcγ => ?_⟩
      · rcases Env.hctx_lftLe_hidden_up hhw hγb γ rfl hgh with
            he | ⟨z, hz, hzh, -⟩ | ⟨c, hcu, -, hcl, hcb⟩
        · cases he
          exact (h γ hb).1 hgh
        · cases hz
          exact (h b hb).1 hzh
        · rcases Env.hctx_lftLe_reflect hX hup hcb c.longer rfl hcl with ⟨y, hy, hyh⟩ | hleΓ
          · cases hy
            exact (h b hb).1 hyh
          · exact (h b hb).2 c hcu hleΓ
      · have hγl : γ ∈ Γ.live := hcγ.live (hup.1 c hcu).2
        rcases Env.hctx_lftLe_reflect hX hup hγb γ rfl hγl with ⟨y, hy, hyh⟩ | hleΓ
        · cases hy
          exact (h b hb).1 hyh
        · exact (h b hb).2 c hcu (hcγ.trans hleΓ)

/-- **IDX: the filter below an unprotected view of a hidden-free index is empty** (round m431B;
    m421C's C6, m422I cp. 4): a live `γ ≤ view` is hidden (`Env.anchorTri_m431B`), contradicting
    `Env.HidFreeIdx_m431B.filterLe`. -/
theorem Env.filterLe_empty_m431B {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Ω.hidden.toFinset ∩ Γ.lifetimes = ∅) (hup : Env.UpWf Γ Ω) {Α : BC.LftSet}
    (h : Env.HidFreeIdx_m431B Γ Ω Α) {α : Option Lifetime} (hv : Env.ViewUnprot_m431B Γ Ω α) :
    BC.LftSet.filterLe (Env.hctx Γ Ω) α Α = ∅ := by
  have hf := h.filterLe hhw hup α
  rcases hv with rfl | ⟨a, rfl, ha, hap⟩
  · rfl
  · ext g
    simp only [Finset.notMem_empty, iff_false]
    intro hg
    have hg' := hg
    simp only [BC.LftSet.filterLe, Finset.mem_image, Finset.mem_filter] at hg'
    obtain ⟨γ, ⟨hγ, hle, -⟩, rfl⟩ := hg'
    rcases Env.anchorTri_m431B hhw hle ha hap with hd | ⟨γ', he, hγh, -⟩
    · cases hd with
      | dead he' hn => cases he'; exact hn hγ
      | emptyDead he' => cases he'
    · obtain rfl : γ = γ' := Option.some.inj he
      exact (hf γ hg).1 hγh

section XF
variable {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
/-- **The lockstep's target is read along a transparent path of the root type** (`GPath`, any
    side condition: the lockstep takes no ADT step). -/
theorem Value.DrCongrL_m301B.gpath_m431B {ok : Option Lifetime → Prop} {Α Α' : BC.LftSet}
    {v : Value} {τ u : BC.Ty} {P : PathElems} (h : Value.DrCongrL_m301B D Δ Γ Α v τ P Α' u) :
    ∃ P', BC.Ty.GPath_m256A D ok τ P' u := by
  induction h with
  | nil => exact ⟨[], .nil⟩
  | box _ ih => obtain ⟨P', h⟩ := ih; exact ⟨_, .box h⟩
  | mutBorrow _ _ _ _ ih => obtain ⟨P', h⟩ := ih; exact ⟨_, .mutBorrow h⟩
  | tuple _ hτ _ _ _ ih => obtain ⟨P', h⟩ := ih; exact ⟨_, .tuple hτ h⟩
  | cons _ hτ _ _ _ _ _ _ ih => obtain ⟨P', h⟩ := ih; exact ⟨_, .cons hτ h⟩
  | fakeMutLoan _ _ ih => obtain ⟨P', h⟩ := ih; exact ⟨_, .mutLoan h⟩
  | shrLoanHidden _ ih => exact ih
  | shrLoanVis _ _ ih => obtain ⟨P', h⟩ := ih; exact ⟨_, .shrLoan h⟩
  | fmlDead _ _ ih => exact ih
  | resLoan _ _ _ _ _ _ ih => obtain ⟨P', h⟩ := ih; exact ⟨_, .resLoanCur h⟩
  | iteThen _ _ ih => obtain ⟨P', h⟩ := ih; exact ⟨_, .ite0 h⟩
  | iteElse _ _ ih => obtain ⟨P', h⟩ := ih; exact ⟨_, .ite1 h⟩

/-- **The lockstep splits at any prefix of its path.** -/
theorem Value.DrCongrL_m301B.split_m431B :
    ∀ (R₁ : PathElems) {R₂ : PathElems} {Α Α' : BC.LftSet} {v : Value} {τ u : BC.Ty},
      Value.DrCongrL_m301B D Δ Γ Α v τ (R₁ ++ R₂) Α' u →
      ∃ (Α₁ : BC.LftSet) (u₁ : BC.Ty) (y : Value), Read v R₁ y ∧
        Value.DrCongrL_m301B D Δ Γ Α v τ R₁ Α₁ u₁ ∧ Value.DrCongrL_m301B D Δ Γ Α₁ y u₁ R₂ Α' u
  | [], _, _, _, _, _, _, h => ⟨_, _, _, .base rfl rfl, .nil, h⟩
  | e :: R₁, R₂, Α, Α', v, τ, u, h => by
      generalize hP : (e :: R₁) ++ R₂ = P at h
      cases h with
      | nil => simp at hP
      | box h' =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hR⟩ := hP
          subst hR
          obtain ⟨Α₁, u₁, y, hr, h1, h2⟩ := split_m431B R₁ h'
          exact ⟨Α₁, u₁, y, Read.cons_iff.mpr ⟨_, rfl, hr⟩, .box h1, h2⟩
      | mutBorrow hge hp hwf h' =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hR⟩ := hP
          subst hR
          obtain ⟨Α₁, u₁, y, hr, h1, h2⟩ := split_m431B R₁ h'
          exact ⟨Α₁, u₁, y, Read.cons_iff.mpr ⟨_, rfl, hr⟩, .mutBorrow hge hp hwf h1, h2⟩
      | tuple hv hτ hlen hsib h' =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hR⟩ := hP
          subst hR
          obtain ⟨Α₁, u₁, y, hr, h1, h2⟩ := split_m431B R₁ h'
          exact ⟨Α₁, u₁, y, Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hv], hr⟩,
            .tuple hv hτ hlen hsib h1, h2⟩
      | cons hv hτ hlenτ hcomp hlen hsib hwfτ h' =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hR⟩ := hP
          subst hR
          obtain ⟨Α₁, u₁, y, hr, h1, h2⟩ := split_m431B R₁ h'
          exact ⟨Α₁, u₁, y, Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hv], hr⟩,
            .cons hv hτ hlenτ hcomp hlen hsib hwfτ h1, h2⟩
      | fakeMutLoan hle h' =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hR⟩ := hP
          subst hR
          obtain ⟨Α₁, u₁, y, hr, h1, h2⟩ := split_m431B R₁ h'
          exact ⟨Α₁, u₁, y, Read.cons_iff.mpr ⟨_, rfl, hr⟩, .fakeMutLoan hle h1, h2⟩
      | shrLoanHidden h' =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hR⟩ := hP
          subst hR
          obtain ⟨Α₁, u₁, y, hr, h1, h2⟩ := split_m431B R₁ h'
          exact ⟨Α₁, u₁, y, Read.cons_iff.mpr ⟨_, rfl, hr⟩, .shrLoanHidden h1, h2⟩
      | shrLoanVis hle h' =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hR⟩ := hP
          subst hR
          obtain ⟨Α₁, u₁, y, hr, h1, h2⟩ := split_m431B R₁ h'
          exact ⟨Α₁, u₁, y, Read.cons_iff.mpr ⟨_, rfl, hr⟩, .shrLoanVis hle h1, h2⟩
      | fmlDead hd h' =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hR⟩ := hP
          subst hR
          obtain ⟨Α₁, u₁, y, hr, h1, h2⟩ := split_m431B R₁ h'
          exact ⟨Α₁, u₁, y, Read.cons_iff.mpr ⟨_, rfl, hr⟩, .fmlDead hd h1, h2⟩
      | resLoan h1' h2' h3 h4 h5 h' =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hR⟩ := hP
          subst hR
          obtain ⟨Α₁, u₁, y, hr, h1, h2⟩ := split_m431B R₁ h'
          exact ⟨Α₁, u₁, y, Read.cons_iff.mpr ⟨_, rfl, hr⟩, .resLoan h1' h2' h3 h4 h5 h1, h2⟩
      | iteThen hs h' =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hR⟩ := hP
          subst hR
          obtain ⟨Α₁, u₁, y, hr, h1, h2⟩ := split_m431B R₁ h'
          exact ⟨Α₁, u₁, y, Read.cons_iff.mpr ⟨_, rfl, hr⟩, .iteThen hs h1, h2⟩
      | iteElse hs h' =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hR⟩ := hP
          subst hR
          obtain ⟨Α₁, u₁, y, hr, h1, h2⟩ := split_m431B R₁ h'
          exact ⟨Α₁, u₁, y, Read.cons_iff.mpr ⟨_, rfl, hr⟩, .iteElse hs h1, h2⟩

/-- **XF: the crossing fact at a crossed borrow typed by congruence at a GOOD dead node** (index
    `∅`): the borrow `X = MB(…, σ, u₀)` passed by the lockstep's Subtype-MutableBorrow congruence
    against `&β mut (p | c')` (`p ≤ σ`), the node's dead clause `c' ≤ p` (DEAD-GOOD), and any new
    content `u₀'` rebuilt below `c'` at the empty index: `X` passes (R) after the step, in every
    context above. -/
theorem crossFact_deadGood_m431B {G₀ : BC.LftCtx} {p c' σ : BC.Ty} {u₀' : Value}
    (hp : BC.SubtypeTF D Δ G₀ ∅ p σ) (hcl : BC.Subtype D Δ G₀ ∅ c' p)
    (hreb : BC.SubtypeTF D Δ G₀ ∅ u₀'.toBC c') :
    ∀ G : BC.LftCtx, BC.Ctx.Le G₀ G → BC.Subtype D Δ G ∅ u₀'.toBC σ :=
  fun _ hle => BC.Subtype.mono hle (.trans hreb.toSubtype (.trans hcl hp.toSubtype))

/-- **DEAD-GOOD at a crossed node of the lockstep**: if the lockstep's root target is dead-good, the
    target node reached at the end of any prefix carries its dead clause when its region is dead. -/
theorem Value.DrCongrL_m301B.deadClause_m431B {Α Α' : BC.LftSet} {v : Value} {τ : BC.Ty}
    {P : PathElems} {β : Option Lifetime} {p c' : BC.Ty}
    (h : Value.DrCongrL_m301B D Δ Γ Α v τ P Α' (.mutBorrow β p c'))
    (hg : BC.Ty.DeadGood_m256A D Δ Γ τ) (hd : BC.LftDead Γ β) : BC.Subtype D Δ Γ ∅ c' p := by
  obtain ⟨P', hP'⟩ := h.gpath_m431B (ok := fun g => ¬ BC.LftDead Γ g)
  exact hg.apply (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hP') hd

end XF

namespace Value.DrCongrL_m301B

/-- **The lockstep's target nodes name lifetimes of its root target only.** -/
theorem target_lifetimes_m431B {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α Α' : BC.LftSet} {v : Value}
    {τ u : BC.Ty} {P : PathElems} (h : Value.DrCongrL_m301B D Δ Γ Α v τ P Α' u) :
    u.lifetimes ⊆ τ.lifetimes := by
  induction h with
  | nil => exact Finset.Subset.refl _
  | box _ ih => simpa [BC.Ty.lifetimes] using ih
  | mutBorrow _ _ _ _ ih =>
      exact ih.trans fun x hx => by simp [BC.Ty.lifetimes, hx]
  | tuple _ hτ _ _ _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [BC.Ty.lifetimes]
      exact mem_foldl_union_lifetimes.mpr (.inr ⟨_, List.mem_of_getElem? hτ, hx⟩)
  | cons _ hτ _ _ _ _ _ _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [BC.Ty.lifetimes]
      exact mem_foldl_union_lifetimes.mpr (.inr ⟨_, List.mem_of_getElem? hτ, hx⟩)
  | fakeMutLoan _ _ ih => exact ih.trans fun x hx => by simp [BC.Ty.lifetimes, hx]
  | shrLoanHidden _ ih => exact ih
  | shrLoanVis _ _ ih => exact ih.trans fun x hx => by simp [BC.Ty.lifetimes, hx]
  | fmlDead _ _ ih => exact ih
  | resLoan _ _ _ _ _ _ ih => exact ih.trans fun x hx => by simp [BC.Ty.lifetimes, hx]
  | iteThen _ _ ih => exact ih.trans fun x hx => by simp [BC.Ty.lifetimes, hx]
  | iteElse _ _ ih => exact ih.trans fun x hx => by simp [BC.Ty.lifetimes, hx]

/-- **The lockstep's index stays hidden-free** when its root index and its root target name no
    hidden lifetime (a filter of a hidden-free index is hidden-free; a visible shared loan inserts
    a lifetime of the target). -/
theorem hidFree_m431B {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Ω.hidden.toFinset ∩ Γ.lifetimes = ∅) (hup : Env.UpWf Γ Ω) {Α Α' : BC.LftSet}
    {v : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.DrCongrL_m301B D Δ (Env.hctx Γ Ω) Α v τ P Α' u)
    (hΑ : Env.HidFreeIdx_m431B Γ Ω Α)
    (hτ : ∀ g ∈ τ.lifetimes, g ∉ Ω.hidden ∧ ∀ c ∈ Ω.upConstraints, ¬ BC.LftLe Γ (some c.longer) (some g)) :
    Env.HidFreeIdx_m431B Γ Ω Α' := by
  induction h with
  | nil => exact hΑ
  | box _ ih => exact ih hΑ fun g hg => hτ g (by simpa [BC.Ty.lifetimes] using hg)
  | @mutBorrow Α _ _ _ α _ _ _ _ _ _ _ _ _ _ _ _ ih =>
      exact ih (hΑ.filterLe hhw hup α) fun g hg => hτ g (by simp [BC.Ty.lifetimes, hg])
  | tuple _ hτi _ _ _ ih =>
      refine ih hΑ fun g hg => hτ g ?_
      simp only [BC.Ty.lifetimes]
      exact mem_foldl_union_lifetimes.mpr (.inr ⟨_, List.mem_of_getElem? hτi, hg⟩)
  | cons _ hτi _ _ _ _ _ _ ih =>
      refine ih hΑ fun g hg => hτ g ?_
      simp only [BC.Ty.lifetimes]
      exact mem_foldl_union_lifetimes.mpr (.inr ⟨_, List.mem_of_getElem? hτi, hg⟩)
  | fakeMutLoan _ _ ih => exact ih hΑ fun g hg => hτ g (by simp [BC.Ty.lifetimes, hg])
  | shrLoanHidden _ ih => exact ih hΑ hτ
  | @shrLoanVis Α _ _ _ β _ _ _ _ _ _ ih =>
      refine ih ?_ fun g hg => hτ g (by simp [BC.Ty.lifetimes, hg])
      intro g hg
      rcases Finset.mem_insert.mp hg with he | hg
      · subst he
        exact hτ g (by simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
      · exact hΑ g hg
  | fmlDead _ _ ih => exact ih hΑ hτ
  | @resLoan Α _ _ _ _ α _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
      exact ih (hΑ.filterLe hhw hup α) fun g hg => hτ g (by simp [BC.Ty.lifetimes, hg])
  | iteThen _ _ ih => exact ih hΑ fun g hg => hτ g (by simp [BC.Ty.lifetimes, hg])
  | iteElse _ _ ih => exact ih hΑ fun g hg => hτ g (by simp [BC.Ty.lifetimes, hg])

/-- **A lockstep segment followed by a loan spine below its end is a loan spine.** -/
theorem loanSpine_append_m431B {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α Α' : BC.LftSet} {v : Value}
    {τ u : BC.Ty} {P : PathElems} (h : Value.DrCongrL_m301B D Δ Γ Α v τ P Α' u) (act : Bool) :
    ∀ {y : Value} {P₂ : PathElems}, Read v P y → y.LoanSpineAlong act P₂ →
      v.LoanSpineAlong act (P ++ P₂) := by
  induction h with
  | nil =>
      intro y P₂ hr hy
      cases Read.det hr (.base rfl rfl)
      exact hy
  | box _ ih =>
      intro y P₂ hr hy
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact ih hcr hy
  | mutBorrow _ _ _ _ ih =>
      intro y P₂ hr hy
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact ih hcr hy
  | tuple hv _ _ _ _ ih =>
      intro y P₂ hr hy
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hv, Option.some.injEq] at hc
      subst hc
      exact ⟨_, hv, ih hcr hy⟩
  | cons hv _ _ _ _ _ _ _ ih =>
      intro y P₂ hr hy
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hv, Option.some.injEq] at hc
      subst hc
      exact ⟨_, hv, ih hcr hy⟩
  | fakeMutLoan _ _ ih =>
      intro y P₂ hr hy
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact ih hcr hy
  | shrLoanHidden _ ih =>
      intro y P₂ hr hy
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact ih hcr hy
  | shrLoanVis _ _ ih =>
      intro y P₂ hr hy
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact ih hcr hy
  | fmlDead _ _ ih =>
      intro y P₂ hr hy
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact ih hcr hy
  | resLoan _ _ _ _ _ _ ih =>
      intro y P₂ hr hy
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact ih hcr hy
  | iteThen _ _ ih =>
      intro y P₂ hr hy
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact ih hcr hy
  | iteElse _ _ ih =>
      intro y P₂ hr hy
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact ih hcr hy

end Value.DrCongrL_m301B

/-- Proof-only (round m431B, C4 (ii) of `reports/bc3-wC-m421.md`): **the loan-Right layers of a
    target**: `u` peels to `u'` (index `Α ↦ Α'`) through Subtype-MutableLoan-Right,
    -SharedLoan-Right (the index gains the loan's lifetime), -ReservedLoan-Right (a dead
    reservation: the target's future loan) and -ReservedBorrow-Right (the reserved borrow's
    activated type); a source below `u'` is below `u` (`BC.Ty.PeelR_m431B.rebuild`). -/
inductive BC.Ty.PeelR_m431B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) :
    BC.LftSet → BC.Ty → BC.LftSet → BC.Ty → Prop
  | nil {Α : BC.LftSet} {u : BC.Ty} : BC.Ty.PeelR_m431B D Δ Γ Α u Α u
  | mutLoan {Α Α' : BC.LftSet} {α : Option Lifetime} {τ' u' : BC.Ty} :
      BC.Ty.PeelR_m431B D Δ Γ Α τ' Α' u' → BC.Ty.PeelR_m431B D Δ Γ Α (.mutLoan α τ') Α' u'
  | shrLoan {Α Α' : BC.LftSet} {α : Option Lifetime} {τ' u' : BC.Ty} :
      BC.Ty.PeelR_m431B D Δ Γ (insert α Α) τ' Α' u' →
      BC.Ty.PeelR_m431B D Δ Γ Α (.shrLoan α τ') Α' u'
  | resLoan {Α Α' : BC.LftSet} {α β : Option Lifetime} {τ_p τ_c τ_f u' : BC.Ty} :
      BC.LftDead Γ α → BC.Compat D τ_p τ_c → BC.Compat D τ_c τ_f → τ_p.WellFormed D Δ →
      τ_c.WellFormed D Δ → BC.Ty.PeelR_m431B D Δ Γ Α (.mutLoan β τ_f) Α' u' →
      BC.Ty.PeelR_m431B D Δ Γ Α (.resLoan α τ_p τ_c β τ_f) Α' u'
  | resBorrow {Α Α' : BC.LftSet} {α β : Option Lifetime} {τ_p τ_f u' : BC.Ty} :
      τ_f.WellFormed D Δ → BC.Ty.PeelR_m431B D Δ Γ Α (.mutBorrow β τ_f τ_p) Α' u' →
      BC.Ty.PeelR_m431B D Δ Γ Α (.resBorrow α τ_p β τ_f) Α' u'

namespace BC.Ty.PeelR_m431B

variable {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}

theorem rebuild {Α Α' : BC.LftSet} {u u' : BC.Ty} (h : BC.Ty.PeelR_m431B D Δ Γ Α u Α' u')
    {s : BC.Ty} (hs : BC.SubtypeTF D Δ Γ Α' s u') : BC.SubtypeTF D Δ Γ Α s u := by
  induction h with
  | nil => exact hs
  | mutLoan _ ih => exact .mutLoanRight rfl rfl (ih hs)
  | shrLoan _ ih => exact .shrLoanRight rfl rfl (ih hs)
  | resLoan hd hc1 hc2 hw1 hw2 _ ih => exact .resLoanRight rfl hd hc1 hc2 (ih hs) hw1 hw2
  | resBorrow hw _ ih => exact .resBorrowRight rfl (ih hs) hw

theorem gpath {ok : Option Lifetime → Prop} {Α Α' : BC.LftSet} {u u' : BC.Ty}
    (h : BC.Ty.PeelR_m431B D Δ Γ Α u Α' u') : BC.Ty.GPath_m256A D ok u [] u' := by
  induction h with
  | nil => exact .nil
  | mutLoan _ ih => exact .mutLoan ih
  | shrLoan _ ih => exact .shrLoan ih
  | resLoan _ _ _ _ _ _ ih => exact .resLoan ih
  | resBorrow _ _ ih => exact .resBorrow ih

theorem lifetimes_sub {Α Α' : BC.LftSet} {u u' : BC.Ty}
    (h : BC.Ty.PeelR_m431B D Δ Γ Α u Α' u') : u'.lifetimes ⊆ u.lifetimes := by
  induction h with
  | nil => exact Finset.Subset.refl _
  | mutLoan _ ih => exact ih.trans fun x hx => by simp [BC.Ty.lifetimes, hx]
  | shrLoan _ ih => exact ih.trans fun x hx => by simp [BC.Ty.lifetimes, hx]
  | resLoan _ _ _ _ _ _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
      tauto
  | resBorrow _ _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
      tauto

theorem hidFree {Ω : Env} {Γ₀ : BC.LftCtx} {Α Α' : BC.LftSet} {u u' : BC.Ty}
    (h : BC.Ty.PeelR_m431B D Δ (Env.hctx Γ₀ Ω) Α u Α' u') (hΑ : Env.HidFreeIdx_m431B Γ₀ Ω Α)
    (hu : ∀ g ∈ u.lifetimes, g ∉ Ω.hidden ∧ ∀ c ∈ Ω.upConstraints, ¬ BC.LftLe Γ₀ (some c.longer) (some g)) :
    Env.HidFreeIdx_m431B Γ₀ Ω Α' := by
  induction h with
  | nil => exact hΑ
  | mutLoan _ ih => exact ih hΑ fun g hg => hu g (by simp [BC.Ty.lifetimes, hg])
  | @shrLoan Α _ α _ _ _ ih =>
      refine ih ?_ fun g hg => hu g (by simp [BC.Ty.lifetimes, hg])
      intro g hg
      rcases Finset.mem_insert.mp hg with he | hg
      · subst he
        exact hu g (by simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
      · exact hΑ g hg
  | resLoan _ _ _ _ _ _ ih =>
      refine ih hΑ fun g hg => hu g ?_
      simp only [BC.Ty.lifetimes, Finset.mem_union] at hg ⊢
      tauto
  | resBorrow _ _ ih =>
      refine ih hΑ fun g hg => hu g ?_
      simp only [BC.Ty.lifetimes, Finset.mem_union] at hg ⊢
      tauto

theorem trans {Α Α₁ Α' : BC.LftSet} {u u₁ u' : BC.Ty}
    (h₁ : BC.Ty.PeelR_m431B D Δ Γ Α u Α₁ u₁) (h₂ : BC.Ty.PeelR_m431B D Δ Γ Α₁ u₁ Α' u') :
    BC.Ty.PeelR_m431B D Δ Γ Α u Α' u' := by
  induction h₁ with
  | nil => exact h₂
  | mutLoan _ ih => exact .mutLoan (ih h₂)
  | shrLoan _ ih => exact .shrLoan (ih h₂)
  | resLoan hd hc1 hc2 hw1 hw2 _ ih => exact .resLoan hd hc1 hc2 hw1 hw2 (ih h₂)
  | resBorrow hw _ ih => exact .resBorrow hw (ih h₂)

end BC.Ty.PeelR_m431B

/-- Proof-only (round m431B): **no loan-Right layer of `u` is typed from `s`** (the peel is
    maximal). -/
def BC.Ty.NoPeel_m431B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (Α : BC.LftSet)
    (s u : BC.Ty) : Prop :=
  (∀ (α : Option Lifetime) (τ' : BC.Ty), u = .mutLoan α τ' → ¬ BC.SubtypeTF D Δ Γ Α s τ') ∧
  (∀ (α : Option Lifetime) (τ' : BC.Ty), u = .shrLoan α τ' →
    ¬ BC.SubtypeTF D Δ Γ (insert α Α) s τ') ∧
  (∀ (α β : Option Lifetime) (τ_p τ_c τ_f : BC.Ty), u = .resLoan α τ_p τ_c β τ_f →
    ¬ (BC.LftDead Γ α ∧ BC.Compat D τ_p τ_c ∧ BC.Compat D τ_c τ_f ∧ τ_p.WellFormed D Δ ∧
      τ_c.WellFormed D Δ ∧ BC.SubtypeTF D Δ Γ Α s (.mutLoan β τ_f))) ∧
  (∀ (α β : Option Lifetime) (τ_p τ_f : BC.Ty), u = .resBorrow α τ_p β τ_f →
    ¬ (τ_f.WellFormed D Δ ∧ BC.SubtypeTF D Δ Γ Α s (.mutBorrow β τ_f τ_p)))

/-- Proof-only (round m431B): the number of loan-Right layers a target can peel. -/
def BC.Ty.peelSize_m431B : BC.Ty → Nat
  | .mutLoan _ τ => BC.Ty.peelSize_m431B τ + 1
  | .shrLoan _ τ => BC.Ty.peelSize_m431B τ + 1
  | .resLoan _ _ _ _ τ_f => BC.Ty.peelSize_m431B τ_f + 2
  | .resBorrow .. => 1
  | _ => 0

open Classical in
/-- **The maximal peel exists**: by recursion on the number of peelable layers. -/
theorem BC.Ty.peelMax_m431B {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {s : BC.Ty} :
    ∀ (n : Nat) {Α : BC.LftSet} {u : BC.Ty}, BC.Ty.peelSize_m431B u < n → BC.SubtypeTF D Δ Γ Α s u →
      ∃ (Α' : BC.LftSet) (u' : BC.Ty), BC.Ty.PeelR_m431B D Δ Γ Α u Α' u' ∧
        BC.SubtypeTF D Δ Γ Α' s u' ∧ BC.Ty.NoPeel_m431B D Δ Γ Α' s u'
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, Α, u, hn, hs => by
      by_cases h1 : ∃ (α : Option Lifetime) (τ' : BC.Ty), u = .mutLoan α τ' ∧
          BC.SubtypeTF D Δ Γ Α s τ'
      · obtain ⟨α, τ', rfl, h⟩ := h1
        obtain ⟨Α', u', hp, hs', hn'⟩ := BC.Ty.peelMax_m431B n (by simp only [BC.Ty.peelSize_m431B] at hn; omega) h
        exact ⟨Α', u', .mutLoan hp, hs', hn'⟩
      by_cases h2 : ∃ (α : Option Lifetime) (τ' : BC.Ty), u = .shrLoan α τ' ∧
          BC.SubtypeTF D Δ Γ (insert α Α) s τ'
      · obtain ⟨α, τ', rfl, h⟩ := h2
        obtain ⟨Α', u', hp, hs', hn'⟩ := BC.Ty.peelMax_m431B n (by simp only [BC.Ty.peelSize_m431B] at hn; omega) h
        exact ⟨Α', u', .shrLoan hp, hs', hn'⟩
      by_cases h3 : ∃ (α β : Option Lifetime) (τ_p τ_c τ_f : BC.Ty),
          u = .resLoan α τ_p τ_c β τ_f ∧ BC.LftDead Γ α ∧ BC.Compat D τ_p τ_c ∧
          BC.Compat D τ_c τ_f ∧ τ_p.WellFormed D Δ ∧ τ_c.WellFormed D Δ ∧
          BC.SubtypeTF D Δ Γ Α s (.mutLoan β τ_f)
      · obtain ⟨α, β, τ_p, τ_c, τ_f, rfl, hd, hc1, hc2, hw1, hw2, h⟩ := h3
        obtain ⟨Α', u', hp, hs', hn'⟩ := BC.Ty.peelMax_m431B n
          (by simp only [BC.Ty.peelSize_m431B] at hn ⊢; omega) h
        exact ⟨Α', u', .resLoan hd hc1 hc2 hw1 hw2 hp, hs', hn'⟩
      by_cases h4 : ∃ (α β : Option Lifetime) (τ_p τ_f : BC.Ty), u = .resBorrow α τ_p β τ_f ∧
          τ_f.WellFormed D Δ ∧ BC.SubtypeTF D Δ Γ Α s (.mutBorrow β τ_f τ_p)
      · obtain ⟨α, β, τ_p, τ_f, rfl, hw, h⟩ := h4
        obtain ⟨Α', u', hp, hs', hn'⟩ := BC.Ty.peelMax_m431B n
          (by simp only [BC.Ty.peelSize_m431B] at hn ⊢; omega) h
        exact ⟨Α', u', .resBorrow hw hp, hs', hn'⟩
      refine ⟨Α, u, .nil, hs, ?_, ?_, ?_, ?_⟩
      · rintro α τ' rfl h
        exact h1 ⟨α, τ', rfl, h⟩
      · rintro α τ' rfl h
        exact h2 ⟨α, τ', rfl, h⟩
      · rintro α β τ_p τ_c τ_f rfl ⟨hd, hc1, hc2, hw1, hw2, h⟩
        exact h3 ⟨α, β, τ_p, τ_c, τ_f, rfl, hd, hc1, hc2, hw1, hw2, h⟩
      · rintro α β τ_p τ_f rfl ⟨hw, h⟩
        exact h4 ⟨α, β, τ_p, τ_f, rfl, hw, h⟩

namespace BC.Ty.PeelR_m431B

variable {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}

theorem wellFormed {Α Α' : BC.LftSet} {u u' : BC.Ty} (h : BC.Ty.PeelR_m431B D Δ Γ Α u Α' u')
    (hw : u.WellFormed D Δ) : u'.WellFormed D Δ := by
  induction h with
  | nil => exact hw
  | mutLoan _ ih => exact ih (BC.Ty.WellFormed.mutLoan_iff.mp hw).1
  | shrLoan _ ih => exact ih (BC.Ty.WellFormed.shrLoan_iff.mp hw).1
  | resLoan _ _ _ _ _ _ ih =>
      obtain ⟨-, -, -, -, hwf, -, hβ⟩ := BC.Ty.WellFormed.resLoan_iff.mp hw
      exact ih (BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hwf, hβ⟩)
  | resBorrow _ _ ih =>
      obtain ⟨hc, hwp, hwf, -, hβ⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hw
      exact ih (BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hc.symm, hwf, hwp, hβ⟩)

theorem allValid {Γ' : BC.LftCtx} {Α Α' : BC.LftSet} {u u' : BC.Ty}
    (h : BC.Ty.PeelR_m431B D Δ Γ Α u Α' u') (hv : u.ValidLifetimes Γ') :
    u'.ValidLifetimes Γ' := by
  induction h with
  | nil => exact hv
  | mutLoan _ ih => exact ih (BC.Ty.ValidLifetimes_mutLoan.mp hv).2
  | shrLoan _ ih => exact ih (BC.Ty.ValidLifetimes_shrLoan.mp hv).2
  | resLoan _ _ _ _ _ _ ih =>
      obtain ⟨-, hβ, -, -, hf⟩ := BC.Ty.ValidLifetimes_resLoan.mp hv
      exact ih (BC.Ty.ValidLifetimes_mutLoan.mpr ⟨hβ, hf⟩)
  | resBorrow _ _ ih =>
      obtain ⟨-, hβ, hp, hf⟩ := BC.Ty.ValidLifetimes_resBorrow.mp hv
      exact ih (BC.Ty.ValidLifetimes_mutBorrow.mpr ⟨hβ, hf, hp⟩)

theorem peelSize_le {Α Α' : BC.LftSet} {u u' : BC.Ty}
    (h : BC.Ty.PeelR_m431B D Δ Γ Α u Α' u') :
    BC.Ty.peelSize_m431B u' ≤ BC.Ty.peelSize_m431B u := by
  induction h with
  | nil => exact le_rfl
  | mutLoan _ ih => simp only [BC.Ty.peelSize_m431B]; omega
  | shrLoan _ ih => simp only [BC.Ty.peelSize_m431B]; omega
  | resLoan _ _ _ _ _ _ ih => simp only [BC.Ty.peelSize_m431B] at ih ⊢; omega
  | resBorrow _ _ ih => simp only [BC.Ty.peelSize_m431B] at ih ⊢; omega

end BC.Ty.PeelR_m431B

open Classical in
/-- **The maximal peel, with progress**: either nothing peels (`NoPeel` at `u` itself) or the
    peel removes at least one layer. -/
theorem BC.Ty.peelMaxP_m431B {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {s : BC.Ty} {Α : BC.LftSet}
    {u : BC.Ty} (hs : BC.SubtypeTF D Δ Γ Α s u) :
    ∃ (Α' : BC.LftSet) (u' : BC.Ty), BC.Ty.PeelR_m431B D Δ Γ Α u Α' u' ∧
      BC.SubtypeTF D Δ Γ Α' s u' ∧ BC.Ty.NoPeel_m431B D Δ Γ Α' s u' ∧
      (BC.Ty.NoPeel_m431B D Δ Γ Α s u ∨ BC.Ty.peelSize_m431B u' < BC.Ty.peelSize_m431B u) := by
  by_cases h1 : ∃ (α : Option Lifetime) (τ' : BC.Ty), u = .mutLoan α τ' ∧
      BC.SubtypeTF D Δ Γ Α s τ'
  · obtain ⟨α, τ', rfl, h⟩ := h1
    obtain ⟨Α', u', hp, hs', hn'⟩ := BC.Ty.peelMax_m431B _ (Nat.lt_succ_self _) h
    refine ⟨Α', u', .mutLoan hp, hs', hn', .inr ?_⟩
    have := hp.peelSize_le
    simp only [BC.Ty.peelSize_m431B]
    omega
  by_cases h2 : ∃ (α : Option Lifetime) (τ' : BC.Ty), u = .shrLoan α τ' ∧
      BC.SubtypeTF D Δ Γ (insert α Α) s τ'
  · obtain ⟨α, τ', rfl, h⟩ := h2
    obtain ⟨Α', u', hp, hs', hn'⟩ := BC.Ty.peelMax_m431B _ (Nat.lt_succ_self _) h
    refine ⟨Α', u', .shrLoan hp, hs', hn', .inr ?_⟩
    have := hp.peelSize_le
    simp only [BC.Ty.peelSize_m431B]
    omega
  by_cases h3 : ∃ (α β : Option Lifetime) (τ_p τ_c τ_f : BC.Ty),
      u = .resLoan α τ_p τ_c β τ_f ∧ BC.LftDead Γ α ∧ BC.Compat D τ_p τ_c ∧
      BC.Compat D τ_c τ_f ∧ τ_p.WellFormed D Δ ∧ τ_c.WellFormed D Δ ∧
      BC.SubtypeTF D Δ Γ Α s (.mutLoan β τ_f)
  · obtain ⟨α, β, τ_p, τ_c, τ_f, rfl, hd, hc1, hc2, hw1, hw2, h⟩ := h3
    obtain ⟨Α', u', hp, hs', hn'⟩ := BC.Ty.peelMax_m431B _ (Nat.lt_succ_self _) h
    refine ⟨Α', u', .resLoan hd hc1 hc2 hw1 hw2 hp, hs', hn', .inr ?_⟩
    have := hp.peelSize_le
    simp only [BC.Ty.peelSize_m431B] at this ⊢
    omega
  by_cases h4 : ∃ (α β : Option Lifetime) (τ_p τ_f : BC.Ty), u = .resBorrow α τ_p β τ_f ∧
      τ_f.WellFormed D Δ ∧ BC.SubtypeTF D Δ Γ Α s (.mutBorrow β τ_f τ_p)
  · obtain ⟨α, β, τ_p, τ_f, rfl, hw, h⟩ := h4
    obtain ⟨Α', u', hp, hs', hn'⟩ := BC.Ty.peelMax_m431B _ (Nat.lt_succ_self _) h
    refine ⟨Α', u', .resBorrow hw hp, hs', hn', .inr ?_⟩
    have := hp.peelSize_le
    simp only [BC.Ty.peelSize_m431B] at this ⊢
    omega
  have hn : BC.Ty.NoPeel_m431B D Δ Γ Α s u := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro α τ' rfl h
      exact h1 ⟨α, τ', rfl, h⟩
    · rintro α τ' rfl h
      exact h2 ⟨α, τ', rfl, h⟩
    · rintro α β τ_p τ_c τ_f rfl ⟨hd, hc1, hc2, hw1, hw2, h⟩
      exact h3 ⟨α, β, τ_p, τ_c, τ_f, rfl, hd, hc1, hc2, hw1, hw2, h⟩
    · rintro α β τ_p τ_f rfl ⟨hw, h⟩
      exact h4 ⟨α, β, τ_p, τ_f, rfl, hw, h⟩
  exact ⟨Α, u, .nil, hs, hn, .inl hn⟩

/-- Proof-only (round m434B, `reports/bc3-wB-m434.md`): **a non-congruence step of the lockstep
    through a node `y` at the path element `e`**, the target `u` continuing as `u₂` at the child
    (same index): a VISIBLE shared loan dropped on the source side (Subtype-SharedLoan-Subsumed by a
    member of the index, or -Dead-Left: its content against the same target), or a constructed ADT
    against a folded ADT type (Subtype-Cons-Adt, a constructor without existentials: the field `i`
    against its instantiated declared type; the ADT-header stop of round m431B), a dead fake
    mutable loan (Subtype-MutableLoan-Dead-Left), or a hidden shared loan (transparent). -/
inductive Value.JointR_m434B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) :
    BC.LftSet → Value → BC.Ty → PathElem → BC.Ty → Prop
  | shrSrc {Α : BC.LftSet} {ℓ : LoanId} {α : Option Lifetime} {y₀ : Value} {u : BC.Ty} :
      ((∃ b ∈ Α, BC.LftLe Γ α b) ∨ BC.LftDead Γ α) →
      Value.JointR_m434B D Δ Γ Α (.shrLoan true ℓ α y₀) u .loan u
  | consAdt {Α : BC.LftSet} {T : String} {n : Nat} {αs? : Option AdtHeader} {τs : List BC.Ty}
      {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {i : Nat}
      {T_d : BC.TypeDecl} {αs' : List (Option Lifetime)} {τs' : List BC.Ty} {F : BC.Ty} :
      D.HasTypeDecl T T_d → τs'.length = T_d.typeVars.length →
      αs'.length = T_d.lifetimes.length → (hlenτ : τs.length = τs'.length) →
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j]) →
      (∀ j (hj : j < τs'.length), τs'[j].WellFormed D Δ) → n < T_d.constructors.length →
      T_d.ctorExists n = [] → vs.length = (T_d.fieldTypes n αs' τs').length →
      (T_d.fieldTypes n αs' τs')[i]? = some F →
      (∀ j (hj : j < vs.length) (hj' : j < (T_d.fieldTypes n αs' τs').length), j ≠ i →
        BC.SubtypeTF D Δ Γ Α vs[j].toBC (T_d.fieldTypes n αs' τs')[j]) →
      Value.JointR_m434B D Δ Γ Α (.adt T n true αs? τs vs ηs ζ φ)
        (.adt T (αs'.map BC.LftVar.ofOpt) τs') (.field i) F
  /-- A dead fake mutable loan dropped on the source side (Subtype-MutableLoan-Dead-Left; the
      lockstep's `Value.DrCongrL_m301B.fmlDead` as a joint). -/
  | fmlDead {Α : BC.LftSet} {α : Option Lifetime} {y₀ : Value} {u : BC.Ty} :
      BC.LftDead Γ α → Value.JointR_m434B D Δ Γ Α (.fakeMutLoan α y₀) u .loan u
  /-- A hidden shared loan, transparent to `toBC` (the lockstep's
      `Value.DrCongrL_m301B.shrLoanHidden` as a joint). -/
  | shrHid {Α : BC.LftSet} {ℓ : LoanId} {α : Option Lifetime} {y₀ : Value} {u : BC.Ty} :
      Value.JointR_m434B D Δ Γ Α (.shrLoan false ℓ α y₀) u .loan u

namespace Value.JointR_m434B

variable {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}

/-- A child below `u₂` rebuilds the node below `u`. -/
theorem rebuild {Α : BC.LftSet} {y : Value} {u : BC.Ty} {e : PathElem} {u₂ : BC.Ty}
    (h : Value.JointR_m434B D Δ Γ Α y u e u₂) {y₀ y₀' y' : Value}
    (hch : y.childAt e = some y₀) (hw : Write y [e] y₀' y')
    (hs : BC.SubtypeTF D Δ Γ Α y₀'.toBC u₂) : BC.SubtypeTF D Δ Γ Α y'.toBC u := by
  cases h with
  | shrSrc hb =>
      simp only [Value.childAt, Option.some.injEq] at hch
      subst hch
      cases Write.det hw (.shrLoan rfl rfl rfl (.base rfl rfl))
      rcases hb with ⟨b, hb, hle⟩ | hd
      · exact .shrLoanSubsumed (by simp [Value.toBC]) rfl hb hle hs
      · exact .shrLoanDeadLeft (by simp [Value.toBC]) rfl hd hs
  | @consAdt T n αs? τs vs ηs ζ φ i T_d αs' τs' F hT hlen hαlen hlenτ hcomp hwf hn hex hlen' hF
      hsib =>
      simp only [Value.childAt] at hch
      cases Write.det hw (.fieldAdt rfl hch rfl rfl (.base rfl rfl))
      refine .consAdt (υs := (vs.set i y₀').map Value.toBC) hlen (by simp [Value.toBC]) rfl hT hαlen
        hlenτ hcomp hwf hn hex rfl (by simp [hlen'])
        fun j hj => ?_
      have hj₁ : j < vs.length := by simpa using hj
      have hj₂ : j < (T_d.fieldTypes n αs' τs').length := hlen' ▸ hj₁
      by_cases hji : j = i
      · subst hji
        have e₁ : (T_d.fieldTypes n αs' τs')[j] = u₂ := (List.getElem?_eq_some_iff.mp hF).2
        simp only [List.getElem_map, List.getElem_set_self, e₁]
        exact hs
      · simp only [List.getElem_map, List.getElem_set_ne (Ne.symm hji)]
        exact hsib j hj₁ hj₂ hji
  | fmlDead hd =>
      simp only [Value.childAt, Option.some.injEq] at hch
      subst hch
      cases Write.det hw (.fakeMutLoan rfl rfl rfl (.base rfl rfl))
      exact .mutLoanDeadLeft (by simp [Value.toBC]) rfl hd hs
  | shrHid =>
      simp only [Value.childAt, Option.some.injEq] at hch
      subst hch
      cases Write.det hw (.shrLoan rfl rfl rfl (.base rfl rfl))
      simpa [Value.toBC] using hs

/-- The child target names no new lifetime. -/
theorem lifetimes_sub {Α : BC.LftSet} {y : Value} {u : BC.Ty} {e : PathElem} {u₂ : BC.Ty}
    (h : Value.JointR_m434B D Δ Γ Α y u e u₂) : u₂.lifetimes ⊆ u.lifetimes := by
  cases h with
  | shrSrc => exact Finset.Subset.refl _
  | consAdt _ _ _ _ _ _ _ _ _ hF =>
      exact fun a ha => Env.fieldTypes_lifetimes_subset_arl (List.mem_of_getElem? hF) ha
  | fmlDead | shrHid => exact Finset.Subset.refl _

/-- The child target is well formed / valid where `u` is. -/
theorem descTgt {Α : BC.LftSet} {y : Value} {u : BC.Ty} {e : PathElem} {u₂ : BC.Ty}
    (h : Value.JointR_m434B D Δ Γ Α y u e u₂) : BC.SubtypeTF.DescTgt_m186B D Δ u u₂ := by
  cases h with
  | shrSrc => exact .refl
  | consAdt hT hlen _ _ _ _ _ _ _ hF =>
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hF
      exact BC.SubtypeTF.DescTgt_m186B.consAdt hT hlen hk
  | fmlDead | shrHid => exact .refl

/-- The child target is on a transparent path of `u` (DEAD-GOOD descends). -/
theorem gpath {ok : Option Lifetime → Prop} {Α : BC.LftSet} {y : Value} {u : BC.Ty}
    {e : PathElem} {u₂ : BC.Ty} (h : Value.JointR_m434B D Δ Γ Α y u e u₂) :
    ∃ P', BC.Ty.GPath_m256A D ok u P' u₂ := by
  cases h with
  | shrSrc => exact ⟨[], .nil⟩
  | @consAdt T n _ _ _ _ _ _ i T_d αs' τs' F hT _ _ _ _ _ _ hex _ hF =>
      refine ⟨[.field i], .adt (n := n) (γs := []) hT (by simp [hex]) (by simp) ?_ .nil⟩
      rw [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex]
      exact hF
  | fmlDead | shrHid => exact ⟨[], .nil⟩

/-- The step is a loan-spine step. -/
theorem loanSpine {Α : BC.LftSet} {y : Value} {u : BC.Ty} {e : PathElem} {u₂ : BC.Ty}
    (h : Value.JointR_m434B D Δ Γ Α y u e u₂) {y₀ : Value} (hch : y.childAt e = some y₀)
    {act : Bool} {P : PathElems} (hP : y₀.LoanSpineAlong act P) :
    y.LoanSpineAlong act (e :: P) := by
  cases h with
  | shrSrc =>
      simp only [Value.childAt, Option.some.injEq] at hch
      subst hch
      exact hP
  | consAdt =>
      simp only [Value.childAt] at hch
      exact ⟨y₀, hch, hP⟩
  | fmlDead | shrHid =>
      simp only [Value.childAt, Option.some.injEq] at hch
      subst hch
      exact hP

/-- The step does not cross a mutable borrow. -/
theorem ne_deref {Α : BC.LftSet} {y : Value} {u : BC.Ty} {e : PathElem} {u₂ : BC.Ty}
    (h : Value.JointR_m434B D Δ Γ Α y u e u₂) : e ≠ .deref := by
  cases h with
  | shrSrc => exact fun h => by cases h
  | consAdt | fmlDead | shrHid => exact fun h => by cases h

end Value.JointR_m434B

/-- Proof-only (round m431B, C4 (ii) of `reports/bc3-wC-m421.md`): **the lockstep through
    loan-Right layers**: segments of m301B's lockstep (`Value.DrCongrL_m301B`) joined at nodes
    where the target's loan-Right layers are peeled (`BC.Ty.PeelR_m431B`): after a peel at the
    node `y` the lockstep restarts at `y` against the peeled target. Round m434B: or at a joint
    (`Value.JointR_m434B`), after which it restarts at the child. -/
inductive Value.LockX_m431B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) :
    BC.LftSet → Value → BC.Ty → PathElems → BC.LftSet → BC.Ty → Prop
  | seg {Α Α' : BC.LftSet} {v : Value} {τ u : BC.Ty} {P : PathElems} :
      Value.DrCongrL_m301B D Δ Γ Α v τ P Α' u → Value.LockX_m431B D Δ Γ Α v τ P Α' u
  | peel {Α Α₁ Α₂ Α' : BC.LftSet} {v y : Value} {τ u₁ u₂ u : BC.Ty} {P₁ P₂ : PathElems} :
      Value.DrCongrL_m301B D Δ Γ Α v τ P₁ Α₁ u₁ → Read v P₁ y →
      BC.Ty.PeelR_m431B D Δ Γ Α₁ u₁ Α₂ u₂ → Value.LockX_m431B D Δ Γ Α₂ y u₂ P₂ Α' u →
      Value.LockX_m431B D Δ Γ Α v τ (P₁ ++ P₂) Α' u
  /-- Round m434B: a joint (`Value.JointR_m434B`: a source-side visible shared loan, or
      Subtype-Cons-Adt into a field) at the node `y` reached by a segment; the lockstep restarts at
      its child against the joint's target. -/
  | joint {Α Α₁ Α' : BC.LftSet} {v y y₀ : Value} {τ u₁ u₂ u : BC.Ty} {P₁ P₂ : PathElems}
      {e : PathElem} :
      Value.DrCongrL_m301B D Δ Γ Α v τ P₁ Α₁ u₁ → Read v P₁ y → y.childAt e = some y₀ →
      Value.JointR_m434B D Δ Γ Α₁ y u₁ e u₂ → Value.LockX_m431B D Δ Γ Α₁ y₀ u₂ P₂ Α' u →
      Value.LockX_m431B D Δ Γ Α v τ (P₁ ++ e :: P₂) Α' u

namespace Value.LockX_m431B

variable {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}

theorem rebuild {Α Α' : BC.LftSet} {v : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.LockX_m431B D Δ Γ Α v τ P Α' u) :
    ∀ {nd v' : Value}, Write v P nd v' → BC.SubtypeTF D Δ Γ Α' nd.toBC u →
      BC.SubtypeTF D Δ Γ Α v'.toBC τ := by
  induction h with
  | seg hc => exact fun hw hs => hc.rebuild hw hs
  | peel hc hr hpe _ ih =>
      intro nd v' hw hs
      obtain ⟨y₀, y', hry, hwy, hwv⟩ := Write.split hw
      cases Read.det hry hr
      exact hc.rebuild hwv (hpe.rebuild (ih hwy hs))
  | joint hc hr hch hj _ ih =>
      intro nd v' hw hs
      obtain ⟨y₁, y', hry, hwy, hwv⟩ := Write.split hw
      cases Read.det hry hr
      obtain ⟨c, c', hc', hwc, hwe⟩ := Write.cons_split_m301B hwy
      rw [hch] at hc'
      cases hc'
      exact hc.rebuild hwv (hj.rebuild hch hwe (ih hwc hs))

theorem loanSpine {Α Α' : BC.LftSet} {v : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.LockX_m431B D Δ Γ Α v τ P Α' u) (act : Bool) : v.LoanSpineAlong act P := by
  induction h with
  | seg hc => exact hc.loanSpine act
  | @peel _ _ _ _ _ _ _ _ _ _ P₁ _ hc hr _ _ ih =>
      exact hc.loanSpine_append_m431B act hr ih
  | joint hc hr hch hj _ ih =>
      exact hc.loanSpine_append_m431B act hr (hj.loanSpine hch ih)

theorem read {Α Α' : BC.LftSet} {v : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.LockX_m431B D Δ Γ Α v τ P Α' u) : ∃ c, Read v P c := by
  induction h with
  | seg hc => exact hc.read
  | peel _ hr _ _ ih =>
      obtain ⟨c, hc⟩ := ih
      exact ⟨c, hr.append hc⟩
  | joint _ hr hch _ _ ih =>
      obtain ⟨c, hc⟩ := ih
      exact ⟨c, hr.append (Read.cons_iff.mpr ⟨_, hch, hc⟩)⟩

theorem target_lifetimes {Α Α' : BC.LftSet} {v : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.LockX_m431B D Δ Γ Α v τ P Α' u) : u.lifetimes ⊆ τ.lifetimes := by
  induction h with
  | seg hc => exact hc.target_lifetimes_m431B
  | peel hc _ hpe _ ih => exact ih.trans (hpe.lifetimes_sub.trans hc.target_lifetimes_m431B)
  | joint hc _ _ hj _ ih => exact ih.trans (hj.lifetimes_sub.trans hc.target_lifetimes_m431B)

theorem hidFree {Ω : Env} {Γ₀ : BC.LftCtx} (hhw : Ω.hidden.toFinset ∩ Γ₀.lifetimes = ∅)
    (hup : Env.UpWf Γ₀ Ω) {Α Α' : BC.LftSet} {v : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.LockX_m431B D Δ (Env.hctx Γ₀ Ω) Α v τ P Α' u) (hΑ : Env.HidFreeIdx_m431B Γ₀ Ω Α)
    (hτ : ∀ g ∈ τ.lifetimes, g ∉ Ω.hidden ∧ ∀ c ∈ Ω.upConstraints, ¬ BC.LftLe Γ₀ (some c.longer) (some g)) :
    Env.HidFreeIdx_m431B Γ₀ Ω Α' := by
  induction h with
  | seg hc => exact hc.hidFree_m431B hhw hup hΑ hτ
  | peel hc _ hpe _ ih =>
      have hu₁ : ∀ g ∈ _, g ∉ Ω.hidden ∧ ∀ c ∈ Ω.upConstraints, ¬ BC.LftLe Γ₀ (some c.longer) (some g) :=
        fun g hg => hτ g (hc.target_lifetimes_m431B hg)
      exact ih (hpe.hidFree (hc.hidFree_m431B hhw hup hΑ hτ) hu₁)
        fun g hg => hu₁ g (hpe.lifetimes_sub hg)
  | joint hc _ _ hj _ ih =>
      have hu₁ : ∀ g ∈ _, g ∉ Ω.hidden ∧ ∀ c ∈ Ω.upConstraints, ¬ BC.LftLe Γ₀ (some c.longer) (some g) :=
        fun g hg => hτ g (hc.target_lifetimes_m431B hg)
      exact ih (hc.hidFree_m431B hhw hup hΑ hτ) fun g hg => hu₁ g (hj.lifetimes_sub hg)

theorem gpath {ok : Option Lifetime → Prop} {Α Α' : BC.LftSet} {v : Value} {τ u : BC.Ty}
    {P : PathElems} (h : Value.LockX_m431B D Δ Γ Α v τ P Α' u) :
    ∃ P', BC.Ty.GPath_m256A D ok τ P' u := by
  induction h with
  | seg hc => exact hc.gpath_m431B
  | peel hc _ hpe _ ih =>
      obtain ⟨P₁', h₁⟩ := hc.gpath_m431B (ok := ok)
      obtain ⟨P₂', h₂⟩ := ih
      exact ⟨P₁' ++ ([] ++ P₂'), h₁.append (hpe.gpath.append h₂)⟩
  | joint hc _ _ hj _ ih =>
      obtain ⟨P₁', h₁⟩ := hc.gpath_m431B (ok := ok)
      obtain ⟨Pj, hJ⟩ := hj.gpath (ok := ok)
      obtain ⟨P₂', h₂⟩ := ih
      exact ⟨P₁' ++ (Pj ++ P₂'), h₁.append (hJ.append h₂)⟩

theorem deadClause {Α Α' : BC.LftSet} {v : Value} {τ : BC.Ty} {P : PathElems}
    {β : Option Lifetime} {p c' : BC.Ty} {Α₂ : BC.LftSet} {u₁ : BC.Ty}
    (h : Value.LockX_m431B D Δ Γ Α v τ P Α' u₁)
    (hpe : BC.Ty.PeelR_m431B D Δ Γ Α' u₁ Α₂ (.mutBorrow β p c'))
    (hg : BC.Ty.DeadGood_m256A D Δ Γ τ) (hd : BC.LftDead Γ β) : BC.Subtype D Δ Γ ∅ c' p := by
  obtain ⟨P', hP'⟩ := h.gpath (ok := fun g => ¬ BC.LftDead Γ g)
  have h2 := hP'.append (hpe.gpath (ok := fun g => ¬ BC.LftDead Γ g))
  exact hg.apply (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using h2) hd

theorem wellFormed (hD : D.WellFormed) {Α Α' : BC.LftSet} {v : Value} {τ u : BC.Ty}
    {P : PathElems} (h : Value.LockX_m431B D Δ Γ Α v τ P Α' u) (hw : τ.WellFormed D Δ) :
    u.WellFormed D Δ := by
  induction h with
  | seg hc =>
      obtain ⟨Q, hQ⟩ := hc.structAtR_target
      exact hQ.wellFormed hw
  | peel hc _ hpe _ ih =>
      obtain ⟨Q, hQ⟩ := hc.structAtR_target
      exact ih (hpe.wellFormed (hQ.wellFormed hw))
  | joint hc _ _ hj _ ih =>
      obtain ⟨Q, hQ⟩ := hc.structAtR_target
      exact ih (hj.descTgt.1 hD (hQ.wellFormed hw))

theorem allValid {Γ' : BC.LftCtx} {Α Α' : BC.LftSet} {v : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.LockX_m431B D Δ Γ Α v τ P Α' u) (hv : τ.ValidLifetimes Γ') :
    u.ValidLifetimes Γ' := by
  induction h with
  | seg hc =>
      obtain ⟨Q, hQ⟩ := hc.structAtR_target
      exact hQ.allValid hv
  | peel hc _ hpe _ ih =>
      obtain ⟨Q, hQ⟩ := hc.structAtR_target
      exact ih (hpe.allValid (hQ.allValid hv))
  | joint hc _ _ hj _ ih =>
      obtain ⟨Q, hQ⟩ := hc.structAtR_target
      exact ih (hj.descTgt.2 _ (hQ.allValid hv))

/-- An empty lockstep is a peel. -/
theorem empty {Α Α' : BC.LftSet} {v : Value} {τ u : BC.Ty}
    (h : Value.LockX_m431B D Δ Γ Α v τ [] Α' u) : BC.Ty.PeelR_m431B D Δ Γ Α τ Α' u := by
  generalize hP : ([] : PathElems) = P at h
  induction h with
  | seg hc =>
      subst hP
      cases hc
      exact .nil
  | peel hc hr hpe _ ih =>
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hP.symm
      cases hc
      cases Read.det hr (.base rfl rfl)
      exact hpe.trans (ih rfl)
  | joint _ _ _ _ _ _ => simp at hP

/-- **The lockstep at a crossed mutable borrow**: the congruence of its head against a peel of
    the node reached above it, the lockstep continuing in its content. -/
theorem crossMB {Α Α' : BC.LftSet} {v : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.LockX_m431B D Δ Γ Α v τ P Α' u) :
    ∀ (R' S : PathElems), P = R' ++ .deref :: S →
    ∀ {ℓ : LoanId} {β₀ : Lifetime} {β' : Option Lifetime} {σ_0 σ : BC.Ty} {u₀ : Value},
      Read v R' (.mutBorrow ℓ β₀ β' σ_0 σ u₀) →
      ∃ (Α₁ : BC.LftSet) (u₁ : BC.Ty) (Α₂ : BC.LftSet) (γ : Option Lifetime) (p c'' : BC.Ty),
        Value.LockX_m431B D Δ Γ Α v τ R' Α₁ u₁ ∧
        BC.Ty.PeelR_m431B D Δ Γ Α₁ u₁ Α₂ (.mutBorrow γ p c'') ∧ BC.LftGe Γ β' γ ∧
        BC.SubtypeTF D Δ Γ ∅ p σ ∧
        Value.LockX_m431B D Δ Γ (BC.LftSet.filterLe Γ β' Α₂) u₀ c'' S Α' u := by
  induction h with
  | seg hc =>
      intro R' S hP ℓ β₀ β' σ_0 σ u₀ hr
      subst hP
      obtain ⟨Α₁, u₁, y, hry, h1, h2⟩ := hc.split_m431B R'
      cases Read.det hry hr
      cases h2 with
      | @mutBorrow _ _ _ _ _ γ _ _ τ'_p τ'' _ _ _ hge hp' _ hin =>
          exact ⟨Α₁, _, Α₁, γ, τ'_p, τ'', .seg h1, .nil, hge, hp', .seg hin⟩
  | @peel Α₀ Α₁ Α₂ Α'₀ v₀ y τ₀ u₁ u₂ u₀' P₁ P₂ hc hr₁ hpe hrest ih =>
      intro R' S hP ℓ β₀ β' σ_0 σ u₀ hr
      rcases List.append_eq_append_iff.mp hP with ⟨a', hR', hP₂⟩ | ⟨c', hP₁, hc'⟩
      · /- the crossing is in the continuation -/
        subst hR'
        obtain ⟨m, hm, hmr⟩ := hr.split
        cases Read.det hm hr₁
        obtain ⟨Α₃, u₃, Α₄, γ, p, c'', hL, hpe', hge, hp', hin⟩ := ih a' S hP₂ hmr
        exact ⟨Α₃, u₃, Α₄, γ, p, c'', .peel hc hr₁ hpe hL, hpe', hge, hp', hin⟩
      · cases c' with
        | nil =>
            /- the crossing is the peeled node -/
            simp only [List.append_nil, List.nil_append] at hP₁ hc'
            subst hP₁
            cases Read.det hr₁ hr
            obtain ⟨Α₃, u₃, Α₄, γ, p, c'', hL, hpe', hge, hp', hin⟩ :=
              ih [] S hc'.symm (.base rfl rfl)
            exact ⟨Α₁, u₁, Α₄, γ, p, c'', .seg hc, hpe.trans (hL.empty.trans hpe'), hge, hp',
              hin⟩
        | cons e c'' =>
            /- the crossing is inside the first segment -/
            simp only [List.cons_append, List.cons.injEq] at hc'
            obtain ⟨rfl, rfl⟩ := hc'
            subst hP₁
            obtain ⟨Α₃, u₃, y₃, hry, h1, h2⟩ := hc.split_m431B R'
            cases Read.det hry hr
            cases h2 with
            | @mutBorrow _ _ _ _ _ γ _ _ τ'_p τ'' _ _ _ hge hp' _ hin =>
                obtain ⟨m, hm, hmr⟩ := hr₁.split
                cases Read.det hm hr
                obtain ⟨c₁, hc₁, hr₂⟩ := Read.cons_iff.mp hmr
                simp only [Value.childAt, Option.some.injEq] at hc₁
                subst hc₁
                exact ⟨Α₃, _, Α₃, γ, τ'_p, τ'', .seg h1, .nil, hge, hp',
                  .peel hin hr₂ hpe hrest⟩
  | @joint Α₀ Α₁ Α'₀ v₀ y y₀ τ₀ u₁ u₂ u₀' P₁ P₂ e hc hr₁ hch hj hrest ih =>
      intro R' S hP ℓ β₀ β' σ_0 σ u₀ hr
      rcases List.append_eq_append_iff.mp hP with ⟨a', hR', hP₂⟩ | ⟨c', hP₁, hc'⟩
      · cases a' with
        | nil =>
            simp only [List.nil_append, List.cons.injEq] at hP₂
            exact absurd hP₂.1 hj.ne_deref
        | cons e' a'' =>
            /- the crossing is in the continuation -/
            simp only [List.cons_append, List.cons.injEq] at hP₂
            obtain ⟨rfl, hP₂⟩ := hP₂
            subst hR'
            obtain ⟨m, hm, hmr⟩ := hr.split
            cases Read.det hm hr₁
            obtain ⟨c₁, hc₁, hr₂⟩ := Read.cons_iff.mp hmr
            rw [hch] at hc₁
            cases hc₁
            obtain ⟨Α₃, u₃, Α₄, γ, p, c'', hL, hpe', hge, hp', hin⟩ := ih a'' S hP₂ hr₂
            exact ⟨Α₃, u₃, Α₄, γ, p, c'', .joint hc hr₁ hch hj hL, hpe', hge, hp', hin⟩
      · cases c' with
        | nil =>
            simp only [List.nil_append, List.cons.injEq] at hc'
            exact absurd hc'.1.symm hj.ne_deref
        | cons x c'' =>
            /- the crossing is inside the first segment -/
            simp only [List.cons_append, List.cons.injEq] at hc'
            obtain ⟨rfl, rfl⟩ := hc'
            subst hP₁
            obtain ⟨Α₃, u₃, y₃, hry, h1, h2⟩ := hc.split_m431B R'
            cases Read.det hry hr
            cases h2 with
            | @mutBorrow _ _ _ _ _ γ _ _ τ'_p τ'' _ _ _ hge hp' _ hin =>
                obtain ⟨m, hm, hmr⟩ := hr₁.split
                cases Read.det hm hr
                obtain ⟨c₁, hc₁, hr₂⟩ := Read.cons_iff.mp hmr
                simp only [Value.childAt, Option.some.injEq] at hc₁
                subst hc₁
                exact ⟨Α₃, _, Α₃, γ, τ'_p, τ'', .seg h1, .nil, hge, hp',
                  .joint hin hr₂ hch hj hrest⟩

end Value.LockX_m431B

/-- Proof-only (round m431B): **the outcomes of the inversion along the extended lockstep**
    (`Value.drInvX_m431B`; m301B's `Value.DrInvOut_m301B` with the loan-Right layers peeled
    maximally): the lockstep reaches the end of `P` (the node there below the peeled image);
    or it stops at a strict prefix, the image there peeled maximally (round m434B: and no joint
    `Value.JointR_m434B` continues it); or a crossed mutable borrow is related only by Dead-Right. -/
def Value.DrInvOutX_m431B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (Α : BC.LftSet)
    (v : Value) (τ : BC.Ty) (P : PathElems) (c : Value) : Prop :=
  (∃ (Α' : BC.LftSet) (u : BC.Ty), Value.LockX_m431B D Δ Γ Α v τ P Α' u ∧
    BC.SubtypeTF D Δ Γ Α' c.toBC u ∧ BC.Ty.NoPeel_m431B D Δ Γ Α' c.toBC u) ∨
  (∃ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (Α' : BC.LftSet) (v₁ : Value)
      (τ₁ : BC.Ty),
    P = P₁ ++ e :: P₂ ∧ Value.LockX_m431B D Δ Γ Α v τ P₁ Α' τ₁ ∧ Read v P₁ v₁ ∧
    BC.SubtypeTF D Δ Γ Α' v₁.toBC τ₁ ∧ BC.Ty.NoPeel_m431B D Δ Γ Α' v₁.toBC τ₁ ∧
    (¬ Value.DrHead_m301B v₁ e τ₁ ∨ BC.SubtypeTF.LoanEscape_m301B D Δ Γ Α' v₁.toBC τ₁) ∧
    ¬ (∃ (y₀ : Value) (u₂ : BC.Ty), v₁.childAt e = some y₀ ∧
      Value.JointR_m434B D Δ Γ Α' v₁ τ₁ e u₂ ∧ BC.SubtypeTF D Δ Γ Α' y₀.toBC u₂)) ∨
  (∃ (P₁ P₂ : PathElems) (Α' : BC.LftSet) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value) (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
    P = P₁ ++ .deref :: P₂ ∧ Read v P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
    Value.LockX_m431B D Δ Γ Α v τ P₁ Α' (.mutBorrow β τ'_p τ'_c) ∧
    BC.SubtypeTF D Δ Γ Α' (.mutBorrow α τ_p w.toBC) (.mutBorrow β τ'_p τ'_c) ∧
    BC.SubtypeTF.OnlyDeadRight D Δ Γ Α' α β τ_p w.toBC τ'_p τ'_c)

/-- An outcome below a peeled node lifts above it. -/
theorem Value.DrInvOutX_m431B.liftPeel {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α Α₁ Α₂ : BC.LftSet} {v v₁ c : Value} {τ τ₁ u₂ : BC.Ty} {P₁ Q : PathElems}
    (hc : Value.DrCongrL_m301B D Δ Γ Α v τ P₁ Α₁ τ₁) (hr : Read v P₁ v₁)
    (hpe : BC.Ty.PeelR_m431B D Δ Γ Α₁ τ₁ Α₂ u₂)
    (h : Value.DrInvOutX_m431B D Δ Γ Α₂ v₁ u₂ Q c) :
    Value.DrInvOutX_m431B D Δ Γ Α v τ (P₁ ++ Q) c := by
  rcases h with ⟨Α', u, hL, hs, hn⟩ | ⟨Q₁, e, Q₂, Α', w₁, τ₁', hQ, hL, hrw, hs, hn, hst, hnj⟩ |
      ⟨Q₁, Q₂, Α', ℓ, α₀, α, τ_p_0, τ_p, w, β, τ'_p, τ'_c, hQ, hrw, hL, hs, hodr⟩
  · exact .inl ⟨Α', u, .peel hc hr hpe hL, hs, hn⟩
  · exact .inr (.inl ⟨P₁ ++ Q₁, e, Q₂, Α', w₁, τ₁', by rw [hQ, List.append_assoc],
      .peel hc hr hpe hL, hr.append hrw, hs, hn, hst, hnj⟩)
  · exact .inr (.inr ⟨P₁ ++ Q₁, Q₂, Α', ℓ, α₀, α, τ_p_0, τ_p, w, β, τ'_p, τ'_c,
      by rw [hQ, List.append_assoc], hr.append hrw, .peel hc hr hpe hL, hs, hodr⟩)

/-- An outcome below a joint lifts above it (round m434B). -/
theorem Value.DrInvOutX_m431B.liftJoint {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α Α₁ : BC.LftSet} {v v₁ y₀ c : Value} {τ τ₁ u₂ : BC.Ty} {P₁ Q : PathElems} {e : PathElem}
    (hc : Value.DrCongrL_m301B D Δ Γ Α v τ P₁ Α₁ τ₁) (hr : Read v P₁ v₁)
    (hch : v₁.childAt e = some y₀) (hj : Value.JointR_m434B D Δ Γ Α₁ v₁ τ₁ e u₂)
    (h : Value.DrInvOutX_m431B D Δ Γ Α₁ y₀ u₂ Q c) :
    Value.DrInvOutX_m431B D Δ Γ Α v τ (P₁ ++ e :: Q) c := by
  have hr' : ∀ {R : PathElems} {z : Value}, Read y₀ R z → Read v (P₁ ++ e :: R) z :=
    fun hz => hr.append (Read.cons_iff.mpr ⟨_, hch, hz⟩)
  rcases h with ⟨Α', u, hL, hs, hn⟩ | ⟨Q₁, e', Q₂, Α', w₁, τ₁', hQ, hL, hrw, hs, hn, hst, hnj⟩ |
      ⟨Q₁, Q₂, Α', ℓ, α₀, α, τ_p_0, τ_p, w, β, τ'_p, τ'_c, hQ, hrw, hL, hs, hodr⟩
  · exact .inl ⟨Α', u, .joint hc hr hch hj hL, hs, hn⟩
  · exact .inr (.inl ⟨P₁ ++ e :: Q₁, e', Q₂, Α', w₁, τ₁', by simp [hQ],
      .joint hc hr hch hj hL, hr' hrw, hs, hn, hst, hnj⟩)
  · exact .inr (.inr ⟨P₁ ++ e :: Q₁, Q₂, Α', ℓ, α₀, α, τ_p_0, τ_p, w, β, τ'_p, τ'_c,
      by simp [hQ], hr' hrw, .joint hc hr hch hj hL, hs, hodr⟩)

/-- The inversion at a fixed path, by recursion on the peelable layers of the target (a stop at
    the root with a peelable image restarts against the peeled image), shorter paths by `IH`. -/
theorem Value.drInvX_aux_m431B {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} (P : PathElems)
    (IH : ∀ (P' : PathElems), P'.length < P.length → ∀ {v c : Value} {Α : BC.LftSet} {τ : BC.Ty},
      v.LoanSpineAlong false P' → Read v P' c →
      (∀ Q S y, P' = Q ++ S → Read v Q y → y.toBC.WellFormed D Δ) →
      BC.SubtypeTF D Δ Γ Α v.toBC τ → Value.DrInvOutX_m431B D Δ Γ Α v τ P' c) :
    ∀ (k : Nat) {v c : Value} {Α : BC.LftSet} {τ : BC.Ty}, BC.Ty.peelSize_m431B τ < k →
      v.LoanSpineAlong false P → Read v P c →
      (∀ Q S y, P = Q ++ S → Read v Q y → y.toBC.WellFormed D Δ) →
      BC.SubtypeTF D Δ Γ Α v.toBC τ → Value.DrInvOutX_m431B D Δ Γ Α v τ P c
  | 0, _, _, _, _, hk, _, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, v, c, Α, τ, hk, hls, hr, hwf, h => by
      rcases Value.drInv_m301B P hls hr (hwf [] P v (by simp) (.base rfl rfl)) h with
        ⟨Α', u, hcong, hleaf⟩ | ⟨P₁, e, P₂, Α', v₁, τ₁, hRe, hcong, hr₁, hs₁, hst⟩ |
        ⟨Q₁, Q₂, Α', ℓ, α₀, α, τ_p_0, τ_p, w, β, τ'_p, τ'_c, hQ, hrw, hcong, hs, hodr⟩
      · obtain ⟨Α₂, u₂, hpe, hs₂, hn₂, -⟩ := BC.Ty.peelMaxP_m431B hleaf
        refine .inl ⟨Α₂, u₂, ?_, hs₂, hn₂⟩
        simpa using Value.LockX_m431B.peel hcong hr hpe (.seg .nil)
      · obtain ⟨Α₂, u₂, hpe, hs₂, -, hprog⟩ := BC.Ty.peelMaxP_m431B hs₁
        rcases hprog with hnp | hlt
        · by_cases hJ : ∃ (y₀ : Value) (u₂ : BC.Ty), v₁.childAt e = some y₀ ∧
              Value.JointR_m434B D Δ Γ Α' v₁ τ₁ e u₂ ∧ BC.SubtypeTF D Δ Γ Α' y₀.toBC u₂
          · /- round m434B: a joint continues the lockstep at the child -/
            obtain ⟨y₀, u₂, hch, hj, hsy⟩ := hJ
            have hls₁ : v₁.LoanSpineAlong false (e :: P₂) :=
              Value.LoanSpineAlong.read_suffix P₁ (hRe ▸ hls) hr₁
            obtain ⟨m, hm, hr₂⟩ := (hRe ▸ hr : Read v (P₁ ++ e :: P₂) c).split
            cases Read.det hm hr₁
            obtain ⟨c₁, hc₁, hr₃⟩ := Read.cons_iff.mp hr₂
            rw [hch] at hc₁
            cases hc₁
            have hwf₀ : ∀ Q S y, P₂ = Q ++ S → Read y₀ Q y → y.toBC.WellFormed D Δ :=
              fun Q S y hQ hy => hwf (P₁ ++ e :: Q) S y (by rw [hRe, hQ]; simp)
                (hr₁.append (Read.cons_iff.mpr ⟨_, hch, hy⟩))
            have hout := IH P₂ (by rw [hRe]; simp; omega)
              (Value.LoanSpineAlong.child hls₁ hch).1 hr₃ hwf₀ hsy
            rw [hRe]
            exact Value.DrInvOutX_m431B.liftJoint hcong hr₁ hch hj hout
          · exact .inr (.inl ⟨P₁, e, P₂, Α', v₁, τ₁, hRe, .seg hcong, hr₁, hs₁, hnp, hst, hJ⟩)
        · have hls₁ : v₁.LoanSpineAlong false (e :: P₂) :=
            Value.LoanSpineAlong.read_suffix P₁ (hRe ▸ hls) hr₁
          obtain ⟨m, hm, hr₂⟩ := (hRe ▸ hr : Read v (P₁ ++ e :: P₂) c).split
          cases Read.det hm hr₁
          have hwf₁ : ∀ Q S y, e :: P₂ = Q ++ S → Read v₁ Q y → y.toBC.WellFormed D Δ :=
            fun Q S y hQ hy => hwf (P₁ ++ Q) S y (by rw [hRe, hQ, List.append_assoc])
              (hr₁.append hy)
          have hout : Value.DrInvOutX_m431B D Δ Γ Α₂ v₁ u₂ (e :: P₂) c := by
            cases P₁ with
            | nil =>
                cases hcong
                cases Read.det hr₁ (.base rfl rfl)
                have hP : P = e :: P₂ := by simpa using hRe
                have := Value.drInvX_aux_m431B P IH k (by omega) hls hr hwf hs₂
                rwa [hP] at this
            | cons e₀ P₁' =>
                exact IH (e :: P₂) (by rw [hRe]; simp; omega) hls₁ hr₂ hwf₁ hs₂
          rw [hRe]
          exact Value.DrInvOutX_m431B.liftPeel hcong hr₁ hpe hout
      · exact .inr (.inr ⟨Q₁, Q₂, Α', ℓ, α₀, α, τ_p_0, τ_p, w, β, τ'_p, τ'_c, hQ, hrw, .seg hcong,
          hs, hodr⟩)

/-- **The loan-aware inversion along the extended lockstep** (round m431B; m301B's
    `Value.drInv_m301B` with the loan-Right layers of the target peeled at every stop:
    C4 (ii) of `reports/bc3-wC-m421.md`). -/
theorem Value.drInvX_m431B {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} :
    ∀ (n : Nat) (P : PathElems), P.length < n → ∀ {v c : Value} {Α : BC.LftSet} {τ : BC.Ty},
      v.LoanSpineAlong false P → Read v P c →
      (∀ Q S y, P = Q ++ S → Read v Q y → y.toBC.WellFormed D Δ) →
      BC.SubtypeTF D Δ Γ Α v.toBC τ → Value.DrInvOutX_m431B D Δ Γ Α v τ P c
  | 0, _, hn => absurd hn (Nat.not_lt_zero _)
  | n + 1, P, hn => fun hls hr hwf h =>
      Value.drInvX_aux_m431B P (fun P' hlt => Value.drInvX_m431B n P' (by omega)) _
        (Nat.lt_succ_self _) hls hr hwf h

/-- Proof-only (round m431B, R-XF): **the crossing fact inside an activated content**: every
    mutable borrow read at a strict prefix of `R` in the content `c` (of the activated node at
    `⟨p, P₁⟩`), with a hidden unprotected initial lifetime, outside a fold hiding its chain, and
    read with its new content `u₀'` in the rewritten content `c'`, keeps every typing of its
    content at its promise in every context above `Γ^Ω`. It generalizes
    `Env.ArbContentCF_m423B` (no such crossing at all). -/
def Env.ArbContentXF_m431B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (p : Nat)
    (P₁ : PathElems) (c c' : Value) (R : PathElems) : Prop :=
  ∀ (R' S : PathElems) (ℓ : LoanId) (β₀ : Lifetime) (β' : Option Lifetime) (σ_0 σ : BC.Ty)
    (u₀ u₀' : Value), R = R' ++ S → S ≠ [] → Read c R' (.mutBorrow ℓ β₀ β' σ_0 σ u₀) →
    Read c' R' (.mutBorrow ℓ β₀ β' σ_0 σ u₀') →
    ((β₀ ∈ Ω.hidden ∧ β₀ ∉ Env.prot Γ Ω ∧
        ¬ Ω.InsideFoldedHidingChain ⟨p, P₁ ++ .loan :: R'⟩ β₀) ∨
      (∃ a, β' = some a ∧ a ∈ Ω.hidden ∧ a ∉ Env.prot Γ Ω ∧
        ¬ Ω.InsideFoldedHidingChain ⟨p, P₁ ++ .loan :: R'⟩ a)) →
    ∀ G : BC.LftCtx, BC.Ctx.Le (Env.hctx Γ Ω) G → HasType D Δ G ∅ u₀ σ → HasType D Δ G ∅ u₀' σ

/-- The content-level condition of round m423B gives the crossing fact (vacuously). -/
theorem Env.ArbContentXF_m431B.of_cf {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {p : Nat}
    {P₁ : PathElems} {c c' : Value} {R : PathElems} (h : Env.ArbContentCF_m423B Γ Ω p P₁ c R) :
    Env.ArbContentXF_m431B D Δ Γ Ω p P₁ c c' R := by
  intro R' S ℓ β₀ β' σ_0 σ u₀ _ hR hS hr _ hdisj
  have hc := h R' S ℓ β₀ β' σ_0 σ u₀ hR hS hr
  rcases hdisj with ⟨hh, hp, hch⟩ | ⟨a, rfl, hh, hp, hch⟩
  · exact absurd (hc.1 hh hp) hch
  · exact absurd (hc.2 a rfl hh hp) hch

/-- **The crossing fact of a wrap in an activated content, from the content-level one** (round
    m431B; `Env.CrossFactW_m419I.of_arb_m423B` with `Env.ArbContentXF_m431B` in place of
    `Env.ArbContentCF_m423B`): a crossed borrow above the activated node keeps its content's BC
    view; one inside `c` has the content-level crossing fact. -/
theorem Env.CrossFactW_m419I.of_arbX_m431B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {p : Nat} {x : String} {root out : Value} {P₁ R : PathElems} {a : Option Lifetime}
    {τ_p₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {c c' : Value}
    (hget : Ω.bindings[p]? = some (.named x, root))
    (hrK : Read root P₁ (.activatedResBorrow a τ_p₁ β τ_f c))
    (hxf : Env.ArbContentXF_m431B D Δ Γ Ω p P₁ c c' R)
    (hwK : Write root P₁ ((Value.activatedResBorrow a τ_p₁ β τ_f c).actSet c') out) :
    Env.CrossFactW_m419I D Δ Γ Ω (Ω.update p out) ⟨p, P₁ ++ .loan :: R⟩ := by
  have hl : Ω.lookup p = some root := by simp [Env.lookup, hget]
  have hlo : (Ω.update p out).lookup p = some out := Env.lookup_update_self hl
  intro q S ℓ β₀ β' σ_0 σ u₀ u₀' hπ hS hr hr' hdisj G hG ht
  obtain ⟨qp, qs⟩ := q
  have hqp : p = qp := congrArg Path.pos hπ
  have hqs : P₁ ++ .loan :: R = qs ++ S := congrArg Path.projs hπ
  subst hqp
  have hrq : Read root qs (.mutBorrow ℓ β₀ β' σ_0 σ u₀) := by
    obtain ⟨hl', hrd⟩ := hr
    rw [hl] at hl'
    cases hl'
    exact hrd
  have hrq' : Read out qs (.mutBorrow ℓ β₀ β' σ_0 σ u₀') := by
    obtain ⟨hl', hrd⟩ := hr'
    rw [hlo] at hl'
    cases hl'
    exact hrd
  have hnotK : qs ≠ P₁ := by
    rintro rfl
    cases Read.det hrq hrK
  rcases List.append_eq_append_iff.mp hqs.symm with ⟨a', hP₁, -⟩ | ⟨c'', hqs', hc'⟩
  · /- above the activated node: its content's BC view is unchanged -/
    cases a' with
    | nil => exact absurd (by simpa using hP₁.symm) hnotK
    | cons e a'' =>
        subst hP₁
        obtain ⟨m, hm, hmr⟩ := hrK.split
        cases Read.det hm hrq
        obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hmr
        have he : e = .deref := by
          cases e with
          | deref => rfl
          | _ => simp [Value.childAt] at hc₁
        subst he
        simp only [Value.childAt, Option.some.injEq] at hc₁
        subst hc₁
        have hwK' : Write root ((qs ++ [.deref]) ++ a'')
            ((Value.activatedResBorrow a τ_p₁ β τ_f c).actSet c') out := by simpa using hwK
        obtain ⟨v₁, v₁', hrv, hwv, hwo⟩ := Write.split hwK'
        have hv₁ : v₁ = u₀ := Read.det hrv
          (hrq.append (Read.cons_iff.mpr ⟨u₀, rfl, .base rfl rfl⟩))
        subst hv₁
        have hv₁' : v₁' = u₀' := Read.det hwo.readback
          (hrq'.append (Read.cons_iff.mpr ⟨u₀', rfl, .base rfl rfl⟩))
        subst hv₁'
        have hto : (v₁'.toBC) = v₁.toBC :=
          Write.toBC_congr hwv hr₁ (Value.actStored_toBC rfl c')
        unfold HasType at ht ⊢
        rw [hto]
        exact ht
  · /- inside the activated content, strictly above `R`: the content-level crossing fact -/
    cases c'' with
    | nil => exact absurd (by simpa using hqs') hnotK
    | cons e R' =>
        simp only [List.cons_append, List.cons.injEq] at hc'
        obtain ⟨rfl, hRR⟩ := hc'
        subst hqs'
        obtain ⟨m, hm, hmr⟩ := hrq.split
        cases Read.det hm hrK
        obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hmr
        simp only [Value.childAt, Option.some.injEq] at hc₁
        subst hc₁
        have hrK' : Read out P₁ (.activatedResBorrow a τ_p₁ β τ_f c') := hwK.readback
        obtain ⟨m', hm', hmr'⟩ := hrq'.split
        cases Read.det hm' hrK'
        obtain ⟨c₂, hc₂, hr₂⟩ := Read.cons_iff.mp hmr'
        simp only [Value.childAt, Option.some.injEq] at hc₂
        subst hc₂
        exact hxf R' S ℓ β₀ β' σ_0 σ u₀ u₀' hRR hS hr₁ hr₂ hdisj G hG ht

/-- **R-XF: the content-level crossing fact from the lockstep and DEAD-GOOD** (round m431B;
    m419I cp. 4, corrected by m421C C5–C6 and m422I cp. 3–4). The content `c` of the activated
    node `ARB(a, τ_p₁, β, τ_f, c)` at `⟨p, P₁⟩` is typed in lockstep along `R` (the extended lockstep `Value.LockX_m431B`: loan-Right layers
    peeled) against a root
    target `τ` (in practice the activated node's stored typing `&β mut (τ_f | τ_p₁)`) which is
    dead-good in `Γ^Ω` and names no hidden lifetime, from a hidden-free index; the node at `R` is
    replaced by `nd` whose view is below the lockstep's image. Then every hidden-unprotected
    borrow crossed above `R` keeps (R) after the rewrite: it is passed by the congruence at a node
    `&γ mut (p | c'')` with `p ≤ σ`; `γ` is below its view, hence DEAD (the anchor lemma
    `Env.anchorDead_m431B`: `γ` is not hidden); DEAD-GOOD gives the dead clause `c'' ≤ p`; the
    rewritten content is below `c''` at the filtered index, which is EMPTY (IDX,
    `Env.filterLe_empty_m431B`). -/
theorem Env.ArbContentXF_m431B.of_lockstep {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hup : Env.UpWf Γ Ω)
    {p : Nat} {x : String}
    {root : Value} {P₁ : PathElems} {a : Option Lifetime} {τ_p₁ : BC.Ty} {β : Option Lifetime}
    {τ_f : BC.Ty} {c : Value} (hget : Ω.bindings[p]? = some (.named x, root))
    (hrK : Read root P₁ (.activatedResBorrow a τ_p₁ β τ_f c)) {Α Α' : BC.LftSet} {τ u : BC.Ty}
    {R : PathElems}
    (hcong : Value.LockX_m431B D Δ.toBC (Env.hctx Γ Ω) Α c τ R Α' u)
    (hg : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω) τ)
    (hτ : ∀ g ∈ τ.lifetimes, g ∉ Ω.hidden ∧ ∀ c ∈ Ω.upConstraints, ¬ BC.LftLe Γ (some c.longer) (some g))
    (hΑ : Env.HidFreeIdx_m431B Γ Ω Α) {nd c' : Value}
    (hw : Write c R nd c') (hs : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' nd.toBC u) :
    Env.ArbContentXF_m431B D Δ Γ Ω p P₁ c c' R := by
  have hl : Ω.lookup p = some root := by simp [Env.lookup, hget]
  intro R' S ℓ β₀ β' σ_0 σ u₀ u₀' hR hS hr hr' hdisj G hG _
  subst hR
  have hlsS : (Value.mutBorrow ℓ β₀ β' σ_0 σ u₀).LoanSpineAlong false S :=
    Value.LoanSpineAlong.read_suffix R' (hcong.loanSpine false) hr
  cases S with
  | nil => exact absurd rfl hS
  | cons e S' =>
      have he : e = .deref := by
        cases e with
        | deref => rfl
        | _ => simp [Value.LoanSpineAlong] at hlsS
      subst he
      obtain ⟨Α₁, u₁, Α₂, γ, p', c'', hL, hpe, hge, hp', hin⟩ := hcong.crossMB R' S' rfl hr
      obtain ⟨m, m', hrm, hwm, hwc⟩ := Write.split hw
      cases Read.det hrm hr
      obtain ⟨ch, ch', hch, hwch, hwe⟩ := Write.cons_split_m301B hwm
      simp only [Value.childAt, Option.some.injEq] at hch
      subst hch
      cases Write.det hwe (.derefMutBorrow rfl rfl rfl (.base rfl rfl))
      have hrc' := hwc.readback
      cases Read.det hrc' hr'
      have hreb := hin.rebuild hwch hs
      have hu₁ : ∀ g ∈ u₁.lifetimes, g ∉ Ω.hidden ∧ ∀ c ∈ Ω.upConstraints, ¬ BC.LftLe Γ (some c.longer) (some g) :=
        fun g hg' => hτ g (hL.target_lifetimes hg')
      have hΑ₂ := hpe.hidFree (hL.hidFree hhw.2.1 hup hΑ hτ) hu₁
      have hEX : EnvRead Ω ⟨p, P₁ ++ .loan :: R'⟩ (.mutBorrow ℓ β₀ β' σ_0 σ u₀) :=
        .base hl (hrK.append (Read.cons_iff.mpr ⟨c, rfl, hr⟩))
      have hv : Env.ViewUnprot_m431B Γ Ω β' := by
        rcases hdisj with ⟨hh, hp, -⟩ | ⟨a', rfl, hh, hp, -⟩
        · exact Env.viewUnprot_m431B hwf hhw hEX hh hp
        · exact .inr ⟨a', rfl, hh, hp⟩
      rw [Env.filterLe_empty_m431B hhw.2.1 hup hΑ₂ hv] at hreb
      have hγ : ∀ g, γ = some g → g ∉ Ω.hidden := by
        rintro g rfl
        exact (hu₁ g (hpe.lifetimes_sub (by
          simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]))).1
      have hd := Env.anchorDead_m431B hhw.2.1 hv hge hγ
      have hcl := hL.deadClause hpe hg hd
      exact crossFact_deadGood_m431B hp' hcl hreb G hG

/-- **Inversion of a trans-free typing between mutable-borrow types**, keeping the Dead-Right
    premises (`SubtypeTF.mutBorrow_inv'` with the compatibility of the source and the target). -/
theorem BC.SubtypeTF.mutBorrow_inv_m431B {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {α β : Option Lifetime} {τ_p τ_c P C : BC.Ty}
    (h : BC.SubtypeTF D Δ Γ Α (.mutBorrow α τ_p τ_c) (.mutBorrow β P C)) :
    (BC.LftGe Γ α β ∧ BC.Subtype D Δ Γ (BC.LftSet.filterLe Γ α Α) τ_c C ∧
      BC.Subtype D Δ Γ ∅ P τ_p) ∨
      (BC.LftDead Γ β ∧ BC.Forgettable D Δ Γ Α false (.mutBorrow α τ_p τ_c) ∧
        BC.Compat D (.mutBorrow α τ_p τ_c) (.mutBorrow β P C)) := by
  cases h with
  | refl he =>
      simp only [BC.Ty.mutBorrow.injEq] at he
      obtain ⟨hαβ, rfl, rfl⟩ := he
      have hαβ' := congrArg BC.LftVar.toFree? hαβ
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at hαβ'
      subst hαβ'
      exact .inl ⟨.reflOld rfl, .reflOld rfl, .reflOld rfl⟩
  | mutBorrow h0 h1 hge hp hc _ =>
      simp only [BC.Ty.mutBorrow.injEq] at h0 h1
      obtain ⟨hα, rfl, rfl⟩ := h0
      obtain ⟨hβ, rfl, rfl⟩ := h1
      have hα' := congrArg BC.LftVar.toFree? hα
      have hβ' := congrArg BC.LftVar.toFree? hβ
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at hα' hβ'
      subst hα' hβ'
      exact .inl ⟨hge, hc.toSubtype, hp.toSubtype⟩
  | mutBorrowDeadRight h1 hdead hf _ hcomp =>
      simp only [BC.Ty.mutBorrow.injEq] at h1
      obtain ⟨hβ, rfl, rfl⟩ := h1
      have hβ' := congrArg BC.LftVar.toFree? hβ
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at hβ'
      subst hβ'
      exact .inr ⟨hdead, hf, hcomp⟩
  | _ => simp only [reduceCtorEq] at *

/-- **An AWc step at a node reached by the loan-aware lockstep, with the content-level crossing
    fact** (round m431B; `Env.ExitWrapDRStepActC_m419I.of_arbLeaf` along the extended lockstep
    `Value.LockX_m431B`, with
    `Env.ArbContentXF_m431B` — for every rewrite whose view is below the lockstep's image — in
    place of `Env.ArbContentCF_m423B`). -/
theorem Env.ExitWrapDRStepActC_m419I.of_arbLeafX_m431B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {a : Option Lifetime} {τ_p₁ : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {c : Value} {R : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {Α' : BC.LftSet} {u : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResBorrow a τ_p₁ β τ_f c))
    (hcong : Value.LockX_m431B D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c (.mutBorrow β τ_f τ_p₁) R Α' u)
    (hrM : Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hleaf : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC u)
    (hok : Value.ArbLeafOk_m346B D Δ.toBC (Env.hctx Γ Ω) Α'
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) u)
    (hxf : ∀ nd c', Write c R nd c' → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' nd.toBC u →
      Env.ArbContentXF_m431B D Δ Γ Ω i Q c c' R) :
    ∃ out, Env.PostWalkStepAWc_m419I D Δ Γ Ω (Ω.update i out) := by
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfK₀ := hwfK
  obtain ⟨hbw, hwfc, -⟩ := hwfK₀
  have hcwf : c.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) := by
    simpa only [Value.alphaAt] using hwfc
  have hcP : c.LoanSpineAlong false R := hcong.loanSpine false
  obtain ⟨hpf, hwp, hwf', -, hβc⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hbw
  have hwT : (BC.Ty.mutBorrow β τ_f τ_p₁).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hpf.symm, hwf', hwp, hβc⟩
  have halK : (Value.activatedResBorrow a τ_p₁ β τ_f c).AllValidLifetimes (Env.hctx Γ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrK
  obtain ⟨-, hβv, -, hpv, hfv⟩ := halK
  have hvT : (BC.Ty.mutBorrow β τ_f τ_p₁).ValidLifetimes (Env.hctx Γ Ω) :=
    BC.Ty.ValidLifetimes_mutBorrow.mpr
      ⟨by simpa only [BC.LftVar.monadLift_eq_ofOpt] using BC.LftValidV_ofOpt.mpr hβv, hfv, hpv⟩
  rcases hok with ⟨τ_b, rfl⟩ | ⟨β', τ'_p, τ'_c, rfl, hd, hfB, hcomp⟩
  · /- a `⊥` image: the wrap's image is `&∅ mut (⊥τ_p | ⊥τ_p)` -/
    simp only [Value.toBC] at hleaf
    obtain ⟨hfB, hcb, hwb⟩ := BC.SubtypeTF.mutBorrow_bot_inv_m346B hleaf
    have hMwf := Value.WellFormed.read_at_spine hrM hcwf (Value.LoanSpineAlong.foldedSpine R hcP)
    obtain ⟨-, hcw, -, -, hwτ⟩ := hMwf
    have hcpb : BC.Compat D τ_p (.bot τ_p) := .symm (.bot rfl .refl)
    have hcomp' : BC.Compat D (.mutBorrow α τ_p w.toBC)
        (.mutBorrow (none : Option Lifetime) (.bot τ_p) (.bot τ_p)) :=
      .mutBorrow (α := α) (β := none) rfl rfl hcpb (.symm (.bot rfl (.symm hcw)))
    have hcomp : BC.Compat D (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC
        (.mutBorrow (none : Option Lifetime) (.bot τ_p) (.bot τ_p)) := by
      simpa only [Value.toBC] using hcomp'
    have hwTb : (BC.Ty.mutBorrow none (.bot τ_p) (.bot τ_p)).WellFormed D Δ.toBC :=
      BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨.refl, .bot rfl hwτ, .bot rfl hwτ,
        by simp [BC.LftVar.ClosedIn]⟩
    have hvTb : (BC.Ty.mutBorrow none (.bot τ_p) (.bot τ_p)).ValidLifetimes (Env.hctx Γ Ω) := by
      simp [BC.Ty.ValidLifetimes, BC.Ty.allLifetimes, BC.LftValid, BC.LftVar.toFree?]
    have hlf : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'
        (Value.deadMutBorrow none (.bot τ_p) (.bot τ_p) (.bot τ_p) (.bot τ_p)
          (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).toBC (.bot τ_b) := by
      simp only [Value.toBC]
      exact .bot rfl rfl (.mutBorrow (β := none) rfl .refl (.bot rfl)) (.trans hcb hcomp') hwb
    have hre : ∀ c', Write c R
        (.deadMutBorrow none (.bot τ_p) (.bot τ_p) (.bot τ_p) (.bot τ_p)
          (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) c' →
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC
          (.mutBorrow β τ_f τ_p₁) := fun c' hw => (hcong.rebuild hw hlf).toSubtype
    exact Env.ExitWrapDRStepActC_m419I.of_nodeCur hwf hhw hget hcur hQ hrK ⟨_, _, _, _, _, rfl⟩ rfl rfl hwfK hcwf hcP
      hrM (by simpa only [Value.toBC] using hfB) (.emptyDead rfl) hcomp hwTb hvTb hre
      fun c' out hw hwo => Env.CrossFactW_m419I.of_arbX_m431B hget hrK (hxf _ c' hw hlf) hwo
  · /- a Dead-Right image: the wrap's image is the target node -/
    have hwu := hcong.wellFormed hwf.declsWf hwT
    have hvu := hcong.allValid hvT
    have hlf : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'
        (Value.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c
          (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).toBC (.mutBorrow β' τ'_p τ'_c) :=
      .refl (by simp [Value.toBC])
    have hre : ∀ c', Write c R
        (.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) c' →
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC
          (.mutBorrow β τ_f τ_p₁) := fun c' hw => (hcong.rebuild hw hlf).toSubtype
    exact Env.ExitWrapDRStepActC_m419I.of_nodeCur hwf hhw hget hcur hQ hrK ⟨_, _, _, _, _, rfl⟩ rfl rfl hwfK hcwf hcP
      hrM hfB hd hcomp hwu hvu hre
      fun c' out hw hwo => Env.CrossFactW_m419I.of_arbX_m431B hget hrK (hxf _ c' hw hlf) hwo

/-- Proof-only (round m431B): **the extended lockstep of the stored typing along the whole content
    path to the subject `n` is stuck** (after R-XF and the loan-Right peels): it reaches `n` with
    a maximally peeled image that is neither a `⊥` / Dead-Right leaf nor a mutable-borrow type (in
    practice a Subtype-MutableLoan-RightForget layer); or it stops at a strict prefix, the image
    maximally peeled, at a node that is not a mutable borrow with a `⊥` / Dead-Right image. -/
def Value.ArbStuckX_m431B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (Α : BC.LftSet)
    (c : Value) (τ : BC.Ty) (R : PathElems) (n : Value) : Prop :=
  (∃ (Α' : BC.LftSet) (u : BC.Ty), Value.LockX_m431B D Δ Γ Α c τ R Α' u ∧
    BC.SubtypeTF D Δ Γ Α' n.toBC u ∧ BC.Ty.NoPeel_m431B D Δ Γ Α' n.toBC u ∧
    ¬ Value.ArbLeafOk_m346B D Δ Γ Α' n u ∧
    ¬ ∃ (γ : Option Lifetime) (P C : BC.Ty), u = .mutBorrow γ P C) ∨
  ∃ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (Α' : BC.LftSet) (v₁ : Value) (τ₁ : BC.Ty),
    R = P₁ ++ e :: P₂ ∧ Value.LockX_m431B D Δ Γ Α c τ P₁ Α' τ₁ ∧ Read c P₁ v₁ ∧
    BC.SubtypeTF D Δ Γ Α' v₁.toBC τ₁ ∧ BC.Ty.NoPeel_m431B D Δ Γ Α' v₁.toBC τ₁ ∧
    (¬ Value.DrHead_m301B v₁ e τ₁ ∨ BC.SubtypeTF.LoanEscape_m301B D Δ Γ Α' v₁.toBC τ₁) ∧
    ¬ (∃ (y₀ : Value) (u₂ : BC.Ty), v₁.childAt e = some y₀ ∧
      Value.JointR_m434B D Δ Γ Α' v₁ τ₁ e u₂ ∧ BC.SubtypeTF D Δ Γ Α' y₀.toBC u₂) ∧
    ¬ ((∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
        v₁ = .mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ Value.ArbLeafOk_m346B D Δ Γ Α' v₁ τ₁)

/-- Proof-only (round m431B, R-XF): **what is left of a failing current-frame ARB-direct subject
    `M` when no AWc step is found**: the activated reserved borrow `ARB(a, τ_p₁, β, τ_f, c)` of
    the subject's path and one of
    * (CR) the binding is not an endable entry root of the End (call-return End only, no
      DEAD-GOOD: `Env.EntryEndableRoot_m409B`); round m491A (P7, `reports/bc3-wA-m491.md`): and no
      dead-good node lies at a visible prefix of the ARB's path (`Env.TrigGVis_m471B … root P₁`, a
      local DEAD-GOOD root, `Env.TrigGVis_m471B.arbStored_m491A`);
    * (HDR) the stored typing `&β mut (τ_f | τ_p₁)` names a hidden lifetime (BC-invisible ARBs
      only: m422I's HDR-H family, crates HG / HG2 / HG-F / HG-N, which have a RAISE-DR step);
    * (IDX) the index at the ARB names a hidden lifetime (BC-invisible ARBs only: IDX-H);
    * (STUCK) the extended lockstep (loan-Right layers peeled) of the stored typing along the
      whole content path to `M` is stuck (`Value.ArbStuckX_m431B`: a non-peelable loan image at
      `M` — Subtype-MutableLoan-RightForget —, or a stop above `M`). -/
def Env.ArbCurResidueX_m431B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω₀ Ω : Env) (π_b : Path) : Prop :=
  ∃ (x : String) (root : Value) (P₁ P₂ : PathElems) (a : Option Lifetime) (τ_p₁ : BC.Ty)
    (β : Option Lifetime) (τ_f : BC.Ty) (c : Value),
    Ω.bindings[π_b.pos]? = some (.named x, root) ∧ π_b.projs = P₁ ++ .loan :: P₂ ∧
    root.RevealableAlong P₁ ∧ Read root P₁ (.activatedResBorrow a τ_p₁ β τ_f c) ∧
    c.VisibleAlong P₂ ∧
    ((¬ Env.EntryEndableRoot_m409B D Δ Γ Alpha Ω₀ x ∧
        ¬ Env.TrigGVis_m471B D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω) root P₁) ∨
      (¬ ∀ g ∈ (BC.Ty.mutBorrow β τ_f τ_p₁).lifetimes, g ∉ Ω.hidden ∧
          ∀ c ∈ Ω.upConstraints, ¬ BC.LftLe (Γ.endLifetimes Alpha) (some c.longer) (some g)) ∨
      ¬ Env.HidFreeIdx_m431B (Γ.endLifetimes Alpha) Ω (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω) ∅ root P₁) ∨
      ∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
        Read c P₂ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        Value.ArbStuckX_m431B D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω)
          (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω) ∅ root P₁) c
          (.mutBorrow β τ_f τ_p₁) P₂ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))

/-- **DEAD-GOOD at an activated node's stored typing** (round m431B): at a current-frame binding
    named by an endable entry root, the stored typing `&β mut (τ_f | τ_p₁)` of an activated
    reserved borrow read along a revealable path is dead-good in `Γ^Ω` (the root's view is,
    `Env.DeadGoodW_m403I.root_m409B`; the descent `Value.deadGood_pinAlong_m256A` enters folds and
    activated contents; the stored typing is a path step of the activated node's view). -/
theorem Env.DeadGoodW_m403I.arbStored_m431B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω₀ Ω : Env} (hdg : Env.DeadGoodW_m403I D Δ Γ Alpha Ω₀ Ω)
    (hwfL : Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω)
    (hhw : Env.HiddenWf (Γ.endLifetimes Alpha) Ω) {p : Nat} {x : String} {root : Value}
    (hget : Ω.bindings[p]? = some (.named x, root)) (hlt : p < Ω.curFrame.bindings.length)
    (hE : Env.EntryEndableRoot_m409B D Δ Γ Alpha Ω₀ x) {P₁ : PathElems}
    (hrev : root.RevealableAlong P₁) {a : Option Lifetime} {τ_p₁ : BC.Ty} {β : Option Lifetime}
    {τ_f : BC.Ty} {c : Value} (hrK : Read root P₁ (.activatedResBorrow a τ_p₁ β τ_f c)) :
    BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω)
      (.mutBorrow β τ_f τ_p₁) := by
  have hD : D.WellFormed := hwfL.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup p = some root := by simp [Env.lookup, hget]
  have hgr := hdg.root_m409B hwfL hhw hget hlt hE
  have hpa := Value.FoldedSpineAlong.pinAlong P₁ (Value.RevealableAlong.foldedSpine_m140D P₁ hrev)
  have hg := Value.deadGood_pinAlong_m256A hD hpa hrK (hwfL.bindingsWf _ hmem)
    (hhw.2.2.2 _ _ hmem) (Env.hiddenLive_of_lookup_hctx hl _) hgr
  simp only [Value.toBC] at hg
  exact hg.along (.resBorrow .nil)

/-- **DEAD-GOOD at an activated node's stored typing from G_vis** (round m491A, P7 of
    `reports/bc3-wI-m478.md`): `Env.DeadGoodW_m403I.arbStored_m431B` with a dead-good node at a VISIBLE
    prefix of the activated node's revealable path (`Env.TrigGVis_m471B`, the trigger cover's local
    DEAD-GOOD root; an endable entry root gives it at the empty prefix) in place of the root. -/
theorem Env.TrigGVis_m471B.arbStored_m491A {Δ : TyVarCtx} (hD : D.WellFormed) {Θ : BC.LftCtx}
    {root : Value} {Α : BC.LftSet} {ad : Bool} {P₁ : PathElems}
    (hg : Env.TrigGVis_m471B D Δ Θ root P₁) (hrev : root.RevealableAlong P₁)
    {a : Option Lifetime} {τ_p₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {c : Value}
    (hrK : Read root P₁ (.activatedResBorrow a τ_p₁ β τ_f c))
    (hwf : root.WellFormed D Δ Θ Α ad) (hah : root.AnchorsHidden) (hhl : root.HiddenLive Θ) :
    BC.Ty.DeadGood_m256A D Δ.toBC Θ (.mutBorrow β τ_f τ_p₁) := by
  obtain ⟨Qv, R₀, nv, rfl, hv, hrn, hgn⟩ := hg
  have hQ := Value.RevealableAlong.foldedSpine_m140D (Qv ++ R₀) hrev
  obtain ⟨m, hm, hmK⟩ := hrK.split
  obtain rfl := Read.det hm hrn
  obtain ⟨hQv, hR₀⟩ := (Value.FoldedSpineAlong.append_iff_tuD hrn).mp hQ
  have hwfn := Value.WellFormed.read_at_spine hrn hwf hQv
  have hgK := Value.deadGood_pinAlong_m256A hD (Value.FoldedSpineAlong.pinAlong R₀ hR₀) hmK hwfn
    (hah.read_visible hv hrn) (fun η hη => hhl η (hrn.hidden_subset η hη)) hgn
  simp only [Value.toBC] at hgK
  exact hgK.along (.resBorrow .nil)

/-- **R-XF at a failing current-frame ARB-direct subject: an AWc step exists or the narrowed
    residue holds** (round m431B; m419I's R-XF, m421C's C5–C6, m422I cp. 3–4; replaces round
    m346B's `Env.SimInvariantCore.arbCurStep_m346B` at the row). The loan-aware inversion
    (`Value.drInvX_m431B`: m301B's `Value.drInv_m301B` with the loan-Right layers peeled) of
    the activated node's stored typing runs along the WHOLE content path to `M` (not only to the outermost hidden-unprotected crossing): a crossed borrow related only
    by Dead-Right, a stop at a mutable borrow with a `⊥` / Dead-Right image, or `M` with such an
    image is wrapped, the crossing facts of the hidden-unprotected borrows crossed above it
    following from DEAD-GOOD (`Env.ArbContentXF_m431B.of_lockstep`); `M` with a mutable-borrow
    image related by congruence sits at a DEAD node (anchor lemma) with a dead clause, so DG-3
    turns it into (R) — refuted by `hnt` — the index being empty (IDX). Left: CR, HDR, IDX
    (BC-invisible activated borrows) and the stuck lockstep. -/
theorem Env.SimInvariantCore.arbCurStepX_m431B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω₀ Ω : Env}
    (hinv : Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) Ω)
    (hdg : Env.DeadGoodW_m403I D Δ Γ Alpha Ω₀ Ω) {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot (Γ.endLifetimes Alpha) Ω)
    (hcur : π_b.pos < Ω.curFrame.bindings.length) (harb : Ω.ArbDirectPath_m140D π_b)
    (hnt : ¬ HasType D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω) ∅ w τ_p) :
    (∃ Ω', Env.PostWalkStepAWc_m419I D Δ (Γ.endLifetimes Alpha) Ω Ω') ∨
      Env.ArbCurResidueX_m431B D Δ Γ Alpha Ω₀ Ω π_b := by
  classical
  set Γ' := Γ.endLifetimes Alpha with hΓ'
  have hwf : Env.WellFormedAndLive D Δ Γ' Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ' Ω := hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨x, root, P₁, P₂, a, τ_p₁, β, τ_f, c, hb, hπ, hrev, hrK, hvis⟩ := harb
  obtain ⟨pos, projs⟩ := π_b
  simp only at hπ hb hcur
  subst hπ
  have hl : Ω.lookup pos = some root := by simp [Env.lookup, hb]
  have hrr : Read root (P₁ ++ .loan :: P₂) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    obtain ⟨hl', hrd⟩ := hr
    rw [hl] at hl'
    cases hl'
    exact hrd
  obtain ⟨m, hm, hmr⟩ := hrr.split
  cases Read.det hm hrK
  obtain ⟨c₁, hc₁, hrM⟩ := Read.cons_iff.mp hmr
  simp only [Value.childAt, Option.some.injEq] at hc₁
  subst hc₁
  have hres : ∀ (h : (¬ Env.EntryEndableRoot_m409B D Δ Γ Alpha Ω₀ x ∧
        ¬ Env.TrigGVis_m471B D Δ (Env.hctx Γ' Ω) root P₁) ∨
      (¬ ∀ g ∈ (BC.Ty.mutBorrow β τ_f τ_p₁).lifetimes, g ∉ Ω.hidden ∧
          ∀ c ∈ Ω.upConstraints, ¬ BC.LftLe Γ' (some c.longer) (some g)) ∨
      ¬ Env.HidFreeIdx_m431B Γ' Ω (Value.alphaAt (Env.hctx Γ' Ω) ∅ root P₁) ∨
      Value.ArbStuckX_m431B D Δ.toBC (Env.hctx Γ' Ω)
          (Value.alphaAt (Env.hctx Γ' Ω) ∅ root P₁) c
          (.mutBorrow β τ_f τ_p₁) P₂ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)),
      (∃ Ω', Env.PostWalkStepAWc_m419I D Δ Γ' Ω Ω') ∨
        Env.ArbCurResidueX_m431B D Δ Γ Alpha Ω₀ Ω ⟨pos, P₁ ++ .loan :: P₂⟩ := by
    intro h
    refine .inr ⟨x, root, P₁, P₂, a, τ_p₁, β, τ_f, c, hb, rfl, hrev, hrK, hvis, ?_⟩
    rcases h with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr ⟨ℓ, α₀, α, τ_p_0, τ_p, w, hrM, h⟩))
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  /- round m491A (P7): a G_vis node above the ARB is a local DEAD-GOOD root (an endable entry root
     is one, at the empty prefix) -/
  by_cases hgv : Env.TrigGVis_m471B D Δ (Env.hctx Γ' Ω) root P₁
  swap
  · exact hres (.inl ⟨fun hE => hgv (.of_root_m491A (hdg.root_m409B hwf hhw hb hcur hE) P₁), hgv⟩)
  by_cases hτ : ∀ g ∈ (BC.Ty.mutBorrow β τ_f τ_p₁).lifetimes, g ∉ Ω.hidden ∧
      ∀ c ∈ Ω.upConstraints, ¬ BC.LftLe Γ' (some c.longer) (some g)
  swap
  · exact hres (.inr (.inl hτ))
  by_cases hΑ : Env.HidFreeIdx_m431B Γ' Ω (Value.alphaAt (Env.hctx Γ' Ω) ∅ root P₁)
  swap
  · exact hres (.inr (.inr (.inl hΑ)))
  have hup : Env.UpWf Γ' Ω := hinv.upWf
  have hg := hgv.arbStored_m491A hD hrev hrK (hwf.bindingsWf _ hmem) (hhw.2.2.2 _ _ hmem)
    (Env.hiddenLive_of_lookup_hctx hl _)
  have hQ := Value.RevealableAlong.foldedSpine_m140D P₁ hrev
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  obtain ⟨-, hwfc, hty⟩ := hwfK
  have hcwf : c.WellFormed D Δ (Env.hctx Γ' Ω) (Value.alphaAt (Env.hctx Γ' Ω) ∅ root P₁) := by
    simpa only [Value.alphaAt] using hwfc
  have hwfcB : c.toBC.WellFormed D Δ.toBC := (hwfc.weak hD).toBCWF
  have hsub : BC.SubtypeTF D Δ.toBC (Env.hctx Γ' Ω) (Value.alphaAt (Env.hctx Γ' Ω) ∅ root P₁)
      c.toBC (.mutBorrow β τ_f τ_p₁) :=
    BC.Subtype.toTransFree hD hwfcB hty
  have hxf : ∀ {R : PathElems} {Α' : BC.LftSet} {u : BC.Ty},
      Value.LockX_m431B D Δ.toBC (Env.hctx Γ' Ω) (Value.alphaAt (Env.hctx Γ' Ω) ∅ root P₁) c
        (.mutBorrow β τ_f τ_p₁) R Α' u →
      ∀ nd c', Write c R nd c' → BC.SubtypeTF D Δ.toBC (Env.hctx Γ' Ω) Α' nd.toBC u →
        Env.ArbContentXF_m431B D Δ Γ' Ω pos P₁ c c' R :=
    fun hcong _ _ hw hs => Env.ArbContentXF_m431B.of_lockstep hwf hhw hup hb hrK hcong hg hτ hΑ hw hs
  have hR : c.LoanSpineAlong false P₂ := Value.VisibleAlong.loanSpine P₂ hvis
  have hwfF : ∀ Q S y, P₂ = Q ++ S → Read c Q y → y.toBC.WellFormed D Δ.toBC := by
    intro Q S y hQS hy
    have hvQ : c.VisibleAlong Q := ((Read.visibleAlong_append hy S).mp (hQS ▸ hvis)).1
    have hyw := Value.WellFormed.read_at_spine hy hcwf
      (Value.LoanSpineAlong.foldedSpine Q (Value.VisibleAlong.loanSpine Q hvQ))
    exact (hyw.weak hD).toBCWF
  rcases Value.drInvX_m431B (P₂.length + 1) P₂ (Nat.lt_succ_self _) hR hrM hwfF hsub with
      ⟨Α', u, hcong, hleaf, hnp⟩ |
      ⟨P₁', e, P₂', Α', v₁, τ₁, hRe, hcong, hr₁, hs₁, hnp, hst, hnj⟩ |
      ⟨Q₁, Q₂, Α', ℓ', α₀', α', τ_p_0', τ_p', w', β', τ'_p, τ'_c, hRe, hrC, hcong, hnode,
        hodr⟩
  · /- the lockstep reaches `M` -/
    by_cases hok : Value.ArbLeafOk_m346B D Δ.toBC (Env.hctx Γ' Ω) Α'
        (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) u
    · obtain ⟨out, h⟩ := Env.ExitWrapDRStepActC_m419I.of_arbLeafX_m431B hwf hhw hb hcur hQ hrK
        hcong hrM hleaf hok (hxf hcong)
      exact .inl ⟨_, h⟩
    by_cases hu : ∃ (γ : Option Lifetime) (P C : BC.Ty), u = .mutBorrow γ P C
    swap
    · exact hres (.inr (.inr (.inr (.inl ⟨Α', u, hcong, hleaf, hnp, hok, hu⟩))))
    exfalso
    obtain ⟨γ, P, C, rfl⟩ := hu
    have hleaf' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ' Ω) Α' (.mutBorrow α τ_p w.toBC)
        (.mutBorrow γ P C) := by simpa only [Value.toBC] using hleaf
    rcases BC.SubtypeTF.mutBorrow_inv_m431B hleaf' with ⟨hge, hc, hp⟩ | ⟨hd, hf, hcomp⟩
    · /- DG-3 at `M`: the congruence at a dead node gives (R) -/
      have hv := Env.viewUnprot_m431B hwf hhw hr (List.mem_toFinset.mp (Finset.mem_sdiff.mp hα).1)
        (Finset.mem_sdiff.mp hα).2
      have hγ : ∀ g, γ = some g → g ∉ Ω.hidden := by
        rintro g rfl
        exact (hτ g (hcong.target_lifetimes (by
          simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]))).1
      have hdγ := Env.anchorDead_m431B hhw.2.1 hv hge hγ
      have hcl := hcong.deadClause .nil hg hdγ
      have hΑ' := hcong.hidFree hhw.2.1 hup hΑ hτ
      rw [Env.filterLe_empty_m431B hhw.2.1 hup hΑ' hv] at hc
      exact hnt (BC.Subtype.trans (BC.Subtype.trans hc hcl) hp)
    · exact hok (.inr ⟨γ, P, C, rfl, hd, by simpa only [Value.toBC] using hf,
        by simpa only [Value.toBC] using hcomp⟩)
  · /- the lockstep stops at a strict prefix -/
    by_cases hok : (∃ (ℓ₁ : LoanId) (α₀₁ : Lifetime) (α₁ : Option Lifetime)
        (τ_p_01 τ_p1 : BC.Ty) (w₁ : Value), v₁ = .mutBorrow ℓ₁ α₀₁ α₁ τ_p_01 τ_p1 w₁) ∧
        Value.ArbLeafOk_m346B D Δ.toBC (Env.hctx Γ' Ω) Α' v₁ τ₁
    · obtain ⟨⟨ℓ₁, α₀₁, α₁, τ_p_01, τ_p1, w₁, rfl⟩, hok⟩ := hok
      obtain ⟨out, h⟩ := Env.ExitWrapDRStepActC_m419I.of_arbLeafX_m431B hwf hhw hb hcur hQ hrK
        hcong hr₁ hs₁ hok (hxf hcong)
      exact .inl ⟨_, h⟩
    · exact hres (.inr (.inr (.inr (.inr ⟨P₁', e, P₂', Α', v₁, τ₁, hRe, hcong, hr₁, hs₁, hnp, hst,
        hnj, hok⟩))))
  · /- a crossed borrow related only by Dead-Right -/
    have hnwf := Value.WellFormed.read_at_spine hrC hcwf
      (Value.LoanSpineAlong.foldedSpine Q₁ (hcong.loanSpine false))
    have hwfC : (BC.Ty.mutBorrow α' τ_p' w'.toBC).WellFormed D Δ.toBC := by
      have hCto : (Value.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' w').toBC =
          .mutBorrow α' τ_p' w'.toBC := by
        simp [Value.toBC]
      rw [← hCto]
      exact (hnwf.weak hD).toBCWF
    obtain ⟨hfB, hcomp⟩ := BC.SubtypeTF.DeadRightAlongF.node hwfC hnode hodr
    have hok : Value.ArbLeafOk_m346B D Δ.toBC (Env.hctx Γ' Ω) Α'
        (.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' w') (.mutBorrow β' τ'_p τ'_c) :=
      .inr ⟨β', τ'_p, τ'_c, rfl, hodr.1, by simpa only [Value.toBC] using hfB,
        by simpa only [Value.toBC] using hcomp⟩
    obtain ⟨out, h⟩ := Env.ExitWrapDRStepActC_m419I.of_arbLeafX_m431B hwf hhw hb hcur hQ hrK
      hcong hrC (by simpa only [Value.toBC] using hnode) hok (hxf hcong)
    exact .inl ⟨_, h⟩

/-! ### At a BC-visible activated borrow: no HDR, no IDX -/

/-- **The index along a visible path names no hidden lifetime** when the root's view and the
    starting index do not (a filter keeps hidden-freeness; a visible shared loan inserts a lifetime
    of the view). -/
theorem Value.alphaAt_hidFree_visible_m431B {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Ω.hidden.toFinset ∩ Γ.lifetimes = ∅) (hup : Env.UpWf Γ Ω) :
    ∀ (P : PathElems) {v : Value} {Α : BC.LftSet}, v.VisibleAlong P →
      Env.HidFreeIdx_m431B Γ Ω Α →
      (∀ g ∈ v.toBC.lifetimes, g ∉ Ω.hidden ∧ ∀ c ∈ Ω.upConstraints, ¬ BC.LftLe Γ (some c.longer) (some g)) →
      Env.HidFreeIdx_m431B Γ Ω (Value.alphaAt (Env.hctx Γ Ω) Α v P)
  | [], _, _, _, hΑ, _ => by simpa only [Value.alphaAt] using hΑ
  | e :: P, v, Α, hv, hΑ, hl => by
      obtain ⟨c, hc, hcv⟩ := Value.visibleAlong_cons.mp hv
      have hlc : ∀ g ∈ c.toBC.lifetimes, g ∉ Ω.hidden ∧ ∀ cu ∈ Ω.upConstraints, ¬ BC.LftLe Γ (some cu.longer) (some g) :=
        fun g hg => hl g (Value.toBC_lifetimes_visibleChildAt hc hg)
      cases v with
      | tuple vs =>
          cases e with
          | field i =>
              simp only [Value.visibleChildAt] at hc
              simp only [Value.alphaAt, hc]
              exact Value.alphaAt_hidFree_visible_m431B hhw hup P hcv hΑ hlc
          | _ => simp [Value.visibleChildAt] at hc
      | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
          cases e with
          | deref =>
              simp only [Value.visibleChildAt, Option.some.injEq] at hc
              subst hc
              simp only [Value.alphaAt]
              exact Value.alphaAt_hidFree_visible_m431B hhw hup P hcv (hΑ.filterLe hhw hup _) hlc
          | _ => simp [Value.visibleChildAt] at hc
      | fakeMutLoan α w =>
          cases e with
          | loan =>
              simp only [Value.visibleChildAt, Option.some.injEq] at hc
              subst hc
              simp only [Value.alphaAt]
              exact Value.alphaAt_hidFree_visible_m431B hhw hup P hcv hΑ hlc
          | _ => simp [Value.visibleChildAt] at hc
      | shrLoan vis ℓ α w =>
          cases e with
          | loan =>
              simp only [Value.visibleChildAt, Option.some.injEq] at hc
              subst hc
              simp only [Value.alphaAt]
              cases vis with
              | false => exact Value.alphaAt_hidFree_visible_m431B hhw hup P hcv hΑ hlc
              | true =>
                  refine Value.alphaAt_hidFree_visible_m431B hhw hup P hcv ?_ hlc
                  intro g hg
                  rcases Finset.mem_insert.mp (by simpa using hg) with he | hg
                  · subst he
                    exact hl g (by simp [Value.toBC, BC.Ty.lifetimes, BC.LftVar.freeLifetimes,
                      BC.LftVar.toFree?])
                  · exact hΑ g hg
          | _ => simp [Value.visibleChildAt] at hc
      | resLoan res ℓ α₀ α τ_p w vis' β₀ β τ_f τs =>
          cases res with
          | true =>
              cases e with
              | loan =>
                  simp only [Value.visibleChildAt, Option.some.injEq] at hc
                  subst hc
                  simp only [Value.alphaAt]
                  exact Value.alphaAt_hidFree_visible_m431B hhw hup P hcv (hΑ.filterLe hhw hup _) hlc
              | _ => simp [Value.visibleChildAt] at hc
          | false => cases e with | _ => simp [Value.visibleChildAt] at hc
      | box w =>
          cases e with
          | deref =>
              simp only [Value.visibleChildAt, Option.some.injEq] at hc
              subst hc
              simp only [Value.alphaAt]
              exact Value.alphaAt_hidFree_visible_m431B hhw hup P hcv hΑ hlc
          | _ => simp [Value.visibleChildAt] at hc
      | adt T n cons αs? τs vs ηs ζ φ =>
          cases cons with
          | true =>
              cases e with
              | field i =>
                  simp only [Value.visibleChildAt] at hc
                  simp only [Value.alphaAt, hc]
                  exact Value.alphaAt_hidFree_visible_m431B hhw hup P hcv hΑ hlc
              | _ => simp [Value.visibleChildAt] at hc
          | false => cases e with | _ => simp [Value.visibleChildAt] at hc
      | variants T n τs vs V =>
          cases e with
          | field i =>
              obtain ⟨-, hci⟩ : n < V.length ∧ vs[i]? = some c := by
                simpa [Value.visibleChildAt] using hc
              simp only [Value.alphaAt, hci]
              exact Value.alphaAt_hidFree_visible_m431B hhw hup P hcv hΑ hlc
          | _ => simp [Value.visibleChildAt] at hc
      | ifThenElse s b w τ_i_0 τ =>
          cases e with
          | ifThenElse =>
              simp only [Value.visibleChildAt, Option.some.injEq] at hc
              subst hc
              simp only [Value.alphaAt]
              exact Value.alphaAt_hidFree_visible_m431B hhw hup P hcv hΑ hlc
          | _ => simp [Value.visibleChildAt] at hc
      | _ => cases e with | _ => simp [Value.visibleChildAt] at hc

/-- **At a BC-visible activated reserved borrow, neither HDR nor IDX** (round m431B; m422I cp. 4):
    its stored typing and the index at it name no hidden lifetime or upward upper bound — both are
    part of the BC view of the root (`hidden_wf` and `up_wf`). -/
theorem Env.arbVisible_noHdrIdx_m431B {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    (hup : Env.UpWf Γ Ω)
    {x : String} {root : Value} (hmem : (BC.Binder.named x, root) ∈ Ω.bindings)
    {P₁ : PathElems} (hvis : root.VisibleAlong P₁) {a : Option Lifetime} {τ_p₁ : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {c : Value}
    (hrK : Read root P₁ (.activatedResBorrow a τ_p₁ β τ_f c)) :
    (∀ g ∈ (BC.Ty.mutBorrow β τ_f τ_p₁).lifetimes, g ∉ Ω.hidden ∧
        ∀ cu ∈ Ω.upConstraints, ¬ BC.LftLe Γ (some cu.longer) (some g)) ∧
      Env.HidFreeIdx_m431B Γ Ω (Value.alphaAt (Env.hctx Γ Ω) ∅ root P₁) := by
  have hroot : ∀ g ∈ root.toBC.lifetimes, g ∉ Ω.hidden ∧
      ∀ cu ∈ Ω.upConstraints, ¬ BC.LftLe Γ (some cu.longer) (some g) := by
    intro g hg
    refine ⟨fun hgh => ?_, fun cu hcu hle => hup.2.1 cu hcu g hle x root hmem hg⟩
    have hm : g ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hgh, hg⟩
    rw [hhw.2.2.1 x root hmem] at hm
    simp at hm
  refine ⟨fun g hg => hroot g (Read.toBC_lifetimes_subset hrK hvis ?_),
    Value.alphaAt_hidFree_visible_m431B hhw.2.1 hup P₁ hvis (fun _ h => by simp at h) hroot⟩
  simp only [BC.Ty.lifetimes, Finset.mem_union] at hg
  simp only [Value.toBC, BC.Ty.lifetimes, Finset.mem_union]
  tauto

end BorrowCheck.LLBCA

end
