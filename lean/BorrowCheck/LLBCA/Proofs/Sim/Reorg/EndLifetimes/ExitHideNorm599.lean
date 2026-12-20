module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitFFNorm590
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.X12DR565
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ResDesc515

/-!
# HIDE-NORM at the End exit (round m599B)

`reports/bc3-wB-m599.md`; C3 of `reports/bc3-wC-m580.md`. At the exit's stale-index leftovers (L5)
`Env.ActHbvNF_m565B` / (L6) `Env.FoldHbvNF_m565B` of `Env.ChainLeftLSA_m483A`, the violator
`M = MB(ℓ, α₀, some a, τ_p_0, τ_p, w)` sits below a content container `K` (an activated reserved
node, or a folded fold) whose stale index makes NORM fail. HIDE-NORM (m579I / m580C, ported to the
pass by m584A) normalizes `M`'s view to `∅` AND rewrites its content by a value-level guided erasure
(`Value.VGE_m123D`) at `M`'s LLBCα content index; the container re-checks through the HbvNF
descent's rebuild.

At the exit the normed `M` is an FKS v2 subject with `α = none`: the FULL form
`HasType (Γ^Ω) ∅ w' τ_p` of its NEW content `w'` is owed (`Env.FrozenKillStepsV2`). Round m599B
obtained it from a revealable path or `M`'s own full form; round m621B (`reports/bc3-wB-m621.md`,
after m618I) also from the dead-goodness of the container's stored type / field instance: the
guided VGE gives `w' ≤ C` at `∅`, the image's DEAD CLAUSE gives `C ≤ P`, and the HbvNF datum gives
`P ≤ τ_p` (`M599B.hideNormFull_m621B`, `M599B.hideNormDataDC_m621B`). (m599B's checkpoint-0 claim
that without a revealable path or `M`'s full form no normalization of `M` keeps `sim_inv` is FALSE
as stated: it ignored the image's dead clause — m618I, `reports/bc3-wI-m618.md` cp. 1.) The step is
TERMINAL: the normed `M` is a dead invisible violator with its full form, PINned by the live step
(`Env.WalkOutcome`'s eighth outcome).

* `M599B.alphaAt_below`, `M599B.hideNormCore`, `M599B.hideNormData`, `M599B.rider_mb` — m584A's
  `M584A.*` (`Reorg/FoldPassHideNorm580.lean`, above `ExitLive` in the import order), copied below
  `ExitLive`;
* `Env.ExitHideNormStep_m599B` — the step (one write at `M`'s position below the container);
* its Reorg, FKS v2, End-exit kit, dead-region protection and facts.

Proof-only; no rule or invariant changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

namespace M599B

/-- m584A's `M584A.alphaAt_below`, copied below `ExitLive`: **a live lifetime below the start index
    and below every crossed mutable borrow's original lifetime is below a member of the LLBCα index
    reached along an `SLPathFP` path**. -/
theorem alphaAt_below {Γ : BC.LftCtx} {g : Lifetime} (hg : g ∈ Γ.live) :
    ∀ {c : Value} {S : PathElems} {S' : BC.PathElems}, c.SLPathFP S S' → ∀ {Α : BC.LftSet},
      (∃ μ ∈ Α, BC.LftLe Γ (some g) μ) →
      (∀ (S₁ S₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
        (τ₀ τ : BC.Ty) (w : Value), S = S₁ ++ .deref :: S₂ →
        Read c S₁ (.mutBorrow ℓ α₀ α τ₀ τ w) → BC.LftLe Γ (some g) (some α₀)) →
      ∃ μ ∈ Value.alphaAt Γ Α c S, BC.LftLe Γ (some g) μ := by
  intro c S S' h
  induction h with
  | nil =>
      intro Α hA _
      simpa [Value.alphaAt] using hA
  | box _ ih =>
      intro Α hA hX
      simp only [Value.alphaAt]
      exact ih hA fun S₁ S₂ ℓ α₀ α τ₀ τ w hS hr =>
        hX (.deref :: S₁) S₂ ℓ α₀ α τ₀ τ w (by rw [hS]; rfl) (Read.cons_iff.mpr ⟨_, rfl, hr⟩)
  | @mutBorrow ℓ α₀ α τ_p_0 τ_p v P P' _ ih =>
      intro Α hA hX
      simp only [Value.alphaAt]
      refine ih ⟨some g, BC.LftSet.mem_filterLe.mpr ⟨hg, hX [] P ℓ α₀ α τ_p_0 τ_p v rfl
        (.base rfl rfl), hA⟩, .refl⟩ fun S₁ S₂ ℓ' α₀' α' τ₀ τ w hS hr =>
          hX (.deref :: S₁) S₂ ℓ' α₀' α' τ₀ τ w (by rw [hS]; rfl) (Read.cons_iff.mpr ⟨_, rfl, hr⟩)
  | @tuple vs i v P P' hget _ ih =>
      intro Α hA hX
      simp only [Value.alphaAt, hget]
      exact ih hA fun S₁ S₂ ℓ α₀ α τ₀ τ w hS hr =>
        hX (.field i :: S₁) S₂ ℓ α₀ α τ₀ τ w (by rw [hS]; rfl)
          (Read.cons_iff.mpr ⟨v, by simp [Value.childAt, hget], hr⟩)
  | @adt T n hdr τs vs ηs ζ φ i v P P' hget _ ih =>
      intro Α hA hX
      simp only [Value.alphaAt, hget]
      exact ih hA fun S₁ S₂ ℓ α₀ α τ₀ τ w hS hr =>
        hX (.field i :: S₁) S₂ ℓ α₀ α τ₀ τ w (by rw [hS]; rfl)
          (Read.cons_iff.mpr ⟨v, by simp [Value.childAt, hget], hr⟩)
  | @variants T n τs vs V i v P P' _ hget _ ih =>
      intro Α hA hX
      simp only [Value.alphaAt, hget]
      exact ih hA fun S₁ S₂ ℓ α₀ α τ₀ τ w hS hr =>
        hX (.field i :: S₁) S₂ ℓ α₀ α τ₀ τ w (by rw [hS]; rfl)
          (Read.cons_iff.mpr ⟨v, by simp [Value.childAt, hget], hr⟩)
  | fakeMutLoan _ ih =>
      intro Α hA hX
      simp only [Value.alphaAt]
      exact ih hA fun S₁ S₂ ℓ α₀ α τ₀ τ w hS hr =>
        hX (.loan :: S₁) S₂ ℓ α₀ α τ₀ τ w (by rw [hS]; rfl) (Read.cons_iff.mpr ⟨_, rfl, hr⟩)
  | shrLoanVis _ ih =>
      intro Α hA hX
      simp only [Value.alphaAt, if_true]
      obtain ⟨μ, hμ, hgμ⟩ := hA
      exact ih ⟨μ, Finset.mem_insert_of_mem hμ, hgμ⟩ fun S₁ S₂ ℓ α₀ α τ₀ τ w hS hr =>
        hX (.loan :: S₁) S₂ ℓ α₀ α τ₀ τ w (by rw [hS]; rfl) (Read.cons_iff.mpr ⟨_, rfl, hr⟩)
  | shrLoanHid _ ih =>
      intro Α hA hX
      simp only [Value.alphaAt, Bool.false_eq_true, if_false]
      exact ih hA fun S₁ S₂ ℓ α₀ α τ₀ τ w hS hr =>
        hX (.loan :: S₁) S₂ ℓ α₀ α τ₀ τ w (by rw [hS]; rfl) (Read.cons_iff.mpr ⟨_, rfl, hr⟩)
  | iteT _ ih =>
      intro Α hA hX
      simp only [Value.alphaAt]
      exact ih hA fun S₁ S₂ ℓ α₀ α τ₀ τ w hS hr =>
        hX (.ifThenElse :: S₁) S₂ ℓ α₀ α τ₀ τ w (by rw [hS]; rfl)
          (Read.cons_iff.mpr ⟨_, rfl, hr⟩)
  | iteF _ ih =>
      intro Α hA hX
      simp only [Value.alphaAt]
      exact ih hA fun S₁ S₂ ℓ α₀ α τ₀ τ w hS hr =>
        hX (.ifThenElse :: S₁) S₂ ℓ α₀ α τ₀ τ w (by rw [hS]; rfl)
          (Read.cons_iff.mpr ⟨_, rfl, hr⟩)

/-- m584A's `M584A.hideNormCore`, copied below `ExitLive`: the TF inversion of the image judgement
    (Refl and Dead-Right refuted), the guided VGE, the normed congruence. -/
theorem hideNormCore {Δ : TyVarCtx} {Γh : BC.LftCtx} (hD : D.WellFormed) {X Α' : BC.LftSet}
    {β : Option Lifetime} {P C : BC.Ty} {α₀ a : Lifetime} {τ_p : BC.Ty} {w : Value}
    (hwfw : w.WellFormed D Δ Γh (BC.LftSet.filterLe Γh (some α₀) X)) (hHLw : w.HiddenLive Γh)
    (hal : a ∈ Γh.live)
    (hTF : BC.SubtypeTF D Δ.toBC Γh Α' (.mutBorrow (some a : Option Lifetime) τ_p w.toBC)
      (.mutBorrow β P C))
    (hβd : BC.LftDead Γh β)
    (hnf : ¬ BC.Forgettable D Δ.toBC Γh Α' false
      (.mutBorrow (some a : Option Lifetime) τ_p w.toBC))
    (hret : ∀ x ∈ BC.LftSet.filterLe Γh (some a) Α', BC.LftDead Γh x ∨
      ∃ y ∈ BC.LftSet.filterLe Γh (some α₀) X, BC.LftLe Γh x y) :
    ∃ w', Value.VGE_m123D D Δ Γh (BC.LftSet.filterLe Γh (some α₀) X) w w' ∧
      BC.SubtypeTF D Δ.toBC Γh Α' (.mutBorrow (none : Option Lifetime) τ_p w'.toBC)
        (.mutBorrow β P C) := by
  have hinv : BC.SubtypeTF D Δ.toBC Γh ∅ P τ_p ∧
      BC.SubtypeTF D Δ.toBC Γh (BC.LftSet.filterLe Γh (some a) Α') w.toBC C ∧
      P.WellFormed D Δ.toBC := by
    generalize hs : (BC.Ty.mutBorrow (some a : Option Lifetime) τ_p w.toBC) = s at hTF hnf
    cases hTF with
    | refl he =>
        subst he
        simp only [BC.Ty.mutBorrow.injEq] at hs
        have e := congrArg BC.LftVar.toFree? hs.1
        simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e
        subst e
        cases hβd with
        | dead he hn => cases he; exact (hn hal).elim
        | emptyDead he => cases he
    | mutBorrow h0 h1 _ hprom hcont hwfP =>
        subst h0
        simp only [BC.Ty.mutBorrow.injEq] at hs h1
        have e₀ := congrArg BC.LftVar.toFree? hs.1
        have e₁ := congrArg BC.LftVar.toFree? h1.1
        simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e₀ e₁
        obtain ⟨-, rfl, rfl⟩ := hs
        obtain ⟨-, rfl, rfl⟩ := h1
        subst e₀ e₁
        exact ⟨hprom, hcont, hwfP⟩
    | mutBorrowDeadRight h1 hd hf _ _ =>
        subst hs
        exact (hnf hf).elim
    | _ => simp_all
  obtain ⟨hprom, hcont, hwfP⟩ := hinv
  have hW : BC.Subtype D Δ.toBC Γh (BC.LftSet.filterLe Γh (some α₀) X) w.toBC C :=
    hcont.toSubtype.retarget_alpha hret
  obtain ⟨w', hv, hle⟩ := Value.vgeGuided_m123D hD hwfw hHLw hW
  have hwBC : w'.toBC.WellFormed D Δ.toBC := ((hv.wf hD hwfw hHLw).weak hD).toBCWF
  exact ⟨w', hv, .mutBorrow rfl rfl (BC.LftLe.deadLe hβd) hprom
    (BC.Subtype.toTransFree hD hwBC (BC.Subtype.of_empty_alpha hle)) hwfP⟩

/-- m584A's `M584A.hideNormData`, copied below `ExitLive`: **HIDE-NORM's data from an HbvNF datum**
    — the VGE of `M`'s content at its LLBCα content index, the write of the normed `M`, and the
    container's re-check (the retarget, the core, the descent's rebuild). -/
theorem hideNormData {Δ : TyVarCtx} {Γh : BC.LftCtx} (hD : D.WellFormed) {Hd : Lifetime → Prop}
    (hHd : ∀ γ, Hd γ → γ ∈ Γh.live) {Α : BC.LftSet} {c : Value} {τ : BC.Ty} {S : PathElems}
    {S' : BC.PathElems} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hwfc : c.WellFormed D Δ Γh Α) (hsS : c.SLPathFP S S')
    (hrM : Read c S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hHLw : w.HiddenLive Γh)
    (h : Env.HbvNFTr_m565B D Δ.toBC Γh Hd Α c.toBC τ S'
      (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC a) :
    ∃ (w' c' : Value),
      Value.VGE_m123D D Δ Γh (BC.LftSet.filterLe Γh (some α₀) (Value.alphaAt Γh Α c S)) w w' ∧
      Write c S (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') c' ∧
      BC.Subtype D Δ.toBC Γh Α c'.toBC τ := by
  obtain ⟨β, P, C, Α', hTF, -, -, -, hrb, hβd, ⟨γ, hγ, hγa, -, -⟩, hnf, -, hRT⟩ := h
  have hal : a ∈ Γh.live := hγa.live (hHd γ hγ)
  have hwfM : (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).WellFormed D Δ Γh
      (Value.alphaAt Γh Α c S) :=
    Value.WellFormed.read_at_spine hrM hwfc (Value.LoanSpineAlong.foldedSpine S hsS.loanSpine)
  obtain ⟨haα, -, -, hwfw, -⟩ := hwfM
  have hX : ∀ g, g ∈ Γh.live → BC.Ty.CrossLe_m575A Γh g c.toBC S' →
      ∀ (S₁ S₂ : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime)
        (τ₀ τ' : BC.Ty) (w₁ : Value), S = S₁ ++ .deref :: S₂ →
        Read c S₁ (.mutBorrow ℓ' α₀' α' τ₀ τ' w₁) → BC.LftLe Γh (some g) (some α₀') := by
    intro g _ hcr S₁ S₂ ℓ' α₀' α' τ₀ τ' w₁ hS hr
    obtain ⟨S₁', S₂', hS', hn⟩ := hsS.mbCross_m575A hS hr
    have hga := hcr S₁' S₂' α' _ _ hS' hn
    have hls₁ : c.LoanSpineAlong false S₁ :=
      Value.LoanSpineAlong.prefix_m518B (S := .deref :: S₂) (by rw [← hS]; exact hsS.loanSpine)
    obtain ⟨hα', -⟩ :=
      Value.WellFormed.read_at_spine hr hwfc (Value.LoanSpineAlong.foldedSpine S₁ hls₁)
    exact hga.trans hα'
  have hret : ∀ x ∈ BC.LftSet.filterLe Γh (some a) Α', BC.LftDead Γh x ∨
      ∃ y ∈ BC.LftSet.filterLe Γh (some α₀) (Value.alphaAt Γh Α c S), BC.LftLe Γh x y := by
    intro x hx
    obtain ⟨hxl, hxa, b, hb, hxb⟩ := BC.LftSet.mem_filterLe.mp hx
    cases x with
    | none => exact absurd hxl id
    | some g =>
        obtain ⟨hμ, hcr⟩ := hRT g hxl hxa b hb hxb
        obtain ⟨μ', hμ', hgμ'⟩ := alphaAt_below hxl hsS hμ (hX g hxl hcr)
        exact .inr ⟨some g, BC.LftSet.mem_filterLe.mpr ⟨hxl, hxa.trans haα, μ', hμ', hgμ'⟩,
          .refl⟩
  have hto : (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC =
      .mutBorrow (some a : Option Lifetime) τ_p w.toBC := by rw [Value.toBC]
  rw [hto] at hTF hnf
  obtain ⟨w', hv, hN⟩ := hideNormCore hD hwfw hHLw hal hTF hβd hnf hret
  obtain ⟨c', hWc⟩ := read_write_exists hrM (.mutBorrow ℓ α₀ none τ_p_0 τ_p w')
  have hrep := hsS.write_toBC hrM hWc
  have hton : (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w').toBC =
      .mutBorrow (none : Option Lifetime) τ_p w'.toBC := by rw [Value.toBC]
  rw [hton] at hrep
  exact ⟨w', c', hv, hWc, (hrb _ _ hrep hN).toSubtype⟩

/-! ### Round m621B: the image's dead clause (m618I's T1, T4, T6, `reports/bc3-wI-m618.md`) -/

/-- (m618I T1) **A tracked target node lies on a `GPath`** (`BC.Ty.TgtAlong_m457I`'s ADT step has
    no existentials, `γs = []`). -/
theorem tgtAlong_gpath_m621B {ok : Option Lifetime → Prop} {τ t : BC.Ty} {P : BC.PathElems}
    (h : BC.Ty.TgtAlong_m457I D τ P t) : ∃ P', BC.Ty.GPath_m256A D ok τ P' t := by
  induction h with
  | nil => exact ⟨[], .nil⟩
  | box _ ih =>
      obtain ⟨P', hp⟩ := ih
      exact ⟨_, .box hp⟩
  | tuple hget _ ih =>
      obtain ⟨P', hp⟩ := ih
      exact ⟨_, .tuple hget hp⟩
  | cons hget _ ih =>
      obtain ⟨P', hp⟩ := ih
      exact ⟨_, .cons hget hp⟩
  | variants hl hk _ ih =>
      obtain ⟨P', hp⟩ := ih
      exact ⟨_, .variants hl hk hp⟩
  | srcVariants hst _ ih =>
      obtain ⟨P', hp⟩ := ih
      rcases hst with ⟨τs', V', υs', rfl, hl, hk⟩ | ⟨T_d, αs', τs', rfl, hT, hex, hF⟩ |
        ⟨τs', υs', rfl, hk⟩
      · exact ⟨_, .variants hl hk hp⟩
      · rw [← BC.TypeDecl.fieldTypes_of_ctorExists_nil hex _ _ []] at hF
        exact ⟨_, .adt (γs := []) hT (by rw [hex]; rfl) (by simp) hF hp⟩
      · exact ⟨_, .cons hk hp⟩
  | mutBorrow _ ih =>
      obtain ⟨P', hp⟩ := ih
      exact ⟨_, .mutBorrow hp⟩
  | mutLoan _ ih =>
      obtain ⟨P', hp⟩ := ih
      exact ⟨_, .mutLoan hp⟩
  | shrLoan _ ih =>
      obtain ⟨P', hp⟩ := ih
      exact ⟨_, .shrLoan hp⟩
  | ite0 _ ih =>
      obtain ⟨P', hp⟩ := ih
      exact ⟨_, .ite0 hp⟩
  | ite1 _ ih =>
      obtain ⟨P', hp⟩ := ih
      exact ⟨_, .ite1 hp⟩
  | srcLoan _ ih => exact ih
  | peelMut _ ih =>
      obtain ⟨P', hp⟩ := ih
      exact ⟨_, .mutLoan hp⟩
  | peelShr _ ih =>
      obtain ⟨P', hp⟩ := ih
      exact ⟨_, .shrLoan hp⟩
  | peelRes _ ih =>
      obtain ⟨P', hp⟩ := ih
      exact ⟨_, .resLoan hp⟩
  | peelRB _ ih =>
      obtain ⟨P', hp⟩ := ih
      exact ⟨_, .resBorrow hp⟩
  | @consAdt T T_d n k αs τs F t P hd hex hF _ ih =>
      obtain ⟨P', hp⟩ := ih
      refine ⟨.field k :: P', .adt (n := n) (k := k) (γs := []) hd (by rw [hex]; rfl) (by simp) ?_ hp⟩
      rw [show ([] : List (Option Lifetime)) = List.replicate 0 none from rfl,
        BC.TypeDecl.fieldTypesExists_replicate_none]
      exact hF

/-- (m618I T4) **HIDE-NORM's core with the image's dead clause gives the FULL form of the VGE'd
    content** (`hideNormCore`'s TF inversion, the guided VGE `w' ≤ C` at `∅`, then `C ≤ P` — the dead
    clause — and `P ≤ τ_p`): no full form of `w` and no revealable path needed. -/
theorem hideNormFull_m621B {Δ : TyVarCtx} {Γh : BC.LftCtx} (hD : D.WellFormed)
    {X Α' : BC.LftSet} {β : Option Lifetime} {P C : BC.Ty} {α₀ a : Lifetime} {τ_p : BC.Ty} {w : Value}
    (hwfw : w.WellFormed D Δ Γh (BC.LftSet.filterLe Γh (some α₀) X)) (hHLw : w.HiddenLive Γh)
    (hal : a ∈ Γh.live)
    (hTF : BC.SubtypeTF D Δ.toBC Γh Α' (.mutBorrow (some a : Option Lifetime) τ_p w.toBC)
      (.mutBorrow β P C))
    (hβd : BC.LftDead Γh β)
    (hnf : ¬ BC.Forgettable D Δ.toBC Γh Α' false
      (.mutBorrow (some a : Option Lifetime) τ_p w.toBC))
    (hret : ∀ x ∈ BC.LftSet.filterLe Γh (some a) Α', BC.LftDead Γh x ∨
      ∃ y ∈ BC.LftSet.filterLe Γh (some α₀) X, BC.LftLe Γh x y)
    (hdc : BC.Subtype D Δ.toBC Γh ∅ C P) :
    ∃ w', Value.VGE_m123D D Δ Γh (BC.LftSet.filterLe Γh (some α₀) X) w w' ∧
      BC.SubtypeTF D Δ.toBC Γh Α' (.mutBorrow (none : Option Lifetime) τ_p w'.toBC)
        (.mutBorrow β P C) ∧
      BC.Subtype D Δ.toBC Γh ∅ w'.toBC τ_p := by
  have hinv : BC.SubtypeTF D Δ.toBC Γh ∅ P τ_p ∧
      BC.SubtypeTF D Δ.toBC Γh (BC.LftSet.filterLe Γh (some a) Α') w.toBC C ∧
      P.WellFormed D Δ.toBC := by
    generalize hs : (BC.Ty.mutBorrow (some a : Option Lifetime) τ_p w.toBC) = s at hTF hnf
    cases hTF with
    | refl he =>
        subst he
        simp only [BC.Ty.mutBorrow.injEq] at hs
        have e := congrArg BC.LftVar.toFree? hs.1
        simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e
        subst e
        cases hβd with
        | dead he hn => cases he; exact (hn hal).elim
        | emptyDead he => cases he
    | mutBorrow h0 h1 _ hprom hcont hwfP =>
        subst h0
        simp only [BC.Ty.mutBorrow.injEq] at hs h1
        have e₀ := congrArg BC.LftVar.toFree? hs.1
        have e₁ := congrArg BC.LftVar.toFree? h1.1
        simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e₀ e₁
        obtain ⟨-, rfl, rfl⟩ := hs
        obtain ⟨-, rfl, rfl⟩ := h1
        subst e₀ e₁
        exact ⟨hprom, hcont, hwfP⟩
    | mutBorrowDeadRight h1 hd hf _ _ =>
        subst hs
        exact (hnf hf).elim
    | _ => simp_all
  obtain ⟨hprom, hcont, hwfP⟩ := hinv
  have hW : BC.Subtype D Δ.toBC Γh (BC.LftSet.filterLe Γh (some α₀) X) w.toBC C :=
    hcont.toSubtype.retarget_alpha hret
  obtain ⟨w', hv, hle⟩ := Value.vgeGuided_m123D hD hwfw hHLw hW
  have hwBC : w'.toBC.WellFormed D Δ.toBC := ((hv.wf hD hwfw hHLw).weak hD).toBCWF
  exact ⟨w', hv, .mutBorrow rfl rfl (BC.LftLe.deadLe hβd) hprom
    (BC.Subtype.toTransFree hD hwBC (BC.Subtype.of_empty_alpha hle)) hwfP,
    (hle.trans hdc).trans hprom.toSubtype⟩

/-- (m618I T6) **HIDE-NORM's data from an HbvNF datum WITH the full form of the new content** —
    `hideNormData` (same VGE, same write, same container re-check) when the datum's stored type `τ`
    is dead-good: the extra conjunct is the full-form premise of `Env.ExitHideNormStep_m599B`. -/
theorem hideNormDataDC_m621B {Δ : TyVarCtx} {Γh : BC.LftCtx} (hD : D.WellFormed)
    {Hd : Lifetime → Prop}
    (hHd : ∀ γ, Hd γ → γ ∈ Γh.live) {Α : BC.LftSet} {c : Value} {τ : BC.Ty} {S : PathElems}
    {S' : BC.PathElems} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hwfc : c.WellFormed D Δ Γh Α) (hsS : c.SLPathFP S S')
    (hrM : Read c S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hHLw : w.HiddenLive Γh)
    (h : Env.HbvNFTr_m565B D Δ.toBC Γh Hd Α c.toBC τ S'
      (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC a)
    (hg : BC.Ty.DeadGood_m256A D Δ.toBC Γh τ) :
    ∃ (w' c' : Value),
      Value.VGE_m123D D Δ Γh (BC.LftSet.filterLe Γh (some α₀) (Value.alphaAt Γh Α c S)) w w' ∧
      Write c S (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') c' ∧
      BC.Subtype D Δ.toBC Γh Α c'.toBC τ ∧
      BC.Subtype D Δ.toBC Γh ∅ w'.toBC τ_p := by
  obtain ⟨β, P, C, Α', hTF, -, hT, -, hrb, hβd, ⟨γ, hγ, hγa, -, -⟩, hnf, -, hRT⟩ := h
  obtain ⟨P₀, hp⟩ := tgtAlong_gpath_m621B (ok := fun g => ¬ BC.LftDead Γh g) hT
  have hp' : BC.Ty.GPath_m256A D (fun g => ¬ BC.LftDead Γh g) τ P₀
      (.mutBorrow (BC.LftVar.ofOpt β) P C) := by
    simpa only [BC.LftVar.monadLift_eq_ofOpt] using hp
  have hdc : BC.Subtype D Δ.toBC Γh ∅ C P := hg.apply hp' hβd
  have hal : a ∈ Γh.live := hγa.live (hHd γ hγ)
  have hwfM : (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).WellFormed D Δ Γh
      (Value.alphaAt Γh Α c S) :=
    Value.WellFormed.read_at_spine hrM hwfc (Value.LoanSpineAlong.foldedSpine S hsS.loanSpine)
  obtain ⟨haα, -, -, hwfw, -⟩ := hwfM
  have hX : ∀ g, g ∈ Γh.live → BC.Ty.CrossLe_m575A Γh g c.toBC S' →
      ∀ (S₁ S₂ : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime)
        (τ₀ τ' : BC.Ty) (w₁ : Value), S = S₁ ++ .deref :: S₂ →
        Read c S₁ (.mutBorrow ℓ' α₀' α' τ₀ τ' w₁) → BC.LftLe Γh (some g) (some α₀') := by
    intro g _ hcr S₁ S₂ ℓ' α₀' α' τ₀ τ' w₁ hS hr
    obtain ⟨S₁', S₂', hS', hn⟩ := hsS.mbCross_m575A hS hr
    have hga := hcr S₁' S₂' α' _ _ hS' hn
    have hls₁ : c.LoanSpineAlong false S₁ :=
      Value.LoanSpineAlong.prefix_m518B (S := .deref :: S₂) (by rw [← hS]; exact hsS.loanSpine)
    obtain ⟨hα', -⟩ :=
      Value.WellFormed.read_at_spine hr hwfc (Value.LoanSpineAlong.foldedSpine S₁ hls₁)
    exact hga.trans hα'
  have hret : ∀ x ∈ BC.LftSet.filterLe Γh (some a) Α', BC.LftDead Γh x ∨
      ∃ y ∈ BC.LftSet.filterLe Γh (some α₀) (Value.alphaAt Γh Α c S), BC.LftLe Γh x y := by
    intro x hx
    obtain ⟨hxl, hxa, b, hb, hxb⟩ := BC.LftSet.mem_filterLe.mp hx
    cases x with
    | none => exact absurd hxl id
    | some g =>
        obtain ⟨hμ, hcr⟩ := hRT g hxl hxa b hb hxb
        obtain ⟨μ', hμ', hgμ'⟩ := alphaAt_below hxl hsS hμ (hX g hxl hcr)
        exact .inr ⟨some g, BC.LftSet.mem_filterLe.mpr ⟨hxl, hxa.trans haα, μ', hμ', hgμ'⟩,
          .refl⟩
  have hto : (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC =
      .mutBorrow (some a : Option Lifetime) τ_p w.toBC := by rw [Value.toBC]
  rw [hto] at hTF hnf
  obtain ⟨w', hv, hN, hfull⟩ := hideNormFull_m621B hD hwfw hHLw hal hTF hβd hnf hret hdc
  obtain ⟨c', hWc⟩ := read_write_exists hrM (.mutBorrow ℓ α₀ none τ_p_0 τ_p w')
  have hrep := hsS.write_toBC hrM hWc
  have hton : (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w').toBC =
      .mutBorrow (none : Option Lifetime) τ_p w'.toBC := by rw [Value.toBC]
  rw [hton] at hrep
  exact ⟨w', c', hv, hWc, (hrb _ _ hrep hN).toSubtype, hfull⟩

/-- **HIDE-NORM's data with the full form of the new content, from `M`'s full form OR the
    dead-goodness of the datum's stored type** (round m621B): the first by `hideNormData` and
    `Value.VGE_m123D.viewDown`, the second by `hideNormDataDC_m621B`. -/
theorem hideNormDataF_m621B {Δ : TyVarCtx} {Γh : BC.LftCtx} (hD : D.WellFormed)
    {Hd : Lifetime → Prop}
    (hHd : ∀ γ, Hd γ → γ ∈ Γh.live) {Α : BC.LftSet} {c : Value} {τ : BC.Ty} {S : PathElems}
    {S' : BC.PathElems} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hwfc : c.WellFormed D Δ Γh Α) (hsS : c.SLPathFP S S')
    (hrM : Read c S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hHLw : w.HiddenLive Γh)
    (h : Env.HbvNFTr_m565B D Δ.toBC Γh Hd Α c.toBC τ S'
      (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC a)
    (hfull : BC.Subtype D Δ.toBC Γh ∅ w.toBC τ_p ∨ BC.Ty.DeadGood_m256A D Δ.toBC Γh τ) :
    ∃ (w' c' : Value),
      Value.VGE_m123D D Δ Γh (BC.LftSet.filterLe Γh (some α₀) (Value.alphaAt Γh Α c S)) w w' ∧
      Write c S (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') c' ∧
      BC.Subtype D Δ.toBC Γh Α c'.toBC τ ∧
      BC.Subtype D Δ.toBC Γh ∅ w'.toBC τ_p := by
  rcases hfull with hfull | hg
  · obtain ⟨w', c', hv, hwP, hre⟩ := hideNormData hD hHd hwfc hsS hrM hHLw h
    have hwfM : (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).WellFormed D Δ Γh
        (Value.alphaAt Γh Α c S) :=
      Value.WellFormed.read_at_spine hrM hwfc (Value.LoanSpineAlong.foldedSpine S hsS.loanSpine)
    obtain ⟨-, -, -, hwfw, -⟩ := hwfM
    have hwBC : w.toBC.WellFormed D Δ.toBC := (hwfw.weak hD).toBCWF
    exact ⟨w', c', hv, hwP, hre, BC.Subtype.trans (hv.viewDown hD hwBC) hfull⟩
  · exact hideNormDataDC_m621B hD hHd hwfc hsS hrM hHLw h hg

end M599B

/-! ## The step -/

/-- Proof-only (round m599B): **HIDE-NORM at the End exit**. In the named binding `i` of the CURRENT
    frame, the violator `M = MB(ℓ, α₀, some a, τ_p_0, τ_p, w)` read at the pin path `Q ++ e :: P`,
    `e :: P` below the content container `K` read at `Q` (an activated reserved node, a folded
    fold), is rewritten into `MB(ℓ, α₀, ∅, τ_p_0, τ_p, w')`: `w ⇝ w'` a VGE (at an index where `w` is
    well formed); the new container `K'` is Subtype-below `K` at its index for every loan set, well
    formed there, with the same BC view; the new content has its FULL form against `τ_p` (FKS v2's
    clause at the normed `M`); (CF) holds at `M`'s position. The container is no activated
    reserved LOAN (the current frame's anchor form and the walk's cover read the visible ones), and
    the path from its child to `M` is an `SLPathFP` path. -/
def Env.ExitHideNormStep_m599B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) :
    Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (e : PathElem) (P : PathElems)
    (K K' : Value) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w w' : Value)
    (A : BC.LftSet),
    Ω.bindings[i]? = some (.named x, root) ∧ i < Ω.curFrame.bindings.length ∧
    root.PinAlong (Q ++ e :: P) ∧ Read root Q K ∧ K.IsContentContainer ∧
    Read K (e :: P) (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧
    Write K (e :: P) (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') K' ∧ Write root Q K' out ∧
    Value.VGE_m123D D Δ (Env.hctx Γ Ω) A w w' ∧ w.WellFormed D Δ (Env.hctx Γ Ω) A ∧
    Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Ω.loanSet K K' ∧
    K'.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    K'.toBC = K.toBC ∧ K'.IsContentContainer ∧ BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ w'.toBC τ_p ∧
    Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ e :: P⟩ ∧
    (∀ a' τ_p₁ τ_c₁ β τ_f c₀, K ≠ .activatedResLoan a' τ_p₁ τ_c₁ β τ_f c₀) ∧
    (∀ a' τ_p₁ τ_c₁ β τ_f c₀, K' ≠ .activatedResLoan a' τ_p₁ τ_c₁ β τ_f c₀) ∧
    (∃ (c₀ : Value) (P' : BC.PathElems), K.childAt e = some c₀ ∧ c₀.SLPathFP P P') ∧
    Ω' = Ω.update i out

/-- The whole-path read and write of a HIDE-NORM step, and its position facts. -/
theorem Env.ExitHideNormStep_m599B.readWrite {root out K K' old new : Value} {Q P : PathElems}
    {e : PathElem} (hrK : Read root Q K) (hrM : Read K (e :: P) old)
    (hwM : Write K (e :: P) new K') (hwK : Write root Q K' out) :
    Read root (Q ++ e :: P) old ∧ Write root (Q ++ e :: P) new out :=
  ⟨hrK.append hrM, Write.append hrK hwM hwK⟩

/-! ## The Reorg -/

/-- **HIDE-NORM at the exit is a `Reorg-Subtype`** keeping the structural invariants and the BC
    view (round m599B; the binding's Subtype lifted from the container's node subtyping by
    `Subtype.congr_of_toBC_eq_at_m109C`, as FF-NORM's `Env.ExitFFNormStep_m590A.reorg`). -/
theorem Env.ExitHideNormStep_m599B.reorg {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hcc : Ω.ClosedCycles)
    (h : Env.ExitHideNormStep_m599B D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨i, x, root, out, Q, e, P, K, K', ℓ, α₀, a, τ_p_0, τ_p, w, w', A, hget, -, hpa, hrK, -,
    hrM, hwM, hwK, hv, -, hsub, hwfK', hto, -, -, -, -, -, -, rfl⟩ := h
  obtain ⟨hrAll, hwAll⟩ := Env.ExitHideNormStep_m599B.readWrite hrK hrM hwM hwK
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hwfRoot := hwf.bindingsWf _ hmem
  have halRoot : root.AllValidLifetimes Γh := hwf.allLive_read_hctx hrootRead
  have hHL : root.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
  have hW : root.FoldedSpineAlong (Q ++ e :: P) := Value.PinAlong.foldedSpine _ hpa
  have hQ : root.FoldedSpineAlong Q :=
    Value.PinAlong.foldedSpine Q (Value.PinAlong.prefix (B := e :: P) hpa)
  have hs : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq_at_m109C hD Q hQ hrK hwK hto hwfRoot.to_allowDead
      hrootRead.loanSet_subset hsub
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs) hwfK'
  have halOut := halRoot.write hwAll (by
    obtain ⟨h1, -, h3, h4, h5⟩ := halRoot.read hrAll
    exact ⟨h1, BC.LftValid_none, h3, h4, hv.valid (Γ' := Γh) h5⟩)
  obtain ⟨hmbOut, hsbOut⟩ := hs.linked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead)
    (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead)
  have hacM : (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).ACKept
      (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') := fun {Γa} hd => by
    simp only [Value.AnchorsDead, Value.AnchorsContained] at hd ⊢
    exact ⟨(hv.anchors Γa).1 hd, fun hc => ⟨(hv.anchors _).1 hc.1, (hv.anchors Γa).2 hc.2⟩⟩
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs halOut hwfOut hmbOut hsbOut
    (hwAll.acKept hrAll hW.bot_not_mem hacM)
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  have hvv := Env.VariantsValid.update_of_hiddenWf_m637 hwf'.allLive hhw hget hb.hidden_eq
    (hwK.toBC_congr hrK hto)
  exact ⟨Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive hvv),
    hwf', hb.borrowDepAcyclic hD hwf.toWellFormed hwf'.toWellFormed hacyc,
    hcc.update_subtype hl hs, Env.toBC_update_of_toBC hl (hwK.toBC_congr hrK hto),
    hb, hb.hidden_eq, hb.anchors_eq⟩

/-! ## The HIDE-NORM write: reads back, folds hiding, revealable positions -/

/-- **A mutable borrow after a HIDE-NORM write, back in the source** (round m599B; the twin of
    `EnvWrite.ffNorm_mb_back_m590A` with the written node a mutable borrow): the normed `M` itself;
    or strictly below it, a borrow of the old content at the same position with the same header
    whose content typings transfer (the walk interface `Value.LeafRel_m531A` of the contents); or
    elsewhere the source's, possibly with the normed `M` written below it. -/
theorem EnvWrite.hideNorm_mb_back_m599B {Δ : TyVarCtx} {Γh : BC.LftCtx} {E E' : Env} {π : Path}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w w' : Value}
    (hh : Value.LeafRel_m531A D Δ Γh w w')
    (hr : EnvRead E π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hw : EnvWrite E π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') E')
    {q : Path} {ℓ' : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty}
    {u' : Value} (hx : EnvRead E' q (.mutBorrow ℓ' β₀ β σ_0 σ u')) :
    (q = π ∧ β = none ∧ σ = τ_p ∧ u' = w') ∨
    (∃ R', q = π ++ (PathElem.deref :: R') ∧ ∃ u₀,
      EnvRead E (π ++ (PathElem.deref :: R')) (.mutBorrow ℓ' β₀ β σ_0 σ u₀) ∧
      ∀ (o : Option Lifetime) (τ : BC.Ty), (HasType D Δ Γh ∅ u₀ τ → HasType D Δ Γh ∅ u' τ) ∧
        (HasType D Δ (Γh.killOpt o) ∅ u₀ τ → HasType D Δ (Γh.killOpt o) ∅ u' τ)) ∨
    ((∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S)) ∧ q ≠ π ∧
      ∃ u, EnvRead E q (.mutBorrow ℓ' β₀ β σ_0 σ u) ∧
      (u' = u ∨ ∃ P₂, π = q ++ (PathElem.deref :: P₂) ∧
        Write u P₂ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') u')) := by
  rcases EnvWrite.read_cases hw hx with ⟨hd', hrE⟩ | ⟨S, rfl, hS⟩ |
    ⟨S, hπ, hne, old, hold, hwo⟩
  · refine .inr (.inr ⟨fun e S hq => hd'.1 ?_, fun hq => hd'.1 ?_, u', hrE, .inl rfl⟩)
    · subst hq
      exact ⟨rfl, List.prefix_append _ _⟩
    · subst hq
      exact ⟨rfl, List.prefix_refl _⟩
  · cases S with
    | nil =>
        cases hS.det (.base rfl rfl)
        refine .inl ⟨?_, rfl, rfl, rfl⟩
        obtain ⟨p, P⟩ := π
        change (⟨p, P ++ []⟩ : Path) = ⟨p, P⟩
        rw [List.append_nil]
    | cons e R' =>
        obtain ⟨c₁, hc₁, hR'⟩ := Read.cons_iff.mp hS
        cases e with
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hc₁
            subst hc₁
            obtain ⟨u₀, hu₀, htr⟩ := hh.mb R' ℓ' β₀ β σ_0 σ u' hR'
            refine .inr (.inl ⟨R', rfl, u₀, ?_, htr⟩)
            obtain ⟨p, P⟩ := π
            exact EnvRead.append hr (Read.cons_iff.mpr ⟨w, rfl, hu₀⟩)
        | var | loan | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hc₁
  · subst hπ
    refine .inr (.inr ⟨fun e S' hq => ?_, fun hq => ?_, ?_⟩)
    · have := congrArg (fun π : Path => π.projs.length) hq
      change q.projs.length = (q.projs ++ S ++ e :: S').length at this
      simp only [List.length_append, List.length_cons] at this
      omega
    · have := congrArg (fun π : Path => π.projs.length) hq
      change q.projs.length = (q.projs ++ S).length at this
      simp only [List.length_append] at this
      have := List.length_pos_of_ne_nil hne
      omega
    · cases S with
      | nil => exact absurd rfl hne
      | cons e S =>
          cases hwo with
          | derefMutBorrow hv hp hout hw' =>
              cases hv
              cases hout
              simp only [List.cons.injEq] at hp
              obtain ⟨rfl, rfl⟩ := hp
              exact ⟨_, hold, .inr ⟨S, rfl, hw'⟩⟩
          | base hp _ => cases hp
          | var | derefBox | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan
          | bot | deadMutBorrow | deadShrBorrow | shrLoan | activatedResBorrow | resLoan
          | activatedResLoan | cyclicResLoan | fieldTuple | fieldAdt | fieldVariants | ifThenElse =>
              simp_all

/-- **A fold hiding a chain above a position strictly below the normed `M` is kept** (round m599B;
    the twin of `EnvWrite.ffNorm_hidingChain_fwd_m590A`): above `M`'s position by the write's
    spine, `M` itself is no fold, below it by the contents' interface
    (`Value.LeafRel_m531A.hide`). -/
theorem EnvWrite.hideNorm_hidingChain_fwd_m599B {Δ : TyVarCtx} {Γh : BC.LftCtx} {E E' : Env}
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w w' : Value} (hh : Value.LeafRel_m531A D Δ Γh w w')
    (hr : EnvRead E π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hw : EnvWrite E π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') E')
    (hch : ∀ a, Env.chain E a = Env.chain E' a) {R' : PathElems} {β₀ : Lifetime}
    (hi : E.InsideFoldedHidingChain (π ++ (PathElem.deref :: R')) β₀) :
    E'.InsideFoldedHidingChain (π ++ (PathElem.deref :: R')) β₀ := by
  obtain ⟨b, v, hb, hin⟩ := Env.insideFoldedHidingChain_iff_value.mp hi
  obtain ⟨hl, hwv, rfl⟩ := hw
  rename_i root out
  have hl' : E.lookup π.pos = some v := by
    change E.bindings[π.pos]? = _ at hb
    simp [Env.lookup, hb]
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  have hrd : Read v π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    cases hr with
    | base hl₂ hr₂ =>
        rw [hl] at hl₂
        cases hl₂
        exact hr₂
  have hin' : out.InsideFoldedHidingIn β₀ (Env.chain E β₀) (π.projs ++ .deref :: R') := by
    refine Value.InsideFoldedHidingIn.back_ext_m119D hwv hrd (fun hK => ?_) hin
    obtain ⟨Q_f, e₁, S, Tau, n₁, αs₁, τs₁, υs₁, ηs₁, ζ₁, φ₁, hQ, hrf, hη⟩ := hK
    have hne : ηs₁ ≠ [] := by
      rintro rfl
      rcases hη with hη | ⟨η, hη, -⟩
      · cases hη
      · cases hη
    cases Q_f with
    | nil => cases hrf.det (.base rfl rfl)
    | cons e₂ Q_f =>
        obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hrf
        simp only [List.cons_append, List.cons.injEq] at hQ
        obtain ⟨rfl, rfl⟩ := hQ
        simp only [Value.childAt, Option.some.injEq] at hc₁
        subst hc₁
        exact ⟨.deref :: Q_f, e₁, S, Tau, n₁, αs₁, τs₁, υs₁, ηs₁, ζ₁, φ₁, rfl,
          Read.cons_iff.mpr ⟨w', rfl, hh.hide Q_f Tau n₁ αs₁ τs₁ υs₁ ηs₁ ζ₁ φ₁ hr₁ hne⟩, hη⟩
  refine Env.insideFoldedHidingChain_iff_value.mpr ⟨b, out, ?_, ?_⟩
  · change (E.update π.pos out).bindings[π.pos]? = _
    rw [Env.bindings_update E π.pos out hb]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hb).1
  · rw [← hch β₀]
    exact hin'

/-- **A revealable position strictly below the normed `M` is revealable in the source** (round
    m599B; the twin of `EnvWrite.ffNorm_revealable_back_m590A`): the path down to `M` is kept by the
    write, `M`'s `deref` is revealable, the content's revealable paths go back across its VGE
    (`Value.VGE_m123D.revealableAlong_back_m590A`). -/
theorem EnvWrite.hideNorm_revealable_back_m599B {Δ : TyVarCtx} {Γh : BC.LftCtx} {A : BC.LftSet}
    {E E' : Env} {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w w' : Value} (hvge : Value.VGE_m123D D Δ Γh A w w')
    (hr : EnvRead E π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hw : EnvWrite E π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') E') {R' : PathElems}
    (h : E'.RevealablePath (π ++ (PathElem.deref :: R'))) : E.RevealablePath (π ++ (PathElem.deref :: R')) := by
  have hnext : ∀ (e₁ : PathElem) (S : PathElems), π ≠ π ++ (e₁ :: S) := fun e₁ S he => by
    have := congrArg (fun π : Path => π.projs.length) he
    change π.projs.length = (π.projs ++ e₁ :: S).length at this
    simp only [List.length_append, List.length_cons] at this
    omega
  obtain ⟨x, v, hv, hrv⟩ := h
  have hrd' : Read v π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') := by
    cases hw.read_written with
    | base hl₂ hr₂ =>
        have hl₃ : E'.lookup π.pos = some v := by
          change E'.bindings[π.pos]? = _ at hv
          simp [Env.lookup, hv]
        rw [hl₃] at hl₂
        cases hl₂
        exact hr₂
  change v.RevealableAlong (π.projs ++ .deref :: R') at hrv
  obtain ⟨hrvπ, hrvK⟩ := (Read.revealableAlong_append hrd' (PathElem.deref :: R')).mp hrv
  obtain ⟨x₀, v₀, hv₀, hrv₀⟩ := (hw.revealablePath_iff π hnext).mp ⟨x, v, hv, hrvπ⟩
  have hrd : Read v₀ π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    cases hr with
    | base hl₂ hr₂ =>
        have hl₃ : E.lookup π.pos = some v₀ := by
          change E.bindings[π.pos]? = _ at hv₀
          simp [Env.lookup, hv₀]
        rw [hl₃] at hl₂
        cases hl₂
        exact hr₂
  refine ⟨x₀, v₀, hv₀, ?_⟩
  change v₀.RevealableAlong (π.projs ++ .deref :: R')
  obtain ⟨c', hc', hpc⟩ := Value.revealableAlong_cons.mp hrvK
  have hc'' : c' = w' := by
    simpa [Value.revealableChildAt, Value.upToFoldedChildAt] using hc'.symm
  subst hc''
  exact (Read.revealableAlong_append hrd (PathElem.deref :: R')).mpr ⟨hrv₀,
    Value.revealableAlong_cons.mpr ⟨w, by simp [Value.revealableChildAt, Value.upToFoldedChildAt],
      hvge.revealableAlong_back_m590A R' hpc⟩⟩

/-! ## FKS v2 across the HIDE-NORM write -/

private theorem Env.fksHasType_of_toBC_m599B {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {v v₀ : Value} {τ : BC.Ty} (he : v.toBC = v₀.toBC) (ht : HasType D Δ Γ₀ ∅ v₀ τ) :
    HasType D Δ Γ₀ ∅ v τ := by
  unfold HasType at ht ⊢
  rw [he]
  exact ht

/-- **`frozen_kill_steps` v2 across a HIDE-NORM write** (round m599B; the twin of
    `Env.FrozenKillStepsHeld2.ffNormWrite_m590A`): the normed `M` itself owes its FULL form (`hfull`,
    `α = none`); a borrow strictly below it is a borrow of the old content with the same header whose
    content typings transfer (`EnvWrite.hideNorm_mb_back_m599B`), its folds hiding a chain kept
    (`EnvWrite.hideNorm_hidingChain_fwd_m599B`) and its live premise going back
    (`EnvWrite.hideNorm_revealable_back_m599B`); the others are at a kept position, with the same
    content or, for a borrow crossed by `π`, as `hcross` says. -/
theorem Env.FrozenKillStepsHeld2.hideNormWrite_m599B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {A : BC.LftSet} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w w' : Value}
    (hf : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω)
    (hh : Value.LeafRel_m531A D Δ (Env.hctx Γ Ω) w w')
    (hvge : Value.VGE_m123D D Δ (Env.hctx Γ Ω) A w w')
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hw : EnvWrite Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') Ω')
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors)
    (hnvπ : ¬ Ω.VisiblePath π) (hcurπ : ¬ Ω.OutsideCurFrame π)
    (hfull : HasType D Δ (Env.hctx Γ Ω) ∅ w' τ_p)
    (hcross : ∀ (q : Path) (P₂ : PathElems) (ℓ' : LoanId) (β₀ : Lifetime) (β : Option Lifetime)
      (σ_0 σ : BC.Ty) (u u' : Value), EnvRead Ω q (.mutBorrow ℓ' β₀ β σ_0 σ u) →
      π = q ++ (PathElem.deref :: P₂) →
      Write u P₂ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') u' →
        u'.toBC = u.toBC ∨ (¬ Env.FksSubject Γ Ω q β₀ ∧
          (¬ Ω.OutsideCurFrame q ∨ Value.CrossTransfer D Δ (Env.hctx Γ Ω) u u' σ)) ∨
        (¬ Ω.OutsideCurFrame q ∧ Ω.InsideFoldedHidingChain q β₀)) :
    Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω' := by
  obtain ⟨hlen, hP', hch⟩ := Call.wrapAt_envFacts (Γ := Γ) hw hhid hanc
  have hu : Ω'.upConstraints = Ω.upConstraints := by
    obtain ⟨-, -, rfl⟩ := hw
    rfl
  have hK : Env.hctx Γ Ω' = Env.hctx Γ Ω :=
    Env.hctx_congr (fun x => by rw [hhid]) (fun q => by rw [hanc]) hu
  have hM := hf.main
  have hO := hf.outer
  have hnvb : ∀ T : PathElems, ¬ Ω.VisiblePath (π ++ T) := by
    rintro T ⟨x, v, hv, hvis⟩
    apply hnvπ
    refine ⟨x, v, hv, ?_⟩
    obtain ⟨hl, hrd⟩ := hr
    have hl' : Ω.lookup π.pos = some v := by
      change Ω.bindings[π.pos]? = _ at hv
      simp [Env.lookup, hv]
    obtain rfl := Option.some.inj (hl'.symm.trans hl)
    change v.VisibleAlong (π.projs ++ T) at hvis
    exact ((Read.visibleAlong_append hrd _).mp hvis).1
  have hout' : ∀ q, Ω'.OutsideCurFrame q → Ω.OutsideCurFrame q := fun q h => by
    unfold Env.OutsideCurFrame at h ⊢
    rw [← hlen]
    exact h
  refine .of_parts (fun q ℓ' β₀ β τ0 τp u hx hnv hc hhc => ?_)
    (fun q ℓ' β₀ b' τ0 τp u ⟨hx, hnv, ho, hh', hhb', hfz⟩ => ?_)
  · rcases EnvWrite.hideNorm_mb_back_m599B hh hr hw hx with ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨R', rfl, u₀, hx₀, htr⟩ | ⟨hq, -, u₀, hx₀, hw₀⟩
    · rw [hK]
      exact ⟨fun _ => hfull, fun h => (h rfl).elim⟩
    · have hc₀ := Env.wrapAt_subject (q' := π ++ (PathElem.deref :: R')) hhid hP' hlen rfl hc
      have hhc₀ : ¬ Ω.InsideFoldedHidingChain (π ++ (PathElem.deref :: R')) β₀ := fun hi =>
        hhc (EnvWrite.hideNorm_hidingChain_fwd_m599B hh hr hw hch hi)
      have hβ₀ : β₀ ∈ Ω.hidden.toFinset := by
        rcases hc₀ with h₀ | ⟨ho₀, -⟩
        · exact (Finset.mem_sdiff.mp h₀).1
        · exact absurd ho₀ hcurπ
      obtain ⟨h₁, h₂⟩ := hM _ ℓ' β₀ β τ0 τp u₀ hx₀ (hnvb _) hc₀ hhc₀
      rw [hK]
      refine ⟨fun hlp => (htr none τp).1 (h₁ (hlp.imp_right fun hl' => ?_)),
        fun hβ => (htr (some β₀) τp).2 (h₂ hβ)⟩
      rcases hl' with hi | hi | ⟨-, hr' | hr'⟩
      · exact .inr (.inr ⟨hβ₀, .inl (EnvWrite.hideNorm_revealable_back_m599B hvge hr hw
          hi.revealablePath)⟩)
      · exact absurd hi Env.not_insideFoldedNotHidingHeld_zero
      · exact .inr (.inr ⟨hβ₀, .inl (EnvWrite.hideNorm_revealable_back_m599B hvge hr hw hr')⟩)
      · exact absurd hr' Env.not_revealablePathHeld_zero
    · obtain ⟨hpi, hph, hpn, hpr⟩ := Env.posKept_of_write hw q hq
      have hc₀ : Env.FksSubject Γ Ω q β₀ := Env.wrapAt_subject hhid hP' hlen rfl hc
      have hhc₀ : ¬ Ω.InsideFoldedHidingChain q β₀ := fun hi =>
        hhc (Env.InsideFoldedHidingChain.transport (fun η hη => (hch β₀) ▸ hη) hph hi)
      obtain ⟨h₁, h₂⟩ := hM q ℓ' β₀ β τ0 τp u₀ hx₀ (hpi hnv) hc₀ hhc₀
      have he : u.toBC = u₀.toBC := by
        rcases hw₀ with rfl | ⟨P₂, hπ, hwr⟩
        · rfl
        · rcases hcross q P₂ ℓ' β₀ β τ0 τp u₀ u hx₀ hπ hwr with he | ⟨hns, -⟩ | ⟨-, hic⟩
          · exact he
          · exact absurd hc₀ hns
          · exact absurd hic hhc₀
      rw [hK]
      refine ⟨fun hlp => Env.fksHasType_of_toBC_m599B he (h₁ (hlp.imp_right fun hl' => ?_)),
        fun hβ => Env.fksHasType_of_toBC_m599B he (h₂ hβ)⟩
      rcases hl' with hl' | hl' | ⟨hh'', hl' | hl'⟩
      · exact .inl (hpn β₀ hl')
      · exact absurd hl' Env.not_insideFoldedNotHidingHeld_zero
      · exact .inr (.inr ⟨by rwa [hhid] at hh'', .inl (hpr hl')⟩)
      · exact absurd hl' Env.not_revealablePathHeld_zero
  · rcases EnvWrite.hideNorm_mb_back_m599B hh hr hw hx with ⟨-, h0, -, -⟩ |
      ⟨R', rfl, u₀, hx₀, htr⟩ | ⟨hq, -, u₀, hx₀, hw₀⟩
    · cases h0
    · exact absurd (hout' _ ho) hcurπ
    · obtain ⟨hpi, -, -, -⟩ := Env.posKept_of_write hw q hq
      have hO₀ := hO q ℓ' β₀ b' τ0 τp u₀
        ⟨hx₀, hpi hnv, hout' q ho, by rwa [hhid] at hh', by rwa [hhid] at hhb', hfz⟩
      rw [hK]
      rcases hw₀ with rfl | ⟨P₂, hπ, hwr⟩
      · exact hO₀
      · rcases hcross q P₂ ℓ' β₀ (some b') τ0 τp u₀ u hx₀ hπ hwr with he | ⟨-, hcur | htr⟩ |
          ⟨hcur, -⟩
        · exact Env.fksHasType_of_toBC_m599B he hO₀
        · exact absurd (hout' q ho) hcur
        · exact htr _ (BC.Ctx.Le.kill_self _ _) hO₀
        · exact absurd (hout' q ho) hcur

/-! ## The variable payloads, the End-exit kit, the dead-region protection -/

/-- **The variable payloads across a HIDE-NORM write**: those below the normed `M` are payloads of
    its old content (the contents' interface keeps them), the others are kept, and no payload lies
    above the write position (no `var` on its path). -/
theorem EnvWrite.hideNorm_var_back_m599B {Δ : TyVarCtx} {Γh : BC.LftCtx} {E E' : Env} {π : Path}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w w' : Value}
    (hh : Value.LeafRel_m531A D Δ Γh w w')
    (hr : EnvRead E π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hw : EnvWrite E π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') E')
    (hvar : PathElem.var ∉ π.projs) {ρ : Path} {name : String} {v : Value}
    (hx : EnvRead E' ρ (.var name v)) : ∃ ρ', EnvRead E ρ' (.var name v) := by
  rcases hw.read_cases hx with ⟨-, hx₀⟩ | ⟨S, rfl, hn⟩ | ⟨S, hS, hSne, u', -, hwu⟩
  · exact ⟨_, hx₀⟩
  · cases S with
    | nil => cases hn.det (.base rfl rfl)
    | cons e R' =>
        obtain ⟨c₁, hc₁, hR'⟩ := Read.cons_iff.mp hn
        cases e with
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hc₁
            subst hc₁
            have hy := hh.var R' name v hR'
            obtain ⟨p, P⟩ := π
            exact ⟨_, EnvRead.append hr (show Read (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w)
              (.deref :: R') (.var name v) from Read.cons_iff.mpr ⟨w, rfl, hy⟩)⟩
        | var | loan | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hc₁
  · exfalso
    cases S with
    | nil => exact hSne rfl
    | cons e S =>
        have he := Write.var_head hwu
        subst he
        apply hvar
        have hp := congrArg Path.projs hS
        simp only [Path.append_projs] at hp
        rw [hp]
        simp

/-- **The End-exit kit across a HIDE-NORM write** (round m599B): a pinned borrow of the normed `M`
    is one of its old content's, with the same content; the anchors of the content are kept; a
    forget-flagged fold of the normed `M` is one of its old content's. -/
theorem Env.ExitKit.hideNormWrite_m599B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w w' : Value}
    (hk : Env.ExitKit D Δ Γ Ω) (hh : Value.LeafRel_m531A D Δ (Env.hctx Γ Ω) w w')
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hw : EnvWrite Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') Ω')
    (hK : Env.hctx Γ Ω' = Env.hctx Γ Ω) : Env.ExitKit D Δ Γ Ω' := by
  have hpc := hk.pmbAnchorsHidden.envRead hr
  refine ⟨hk.pmbAnchorsHidden.envWrite hw hr (by rw [hK]) ?_ (fun _ hd => ?_),
    Env.PhiFoldExists.envWrite_reads hk.phiFoldExists hw ?_⟩
  · intro Q ℓ' β₀ β τ0 τp τc u hq hβ
    cases Q with
    | nil => cases hq.det (.base rfl rfl)
    | cons e Q =>
        obtain ⟨c₁, hc₁, hQ⟩ := Read.cons_iff.mp hq
        cases e with
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hc₁
            subst hc₁
            obtain ⟨τc₀, hy₀⟩ := hh.pmb Q ℓ' β₀ β τ0 τp τc u hQ
            exact hpc (.deref :: Q) ℓ' β₀ β τ0 τp τc₀ u (Read.cons_iff.mpr ⟨w, rfl, hy₀⟩) hβ
        | var | loan | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hc₁
  · have ha := (hh.anchors (Env.hctx Γ Ω)).1
    simp only [Value.AnchorsDead] at hd ha ⊢
    exact ha hd
  · intro Q T' m cons hdr τs' vs'' ηs ζ hq
    cases Q with
    | nil => cases hq.det (.base rfl rfl)
    | cons e Q =>
        obtain ⟨c₁, hc₁, hQ⟩ := Read.cons_iff.mp hq
        cases e with
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hc₁
            subst hc₁
            have hy₀ := hh.phi Q T' m cons hdr τs' vs'' ηs ζ hQ
            cases hr with
            | base hl hrc =>
                exact hk.phiFoldExists (π := π ++ (PathElem.deref :: Q))
                  (.base hl (hrc.append (Read.cons_iff.mpr ⟨w, rfl, hy₀⟩)))
        | var | loan | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hc₁

/-- **`Env.ArlDeadRegionProtOn` across a HIDE-NORM write** (round m599B; the twin of
    `Env.ArlDeadRegionProtOn.ffNormWrite_m590A`): the activated reserved loan is visible, so not at or
    below the invisible written position, and read back with its content possibly rewritten; the
    subject borrow (a LIVE view) is not the normed `M`; it is read back as in m453B, or — strictly
    below `M` — as the old content's borrow at the same position (the contents' interface), its pin
    path going back across the content's VGE. -/
theorem Env.ArlDeadRegionProtOn.hideNormWrite_m599B {S : String → Prop} {K : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {Δ : TyVarCtx} {Γh : BC.LftCtx} {A : BC.LftSet} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w w' : Value}
    (h : Env.ArlDeadRegionProtOn S K Ω)
    (hh : Value.LeafRel_m531A D Δ Γh w w')
    (hvge : Value.VGE_m123D D Δ Γh A w w')
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hw : EnvWrite Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') Ω')
    (hpaπ : ∀ v, Ω.lookup π.pos = some v → v.PinAlong π.projs)
    (hnvπ : ∀ v, Ω.lookup π.pos = some v → ¬ v.VisibleAlong π.projs)
    (hK : Env.hctx K Ω' = Env.hctx K Ω) (hhid : Ω'.hidden = Ω.hidden)
    (hP : Env.prot K Ω' = Env.prot K Ω) : Env.ArlDeadRegionProtOn S K Ω' := by
  intro i x root' Q R a τ_p₁ τ_c₁ β τ_f c ℓ' β₀ α' σ_0 σ u b τ'_p τ'_c hi hget hSx hvis hrK hrM
    hpa hst hb hh'
  rw [hP]
  rw [hK] at hb
  rw [hhid] at hh'
  obtain ⟨hl, hwr, hΩ⟩ := hw
  rename_i root₀ out
  subst hΩ
  obtain ⟨⟨b₀, r₀⟩, hget₀, hr₀e⟩ := Option.map_eq_some_iff.mp hl
  change r₀ = root₀ at hr₀e
  subst hr₀e
  have hlen := Env.curFrame_bindings_length_update Ω π.pos out
  rw [hlen] at hi
  have hbind := Env.bindings_update Ω π.pos out hget₀
  rw [hbind] at hget
  by_cases hpos : i = π.pos
  · subst hpos
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget₀).1] at hget
    simp only [Option.some.injEq, Prod.mk.injEq] at hget
    obtain ⟨rfl, rfl⟩ := hget
    have hro : Read r₀ π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
      cases hr with
      | base hl' hr' =>
          rw [hl] at hl'
          cases hl'
          exact hr'
    have hnv₀ := hnvπ r₀ hl
    have hQ : ∀ U, Q ≠ π.projs ++ U := by
      intro U hU
      subst hU
      have h₁ := ((Read.visibleAlong_append hwr.readback U).mp hvis).1
      refine hnv₀ ((hwr.visibleAlong_iff π.projs fun e U' he => ?_).mp h₁)
      have := congrArg List.length he
      simp only [List.length_append, List.length_cons] at this
      omega
    obtain ⟨rK, hrK₀, hrelK⟩ := hwr.read_back_nonext hro hQ hrK
    obtain ⟨c₀, hc₀⟩ : ∃ c₀, rK = .activatedResLoan a τ_p₁ τ_c₁ β τ_f c₀ := by
      rcases hrelK with rfl | ⟨T', -, hwT, -⟩
      · exact ⟨c, rfl⟩
      · cases T' with
        | nil => cases Read.det hwT.readback (.base rfl rfl)
        | cons e T' => exact Write.cons_inv_activatedResLoan hwT
    subst hc₀
    have hvis₀ : r₀.VisibleAlong Q := (hwr.visibleAlong_nonext hQ).mp hvis
    by_cases hS : ∀ U, Q ++ .loan :: .loan :: R ≠ π.projs ++ U
    · obtain ⟨rM, hrM₀, hrelM⟩ := hwr.read_back_nonext hro hS hrM
      obtain ⟨u₀, rfl⟩ : ∃ u₀, rM = .mutBorrow ℓ' β₀ (some α') σ_0 σ u₀ := by
        rcases hrelM with rfl | ⟨T', hT', hwT, -⟩
        · exact ⟨u, rfl⟩
        · cases T' with
          | nil => exact (hS [] (by rw [hT']; simp)).elim
          | cons e T' =>
              obtain ⟨w₀, he, -, -⟩ := Write.cons_inv_mutBorrow hwT
              exact ⟨w₀, he⟩
      exact h π.pos x r₀ Q R a τ_p₁ τ_c₁ β τ_f c₀ ℓ' β₀ α' σ_0 σ u₀ b τ'_p τ'_c hi hget₀ hSx
        hvis₀ hrK₀ hrM₀ (hwr.pinAlong_back hpa hS) hst hb hh'
    · push Not at hS
      obtain ⟨U, hU⟩ := hS
      rw [hU] at hpa hrM
      cases U with
      | nil =>
          rw [List.append_nil] at hrM
          cases Read.det hwr.readback hrM
      | cons e U =>
          obtain ⟨m, hm, hmU⟩ := Read.split hrM
          obtain rfl := Read.det hm hwr.readback
          obtain ⟨c₁, hc₁, hU'⟩ := Read.cons_iff.mp hmU
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc₁
              subst hc₁
              obtain ⟨u₀, hu₀, -⟩ := hh.mb U ℓ' β₀ (some α') σ_0 σ u hU'
              have hrM₀ : Read r₀ (π.projs ++ .deref :: U)
                  (.mutBorrow ℓ' β₀ (some α') σ_0 σ u₀) :=
                hro.append (Read.cons_iff.mpr ⟨w, rfl, hu₀⟩)
              have hpM : (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w').PinAlong (.deref :: U) :=
                hpa.append_left hwr.readback
              obtain ⟨d, hd, hdU⟩ := Value.pinAlong_cons.mp hpM
              simp only [Value.pinChildAt, Option.some.injEq] at hd
              subst hd
              have hpaK : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).PinAlong (.deref :: U) :=
                Value.pinAlong_cons.mpr ⟨w, rfl, hvge.pinAlong_back_m590A U hdU⟩
              have hpa₀ : r₀.PinAlong (π.projs ++ .deref :: U) :=
                Value.PinAlong.append_read hpaK (hpaπ r₀ hl) hro
              rw [← hU] at hrM₀ hpa₀
              exact h π.pos x r₀ Q R a τ_p₁ τ_c₁ β τ_f c₀ ℓ' β₀ α' σ_0 σ u₀ b τ'_p τ'_c hi hget₀
                hSx hvis₀ hrK₀ hrM₀ hpa₀ hst hb hh'
          | var | loan | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hc₁
  · rw [List.getElem?_set_ne (Ne.symm hpos)] at hget
    exact h i x root' Q R a τ_p₁ τ_c₁ β τ_f c ℓ' β₀ α' σ_0 σ u b τ'_p τ'_c hi hget hSx hvis hrK
      hrM hpa hst hb hh'

/-! ## The facts of HIDE-NORM at the exit -/

/-- **HIDE-NORM at the exit keeps `sim_inv` with pins pending and the End-exit carries** (round
    m599B; the twin of `Env.ExitFFNormStep_m590A.facts`): the Reorg-Subtype
    (`Env.ExitHideNormStep_m599B.reorg`), the FKS-free core (`Env.RetargetFacts.updateCur`), FKS v2
    (`Env.FrozenKillStepsHeld2.hideNormWrite_m599B`: the normed `M` by its full form, every crossed
    borrow classified by (CF)), the pin premises (`Env.EndPinPremises.containerWrite`), the variable
    payloads, the End-exit kit, the dead-region protection, the outer frames untouched. -/
theorem Env.ExitHideNormStep_m599B.facts {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariantPending D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (h : Env.ExitHideNormStep_m599B D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantPending D Δ Γ Ω' ∧ Env.EndPinPremises D Δ Γ Ω' ∧
      Ω'.toBC = Ω.toBC ∧ Call.FrameTransport Ω.outFrames Ω'.outFrames ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors ∧
      (∀ {ρ : Path} {name : String} {w : Value},
        EnvRead Ω' ρ (.var name w) → ∃ ρ', EnvRead Ω ρ' (.var name w)) ∧
      (Env.ExitKit D Δ Γ Ω → Env.ExitKit D Δ Γ Ω') ∧
      (∀ S, Env.ArlDeadRegionProtOn S Γ Ω → Env.ArlDeadRegionProtOn S Γ Ω') ∧
      (∀ L Φ : Nat → Finset Lifetime, (∀ k a, a ∈ L k → a ∈ Γ.frozen) →
        Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω') ∧
      ∀ L Φ : Nat → Finset Lifetime,
        Env.TrackedUncrossable D L Φ Ω → Env.TrackedUncrossable D L Φ Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨hr, -, -, -, hto, hb, hh, ha⟩ := h.reorg hwf hhw hinv.borrowDepAcyclic hinv.closedCycles
  obtain ⟨i, x, root, out, Q, e, P, K, K', ℓ, α₀, a, τ_p_0, τ_p, w, w', A, hget, hi, hpa, hrK, hct,
    hrM, hwM, hwK, hv, hwfw, -, -, hto₀, hct', hfull, hcf, -, -, -, rfl⟩ := h
  obtain ⟨hrAll, hwAll⟩ := Env.ExitHideNormStep_m599B.readWrite hrK hrM hwM hwK
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hW : root.FoldedSpineAlong (Q ++ e :: P) := Value.PinAlong.foldedSpine _ hpa
  have hto' : out.toBC = root.toBC := hwK.toBC_congr hrK hto₀
  have hresM : (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).ResKept
      (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') := fun r hr' => by
    have h' := hv.resKept r (by simpa [Value.resFalseLoans] using hr')
    simpa [Value.resFalseLoans] using h'
  have hres : root.ResKept out := Write.resKept_of_kept hwAll hrAll hresM
  have hcore := (Env.RetargetFacts.updateCur hhw hinv.outerRevealedCovered hget hi hb hh hto'
    hres).simInvariantCore hinv.toCore
  have hout : (Ω.update i out).outFrames = Ω.outFrames := Env.outFrames_update_of_lt Ω i out hi
  have hEr : EnvRead Ω ⟨i, Q ++ e :: P⟩ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := .base hl hrAll
  have hew : EnvWrite Ω ⟨i, Q ++ e :: P⟩ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w')
      (Ω.update i out) := .base hl hwAll rfl
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun z => by rw [hh]) fun q => by rw [ha]
  have hP' : Env.prot Γ (Ω.update i out) = Env.prot Γ Ω :=
    Env.prot_congr_perm rfl fun q => by rw [ha]
  have hnvW : ¬ root.VisibleAlong (Q ++ e :: P) := fun hvis => by
    have hu := ((Read.visibleAlong_append hrK _).mp hvis).2
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hu
    rw [hct.visibleChildAt_none] at hd
    cases hd
  have hnvπ : ¬ Ω.VisiblePath ⟨i, Q ++ e :: P⟩ := by
    rintro ⟨x', v, hv', hvis⟩
    change Ω.bindings[i]? = _ at hv'
    rw [hget] at hv'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv')
    exact hnvW hvis
  have hcurπ : ¬ Ω.OutsideCurFrame ⟨i, Q ++ e :: P⟩ := by
    unfold Env.OutsideCurFrame
    exact Nat.not_le.mpr hi
  have hlr : Value.LeafRel_m531A D Δ (Env.hctx Γ Ω) w w' :=
    Value.VGE_m123D.leafRel_m531A hD hv hwfw
  have hcross : ∀ (q : Path) (P₂ : PathElems) (ℓ' : LoanId) (β₀ : Lifetime)
      (β : Option Lifetime) (σ_0 σ : BC.Ty) (u u' : Value),
      EnvRead Ω q (.mutBorrow ℓ' β₀ β σ_0 σ u) →
      (⟨i, Q ++ e :: P⟩ : Path) = q ++ (PathElem.deref :: P₂) →
      Write u P₂ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') u' →
        u'.toBC = u.toBC ∨ (¬ Env.FksSubject Γ Ω q β₀ ∧
          (¬ Ω.OutsideCurFrame q ∨ Value.CrossTransfer D Δ (Env.hctx Γ Ω) u u' σ)) ∨
        (¬ Ω.OutsideCurFrame q ∧ Ω.InsideFoldedHidingChain q β₀) := by
    intro q P₂ ℓ' β₀ β σ_0 σ u u' hxq hq _
    have hqcur : ¬ Ω.OutsideCurFrame q := by
      unfold Env.OutsideCurFrame
      rw [show q.pos = i from (congrArg Path.pos hq).symm]
      omega
    rcases hcf.cross_m350B hq (List.cons_ne_nil _ _) hxq hqcur with ⟨h₁, h₂⟩ | hic
    · exact .inr (.inl ⟨h₁, .inl h₂⟩)
    · exact .inr (.inr ⟨hqcur, hic⟩)
  have hres₁ := hinv.frozenKillSteps2.real.hideNormWrite_m599B hlr hv hEr hew hh ha hnvπ hcurπ
    hfull hcross
  refine ⟨hr, hcore.toPending hres₁.1.v1 (.ofReal hres₁),
    hpre.containerWrite hget hrK hwK hto₀ (fun e' => hct'.visibleChildAt_none e') hh ha,
    Env.toBC_update_of_toBC hl hto', Call.FrameTransport.of_outFrames_eq hout, hh, ha,
    fun hx => EnvWrite.hideNorm_var_back_m599B hlr hEr hew hW.var_bot_not_mem.1 hx,
    fun hk => hk.hideNormWrite_m599B hlr hEr hew hK,
    fun S hS => hS.hideNormWrite_m599B hlr hv hEr hew
      (fun v hv' => by
        rw [hl] at hv'
        cases hv'
        exact hpa)
      (fun v hv' => by
        rw [hl] at hv'
        cases hv'
        exact hnvW) hK hh hP',
    fun L Φ _ => Call.Env.KillCarry.of_outFrames_eq hout (fun a h => by rwa [hh] at h)
      (fun p hp => by rwa [ha])
      (Env.hctx_up_of_sub (Finset.Subset.refl _) (fun a ha' => .inl (by rwa [hh]))
        (fun _ _ hl hnh => ⟨hl, fun h' => hnh (by rwa [hh] at h')⟩)),
    fun L Φ hP3 => hP3.update_cur_m453B hget hi⟩

/-! ## HIDE-NORM exists at the activated leftover (L5) with `M`'s full form or a dead-good stored type -/

/-- **HIDE-NORM at an (L5) state** (round m599B): in the current frame, at an HbvNF datum of the
    activated node `u` read at `Q` (content `c`, the violator `M` at the `SLPathFP` path `S` of `c`,
    the hidden lifetimes `Hd`), with (CF) at `M`'s position and `M`'s FULL form — round m621B: or
    the node's stored type dead-good (`M599B.hideNormDataDC_m621B`) —, the step exists
    (`M599B.hideNormData` for the VGE and the content's re-check; the container's node subtyping
    `Subtype.actSet` over the content's `Subtype.write_spine`; the full form of `w'` by
    `Value.VGE_m123D.viewDown`), and leaves `M` normed, invisible, at its pin path, with the full
    form of its new content. -/
theorem Env.exitHideNorm_act_m599B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hcore : Env.SimInvariantCore D Δ Γ Ω) {π : Path} {x : String} {root : Value}
    (hget : Ω.bindings[π.pos]? = some (.named x, root)) (hcur : π.pos < Ω.curFrame.bindings.length)
    (hpa : root.PinAlong π.projs) (hcf : Env.CrossNonSubj_m230I Γ Ω π)
    {Q S : PathElems} {S' : BC.PathElems} {u c : Value} {τ_s : BC.Ty} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hπ : π.projs = Q ++ .loan :: S) (hrK : Read root Q u) (hs : u.actStored = some τ_s)
    (hc : u.childAt .loan = some c) (hsS : c.SLPathFP S S')
    (hrM : Read root π.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hnf : Env.HbvNFTr_m565B D Δ.toBC (Env.hctx Γ Ω) (· ∈ Ω.hidden)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c.toBC τ_s S'
      (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC a)
    (hfull : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ w.toBC τ_p ∨
      BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω) τ_s)
    (hnarl : ∀ a' τ_p₁ τ_c₁ β τ_f c₀, u ≠ .activatedResLoan a' τ_p₁ τ_c₁ β τ_f c₀) :
    ∃ (out w' : Value), Env.ExitHideNormStep_m599B D Δ Γ Ω (Ω.update π.pos out) ∧
      Read out π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') ∧ out.PinAlong π.projs ∧
      ¬ out.VisibleAlong π.projs ∧ BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ w'.toBC τ_p := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hcore.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hpa' : root.PinAlong (Q ++ .loan :: S) := hπ ▸ hpa
  have hQ : root.FoldedSpineAlong Q :=
    Value.PinAlong.foldedSpine Q (Value.PinAlong.prefix (B := .loan :: S) hpa')
  have hrc : Read c S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
    have hr := hrM
    rw [hπ] at hr
    obtain ⟨y, hy, hyr⟩ := hr.split
    cases Read.det hy hrK
    obtain ⟨c₁, hc₁, hcr⟩ := Read.cons_iff.mp hyr
    rw [hc] at hc₁
    cases hc₁
    exact hcr
  have hwfK : u.WellFormed D Δ Γh ΑK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfc : c.WellFormed D Δ Γh ΑK := Value.actStored_wellFormed hs hc hwfK
  have hP : c.LoanSpineAlong false S := hsS.loanSpine
  have hrf : EnvRead Ω ⟨π.pos, Q ++ [.loan]⟩ c :=
    EnvRead.append (EnvRead.base (π := ⟨π.pos, Q⟩) hl hrK) (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
  have hHLf : c.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  have hrwE : EnvRead Ω ⟨π.pos, π.projs ++ [.deref]⟩ w :=
    EnvRead.append (EnvRead.base (π := ⟨π.pos, π.projs⟩) hl hrM)
      (Read.cons_iff.mpr ⟨w, rfl, .base rfl rfl⟩)
  have hHLw : w.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrwE.hidden_subset η hη))
  have hHd : ∀ γ, γ ∈ Ω.hidden → γ ∈ Γh.live := fun γ hγ =>
    (Env.hctx_live_mem_iff Γ Ω γ).mpr (.inr hγ)
  obtain ⟨w', c', hv, hwP, hre, hfull'⟩ := M599B.hideNormDataF_m621B hD hHd hwfc hsS hrc hHLw hnf hfull
  have hcwf := Value.WellFormed.read_at_spine hrc hwfc (Value.LoanSpineAlong.foldedSpine S hP)
  obtain ⟨-, hcM, hpp0, hwfw, hτp⟩ := hcwf
  have hwfw' := hv.wf hD hwfw hHLw
  have hsubf : Subtype D Δ Γh ΑK Ω.loanSet c c' :=
    Subtype.write_spine hD S hP (fun h => by cases h) hwfc hrc hwP hrf.loanSet_subset
      fun _ _ => .mutBorrow rfl rfl (BC.LftLe.deadLe (.emptyDead rfl)) .refl (hv.subtype _)
  have hnwf : (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w').WellFormed D Δ Γh
      (Value.alphaAt Γh ΑK c S) := by
    refine ⟨BC.LftLe.deadLe (.emptyDead rfl), ?_, hpp0, hwfw', hτp⟩
    simp only [CompatType] at hcM ⊢
    exact BC.Compat.trans (BC.Compat.symm (hv.compat hD hwfw)) hcM
  have hwff' : c'.WellFormed D Δ Γh ΑK :=
    hwP.wellFormed_strict hwfc (hwfc.subtype (hHL := hHLf) hD hsubf) hnwf
  have hwfK' : (u.actSet c').WellFormed D Δ Γh ΑK := Value.WellFormed.actSet hs hwfK hwff' hre
  obtain ⟨out, hwK⟩ := read_write_exists hrK (u.actSet c')
  obtain ⟨hrAll, hwAll, hru, hwu, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  obtain ⟨hct, hct'⟩ := Value.actStored_contentContainer hs c'
  refine ⟨out, w', ⟨π.pos, x, root, out, Q, .loan, S, u, u.actSet c', ℓ, α₀, a, τ_p_0, τ_p, w, w',
    _, hget, hcur, hpa', hrK, hct, hru, hwu, hwK, hv, hwfw,
    Subtype.actSet hs hc hwfK hsubf hre, hwfK', Value.actStored_toBC hs c', hct', hfull',
    hπ ▸ hcf, hnarl, ?_, ⟨c, S', hc, hsS⟩, rfl⟩, hπ ▸ hwAll.readback,
    hπ ▸ Write.pinAlong hwAll hpa', ?_, hfull'⟩
  · intro a' τ_p₁ τ_c₁ β τ_f c₀ he
    cases u with
    | activatedResBorrow => cases he
    | activatedResLoan => exact hnarl _ _ _ _ _ _ rfl
    | _ => simp [Value.actStored] at hs
  rw [hπ]
  intro hvis
  have hu := ((Read.visibleAlong_append hwK.readback _).mp hvis).2
  obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hu
  rw [hct'.visibleChildAt_none] at hd
  cases hd

/-! ## The counts and the walk's terminal outcome -/

/-- **HIDE-NORM keeps `rlTrueCount` and does not raise `openMbCount`** (round m599B): a VGE keeps
    the live reservations (`Value.VGE_m123D.rlTrueCount_eq_m561A`) and does not raise the open
    borrows (the walk interface's counts); `M` is a mutable borrow on both sides. -/
theorem Env.ExitHideNormStep_m599B.counts {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hD : D.WellFormed) (h : Env.ExitHideNormStep_m599B D Δ Γ Ω Ω') :
    Ω'.rlTrueCount = Ω.rlTrueCount ∧ Ω'.openMbCount ≤ Ω.openMbCount := by
  obtain ⟨i, x, root, out, Q, e, P, K, K', ℓ, α₀, a, τ_p_0, τ_p, w, w', A, hget, -, hpa, hrK, -,
    hrM, hwM, hwK, hv, hwfw, -, -, -, -, -, -, -, -, -, rfl⟩ := h
  obtain ⟨hrAll, hwAll⟩ := Env.ExitHideNormStep_m599B.readWrite hrK hrM hwM hwK
  have hW : root.FoldedSpineAlong (Q ++ e :: P) := Value.PinAlong.foldedSpine _ hpa
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hs1 := hv.rlTrueCount_eq_m561A
  have hs2 := (Value.VGE_m123D.leafRel_m531A hD hv hwfw).counts.1
  have h1 := Write.rlTrueCount_add hwAll hrAll
  simp only [Value.rlTrueCount] at h1
  have henv := EnvWrite.rlTrueCount_add (π := ⟨i, []⟩) (nv := out) (.base hl (.base rfl rfl))
    (.base hl (Write.base rfl rfl) rfl)
  change (Ω.update i out).rlTrueCount + root.rlTrueCount = Ω.rlTrueCount + out.rlTrueCount
    at henv
  have h2 := Write.openMbCount_add hwAll hrAll hW.var_bot_not_mem.2 (Value.FoldedSpineAlong.noVml hW)
  simp only [Value.openMbCount] at h2
  have h2e := Env.openMbCount_update_add_m590A hget out
  exact ⟨by omega, by omega⟩

/-- Proof-only (round m599B): **the walk's terminal HIDE-NORM outcome** — a HIDE-NORM step, after
    which some mutable borrow at a pin path of a named binding is dead, invisible, with its FULL
    form (the normed `M`; the live step PINs it, `Env.exitLivePin`). -/
def Env.ExitHideNormOut_m599B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) :
    Prop :=
  Env.ExitHideNormStep_m599B D Δ Γ Ω Ω' ∧
    ∃ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty)
      (v_c : Value),
      Ω'.bindings[π.pos]? = some (.named x, root) ∧
      Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) ∧ root.PinAlong π.projs ∧
      ¬ root.VisibleAlong π.projs ∧ BC.Subtype D Δ.toBC (Env.hctx Γ Ω') ∅ v_c.toBC τ_p

/-- **The terminal outcome at an (L5) state with `M`'s full form or a dead-good stored type**
    (round m599B, m621B;
    `Env.exitHideNorm_act_m599B` read as `Env.ExitHideNormOut_m599B`). -/
theorem Env.exitHideNormOut_act_m599B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hcore : Env.SimInvariantCore D Δ Γ Ω) {π : Path} {x : String} {root : Value}
    (hget : Ω.bindings[π.pos]? = some (.named x, root)) (hcur : π.pos < Ω.curFrame.bindings.length)
    (hpa : root.PinAlong π.projs) (hcf : Env.CrossNonSubj_m230I Γ Ω π)
    {Q S : PathElems} {S' : BC.PathElems} {u c : Value} {τ_s : BC.Ty} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hπ : π.projs = Q ++ .loan :: S) (hrK : Read root Q u) (hs : u.actStored = some τ_s)
    (hc : u.childAt .loan = some c) (hsS : c.SLPathFP S S')
    (hrM : Read root π.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hnf : Env.HbvNFTr_m565B D Δ.toBC (Env.hctx Γ Ω) (· ∈ Ω.hidden)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c.toBC τ_s S'
      (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC a)
    (hfull : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ w.toBC τ_p ∨
      BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω) τ_s)
    (hnarl : ∀ a' τ_p₁ τ_c₁ β τ_f c₀, u ≠ .activatedResLoan a' τ_p₁ τ_c₁ β τ_f c₀) :
    ∃ Ω', Env.ExitHideNormOut_m599B D Δ Γ Ω Ω' := by
  obtain ⟨out, w', hstep, hrd, hpa', hnv, hfull'⟩ :=
    Env.exitHideNorm_act_m599B hcore hget hcur hpa hcf hπ hrK hs hc hsS hrM hnf hfull hnarl
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hcore.core.wellFormedAndLive
  obtain ⟨-, -, -, -, -, -, hh, ha⟩ :=
    hstep.reorg hwf hcore.hiddenWf hcore.borrowDepAcyclic hcore.closedCycles
  have hK : Env.hctx Γ (Ω.update π.pos out) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun z => by rw [hh]) fun q => by rw [ha]
  have hget' : (Ω.update π.pos out).bindings[π.pos]? = some (.named x, out) := by
    rw [Env.bindings_update Ω π.pos out hget]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1
  exact ⟨_, hstep, π, x, out, ℓ, α₀, τ_p_0, τ_p, w', hget', hrd, hpa', hnv, by rw [hK]; exact hfull'⟩

/-! ## HIDE-NORM exists at the fold leftover (L6) with `M`'s full form or a dead-good field type -/

/-- **HIDE-NORM at an (L6) state** (round m599B; the exit twin of m584A's
    `fold_pass_hideNormF_m584A`): in the current frame, at an HbvNF datum of the field `k` (value
    `f`, field type `F`) of the unanchored fold `K` read at `Q₁` (`M` at the `SLPathFP` path `Q` of
    `f`), with (CF) at `M`'s position and `M`'s FULL form — round m621B: or the field type `F`
    dead-good —, the step exists: the container's node
    subtyping is Subtype-Adt folded → folded (`Value.WellFormed.replaceFoldedField` over the field's
    `Subtype.write_spine`), the BC view kept (`Value.toBC_wrapFoldedField`). -/
theorem Env.exitHideNorm_fold_m599B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hcore : Env.SimInvariantCore D Δ Γ Ω) {π : Path} {x : String} {root : Value}
    (hget : Ω.bindings[π.pos]? = some (.named x, root)) (hcur : π.pos < Ω.curFrame.bindings.length)
    (hpa : root.PinAlong π.projs) (hcf : Env.CrossNonSubj_m230I Γ Ω π)
    {Q₁ Q : PathElems} {Q' : BC.PathElems} {k : Nat} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {f : Value} {T_d : BC.TypeDecl} {F : BC.Ty} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hπ : π.projs = Q₁ ++ .field k :: Q)
    (hrK : Read root Q₁ (.adt T n false (some (αs, θ)) τs vs ηs none φ))
    (hf : vs[k]? = some f) (hsS : f.SLPathFP Q Q') (hT : D.HasTypeDecl T T_d)
    (hF : (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some F)
    (hrM : Read root π.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hnf : Env.HbvNFTr_m565B D Δ.toBC (Env.hctx Γ Ω) (· ∈ Ω.hidden)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₁) f.toBC F Q'
      (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC a)
    (hfull : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ w.toBC τ_p ∨
      BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω) F) :
    ∃ (out w' : Value), Env.ExitHideNormStep_m599B D Δ Γ Ω (Ω.update π.pos out) ∧
      Read out π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') ∧ out.PinAlong π.projs ∧
      ¬ out.VisibleAlong π.projs ∧ BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ w'.toBC τ_p := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hcore.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q₁
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hpa' : root.PinAlong (Q₁ ++ .field k :: Q) := hπ ▸ hpa
  have hQ : root.FoldedSpineAlong Q₁ :=
    Value.PinAlong.foldedSpine Q₁ (Value.PinAlong.prefix (B := .field k :: Q) hpa')
  have hP : vs[k].LoanSpineAlong false Q := hsS.loanSpine
  have hrc : Read vs[k] Q (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
    have hr := hrM
    rw [hπ] at hr
    obtain ⟨y, hy, hyr⟩ := hr.split
    cases Read.det hy hrK
    obtain ⟨c₁, hc₁, hcr⟩ := Read.cons_iff.mp hyr
    simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hc₁
    subst hc₁
    exact hcr
  have hwfRoot := hwf.bindingsWf _ hmem
  have hwfK : (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).WellFormed D Δ Γh ΑK :=
    Value.WellFormed.read_at_spine hrK hwfRoot hQ
  obtain ⟨hwff, hfield⟩ := hwfK.foldedField hk
  have hrf : EnvRead Ω ⟨π.pos, Q₁ ++ [.field k]⟩ vs[k] :=
    EnvRead.append (EnvRead.base (π := ⟨π.pos, Q₁⟩) hl hrK)
      (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  have hHLf : vs[k].HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  have hrwE : EnvRead Ω ⟨π.pos, π.projs ++ [.deref]⟩ w :=
    EnvRead.append (EnvRead.base (π := ⟨π.pos, π.projs⟩) hl hrM)
      (Read.cons_iff.mpr ⟨w, rfl, .base rfl rfl⟩)
  have hHLw : w.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrwE.hidden_subset η hη))
  have hHd : ∀ γ, γ ∈ Ω.hidden → γ ∈ Γh.live := fun γ hγ =>
    (Env.hctx_live_mem_iff Γ Ω γ).mpr (.inr hγ)
  obtain ⟨w', f', hv, hwP, hre, hfull'⟩ :=
    M599B.hideNormDataF_m621B hD hHd hwff hsS hrc hHLw hnf hfull
  have hcwf := Value.WellFormed.read_at_spine hrc hwff (Value.LoanSpineAlong.foldedSpine Q hP)
  obtain ⟨-, hcM, hpp0, hwfw, hτp⟩ := hcwf
  have hwfw' := hv.wf hD hwfw hHLw
  have hsubf : ∀ Λ', Ω.loanSet ⊆ Λ' → Subtype D Δ Γh ΑK Λ' vs[k] f' := fun Λ' hΛ' =>
    Subtype.write_spine hD Q hP (fun h => by cases h) hwff hrc hwP
      (hrf.loanSet_subset.trans hΛ') fun _ _ =>
        .mutBorrow rfl rfl (BC.LftLe.deadLe (.emptyDead rfl)) .refl (hv.subtype _)
  have hnwf : (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w').WellFormed D Δ Γh
      (Value.alphaAt Γh ΑK vs[k] Q) := by
    refine ⟨BC.LftLe.deadLe (.emptyDead rfl), ?_, hpp0, hwfw', hτp⟩
    simp only [CompatType] at hcM ⊢
    exact BC.Compat.trans (BC.Compat.symm (hv.compat hD hwfw)) hcM
  have hwff' : f'.WellFormed D Δ Γh ΑK :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD (hsubf _ subset_rfl)) hnwf
  have hfty : ∀ T_d', D.HasTypeDecl T T_d' →
      ∀ (hk' : k < (T_d'.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Compat D f'.toBC (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] ∧
        BC.Subtype D Δ.toBC (Γh.killOpt none) ΑK f'.toBC
          (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] := by
    intro T_d' hT' hk'
    cases hT.unique hT'
    obtain ⟨hcf', -⟩ := hfield T_d hT hk'
    have hFe : (T_d.fieldTypesExists n αs τs (ηs.map some))[k] = F := by
      rw [List.getElem?_eq_getElem hk'] at hF
      exact Option.some.inj hF
    refine ⟨.trans (BC.Compat.symm
      (Subtype.weak_compat (hsubf _ subset_rfl) hD (hwff.weak hD)).2) hcf', ?_⟩
    rw [hFe]
    exact hre
  obtain ⟨hwfK', hsubK⟩ := Value.WellFormed.replaceFoldedField (Λ := Ω.loanSet) hwfK hk hfty
    hwff' hsubf
  obtain ⟨out, hwK⟩ :=
    read_write_exists hrK (.adt T n false (some (αs, θ)) τs (vs.set k f') ηs none φ)
  have hrM' : Read (.adt T n false (some (αs, θ)) τs vs ηs none φ) (.field k :: Q)
      (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := .fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrc
  have hwM : Write (.adt T n false (some (αs, θ)) τs vs ηs none φ) (.field k :: Q)
      (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') (.adt T n false (some (αs, θ)) τs (vs.set k f') ηs none φ) :=
    .fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP
  obtain ⟨-, hwAll⟩ := Env.ExitHideNormStep_m599B.readWrite hrK hrM' hwM hwK
  have hnK : ∀ a' τ_p₁ τ_c₁ β τ_f c₀, (Value.adt T n false (some (αs, θ)) τs vs ηs none φ) ≠
      .activatedResLoan a' τ_p₁ τ_c₁ β τ_f c₀ := fun _ _ _ _ _ _ he => by cases he
  have hnK' : ∀ a' τ_p₁ τ_c₁ β τ_f c₀,
      (Value.adt T n false (some (αs, θ)) τs (vs.set k f') ηs none φ) ≠
        .activatedResLoan a' τ_p₁ τ_c₁ β τ_f c₀ := fun _ _ _ _ _ _ he => by cases he
  have hcf' : Env.CrossNonSubj_m230I Γ Ω ⟨π.pos, Q₁ ++ .field k :: Q⟩ := hπ ▸ hcf
  have hch : (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).childAt (.field k) =
      some vs[k] := by simp [Value.childAt, hk]
  refine ⟨out, w', ⟨π.pos, x, root, out, Q₁, .field k, Q, _, _, ℓ, α₀, a, τ_p_0, τ_p, w, w',
    _, hget, hcur, hpa', hrK, trivial, hrM', hwM, hwK, hv, hwfw, hsubK, hwfK',
    Value.toBC_wrapFoldedField k f', trivial, hfull', hcf', hnK, hnK', ⟨vs[k], Q', hch, hsS⟩,
    rfl⟩, hπ ▸ hwAll.readback,
    hπ ▸ Write.pinAlong hwAll hpa', ?_, hfull'⟩
  rw [hπ]
  intro hvis
  have hu := ((Read.visibleAlong_append hwK.readback _).mp hvis).2
  exact Value.not_visibleAlong_folded_m590A (.field k) Q hu

/-- **The terminal outcome at an (L6) state with `M`'s full form or a dead-good field type**
    (round m599B, m621B). -/
theorem Env.exitHideNormOut_fold_m599B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hcore : Env.SimInvariantCore D Δ Γ Ω) {π : Path} {x : String} {root : Value}
    (hget : Ω.bindings[π.pos]? = some (.named x, root)) (hcur : π.pos < Ω.curFrame.bindings.length)
    (hpa : root.PinAlong π.projs) (hcf : Env.CrossNonSubj_m230I Γ Ω π)
    {Q₁ Q : PathElems} {Q' : BC.PathElems} {k : Nat} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {f : Value} {T_d : BC.TypeDecl} {F : BC.Ty} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hπ : π.projs = Q₁ ++ .field k :: Q)
    (hrK : Read root Q₁ (.adt T n false (some (αs, θ)) τs vs ηs none φ))
    (hf : vs[k]? = some f) (hsS : f.SLPathFP Q Q') (hT : D.HasTypeDecl T T_d)
    (hF : (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some F)
    (hrM : Read root π.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hnf : Env.HbvNFTr_m565B D Δ.toBC (Env.hctx Γ Ω) (· ∈ Ω.hidden)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₁) f.toBC F Q'
      (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC a)
    (hfull : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ w.toBC τ_p ∨
      BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω) F) :
    ∃ Ω', Env.ExitHideNormOut_m599B D Δ Γ Ω Ω' := by
  obtain ⟨out, w', hstep, hrd, hpa', hnv, hfull'⟩ :=
    Env.exitHideNorm_fold_m599B hcore hget hcur hpa hcf hπ hrK hf hsS hT hF hrM hnf hfull
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hcore.core.wellFormedAndLive
  obtain ⟨-, -, -, -, -, -, hh, ha⟩ :=
    hstep.reorg hwf hcore.hiddenWf hcore.borrowDepAcyclic hcore.closedCycles
  have hK : Env.hctx Γ (Ω.update π.pos out) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun z => by rw [hh]) fun q => by rw [ha]
  have hget' : (Ω.update π.pos out).bindings[π.pos]? = some (.named x, out) := by
    rw [Env.bindings_update Ω π.pos out hget]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1
  exact ⟨_, hstep, π, x, out, ℓ, α₀, τ_p_0, τ_p, w', hget', hrd, hpa', hnv, by rw [hK]; exact hfull'⟩

end BorrowCheck.LLBCA

end
