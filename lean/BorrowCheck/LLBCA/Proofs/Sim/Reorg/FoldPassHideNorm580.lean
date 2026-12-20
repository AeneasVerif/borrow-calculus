module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassActRes576
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesUE126Down
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassSlrW570

/-!
# HIDE-NORM in the fold pass: class A5 (round m584A)

`reports/bc3-wA-m584.md`; design HIDE-NORM of investigator m579I, adopted corrected by attacker
m580C (`reports/bc3-wC-m580.md`: C1 VGE content, C2 / C4 the stored retarget data), class A5 of
`reports/bc3-wI-m576.md` (the stale-index leftovers (L5) `Env.ActHbvNF_m565B` and (L6)
`Env.FoldHbvNF_m565B` of the pass, O7 included).

At an HbvNF state the subject `M = MB(ℓ, α₀, a, τ_p_0, τ_p, w)` sits below a container (an activated
node's content, or a fold's field) whose stale index makes NORM fail: the content `w` re-checks
against the dead image's current only at a filtered index. HIDE-NORM normalizes `M`'s view to `∅`
AND rewrites its content by a value-level guided erasure (`Value.VGE_m123D`, hides and stored-type
moves) at `M`'s LLBCα content index; the container re-checks against its type through the HbvNF
descent's rebuild. The step is one Reorg-Subtype, keeps `sim_inv`, both pass counts, and leaves the
subject dead, invisible and pinnable: the pass's progress.

* `M584A.alphaAt_below` / `M584A.alphaAt_belowLS` — a live lifetime below a member of the start
  index and below the original lifetime of every crossed mutable borrow (and live reservation) is
  below a member of the LLBCα index reached along an `SLPathFP` path (a loan spine);
* `M584A.hideNormCore` — the TF inversion of the image judgement, the guided VGE, the normed
  congruence;
* **`M584A.hideNormData`** / **`M584A.hideNormDataR`** — from any HbvNF datum
  (`Env.HbvNFTr_m565B` / RES-DESC's `Env.HbvNFR_m582A`, with their round-m584A retarget
  conjuncts): the VGE of `M`'s content at its LLBCα content index, the write of the normed `M`, and
  the container's re-check (the retarget, the core, the descent's rebuild);
* **`fold_pass_hideNorm_m584A`** (below an activated node, any depth) and
  **`fold_pass_hideNormF_m584A`** (inside a fold field) — HIDE-NORM as a step of the pass with its
  counts (m580C's kernel-checked `fold_pass_hideNorm_m580C`, ported, plus the counts and pinnability;
  the fold form is new);
* **`fold_pass_actHbvNF_m584A`**, **`fold_pass_foldHbvNF_m584A`**,
  **`fold_pass_actResHbvNF_m584A`** — every pass (L5) / (L6) state and the reservation twin
  `Env.ActResHbvNF_m582A` is a pass step with progress (`Env.PassProgressB_m582A`,
  `Env.PassProgress`'s body). No FILTER-KILL case split is needed: the retarget holds whatever the
  crossed borrows' views.

Proof-only; no rule or invariant changed. Not imported by the pass yet (wiring round).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

namespace M584A

/-- **A live lifetime below the start index and below every crossed mutable borrow's original
    lifetime is below a member of the LLBCα index reached along an `SLPathFP` path**: the index
    (`Value.alphaAt`) is filtered at each crossed mutable borrow by its original lifetime and grows
    at a visible shared loan. -/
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

/-- **A live lifetime below the start index and below every crossed node's original lifetime is
    below a member of the LLBCα index reached along a loan spine** (`alphaAt_below` through live
    reservations: a crossed `RL(true)` filters by its original lifetime, `Value.alphaAt_append`). -/
theorem alphaAt_belowLS {Γ : BC.LftCtx} {g : Lifetime} (hg : g ∈ Γ.live) :
    ∀ (n : Nat) (S : PathElems), S.length < n → ∀ {c : Value} {Α : BC.LftSet},
      c.LoanSpineAlong false S → c.VariantsGuarded_m637 → (∃ μ ∈ Α, BC.LftLe Γ (some g) μ) →
      (∀ (S₁ S₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
        (τ₀ τ : BC.Ty) (w : Value), S = S₁ ++ .deref :: S₂ →
        Read c S₁ (.mutBorrow ℓ α₀ α τ₀ τ w) → BC.LftLe Γ (some g) (some α₀)) →
      (∀ (S₁ S₂ : PathElems) (ℓ : LoanId) (a₀ : Lifetime) (a : Option Lifetime) (σ_p : BC.Ty)
        (w : Value) (vis : Bool) (b₀ : Lifetime) (b : Option Lifetime) (σ_f : BC.Ty)
        (σs : List BC.Ty), S = S₁ ++ .loan :: S₂ →
        Read c S₁ (.resLoan true ℓ a₀ a σ_p w vis b₀ b σ_f σs) → BC.LftLe Γ (some g) (some a₀)) →
      ∃ μ ∈ Value.alphaAt Γ Α c S, BC.LftLe Γ (some g) μ := by
  intro n
  induction n with
  | zero => intro S hS; exact absurd hS (Nat.not_lt_zero _)
  | succ n ih =>
  intro S hSn c Α hls hgc hA hX hY
  rcases Value.LoanSpineAlong.splitRes_m515I S c hls hgc with ⟨S', hs⟩ | ⟨R₁, R₂, R₁', ℓ, a₀, a, σ_p,
      w, vis, b₀, b, σ_f, σs, rfl, hs₁, hru, hlw⟩
  · exact alphaAt_below hg hs hA hX
  · obtain ⟨μ₁, hμ₁, hgμ₁⟩ := alphaAt_below hg hs₁ hA fun S₁ S₂ ℓ' α₀' α' τ₀ τ w' hS hr =>
      hX S₁ (S₂ ++ .loan :: R₂) ℓ' α₀' α' τ₀ τ w' (by rw [hS]; simp) hr
    have hga₀ := hY R₁ R₂ ℓ a₀ a σ_p w vis b₀ b σ_f σs rfl hru
    have hlt : R₂.length < n := by
      simp only [List.length_append, List.length_cons] at hSn
      omega
    rw [Value.alphaAt_append hru]
    simp only [Value.alphaAt]
    exact ih R₂ hlt hlw
      (hgc.read_m638 (Read.append hru (Read.cons_iff.mpr ⟨w,
        (rfl : (Value.resLoan true ℓ a₀ a σ_p w vis b₀ b σ_f σs).childAt .loan = some w),
        .base rfl rfl⟩)))
      ⟨some g, BC.LftSet.mem_filterLe.mpr ⟨hg, hga₀, μ₁, hμ₁, hgμ₁⟩, .refl⟩
      (fun S₁ S₂ ℓ' α₀' α' τ₀ τ w' hS hr =>
        hX (R₁ ++ .loan :: S₁) S₂ ℓ' α₀' α' τ₀ τ w' (by rw [hS]; simp)
          (Read.throughRes_m515I hru hr))
      (fun S₁ S₂ ℓ' a₀' a' σ_p' w' vis' b₀' b' σ_f' σs' hS hr =>
        hY (R₁ ++ .loan :: S₁) S₂ ℓ' a₀' a' σ_p' w' vis' b₀' b' σ_f' σs' (by rw [hS]; simp)
          (Read.throughRes_m515I hru hr))

/-- **HIDE-NORM's core** (round m584A; m580C's `o7_bcData` / `hideNorm_node` at a general image):
    the subject `M = MB(ℓ, α₀, a, τ_p_0, τ_p, w)` (content `w` well formed at `filterLe α₀ X`, its
    hidden lifetimes live, `a` live) judged against a DEAD image `&β mut (P | C)` at `Α'`, `M`'s
    view NOT forgettable there. The judgement is Subtype-MutableBorrow (Refl would make `β = a`
    live; Dead-Right needs the forgettability), so `w ≤ C` at `filterLe a Α'`; given the retarget of
    that index to `filterLe α₀ X` (`hret`), the guided VGE `w ⇝ w'` (`Value.vgeGuided_m123D`) gives
    `w' ≤ C` at `∅`, hence the normed congruence `&∅ mut (τ_p | w') ≤ &β mut (P | C)` at `Α'`. -/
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
  /- the image judgement is Subtype-MutableBorrow -/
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

/-- **HIDE-NORM's data from an HbvNF datum** (round m584A; m580C's `o7_bcData` + `o7_retarget` +
    `hideNorm_node`, at ANY `SLPathFP` depth `S` and for ANY container): the subject
    `M = MB(ℓ, α₀, a, τ_p_0, τ_p, w)` read at `S` of the container value `c` (well formed at `Α`,
    typed by `τ` through the HbvNF descent). Every member of the content index `filterLe a Α'` of
    the image judgement is below a member of `M`'s LLBCα content index `filterLe α₀ (alphaAt Α c S)`
    (HbvNF's retarget conjunct: below a member of `Α` and below every crossed borrow, whose original
    lifetime is above its view by well-formedness; `a ≤ α₀` by `M`'s), so `M584A.hideNormCore`
    applies, and the descent's rebuild re-checks the container with `M` normed and rewritten
    against `τ` at `Α`. -/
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
  /- every crossed mutable borrow's original lifetime is above every live member-witness -/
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
  /- the retarget to `M`'s LLBCα content index -/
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
  /- the write and the descent's rebuild -/
  obtain ⟨c', hWc⟩ := read_write_exists hrM (.mutBorrow ℓ α₀ none τ_p_0 τ_p w')
  have hrep := hsS.write_toBC hrM hWc
  have hton : (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w').toBC =
      .mutBorrow (none : Option Lifetime) τ_p w'.toBC := by rw [Value.toBC]
  rw [hton] at hrep
  exact ⟨w', c', hv, hWc, (hrb _ _ hrep hN).toSubtype⟩

/-- **HIDE-NORM's data from an HbvNF datum through live reservations** (round m584A; the twin of
    `M584A.hideNormData` for RES-DESC's `Env.HbvNFR_m582A`): `M` at ANY loan spine `S` of the
    container `c` (live reservations crossed). The retarget reads the conjunct `Value.CrossV_m584A`
    (each crossed mutable borrow's view and live reservation's region, below their original
    lifetimes by well-formedness), `M584A.alphaAt_belowLS`; the rebuild is the `Write`-based one. -/
theorem hideNormDataR {Δ : TyVarCtx} {Γh : BC.LftCtx} (hD : D.WellFormed) {Hd : Lifetime → Prop}
    (hHd : ∀ γ, Hd γ → γ ∈ Γh.live) {Α : BC.LftSet} {c : Value} {τ : BC.Ty} {S : PathElems}
    {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hwfc : c.WellFormed D Δ Γh Α) (hls : c.LoanSpineAlong false S)
    (hrM : Read c S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hHLw : w.HiddenLive Γh)
    (h : Env.HbvNFR_m582A D Δ.toBC Γh Hd Α c τ S
      (.mutBorrow (some a : Option Lifetime) τ_p w.toBC) a) :
    ∃ (w' c' : Value),
      Value.VGE_m123D D Δ Γh (BC.LftSet.filterLe Γh (some α₀) (Value.alphaAt Γh Α c S)) w w' ∧
      Write c S (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') c' ∧
      BC.Subtype D Δ.toBC Γh Α c'.toBC τ := by
  obtain ⟨β, P, C, Α', hTF, -, -, -, hrb, hβd, ⟨γ, hγ, hγa, -⟩, hnf, -, hRT⟩ := h
  have hal : a ∈ Γh.live := hγa.live (hHd γ hγ)
  have hwfM : (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).WellFormed D Δ Γh
      (Value.alphaAt Γh Α c S) :=
    Value.WellFormed.read_at_spine hrM hwfc (Value.LoanSpineAlong.foldedSpine S hls)
  obtain ⟨haα, -, -, hwfw, -⟩ := hwfM
  /- the retarget to `M`'s LLBCα content index -/
  have hret : ∀ x ∈ BC.LftSet.filterLe Γh (some a) Α', BC.LftDead Γh x ∨
      ∃ y ∈ BC.LftSet.filterLe Γh (some α₀) (Value.alphaAt Γh Α c S), BC.LftLe Γh x y := by
    intro x hx
    obtain ⟨hxl, hxa, b, hb, hxb⟩ := BC.LftSet.mem_filterLe.mp hx
    cases x with
    | none => exact absurd hxl id
    | some g =>
        obtain ⟨hμ, hcr⟩ := hRT g hxl hxa b hb hxb
        obtain ⟨μ', hμ', hgμ'⟩ := alphaAt_belowLS hxl _ S (Nat.lt_succ_self _) hls
          hwfc.variantsGuarded_m638 hμ
          (fun S₁ S₂ ℓ' α₀' α' τ₀ τ' w₁ hS hr => by
            have hls₁ : c.LoanSpineAlong false S₁ :=
              Value.LoanSpineAlong.prefix_m518B (S := .deref :: S₂) (by rw [← hS]; exact hls)
            obtain ⟨hα', -⟩ :=
              Value.WellFormed.read_at_spine hr hwfc (Value.LoanSpineAlong.foldedSpine S₁ hls₁)
            exact (hcr.1 S₁ S₂ ℓ' α₀' α' τ₀ τ' w₁ hS hr).trans hα')
          (fun S₁ S₂ ℓ' a₀' a' σ_p' w₁ vis' b₀' b' σ_f' σs' hS hr => by
            have hls₁ : c.LoanSpineAlong false S₁ :=
              Value.LoanSpineAlong.prefix_m518B (S := .loan :: S₂) (by rw [← hS]; exact hls)
            obtain ⟨ha', -⟩ :=
              Value.WellFormed.read_at_spine hr hwfc (Value.LoanSpineAlong.foldedSpine S₁ hls₁)
            exact (hcr.2 S₁ S₂ ℓ' a₀' a' σ_p' w₁ vis' b₀' b' σ_f' σs' hS hr).trans ha')
        exact .inr ⟨some g, BC.LftSet.mem_filterLe.mpr ⟨hxl, hxa.trans haα, μ', hμ', hgμ'⟩,
          .refl⟩
  obtain ⟨w', hv, hN⟩ := hideNormCore hD hwfw hHLw hal hTF hβd hnf hret
  obtain ⟨c', hWc⟩ := read_write_exists hrM (.mutBorrow ℓ α₀ none τ_p_0 τ_p w')
  have hton : (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w').toBC =
      .mutBorrow (none : Option Lifetime) τ_p w'.toBC := by rw [Value.toBC]
  exact ⟨w', c', hv, hWc, (hrb _ _ hWc (by rw [hton]; exact hN)).toSubtype⟩

/-- The K-rider through one mutable borrow whose view is normed to `∅` (m580C's `rider_mb`). -/
theorem rider_mb {Δ : TyVarCtx} {Γ : BC.LftCtx} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p0 τ_pM : BC.Ty} {w w' : Value}
    (hr : Value.MbFoldBackLeK_m126D D Δ Γ w w') :
    Value.MbFoldBackLeK_m126D D Δ Γ (.mutBorrow ℓ α₀ α τ_p0 τ_pM w)
      (.mutBorrow ℓ α₀ none τ_p0 τ_pM w') := by
  refine ⟨fun R ℓ' b₀ b τ0 τ w2 hR => ?_, fun R name w2 hR => ?_⟩
  · cases R with
    | nil => cases hR.det (.base rfl rfl)
    | cons e R2 =>
        obtain ⟨c2, hc2, hR2⟩ := Read.cons_iff.mp hR
        cases e with
        | var | loan | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hc2
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hc2
            subst hc2
            obtain ⟨R2', w0, hR2', hty, hins⟩ := hr.1 R2 ℓ' b₀ b τ0 τ w2 hR2
            refine ⟨.deref :: R2', w0, Read.cons_iff.mpr ⟨_, rfl, hR2'⟩, hty, fun μ ch hin => ?_⟩
            obtain ⟨Q_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hQ, hrd, hη⟩ := hin
            cases Q_f with
            | nil => cases hrd.det (.base rfl rfl)
            | cons e1 Q1 =>
                obtain ⟨c, hc, hr1⟩ := Read.cons_iff.mp hrd
                simp only [List.cons_append, List.cons.injEq] at hQ
                obtain ⟨rfl, rfl⟩ := hQ
                simp only [Value.childAt, Option.some.injEq] at hc
                subst hc
                obtain ⟨Q_f', e', S', T', n', αs', τs', υs', ηs', ζ', φ', hQ', hrd', hη'⟩ :=
                  hins μ ch ⟨Q1, e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hr1, hη⟩
                exact ⟨.deref :: Q_f', e', S', T', n', αs', τs', υs', ηs', ζ', φ', by simp [hQ'],
                  Read.cons_iff.mpr ⟨_, rfl, hrd'⟩, hη'⟩
  · cases R with
    | nil => cases hR.det (.base rfl rfl)
    | cons e R2 =>
        obtain ⟨c2, hc2, hR2⟩ := Read.cons_iff.mp hR
        cases e with
        | var | loan | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hc2
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hc2
            subst hc2
            obtain ⟨R2', hR2'⟩ := hr.2 R2 name w2 hR2
            exact ⟨.deref :: R2', Read.cons_iff.mpr ⟨_, rfl, hR2'⟩⟩

end M584A

private theorem curHiddenPinned2V_of_rider_m580 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Ω : Env} {i : Nat} {x : String} {root out old nt : Value} {W : PathElems}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hrW : Read root W old) (hwW : Write root W nt out)
    (hb : RetargetedBindings D Δ Γ₀ Ω Ω.loanSet Ω.bindings (Ω.update i out).bindings)
    (hf : Env.RetargetFacts D Δ Γ₀ Ω (Ω.update i out))
    (hrider : Value.MbFoldBackLeK_m126D D Δ (Env.hctx Γ₀ Ω) old nt) :
    Env.CurHiddenPinned2V Γ₀ (Ω.update i out) := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hp2V₀ : Env.CurHiddenPinned2V Γ₀ Ω := hcons ▸ hinv.curHiddenPinned2V
  have hhid : (Ω.update i out).hidden = Ω.hidden := hb.hidden_eq
  have hancE : (Ω.update i out).anchors = Ω.anchors := hb.anchors_eq
  have hlen : (Ω.update i out).curFrame.bindings.length = Ω.curFrame.bindings.length := hf.curLen
  have hrest : ∀ j, j ≠ i → (Ω.update i out).bindings[j]? = Ω.bindings[j]? := fun j hj => by
    rw [Env.bindings_update Ω i out hget]
    exact List.getElem?_set_ne (Ne.symm hj)
  have hrev := Write.reverse_tuD hwW hrW
  refine hp2V₀.transport ?_ (fun a ha => hhid ▸ ha)
    (Env.prot_congr rfl hhid.symm hancE.symm).subset
  rintro ⟨pos, P'⟩ ℓ α₀ a τ_p_0 τ_p w' hr hnotcur ⟨x', root', hb', hal'⟩ _
  have hrd : Read root' P' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') := by
    cases hr with
    | base hl' hrd =>
        have hlk : (Ω.update i out).lookup pos = some root' := by simp [Env.lookup, hb']
        rw [Option.some.inj (hl'.symm.trans hlk)] at hrd
        exact hrd
  obtain ⟨⟨b₀, v⟩, hsb, hb₀, -, hsub, -⟩ :=
    List.Forall₂.exists_of_getElem?_right hb.forall₂ hb'
  simp only at hb₀
  subst hb₀
  have hvl : v.VmlLive (Env.hctx Γ₀ Ω) :=
    VmlLive.of_allValidLifetimes (hwf.allLive _ (List.mem_of_getElem? hsb))
  have hc : Ω.chain a = (Ω.update i out).chain a := Env.chain_congr hhid.symm hancE.symm a
  obtain ⟨P₁, w₁, hrP₁⟩ : ∃ P₁ w₁, Read v P₁ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₁) := by
    by_cases hpos : pos = i
    · subst hpos
      obtain rfl : root = v := by
        rw [hget] at hsb
        exact (Prod.mk.inj (Option.some.inj hsb)).2
      obtain rfl : out = root' := by
        rw [Env.bindings_update Ω pos out hget,
          List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hb'
        exact (Prod.mk.inj (Option.some.inj hb')).2
      by_cases hpre : W <+: P'
      · obtain ⟨R, rfl⟩ := hpre
        obtain ⟨R', w₁, hrN', -⟩ := hrider.1 R ℓ α₀ a τ_p_0 τ_p w' (Read.down_m18 hwW.readback hrd)
        exact ⟨W ++ R', w₁, hrW.append hrN'⟩
      · obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD hrev hrd hpre
        rcases hn' with rfl | ⟨Z, -, hZ, hwZ⟩
        · exact ⟨P', w', hrn'⟩
        · obtain ⟨w₁, rfl⟩ := Write.mutBorrow_fwd_tuD hwZ hZ
          exact ⟨P', w₁, hrn'⟩
    · rw [hrest pos hpos, hsb] at hb'
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      exact ⟨P', w', hrd⟩
  obtain ⟨P₂, α₁, τ₁, w₂, hrP₂, hpP₂, hrl⟩ :=
    (hsub.pinOriginW (fun η => η = a ∨ η ∈ (Ω.update i out).chain a) hvl).2
      P' ℓ α₀ (some a) τ_p_0 τ_p w' hrd
      (fun Q₁ e₁ Q₂ u₁ hP hu₁ hblk => hal' Q₁ e₁ Q₂ u₁ hP hu₁ hblk.1)
  have hkeep := hb.keep_of_resKept hinv.toNoP3 hf.res pos _ v root' hsb hb'
  have hpin₂ : Ω.PinnablePath a ⟨pos, P₂⟩ := by
    refine ⟨x', v, hsb, fun Q₁ e₁ Q₂ u₁ hP hu₁ hblk => ?_⟩
    rw [hc] at hblk
    by_cases hid : u₁.resLoanId = none
    · exact hpP₂ Q₁ e₁ Q₂ u₁ hP hu₁ ⟨hblk, hid⟩
    · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hid
      obtain ⟨R₁, e', R₂, u'', hR, hu', hr'⟩ := hrl r ⟨Q₁, e₁, Q₂, u₁, hP, hu₁, hr⟩
      exact hkeep r Q₁ R₁ u₁ u'' hu₁ (Value.resLoanFlag_of_pinBlocks hr hblk) hu'
        (Value.resLoanFlag_of_not_pinBlocks hr' (hal' R₁ e' R₂ u'' hR hu'))
  have hr₁ : EnvRead Ω ⟨pos, P₁⟩ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₁) :=
    .base (by simp [Env.lookup, hsb]) hrP₁
  have hr₂ : EnvRead Ω ⟨pos, P₂⟩ (.mutBorrow ℓ α₀ α₁ τ_p_0 τ₁ w₂) :=
    .base (by simp [Env.lookup, hsb]) hrP₂
  have hpath := hwf.toWellFormed.borrowUnique hr₁ hr₂ rfl rfl
  have hPeq : P₁ = P₂ := (congrArg Path.projs hpath).symm
  subst hPeq
  have hcur₀ : ¬ Ω.OutsideCurFrame ⟨pos, P₁⟩ := by
    intro hout
    apply hnotcur
    unfold Env.OutsideCurFrame at hout ⊢
    rwa [hlen]
  cases EnvRead.det hr₁ hr₂
  exact ⟨⟨pos, P₁⟩, ℓ, α₀, τ_p_0, τ_p, w₁, hr₁, hcur₀, hpin₂⟩

/-! ### HIDE-NORM below an activated node (any depth) -/

/-- Proof-only (round m584A; m580C's `Env.HideNormData_m580C`): **the data of a HIDE-NORM of the
    subject `M` through the activated node `u`** (read at `Q`, stored type `τ_s`, content `c`, `M` at
    the loan spine `P'` of `c`): a VGE `w ⇝ w'` of `M`'s content at its LLBCα content index, the
    content with `M` normed AND rewritten, `c'`, re-checking against `τ_s` at `u`'s index
    (`Env.ActNormData_m433A` with `w'` for `w`). -/
def Env.HideNormData_m584A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (Q : PathElems) (u c : Value) (P' : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w w' : Value) : Prop :=
  ∃ (τ_s : BC.Ty) (c' : Value), u.actStored = some τ_s ∧ c.LoanSpineAlong false P' ∧
    Value.VGE_m123D D Δ (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) (some α₀)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P')) w w' ∧
    Write c P' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') c' ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC τ_s

/-- **HIDE-NORM of the subject through an activated node is a step of the pass** (round m584A;
    m580C's kernel-checked `fold_pass_hideNorm_m580C`, ported, with the counts and pinnability of
    `fold_pass_actNorm_m481A`): any depth `P'` below the activated node. The write is one
    Reorg-Subtype (`Subtype.actSet` of the content's `Subtype.write_spine`, the leaf
    Subtype-MutableBorrow `a ↦ ∅` over the VGE's subtyping); `sim_inv` by
    `Env.RetargetFacts.updateCur` / `simInvariantCur_m144A`, F‴ₕ by `rewrite_m119D` with the VGE's
    rider through the normed borrow (`M584A.rider_mb`). The VGE keeps `rlTrueCount` and
    `openMbCount` (`Value.VGE_m123D.sixLe`); the subject is left dead, invisible and pinnable. -/
theorem fold_pass_hideNorm_m584A {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w w' : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hpin : Ω.PinnablePath α₀ π_b)
    {Q P' : PathElems} {u c : Value} (hπ : π_b.projs = Q ++ .loan :: P') (hrK : Read root Q u)
    (hc : u.childAt .loan = some c)
    (hdat : Env.HideNormData_m584A D Δ Γ₀ Ω root Q u c P' ℓ α₀ τ_p_0 τ_p w w') :
    ∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Ω_n.rlTrueCount = Ω.rlTrueCount ∧
      Ω_n.openMbCount = Ω.openMbCount ∧ EnvRead Ω_n π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') ∧
      ¬ Ω_n.VisiblePath π_b ∧ Ω_n.PinnablePath α₀ π_b := by
  obtain ⟨τ_s, c', hs, hP, hv, hwP, hre⟩ := hdat
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have hpa' : root.PinAlong (Q ++ .loan :: P') := hπ ▸ hpa
  have hQ : root.FoldedSpineAlong Q :=
    Value.PinAlong.foldedSpine Q (Value.PinAlong.prefix (B := .loan :: P') hpa')
  have hrc : Read c P' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    have hr := hrr
    rw [hπ] at hr
    obtain ⟨y, hy, hyr⟩ := hr.split
    cases Read.det hy hrK
    obtain ⟨c₁, hc₁, hcr⟩ := Read.cons_iff.mp hyr
    rw [hc] at hc₁
    cases hc₁
    exact hcr
  obtain ⟨out, hwK⟩ := read_write_exists hrK (u.actSet c')
  obtain ⟨hrAll, hwAll, -, -, hwe⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  set Γh := Env.hctx Γ₀ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hwfK : u.WellFormed D Δ Γh ΑK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwff : c.WellFormed D Δ Γh ΑK := Value.actStored_wellFormed hs hc hwfK
  have hcwf := Value.WellFormed.read_at_spine hrc hwff (Value.LoanSpineAlong.foldedSpine P' hP)
  have hrootRead : EnvRead Ω ⟨π_b.pos, []⟩ root := .base hl (.base rfl rfl)
  have hwfRoot := hwf.bindingsWf _ hmem
  have halRoot : root.AllValidLifetimes Γh := hwf.allLive_read_hctx hrootRead
  have hHL : root.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ₀ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
  have hrf : EnvRead Ω ⟨π_b.pos, Q ++ [.loan]⟩ c :=
    EnvRead.append (EnvRead.base (π := ⟨π_b.pos, Q⟩) hl hrK) (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
  have hHLf : c.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ₀ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  have hrcE : EnvRead Ω ⟨π_b.pos, Q ++ .loan :: P'⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    .base hl hrAll
  have hrwE : EnvRead Ω ⟨π_b.pos, (Q ++ .loan :: P') ++ [.deref]⟩ w :=
    EnvRead.append hrcE (Read.cons_iff.mpr ⟨w, rfl, .base rfl rfl⟩)
  have hHLw : w.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ₀ Ω η).mpr (.inr (hrwE.hidden_subset η hη))
  obtain ⟨-, hcM, hpp0, hwfw, hτp⟩ := hcwf
  have hwfw' := hv.wf hD hwfw hHLw
  have hsubf : ∀ Λ', Ω.loanSet ⊆ Λ' → Subtype D Δ Γh ΑK Λ' c c' := fun Λ' hΛ' =>
    Subtype.write_spine hD P' hP (fun h => by cases h) hwff hrc hwP
      (hrf.loanSet_subset.trans hΛ') fun _ _ =>
        .mutBorrow rfl rfl (BC.LftLe.deadLe (.emptyDead rfl)) .refl (hv.subtype _)
  have hnwf : (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w').WellFormed D Δ Γh
      (Value.alphaAt Γh ΑK c P') := by
    refine ⟨BC.LftLe.deadLe (.emptyDead rfl), ?_, hpp0, hwfw', hτp⟩
    simp only [CompatType] at hcM ⊢
    exact BC.Compat.trans (BC.Compat.symm (hv.compat hD hwfw)) hcM
  have hwff' : c'.WellFormed D Δ Γh ΑK :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD (hsubf _ subset_rfl)) hnwf
  have hwfK' : (u.actSet c').WellFormed D Δ Γh ΑK := Value.WellFormed.actSet hs hwfK hwff' hre
  have hto : (u.actSet c').toBC = u.toBC := Value.actStored_toBC hs c'
  have hs' : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq hD Q hQ hrK hwK hto hwfRoot.to_allowDead (fun Λ' hΛ' =>
      Subtype.actSet hs hc hwfK (hsubf Λ' hΛ') hre) _ subset_rfl
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs') hwfK'
  have halOut := halRoot.write hwAll (by
    obtain ⟨h1, -, h3, h4, h5⟩ := halRoot.read hrAll
    exact ⟨h1, BC.LftValid_none, h3, h4, hv.valid (Γ' := Γh) h5⟩)
  obtain ⟨hmbOut, hsbOut⟩ := hs'.linked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead)
    (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead)
  have hacM : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).ACKept (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') :=
    fun {Γa} hd => by
      simp only [Value.AnchorsDead, Value.AnchorsContained] at hd ⊢
      exact ⟨(hv.anchors Γa).1 hd, fun hc => ⟨(hv.anchors _).1 hc.1, (hv.anchors Γa).2 hc.2⟩⟩
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs' halOut hwfOut hmbOut hsbOut
    (hwAll.acKept hrAll ((Value.PinAlong.foldedSpine _ hpa').bot_not_mem) hacM)
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  have hvv := Env.VariantsValid.update_of_hiddenWf_m637 hwf'.allLive hhw hget hb.hidden_eq
    (hwK.toBC_congr hrK hto)
  have hreorg : Reorg D Δ Γ₀ Ω Γ₀ (Ω.update π_b.pos out) :=
    Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive hvv)
  have htoE : (Ω.update π_b.pos out).toBC = Ω.toBC :=
    Env.toBC_update_of_toBC hl (hwK.toBC_congr hrK hto)
  have hhid : (Ω.update π_b.pos out).hidden = Ω.hidden := hb.hidden_eq
  have hancEq : (Ω.update π_b.pos out).anchors = Ω.anchors := hb.anchors_eq
  obtain ⟨hctK, hctK'⟩ := Value.actStored_contentContainer hs c'
  have hto' : out.toBC = root.toBC := Write.toBC_through hwe hrK hctK
  have hresM : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).ResKept (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') :=
    fun r hr => by
      have h' := hv.resKept r (by simpa [Value.resFalseLoans] using hr)
      simpa [Value.resFalseLoans] using h'
  have hres : root.ResKept out := Write.resKept_of_kept hwAll hrAll hresM
  have hf := Env.RetargetFacts.updateCur hhw hinv.outerRevealedCovered hget hcur hb hhid hto' hres
  have hsp : root.FoldedSpineAlong (Q ++ .loan :: P') := Value.PinAlong.foldedSpine _ hpa'
  have hnvR : ¬ root.VisibleAlong (Q ++ .loan :: P') := fun hvis => by
    have hu := ((Read.visibleAlong_append hrK _).mp hvis).2
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hu
    rw [hctK.visibleChildAt_none] at hd
    cases hd
  have hrider : Value.MbFoldBackLeK_m126D D Δ Γh (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)
      (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') :=
    M584A.rider_mb (hv.riderK_m574B hD hwfw)
  have hfva : Env.FksViewHidUnprot_m112D D Δ Γ₀ (Ω.update π_b.pos out) := by
    have hI := Env.SimInvariant.toEC_m90I hinv
    have hsrc : Env.FksViewHidUnprot_m112D D Δ Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hI.fksViewHidUnprot
    have hp2 : Env.HiddenPinned2 Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hI.hiddenPinned2
    have hp2V : Env.CurHiddenPinned2V Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V
    exact hsrc.rewrite_m119D hp2 hp2V (Value.WellFormed.cons_hidden hD hwfRoot) hcur hget
      (fun a => by rw [hhid]) (fun p => by rw [hancEq]) hsp hnvR hrAll hwAll hrider
  have hinv' : Env.SimInvariant D Δ Γ₀ [] (Ω.update π_b.pos out) :=
    hf.simInvariantCur_m144A hinv (Env.update_rest hget out) hcur
      (hfvf := fun _ => by simpa [Env.consAnonList] using hfva)
      (hpin2V := curHiddenPinned2V_of_rider_m580 hinv hget hrAll hwAll hb hf hrider)
  have hewQ : EnvWrite Ω ⟨π_b.pos, Q⟩ (u.actSet c') (Ω.update π_b.pos out) := .base hl hwK rfl
  have hdvp' := hdvp.write_noVisibleBelow hewQ (fun e S hv => by
      obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hv
      rw [hctK'.visibleChildAt_none] at hd
      cases hd)
    (fun ℓ α₀ τ_p_0 τ_p v_c => Value.actSet_ne_mutBorrow_m152A hs ℓ α₀ none τ_p_0 τ_p v_c)
  have hfr : Call.Env.FoldPassFramed Ω (Ω.update π_b.pos out) :=
    Call.Env.FoldPassFramed.of_write hget hrAll hwAll (fun _ => hnvR) hsp.var_bot_not_mem.1
      hrider.2
  have hout : (Ω.update π_b.pos out).outFrames = Ω.outFrames :=
    Env.outFrames_update_of_lt Ω π_b.pos out hcur
  have h0 : Env.FoldPassStep0 D Δ Γ₀ A Ω (Ω.update π_b.pos out) :=
    ⟨hreorg, hinv', htoE, hdvp', hhid, fun q => by rw [hancEq], hfr⟩
  /- the counts (the VGE keeps both), and the subject left dead, invisible, pinnable -/
  have hsix := hv.sixLe
  have hrl := EnvWrite.rlTrueCount_add (π := ⟨π_b.pos, Q ++ .loan :: P'⟩) (.base hl hrAll)
    (.base hl hwAll rfl)
  simp only [Value.rlTrueCount] at hrl
  have hmbW := hwAll.openMbCount_add hrAll hsp.var_bot_not_mem.2 hsp.noVml
  simp only [Value.openMbCount] at hmbW
  have hsr := hsix.rlTrue
  have hso := hsix.openMb
  have hl' : (Ω.update π_b.pos out).lookup π_b.pos = some out := Env.lookup_update_self hl
  have hget' : (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) := by
    rw [Env.bindings_update Ω π_b.pos out hget]
    simp [(List.getElem?_eq_some_iff.mp hget).1]
  refine ⟨Ω.update π_b.pos out, ⟨hreorg, hinv', htoE, hdvp', hhid, fun q => by rw [hancEq], hfr,
      fun _ _ _ hL _ _ _ =>
        (Env.FoldPassCarry.of_outFrames_eq hout hhid (fun q => by rw [hancEq])).toX hL,
      .single_move h0 (.cur hout), Env.ffOrBS_m533B hinv'⟩,
    by omega, Env.openMbCount_update_eq hget (by omega), ?_, ?_, ?_⟩
  · exact .base hl' (by rw [hπ]; exact hwAll.readback)
  · rintro ⟨x', v', hv', hvis⟩
    rw [hget'] at hv'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv')
    have hvis' : out.VisibleAlong (Q ++ .loan :: P') := hπ ▸ hvis
    have hu := ((Read.visibleAlong_append hwK.readback _).mp hvis').2
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hu
    rw [hctK'.visibleChildAt_none] at hd
    cases hd
  · obtain ⟨x', root', hget₀, hpal⟩ := hpin
    rw [hget] at hget₀
    cases hget₀
    refine ⟨x, out, hget', ?_⟩
    rw [Env.chain_congr hhid hancEq]
    rw [hπ] at hpal ⊢
    exact hwAll.pinnableAlong_leaf hpal

/-! ### HIDE-NORM inside a fold field -/

/-- **HIDE-NORM of the subject inside the field of an unanchored fold is a step of the pass**
    (round m584A; the fold twin of `fold_pass_hideNorm_m584A`): `M` at the loan spine `P'` of the
    field `k` of the fold `K` read at `Q` (current frame), its view normed to `∅` and its content
    rewritten by a VGE at its LLBCα content index; the new field re-checks against `K`'s field type
    at `K`'s index (`hre`). The write is one Reorg-Subtype: Subtype-Adt folded → folded with the
    header kept (`Value.WellFormed.replaceFoldedField`, over the field's `Subtype.write_spine`), BC
    view kept (`Value.toBC_wrapFoldedField`); the rest as `fold_pass_hideNorm_m584A`. -/
theorem fold_pass_hideNormF_m584A {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w w' : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hpin : Ω.PinnablePath α₀ π_b)
    {Q P' : PathElems} {k : Nat} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {f' : Value}
    (hπ : π_b.projs = Q ++ .field k :: P')
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)) (hk : k < vs.length)
    (hP : vs[k].LoanSpineAlong false P')
    (hv : Value.VGE_m123D D Δ (Env.hctx Γ₀ Ω) (BC.LftSet.filterLe (Env.hctx Γ₀ Ω) (some α₀)
      (Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q) vs[k] P')) w w')
    (hwP : Write vs[k] P' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') f')
    (hre : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ₀ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    ∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Ω_n.rlTrueCount = Ω.rlTrueCount ∧
      Ω_n.openMbCount = Ω.openMbCount ∧ EnvRead Ω_n π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') ∧
      ¬ Ω_n.VisiblePath π_b ∧ Ω_n.PinnablePath α₀ π_b := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have hpa' : root.PinAlong (Q ++ .field k :: P') := hπ ▸ hpa
  have hQ : root.FoldedSpineAlong Q :=
    Value.PinAlong.foldedSpine Q (Value.PinAlong.prefix (B := .field k :: P') hpa')
  have hrc : Read vs[k] P' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    have hr := hrr
    rw [hπ] at hr
    obtain ⟨y, hy, hyr⟩ := hr.split
    cases Read.det hy hrK
    obtain ⟨c₁, hc₁, hcr⟩ := Read.cons_iff.mp hyr
    simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hc₁
    subst hc₁
    exact hcr
  obtain ⟨out, hwK⟩ :=
    read_write_exists hrK (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
  have hrAll : Read root (Q ++ .field k :: P') (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrc)
  have hwAll : Write root (Q ++ .field k :: P') (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  set Γh := Env.hctx Γ₀ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hwfRoot := hwf.bindingsWf _ hmem
  have hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ Γh ΑK :=
    Value.WellFormed.read_at_spine hrK hwfRoot hQ
  obtain ⟨hwff, hfield⟩ := hwfK.foldedField hk
  have hcwf := Value.WellFormed.read_at_spine hrc hwff (Value.LoanSpineAlong.foldedSpine P' hP)
  have hrootRead : EnvRead Ω ⟨π_b.pos, []⟩ root := .base hl (.base rfl rfl)
  have halRoot : root.AllValidLifetimes Γh := hwf.allLive_read_hctx hrootRead
  have hHL : root.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ₀ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
  have hrf : EnvRead Ω ⟨π_b.pos, Q ++ [.field k]⟩ vs[k] :=
    EnvRead.append (EnvRead.base (π := ⟨π_b.pos, Q⟩) hl hrK)
      (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  have hHLf : vs[k].HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ₀ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  have hrcE : EnvRead Ω ⟨π_b.pos, Q ++ .field k :: P'⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    .base hl hrAll
  have hrwE : EnvRead Ω ⟨π_b.pos, (Q ++ .field k :: P') ++ [.deref]⟩ w :=
    EnvRead.append hrcE (Read.cons_iff.mpr ⟨w, rfl, .base rfl rfl⟩)
  have hHLw : w.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ₀ Ω η).mpr (.inr (hrwE.hidden_subset η hη))
  obtain ⟨-, hcM, hpp0, hwfw, hτp⟩ := hcwf
  have hwfw' := hv.wf hD hwfw hHLw
  have hsubf : ∀ Λ', Ω.loanSet ⊆ Λ' → Subtype D Δ Γh ΑK Λ' vs[k] f' := fun Λ' hΛ' =>
    Subtype.write_spine hD P' hP (fun h => by cases h) hwff hrc hwP
      (hrf.loanSet_subset.trans hΛ') fun _ _ =>
        .mutBorrow rfl rfl (BC.LftLe.deadLe (.emptyDead rfl)) .refl (hv.subtype _)
  have hnwf : (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w').WellFormed D Δ Γh
      (Value.alphaAt Γh ΑK vs[k] P') := by
    refine ⟨BC.LftLe.deadLe (.emptyDead rfl), ?_, hpp0, hwfw', hτp⟩
    simp only [CompatType] at hcM ⊢
    exact BC.Compat.trans (BC.Compat.symm (hv.compat hD hwfw)) hcM
  have hwff' : f'.WellFormed D Δ Γh ΑK :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD (hsubf _ subset_rfl)) hnwf
  have hfty : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Compat D f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
        BC.Subtype D Δ.toBC (Γh.killOpt ζ) ΑK f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
    intro T_d hT hk'
    obtain ⟨hcf, -⟩ := hfield T_d hT hk'
    exact ⟨.trans (BC.Compat.symm
      (Subtype.weak_compat (hsubf _ subset_rfl) hD (hwff.weak hD)).2) hcf, hre T_d hT hk'⟩
  obtain ⟨hwfK', -⟩ := Value.WellFormed.replaceFoldedField (Λ := Ω.loanSet) hwfK hk hfty
    hwff' hsubf
  have hto : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).toBC =
      (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).toBC := Value.toBC_wrapFoldedField k _
  have hs' : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq hD Q hQ hrK hwK hto hwfRoot.to_allowDead (fun Λ' hΛ' =>
      (Value.WellFormed.replaceFoldedField (Λ := Λ') hwfK hk hfty hwff'
        fun Λ'' h => hsubf Λ'' (hΛ'.trans h)).2) _ subset_rfl
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs') hwfK'
  have halOut := halRoot.write hwAll (by
    obtain ⟨h1, -, h3, h4, h5⟩ := halRoot.read hrAll
    exact ⟨h1, BC.LftValid_none, h3, h4, hv.valid (Γ' := Γh) h5⟩)
  obtain ⟨hmbOut, hsbOut⟩ := hs'.linked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead)
    (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead)
  have hsp : root.FoldedSpineAlong (Q ++ .field k :: P') := Value.PinAlong.foldedSpine _ hpa'
  have hacM : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).ACKept (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') :=
    fun {Γa} hd => by
      simp only [Value.AnchorsDead, Value.AnchorsContained] at hd ⊢
      exact ⟨(hv.anchors Γa).1 hd, fun hc => ⟨(hv.anchors _).1 hc.1, (hv.anchors Γa).2 hc.2⟩⟩
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs' halOut hwfOut hmbOut hsbOut
    (hwAll.acKept hrAll hsp.bot_not_mem hacM)
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  have hvv := Env.VariantsValid.update_of_hiddenWf_m637 hwf'.allLive hhw hget hb.hidden_eq
    (hwK.toBC_congr hrK hto)
  have hreorg : Reorg D Δ Γ₀ Ω Γ₀ (Ω.update π_b.pos out) :=
    Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive hvv)
  have hto' : out.toBC = root.toBC := hwK.toBC_congr hrK hto
  have htoE : (Ω.update π_b.pos out).toBC = Ω.toBC := Env.toBC_update_of_toBC hl hto'
  have hhid : (Ω.update π_b.pos out).hidden = Ω.hidden := hb.hidden_eq
  have hancEq : (Ω.update π_b.pos out).anchors = Ω.anchors := hb.anchors_eq
  have hresM : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).ResKept (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') :=
    fun r hr => by
      have h' := hv.resKept r (by simpa [Value.resFalseLoans] using hr)
      simpa [Value.resFalseLoans] using h'
  have hres : root.ResKept out := Write.resKept_of_kept hwAll hrAll hresM
  have hf := Env.RetargetFacts.updateCur hhw hinv.outerRevealedCovered hget hcur hb hhid hto' hres
  have hnvR : ¬ root.VisibleAlong (Q ++ .field k :: P') := fun hvis => by
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hvis hrK)
    simp [Value.visibleChildAt] at hd
  have hrider : Value.MbFoldBackLeK_m126D D Δ Γh (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)
      (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') :=
    M584A.rider_mb (hv.riderK_m574B hD hwfw)
  have hfva : Env.FksViewHidUnprot_m112D D Δ Γ₀ (Ω.update π_b.pos out) := by
    have hI := Env.SimInvariant.toEC_m90I hinv
    have hsrc : Env.FksViewHidUnprot_m112D D Δ Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hI.fksViewHidUnprot
    have hp2 : Env.HiddenPinned2 Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hI.hiddenPinned2
    have hp2V : Env.CurHiddenPinned2V Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V
    exact hsrc.rewrite_m119D hp2 hp2V (Value.WellFormed.cons_hidden hD hwfRoot) hcur hget
      (fun a => by rw [hhid]) (fun p => by rw [hancEq]) hsp hnvR hrAll hwAll hrider
  have hinv' : Env.SimInvariant D Δ Γ₀ [] (Ω.update π_b.pos out) :=
    hf.simInvariantCur_m144A hinv (Env.update_rest hget out) hcur
      (hfvf := fun _ => by simpa [Env.consAnonList] using hfva)
      (hpin2V := curHiddenPinned2V_of_rider_m580 hinv hget hrAll hwAll hb hf hrider)
  have hew : EnvWrite Ω ⟨π_b.pos, Q⟩
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) (Ω.update π_b.pos out) :=
    .base hl hwK rfl
  have hdvp' := hdvp.write_noVisibleBelow hew
    (fun e S h => by
      cases e with
      | _ => exact h.elim)
    (fun _ _ _ _ _ h => by cases h)
  have hfr : Call.Env.FoldPassFramed Ω (Ω.update π_b.pos out) :=
    Call.Env.FoldPassFramed.of_write hget hrAll hwAll (fun _ => hnvR) hsp.var_bot_not_mem.1
      hrider.2
  have hout : (Ω.update π_b.pos out).outFrames = Ω.outFrames :=
    Env.outFrames_update_of_lt Ω π_b.pos out hcur
  have h0 : Env.FoldPassStep0 D Δ Γ₀ A Ω (Ω.update π_b.pos out) :=
    ⟨hreorg, hinv', htoE, hdvp', hhid, fun q => by rw [hancEq], hfr⟩
  /- the counts (the VGE keeps both), and the subject left dead, invisible, pinnable -/
  have hsix := hv.sixLe
  have hrl := EnvWrite.rlTrueCount_add (π := ⟨π_b.pos, Q ++ .field k :: P'⟩) (.base hl hrAll)
    (.base hl hwAll rfl)
  simp only [Value.rlTrueCount] at hrl
  have hmbW := hwAll.openMbCount_add hrAll hsp.var_bot_not_mem.2 hsp.noVml
  simp only [Value.openMbCount] at hmbW
  have hsr := hsix.rlTrue
  have hso := hsix.openMb
  have hl' : (Ω.update π_b.pos out).lookup π_b.pos = some out := Env.lookup_update_self hl
  have hget' : (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) := by
    rw [Env.bindings_update Ω π_b.pos out hget]
    simp [(List.getElem?_eq_some_iff.mp hget).1]
  refine ⟨Ω.update π_b.pos out, ⟨hreorg, hinv', htoE, hdvp', hhid, fun q => by rw [hancEq], hfr,
      fun _ _ _ hL _ _ _ =>
        (Env.FoldPassCarry.of_outFrames_eq hout hhid (fun q => by rw [hancEq])).toX hL,
      .single_move h0 (.cur hout), Env.ffOrBS_m533B hinv'⟩,
    by omega, Env.openMbCount_update_eq hget (by omega), ?_, ?_, ?_⟩
  · exact .base hl' (by rw [hπ]; exact hwAll.readback)
  · intro hvis
    have hπe : π_b = (⟨π_b.pos, Q⟩ : Path) ++ (.field k :: P') := by
      cases π_b
      simp only at hπ
      simp [HAppend.hAppend, hπ]
    rw [hπe] at hvis
    exact ((hew.visiblePath_append _).mp hvis).2.elim
  · obtain ⟨x', root', hget₀, hpal⟩ := hpin
    rw [hget] at hget₀
    cases hget₀
    refine ⟨x, out, hget', ?_⟩
    rw [Env.chain_congr hhid hancEq]
    rw [hπ] at hpal ⊢
    exact hwAll.pinnableAlong_leaf hpal

/-! ### The pass's stale-index leftovers are steps -/

/-- **(L5) of the pass is a step with progress** (round m584A; class A5 of
    `reports/bc3-wI-m576.md`, O7 included): at a pass state holding the subject `M` (view `a`) at
    `π_b` with the leftover `Env.ActHbvNF_m565B` (`Hd` the live lifetimes of `Γ^Ω`: `M` at an
    `SLPathFP` path of the content of an activated node whose index is stale, HbvNF at `M`), HIDE-NORM
    (`M584A.hideNormData` + `fold_pass_hideNorm_m584A`) takes a step keeping both counts with `M`
    left dead, invisible and pinnable. -/
theorem fold_pass_actHbvNF_m584A {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hpin : Ω.PinnablePath α₀ π_b)
    (h : Env.ActHbvNF_m565B D Δ Γ₀ (· ∈ (Env.hctx Γ₀ Ω).live) Ω root π_b) :
    ∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Env.PassProgressB_m582A Ω Ω_n π_b ℓ α₀ τ_p_0 := by
  obtain ⟨Q, S, S', u, c, τ_s, ℓ', α₀', a, τ_p_0', τ_p', w₀, hπ, hrK, hpQ, hs, hc, hsS, hrM, -,
    hnf⟩ := h
  have he := Read.det hrM hrr
  simp only [Value.mutBorrow.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have hQs : root.FoldedSpineAlong Q := Value.PinAlong.foldedSpine Q hpQ
  have hwfu := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQs
  have hwfc := Value.actStored_wellFormed hs hc hwfu
  have hrcM : Read c S (.mutBorrow ℓ' α₀' (some a) τ_p_0' τ_p' w₀) := by
    have hr := hrr
    rw [hπ] at hr
    obtain ⟨m₁, hm₁, hmr⟩ := hr.split
    cases Read.det hm₁ hrK
    obtain ⟨c₁, hc₁, hcr⟩ := Read.cons_iff.mp hmr
    rw [hc] at hc₁
    cases hc₁
    exact hcr
  have hrwE : EnvRead Ω ⟨π_b.pos, π_b.projs ++ [.deref]⟩ w₀ :=
    EnvRead.append (EnvRead.base (π := ⟨π_b.pos, π_b.projs⟩) hl hrr)
      (Read.cons_iff.mpr ⟨w₀, rfl, .base rfl rfl⟩)
  have hHLw : w₀.HiddenLive (Env.hctx Γ₀ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ₀ Ω η).mpr (.inr (hrwE.hidden_subset η hη))
  obtain ⟨w', c', hv, hWc, hre⟩ := M584A.hideNormData hD (fun _ h => h) hwfc hsS hrcM hHLw hnf
  obtain ⟨Ω', hstep, hrl, hmb, hrd, hnv, hpn⟩ := fold_pass_hideNorm_m584A hinv hdvp hcur hget hrr
    hpa hpin hπ hrK hc ⟨τ_s, c', hs, hsS.loanSpine, hv, hWc, hre⟩
  exact ⟨Ω', hstep, .inr ⟨hrl, .inr ⟨hmb, .inl ⟨τ_p', w', hrd, hnv, hpn⟩⟩⟩⟩

/-- **(L6) of the pass is a step with progress** (round m584A; class A5): at a pass state holding
    the subject `M` at `π_b` with the leftover `Env.FoldHbvNF_m565B` (`M` at an `SLPathFP` path of
    the field `k` of an unanchored fold whose index is stale, HbvNF at `M`), HIDE-NORM inside the
    fold field (`M584A.hideNormData` + `fold_pass_hideNormF_m584A`) takes a step keeping both counts
    with `M` left dead, invisible and pinnable. -/
theorem fold_pass_foldHbvNF_m584A {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hpin : Ω.PinnablePath α₀ π_b)
    (h : Env.FoldHbvNF_m565B D Δ Γ₀ (· ∈ (Env.hctx Γ₀ Ω).live) Ω root π_b) :
    ∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Env.PassProgressB_m582A Ω Ω_n π_b ℓ α₀ τ_p_0 := by
  obtain ⟨Q₁, Q, Q', k, T, n, αs, θ, τs, vs, ηs, φ, f, T_d, ℓ', α₀', a, τ_p_0', τ_p', w₀, hπ, hrK,
    hpQ, hf, hsQ, hT, hrM, -, F, hF, hnf⟩ := h
  have he := Read.det hrM hrr
  simp only [Value.mutBorrow.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  obtain ⟨hkF, rfl⟩ := List.getElem?_eq_some_iff.mp hF
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have hQs : root.FoldedSpineAlong Q₁ := Value.PinAlong.foldedSpine Q₁ hpQ
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQs
  have hwff := (hwfK.foldedField hk).1
  have hrcM : Read vs[k] Q (.mutBorrow ℓ' α₀' (some a) τ_p_0' τ_p' w₀) := by
    have hr := hrr
    rw [hπ] at hr
    obtain ⟨m₁, hm₁, hmr⟩ := hr.split
    cases Read.det hm₁ hrK
    obtain ⟨c₁, hc₁, hcr⟩ := Read.cons_iff.mp hmr
    simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hc₁
    subst hc₁
    exact hcr
  have hrwE : EnvRead Ω ⟨π_b.pos, π_b.projs ++ [.deref]⟩ w₀ :=
    EnvRead.append (EnvRead.base (π := ⟨π_b.pos, π_b.projs⟩) hl hrr)
      (Read.cons_iff.mpr ⟨w₀, rfl, .base rfl rfl⟩)
  have hHLw : w₀.HiddenLive (Env.hctx Γ₀ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ₀ Ω η).mpr (.inr (hrwE.hidden_subset η hη))
  obtain ⟨w', f', hv, hWf, hre⟩ := M584A.hideNormData hD (fun _ h => h) hwff hsQ hrcM hHLw hnf
  obtain ⟨Ω', hstep, hrl, hmb, hrd, hnv, hpn⟩ := fold_pass_hideNormF_m584A hinv hdvp hcur hget hrr
    hpa hpin hπ hrK hk hsQ.loanSpine hv hWf fun T_d' hT' hk' => by
      cases hT'.unique hT
      simpa only [BC.LftCtx.killOpt] using hre
  exact ⟨Ω', hstep, .inr ⟨hrl, .inr ⟨hmb, .inl ⟨τ_p', w', hrd, hnv, hpn⟩⟩⟩⟩

/-- **The reservation twin of (L5) is a step with progress** (round m584A; class A5 through live
    reservations): at a pass state holding the subject `M` at `π_b` with the leftover
    `Env.ActResHbvNF_m582A` of `fold_pass_actRes_m582A` (`M` at a LOAN SPINE of the content of an
    activated node whose index is stale, HbvNF through RES-DESC), HIDE-NORM
    (`M584A.hideNormDataR` + `fold_pass_hideNorm_m584A`, whose data ask only a loan spine) takes a
    step keeping both counts with `M` left dead, invisible and pinnable. -/
theorem fold_pass_actResHbvNF_m584A {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hpin : Ω.PinnablePath α₀ π_b) (h : Env.ActResHbvNF_m582A D Δ Γ₀ Ω root π_b) :
    ∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Env.PassProgressB_m582A Ω Ω_n π_b ℓ α₀ τ_p_0 := by
  obtain ⟨Q, S, u, c, τ_s, ℓ', α₀', a, τ_p_0', τ_p', w₀, hπ, hrK, hpQ, hs, hc, hls, hrM, -,
    hnf⟩ := h
  have he := Read.det hrM hrr
  simp only [Value.mutBorrow.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have hQs : root.FoldedSpineAlong Q := Value.PinAlong.foldedSpine Q hpQ
  have hwfu := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQs
  have hwfc := Value.actStored_wellFormed hs hc hwfu
  have hrcM : Read c S (.mutBorrow ℓ' α₀' (some a) τ_p_0' τ_p' w₀) := by
    have hr := hrr
    rw [hπ] at hr
    obtain ⟨m₁, hm₁, hmr⟩ := hr.split
    cases Read.det hm₁ hrK
    obtain ⟨c₁, hc₁, hcr⟩ := Read.cons_iff.mp hmr
    rw [hc] at hc₁
    cases hc₁
    exact hcr
  have hrwE : EnvRead Ω ⟨π_b.pos, π_b.projs ++ [.deref]⟩ w₀ :=
    EnvRead.append (EnvRead.base (π := ⟨π_b.pos, π_b.projs⟩) hl hrr)
      (Read.cons_iff.mpr ⟨w₀, rfl, .base rfl rfl⟩)
  have hHLw : w₀.HiddenLive (Env.hctx Γ₀ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ₀ Ω η).mpr (.inr (hrwE.hidden_subset η hη))
  obtain ⟨w', c', hv, hWc, hre⟩ := M584A.hideNormDataR hD (fun _ h => h) hwfc hls hrcM hHLw hnf
  obtain ⟨Ω', hstep, hrl, hmb, hrd, hnv, hpn⟩ := fold_pass_hideNorm_m584A hinv hdvp hcur hget hrr
    hpa hpin hπ hrK hc ⟨τ_s, c', hs, hls, hv, hWc, hre⟩
  exact ⟨Ω', hstep, .inr ⟨hrl, .inr ⟨hmb, .inl ⟨τ_p', w', hrd, hnv, hpn⟩⟩⟩⟩

/-! ### The fold-level leaf through reservations at a stale index -/

/-- **RES-DESC with the filter tracking at a folded field** (round m584A; `Value.resDesc_of_wf_m515I`
    on `Value.resDescF_m584A`). -/
theorem Value.resDescF_of_wf_m584A {Δ : TyVarCtx} {Γh : BC.LftCtx} {Α : BC.LftSet} {ad : Bool}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat} {R : PathElems} {M : Value}
    (hD : D.WellFormed)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).WellFormed D Δ Γh Α ad)
    (hk : k < vs.length) (hls : vs[k].LoanSpineAlong false R) (hrM : Read vs[k] R M) :
    ∃ T_d, D.HasTypeDecl T T_d ∧ ∃ hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
      Value.ResDescOutF_m584A D Δ.toBC Γh Α vs[k]
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k] R := by
  obtain ⟨T_d, hT, -, -, -, -, -, -, hlen, -, hty, hvs, -⟩ := hwfK
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hty
  have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
  have hwfk := Values.WellFormed.get hvs k hk
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := (hwfk.weak hD).toBCWF
  exact ⟨T_d, hT, hk', Value.resDescF_m584A hD _ R (Nat.lt_succ_self _) vs[k] M Α _ hls
    hwfk.variantsGuarded_m638 hrM hfwf
    ((hty trivial k hk hk').toTransFree hD hfwf)⟩

/-- **The pass's fold-level leaf through live reservations WITHOUT the index premise** (round m584A;
    `fold_pass_leafLR_m527B` of `FoldPassRun.lean` with `BC.NormIdxOK` of the fold's index dropped,
    for the stale-index continuation of A5, `Env.PassActFoldContR_m582A` below a stale activated
    node): the current-frame subject `M` (view `a`) at the loan spine `R` of the field `k` of the
    unanchored fold read at `Q₀`, no lifetime of its field type `NormBad` for `a`. RES-DESC with the
    filter tracking (`Value.resDescF_of_wf_m584A`); at a mutable-borrow image Dead-Right is tried
    first (`BC.SubtypeTF.reachedCongrDR4_m565B`, `Hd` = live): the region case is refuted by
    `hτok`, and HbvNF — which `fold_pass_leafLR_m527B` refutes by the index premise — is HIDE-NORM in
    the fold field (`M584A.hideNormDataR` + `fold_pass_hideNormF_m584A`), a step with progress.
    Every other outcome is `fold_pass_leafLR_m527B`'s: the X6 `⊥`-wrap, the fold-field WRAP-V, the
    guarded NORM-ready decomposition, or SLR-W. -/
theorem fold_pass_leafLRX_m584A {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {A : Lifetime → Prop}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (hdvp : Env.DeadVisiblePinnedP A Ω)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hpa : root.PinAlong π_b.projs) (hpin : Ω.PinnablePath α₀ π_b)
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    {Q₀ R : PathElems} {k : Nat} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {f : Value}
    (hP : π_b.projs = Q₀ ++ .field k :: R)
    (hK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hf : vs[k]? = some f)
    (hls : f.LoanSpineAlong false R) {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hτok : ∀ y ∈ (T_d.fieldTypesExists n αs τs (ηs.map some))[k].lifetimes,
      ¬ BC.NormBad (Env.hctx Γ₀ Ω) a (some y)) :
    Env.FoldCurBotWrap_m326A D Δ Γ₀ Ω root π_b ∨
      Env.FoldWrapVAnyCand_m433A D Δ Γ₀ Ω root π_b.projs ∨
      root.NormReadyGuarded_m171C D Δ Γ₀ Ω π_b.pos
        (fun a => Ω.curFrame.bindings.length ≤ π_b.pos → a ∈ Γ₀.frozen ∨ a ∈ Ω.hidden)
        π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∨
      Env.PassSlrWCand_m570B D Δ Γ₀ Ω ∨
      ∃ Ω_n, Env.FoldPassStep D Δ Γ₀ A Ω Ω_n ∧ Env.PassProgressB_m582A Ω Ω_n π_b ℓ α₀ τ_p_0 := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  have hpa₀ : root.PinAlong (Q₀ ++ .field k :: R) := hP ▸ hpa
  have hQ₀ : root.FoldedSpineAlong Q₀ :=
    Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)
  have hwfK := Value.WellFormed.read_at_spine hK (hwf.bindingsWf _ hmem) hQ₀
  have hrM : Read vs[k] R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
    have hrr' := hrr
    rw [hP] at hrr'
    obtain ⟨m, hm, hmr⟩ := hrr'.split
    cases Read.det hm hK
    obtain ⟨c', hc', hcr⟩ := Read.cons_iff.mp hmr
    simp only [Value.childAt, List.getElem?_eq_getElem hkv, Option.some.injEq] at hc'
    subst hc'
    exact hcr
  obtain ⟨T_d', hT', hk'', hout⟩ := Value.resDescF_of_wf_m584A hD hwfK hkv hls hrM
  cases hT.unique hT'
  have hwfK₀ := hwfK
  obtain ⟨T_d₁, hT₁, -, -, hτs, -, -, -, -, -, -, -, hτwf⟩ := hwfK₀
  cases hT.unique hT₁
  have hfty : (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC :=
    BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτs.symm hτwf k hk'
  set Γh := Env.hctx Γ₀ Ω with hΓh
  set τk := (T_d.fieldTypesExists n αs τs (ηs.map some))[k] with hτk
  set Α₀ := Value.alphaAt Γh ∅ root Q₀ with hΑ₀
  /- a node judgement at a loan-spine prefix: always a candidate (WRAP-V, WRAP-MB, WRAP-BOX) -/
  have hnode : ∀ (R₁ R₂ : PathElems) (N : Value) (t : BC.Ty) (Α' : BC.LftSet), R = R₁ ++ R₂ →
      Read vs[k] R₁ N →
      ((∃ A, t = .bot A) ∨ (∃ (ρ : Option Lifetime) (τ' : BC.Ty),
          t = .mutLoan (BC.LftVar.ofOpt ρ) τ') ∨ BC.SubtypeTF.DescTgt_m186B D Δ.toBC τk t) →
      BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α' N.toBC t →
      (∀ N' f', Write vs[k] R₁ N' f' → BC.SubtypeTF D Δ.toBC Γh Α' N'.toBC t →
        BC.SubtypeTF D Δ.toBC Γh Α₀ f'.toBC τk) →
      Env.FoldCurBotWrap_m326A D Δ Γ₀ Ω root π_b ∨
        Env.FoldWrapVAnyCand_m433A D Δ Γ₀ Ω root π_b.projs := by
    intro R₁ R₂ N t Α' hR hrN hDesc hj hrb
    have hls₁ : vs[k].LoanSpineAlong false R₁ := by
      rw [hR] at hls
      exact Value.LoanSpineAlong.prefix_m518B hls
    rcases Env.nodeJCandW_m518B (R₂ := R₂) hwf hhw hget hQ₀ hK (List.getElem?_eq_getElem hkv)
        hls₁ hrN hT hk' hDesc hj hrb with hfwv | ⟨Rm, R₃, c₀, τ_b, f', hR₂, hcand⟩ |
      ⟨hshape, hnm⟩
    · refine .inr ?_
      rw [hP, hR]
      exact hfwv
    · refine .inl (Env.FoldWrapCandR_m230I.curBotWrap_m518B (S := R₃) hcur ?_ hK
        (List.getElem?_eq_getElem hkv) hcand)
      rw [hP, hR, hR₂, List.append_assoc]
    · obtain ⟨Rm, R₃, c₀, τ_b, f', hR₂, hcand⟩ := Env.s1Cand_m518B hwf hhw hget hQ₀ hK
        (List.getElem?_eq_getElem hkv) (hR ▸ hls) (hR ▸ hrM) hrN hT hk' hj hshape hrb hnm
      refine .inl (Env.FoldWrapCandR_m230I.curBotWrap_m518B (S := R₃) hcur ?_ hK
        (List.getElem?_eq_getElem hkv) hcand)
      rw [hP, hR, hR₂, List.append_assoc]
  /- a node judgement AT `M` (a mutable borrow): never the leftover -/
  have hnodeM : ∀ (t : BC.Ty) (Α' : BC.LftSet),
      ((∃ A, t = .bot A) ∨ (∃ (ρ : Option Lifetime) (τ' : BC.Ty),
          t = .mutLoan (BC.LftVar.ofOpt ρ) τ') ∨ BC.SubtypeTF.DescTgt_m186B D Δ.toBC τk t) →
      BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α' (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC t →
      (∀ N' f', Write vs[k] R N' f' → BC.SubtypeTF D Δ.toBC Γh Α' N'.toBC t →
        BC.SubtypeTF D Δ.toBC Γh Α₀ f'.toBC τk) →
      Env.FoldCurBotWrap_m326A D Δ Γ₀ Ω root π_b ∨
        Env.FoldWrapVAnyCand_m433A D Δ Γ₀ Ω root π_b.projs := by
    intro t Α' hDesc hj hrb
    rcases Env.nodeJCandW_m518B (R₂ := []) hwf hhw hget hQ₀ hK (List.getElem?_eq_getElem hkv)
        hls hrM hT hk' hDesc hj hrb with hfwv | ⟨Rm, R₃, c₀, τ_b, f', hR₂, hcand⟩ |
      ⟨-, hnm⟩
    · refine .inr ?_
      rw [hP]
      simpa only [List.append_nil] using hfwv
    · refine .inl (Env.FoldWrapCandR_m230I.curBotWrap_m518B (S := R₃) hcur ?_ hK
        (List.getElem?_eq_getElem hkv) hcand)
      rw [hP, List.nil_eq_append_iff.mp hR₂ |>.1, List.nil_eq_append_iff.mp hR₂ |>.2]
      simp
    · exact (hnm ⟨[], [], [], ℓ, α₀, some a, τ_p_0, τ_p, w, rfl, .nil, .base rfl rfl⟩).elim
  have hto : (Value.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w).toBC =
      .mutBorrow (some a : Option Lifetime) τ_p w.toBC := by rw [Value.toBC]
  have hton : (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).toBC =
      .mutBorrow (none : Option Lifetime) τ_p w.toBC := by rw [Value.toBC]
  rcases hout with ⟨N, t, Α', hrN, hst, htg, hT', hB, hFv, hrb⟩ |
    ⟨R₁, R₂, N, t, Α', hR, hrN, hj, htg, hT', hB, hrb⟩ |
    ⟨P₁, P₂, ℓ', a₀', a', σ_p, w', vis, b₀, b, σ_f, σs, t, Α', hR, hrRL, hx2, htg, hT', hB, hrb⟩
  · /- `M` reached -/
    cases Read.det hrN hrM
    rw [hto] at hst
    rcases BC.SubtypeTF.reachedMBTr_m460A (σ := .mutBorrow (some a : Option Lifetime) τ_p w.toBC)
        (P := []) (τ := t) (Α := Α') _ (Nat.lt_succ_self t.size) hst .refl .nil .refl
        (fun w' σ' hr hw => by cases hr; exact hw) with
      ⟨A, Α'', hjb, hrbb⟩ | ⟨ρ, τ'', Α'', hρ, hkill, hfg, hrbr⟩ |
      ⟨t', Α'', htg', hrb', ⟨⟨β, τ'', rfl, hd⟩, hfB, hcomp⟩⟩ |
      ⟨β, P, C, Α'', hjc, htg', hT'', hB'', hrb'⟩
    · rcases hnodeM (.bot A) Α'' (.inl ⟨A, rfl⟩) (.inl ⟨A, rfl, by rw [hto]; exact hjb⟩)
          (fun N' f' hw hN' => hrb N' f' hw (hrbb _ _ .nil hN')) with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · rcases hnodeM _ Α'' (.inr (.inl ⟨ρ, τ'', rfl⟩))
          (.inr (.inl ⟨ρ, τ'', rfl, hρ, by rw [hto]; exact hkill, by rw [hto]; exact hfg⟩))
          (fun N' f' hw hN' => hrb N' f' hw (hrbr _ _ .nil hN')) with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · rcases hnodeM _ Α'' (.inr (.inr (htg.trans htg')))
          (.inr (.inr ⟨.inr ⟨β, τ'', rfl, hd⟩, by rw [hto]; exact hfB, by rw [hto]; exact hcomp⟩))
          (fun N' f' hw hN' => hrb N' f' hw (hrb' _ _ .nil hN')) with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · /- a mutable-borrow target: Dead-Right first, then NORM or HIDE-NORM -/
      have htgM := htg.trans htg'
      have hlt : (BC.Ty.mutBorrow β P C).lifetimes ⊆ τk.lifetimes :=
        hT''.lifetimes_subset.trans hT'
      have hBM : BC.LftSet.ArlBound Γh Α₀ τk Α'' := BC.LftSet.ArlBound.trans hB hB'' hT'
      rcases BC.SubtypeTF.reachedCongrDR4_m565B (Hd := (· ∈ Γh.live)) hD hjc (htgM.1 hD hfty)
          (fun γ hγ _ => hγ) with
        ⟨γ, hγ, hγa, rfl⟩ | ⟨hβ, ⟨γ, hγ, -, hγa, b, hb, hγb⟩, hnf, hnN⟩ | ⟨hβ, hfg, hcomp⟩ | hN
      · /- the region case: `γ` is a lifetime of the field type, `NormBad` -/
        have hmemγ : γ ∈ (BC.Ty.mutBorrow (some γ : Option Lifetime) P C).lifetimes := by
          simp [BC.Ty.lifetimes]
        exact (hτok γ (hlt hmemγ) ⟨γ, hγ, hγa, .refl⟩).elim
      · /- HbvNF: HIDE-NORM in the fold field -/
        have hR : Env.HbvNFR_m582A D Δ.toBC Γh (· ∈ Γh.live) Α₀ vs[k] τk R
            (.mutBorrow (some a : Option Lifetime) τ_p w.toBC) a :=
          ⟨β, P, C, Α'', hjc, htgM, hlt, hBM,
            fun N' f' hw hN' => hrb N' f' hw (hrb' _ _ .nil hN'), hβ, ⟨γ, hγ, hγa, b, hb, hγb⟩,
            hnf, fun p q hu => by
              simp only [BC.Ty.mutBorrow.injEq] at hu
              obtain ⟨-, rfl, rfl⟩ := hu
              exact hnN,
            fun g hgl hga b' hb' hgb' =>
              ⟨BC.LftSet.ArlBound.below_m584A hBM (Hd := (· ∈ Γh.live)) (fun _ h _ => h)
                (fun l hl g' hg' hg'a hle => hτok l hl ⟨g', hg', hg'a, hle⟩) hgl hga hb' hgb',
                (hFv.trans hB'' hT').crossV hgl hb' hgb'
                  fun l hl hle => hτok l hl ⟨g, hgl, hga, hle⟩⟩⟩
        have hrwE : EnvRead Ω ⟨π_b.pos, π_b.projs ++ [.deref]⟩ w :=
          EnvRead.append (EnvRead.base (π := ⟨π_b.pos, π_b.projs⟩) hl hrr)
            (Read.cons_iff.mpr ⟨w, rfl, .base rfl rfl⟩)
        have hHLw : w.HiddenLive Γh := fun η hη =>
          (Env.hctx_live_mem_iff Γ₀ Ω η).mpr (.inr (hrwE.hidden_subset η hη))
        obtain ⟨w', f', hv, hWf, hre⟩ :=
          M584A.hideNormDataR hD (fun _ h => h) (hwfK.foldedField hkv).1 hls hrM hHLw hR
        obtain ⟨Ω', hstep, hrl, hmb, hrd, hnv, hpn⟩ := fold_pass_hideNormF_m584A hinv hdvp hcur
          hget hrr hpa hpin hP hK hkv hls hv hWf fun T_d' hT₂ _ => by
            cases hT.unique hT₂
            simpa only [BC.LftCtx.killOpt] using hre
        exact .inr (.inr (.inr (.inr ⟨Ω', hstep, .inr ⟨hrl, .inr ⟨hmb,
          .inl ⟨τ_p, w', hrd, hnv, hpn⟩⟩⟩⟩)))
      · rcases hnodeM _ Α'' (.inr (.inr htgM))
            (.inr (.inr ⟨.inl ⟨β, P, C, rfl, hβ⟩, by rw [hto]; exact hfg,
              by rw [hto]; exact hcomp⟩))
            (fun N' f' hw hN' => hrb N' f' hw (hrb' _ _ .nil hN')) with h | h
        · exact .inl h
        · exact .inr (.inl h)
      · /- the NORM of `M` re-checks the field: NORM-ready, guarded in the current frame -/
        obtain ⟨f', hW⟩ := read_write_exists hrM (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
        refine .inr (.inr (.inl (Value.NormReadyGuarded_m171C.of_cur hcur
          ⟨Q₀, k, R, T, n, αs, θ₀, τs, vs, ηs, none, φ, vs[k], f', false, hP, hK,
            List.getElem?_eq_getElem hkv, hls, (fun h => by cases h),
            fun _ _ _ _ _ _ _ _ _ hle => absurd hle (Nat.not_le_of_lt hcur), hW,
            fun T_d' hT₂ _ => ?_⟩)))
        cases hT.unique hT₂
        simp only [BC.LftCtx.killOpt]
        exact (hrb _ _ hW (hrb' _ _ .nil (by rw [hton]; exact hN))).toSubtype
  · /- a node judgement at a prefix -/
    rcases hnode R₁ R₂ N t Α' hR hrN (.inr (.inr htg)) hj hrb with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · /- X2 at a crossed reservation: WRAP-V-RES when its side conditions hold, else SLR-W -/
    have hls₁ : vs[k].LoanSpineAlong false P₁ := by
      rw [hR] at hls
      exact Value.LoanSpineAlong.prefix_m518B hls
    obtain ⟨b', rfl, hb'⟩ := Env.resLive_m518B hwf hget hQ₀ hK (List.getElem?_eq_getElem hkv) hls₁
      hrRL
    by_cases hff : BC.Forgettable D Δ.toBC Γh ∅ true (latestFuture σ_f σs)
    · refine .inr (.inl ?_)
      rw [hP, hR]
      exact Env.resX2WrapV_m518B hwf hhw hget hQ₀ hK (List.getElem?_eq_getElem hkv) hls₁ hrRL hT
        hk' hx2 hrb hx2.recheck BC.LftLe.refl hb' hff
    · exact .inr (.inr (.inr (.inl ⟨π_b.pos, x, root, Q₀, P₁, T, n, αs, θ₀, τs, vs, ηs, φ, k, T_d,
        ℓ', a₀', a', σ_p, w', vis, b₀, some b', σ_f, σs, t, Α', hcur, hget, hQ₀, hK, hkv, hls₁,
        hrRL, hT, hk', hx2, hrb⟩)))

end BorrowCheck.LLBCA

end
