module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkArbRaise422
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkArbXF431

/-!
# C5: RAISE-DR at a BC-invisible activated reserved borrow (round m431B)

`reports/bc3-wB-m431.md`; m425C's dispatch C5 (`reports/bc3-wC-m425.md`), m422I's AR-RAISE
(`reports/bc3-wI-m422.md` cp. 3), m428B's RAISE-DR constructors from leaf data
(`Cleanup/WalkArbRaise422.lean`). At a failing current-frame ARB-direct subject `M` whose activated
reserved borrow `u = ARB(a, τ_p₁, β, τ_f, c)` is BC-invisible — held at a visible path of a fold field
(crates HG, HG2, HG-F) or of an outer activated borrow's content (crate HG-N) — the holding container's
typing (the field type, resp. the outer stored typing) is followed by the extended lockstep
(`Value.LockX_m431B`) to `u`'s node `u_F`:

* congruence (Subtype-ReservedBorrow) or activation + congruence: the stored current is RAISED to the
  container's current `τ_p'` (`BC.Ty.RaiseImg_m431B`); the raised stored typing is dead-good (from the
  container's DEAD-GOOD: `Value.foldFieldDeadGood_m409B` / `Env.DeadGoodW_m403I.arbStored_m431B`, and the
  raise's future / region relations), the content is followed against the RAISED typing to `M`, whose
  image is a `⊥` / Dead-Right leaf or a congruence at a DEAD region (anchor lemma; a region hidden by the
  holding fold makes `M` IFHC: `Env.anchorFoldAbove_m431B`) refuted by DG-3 against `M`'s failing (R);
  then AR-RAISE (`Env.arbC5FoldCore_m431B` → `of_arbField_m428B`) or AW-R (`Env.arbC5ArbCore_m431B` →
  `of_arbNested_m428B`);
* Subtype-MutableBorrow-Dead-Right at `u` in a fold field: DR-ARB (`of_drField_m428B`).

The data predicates `Env.ArbC5FoldData_m431B` / `Env.ArbC5ArbData_m431B` collect what the steps read
(`.step` each); the row `Env.ProgressOpen.arbCurStep_m323I` is read only when neither holds. The
crossing facts of the RAISE-DR packaging are discharged when no selected (hidden) borrow is crossed
between the anchor and the wrapped node (`Value.NoHiddenCross_m431B`).

Proof-side; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **Inversion of a trans-free typing from a reserved-borrow type to a reserved-borrow type**:
    the congruence (or reflexivity), the activation (a dead reservation, Subtype-ReservedBorrow-Left)
    or Subtype-ReservedBorrow-Right. -/
theorem BC.SubtypeTF.resBorrow_res_inv_m431B {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {a β a' β' : Option Lifetime} {τ_p τ_f τ_p' τ_f' : BC.Ty}
    (h : BC.SubtypeTF D Δ Γ Α (.resBorrow a τ_p β τ_f) (.resBorrow a' τ_p' β' τ_f')) :
    (BC.LftLe Γ a a' ∧ BC.LftGe Γ β β' ∧
      BC.SubtypeTF D Δ Γ (BC.LftSet.filterLe Γ β Α) τ_p τ_p' ∧ BC.SubtypeTF D Δ Γ ∅ τ_f' τ_f) ∨
    (BC.LftDead Γ a ∧ BC.SubtypeTF D Δ Γ Α (.mutBorrow β τ_f τ_p) (.resBorrow a' τ_p' β' τ_f')) ∨
    (τ_f'.WellFormed D Δ ∧
      BC.SubtypeTF D Δ Γ Α (.resBorrow a τ_p β τ_f) (.mutBorrow β' τ_f' τ_p')) := by
  cases h with
  | refl he =>
      simp only [BC.Ty.resBorrow.injEq] at he
      obtain ⟨ha, rfl, hb, rfl⟩ := he
      have ha' := congrArg BC.LftVar.toFree? ha
      have hb' := congrArg BC.LftVar.toFree? hb
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at ha' hb'
      subst ha' hb'
      exact .inl ⟨.refl, .refl, .refl rfl, .refl rfl⟩
  | resBorrow h0 h1 hle hge hp hf _ =>
      simp only [BC.Ty.resBorrow.injEq] at h0 h1
      obtain ⟨ha, rfl, hb, rfl⟩ := h0
      obtain ⟨ha₁, rfl, hb₁, rfl⟩ := h1
      have ha' := congrArg BC.LftVar.toFree? ha
      have hb' := congrArg BC.LftVar.toFree? hb
      have ha₁' := congrArg BC.LftVar.toFree? ha₁
      have hb₁' := congrArg BC.LftVar.toFree? hb₁
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at ha' hb' ha₁' hb₁'
      subst ha' hb' ha₁' hb₁'
      exact .inl ⟨hle, hge, hp, hf⟩
  | resBorrowLeft h0 hd h1 =>
      simp only [BC.Ty.resBorrow.injEq] at h0
      obtain ⟨ha, rfl, hb, rfl⟩ := h0
      have ha' := congrArg BC.LftVar.toFree? ha
      have hb' := congrArg BC.LftVar.toFree? hb
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at ha' hb'
      subst ha' hb'
      exact .inr (.inl ⟨hd, h1⟩)
  | resBorrowRight h1 hs hw =>
      simp only [BC.Ty.resBorrow.injEq] at h1
      obtain ⟨ha, rfl, hb, rfl⟩ := h1
      have ha' := congrArg BC.LftVar.toFree? ha
      have hb' := congrArg BC.LftVar.toFree? hb
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at ha' hb'
      subst ha' hb'
      exact .inr (.inr ⟨hw, hs⟩)
  | _ => simp only [reduceCtorEq] at *

/-- **Inversion of a trans-free typing from a reserved-borrow type to a mutable-borrow type**: the
    activation (a dead reservation) or Subtype-MutableBorrow-Dead-Right. -/
theorem BC.SubtypeTF.resBorrow_mut_inv_m431B {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {a β γ : Option Lifetime} {τ_p τ_f P C : BC.Ty}
    (h : BC.SubtypeTF D Δ Γ Α (.resBorrow a τ_p β τ_f) (.mutBorrow γ P C)) :
    (BC.LftDead Γ a ∧ BC.SubtypeTF D Δ Γ Α (.mutBorrow β τ_f τ_p) (.mutBorrow γ P C)) ∨
    (BC.LftDead Γ γ ∧ BC.Forgettable D Δ Γ Α false (.resBorrow a τ_p β τ_f) ∧
      BC.Compat D (.resBorrow a τ_p β τ_f) (.mutBorrow γ P C)) := by
  cases h with
  | resBorrowLeft h0 hd h1 =>
      simp only [BC.Ty.resBorrow.injEq] at h0
      obtain ⟨ha, rfl, hb, rfl⟩ := h0
      have ha' := congrArg BC.LftVar.toFree? ha
      have hb' := congrArg BC.LftVar.toFree? hb
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at ha' hb'
      subst ha' hb'
      exact .inl ⟨hd, h1⟩
  | mutBorrowDeadRight h1 hd hf _ hcomp =>
      simp only [BC.Ty.mutBorrow.injEq] at h1
      obtain ⟨hg, rfl, rfl⟩ := h1
      have hg' := congrArg BC.LftVar.toFree? hg
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at hg'
      subst hg'
      exact .inr ⟨hd, hf, hcomp⟩
  | _ => simp only [reduceCtorEq] at *

/-- A reserved borrow's forgettability is index-free (as a mutable borrow's). -/
theorem BC.Forgettable.resBorrow_anyIndex_m431B {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    (hD : D.WellFormed) {a β : Option Lifetime} {p f : BC.Ty}
    (hw : (BC.Ty.resBorrow a p β f).WellFormed D Δ) {Α : BC.LftSet} {ins : Bool}
    (h : BC.Forgettable D Δ Γ Α ins (.resBorrow a p β f)) (Α' : BC.LftSet) (ins' : Bool) :
    BC.Forgettable D Δ Γ Α' ins' (.resBorrow a p β f) := by
  have hh := h.forgetHead hD hw
  simp only [BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hh
  obtain ⟨hk, hcf⟩ := hh
  exact .resBorrow rfl (.mutBorrow rfl hk hcf.change_alpha_inside)

/-- **m421C's HDR-H variant is IFHC** (m422I's `Env.anchorFoldAbove_m422I`, kernel-checked in its
    scratch; ported): a region `b ≤ x₀` hidden by a fold read at a strict prefix of `π` makes `π`
    lie inside a fold hiding the chain of `x₀`. -/
theorem Env.anchorFoldAbove_m431B {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Ω.hidden.toFinset ∩ Γ.lifetimes = ∅) {b x₀ : Lifetime} {π π_f : Path} {e : PathElem}
    {S : PathElems} {Tau : String} {n : Nat} {αs : Option AdtHeader} {τs : List BC.Ty}
    {υs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hpos : π_f.pos = π.pos) (hπ : π.projs = π_f.projs ++ e :: S)
    (hrf : EnvRead Ω π_f (.adt Tau n false αs τs υs ηs ζ φ)) (hb : b ∈ ηs) (hbh : b ∈ Ω.hidden)
    (hx₀ : x₀ ∈ Ω.hidden) (hxp : x₀ ∉ Env.prot Γ Ω)
    (hle : BC.LftLe (Env.hctx Γ Ω) (some b) (some x₀)) :
    Ω.InsideFoldedHidingChain π x₀ := by
  refine ⟨π_f, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, hπ, hrf, ?_⟩
  rcases Env.hctx_lftLe_hidden_chain hhw hle hbh hx₀ hxp with rfl | hc
  · exact .inl hb
  · exact .inr ⟨b, hb, hc⟩

/-- **DEAD-GOOD of a mutable-borrow type from its top clause and its content's.** -/
theorem BC.Ty.DeadGood_m256A.mutBorrow_m431B {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {β : Option Lifetime} {p c : BC.Ty} (htop : BC.LftDead Γ β → BC.Subtype D Δ Γ ∅ c p)
    (hc : BC.Ty.DeadGood_m256A D Δ Γ c) :
    BC.Ty.DeadGood_m256A D Δ Γ (.mutBorrow (BC.LftVar.ofOpt β) p c) := by
  refine BC.Ty.DeadGood_m256A.of_forall fun P b p' c' hP hb => ?_
  generalize hτ : (BC.Ty.mutBorrow (BC.LftVar.ofOpt β) p c) = τ at hP
  generalize hu : (BC.Ty.mutBorrow (BC.LftVar.ofOpt b) p' c') = u at hP
  cases hP with
  | nil =>
      subst hτ
      simp only [BC.Ty.mutBorrow.injEq] at hu
      obtain ⟨h1, rfl, rfl⟩ := hu
      obtain rfl := BC.LftVar.ofOpt_inj.mp h1
      exact htop hb
  | mutBorrow hP' =>
      simp only [BC.Ty.mutBorrow.injEq] at hτ
      obtain ⟨-, -, rfl⟩ := hτ
      subst hu
      exact hc.apply hP' hb
  | _ => cases hτ

/-- **C5, AR-RAISE in a fold field: the RAISE-DR step from the raised data** (round m431B; m425C's
    dispatch C5, m428B's producer `Env.PostWalkStepRD_m385I.of_arbField_m428B`). At a current-frame
    binding, the fold `K` (no anchor, `ζ = none`) at the folded spine `Q` holds, at the visible path
    `S` of its field `k`, the activated reserved borrow `u = ARB(a, τ_p₁, β, τ_f, c)` of the failing
    subject `M` (at the visible path `P₂` of `c`). The field typing's lockstep reaches `u` at the
    node `u_F`; the RAISED current `τ_p'` (`τ_p₁ ≤ τ_p'` at `∅`) is such that the raised node is
    below `u_F` (`hnew`), the raised stored typing `&β mut (τ_f | τ_p')` is dead-good and well
    formed, valid. The lockstep of `c` against the RAISED typing reaches `M` with an image `u_M`
    that is a `⊥` / Dead-Right leaf, or a mutable-borrow type whose region is not hidden or hidden by
    `K` and whose filtered index at `M`'s view is empty (DG-3: then `M` passes (R) — refuted by `hnt`
    — or is forgettable; a region hidden by `K` makes `M` IFHC — refuted by `hch`). No selected
    borrow is crossed between `K` and `M`. Then a RAISE-DR step exists. -/
theorem Env.arbC5FoldCore_m431B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {Tr : Nat → Lifetime → Prop} (hinv : Env.SimInvariantCore D Δ Γ Ω) {pos : Nat} {x : String}
    {root : Value} (hb : Ω.bindings[pos]? = some (.named x, root))
    (hcur : pos < Ω.curFrame.bindings.length) {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length) {S P₂ : PathElems}
    {a β : Option Lifetime} {τ_p₁ τ_f : BC.Ty} {c : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hS : vs[k].LoanSpineAlong false S)
    (hru : Read vs[k] S (.activatedResBorrow a τ_p₁ β τ_f c))
    (hP₂ : c.LoanSpineAlong false P₂) (hrM : Read c P₂ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω)
    (hch : ¬ Ω.InsideFoldedHidingChain ⟨pos, Q ++ .field k :: (S ++ .loan :: P₂)⟩ α₀)
    (hnt : ¬ HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p)
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d) {F : BC.Ty}
    (hF : (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some F)
    {Α' : BC.LftSet} {u_F : BC.Ty}
    (hLf : Value.LockX_m431B D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] F S Α' u_F)
    {τ_p' : BC.Ty} (hcur0 : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ τ_p₁ τ_p')
    (hcp' : BC.Compat D τ_p' τ_f) (hwp' : τ_p'.WellFormed D Δ.toBC)
    (hvp' : τ_p'.ValidLifetimes (Env.hctx Γ Ω))
    (hgT : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω) (.mutBorrow β τ_f τ_p'))
    (hnew : ∀ c', BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'
      (Value.activatedResBorrow a τ_p' β τ_f c').toBC u_F)
    {Α'' : BC.LftSet} {u_M : BC.Ty}
    (hLc : Value.LockX_m431B D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] S) c
      (.mutBorrow β τ_f τ_p') P₂ Α'' u_M)
    (hleafM : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α''
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC u_M)
    (hMcase : Value.ArbLeafOk_m346B D Δ.toBC (Env.hctx Γ Ω) Α''
        (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) u_M ∨
      ∃ (γ : Option Lifetime) (P C : BC.Ty), u_M = .mutBorrow γ P C ∧
        (∀ g, γ = some g → g ∈ Ω.hidden → g ∈ ηs) ∧
        BC.LftSet.filterLe (Env.hctx Γ Ω) α Α'' = ∅)
    (hnh : ∀ (P₁ P₂' : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime)
      (τ_p_0' τ_p'' : BC.Ty) (w' : Value), .field k :: (S ++ .loan :: P₂) = P₁ ++ .deref :: P₂' →
      Read (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) P₁
        (.mutBorrow ℓ' α₀' α' τ_p_0' τ_p'' w') →
      α₀' ∉ Ω.hidden ∧ ∀ a', α' = some a' → a' ∉ Ω.hidden) :
    ∃ Ω', Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hl : Ω.lookup pos = some root := by simp [Env.lookup, hb]
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfk := (hwfK.foldedField hk).1
  have hSf := Value.LoanSpineAlong.foldedSpine S hS
  have hwfu := Value.WellFormed.read_at_spine hru hwfk hSf
  have hwfu₀ := hwfu
  obtain ⟨hbw, hwfc, -⟩ := hwfu₀
  obtain ⟨-, -, hwff, -, hβc⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hbw
  have hcwf : c.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] S) := by
    simpa only [Value.alphaAt] using hwfc
  have hru' : Read root (Q ++ .field k :: S) (.activatedResBorrow a τ_p₁ β τ_f c) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hru)
  have halu : (Value.activatedResBorrow a τ_p₁ β τ_f c).AllValidLifetimes (Env.hctx Γ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨pos, []⟩) hl (.base rfl rfl))).read hru'
  obtain ⟨-, hβv, -, -, hfv⟩ := halu
  -- the raised stored typing
  have hwT' : (BC.Ty.mutBorrow β τ_f τ_p').WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hcp'.symm, hwff, hwp', hβc⟩
  have hvT' : (BC.Ty.mutBorrow β τ_f τ_p').ValidLifetimes (Env.hctx Γ Ω) :=
    BC.Ty.ValidLifetimes_mutBorrow.mpr
      ⟨by simpa only [BC.LftVar.monadLift_eq_ofOpt] using BC.LftValidV_ofOpt.mpr hβv, hfv, hvp'⟩
  have hraise : BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] S)
      (.resBorrow a τ_p₁ β τ_f) (.resBorrow a τ_p' β τ_f) :=
    (BC.SubtypeTF.resBorrow rfl rfl .refl .refl hcur0.of_empty_alpha (.refl rfl) hwff).toSubtype
  -- `M` and its view
  have hrMr : Read root (Q ++ .field k :: (S ++ .loan :: P₂)) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    have h := hru'.append (Read.cons_iff.mpr ⟨c, rfl, hrM⟩ :
      Read (.activatedResBorrow a τ_p₁ β τ_f c) (.loan :: P₂) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    simpa [List.append_assoc] using h
  have hEM : EnvRead Ω ⟨pos, Q ++ .field k :: (S ++ .loan :: P₂)⟩
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := .base hl hrMr
  have hαh : α₀ ∈ Ω.hidden := List.mem_toFinset.mp (Finset.mem_sdiff.mp hα).1
  have hv := Env.viewUnprot_m431B hwf hhw hEM hαh (Finset.mem_sdiff.mp hα).2
  -- the leaf at `M`: a `⊥` / Dead-Right image (DG-3 refutes the congruence)
  have hok : Value.ArbLeafOk_m346B D Δ.toBC (Env.hctx Γ Ω) Α''
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) u_M := by
    rcases hMcase with hok | ⟨γ, P, C, rfl, hγ, hfe⟩
    · exact hok
    have hleaf' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'' (.mutBorrow α τ_p w.toBC)
        (.mutBorrow γ P C) := by simpa only [Value.toBC] using hleafM
    rcases BC.SubtypeTF.mutBorrow_inv_m431B hleaf' with ⟨hge, hc, hp⟩ | ⟨hd, hf, hcomp⟩
    · exfalso
      by_cases hγh : ∃ g, γ = some g ∧ g ∈ Ω.hidden
      · obtain ⟨g, rfl, hgh⟩ := hγh
        have hle : BC.LftLe (Env.hctx Γ Ω) (some g) (some α₀) :=
          .trans hge (hwf.toWellFormed.viewLe_m107B hEM)
        exact hch (Env.anchorFoldAbove_m431B (π_f := ⟨pos, Q⟩) hhw.2.1 rfl rfl
          (.base hl hrK) (hγ g rfl hgh) hgh hαh (Finset.mem_sdiff.mp hα).2 hle)
      · have hγ' : ∀ g, γ = some g → g ∉ Ω.hidden := fun g hg hgh => hγh ⟨g, hg, hgh⟩
        have hdγ := Env.anchorDead_m431B hhw.2.1 hv hge hγ'
        have hcl := hLc.deadClause .nil hgT hdγ
        rw [hfe] at hc
        exact hnt (BC.Subtype.trans (BC.Subtype.trans hc hcl) hp)
    · exact .inr ⟨γ, P, C, rfl, hd, by simpa only [Value.toBC] using hf,
        by simpa only [Value.toBC] using hcomp⟩
  -- the field re-check of the raised node
  have hfld : ∀ (c' : Value) (d : Value) (f' : Value), Write c P₂ d c' →
      Write vs[k] S (.activatedResBorrow a τ_p' β τ_f c') f' →
      ∀ T_d', D.HasTypeDecl T T_d' →
      ∀ (hk' : k < (T_d'.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt none) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] := by
    intro c' _ f' _ hwS T_d' hT' hk'
    cases hT.unique hT'
    have hFk : (T_d.fieldTypesExists n αs τs (ηs.map some))[k] = F :=
      (List.getElem?_eq_some_iff.mp hF).2
    rw [hFk]
    exact (hLf.rebuild hwS (hnew c')).toSubtype
  have hm : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).HasOpenMb :=
    ⟨[], ℓ, α₀, α, τ_p_0, τ_p, w, .base rfl rfl, by simp,
      fun P₁ e P₂' x he => by simp at he⟩
  have hX : ∀ K' : Value, Value.WalkCrossTracked D Δ (Env.hctx Γ Ω)
      (Env.WalkGate D Γ Tr Ω pos root Q) (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) K'
      (.field k :: (S ++ .loan :: P₂)) := fun _ => Value.WalkCrossTracked.of_notHidden_m428B hcur hnh
  have hwfM := Value.WellFormed.read_at_spine hrM hcwf (Value.LoanSpineAlong.foldedSpine P₂ hP₂)
  have hwM : (BC.Ty.mutBorrow α τ_p w.toBC).WellFormed D Δ.toBC := by
    have h := (hwfM.weak hD).toBCWF
    simpa only [Value.toBC] using h
  rcases hok with ⟨τ_b, rfl⟩ | ⟨β', τ'_p, τ'_c, rfl, hd, hfB, hcomp⟩
  · /- a `⊥` image: the wrap's image is `&∅ mut (⊥τ_p | ⊥τ_p)` -/
    simp only [Value.toBC] at hleafM
    obtain ⟨hfB, hcb, hwb⟩ := BC.SubtypeTF.mutBorrow_bot_inv_m346B hleafM
    obtain ⟨-, hcw, -, -, hwτ⟩ := hwfM
    have hcpb : BC.Compat D τ_p (.bot τ_p) := .symm (.bot rfl .refl)
    have hcomp' : BC.Compat D (.mutBorrow α τ_p w.toBC)
        (.mutBorrow (none : Option Lifetime) (.bot τ_p) (.bot τ_p)) :=
      .mutBorrow (α := α) (β := none) rfl rfl hcpb (.symm (.bot rfl (.symm hcw)))
    have hwTb : (BC.Ty.mutBorrow none (.bot τ_p) (.bot τ_p)).WellFormed D Δ.toBC :=
      BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨.refl, .bot rfl hwτ, .bot rfl hwτ,
        by simp [BC.LftVar.ClosedIn]⟩
    have hvTb : (BC.Ty.mutBorrow none (.bot τ_p) (.bot τ_p)).ValidLifetimes (Env.hctx Γ Ω) := by
      simp [BC.Ty.ValidLifetimes, BC.Ty.allLifetimes, BC.LftValid, BC.LftVar.toFree?]
    have hlf : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α''
        (Value.deadMutBorrow none (.bot τ_p) (.bot τ_p) (.bot τ_p) (.bot τ_p)
          (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).toBC (.bot τ_b) := by
      simp only [Value.toBC]
      exact .bot rfl rfl (.mutBorrow (β := none) rfl .refl (.bot rfl)) (.trans hcb hcomp') hwb
    have hfB' := BC.Forgettable.mutBorrow_anyIndex_m361I hD hwM hfB
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] S) c P₂) false
    exact Env.PostWalkStepRD_m385I.of_arbField_m428B hinv hb hcur hk hQ hrK hS hru hP₂ hrM hraise
      hcp' hwp' hvp' (by simpa only [Value.toBC] using hfB') (.emptyDead rfl)
      (by simpa only [Value.toBC] using hcomp') hwTb hvTb hm
      (fun c' hw => (hLc.rebuild hw hlf).toSubtype) (fun c' f' hw hwS => hfld c' _ f' hw hwS)
      (fun _ _ _ _ => hX _)
  · /- a Dead-Right image: the wrap's image is the target node -/
    have hlf : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α''
        (Value.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c
          (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).toBC (.mutBorrow β' τ'_p τ'_c) :=
      .refl (by simp [Value.toBC])
    have hfB' := BC.Forgettable.mutBorrow_anyIndex_m361I hD hwM
      (by simpa only [Value.toBC] using hfB)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] S) c P₂) false
    exact Env.PostWalkStepRD_m385I.of_arbField_m428B hinv hb hcur hk hQ hrK hS hru hP₂ hrM hraise
      hcp' hwp' hvp' (by simpa only [Value.toBC] using hfB') hd hcomp (hLc.wellFormed hD hwT')
      (hLc.allValid hvT') hm (fun c' hw => (hLc.rebuild hw hlf).toSubtype)
      (fun c' f' hw hwS => hfld c' _ f' hw hwS) (fun _ _ _ _ => hX _)

/-- Proof-only (round m431B): **the field typing's image `u` of an activated reserved borrow
    `&a res τ_p β τ_f` lets its stored current be RAISED to `τ_p'`**: Subtype-ReservedBorrow
    congruence (the image's current) or the activation (a dead reservation) followed by the
    Subtype-MutableBorrow congruence (the image's content type). -/
def BC.Ty.RaiseImg_m431B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (Α : BC.LftSet)
    (a β : Option Lifetime) (τ_p τ_f u τ_p' : BC.Ty) : Prop :=
  (∃ (a' β' : Option Lifetime) (τ_f' : BC.Ty), u = .resBorrow a' τ_p' β' τ_f' ∧
    BC.LftLe Γ a a' ∧ BC.LftGe Γ β β' ∧
    BC.SubtypeTF D Δ Γ (BC.LftSet.filterLe Γ β Α) τ_p τ_p' ∧ BC.SubtypeTF D Δ Γ ∅ τ_f' τ_f) ∨
  (BC.LftDead Γ a ∧ ∃ (γ : Option Lifetime) (P : BC.Ty), u = .mutBorrow γ P τ_p' ∧
    BC.LftGe Γ β γ ∧ BC.Subtype D Δ Γ (BC.LftSet.filterLe Γ β Α) τ_p τ_p' ∧
    BC.Subtype D Δ Γ ∅ P τ_f)

/-- Proof-only (round m431B): **no selected borrow is crossed along `P` in `K`** (current frame:
    none with a hidden initial lifetime). -/
def Value.NoHiddenCross_m431B (Ω : Env) (K : Value) (P : PathElems) : Prop :=
  ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), P = P₁ ++ .deref :: P₂ → Read K P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    α₀ ∉ Ω.hidden ∧ ∀ a, α = some a → a ∉ Ω.hidden

/-- Proof-only (round m431B; m425C's dispatch C5 at a fold container): **the data of a RAISE-DR
    step at the activated reserved borrow of a failing subject `M` held in a fold field**: the
    activated node `u = ARB(a, τ_p₁, β, τ_f, c)` sits at the visible path `S` of the field `k` of a
    fold `K` without anchor at the revealable `Q` of an endable entry root; `M` at the visible path
    `P₂` of `c`. The extended lockstep of the field typing reaches `u` at the node `u_F`, and either
    * (AR-RAISE) `u_F` raises the stored current to `τ_p'` (`BC.Ty.RaiseImg_m431B`, the filtered
      index of the raise empty), the extended lockstep of `c` against the RAISED stored typing
      reaches `M` at `u_M`, a `⊥` / Dead-Right leaf or a mutable-borrow type whose region is not
      hidden or hidden by `K` and whose filtered index at `M`'s view is empty, and no selected
      borrow is crossed between `K` and `M`; or
    * (DR-ARB) `u_F` is a dead mutable-borrow type relating `u` by Subtype-MutableBorrow-Dead-Right
      (crate HG-F), and no selected borrow is crossed between `K` and `u`. -/
def Env.ArbC5FoldData_m431B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω₀ Ω : Env) (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) : Prop :=
  ∃ (x : String) (root : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (k : Nat) (_ : k < vs.length) (S P₂ : PathElems)
    (a : Option Lifetime) (τ_p₁ : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty) (c : Value)
    (T_d : BC.TypeDecl) (F : BC.Ty) (Α' : BC.LftSet) (u_F : BC.Ty),
    Ω.bindings[π_b.pos]? = some (.named x, root) ∧
    π_b.projs = Q ++ .field k :: (S ++ .loan :: P₂) ∧
    Env.EntryEndableRoot_m409B D Δ Γ Alpha Ω₀ x ∧ root.RevealableAlong Q ∧
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧ vs[k].VisibleAlong S ∧
    Read vs[k] S (.activatedResBorrow a τ_p₁ β τ_f c) ∧ c.VisibleAlong P₂ ∧
    Read c P₂ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ D.HasTypeDecl T T_d ∧
    (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some F ∧
    Value.LockX_m431B D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω)
      (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω) ∅ root Q) vs[k] F S Α' u_F ∧
    ((∃ (τ_p' : BC.Ty) (Α'' : BC.LftSet) (u_M : BC.Ty),
        BC.Ty.RaiseImg_m431B D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω) Α' a β τ_p₁ τ_f u_F
          τ_p' ∧
        BC.LftSet.filterLe (Env.hctx (Γ.endLifetimes Alpha) Ω) β Α' = ∅ ∧
        Value.LockX_m431B D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω)
          (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω)
            (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω) ∅ root Q) vs[k] S) c
          (.mutBorrow β τ_f τ_p') P₂ Α'' u_M ∧
        BC.SubtypeTF D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω) Α''
          (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC u_M ∧
        (Value.ArbLeafOk_m346B D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω) Α''
            (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) u_M ∨
          ∃ (γ : Option Lifetime) (P C : BC.Ty), u_M = .mutBorrow γ P C ∧
            (∀ g, γ = some g → g ∈ Ω.hidden → g ∈ ηs) ∧
            BC.LftSet.filterLe (Env.hctx (Γ.endLifetimes Alpha) Ω) α Α'' = ∅) ∧
        Value.NoHiddenCross_m431B Ω (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)
          (.field k :: (S ++ .loan :: P₂))) ∨
      (∃ (γ : Option Lifetime) (P C : BC.Ty), u_F = .mutBorrow γ P C ∧
        BC.LftDead (Env.hctx (Γ.endLifetimes Alpha) Ω) γ ∧
        BC.Forgettable D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω) Α' false
          (.resBorrow a τ_p₁ β τ_f) ∧
        BC.Compat D (.resBorrow a τ_p₁ β τ_f) u_F ∧
        Value.NoHiddenCross_m431B Ω (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)
          (.field k :: S)))

/-- A visible path crosses no virtual mutable loan. -/
theorem Value.VisibleAlong.noVml_m431B {v : Value} {P : PathElems} (h : v.VisibleAlong P) :
    v.NoVmlAlong P := by
  intro P₁ e P₂ x hP hr a b c τ l hx
  subst hP hx
  have hv := ((Read.visibleAlong_append hr (e :: P₂)).mp h).2
  obtain ⟨c', hc', -⟩ := Value.visibleAlong_cons.mp hv
  simp [Value.visibleChildAt] at hc'

/-- **C5 at a fold container: the RAISE-DR step from its data** (round m431B). -/
theorem Env.ArbC5FoldData_m431B.step {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω₀ Ω : Env} {Tr : Nat → Lifetime → Prop}
    (hinv : Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) Ω)
    (hdg : Env.DeadGoodW_m403I D Δ Γ Alpha Ω₀ Ω) {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot (Γ.endLifetimes Alpha) Ω)
    (hch : ¬ Ω.InsideFoldedHidingChain π_b α₀)
    (hnt : ¬ HasType D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω) ∅ w τ_p)
    (h : Env.ArbC5FoldData_m431B D Δ Γ Alpha Ω₀ Ω π_b ℓ α₀ α τ_p_0 τ_p w) :
    ∃ Ω', Env.PostWalkStepRD_m385I D Δ (Γ.endLifetimes Alpha) Tr Ω Ω' := by
  obtain ⟨x, root, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, S, P₂, a, τ_p₁, β, τ_f, c, T_d, F, Α',
    u_F, hb, hπ, hE, hQrev, hrK, hSv, hru, hvis, hrM, hT, hF, hLf, hcase⟩ := h
  obtain ⟨pos, projs⟩ := π_b
  simp only at hb hπ hcur
  subst hπ
  set Γ' := Γ.endLifetimes Alpha with hΓ'
  have hwf : Env.WellFormedAndLive D Δ Γ' Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ' Ω := hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hl : Ω.lookup pos = some root := by simp [Env.lookup, hb]
  have hQ := Value.RevealableAlong.foldedSpine_m140D Q hQrev
  have hS : vs[k].LoanSpineAlong false S := Value.VisibleAlong.loanSpine S hSv
  have hP₂ : c.LoanSpineAlong false P₂ := Value.VisibleAlong.loanSpine P₂ hvis
  have hwfr := hwf.bindingsWf _ hmem
  have hwfK := Value.WellFormed.read_at_spine hrK hwfr hQ
  -- the field type: well formed, valid, dead-good
  have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length :=
    (List.getElem?_eq_some_iff.mp hF).1
  have hFk : (T_d.fieldTypesExists n αs τs (ηs.map some))[k] = F :=
    (List.getElem?_eq_some_iff.mp hF).2
  have hwF : F.WellFormed D Δ.toBC := by
    have hwfK₀ := hwfK
    obtain ⟨T_d', hT', -, -, hτs, -, -, -, -, -, -, -, hτwf⟩ := hwfK₀
    cases hT.unique hT'
    rw [← hFk]
    exact BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτs.symm hτwf k hk'
  have hvF : F.ValidLifetimes (Env.hctx Γ' Ω) := by
    have halK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).AllValidLifetimes
        (Env.hctx Γ' Ω) :=
      (hwf.allLive_read_hctx (EnvRead.base (π := ⟨pos, []⟩) hl (.base rfl rfl))).read hrK
    obtain ⟨hαs, hτsv, -, -, -⟩ := halK
    have hηs : ∀ γ ∈ ηs.map some, BC.LftLiveOpt (Env.hctx Γ' Ω) γ := by
      intro γ hγ
      obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
      exact (Env.hctx_live_mem_iff _ Ω η).mpr
        (.inr ((EnvRead.base (π := ⟨pos, Q⟩) hl hrK).hidden_subset η (by simp [Value.hidden, hη])))
    rw [← hFk]
    exact BC.TypeDecl.fieldTypesExists_allLive hαs hτsv n (fun γ hγ => (hηs γ hγ).valid)
      (List.getElem_mem hk')
  have hgF : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ' Ω) F :=
    Value.foldFieldDeadGood_m409B hD hQ hrK hwfr (hhw.2.2.2 _ _ hmem)
      (Env.hiddenLive_of_lookup_hctx hl _) (hdg.root_m409B hwf hhw hb hcur hE) hT hF
  have hwuF := hLf.wellFormed hD hwF
  have hvuF := hLf.allValid hvF
  have hwfk := (hwfK.foldedField hk).1
  have hwfu := Value.WellFormed.read_at_spine hru hwfk (Value.LoanSpineAlong.foldedSpine S hS)
  have hwfu₀ := hwfu
  obtain ⟨hbw, -, -⟩ := hwfu₀
  obtain ⟨-, hwp₁, hwff, -, -⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hbw
  rcases hcase with ⟨τ_p', Α'', u_M, hRI, hfe, hLc, hleafM, hMcase, hnh⟩ |
      ⟨γ, P, C, rfl, hdγ, hfB, hcomp, hnh⟩
  · /- AR-RAISE -/
    rcases hRI with ⟨a', β', τ_f', rfl, hle, hge, hcp, hff⟩ |
        ⟨hda, γ, P, rfl, hge, hcp, hPf⟩
    · /- congruence: the field's current -/
      obtain ⟨hcuF, hwp', hwf', -, -⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hwuF
      obtain ⟨-, -, hvp', -⟩ := BC.Ty.ValidLifetimes_resBorrow.mp hvuF
      rw [hfe] at hcp
      have hcp' : BC.Compat D τ_p' τ_f :=
        hcuF.trans (hff.toSubtype.toCompat hD hwf')
      have hgN : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ' Ω)
          (.mutBorrow (BC.LftVar.ofOpt β') τ_f' τ_p') := by
        obtain ⟨P', hP'⟩ := hLf.gpath (ok := fun g => ¬ BC.LftDead (Env.hctx Γ' Ω) g)
        have h2 := hP'.append (.resBorrow .nil)
        simp only [BC.LftVar.monadLift_eq_ofOpt] at h2
        exact hgF.along h2
      have hgT : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ' Ω) (.mutBorrow β τ_f τ_p') := by
        have := BC.Ty.DeadGood_m256A.mutBorrow_m431B (β := β) (p := τ_f) (c := τ_p')
          (fun hdβ => BC.Subtype.trans (hgN.apply .nil (BC.LftDead.leDead hdβ hge))
            hff.toSubtype)
          (hgN.along (.mutBorrow .nil))
        simpa only [BC.LftVar.monadLift_eq_ofOpt] using this
      exact Env.arbC5FoldCore_m431B hinv hb hcur hk hQ hrK hS hru hP₂ hrM hα hch hnt hT hF hLf
        hcp hcp' hwp' hvp' hgT
        (fun c' => by
          simp only [Value.toBC]
          exact .resBorrow rfl rfl hle hge (.refl rfl) hff hwf')
        hLc hleafM hMcase hnh
    · /- activation: the field's content type -/
      obtain ⟨hcPC, hwP, hwp', -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwuF
      obtain ⟨-, -, hvp'⟩ := BC.Ty.ValidLifetimes_mutBorrow.mp hvuF
      rw [hfe] at hcp
      have hcur0 : BC.SubtypeTF D Δ.toBC (Env.hctx Γ' Ω) ∅ τ_p₁ τ_p' :=
        BC.Subtype.toTransFree hD hwp₁ hcp
      have hcp' : BC.Compat D τ_p' τ_f := hcPC.symm.trans (hPf.toCompat hD hwP)
      have hgN : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ' Ω) (.mutBorrow γ P τ_p') := by
        obtain ⟨P', hP'⟩ := hLf.gpath (ok := fun g => ¬ BC.LftDead (Env.hctx Γ' Ω) g)
        exact hgF.along hP'
      have hgN' : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ' Ω)
          (.mutBorrow (BC.LftVar.ofOpt γ) P τ_p') := by
        simpa only [BC.LftVar.monadLift_eq_ofOpt] using hgN
      have hgT : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ' Ω) (.mutBorrow β τ_f τ_p') := by
        have := BC.Ty.DeadGood_m256A.mutBorrow_m431B (β := β) (p := τ_f) (c := τ_p')
          (fun hdβ => BC.Subtype.trans (hgN'.apply .nil (BC.LftDead.leDead hdβ hge)) hPf)
          (hgN'.along (.mutBorrow .nil))
        simpa only [BC.LftVar.monadLift_eq_ofOpt] using this
      exact Env.arbC5FoldCore_m431B hinv hb hcur hk hQ hrK hS hru hP₂ hrM hα hch hnt hT hF hLf
        hcur0 hcp' hwp' hvp' hgT
        (fun c' => by
          simp only [Value.toBC]
          exact .resBorrowLeft rfl hda (.mutBorrow rfl rfl hge (BC.Subtype.toTransFree hD hwP hPf)
            (.refl rfl) hwP))
        hLc hleafM hMcase hnh
  · /- DR-ARB: the whole activated node dead-wrapped -/
    have hm : (Value.activatedResBorrow a τ_p₁ β τ_f c).HasOpenMb :=
      ⟨.loan :: P₂, ℓ, α₀, α, τ_p_0, τ_p, w, Read.cons_iff.mpr ⟨c, rfl, hrM⟩,
        by simp [(Value.LoanSpineAlong.foldedSpine P₂ hP₂).var_bot_not_mem.2],
        fun P₁ e P₂' y hP hy => by
          cases P₁ with
          | nil =>
              cases Read.det hy (.base rfl rfl)
              simp
          | cons e₁ P₁' =>
              simp only [List.cons_append, List.cons.injEq] at hP
              obtain ⟨rfl, hP⟩ := hP
              obtain ⟨c₁, hc₁, hy'⟩ := Read.cons_iff.mp hy
              simp only [Value.childAt, Option.some.injEq] at hc₁
              subst hc₁
              exact hvis.noVml_m431B P₁' e P₂' y hP hy'⟩
    have hfB' := BC.Forgettable.resBorrow_anyIndex_m431B hD hbw hfB
      (Value.alphaAt (Env.hctx Γ' Ω) (Value.alphaAt (Env.hctx Γ' Ω) ∅ root Q) vs[k] S) false
    exact Env.PostWalkStepRD_m385I.of_drField_m428B hinv hb hcur hk hQ hrK hS hru
      (by simpa only [Value.toBC] using hfB') hdγ (by simpa only [Value.toBC] using hcomp)
      hwuF hvuF hm
      (fun f' hwS T_d' hT' hk'' => by
        cases hT.unique hT'
        rw [hFk]
        exact (hLf.rebuild hwS (.refl (by simp [Value.toBC]))).toSubtype)
      (fun _ _ => Value.WalkCrossTracked.of_notHidden_m428B hcur hnh)

/-- **C5, AW-R: the RAISE-DR step at an outer activated anchor from the raised data** (round
    m431B; m425C's C2, m428B's `Env.PostWalkStepRD_m385I.of_arbNested_m428B`): as
    `Env.arbC5FoldCore_m431B` with the outer activated reserved borrow `q` (stored types kept) in
    place of the fold, its stored typing in place of the field type; the region of `M`'s image must
    not be hidden (no fold holds the inner borrow). -/
theorem Env.arbC5ArbCore_m431B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {Tr : Nat → Lifetime → Prop} (hinv : Env.SimInvariantCore D Δ Γ Ω) {pos : Nat} {x : String}
    {root : Value} (hb : Ω.bindings[pos]? = some (.named x, root))
    (hcur : pos < Ω.curFrame.bindings.length) {Q : PathElems}
    {a_q β_q : Option Lifetime} {τ_pq τ_fq : BC.Ty} {c_q : Value} {R P₂ : PathElems}
    {a β : Option Lifetime} {τ_p₁ τ_f : BC.Ty} {c : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResBorrow a_q τ_pq β_q τ_fq c_q))
    (hR : c_q.LoanSpineAlong false R)
    (hru : Read c_q R (.activatedResBorrow a τ_p₁ β τ_f c))
    (hP₂ : c.LoanSpineAlong false P₂) (hrM : Read c P₂ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω)
    (hnt : ¬ HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p)
    {Α' : BC.LftSet} {u_q : BC.Ty}
    (hLq : Value.LockX_m431B D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c_q (.mutBorrow β_q τ_fq τ_pq) R Α' u_q)
    {τ_p' : BC.Ty} (hcur0 : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ τ_p₁ τ_p')
    (hcp' : BC.Compat D τ_p' τ_f) (hwp' : τ_p'.WellFormed D Δ.toBC)
    (hvp' : τ_p'.ValidLifetimes (Env.hctx Γ Ω))
    (hgT : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω) (.mutBorrow β τ_f τ_p'))
    (hnew : ∀ c', BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'
      (Value.activatedResBorrow a τ_p' β τ_f c').toBC u_q)
    {Α'' : BC.LftSet} {u_M : BC.Ty}
    (hLc : Value.LockX_m431B D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c_q R) c
      (.mutBorrow β τ_f τ_p') P₂ Α'' u_M)
    (hleafM : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α''
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC u_M)
    (hMcase : Value.ArbLeafOk_m346B D Δ.toBC (Env.hctx Γ Ω) Α''
        (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) u_M ∨
      ∃ (γ : Option Lifetime) (P C : BC.Ty), u_M = .mutBorrow γ P C ∧
        (∀ g, γ = some g → g ∉ Ω.hidden) ∧
        BC.LftSet.filterLe (Env.hctx Γ Ω) α Α'' = ∅)
    (hnh : Value.NoHiddenCross_m431B Ω (.activatedResBorrow a_q τ_pq β_q τ_fq c_q)
      (.loan :: (R ++ .loan :: P₂))) :
    ∃ Ω', Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hl : Ω.lookup pos = some root := by simp [Env.lookup, hb]
  have hwfq := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfq₀ := hwfq
  obtain ⟨-, hwfcq, -⟩ := hwfq₀
  have hwfcq' : c_q.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) := by
    simpa only [Value.alphaAt] using hwfcq
  have hwfu := Value.WellFormed.read_at_spine hru hwfcq'
    (Value.LoanSpineAlong.foldedSpine R hR)
  have hwfu₀ := hwfu
  obtain ⟨hbw, hwfc, -⟩ := hwfu₀
  obtain ⟨-, -, hwff, -, hβc⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hbw
  have hcwf : c.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c_q R) := by
    simpa only [Value.alphaAt] using hwfc
  have hru' : Read root ((Q ++ [.loan]) ++ R) (.activatedResBorrow a τ_p₁ β τ_f c) :=
    (hrK.append Read.arbLoan_m428B).append hru
  have halu : (Value.activatedResBorrow a τ_p₁ β τ_f c).AllValidLifetimes (Env.hctx Γ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨pos, []⟩) hl (.base rfl rfl))).read hru'
  obtain ⟨-, hβv, -, -, hfv⟩ := halu
  have hwT' : (BC.Ty.mutBorrow β τ_f τ_p').WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hcp'.symm, hwff, hwp', hβc⟩
  have hvT' : (BC.Ty.mutBorrow β τ_f τ_p').ValidLifetimes (Env.hctx Γ Ω) :=
    BC.Ty.ValidLifetimes_mutBorrow.mpr
      ⟨by simpa only [BC.LftVar.monadLift_eq_ofOpt] using BC.LftValidV_ofOpt.mpr hβv, hfv, hvp'⟩
  have hraise : BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c_q R)
      (.resBorrow a τ_p₁ β τ_f) (.resBorrow a τ_p' β τ_f) :=
    (BC.SubtypeTF.resBorrow rfl rfl .refl .refl hcur0.of_empty_alpha (.refl rfl) hwff).toSubtype
  have hrMr : Read root ((Q ++ [.loan]) ++ R ++ .loan :: P₂) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    hru'.append (Read.cons_iff.mpr ⟨c, rfl, hrM⟩ :
      Read (.activatedResBorrow a τ_p₁ β τ_f c) (.loan :: P₂) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
  have hEM : EnvRead Ω ⟨pos, (Q ++ [.loan]) ++ R ++ .loan :: P₂⟩
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := .base hl hrMr
  have hαh : α₀ ∈ Ω.hidden := List.mem_toFinset.mp (Finset.mem_sdiff.mp hα).1
  have hv := Env.viewUnprot_m431B hwf hhw hEM hαh (Finset.mem_sdiff.mp hα).2
  have hok : Value.ArbLeafOk_m346B D Δ.toBC (Env.hctx Γ Ω) Α''
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) u_M := by
    rcases hMcase with hok | ⟨γ, P, C, rfl, hγ, hfe⟩
    · exact hok
    have hleaf' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'' (.mutBorrow α τ_p w.toBC)
        (.mutBorrow γ P C) := by simpa only [Value.toBC] using hleafM
    rcases BC.SubtypeTF.mutBorrow_inv_m431B hleaf' with ⟨hge, hc, hp⟩ | ⟨hd, hf, hcomp⟩
    · exfalso
      have hdγ := Env.anchorDead_m431B hhw.2.1 hv hge hγ
      have hcl := hLc.deadClause .nil hgT hdγ
      rw [hfe] at hc
      exact hnt (BC.Subtype.trans (BC.Subtype.trans hc hcl) hp)
    · exact .inr ⟨γ, P, C, rfl, hd, by simpa only [Value.toBC] using hf,
        by simpa only [Value.toBC] using hcomp⟩
  have hreq : ∀ (c' d c_q' : Value), Write c P₂ d c' →
      Write c_q R (.activatedResBorrow a τ_p' β τ_f c') c_q' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
        c_q'.toBC (.mutBorrow β_q τ_fq τ_pq) :=
    fun c' _ _ _ hwR => (hLq.rebuild hwR (hnew c')).toSubtype
  have hm : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).HasOpenMb :=
    ⟨[], ℓ, α₀, α, τ_p_0, τ_p, w, .base rfl rfl, by simp,
      fun P₁ e P₂' x he => by simp at he⟩
  have hX : ∀ K' : Value, Value.WalkCrossTracked D Δ (Env.hctx Γ Ω)
      (Env.WalkGate D Γ Tr Ω pos root Q) (.activatedResBorrow a_q τ_pq β_q τ_fq c_q) K'
      (.loan :: (R ++ .loan :: P₂)) := fun _ => Value.WalkCrossTracked.of_notHidden_m428B hcur hnh
  have hwfM := Value.WellFormed.read_at_spine hrM hcwf (Value.LoanSpineAlong.foldedSpine P₂ hP₂)
  have hwM : (BC.Ty.mutBorrow α τ_p w.toBC).WellFormed D Δ.toBC := by
    have h := (hwfM.weak hD).toBCWF
    simpa only [Value.toBC] using h
  rcases hok with ⟨τ_b, rfl⟩ | ⟨β', τ'_p, τ'_c, rfl, hd, hfB, hcomp⟩
  · simp only [Value.toBC] at hleafM
    obtain ⟨hfB, hcb, hwb⟩ := BC.SubtypeTF.mutBorrow_bot_inv_m346B hleafM
    obtain ⟨-, hcw, -, -, hwτ⟩ := hwfM
    have hcpb : BC.Compat D τ_p (.bot τ_p) := .symm (.bot rfl .refl)
    have hcomp' : BC.Compat D (.mutBorrow α τ_p w.toBC)
        (.mutBorrow (none : Option Lifetime) (.bot τ_p) (.bot τ_p)) :=
      .mutBorrow (α := α) (β := none) rfl rfl hcpb (.symm (.bot rfl (.symm hcw)))
    have hwTb : (BC.Ty.mutBorrow none (.bot τ_p) (.bot τ_p)).WellFormed D Δ.toBC :=
      BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨.refl, .bot rfl hwτ, .bot rfl hwτ,
        by simp [BC.LftVar.ClosedIn]⟩
    have hvTb : (BC.Ty.mutBorrow none (.bot τ_p) (.bot τ_p)).ValidLifetimes (Env.hctx Γ Ω) := by
      simp [BC.Ty.ValidLifetimes, BC.Ty.allLifetimes, BC.LftValid, BC.LftVar.toFree?]
    have hlf : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α''
        (Value.deadMutBorrow none (.bot τ_p) (.bot τ_p) (.bot τ_p) (.bot τ_p)
          (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).toBC (.bot τ_b) := by
      simp only [Value.toBC]
      exact .bot rfl rfl (.mutBorrow (β := none) rfl .refl (.bot rfl)) (.trans hcb hcomp') hwb
    have hfB' := BC.Forgettable.mutBorrow_anyIndex_m361I hD hwM hfB
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c_q R) c P₂) false
    exact Env.PostWalkStepRD_m385I.of_arbNested_m428B hinv hb hcur hQ hrK hR hru hP₂ hrM hraise
      hcp' hwp' hvp' (by simpa only [Value.toBC] using hfB') (.emptyDead rfl)
      (by simpa only [Value.toBC] using hcomp') hwTb hvTb hm
      (fun c' hw => (hLc.rebuild hw hlf).toSubtype) (fun c' c_q' hw hwR => hreq c' _ c_q' hw hwR)
      (fun _ _ _ _ => hX _)
  · have hlf : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α''
        (Value.deadMutBorrow β' τ'_p τ'_p τ'_c τ'_c
          (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).toBC (.mutBorrow β' τ'_p τ'_c) :=
      .refl (by simp [Value.toBC])
    have hfB' := BC.Forgettable.mutBorrow_anyIndex_m361I hD hwM
      (by simpa only [Value.toBC] using hfB)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c_q R) c P₂) false
    exact Env.PostWalkStepRD_m385I.of_arbNested_m428B hinv hb hcur hQ hrK hR hru hP₂ hrM hraise
      hcp' hwp' hvp' (by simpa only [Value.toBC] using hfB') hd hcomp (hLc.wellFormed hD hwT')
      (hLc.allValid hvT') hm (fun c' hw => (hLc.rebuild hw hlf).toSubtype)
      (fun c' c_q' hw hwR => hreq c' _ c_q' hw hwR) (fun _ _ _ _ => hX _)

/-- Proof-only (round m431B; m425C's C2, AW-R): **the data of a RAISE-DR step at the activated
    reserved borrow of a failing subject `M` held in the content of an outer activated reserved
    borrow `q`** (no fold between them): as `Env.ArbC5FoldData_m431B`'s AR-RAISE alternative with
    `q`'s stored typing in place of the field type, `q` (stored types kept) the anchor, and the
    region of `M`'s image not hidden. -/
def Env.ArbC5ArbData_m431B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω₀ Ω : Env) (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) : Prop :=
  ∃ (x : String) (root : Value) (Q : PathElems) (a_q β_q : Option Lifetime) (τ_pq τ_fq : BC.Ty)
    (c_q : Value) (R P₂ : PathElems) (a : Option Lifetime) (τ_p₁ : BC.Ty) (β : Option Lifetime)
    (τ_f : BC.Ty) (c : Value) (Α' : BC.LftSet) (u_q τ_p' : BC.Ty) (Α'' : BC.LftSet) (u_M : BC.Ty),
    Ω.bindings[π_b.pos]? = some (.named x, root) ∧
    π_b.projs = Q ++ .loan :: (R ++ .loan :: P₂) ∧
    Env.EntryEndableRoot_m409B D Δ Γ Alpha Ω₀ x ∧ root.RevealableAlong Q ∧
    Read root Q (.activatedResBorrow a_q τ_pq β_q τ_fq c_q) ∧ c_q.VisibleAlong R ∧
    Read c_q R (.activatedResBorrow a τ_p₁ β τ_f c) ∧ c.VisibleAlong P₂ ∧
    Read c P₂ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
    Value.LockX_m431B D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω)
      (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω) ∅ root Q) c_q
      (.mutBorrow β_q τ_fq τ_pq) R Α' u_q ∧
    BC.Ty.RaiseImg_m431B D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω) Α' a β τ_p₁ τ_f u_q τ_p' ∧
    BC.LftSet.filterLe (Env.hctx (Γ.endLifetimes Alpha) Ω) β Α' = ∅ ∧
    Value.LockX_m431B D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω)
      (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω)
        (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω) ∅ root Q) c_q R) c
      (.mutBorrow β τ_f τ_p') P₂ Α'' u_M ∧
    BC.SubtypeTF D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω) Α''
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC u_M ∧
    (Value.ArbLeafOk_m346B D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω) Α''
        (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) u_M ∨
      ∃ (γ : Option Lifetime) (P C : BC.Ty), u_M = .mutBorrow γ P C ∧
        (∀ g, γ = some g → g ∉ Ω.hidden) ∧
        BC.LftSet.filterLe (Env.hctx (Γ.endLifetimes Alpha) Ω) α Α'' = ∅) ∧
    Value.NoHiddenCross_m431B Ω (.activatedResBorrow a_q τ_pq β_q τ_fq c_q)
      (.loan :: (R ++ .loan :: P₂))

/-- **C5, AW-R: the RAISE-DR step from its data** (round m431B). -/
theorem Env.ArbC5ArbData_m431B.step {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω₀ Ω : Env} {Tr : Nat → Lifetime → Prop}
    (hinv : Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) Ω)
    (hdg : Env.DeadGoodW_m403I D Δ Γ Alpha Ω₀ Ω) {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot (Γ.endLifetimes Alpha) Ω)
    (hnt : ¬ HasType D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω) ∅ w τ_p)
    (h : Env.ArbC5ArbData_m431B D Δ Γ Alpha Ω₀ Ω π_b ℓ α₀ α τ_p_0 τ_p w) :
    ∃ Ω', Env.PostWalkStepRD_m385I D Δ (Γ.endLifetimes Alpha) Tr Ω Ω' := by
  obtain ⟨x, root, Q, a_q, β_q, τ_pq, τ_fq, c_q, R, P₂, a, τ_p₁, β, τ_f, c, Α', u_q, τ_p', Α'', u_M,
    hb, -, hE, hQrev, hrK, hRv, hru, hvis, hrM, hLq, hRI, hfe, hLc, hleafM, hMcase, hnh⟩ := h
  set Γ' := Γ.endLifetimes Alpha with hΓ'
  have hwf : Env.WellFormedAndLive D Δ Γ' Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ' Ω := hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hb]
  have hQ := Value.RevealableAlong.foldedSpine_m140D Q hQrev
  have hR : c_q.LoanSpineAlong false R := Value.VisibleAlong.loanSpine R hRv
  have hP₂ : c.LoanSpineAlong false P₂ := Value.VisibleAlong.loanSpine P₂ hvis
  have hwfq := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  obtain ⟨hbwq, hwfcq, -⟩ := hwfq
  obtain ⟨hcq, hwpq, hwfq', -, hβq⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hbwq
  have hwTq : (BC.Ty.mutBorrow β_q τ_fq τ_pq).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hcq.symm, hwfq', hwpq, hβq⟩
  have halq : (Value.activatedResBorrow a_q τ_pq β_q τ_fq c_q).AllValidLifetimes
      (Env.hctx Γ' Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨π_b.pos, []⟩) hl (.base rfl rfl))).read hrK
  obtain ⟨-, hβqv, -, hpqv, hfqv⟩ := halq
  have hvTq : (BC.Ty.mutBorrow β_q τ_fq τ_pq).ValidLifetimes (Env.hctx Γ' Ω) :=
    BC.Ty.ValidLifetimes_mutBorrow.mpr
      ⟨by simpa only [BC.LftVar.monadLift_eq_ofOpt] using BC.LftValidV_ofOpt.mpr hβqv, hfqv, hpqv⟩
  have hgF := hdg.arbStored_m431B hwf hhw hb hcur hE hQrev hrK
  have hwuF := hLq.wellFormed hD hwTq
  have hvuF := hLq.allValid hvTq
  have hwfcq' : c_q.WellFormed D Δ (Env.hctx Γ' Ω) (Value.alphaAt (Env.hctx Γ' Ω) ∅ root Q) := by
    simpa only [Value.alphaAt] using hwfcq
  have hwfu := Value.WellFormed.read_at_spine hru hwfcq' (Value.LoanSpineAlong.foldedSpine R hR)
  obtain ⟨hbw, -, -⟩ := hwfu
  obtain ⟨-, hwp₁, -, -, -⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hbw
  rcases hRI with ⟨a', β', τ_f', rfl, hle, hge, hcp, hff⟩ | ⟨hda, γ, P, rfl, hge, hcp, hPf⟩
  · obtain ⟨hcuF, hwp', hwf', -, -⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hwuF
    obtain ⟨-, -, hvp', -⟩ := BC.Ty.ValidLifetimes_resBorrow.mp hvuF
    rw [hfe] at hcp
    have hcp' : BC.Compat D τ_p' τ_f := hcuF.trans (hff.toSubtype.toCompat hD hwf')
    have hgN : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ' Ω)
        (.mutBorrow (BC.LftVar.ofOpt β') τ_f' τ_p') := by
      obtain ⟨P', hP'⟩ := hLq.gpath (ok := fun g => ¬ BC.LftDead (Env.hctx Γ' Ω) g)
      have h2 := hP'.append (.resBorrow .nil)
      have hgF' : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ' Ω)
          (.mutBorrow (BC.LftVar.ofOpt β_q) τ_fq τ_pq) := by
        simpa only [BC.LftVar.monadLift_eq_ofOpt] using hgF
      simp only [BC.LftVar.monadLift_eq_ofOpt] at h2
      exact hgF'.along h2
    have hgT : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ' Ω) (.mutBorrow β τ_f τ_p') := by
      have := BC.Ty.DeadGood_m256A.mutBorrow_m431B (β := β) (p := τ_f) (c := τ_p')
        (fun hdβ => BC.Subtype.trans (hgN.apply .nil (BC.LftDead.leDead hdβ hge))
          hff.toSubtype)
        (hgN.along (.mutBorrow .nil))
      simpa only [BC.LftVar.monadLift_eq_ofOpt] using this
    exact Env.arbC5ArbCore_m431B hinv hb hcur hQ hrK hR hru hP₂ hrM hα hnt hLq hcp hcp' hwp' hvp'
      hgT (fun c' => by
        simp only [Value.toBC]
        exact .resBorrow rfl rfl hle hge (.refl rfl) hff hwf')
      hLc hleafM hMcase hnh
  · obtain ⟨hcPC, hwP, hwp', -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwuF
    obtain ⟨-, -, hvp'⟩ := BC.Ty.ValidLifetimes_mutBorrow.mp hvuF
    rw [hfe] at hcp
    have hcur0 : BC.SubtypeTF D Δ.toBC (Env.hctx Γ' Ω) ∅ τ_p₁ τ_p' :=
      BC.Subtype.toTransFree hD hwp₁ hcp
    have hcp' : BC.Compat D τ_p' τ_f := hcPC.symm.trans (hPf.toCompat hD hwP)
    have hgN : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ' Ω) (.mutBorrow γ P τ_p') := by
      obtain ⟨P', hP'⟩ := hLq.gpath (ok := fun g => ¬ BC.LftDead (Env.hctx Γ' Ω) g)
      exact hgF.along hP'
    have hgN' : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ' Ω)
        (.mutBorrow (BC.LftVar.ofOpt γ) P τ_p') := by
      simpa only [BC.LftVar.monadLift_eq_ofOpt] using hgN
    have hgT : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ' Ω) (.mutBorrow β τ_f τ_p') := by
      have := BC.Ty.DeadGood_m256A.mutBorrow_m431B (β := β) (p := τ_f) (c := τ_p')
        (fun hdβ => BC.Subtype.trans (hgN'.apply .nil (BC.LftDead.leDead hdβ hge)) hPf)
        (hgN'.along (.mutBorrow .nil))
      simpa only [BC.LftVar.monadLift_eq_ofOpt] using this
    exact Env.arbC5ArbCore_m431B hinv hb hcur hQ hrK hR hru hP₂ hrM hα hnt hLq hcur0 hcp' hwp'
      hvp' hgT (fun c' => by
        simp only [Value.toBC]
        exact .resBorrowLeft rfl hda (.mutBorrow rfl rfl hge (BC.Subtype.toTransFree hD hwP hPf)
          (.refl rfl) hwP))
      hLc hleafM hMcase hnh

end BorrowCheck.LLBCA

end
