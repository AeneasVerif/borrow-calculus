module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedFormSteps
public import BorrowCheck.BC.Proofs.EndableEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.HiddenEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.EndAnchors

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)
open BorrowCheck.LLBCA.PinnedFormSteps (PinnedResidue)

/-! # `pinned_dead_forms` during an End phase: the pending set and its discharge at the phase end

`reports/bc3-hcs-design-v17.md` R27.26 §1.1. Proof-only. The pending-relative field is not stored
in `Env.ReorgInvariant` (R2b): it holds at every state of the phase by
`Env.PinnedDeadForms.except_pdfPending`, from the entry's `pinned_dead_forms` and the constancy of
`kill(Γ, Α)^Ω` along the phase (`ReorgEnd.hctx_eq`, `Env.EndLifetimes.hctx_eq`), so no step lemma
has to carry it; `Env.ReorgInvariant.pinnedDeadForms_endExit` discharges it at the post-End state
(proved and exported by `reorganization_endLifetimes_phase`, but not consumed by the exit `sim_inv`:
the carries across the closing drop, the wrap walk and the pins are missing). The exit `sim_inv` of
the regular End takes `pinned_dead_forms` from the state-local discharge at the exit state
(`Env.PinnedDeadForms.of_endable_stateLocal`, below). No rule, invariant or theorem statement is
changed.

* `Env.PdfSubject`, `Env.PdfPending`, `Env.PinnedDeadFormsExcept`: the subjects of
  `pinned_dead_forms`, the ones created during the phase (pending: their form is owed at the phase
  end), and `pinned_dead_forms` outside a set of exempt positions.
* `Env.ReorgInvariant.endable_final`: BC's `endable(kill(Γ, Α), ·)` of the phase's target BC
  environment `Ω'_r`, from the phase-entry BC premise and `BC.Endable.endLifetimes`.
* `Env.PinnedDeadFormsExcept.discharge_core` / `discharge_postEnd`: at a state whose BC view is
  endable in `kill(Γ, Α)` (the post-End state, `Ω'.toBC = Ω'_r`), `pinned_dead_forms` outside the
  exempt set plus the form of each exempt subject from `form_pinnedContent`/`form_postEnd`, modulo
  explicit residue hypotheses, gives `pinned_dead_forms`.
* `Env.PinnedDeadForms.except_pdfPending` (the carry) and `Env.ReorgInvariant.pinnedDeadForms_endExit`
  (the discharge at the exit of the phase).
* `Env.PdfStateResidue`, `Env.PdfStateResidues`, `Env.PinnedDeadForms.of_endable_stateLocal`: the
  state-local discharge at any state whose BC view is endable (R2c). -/

/-- A subject of `pinned_dead_forms(𝒟, Δ, Γ, Ω)` (`Env.PinnedDeadForms`) at `π_b`: a dead plain
    mutable borrow entering the content of a PMB/CMB, whose initial lifetime is hidden and not
    protected, not inside a folded value hiding its chain. -/
def Env.PdfSubject (Γ : LftCtx) (Ω : Env) (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value) : Prop :=
  EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∧ Ω.EntersPinnedContent π_b ∧
    α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∧ ¬ Ω.InsideFoldedHidingChain π_b α₀

/-- `PdfPending(Γ₀, Γ, Ω₀, Ω)` (R27.26 §1.1): the subjects of `pinned_dead_forms` at `(Γ, Ω)` that
    are not subjects at the phase-entry state `(Γ₀, Ω₀)` with the same give-back value `w` and
    promised type `τ_p` (at the same position). The entry side is judged in the **entry** context
    `Γ₀` (where `sim_inv` supplies `pinned_dead_forms`), the current side in the phase's context
    (`Γ = kill(Γ₀, Α)`). These are the subjects created during an End phase (a borrow made dead
    inside a PMB/CMB content, an `α₀` that lost protection — including one protected at the entry
    only through a lifetime of `Α` —, a landed borrow, a subject whose `w`/`τ_p` the closing
    lifetime-ending judgement rewrote); their stored form is owed at the phase end. -/
def Env.PdfPending (Γ₀ Γ : LftCtx) (Ω₀ Ω : Env) : Set Path :=
  {π_b | ∃ ℓ α₀ τ_p_0 τ_p w, Env.PdfSubject Γ Ω π_b ℓ α₀ τ_p_0 τ_p w ∧
    ¬ ∃ ℓ' α₀' τ'_p_0, Env.PdfSubject Γ₀ Ω₀ π_b ℓ' α₀' τ'_p_0 τ_p w}

/-- `pinned_dead_forms(𝒟, Δ, Γ, Ω)` except at the positions of `S`: every subject outside `S` has
    its give-back typing. -/
def Env.PinnedDeadFormsExcept (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env)
    (S : Set Path) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) → Ω.EntersPinnedContent π_b →
    α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω →
    ¬ Ω.InsideFoldedHidingChain π_b α₀ → π_b ∉ S →
    HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p

/-- Nothing is pending at the phase entry. -/
theorem Env.PdfPending.self_eq_empty (Γ : LftCtx) (Ω : Env) : Env.PdfPending Γ Γ Ω Ω = ∅ := by
  ext π_b
  simp only [Env.PdfPending, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨ℓ, α₀, τ_p_0, τ_p, w, hs, hn⟩
  exact hn ⟨ℓ, α₀, τ_p_0, hs⟩

/-- `pinned_dead_forms` gives `pinned_dead_forms` outside any set. -/
theorem Env.PinnedDeadForms.except {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (h : Env.PinnedDeadForms D Δ Γ Ω) (S : Set Path) : Env.PinnedDeadFormsExcept D Δ Γ Ω S :=
  fun π_b ℓ α₀ τ_p_0 τ_p w hr hp hh hn _ => h π_b ℓ α₀ τ_p_0 τ_p w hr hp hh hn

/-- `pinned_dead_forms` outside the empty set is `pinned_dead_forms`. -/
theorem Env.PinnedDeadFormsExcept.of_empty {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (h : Env.PinnedDeadFormsExcept D Δ Γ Ω ∅) : Env.PinnedDeadForms D Δ Γ Ω :=
  fun π_b ℓ α₀ τ_p_0 τ_p w hr hp hh hn => h π_b ℓ α₀ τ_p_0 τ_p w hr hp hh hn (Set.notMem_empty _)

/-- **The carry of the entry `pinned_dead_forms`** (R27.26 §1.1, "pre-existing subjects"): a
    subject at `(Γ, Ω)` that is not pending was a subject at `(Γ₀, Ω₀)` with the same `w` and `τ_p`,
    so its form is the entry form, weakened along `Γ₀^Ω₀ ≤ Γ^Ω`. -/
theorem Env.PinnedDeadForms.except_pdfPending {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ : LftCtx}
    {Ω₀ Ω : Env} (h : Env.PinnedDeadForms D Δ Γ₀ Ω₀)
    (hle : BC.Ctx.Le (Env.hctx Γ₀ Ω₀) (Env.hctx Γ Ω)) :
    Env.PinnedDeadFormsExcept D Δ Γ Ω (Env.PdfPending Γ₀ Γ Ω₀ Ω) := by
  intro π_b ℓ α₀ τ_p_0 τ_p w hr hp hh hn hS
  by_contra hf
  have hold : ∃ ℓ' α₀' τ'_p_0, Env.PdfSubject Γ₀ Ω₀ π_b ℓ' α₀' τ'_p_0 τ_p w := by
    by_contra hno
    exact hS ⟨ℓ, α₀, τ_p_0, τ_p, w, ⟨hr, hp, hh, hn⟩, hno⟩
  obtain ⟨ℓ', α₀', τ'_p_0, hr₀, hp₀, hh₀, hn₀⟩ := hold
  exact hf (HasType.mono hle (h π_b ℓ' α₀' τ'_p_0 τ_p w hr₀ hp₀ hh₀ hn₀))

/-- **The phase-entry obligation** (R2b): `sim_inv`'s `pinned_dead_forms` in the entry context `Γ`
    gives the pending-relative one in `kill(Γ, Α)` at the entry state (`Γ^Ω ≤ kill(Γ, Α)^Ω`,
    `Env.hctx_le_of_le`). A subject protected at the entry only through a lifetime of `Α` is
    pending. -/
theorem Env.PinnedDeadForms.except_pdfPending_self {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} (h : Env.PinnedDeadForms D Δ Γ Ω)
    (hhw : Env.HiddenWf Γ Ω)
    (hup : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live) :
    Env.PinnedDeadFormsExcept D Δ (Γ.kill Alpha) Ω
      (Env.PdfPending Γ (Γ.kill Alpha) Ω Ω) :=
  h.except_pdfPending (Env.hctx_le_of_le hhw (BC.Ctx.Le.killSet_self Γ Alpha) fun c hc _ => hup c hc)

/-- The BC views of the named current-frame bindings of a well-formed environment are well formed
    (the premise of `BC.Endable.endLifetimes`). -/
theorem Env.WellFormed.toBC_bindingsWf_pdfPending {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {ad : Bool} (hwf : Env.WellFormed D Δ Γ Ω ad) :
    ∀ p ∈ Ω.toBC.bindings, p.2.WellFormed D Δ.toBC := by
  intro p hp
  obtain ⟨⟨b, v⟩, hm, he⟩ := List.mem_filterMap.mp hp
  have hv := ((hwf.bindingsWf (b, v) (Env.mem_bindings_of_mem_curFrame hm)).weak
    hwf.declsWf).toBCWF
  cases b with
  | anon => simp at he
  | named x =>
      simp only [Option.some.injEq] at he
      exact he ▸ hv

/-- **`endable_final`** (R27.26 §1.1). The phase's target BC environment `Ω'_r` is BC-endable in
    `kill(Γ, Α)`: BC's `Reorg-EndLifetimes` premise `endable(kill(Γ, Α), Ω.toBC)` at the phase entry
    survives the BC End `Ω.toBC ↦ Ω'_r` (`ReorgInvariant.bcEnd`, `BC.Endable.endLifetimes`). -/
theorem Env.ReorgInvariant.endable_final {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {Ω'_r : BC.Env} {Ω : Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hall : BC.Env.Endable D Δ.toBC (Γ.kill Alpha) Ω.toBC) :
    BC.Env.Endable D Δ.toBC (Γ.kill Alpha) Ω'_r := by
  obtain ⟨Ω_bc, hto, hend⟩ := hinv.bcEnd
  subst hto
  exact BC.Endable.endLifetimes hinv.wellFormed.declsWf hall
    hinv.wellFormed.toBC_bindingsWf_pdfPending hend

/-- `endable_final` read at the post-End state `Ω'` of the phase, whose BC view is `Ω'_r`
    (`Env.ReorgInvariant.finish`). -/
theorem Env.ReorgInvariant.endable_final_of_toBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {Ω'_r : BC.Env} {Ω Ω' : Env}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hall : BC.Env.Endable D Δ.toBC (Γ.kill Alpha) Ω.toBC) (hto : Ω'.toBC = Ω'_r) :
    BC.Env.Endable D Δ.toBC (Γ.kill Alpha) Ω'.toBC :=
  hto ▸ hinv.endable_final hall

/-- **The residue of the phase-end discharge** for an exempt subject at `π_b` (dead plain mutable
    borrow with data `ℓ, α₀, τ_p_0, τ_p, w`) of `Ω'`:
    * **R-PDF-OFFNAMED**: `π_b` lies in an anonymous binding, or outside the current frame. BC's
      `endable` only reaches the named current-frame bindings, so `form_postEnd` does not apply;
      the form must come from elsewhere (an anonymous current-frame subject: `dead_forms_anon`,
      route A; an outer-frame subject: the carried `dead_forms_outer`/`pinned_dead_forms`);
    * or the residues of `form_postEnd` (`PinnedResidue`: R-IMG-NEST, R-IMG-PATH, R-IMG-HID,
      R-IMG-HDR) for the PMB/CMB `u` read at `P₁` that `π_b` enters, with content `c`. -/
def Env.PdfDischargeResidue (Ω' : Env) (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value) : Prop :=
  (¬ (¬ Ω'.OutsideCurFrame π_b ∧
      ∃ x u, Ω'.bindings[π_b.pos]? = some (BC.Binder.named x, u))) ∨
    ∃ (x : String) (root : Value) (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (u c : Value),
      Ω'.bindings[π_b.pos]? = some (BC.Binder.named x, root) ∧ π_b.projs = P₁ ++ e :: P₂ ∧
      Read root P₁ u ∧ Read c P₂ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∧
      PinnedResidue Ω' root P₁ P₂ u c

/-- **The phase-end discharge, core** (R27.26 §1.1). In a state `Ω'` well formed in `kill(Γ, Α)`,
    no hidden lifetime live in `kill(Γ, Α)`, `Ω'.toBC` endable in `kill(Γ, Α)`: `pinned_dead_forms`
    outside a set `S`, plus a form for each exempt subject falling into a named residue
    (`Env.PdfDischargeResidue`, carried as the explicit hypothesis `hres`), gives
    `pinned_dead_forms`. Every other exempt subject gets its form from the PMB/CMB mirror
    (`PinnedFormSteps.form_pinnedContent`, the body of `form_postEnd`). -/
theorem Env.PinnedDeadFormsExcept.discharge_core {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {Ω' : Env} {ad : Bool} {S : Set Path}
    (hwf : Env.WellFormed D Δ (Γ.kill Alpha) Ω' ad)
    (hX : ∀ z ∈ Ω'.hidden, z ∉ (Γ.kill Alpha).live)
    (hE : BC.Env.Endable D Δ.toBC (Γ.kill Alpha) Ω'.toBC)
    (hex : Env.PinnedDeadFormsExcept D Δ (Γ.kill Alpha) Ω' S)
    (hres : ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      π_b ∈ S → Env.PdfSubject (Γ.kill Alpha) Ω' π_b ℓ α₀ τ_p_0 τ_p w →
      Env.PdfDischargeResidue Ω' π_b ℓ α₀ τ_p_0 τ_p w →
      HasType D Δ (Env.hctx (Γ.kill Alpha) Ω') ∅ w τ_p) :
    Env.PinnedDeadForms D Δ (Γ.kill Alpha) Ω' := by
  intro π_b ℓ α₀ τ_p_0 τ_p w hr hp hh hn
  by_cases hS : π_b ∈ S
  · have hsub : Env.PdfSubject (Γ.kill Alpha) Ω' π_b ℓ α₀ τ_p_0 τ_p w := ⟨hr, hp, hh, hn⟩
    by_cases hnc : ¬ Ω'.OutsideCurFrame π_b ∧
        ∃ x u, Ω'.bindings[π_b.pos]? = some (BC.Binder.named x, u)
    · obtain ⟨hcur, x, root, hb⟩ := hnc
      rcases PinnedFormSteps.form_pinnedContent hwf hE hX hb hcur hp hr with hf |
          ⟨P₁, e, P₂, u, c, hπ, hu, hrc, hpr⟩
      · exact hf
      · exact hres π_b ℓ α₀ τ_p_0 τ_p w hS hsub
          (.inr ⟨x, root, P₁, e, P₂, u, c, hb, hπ, hu, hrc, hpr⟩)
    · exact hres π_b ℓ α₀ τ_p_0 τ_p w hS hsub (.inl hnc)
  · exact hex π_b ℓ α₀ τ_p_0 τ_p w hr hp hh hn hS

/-- **The phase-end discharge through `form_postEnd`** (R27.26 §1.1), at a state `Ω'` with
    `hidden_wf_end(Γ, Α, Ω')` (`Env.ReorgInvariant.hiddenWf`): for the pending set
    `PdfPending(Γ₀, kill(Γ, Α), Ω₀, Ω')` of the phase entry `(Γ₀, Ω₀)`, `pinned_dead_forms` outside
    it gives `pinned_dead_forms`, modulo the residues `Env.PdfDischargeResidue` of the pending
    subjects (`Env.PinnedDeadFormsExcept.discharge_core`). -/
theorem Env.PinnedDeadFormsExcept.discharge_postEnd {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₀ Γ : LftCtx} {Alpha : Finset Lifetime} {Ω₀ Ω' : Env} {ad : Bool}
    (hwf : Env.WellFormed D Δ (Γ.kill Alpha) Ω' ad) (hhw : Env.HiddenWfEnd Γ Alpha Ω')
    (hE : BC.Env.Endable D Δ.toBC (Γ.kill Alpha) Ω'.toBC)
    (hex : Env.PinnedDeadFormsExcept D Δ (Γ.kill Alpha) Ω'
      (Env.PdfPending Γ₀ (Γ.kill Alpha) Ω₀ Ω'))
    (hres : ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      π_b ∈ Env.PdfPending Γ₀ (Γ.kill Alpha) Ω₀ Ω' →
      Env.PdfSubject (Γ.kill Alpha) Ω' π_b ℓ α₀ τ_p_0 τ_p w →
      Env.PdfDischargeResidue Ω' π_b ℓ α₀ τ_p_0 τ_p w →
      HasType D Δ (Env.hctx (Γ.kill Alpha) Ω') ∅ w τ_p) :
    Env.PinnedDeadForms D Δ (Γ.kill Alpha) Ω' :=
  Env.PinnedDeadFormsExcept.discharge_core hwf (hhw.not_live_killSet Alpha) hE hex hres

/-- **The phase-end discharge at the exit of `Reorg-EndLifetimes`** (R27.26 §1.1). `Ω` is the
    phase-entry state (where the BC premise `endable(kill(Γ, Α), Ω.toBC)` holds and the
    `ReorgInvariant` is first established), `Ω'` the post-End state of `Env.ReorgInvariant.finish`
    (well formed and `hidden_wf` in `end(Γ, Α) = kill(Γ, Α)`, BC view `Ω'_r`). Then
    `pinned_dead_forms` at `Ω'` outside `PdfPending(Γ, kill(Γ, Α), Ω, Ω')`, plus the residue
    hypothesis, gives `pinned_dead_forms` at `Ω'`; the endability is `endable_final`. -/
theorem Env.ReorgInvariant.pinnedDeadForms_exit {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {Ω'_r : BC.Env} {Ω Ω' : Env} {ad : Bool}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω)
    (hall : BC.Env.Endable D Δ.toBC (Γ.kill Alpha) Ω.toBC)
    (hwf' : Env.WellFormed D Δ (Γ.endLifetimes Alpha) Ω' ad)
    (hhw' : Env.HiddenWf (Γ.endLifetimes Alpha) Ω') (hto : Ω'.toBC = Ω'_r)
    (hex : Env.PinnedDeadFormsExcept D Δ (Γ.kill Alpha) Ω'
      (Env.PdfPending Γ (Γ.kill Alpha) Ω Ω'))
    (hres : ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      π_b ∈ Env.PdfPending Γ (Γ.kill Alpha) Ω Ω' →
      Env.PdfSubject (Γ.kill Alpha) Ω' π_b ℓ α₀ τ_p_0 τ_p w →
      Env.PdfDischargeResidue Ω' π_b ℓ α₀ τ_p_0 τ_p w →
      HasType D Δ (Env.hctx (Γ.kill Alpha) Ω') ∅ w τ_p) :
    Env.PinnedDeadForms D Δ (Γ.endLifetimes Alpha) Ω' :=
  Env.PinnedDeadFormsExcept.discharge_core hwf' hhw'.not_live
    (hinv.endable_final_of_toBC hall hto) hex hres

/-- The residue hypothesis of the phase-end discharge (`Env.PdfDischargeResidue`): every pending
    subject of the post-End state `Ω'` (pending relative to the phase entry `(Γ, Ω₀)`) falling into
    a named residue has its form. -/
def Env.PdfResidues (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Alpha : Finset Lifetime)
    (Ω₀ Ω' : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    π_b ∈ Env.PdfPending Γ (Γ.kill Alpha) Ω₀ Ω' →
    Env.PdfSubject (Γ.kill Alpha) Ω' π_b ℓ α₀ τ_p_0 τ_p w →
    Env.PdfDischargeResidue Ω' π_b ℓ α₀ τ_p_0 τ_p w →
    HasType D Δ (Env.hctx (Γ.kill Alpha) Ω') ∅ w τ_p

/-- **`pinned_dead_forms` at the exit of `Reorg-EndLifetimes`** (R27.26 §1.1, wired). From the
    entry state `Ω₀` (`sim_inv`'s `pinned_dead_forms` and `hidden_wf` in `Γ`, the entry
    `ReorgInvariant`, BC's premise `endable(kill(Γ, Α), Ω₀.toBC)`), the phase's steps
    `Ω₀ ↦ Ω_f` and the closing lifetime-ending judgement `Ω_f ↦ Ω'`: the pre-existing subjects keep
    their entry form (`Env.PinnedDeadForms.except_pdfPending`, `kill(Γ, Α)^Ω` being constant
    along the phase), and the pending ones get theirs from `endable_final` and `form_postEnd`, up
    to the named residues `hres`. -/
theorem Env.ReorgInvariant.pinnedDeadForms_endExit {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ξ : LftCtx} {Alpha : Finset Lifetime} {Ω'_r : BC.Env} {Ω₀ Ω_f Ω' : Env} {ad : Bool}
    (hinv : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω₀) (hpdf : Env.PinnedDeadForms D Δ Γ Ω₀)
    (hhw₀ : Env.HiddenWf Γ Ω₀) (hsteps : ReorgEnd D Δ Ξ Ω₀ Ω_f)
    (hmeta : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω')
    (hall : BC.Env.Endable D Δ.toBC (Γ.kill Alpha) Ω₀.toBC)
    (hwf' : Env.WellFormed D Δ (Γ.endLifetimes Alpha) Ω' ad)
    (hhw' : Env.HiddenWf (Γ.endLifetimes Alpha) Ω') (hto : Ω'.toBC = Ω'_r)
    (hres : Env.PdfResidues D Δ Γ Alpha Ω₀ Ω') :
    Env.PinnedDeadForms D Δ (Γ.endLifetimes Alpha) Ω' := by
  have hle : BC.Ctx.Le (Env.hctx Γ Ω₀) (Env.hctx (Γ.kill Alpha) Ω') := by
    rw [hmeta.hctx_eq, ReorgEnd.hctx_eq hsteps]
    exact Env.hctx_le_of_le hhw₀ (BC.Ctx.Le.killSet_self Γ Alpha) fun c hc _ => hinv.upWf.2 c hc
  exact hinv.pinnedDeadForms_exit hall hwf' hhw' hto (hpdf.except_pdfPending hle) hres

/-! ### The state-local discharge (R2c) -/

/-- **The residue of the state-local discharge** for a subject at `π_b` of `Ω` (data
    `ℓ, α₀, τ_p_0, τ_p, w`): `π_b` lies in a **named** binding **outside the current frame**
    (R-PDF-OFFNAMED, outer half: BC's `endable` only reaches the named current-frame bindings, and an
    anonymous subject has its form by route A, `Env.CoreSimInvariant.anonDeadForm`), or the
    residues of the PMB/CMB mirror (`PinnedResidue`: R-IMG-NEST, R-IMG-PATH, R-IMG-HID, R-IMG-HDR)
    for the PMB/CMB `u` read at `P₁` that `π_b` enters, with content `c`. -/
def Env.PdfStateResidue (Ω : Env) (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value) : Prop :=
  (Ω.OutsideCurFrame π_b ∧ ∃ x u, Ω.bindings[π_b.pos]? = some (BC.Binder.named x, u)) ∨
    ∃ (x : String) (root : Value) (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (u c : Value),
      Ω.bindings[π_b.pos]? = some (BC.Binder.named x, root) ∧ π_b.projs = P₁ ++ e :: P₂ ∧
      Read root P₁ u ∧ Read c P₂ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∧
      PinnedResidue Ω root P₁ P₂ u c

/-- The residue hypothesis of the state-local discharge: every subject of `pinned_dead_forms` at
    `(Γ, Ω)` falling into a named residue (`Env.PdfStateResidue`) has its form. -/
def Env.PdfStateResidues (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    Env.PdfSubject Γ Ω π_b ℓ α₀ τ_p_0 τ_p w → Env.PdfStateResidue Ω π_b ℓ α₀ τ_p_0 τ_p w →
    HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p

/-- **`pinned_dead_forms` at a single state from BC's endability** (R2c, state-local; no carry
    from a phase entry). In a state of the core invariant (with `var_frozen` and `hidden_wf`) whose
    BC view is endable in `Γ`: an anonymous subject has its form by route A
    (`Env.CoreSimInvariant.anonDeadForm`), a named current-frame subject by the PMB/CMB mirror
    (`PinnedFormSteps.form_pinnedContent`), and the other subjects fall into the named residues
    `hres`. -/
theorem Env.PinnedDeadForms.of_endable_stateLocal {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (hcore : Env.CoreSimInvariant D Δ Γ [] Ω) (hvf : Env.VarPayloadsFrozen Γ Ω)
    (hhw : Env.HiddenWf Γ Ω) (hE : BC.Env.Endable D Δ.toBC Γ Ω.toBC)
    (hres : Env.PdfStateResidues D Δ Γ Ω) : Env.PinnedDeadForms D Δ Γ Ω := by
  intro π_b ℓ α₀ τ_p_0 τ_p w hr hp hh hn
  have hsub : Env.PdfSubject Γ Ω π_b ℓ α₀ τ_p_0 τ_p w := ⟨hr, hp, hh, hn⟩
  obtain ⟨b, root, hb, -⟩ := EnvRead.iff_bindings.mp hr
  cases b with
  | anon => exact hcore.anonDeadForm hvf hr (Nat.zero_le _) ⟨root, hb⟩
  | named x =>
      by_cases hout : Ω.OutsideCurFrame π_b
      · exact hres π_b ℓ α₀ τ_p_0 τ_p w hsub (.inl ⟨hout, x, root, hb⟩)
      · rcases PinnedFormSteps.form_pinnedContent hcore.wellFormedAndLive.toWellFormed hE
            hhw.not_live hb hout hp hr with hf | ⟨P₁, e, P₂, u, c, hπ, hu, hrc, hpr⟩
        · exact hf
        · exact hres π_b ℓ α₀ τ_p_0 τ_p w hsub
            (.inr ⟨x, root, P₁, e, P₂, u, c, hb, hπ, hu, hrc, hpr⟩)

end BorrowCheck.LLBCA

end
