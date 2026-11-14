module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.OrcLoanForgettable
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.CheckedTrace

/-!
# Covered subjects of the TC-K residual (round 51, E3)

The proof-only route E3 for the hidden or `∅`-view subjects of the TC-K residual (OUT (ii)) and
R-b′ (RB) (`reports/bc3-w3-r50.md` §2, decided: a trace lemma, no invariant change): a subject
whose content is shown, through structural steps and loan contents, by a node whose BC view is
forgettable in the phase context — its *cover* — has its kill-form at its view
(`Env.SubjectCovered.killForm`, Forgettable-MutableBorrow's kill-step), whatever the view. The cover
is carried along the run (`ReorgEnd.Checked.coveredRun`) by a per-step carry, which is the open
part.

Mechanized covers: a subject shown by a node of `outer_revealed_covered` (a revealed
non-borrow node of an outer typed container, `Env.OrcShowsSubject`) is covered
(`Env.OuterRevealedCovered.subjectCovered`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only (round 51, E3): **the subject at `π` in `u` is covered in `Θ`**: a node `c` read at a
    prefix `P₁` of its path has a BC view forgettable in `Θ`, well formed, and showing every node
    read below it at the rest `P₂` of the path (`BC.Value.ForgetAt`, structural steps and loan
    contents). -/
def Env.SubjectCovered (D : BC.DeclCtx) (Δ : TyVarCtx) (Θ : BC.LftCtx) (u : Env) (π : Path) :
    Prop :=
  ∃ (P₁ P₂ : PathElems) (c : Value) (Α : BC.LftSet) (inside : Bool),
    π.projs = P₁ ++ P₂ ∧ EnvRead u ⟨π.pos, P₁⟩ c ∧
    BC.Forgettable D Δ.toBC Θ Α inside c.toBC ∧ c.toBC.WellFormed D Δ.toBC ∧
    ∀ m, Read c P₂ m → BC.Value.ForgetAt c.toBC m.toBC

/-- **The kill-form of a covered subject** (E3's leaf): the cover's kill-step at the subject's
    view (`Env.landedKillForm_of_forgettable`), in every context at least as dead as `Θ`; for a
    view `∅` this is the live form. -/
theorem Env.SubjectCovered.killForm {D : BC.DeclCtx} {Δ : TyVarCtx} {Θ Ξ : BC.LftCtx} {u : Env}
    {π : Path} (hD : D.WellFormed) (h : Env.SubjectCovered D Δ Θ u π) {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {w : Value}
    (hr : EnvRead u π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hle : BC.Ctx.Le Θ Ξ) :
    HasType D Δ (Ξ.kill α) ∅ w τ_p := by
  obtain ⟨P₁, P₂, c, Α, inside, hπ, hc, hf, hwf, hat⟩ := h
  obtain ⟨p, Q⟩ := π
  change Q = P₁ ++ P₂ at hπ
  subst hπ
  cases hr with
  | base hl hrd =>
      obtain ⟨c', h₁, h₂⟩ := Read.split hrd
      cases hc with
      | base hl' hrc =>
          rw [hl] at hl'
          cases hl'
          cases Read.det h₁ hrc
          exact Env.landedKillForm_of_forgettable hD hf hwf (hat _ h₂) hle

/-- Proof-only (round 51, E3): **every subject of the class `Cls` at `s` is covered in `Θ`**. -/
def Env.CoveredRun (D : BC.DeclCtx) (Δ : TyVarCtx) (Θ : BC.LftCtx)
    (Cls : Env → Path → Prop) (s : Env) : Prop :=
  ∀ π, Cls s π → Env.SubjectCovered D Δ Θ s π

/-- **E3, the cover carried along the run** (round 51): covers of a class of subjects, given at a
    state of a checked run and kept by each step (`hstep`, the per-step carry), hold at every later
    state. -/
theorem ReorgEnd.Checked.coveredRun {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ Θ : BC.LftCtx}
    {Cls : Env → Path → Prop}
    (hstep : ∀ s t, Env.WellFormed D Δ Ξ s true → DirectReorgEnd D Δ Ξ s t →
      Env.CoveredRun D Δ Θ Cls s → Env.CoveredRun D Δ Θ Cls t) :
    ∀ {s u : Env}, ReorgEnd.Checked D Δ Ξ s u → Env.CoveredRun D Δ Θ Cls s →
      Env.CoveredRun D Δ Θ Cls u := by
  intro s u hs
  induction hs with
  | refl => exact id
  | tail _ hlast ih =>
      obtain ⟨hwfs, -, hst, -⟩ := hlast
      exact fun h => hstep _ _ hwfs hst (ih h)

/-- **E3's conclusion**: a subject of the class at a state of the run has its kill-form, given
    the covers at the run's start and their per-step carry. -/
theorem ReorgEnd.Checked.coveredKillForm {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ Θ Ξ' : BC.LftCtx}
    {Cls : Env → Path → Prop} (hD : D.WellFormed)
    (hstep : ∀ s t, Env.WellFormed D Δ Ξ s true → DirectReorgEnd D Δ Ξ s t →
      Env.CoveredRun D Δ Θ Cls s → Env.CoveredRun D Δ Θ Cls t)
    {s u : Env} (hs : ReorgEnd.Checked D Δ Ξ s u) (h0 : Env.CoveredRun D Δ Θ Cls s)
    {π : Path} (hcls : Cls u π) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Value} {w : Value} (hr : EnvRead u π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hle : BC.Ctx.Le Θ Ξ') : HasType D Δ (Ξ'.kill α) ∅ w τ_p :=
  ((ReorgEnd.Checked.coveredRun hstep hs h0) π hcls).killForm hD hr hle

/-- Proof-only (round 51): **the subject at `π` is shown by a node of `outer_revealed_covered`**:
    below a typed container `y` at a visible path of a named outer binding, a node `n` other than
    a mutable borrow, on a forgettability-source-free path, with a hard initial lifetime neither
    frozen (in `K`) nor hidden, from whose container child `c` the subject is read through nodes
    whose BC view shows the child (`Value.BcSeeAt`). -/
def Env.OrcShowsSubject (K : BC.LftCtx) (u : Env) (π : Path) : Prop :=
  ∃ (x : String) (root : Value) (Q₀ : PathElems) (e : PathElem) (R R' : PathElems)
    (y c n m : Value),
    (BC.Binder.named x, root) ∈ u.outFrames.bindings ∧ u.lookup π.pos = some root ∧
    π.projs = Q₀ ++ e :: (R ++ R') ∧ root.VisibleAlong Q₀ ∧ Read root Q₀ y ∧
    y.IsContentContainer ∧ y.childAt e = some c ∧ Read c R n ∧
    root.ForgetFreeAlong (Q₀ ++ e :: R) ∧
    (∀ ℓ α₀ α τ_p_0 τ_p w, n ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
    (∃ a ∈ n.hardInitLfts, a ∉ K.frozen ∧ a ∉ u.hidden) ∧ Value.BcSeeAt c (R ++ R') m

/-- **A subject shown by a revealed node is covered** (round 51): `outer_revealed_covered` gives
    the node a forgettable ancestor `w` strictly below the container, and `w`'s BC view shows the
    subject (`Value.BcSeeAt.split`, `.forgetAt`). -/
theorem Env.OuterRevealedCovered.subjectCovered {D : BC.DeclCtx} {Δ : TyVarCtx} {K Γw : BC.LftCtx}
    {u : Env} {ad : Bool} (horc : Env.OuterRevealedCovered D Δ K u)
    (hwf : Env.WellFormed D Δ Γw u ad) {π : Path} (h : Env.OrcShowsSubject K u π) :
    Env.SubjectCovered D Δ (Env.hctx K u) u π := by
  obtain ⟨x, root, Q₀, e, R, R', y, c, n, m, hmem, hl, hπ, hvis, hry, hct, hc, hrn, hff, hnmb,
    hhard, hsee⟩ := h
  obtain ⟨R₁, R₂, w', rfl, hrw, Α, inside, hf⟩ :=
    horc x root Q₀ e R y c n hmem hvis hry hct hc hrn hff hnmb hhard
  have hwc := hwf.childToBCWF_orl hmem hry hc
  have hsee' : Value.BcSeeAt c (R₁ ++ (R₂ ++ R')) m := by
    simpa only [List.append_assoc] using hsee
  refine ⟨Q₀ ++ e :: R₁, R₂ ++ R', w', Α, inside, ?_, ?_, hf, ?_, fun m' hm' => ?_⟩
  · rw [hπ]
    simp only [List.append_assoc, List.cons_append]
  · exact .base hl (hry.append (Read.cons_iff.mpr ⟨c, hc, hrw⟩))
  · exact (hsee'.prefix hrw).forgetAt.wellFormed hwc
  · have hs := hsee'.split hrw
    rw [Read.det hm' hs.read]
    exact hs.forgetAt

end BorrowCheck.LLBCA

end
