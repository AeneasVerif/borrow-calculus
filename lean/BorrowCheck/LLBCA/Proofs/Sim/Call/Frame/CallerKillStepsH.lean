module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerKillSteps
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.DeadFormsHeader
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.EntryFresh

/-!
# Header-relative caller kill-steps (DF⁺, `reports/bc3-hcs-design-v17.md` R27.11 §1.1, R27.12)

Under DF⁺ the stored caller-frame kill-step forms (`Call.Env.CallerKillSteps`,
`Call.Env.CallerKillStepsV`) get a premise "the BC header of the borrow is good in the clause's
own context, or there is none" (`Env.BCHeaderGoodOrNone`, read with `Env.BCHeaderAt`):

* header-less borrows keep a **stored** form (`Call.Env.CallerKillStepsN`);
* good-header borrows have a **derived** form (`Call.Env.CallerKillStepsG`, discharged from WF
  through `Env.headerFormB` at `α = none` for dead borrows and the live kill clauses);
* bad-header borrows carry **no** obligation;
* **except** the live full form (`α = some a`, triggered by IFNH; R27.7.1 item 1): it keeps **no**
  header premise and stays stored for every live subject (`Call.Env.FullPrem`). A good header
  types a live borrow's content only at a non-empty index (R27.12 F1), and the outer-class
  vacuity is FALSE (crate CF). The hidden class is not tracked here (the tracked sets avoid the
  hidden lifetimes, `Env.SimInvariant.callerKillSteps`), so no hidden exemption is needed.

The header-relative predicates are instances of one parametric body (`Call.Env.CallerKillStepsP`,
`Call.Env.CallerKillStepsVP`) whose premise `Hd Ω π Θ` is the header condition. The invariant kit
(KI) swaps `Call.Env.CallerKillStepsH` / `Call.Env.CallerKillStepsVH` in for the current
definitions; the bridges `CallerKillSteps.toH`, `CallerKillStepsH.toOld`, `CallerKillStepsH.iff_NG`
connect them. Nothing here is part of the simulation invariant yet. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! ### The header conditions -/

/-- `π_b` has no BC header in `Ω` (`Env.BCHeaderAt`): its form is stored. -/
def Env.BCHeaderless (D : BC.DeclCtx) (Ω : Env) (π_b : Path) : Prop :=
  ∀ β P C, ¬ Ω.BCHeaderAt D π_b β P C

/-- `π_b` has a BC header `&β mut (P | C)` in `Ω` which is good in `Θ`, `C ≤ P`: its form is
    derived. -/
def Env.BCHeaderGood (D : BC.DeclCtx) (Δ : TyVarCtx) (Ω : Env) (π_b : Path) (Θ : LftCtx) : Prop :=
  ∃ β P C, Ω.BCHeaderAt D π_b β P C ∧ BC.Subtype D Δ.toBC Θ ∅ C P

/-- `Env.HeaderGoodOrNone` (R27.11 §1.1 item 1) read with `Env.BCHeaderAt`: the premise DF⁺ adds
    to every stored kill-step clause, `Θ` being the clause's own context. -/
def Env.BCHeaderGoodOrNone (D : BC.DeclCtx) (Δ : TyVarCtx) (Ω : Env) (π_b : Path)
    (Θ : LftCtx) : Prop :=
  Ω.BCHeaderless D π_b ∨ Ω.BCHeaderGood D Δ π_b Θ

/-- The **derived form** of a borrow at `π_b` with content `w` and promise `τ_p`, in `Θ`: if its
    BC header is good in `Θ`, `w : τ_p` holds in `Θ`. -/
def Env.BCHeaderForm (D : BC.DeclCtx) (Δ : TyVarCtx) (Ω : Env) (π_b : Path) (Θ : LftCtx)
    (w : Value) (τ_p : BC.Ty) : Prop :=
  ∀ β P C, Ω.BCHeaderAt D π_b β P C → BC.Subtype D Δ.toBC Θ ∅ C P → HasType D Δ Θ ∅ w τ_p

theorem Env.BCHeaderGood.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {π_b : Path}
    {Θ Θ' : LftCtx} (h : Ω.BCHeaderGood D Δ π_b Θ) (hle : BC.Ctx.Le Θ Θ') :
    Ω.BCHeaderGood D Δ π_b Θ' := by
  obtain ⟨β, P, C, hh, hs⟩ := h
  exact ⟨β, P, C, hh, hs.mono hle⟩

/-- A good header gives the form, by its derived form. -/
theorem Env.BCHeaderForm.of_good {D : BC.DeclCtx} {Δ : TyVarCtx} {Ω : Env} {π_b : Path}
    {Θ : LftCtx} {w : Value} {τ_p : BC.Ty} (h : Ω.BCHeaderForm D Δ π_b Θ w τ_p)
    (hg : Ω.BCHeaderGood D Δ π_b Θ) : HasType D Δ Θ ∅ w τ_p := by
  obtain ⟨β, P, C, hh, hs⟩ := hg
  exact h β P C hh hs

/-- **The derived form of a dead borrow** (R27.10 F2, `Env.headerFormB` at `α = none`) in every
    context above `Γ^Ω`. -/
theorem Env.BCHeaderForm.of_dead {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Θ : LftCtx} {Ω : Env}
    {ad : Bool} {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hwf : Env.WellFormed D Δ Γ Ω ad) (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) Θ) : Ω.BCHeaderForm D Δ π_b Θ w τ_p :=
  fun _ _ _ hh hCP => Env.headerFormB hwf.declsWf hwf.bindingsWf hr hh hle (.emptyDead rfl) hCP

/-! ### Shifting the positions of a header -/

section Shift

variable {Ω₁ Ω₂ : Env} {k c : Nat}
  (hb : ∀ i, c ≤ i → Ω₁.bindings[k + i]? = Ω₂.bindings[i]?)
include hb

theorem Env.shiftH_envRead {π : Path} (hπ : c ≤ π.pos) {v : Value} :
    EnvRead Ω₁ ⟨k + π.pos, π.projs⟩ v ↔ EnvRead Ω₂ π v := by
  constructor
  · rintro ⟨hl, hr⟩
    refine ⟨?_, hr⟩
    simpa only [Env.lookup, hb π.pos hπ] using hl
  · rintro ⟨hl, hr⟩
    refine ⟨?_, hr⟩
    simpa only [Env.lookup, hb π.pos hπ] using hl

theorem Env.shiftH_visiblePath {π : Path} (hπ : c ≤ π.pos) :
    Ω₁.VisiblePath ⟨k + π.pos, π.projs⟩ ↔ Ω₂.VisiblePath π := by
  simp only [Env.VisiblePath, hb π.pos hπ]

theorem Env.shiftH_visiblePathUpToFolded {π : Path} (hπ : c ≤ π.pos) :
    Ω₁.VisiblePathUpToFolded ⟨k + π.pos, π.projs⟩ ↔ Ω₂.VisiblePathUpToFolded π := by
  simp only [Env.VisiblePathUpToFolded, hb π.pos hπ]

/-- **A header only depends on the binding it is in**: it transports along a shift of the
    positions. -/
theorem Env.BCHeaderAt.shift_iff {D : BC.DeclCtx} {π : Path} (hπ : c ≤ π.pos)
    {β : Option Lifetime} {P C : BC.Ty} :
    Ω₁.BCHeaderAt D ⟨k + π.pos, π.projs⟩ β P C ↔ Ω₂.BCHeaderAt D π β P C :=
  Env.BCHeaderAt.binding_eq_iff (π := ⟨k + π.pos, π.projs⟩) (π' := π) (hb π.pos hπ) rfl

theorem Env.BCHeaderless.shift_iff {D : BC.DeclCtx} {π : Path} (hπ : c ≤ π.pos) :
    Ω₁.BCHeaderless D ⟨k + π.pos, π.projs⟩ ↔ Ω₂.BCHeaderless D π := by
  simp only [Env.BCHeaderless, Env.BCHeaderAt.shift_iff hb hπ]

theorem Env.BCHeaderGood.shift_iff {D : BC.DeclCtx} {Δ : TyVarCtx} {π : Path} (hπ : c ≤ π.pos)
    {Θ : LftCtx} :
    Ω₁.BCHeaderGood D Δ ⟨k + π.pos, π.projs⟩ Θ ↔ Ω₂.BCHeaderGood D Δ π Θ := by
  simp only [Env.BCHeaderGood, Env.BCHeaderAt.shift_iff hb hπ]

theorem Env.BCHeaderGoodOrNone.shift_iff {D : BC.DeclCtx} {Δ : TyVarCtx} {π : Path}
    (hπ : c ≤ π.pos) {Θ : LftCtx} :
    Ω₁.BCHeaderGoodOrNone D Δ ⟨k + π.pos, π.projs⟩ Θ ↔ Ω₂.BCHeaderGoodOrNone D Δ π Θ := by
  simp only [Env.BCHeaderGoodOrNone, Env.BCHeaderless.shift_iff hb hπ,
    Env.BCHeaderGood.shift_iff hb hπ]

end Shift

/-- A header of the outer frames is a header of the environment, past its current frame. -/
theorem Env.BCHeaderAt.of_outFrames {D : BC.DeclCtx} {Ω : Env} {π : Path} {β : Option Lifetime}
    {P C : BC.Ty} (h : Ω.outFrames.BCHeaderAt D π β P C) :
    Ω.BCHeaderAt D ⟨Ω.curFrame.bindings.length + π.pos, π.projs⟩ β P C := by
  refine (Env.BCHeaderAt.shift_iff (Ω₁ := Ω) (Ω₂ := Ω.outFrames)
    (k := Ω.curFrame.bindings.length) (c := 0) (fun i _ => ?_) (Nat.zero_le _)).mpr h
  rw [Env.outFrames_bindings, Env.bindings_eq_curFrame_append Ω,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- A read of the outer frames is a read of the environment, past its current frame (the same
    position as `Env.BCHeaderAt.of_outFrames`). -/
theorem EnvRead.of_outFramesH {Ω : Env} {π : Path} {v : Value} (h : EnvRead Ω.outFrames π v) :
    EnvRead Ω ⟨Ω.curFrame.bindings.length + π.pos, π.projs⟩ v :=
  (Env.shiftH_envRead (Ω₁ := Ω) (Ω₂ := Ω.outFrames) (k := Ω.curFrame.bindings.length) (c := 0)
    (fun i _ => by
      rw [Env.outFrames_bindings, Env.bindings_eq_curFrame_append Ω,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left])
    (Nat.zero_le _)).mpr h

/-- A borrow and its header at any depth of the outer frames are a borrow and its header of the
    environment, at one position. -/
theorem Env.BCHeaderAt.of_iterate_outFrames {D : BC.DeclCtx} (n : Nat) {Ω : Env} {π : Path}
    {v : Value} {β : Option Lifetime} {P C : BC.Ty}
    (hr : EnvRead (Env.outFrames^[n] Ω) π v) (h : (Env.outFrames^[n] Ω).BCHeaderAt D π β P C) :
    ∃ π', EnvRead Ω π' v ∧ Ω.BCHeaderAt D π' β P C := by
  induction n generalizing Ω π with
  | zero => exact ⟨π, hr, h⟩
  | succ n ih =>
      rw [Function.iterate_succ_apply] at hr h
      obtain ⟨π', hr', h'⟩ := ih hr h
      exact ⟨_, EnvRead.of_outFramesH hr', h'.of_outFrames⟩

/-- **The derived form of a dead borrow of the outer frames, at any depth** (R27.10 F2): the
    header typing of the well-formed environment, read past its current frames. -/
theorem Env.BCHeaderForm.of_dead_iterate_outFrames {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Θ : LftCtx} {Ω : Env} {ad : Bool} (n : Nat) {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hwf : Env.WellFormed D Δ Γ Ω ad)
    (hr : EnvRead (Env.outFrames^[n] Ω) π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) Θ) :
    (Env.outFrames^[n] Ω).BCHeaderForm D Δ π_b Θ w τ_p := by
  intro β P C hh hCP
  obtain ⟨π', hr', hh'⟩ := Env.BCHeaderAt.of_iterate_outFrames n hr hh
  exact Env.headerFormB hwf.declsWf hwf.bindingsWf hr' hh' hle (.emptyDead rfl) hCP

namespace Call

/-! ### The parametric caller kill-steps -/

/-- The premise of the full-form clause (R27.7.1 item 1): the header premise `Hd` for a dead
    borrow; for a live one, none when `lf = true` (the stored live full form), the clause not
    asked when `lf = false` (the derived part does not cover it). -/
def Env.FullPrem (Hd : Env → Path → LftCtx → Prop) (lf : Bool) (Ω : Env) (π : Path)
    (α : Option Lifetime) (Θ : LftCtx) : Prop :=
  (α = none → Hd Ω π Θ) ∧ (α ≠ none → lf = true)

theorem Env.FullPrem.map {Hd Hd' : Env → Path → LftCtx → Prop} {lf lf' : Bool} {Ω Ω' : Env}
    {π π' : Path} {α : Option Lifetime} {Θ Θ' : LftCtx} (h : Env.FullPrem Hd lf Ω π α Θ)
    (f : Hd Ω π Θ → Hd' Ω' π' Θ') (g : lf = true → lf' = true) :
    Env.FullPrem Hd' lf' Ω' π' α Θ' :=
  ⟨fun h0 => f (h.1 h0), fun h0 => g (h.2 h0)⟩

/-- Proof-only: **`Env.CallerKillSteps` with a header premise `Hd`**. Each clause of a borrow at
    `π_b` is asked only when `Hd Ω π_b Θ` holds, `Θ` being the clause's own context (`Ξ` for the
    full form, `Ξ.killOpt α₀` for the kill-step), **except the live full form** (R27.7.1 item 1),
    asked with no header premise when `lf = true` and not asked when `lf = false`
    (`Env.FullPrem`). `Hd := True`, `lf := true` is `Env.CallerKillSteps`
    (`Env.CallerKillSteps.iff_P`). -/
def Env.CallerKillStepsP (D : BC.DeclCtx) (Δ : TyVarCtx) (Hd : Env → Path → LftCtx → Prop)
    (lf : Bool) (Γ : LftCtx) (F : Finset Lifetime) (Ξ : LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
    Ω.OutsideCurFrame π_b → α₀ ∈ F → α₀ ∉ Γ.frozen →
    (α = none ∨ ¬ Ω.InsideFoldedHiding π_b α₀) →
    ((α = none ∨ Ω.InsideFoldedNotHiding π_b α₀) → Env.FullPrem Hd lf Ω π_b α Ξ →
        HasType D Δ Ξ ∅ w τ_p) ∧
    (α ≠ none → Hd Ω π_b (Ξ.killOpt (some α₀)) → HasType D Δ (Ξ.killOpt (some α₀)) ∅ w τ_p)

/-- Proof-only: **`Env.CallerKillStepsV` with a header premise `Hd`**, read in the clause's
    context `Ξ.killOpt a`. -/
def Env.CallerKillStepsVP (D : BC.DeclCtx) (Δ : TyVarCtx) (Hd : Env → Path → LftCtx → Prop)
    (P : Lifetime → Lifetime → Prop) (Ξ : LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
    Ω.OutsideCurFrame π_b → P α₀ a → Hd Ω π_b (Ξ.killOpt (some a)) →
    HasType D Δ (Ξ.killOpt (some a)) ∅ w τ_p

/-- The header premise of DF⁺ (`Env.BCHeaderGoodOrNone`). -/
abbrev hdGoodOrNone (D : BC.DeclCtx) (Δ : TyVarCtx) : Env → Path → LftCtx → Prop :=
  fun Ω π Θ => Ω.BCHeaderGoodOrNone D Δ π Θ

/-- The stored part: header-less borrows. -/
abbrev hdNone (D : BC.DeclCtx) : Env → Path → LftCtx → Prop :=
  fun Ω π _ => Ω.BCHeaderless D π

/-- The derived part: good-header borrows. -/
abbrev hdGood (D : BC.DeclCtx) (Δ : TyVarCtx) : Env → Path → LftCtx → Prop :=
  fun Ω π Θ => Ω.BCHeaderGood D Δ π Θ

/-- Proof-only: **the header-relative caller kill-steps** (DF⁺, R27.11 §1.1 item 1): the
    definition the invariant kit swaps in for `Env.CallerKillSteps`. -/
abbrev Env.CallerKillStepsH (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (F : Finset Lifetime)
    (Ξ : LftCtx) (Ω : Env) : Prop :=
  Env.CallerKillStepsP D Δ (hdGoodOrNone D Δ) true Γ F Ξ Ω

/-- Proof-only: the **stored** part of `Env.CallerKillStepsH`: the header-less borrows, and the
    live full form of every borrow (R27.7.1 item 1). -/
abbrev Env.CallerKillStepsN (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (F : Finset Lifetime)
    (Ξ : LftCtx) (Ω : Env) : Prop :=
  Env.CallerKillStepsP D Δ (hdNone D) true Γ F Ξ Ω

/-- Proof-only: the **derived** part of `Env.CallerKillStepsH`: the good-header borrows, except
    their live full form. -/
abbrev Env.CallerKillStepsG (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (F : Finset Lifetime)
    (Ξ : LftCtx) (Ω : Env) : Prop :=
  Env.CallerKillStepsP D Δ (hdGood D Δ) false Γ F Ξ Ω

/-- Proof-only: **the header-relative outer-view kill-steps** (DF⁺): the definition the invariant
    kit swaps in for `Env.CallerKillStepsV`. -/
abbrev Env.CallerKillStepsVH (D : BC.DeclCtx) (Δ : TyVarCtx) (P : Lifetime → Lifetime → Prop)
    (Ξ : LftCtx) (Ω : Env) : Prop :=
  Env.CallerKillStepsVP D Δ (hdGoodOrNone D Δ) P Ξ Ω

abbrev Env.CallerKillStepsVN (D : BC.DeclCtx) (Δ : TyVarCtx) (P : Lifetime → Lifetime → Prop)
    (Ξ : LftCtx) (Ω : Env) : Prop :=
  Env.CallerKillStepsVP D Δ (hdNone D) P Ξ Ω

abbrev Env.CallerKillStepsVG (D : BC.DeclCtx) (Δ : TyVarCtx) (P : Lifetime → Lifetime → Prop)
    (Ξ : LftCtx) (Ω : Env) : Prop :=
  Env.CallerKillStepsVP D Δ (hdGood D Δ) P Ξ Ω

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-! ### Bridges -/

/-- `Hd := True` is the current definition. -/
theorem Env.CallerKillSteps.iff_P {Γ : LftCtx} {F : Finset Lifetime} {Ξ : LftCtx} {Ω : Env} :
    Env.CallerKillSteps D Δ Γ F Ξ Ω ↔
      Env.CallerKillStepsP D Δ (fun _ _ _ => True) true Γ F Ξ Ω := by
  constructor
  · intro h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
    obtain ⟨h₁, h₂⟩ := h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
    exact ⟨fun hc _ => h₁ hc, fun hα _ => h₂ hα⟩
  · intro h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
    obtain ⟨h₁, h₂⟩ := h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
    exact ⟨fun hc => h₁ hc ⟨fun _ => trivial, fun _ => rfl⟩, fun hα => h₂ hα trivial⟩

theorem Env.CallerKillStepsV.iff_P {P : Lifetime → Lifetime → Prop} {Ξ : LftCtx} {Ω : Env} :
    Env.CallerKillStepsV D Δ P Ξ Ω ↔ Env.CallerKillStepsVP D Δ (fun _ _ _ => True) P Ξ Ω :=
  ⟨fun h π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP _ => h π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP,
    fun h π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP => h π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP trivial⟩

/-- A stronger premise asks fewer clauses. -/
theorem Env.CallerKillStepsP.of_imp {Hd Hd' : Env → Path → LftCtx → Prop} {lf lf' : Bool}
    {Γ : LftCtx} {F : Finset Lifetime} {Ξ : LftCtx} {Ω : Env}
    (h : Env.CallerKillStepsP D Δ Hd lf Γ F Ξ Ω)
    (himp : ∀ π Θ, Hd' Ω π Θ → Hd Ω π Θ) (hlf : lf' = true → lf = true) :
    Env.CallerKillStepsP D Δ Hd' lf' Γ F Ξ Ω := by
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
  obtain ⟨h₁, h₂⟩ := h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
  exact ⟨fun hc hd => h₁ hc (hd.map (himp _ _) hlf), fun hα hd => h₂ hα (himp _ _ hd)⟩

theorem Env.CallerKillStepsVP.of_imp {Hd Hd' : Env → Path → LftCtx → Prop}
    {P : Lifetime → Lifetime → Prop} {Ξ : LftCtx} {Ω : Env}
    (h : Env.CallerKillStepsVP D Δ Hd P Ξ Ω) (himp : ∀ π Θ, Hd' Ω π Θ → Hd Ω π Θ) :
    Env.CallerKillStepsVP D Δ Hd' P Ξ Ω :=
  fun π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP hd =>
    h π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP (himp _ _ hd)

/-- Two premises together ask their clauses together. -/
theorem Env.CallerKillStepsP.or {Hd₁ Hd₂ : Env → Path → LftCtx → Prop} {lf₁ lf₂ : Bool}
    {Γ : LftCtx} {F : Finset Lifetime} {Ξ : LftCtx} {Ω : Env}
    (h₁ : Env.CallerKillStepsP D Δ Hd₁ lf₁ Γ F Ξ Ω)
    (h₂ : Env.CallerKillStepsP D Δ Hd₂ lf₂ Γ F Ξ Ω) :
    Env.CallerKillStepsP D Δ (fun Ω π Θ => Hd₁ Ω π Θ ∨ Hd₂ Ω π Θ) (lf₁ || lf₂) Γ F Ξ Ω := by
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
  obtain ⟨a₁, a₂⟩ := h₁ π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
  obtain ⟨b₁, b₂⟩ := h₂ π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
  refine ⟨fun hc hd => ?_, fun hα hd => hd.elim (a₂ hα) (b₂ hα)⟩
  by_cases hα : α = none
  · exact (hd.1 hα).elim (fun h => a₁ hc ⟨fun _ => h, fun h0 => absurd hα h0⟩)
      (fun h => b₁ hc ⟨fun _ => h, fun h0 => absurd hα h0⟩)
  · rcases Bool.or_eq_true_iff.mp (hd.2 hα) with h | h
    · exact a₁ hc ⟨fun h0 => absurd h0 hα, fun _ => h⟩
    · exact b₁ hc ⟨fun h0 => absurd h0 hα, fun _ => h⟩

theorem Env.CallerKillStepsVP.or {Hd₁ Hd₂ : Env → Path → LftCtx → Prop}
    {P : Lifetime → Lifetime → Prop} {Ξ : LftCtx} {Ω : Env}
    (h₁ : Env.CallerKillStepsVP D Δ Hd₁ P Ξ Ω) (h₂ : Env.CallerKillStepsVP D Δ Hd₂ P Ξ Ω) :
    Env.CallerKillStepsVP D Δ (fun Ω π Θ => Hd₁ Ω π Θ ∨ Hd₂ Ω π Θ) P Ξ Ω :=
  fun π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP hd =>
    hd.elim (h₁ π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP)
      (h₂ π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP)

/-- **Old ⇒ new**: the current kill-steps give the header-relative ones (any premise). -/
theorem Env.CallerKillSteps.toP {Hd : Env → Path → LftCtx → Prop} {lf : Bool} {Γ : LftCtx}
    {F : Finset Lifetime} {Ξ : LftCtx} {Ω : Env} (h : Env.CallerKillSteps D Δ Γ F Ξ Ω) :
    Env.CallerKillStepsP D Δ Hd lf Γ F Ξ Ω :=
  (Env.CallerKillSteps.iff_P.mp h).of_imp (fun _ _ _ => trivial) fun _ => rfl

theorem Env.CallerKillSteps.toH {Γ : LftCtx} {F : Finset Lifetime} {Ξ : LftCtx} {Ω : Env}
    (h : Env.CallerKillSteps D Δ Γ F Ξ Ω) : Env.CallerKillStepsH D Δ Γ F Ξ Ω :=
  h.toP

theorem Env.CallerKillStepsV.toP {Hd : Env → Path → LftCtx → Prop}
    {P : Lifetime → Lifetime → Prop} {Ξ : LftCtx} {Ω : Env}
    (h : Env.CallerKillStepsV D Δ P Ξ Ω) : Env.CallerKillStepsVP D Δ Hd P Ξ Ω :=
  Env.CallerKillStepsVP.of_imp (Env.CallerKillStepsV.iff_P.mp h) fun _ _ _ => trivial

theorem Env.CallerKillStepsV.toH {P : Lifetime → Lifetime → Prop} {Ξ : LftCtx} {Ω : Env}
    (h : Env.CallerKillStepsV D Δ P Ξ Ω) : Env.CallerKillStepsVH D Δ P Ξ Ω :=
  h.toP

/-- **Stored + derived = header-relative.** -/
theorem Env.CallerKillStepsH.iff_NG {Γ : LftCtx} {F : Finset Lifetime} {Ξ : LftCtx} {Ω : Env} :
    Env.CallerKillStepsH D Δ Γ F Ξ Ω ↔
      Env.CallerKillStepsN D Δ Γ F Ξ Ω ∧ Env.CallerKillStepsG D Δ Γ F Ξ Ω :=
  ⟨fun h => ⟨Env.CallerKillStepsP.of_imp h (fun _ _ hd => Or.inl hd) id,
      Env.CallerKillStepsP.of_imp h (fun _ _ hd => Or.inr hd) fun _ => rfl⟩,
    fun h => h.1.or h.2⟩

theorem Env.CallerKillStepsVH.iff_NG {P : Lifetime → Lifetime → Prop} {Ξ : LftCtx} {Ω : Env} :
    Env.CallerKillStepsVH D Δ P Ξ Ω ↔
      Env.CallerKillStepsVN D Δ P Ξ Ω ∧ Env.CallerKillStepsVG D Δ P Ξ Ω :=
  ⟨fun h => ⟨h.of_imp fun _ _ hd => .inl hd, h.of_imp fun _ _ hd => .inr hd⟩,
    fun h => h.1.or h.2⟩

/-- **The derived part from the derived forms**: every good-header subject has its derived form
    in its clause's context (`Env.BCHeaderForm`; discharged by `Env.BCHeaderForm.of_dead` /
    `of_dead_iterate_outFrames` for dead borrows, by the live `form_of_target` for the kill
    clauses). The live full form is not part of the derived part (R27.7.1 item 1). -/
theorem Env.CallerKillStepsG.of_forms {Γ : LftCtx} {F : Finset Lifetime} {Ξ : LftCtx} {Ω : Env}
    (hder : ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
      Ω.OutsideCurFrame π_b → α₀ ∈ F → α₀ ∉ Γ.frozen →
      (α = none ∨ ¬ Ω.InsideFoldedHiding π_b α₀) →
      (α = none → Ω.BCHeaderForm D Δ π_b Ξ w τ_p) ∧
      (α ≠ none → Ω.BCHeaderForm D Δ π_b (Ξ.killOpt (some α₀)) w τ_p)) :
    Env.CallerKillStepsG D Δ Γ F Ξ Ω := by
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
  obtain ⟨h₁, h₂⟩ := hder π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
  refine ⟨fun _ hg => ?_, fun hα hg => (h₂ hα).of_good hg⟩
  by_cases hα : α = none
  · exact (h₁ hα).of_good (hg.1 hα)
  · exact absurd (hg.2 hα) (by simp)

theorem Env.CallerKillStepsVG.of_forms {P : Lifetime → Lifetime → Prop} {Ξ : LftCtx} {Ω : Env}
    (hder : ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
      Ω.OutsideCurFrame π_b → P α₀ a → Ω.BCHeaderForm D Δ π_b (Ξ.killOpt (some a)) w τ_p) :
    Env.CallerKillStepsVG D Δ P Ξ Ω :=
  fun π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP hg =>
    (hder π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP).of_good hg

/-- **The dead clauses of the derived part, from WF**: at any depth of the outer frames of a
    well-formed environment, a dead good-header subject's full form holds in every context above
    `Γ^Ω` (`Env.BCHeaderForm.of_dead_iterate_outFrames`). Only the live **kill** clause is left
    to `hlive` (w2's live `form_of_target`); the live full form is stored (R27.7.1 item 1). -/
theorem Env.CallerKillStepsG.of_wf_iterate_outFrames {Γ Γ₀ : LftCtx} {F : Finset Lifetime}
    {Ξ : LftCtx} {Ω : Env} {ad : Bool} (n : Nat) (hwf : Env.WellFormed D Δ Γ₀ Ω ad)
    (hle : BC.Ctx.Le (Env.hctx Γ₀ Ω) Ξ)
    (hlive : ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead (Env.outFrames^[n] Ω) π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      ¬ (Env.outFrames^[n] Ω).VisiblePath π_b → (Env.outFrames^[n] Ω).OutsideCurFrame π_b →
      α₀ ∈ F → α₀ ∉ Γ.frozen → ¬ (Env.outFrames^[n] Ω).InsideFoldedHiding π_b α₀ →
      (Env.outFrames^[n] Ω).BCHeaderForm D Δ π_b (Ξ.killOpt (some α₀)) w τ_p) :
    Env.CallerKillStepsG D Δ Γ F Ξ (Env.outFrames^[n] Ω) := by
  refine Env.CallerKillStepsG.of_forms fun π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold => ?_
  cases α with
  | none =>
      exact ⟨fun _ => Env.BCHeaderForm.of_dead_iterate_outFrames n hwf hr hle,
        fun hα => absurd rfl hα⟩
  | some a =>
      have hnh : ¬ (Env.outFrames^[n] Ω).InsideFoldedHiding π_b α₀ :=
        hfold.resolve_left (by simp)
      exact ⟨fun h0 => absurd h0 (by simp),
        fun _ => hlive π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hF hfr hnh⟩

/-- **The derived part from WF** (KC-2), at any depth of the outer frames of a well-formed
    environment, in every context above `Γ₀^Ω₀`: the dead clauses by
    `Env.CallerKillStepsG.of_wf_iterate_outFrames`, the live kill clauses by the header form at a
    killed initial lifetime (`Env.headerFormB`, the view being below the initial lifetime). -/
theorem Env.CallerKillStepsG.of_wf {Γ Γ₀ : LftCtx} {F : Finset Lifetime} {Θ : LftCtx} {Ω₀ : Env}
    {ad : Bool} (n : Nat) (hwf : Env.WellFormed D Δ Γ₀ Ω₀ ad)
    (hle : BC.Ctx.Le (Env.hctx Γ₀ Ω₀) Θ) :
    Env.CallerKillStepsG D Δ Γ F Θ (Env.outFrames^[n] Ω₀) := by
  refine Env.CallerKillStepsG.of_wf_iterate_outFrames n hwf hle
    fun π_b ℓ α₀ a τ_p_0 τ_p w hr _ _ _ _ _ β P C hh hCP => ?_
  obtain ⟨π', hr', hh'⟩ := Env.BCHeaderAt.of_iterate_outFrames n hr hh
  have hle' := hle.trans (BC.Ctx.Le.kill_self Θ (some α₀))
  exact Env.headerFormB hwf.declsWf hwf.bindingsWf hr' hh' hle'
    ((BC.LftDead.killed Θ (some α₀)).leDead
      (hle'.lftLe (Env.wellFormed_read_at hwf.bindingsWf hr' hwf.declsWf).1)) hCP

/-- **The derived outer-view part from WF** (KC-2): `Env.headerFormB` at the killed view. -/
theorem Env.CallerKillStepsVG.of_wf {P : Lifetime → Lifetime → Prop} {Γ₀ Θ : LftCtx} {Ω₀ : Env}
    {ad : Bool} (n : Nat) (hwf : Env.WellFormed D Δ Γ₀ Ω₀ ad)
    (hle : BC.Ctx.Le (Env.hctx Γ₀ Ω₀) Θ) :
    Env.CallerKillStepsVG D Δ P Θ (Env.outFrames^[n] Ω₀) :=
  Env.CallerKillStepsVG.of_forms fun _ _ _ a _ _ _ hr _ _ _ _ _ _ hh hCP => by
    obtain ⟨_, hr', hh'⟩ := Env.BCHeaderAt.of_iterate_outFrames n hr hh
    exact Env.headerFormB hwf.declsWf hwf.bindingsWf hr' hh'
      (hle.trans (BC.Ctx.Le.kill_self Θ (some a))) (BC.LftDead.killed Θ (some a)) hCP

/-- **New ⇒ what the consumers of the current definition read**: the header-relative
    kill-steps give the current ones for every subject whose header is good or absent in its
    clause's context (the bad-header subjects were excluded by `bad_header_frozen`, R27.11 §1.1
    item 3, now deleted, R27.27 §1a: `hgood` asks for the good-or-absent header). The live full form needs nothing: it is
    stored (R27.7.1 item 1); the full-form premise is asked for dead borrows only. -/
theorem Env.CallerKillStepsH.toOld {Γ : LftCtx} {F : Finset Lifetime} {Ξ : LftCtx} {Ω : Env}
    (h : Env.CallerKillStepsH D Δ Γ F Ξ Ω)
    (hgood : ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
      Ω.OutsideCurFrame π_b → α₀ ∈ F → α₀ ∉ Γ.frozen →
      (α = none ∨ ¬ Ω.InsideFoldedHiding π_b α₀) →
      (α = none → Ω.BCHeaderGoodOrNone D Δ π_b Ξ) ∧
      (α ≠ none → Ω.BCHeaderGoodOrNone D Δ π_b (Ξ.killOpt (some α₀)))) :
    Env.CallerKillSteps D Δ Γ F Ξ Ω := by
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
  obtain ⟨h₁, h₂⟩ := h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
  obtain ⟨g₁, g₂⟩ := hgood π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
  exact ⟨fun hc => h₁ hc ⟨g₁, fun _ => rfl⟩, fun hα => h₂ hα (g₂ hα)⟩

theorem Env.CallerKillStepsVH.toOld {P : Lifetime → Lifetime → Prop} {Ξ : LftCtx} {Ω : Env}
    (h : Env.CallerKillStepsVH D Δ P Ξ Ω)
    (hgood : ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
      Ω.OutsideCurFrame π_b → P α₀ a → Ω.BCHeaderGoodOrNone D Δ π_b (Ξ.killOpt (some a))) :
    Env.CallerKillStepsV D Δ P Ξ Ω :=
  fun π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP =>
    h π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP (hgood π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP)

/-- A header-less subject is read by the header-relative kill-steps as by the current ones. -/
theorem Env.CallerKillStepsH.of_headerless {Γ : LftCtx} {F : Finset Lifetime} {Ξ : LftCtx}
    {Ω : Env} (h : Env.CallerKillStepsH D Δ Γ F Ξ Ω) {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hnv : ¬ Ω.VisiblePath π_b)
    (hout : Ω.OutsideCurFrame π_b) (hF : α₀ ∈ F) (hfr : α₀ ∉ Γ.frozen)
    (hfold : α = none ∨ ¬ Ω.InsideFoldedHiding π_b α₀) (hnone : Ω.BCHeaderless D π_b) :
    ((α = none ∨ Ω.InsideFoldedNotHiding π_b α₀) → HasType D Δ Ξ ∅ w τ_p) ∧
      (α ≠ none → HasType D Δ (Ξ.killOpt (some α₀)) ∅ w τ_p) := by
  obtain ⟨h₁, h₂⟩ := h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
  exact ⟨fun hc => h₁ hc ⟨fun _ => .inl hnone, fun _ => rfl⟩, fun hα => h₂ hα (.inl hnone)⟩

/-! ### Preservation: the lemmas of `Env.CallerKillSteps` that carry over -/

theorem Env.CallerKillStepsP.mono_set {Hd : Env → Path → LftCtx → Prop} {lf : Bool} {Γ : LftCtx}
    {F G : Finset Lifetime} {Θ : LftCtx} {Ω : Env} (h : Env.CallerKillStepsP D Δ Hd lf Γ F Θ Ω)
    (hGF : G ⊆ F) : Env.CallerKillStepsP D Δ Hd lf Γ G Θ Ω :=
  fun π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hG =>
    h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout (hGF hG)

theorem Env.CallerKillStepsP.union {Hd : Env → Path → LftCtx → Prop} {lf : Bool} {Γ : LftCtx}
    {F G : Finset Lifetime} {Θ : LftCtx} {Ω : Env} (h : Env.CallerKillStepsP D Δ Hd lf Γ F Θ Ω)
    (h' : Env.CallerKillStepsP D Δ Hd lf Γ G Θ Ω) : Env.CallerKillStepsP D Δ Hd lf Γ (F ∪ G) Θ Ω := by
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hFG
  rcases Finset.mem_union.mp hFG with hF | hG
  · exact h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF
  · exact h' π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hG

/-- **A weaker typing context and fewer tracked lifetimes**, for a premise that does not read the
    context (the stored part, `hdNone`: `Env.CallerKillStepsN.mono_ctx`). The good-header part is
    re-derived in the new context instead (`Env.CallerKillStepsH.mono_ctx`). -/
theorem Env.CallerKillStepsP.mono_ctx {Hd : Env → Path → LftCtx → Prop} {lf : Bool} {Γ Γ' : LftCtx}
    {F F' : Finset Lifetime} {Θ Θ' : LftCtx} {Ω : Env} (hle : BC.Ctx.Le Θ Θ')
    (hF : ∀ a ∈ F', a ∉ Γ'.frozen → a ∈ F ∧ a ∉ Γ.frozen)
    (hHd : ∀ π Θ₁ Θ₂, Hd Ω π Θ₁ → Hd Ω π Θ₂)
    (h : Env.CallerKillStepsP D Δ Hd lf Γ F Θ Ω) : Env.CallerKillStepsP D Δ Hd lf Γ' F' Θ' Ω := by
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF' hfr hfold
  obtain ⟨hF₀, hfr₀⟩ := hF α₀ hF' hfr
  obtain ⟨h₁, h₂⟩ := h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF₀ hfr₀ hfold
  exact ⟨fun hc hd => HasType.mono hle (h₁ hc (hd.map (hHd _ _ _) id)),
    fun hα hd => HasType.mono (hle.kill (some α₀)) (h₂ hα (hHd _ _ _ hd))⟩

theorem Env.CallerKillStepsN.mono_ctx {Γ Γ' : LftCtx} {F F' : Finset Lifetime} {Θ Θ' : LftCtx}
    {Ω : Env} (hle : BC.Ctx.Le Θ Θ') (hF : ∀ a ∈ F', a ∉ Γ'.frozen → a ∈ F ∧ a ∉ Γ.frozen)
    (h : Env.CallerKillStepsN D Δ Γ F Θ Ω) : Env.CallerKillStepsN D Δ Γ' F' Θ' Ω :=
  Env.CallerKillStepsP.mono_ctx hle hF (fun _ _ _ hd => hd) h

/-- **A change of the typing context keeping the environment** (KC-2), the typings following a
    per-subject transform and the premise not reading the context (`hdNone`). -/
theorem Env.CallerKillStepsP.of_typing {Hd : Env → Path → LftCtx → Prop} {lf : Bool}
    {Γ Γ' : LftCtx} {F F' : Finset Lifetime} {Θ Θ' : LftCtx} {Ω : Env}
    (hF : ∀ a ∈ F', a ∉ Γ'.frozen → a ∈ F ∧ a ∉ Γ.frozen)
    (hHd : ∀ π Θ₁ Θ₂, Hd Ω π Θ₁ → Hd Ω π Θ₂)
    (htr : ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (HasType D Δ Θ ∅ w τ_p → HasType D Δ Θ' ∅ w τ_p) ∧
      (HasType D Δ (Θ.killOpt (some α₀)) ∅ w τ_p → HasType D Δ (Θ'.killOpt (some α₀)) ∅ w τ_p))
    (h : Env.CallerKillStepsP D Δ Hd lf Γ F Θ Ω) : Env.CallerKillStepsP D Δ Hd lf Γ' F' Θ' Ω := by
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF' hfr hfold
  obtain ⟨hF₀, hfr₀⟩ := hF α₀ hF' hfr
  obtain ⟨h₁, h₂⟩ := h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF₀ hfr₀ hfold
  obtain ⟨t₁, t₂⟩ := htr π_b ℓ α₀ α τ_p_0 τ_p w hr
  exact ⟨fun hc hd => t₁ (h₁ hc (hd.map (hHd _ _ _) id)), fun hα hd => t₂ (h₂ hα (hHd _ _ _ hd))⟩

/-- `Env.CallerKillStepsP.of_typing` for the outer-view kill-steps. -/
theorem Env.CallerKillStepsVP.of_typing {Hd : Env → Path → LftCtx → Prop}
    {P : Lifetime → Lifetime → Prop} {Θ Θ' : LftCtx} {Ω : Env}
    (hHd : ∀ π Θ₁ Θ₂, Hd Ω π Θ₁ → Hd Ω π Θ₂)
    (htr : ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
      HasType D Δ (Θ.killOpt (some a)) ∅ w τ_p → HasType D Δ (Θ'.killOpt (some a)) ∅ w τ_p)
    (h : Env.CallerKillStepsVP D Δ Hd P Θ Ω) : Env.CallerKillStepsVP D Δ Hd P Θ' Ω :=
  fun π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP hd =>
    htr π_b ℓ α₀ a τ_p_0 τ_p w hr (h π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP (hHd _ _ _ hd))

/-- **The header-relative kill-steps in a weaker typing context**: the stored part follows
    (`Env.CallerKillStepsN.mono_ctx`), the derived part is re-derived in the new context
    (`hG`, e.g. `Env.CallerKillStepsG.of_wf_iterate_outFrames`). A bad header in the old context
    may be good in the new one, so the derived part cannot be transported. -/
theorem Env.CallerKillStepsH.mono_ctx {Γ Γ' : LftCtx} {F F' : Finset Lifetime} {Θ Θ' : LftCtx}
    {Ω : Env} (hle : BC.Ctx.Le Θ Θ') (hF : ∀ a ∈ F', a ∉ Γ'.frozen → a ∈ F ∧ a ∉ Γ.frozen)
    (h : Env.CallerKillStepsH D Δ Γ F Θ Ω) (hG : Env.CallerKillStepsG D Δ Γ' F' Θ' Ω) :
    Env.CallerKillStepsH D Δ Γ' F' Θ' Ω :=
  Env.CallerKillStepsH.iff_NG.mpr ⟨(Env.CallerKillStepsH.iff_NG.mp h).1.mono_ctx hle hF, hG⟩

theorem Env.CallerKillStepsVP.mono {Hd : Env → Path → LftCtx → Prop}
    {P P' : Lifetime → Lifetime → Prop} {Ξ Ξ' : LftCtx} {Ω : Env}
    (h : Env.CallerKillStepsVP D Δ Hd P Ξ Ω) (hP : ∀ α₀ a, P' α₀ a → P α₀ a)
    (hle : BC.Ctx.Le Ξ Ξ') (hHd : ∀ π Θ₁ Θ₂, Hd Ω π Θ₁ → Hd Ω π Θ₂) :
    Env.CallerKillStepsVP D Δ Hd P' Ξ' Ω :=
  fun π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP' hd =>
    HasType.mono (hle.kill (some a))
      (h π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout (hP α₀ a hP') (hHd _ _ _ hd))

theorem Env.CallerKillStepsVN.mono {P P' : Lifetime → Lifetime → Prop} {Ξ Ξ' : LftCtx} {Ω : Env}
    (h : Env.CallerKillStepsVN D Δ P Ξ Ω) (hP : ∀ α₀ a, P' α₀ a → P α₀ a)
    (hle : BC.Ctx.Le Ξ Ξ') : Env.CallerKillStepsVN D Δ P' Ξ' Ω :=
  Env.CallerKillStepsVP.mono h hP hle fun _ _ _ hd => hd

theorem Env.CallerKillStepsVH.mono {P P' : Lifetime → Lifetime → Prop} {Ξ Ξ' : LftCtx} {Ω : Env}
    (h : Env.CallerKillStepsVH D Δ P Ξ Ω) (hP : ∀ α₀ a, P' α₀ a → P α₀ a)
    (hle : BC.Ctx.Le Ξ Ξ') (hG : Env.CallerKillStepsVG D Δ P' Ξ' Ω) :
    Env.CallerKillStepsVH D Δ P' Ξ' Ω :=
  Env.CallerKillStepsVH.iff_NG.mpr ⟨(Env.CallerKillStepsVH.iff_NG.mp h).1.mono hP hle, hG⟩

/-- The premise ignores the tracked pairs: the clauses of two sets of pairs together. -/
theorem Env.CallerKillStepsVP.orP {Hd : Env → Path → LftCtx → Prop}
    {P Q : Lifetime → Lifetime → Prop} {Ξ : LftCtx} {Ω : Env}
    (h : Env.CallerKillStepsVP D Δ Hd P Ξ Ω) (h' : Env.CallerKillStepsVP D Δ Hd Q Ξ Ω) :
    Env.CallerKillStepsVP D Δ Hd (fun α₀ a => P α₀ a ∨ Q α₀ a) Ξ Ω :=
  fun π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hPQ =>
    hPQ.elim (h π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout) (h' π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout)


/-! ### Shifting positions -/

section Shift

variable {Ω₁ Ω₂ : Env} {k c : Nat}
  (hb : ∀ i, c ≤ i → Ω₁.bindings[k + i]? = Ω₂.bindings[i]?)
include hb

theorem Env.shiftH_insideFoldedHiding {π : Path} (hπ : c ≤ π.pos) {α₀ : Lifetime} :
    Ω₁.InsideFoldedHiding ⟨k + π.pos, π.projs⟩ α₀ ↔ Ω₂.InsideFoldedHiding π α₀ := by
  constructor
  · rintro ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, hη⟩
    have hf : π_f = ⟨k + π.pos, π_f.projs⟩ := by
      cases π_f
      simp only at hpos
      rw [hpos]
    rw [hf] at hr
    refine ⟨⟨π.pos, π_f.projs⟩, e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hprojs, ?_, hη⟩
    exact (LLBCA.Env.shiftH_envRead hb (π := ⟨π.pos, π_f.projs⟩) hπ).mp hr
  · rintro ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, hη⟩
    have hf : π_f = ⟨π.pos, π_f.projs⟩ := by
      cases π_f
      simp only at hpos
      rw [hpos]
    rw [hf] at hr
    exact ⟨⟨k + π.pos, π_f.projs⟩, e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hprojs,
      (LLBCA.Env.shiftH_envRead hb (π := ⟨π.pos, π_f.projs⟩) hπ).mpr hr, hη⟩

theorem Env.shiftH_insideFoldedNotHiding {π : Path} (hπ : c ≤ π.pos) {α₀ : Lifetime} :
    Ω₁.InsideFoldedNotHiding ⟨k + π.pos, π.projs⟩ α₀ ↔ Ω₂.InsideFoldedNotHiding π α₀ := by
  constructor
  · rintro ⟨π_f, j, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hprojs, hvis, hr, hη, hυ, hS⟩
    have hf : π_f = ⟨k + π.pos, π_f.projs⟩ := by
      cases π_f
      simp only at hpos
      rw [hpos]
    rw [hf] at hr hvis
    exact ⟨⟨π.pos, π_f.projs⟩, j, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, rfl, hprojs,
      (LLBCA.Env.shiftH_visiblePathUpToFolded hb (π := ⟨π.pos, π_f.projs⟩) hπ).mp hvis,
      (LLBCA.Env.shiftH_envRead hb (π := ⟨π.pos, π_f.projs⟩) hπ).mp hr, hη, hυ, hS⟩
  · rintro ⟨π_f, j, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hprojs, hvis, hr, hη, hυ, hS⟩
    have hf : π_f = ⟨π.pos, π_f.projs⟩ := by
      cases π_f
      simp only at hpos
      rw [hpos]
    rw [hf] at hr hvis
    exact ⟨⟨k + π.pos, π_f.projs⟩, j, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, rfl, hprojs,
      (LLBCA.Env.shiftH_visiblePathUpToFolded hb (π := ⟨π.pos, π_f.projs⟩) hπ).mpr hvis,
      (LLBCA.Env.shiftH_envRead hb (π := ⟨π.pos, π_f.projs⟩) hπ).mpr hr, hη, hυ, hS⟩

/-- A premise depending only on the binding of the position (every header premise:
    `hdGoodOrNone_shift`, `hdNone_shift`, `hdGood_shift`). -/
def HdShift (Hd : Env → Path → LftCtx → Prop) (Ω₁ Ω₂ : Env) (k c : Nat) : Prop :=
  ∀ π : Path, c ≤ π.pos → ∀ Θ, Hd Ω₁ ⟨k + π.pos, π.projs⟩ Θ ↔ Hd Ω₂ π Θ

omit hb in
theorem hdGoodOrNone_shift (hb : ∀ i, c ≤ i → Ω₁.bindings[k + i]? = Ω₂.bindings[i]?) :
    HdShift (hdGoodOrNone D Δ) Ω₁ Ω₂ k c :=
  fun _ hπ _ => LLBCA.Env.BCHeaderGoodOrNone.shift_iff hb hπ

omit hb in
theorem hdNone_shift (hb : ∀ i, c ≤ i → Ω₁.bindings[k + i]? = Ω₂.bindings[i]?) :
    HdShift (hdNone D) Ω₁ Ω₂ k c :=
  fun _ hπ _ => LLBCA.Env.BCHeaderless.shift_iff hb hπ

omit hb in
theorem hdGood_shift (hb : ∀ i, c ≤ i → Ω₁.bindings[k + i]? = Ω₂.bindings[i]?) :
    HdShift (hdGood D Δ) Ω₁ Ω₂ k c :=
  fun _ hπ _ => LLBCA.Env.BCHeaderGood.shift_iff hb hπ

/-- **`Env.CallerKillSteps.shift_iff` for a header premise** depending only on the binding. -/
theorem Env.CallerKillStepsP.shift_iff {Hd : Env → Path → LftCtx → Prop} {lf : Bool} {Γ : LftCtx}
    {F : Finset Lifetime} {Θ : LftCtx} (hHd : HdShift Hd Ω₁ Ω₂ k c)
    (hc₂ : Ω₂.curFrame.bindings.length = c)
    (hc₁ : Ω₁.curFrame.bindings.length = k + c) :
    Env.CallerKillStepsP D Δ Hd lf Γ F Θ Ω₁ ↔ Env.CallerKillStepsP D Δ Hd lf Γ F Θ Ω₂ := by
  constructor
  · intro h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
    have hπ : c ≤ π_b.pos := hc₂ ▸ hout
    obtain ⟨h₁, h₂⟩ := h ⟨k + π_b.pos, π_b.projs⟩ ℓ α₀ α τ_p_0 τ_p w
      ((LLBCA.Env.shiftH_envRead hb hπ).mpr hr)
      (fun hv => hnv ((LLBCA.Env.shiftH_visiblePath hb hπ).mp hv))
      (by unfold Env.OutsideCurFrame; rw [hc₁]; simp only; omega) hF hfr
      (hfold.imp id fun hn hi => hn ((Env.shiftH_insideFoldedHiding hb hπ).mp hi))
    exact ⟨fun hc hd => h₁ (hc.imp id (Env.shiftH_insideFoldedNotHiding hb hπ).mpr)
        (hd.map (hHd π_b hπ _).mpr id),
      fun hα hd => h₂ hα ((hHd π_b hπ _).mpr hd)⟩
  · intro h π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
    have hge : k + c ≤ π_b.pos := hc₁ ▸ hout
    have hπ' : c ≤ (⟨π_b.pos - k, π_b.projs⟩ : Path).pos := by simp only; omega
    have he : π_b = ⟨k + (π_b.pos - k), π_b.projs⟩ := by
      cases π_b
      simp only at hge ⊢
      congr 1
      omega
    rw [he] at hr hnv hfold ⊢
    obtain ⟨h₁, h₂⟩ := h ⟨π_b.pos - k, π_b.projs⟩ ℓ α₀ α τ_p_0 τ_p w
      ((LLBCA.Env.shiftH_envRead hb hπ').mp hr)
      (fun hv => hnv ((LLBCA.Env.shiftH_visiblePath hb hπ').mpr hv))
      (by unfold Env.OutsideCurFrame; rw [hc₂]; exact hπ') hF hfr
      (hfold.imp id fun hn hi => hn ((Env.shiftH_insideFoldedHiding hb hπ').mpr hi))
    exact ⟨fun hc hd => h₁ (hc.imp id (Env.shiftH_insideFoldedNotHiding hb hπ').mp)
        (hd.map (hHd _ hπ' _).mp id),
      fun hα hd => h₂ hα ((hHd _ hπ' _).mp hd)⟩

/-- **`Env.CallerKillSteps.shift_down` for a header premise.** -/
theorem Env.CallerKillStepsP.shift_down {Hd : Env → Path → LftCtx → Prop} {lf : Bool} {Γ : LftCtx}
    {F : Finset Lifetime} {Θ : LftCtx} (hHd : HdShift Hd Ω₁ Ω₂ k c)
    (hc₂ : c ≤ Ω₂.curFrame.bindings.length)
    (hc₁ : Ω₁.curFrame.bindings.length ≤ k + Ω₂.curFrame.bindings.length)
    (h : Env.CallerKillStepsP D Δ Hd lf Γ F Θ Ω₁) : Env.CallerKillStepsP D Δ Hd lf Γ F Θ Ω₂ := by
  intro π_b ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
  have hout' : Ω₂.curFrame.bindings.length ≤ π_b.pos := hout
  have hπ : c ≤ π_b.pos := le_trans hc₂ hout'
  obtain ⟨h₁, h₂⟩ := h ⟨k + π_b.pos, π_b.projs⟩ ℓ α₀ α τ_p_0 τ_p w
    ((LLBCA.Env.shiftH_envRead hb hπ).mpr hr)
    (fun hv => hnv ((LLBCA.Env.shiftH_visiblePath hb hπ).mp hv))
    (by unfold Env.OutsideCurFrame; simp only; omega) hF hfr
    (hfold.imp id fun hn hi => hn ((Env.shiftH_insideFoldedHiding hb hπ).mp hi))
  exact ⟨fun hc hd => h₁ (hc.imp id (Env.shiftH_insideFoldedNotHiding hb hπ).mpr)
      (hd.map (hHd π_b hπ _).mpr id),
    fun hα hd => h₂ hα ((hHd π_b hπ _).mpr hd)⟩

/-- `Env.CallerKillStepsP.shift_iff` for the outer-view kill-steps. -/
theorem Env.CallerKillStepsVP.shift_iff {Hd : Env → Path → LftCtx → Prop}
    {P : Lifetime → Lifetime → Prop} {Θ : LftCtx} (hHd : HdShift Hd Ω₁ Ω₂ k c)
    (hc₂ : Ω₂.curFrame.bindings.length = c)
    (hc₁ : Ω₁.curFrame.bindings.length = k + c) :
    Env.CallerKillStepsVP D Δ Hd P Θ Ω₁ ↔ Env.CallerKillStepsVP D Δ Hd P Θ Ω₂ := by
  constructor
  · intro h π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP hd
    have hπ : c ≤ π_b.pos := hc₂ ▸ hout
    exact h ⟨k + π_b.pos, π_b.projs⟩ ℓ α₀ a τ_p_0 τ_p w
      ((LLBCA.Env.shiftH_envRead hb hπ).mpr hr)
      (fun hv => hnv ((LLBCA.Env.shiftH_visiblePath hb hπ).mp hv))
      (by unfold Env.OutsideCurFrame; rw [hc₁]; simp only; omega) hP ((hHd π_b hπ _).mpr hd)
  · intro h π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP hd
    have hge : k + c ≤ π_b.pos := hc₁ ▸ hout
    have hπ' : c ≤ (⟨π_b.pos - k, π_b.projs⟩ : Path).pos := by simp only; omega
    have he : π_b = ⟨k + (π_b.pos - k), π_b.projs⟩ := by
      cases π_b
      simp only at hge ⊢
      congr 1
      omega
    rw [he] at hr hnv hd
    exact h ⟨π_b.pos - k, π_b.projs⟩ ℓ α₀ a τ_p_0 τ_p w
      ((LLBCA.Env.shiftH_envRead hb hπ').mp hr)
      (fun hv => hnv ((LLBCA.Env.shiftH_visiblePath hb hπ').mpr hv))
      (by unfold Env.OutsideCurFrame; rw [hc₂]; exact hπ') hP ((hHd _ hπ' _).mp hd)

/-- `Env.CallerKillStepsP.shift_down` for the outer-view kill-steps. -/
theorem Env.CallerKillStepsVP.shift_down {Hd : Env → Path → LftCtx → Prop}
    {P : Lifetime → Lifetime → Prop} {Θ : LftCtx} (hHd : HdShift Hd Ω₁ Ω₂ k c)
    (hc₂ : c ≤ Ω₂.curFrame.bindings.length)
    (hc₁ : Ω₁.curFrame.bindings.length ≤ k + Ω₂.curFrame.bindings.length)
    (h : Env.CallerKillStepsVP D Δ Hd P Θ Ω₁) : Env.CallerKillStepsVP D Δ Hd P Θ Ω₂ := by
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP hd
  have hout' : Ω₂.curFrame.bindings.length ≤ π_b.pos := hout
  have hπ : c ≤ π_b.pos := le_trans hc₂ hout'
  exact h ⟨k + π_b.pos, π_b.projs⟩ ℓ α₀ a τ_p_0 τ_p w
    ((LLBCA.Env.shiftH_envRead hb hπ).mpr hr)
    (fun hv => hnv ((LLBCA.Env.shiftH_visiblePath hb hπ).mp hv))
    (by unfold Env.OutsideCurFrame; simp only; omega) hP ((hHd π_b hπ _).mpr hd)

end Shift

/-- A header premise of the family, at the outer frames. -/
class HdFamily (Hd : Env → Path → LftCtx → Prop) : Prop where
  shift : ∀ {Ω₁ Ω₂ : Env} {k c : Nat}, (∀ i, c ≤ i → Ω₁.bindings[k + i]? = Ω₂.bindings[i]?) →
    HdShift Hd Ω₁ Ω₂ k c

instance : HdFamily (hdGoodOrNone D Δ) := ⟨hdGoodOrNone_shift⟩
instance : HdFamily (hdNone D) := ⟨hdNone_shift⟩
instance : HdFamily (hdGood D Δ) := ⟨hdGood_shift⟩
instance : HdFamily (fun _ _ _ => True) := ⟨fun _ _ _ _ => Iff.rfl⟩

private theorem outFrames_shift (Ω : Env) :
    ∀ i, 0 ≤ i → Ω.bindings[Ω.curFrame.bindings.length + i]? = Ω.outFrames.bindings[i]? := by
  intro i _
  rw [Env.outFrames_bindings, Env.bindings_eq_curFrame_append Ω,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- The header-relative kill-steps descend to the outer frames. -/
theorem Env.CallerKillStepsP.outFrames {Hd : Env → Path → LftCtx → Prop} {lf : Bool} [hf : HdFamily Hd]
    {Γ : LftCtx} {F : Finset Lifetime} {Θ : LftCtx} {Ω : Env}
    (h : Env.CallerKillStepsP D Δ Hd lf Γ F Θ Ω) :
    Env.CallerKillStepsP D Δ Hd lf Γ F Θ Ω.outFrames :=
  Env.CallerKillStepsP.shift_down (outFrames_shift Ω) (hf.shift (outFrames_shift Ω))
    (Nat.zero_le _) (Nat.le_add_right _ _) h

theorem Env.CallerKillStepsP.iterate_outFrames {Hd : Env → Path → LftCtx → Prop} {lf : Bool}
    [HdFamily Hd] {Γ : LftCtx} {F : Finset Lifetime} {Θ : LftCtx} (n : Nat) {Ω : Env}
    (h : Env.CallerKillStepsP D Δ Hd lf Γ F Θ Ω) :
    Env.CallerKillStepsP D Δ Hd lf Γ F Θ (Env.outFrames^[n] Ω) := by
  induction n generalizing Ω with
  | zero => exact h
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      exact ih h.outFrames

theorem Env.CallerKillStepsVP.outFrames {Hd : Env → Path → LftCtx → Prop} [hf : HdFamily Hd]
    {P : Lifetime → Lifetime → Prop} {Θ : LftCtx} {Ω : Env}
    (h : Env.CallerKillStepsVP D Δ Hd P Θ Ω) : Env.CallerKillStepsVP D Δ Hd P Θ Ω.outFrames :=
  Env.CallerKillStepsVP.shift_down (outFrames_shift Ω) (hf.shift (outFrames_shift Ω))
    (Nat.zero_le _) (Nat.le_add_right _ _) h

theorem Env.CallerKillStepsVP.iterate_outFrames {Hd : Env → Path → LftCtx → Prop}
    [HdFamily Hd] {P : Lifetime → Lifetime → Prop} {Θ : LftCtx} (n : Nat) {Ω : Env}
    (h : Env.CallerKillStepsVP D Δ Hd P Θ Ω) :
    Env.CallerKillStepsVP D Δ Hd P Θ (Env.outFrames^[n] Ω) := by
  induction n generalizing Ω with
  | zero => exact h
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      exact ih h.outFrames

private theorem popFrame_shift (held : List Value) (Ω : Env) :
    ∀ i, Ω.outFrames.curFrame.bindings.length ≤ i →
      (Env.consAnonList held Ω.popFrame).bindings[held.length + Ω.curFrame.bindings.length + i]? =
        Ω.outFrames.bindings[i]? := by
  intro i _
  rw [Env.bindings_consAnonList, Env.popFrame_bindings_split, ← List.append_assoc,
    List.getElem?_append_right (by simp)]
  simp only [List.length_append, List.length_map, Nat.add_sub_cancel_left]

/-- **Across the pop of a frame** (`Env.CallerKillSteps.popFrame`). -/
theorem Env.CallerKillStepsP.popFrame {Hd : Env → Path → LftCtx → Prop} {lf : Bool} [hf : HdFamily Hd]
    {Γ : LftCtx} {F : Finset Lifetime} {Θ : LftCtx} {held : List Value} {Ω : Env}
    (h : Env.CallerKillStepsP D Δ Hd lf Γ F Θ Ω.outFrames) :
    Env.CallerKillStepsP D Δ Hd lf Γ F Θ (Env.consAnonList held Ω.popFrame) :=
  (Env.CallerKillStepsP.shift_iff (popFrame_shift held Ω) (hf.shift (popFrame_shift held Ω))
    rfl (by rw [Env.consAnonList_curFrame_length, Env.popFrame_curFrame_length]; omega)).mpr h

theorem Env.CallerKillStepsVP.popFrame {Hd : Env → Path → LftCtx → Prop} [hf : HdFamily Hd]
    {P : Lifetime → Lifetime → Prop} {Θ : LftCtx} {held : List Value} {Ω : Env}
    (h : Env.CallerKillStepsVP D Δ Hd P Θ Ω.outFrames) :
    Env.CallerKillStepsVP D Δ Hd P Θ (Env.consAnonList held Ω.popFrame) :=
  (Env.CallerKillStepsVP.shift_iff (popFrame_shift held Ω) (hf.shift (popFrame_shift held Ω))
    rfl (by rw [Env.consAnonList_curFrame_length, Env.popFrame_curFrame_length]; omega)).mpr h

private theorem congr_shift {Ω Ω' : Env} (hout : Ω'.outFrames = Ω.outFrames)
    (hle : Ω.curFrame.bindings.length ≤ Ω'.curFrame.bindings.length) :
    ∀ i, Ω.curFrame.bindings.length ≤ i →
      Ω'.bindings[Ω'.curFrame.bindings.length - Ω.curFrame.bindings.length + i]? =
        Ω.bindings[i]? := by
  have hb : ∀ (E : Env) (i : Nat), E.curFrame.bindings.length ≤ i →
      E.bindings[i]? = E.outFrames.bindings[i - E.curFrame.bindings.length]? := by
    intro E i hi
    rw [Env.outFrames_bindings, Env.bindings_eq_curFrame_append E,
      List.getElem?_append_right hi]
  intro i hi
  rw [hb Ω' _ (by omega), hb Ω i hi, hout]
  congr 1
  omega

/-- **The kill-steps outside the current frame only depend on the next frames**
    (`Env.CallerKillSteps.congr_outFrames`). -/
theorem Env.CallerKillStepsP.congr_outFrames {Hd : Env → Path → LftCtx → Prop} {lf : Bool}
    [hf : HdFamily Hd] {Γ : LftCtx} {F : Finset Lifetime} {Θ : LftCtx} {Ω Ω' : Env}
    (hout : Ω'.outFrames = Ω.outFrames) (h : Env.CallerKillStepsP D Δ Hd lf Γ F Θ Ω) :
    Env.CallerKillStepsP D Δ Hd lf Γ F Θ Ω' := by
  rcases le_total Ω.curFrame.bindings.length Ω'.curFrame.bindings.length with hle | hle
  · exact (Env.CallerKillStepsP.shift_iff (congr_shift hout hle)
      (hf.shift (congr_shift hout hle)) rfl (by omega)).mpr h
  · exact (Env.CallerKillStepsP.shift_iff (congr_shift hout.symm hle)
      (hf.shift (congr_shift hout.symm hle)) rfl (by omega)).mp h

theorem Env.CallerKillStepsVP.congr_outFrames {Hd : Env → Path → LftCtx → Prop}
    [hf : HdFamily Hd] {P : Lifetime → Lifetime → Prop} {Θ : LftCtx} {Ω Ω' : Env}
    (hout : Ω'.outFrames = Ω.outFrames) (h : Env.CallerKillStepsVP D Δ Hd P Θ Ω) :
    Env.CallerKillStepsVP D Δ Hd P Θ Ω' := by
  rcases le_total Ω.curFrame.bindings.length Ω'.curFrame.bindings.length with hle | hle
  · exact (Env.CallerKillStepsVP.shift_iff (congr_shift hout hle)
      (hf.shift (congr_shift hout hle)) rfl (by omega)).mpr h
  · exact (Env.CallerKillStepsVP.shift_iff (congr_shift hout.symm hle)
      (hf.shift (congr_shift hout.symm hle)) rfl (by omega)).mp h

theorem Env.CallerKillStepsP.iterate_congr_outFrames {Hd : Env → Path → LftCtx → Prop} {lf : Bool}
    [HdFamily Hd] {Γ : LftCtx} {F : Finset Lifetime} {Θ : LftCtx} {Ω Ω' : Env}
    (hout : Ω'.outFrames = Ω.outFrames) (n : Nat)
    (h : Env.CallerKillStepsP D Δ Hd lf Γ F Θ (Env.outFrames^[n] Ω)) :
    Env.CallerKillStepsP D Δ Hd lf Γ F Θ (Env.outFrames^[n] Ω') := by
  cases n with
  | zero => exact h.congr_outFrames hout
  | succ n =>
      rw [Function.iterate_succ_apply, hout]
      rwa [Function.iterate_succ_apply] at h

theorem Env.CallerKillStepsVP.iterate_congr_outFrames {Hd : Env → Path → LftCtx → Prop}
    [HdFamily Hd] {P : Lifetime → Lifetime → Prop} {Θ : LftCtx} {Ω Ω' : Env}
    (hout : Ω'.outFrames = Ω.outFrames) (n : Nat)
    (h : Env.CallerKillStepsVP D Δ Hd P Θ (Env.outFrames^[n] Ω)) :
    Env.CallerKillStepsVP D Δ Hd P Θ (Env.outFrames^[n] Ω') := by
  cases n with
  | zero => exact h.congr_outFrames hout
  | succ n =>
      rw [Function.iterate_succ_apply, hout]
      rwa [Function.iterate_succ_apply] at h

/-! ### Establishment -/

/-- **At the entry of a call** (`Env.SimInvariant.callerKillSteps_outer`), header-relative. After
    the KI swap the invariant's FKS carries the premise and this is its shift. -/
theorem Env.SimInvariant.callerKillStepsH_outer {Γ : LftCtx} {held : List Value} {Ω : Env}
    (h : Env.SimInvariant D Δ Γ held Ω) (F : Finset Lifetime)
    (hFh : ∀ a ∈ F, a ∉ (Env.consAnonList held Ω).hidden) :
    Env.CallerKillStepsH D Δ Γ F (Env.hctx Γ (Env.consAnonList held Ω)) Ω :=
  (Env.SimInvariant.callerKillSteps_outer h F hFh).toH

/-- **Transport** along a correspondence of the borrows outside the current frame keeping their
    lifetimes, promise and content view (`Env.CallerKillSteps.transport`), and pulling the header
    premise back. -/
theorem Env.CallerKillStepsP.transport {Hd : Env → Path → LftCtx → Prop} {lf : Bool} {Γ : LftCtx}
    {F : Finset Lifetime} {Θ : LftCtx} {Ω Ω' : Env}
    (hmb : ∀ {π' : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Ty} {w : Value},
      EnvRead Ω' π' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω'.VisiblePath π' →
      Ω'.OutsideCurFrame π' →
      ∃ π w₀, EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) ∧ w.toBC = w₀.toBC ∧
        ¬ Ω.VisiblePath π ∧ Ω.OutsideCurFrame π ∧
        (Ω.InsideFoldedHiding π α₀ → Ω'.InsideFoldedHiding π' α₀) ∧
        (Ω'.InsideFoldedNotHiding π' α₀ → Ω.InsideFoldedNotHiding π α₀) ∧
        ∀ Θ', Hd Ω' π' Θ' → Hd Ω π Θ')
    (h : Env.CallerKillStepsP D Δ Hd lf Γ F Θ Ω) : Env.CallerKillStepsP D Δ Hd lf Γ F Θ Ω' := by
  have hty : ∀ {Γ₀ : LftCtx} {v v₀ : Value} {τ : BC.Ty}, v.toBC = v₀.toBC →
      HasType D Δ Γ₀ ∅ v₀ τ → HasType D Δ Γ₀ ∅ v τ := by
    intro Γ₀ v v₀ τ he ht
    unfold HasType at ht ⊢
    rw [he]
    exact ht
  intro π' ℓ α₀ α τ_p_0 τ_p w hr hnv hout hF hfr hfold
  obtain ⟨π, w₀, hr₀, he, hnv₀, hout₀, hins, hnh, hhd⟩ := hmb hr hnv hout
  obtain ⟨h₁, h₂⟩ := h π ℓ α₀ α τ_p_0 τ_p w₀ hr₀ hnv₀ hout₀ hF hfr
    (hfold.imp_right fun hn hi => hn (hins hi))
  exact ⟨fun hc hd => hty he (h₁ (hc.imp_right hnh) (hd.map (hhd _) id)),
    fun hα hd => hty he (h₂ hα (hhd _ hd))⟩

theorem Env.CallerKillStepsVP.transport {Hd : Env → Path → LftCtx → Prop}
    {P : Lifetime → Lifetime → Prop} {Θ : LftCtx} {Ω Ω' : Env}
    (hmb : ∀ {π' : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value},
      EnvRead Ω' π' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω'.VisiblePath π' →
      Ω'.OutsideCurFrame π' → P α₀ a →
      ∃ π w₀, EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) ∧ w.toBC = w₀.toBC ∧
        ¬ Ω.VisiblePath π ∧ Ω.OutsideCurFrame π ∧ ∀ Θ', Hd Ω' π' Θ' → Hd Ω π Θ')
    (h : Env.CallerKillStepsVP D Δ Hd P Θ Ω) : Env.CallerKillStepsVP D Δ Hd P Θ Ω' := by
  intro π' ℓ α₀ a τ_p_0 τ_p w hr hnv hout hP hd
  obtain ⟨π, w₀, hr₀, he, hnv₀, hout₀, hhd⟩ := hmb hr hnv hout hP
  have ht := h π ℓ α₀ a τ_p_0 τ_p w₀ hr₀ hnv₀ hout₀ hP (hhd _ hd)
  unfold HasType at ht ⊢
  rw [he]
  exact ht

/-! ### The carries, header-relative -/

/-- Proof-only: `Env.KillStepsCarry` for the header-relative kill-steps (the definition the KI
    swaps in). -/
def Env.KillStepsCarryH (D : BC.DeclCtx) (Δ : TyVarCtx) (L Φ : Nat → Finset Lifetime)
    (Ξ : LftCtx) (Ω : Env) (Ξ' : LftCtx) (Ω' : Env) : Prop :=
  ∀ (k : Nat) (F : Finset Lifetime), F ⊆ L k \ Φ k →
    Env.CallerKillStepsH D Δ Ξ.thaw F (Env.hctx Ξ.thaw Ω) (Env.outFrames^[k] Ω) →
    Env.CallerKillStepsH D Δ Ξ'.thaw F (Env.hctx Ξ'.thaw Ω') (Env.outFrames^[k] Ω')

/-- Proof-only: `Env.KillStepsCarryV` for the header-relative outer-view kill-steps. -/
def Env.KillStepsCarryVH (D : BC.DeclCtx) (Δ : TyVarCtx) (L Φ : Nat → Finset Lifetime)
    (Ξ : LftCtx) (Ω : Env) (Ξ' : LftCtx) (Ω' : Env) : Prop :=
  ∀ (k : Nat) (Z F : Finset Lifetime), Z ⊆ L k → F ⊆ L k →
    Env.CallerKillStepsVH D Δ (fun α₀ a => α₀ ∈ Z ∧ a ∈ F ∧ (α₀ ∉ Φ k ∨ a ∉ Φ k))
      (Env.hctx Ξ.thaw Ω) (Env.outFrames^[k] Ω) →
    Env.CallerKillStepsVH D Δ (fun α₀ a => α₀ ∈ Z ∧ a ∈ F ∧ (α₀ ∉ Φ k ∨ a ∉ Φ k))
      (Env.hctx Ξ'.thaw Ω') (Env.outFrames^[k] Ω')

theorem Env.KillStepsCarryH.refl {L Φ : Nat → Finset Lifetime} (Ξ : LftCtx) (Ω : Env) :
    Env.KillStepsCarryH D Δ L Φ Ξ Ω Ξ Ω :=
  fun _ _ _ h => h

theorem Env.KillStepsCarryH.trans {L Φ : Nat → Finset Lifetime} {Ξ Ξ₁ Ξ₂ : LftCtx}
    {Ω Ω₁ Ω₂ : Env} (h₁ : Env.KillStepsCarryH D Δ L Φ Ξ Ω Ξ₁ Ω₁)
    (h₂ : Env.KillStepsCarryH D Δ L Φ Ξ₁ Ω₁ Ξ₂ Ω₂) : Env.KillStepsCarryH D Δ L Φ Ξ Ω Ξ₂ Ω₂ :=
  fun k F hF h => h₂ k F hF (h₁ k F hF h)

theorem Env.KillStepsCarryH.mono {L L' Φ : Nat → Finset Lifetime} {Ξ Ξ' : LftCtx} {Ω Ω' : Env}
    (h : Env.KillStepsCarryH D Δ L Φ Ξ Ω Ξ' Ω') (hL : ∀ k, L' k ⊆ L k) :
    Env.KillStepsCarryH D Δ L' Φ Ξ Ω Ξ' Ω' :=
  fun k F hF => h k F (hF.trans (Finset.sdiff_subset_sdiff (hL k) subset_rfl))

theorem Env.KillStepsCarryVH.refl {L Φ : Nat → Finset Lifetime} (Ξ : LftCtx) (Ω : Env) :
    Env.KillStepsCarryVH D Δ L Φ Ξ Ω Ξ Ω :=
  fun _ _ _ _ _ h => h

theorem Env.KillStepsCarryVH.trans {L Φ : Nat → Finset Lifetime} {Ξ Ξ₁ Ξ₂ : LftCtx}
    {Ω Ω₁ Ω₂ : Env} (h₁ : Env.KillStepsCarryVH D Δ L Φ Ξ Ω Ξ₁ Ω₁)
    (h₂ : Env.KillStepsCarryVH D Δ L Φ Ξ₁ Ω₁ Ξ₂ Ω₂) : Env.KillStepsCarryVH D Δ L Φ Ξ Ω Ξ₂ Ω₂ :=
  fun k Z F hZ hF h => h₂ k Z F hZ hF (h₁ k Z F hZ hF h)

theorem Env.KillStepsCarryVH.mono {L L' Φ : Nat → Finset Lifetime} {Ξ Ξ' : LftCtx} {Ω Ω' : Env}
    (h : Env.KillStepsCarryVH D Δ L Φ Ξ Ω Ξ' Ω') (hL : ∀ k, L' k ⊆ L k) :
    Env.KillStepsCarryVH D Δ L' Φ Ξ Ω Ξ' Ω' :=
  fun k Z F hZ hF => h k Z F (hZ.trans (hL k)) (hF.trans (hL k))

/-- **A step keeping the outer frames** carries the header-relative kill-steps when the
    good-header part is re-derived in the new context (`hG`; the stored part follows the outer
    frames and the weakening, as in `Env.KillCarry.of_outFrames_ctx`). -/
theorem Env.KillStepsCarryH.of_outFrames_ctx {L Φ : Nat → Finset Lifetime} {Ξ Ξ' : LftCtx}
    {Ω Ω' : Env} (hout : Ω'.outFrames = Ω.outFrames)
    (hle : BC.Ctx.Le (Env.hctx Ξ.thaw Ω) (Env.hctx Ξ'.thaw Ω'))
    (hG : ∀ k F, F ⊆ L k \ Φ k →
      Env.CallerKillStepsG D Δ Ξ'.thaw F (Env.hctx Ξ'.thaw Ω') (Env.outFrames^[k] Ω')) :
    Env.KillStepsCarryH D Δ L Φ Ξ Ω Ξ' Ω' := by
  intro k F hF h
  have hN := (Env.CallerKillStepsH.iff_NG.mp h).1
  refine Env.CallerKillStepsH.iff_NG.mpr ⟨?_, hG k F hF⟩
  have hN' := (hN.iterate_congr_outFrames hout k : Env.CallerKillStepsN D Δ Ξ.thaw F
    (Env.hctx Ξ.thaw Ω) (Env.outFrames^[k] Ω'))
  exact Env.CallerKillStepsN.mono_ctx hle (fun _ ha _ => ⟨ha, Finset.notMem_empty _⟩) hN'

/-! ### The carries of the stored part (KC-2)

The derived part of the header-relative kill-steps (`Env.CallerKillStepsG`) is a function of the
well-formedness of the state it is read in (`Env.CallerKillStepsG.of_wf_iterate_outFrames`): it is
re-derived at the well-formed target, never carried. The carries of `Call.Env.KillCarry` therefore
carry the **stored** part only (`Env.KillStepsCarryN`, `Env.KillStepsCarryVN`); at a target whose
derived part holds they give the header-relative carry (`Env.KillStepsCarryN.toH`). -/

/-- Proof-only: the carry of the stored part of the header-relative kill-steps
    (`Env.CallerKillStepsN`). -/
def Env.KillStepsCarryN (D : BC.DeclCtx) (Δ : TyVarCtx) (L Φ : Nat → Finset Lifetime)
    (Ξ : LftCtx) (Ω : Env) (Ξ' : LftCtx) (Ω' : Env) : Prop :=
  ∀ (k : Nat) (F : Finset Lifetime), F ⊆ L k \ Φ k →
    Env.CallerKillStepsN D Δ Ξ.thaw F (Env.hctx Ξ.thaw Ω) (Env.outFrames^[k] Ω) →
    Env.CallerKillStepsN D Δ Ξ'.thaw F (Env.hctx Ξ'.thaw Ω') (Env.outFrames^[k] Ω')

/-- Proof-only: the carry of the stored part of the header-relative outer-view kill-steps
    (`Env.CallerKillStepsVN`). -/
def Env.KillStepsCarryVN (D : BC.DeclCtx) (Δ : TyVarCtx) (L Φ : Nat → Finset Lifetime)
    (Ξ : LftCtx) (Ω : Env) (Ξ' : LftCtx) (Ω' : Env) : Prop :=
  ∀ (k : Nat) (Z F : Finset Lifetime), Z ⊆ L k → F ⊆ L k →
    Env.CallerKillStepsVN D Δ (fun α₀ a => α₀ ∈ Z ∧ a ∈ F ∧ (α₀ ∉ Φ k ∨ a ∉ Φ k))
      (Env.hctx Ξ.thaw Ω) (Env.outFrames^[k] Ω) →
    Env.CallerKillStepsVN D Δ (fun α₀ a => α₀ ∈ Z ∧ a ∈ F ∧ (α₀ ∉ Φ k ∨ a ∉ Φ k))
      (Env.hctx Ξ'.thaw Ω') (Env.outFrames^[k] Ω')

theorem Env.KillStepsCarryN.refl {L Φ : Nat → Finset Lifetime} (Ξ : LftCtx) (Ω : Env) :
    Env.KillStepsCarryN D Δ L Φ Ξ Ω Ξ Ω :=
  fun _ _ _ h => h

theorem Env.KillStepsCarryN.trans {L Φ : Nat → Finset Lifetime} {Ξ Ξ₁ Ξ₂ : LftCtx}
    {Ω Ω₁ Ω₂ : Env} (h₁ : Env.KillStepsCarryN D Δ L Φ Ξ Ω Ξ₁ Ω₁)
    (h₂ : Env.KillStepsCarryN D Δ L Φ Ξ₁ Ω₁ Ξ₂ Ω₂) : Env.KillStepsCarryN D Δ L Φ Ξ Ω Ξ₂ Ω₂ :=
  fun k F hF h => h₂ k F hF (h₁ k F hF h)

theorem Env.KillStepsCarryN.mono {L L' Φ : Nat → Finset Lifetime} {Ξ Ξ' : LftCtx} {Ω Ω' : Env}
    (h : Env.KillStepsCarryN D Δ L Φ Ξ Ω Ξ' Ω') (hL : ∀ k, L' k ⊆ L k) :
    Env.KillStepsCarryN D Δ L' Φ Ξ Ω Ξ' Ω' :=
  fun k F hF => h k F (hF.trans (Finset.sdiff_subset_sdiff (hL k) subset_rfl))

theorem Env.KillStepsCarryVN.refl {L Φ : Nat → Finset Lifetime} (Ξ : LftCtx) (Ω : Env) :
    Env.KillStepsCarryVN D Δ L Φ Ξ Ω Ξ Ω :=
  fun _ _ _ _ _ h => h

theorem Env.KillStepsCarryVN.trans {L Φ : Nat → Finset Lifetime} {Ξ Ξ₁ Ξ₂ : LftCtx}
    {Ω Ω₁ Ω₂ : Env} (h₁ : Env.KillStepsCarryVN D Δ L Φ Ξ Ω Ξ₁ Ω₁)
    (h₂ : Env.KillStepsCarryVN D Δ L Φ Ξ₁ Ω₁ Ξ₂ Ω₂) : Env.KillStepsCarryVN D Δ L Φ Ξ Ω Ξ₂ Ω₂ :=
  fun k Z F hZ hF h => h₂ k Z F hZ hF (h₁ k Z F hZ hF h)

theorem Env.KillStepsCarryVN.mono {L L' Φ : Nat → Finset Lifetime} {Ξ Ξ' : LftCtx} {Ω Ω' : Env}
    (h : Env.KillStepsCarryVN D Δ L Φ Ξ Ω Ξ' Ω') (hL : ∀ k, L' k ⊆ L k) :
    Env.KillStepsCarryVN D Δ L' Φ Ξ Ω Ξ' Ω' :=
  fun k Z F hZ hF => h k Z F (hZ.trans (hL k)) (hF.trans (hL k))

/-- **A step keeping the outer frames carries the stored part** in a weaker context. -/
theorem Env.KillStepsCarryN.of_outFrames_ctx {L Φ : Nat → Finset Lifetime} {Ξ Ξ' : LftCtx}
    {Ω Ω' : Env} (hout : Ω'.outFrames = Ω.outFrames)
    (hle : BC.Ctx.Le (Env.hctx Ξ.thaw Ω) (Env.hctx Ξ'.thaw Ω')) :
    Env.KillStepsCarryN D Δ L Φ Ξ Ω Ξ' Ω' := by
  intro k F _ hN
  have hN' := (hN.iterate_congr_outFrames hout k : Env.CallerKillStepsN D Δ Ξ.thaw F
    (Env.hctx Ξ.thaw Ω) (Env.outFrames^[k] Ω'))
  exact Env.CallerKillStepsN.mono_ctx hle (fun _ ha _ => ⟨ha, Finset.notMem_empty _⟩) hN'

theorem Env.KillStepsCarryVN.of_outFrames_ctx {L Φ : Nat → Finset Lifetime} {Ξ Ξ' : LftCtx}
    {Ω Ω' : Env} (hout : Ω'.outFrames = Ω.outFrames)
    (hle : BC.Ctx.Le (Env.hctx Ξ.thaw Ω) (Env.hctx Ξ'.thaw Ω')) :
    Env.KillStepsCarryVN D Δ L Φ Ξ Ω Ξ' Ω' := by
  intro k Z F _ _ hN
  have hN' := (hN.iterate_congr_outFrames hout k : Env.CallerKillStepsVN D Δ _
    (Env.hctx Ξ.thaw Ω) (Env.outFrames^[k] Ω'))
  exact Env.CallerKillStepsVN.mono hN' (fun _ _ h => h) hle

/-- **The header-relative carry from the stored one**, the derived part being re-derived at the
    target (`hG`, e.g. from its well-formedness, `Env.CallerKillStepsG.of_wf`). -/
theorem Env.KillStepsCarryN.toH {L Φ : Nat → Finset Lifetime} {Ξ Ξ' : LftCtx} {Ω Ω' : Env}
    (h : Env.KillStepsCarryN D Δ L Φ Ξ Ω Ξ' Ω')
    (hG : ∀ k F, F ⊆ L k \ Φ k →
      Env.CallerKillStepsG D Δ Ξ'.thaw F (Env.hctx Ξ'.thaw Ω') (Env.outFrames^[k] Ω')) :
    Env.KillStepsCarryH D Δ L Φ Ξ Ω Ξ' Ω' :=
  fun k F hF hH => Env.CallerKillStepsH.iff_NG.mpr
    ⟨h k F hF (Env.CallerKillStepsH.iff_NG.mp hH).1, hG k F hF⟩

theorem Env.KillStepsCarryVN.toVH {L Φ : Nat → Finset Lifetime} {Ξ Ξ' : LftCtx} {Ω Ω' : Env}
    (h : Env.KillStepsCarryVN D Δ L Φ Ξ Ω Ξ' Ω')
    (hG : ∀ (k : Nat) (Z F : Finset Lifetime), Z ⊆ L k → F ⊆ L k →
      Env.CallerKillStepsVG D Δ (fun α₀ a => α₀ ∈ Z ∧ a ∈ F ∧ (α₀ ∉ Φ k ∨ a ∉ Φ k))
        (Env.hctx Ξ'.thaw Ω') (Env.outFrames^[k] Ω')) :
    Env.KillStepsCarryVH D Δ L Φ Ξ Ω Ξ' Ω' :=
  fun k Z F hZ hF hH => Env.CallerKillStepsVH.iff_NG.mpr
    ⟨h k Z F hZ hF (Env.CallerKillStepsVH.iff_NG.mp hH).1, hG k Z F hZ hF⟩


/-! ### The arrival-restricted carry (F7; `reports/bc3-assess-g17.md` §4 (i) 2)

The only consumer of the depth-`k` clauses (`ExecutionStep.lean`, `CallerFreshFacts`) reads them
for tracked sets `F` whose lifetimes avoid the hard initial lifetimes of the entry environment
`Ω_e` (`Env.AvoidsHard`): arrivals. The restricted carry asks only those; it is implied by the
full one, composes for a fixed `Ω_e`, and holds at the entry vacuously. It is a **candidate** for
the outer NORM / LOWER crossings (R27.12 §2): with it, a crossed borrow carries an obligation only
if its initial lifetime arrived during the body. -/

/-- Proof-only: `Env.KillStepsCarryH` for the arrivals of the entry environment `Ω_e` only. -/
def Env.KillStepsCarryHA (D : BC.DeclCtx) (Δ : TyVarCtx) (L Φ : Nat → Finset Lifetime)
    (Ω_e : Env) (Ξ : LftCtx) (Ω : Env) (Ξ' : LftCtx) (Ω' : Env) : Prop :=
  ∀ (k : Nat) (F : Finset Lifetime), F ⊆ L k \ Φ k →
    (∀ a ∈ F, (Env.outFrames^[k] Ω_e).outFrames.AvoidsHard a) →
    Env.CallerKillStepsH D Δ Ξ.thaw F (Env.hctx Ξ.thaw Ω) (Env.outFrames^[k] Ω) →
    Env.CallerKillStepsH D Δ Ξ'.thaw F (Env.hctx Ξ'.thaw Ω') (Env.outFrames^[k] Ω')

theorem Env.KillStepsCarryH.toA {L Φ : Nat → Finset Lifetime} {Ω_e : Env} {Ξ Ξ' : LftCtx}
    {Ω Ω' : Env} (h : Env.KillStepsCarryH D Δ L Φ Ξ Ω Ξ' Ω') :
    Env.KillStepsCarryHA D Δ L Φ Ω_e Ξ Ω Ξ' Ω' :=
  fun k F hF _ => h k F hF

theorem Env.KillStepsCarryHA.refl {L Φ : Nat → Finset Lifetime} (Ω_e : Env) (Ξ : LftCtx)
    (Ω : Env) : Env.KillStepsCarryHA D Δ L Φ Ω_e Ξ Ω Ξ Ω :=
  fun _ _ _ _ h => h

theorem Env.KillStepsCarryHA.trans {L Φ : Nat → Finset Lifetime} {Ω_e : Env}
    {Ξ Ξ₁ Ξ₂ : LftCtx} {Ω Ω₁ Ω₂ : Env} (h₁ : Env.KillStepsCarryHA D Δ L Φ Ω_e Ξ Ω Ξ₁ Ω₁)
    (h₂ : Env.KillStepsCarryHA D Δ L Φ Ω_e Ξ₁ Ω₁ Ξ₂ Ω₂) :
    Env.KillStepsCarryHA D Δ L Φ Ω_e Ξ Ω Ξ₂ Ω₂ :=
  fun k F hF hav h => h₂ k F hF hav (h₁ k F hF hav h)

theorem Env.KillStepsCarryHA.mono {L L' Φ : Nat → Finset Lifetime} {Ω_e : Env} {Ξ Ξ' : LftCtx}
    {Ω Ω' : Env} (h : Env.KillStepsCarryHA D Δ L Φ Ω_e Ξ Ω Ξ' Ω') (hL : ∀ k, L' k ⊆ L k) :
    Env.KillStepsCarryHA D Δ L' Φ Ω_e Ξ Ω Ξ' Ω' :=
  fun k F hF => h k F (hF.trans (Finset.sdiff_subset_sdiff (hL k) subset_rfl))

/-- **At the entry** the restricted clauses hold vacuously (`Env.CallerKillSteps.of_avoidsHard`):
    what the consumer feeds the carry. -/
theorem Env.CallerKillStepsH.of_avoidsHard {G : LftCtx} {F : Finset Lifetime} {Θ : LftCtx}
    {Ω : Env} (h : ∀ a ∈ F, Ω.outFrames.AvoidsHard a) : Env.CallerKillStepsH D Δ G F Θ Ω :=
  (Env.CallerKillSteps.of_avoidsHard h).toH

/-- **The consumer's read** (`ExecutionStep.lean`, depth `0`): a restricted carry from the entry
    gives the header-relative caller kill-steps at the end of the body for every arrival set. -/
theorem Env.KillStepsCarryHA.atEntry {L Φ : Nat → Finset Lifetime} {Ω_e : Env} {Ξ Ξ' : LftCtx}
    {Ω' : Env} (h : Env.KillStepsCarryHA D Δ L Φ Ω_e Ξ Ω_e Ξ' Ω') (k : Nat)
    (F : Finset Lifetime) (hF : F ⊆ L k \ Φ k)
    (hav : ∀ a ∈ F, (Env.outFrames^[k] Ω_e).outFrames.AvoidsHard a) :
    Env.CallerKillStepsH D Δ Ξ'.thaw F (Env.hctx Ξ'.thaw Ω') (Env.outFrames^[k] Ω') :=
  h k F hF hav (Env.CallerKillStepsH.of_avoidsHard hav)

end Call

end BorrowCheck.LLBCA

end
