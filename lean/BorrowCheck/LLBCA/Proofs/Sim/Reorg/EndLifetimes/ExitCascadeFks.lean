module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitCascade
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksLower

/-!
# `frozen_kill_steps` across the live cascade, with pins pending

A step of the live cascade (`Env.ExitCascadeStep`: LOWER or NORM at depth below a folded value)
writes, at one position below a folded value, a node with the same children and the same fold
data (`Value.SameFold`). Every position keeps, from the target back to the source, its
invisibility, its folded ancestors hiding a lifetime, its folded ancestors not hiding one and its
revealability (`Env.CascadePos`). So a mutable borrow of the end of the cascade kept from the
start, at the same position with the same signature and BC view of its content, inherits its
`frozen_kill_steps` clauses (v1 and v2) from the start (`Env.FrozenKillStepsHeld2.cascade`).
Neither L7.2 nor its pending form (`Env.HiddenPinned2Pending`) is needed: the kept borrows read
the source's own `frozen_kill_steps`, which `sim_inv` with pins pending carries. What remains
(`Env.FksFresh`) is the borrows whose content's BC view the cascade moved, the spine borrows
above a lowered or normed node and the normed borrow itself. Proof-side.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Two nodes with the same children, the new one entered by the visible, the visible up to
    folded and the revealable paths only where the old one is, and folded, when either is, with
    the same fields and hidden lifetimes: a step of the live cascade writes one in place of the
    other (a demotion, `Env.DemoteStepAtDepthF`, closes the paths through a reserved loan). -/
structure Value.SameFold (old new : Value) : Prop where
  child : ∀ e, new.childAt e = old.childAt e
  visible : ∀ e c, new.visibleChildAt e = some c → old.visibleChildAt e = some c
  upToFolded : ∀ e c, new.upToFoldedChildAt e = some c → old.upToFoldedChildAt e = some c
  revealable : ∀ e c, new.revealableChildAt e = some c → old.revealableChildAt e = some c
  foldNew : ∀ T n αs τs υs ηs ζ φ, new = .adt T n false αs τs υs ηs ζ φ →
    ∃ T' n' αs' τs' ζ' φ', old = .adt T' n' false αs' τs' υs ηs ζ' φ'
  foldOld : ∀ T n αs τs υs ηs ζ φ, old = .adt T n false αs τs υs ηs ζ φ →
    ∃ T' n' αs' τs' ζ' φ', new = .adt T' n' false αs' τs' υs ηs ζ' φ'

/-- NORM's node: a mutable borrow whose current lifetime changes. -/
theorem Value.SameFold.mutBorrow (ℓ : LoanId) (α₀ : Lifetime) (α β : Option Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value) :
    (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).SameFold (.mutBorrow ℓ α₀ β τ_p_0 τ_p w) where
  child e := by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl
  visible e _ h := by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => exact h
  upToFolded e _ h := by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => exact h
  revealable e _ h := by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => exact h
  foldNew _ _ _ _ _ _ _ _ h := by cases h
  foldOld _ _ _ _ _ _ _ _ h := by cases h

/-- LOWER's node: an ADT value whose header changes. -/
theorem Value.SameFold.adtHeader (T : String) (n : Nat) (cons : Bool) (h h' : Option AdtHeader)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime)
    (φ : Bool) :
    (Value.adt T n cons h τs vs ηs ζ φ).SameFold (.adt T n cons h' τs vs ηs ζ φ) where
  child e := by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl
  visible e _ h := by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => cases cons with | false | true => exact h
  upToFolded e _ h := by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => exact h
  revealable e _ h := by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => exact h
  foldNew _ _ _ _ _ _ _ _ he := by
    simp only [Value.adt.injEq] at he
    obtain ⟨rfl, rfl, rfl, -, rfl, rfl, rfl, rfl, rfl⟩ := he
    exact ⟨_, _, _, _, _, _, rfl⟩
  foldOld _ _ _ _ _ _ _ _ he := by
    simp only [Value.adt.injEq] at he
    obtain ⟨rfl, rfl, rfl, -, rfl, rfl, rfl, rfl, rfl⟩ := he
    exact ⟨_, _, _, _, _, _, rfl⟩

/-- NRAISE's node (round m335A): an ADT value whose header and type arguments change. -/
theorem Value.SameFold.adtHeaderTy_m335A (T : String) (n : Nat) (cons : Bool)
    (h h' : Option AdtHeader) (τs τs' : List BC.Ty) (vs : List Value) (ηs : List Lifetime)
    (ζ : Option Lifetime) (φ : Bool) :
    (Value.adt T n cons h τs vs ηs ζ φ).SameFold (.adt T n cons h' τs' vs ηs ζ φ) where
  child e := by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl
  visible e _ h := by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => cases cons with | false | true => exact h
  upToFolded e _ h := by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => exact h
  revealable e _ h := by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => exact h
  foldNew _ _ _ _ _ _ _ _ he := by
    simp only [Value.adt.injEq] at he
    obtain ⟨rfl, rfl, rfl, -, -, rfl, rfl, rfl, rfl⟩ := he
    exact ⟨_, _, _, _, _, _, rfl⟩
  foldOld _ _ _ _ _ _ _ _ he := by
    simp only [Value.adt.injEq] at he
    obtain ⟨rfl, rfl, rfl, -, -, rfl, rfl, rfl, rfl⟩ := he
    exact ⟨_, _, _, _, _, _, rfl⟩

/-- ActLOWER's node: an activated reserved loan whose future type changes. -/
theorem Value.SameFold.arlFuture (α : Option Lifetime) (τ_p τ_c : BC.Ty)
    (β : Option Lifetime) (τ_f τ'_f : BC.Ty) (w : Value) :
    (Value.activatedResLoan α τ_p τ_c β τ_f w).SameFold
      (.activatedResLoan α τ_p τ_c β τ'_f w) where
  child e := by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl
  visible e _ h := by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => exact h
  upToFolded e _ h := by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => exact h
  revealable e _ h := by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => exact h
  foldNew _ _ _ _ _ _ _ _ h := by cases h
  foldOld _ _ _ _ _ _ _ _ h := by cases h

/-- ActLOWER-B's node (round m512A): an activated reserved borrow whose stored types change. -/
theorem Value.SameFold.arbStored_m512A (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime)
    (τ_f τ'_p τ'_f : BC.Ty) (w : Value) :
    (Value.activatedResBorrow α τ_p β τ_f w).SameFold (.activatedResBorrow α τ'_p β τ'_f w) where
  child e := by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl
  visible e _ h := by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => exact h
  upToFolded e _ h := by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => exact h
  revealable e _ h := by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => exact h
  foldNew _ _ _ _ _ _ _ _ h := by cases h
  foldOld _ _ _ _ _ _ _ _ h := by cases h

/-- P-DEMOTE's node: a reserved loan with a current demoted; no path enters the demoted node
    but by its child. -/
theorem Value.SameFold.demote (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p : BC.Ty) (v_c : Value) (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime)
    (τ_f : BC.Ty) (τs : List BC.Ty) :
    (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).SameFold
      (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs) where
  child e := by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl
  visible e _ h := by cases e with | _ => simp [Value.visibleChildAt] at h
  upToFolded e _ h := by cases e with | _ => simp [Value.upToFoldedChildAt] at h
  revealable e _ h := by
    cases e with | _ => simp [Value.revealableChildAt, Value.upToFoldedChildAt] at h
  foldNew _ _ _ _ _ _ _ _ h := by cases h
  foldOld _ _ _ _ _ _ _ _ h := by cases h

/-- ActHIDE's node (round m356B): a shared loan whose visibility flag is cleared (every child
    function ignores the flag). -/
theorem Value.SameFold.hide_m356B (ℓ : LoanId) (γ : Option Lifetime) (w : Value) :
    (Value.shrLoan true ℓ γ w).SameFold (.shrLoan false ℓ γ w) where
  child e := by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl
  visible e _ h := by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => exact h
  upToFolded e _ h := by
    cases e with | deref | loan | bot | var | cycle | field | ifThenElse => exact h
  revealable e _ h := by
    cases e with | deref | loan | bot | var | cycle | field | ifThenElse => exact h
  foldNew _ _ _ _ _ _ _ _ h := by cases h
  foldOld _ _ _ _ _ _ _ _ h := by cases h

theorem Value.SameFold.read {old new : Value} (h : old.SameFold new) {e : PathElem}
    {S : PathElems} {x : Value} : Read new (e :: S) x ↔ Read old (e :: S) x := by
  rw [Read.cons_iff, Read.cons_iff, h.child e]

theorem Value.SameFold.visibleAlong {old new : Value} (h : old.SameFold new) {e : PathElem}
    {S : PathElems} (hv : new.VisibleAlong (e :: S)) : old.VisibleAlong (e :: S) := by
  obtain ⟨c, hc, hcs⟩ := Value.visibleAlong_cons.mp hv
  exact Value.visibleAlong_cons.mpr ⟨c, h.visible e c hc, hcs⟩

theorem Value.SameFold.visibleAlongUpToFolded {old new : Value} (h : old.SameFold new)
    {e : PathElem} {S : PathElems} (hv : new.VisibleAlongUpToFolded (e :: S)) :
    old.VisibleAlongUpToFolded (e :: S) := by
  obtain ⟨c, hc, hcs⟩ := Value.visibleAlongUpToFolded_cons.mp hv
  exact Value.visibleAlongUpToFolded_cons.mpr ⟨c, h.upToFolded e c hc, hcs⟩

theorem Value.SameFold.revealableAlong {old new : Value} (h : old.SameFold new)
    {e : PathElem} {S : PathElems} (hv : new.RevealableAlong (e :: S)) :
    old.RevealableAlong (e :: S) := by
  obtain ⟨c, hc, hcs⟩ := Value.revealableAlong_cons.mp hv
  exact Value.revealableAlong_cons.mpr ⟨c, h.revealable e c hc, hcs⟩

private theorem Path.ne_append_cons' (π : Path) (e : PathElem) (S : PathElems) :
    π ≠ π ++ (e :: S) := by
  intro h
  have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs h
  simp at h'

/-- The folded ancestors hiding a lifetime of a position below a node written with the same
    fold data are those of the source. -/
theorem EnvWrite.insideFoldedHiding_below_sameFold {Ω Ω' : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω') (hs : old.SameFold new)
    (e : PathElem) (S : PathElems) {α₀ : Lifetime} :
    Ω'.InsideFoldedHiding (π ++ (e :: S)) α₀ ↔ Ω.InsideFoldedHiding (π ++ (e :: S)) α₀ := by
  have hr' : EnvRead Ω' π new := hw.read_written
  have hself := hw.insideFoldedHiding_iff π (Path.ne_append_cons' π) (α₀ := α₀)
  constructor
  · intro h
    rcases h.append_cases hr' with h | ⟨a, e', S', r, hT, hra, hf⟩
    · exact (hself.mp h).append _
    · cases a with
      | nil =>
          obtain ⟨T, n, αs, τs, υs, ηs, ζ, φ, rfl, hη⟩ := hf
          have hn := Read.det hra (.base rfl rfl)
          obtain ⟨T', n', αs', τs', ζ', φ', ho⟩ := hs.foldNew _ _ _ _ _ _ _ _ hn.symm
          rw [hT]
          exact Env.InsideFoldedHiding.of_read hr (.base rfl rfl)
            ⟨T', n', αs', τs', υs, ηs, ζ', φ', ho, hη⟩
      | cons a₀ a' =>
          rw [hT]
          exact Env.InsideFoldedHiding.of_read hr (hs.read.mp hra) hf
  · intro h
    rcases h.append_cases hr with h | ⟨a, e', S', r, hT, hra, hf⟩
    · exact (hself.mpr h).append _
    · cases a with
      | nil =>
          obtain ⟨T, n, αs, τs, υs, ηs, ζ, φ, rfl, hη⟩ := hf
          have hn := Read.det hra (.base rfl rfl)
          obtain ⟨T', n', αs', τs', ζ', φ', ho⟩ := hs.foldOld _ _ _ _ _ _ _ _ hn.symm
          rw [hT]
          exact Env.InsideFoldedHiding.of_read hr' (.base rfl rfl)
            ⟨T', n', αs', τs', υs, ηs, ζ', φ', ho, hη⟩
      | cons a₀ a' =>
          rw [hT]
          exact Env.InsideFoldedHiding.of_read hr' (hs.read.mpr hra) hf

/-- A position below a node written with the same fold data, inside a folded value not hiding a
    lifetime in the target, is so in the source. -/
theorem EnvWrite.insideFoldedNotHiding_below_sameFold {Ω Ω' : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω') (hs : old.SameFold new)
    (e : PathElem) (S : PathElems) {α₀ : Lifetime}
    (h : Ω'.InsideFoldedNotHiding (π ++ (e :: S)) α₀) :
    Ω.InsideFoldedNotHiding (π ++ (e :: S)) α₀ := by
  have hr' : EnvRead Ω' π new := hw.read_written
  obtain ⟨⟨fp, Q⟩, k, S₀, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ, hvf, hrf, hη, hυ, hvυ⟩ := h
  obtain ⟨πp, πP⟩ := π
  change fp = πp at hpos
  subst hpos
  change πP ++ e :: S = Q ++ PathElem.field k :: S₀ at hQ
  have hself : Q = πP → Ω.InsideFoldedNotHiding ((⟨fp, πP⟩ : Path) ++ (e :: S)) α₀ := by
    intro hQπ
    subst hQπ
    have hn : new = .adt T n false αs τs υs ηs ζ φ := EnvRead.det hr' hrf
    obtain ⟨T', n', αs', τs', ζ', φ', ho⟩ := hs.foldNew _ _ _ _ _ _ _ _ hn
    subst ho
    have hvsrc : Ω.VisiblePathUpToFolded ⟨fp, Q⟩ :=
      (hw.visiblePathUpToFolded_iff (⟨fp, Q⟩ : Path)
        (Path.ne_append_cons' (⟨fp, Q⟩ : Path))).mp hvf
    exact ⟨⟨fp, Q⟩, k, S₀, T', n', αs', τs', υs, ηs, ζ', φ', υ, rfl, hQ, hvsrc, hr, hη, hυ,
      hvυ⟩
  rcases List.append_eq_append_iff.mp hQ with ⟨a', hQa, hrest⟩ | ⟨c', hπc, hrest⟩
  · cases a' with
    | nil => exact hself (by simpa using hQa)
    | cons a₀ a'' =>
        simp only [List.cons_append, List.cons.injEq] at hrest
        obtain ⟨rfl, rfl⟩ := hrest
        subst hQa
        obtain ⟨v₁, hv₁, hrv⟩ := EnvRead.split hrf
        obtain rfl := EnvRead.det hv₁ hr'
        have hrsrc : EnvRead Ω ⟨fp, πP ++ e :: a''⟩ (.adt T n false αs τs υs ηs ζ φ) :=
          EnvRead.append hr (hs.read.mp hrv)
        have hvsrc : Ω.VisiblePathUpToFolded ⟨fp, πP ++ e :: a''⟩ := by
          have h₁ := (hw.visiblePathUpToFolded_append (e :: a'')).mp hvf
          exact (hr.visiblePathUpToFolded_append (e :: a'')).mpr
            ⟨h₁.1, hs.visibleAlongUpToFolded h₁.2⟩
        exact ⟨⟨fp, πP ++ e :: a''⟩, k, S₀, T, n, αs, τs, υs, ηs, ζ, φ, υ, rfl,
          by simp, hvsrc, hrsrc, hη, hυ, hvυ⟩
  · cases c' with
    | nil => exact hself (by simpa using hπc.symm)
    | cons c₀ c'' =>
        simp only [List.cons_append, List.cons.injEq] at hrest
        obtain ⟨rfl, rfl⟩ := hrest
        subst hπc
        rcases EnvWrite.read_cases hw hrf with ⟨hdisj, -⟩ | ⟨R, hR, -⟩ | ⟨R, hR, -, old_f, hold_f, hW⟩
        · exact absurd ⟨rfl, PathElem.field k :: c'', rfl⟩ hdisj.2
        · have h' : Q = Q ++ PathElem.field k :: c'' ++ R := congrArg Path.projs hR
          simp at h'
        · have hR' : R = PathElem.field k :: c'' := by
            have h' : Q ++ PathElem.field k :: c'' = Q ++ R := congrArg Path.projs hR
            simpa using h'.symm
          subst hR'
          cases hW with
          | base hP => cases hP
          | @fieldAdt v v_n out υ_f υ' T' n' cons' αs' τs' υs' ηs' ζ' φ' f projs Pi hv hf hP hout
              hwυ =>
              subst hv
              simp only [List.cons.injEq, PathElem.field.injEq] at hP
              obtain ⟨rfl, rfl⟩ := hP
              simp only [Value.adt.injEq] at hout
              obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hout
              rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hf).1] at hυ
              cases hυ
              obtain ⟨vr, hvr, hrvr⟩ := EnvRead.split (π₁ := PathElem.field k :: c'') hr
              obtain rfl := EnvRead.det hvr hold_f
              have hrold : Read υ_f c'' old := by
                obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hrvr
                simp only [Value.childAt] at hc
                rw [hf] at hc
                cases hc
                exact hcr
              have hvis : υ_f.VisibleAlong (c'' ++ e :: S) := by
                have h₁ := (hwυ.readback.visibleAlong_append (e :: S)).mp hvυ
                exact (hrold.visibleAlong_append (e :: S)).mpr
                  ⟨(hwυ.visibleAlong_iff c'' (fun e' S' h => by simp at h)).mp h₁.1,
                    hs.visibleAlong h₁.2⟩
              exact ⟨⟨fp, Q⟩, k, c'' ++ e :: S, T, n, αs, τs, υs', ηs, ζ, φ, υ_f, rfl,
                by simp, (hw.visiblePathUpToFolded_iff ⟨fp, Q⟩ (fun e' S' h => by
                  have h' : Q = Q ++ PathElem.field k :: c'' ++ e' :: S' :=
                    congrArg Path.projs h
                  simp at h')).mp hvf, hold_f, hη, hf, hvis⟩
          | _ => simp_all

/-- A position below a node written with the same fold data, revealable in the target, is
    revealable in the source. -/
theorem EnvWrite.revealablePath_below_sameFold {Ω Ω' : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω') (hs : old.SameFold new)
    (e : PathElem) (S : PathElems) (h : Ω'.RevealablePath (π ++ (e :: S))) :
    Ω.RevealablePath (π ++ (e :: S)) := by
  obtain ⟨b, r, out, hb, hb', hW⟩ := hw.binding_cases
  obtain ⟨x, v', hv', hrv⟩ := h
  change Ω'.bindings[π.pos]? = _ at hv'
  rw [hb'] at hv'
  simp only [Option.some.injEq, Prod.mk.injEq] at hv'
  obtain ⟨rfl, rfl⟩ := hv'
  have hrr : Read r π.projs old := by
    cases hr with
    | base hl hrd =>
        unfold Env.lookup at hl
        rw [hb] at hl
        cases hl
        exact hrd
  change out.RevealableAlong (π.projs ++ e :: S) at hrv
  obtain ⟨h₁, h₂⟩ := (hW.readback.revealableAlong_append (e :: S)).mp hrv
  have h₁' : r.RevealableAlong π.projs :=
    (hW.revealableAlong_iff π.projs (fun e' S' h' => by simp at h')).mp h₁
  exact ⟨x, r, hb, (hrr.revealableAlong_append (e :: S)).mpr ⟨h₁', hs.revealableAlong h₂⟩⟩

/-- A write at depth below a folded value, seen from the binding: the node `c` at
    `Q ++ .field k :: P` is replaced by `nv`. -/
theorem EnvWrite.cascadeAt_insert {E E' : Env} {p : Nat} {Q P : PathElems} {c f' nv : Value}
    {k : Nat} {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hk : k < vs.length) (hr : EnvRead E ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite E ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) E')
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P nv f') :
    EnvRead E ⟨p, Q ++ .field k :: P⟩ c ∧ EnvWrite E ⟨p, Q ++ .field k :: P⟩ nv E' := by
  have hkc : Read (.adt T n false h τs vs ηs ζ φ) (.field k :: P) c :=
    Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrc⟩
  refine ⟨EnvRead.append hr hkc, ?_⟩
  obtain ⟨hl, hwr, hE⟩ := hw
  obtain ⟨hl', hrK⟩ := hr
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  exact .base hl (Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwr)
    hE

/-- **What every position keeps from the target of a cascade back to its source**: the hidden
    lifetimes, the anchor pairs and the current frame; invisibility, the folded ancestors hiding a
    lifetime (forward), the folded ancestors not hiding one and revealability (backward). -/
structure Env.CascadePos (Ω Ω' : Env) : Prop where
  hidden : Ω'.hidden = Ω.hidden
  anchors : Ω'.anchors = Ω.anchors
  upEq : Ω'.upConstraints = Ω.upConstraints
  curLen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length
  invisible : ∀ q, ¬ Ω'.VisiblePath q → ¬ Ω.VisiblePath q
  hide : ∀ q β, Ω.InsideFoldedHiding q β → Ω'.InsideFoldedHiding q β
  notHide : ∀ q β, Ω'.InsideFoldedNotHiding q β → Ω.InsideFoldedNotHiding q β
  revealable : ∀ q, Ω'.RevealablePath q → Ω.RevealablePath q
  hideBack : ∀ q β, Ω'.InsideFoldedHiding q β → Ω.InsideFoldedHiding q β

theorem Env.CascadePos.refl (Ω : Env) : Env.CascadePos Ω Ω :=
  ⟨rfl, rfl, rfl, rfl, fun _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ h => h, fun _ _ h => h⟩

theorem Env.CascadePos.trans {Ω Ω' Ω'' : Env} (h : Env.CascadePos Ω Ω')
    (h' : Env.CascadePos Ω' Ω'') : Env.CascadePos Ω Ω'' :=
  ⟨h'.hidden.trans h.hidden, h'.anchors.trans h.anchors, h'.upEq.trans h.upEq,
    h'.curLen.trans h.curLen,
    fun q hn => h.invisible q (h'.invisible q hn), fun q β hi => h'.hide q β (h.hide q β hi),
    fun q β hi => h.notHide q β (h'.notHide q β hi),
    fun q hi => h.revealable q (h'.revealable q hi),
    fun q β hi => h.hideBack q β (h'.hideBack q β hi)⟩

/-- **A write of a node with the same fold data, below which nothing is visible**, keeps the
    positions (`Env.CascadePos`), given the hidden lifetimes and the anchor pairs. -/
theorem Env.CascadePos.ofWrite {Ω Ω' : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω') (hs : old.SameFold new)
    (hbelow : ∀ (e : PathElem) (S : PathElems), ¬ Ω.VisiblePath (π ++ (e :: S))) (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors) : Env.CascadePos Ω Ω' := by
  have hup : Ω'.upConstraints = Ω.upConstraints := by
    obtain ⟨-, -, hE⟩ := hw; rw [hE, Env.upConstraints_update]
  have hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
    obtain ⟨-, -, hE⟩ := hw
    rw [hE, Env.curFrame_bindings_length_update]
  refine ⟨hh, ha, hup, hlen, fun q => ?_, fun q β => ?_, fun q β => ?_, fun q => ?_, fun q β => ?_⟩
  · by_cases hb : ∃ (e : PathElem) (S : PathElems), q = π ++ (e :: S)
    · obtain ⟨e, S, rfl⟩ := hb
      exact fun _ => hbelow e S
    · exact fun hn hv => hn ((hw.visiblePath_iff q fun e S h => hb ⟨e, S, h⟩).mpr hv)
  · by_cases hb : ∃ (e : PathElem) (S : PathElems), q = π ++ (e :: S)
    · obtain ⟨e, S, rfl⟩ := hb
      exact (hw.insideFoldedHiding_below_sameFold hr hs e S).mpr
    · exact (hw.insideFoldedHiding_iff q fun e S h => hb ⟨e, S, h⟩).mpr
  · by_cases hb : ∃ (e : PathElem) (S : PathElems), q = π ++ (e :: S)
    · obtain ⟨e, S, rfl⟩ := hb
      exact hw.insideFoldedNotHiding_below_sameFold hr hs e S
    · exact (hw.insideFoldedNotHiding_iff q fun e S h => hb ⟨e, S, h⟩).mp
  · by_cases hb : ∃ (e : PathElem) (S : PathElems), q = π ++ (e :: S)
    · obtain ⟨e, S, rfl⟩ := hb
      exact hw.revealablePath_below_sameFold hr hs e S
    · exact (hw.revealablePath_iff q fun e S h => hb ⟨e, S, h⟩).mp
  · by_cases hb : ∃ (e : PathElem) (S : PathElems), q = π ++ (e :: S)
    · obtain ⟨e, S, rfl⟩ := hb
      exact (hw.insideFoldedHiding_below_sameFold hr hs e S).mp
    · exact (hw.insideFoldedHiding_iff q fun e S h => hb ⟨e, S, h⟩).mp

/-! ### Round m468A: the positions across NUNFOLD (`Env.NestedUnfoldStep_m468A`)

NUNFOLD is no `Value.SameFold` write (`foldOld` and `visible` fail: the unfolded node is entered by
`visibleChildAt`, the folded one is not). The positions are kept all the same
(`Env.CascadePos.ofUnfold_m468A`, `reports/bc3-wC-m467.md` cp. 1): the only fold that changes is
the unfolded one, which hides nothing (hidden list `[]`), its children and its up-to-folded and
revealable children are kept, and a witness of `InsideFoldedNotHiding` above it whose visible tail
enters the unfolded node is replaced, in the source, by the folded node itself. -/

/-- A read below a node rewritten with the same children. -/
theorem Read.cons_of_childAt_m468A {old new : Value} (hc : ∀ e, new.childAt e = old.childAt e)
    {e : PathElem} {S : PathElems} {x : Value} : Read new (e :: S) x ↔ Read old (e :: S) x := by
  rw [Read.cons_iff, Read.cons_iff, hc e]

/-- The up-to-folded children of an ADT value ignore whether it is folded. -/
theorem Value.upToFoldedChildAt_unfold_m468A {T : String} {n : Nat} {h : AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {φ : Bool} (e : PathElem) :
    (Value.adt T n true none τs vs [] none false).upToFoldedChildAt e =
      (Value.adt T n false (some h) τs vs [] none φ).upToFoldedChildAt e := by
  cases e with
  | deref | loan | bot | var | cycle | field | ifThenElse => rfl

/-- The revealable children of an ADT value ignore whether it is folded. -/
theorem Value.revealableChildAt_unfold_m468A {T : String} {n : Nat} {h : AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {φ : Bool} (e : PathElem) :
    (Value.adt T n true none τs vs [] none false).revealableChildAt e =
      (Value.adt T n false (some h) τs vs [] none φ).revealableChildAt e := by
  cases e with
  | deref | loan | bot | var | cycle | field | ifThenElse => rfl

/-- The folded ancestors hiding a lifetime of a position strictly below an unfolded node are those
    of the source (the folded node hides nothing, the unfolded one is no fold). -/
theorem EnvWrite.insideFoldedHiding_below_unfold_m468A {Ω Ω' : Env} {π : Path} {T : String}
    {n : Nat} {hd : AdtHeader} {τs : List BC.Ty} {vs : List Value} {φ : Bool}
    (hr : EnvRead Ω π (.adt T n false (some hd) τs vs [] none φ))
    (hw : EnvWrite Ω π (.adt T n true none τs vs [] none false) Ω')
    (e : PathElem) (S : PathElems) {α₀ : Lifetime} :
    Ω'.InsideFoldedHiding (π ++ (e :: S)) α₀ ↔ Ω.InsideFoldedHiding (π ++ (e :: S)) α₀ := by
  have hr' := hw.read_written
  have hc : ∀ e', (Value.adt T n true none τs vs [] none false).childAt e' =
      (Value.adt T n false (some hd) τs vs [] none φ).childAt e' :=
    fun e' => Value.childAt_adt_any_m468A e'
  have hself := hw.insideFoldedHiding_iff π (Path.ne_append_cons' π) (α₀ := α₀)
  constructor
  · intro h
    rcases h.append_cases hr' with h | ⟨a, e', S', r, hT, hra, hf⟩
    · exact (hself.mp h).append _
    · cases a with
      | nil =>
          obtain ⟨T', n', αs', τs', υs', ηs', ζ', φ', rfl, -⟩ := hf
          have hn := Read.det hra (.base rfl rfl)
          simp only [Value.adt.injEq] at hn
          exact absurd hn.2.2.1 (by simp)
      | cons a₀ a' =>
          rw [hT]
          exact Env.InsideFoldedHiding.of_read hr ((Read.cons_of_childAt_m468A hc).mp hra) hf
  · intro h
    rcases h.append_cases hr with h | ⟨a, e', S', r, hT, hra, hf⟩
    · exact (hself.mpr h).append _
    · cases a with
      | nil =>
          obtain ⟨T', n', αs', τs', υs', ηs', ζ', φ', rfl, hη⟩ := hf
          have hn := Read.det hra (.base rfl rfl)
          simp only [Value.adt.injEq] at hn
          obtain ⟨-, -, -, -, -, -, rfl, -, -⟩ := hn
          simp at hη
      | cons a₀ a' =>
          rw [hT]
          exact Env.InsideFoldedHiding.of_read hr' ((Read.cons_of_childAt_m468A hc).mpr hra) hf

/-- A position strictly below an unfolded node, inside a folded value not hiding a lifetime in
    the target, is so in the source: a witness at or below the node is one of the source (same
    children, same up-to-folded children); a witness above it whose visible tail enters the
    unfolded node is replaced by the folded node itself, which hides nothing. -/
theorem EnvWrite.insideFoldedNotHiding_below_unfold_m468A {Ω Ω' : Env} {π : Path} {T : String}
    {n : Nat} {hd : AdtHeader} {τs : List BC.Ty} {vs : List Value} {φ : Bool}
    (hr : EnvRead Ω π (.adt T n false (some hd) τs vs [] none φ))
    (hw : EnvWrite Ω π (.adt T n true none τs vs [] none false) Ω')
    (e : PathElem) (S : PathElems) {α₀ : Lifetime}
    (h : Ω'.InsideFoldedNotHiding (π ++ (e :: S)) α₀) :
    Ω.InsideFoldedNotHiding (π ++ (e :: S)) α₀ := by
  have hr' := hw.read_written
  have hc : ∀ e', (Value.adt T n true none τs vs [] none false).childAt e' =
      (Value.adt T n false (some hd) τs vs [] none φ).childAt e' :=
    fun e' => Value.childAt_adt_any_m468A e'
  obtain ⟨⟨fp, Q⟩, k, S₀, T', n', αs, τs', υs, ηs, ζ, φ', υ, hpos, hQ, hvf, hrf, hη, hυ, hvυ⟩ := h
  obtain ⟨πp, πP⟩ := π
  change fp = πp at hpos
  subst hpos
  change πP ++ e :: S = Q ++ PathElem.field k :: S₀ at hQ
  have hself : Q ≠ πP := by
    intro hQπ
    subst hQπ
    have hn := EnvRead.det hr' hrf
    simp only [Value.adt.injEq] at hn
    exact absurd hn.2.2.1 (by simp)
  rcases List.append_eq_append_iff.mp hQ with ⟨a', hQa, hrest⟩ | ⟨c', hπc, hrest⟩
  · cases a' with
    | nil => exact absurd (by simpa using hQa) hself
    | cons a₀ a'' =>
        simp only [List.cons_append, List.cons.injEq] at hrest
        obtain ⟨rfl, rfl⟩ := hrest
        subst hQa
        obtain ⟨v₁, hv₁, hrv⟩ := EnvRead.split hrf
        obtain rfl := EnvRead.det hv₁ hr'
        have hrsrc : EnvRead Ω ⟨fp, πP ++ e :: a''⟩ (.adt T' n' false αs τs' υs ηs ζ φ') :=
          EnvRead.append hr ((Read.cons_of_childAt_m468A hc).mp hrv)
        have hvsrc : Ω.VisiblePathUpToFolded ⟨fp, πP ++ e :: a''⟩ := by
          have h₁ := (hw.visiblePathUpToFolded_append (e :: a'')).mp hvf
          refine (hr.visiblePathUpToFolded_append (e :: a'')).mpr ⟨h₁.1, ?_⟩
          obtain ⟨c, hce, hcs⟩ := Value.visibleAlongUpToFolded_cons.mp h₁.2
          exact Value.visibleAlongUpToFolded_cons.mpr
            ⟨c, (Value.upToFoldedChildAt_unfold_m468A e).symm.trans hce, hcs⟩
        exact ⟨⟨fp, πP ++ e :: a''⟩, k, S₀, T', n', αs, τs', υs, ηs, ζ, φ', υ, rfl,
          by simp, hvsrc, hrsrc, hη, hυ, hvυ⟩
  · cases c' with
    | nil => exact absurd (by simpa using hπc.symm) hself
    | cons c₀ c'' =>
        simp only [List.cons_append, List.cons.injEq] at hrest
        obtain ⟨rfl, rfl⟩ := hrest
        subst hπc
        -- the witness above: its visible tail enters the unfolded node
        have hrn : EnvRead Ω' ⟨fp, Q ++ PathElem.field k :: c''⟩
            (.adt T n true none τs vs [] none false) := hr'
        obtain ⟨v₁, hv₁, hrv⟩ := EnvRead.split hrn
        obtain rfl := EnvRead.det hv₁ hrf
        obtain ⟨c, hce, hcr⟩ := Read.cons_iff.mp hrv
        simp only [Value.childAt] at hce
        rw [hυ] at hce
        cases hce
        obtain ⟨hvc'', hvn⟩ := (hcr.visibleAlong_append (e :: S)).mp hvυ
        obtain ⟨d, hdv, hds⟩ := Value.visibleAlong_cons.mp hvn
        have hπv' : Ω'.VisiblePathUpToFolded ⟨fp, Q ++ PathElem.field k :: c''⟩ := by
          refine (hrf.visiblePathUpToFolded_append (PathElem.field k :: c'')).mpr ⟨hvf, ?_⟩
          exact Value.visibleAlongUpToFolded_cons.mpr ⟨υ, by simpa [Value.upToFoldedChildAt] using hυ,
            hvc''.upToFolded⟩
        have hπv : Ω.VisiblePathUpToFolded ⟨fp, Q ++ PathElem.field k :: c''⟩ :=
          (hw.visiblePathUpToFolded_iff _ (Path.ne_append_cons' _)).mp hπv'
        cases e with
        | field j =>
            simp only [Value.visibleChildAt] at hdv
            exact ⟨⟨fp, Q ++ PathElem.field k :: c''⟩, j, S, T, n, some hd, τs, vs, [], none, φ, d,
              rfl, rfl, hπv, hr, by simp, hdv, hds⟩
        | deref | loan | bot | var | cycle | ifThenElse => simp [Value.visibleChildAt] at hdv

/-- A position strictly below an unfolded node, revealable in the target, is revealable in the
    source (the revealable children ignore whether the node is folded). -/
theorem EnvWrite.revealablePath_below_unfold_m468A {Ω Ω' : Env} {π : Path} {T : String}
    {n : Nat} {hd : AdtHeader} {τs : List BC.Ty} {vs : List Value} {φ : Bool}
    (hr : EnvRead Ω π (.adt T n false (some hd) τs vs [] none φ))
    (hw : EnvWrite Ω π (.adt T n true none τs vs [] none false) Ω')
    (e : PathElem) (S : PathElems) (h : Ω'.RevealablePath (π ++ (e :: S))) :
    Ω.RevealablePath (π ++ (e :: S)) := by
  obtain ⟨b, r, out, hb, hb', hW⟩ := hw.binding_cases
  obtain ⟨x, v', hv', hrv⟩ := h
  change Ω'.bindings[π.pos]? = _ at hv'
  rw [hb'] at hv'
  simp only [Option.some.injEq, Prod.mk.injEq] at hv'
  obtain ⟨rfl, rfl⟩ := hv'
  have hrr : Read r π.projs (.adt T n false (some hd) τs vs [] none φ) := by
    cases hr with
    | base hl hrd =>
        unfold Env.lookup at hl
        rw [hb] at hl
        cases hl
        exact hrd
  change out.RevealableAlong (π.projs ++ e :: S) at hrv
  obtain ⟨h₁, h₂⟩ := (hW.readback.revealableAlong_append (e :: S)).mp hrv
  have h₁' : r.RevealableAlong π.projs :=
    (hW.revealableAlong_iff π.projs (fun e' S' h' => by simp at h')).mp h₁
  obtain ⟨c, hce, hcs⟩ := Value.revealableAlong_cons.mp h₂
  exact ⟨x, r, hb, (hrr.revealableAlong_append (e :: S)).mpr ⟨h₁', Value.revealableAlong_cons.mpr
    ⟨c, (Value.revealableChildAt_unfold_m468A e).symm.trans hce, hcs⟩⟩⟩

/-- **NUNFOLD keeps the positions** (`Env.CascadePos`, round m468A): the twin of
    `Env.CascadePos.ofWrite` for the unfolding in place of a folded node with an empty hidden list
    and no anchor, below which nothing is visible. -/
theorem Env.CascadePos.ofUnfold_m468A {Ω Ω' : Env} {π : Path} {T : String} {n : Nat}
    {hd : AdtHeader} {τs : List BC.Ty} {vs : List Value} {φ : Bool}
    (hr : EnvRead Ω π (.adt T n false (some hd) τs vs [] none φ))
    (hw : EnvWrite Ω π (.adt T n true none τs vs [] none false) Ω')
    (hbelow : ∀ (e : PathElem) (S : PathElems), ¬ Ω.VisiblePath (π ++ (e :: S)))
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors) : Env.CascadePos Ω Ω' := by
  have hup : Ω'.upConstraints = Ω.upConstraints := by
    obtain ⟨-, -, hE⟩ := hw; rw [hE, Env.upConstraints_update]
  have hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
    obtain ⟨-, -, hE⟩ := hw
    rw [hE, Env.curFrame_bindings_length_update]
  refine ⟨hh, ha, hup, hlen, fun q => ?_, fun q β => ?_, fun q β => ?_, fun q => ?_, fun q β => ?_⟩
  · by_cases hb : ∃ (e : PathElem) (S : PathElems), q = π ++ (e :: S)
    · obtain ⟨e, S, rfl⟩ := hb
      exact fun _ => hbelow e S
    · exact fun hn hv => hn ((hw.visiblePath_iff q fun e S h => hb ⟨e, S, h⟩).mpr hv)
  · by_cases hb : ∃ (e : PathElem) (S : PathElems), q = π ++ (e :: S)
    · obtain ⟨e, S, rfl⟩ := hb
      exact (hw.insideFoldedHiding_below_unfold_m468A hr e S).mpr
    · exact (hw.insideFoldedHiding_iff q fun e S h => hb ⟨e, S, h⟩).mpr
  · by_cases hb : ∃ (e : PathElem) (S : PathElems), q = π ++ (e :: S)
    · obtain ⟨e, S, rfl⟩ := hb
      exact hw.insideFoldedNotHiding_below_unfold_m468A hr e S
    · exact (hw.insideFoldedNotHiding_iff q fun e S h => hb ⟨e, S, h⟩).mp
  · by_cases hb : ∃ (e : PathElem) (S : PathElems), q = π ++ (e :: S)
    · obtain ⟨e, S, rfl⟩ := hb
      exact hw.revealablePath_below_unfold_m468A hr e S
    · exact (hw.revealablePath_iff q fun e S h => hb ⟨e, S, h⟩).mp
  · by_cases hb : ∃ (e : PathElem) (S : PathElems), q = π ++ (e :: S)
    · obtain ⟨e, S, rfl⟩ := hb
      exact (hw.insideFoldedHiding_below_unfold_m468A hr e S).mp
    · exact (hw.insideFoldedHiding_iff q fun e S h => hb ⟨e, S, h⟩).mp

/-! ### Round m475B: the positions across ActMAT (`Env.ActMatStep_m475B`)

ActMAT inserts a visible shared loan above the whole content of an activated reserved LOAN `u`:
every position strictly below the written one moves one `loan` down. The positions are kept all
the same (`Env.CascadePos.ofMat_m475B`): strictly below `u` nothing is visible, visible up to folded
values or revealable (an activated reserved loan has no such child), and the content holds no
folded value hiding a lifetime (`Value.MatInert_m475B`), so a folded ancestor hiding a lifetime of
a position strictly below the write is strictly above it, at the same position in both. -/

/-- Strictly below an activated reserved loan nothing is visible, visible up to folded values or
    revealable. -/
theorem Env.below_arl_m475B {E : Env} {i : Nat} {Q T : PathElems} {a : Option Lifetime}
    {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {w : Value}
    (hr : EnvRead E ⟨i, Q⟩ (.activatedResLoan a τ_p₁ τ_c₁ β τ_f w)) :
    ¬ E.VisiblePath ⟨i, Q ++ .loan :: T⟩ ∧ ¬ E.VisiblePathUpToFolded ⟨i, Q ++ .loan :: T⟩ ∧
      ¬ E.RevealablePath ⟨i, Q ++ .loan :: T⟩ := by
  obtain ⟨hl, hrd⟩ := hr
  have hroot : ∀ {x : String} {v : Value}, E.bindings[i]? = some (BC.Binder.named x, v) →
      Read v Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f w) := by
    intro x v hv
    have hl' : E.lookup i = some v := by simp [Env.lookup, hv]
    change E.lookup i = some _ at hl
    obtain rfl := Option.some.inj (hl'.symm.trans hl)
    exact hrd
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, v, hv, hva⟩
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp
      (Value.visibleAlong_append_read hva (hroot hv))
    simp [Value.visibleChildAt] at hd
  · rintro ⟨x, v, hv, hva⟩
    obtain ⟨d, hd, -⟩ := Value.visibleAlongUpToFolded_cons.mp
      ((Read.visibleAlongUpToFolded_append (hroot hv) _).mp hva).2
    simp [Value.upToFoldedChildAt] at hd
  · rintro ⟨x, v, hv, hrv⟩
    obtain ⟨d, hd⟩ := Value.RevealableAlong.child_of_read (P₂ := T) hrv (hroot hv)
    simp [Value.revealableChildAt, Value.upToFoldedChildAt] at hd

/-- **ActMAT keeps the positions** (`Env.CascadePos`). -/
theorem Env.CascadePos.ofMat_m475B {Ω Ω' : Env} {i : Nat} {Q : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {c : Value}
    {ℓ : LoanId} {ρ : Option Lifetime}
    (hrK : EnvRead Ω ⟨i, Q⟩ (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c))
    (hrK' : EnvRead Ω' ⟨i, Q⟩ (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.shrLoan true ℓ ρ c)))
    (hr : EnvRead Ω ⟨i, Q ++ [.loan]⟩ c)
    (hw : EnvWrite Ω ⟨i, Q ++ [.loan]⟩ (.shrLoan true ℓ ρ c) Ω')
    (hin : c.MatInert_m475B) (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors) :
    Env.CascadePos Ω Ω' := by
  have hup : Ω'.upConstraints = Ω.upConstraints := by
    obtain ⟨-, -, hE⟩ := hw; rw [hE, Env.upConstraints_update]
  have hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
    obtain ⟨-, -, hE⟩ := hw
    rw [hE, Env.curFrame_bindings_length_update]
  have hne : ∀ (e : PathElem) (S : PathElems),
      (⟨i, Q ++ [.loan]⟩ : Path) ≠ (⟨i, Q ++ [.loan]⟩ : Path) ++ (e :: S) := fun e S h => by
    have h' := congrArg (fun π : Path => π.projs.length) h
    simp at h'
  have hbelow : ∀ (e : PathElem) (S : PathElems),
      (⟨i, Q ++ [.loan]⟩ : Path) ++ (e :: S) = ⟨i, Q ++ .loan :: (e :: S)⟩ := fun e S => by
    change (⟨i, (Q ++ [.loan]) ++ e :: S⟩ : Path) = _
    simp
  -- a folded value hiding a lifetime read below the written position, in the source or target
  have hnoF : ∀ (A : PathElems) (r : Value), Read c A r →
      ∀ Tau n αs τs υs ηs ζ φ (β' : Lifetime), r = .adt Tau n false αs τs υs ηs ζ φ →
        β' ∈ ηs → False := fun A r hA Tau n αs τs υs ηs ζ φ β' hr' hβ => by
    have := (hin A r hA).2.2 Tau n false αs τs υs ηs ζ φ hr'
    subst this
    simp at hβ
  refine ⟨hh, ha, hup, hlen, fun q => ?_, fun q β' => ?_, fun q β' => ?_, fun q => ?_, fun q β' => ?_⟩
  · by_cases hb : ∃ (e : PathElem) (S : PathElems), q = (⟨i, Q ++ [.loan]⟩ : Path) ++ (e :: S)
    · obtain ⟨e, S, rfl⟩ := hb
      rw [hbelow]
      exact fun _ => (Env.below_arl_m475B hrK).1
    · exact fun hn hv => hn ((hw.visiblePath_iff q fun e S h => hb ⟨e, S, h⟩).mpr hv)
  · by_cases hb : ∃ (e : PathElem) (S : PathElems), q = (⟨i, Q ++ [.loan]⟩ : Path) ++ (e :: S)
    · obtain ⟨e, S, rfl⟩ := hb
      intro hi
      rcases hi.append_cases hr with hi | ⟨A, e', S', r, -, hA, Tau, n, αs, τs, υs, ηs, ζ, φ, hr',
          hβ⟩
      · exact ((hw.insideFoldedHiding_iff _ hne).mpr hi).append _
      · exact (hnoF A r hA Tau n αs τs υs ηs ζ φ β' hr' hβ).elim
    · exact (hw.insideFoldedHiding_iff q fun e S h => hb ⟨e, S, h⟩).mpr
  · by_cases hb : ∃ (e : PathElem) (S : PathElems), q = (⟨i, Q ++ [.loan]⟩ : Path) ++ (e :: S)
    · obtain ⟨e, S, rfl⟩ := hb
      intro hi
      have hv := hi.visiblePathUpToFolded
      rw [hbelow] at hv
      exact ((Env.below_arl_m475B hrK').2.1 hv).elim
    · exact (hw.insideFoldedNotHiding_iff q fun e S h => hb ⟨e, S, h⟩).mp
  · by_cases hb : ∃ (e : PathElem) (S : PathElems), q = (⟨i, Q ++ [.loan]⟩ : Path) ++ (e :: S)
    · obtain ⟨e, S, rfl⟩ := hb
      intro hv
      rw [hbelow] at hv
      exact ((Env.below_arl_m475B hrK').2.2 hv).elim
    · exact (hw.revealablePath_iff q fun e S h => hb ⟨e, S, h⟩).mp
  · by_cases hb : ∃ (e : PathElem) (S : PathElems), q = (⟨i, Q ++ [.loan]⟩ : Path) ++ (e :: S)
    · obtain ⟨e, S, rfl⟩ := hb
      intro hi
      rcases hi.append_cases hw.read_written with hi | ⟨A, e', S', r, -, hA, Tau, n, αs, τs, υs,
          ηs, ζ, φ, hr', hβ⟩
      · exact ((hw.insideFoldedHiding_iff _ hne).mp hi).append _
      · cases A with
        | nil =>
            obtain rfl := Read.det hA (.base rfl rfl)
            cases hr'
        | cons e₁ A =>
            obtain ⟨d, hd, hdA⟩ := Read.cons_iff.mp hA
            cases e₁ with
            | loan =>
                simp only [Value.childAt, Option.some.injEq] at hd
                subst hd
                exact (hnoF A r hdA Tau n αs τs υs ηs ζ φ β' hr' hβ).elim
            | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd
    · exact (hw.insideFoldedHiding_iff q fun e S h => hb ⟨e, S, h⟩).mp

/-- **A step of the live cascade keeps the positions** (`Env.CascadePos`): its node is written
    below a folded value, where nothing is visible, with the same fold data. -/
theorem Env.ExitCascadeStep.pos {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitCascadeStep D Δ Γ Ω Ω') (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors) : Env.CascadePos Ω Ω' := by
  have key : ∀ {i : Nat} {x : String} {root out : Value} {Q P : PathElems} {T : String}
      {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
      {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
      {old new f' : Value}, Ω.bindings[i]? = some (.named x, root) →
      Read root Q (.adt T n false hd τs vs ηs ζ φ) →
      Write root Q (.adt T n false hd τs (vs.set k f') ηs ζ φ) out →
      Read vs[k] P old → Write vs[k] P new f' → old.SameFold new → Ω' = Ω.update i out →
      Env.CascadePos Ω Ω' := by
    intro i x root out Q P T n hd τs vs ηs ζ φ k hk old new f' hget hrK hwK hrc hwP hs hΩ
    subst hΩ
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    have hrE : EnvRead Ω ⟨i, Q⟩ (.adt T n false hd τs vs ηs ζ φ) := .base hl hrK
    have hwE : EnvWrite Ω ⟨i, Q⟩ (.adt T n false hd τs (vs.set k f') ηs ζ φ)
        (Ω.update i out) := .base hl hwK rfl
    obtain ⟨hrπ, hwπ⟩ := EnvWrite.cascadeAt_insert hk hrE hwE hrc hwP
    refine Env.CascadePos.ofWrite hrπ hwπ hs (fun e S hv => ?_) hh ha
    have h₀ := Call.Env.not_visiblePath_field hrE k (P ++ e :: S)
    apply h₀
    change Ω.VisiblePath ⟨i, (Q ++ .field k :: P) ++ e :: S⟩ at hv
    rw [List.append_assoc, List.cons_append] at hv
    exact hv
  obtain ⟨i, hL | hN | hA | hAL | hDm | hNR | hAD | hAH | hSA | hNU | hAM | hAU | hAR | hAB⟩ := h
  rotate_right 1
  · rcases hAB with hAB | hAB
    rotate_right 1
    · /- round m552A: ActLOWER-BA, below an activated node (nothing visible there) -/
      obtain ⟨x, root, out, Q, S, u, c, c', τ_s, a, β, τ_p, τ_f, τ'_p, τ'_f, c₁, hget, hrK, -, hs,
        -, -, -, -, hrAll, hwAll, -, -, -, rfl⟩ := hAB.pos
      have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
      refine Env.CascadePos.ofWrite (π := ⟨i, Q ++ .loan :: S⟩) (.base hl hrAll)
        (.base hl hwAll rfl) (Value.SameFold.arbStored_m512A _ _ _ _ _ _ _) (fun e S' hv => ?_) hh
        ha
      obtain ⟨x', root', hget', hva⟩ := hv
      change Ω.bindings[i]? = some (.named x', root') at hget'
      rw [hget] at hget'
      cases hget'
      change root.VisibleAlong ((Q ++ .loan :: S) ++ e :: S') at hva
      rw [List.append_assoc, List.cons_append] at hva
      obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hva hrK)
      rw [Value.actStored_visibleChildAt hs] at hd
      cases hd
    /- round m512A: ActLOWER-B (same children) -/
    obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, β, τ_p, τ_f, τ'_p, τ'_f,
        c, f', hget, -, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, hΩ⟩ := hAB
    exact key hk hget hrK hwK hrc hwP (Value.SameFold.arbStored_m512A _ _ _ _ _ _ _) hΩ
  rotate_right 1
  · /- round m483A: ActNRAISE, below an activated node (nothing visible there) -/
    obtain ⟨x, root, out, Q, S, u, c, c', τ_s, T, n, αs, αs', θ, τs, τs', vs, ηs, φ, hget, hrK, -,
      hs, -, -, -, -, hrAll, hwAll, -, -, -, rfl⟩ := hAR.pos
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    refine Env.CascadePos.ofWrite (π := ⟨i, Q ++ .loan :: S⟩) (.base hl hrAll)
      (.base hl hwAll rfl) (Value.SameFold.adtHeaderTy_m335A _ _ _ _ _ _ _ _ _ _ _)
      (fun e S' hv => ?_) hh ha
    obtain ⟨x', root', hget', hva⟩ := hv
    change Ω.bindings[i]? = some (.named x', root') at hget'
    rw [hget] at hget'
    cases hget'
    change root.VisibleAlong ((Q ++ .loan :: S) ++ e :: S') at hva
    rw [List.append_assoc, List.cons_append] at hva
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hva hrK)
    rw [Value.actStored_visibleChildAt hs] at hd
    cases hd
  rotate_right 2
  · obtain ⟨x, root, out, Q, u, c, τ_s, ℓ, ρ, hget, -, -, hrK, hwK, hs, hc, ⟨a, τ_p₁, τ_c₁, β, τ_f,
      rfl, -⟩, hin, hrAll, hwAll, -, rfl⟩ := hAM.pos_m475B
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    have hl' : (Ω.update i out).lookup i = some out := by
      simp only [Env.lookup]
      rw [Env.bindings_update Ω i out hget,
        List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1]
      rfl
    exact Env.CascadePos.ofMat_m475B (.base hl hrK) (.base hl' hwK.readback) (.base hl hrAll)
      (.base hl hwAll rfl) hin hh ha
  rotate_right 1
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, h₁, τs₁, vs₁, φ₁,
      T_d₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, rfl⟩ := hNU
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    have hrE : EnvRead Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) := .base hl hrK
    have hwE : EnvWrite Ω ⟨i, Q⟩ (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
        (Ω.update i out) := .base hl hwK rfl
    obtain ⟨hrπ, hwπ⟩ := EnvWrite.cascadeAt_insert hk hrE hwE hrc hwP
    refine Env.CascadePos.ofUnfold_m468A hrπ hwπ (fun e S hv => ?_) hh ha
    apply Call.Env.not_visiblePath_field hrE k (P ++ e :: S)
    change Ω.VisiblePath ⟨i, (Q ++ .field k :: P) ++ e :: S⟩ at hv
    rw [List.append_assoc, List.cons_append] at hv
    exact hv
  · /- round m477A: ActNUNFOLD, below an activated node (nothing visible there) -/
    obtain ⟨x, root, out, Q, S, u, c, c', τ_s, T, n, hd, τs, vs, φ, hget, hrK, -, hs, -, -, -, -,
      hrAll, hwAll, -, -, -, -, -, rfl⟩ := hAU.pos
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    refine Env.CascadePos.ofUnfold_m468A (π := ⟨i, Q ++ .loan :: S⟩) (.base hl hrAll)
      (.base hl hwAll rfl) (fun e S' hv => ?_) hh ha
    obtain ⟨x', root', hget', hva⟩ := hv
    change Ω.bindings[i]? = some (.named x', root') at hget'
    rw [hget] at hget'
    cases hget'
    change root.VisibleAlong ((Q ++ .loan :: S) ++ e :: S') at hva
    rw [List.append_assoc, List.cons_append] at hva
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hva hrK)
    rw [Value.actStored_visibleChildAt hs] at hd
    cases hd
  rotate_right 3
  · obtain ⟨x, root, out, Q, P, u, c, c', τ_s, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hget, hrK,
      -, hs, -, -, -, -, hrAll, hwAll, -, -, rfl⟩ := hAD.pos_m339A
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    refine Env.CascadePos.ofWrite (π := ⟨i, Q ++ .loan :: P⟩) (.base hl hrAll)
      (.base hl hwAll rfl) (Value.SameFold.demote _ _ _ _ _ _ _ _ _ _) (fun e S hv => ?_) hh ha
    obtain ⟨x', root', hget', hva⟩ := hv
    change Ω.bindings[i]? = some (.named x', root') at hget'
    rw [hget] at hget'
    cases hget'
    change root.VisibleAlong ((Q ++ .loan :: P) ++ e :: S) at hva
    rw [List.append_assoc, List.cons_append] at hva
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hva hrK)
    rw [Value.actStored_visibleChildAt hs] at hd
    cases hd
  · obtain ⟨x, root, out, Q, S, u, c, c', τ_s, ℓ, γ, w, hget, hrK, -, hs, -, -, -, -, hrAll,
      hwAll, -, rfl⟩ := hAH.pos
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    refine Env.CascadePos.ofWrite (π := ⟨i, Q ++ .loan :: S⟩) (.base hl hrAll)
      (.base hl hwAll rfl) (Value.SameFold.hide_m356B _ _ _) (fun e S' hv => ?_) hh ha
    obtain ⟨x', root', hget', hva⟩ := hv
    change Ω.bindings[i]? = some (.named x', root') at hget'
    rw [hget] at hget'
    cases hget'
    change root.VisibleAlong ((Q ++ .loan :: S) ++ e :: S') at hva
    rw [List.append_assoc, List.cons_append] at hva
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hva hrK)
    rw [Value.actStored_visibleChildAt hs] at hd
    cases hd
  · obtain ⟨x, root, out, Q, S, u, c, c', τ_s, a, τ_p, τ_c, β, τ_f, τ'_f, c₁, hget, hrK, -, hs, -, -,
      -, -, hrAll, hwAll, -, -, -, rfl⟩ := hSA.pos
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    refine Env.CascadePos.ofWrite (π := ⟨i, Q ++ .loan :: S⟩) (.base hl hrAll)
      (.base hl hwAll rfl) (Value.SameFold.arlFuture _ _ _ _ _ _ _) (fun e S' hv => ?_) hh ha
    obtain ⟨x', root', hget', hva⟩ := hv
    change Ω.bindings[i]? = some (.named x', root') at hget'
    rw [hget] at hget'
    cases hget'
    change root.VisibleAlong ((Q ++ .loan :: S) ++ e :: S') at hva
    rw [List.append_assoc, List.cons_append] at hva
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hva hrK)
    rw [Value.actStored_visibleChildAt hs] at hd
    cases hd
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
      vs₁, ηs₁, φ₁, T_d₁, hlen₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -,
      hΩ⟩ := hL
    exact key hk hget hrK hwK hrc hwP (Value.SameFold.adtHeader _ _ _ _ _ _ _ _ _ _) hΩ
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
      f', act, hget, -, hrK, hwK, -, -, -, hrc, hwP, -, -, -, hΩ⟩ := hN.toF
    exact key hk hget hrK hwK hrc hwP (Value.SameFold.mutBorrow _ _ _ _ _ _ _) hΩ
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, hget, -, hrK, hwK, hs,
      hc, -, -, hrc, hwP, -, -, -, -, rfl⟩ := hA
    obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    refine Env.CascadePos.ofWrite (π := ⟨i, Q ++ .loan :: P⟩) (.base hl hrAll)
      (.base hl hwAll rfl) (Value.SameFold.mutBorrow _ _ _ _ _ _ _) (fun e S hv => ?_) hh ha
    obtain ⟨x', root', hget', hva⟩ := hv
    change Ω.bindings[i]? = some (.named x', root') at hget'
    rw [hget] at hget'
    cases hget'
    change root.VisibleAlong ((Q ++ .loan :: P) ++ e :: S) at hva
    rw [List.append_assoc, List.cons_append] at hva
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hva hrK)
    rw [Value.actStored_visibleChildAt hs] at hd
    cases hd
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, τ_p, τ_c, β, τ_f, τ'_f,
      c, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -, -, hΩ⟩ := hAL
    exact key hk hget hrK hwK hrc hwP (Value.SameFold.arlFuture _ _ _ _ _ _ _) hΩ
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, β₀, α, β, τ_p, v_c,
      vis, τ_f, τs_f, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, hΩ⟩ := hDm.toF
    exact key hk hget hrK hwK hrc hwP (Value.SameFold.demote _ _ _ _ _ _ _ _ _ _) hΩ
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
      τs'₁, vs₁, ηs₁, φ₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -, -,
      hΩ⟩ := hNR
    exact key hk hget hrK hwK hrc hwP (Value.SameFold.adtHeaderTy_m335A _ _ _ _ _ _ _ _ _ _ _) hΩ

/-- The `frozen_kill_steps` clauses (v2, no held binding) at one mutable borrow: the main clause
    (`Env.FksMain`) and the outer-view clause (`Env.FksOuter`). -/
def Env.FksAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (q : Path)
    (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty) (w : Value) : Prop :=
  (¬ Ω.VisiblePath q → Env.FksSubject Γ Ω q α₀ →
      (¬ Ω.InsideFoldedHidingChain q α₀) →
      ((α = none ∨ Env.FksLivePremise 0 Ω q α₀) → HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p) ∧
        (α ≠ none → HasType D Δ ((Env.hctx Γ Ω).killOpt (some α₀)) ∅ w τ_p)) ∧
    ∀ a, α = some a → ¬ Ω.VisiblePath q → Ω.OutsideCurFrame q → α₀ ∉ Ω.hidden.toFinset →
      a ∉ Ω.hidden.toFinset →
      (a ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen) → HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p

/-- **The fresh kill-steps of a cascade**: the `frozen_kill_steps` clauses at every mutable borrow
    of the end `Ω₁` that is not kept from the start `Ω` (a borrow of `Ω` at the same position,
    with the same signature and the same BC view of its content). These are the borrows whose
    content's BC view the cascade moved: the spine borrows above a lowered or normed node, and
    the normed borrow itself. -/
def Env.FksFresh (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω₁ : Env) : Prop :=
  ∀ (q : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), EnvRead Ω₁ q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    (¬ ∃ w₀, EnvRead Ω q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) ∧ w.toBC = w₀.toBC) →
    Env.FksAt D Δ Γ Ω₁ q α₀ α τ_p w

private theorem Env.fksHasType_of_toBC' {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {v v₀ : Value} {τ : BC.Ty} (he : v.toBC = v₀.toBC) (ht : HasType D Δ Γ₀ ∅ v₀ τ) :
    HasType D Δ Γ₀ ∅ v τ := by
  unfold HasType at ht ⊢
  rw [he]
  exact ht

/-- What a kept position keeps from the target of a step back to its source: invisibility, the
    folded ancestors hiding a lifetime (forward), the folded ancestors not hiding one and
    revealability (backward). -/
def Env.PosKept (Ω Ω' : Env) (q : Path) : Prop :=
  (¬ Ω'.VisiblePath q → ¬ Ω.VisiblePath q) ∧
    (∀ β, Ω.InsideFoldedHiding q β → Ω'.InsideFoldedHiding q β) ∧
    (∀ β, Ω'.InsideFoldedNotHiding q β → Ω.InsideFoldedNotHiding q β) ∧
    (Ω'.RevealablePath q → Ω.RevealablePath q)

theorem Env.CascadePos.posKept {Ω Ω' : Env} (hp : Env.CascadePos Ω Ω') (q : Path) :
    Env.PosKept Ω Ω' q :=
  ⟨hp.invisible q, hp.hide q, hp.notHide q, hp.revealable q⟩

/-- **`frozen_kill_steps` (v2, hence v1) after a step keeping the hidden lifetimes, the anchor
    pairs and the current frame, with pins pending**: a borrow kept from the start (same position,
    signature and BC view of its content) inherits its clauses when its position is kept
    (`Env.PosKept`); the others are the fresh kill-steps (`Env.FksFresh`). -/
theorem Env.FrozenKillStepsHeld2.keptOn {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ : Env} (hf : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω) (hhid : Ω₁.hidden = Ω.hidden)
    (hanc : Ω₁.anchors = Ω.anchors)
    (hlen : Ω₁.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hpos : ∀ q ℓ α₀ α τ0 τp w w₀, EnvRead Ω₁ q (.mutBorrow ℓ α₀ α τ0 τp w) →
      EnvRead Ω q (.mutBorrow ℓ α₀ α τ0 τp w₀) → Env.PosKept Ω Ω₁ q)
    (hfr : Env.FksFresh D Δ Γ Ω Ω₁)
    (hU : Ω₁.upConstraints = Ω.upConstraints := by rfl) : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω₁ := by
  have hK : Env.hctx Γ Ω₁ = Env.hctx Γ Ω :=
    Env.hctx_congr (fun x => by rw [hhid]) (fun q => by rw [hanc]) hU
  have hP : Env.prot Γ Ω₁ = Env.prot Γ Ω := Env.prot_congr_perm rfl fun q => by rw [hanc]
  have hch : ∀ a, Env.chain Ω a = Env.chain Ω₁ a :=
    Env.chain_congr_perm (fun x => by rw [hhid]) fun q => by rw [hanc]
  have hout : ∀ q, Ω₁.OutsideCurFrame q → Ω.OutsideCurFrame q := fun q h => by
    unfold Env.OutsideCurFrame at h ⊢
    rw [← hlen]
    exact h
  have hM := hf.main
  have hO := hf.outer
  refine .of_parts (fun q ℓ α₀ α τ0 τp w hr hnv hc hx => ?_)
    (fun q ℓ α₀ a τ0 τp w ⟨hr, hnv, ho, hh, hha, hfz⟩ => ?_)
  · by_cases hk : ∃ w₀, EnvRead Ω q (.mutBorrow ℓ α₀ α τ0 τp w₀) ∧ w.toBC = w₀.toBC
    · obtain ⟨w₀, hr₀, he⟩ := hk
      obtain ⟨hpi, hph, hpn, hpr⟩ := hpos q ℓ α₀ α τ0 τp w w₀ hr hr₀
      have hc₀ : Env.FksSubject Γ Ω q α₀ := Env.wrapAt_subject hhid hP hlen rfl hc
      have hx₀ : ¬ Ω.InsideFoldedHidingChain q α₀ :=
        fun hi => hx (Env.InsideFoldedHidingChain.transport
          (fun η hη => (hch α₀) ▸ hη) (hph) hi)
      obtain ⟨h₁, h₂⟩ := hM q ℓ α₀ α τ0 τp w₀ hr₀ (hpi hnv) hc₀ hx₀
      rw [hK]
      refine ⟨fun hl => Env.fksHasType_of_toBC' he (h₁ (hl.imp_right fun hl' => ?_)),
        fun hα => Env.fksHasType_of_toBC' he (h₂ hα)⟩
      rcases hl' with hl' | hl' | ⟨hh, hl' | hl'⟩
      · exact .inl (hpn α₀ hl')
      · exact absurd hl' Env.not_insideFoldedNotHidingHeld_zero
      · exact .inr (.inr ⟨by rwa [hhid] at hh, .inl (hpr hl')⟩)
      · exact absurd hl' Env.not_revealablePathHeld_zero
    · exact (hfr q ℓ α₀ α τ0 τp w hr hk).1 hnv hc hx
  · by_cases hk : ∃ w₀, EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ0 τp w₀) ∧ w.toBC = w₀.toBC
    · obtain ⟨w₀, hr₀, he⟩ := hk
      obtain ⟨hpi, -, -, -⟩ := hpos q ℓ α₀ (some a) τ0 τp w w₀ hr hr₀
      rw [hK]
      exact Env.fksHasType_of_toBC' he (hO q ℓ α₀ a τ0 τp w₀
        ⟨hr₀, hpi hnv, hout q ho, by rwa [hhid] at hh, by rwa [hhid] at hha, hfz⟩)
    · exact (hfr q ℓ α₀ (some a) τ0 τp w hr hk).2 a rfl hnv ho hh hha hfz

/-- **`frozen_kill_steps` (v2, hence v1) at the end of a cascade, with pins pending**: a borrow
    kept from the start inherits its clauses from the start's `frozen_kill_steps`, the positions
    being kept (`Env.CascadePos`); the others are the fresh kill-steps (`Env.FksFresh`). No form
    of L7.2 is read. -/
theorem Env.FrozenKillStepsHeld2.cascade {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ : Env} (hf : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω) (hp : Env.CascadePos Ω Ω₁)
    (hfr : Env.FksFresh D Δ Γ Ω Ω₁) : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω₁ :=
  hf.keptOn hp.hidden hp.anchors hp.curLen (fun q _ _ _ _ _ _ _ _ _ => hp.posKept q) hfr hp.upEq

/-- **The kill-steps at a kept borrow are kept along a cascade**: the clauses at a mutable borrow
    of `Ω` give those at the borrow of `Ω'` at the same position with the same signature and the
    same BC view of its content, the positions being kept (`Env.CascadePos`). -/
theorem Env.FksAt.cascade {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hp : Env.CascadePos Ω Ω') {q : Path} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Ty} {w w₀ : Value} (he : w.toBC = w₀.toBC)
    (h : Env.FksAt D Δ Γ Ω q α₀ α τ_p w₀) : Env.FksAt D Δ Γ Ω' q α₀ α τ_p w := by
  have hK : Env.hctx Γ Ω' = Env.hctx Γ Ω :=
    Env.hctx_congr (fun x => by rw [hp.hidden]) (fun q => by rw [hp.anchors]) hp.upEq
  have hP : Env.prot Γ Ω' = Env.prot Γ Ω := Env.prot_congr_perm rfl fun q => by rw [hp.anchors]
  have hch : ∀ a, Env.chain Ω a = Env.chain Ω' a :=
    Env.chain_congr_perm (fun x => by rw [hp.hidden]) fun q => by rw [hp.anchors]
  obtain ⟨h₁, h₂⟩ := h
  refine ⟨fun hnv hc hx => ?_, fun a ha hnv ho hh hha hfz => ?_⟩
  · have hc₀ : Env.FksSubject Γ Ω q α₀ := Env.wrapAt_subject hp.hidden hP hp.curLen rfl hc
    have hx₀ : ¬ Ω.InsideFoldedHidingChain q α₀ :=
      fun hi => hx (Env.InsideFoldedHidingChain.transport
        (fun η hη => (hch α₀) ▸ hη) (hp.hide q) hi)
    obtain ⟨h₁, h₂⟩ := h₁ (hp.invisible q hnv) hc₀ hx₀
    rw [hK]
    refine ⟨fun hl => Env.fksHasType_of_toBC' he (h₁ (hl.imp_right fun hl' => ?_)),
      fun hα => Env.fksHasType_of_toBC' he (h₂ hα)⟩
    rcases hl' with hl' | hl' | ⟨hh, hl' | hl'⟩
    · exact .inl (hp.notHide q α₀ hl')
    · exact absurd hl' Env.not_insideFoldedNotHidingHeld_zero
    · exact .inr (.inr ⟨by rwa [hp.hidden] at hh, .inl (hp.revealable q hl')⟩)
    · exact absurd hl' Env.not_revealablePathHeld_zero
  · have hout : Ω.OutsideCurFrame q := by
      unfold Env.OutsideCurFrame at ho ⊢
      rw [← hp.curLen]
      exact ho
    rw [hK]
    exact Env.fksHasType_of_toBC' he (h₂ a ha (hp.invisible q hnv) hout
      (by rwa [hp.hidden] at hh) (by rwa [hp.hidden] at hha) hfz)

/-- **The kill-steps at a crossed borrow** (the fresh kill-steps of a step at a borrow whose
    content the step rewrote, `reports/bc3-w3-carry-run554.md` Checkpoint 6): the clauses at a
    mutable borrow of `Ω` give those at the borrow of `Ω'` at the same position with the same
    signature and a new content `w`, when the step transfers the content's form at each clause
    context (`Γ^Ω`, and its kills at `α₀` and at the view): the stored form plus the step's
    crossing premise. -/
theorem Env.FksAt.crossed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hp : Env.CascadePos Ω Ω') {q : Path} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Ty} {w w₀ : Value}
    (htr : ∀ Θ, (Θ = Env.hctx Γ Ω ∨ Θ = (Env.hctx Γ Ω).killOpt (some α₀) ∨
        ∃ a, α = some a ∧ Θ = (Env.hctx Γ Ω).killOpt (some a)) →
      HasType D Δ Θ ∅ w₀ τ_p → HasType D Δ Θ ∅ w τ_p)
    (h : Env.FksAt D Δ Γ Ω q α₀ α τ_p w₀) : Env.FksAt D Δ Γ Ω' q α₀ α τ_p w := by
  have hK : Env.hctx Γ Ω' = Env.hctx Γ Ω :=
    Env.hctx_congr (fun x => by rw [hp.hidden]) (fun q => by rw [hp.anchors]) hp.upEq
  have hP : Env.prot Γ Ω' = Env.prot Γ Ω := Env.prot_congr_perm rfl fun q => by rw [hp.anchors]
  have hch : ∀ a, Env.chain Ω a = Env.chain Ω' a :=
    Env.chain_congr_perm (fun x => by rw [hp.hidden]) fun q => by rw [hp.anchors]
  obtain ⟨h₁, h₂⟩ := h
  refine ⟨fun hnv hc hx => ?_, fun a ha hnv ho hh hha hfz => ?_⟩
  · have hc₀ : Env.FksSubject Γ Ω q α₀ := Env.wrapAt_subject hp.hidden hP hp.curLen rfl hc
    have hx₀ : ¬ Ω.InsideFoldedHidingChain q α₀ :=
      fun hi => hx (Env.InsideFoldedHidingChain.transport
        (fun η hη => (hch α₀) ▸ hη) (hp.hide q) hi)
    obtain ⟨h₁, h₂⟩ := h₁ (hp.invisible q hnv) hc₀ hx₀
    rw [hK]
    refine ⟨fun hl => htr _ (.inl rfl) (h₁ (hl.imp_right fun hl' => ?_)),
      fun hα => htr _ (.inr (.inl rfl)) (h₂ hα)⟩
    rcases hl' with hl' | hl' | ⟨hh, hl' | hl'⟩
    · exact .inl (hp.notHide q α₀ hl')
    · exact absurd hl' Env.not_insideFoldedNotHidingHeld_zero
    · exact .inr (.inr ⟨by rwa [hp.hidden] at hh, .inl (hp.revealable q hl')⟩)
    · exact absurd hl' Env.not_revealablePathHeld_zero
  · have hout : Ω.OutsideCurFrame q := by
      unfold Env.OutsideCurFrame at ho ⊢
      rw [← hp.curLen]
      exact ho
    rw [hK]
    exact htr _ (.inr (.inr ⟨a, ha, rfl⟩)) (h₂ a ha (hp.invisible q hnv) hout
      (by rwa [hp.hidden] at hh) (by rwa [hp.hidden] at hha) hfz)

/-- **No kill-step is asked of a crossed borrow of the current frame that is no FKS subject**
    (its initial lifetime frozen, or hidden and protected): both clauses of `Env.FksAt` are
    vacuous. -/
theorem Env.FksAt.of_nonSubject_cur {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {q : Path} {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Ty} {w : Value}
    (hns : ¬ Env.FksSubject Γ Ω q α₀) (hcur : ¬ Ω.OutsideCurFrame q) :
    Env.FksAt D Δ Γ Ω q α₀ α τ_p w :=
  ⟨fun _ hc _ => absurd hc hns, fun _ _ _ ho _ _ _ => absurd ho hcur⟩

/-- **No kill-step is asked of a crossed borrow that is no FKS subject, with a frozen initial
    lifetime and a frozen (or no) view**, in any frame. -/
theorem Env.FksAt.of_nonSubject_frozen {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {q : Path} {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Ty} {w : Value}
    (hns : ¬ Env.FksSubject Γ Ω q α₀) (hf : α₀ ∈ Γ.frozen)
    (ha : ∀ a, α = some a → a ∈ Γ.frozen) : Env.FksAt D Δ Γ Ω q α₀ α τ_p w :=
  ⟨fun _ hc _ => absurd hc hns, fun a hα _ _ _ _ hfz => by
    rcases hfz with hn | hn
    · exact absurd (ha a hα) hn
    · exact absurd hf hn⟩

theorem Env.FksFresh.refl (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) :
    Env.FksFresh D Δ Γ Ω Ω :=
  fun _ _ _ _ _ _ w hr hk => absurd ⟨w, hr, rfl⟩ hk

/-- **The fresh kill-steps compose along a cascade**: a borrow of `Ω₂` not kept from `Ω` is either
    not kept from `Ω₁` (fresh in the second part) or kept from a borrow of `Ω₁` not kept from `Ω`
    (fresh in the first part, transported by `Env.FksAt.cascade`). -/
theorem Env.FksFresh.trans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ Ω₂ : Env}
    (hp : Env.CascadePos Ω₁ Ω₂) (h₁ : Env.FksFresh D Δ Γ Ω Ω₁)
    (h₂ : Env.FksFresh D Δ Γ Ω₁ Ω₂) : Env.FksFresh D Δ Γ Ω Ω₂ := by
  intro q ℓ α₀ α τ_p_0 τ_p w hr hnk
  by_cases hk : ∃ w₁, EnvRead Ω₁ q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₁) ∧ w.toBC = w₁.toBC
  · obtain ⟨w₁, hr₁, he⟩ := hk
    refine Env.FksAt.cascade hp he (h₁ q ℓ α₀ α τ_p_0 τ_p w₁ hr₁ fun ⟨w₀, hr₀, he₀⟩ => ?_)
    exact hnk ⟨w₀, hr₀, he.trans he₀⟩
  · exact h₂ q ℓ α₀ α τ_p_0 τ_p w hr hk

/-- The positions are kept along the live cascade (`Env.ExitCascadeStep.pos`), with the FKS-free
    part of `sim_inv` and the pin premises that its steps need. -/
theorem Env.exitCascade_pos {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env}
    (h : Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁)
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω) :
    Env.CascadePos Ω Ω₁ ∧ Env.SimInvariantCore D Δ Γ Ω₁ ∧ Env.EndPinPremises D Δ Γ Ω₁ := by
  induction h with
  | refl => exact ⟨Env.CascadePos.refl Ω, hinv, hpre⟩
  | tail _ hs ih =>
      obtain ⟨hpos, hcore, hpre'⟩ := ih
      obtain ⟨-, hcore', hpre'', -, -, hhid, hanc, -⟩ := Env.ExitCascadeStep.facts hcore hpre' hs
      exact ⟨hpos.trans (hs.pos hhid hanc), hcore', hpre''⟩

/-- **The live cascade keeps `sim_inv` with pins pending, given its fresh kill-steps**
    (`Env.exitCascade_chain` for everything but `frozen_kill_steps`, and
    `Env.FrozenKillStepsHeld2.cascade` for FKS v2, hence v1). -/
theorem Env.exitCascade_simInvariantPending {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ : Env} (h : Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁)
    (hinv : Env.SimInvariantPending D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (hfr : Env.FksFresh D Δ Γ Ω Ω₁) :
    Reorg D Δ Γ Ω Γ Ω₁ ∧ Env.SimInvariantPending D Δ Γ Ω₁ ∧ Env.EndPinPremises D Δ Γ Ω₁ ∧
      Ω₁.toBC = Ω.toBC ∧ Call.FrameTransport Ω.outFrames Ω₁.outFrames ∧ Ω₁.hidden = Ω.hidden ∧
      Ω₁.anchors = Ω.anchors ∧
      (∀ {ρ : Path} {name : String} {w : Value},
        EnvRead Ω₁ ρ (.var name w) → EnvRead Ω ρ (.var name w)) ∧
      Ω₁.openMbCount = Ω.openMbCount := by
  obtain ⟨hr, hcore, hpre₁, hto, hft, hhid, hanc, hvar, hom⟩ :=
    Env.exitCascade_chain h hinv.toCore hpre
  obtain ⟨hpos, -, -⟩ := Env.exitCascade_pos h hinv.toCore hpre
  have h2 : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω₁ :=
    Env.FrozenKillStepsHeld2.cascade hinv.frozenKillSteps2.real hpos hfr
  exact ⟨hr, hcore.toPending h2.1.v1 (.ofReal h2), hpre₁, hto, hft, hhid, hanc, hvar, hom⟩

end BorrowCheck.LLBCA

end
