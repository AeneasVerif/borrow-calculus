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

/-- Two nodes with the same children, entered the same way by the visible, the visible up to
    folded and the revealable paths, and folded, when either is, with the same fields and hidden
    lifetimes: a step of the live cascade writes one in place of the other. -/
structure Value.SameFold (old new : Value) : Prop where
  child : ∀ e, new.childAt e = old.childAt e
  visible : ∀ e, new.visibleChildAt e = old.visibleChildAt e
  upToFolded : ∀ e, new.upToFoldedChildAt e = old.upToFoldedChildAt e
  revealable : ∀ e, new.revealableChildAt e = old.revealableChildAt e
  foldNew : ∀ T n αs τs υs ηs ζ φ, new = .adt T n false αs τs υs ηs ζ φ →
    ∃ T' n' αs' τs' ζ' φ', old = .adt T' n' false αs' τs' υs ηs ζ' φ'
  foldOld : ∀ T n αs τs υs ηs ζ φ, old = .adt T n false αs τs υs ηs ζ φ →
    ∃ T' n' αs' τs' ζ' φ', new = .adt T' n' false αs' τs' υs ηs ζ' φ'

/-- NORM's node: a mutable borrow whose current lifetime changes. -/
theorem Value.SameFold.mutBorrow (ℓ : LoanId) (α₀ : Lifetime) (α β : Option Lifetime)
    (τ_p_0 τ_p : BC.Value) (w : Value) :
    (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).SameFold (.mutBorrow ℓ α₀ β τ_p_0 τ_p w) where
  child e := by cases e with | _ => rfl
  visible e := by cases e with | _ => rfl
  upToFolded e := by cases e with | _ => rfl
  revealable e := by cases e with | _ => rfl
  foldNew _ _ _ _ _ _ _ _ h := by cases h
  foldOld _ _ _ _ _ _ _ _ h := by cases h

/-- LOWER's node: an ADT value whose header changes. -/
theorem Value.SameFold.adtHeader (T : String) (n : Nat) (cons : Bool) (h h' : Option AdtHeader)
    (τs : List BC.Value) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime)
    (φ : Bool) :
    (Value.adt T n cons h τs vs ηs ζ φ).SameFold (.adt T n cons h' τs vs ηs ζ φ) where
  child e := by cases e with | _ => rfl
  visible e := by cases e with | _ => cases cons with | _ => rfl
  upToFolded e := by cases e with | _ => rfl
  revealable e := by cases e with | _ => rfl
  foldNew _ _ _ _ _ _ _ _ he := by
    simp only [Value.adt.injEq] at he
    obtain ⟨rfl, rfl, rfl, -, rfl, rfl, rfl, rfl, rfl⟩ := he
    exact ⟨_, _, _, _, _, _, rfl⟩
  foldOld _ _ _ _ _ _ _ _ he := by
    simp only [Value.adt.injEq] at he
    obtain ⟨rfl, rfl, rfl, -, rfl, rfl, rfl, rfl, rfl⟩ := he
    exact ⟨_, _, _, _, _, _, rfl⟩

theorem Value.SameFold.read {old new : Value} (h : old.SameFold new) {e : PathElem}
    {S : PathElems} {x : Value} : Read new (e :: S) x ↔ Read old (e :: S) x := by
  rw [Read.cons_iff, Read.cons_iff, h.child e]

theorem Value.SameFold.visibleAlong {old new : Value} (h : old.SameFold new) {e : PathElem}
    {S : PathElems} : new.VisibleAlong (e :: S) ↔ old.VisibleAlong (e :: S) := by
  rw [Value.visibleAlong_cons, Value.visibleAlong_cons, h.visible e]

theorem Value.SameFold.visibleAlongUpToFolded {old new : Value} (h : old.SameFold new)
    {e : PathElem} {S : PathElems} :
    new.VisibleAlongUpToFolded (e :: S) ↔ old.VisibleAlongUpToFolded (e :: S) := by
  rw [Value.visibleAlongUpToFolded_cons, Value.visibleAlongUpToFolded_cons, h.upToFolded e]

theorem Value.SameFold.revealableAlong {old new : Value} (h : old.SameFold new)
    {e : PathElem} {S : PathElems} :
    new.RevealableAlong (e :: S) ↔ old.RevealableAlong (e :: S) := by
  rw [Value.revealableAlong_cons, Value.revealableAlong_cons, h.revealable e]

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
            ⟨h₁.1, hs.visibleAlongUpToFolded.mp h₁.2⟩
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
                    hs.visibleAlong.mp h₁.2⟩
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
  exact ⟨x, r, hb, (hrr.revealableAlong_append (e :: S)).mpr ⟨h₁', hs.revealableAlong.mp h₂⟩⟩

/-- A write at depth below a folded value, seen from the binding: the node `c` at
    `Q ++ .field k :: P` is replaced by `nv`. -/
theorem EnvWrite.cascadeAt_insert {E E' : Env} {p : Nat} {Q P : PathElems} {c f' nv : Value}
    {k : Nat} {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Value}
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
  curLen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length
  invisible : ∀ q, ¬ Ω'.VisiblePath q → ¬ Ω.VisiblePath q
  hide : ∀ q β, Ω.InsideFoldedHiding q β → Ω'.InsideFoldedHiding q β
  notHide : ∀ q β, Ω'.InsideFoldedNotHiding q β → Ω.InsideFoldedNotHiding q β
  revealable : ∀ q, Ω'.RevealablePath q → Ω.RevealablePath q

theorem Env.CascadePos.refl (Ω : Env) : Env.CascadePos Ω Ω :=
  ⟨rfl, rfl, rfl, fun _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ h => h⟩

theorem Env.CascadePos.trans {Ω Ω' Ω'' : Env} (h : Env.CascadePos Ω Ω')
    (h' : Env.CascadePos Ω' Ω'') : Env.CascadePos Ω Ω'' :=
  ⟨h'.hidden.trans h.hidden, h'.anchors.trans h.anchors, h'.curLen.trans h.curLen,
    fun q hn => h.invisible q (h'.invisible q hn), fun q β hi => h'.hide q β (h.hide q β hi),
    fun q β hi => h.notHide q β (h'.notHide q β hi),
    fun q hi => h.revealable q (h'.revealable q hi)⟩

/-- **A write of a node with the same fold data, below which nothing is visible**, keeps the
    positions (`Env.CascadePos`), given the hidden lifetimes and the anchor pairs. -/
theorem Env.CascadePos.ofWrite {Ω Ω' : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω') (hs : old.SameFold new)
    (hbelow : ∀ (e : PathElem) (S : PathElems), ¬ Ω.VisiblePath (π ++ (e :: S))) (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors) : Env.CascadePos Ω Ω' := by
  have hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
    obtain ⟨-, -, hE⟩ := hw
    rw [hE, Env.curFrame_bindings_length_update]
  refine ⟨hh, ha, hlen, fun q => ?_, fun q β => ?_, fun q β => ?_, fun q => ?_⟩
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

/-- **A step of the live cascade keeps the positions** (`Env.CascadePos`): its node is written
    below a folded value, where nothing is visible, with the same fold data. -/
theorem Env.ExitCascadeStep.pos {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitCascadeStep D Δ Γ Ω Ω') (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors) : Env.CascadePos Ω Ω' := by
  have key : ∀ {i : Nat} {x : String} {root out : Value} {Q P : PathElems} {T : String}
      {n : Nat} {hd : Option AdtHeader} {τs : List BC.Value} {vs : List Value}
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
  obtain ⟨i, hL | hN | hA⟩ := h
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
      vs₁, ηs₁, φ₁, T_d₁, hlen₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -,
      hΩ⟩ := hL
    exact key hk hget hrK hwK hrc hwP (Value.SameFold.adtHeader _ _ _ _ _ _ _ _ _ _) hΩ
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
      f', act, hget, -, hrK, hwK, -, -, -, hrc, hwP, -, -, -, hΩ⟩ := hN
    exact key hk hget hrK hwK hrc hwP (Value.SameFold.mutBorrow _ _ _ _ _ _ _) hΩ
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, hget, -, hrK, hwK, hs,
      hc, -, -, hrc, hwP, -, -, -, rfl⟩ := hA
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

/-- The `frozen_kill_steps` clauses (v2, no held binding) at one mutable borrow: the main clause
    (`Env.FksMain`) and the outer-view clause (`Env.FksOuter`). -/
def Env.FksAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (q : Path)
    (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Value) (w : Value) : Prop :=
  (¬ Ω.VisiblePath q → Env.FksSubject Γ Ω q α₀ →
      (α = none ∨ ¬ Ω.InsideFoldedHidingChain q α₀) →
      ((α = none ∨ Env.FksLivePremise 0 Ω q α₀) → HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p) ∧
        (α ≠ none → HasType D Δ ((Env.hctx Γ Ω).kill (some α₀)) ∅ w τ_p)) ∧
    ∀ a, α = some a → ¬ Ω.VisiblePath q → Ω.OutsideCurFrame q → α₀ ∉ Ω.hidden.toFinset →
      (a ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen) → HasType D Δ ((Env.hctx Γ Ω).kill (some a)) ∅ w τ_p

/-- **The fresh kill-steps of a cascade**: the `frozen_kill_steps` clauses at every mutable borrow
    of the end `Ω₁` that is not kept from the start `Ω` (a borrow of `Ω` at the same position,
    with the same signature and the same BC view of its content). These are the borrows whose
    content's BC view the cascade moved: the spine borrows above a lowered or normed node, and
    the normed borrow itself. -/
def Env.FksFresh (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω₁ : Env) : Prop :=
  ∀ (q : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Value)
    (w : Value), EnvRead Ω₁ q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    (¬ ∃ w₀, EnvRead Ω q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) ∧ w.toBC = w₀.toBC) →
    Env.FksAt D Δ Γ Ω₁ q α₀ α τ_p w

private theorem Env.fksHasType_of_toBC' {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {v v₀ : Value} {τ : BC.Value} (he : v.toBC = v₀.toBC) (ht : HasType D Δ Γ₀ ∅ v₀ τ) :
    HasType D Δ Γ₀ ∅ v τ := by
  unfold HasType at ht ⊢
  rw [he]
  exact ht

/-- **`frozen_kill_steps` (v2, hence v1) at the end of a cascade, with pins pending**: a borrow
    kept from the start inherits its clauses from the start's `frozen_kill_steps`, the positions
    being kept (`Env.CascadePos`); the others are the fresh kill-steps (`Env.FksFresh`). No form
    of L7.2 is read. -/
theorem Env.FrozenKillStepsHeld2.cascade {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ : Env} (hf : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω) (hp : Env.CascadePos Ω Ω₁)
    (hfr : Env.FksFresh D Δ Γ Ω Ω₁) : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω₁ := by
  have hK : Env.hctx Γ Ω₁ = Env.hctx Γ Ω :=
    Env.hctx_congr (fun x => by rw [hp.hidden]) fun q => by rw [hp.anchors]
  have hP : Env.prot Γ Ω₁ = Env.prot Γ Ω := Env.prot_congr_perm rfl fun q => by rw [hp.anchors]
  have hch : ∀ a, Env.chain Ω a = Env.chain Ω₁ a :=
    Env.chain_congr_perm (fun x => by rw [hp.hidden]) fun q => by rw [hp.anchors]
  have hout : ∀ q, Ω₁.OutsideCurFrame q → Ω.OutsideCurFrame q := fun q h => by
    unfold Env.OutsideCurFrame at h ⊢
    rw [← hp.curLen]
    exact h
  have hM := hf.main
  have hO := hf.outer
  refine .of_parts (fun q ℓ α₀ α τ0 τp w hr hnv hc hx => ?_)
    (fun q ℓ α₀ a τ0 τp w ⟨hr, hnv, ho, hh, hfz⟩ => ?_)
  · by_cases hk : ∃ w₀, EnvRead Ω q (.mutBorrow ℓ α₀ α τ0 τp w₀) ∧ w.toBC = w₀.toBC
    · obtain ⟨w₀, hr₀, he⟩ := hk
      have hc₀ : Env.FksSubject Γ Ω q α₀ := Env.wrapAt_subject hp.hidden hP hp.curLen rfl hc
      have hx₀ : α = none ∨ ¬ Ω.InsideFoldedHidingChain q α₀ :=
        hx.imp_right fun hn hi => hn (Env.InsideFoldedHidingChain.transport
          (fun η hη => (hch α₀) ▸ hη) (hp.hide q) hi)
      obtain ⟨h₁, h₂⟩ := hM q ℓ α₀ α τ0 τp w₀ hr₀ (hp.invisible q hnv) hc₀ hx₀
      rw [hK]
      refine ⟨fun hl => Env.fksHasType_of_toBC' he (h₁ (hl.imp_right fun hl' => ?_)),
        fun hα => Env.fksHasType_of_toBC' he (h₂ hα)⟩
      rcases hl' with hl' | hl' | ⟨hh, hl' | hl'⟩
      · exact .inl (hp.notHide q α₀ hl')
      · exact absurd hl' Env.not_insideFoldedNotHidingHeld_zero
      · exact .inr (.inr ⟨by rwa [hp.hidden] at hh, .inl (hp.revealable q hl')⟩)
      · exact absurd hl' Env.not_revealablePathHeld_zero
    · exact (hfr q ℓ α₀ α τ0 τp w hr hk).1 hnv hc hx
  · by_cases hk : ∃ w₀, EnvRead Ω q (.mutBorrow ℓ α₀ (some a) τ0 τp w₀) ∧ w.toBC = w₀.toBC
    · obtain ⟨w₀, hr₀, he⟩ := hk
      rw [hK]
      exact Env.fksHasType_of_toBC' he (hO q ℓ α₀ a τ0 τp w₀
        ⟨hr₀, hp.invisible q hnv, hout q ho, by rwa [hp.hidden] at hh, hfz⟩)
    · exact (hfr q ℓ α₀ (some a) τ0 τp w hr hk).2 a rfl hnv ho hh hfz

/-- **The kill-steps at a kept borrow are kept along a cascade**: the clauses at a mutable borrow
    of `Ω` give those at the borrow of `Ω'` at the same position with the same signature and the
    same BC view of its content, the positions being kept (`Env.CascadePos`). -/
theorem Env.FksAt.cascade {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hp : Env.CascadePos Ω Ω') {q : Path} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {w w₀ : Value} (he : w.toBC = w₀.toBC)
    (h : Env.FksAt D Δ Γ Ω q α₀ α τ_p w₀) : Env.FksAt D Δ Γ Ω' q α₀ α τ_p w := by
  have hK : Env.hctx Γ Ω' = Env.hctx Γ Ω :=
    Env.hctx_congr (fun x => by rw [hp.hidden]) fun q => by rw [hp.anchors]
  have hP : Env.prot Γ Ω' = Env.prot Γ Ω := Env.prot_congr_perm rfl fun q => by rw [hp.anchors]
  have hch : ∀ a, Env.chain Ω a = Env.chain Ω' a :=
    Env.chain_congr_perm (fun x => by rw [hp.hidden]) fun q => by rw [hp.anchors]
  obtain ⟨h₁, h₂⟩ := h
  refine ⟨fun hnv hc hx => ?_, fun a ha hnv ho hh hfz => ?_⟩
  · have hc₀ : Env.FksSubject Γ Ω q α₀ := Env.wrapAt_subject hp.hidden hP hp.curLen rfl hc
    have hx₀ : α = none ∨ ¬ Ω.InsideFoldedHidingChain q α₀ :=
      hx.imp_right fun hn hi => hn (Env.InsideFoldedHidingChain.transport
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
      (by rwa [hp.hidden] at hh) hfz)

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
