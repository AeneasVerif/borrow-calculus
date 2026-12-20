module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.TrigCov466
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.WalkCover437
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkGate
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.ActLeaf458

/-!
# Every step the walk dispatcher takes keeps the trigger cover (round m471B)

`reports/bc3-wB-m471.md`. Upstream of the dispatcher (`Cleanup/PostWalkKit.lean`), the per-step carry
of the trigger cover `Env.TrigCov_m466B` (round m471B: its subjects are the IFR subjects):

* `Value.IFRAlong_m471B` — the value-level IFR position (the last opaque node above the path is a
  fold, reached along a revealable path, not hiding the lifetime), with its transport kit;
* `Value.SubjBackR_m471B` — round m466B's subject correspondence of a rewritten opaque anchor,
  strengthened: an IFR (or visible) subject after the rewrite is one before AT THE SAME PATH, with
  the same content or crossed (`Pc = T ++ deref :: P₂`);
* `Env.MemberBack_m471B Ω Ω' i L` — every IFR subject after the step is one before at the same
  position, with the same content view, or crossed at a `deref`-prefix of `⟨i, L⟩` with (R) kept;
  `Env.CrossSafe_m471B Ω i L` — every failing IFR subject at such a prefix has a dead-good node at
  a visible prefix of its path (G_vis). Together they keep the cover
  (`Env.TrigCov_m466B.memberBack_m471B`).

The per-kind `MemberBack` lemmas restate round m466B's `Env.TrigCov_m466B.anchor` / `.awc`
(`Cleanup/TrigCovCarry466.lean`, downstream of the dispatcher). The helper lemmas of round m463B
used there (`Cleanup/WalkCovCarry463.lean`, also downstream) are copied with the suffix `_m471B`.

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### Copies of round m463B's value lemmas (upstream of the dispatcher) -/

/-- A folded spine is a pin path (copy of `Value.FoldedSpineAlong.pinAlong_m463B`). -/
theorem Value.FoldedSpineAlong.pinAlong_m471B : ∀ (P : PathElems) {v : Value},
    v.FoldedSpineAlong P → v.PinAlong P
  | [], _, _ => trivial
  | e :: P, v, h => by
      cases v with
      | box w =>
          cases e with
          | deref => exact ⟨w, rfl, Value.FoldedSpineAlong.pinAlong_m471B P h⟩
          | _ => exact h.elim
      | mutBorrow _ _ _ _ _ w =>
          cases e with
          | deref => exact ⟨w, rfl, Value.FoldedSpineAlong.pinAlong_m471B P h⟩
          | _ => exact h.elim
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨c, hc, hcP⟩ := h
              exact ⟨c, hc, Value.FoldedSpineAlong.pinAlong_m471B P hcP⟩
          | _ => exact h.elim
      | adt T n cons hd τs vs ηs ζ φ =>
          cases e with
          | field i =>
              obtain ⟨c, hc, hcP⟩ := h
              exact ⟨c, hc, Value.FoldedSpineAlong.pinAlong_m471B P hcP⟩
          | _ => exact h.elim
      | variants T n τs vs V =>
          cases e with
          | field i =>
              obtain ⟨c, hc, hcP⟩ := h
              exact ⟨c, hc, Value.FoldedSpineAlong.pinAlong_m471B P hcP⟩
          | _ => exact h.elim
      | fakeMutLoan _ w =>
          cases e with
          | loan => exact ⟨w, rfl, Value.FoldedSpineAlong.pinAlong_m471B P h⟩
          | _ => exact h.elim
      | shrLoan _ _ _ w =>
          cases e with
          | loan => exact ⟨w, rfl, Value.FoldedSpineAlong.pinAlong_m471B P h⟩
          | _ => exact h.elim
      | resLoan res _ _ _ _ w =>
          cases res with
          | true =>
              cases e with
              | loan => exact ⟨w, rfl, Value.FoldedSpineAlong.pinAlong_m471B P h⟩
              | _ => exact h.elim
          | false => simp [Value.FoldedSpineAlong] at h
      | activatedResLoan _ _ _ _ _ w =>
          cases e with
          | loan => exact ⟨w, rfl, Value.FoldedSpineAlong.pinAlong_m471B P h⟩
          | _ => exact h.elim
      | activatedResBorrow _ _ _ _ w =>
          cases e with
          | loan => exact ⟨w, rfl, Value.FoldedSpineAlong.pinAlong_m471B P h⟩
          | _ => exact h.elim
      | ifThenElse _ _ w _ _ =>
          cases e with
          | ifThenElse => exact ⟨w, rfl, Value.FoldedSpineAlong.pinAlong_m471B P h⟩
          | _ => exact h.elim
      | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
        | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow
        | cyclicResLoan | bot | fnPtr => simp [Value.FoldedSpineAlong] at h

/-- A loan-spine step without activation enters a visible child, along whose rest the spine goes
    on. -/
theorem Value.LoanSpineAlong.visCons_m471B {x : Value} {e : PathElem} {S : PathElems}
    (h : x.LoanSpineAlong false (e :: S))
    (hg : ∀ T n τs vs V, x = .variants T n τs vs V → n < V.length) :
    ∃ c, x.visibleChildAt e = some c ∧ c.LoanSpineAlong false S := by
  cases x with
  | box w =>
      cases e with
      | deref => exact ⟨w, rfl, h⟩
      | _ => exact h.elim
  | mutBorrow _ _ _ _ _ w =>
      cases e with
      | deref => exact ⟨w, rfl, h⟩
      | _ => exact h.elim
  | tuple vs =>
      cases e with
      | field i =>
          obtain ⟨c, hc, hcS⟩ := h
          exact ⟨c, hc, hcS⟩
      | _ => exact h.elim
  | adt T n cons hd τs vs ηs ζ φ =>
      cases cons with
      | true =>
          cases e with
          | field i =>
              obtain ⟨c, hc, hcS⟩ := h
              exact ⟨c, hc, hcS⟩
          | _ => exact h.elim
      | false =>
          cases e with
          | var | deref | loan | cycle | bot | ifThenElse | field _ => exact h.elim
  | variants T n τs vs V =>
      have hn := hg T n τs vs V rfl
      cases e with
      | field i =>
          obtain ⟨c, hc, hcS⟩ := h
          exact ⟨c, by simp [Value.visibleChildAt, hn, hc], hcS⟩
      | _ => exact h.elim
  | fakeMutLoan _ w =>
      cases e with
      | loan => exact ⟨w, rfl, h⟩
      | _ => exact h.elim
  | shrLoan _ _ _ w =>
      cases e with
      | loan => exact ⟨w, rfl, h⟩
      | _ => exact h.elim
  | resLoan res _ _ _ _ w =>
      cases res with
      | true =>
          cases e with
          | loan => exact ⟨w, rfl, h⟩
          | _ => exact h.elim
      | false => simp [Value.LoanSpineAlong] at h
  | activatedResLoan =>
      cases e with
      | loan => exact absurd h.1 Bool.false_ne_true
      | _ => exact h.elim
  | activatedResBorrow =>
      cases e with
      | loan => exact absurd h.1 Bool.false_ne_true
      | _ => exact h.elim
  | ifThenElse _ _ w _ _ =>
      cases e with
      | ifThenElse => exact ⟨w, rfl, h⟩
      | _ => exact h.elim
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
    | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan
    | bot | fnPtr => simp [Value.LoanSpineAlong] at h

/-- A loan spine without activation is a visible path. -/
theorem Value.LoanSpineAlong.visible_m471B : ∀ (P : PathElems) {v : Value},
    v.LoanSpineAlong false P → v.VariantsGuarded_m637 → v.VisibleAlong P
  | [], v, _, _ => Value.visibleAlong_nil v
  | e :: P, _, h, hg => by
      obtain ⟨c, hc, hcP⟩ := Value.LoanSpineAlong.visCons_m471B h
        (fun T n τs vs V he => hg [] T n τs vs V (by subst he; exact .base rfl rfl))
      exact Value.visibleAlong_cons.mpr ⟨c, hc, Value.LoanSpineAlong.visible_m471B P hcP
        fun Q T n τs vs V hq => hg (e :: Q) T n τs vs V
          (Read.cons_iff.mpr ⟨c, Value.childAt_of_visibleChildAt hc, hq⟩)⟩

/-- Merge m638: a node read in a well-formed value is well-formed (at some index and mode). -/
theorem Value.WellFormed.read_any_m638 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v r : Value} {P : PathElems} (hread : Read v P r) :
    ∀ {Α : BC.LftSet} {a : Bool}, v.WellFormed D Δ Γ Α a → ∃ Α' a', r.WellFormed D Δ Γ Α' a' := by
  induction hread with
  | ifThenElse hv hP _ ih =>
      intro Α a hwf
      subst hv; subst hP
      exact ih hwf.1
  | base hP hv =>
      intro Α a hwf
      subst hv
      exact ⟨Α, a, hwf⟩
  | var hv hP _ ih =>
      intro Α a hwf
      subst hv; subst hP
      simp only [Value.WellFormed] at hwf
      obtain ⟨_, _, hwfInner, _, _⟩ := hwf
      exact ih hwfInner
  | derefBox hv hP _ ih =>
      intro Α a hwf
      subst hv; subst hP
      simp only [Value.WellFormed] at hwf
      exact ih hwf
  | derefMutBorrow hv hP _ ih =>
      intro Α a hwf
      subst hv; subst hP
      simp only [Value.WellFormed] at hwf
      exact ih hwf.2.2.2.1
  | pinnedMutBorrow hv hP _ ih =>
      intro Α a hwf
      subst hv; subst hP
      simp only [Value.WellFormed] at hwf
      exact ih hwf.2.2.2.1
  | cyclicMutBorrow hv hP _ ih =>
      intro Α a hwf
      subst hv; subst hP
      simp only [Value.WellFormed] at hwf
      exact ih hwf.2.2.2.1
  | virtualMutLoan hv hP _ ih =>
      intro Α a hwf
      subst hv; subst hP
      simp only [Value.WellFormed] at hwf
      exact ih hwf.1
  | fakeMutLoan hv hP _ ih =>
      intro Α a hwf
      subst hv; subst hP
      simp only [Value.WellFormed] at hwf
      exact ih hwf
  | resLoan hv hP _ ih =>
      intro Α a hwf
      subst hv; subst hP
      exact ih hwf.2.2.2.1
  | cyclicResLoan hv hP _ ih =>
      intro Α a hwf
      subst hv; subst hP
      exact ih hwf.2.2.2.1
  | activatedResLoan hv hP _ ih =>
      intro Α a hwf
      subst hv; subst hP
      exact ih hwf.2.2.1
  | activatedResBorrow hv hP _ ih =>
      intro Α a hwf
      subst hv; subst hP
      exact ih hwf.2.1
  | bot hv hP _ ih =>
      intro Α a hwf
      subst hv; subst hP
      simp only [Value.WellFormed] at hwf
      exact ih hwf.2.2.1
  | shrLoan hv hP _ ih =>
      intro Α a hwf
      subst hv; subst hP
      simp only [Value.WellFormed] at hwf
      exact ih hwf.2
  | deadMutBorrow hv hP _ ih =>
      intro Α a hwf
      subst hv; subst hP
      exact ih hwf.2.2.2.2.2.2.2.2.2
  | deadShrBorrow hv hP _ ih =>
      intro Α a hwf
      subst hv; subst hP
      exact ih hwf.2.2.2.2.2.2
  | fieldTuple hv hlookup hP _ ih =>
      intro Α a hwf
      subst hv; subst hP
      simp only [Value.WellFormed] at hwf
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      subst hget
      exact ih (Values.WellFormed.get hwf _ hi)
  | fieldAdt hv hlookup hP _ ih =>
      intro Α a hwf
      subst hv; subst hP
      simp only [Value.WellFormed] at hwf
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      subst hget
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hvs, _⟩ := hwf
      exact ih (Values.WellFormed.get hvs _ hi)
  | fieldVariants hv hlookup hP _ ih =>
      intro Α a hwf
      subst hv; subst hP
      simp only [Value.WellFormed] at hwf
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      subst hget
      exact ih (Values.WellFormed.get hwf.2.2 _ hi)

/-- Merge m638: the sets of variants of a well-formed value are guarded. -/
theorem Value.WellFormed.variantsGuarded_m638 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {a : Bool} {v : Value} (hw : v.WellFormed D Δ Γ Α a) :
    v.VariantsGuarded_m637 := fun _ _ _ _ _ _ hq => by
  obtain ⟨_, _, hr⟩ := Value.WellFormed.read_any_m638 hq hw
  exact hr.variants_lt_length_ksb

/-- Merge m638: the guard passes to a node read in the value. -/
theorem Value.VariantsGuarded_m637.read_m638 {v c : Value} {P : PathElems}
    (hg : v.VariantsGuarded_m637) (hr : Read v P c) : c.VariantsGuarded_m637 :=
  fun Q T n τs vs V hq => hg (P ++ Q) T n τs vs V (Read.append hr hq)

/-- Merge m638: the guard of a field of an ADT value. -/
theorem Value.VariantsGuarded_m637.adtField_m638 {T : String} {n : Nat} {cons : Bool}
    {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    (hg : (Value.adt T n cons hd τs vs ηs ζ φ).VariantsGuarded_m637) : vs[k].VariantsGuarded_m637 :=
  hg.read_m638 (P := [.field k]) (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)

/-- Merge m638: the guard of the content of an activated reserved borrow. -/
theorem Value.VariantsGuarded_m637.arb_m638 {a β : Option Lifetime} {τ_p τ_f : BC.Ty} {c : Value}
    (hg : (Value.activatedResBorrow a τ_p β τ_f c).VariantsGuarded_m637) : c.VariantsGuarded_m637 :=
  hg.read_m638 Read.arbLoan_m428B

/-- Merge m638: the named bindings of an environment whose sets of variants are guarded give
    the guard of every node read at a binding. -/
theorem Env.variantsGuarded_read_m638 {Ω : Env} {i : Nat} {x : String} {root c : Value}
    {Q : PathElems}
    (hgv : ∀ x root, (BC.Binder.named x, root) ∈ Ω.bindings → root.VariantsGuarded_m637)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hr : Read root Q c) : c.VariantsGuarded_m637 :=
  (hgv x root (List.mem_of_getElem? hget)).read_m638 hr

/-- A pinnable prefix of the target of a write at `P` is a pinnable prefix of the source (copy of
    `Write.pinnable_self_back_m463B`). -/
theorem Write.pinnable_self_back_m471B {c c' old nt : Value} {P : PathElems} {H : Lifetime → Prop}
    (hw : Write c P nt c') (hr : Read c P old) (h : c'.PinnableAlong H P) :
    c.PinnableAlong H P := by
  intro P₁ e P₂ y hP hy hb
  have hQ₁ : ∀ U, P₁ ≠ P ++ U := fun U hU => by
    have := congrArg List.length hP
    rw [hU] at this
    simp at this
  obtain ⟨y', hy', hrel⟩ := Write.read_fwd_nonext hw hr hQ₁ hy
  refine h P₁ e P₂ y' hP hy' ?_
  rcases hrel with rfl | ⟨T, hPT, hwT, -⟩
  · exact hb
  · cases T with
    | nil => exact (hQ₁ [] (by simp [hPT])).elim
    | cons e₁ T => exact ((Write.head_cons hwT).1 _).mpr hb

/-- A pinnable path of the target of a write not extending the write position is one of the
    source (copy of `Write.pinnable_nonext_back_m463B`). -/
theorem Write.pinnable_nonext_back_m471B {c c' old nt : Value} {P U : PathElems}
    {H : Lifetime → Prop} (hw : Write c P nt c') (hr : Read c P old) (hU : ∀ T, U ≠ P ++ T)
    (h : c'.PinnableAlong H U) : c.PinnableAlong H U := by
  intro P₁ e P₂ y hP₁ hy hb
  have hQ₁ : ∀ T, P₁ ≠ P ++ T := fun T hT => hU (T ++ e :: P₂) (by rw [hP₁, hT]; simp)
  obtain ⟨y', hy', hrel⟩ := Write.read_fwd_nonext hw hr hQ₁ hy
  refine h P₁ e P₂ y' hP₁ hy' ?_
  rcases hrel with rfl | ⟨T, hPT, hwT, -⟩
  · exact hb
  · cases T with
    | nil => exact (hQ₁ [] (by simp [hPT])).elim
    | cons e₁ T => exact ((Write.head_cons hwT).1 _).mpr hb

/-- The prefix of a pinnable path is pinnable (copy of `Value.PinnableAlong.prefix_m463B`). -/
theorem Value.PinnableAlong.prefix_m471B {H : Lifetime → Prop} {v : Value} {P U : PathElems}
    (h : v.PinnableAlong H (P ++ U)) : v.PinnableAlong H P :=
  fun P₁ e P₂ y hP hy => h P₁ e (P₂ ++ U) y (by rw [hP]; simp) hy

/-- A folded ADT value has no visible child (copy of `Value.visibleChildAt_fold_m463B`). -/
theorem Value.visibleChildAt_fold_m471B {T : String} {n : Nat} {hd : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (e : PathElem) : (Value.adt T n false hd τs vs ηs ζ φ).visibleChildAt e = none := by
  cases e with
  | var | deref | loan | cycle | bot | ifThenElse | field _ => rfl

/-- An activated reserved borrow has no visible child. -/
theorem Value.visibleChildAt_arb_m471B {a β : Option Lifetime} {τ_p τ_f : BC.Ty} {c : Value}
    (e : PathElem) : (Value.activatedResBorrow a τ_p β τ_f c).visibleChildAt e = none := by
  cases e with
  | var | deref | loan | cycle | bot | ifThenElse | field _ => rfl

/-- **The anchor and result of a RAISE-DR chain are opaque** (copy of the first two parts of
    `Value.RaiseDR_m385I.shape_m463B`). -/
theorem Value.RaiseDR_m385I.opaque_m471B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {K K' : Value} {P : PathElems} {C : Value}
    (h : Value.RaiseDR_m385I D Δ Γ Α K K' P C) :
    (∀ e, K.visibleChildAt e = none) ∧ (∀ e, K'.visibleChildAt e = none) := by
  cases h with
  | leafDR | step => exact ⟨Value.visibleChildAt_fold_m471B, Value.visibleChildAt_fold_m471B⟩
  | arbLeaf | arbStep | arbLeafA =>
      exact ⟨Value.visibleChildAt_arb_m471B, Value.visibleChildAt_arb_m471B⟩

/-- A node at a position not strictly extending the written position keeps its BC view when the
    written node keeps its own (copy of `Write.read_fwd_bc_m463B`). -/
theorem Write.read_fwd_bc_m471B {root out K K' n : Value} {Q Q₀ : PathElems}
    (hw : Write root Q K' out) (hr : Read root Q K) (hbc : K'.toBC = K.toBC)
    (hQ₀ : ∀ e S, Q₀ ≠ Q ++ e :: S) (hn : Read root Q₀ n) :
    ∃ n', Read out Q₀ n' ∧ n'.toBC = n.toBC := by
  by_cases hq : Q₀ = Q
  · subst hq
    obtain rfl := Read.det hn hr
    exact ⟨K', hw.readback, hbc⟩
  · have hS : ∀ T, Q₀ ≠ Q ++ T := fun T hT => by
      cases T with
      | nil => exact hq (by simpa using hT)
      | cons e S => exact hQ₀ e S hT
    obtain ⟨n', hn', hrel⟩ := Write.read_fwd_nonext hw hr hS hn
    rcases hrel with rfl | ⟨T, -, hwT, hrT⟩
    · exact ⟨n', hn', rfl⟩
    · exact ⟨n', hn', Write.toBC_congr hwT hrT hbc⟩

/-! ### IFR positions inside a value -/

/-- Proof-only (round m471B): **the value-level IFR position** — `P` enters the field `k` of a
    folded value read at a revealable path `A` of `v`, not hiding `α₀`, and goes on visibly
    (`Env.InsideFoldedRevealable_m140D` below a binding, `Env.ifr_iff_m471B`). -/
def Value.IFRAlong_m471B (v : Value) (α₀ : Lifetime) (P : PathElems) : Prop :=
  ∃ (A : PathElems) (k : Nat) (S : PathElems) (Tau : String) (n : Nat) (hd : Option AdtHeader)
    (τs : List BC.Ty) (υs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool)
    (υ : Value),
    P = A ++ .field k :: S ∧ v.RevealableAlong A ∧ Read v A (.adt Tau n false hd τs υs ηs ζ φ) ∧
      α₀ ∉ ηs ∧ υs[k]? = some υ ∧ υ.VisibleAlong S

/-- Proof-only (round m471B): **the position of a subject relative to a value** — visible
    (`true`: an enclosing fold completes it), or IFR inside the value (`false`). -/
def Value.RevPos_m471B (v : Value) (α₀ : Lifetime) : Bool → PathElems → Prop
  | true, P => v.VisibleAlong P
  | false, P => v.IFRAlong_m471B α₀ P

/-- The env-level IFR position is the value-level one below its binding. -/
theorem Env.ifr_iff_m471B {Ω : Env} {π : Path} {α₀ : Lifetime} {x : String} {root : Value}
    (hb : Ω.bindings[π.pos]? = some (.named x, root)) :
    Ω.InsideFoldedRevealable_m140D π α₀ ↔ root.IFRAlong_m471B α₀ π.projs := by
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hb]
  constructor
  · rintro ⟨π_f, k, S, Tau, n, hd, τs, υs, ηs, ζ, φ, υ, hpos, hπ, ⟨x', v, hbv, hv⟩, hrf, hη, hυ,
      hS⟩
    rw [hpos, hb] at hbv
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hbv)
    have hrf' : Read root π_f.projs (.adt Tau n false hd τs υs ηs ζ φ) := by
      cases hrf with
      | base hl' hr' =>
          rw [hpos, hl] at hl'
          cases hl'
          exact hr'
    exact ⟨π_f.projs, k, S, Tau, n, hd, τs, υs, ηs, ζ, φ, υ, hπ, hv, hrf', hη, hυ, hS⟩
  · rintro ⟨A, k, S, Tau, n, hd, τs, υs, ηs, ζ, φ, υ, hπ, hA, hrA, hη, hυ, hS⟩
    exact ⟨⟨π.pos, A⟩, k, S, Tau, n, hd, τs, υs, ηs, ζ, φ, υ, rfl, hπ, ⟨x, root, hb, hA⟩,
      .base hl hrA, hη, hυ, hS⟩

/-- Splitting a revealable path at a read. -/
theorem Value.RevealableAlong.split_m471B : ∀ (P : PathElems) {v r : Value} {X : PathElems},
    v.RevealableAlong (P ++ X) → Read v P r → v.RevealableAlong P ∧ r.RevealableAlong X
  | [], v, r, X, h, hr => by
      obtain rfl := Read.det hr (.base rfl rfl)
      exact ⟨Value.revealableAlong_nil _, h⟩
  | e :: P, v, r, X, h, hr => by
      obtain ⟨c, hc, hP⟩ := Value.revealableAlong_cons_m140D.mp h
      obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
      rw [Value.childAt_of_revealChildAt_m140D hc] at hc'
      obtain rfl := Option.some.inj hc'
      obtain ⟨h₁, h₂⟩ := Value.RevealableAlong.split_m471B P hP hr'
      exact ⟨Value.revealableAlong_cons_m140D.mpr ⟨c, hc, h₁⟩, h₂⟩

/-- A visible path is revealable. -/
theorem Value.VisibleAlong.revealable_m471B {v : Value} {P : PathElems} (h : v.VisibleAlong P) :
    v.RevealableAlong P :=
  Value.VisibleAlongUpToFolded.revealable_m140D P h.upToFolded

/-- **An IFR position through a visible prefix** is one of the node read there. -/
theorem Value.ifrAlong_append_vis_m471B {v n : Value} {P : PathElems} (hv : v.VisibleAlong P)
    (hr : Read v P n) (α₀ : Lifetime) (X : PathElems) :
    v.IFRAlong_m471B α₀ (P ++ X) ↔ n.IFRAlong_m471B α₀ X := by
  constructor
  · rintro ⟨A, k, S, Tau, m, hd, τs, υs, ηs, ζ, φ, υ, hPX, hA, hrA, hη, hυ, hS⟩
    rcases List.append_eq_append_iff.mp hPX with ⟨a', rfl, hX⟩ | ⟨c', hP, hfk⟩
    · obtain ⟨-, hA'⟩ := Value.RevealableAlong.split_m471B P hA hr
      obtain ⟨m', hm', hrA'⟩ := Read.split hrA
      obtain rfl := Read.det hm' hr
      exact ⟨a', k, S, Tau, m, hd, τs, υs, ηs, ζ, φ, υ, hX, hA', hrA', hη, hυ, hS⟩
    · cases c' with
      | nil =>
          simp only [List.append_nil] at hP
          subst hP
          obtain rfl := Read.det hrA hr
          simp only [List.nil_append] at hfk
          exact ⟨[], k, S, Tau, m, hd, τs, υs, ηs, ζ, φ, υ, hfk.symm,
            Value.revealableAlong_nil _, .base rfl rfl, hη, hυ, hS⟩
      | cons e c'' =>
          exfalso
          simp only [List.cons_append, List.cons.injEq] at hfk
          obtain ⟨rfl, -⟩ := hfk
          subst hP
          obtain ⟨-, hvK⟩ := (Read.visibleAlong_append hrA _).mp hv
          obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp hvK
          rw [Value.visibleChildAt_fold_m471B] at hc
          cases hc
  · rintro ⟨A', k, S, Tau, m, hd, τs, υs, ηs, ζ, φ, υ, hX, hA', hrA', hη, hυ, hS⟩
    exact ⟨P ++ A', k, S, Tau, m, hd, τs, υs, ηs, ζ, φ, υ, by rw [hX, List.append_assoc],
      Value.RevealableAlong.append_m140D P hv.revealable_m471B hr hA', Read.append hr hrA', hη, hυ,
      hS⟩

/-- **A position through a visible prefix**, in either mode. -/
theorem Value.revPos_append_vis_m471B {v n : Value} {P : PathElems} (hv : v.VisibleAlong P)
    (hr : Read v P n) (α₀ : Lifetime) (b : Bool) (X : PathElems) :
    v.RevPos_m471B α₀ b (P ++ X) ↔ n.RevPos_m471B α₀ b X := by
  cases b with
  | true =>
      simp only [Value.RevPos_m471B]
      rw [Read.visibleAlong_append hr X]
      exact ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩
  | false => exact Value.ifrAlong_append_vis_m471B hv hr α₀ X

/-- **A position not extending a write is one of the source.** -/
theorem Write.revPos_nonext_m471B {c c' old nt : Value} {P U : PathElems} (hw : Write c P nt c')
    (hr : Read c P old) (hU : ∀ T, U ≠ P ++ T) (α₀ : Lifetime) (b : Bool)
    (h : c'.RevPos_m471B α₀ b U) : c.RevPos_m471B α₀ b U := by
  cases b with
  | true => exact (hw.visibleAlong_iff U (fun e S he => hU (e :: S) he)).mp h
  | false =>
      obtain ⟨A, k, S, Tau, m, hd, τs, υs, ηs, ζ, φ, υ, hUe, hA, hrA, hη, hυ, hS⟩ := h
      have hAS : ∀ T, A ++ .field k :: S ≠ P ++ T := fun T hT => hU T (hUe ▸ hT)
      obtain ⟨υs₀, υ₀, hrd, hk₀, hv₀⟩ :=
        (Write.foldField_nonext hw hr (Q_f := A) (k := k) (R := S) hAS (T := Tau) (n := m)
          (hdr := hd) (τs := τs) (ηs := ηs) (ζ := ζ) (φ := φ)).mp ⟨υs, υ, hrA, hυ, hS⟩
      have hA₀ : c.RevealableAlong A :=
        (hw.revealableAlong_iff A (fun e S' he => hAS (e :: S' ++ .field k :: S)
          (by rw [he]; simp))).mp hA
      exact ⟨A, k, S, Tau, m, hd, τs, υs₀, ηs, ζ, φ, υ₀, hUe, hA₀, hrd, hη, hk₀, hv₀⟩

/-- **An IFR position entering an ADT field.** -/
theorem Value.ifrAlong_adt_field_m471B {T : String} {n : Nat} {cons : Bool} {hd : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {j : Nat} {U : PathElems} {α₀ : Lifetime} :
    (Value.adt T n cons hd τs vs ηs ζ φ).IFRAlong_m471B α₀ (.field j :: U) ↔
      ∃ c, vs[j]? = some c ∧
        ((cons = false ∧ α₀ ∉ ηs ∧ c.VisibleAlong U) ∨ c.IFRAlong_m471B α₀ U) := by
  constructor
  · rintro ⟨A, k, S, Tau, m, hd', τs', υs, ηs', ζ', φ', υ, hPe, hA, hrA, hη, hυ, hS⟩
    cases A with
    | nil =>
        have he := Read.det hrA (.base rfl rfl)
        simp only [Value.adt.injEq] at he
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
        simp only [List.nil_append, List.cons.injEq, PathElem.field.injEq] at hPe
        obtain ⟨rfl, rfl⟩ := hPe
        exact ⟨υ, hυ, .inl ⟨rfl, hη, hS⟩⟩
    | cons e A' =>
        simp only [List.cons_append, List.cons.injEq] at hPe
        obtain ⟨rfl, rfl⟩ := hPe
        obtain ⟨c, hc, hA'⟩ := Value.revealableAlong_cons_m140D.mp hA
        obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hrA
        rw [Value.childAt_of_revealChildAt_m140D hc] at hc'
        obtain rfl := Option.some.inj hc'
        simp only [Value.revealChildAt_m140D] at hc
        exact ⟨c, hc, .inr ⟨A', k, S, Tau, m, hd', τs', υs, ηs', ζ', φ', υ, rfl, hA', hr', hη, hυ,
          hS⟩⟩
  · rintro ⟨c, hc, ⟨rfl, hη, hv⟩ | ⟨A', k, S, Tau, m, hd', τs', υs, ηs', ζ', φ', υ, hU, hA', hr',
      hη, hυ, hS⟩⟩
    · exact ⟨[], j, U, T, n, hd, τs, vs, ηs, ζ, φ, c, rfl, Value.revealableAlong_nil _,
        .base rfl rfl, hη, hc, hv⟩
    · exact ⟨.field j :: A', k, S, Tau, m, hd', τs', υs, ηs', ζ', φ', υ, by rw [hU]; rfl,
        Value.revealableAlong_cons_m140D.mpr ⟨c, by simpa [Value.revealChildAt_m140D] using hc,
          hA'⟩,
        Read.cons_iff.mpr ⟨c, by simpa [Value.childAt] using hc, hr'⟩, hη, hυ, hS⟩

/-- **A visible position entering an ADT field.** -/
theorem Value.visibleAlong_adt_field_m471B {T : String} {n : Nat} {cons : Bool}
    {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {j : Nat} {U : PathElems} :
    (Value.adt T n cons hd τs vs ηs ζ φ).VisibleAlong (.field j :: U) ↔
      cons = true ∧ ∃ c, vs[j]? = some c ∧ c.VisibleAlong U := by
  rw [Value.visibleAlong_cons]
  cases cons with
  | true => simp [Value.visibleChildAt]
  | false => simp [Value.visibleChildAt]

/-- **An IFR position entering the content of an activated reserved borrow.** -/
theorem Value.ifrAlong_arb_m471B {a β : Option Lifetime} {τ_p τ_f : BC.Ty} {c : Value}
    {U : PathElems} {α₀ : Lifetime} :
    (Value.activatedResBorrow a τ_p β τ_f c).IFRAlong_m471B α₀ (.loan :: U) ↔
      c.IFRAlong_m471B α₀ U := by
  constructor
  · rintro ⟨A, k, S, Tau, m, hd, τs, υs, ηs, ζ, φ, υ, hPe, hA, hrA, hη, hυ, hS⟩
    cases A with
    | nil => cases Read.det hrA (.base rfl rfl)
    | cons e A' =>
        simp only [List.cons_append, List.cons.injEq] at hPe
        obtain ⟨rfl, rfl⟩ := hPe
        obtain ⟨c₁, hc₁, hA'⟩ := Value.revealableAlong_cons_m140D.mp hA
        obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hrA
        rw [Value.childAt_of_revealChildAt_m140D hc₁] at hc'
        obtain rfl := Option.some.inj hc'
        simp only [Value.revealChildAt_m140D, Option.some.injEq] at hc₁
        subst hc₁
        exact ⟨A', k, S, Tau, m, hd, τs, υs, ηs, ζ, φ, υ, rfl, hA', hr', hη, hυ, hS⟩
  · rintro ⟨A', k, S, Tau, m, hd, τs, υs, ηs, ζ, φ, υ, hU, hA', hr', hη, hυ, hS⟩
    exact ⟨.loan :: A', k, S, Tau, m, hd, τs, υs, ηs, ζ, φ, υ, by rw [hU]; rfl,
      Value.revealableAlong_cons_m140D.mpr ⟨c, rfl, hA'⟩, Read.cons_iff.mpr ⟨c, rfl, hr'⟩, hη,
      hυ, hS⟩

/-- **No position below an activated reserved loan** (its content is not revealable). -/
theorem Value.revPos_arl_m471B {α' β' : Option Lifetime} {τ_p' τ_c' X : BC.Ty} {N : Value}
    {e : PathElem} {U : PathElems} {α₀ : Lifetime} {b : Bool}
    (h : (Value.activatedResLoan α' τ_p' τ_c' β' X N).RevPos_m471B α₀ b (e :: U)) : False := by
  cases b with
  | true =>
      obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp h
      cases e with
      | var | deref | loan | cycle | bot | ifThenElse | field _ => simp [Value.visibleChildAt] at hc
  | false =>
      obtain ⟨A, k, S, Tau, m, hd, τs, υs, ηs, ζ, φ, υ, -, hA, hrA, -⟩ := h
      cases A with
      | nil => cases Read.det hrA (.base rfl rfl)
      | cons e' A' =>
          obtain ⟨c, hc, -⟩ := Value.revealableAlong_cons_m140D.mp hA
          cases e' with
          | var | deref | loan | cycle | bot | ifThenElse | field _ =>
              simp [Value.revealChildAt_m140D] at hc

/-- **No IFR or visible subject below shared-loan wraps of an activated reserved loan.** -/
theorem Value.noRevSubj_shrWrapArl_m471B {α' β' : Option Lifetime} {τ_p' τ_c' X : BC.Ty}
    {N : Value} {α₁ : Lifetime} {b : Bool} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} :
    ∀ (L : List (LoanId × Option Lifetime)) (T : PathElems),
      Read (Value.shrWrap_m117C L (.activatedResLoan α' τ_p' τ_c' β' X N)) T
        (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      (Value.shrWrap_m117C L (.activatedResLoan α' τ_p' τ_c' β' X N)).RevPos_m471B α₁ b T → False
  | [], [], hrd, _ => by cases Read.det hrd (.base rfl rfl)
  | [], _ :: _, _, hrp => Value.revPos_arl_m471B hrp
  | _ :: _, [], hrd, _ => by cases Read.det hrd (.base rfl rfl)
  | (ℓ', γ) :: L, e :: T, hrd, hrp => by
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hrd
      cases e with
      | loan =>
          simp only [Value.shrWrap_m117C, Value.childAt, Option.some.injEq] at hc
          subst hc
          have hr1 : Read (Value.shrWrap_m117C ((ℓ', γ) :: L)
              (.activatedResLoan α' τ_p' τ_c' β' X N)) [.loan]
              (Value.shrWrap_m117C L (.activatedResLoan α' τ_p' τ_c' β' X N)) :=
            Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩
          have hv1 : (Value.shrWrap_m117C ((ℓ', γ) :: L)
              (.activatedResLoan α' τ_p' τ_c' β' X N)).VisibleAlong [.loan] :=
            Value.visibleAlong_cons.mpr ⟨_, rfl, Value.visibleAlong_nil _⟩
          exact Value.noRevSubj_shrWrapArl_m471B L T hcr
            ((Value.revPos_append_vis_m471B hv1 hr1 α₁ b T).mp hrp)
      | var | deref | cycle | bot | ifThenElse | field _ =>
          simp [Value.shrWrap_m117C, Value.childAt] at hc

/-! ### The subject correspondence at the same path -/

/-- Proof-only (round m471B): **every pinnable mutable borrow of `nt` at a visible or IFR position
    is one of `old` at the same path, with the same header** (round m466B's
    `Value.SubjBackT_m466B`, strengthened): pin path, pinnability and position carried back, with
    the same content, or strictly above the chain path `Pc` (`Pc = T ++ deref :: P₂`: crossed). -/
def Value.SubjBackR_m471B (old nt : Value) (Pc : PathElems) : Prop :=
  ∀ (T : PathElems) (H : Lifetime → Prop) (α₁ : Lifetime) (b : Bool) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w' : Value),
    Read nt T (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') → nt.PinAlong T → nt.PinnableAlong H T →
    nt.RevPos_m471B α₁ b T →
    ∃ w, Read old T (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ old.PinAlong T ∧ old.PinnableAlong H T ∧
      old.RevPos_m471B α₁ b T ∧ (w = w' ∨ ∃ P₂, Pc = T ++ .deref :: P₂)

/-- **A blocking node is a subject of nothing.** -/
theorem Value.subjBackR_block_m471B {old nt : Value} {Pc : PathElems} (hb : ∀ H, nt.PinBlocks H)
    (hm : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    Value.SubjBackR_m471B old nt Pc := by
  intro T H α₁ b ℓ α₀ α τ_p_0 τ_p w hrd hpa hpin hrp
  cases T with
  | nil => exact absurd (Read.det hrd (.base rfl rfl)).symm (hm _ _ _ _ _ _)
  | cons e T => exact (hpin [] e T nt rfl (.base rfl rfl) (hb H)).elim

/-- **Shared-loan wraps of an activated reserved loan have no visible or IFR subject.** -/
theorem Value.subjBackR_shrWrapArl_m471B {old N : Value} {α' β' : Option Lifetime}
    {τ_p' τ_c' X : BC.Ty} {Pc : PathElems} (L : List (LoanId × Option Lifetime)) :
    Value.SubjBackR_m471B old (Value.shrWrap_m117C L (.activatedResLoan α' τ_p' τ_c' β' X N)) Pc := by
  intro T H α₁ b ℓ α₀ α τ_p_0 τ_p w hrd hpa hpin hrp
  exact (Value.noRevSubj_shrWrapArl_m471B L T hrd hrp).elim

/-- **A write on a loan spine carries the correspondence of the written node.** -/
theorem Value.subjBackR_write_m471B {c c' old nt : Value} {P Pc : PathElems}
    (hw : Write c P nt c') (hr : Read c P old) (hsp : c.LoanSpineAlong false P)
    (hg : c.VariantsGuarded_m637)
    (hnt : Value.SubjBackR_m471B old nt Pc) : Value.SubjBackR_m471B c c' (P ++ Pc) := by
  intro U H α₁ b ℓ α₀ α τ_p_0 τ_p w' hrd hpa hpin hrp
  have hvP : c.VisibleAlong P := Value.LoanSpineAlong.visible_m471B P hsp hg
  have hvP' : c'.VisibleAlong P := (hw.visibleAlong_iff P (fun e S he => by
    have := congrArg List.length he
    simp at this)).mpr hvP
  by_cases hext : ∃ T, U = P ++ T
  · obtain ⟨T, rfl⟩ := hext
    have hrb : Read c' P nt := hw.readback
    obtain ⟨m, hm, hmT⟩ := Read.split hrd
    obtain rfl := Read.det hm hrb
    obtain ⟨w, h1, h2, h3, h4, h5⟩ := hnt T H α₁ b ℓ α₀ α τ_p_0 τ_p w' hmT
      (hpa.append_left hrb) (hpin.drop hrb) ((Value.revPos_append_vis_m471B hvP' hrb α₁ b T).mp hrp)
    have hpaP : c.PinAlong P :=
      Value.FoldedSpineAlong.pinAlong_m471B P (Value.LoanSpineAlong.foldedSpine P hsp)
    refine ⟨w, Read.append hr h1, h2.append_read hpaP hr,
      Value.PinnableAlong.append (Write.pinnable_self_back_m471B hw hr hpin.prefix_m471B) hr h3,
      (Value.revPos_append_vis_m471B hvP hr α₁ b T).mpr h4, ?_⟩
    rcases h5 with h5 | ⟨P₂, hP₂⟩
    · exact .inl h5
    · exact .inr ⟨P₂, by rw [hP₂, List.append_assoc]⟩
  · have hU : ∀ T, U ≠ P ++ T := fun T hT => hext ⟨T, hT⟩
    obtain ⟨m, hm, hrel⟩ := Write.read_back_nonext hw hr hU hrd
    have hpa₀ := hw.pinAlong_back hpa hU
    have hpin₀ := Write.pinnable_nonext_back_m471B hw hr hU hpin
    have hrp₀ := Write.revPos_nonext_m471B hw hr hU α₁ b hrp
    rcases hrel with rfl | ⟨T, hPT, hwT, -⟩
    · exact ⟨w', hm, hpa₀, hpin₀, hrp₀, .inl rfl⟩
    · cases T with
      | nil => exact (hU [] (by simp [hPT])).elim
      | cons e S =>
          obtain ⟨w, rfl, -, rfl⟩ := Write.cons_inv_mutBorrow hwT
          exact ⟨w, hm, hpa₀, hpin₀, hrp₀, .inr ⟨S ++ Pc, by rw [hPT]; simp⟩⟩

/-- **A position entering an ADT field, split at the field** (its mode inside the field, and its
    rebuild from any other field value at the same index, the kind and hidden list kept). -/
theorem Value.revPos_adt_split_m471B {T : String} {n : Nat} {cons : Bool} {hd : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {j : Nat} {U : PathElems} {α₁ : Lifetime} {b : Bool} {c : Value} (hc : vs[j]? = some c)
    (h : (Value.adt T n cons hd τs vs ηs ζ φ).RevPos_m471B α₁ b (.field j :: U)) :
    ∃ b', c.RevPos_m471B α₁ b' U ∧ ∀ (hd₀ : Option AdtHeader) (τs₀ : List BC.Ty) (vs₀ : List Value)
      (c₀ : Value), vs₀[j]? = some c₀ → c₀.RevPos_m471B α₁ b' U →
      (Value.adt T n cons hd₀ τs₀ vs₀ ηs ζ φ).RevPos_m471B α₁ b (.field j :: U) := by
  cases b with
  | true =>
      obtain ⟨hcons, c₁, hc₁, hv₁⟩ := Value.visibleAlong_adt_field_m471B.mp h
      obtain rfl : c₁ = c := Option.some.inj (hc₁.symm.trans hc)
      exact ⟨true, hv₁, fun hd₀ τs₀ vs₀ c₀ hc₀ h₀ =>
        Value.visibleAlong_adt_field_m471B.mpr ⟨hcons, c₀, hc₀, h₀⟩⟩
  | false =>
      obtain ⟨c₁, hc₁, h₁⟩ := Value.ifrAlong_adt_field_m471B.mp h
      obtain rfl : c₁ = c := Option.some.inj (hc₁.symm.trans hc)
      rcases h₁ with ⟨hcons, hη, hv₁⟩ | hi₁
      · exact ⟨true, hv₁, fun hd₀ τs₀ vs₀ c₀ hc₀ h₀ =>
          Value.ifrAlong_adt_field_m471B.mpr ⟨c₀, hc₀, .inl ⟨hcons, hη, h₀⟩⟩⟩
      · exact ⟨false, hi₁, fun hd₀ τs₀ vs₀ c₀ hc₀ h₀ =>
          Value.ifrAlong_adt_field_m471B.mpr ⟨c₀, hc₀, .inr h₀⟩⟩

/-- **The correspondence lifts through a field of an ADT value** whose other fields, hidden list
    and kind are kept (the header's type arguments may change). -/
theorem Value.subjBackR_adtField_m471B {T : String} {n : Nat} {cons : Bool}
    {hd : Option AdtHeader} {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length) {f' : Value}
    {Pc : PathElems} (hf : Value.SubjBackR_m471B vs[k] f' Pc) :
    Value.SubjBackR_m471B (.adt T n cons hd τs vs ηs ζ φ)
      (.adt T n cons hd τs' (vs.set k f') ηs ζ φ) (.field k :: Pc) := by
  intro U H α₁ b ℓ α₀ α τ_p_0 τ_p w' hrd hpa hpin hrp
  cases U with
  | nil => cases Read.det hrd (.base rfl rfl)
  | cons e U =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hrd
      cases e with
      | field j =>
          simp only [Value.childAt] at hc
          obtain ⟨d', hd', hpd⟩ := Value.pinAlong_cons.mp hpa
          simp only [Value.pinChildAt] at hd'
          rw [hc] at hd'
          cases hd'
          have hnb : ¬ (Value.adt T n cons hd τs vs ηs ζ φ).PinBlocks H := by
            have h0 := hpin [] (.field j) U _ rfl (.base rfl rfl)
            simpa [Value.PinBlocks, Value.ownHidden, Value.foldInfo] using h0
          have hpinc : c.PinnableAlong H U := hpin.cons_inv (by simpa [Value.childAt] using hc)
          have hpinK : ∀ (x : Value), Read (.adt T n cons hd τs vs ηs ζ φ) [.field j] x →
              (Value.adt T n cons hd τs vs ηs ζ φ).PinnableAlong H [.field j] :=
            fun x _ P₁ e P₂ y hP hy => by
              cases P₁ with
              | nil =>
                  cases Read.det hy (.base rfl rfl)
                  exact hnb
              | cons q P₁ => simp at hP
          obtain ⟨b', hrp', hreb⟩ := Value.revPos_adt_split_m471B hc hrp
          by_cases hjk : j = k
          · subst hjk
            rw [List.getElem?_set_self hk, Option.some.injEq] at hc
            subst hc
            obtain ⟨w, h1, h2, h3, h4, h5⟩ := hf U H α₁ b' ℓ α₀ α τ_p_0 τ_p w' hcr hpd hpinc hrp'
            have hrk : Read (.adt T n cons hd τs vs ηs ζ φ) [.field j] vs[j] :=
              Read.cons_iff.mpr ⟨vs[j], by simp [Value.childAt, hk], .base rfl rfl⟩
            refine ⟨w, Read.cons_iff.mpr ⟨vs[j], by simp [Value.childAt, hk], h1⟩,
              ⟨vs[j], by simp [Value.pinChildAt, hk], h2⟩,
              Value.PinnableAlong.append (Q := [.field j]) (hpinK _ hrk) hrk h3,
              hreb hd τs vs vs[j] (List.getElem?_eq_getElem hk) h4, ?_⟩
            rcases h5 with h5 | ⟨P₂, hP₂⟩
            · exact .inl h5
            · exact .inr ⟨P₂, by rw [hP₂]; rfl⟩
          · rw [List.getElem?_set_ne (Ne.symm hjk)] at hc
            have hrk : Read (.adt T n cons hd τs vs ηs ζ φ) [.field j] c :=
              Read.cons_iff.mpr ⟨c, by simpa [Value.childAt] using hc, .base rfl rfl⟩
            exact ⟨w', Read.cons_iff.mpr ⟨c, by simpa [Value.childAt] using hc, hcr⟩,
              ⟨c, by simpa [Value.pinChildAt] using hc, hpd⟩,
              Value.PinnableAlong.append (Q := [.field j]) (hpinK _ hrk) hrk hpinc,
              hreb hd τs vs c hc hrp', .inl rfl⟩
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc

/-- **The correspondence lifts through the content of an activated reserved borrow** (its stored
    current may change; round m543A: its stored future too). -/
theorem Value.subjBackR_arb_m471B {a β : Option Lifetime} {τ_p τ_p' τ_f τ_f' : BC.Ty}
    {c c' : Value} {Pc : PathElems} (hf : Value.SubjBackR_m471B c c' Pc) :
    Value.SubjBackR_m471B (.activatedResBorrow a τ_p β τ_f c) (.activatedResBorrow a τ_p' β τ_f' c')
      (.loan :: Pc) := by
  intro U H α₁ b ℓ α₀ α τ_p_0 τ_p₀ w' hrd hpa hpin hrp
  cases U with
  | nil => cases Read.det hrd (.base rfl rfl)
  | cons e U =>
      obtain ⟨d, hd, hcr⟩ := Read.cons_iff.mp hrd
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hd
          subst hd
          obtain ⟨d', hd', hpd⟩ := Value.pinAlong_cons.mp hpa
          simp only [Value.pinChildAt, Option.some.injEq] at hd'
          subst hd'
          cases b with
          | true =>
              obtain ⟨c₁, hc₁, -⟩ := Value.visibleAlong_cons.mp hrp
              simp [Value.visibleChildAt] at hc₁
          | false =>
              obtain ⟨w, h1, h2, h3, h4, h5⟩ := hf U H α₁ false ℓ α₀ α τ_p_0 τ_p₀ w' hcr hpd
                (hpin.cons_inv rfl) (Value.ifrAlong_arb_m471B.mp hrp)
              have hrk : Read (.activatedResBorrow a τ_p β τ_f c) [.loan] c := Read.arbLoan_m428B
              refine ⟨w, Read.cons_iff.mpr ⟨c, rfl, h1⟩, ⟨c, rfl, h2⟩,
                Value.PinnableAlong.append (Q := [.loan])
                  (fun P₁ e P₂ y hP hy => by
                    cases P₁ with
                    | nil =>
                        cases Read.det hy (.base rfl rfl)
                        simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo]
                    | cons q P₁ => simp at hP) hrk h3,
                Value.ifrAlong_arb_m471B.mpr h4, ?_⟩
              rcases h5 with h5 | ⟨P₂, hP₂⟩
              · exact .inl h5
              · exact .inr ⟨P₂, by rw [hP₂]; rfl⟩
      | var | deref | cycle | bot | ifThenElse | field _ => simp [Value.childAt] at hd

/-- A blocking leaf written on a loan spine of a field. -/
theorem Value.subjBackR_leafBlock_m471B {T : String} {n : Nat} {cons : Bool}
    {hd : Option AdtHeader} {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length) {f' old nt : Value}
    {P : PathElems} (hP : vs[k].LoanSpineAlong false P) (hrc : Read vs[k] P old)
    (hwP : Write vs[k] P nt f') (hg : vs[k].VariantsGuarded_m637) (hb : ∀ H, nt.PinBlocks H)
    (hm : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    Value.SubjBackR_m471B (.adt T n cons hd τs vs ηs ζ φ)
      (.adt T n cons hd τs' (vs.set k f') ηs ζ φ) (.field k :: P) := by
  have h := Value.subjBackR_write_m471B hwP hrc hP hg
    (Value.subjBackR_block_m471B (old := old) (Pc := []) hb hm)
  rw [List.append_nil] at h
  exact Value.subjBackR_adtField_m471B hk h

/-- Shared-loan wraps of an activated reserved loan written on a loan spine of a field (ARL-LIFT). -/
theorem Value.subjBackR_leafArl_m471B {T : String} {n : Nat} {cons : Bool}
    {hd : Option AdtHeader} {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length) {f' N : Value}
    {P : PathElems} {α' β' : Option Lifetime} {τ_p' τ_c' X : BC.Ty}
    (L : List (LoanId × Option Lifetime)) (hP : vs[k].LoanSpineAlong false P)
    (hrc : Read vs[k] P N)
    (hwP : Write vs[k] P (Value.shrWrap_m117C L (.activatedResLoan α' τ_p' τ_c' β' X N)) f')
    (hg : vs[k].VariantsGuarded_m637) :
    Value.SubjBackR_m471B (.adt T n cons hd τs vs ηs ζ φ)
      (.adt T n cons hd τs' (vs.set k f') ηs ζ φ) (.field k :: P) := by
  have h := Value.subjBackR_write_m471B hwP hrc hP hg
    (Value.subjBackR_shrWrapArl_m471B (old := N) (Pc := []) L)
  rw [List.append_nil] at h
  exact Value.subjBackR_adtField_m471B hk h

/-- **The subjects of a W chain's result are its source's**, at the same paths, with the chain's
    crossings. -/
theorem Value.RaiseWrap.subjBackR_m471B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {K K' c : Value} {P : PathElems} {lf : Value.WrapLeaf}
    (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) : Value.SubjBackR_m471B K K' P := by
  induction h with
  | leafBot hk _ _ _ hw hP hrc hwP =>
      exact Value.subjBackR_leafBlock_m471B hk hP hrc hwP
        (hw.variantsGuarded_m638.adtField_m638 hk) (fun _ => by simp [Value.PinBlocks])
        (fun _ _ _ _ _ _ he => by cases he)
  | leafVml hk _ _ _ hw hP hrc hwP =>
      exact Value.subjBackR_leafBlock_m471B hk hP hrc hwP
        (hw.variantsGuarded_m638.adtField_m638 hk) (fun _ => by simp [Value.PinBlocks])
        (fun _ _ _ _ _ _ he => by cases he)
  | leafRes hk _ _ _ hw hP hrc hwP =>
      exact Value.subjBackR_leafBlock_m471B hk hP hrc hwP
        (hw.variantsGuarded_m638.adtField_m638 hk) (fun _ => by simp [Value.PinBlocks])
        (fun _ _ _ _ _ _ he => by cases he)
  | leafArl hk _ _ _ hw hP hrc hwP =>
      exact Value.subjBackR_leafArl_m471B hk [] hP hrc hwP (hw.variantsGuarded_m638.adtField_m638 hk)
  | step hk _ _ _ hw hR hrK _ hwR _ _ _ ih =>
      exact Value.subjBackR_adtField_m471B hk (Value.subjBackR_write_m471B hwR hrK hR
        (hw.variantsGuarded_m638.adtField_m638 hk) ih)

/-- **The subjects of a RAISE-DR chain's result are its source's**, at the same paths, with the
    chain's crossings. -/
theorem Value.RaiseDR_m385I.subjBackR_m471B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {K K' : Value} {P : PathElems} {C : Value}
    (h : Value.RaiseDR_m385I D Δ Γ Α K K' P C) : Value.SubjBackR_m471B K K' P := by
  induction h with
  | leafDR hk _ _ _ hw hP hrC hwP =>
      exact Value.subjBackR_leafBlock_m471B hk hP hrC hwP
        (hw.variantsGuarded_m638.adtField_m638 hk) (fun _ => by simp [Value.PinBlocks])
        (fun _ _ _ _ _ _ he => by cases he)
  | step hk _ _ _ hw hR hrK _ hwR _ ih =>
      exact Value.subjBackR_adtField_m471B hk (Value.subjBackR_write_m471B hwR hrK hR
        (hw.variantsGuarded_m638.adtField_m638 hk) ih)
  | arbLeaf _ _ hw hP hrC hwP =>
      have h := Value.subjBackR_write_m471B hwP hrC hP hw.variantsGuarded_m638.arb_m638
        (Value.subjBackR_block_m471B (Pc := []) (fun _ => by simp [Value.PinBlocks])
          (fun _ _ _ _ _ _ he => by cases he))
      rw [List.append_nil] at h
      exact Value.subjBackR_arb_m471B h
  | arbStep _ _ hw hR hrK _ hwR _ ih =>
      exact Value.subjBackR_arb_m471B (Value.subjBackR_write_m471B hwR hrK hR
        hw.variantsGuarded_m638.arb_m638 ih)
  | arbLeafA _ _ _ hw hP hrC hleaf hwP =>
      have h := Value.subjBackR_write_m471B hwP hrC hP hw.variantsGuarded_m638.arb_m638
        (Value.subjBackR_block_m471B (Pc := []) hleaf.pinBlocks hleaf.ne_mb)
      rw [List.append_nil] at h
      exact Value.subjBackR_arb_m471B h

/-- **An IFR position through an opaque node** read at `Q`: the node is entered, and the position
    is IFR inside it. -/
theorem Value.ifrAlong_opaque_split_m471B {v K : Value} {Q U : PathElems} {α₀ : Lifetime}
    (h : v.IFRAlong_m471B α₀ (Q ++ U)) (hr : Read v Q K) (hop : ∀ e, K.visibleChildAt e = none)
    (hU : U ≠ []) : v.RevealableAlong Q ∧ K.IFRAlong_m471B α₀ U := by
  obtain ⟨A, k, S, Tau, m, hd, τs, υs, ηs, ζ, φ, υ, hPe, hA, hrA, hη, hυ, hS⟩ := h
  rcases List.append_eq_append_iff.mp hPe with ⟨a', rfl, hU'⟩ | ⟨c', hQ, hfk⟩
  · obtain ⟨hQ, hA'⟩ := Value.RevealableAlong.split_m471B Q hA hr
    obtain ⟨m', hm', hrA'⟩ := Read.split hrA
    obtain rfl := Read.det hm' hr
    exact ⟨hQ, a', k, S, Tau, m, hd, τs, υs, ηs, ζ, φ, υ, hU', hA', hrA', hη, hυ, hS⟩
  · cases c' with
    | nil =>
        simp only [List.append_nil] at hQ
        subst hQ
        obtain rfl := Read.det hrA hr
        simp only [List.nil_append] at hfk
        exact ⟨hA, [], k, S, Tau, m, hd, τs, υs, ηs, ζ, φ, υ, hfk.symm,
          Value.revealableAlong_nil _, .base rfl rfl, hη, hυ, hS⟩
    | cons e c'' =>
        exfalso
        simp only [List.cons_append, List.cons.injEq] at hfk
        obtain ⟨rfl, rfl⟩ := hfk
        subst hQ
        obtain ⟨y, hy, hrK⟩ := Read.split hr
        obtain rfl := Read.det hy hrA
        obtain ⟨z, hz, hzK⟩ := Read.cons_iff.mp hrK
        simp only [Value.childAt] at hz
        rw [hυ] at hz
        obtain rfl := Option.some.inj hz
        obtain ⟨-, hvK⟩ := (Read.visibleAlong_append hzK U).mp hS
        obtain ⟨e₁, U₁, rfl⟩ := List.exists_cons_of_ne_nil hU
        obtain ⟨d, hd', -⟩ := Value.visibleAlong_cons.mp hvK
        rw [hop e₁] at hd'
        cases hd'

/-- **An IFR position inside a node read at a revealable path.** -/
theorem Value.ifrAlong_join_m471B {v K : Value} {Q U : PathElems} {α₀ : Lifetime}
    (hQ : v.RevealableAlong Q) (hr : Read v Q K) (h : K.IFRAlong_m471B α₀ U) :
    v.IFRAlong_m471B α₀ (Q ++ U) := by
  obtain ⟨A, k, S, Tau, m, hd, τs, υs, ηs, ζ, φ, υ, hU, hA, hrA, hη, hυ, hS⟩ := h
  exact ⟨Q ++ A, k, S, Tau, m, hd, τs, υs, ηs, ζ, φ, υ, by rw [hU, List.append_assoc],
    Value.RevealableAlong.append_m140D Q hQ hr hA, Read.append hr hrA, hη, hυ, hS⟩

/-- **The crossing fact of a gated walk step at a crossed subject** (copy of round m466B's
    `Value.WalkCrossTracked.hx_m466B`, upstream of the dispatcher): a pinnable subject crossed
    inside the anchor (hidden unprotected, not inside a fold hiding its chain) is selected by the
    walk's gate, so its crossing fact keeps (R). -/
theorem Value.WalkCrossTracked.hx_m471B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω : Env} {i : Nat} {root K K' : Value} {Q Pc : PathElems}
    (hKmb : ∀ ℓ α₀ α τ_p_0 τ_p w, K ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hg : Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q) K K' Pc) :
    ∀ (T P₂ : PathElems) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty) (w w' : Value),
      Pc = T ++ .deref :: P₂ → Read K T (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) →
      Read K' T (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w') → α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω →
      ¬ Ω.InsideFoldedHidingChain ⟨i, Q ++ T⟩ α₀ →
      HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p → HasType D Δ (Env.hctx Γ Ω) ∅ w' τ_p := by
  intro T P₂ ℓ α₀ α τ_p_0 τ_p w w' hP hr hr' hα hnh hR
  cases T with
  | nil => exact absurd (Read.det (.base rfl rfl) hr) (hKmb _ _ _ _ _ _)
  | cons e S =>
      have hsel : Env.WalkGate D Γ Tr Ω i root Q α₀ (some α) :=
        Env.WalkGate.of_fks_m440B (e := e) (S := S) (.inl hα) hnh
      exact hg (e :: S) P₂ ℓ α₀ (some α) τ_p_0 τ_p w w' hP hr hr' hsel _
        (BC.Ctx.Le.refl _) hR

/-! ### The cover's carry, located -/

/-- Proof-only (round m471B): **G_vis** — a node at a VISIBLE prefix of `P` is dead-good in `G`
    (the second disjunct of `Env.TrigCovAt_m466B`). -/
def Env.TrigGVis_m471B (D : BC.DeclCtx) (Δ : TyVarCtx) (G : BC.LftCtx) (root : Value)
    (P : PathElems) : Prop :=
  ∃ (Q₀ R₀ : PathElems) (n : Value), P = Q₀ ++ R₀ ∧ root.VisibleAlong Q₀ ∧ Read root Q₀ n ∧
    BC.Ty.DeadGood_m256A D Δ.toBC G n.toBC

/-- Proof-only (round m537A, m534I's `Env.TrigRVis_m534`): **R_vis** — a node at a VISIBLE prefix of
    `P` is res-good in `G` (the second component of `Env.TrigCovAt_m466B`). -/
def Env.TrigRVis_m537 (D : BC.DeclCtx) (Δ : TyVarCtx) (G : BC.LftCtx) (root : Value)
    (P : PathElems) : Prop :=
  ∃ (Q₀ R₀ : PathElems) (n : Value), P = Q₀ ++ R₀ ∧ root.VisibleAlong Q₀ ∧ Read root Q₀ n ∧
    BC.Ty.ResGood_m504B D Δ.toBC G n.toBC

/-- Proof-only (round m537A): **the visible nodes above `P` carried from `root` to `root'`**, each
    with the same BC view (what a located walk step gives; it carries G_vis and R_vis). -/
def Env.VisCarry_m537 (root root' : Value) (P : PathElems) : Prop :=
  ∀ (Q₀ R₀ : PathElems) (n : Value), P = Q₀ ++ R₀ → root.VisibleAlong Q₀ → Read root Q₀ n →
    ∃ n', root'.VisibleAlong Q₀ ∧ Read root' Q₀ n' ∧ n'.toBC = n.toBC

theorem Env.VisCarry_m537.refl (root : Value) (P : PathElems) : Env.VisCarry_m537 root root P :=
  fun _ _ n _ hv hr => ⟨n, hv, hr, rfl⟩

theorem Env.VisCarry_m537.gvis {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx} {root root' : Value}
    {P : PathElems} (h : Env.VisCarry_m537 root root' P) (hg : Env.TrigGVis_m471B D Δ G root P) :
    Env.TrigGVis_m471B D Δ G root' P := by
  obtain ⟨Q₀, R₀, n, hPQ, hvis, hrn, hdg⟩ := hg
  obtain ⟨n', hv', hr', he⟩ := h Q₀ R₀ n hPQ hvis hrn
  exact ⟨Q₀, R₀, n', hPQ, hv', hr', he ▸ hdg⟩

theorem Env.VisCarry_m537.rvis {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx} {root root' : Value}
    {P : PathElems} (h : Env.VisCarry_m537 root root' P) (hg : Env.TrigRVis_m537 D Δ G root P) :
    Env.TrigRVis_m537 D Δ G root' P := by
  obtain ⟨Q₀, R₀, n, hPQ, hvis, hrn, hdg⟩ := hg
  obtain ⟨n', hv', hr', he⟩ := h Q₀ R₀ n hPQ hvis hrn
  exact ⟨Q₀, R₀, n', hPQ, hv', hr', he ▸ hdg⟩

/-- Proof-only (round m471B): **the anchored location `⟨i, Q⟩`, chain `Pc`, crosses no failing
    subject without G_vis** — every IFR subject of the cover at `Q ++ T` with `Pc = T ++ deref :: P₂`
    in the binding `i` that fails (R) has G_vis. -/
def Env.CrossSafe_m471B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat)
    (Q Pc : PathElems) : Prop :=
  ∀ (T P₂ : PathElems) (x : String) (root : Value) (ℓ : LoanId) (α₀ α : Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value), Pc = T ++ .deref :: P₂ →
    Env.TrigSubj_m466B Γ Ω ⟨i, Q ++ T⟩ x root ℓ α₀ α τ_p_0 τ_p w →
    Ω.InsideFoldedRevealable_m140D ⟨i, Q ++ T⟩ α₀ → ¬ HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p →
    Env.TrigGVis_m471B D Δ (Env.hctx Γ Ω) root (Q ++ T)

/-- Proof-only (round m471B): **the location `⟨i, L⟩` crosses no failing subject without G_vis**
    (full-path form) — every IFR subject at a `deref`-prefix of `L` in the binding `i` that fails
    (R) has G_vis. -/
def Env.CrossSafeF_m471B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat)
    (L : PathElems) : Prop :=
  ∀ (Z P₂ : PathElems) (x : String) (root : Value) (ℓ : LoanId) (α₀ α : Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value), L = Z ++ .deref :: P₂ →
    Env.TrigSubj_m466B Γ Ω ⟨i, Z⟩ x root ℓ α₀ α τ_p_0 τ_p w →
    Ω.InsideFoldedRevealable_m140D ⟨i, Z⟩ α₀ → ¬ HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p →
    Env.TrigGVis_m471B D Δ (Env.hctx Γ Ω) root Z

/-- The full-path form gives the anchored one. -/
theorem Env.CrossSafeF_m471B.anchored {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {Q Pc : PathElems} (h : Env.CrossSafeF_m471B D Δ Γ Ω i (Q ++ Pc)) :
    Env.CrossSafe_m471B D Δ Γ Ω i Q Pc :=
  fun T P₂ x root ℓ α₀ α τ_p_0 τ_p w hP hs hi hR =>
    h (Q ++ T) P₂ x root ℓ α₀ α τ_p_0 τ_p w (by rw [hP]; simp) hs hi hR

/-- A safe full location is safe at every prefix. -/
theorem Env.CrossSafeF_m471B.prefix {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {L Y : PathElems} (h : Env.CrossSafeF_m471B D Δ Γ Ω i (L ++ Y)) :
    Env.CrossSafeF_m471B D Δ Γ Ω i L :=
  fun Z P₂ x root ℓ α₀ α τ_p_0 τ_p w hL hs hi hR =>
    h Z (P₂ ++ Y) x root ℓ α₀ α τ_p_0 τ_p w (by rw [hL]; simp) hs hi hR

/-- Proof-only (round m471B): **every IFR subject after the step `Ω ⇝ Ω'` is one before**, at the
    same position, its G_vis carried forward, with the same content view, or crossed inside the
    step's anchor `⟨i, Q⟩` along its chain `Pc` (at `Q ++ T`, `Pc = T ++ deref :: P₂`) with (R)
    carried forward. Round m537A: the visible nodes above the subject are carried with their BC
    views (`Env.VisCarry_m537`, which carries G_vis and R_vis). -/
def Env.MemberBack_m471B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) (i : Nat)
    (Q Pc : PathElems) : Prop :=
  ∀ (π : Path) (x' : String) (root' : Value) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w' : Value), Env.TrigSubj_m466B Γ Ω' π x' root' ℓ α₀ α τ_p_0 τ_p w' →
    Ω'.InsideFoldedRevealable_m140D π α₀ →
    ∃ (x : String) (root w : Value), Env.TrigSubj_m466B Γ Ω π x root ℓ α₀ α τ_p_0 τ_p w ∧
      Ω.InsideFoldedRevealable_m140D π α₀ ∧
      Env.VisCarry_m537 root root' π.projs ∧
      (w'.toBC = w.toBC ∨ (π.pos = i ∧ (∃ T P₂, π.projs = Q ++ T ∧ Pc = T ++ .deref :: P₂) ∧
        (HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p → HasType D Δ (Env.hctx Γ Ω') ∅ w' τ_p)))

/-- A safe anchored location is safe at every prefix of its chain. -/
theorem Env.CrossSafe_m471B.prefix {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {Q Pc Y : PathElems} (h : Env.CrossSafe_m471B D Δ Γ Ω i Q (Pc ++ Y)) :
    Env.CrossSafe_m471B D Δ Γ Ω i Q Pc :=
  fun T P₂ x root ℓ α₀ α τ_p_0 τ_p w hP hs hi hR =>
    h T (P₂ ++ Y) x root ℓ α₀ α τ_p_0 τ_p w (by rw [hP]; simp) hs hi hR

/-- (R) depends on the content's BC view only. -/
theorem HasType.toBC_eq_m471B {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx} {Α : BC.LftSet}
    {w w' : Value} {τ : BC.Ty} (h : w'.toBC = w.toBC) (hw : HasType D Δ G Α w τ) :
    HasType D Δ G Α w' τ := by
  unfold HasType at hw ⊢
  rw [h]
  exact hw

/-- **The trigger cover across a located step at a safe location** (round m471B). -/
theorem Env.TrigCov_m466B.memberBack_m471B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {i : Nat} {Q Pc : PathElems} (h : Env.TrigCov_m466B D Δ Γ Ω)
    (hm : Env.MemberBack_m471B D Δ Γ Ω Ω' i Q Pc) (hs : Env.CrossSafe_m471B D Δ Γ Ω i Q Pc)
    (hK : Env.hctx Γ Ω' = Env.hctx Γ Ω) : Env.TrigCov_m466B D Δ Γ Ω' := by
  intro π x' root' ℓ α₀ α τ_p_0 τ_p w' hs' hifr'
  obtain ⟨x, root, w, hs₀, hifr, hg, hrel⟩ := hm π x' root' ℓ α₀ α τ_p_0 τ_p w' hs' hifr'
  rw [hK]
  rcases hrel with heq | ⟨hpos, hL, hR⟩
  · rcases h π x root ℓ α₀ α τ_p_0 τ_p w hs₀ hifr with hR₀ | ⟨hgv, hrv⟩
    · exact .inl (HasType.toBC_eq_m471B heq hR₀)
    · exact .inr ⟨hg.gvis hgv, hg.rvis hrv⟩
  · rw [hK] at hR
    by_cases hRw : HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p
    · exact .inl (hR hRw)
    · /- the crossed subject failed (R) before: its G_vis is the safe location's, its R_vis the
         cover's (round m537A: the cover has no F_M disjunct, so it gives both) -/
      obtain ⟨T, P₂, hπT, hPc⟩ := hL
      obtain ⟨p, Pπ⟩ := π
      simp only at hpos hπT
      subst hpos hπT
      rcases h ⟨_, Q ++ T⟩ x root ℓ α₀ α τ_p_0 τ_p w hs₀ hifr with hR₀ | ⟨-, hrv⟩
      · exact absurd hR₀ hRw
      · exact .inr ⟨hg.gvis (hs T P₂ x root ℓ α₀ α τ_p_0 τ_p w hPc hs₀ hifr hRw), hg.rvis hrv⟩

/-- **Under the cover every location is safe** (round m537A; m535I's `Env.TrigCovG_m535I.crossSafeF`,
    `reports/bc3-wI-m535.md` cp. 3): a failing IFR subject has G_vis (the cover has no F_M
    disjunct). -/
theorem Env.TrigCov_m466B.crossSafeF_m537 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (h : Env.TrigCov_m466B D Δ Γ Ω) (i : Nat) (L : PathElems) :
    Env.CrossSafeF_m471B D Δ Γ Ω i L := by
  intro Z P₂ x root ℓ α₀ α τ_p_0 τ_p w _ hs hi hR
  rcases h ⟨i, Z⟩ x root ℓ α₀ α τ_p_0 τ_p w hs hi with hR' | ⟨hg, -⟩
  · exact absurd hR' hR
  · exact hg

theorem Env.TrigCov_m466B.crossSafe_m537 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (h : Env.TrigCov_m466B D Δ Γ Ω) (i : Nat) (Q Pc : PathElems) :
    Env.CrossSafe_m471B D Δ Γ Ω i Q Pc :=
  (h.crossSafeF_m537 i (Q ++ Pc)).anchored

/-- **A located rewrite of one opaque anchor keeping its BC view** (round m471B; round m466B's
    `Env.TrigCov_m466B.anchor` restated): `K ↦ K'` at the folded spine `Q` of binding `i`, both
    opaque, with the same-path correspondence `Value.SubjBackR_m471B K K' Pc` and the gate's
    crossing fact (`hx`), is located at `⟨i, Q ++ Pc⟩`. -/
theorem Env.memberBack_anchor_m471B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {x₀ : String} {root out K K' : Value} {Q Pc : PathElems}
    (hget : Ω.bindings[i]? = some (.named x₀, root)) (hfs : root.FoldedSpineAlong Q)
    (hr : Read root Q K) (hw : Write root Q K' out) (hbc : K'.toBC = K.toBC)
    (hop : ∀ e, K.visibleChildAt e = none) (hop' : ∀ e, K'.visibleChildAt e = none)
    (hsb : Value.SubjBackR_m471B K K' Pc)
    (hx : ∀ (T P₂ : PathElems) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty) (w w' : Value),
      Pc = T ++ .deref :: P₂ → Read K T (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) →
      Read K' T (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w') → α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω →
      ¬ Ω.InsideFoldedHidingChain ⟨i, Q ++ T⟩ α₀ →
      HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p → HasType D Δ (Env.hctx Γ Ω) ∅ w' τ_p)
    (hhid : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hanc : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.MemberBack_m471B D Δ Γ Ω (Ω.update i out) i Q Pc := by
  have hK'mb : ∀ ℓ α₀ α τ_p_0 τ_p w, K' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
    intro ℓ α₀ α τ_p_0 τ_p w he
    have h0 := hop' .deref
    rw [he] at h0
    cases h0
  intro π x root' ℓ α₀ α τ_p_0 τ_p w' hs hifr'
  obtain ⟨hcur, hget', hrr, hpa, hal, hα₀, hα₀p⟩ := hs
  have hP : Env.prot Γ (Ω.update i out) = Env.prot Γ Ω := Env.prot_congr_perm rfl hanc
  have hch : Env.chain (Ω.update i out) α₀ = Env.chain Ω α₀ :=
    Env.chain_congr_perm hhid hanc α₀
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω := Env.hctx_congr hhid hanc
  rw [hK]
  rw [hP] at hα₀p
  rw [hhid α₀] at hα₀
  rw [hch] at hal
  have hcur' : ¬ Ω.OutsideCurFrame π := by
    unfold Env.OutsideCurFrame at hcur ⊢
    rwa [Env.curFrame_bindings_length_update] at hcur
  have hget'' := hget'
  rw [Env.bindings_update Ω i out hget] at hget'
  by_cases hπi : π.pos = i
  · rw [hπi, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hget'
    simp only [Option.some.injEq, Prod.mk.injEq, BC.Binder.named.injEq] at hget'
    obtain ⟨rfl, rfl⟩ := hget'
    have hget₀ : Ω.bindings[π.pos]? = some (.named x₀, root) := hπi ▸ hget
    have hifrV' := (Env.ifr_iff_m471B hget'').mp hifr'
    by_cases hext : ∃ U, π.projs = Q ++ U
    · /- the subject inside the rewritten anchor -/
      obtain ⟨U, hU⟩ := hext
      have hπe : π = ⟨π.pos, Q ++ U⟩ := by
        obtain ⟨p, P⟩ := π
        simp only at hU
        rw [hU]
      rw [hU] at hrr hpa hal hifrV'
      rw [hπe]
      have hrb : Read out Q K' := hw.readback
      obtain ⟨m, hm, hmU⟩ := Read.split hrr
      obtain rfl := Read.det hm hrb
      have hU0 : U ≠ [] := by
        rintro rfl
        exact hK'mb _ _ _ _ _ _ (Read.det (.base rfl rfl) hmU)
      obtain ⟨hrvQ', hifrK'⟩ := Value.ifrAlong_opaque_split_m471B hifrV' hrb hop' hU0
      obtain ⟨w, h1, h2, h3, h4, h5⟩ := hsb U _ α₀ false ℓ α₀ (some α) τ_p_0 τ_p w' hmU
        (hpa.append_left hrb) (hal.drop hrb) hifrK'
      have hpaQ : root.PinAlong Q := Value.FoldedSpineAlong.pinAlong_m471B Q hfs
      have hpinQ := Write.pinnable_self_back_m471B hw hr hal.prefix_m471B
      have hrvQ : root.RevealableAlong Q :=
        (hw.revealableAlong_iff Q (fun e S he => by
          have := congrArg List.length he
          simp at this)).mp hrvQ'
      have hs₀ : Env.TrigSubj_m466B Γ Ω ⟨π.pos, Q ++ U⟩ x₀ root ℓ α₀ α τ_p_0 τ_p w :=
        ⟨hcur', hget₀, Read.append hr h1, h2.append_read hpaQ hr,
          Value.PinnableAlong.append hpinQ hr h3, hα₀, hα₀p⟩
      have hifr₀ : Ω.InsideFoldedRevealable_m140D ⟨π.pos, Q ++ U⟩ α₀ :=
        (Env.ifr_iff_m471B (π := ⟨π.pos, Q ++ U⟩) hget₀).mpr
          (Value.ifrAlong_join_m471B hrvQ hr h4)
      /- a visible prefix of a path through `K` is at or above `K` -/
      have hg : Env.VisCarry_m537 root out (Q ++ U) := by
        intro Q₀ R₀ n hPQ hvis hrn
        have hQ₀ : ∀ e S, Q₀ ≠ Q ++ e :: S := by
          intro e S hQS
          rw [hQS] at hvis
          obtain ⟨-, hvK⟩ := (Read.visibleAlong_append hr _).mp hvis
          obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp hvK
          rw [hop e] at hc
          cases hc
        obtain ⟨n', hrn', hnn⟩ := Write.read_fwd_bc_m471B hw hr hbc hQ₀ hrn
        exact ⟨n', (hw.visibleAlong_iff Q₀ hQ₀).mpr hvis, hrn', hnn⟩
      refine ⟨x₀, root, w, hs₀, hifr₀, hg, ?_⟩
      rcases h5 with rfl | ⟨P₂, hP₂⟩
      · exact .inl rfl
      · refine .inr ⟨hπi, ⟨U, P₂, rfl, hP₂⟩, ?_⟩
        have hnh : ¬ Ω.InsideFoldedHidingChain ⟨i, Q ++ U⟩ α₀ := by
          have := Value.PinnableAlong.not_ifhc_m437A (π := ⟨π.pos, Q ++ U⟩) hget₀
            (Value.PinnableAlong.append hpinQ hr h3)
          rwa [hπi] at this
        exact hx U P₂ ℓ α₀ α τ_p_0 τ_p w w' hP₂ h1 hmU
          (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hα₀, hα₀p⟩) hnh
    · /- the subject outside: unchanged, or crossed above the anchor -/
      have hS : ∀ U, π.projs ≠ Q ++ U := fun U hU => hext ⟨U, hU⟩
      obtain ⟨m, hm₀, hrel⟩ := Write.read_back_nonext hw hr hS hrr
      obtain ⟨w, rfl, hwrel⟩ := Value.WrapRel.mutBorrow_back (nt := K') (v_a := K)
        (hrel.imp_right fun ⟨T, _, hwT, hrT⟩ => ⟨T, hwT, hrT⟩) hK'mb rfl
      have hifrV := Write.revPos_nonext_m471B hw hr hS α₀ false hifrV'
      refine ⟨x₀, root, w, ⟨hcur', hget₀, hm₀, hw.pinAlong_back hpa hS,
          Write.pinnable_nonext_back_m471B hw hr hS hal, hα₀, hα₀p⟩,
        (Env.ifr_iff_m471B hget₀).mpr hifrV, ?_, .inl (hwrel.toBC_eq hbc)⟩
      intro Q₀ R₀ n hPQ hvis hrn
      have hQ₀ : ∀ e S, Q₀ ≠ Q ++ e :: S := fun e S hQS =>
        hS (e :: S ++ R₀) (by rw [hPQ, hQS]; simp)
      have hQ₀' : ∀ U, Q₀ ≠ Q ++ U := fun U hU => hS (U ++ R₀) (by rw [hPQ, hU]; simp)
      obtain ⟨n', hrn', hnn⟩ := Write.read_fwd_bc_m471B hw hr hbc hQ₀ hrn
      exact ⟨n', (hw.visibleAlong_nonext hQ₀').mpr hvis, hrn', hnn⟩
  · have hget₀ : Ω.bindings[π.pos]? = some (.named x, root') := by
      rwa [List.getElem?_set_ne (Ne.symm hπi)] at hget'
    exact ⟨x, root', w', ⟨hcur', hget₀, hrr, hpa, hal, hα₀, hα₀p⟩,
      (Env.ifr_iff_m471B hget₀).mpr ((Env.ifr_iff_m471B hget'').mp hifr'),
      Env.VisCarry_m537.refl _ _, .inl rfl⟩

/-- **An AWc step is located at its write position** (round m471B; round m466B's
    `Env.TrigCov_m466B.awc` restated): a blocking leaf at an invisible position; a subject strictly
    above it is crossed there, with (R) carried by the semantic crossing fact. -/
theorem Env.PostWalkStepAWc_m419I.memberBack_m471B {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (hs : Env.PostWalkStepAWc_m419I D Δ Γ Ω Ω')
    (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hanc : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) :
    ∃ πw : Path, Env.MemberBack_m471B D Δ Γ Ω Ω' πw.pos [] πw.projs := by
  obtain ⟨-, πw, n, d, hrn, hwd, hdw, -, hnvw, -, hcf, -⟩ := hs
  refine ⟨πw, ?_⟩
  obtain ⟨root₀, out, hl, hwr, rfl⟩ : ∃ root₀ out, Ω.lookup πw.pos = some root₀ ∧
      Write root₀ πw.projs d out ∧ Ω' = Ω.update πw.pos out := by
    cases hwd with
    | base hl hwr he => exact ⟨_, _, hl, hwr, he⟩
  have hrn₀ : Read root₀ πw.projs n := (EnvRead.root_iff_m380A hl).mp hrn
  obtain ⟨b, hgetb⟩ : ∃ b, Ω.bindings[πw.pos]? = some (b, root₀) := by
    simp only [Env.lookup] at hl
    obtain ⟨⟨b, r⟩, hbr, hr⟩ := Option.map_eq_some_iff.mp hl
    simp only at hr
    subst hr
    exact ⟨b, hbr⟩
  have hlo : (Ω.update πw.pos out).lookup πw.pos = some out := by
    simp [Env.lookup, Env.bindings_update Ω πw.pos out hgetb,
      List.getElem?_set_self (List.getElem?_eq_some_iff.mp hgetb).1]
  intro π x root' ℓ α₀ α τ_p_0 τ_p w' hsubj hifr'
  obtain ⟨hcur, hget', hrr, hpa, hal, hα₀, hα₀p⟩ := hsubj
  have hP : Env.prot Γ (Ω.update πw.pos out) = Env.prot Γ Ω := Env.prot_congr_perm rfl hanc
  have hch : Env.chain (Ω.update πw.pos out) α₀ = Env.chain Ω α₀ :=
    Env.chain_congr_perm hhid hanc α₀
  have hK : Env.hctx Γ (Ω.update πw.pos out) = Env.hctx Γ Ω := Env.hctx_congr hhid hanc
  rw [hK]
  rw [hP] at hα₀p
  rw [hhid α₀] at hα₀
  rw [hch] at hal
  have hcur' : ¬ Ω.OutsideCurFrame π := by
    unfold Env.OutsideCurFrame at hcur ⊢
    rwa [Env.curFrame_bindings_length_update] at hcur
  have hget'' := hget'
  rw [Env.bindings_update Ω πw.pos out hgetb] at hget'
  by_cases hπi : π.pos = πw.pos
  · rw [hπi, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hgetb).1] at hget'
    simp only [Option.some.injEq, Prod.mk.injEq] at hget'
    obtain ⟨rfl, rfl⟩ := hget'
    have hget₀ : Ω.bindings[π.pos]? = some (.named x, root₀) := hπi ▸ hgetb
    have hl₀ : Ω.lookup π.pos = some root₀ := by rw [hπi]; exact hl
    /- the subject does not extend the write position: the leaf blocks pinning -/
    have hS : ∀ T, π.projs ≠ πw.projs ++ T := Value.ActLeaf_m452I.nonext_m507A hdw hwr hrr hal
    obtain ⟨m, hm₀, hrel⟩ := Write.read_back_nonext hwr hrn₀ hS hrr
    have hpa₀ := hwr.pinAlong_back hpa hS
    have hal₀ := Write.pinnable_nonext_back_m471B hwr hrn₀ hS hal
    have hifr₀ : Ω.InsideFoldedRevealable_m140D π α₀ :=
      (Env.ifr_iff_m471B hget₀).mpr
        (Write.revPos_nonext_m471B hwr hrn₀ hS α₀ false ((Env.ifr_iff_m471B hget'').mp hifr'))
    /- the write position is invisible: a visible node lies neither at nor below it -/
    have hg : Env.VisCarry_m537 root₀ out π.projs := by
      intro Q₀ R₀ n₀ hPQ hvis hrn₀'
      have hQ₀ : ∀ U, Q₀ ≠ πw.projs ++ U := fun U hU => by
        rw [hU] at hvis
        obtain ⟨hv₁, -⟩ := (Read.visibleAlong_append hrn₀ U).mp hvis
        exact hnvw ⟨x, root₀, hπi ▸ hget₀, hv₁⟩
      obtain ⟨n', hn', hrel'⟩ := Write.read_fwd_nonext hwr hrn₀ hQ₀ hrn₀'
      refine ⟨n', (hwr.visibleAlong_nonext hQ₀).mpr hvis, hn', ?_⟩
      rcases hrel' with rfl | ⟨T, hWT, hwT, -⟩
      · rfl
      · by_cases hvs : n₀.VisibleAlong T
        · exact absurd ⟨x, root₀, hπi ▸ hget₀,
            by rw [hWT]; exact (Read.visibleAlong_append hrn₀' T).mpr ⟨hvis, hvs⟩⟩ hnvw
        · exact Write.toBC_invisible_m437A hwT hvs
    rcases hrel with rfl | ⟨T, hPT, hwT, -⟩
    · exact ⟨x, root₀, w', ⟨hcur', hget₀, hm₀, hpa₀, hal₀, hα₀, hα₀p⟩, hifr₀, hg, .inl rfl⟩
    · cases T with
      | nil => exact (hS [] (by simp [hPT])).elim
      | cons e S' =>
          obtain ⟨w₀, rfl, -, rfl⟩ := Write.cons_inv_mutBorrow hwT
          refine ⟨x, root₀, w₀, ⟨hcur', hget₀, hm₀, hpa₀, hal₀, hα₀, hα₀p⟩, hifr₀, hg,
            .inr ⟨hπi, ⟨π.projs, S', by simp, hPT⟩, fun hR => ?_⟩⟩
          have hπw : πw = π ++ (.deref :: S') := by
            obtain ⟨p, Pw⟩ := πw
            simp only at hπi hPT
            subst hπi hPT
            rfl
          have hr' : EnvRead (Ω.update πw.pos out) π (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w') :=
            .base (by rw [hπi]; exact hlo) hrr
          exact hcf π (.deref :: S') ℓ α₀ (some α) τ_p_0 τ_p w₀ w' hπw (by simp) (.base hl₀ hm₀)
            hr' (.inl ⟨hα₀, hα₀p, Value.PinnableAlong.not_ifhc_m437A hget₀ hal₀⟩)
            _ (BC.Ctx.Le.refl _) hR
  · have hget₀ : Ω.bindings[π.pos]? = some (.named x, root') := by
      rwa [List.getElem?_set_ne (Ne.symm hπi)] at hget'
    exact ⟨x, root', w', ⟨hcur', hget₀, hrr, hpa, hal, hα₀, hα₀p⟩,
      (Env.ifr_iff_m471B hget₀).mpr ((Env.ifr_iff_m471B hget'').mp hifr'),
      Env.VisCarry_m537.refl _ _, .inl rfl⟩

/-- **Every walk step but FF-NORM is located** (round m471B): W, DRG, ARL-LIFT and RAISE-DR at their
    anchor and chain path (`Env.memberBack_anchor_m471B` with the per-kind correspondence and the kind's
    gate), AWc at its write position. Round m605B: an FF-NORM step (`hnf` excludes it) rewrites contents
    all over its fold; it keeps the cover by `Env.PostWalkStepFF_m605B.trigCov_m605B` instead. -/
theorem Env.PostWalkStep.memberBack_m471B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (hs : Env.PostWalkStep D Δ Γ Tr Ω Ω')
    (hnf : ¬ Env.PostWalkStepFF_m605B D Δ Γ Ω Ω') (hnr : ¬ Env.PostWalkStepRC_m620A D Δ Γ Ω Ω')
    (hgv : ∀ x root, (BC.Binder.named x, root) ∈ Ω.bindings → root.VariantsGuarded_m637)
    (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hanc : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) :
    ∃ (i : Nat) (Q Pc : PathElems), Env.MemberBack_m471B D Δ Γ Ω Ω' i Q Pc := by
  rcases hs with hW | hDR | hAL | hAWc | hRD | hFF | hRC
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', ηs, ζ, φ, P, c, lf, hget, hfs, hrK,
      hrw, hg, -, -, -, -, -, -, hwr, rfl, -⟩ := hW
    exact ⟨i, Q, P, Env.memberBack_anchor_m471B hget hfs hrK hwr (by simp [Value.toBC])
      Value.visibleChildAt_fold_m471B Value.visibleChildAt_fold_m471B hrw.subjBackR_m471B
      (hg.hx_m471B fun _ _ _ _ _ _ he => by cases he) hhid hanc⟩
  · obtain ⟨i, hfd, hgate⟩ := hDR
    obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ₁, α₁, α₁', τ₁_0, τ₁,
      w₁, β, τ'_p, τ'_c, hget, hfs, hrK, hwr, hsp, hrM, hwM, -, -, -, -, -, rfl⟩ := hfd
    refine ⟨i, Q, .field k :: P, Env.memberBack_anchor_m471B hget hfs hrK hwr
      (by simp [Value.toBC]) Value.visibleChildAt_fold_m471B Value.visibleChildAt_fold_m471B
      (Value.subjBackR_leafBlock_m471B hk hsp hrM hwM
        ((Env.variantsGuarded_read_m638 hgv hget hrK).adtField_m638 hk)
        (fun _ => by simp [Value.PinBlocks]) (fun _ _ _ _ _ _ he => by cases he)) ?_ hhid hanc⟩
    intro U P₂ ℓ α₀ α τ_p_0 τ_p w w' hP hr hr' hα hnh hR
    cases U with
    | nil => exact absurd (Read.det (.base rfl rfl) hr) (fun he => by cases he)
    | cons e P₁ =>
        simp only [List.cons_append, List.cons.injEq] at hP
        obtain ⟨rfl, hP⟩ := hP
        obtain ⟨c₀, hc₀, hr₀⟩ := Read.cons_iff.mp hr
        obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hr'
        simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hc₀
        subst hc₀
        simp only [Value.childAt, List.getElem?_set_self hk, Option.some.injEq] at hc₁
        subst hc₁
        have hsel : Env.WalkGate D Γ Tr Ω i root Q α₀ (some α) :=
          Env.WalkGate.of_fks_m440B (e := .field k) (S := P₁) (.inl hα) hnh
        exact hgate x root out Q T n αs θ₀ τs vs ηs φ k hk P f' _ _ hget hrK hwr rfl hrM hwM hsp
          P₁ P₂ ℓ α₀ (some α) τ_p_0 τ_p w w' hP hr₀ hr₁ (.inl hsel) _ (BC.Ctx.Le.refl _) hR
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, L, α', β', τ_p',
      τ_c', X, f', hg, hget, hfs, hrK, hwr, -, -, hsp, hrN, hwN, -, -, -, -, -, -, -, rfl,
      -⟩ := hAL
    exact ⟨i, Q, .field k :: P, Env.memberBack_anchor_m471B hget hfs hrK hwr
      (by simp [Value.toBC]) Value.visibleChildAt_fold_m471B Value.visibleChildAt_fold_m471B
      (Value.subjBackR_leafArl_m471B hk L hsp hrN hwN
        ((Env.variantsGuarded_read_m638 hgv hget hrK).adtField_m638 hk))
      (hg.hx_m471B fun _ _ _ _ _ _ he => by cases he) hhid hanc⟩
  · obtain ⟨πw, h⟩ := hAWc.memberBack_m471B hhid hanc
    exact ⟨πw.pos, [], πw.projs, h⟩
  · obtain ⟨i, x, root, out, Q, K, K', P, C, hg, hget, hfs, hrK, hwr, hrd, hbc, rfl, -⟩ := hRD
    obtain ⟨hop, hop'⟩ := hrd.opaque_m471B
    exact ⟨i, Q, P, Env.memberBack_anchor_m471B hget hfs hrK hwr hbc hop hop'
      hrd.subjBackR_m471B
      (hg.hx_m471B fun _ _ _ _ _ _ he => by
        have h0 := hop .deref
        rw [he] at h0
        cases h0) hhid hanc⟩
  · exact absurd hFF hnf
  · exact absurd hRC hnr

theorem Env.PostWalkStep.upConstraints_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (hs : Env.PostWalkStep D Δ Γ Tr Ω Ω') :
    Ω'.upConstraints = Ω.upConstraints := by
  rcases hs with hW | hDR | hAL | hAWc | hRD | hFF | hRC
  · obtain ⟨_, _, _, rfl⟩ := hW.cur_m364A; rfl
  · obtain ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, rfl⟩, -⟩ := hDR
    rfl
  · obtain ⟨_, _, _, rfl⟩ := hAL.cur_m364A; rfl
  · obtain ⟨-, _, _, _, -, ⟨-, -, rfl⟩, -⟩ := hAWc; rfl
  · obtain ⟨_, _, _, rfl⟩ := hRD.cur_m364A; rfl
  · obtain ⟨_, _, _, rfl⟩ := hFF.update; rfl
  · obtain ⟨_, _, _, rfl⟩ := hRC.update; rfl

/-- **A located walk step at a safe location is ordered** (round m471B). -/
theorem Env.OrdStep_m466B.of_located_m471B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} {i : Nat} {Q Pc : PathElems}
    (hs : Env.PostWalkStep D Δ Γ Tr Ω Ω') (hm : Env.MemberBack_m471B D Δ Γ Ω Ω' i Q Pc)
    (hsafe : Env.CrossSafe_m471B D Δ Γ Ω i Q Pc)
    (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hanc : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) :
    Env.OrdStep_m466B D Δ Γ Tr Ω Ω' :=
  ⟨hs, fun h => h.memberBack_m471B hm hsafe (Env.hctx_congr hhid hanc hs.upConstraints_eq)⟩

/-- **Where every current-frame IFR subject passes (R), every location is safe** (the ARB
    dispatch's states, round m471B). -/
theorem Env.CrossSafe_m471B.of_fksRW_m471B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (h : Env.FksV2RW_m140D D Δ Γ Ω) (i : Nat) (Q Pc : PathElems) :
    Env.CrossSafe_m471B D Δ Γ Ω i Q Pc := by
  intro T P₂ x root ℓ α₀ α τ_p_0 τ_p w _ hs hifr hR
  obtain ⟨hcur, hget, hrr, -, hal, hα₀, hα₀p⟩ := hs
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hi : i < Ω.curFrame.bindings.length := by
    simp only [Env.OutsideCurFrame] at hcur
    omega
  exact (hR (h ⟨i, Q ++ T⟩ ℓ α₀ (some α) τ_p_0 τ_p w (.base hl hrr)
    (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hα₀, hα₀p⟩)
    (Value.PinnableAlong.not_ifhc_m437A hget hal) hi hifr)).elim

/-- **Where every current-frame IFR subject passes (R), every walk step is ordered** (round m471B:
    the ARB dispatch's states, `Env.WrapDoneRW_m140D`). Round m605B: an FF-NORM step keeps the cover
    by `hff` (`Env.PostWalkStepFF_m605B.trigCov_m605B`, which sits above this file). -/
theorem Env.PostWalkStep.ordStep_of_fksRW_m471B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (hf : Env.FksV2RW_m140D D Δ Γ Ω)
    (hs : Env.PostWalkStep D Δ Γ Tr Ω Ω')
    (hff : Env.PostWalkStepFF_m605B D Δ Γ Ω Ω' →
      Env.TrigCov_m466B D Δ Γ Ω → Env.TrigCov_m466B D Δ Γ Ω')
    (hrc : Env.PostWalkStepRC_m620A D Δ Γ Ω Ω' →
      Env.TrigCov_m466B D Δ Γ Ω → Env.TrigCov_m466B D Δ Γ Ω')
    (hgv : ∀ x root, (BC.Binder.named x, root) ∈ Ω.bindings → root.VariantsGuarded_m637)
    (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hanc : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) :
    Env.OrdStep_m466B D Δ Γ Tr Ω Ω' := by
  by_cases hnf : Env.PostWalkStepFF_m605B D Δ Γ Ω Ω'
  · exact ⟨hs, hff hnf⟩
  by_cases hnr : Env.PostWalkStepRC_m620A D Δ Γ Ω Ω'
  · exact ⟨hs, hrc hnr⟩
  obtain ⟨i, Q, Pc, hm⟩ := hs.memberBack_m471B hnf hnr hgv hhid hanc
  exact Env.OrdStep_m466B.of_located_m471B hs hm (Env.CrossSafe_m471B.of_fksRW_m471B hf i Q Pc)
    hhid hanc

/-- **A walk step writing one node on a loan spine of a fold field, its header kept, is ordered at
    a safe location** (round m471B): located at the field path by `Env.memberBack_anchor_m471B` with
    the field's correspondence (`hnt` for the written node). -/
theorem Env.OrdStep_m466B.of_fieldLeaf_m471B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω : Env} {i : Nat} {x : String} {root out : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {P : PathElems} {old nt f' : Value}
    (hs : Env.PostWalkStep D Δ Γ Tr Ω (Ω.update i out))
    (hget : Ω.bindings[i]? = some (.named x, root)) (hfs : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hP : vs[k].LoanSpineAlong false P) (hrc : Read vs[k] P old) (hwP : Write vs[k] P nt f')
    (hgk : vs[k].VariantsGuarded_m637) (hnt : Value.SubjBackR_m471B old nt [])
    (hx : ∀ (U P₂ : PathElems) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty) (w w' : Value),
      PathElem.field k :: P = U ++ .deref :: P₂ →
      Read (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) U (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) →
      Read (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) U
        (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w') →
      α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω → ¬ Ω.InsideFoldedHidingChain ⟨i, Q ++ U⟩ α₀ →
      HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p → HasType D Δ (Env.hctx Γ Ω) ∅ w' τ_p)
    (hsafe : Env.CrossSafeF_m471B D Δ Γ Ω i (Q ++ .field k :: P))
    (hh : (Ω.update i out).hidden = Ω.hidden) (ha : (Ω.update i out).anchors = Ω.anchors) :
    Env.OrdStep_m466B D Δ Γ Tr Ω (Ω.update i out) := by
  have hsb := Value.subjBackR_write_m471B hwP hrc hP hgk hnt
  rw [List.append_nil] at hsb
  have hhid : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hh]
  have hanc : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors := fun p => by rw [ha]
  exact Env.OrdStep_m466B.of_located_m471B hs
    (Env.memberBack_anchor_m471B hget hfs hrK hwK (by simp [Value.toBC])
      Value.visibleChildAt_fold_m471B Value.visibleChildAt_fold_m471B
      (Value.subjBackR_adtField_m471B hk hsb) hx hhid hanc) hsafe.anchored hhid hanc

/-- Proof-only (round m471B): **a DEAD-RIGHT-F step located below `L₀`** — `Env.FoldDeadRightAt`
    with its written path `Q ++ field k :: P` a prefix of `L₀`. -/
def Env.FoldDeadRightAtL_m471B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) (L₀ : PathElems) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length) (P : PathElems) (f' : Value)
    (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value)
    (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
    Ω.bindings[i]? = some (.named x, root) ∧ root.FoldedSpineAlong Q ∧
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out ∧
    vs[k].LoanSpineAlong false P ∧ Read vs[k] P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
    Write vs[k] P (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)))
      f' ∧
    (∀ P' S y, P = P' ++ S → Read vs[k] P' y → y.hardInitLfts = ∅) ∧
    (∀ Λ, Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) Λ
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)
      (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)))) ∧
    (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).WellFormed
      D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).AllValidLifetimes (Env.hctx Γ Ω) ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    Ω' = Ω.update i out ∧ ∃ Y, L₀ = Q ++ .field k :: P ++ Y

/-- The located step is a DEAD-RIGHT-F step. -/
theorem Env.FoldDeadRightAtL_m471B.toAt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env} {L₀ : PathElems} (h : Env.FoldDeadRightAtL_m471B D Δ Γ i Ω Ω' L₀) :
    Env.FoldDeadRightAt D Δ Γ i Ω Ω' := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w, β,
    τ'_p, τ'_c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, -⟩ := h
  exact ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w, β,
    τ'_p, τ'_c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/-- A located step is located below every extension of its bound. -/
theorem Env.FoldDeadRightAtL_m471B.extend {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env} {L₀ : PathElems} (h : Env.FoldDeadRightAtL_m471B D Δ Γ i Ω Ω' L₀)
    (Y : PathElems) : Env.FoldDeadRightAtL_m471B D Δ Γ i Ω Ω' (L₀ ++ Y) := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w, β,
    τ'_p, τ'_c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, Y₀, hY⟩ := h
  exact ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w, β,
    τ'_p, τ'_c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, Y₀ ++ Y,
    by rw [hY]; simp⟩

/-- **A gated DEAD-RIGHT-F step located below a safe bound is ordered** (round m471B). -/
theorem Env.FoldDeadRightAtL_m471B.ordStep_m471B {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop} {i : Nat} {Ω Ω' : Env} {L₀ : PathElems}
    (h : Env.FoldDeadRightAtL_m471B D Δ Γ i Ω Ω' L₀) (hG : Env.DrStepGated_m20w3 D Δ Γ Tr Ω i Ω')
    (hsafe : Env.CrossSafeF_m471B D Δ Γ Ω i L₀)
    (hgv : ∀ x root, (BC.Binder.named x, root) ∈ Ω.bindings → root.VariantsGuarded_m637)
    (hHA : Env.PostWalkStep D Δ Γ Tr Ω Ω' → Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors) :
    Env.OrdStep_m466B D Δ Γ Tr Ω Ω' := by
  have hs : Env.PostWalkStep D Δ Γ Tr Ω Ω' := .inr (.inl ⟨i, h.toAt, hG⟩)
  obtain ⟨hh, ha⟩ := hHA hs
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ₁, α₁, α₁', τ₁_0, τ₁, w₁,
    β, τ'_p, τ'_c, hget, hfs, hrK, hwr, hsp, hrM, hwM, -, -, -, -, -, rfl, Y, hY⟩ := h
  refine Env.OrdStep_m466B.of_fieldLeaf_m471B hk hs hget hfs hrK hwr hsp hrM hwM
    ((Env.variantsGuarded_read_m638 hgv hget hrK).adtField_m638 hk)
    (Value.subjBackR_block_m471B (fun _ => by simp [Value.PinBlocks])
      (fun _ _ _ _ _ _ he => by cases he)) ?_
    (by rw [hY] at hsafe; exact Env.CrossSafeF_m471B.prefix hsafe) hh ha
  intro U P₂ ℓ α₀ α τ_p_0 τ_p w w' hP hr hr' hα hnh hR
  cases U with
  | nil => exact absurd (Read.det (.base rfl rfl) hr) (fun he => by cases he)
  | cons e P₁ =>
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hP⟩ := hP
      obtain ⟨c₀, hc₀, hr₀⟩ := Read.cons_iff.mp hr
      obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hr'
      simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hc₀
      subst hc₀
      simp only [Value.childAt, List.getElem?_set_self hk, Option.some.injEq] at hc₁
      subst hc₁
      have hsel : Env.WalkGate D Γ Tr Ω i root Q α₀ (some α) :=
        Env.WalkGate.of_fks_m440B (e := .field k) (S := P₁) (.inl hα) hnh
      exact hG x root out Q T n αs θ₀ τs vs ηs φ k hk P f' _ _ hget hrK hwr rfl hrM hwM hsp
        P₁ P₂ ℓ α₀ (some α) τ_p_0 τ_p w w' hP hr₀ hr₁ (.inl hsel) _ (BC.Ctx.Le.refl _) hR

/-- Proof-only (round m471B): **every walk step from `Ω` keeps the hidden lifetimes and the anchor
    pairs** (`Env.PostWalkCarry`'s fifth and sixth conjuncts; the walk dispatch has them from
    `Env.PostWalkStep.carry`). -/
def Env.WalkHA_m471B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Tr : Nat → Lifetime → Prop) (Ω : Env) : Prop :=
  ∀ Ω', Env.PostWalkStep D Δ Γ Tr Ω Ω' → Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors

end BorrowCheck.LLBCA

end
