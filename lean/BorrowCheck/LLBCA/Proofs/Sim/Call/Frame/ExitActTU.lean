module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.P3Exposed
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitWrapStep
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.LoanSpineCross

/-!
# P3 for activated anchors (round m80I, `reports/bc3-wI-m80.md`)

The activated arm of the End exit's terminal WRAP (`Env.ExitWrapStepAct`) wraps a node `n` below a
`⊥` inside the content `c` of an activated reserved node `u`, re-checked against `u`'s stored type
`τ_s` only. A mutable borrow of `c` crossed by the WRAP has its content rewritten, so its
kill-forms (`Call.Env.KillStepsCarry`, `Call.Env.KillStepsCarryV`) are lost unless its promise has
a `⊥` there. P3 at exposed borrows (`Env.TrackedUncrossableX`) says nothing about such a borrow:
it lies in activated content (`Value.InArlArbContent`), so it is not exposed.

This file states the missing tracked fact, proof-only:

* `Value.CongAt_m80I` (in `Reorg/EndLifetimes/ActCongAt.lean` since round m86I): the congruence
  image of a value path in a type, following the value and the type together, with no reference
  to lifetimes (so a change of a type up to lifetimes keeps it) and with no step through a `⊥`
  type or a type-level loan layer over a non-loan value;
* `Value.ActCrossableAt_m80I`: the borrow at `S` is on a loan spine of the content of an
  activated node whose stored type has, at the congruence image of a path through the borrow's
  dereference, a `⊥` where the value has a node that is not a `⊥`;
* `Env.TrackedActUncrossable_m80I` (ACT-TU): no tracked mutable borrow of the frames below the
  current one is so crossable (the shape of `Env.TrackedUncrossable`);
* `Env.ActWrapCrossImg_m80I` (in `ActCongAt.lean`, a conjunct of `Env.ExitWrapStepAct` since
  round m86I): the clause an activated WRAP that crosses a mutable borrow records (some node
  between the crossed borrow and the wrapped node is at a congruence `⊥` of the stored type);
* `Env.TrackedActUncrossable_m80I.crossed_untracked_m80I`: under ACT-TU, an activated WRAP with
  that clause crosses no tracked borrow, so the crossing premises of the carry are vacuous.

No rule or invariant is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only (round m80I): **the mutable borrow at `S` of `root` is crossable by an activated
    WRAP**. An activated reserved node `u` is read at a folded spine `Q` of `root`, with stored
    type `τ_s` and content `c`; `S = Q ++ loan :: P₁`; a loan spine of `c` goes through the
    borrow's dereference (`P₁ ++ deref :: P₂`) to a node holding a mutable borrow off every `⊥`
    (round m94A, `reports/bc3-wC-m85.md` (b): the shape the consumer has; m80I asked only "not a
    `⊥`", which a leaf whose view is a `⊥` satisfies), where the congruence image of the path in
    `τ_s` is a `⊥`. This is where an `Env.ExitWrapStepAct` whose re-check is
    a congruence down to the wrapped node could be placed so that it crosses the borrow. -/
def Value.ActCrossableAt_m80I (D : BC.DeclCtx) (root : Value) (S : PathElems) : Prop :=
  ∃ (Q : PathElems) (u : Value) (τ_s : BC.Ty) (c : Value) (P₁ P₂ : PathElems) (n : Value)
    (A : BC.Ty),
    S = Q ++ .loan :: P₁ ∧ root.FoldedSpineAlong Q ∧ Read root Q u ∧
    u.actStored = some τ_s ∧ u.childAt .loan = some c ∧
    c.LoanSpineAlong false (P₁ ++ .deref :: P₂) ∧ Read c (P₁ ++ .deref :: P₂) n ∧
    (∃ (R : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (v : Value), Read n R (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) ∧ PathElem.bot ∉ R) ∧
    Value.CongAt_m80I D c τ_s (P₁ ++ .deref :: P₂) (.bot A)

/-- Proof-only (round m80I): **P3 for activated anchors** (ACT-TU), the shape of
    `Env.TrackedUncrossable`: at every depth `k`, a mutable borrow of a named binding of the
    frames below the current one of `outFrames^[k] Ω` whose initial lifetime or view is tracked
    (in `L k`, outside `Φ k`) is not crossable by an activated WRAP. -/
def Env.TrackedActUncrossable_m80I (D : BC.DeclCtx) (L Φ : Nat → Finset Lifetime) (Ω : Env) :
    Prop :=
  ∀ (k : Nat) (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    (Env.outFrames^[k] Ω).OutsideCurFrame π →
    (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    ((α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ a, α = some a ∧ a ∈ L k ∧ a ∉ Φ k) →
    ¬ root.ActCrossableAt_m80I D π.projs

/-- ACT-TU holds when nothing is tracked. -/
theorem Env.TrackedActUncrossable_m80I.of_untracked_m80I {L Φ : Nat → Finset Lifetime}
    {Ω : Env} (h : ∀ k a, a ∈ L k → a ∈ Φ k) : Env.TrackedActUncrossable_m80I D L Φ Ω := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w _ _ _ htr
  rcases htr with ⟨hl, hn⟩ | ⟨a, _, hl, hn⟩
  · exact absurd (h k α₀ hl) hn
  · exact absurd (h k a hl) hn

/-- ACT-TU for a smaller tracked family. -/
theorem Env.TrackedActUncrossable_m80I.mono_m80I {L L' Φ Φ' : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.TrackedActUncrossable_m80I D L Φ Ω) (hl : ∀ k, L' k ⊆ L k)
    (hΦ : ∀ k, Φ k ⊆ Φ' k) : Env.TrackedActUncrossable_m80I D L' Φ' Ω := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr htr
  refine h k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr ?_
  rcases htr with ⟨hm, hn⟩ | ⟨a, ha, hm, hn⟩
  · exact .inl ⟨hl k hm, fun hc => hn (hΦ k hc)⟩
  · exact .inr ⟨a, ha, hl k hm, fun hc => hn (hΦ k hc)⟩

/-- ACT-TU for the union of two tracked families with the same `Φ`. -/
theorem Env.TrackedActUncrossable_m80I.union_m80I {L L' Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.TrackedActUncrossable_m80I D L Φ Ω)
    (h' : Env.TrackedActUncrossable_m80I D L' Φ Ω) :
    Env.TrackedActUncrossable_m80I D (fun k => L k ∪ L' k) Φ Ω := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr htr
  rcases htr with ⟨hm, hn⟩ | ⟨a, ha, hm, hn⟩
  · rcases Finset.mem_union.mp hm with hm | hm
    · exact h k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr (.inl ⟨hm, hn⟩)
    · exact h' k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr (.inl ⟨hm, hn⟩)
  · rcases Finset.mem_union.mp hm with hm | hm
    · exact h k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr (.inr ⟨a, ha, hm, hn⟩)
    · exact h' k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr (.inr ⟨a, ha, hm, hn⟩)

/-- ACT-TU depends only on the frames below the current one. -/
theorem Env.TrackedActUncrossable_m80I.of_outFrames_eq_m80I {L Φ : Nat → Finset Lifetime}
    {Ω Ω' : Env} (h : Env.TrackedActUncrossable_m80I D L Φ Ω)
    (hout : Ω'.outFrames = Ω.outFrames) : Env.TrackedActUncrossable_m80I D L Φ Ω' := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr htr hx
  cases k with
  | zero =>
      simp only [Function.iterate_zero, id] at ho hb
      have hge : Ω'.curFrame.bindings.length ≤ π.pos := ho
      have hb' := Env.outFrames_getElem?_of_ge hge
      rw [hb, hout] at hb'
      have hge₀ : Ω.curFrame.bindings.length ≤
          π.pos - Ω'.curFrame.bindings.length + Ω.curFrame.bindings.length :=
        Nat.le_add_left _ _
      have hb₀ := Env.outFrames_getElem?_of_ge hge₀
      rw [Nat.add_sub_cancel, hb'] at hb₀
      exact h 0 ⟨π.pos - Ω'.curFrame.bindings.length + Ω.curFrame.bindings.length, π.projs⟩
        x root ℓ α₀ α τ_p_0 τ_p w hge₀ hb₀.symm hr htr hx
  | succ k =>
      rw [Function.iterate_succ_apply, hout] at ho hb
      exact h (k + 1) π x root ℓ α₀ α τ_p_0 τ_p w
        (by rw [Function.iterate_succ_apply]; exact ho)
        (by rw [Function.iterate_succ_apply]; exact hb) hr htr hx

/-- A node holding a mutable borrow off every `⊥` is not a `⊥`. -/
theorem Value.not_bot_of_read_mutBorrow_m80I {n : Value} {R : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v : Value}
    (hr : Read n R (.mutBorrow ℓ α₀ α τ_p_0 τ_p v)) (hb : PathElem.bot ∉ R) :
    ∀ o τ, n ≠ .bot o τ := by
  rintro o τ rfl
  cases R with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e R =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
      cases e with
      | bot => exact hb (by simp)
      | deref | loan | var | cycle | field | ifThenElse => simp [Value.childAt] at hc

/-- A prefix of a loan spine is a loan spine (round m86I). -/
theorem Value.LoanSpineAlong.prefix_m86I {act : Bool} :
    ∀ (P₁ : PathElems) {P₂ : PathElems} {v : Value}, v.LoanSpineAlong act (P₁ ++ P₂) →
      v.LoanSpineAlong act P₁
  | [], _, _, _ => trivial
  | e :: P₁, P₂, v, h => by
      cases v with
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨c, hc, h'⟩ := h
              exact ⟨c, hc, Value.LoanSpineAlong.prefix_m86I P₁ h'⟩
          | _ => simp [Value.LoanSpineAlong] at h
      | box w =>
          cases e with
          | deref => exact Value.LoanSpineAlong.prefix_m86I P₁ (v := w) h
          | _ => simp [Value.LoanSpineAlong] at h
      | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
          cases e with
          | deref => exact Value.LoanSpineAlong.prefix_m86I P₁ (v := w) h
          | _ => simp [Value.LoanSpineAlong] at h
      | adt T n cons αs τs vs ηs ζ φ =>
          cases cons with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨c, hc, h'⟩ := h
                  exact ⟨c, hc, Value.LoanSpineAlong.prefix_m86I P₁ h'⟩
              | _ => simp [Value.LoanSpineAlong] at h
          | false => simp [Value.LoanSpineAlong] at h
      | fakeMutLoan γ w =>
          cases e with
          | loan => exact Value.LoanSpineAlong.prefix_m86I P₁ (v := w) h
          | _ => simp [Value.LoanSpineAlong] at h
      | shrLoan vis ℓ a w =>
          cases e with
          | loan => exact Value.LoanSpineAlong.prefix_m86I P₁ (v := w) h
          | _ => simp [Value.LoanSpineAlong] at h
      | resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs =>
          cases res with
          | true =>
              cases e with
              | loan => exact Value.LoanSpineAlong.prefix_m86I P₁ (v := w) h
              | _ => simp [Value.LoanSpineAlong] at h
          | false => simp [Value.LoanSpineAlong] at h
      | ifThenElse s b w τ τ' =>
          cases e with
          | ifThenElse => exact Value.LoanSpineAlong.prefix_m86I P₁ (v := w) h
          | _ => simp [Value.LoanSpineAlong] at h
      | activatedResBorrow α τ_p β τ_f w =>
          cases e with
          | loan => exact ⟨h.1, Value.LoanSpineAlong.prefix_m86I P₁ (v := w) h.2⟩
          | _ => simp [Value.LoanSpineAlong] at h
      | activatedResLoan α τ_p τ_c β τ_f w =>
          cases e with
          | loan => exact ⟨h.1, Value.LoanSpineAlong.prefix_m86I P₁ (v := w) h.2⟩
          | _ => simp [Value.LoanSpineAlong] at h
      | _ => simp [Value.LoanSpineAlong] at h

/-- One step of a loan spine: the element is not `⊥`, and the spine continues (round m94A). -/
theorem Value.LoanSpineAlong.step_m94A {act : Bool} {e : PathElem} {P : PathElems} {v : Value}
    (h : v.LoanSpineAlong act (e :: P)) : e ≠ .bot ∧ ∃ w : Value, w.LoanSpineAlong act P := by
  cases v with
  | tuple vs =>
      cases e with
      | field i =>
          obtain ⟨c, -, h'⟩ := h
          exact ⟨by simp, c, h'⟩
      | _ => simp [Value.LoanSpineAlong] at h
  | box w =>
      cases e with
      | deref => exact ⟨by simp, w, h⟩
      | _ => simp [Value.LoanSpineAlong] at h
  | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
      cases e with
      | deref => exact ⟨by simp, w, h⟩
      | _ => simp [Value.LoanSpineAlong] at h
  | adt T n cons αs τs vs ηs ζ φ =>
      cases cons with
      | true =>
          cases e with
          | field i =>
              obtain ⟨c, -, h'⟩ := h
              exact ⟨by simp, c, h'⟩
          | _ => simp [Value.LoanSpineAlong] at h
      | false => simp [Value.LoanSpineAlong] at h
  | fakeMutLoan γ w =>
      cases e with
      | loan => exact ⟨by simp, w, h⟩
      | _ => simp [Value.LoanSpineAlong] at h
  | shrLoan vis ℓ a w =>
      cases e with
      | loan => exact ⟨by simp, w, h⟩
      | _ => simp [Value.LoanSpineAlong] at h
  | resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs =>
      cases res with
      | true =>
          cases e with
          | loan => exact ⟨by simp, w, h⟩
          | _ => simp [Value.LoanSpineAlong] at h
      | false => simp [Value.LoanSpineAlong] at h
  | ifThenElse s b w τ τ' =>
      cases e with
      | ifThenElse => exact ⟨by simp, w, h⟩
      | _ => simp [Value.LoanSpineAlong] at h
  | activatedResBorrow α τ_p β τ_f w =>
      cases e with
      | loan => exact ⟨by simp, w, h.2⟩
      | _ => simp [Value.LoanSpineAlong] at h
  | activatedResLoan α τ_p τ_c β τ_f w =>
      cases e with
      | loan => exact ⟨by simp, w, h.2⟩
      | _ => simp [Value.LoanSpineAlong] at h
  | _ => simp [Value.LoanSpineAlong] at h

/-- A loan spine has no `⊥` element (round m94A). -/
theorem Value.LoanSpineAlong.not_bot_mem_m94A {act : Bool} :
    ∀ (P : PathElems) {v : Value}, v.LoanSpineAlong act P → PathElem.bot ∉ P
  | [], _, _ => List.not_mem_nil
  | e :: P, _, h => by
      obtain ⟨hne, w, hw⟩ := Value.LoanSpineAlong.step_m94A h
      intro hm
      rcases List.mem_cons.mp hm with he | hm
      · exact hne he.symm
      · exact Value.LoanSpineAlong.not_bot_mem_m94A P hw hm

/-- **Under ACT-TU an activated WRAP crosses no tracked borrow** (round m80I). The data are those
    of `Env.ExitWrapStepAct` at a named binding `root` of the frames below the current one of
    `outFrames^[k] Ω`: the activated node `u` at the folded spine `Q`, its stored type `τ_s`, its
    content `c`, the wrapped node `n` at the loan spine `P` of `c`, holding a mutable borrow off
    every `⊥`, and the clause `Env.ActWrapCrossImg_m80I` (round m86I: the congruence `⊥` may be
    above the wrapped node; the node there is not a `⊥`, the loan spine continues below it, or it
    is the wrapped node). Every mutable borrow of `c` crossed by
    `P` then has an untracked initial lifetime and an untracked view at depth `k`, so the crossing
    premises of the kill-step carries are vacuous for it. -/
theorem Env.TrackedActUncrossable_m80I.crossed_untracked_m80I {L Φ : Nat → Finset Lifetime}
    {Ω : Env} (hT : Env.TrackedActUncrossable_m80I D L Φ Ω) {k j : Nat} {x : String}
    {root u c n : Value} {Q P : PathElems} {τ_s : BC.Ty}
    (hout : (Env.outFrames^[k] Ω).curFrame.bindings.length ≤ j)
    (hget : (Env.outFrames^[k] Ω).bindings[j]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q) (hrK : Read root Q u) (hs : u.actStored = some τ_s)
    (hc : u.childAt .loan = some c) (hP : c.LoanSpineAlong false P) (hrc : Read c P n)
    (hmb : ∃ (R : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (v : Value),
      Read n R (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) ∧ PathElem.bot ∉ R)
    (himg : Env.ActWrapCrossImg_m80I D c τ_s P)
    {P₁ P₂ : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hPe : P = P₁ ++ .deref :: P₂)
    (hr : Read c P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    ¬ ((α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ a, α = some a ∧ a ∈ L k ∧ a ∉ Φ k) := by
  intro htr
  obtain ⟨P₃, P₄, A, hP₂, hA⟩ := himg P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hPe hr
  obtain ⟨R, ℓ', β₀, β, σ₀, σ, v, hrn, hb⟩ := hmb
  have hrE : Read root (Q ++ .loan :: P₁) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    hrK.append (Read.cons_iff.mpr ⟨c, hc, hr⟩)
  refine hT k ⟨j, Q ++ .loan :: P₁⟩ x root ℓ α₀ α τ_p_0 τ_p w hout hget hrE htr ?_
  have hPs : P = (P₁ ++ .deref :: P₃) ++ P₄ := by rw [hPe, hP₂]; simp
  rw [hPs] at hP hrc
  obtain ⟨n', hrn', hn'n⟩ := Read.split hrc
  have hsp := Value.LoanSpineAlong.read_suffix _ hP hrn'
  /- the node at the congruence `⊥` holds the wrapped node's mutable borrow along the rest of the
     loan spine (no `⊥` element on it) -/
  have hb' : PathElem.bot ∉ P₄ ++ R := by
    rw [List.mem_append, not_or]
    exact ⟨Value.LoanSpineAlong.not_bot_mem_m94A _ hsp, hb⟩
  exact ⟨Q, u, τ_s, c, P₁, P₃, n', A, rfl, hQ, hrK, hs, hc,
    Value.LoanSpineAlong.prefix_m86I _ hP, hrn', ⟨P₄ ++ R, ℓ', β₀, β, σ₀, σ, v, hn'n.append hrn, hb'⟩,
    hA⟩

end BorrowCheck.LLBCA

end
