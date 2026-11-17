module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ExitActTU
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SlShiftKit
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OutOffset
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActWrapCross
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterKillCarry

/-!
# Where a tracked outer borrow can be, and what the End-exit rewrites may cross (round m96C)

`reports/bc3-wC-m96.md`. Proof-only and additive: no rule, invariant or existing statement is
changed.

* **Arrival slots are buried** (question 1 (a)). The fourth disjunct of `Value.LandedAt` (inside a
  folded value hiding the loan's lifetime or a lifetime of its anchor chain) forces the lifetime to
  be hidden (`Value.InsideFoldedHidingChainAlong.mem_hidden_m96C`). The lifetime of a slot that
  receives an arrival is dead in `Γ^Ω` of the End run, hence not hidden; so a landed slot of a
  give-back is buried (`Value.Buried_m96C`: off every folded spine, deep below `⊥`, or in activated
  content), and so is every position below it (`Value.Buried_m96C.append_m96C`), which is then not
  exposed (`Value.LandedAt.not_exposed_below_m96C`).
* **The wrapper of a cyclic reserved borrow is exact** (question 1 (b)):
  `Env.CrbWrapExact_m96C`, the fact the row `actDissolve` needs when the dissolved borrow sits
  below its own activated wrapper.
* **ACT-TU⁺** (question 2): `Env.TrackedActUnimaged_m96C`, a tracked outer borrow has no congruence
  image of its current in the stored type of an activated anchor read at a BC-visible path. It
  gives ACT-TU at those anchors (`Env.TrackedActUnimaged_m96C.toUncrossableV_m96C`) and the
  hypothesis the activated NORM needs (`Env.TrackedActUnimaged_m96C.crossed_untracked_m96C`, with
  the step clause `Env.ActNormCrossImg_m96C`).

Round m100A (`reports/bc3-wA-m100.md`): ported to base300 (the `-Right` layer steps of
`Value.CongAt_m80I`); `Value.CongAt_m80I.prefix_m96C` and `Env.ActNormCrossImg_m96C` moved to
`Reorg/EndLifetimes/ActCongAt.lean` and `Value.ActImagedAt_m96C`, `Env.TrackedActUnimaged_m96C`
to `Reorg/EndLifetimes/ExitWrapStep.lean` (the step relations and the End-exit carry name
them); new `Env.TrackedActUnimaged_m96C.innerCross_m100A` (the crossing premise of an activated
rewrite from the step's clauses).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### Question 1 (a): a landed slot whose lifetime is not hidden is buried -/

/-- The fourth disjunct of `Value.LandedAt` holds only for a hidden lifetime: the fold on the path
    hides the lifetime itself, or a lifetime of its anchor chain, and the last pair of a chain
    names a hidden lifetime (`Env.mem_hidden_of_mem_anchors`). -/
theorem Value.InsideFoldedHidingChainAlong.mem_hidden_m96C {Ω : Env} {i : Nat} {b : BC.Binder}
    {root : Value} {P : PathElems} {α₀ : Lifetime} (hb : Ω.bindings[i]? = some (b, root))
    (h : root.InsideFoldedHidingChainAlong Ω P α₀) : α₀ ∈ Ω.hidden := by
  obtain ⟨Q, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, -, hr, hη⟩ := h
  rcases hη with hα | ⟨η, -, hch⟩
  · have hl : Ω.lookup i = some root := by simp [Env.lookup, hb]
    exact Env.mem_hidden_of_lookup hl α₀
      (hr.hidden_subset α₀ (by simp [Value.hidden, hα]))
  · have ht : Relation.TransGen (Env.ChainStep Ω) η α₀ := by
      classical
      simp only [Env.chain, Finset.mem_filter] at hch
      exact hch.2
    obtain ⟨c, -, hstep⟩ := Relation.TransGen.tail'_iff.mp ht
    exact Env.mem_hidden_of_mem_anchors hstep.1

/-- Proof-only (round m96C): **the position `P` of `root` is buried**: off every folded spine,
    deep below `⊥`, or in the content of an activated reserved node. These are the first three
    disjuncts of `Value.LandedAt`, and the negation of `Value.ExposedMB`. -/
def Value.Buried_m96C (D : BC.DeclCtx) (root : Value) (P : PathElems) : Prop :=
  ¬ root.FoldedSpineAlong P ∨ root.BelowBotD D P ∨ root.InArlArbContent P

/-- A buried position is not exposed. -/
theorem Value.Buried_m96C.not_exposed_m96C {root : Value} {P : PathElems}
    (h : root.Buried_m96C D P) : ¬ root.ExposedMB D P := by
  rintro ⟨hs, hb, ha⟩
  rcases h with h | h | h
  · exact h hs
  · exact hb h
  · exact ha h

/-- Activated content extends to longer paths. -/
theorem Value.InArlArbContent.append_m96C {root : Value} {P : PathElems}
    (h : root.InArlArbContent P) (X : PathElems) : root.InArlArbContent (P ++ X) := by
  obtain ⟨Q₀, R, u, rfl, hr, hu⟩ := h
  exact ⟨Q₀, R ++ X, u, by simp, hr, hu⟩

/-- Every position below a buried one is buried (in the same value). -/
theorem Value.Buried_m96C.append_m96C {root : Value} {P : PathElems}
    (h : root.Buried_m96C D P) (X : PathElems) : root.Buried_m96C D (P ++ X) := by
  rcases h with h | h | h
  · exact .inl fun hs => h (Value.FoldedSpineAlong.prefix P hs)
  · exact .inr (.inl (h.append_tuD X))
  · exact .inr (.inr (h.append_m96C X))

/-- **A landed slot whose lifetime is not hidden is buried**: the hiding-chain disjunct of
    `Value.LandedAt` is impossible. -/
theorem Value.LandedAt.buried_m96C {Ω : Env} {i : Nat} {b : BC.Binder} {root : Value}
    {P : PathElems} {α₀ : Lifetime} (hb : Ω.bindings[i]? = some (b, root))
    (h : root.LandedAt D Ω P α₀) (hα : α₀ ∉ Ω.hidden) : root.Buried_m96C D P := by
  rcases h with h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · exact absurd (h.mem_hidden_m96C hb) hα

/-- **No position at or below a landed slot of a non-hidden lifetime is exposed** (in the value
    that holds the slot). The pull-back across the arrival's write is the P3-X kit's
    (`Value.ExposedMB.landingBack_m23`). -/
theorem Value.LandedAt.not_exposed_below_m96C {Ω : Env} {i : Nat} {b : BC.Binder}
    {root : Value} {P : PathElems} {α₀ : Lifetime} (hb : Ω.bindings[i]? = some (b, root))
    (h : root.LandedAt D Ω P α₀) (hα : α₀ ∉ Ω.hidden) (X : PathElems) :
    ¬ root.ExposedMB D (P ++ X) :=
  ((h.buried_m96C hb hα).append_m96C X).not_exposed_m96C

/-! ### Question 1 (b): the activated wrapper of a cyclic reserved borrow -/

/-- Proof-only (round m96C): **the activated wrapper of a cyclic reserved borrow stores the
    borrow's own latest current type**. `ReorgEnd-ReservedBorrow-Cyclic` creates the pair in this
    form, inside the content of the cyclic reserved loan, which no `Value.Subtype` rule changes
    (`Subtype.cyclicResLoan` keeps the content); the fact is what makes the borrow written by
    `ReorgEnd-CyclicReservedBorrow` exact against its own wrapper. -/
def Env.CrbWrapExact_m96C (Ω : Env) : Prop :=
  ∀ (π : Path) (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
    (ℓ : LoanId) (Α_c : BC.LftSet) (β₀ : Lifetime) (β_b : Option Lifetime)
    (τ_b_0 τ_b τ_p' : BC.Ty) (τs : List BC.Ty),
    EnvRead Ω π (.activatedResBorrow α τ_p β τ_f
      (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p' τs)) →
    τ_p = latestFuture τ_p' τs

/-! ### Question 2: congruence images of tracked borrows -/

/-- ACT-TU⁺ holds when nothing is tracked. -/
theorem Env.TrackedActUnimaged_m96C.of_untracked_m96C {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : ∀ k a, a ∈ L k → a ∈ Φ k) : Env.TrackedActUnimaged_m96C D L Φ Ω := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w _ _ _ htr
  rcases htr with ⟨hl, hn⟩ | ⟨a, _, hl, hn⟩
  · exact absurd (h k α₀ hl) hn
  · exact absurd (h k a hl) hn

/-- ACT-TU⁺ for a smaller tracked family. -/
theorem Env.TrackedActUnimaged_m96C.mono_m96C {L L' Φ Φ' : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.TrackedActUnimaged_m96C D L Φ Ω) (hl : ∀ k, L' k ⊆ L k)
    (hΦ : ∀ k, Φ k ⊆ Φ' k) : Env.TrackedActUnimaged_m96C D L' Φ' Ω := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr htr
  refine h k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr ?_
  rcases htr with ⟨hm, hn⟩ | ⟨a, ha, hm, hn⟩
  · exact .inl ⟨hl k hm, fun hc => hn (hΦ k hc)⟩
  · exact .inr ⟨a, ha, hl k hm, fun hc => hn (hΦ k hc)⟩

/-- Proof-only (round m96C): `Value.ActCrossableAt_m80I` at a **visible** activated anchor, with
    the witness the consumer has (the node at the congruence `⊥` holds a mutable borrow off
    every `⊥`; `reports/bc3-wC-m85.md` (b)). -/
def Value.ActCrossableAtV_m96C (D : BC.DeclCtx) (root : Value) (S : PathElems) : Prop :=
  ∃ (Q : PathElems) (u : Value) (τ_s : BC.Ty) (c : Value) (P₁ P₂ : PathElems) (A : BC.Ty),
    S = Q ++ .loan :: P₁ ∧ root.VisibleAlong Q ∧ Read root Q u ∧
    u.actStored = some τ_s ∧ u.childAt .loan = some c ∧
    c.LoanSpineAlong false (P₁ ++ .deref :: P₂) ∧
    Value.CongAt_m80I D c τ_s (P₁ ++ .deref :: P₂) (.bot A)

/-- A borrow crossable at a visible activated anchor has a congruence image of its current
    there. -/
theorem Value.ActCrossableAtV_m96C.imaged_m96C {root : Value} {S : PathElems}
    (h : root.ActCrossableAtV_m96C D S) : root.ActImagedAt_m96C D S := by
  obtain ⟨Q, u, τ_s, c, P₁, P₂, A, hS, hQ, hr, hs, hc, hP, hA⟩ := h
  have hsplit : P₁ ++ .deref :: P₂ = (P₁ ++ [.deref]) ++ P₂ := by simp
  obtain ⟨X, hX⟩ := hA.prefix_m96C (P₁ ++ [.deref]) P₂ hsplit
  rw [hsplit] at hP
  exact ⟨Q, u, τ_s, c, P₁, X, hS, hQ, hr, hs, hc, Value.LoanSpineAlong.prefix_m86I _ hP, hX⟩

/-- Proof-only (round m96C): ACT-TU at visible activated anchors. -/
def Env.TrackedActUncrossableV_m96C (D : BC.DeclCtx) (L Φ : Nat → Finset Lifetime) (Ω : Env) :
    Prop :=
  ∀ (k : Nat) (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    (Env.outFrames^[k] Ω).OutsideCurFrame π →
    (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    ((α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ a, α = some a ∧ a ∈ L k ∧ a ∉ Φ k) →
    ¬ root.ActCrossableAtV_m96C D π.projs

/-- **ACT-TU⁺ gives ACT-TU at visible activated anchors.** -/
theorem Env.TrackedActUnimaged_m96C.toUncrossableV_m96C {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (h : Env.TrackedActUnimaged_m96C D L Φ Ω) : Env.TrackedActUncrossableV_m96C D L Φ Ω :=
  fun k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr htr hx =>
    h k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr htr hx.imaged_m96C

/-- **Under ACT-TU⁺ an activated rewrite at a visible anchor crosses no tracked borrow**. The data
    are those of `Env.ActNormStep` (or `Env.ExitWrapStepAct`) at a named binding `root` of the
    frames below the current one of `outFrames^[k] Ω`: the activated node `u` at the visible path
    `Q`, its stored type `τ_s`, its content `c`, the rewritten node at the loan spine `P` of `c`,
    and the clause `Env.ActNormCrossImg_m96C`. Every mutable borrow of `c` crossed by `P` then has
    an untracked initial lifetime and an untracked view at depth `k`. -/
theorem Env.TrackedActUnimaged_m96C.crossed_untracked_m96C {L Φ : Nat → Finset Lifetime}
    {Ω : Env} (hT : Env.TrackedActUnimaged_m96C D L Φ Ω) {k j : Nat} {x : String}
    {root u c : Value} {Q P : PathElems} {τ_s : BC.Ty}
    (hout : (Env.outFrames^[k] Ω).curFrame.bindings.length ≤ j)
    (hget : (Env.outFrames^[k] Ω).bindings[j]? = some (.named x, root))
    (hQ : root.VisibleAlong Q) (hrK : Read root Q u) (hs : u.actStored = some τ_s)
    (hc : u.childAt .loan = some c) (hP : c.LoanSpineAlong false P)
    (himg : Env.ActNormCrossImg_m96C D c τ_s P)
    {P₁ P₂ : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hPe : P = P₁ ++ .deref :: P₂)
    (hr : Read c P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    ¬ ((α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ a, α = some a ∧ a ∈ L k ∧ a ∉ Φ k) := by
  intro htr
  obtain ⟨X, hX⟩ := himg P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hPe hr
  have hrE : Read root (Q ++ .loan :: P₁) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    hrK.append (Read.cons_iff.mpr ⟨c, hc, hr⟩)
  have hsplit : P = (P₁ ++ [.deref]) ++ P₂ := by rw [hPe]; simp
  rw [hsplit] at hP
  exact hT k ⟨j, Q ++ .loan :: P₁⟩ x root ℓ α₀ α τ_p_0 τ_p w hout hget hrE htr
    ⟨Q, u, τ_s, c, P₁, X, rfl, hQ, hrK, hs, hc, Value.LoanSpineAlong.prefix_m86I _ hP, hX⟩

/-- Proof-only (round m96C): **the hypothesis of the corrected cascade arm of the End-exit
    kill-step carry**, per rewrite `Ω ↦ Ω'` of the content `c` of an anchor at the path `P` of
    `c`, in the named binding `i`: no mutable borrow of `c` crossed by `P` is tracked, at any depth
    whose frames below the current one contain the binding. (The borrows above the anchor keep
    their BC view, so they are not constrained; `reports/bc3-wC-m85.md` (d) asked them untracked
    too.) It is the first conjunct of `Call.Env.ActWrapUntracked_m83I`. -/
def Env.InnerCrossUntracked_m96C (L Φ : Nat → Finset Lifetime) (Ω : Env) (i : Nat) (c : Value)
    (P : PathElems) : Prop :=
  ∀ (k : Nat), Call.Env.outOffset (k + 1) Ω ≤ i →
    ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), P = P₁ ++ .deref :: P₂ →
      Read c P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ¬ ((α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ a, α = some a ∧ a ∈ L k ∧ a ∉ Φ k)

/-- The hypothesis holds when no mutable borrow is crossed inside the anchor (every existing
    producer of `Env.NormStepAtDepthF`, and `Env.ActNormStep` through an activated reserved
    borrow: `P = []`). -/
theorem Env.InnerCrossUntracked_m96C.of_noCross_m96C {L Φ : Nat → Finset Lifetime} {Ω : Env}
    {i : Nat} {c : Value} {P : PathElems}
    (h : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), P = P₁ ++ .deref :: P₂ →
      ¬ Read c P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    Env.InnerCrossUntracked_m96C L Φ Ω i c P :=
  fun _ _ P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hP hr => absurd hr (h P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hP)

/-- The hypothesis holds when nothing is tracked. -/
theorem Env.InnerCrossUntracked_m96C.of_untracked_m96C {L Φ : Nat → Finset Lifetime} {Ω : Env}
    {i : Nat} {c : Value} {P : PathElems} (h : ∀ k a, a ∈ L k → a ∈ Φ k) :
    Env.InnerCrossUntracked_m96C L Φ Ω i c P := by
  intro k _ P₁ P₂ ℓ α₀ α τ_p_0 τ_p w _ _ htr
  rcases htr with ⟨hl, hn⟩ | ⟨a, _, hl, hn⟩
  · exact absurd (h k α₀ hl) hn
  · exact absurd (h k a hl) hn

/-- **The crossing premise of an activated rewrite from ACT-TU⁺** (round m100A): an activated
    rewrite (the WRAP of `Env.ExitWrapStepAct`, the NORM of `Env.ActNormStep`) in the named binding
    `i`, whose step records in an outer frame the visibility of a crossed anchor
    (`Env.CrossVisible_m100A`) and the image of the crossed currents
    (`Env.ActNormCrossImg_m96C`), crosses no borrow tracked at a depth whose frames below the
    current one contain the binding (`Env.InnerCrossUntracked_m96C`, the first conjunct of
    `Call.Env.ActWrapUntracked_m83I`). -/
theorem Env.TrackedActUnimaged_m96C.innerCross_m100A {L Φ : Nat → Finset Lifetime} {Ω : Env}
    (hT : Env.TrackedActUnimaged_m96C D L Φ Ω) {i : Nat} {x : String} {root u c : Value}
    {Q P : PathElems} {τ_s : BC.Ty} (hget : Ω.bindings[i]? = some (.named x, root))
    (hrK : Read root Q u) (hs : u.actStored = some τ_s) (hc : u.childAt .loan = some c)
    (hP : c.LoanSpineAlong false P) (hvis : Env.CrossVisible_m100A root Q c P)
    (himg : Env.ActNormCrossImg_m96C D c τ_s P) :
    Env.InnerCrossUntracked_m96C L Φ Ω i c P := by
  intro k hk P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hPe hr
  have hvQ := hvis ⟨P₁, P₂, ℓ, α₀, α, τ_p_0, τ_p, w, hPe, hr⟩
  have hk' := hk
  rw [Call.Env.outOffset_succ_iterate] at hk'
  have hj : i - Call.Env.outOffset k Ω + Call.Env.outOffset k Ω = i := by omega
  exact hT.crossed_untracked_m96C (j := i - Call.Env.outOffset k Ω) (by omega)
    (by rw [Env.getElem?_iterate_outFrames, hj]; exact hget) hvQ hrK hs hc hP himg hPe hr

/-! ### Nodes no congruence image passes, and the companion fact for broken cycles -/

/-- No congruence image goes below a mutable loan node (a slot before its arrival). -/
theorem Value.CongAt_m80I.not_mutLoan_cons_m96C {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty} {τ X : BC.Ty} {e : PathElem} {P : PathElems} :
    ¬ Value.CongAt_m80I D (.mutLoan vis ℓ α₀ α τ_f τs) τ (e :: P) X := by
  intro h
  generalize hv : Value.mutLoan vis ℓ α₀ α τ_f τs = v at h
  generalize hP : e :: P = P' at h
  induction h with
  | nil => cases hP
  | tyMutLoan _ _ ih => exact ih hv hP
  | tyShrLoan _ _ ih => exact ih hv hP
  | tyResLoan _ _ ih => exact ih hv hP
  | tyResBorrow _ _ ih => exact ih hv hP
  | _ => cases hv

/-- No congruence image goes below an activated reserved borrow (the wrapper of a borrow written
    by `ReorgEnd-ReservedBorrow-Activate` or `ReorgEnd-CyclicReservedBorrow`). -/
theorem Value.CongAt_m80I.not_arb_cons_m96C {α : Option Lifetime} {τ_p : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {v : Value} {τ X : BC.Ty} {e : PathElem}
    {P : PathElems} :
    ¬ Value.CongAt_m80I D (.activatedResBorrow α τ_p β τ_f v) τ (e :: P) X := by
  intro h
  generalize hv : Value.activatedResBorrow α τ_p β τ_f v = v' at h
  generalize hP : e :: P = P' at h
  induction h with
  | nil => cases hP
  | tyMutLoan _ _ ih => exact ih hv hP
  | tyShrLoan _ _ ih => exact ih hv hP
  | tyResLoan _ _ ih => exact ih hv hP
  | tyResBorrow _ _ ih => exact ih hv hP
  | _ => cases hv

/-- No congruence image goes below a `⊥` value (the hide pass's wrap of an invisible borrow). -/
theorem Value.CongAt_m80I.not_botValue_cons_m96C {o : Option Value} {A τ X : BC.Ty}
    {e : PathElem} {P : PathElems} :
    ¬ Value.CongAt_m80I D (.bot o A) τ (e :: P) X := by
  intro h
  generalize hv : Value.bot o A = v at h
  generalize hP : e :: P = P' at h
  induction h with
  | nil => cases hP
  | tyMutLoan _ _ ih => exact ih hv hP
  | tyShrLoan _ _ ih => exact ih hv hP
  | tyResLoan _ _ ih => exact ih hv hP
  | tyResBorrow _ _ ih => exact ih hv hP
  | _ => cases hv

/-- Proof-only (round m96C): **the position `S` of `root` has a congruence image in the stored type
    of a visible activated anchor** (`Value.ActImagedAt_m96C` without the last dereference). -/
def Value.ActImagedPos_m96C (D : BC.DeclCtx) (root : Value) (S : PathElems) : Prop :=
  ∃ (Q : PathElems) (u : Value) (τ_s : BC.Ty) (c : Value) (P₁ : PathElems) (X : BC.Ty),
    S = Q ++ .loan :: P₁ ∧ root.VisibleAlong Q ∧ Read root Q u ∧
    u.actStored = some τ_s ∧ u.childAt .loan = some c ∧
    c.LoanSpineAlong false P₁ ∧ Value.CongAt_m80I D c τ_s P₁ X

/-- A borrow whose current is imaged is at an imaged position. -/
theorem Value.ActImagedAt_m96C.pos_m96C {root : Value} {S : PathElems}
    (h : root.ActImagedAt_m96C D S) : root.ActImagedPos_m96C D S := by
  obtain ⟨Q, u, τ_s, c, P₁, X, hS, hQ, hr, hs, hc, hP, hX⟩ := h
  obtain ⟨Y, hY⟩ := hX.prefix_m96C P₁ [.deref] rfl
  exact ⟨Q, u, τ_s, c, P₁, Y, hS, hQ, hr, hs, hc, Value.LoanSpineAlong.prefix_m86I _ hP, hY⟩

/-- Proof-only (round m96C): **the companion of ACT-TU⁺ between the break of a reserved cycle and
    its dissolution**, relative to the entry environment `Ω₀` of the End run: at every depth, a
    cyclic reserved borrow of a named binding of the frames below the current one that was not at
    the same path in `Ω₀` (it was moved by the run) is at no imaged position. It holds vacuously
    at the entry (`Ω = Ω₀`), is kept by the row `actGiveBack` (no image passes the arrival's slot),
    and is consumed by the row `actDissolve`, whose new borrow is written at the cyclic reserved
    borrow's own path (a cyclic reserved borrow that did not move is inside its cyclic reserved
    loan, by `Env.ClosedCycles` at the entry, and is not dissolved by `cyclicResBorrow`). -/
def Env.BrokenCrbUnimaged_m96C (D : BC.DeclCtx) (Ω Ω₀ : Env) : Prop :=
  ∀ (k : Nat) (π : Path) (x : String) (root : Value) (ℓ : LoanId) (Α_c : BC.LftSet)
    (β₀ : Lifetime) (β_b : Option Lifetime) (τ_b_0 τ_b τ_p : BC.Ty) (τs : List BC.Ty),
    (Env.outFrames^[k] Ω).OutsideCurFrame π →
    (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs) →
    (∀ (root₀ : Value), (Env.outFrames^[k] Ω₀).bindings[π.pos]? = some (.named x, root₀) →
      ¬ Read root₀ π.projs (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs)) →
    ¬ root.ActImagedPos_m96C D π.projs

end BorrowCheck.LLBCA

end
