module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KillStepTransports
public import BorrowCheck.LLBCA.Proofs.ProtWP2
public import BorrowCheck.LLBCA.EvalRvalue

/-!
# `held_loans_landed`: the transfer kit

`Env.HeldLoansLanded` (`reports/bc3-inv-held.md` §A, with `reports/bc3-atk-held.md`) asks every
hard loan of a held value whose lifetime is hidden to be landed relative to the held root. This
file gives the facts its producers use:
- `Env.HeldLoansLanded.of_landed`: the field from a landing in any environment with the same
  hidden lifetimes and fewer anchor pairs (landedness reads the environment only through the
  anchor chains, `Value.LandedAt.of_chain_kst`);
- `Value.LandedAt.cons`: a landing in a child is one in the parent, when the parent's step is a
  folded-spine step (box, MB, tuple, ADT field, the loan of FML/SL/RL(true)/ARL/ARB, conditional);
- hard-loan-free values: literals, and every copy (`Copy.not_hardLoanAt`, claim A-3). -/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### Hard loans along a path -/

/-- A hard loan below a child. -/
theorem Value.HardLoanAt.cons_exists {f : Value} {e : PathElem} {P : PathElems} {a : Lifetime}
    (h : f.HardLoanAt (e :: P) a) : ∃ c, f.childAt e = some c ∧ c.HardLoanAt P a := by
  rcases h with hL | ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr, ha⟩
  · unfold Value.LoanAt at hL
    rcases hL with ⟨vis, ℓ, α, τ_f, τs, hr⟩ | ⟨α, v, τ_f, τs, hr⟩
    · obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
      exact ⟨c, hc, .inl (.inl ⟨vis, ℓ, α, τ_f, τs, hr'⟩)⟩
    · obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
      exact ⟨c, hc, .inl (.inr ⟨α, v, τ_f, τs, hr'⟩)⟩
  · obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
    exact ⟨c, hc, .inr ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr', ha⟩⟩

/-- A hard loan at the root: the value is a mutable loan or a live reservation. -/
theorem Value.HardLoanAt.nil_cases {f : Value} {a : Lifetime} (h : f.HardLoanAt [] a) :
    (∃ vis ℓ α τ_f τs, f = .mutLoan vis ℓ a α τ_f τs) ∨
    (∃ α v τ_f τs, f = .virtualMutLoan a α v τ_f τs) ∨
    (∃ ℓ α₀ α τ_p v_c vis β₀ β τ_f τs, f = .resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) := by
  rcases h with hL | ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr, -⟩
  · unfold Value.LoanAt at hL
    rcases hL with ⟨vis, ℓ, α, τ_f, τs, hr⟩ | ⟨α, v, τ_f, τs, hr⟩
    · exact .inl ⟨vis, ℓ, α, τ_f, τs, Read.det (.base rfl rfl) hr⟩
    · exact .inr (.inl ⟨α, v, τ_f, τs, Read.det (.base rfl rfl) hr⟩)
  · exact .inr (.inr ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, Read.det (.base rfl rfl) hr⟩)

/-- A hard loan of a sub-value is one of the root. -/
theorem Value.HardLoanAt.append {root v : Value} {π P : PathElems} {a : Lifetime}
    (hr : Read root π v) (h : v.HardLoanAt P a) : root.HardLoanAt (π ++ P) a := by
  rcases h with hL | ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr', ha⟩
  · unfold Value.LoanAt at hL
    rcases hL with ⟨vis, ℓ, α, τ_f, τs, h'⟩ | ⟨α, w, τ_f, τs, h'⟩
    · exact .inl (.inl ⟨vis, ℓ, α, τ_f, τs, hr.append h'⟩)
    · exact .inl (.inr ⟨α, w, τ_f, τs, hr.append h'⟩)
  · exact .inr ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr.append hr', ha⟩

section Uncons

variable {f v : Value} {e : PathElem}


/-- A landing subject below a child. -/
theorem Value.LandSubjectAt.cons_exists {f : Value} {e : PathElem} {P : PathElems} {a : Lifetime}
    (h : f.LandSubjectAt (e :: P) a) : ∃ c, f.childAt e = some c ∧ c.LandSubjectAt P a := by
  rcases h with h | h
  · obtain ⟨c, hc, h'⟩ := h.cons_exists
    exact ⟨c, hc, .inl h'⟩
  · obtain ⟨n, hr, hn⟩ := Value.softLoanAt_iff.mp h
    obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
    exact ⟨c, hc, .inr (Value.softLoanAt_iff.mpr ⟨n, hr', hn⟩)⟩

/-- A landing subject at the root: a hard loan node or a soft node. -/
theorem Value.LandSubjectAt.nil_cases {f : Value} {a : Lifetime} (h : f.LandSubjectAt [] a) :
    (∃ vis ℓ α τ_f τs, f = .mutLoan vis ℓ a α τ_f τs) ∨
    (∃ α v τ_f τs, f = .virtualMutLoan a α v τ_f τs) ∨
    (∃ ℓ α₀ α τ_p v_c vis β₀ β τ_f τs, f = .resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) ∨
    f.SoftNode a := by
  rcases h with h | h
  · rcases h.nil_cases with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
  · obtain ⟨n, hr, hn⟩ := Value.softLoanAt_iff.mp h
    obtain rfl := Read.det hr (.base rfl rfl)
    exact .inr (.inr (.inr hn))

/-- A landing subject of a sub-value is one of the root. -/
theorem Value.LandSubjectAt.append {root v : Value} {π P : PathElems} {a : Lifetime}
    (hr : Read root π v) (h : v.LandSubjectAt P a) : root.LandSubjectAt (π ++ P) a := by
  rcases h with h | h
  · exact .inl (Value.HardLoanAt.append hr h)
  · obtain ⟨n, hr', hn⟩ := Value.softLoanAt_iff.mp h
    exact .inr (Value.softLoanAt_iff.mpr ⟨n, hr.append hr', hn⟩)

/-- A literal holds no landing subject. -/
theorem Value.lit_not_hardLoanAt {q : Option (SymbolicId × Bool)} {l : Literal} :
    ∀ P a, ¬ (Value.lit q l).LandSubjectAt P a := by
  intro P a h
  cases P with
  | nil =>
      rcases (Value.LandSubjectAt.nil_cases h) with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | h
      · cases h
      · cases h
      · cases h
      · simp [Value.SoftNode] at h
  | cons e P =>
      obtain ⟨c, hc, -⟩ := (Value.LandSubjectAt.cons_exists h)
      cases e with
      | _ => simp [Value.childAt] at hc

/-- **A copy holds no landing subject** (claim A-3 of `reports/bc3-inv-held.md`): LLBCα `Copy`
    builds no mutable loan, virtual mutable loan, reservation nor cyclic reserved loan. -/
theorem Copy.not_hardLoanAt {Δ : TyVarCtx} {Γ : BC.LftCtx} {v w : Value}
    (h : Copy D Δ Γ v w) : ∀ P a, ¬ w.LandSubjectAt P a := by
  induction h with
  | var _ hw _ _ ih =>
      subst hw
      intro P a hl
      cases P with
      | nil =>
          rcases (Value.LandSubjectAt.nil_cases hl) with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | h
          · cases h
          · cases h
          · cases h
          · simp [Value.SoftNode] at h
      | cons e P =>
          obtain ⟨c, hc, hl'⟩ := (Value.LandSubjectAt.cons_exists hl)
          cases e with
          | var =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact ih P a hl'
          | _ => simp [Value.childAt] at hc
  | lit _ hw =>
      subst hw
      exact Value.lit_not_hardLoanAt
  | literalValue _ hw =>
      subst hw
      exact Value.lit_not_hardLoanAt
  | shrBorrow _ hw =>
      subst hw
      intro P a hl
      cases P with
      | nil =>
          rcases (Value.LandSubjectAt.nil_cases hl) with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | h
          · cases h
          · cases h
          · cases h
          · simp [Value.SoftNode] at h
      | cons e P =>
          obtain ⟨c, hc, -⟩ := (Value.LandSubjectAt.cons_exists hl)
          cases e with
          | _ => simp [Value.childAt] at hc
  | tuple _ hw hlen _ ih =>
      subst hw
      intro P a hl
      cases P with
      | nil =>
          rcases (Value.LandSubjectAt.nil_cases hl) with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | h
          · cases h
          · cases h
          · cases h
          · simp [Value.SoftNode] at h
      | cons e P =>
          obtain ⟨c, hc, hl'⟩ := (Value.LandSubjectAt.cons_exists hl)
          cases e with
          | field i =>
              simp only [Value.childAt] at hc
              obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
              exact ih i (hlen ▸ hi) P a hl'
          | _ => simp [Value.childAt] at hc
  | adt _ hw hlen _ _ _ _ _ _ _ _ ih =>
      subst hw
      intro P a hl
      cases P with
      | nil =>
          rcases (Value.LandSubjectAt.nil_cases hl) with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | h
          · cases h
          · cases h
          · cases h
          · simp [Value.SoftNode] at h
      | cons e P =>
          obtain ⟨c, hc, hl'⟩ := (Value.LandSubjectAt.cons_exists hl)
          cases e with
          | field i =>
              simp only [Value.childAt] at hc
              obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
              exact ih i (hlen ▸ hi) P a hl'
          | _ => simp [Value.childAt] at hc
  | adtVariants _ hw hlen _ _ _ _ _ _ _ _ _ _ _ ih =>
      subst hw
      intro P a hl
      cases P with
      | nil =>
          rcases (Value.LandSubjectAt.nil_cases hl) with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | h
          · cases h
          · cases h
          · cases h
          · simp [Value.SoftNode] at h
      | cons e P =>
          obtain ⟨c, hc, hl'⟩ := (Value.LandSubjectAt.cons_exists hl)
          cases e with
          | field i =>
              simp only [Value.childAt] at hc
              obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
              exact ih i (hlen ▸ hi) P a hl'
          | _ => simp [Value.childAt] at hc
  | variantsSkip _ _ ih => exact ih
  | shrLoan _ _ ih => exact ih
  | virtualMutLoanSkip _ _ ih => exact ih
  | fakeMutLoanSkip _ _ ih => exact ih
  | activatedResBorrowSkip _ _ ih => exact ih
  | activatedResLoanSkip _ _ ih => exact ih
  | botSkip _ _ ih | deadMutBorrowSkip _ _ ih | deadShrBorrowSkip _ _ ih => exact ih
  | symbolicElim _ hw _ _ =>
      subst hw
      exact Value.lit_not_hardLoanAt
  | ifThenElseSkip _ _ ih => exact ih
  | ifThenElse _ hw _ _ _ ih =>
      subst hw
      intro P a hl
      cases P with
      | nil =>
          rcases (Value.LandSubjectAt.nil_cases hl) with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | h
          · cases h
          · cases h
          · cases h
          · simp [Value.SoftNode] at h
      | cons e P =>
          obtain ⟨c, hc, hl'⟩ := (Value.LandSubjectAt.cons_exists hl)
          cases e with
          | ifThenElse =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact ih P a hl'
          | _ => simp [Value.childAt] at hc
  | fnPtr _ hw =>
      subst hw
      intro P a hl
      cases P with
      | nil =>
          rcases (Value.LandSubjectAt.nil_cases hl) with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | h
          · cases h
          · cases h
          · cases h
          · simp [Value.SoftNode] at h
      | cons e P =>
          obtain ⟨c, hc, -⟩ := (Value.LandSubjectAt.cons_exists hl)
          cases e with
          | _ => simp [Value.childAt] at hc

/-! ### Landedness below a folded-spine step -/

section Cons

variable {f v : Value} {e : PathElem}

theorem Value.TypeAnchor.cons (hc : f.childAt e = some v)
    (hsp : ∀ Y, f.FoldedSpineAlong (e :: Y) ↔ v.FoldedSpineAlong Y) {Q : PathElems} {w : Value}
    {τ : BC.Ty} (h : v.TypeAnchor D Q w τ) : f.TypeAnchor D (e :: Q) w τ := by
  have hrd : ∀ {Q : PathElems} {N : Value}, Read v Q N → Read f (e :: Q) N := fun hr =>
    Read.cons_iff.mpr ⟨v, hc, hr⟩
  obtain ⟨Q₀, hsQ, hr, hk⟩ := h
  refine ⟨e :: Q₀, (hsp Q₀).mpr hsQ, hrd hr, ?_⟩
  rcases hk with ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hr₀, hT, hτ⟩ |
      ⟨α, τ_p, β, τ_f, c, rfl, hr₀, hτ⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl, hr₀, hcs, hcl, hτ⟩
  · exact .inl ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hrd hr₀, hT, hτ⟩
  · exact .inr (.inl ⟨α, τ_p, β, τ_f, c, rfl, hrd hr₀, hτ⟩)
  · exact .inr (.inr ⟨α, τ_p, τ_c, β, τ_f, c, rfl, hrd hr₀, hcs, hcl, hτ⟩)

theorem Value.BelowBotD.cons (hc : f.childAt e = some v)
    (hsp : ∀ Y, f.FoldedSpineAlong (e :: Y) ↔ v.FoldedSpineAlong Y) {S : PathElems}
    (h : v.BelowBotD D S) : f.BelowBotD D (e :: S) := by
  obtain ⟨Q, w, τ, S₁, S₂, A, rfl, ha, hs⟩ := h
  exact ⟨e :: Q, w, τ, S₁, S₂, A, rfl, ha.cons hc hsp, hs⟩

theorem Value.InArlArbContent.cons (hc : f.childAt e = some v) {S : PathElems}
    (h : v.InArlArbContent S) : f.InArlArbContent (e :: S) := by
  obtain ⟨Q₀, R, u, rfl, hr, hu⟩ := h
  exact ⟨e :: Q₀, R, u, rfl, Read.cons_iff.mpr ⟨v, hc, hr⟩, hu⟩

theorem Value.InsideFoldedHidingChainAlong.cons (hc : f.childAt e = some v) {Ω : Env}
    {S : PathElems} {α₀ : Lifetime} (h : v.InsideFoldedHidingChainAlong Ω S α₀) :
    f.InsideFoldedHidingChainAlong Ω (e :: S) α₀ := by
  obtain ⟨Q, e', S', T, n, αs, τs, υs, ηs, ζ, φ, rfl, hr, hη⟩ := h
  exact ⟨e :: Q, e', S', T, n, αs, τs, υs, ηs, ζ, φ, rfl, Read.cons_iff.mpr ⟨v, hc, hr⟩, hη⟩

/-- **A landing in a child is one in its parent**, along a folded-spine step of the parent. -/
theorem Value.LandedAt.cons (hc : f.childAt e = some v)
    (hsp : ∀ Y, f.FoldedSpineAlong (e :: Y) ↔ v.FoldedSpineAlong Y) {Ω : Env} {S : PathElems}
    {α₀ : Lifetime} (h : v.LandedAt D Ω S α₀) : f.LandedAt D Ω (e :: S) α₀ := by
  rcases h with h | h | h | h
  · exact .inl fun h' => h ((hsp S).mp h')
  · exact .inr (.inl (h.cons hc hsp))
  · exact .inr (.inr (.inl (h.cons hc)))
  · exact .inr (.inr (.inr (h.cons hc)))

end Cons

/-! ### Landedness at a sub-value along a mutable place path -/

/-- The head of a step the landing kit may leave: no folded ADT, activated reserved loan or
    activated reserved borrow (`reports/bc3-atk-held.md` A-2: a mutable place path never enters
    one, and selects fields of constructed ADTs only). -/
def Value.UnconsHead (f : Value) : Prop :=
  (∀ T n αs τs vs ηs ζ φ, f ≠ .adt T n false αs τs vs ηs ζ φ) ∧
  (∀ α τ_p τ_c β τ_f c, f ≠ .activatedResLoan α τ_p τ_c β τ_f c) ∧
  (∀ α τ_p β τ_f c, f ≠ .activatedResBorrow α τ_p β τ_f c)

theorem Value.unconsHead_of
    (h₁ : ∀ T n αs τs vs ηs ζ φ, f ≠ .adt T n false αs τs vs ηs ζ φ)
    (h₂ : ∀ α τ_p τ_c β τ_f c, f ≠ .activatedResLoan α τ_p τ_c β τ_f c)
    (h₃ : ∀ α τ_p β τ_f c, f ≠ .activatedResBorrow α τ_p β τ_f c) : f.UnconsHead :=
  ⟨h₁, h₂, h₃⟩

private theorem read_uncons (hc : f.childAt e = some v) {Q : PathElems} {N : Value}
    (hr : Read f (e :: Q) N) : Read v Q N := by
  obtain ⟨c, hc', hr'⟩ := Read.cons_iff.mp hr
  rw [hc] at hc'
  cases hc'
  exact hr'

theorem Value.TypeAnchor.ne_nil {Q : PathElems} {w : Value} {τ : BC.Ty}
    (h : f.TypeAnchor D Q w τ) : Q ≠ [] := by
  obtain ⟨Q₀, -, -, hk⟩ := h
  rcases hk with ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, -⟩ | ⟨_, _, _, _, _, rfl, -⟩ |
      ⟨_, _, _, _, _, _, rfl, -⟩
  · simp
  · simp
  · simp

theorem Value.TypeAnchor.uncons (hc : f.childAt e = some v)
    (hsp : ∀ Y, f.FoldedSpineAlong (e :: Y) ↔ v.FoldedSpineAlong Y) (hf : f.UnconsHead)
    {Q : PathElems} {w : Value} {τ : BC.Ty} (h : f.TypeAnchor D (e :: Q) w τ) :
    v.TypeAnchor D Q w τ := by
  obtain ⟨Q₀, hsQ, hr, hk⟩ := h
  cases Q₀ with
  | nil =>
      exfalso
      rcases hk with ⟨_, _, _, _, _, _, _, _, _, _, _, -, hr₀, -⟩ | ⟨_, _, _, _, _, -, hr₀, -⟩ |
          ⟨_, _, _, _, _, _, -, hr₀, -⟩
      · exact hf.1 _ _ _ _ _ _ _ _ (Read.det (.base rfl rfl) hr₀)
      · exact hf.2.2 _ _ _ _ _ (Read.det (.base rfl rfl) hr₀)
      · exact hf.2.1 _ _ _ _ _ _ (Read.det (.base rfl rfl) hr₀)
  | cons e' Q₀ =>
      refine ⟨Q₀, ?_, read_uncons hc hr, ?_⟩
      · rcases hk with ⟨_, _, _, _, _, _, _, _, _, _, _, hQ, -⟩ | ⟨_, _, _, _, _, hQ, -⟩ |
            ⟨_, _, _, _, _, _, hQ, -⟩
        · obtain ⟨rfl, -⟩ := List.cons.inj hQ
          exact (hsp Q₀).mp hsQ
        · obtain ⟨rfl, -⟩ := List.cons.inj hQ
          exact (hsp Q₀).mp hsQ
        · obtain ⟨rfl, -⟩ := List.cons.inj hQ
          exact (hsp Q₀).mp hsQ
      · rcases hk with ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, hQ, hr₀, hT, hτ⟩ |
            ⟨α, τ_p, β, τ_f, c, hQ, hr₀, hτ⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, hQ, hr₀, hcs, hcl, hτ⟩
        · obtain ⟨rfl, rfl⟩ := List.cons.inj hQ
          exact .inl ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, read_uncons hc hr₀, hT, hτ⟩
        · obtain ⟨rfl, rfl⟩ := List.cons.inj hQ
          exact .inr (.inl ⟨α, τ_p, β, τ_f, c, rfl, read_uncons hc hr₀, hτ⟩)
        · obtain ⟨rfl, rfl⟩ := List.cons.inj hQ
          exact .inr (.inr ⟨α, τ_p, τ_c, β, τ_f, c, rfl, read_uncons hc hr₀, hcs, hcl, hτ⟩)

theorem Value.BelowBotD.uncons (hc : f.childAt e = some v)
    (hsp : ∀ Y, f.FoldedSpineAlong (e :: Y) ↔ v.FoldedSpineAlong Y) (hf : f.UnconsHead)
    {S : PathElems} (h : f.BelowBotD D (e :: S)) : v.BelowBotD D S := by
  obtain ⟨Q, w, τ, S₁, S₂, A, hS, ha, hs⟩ := h
  cases Q with
  | nil => exact absurd rfl ha.ne_nil
  | cons e' Q =>
      simp only [List.cons_append, List.cons.injEq] at hS
      obtain ⟨rfl, rfl⟩ := hS
      exact ⟨Q, w, τ, S₁, S₂, A, rfl, ha.uncons hc hsp hf, hs⟩

theorem Value.InArlArbContent.uncons (hc : f.childAt e = some v) (hf : f.UnconsHead)
    {S : PathElems} (h : f.InArlArbContent (e :: S)) : v.InArlArbContent S := by
  obtain ⟨Q₀, R, u, hP, hr, hu⟩ := h
  cases Q₀ with
  | nil =>
      exfalso
      obtain rfl := Read.det (.base rfl rfl) hr
      rcases hu with ⟨_, _, _, _, _, hu⟩ | ⟨_, _, _, _, _, _, hu⟩
      · exact hf.2.2 _ _ _ _ _ hu
      · exact hf.2.1 _ _ _ _ _ _ hu
  | cons e' Q₀ =>
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, rfl⟩ := hP
      exact ⟨Q₀, R, u, rfl, read_uncons hc hr, hu⟩

theorem Value.InsideFoldedHidingChainAlong.uncons (hc : f.childAt e = some v)
    (hf : f.UnconsHead) {Ω : Env} {S : PathElems} {α₀ : Lifetime}
    (h : f.InsideFoldedHidingChainAlong Ω (e :: S) α₀) :
    v.InsideFoldedHidingChainAlong Ω S α₀ := by
  obtain ⟨Q, e', S', T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη⟩ := h
  cases Q with
  | nil => exact absurd (Read.det (.base rfl rfl) hr) (hf.1 _ _ _ _ _ _ _ _)
  | cons e'' Q =>
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, rfl⟩ := hP
      exact ⟨Q, e', S', T, n, αs, τs, υs, ηs, ζ, φ, rfl, read_uncons hc hr, hη⟩

/-- **A landing in a parent is one in its child**, along a folded-spine step whose head is no
    folded ADT and no activated reserved node. -/
theorem Value.LandedAt.uncons (hc : f.childAt e = some v)
    (hsp : ∀ Y, f.FoldedSpineAlong (e :: Y) ↔ v.FoldedSpineAlong Y) (hf : f.UnconsHead)
    {Ω : Env} {S : PathElems} {α₀ : Lifetime} (h : f.LandedAt D Ω (e :: S) α₀) :
    v.LandedAt D Ω S α₀ := by
  rcases h with h | h | h | h
  · exact .inl fun h' => h ((hsp S).mpr h')
  · exact .inr (.inl (h.uncons hc hsp hf))
  · exact .inr (.inr (.inl (h.uncons hc hf)))
  · exact .inr (.inr (.inr (h.uncons hc hf)))

/-- **Landedness at the value of a mutable place** (`reports/bc3-inv-held.md` (A3) `ofSubroot`,
    with `reports/bc3-atk-held.md` A-2): along a `MutRead` path selecting fields of constructed
    ADTs only and no virtual bottom, a landing at `π ++ P` in the root is one at `P` in the
    value read at `π`. -/
theorem Value.LandedAt.ofMutRead {root v : Value} {π : PathElems} (h : MutRead root π v)
    (hup : root.UnfoldedPath π) (hb : PathElem.bot ∉ π) {Ω : Env} {P : PathElems}
    {α₀ : Lifetime} (hl : root.LandedAt D Ω (π ++ P) α₀) : v.LandedAt D Ω P α₀ := by
  induction h with
  | base hP hv =>
      subst hP hv
      exact hl
  | derefBox hv hP _ ih =>
      subst hv hP
      cases hup with
      | nil h => cases h
      | step he hc _ hup' =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj he
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih hup' (by simpa using hb) (hl.uncons rfl (fun _ => Iff.rfl)
            (Value.unconsHead_of (fun _ _ _ _ _ _ _ _ h => by cases h)
              (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)))
  | derefMutBorrow hv hP _ ih =>
      subst hv hP
      cases hup with
      | nil h => cases h
      | step he hc _ hup' =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj he
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih hup' (by simpa using hb) (hl.uncons rfl (fun _ => Iff.rfl)
            (Value.unconsHead_of (fun _ _ _ _ _ _ _ _ h => by cases h)
              (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)))
  | fakeMutLoan hv hP _ ih =>
      subst hv hP
      cases hup with
      | nil h => cases h
      | step he hc _ hup' =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj he
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih hup' (by simpa using hb) (hl.uncons rfl (fun _ => Iff.rfl)
            (Value.unconsHead_of (fun _ _ _ _ _ _ _ _ h => by cases h)
              (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)))
  | resLoan hv hP _ ih =>
      subst hv hP
      cases hup with
      | nil h => cases h
      | step he hc _ hup' =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj he
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih hup' (by simpa using hb) (hl.uncons rfl (fun _ => Iff.rfl)
            (Value.unconsHead_of (fun _ _ _ _ _ _ _ _ h => by cases h)
              (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)))
  | virtualBottom _ hP _ _ =>
      subst hP
      simp at hb
  | fieldTuple hv hg hP _ ih =>
      subst hv hP
      cases hup with
      | nil h => cases h
      | step he hc _ hup' =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj he
          simp only [Value.childAt] at hc
          rw [hg] at hc
          cases hc
          exact ih hup' (by simpa using hb) (hl.uncons (by simp only [Value.childAt]; exact hg)
            (fun Y => by
              simp only [Value.FoldedSpineAlong]
              exact ⟨fun ⟨w, hw, h⟩ => by rw [hg] at hw; cases hw; exact h,
                fun h => ⟨_, hg, h⟩⟩)
            (Value.unconsHead_of (fun _ _ _ _ _ _ _ _ h => by cases h)
              (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)))
  | fieldAdt hv hg hP _ ih =>
      subst hv hP
      cases hup with
      | nil h => cases h
      | step he hc hcons hup' =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj he
          simp only [Value.childAt] at hc
          rw [hg] at hc
          cases hc
          have ht := hcons rfl rfl
          subst ht
          exact ih hup' (by simpa using hb) (hl.uncons (by simp only [Value.childAt]; exact hg)
            (fun Y => by
              simp only [Value.FoldedSpineAlong]
              exact ⟨fun ⟨w, hw, h⟩ => by rw [hg] at hw; cases hw; exact h,
                fun h => ⟨_, hg, h⟩⟩)
            (Value.unconsHead_of (fun _ _ _ _ _ _ _ _ h => by cases h)
              (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)))

end Uncons

/-! ### Producing `held_loans_landed` -/

/-- **`held_loans_landed` from landings in another environment** with the same hidden lifetimes
    and no more anchor pairs (landedness only reads the anchor chains). -/
theorem Env.HeldLoansLanded.of_landed {held : List Value} {Ω E : Env}
    (hH : ∀ a, a ∈ (Env.consAnonList held Ω).hidden ↔ a ∈ E.hidden)
    (hA : ∀ p ∈ E.anchors, p ∈ (Env.consAnonList held Ω).anchors)
    (hv : ∀ (k : Nat) (v : Value) (P : PathElems) (α₀ : Lifetime), held[k]? = some v →
      v.LandSubjectAt P α₀ → α₀ ∈ E.hidden →
      v.LandedAt D E P α₀) :
    Env.HeldLoansLanded D held Ω := fun k v P α₀ hk hl hh =>
  (hv k v P α₀ hk hl ((hH α₀).mp hh)).of_chain_kst
    (Env.chain_mono (fun x hx => (hH x).mpr hx) hA α₀)

/-- `held_loans_landed` when no held value holds a hard loan. -/
theorem Env.HeldLoansLanded.of_hardFree {held : List Value} {Ω : Env}
    (h : ∀ (k : Nat) (v : Value), held[k]? = some v → ∀ P a, ¬ v.LandSubjectAt P a) :
    Env.HeldLoansLanded D held Ω :=
  fun k v P α₀ hk hl _ => absurd hl (h k v hk P α₀)

/-- **Pushing a held value with no hard loan** on held values whose loans are landed, keeping the
    hidden lifetimes and the anchor pairs. -/
theorem Env.HeldLoansLanded.push_hardFree {held : List Value} {Ω : Env} {out : Value}
    (h : Env.HeldLoansLanded D held Ω) (hout : ∀ P a, ¬ out.LandSubjectAt P a)
    (hH : ∀ a, a ∈ (Env.consAnonList (out :: held) Ω).hidden ↔
      a ∈ (Env.consAnonList held Ω).hidden)
    (hA : ∀ p ∈ (Env.consAnonList held Ω).anchors, p ∈ (Env.consAnonList (out :: held) Ω).anchors) :
    Env.HeldLoansLanded D (out :: held) Ω := by
  refine Env.HeldLoansLanded.of_landed hH hA fun k v P α₀ hk hl hh => ?_
  cases k with
  | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      exact absurd hl (hout P α₀)
  | succ k =>
      simp only [List.getElem?_cons_succ] at hk
      exact h k v P α₀ hk hl hh

/-- **Pushing a held value whose hard loans are landed** in the source environment, which has
    the target's hidden lifetimes and no more anchor pairs (a move, `Value.LandedAt.ofMutRead`). -/
theorem Env.HeldLoansLanded.push_landed {held : List Value} {Ω Ω' : Env} {out : Value}
    (h : Env.HeldLoansLanded D held Ω)
    (hH : ∀ a, a ∈ (Env.consAnonList (out :: held) Ω').hidden ↔
      a ∈ (Env.consAnonList held Ω).hidden)
    (hA : ∀ p ∈ (Env.consAnonList held Ω).anchors,
      p ∈ (Env.consAnonList (out :: held) Ω').anchors)
    (hout : ∀ P a, out.LandSubjectAt P a → a ∈ (Env.consAnonList held Ω).hidden →
      out.LandedAt D (Env.consAnonList held Ω) P a) :
    Env.HeldLoansLanded D (out :: held) Ω' := by
  refine Env.HeldLoansLanded.of_landed hH hA fun k v P α₀ hk hl hh => ?_
  cases k with
  | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      exact hout P α₀ hl hh
  | succ k =>
      simp only [List.getElem?_cons_succ] at hk
      exact h k v P α₀ hk hl hh

/-- **Packing held values into an aggregate** (tuple, constructed ADT; `reports/bc3-inv-held.md`
    (A3)): every child of the new held value is one of the packed values, along a folded-spine
    step, and the aggregate itself is no hard loan; the hidden lifetimes and anchor pairs are
    those of the packed stack. -/
theorem Env.HeldLoansLanded.pack {vs held : List Value} {Ω : Env} {out : Value}
    (h : Env.HeldLoansLanded D (vs.reverse ++ held) Ω)
    (hH : ∀ a, a ∈ (Env.consAnonList (out :: held) Ω).hidden ↔
      a ∈ (Env.consAnonList (vs.reverse ++ held) Ω).hidden)
    (hA : ∀ p ∈ (Env.consAnonList (vs.reverse ++ held) Ω).anchors,
      p ∈ (Env.consAnonList (out :: held) Ω).anchors)
    (hout : ∀ e c, out.childAt e = some c →
      c ∈ vs ∧ ∀ Y, out.FoldedSpineAlong (e :: Y) ↔ c.FoldedSpineAlong Y)
    (hnil : ∀ a, ¬ out.LandSubjectAt [] a) :
    Env.HeldLoansLanded D (out :: held) Ω := by
  refine Env.HeldLoansLanded.of_landed hH hA fun k v P α₀ hk hl hh => ?_
  cases k with
  | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      cases P with
      | nil => exact absurd hl (hnil α₀)
      | cons e Q =>
          obtain ⟨c, hc, hlc⟩ := (Value.LandSubjectAt.cons_exists hl)
          obtain ⟨hmem, hsp⟩ := hout e c hc
          obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp
            (List.mem_append_left held (List.mem_reverse.mpr hmem))
          exact (h j c Q α₀ hj hlc hh).cons hc hsp
  | succ k =>
      simp only [List.getElem?_cons_succ] at hk
      have hk' : (vs.reverse ++ held)[vs.length + k]? = some v := by
        rw [List.getElem?_append_right (by simp)]
        simpa using hk
      exact h _ v P α₀ hk' hl hh

/-- The aggregate-step data of `Env.HeldLoansLanded.pack` for a tuple. -/
theorem Value.tuple_packStep {vs : List Value} :
    (∀ e c, (Value.tuple vs).childAt e = some c →
      c ∈ vs ∧ ∀ Y, (Value.tuple vs).FoldedSpineAlong (e :: Y) ↔ c.FoldedSpineAlong Y) ∧
    ∀ a, ¬ (Value.tuple vs).LandSubjectAt [] a := by
  refine ⟨fun e c hc => ?_, fun a hl => ?_⟩
  · cases e with
    | field i =>
        simp only [Value.childAt] at hc
        refine ⟨List.mem_of_getElem? hc, fun Y => ?_⟩
        simp only [Value.FoldedSpineAlong]
        exact ⟨fun ⟨w, hw, h⟩ => by rw [hc] at hw; cases hw; exact h, fun h => ⟨_, hc, h⟩⟩
    | _ => simp [Value.childAt] at hc
  · rcases (Value.LandSubjectAt.nil_cases hl) with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | h
    · cases h
    · cases h
    · cases h
    · simp [Value.SoftNode] at h

/-- The aggregate-step data of `Env.HeldLoansLanded.pack` for a constructed ADT. -/
theorem Value.adt_packStep {T : String} {n : Nat} {c₀ : Bool} {αs : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} :
    (∀ e c, (Value.adt T n c₀ αs τs vs ηs ζ φ).childAt e = some c →
      c ∈ vs ∧ ∀ Y, (Value.adt T n c₀ αs τs vs ηs ζ φ).FoldedSpineAlong (e :: Y) ↔
        c.FoldedSpineAlong Y) ∧
    ∀ a, ¬ (Value.adt T n c₀ αs τs vs ηs ζ φ).LandSubjectAt [] a := by
  refine ⟨fun e c hc => ?_, fun a hl => ?_⟩
  · cases e with
    | field i =>
        simp only [Value.childAt] at hc
        refine ⟨List.mem_of_getElem? hc, fun Y => ?_⟩
        simp only [Value.FoldedSpineAlong]
        exact ⟨fun ⟨w, hw, h⟩ => by rw [hc] at hw; cases hw; exact h, fun h => ⟨_, hc, h⟩⟩
    | _ => simp [Value.childAt] at hc
  · rcases (Value.LandSubjectAt.nil_cases hl) with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | h
    · cases h
    · cases h
    · cases h
    · simp [Value.SoftNode] at h

/-- **A one-child wrapper's hard loans are landed** when its child's are, along a folded-spine
    step (`&mut`: the new borrow wraps the place's value; `Box::new`). -/
theorem Value.LandedAt.wrapOne {f c : Value} {e : PathElem} {E : Env} {a : Lifetime}
    (hc : ∀ e' c', f.childAt e' = some c' → e' = e ∧ c' = c)
    (hsp : ∀ Y, f.FoldedSpineAlong (e :: Y) ↔ c.FoldedSpineAlong Y)
    (hnil : ¬ f.LandSubjectAt [] a) (hcl : ∀ Q, c.LandSubjectAt Q a → c.LandedAt D E Q a) :
    ∀ P, f.LandSubjectAt P a → f.LandedAt D E P a := by
  intro P hl
  cases P with
  | nil => exact absurd hl hnil
  | cons e' Q =>
      obtain ⟨c', hc', hlc⟩ := (Value.LandSubjectAt.cons_exists hl)
      obtain ⟨rfl, rfl⟩ := hc e' c' hc'
      exact (hcl Q hlc).cons hc' hsp

/-- A mutable borrow is no hard loan. -/
theorem Value.mutBorrow_not_hardLoanAt_nil {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} {a : Lifetime} :
    ¬ (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).LandSubjectAt [] a := fun hl => by
  rcases (Value.LandSubjectAt.nil_cases hl) with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | h
  · cases h
  · cases h
  · cases h
  · simp [Value.SoftNode] at h

/-- A box is no hard loan. -/
theorem Value.box_not_hardLoanAt_nil {w : Value} {a : Lifetime} :
    ¬ (Value.box w).LandSubjectAt [] a := fun hl => by
  rcases (Value.LandSubjectAt.nil_cases hl) with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | h
  · cases h
  · cases h
  · cases h
  · simp [Value.SoftNode] at h

/-- The aggregate-step data of `Env.HeldLoansLanded.pack` for a box (`Box::new`). -/
theorem Value.box_packStep {w : Value} :
    (∀ e c, (Value.box w).childAt e = some c →
      c ∈ [w] ∧ ∀ Y, (Value.box w).FoldedSpineAlong (e :: Y) ↔ c.FoldedSpineAlong Y) ∧
    ∀ a, ¬ (Value.box w).LandSubjectAt [] a := by
  refine ⟨fun e c hc => ?_, fun a => Value.box_not_hardLoanAt_nil⟩
  cases e with
  | deref =>
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact ⟨List.mem_singleton_self _, fun _ => Iff.rfl⟩
  | _ => simp [Value.childAt] at hc

/-- A shared borrow holds no landing subject. -/
theorem Value.shrBorrow_not_hardLoanAt {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Ty}
    {α : Option Lifetime} {τ : BC.Ty} :
    ∀ P a, ¬ (Value.shrBorrow ℓ α₀ τ₀ α τ).LandSubjectAt P a := by
  intro P a hl
  cases P with
  | nil =>
      rcases (Value.LandSubjectAt.nil_cases hl) with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | h
      · cases h
      · cases h
      · cases h
      · simp [Value.SoftNode] at h
  | cons e P =>
      obtain ⟨c, hc, -⟩ := (Value.LandSubjectAt.cons_exists hl)
      cases e with
      | _ => simp [Value.childAt] at hc

/-- A reserved borrow holds no landing subject. -/
theorem Value.resBorrow_not_hardLoanAt {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
    {τ_p : BC.Ty} {τs : List BC.Ty} {β : Option Lifetime} {τ_f_0 τ_f : BC.Ty} :
    ∀ P a, ¬ (Value.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f).LandSubjectAt P a := by
  intro P a hl
  cases P with
  | nil =>
      rcases (Value.LandSubjectAt.nil_cases hl) with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | h
      · cases h
      · cases h
      · cases h
      · simp [Value.SoftNode] at h
  | cons e P =>
      obtain ⟨c, hc, -⟩ := (Value.LandSubjectAt.cons_exists hl)
      cases e with
      | _ => simp [Value.childAt] at hc

/-- A function pointer holds no landing subject. -/
theorem Value.fnPtr_not_hardLoanAt {f : String} {τs : List BC.Ty} {τ τ' : BC.Ty} :
    ∀ P a, ¬ (Value.fnPtr f τs τ τ').LandSubjectAt P a := by
  intro P a hl
  cases P with
  | nil =>
      rcases (Value.LandSubjectAt.nil_cases hl) with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | h
      · cases h
      · cases h
      · cases h
      · simp [Value.SoftNode] at h
  | cons e P =>
      obtain ⟨c, hc, -⟩ := (Value.LandSubjectAt.cons_exists hl)
      cases e with
      | _ => simp [Value.childAt] at hc

/-- `held_loans_landed` for a single held value with no hard loan. -/
theorem Env.HeldLoansLanded.single_hardFree {Ω : Env} {out : Value}
    (h : ∀ P a, ¬ out.LandSubjectAt P a) : Env.HeldLoansLanded D [out] Ω :=
  Env.HeldLoansLanded.of_hardFree fun k v hk => by
    cases k with
    | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        exact hk ▸ h
    | succ k => simp at hk

/-- **Pushing a held value with no hard loan and no hidden lifetime.** -/
theorem Env.HeldLoansLanded.push_noHidden {held : List Value} {Ω : Env} {out : Value}
    (h : Env.HeldLoansLanded D held Ω) (hout : ∀ P a, ¬ out.LandSubjectAt P a)
    (hu : out.hidden = []) : Env.HeldLoansLanded D (out :: held) Ω := by
  have hT : Env.consAnonList (out :: held) Ω = Env.consAnon out (Env.consAnonList held Ω) := rfl
  refine h.push_hardFree hout (fun a => by rw [hT, Env.hidden_consAnon, hu, List.nil_append])
    fun p hp => ?_
  rw [hT, Env.anchors_consAnon, Value.anchorList_eq_nil_of_hidden hu, List.nil_append]
  exact hp

end BorrowCheck.LLBCA

end
