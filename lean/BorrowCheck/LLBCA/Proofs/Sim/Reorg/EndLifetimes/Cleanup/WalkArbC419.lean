module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkArb332

/-!
# AWc in an activated content: the crossing fact (round m423B, R-AWC)

Round m423B (`reports/bc3-wI-m419.md` cp. 3 and its round plan R-AWC, `reports/bc3-wC-m421.md`
C3). An AWc step (`Env.PostWalkStepAWc_m419I`) wrapping a node at the loan-spine path `R` of the
content `c` of an activated reserved borrow `ARB(a, τ_p₁, β, τ_f, c)` at `⟨p, P₁⟩` asks the
semantic crossing fact (`Env.CrossFactW_m419I`) at `⟨p, P₁ ++ .loan :: R⟩`. It holds as soon as
no hidden-unprotected mutable borrow strictly above `R` INSIDE `c` lies outside a fold hiding its
chain (`Env.ArbContentCF_m423B`):

* a crossed borrow ABOVE the activated node sees no change of its content's BC view (the BC view
  of an activated node ignores its content; m419I's `Value.crossAboveAct_m419I`, here through
  `Write.toBC_congr`): this is what deletes the residue (O) of the row
  `Env.ProgressOpen.arbCurStep_m323I`;
* inside `c`, the content-level condition is what the outermost hidden-unprotected crossing of
  the subject's content path has by minimality (`Env.arbOutermostC_m423B`).

Proof-side; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only (round m423B): **no hidden-unprotected crossing inside an activated content above
    `R`**: every mutable borrow read in the content `c` (of the activated node at `⟨p, P₁⟩`) at a
    strict prefix of `R`, with a hidden unprotected initial lifetime, lies inside a fold hiding its
    chain. The content-level half of (CF) (`Env.CrossNonSubj_m230I`); the activated node's own
    position needs no such condition (`Env.CrossFactW_m419I.of_arb_m423B`). -/
def Env.ArbContentCF_m423B (Γ : BC.LftCtx) (Ω : Env) (p : Nat) (P₁ : PathElems) (c : Value)
    (R : PathElems) : Prop :=
  ∀ (R' S : PathElems) (ℓ : LoanId) (β₀ : Lifetime) (β' : Option Lifetime) (σ_0 σ : BC.Ty)
    (u₀ : Value), R = R' ++ S → S ≠ [] → Read c R' (.mutBorrow ℓ β₀ β' σ_0 σ u₀) →
    (β₀ ∈ Ω.hidden → β₀ ∉ Env.prot Γ Ω → Ω.InsideFoldedHidingChain ⟨p, P₁ ++ .loan :: R'⟩ β₀) ∧
    (∀ a, β' = some a → a ∈ Ω.hidden → a ∉ Env.prot Γ Ω →
      Ω.InsideFoldedHidingChain ⟨p, P₁ ++ .loan :: R'⟩ a)

/-- **The content-level condition passes to prefixes.** -/
theorem Env.ArbContentCF_m423B.prefix {Γ : BC.LftCtx} {Ω : Env} {p : Nat} {P₁ : PathElems}
    {c : Value} {R T : PathElems} (h : Env.ArbContentCF_m423B Γ Ω p P₁ c (R ++ T)) :
    Env.ArbContentCF_m423B Γ Ω p P₁ c R := by
  intro R' S ℓ β₀ β' σ_0 σ u₀ hR hS hr
  refine h R' (S ++ T) ℓ β₀ β' σ_0 σ u₀ (by rw [hR, List.append_assoc]) ?_ hr
  intro he
  exact hS (List.append_eq_nil_iff.mp he).1

/-- **The crossing fact of a wrap in an activated content** (round m423B): the content `c` of
    `ARB(a, τ_p₁, β, τ_f, c)` at `⟨p, P₁⟩` is replaced by any `c'` (in practice `c` rewritten at
    `R`) and the activated node's content set; if no hidden-unprotected crossing inside `c` above `R` lies outside a fold
    hiding its chain (`Env.ArbContentCF_m423B`), the crossing fact holds at
    `⟨p, P₁ ++ .loan :: R⟩`: a crossed borrow above the activated node keeps its content's BC
    view (the activated node's BC view ignores its content, `Write.toBC_congr` with
    `Value.actStored_toBC`); one inside `c` is excluded. -/
theorem Env.CrossFactW_m419I.of_arb_m423B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {p : Nat} {x : String} {root out : Value} {P₁ R : PathElems} {a : Option Lifetime}
    {τ_p₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {c c' : Value}
    (hget : Ω.bindings[p]? = some (.named x, root))
    (hrK : Read root P₁ (.activatedResBorrow a τ_p₁ β τ_f c))
    (hcc : Env.ArbContentCF_m423B Γ Ω p P₁ c R)
    (hwK : Write root P₁ ((Value.activatedResBorrow a τ_p₁ β τ_f c).actSet c') out) :
    Env.CrossFactW_m419I D Δ Γ Ω (Ω.update p out) ⟨p, P₁ ++ .loan :: R⟩ := by
  have hl : Ω.lookup p = some root := by simp [Env.lookup, hget]
  have hlo : (Ω.update p out).lookup p = some out := Env.lookup_update_self hl
  intro q S ℓ β₀ β' σ_0 σ u₀ u₀' hπ hS hr hr' hdisj G hG ht
  obtain ⟨qp, qs⟩ := q
  have hqp : p = qp := congrArg Path.pos hπ
  have hqs : P₁ ++ .loan :: R = qs ++ S := congrArg Path.projs hπ
  subst hqp
  have hrq : Read root qs (.mutBorrow ℓ β₀ β' σ_0 σ u₀) := by
    obtain ⟨hl', hrd⟩ := hr
    rw [hl] at hl'
    cases hl'
    exact hrd
  have hrq' : Read out qs (.mutBorrow ℓ β₀ β' σ_0 σ u₀') := by
    obtain ⟨hl', hrd⟩ := hr'
    rw [hlo] at hl'
    cases hl'
    exact hrd
  have hnotK : qs ≠ P₁ := by
    rintro rfl
    cases Read.det hrq hrK
  rcases List.append_eq_append_iff.mp hqs.symm with ⟨a', hP₁, -⟩ | ⟨c'', hqs', hc'⟩
  · /- above the activated node: its content's BC view is unchanged -/
    cases a' with
    | nil => exact absurd (by simpa using hP₁.symm) hnotK
    | cons e a'' =>
        subst hP₁
        obtain ⟨m, hm, hmr⟩ := hrK.split
        cases Read.det hm hrq
        obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hmr
        have he : e = .deref := by
          cases e with
          | deref => rfl
          | _ => simp [Value.childAt] at hc₁
        subst he
        simp only [Value.childAt, Option.some.injEq] at hc₁
        subst hc₁
        have hwK' : Write root ((qs ++ [.deref]) ++ a'')
            ((Value.activatedResBorrow a τ_p₁ β τ_f c).actSet c') out := by simpa using hwK
        obtain ⟨v₁, v₁', hrv, hwv, hwo⟩ := Write.split hwK'
        have hv₁ : v₁ = u₀ := Read.det hrv
          (hrq.append (Read.cons_iff.mpr ⟨u₀, rfl, .base rfl rfl⟩))
        subst hv₁
        have hv₁' : v₁' = u₀' := Read.det hwo.readback
          (hrq'.append (Read.cons_iff.mpr ⟨u₀', rfl, .base rfl rfl⟩))
        subst hv₁'
        have hto : (v₁'.toBC) = v₁.toBC :=
          Write.toBC_congr hwv hr₁ (Value.actStored_toBC rfl c')
        unfold HasType at ht ⊢
        rw [hto]
        exact ht
  · /- inside the activated content, strictly above `R`: excluded -/
    exfalso
    cases c'' with
    | nil => exact hnotK (by simpa using hqs')
    | cons e R' =>
        simp only [List.cons_append, List.cons.injEq] at hc'
        obtain ⟨rfl, hRR⟩ := hc'
        subst hqs'
        obtain ⟨m, hm, hmr⟩ := hrq.split
        cases Read.det hm hrK
        obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hmr
        simp only [Value.childAt, Option.some.injEq] at hc₁
        subst hc₁
        have hcc' := hcc R' S ℓ β₀ β' σ_0 σ u₀ hRR hS hr₁
        rcases hdisj with ⟨hh, hp, hch⟩ | ⟨a', rfl, hh, hp, hch⟩
        · exact hch (hcc'.1 hh hp)
        · exact hch (hcc'.2 a' rfl hh hp)

/-- **The outermost hidden-unprotected crossing of an activated content's path** (round m423B; the
    content-level half of round m346B's `Env.arbOutermost_m346B`, deleted, with no condition at
    the activated node): `M`
    at `P₂` in the content `c` of the activated node at `⟨p, P₁⟩` has a hidden unprotected initial
    lifetime outside a fold hiding its chain; among the mutable borrows read at prefixes `R` of
    `P₂` with that property (`M` is one), the one at the shortest prefix has no such crossing
    strictly above it inside `c` (`Env.ArbContentCF_m423B`, by minimality). -/
theorem Env.arbOutermostC_m423B {Γ : BC.LftCtx} {Ω : Env} {p : Nat} {P₁ P₂ : PathElems}
    {c : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hrM : Read c P₂ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω)
    (hch : ¬ Ω.InsideFoldedHidingChain ⟨p, P₁ ++ .loan :: P₂⟩ α₀) :
    ∃ (R S : PathElems) (ℓ' : LoanId) (β₀ : Lifetime) (β' : Option Lifetime) (σ_0 σ : BC.Ty)
      (u₀ : Value), P₂ = R ++ S ∧ Read c R (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) ∧
      ((β₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∧
          ¬ Ω.InsideFoldedHidingChain ⟨p, P₁ ++ .loan :: R⟩ β₀) ∨
        (∃ a, β' = some a ∧ a ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∧
          ¬ Ω.InsideFoldedHidingChain ⟨p, P₁ ++ .loan :: R⟩ a)) ∧
      Env.ArbContentCF_m423B Γ Ω p P₁ c R := by
  classical
  let V : PathElems → Prop := fun R => ∃ (S : PathElems) (ℓ' : LoanId) (β₀ : Lifetime)
    (β' : Option Lifetime) (σ_0 σ : BC.Ty) (u₀ : Value), P₂ = R ++ S ∧
    Read c R (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) ∧
    ((β₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∧
        ¬ Ω.InsideFoldedHidingChain ⟨p, P₁ ++ .loan :: R⟩ β₀) ∨
      (∃ a, β' = some a ∧ a ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∧
        ¬ Ω.InsideFoldedHidingChain ⟨p, P₁ ++ .loan :: R⟩ a))
  have hex : ∃ n, ∃ R, R.length = n ∧ V R :=
    ⟨P₂.length, P₂, rfl, [], ℓ, α₀, α, τ_p_0, τ_p, w, by simp, hrM, .inl ⟨hα, hch⟩⟩
  obtain ⟨R, hRl, S, ℓ', β₀, β', σ_0, σ, u₀, hP₂, hrY, hβ⟩ := Nat.find_spec hex
  have hmin : ∀ R', R'.length < R.length → ¬ V R' := fun R' hlt hV =>
    Nat.find_min hex (hRl ▸ hlt) ⟨R', rfl, hV⟩
  refine ⟨R, S, ℓ', β₀, β', σ_0, σ, u₀, hP₂, hrY, hβ, ?_⟩
  intro R' S' ℓ₁ γ₀ γ τ₀ τ₁ u₁ hRR hS' hr₁
  have hlt : R'.length < R.length := by
    have h₁ := congrArg List.length hRR
    simp only [List.length_append] at h₁
    have h₂ : S'.length ≠ 0 := fun h => hS' (List.eq_nil_of_length_eq_zero h)
    omega
  refine ⟨fun hγh hγp => ?_, fun a' ha' hγh hγp => ?_⟩
  · by_contra hni
    exact hmin R' hlt ⟨S' ++ S, ℓ₁, γ₀, γ, τ₀, τ₁, u₁, by rw [hP₂, hRR, List.append_assoc],
      hr₁, .inl ⟨Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hγh, hγp⟩, hni⟩⟩
  · by_contra hni
    exact hmin R' hlt ⟨S' ++ S, ℓ₁, γ₀, γ, τ₀, τ₁, u₁, by rw [hP₂, hRR, List.append_assoc],
      hr₁, .inr ⟨a', ha', Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hγh, hγp⟩, hni⟩⟩

end BorrowCheck.LLBCA

end
