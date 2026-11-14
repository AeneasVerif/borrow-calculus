module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableCore
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallCarry
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution

@[expose] public section

/-! # P3 across a lifetime substitution (proof layer)

Round 18, `reports/bc3-w1-r18.md` part 2 (design v17 R24.1, the rename row). A lifetime
substitution `Ω ↦ Ω.substLifetimes σ` keeps P3 (`Env.TrackedUncrossable`) when every
lifetime it maps into a tracked set comes from a tracked lifetime (`hσ`). A substitution keeps the
structure of every value, hence its folded spines, box/borrow paths and field typings, so a
borrow wrap-crossable after it was wrap-crossable before
(`Env.TrackedUncrossable.substLifetimes`, `.substLifetimes_fix`). The `Env.rename` transport of
round 19 was removed in round 20 (unused: the reveal normalizes by `substLifetimes`). -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx}

/-- Box/borrow paths pull back across a lifetime substitution. -/
theorem Value.BoxBorrowAlong.of_substLifetimes (σ : Lifetime → Lifetime) :
    ∀ (P : PathElems) {v : Value}, (v.substLifetimes σ).BoxBorrowAlong P → v.BoxBorrowAlong P
  | [], _, _ => trivial
  | e :: P, v, h => by
    cases v with
    | box w =>
        cases e with
        | deref =>
            exact Value.BoxBorrowAlong.of_substLifetimes σ P
              (by simpa [Value.substLifetimes, Value.BoxBorrowAlong] using h)
        | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.substLifetimes, Value.BoxBorrowAlong] at h
    | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
        cases e with
        | deref =>
            exact Value.BoxBorrowAlong.of_substLifetimes σ P
              (by simpa [Value.substLifetimes, Value.BoxBorrowAlong] using h)
        | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.substLifetimes, Value.BoxBorrowAlong] at h
    | tuple vs =>
        cases e with
        | field i =>
            simp only [Value.substLifetimes, Value.BoxBorrowAlong, List.getElem?_map] at h
            obtain ⟨u, hu, hP⟩ := h
            obtain ⟨u₀, hu₀, rfl⟩ := Option.map_eq_some_iff.mp hu
            exact ⟨u₀, hu₀, Value.BoxBorrowAlong.of_substLifetimes σ P hP⟩
        | deref | loan | bot | var | cycle | ifThenElse =>
            simp [Value.substLifetimes, Value.BoxBorrowAlong] at h
    | bot o τ =>
        cases o with
        | none => simp [Value.substLifetimes, Value.BoxBorrowAlong] at h
        | some u => simp [Value.substLifetimes, Value.BoxBorrowAlong] at h
    | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
    | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
    | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | adt
    | fnPtr | ifThenElse =>
        simp [Value.substLifetimes, Value.BoxBorrowAlong] at h

/-- Box/borrow/conditional paths (F2) pull back across a lifetime substitution. -/
theorem Value.BoxBorrowIteAlong.of_substLifetimes (σ : Lifetime → Lifetime) :
    ∀ (P : PathElems) {v : Value}, (v.substLifetimes σ).BoxBorrowIteAlong P → v.BoxBorrowIteAlong P
  | [], _, _ => trivial
  | e :: P, v, h => by
    cases v with
    | box w =>
        cases e with
        | deref =>
            exact Value.BoxBorrowIteAlong.of_substLifetimes σ P
              (by simpa [Value.substLifetimes, Value.BoxBorrowIteAlong] using h)
        | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.substLifetimes, Value.BoxBorrowIteAlong] at h
    | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
        cases e with
        | deref =>
            exact Value.BoxBorrowIteAlong.of_substLifetimes σ P
              (by simpa [Value.substLifetimes, Value.BoxBorrowIteAlong] using h)
        | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.substLifetimes, Value.BoxBorrowIteAlong] at h
    | tuple vs =>
        cases e with
        | field i =>
            simp only [Value.substLifetimes, Value.BoxBorrowIteAlong, List.getElem?_map] at h
            obtain ⟨u, hu, hP⟩ := h
            obtain ⟨u₀, hu₀, rfl⟩ := Option.map_eq_some_iff.mp hu
            exact ⟨u₀, hu₀, Value.BoxBorrowIteAlong.of_substLifetimes σ P hP⟩
        | deref | loan | bot | var | cycle | ifThenElse =>
            simp [Value.substLifetimes, Value.BoxBorrowIteAlong] at h
    | bot o τ =>
        cases o with
        | none => simp [Value.substLifetimes, Value.BoxBorrowIteAlong] at h
        | some u => simp [Value.substLifetimes, Value.BoxBorrowIteAlong] at h
    | ifThenElse _ _ w =>
        cases e with
        | ifThenElse =>
            exact Value.BoxBorrowIteAlong.of_substLifetimes σ P
              (by simpa [Value.substLifetimes, Value.BoxBorrowIteAlong] using h)
        | deref | loan | bot | var | cycle | field _ =>
            simp [Value.substLifetimes, Value.BoxBorrowIteAlong] at h
    | fakeMutLoan _ w | shrLoan _ _ _ w | activatedResLoan _ _ _ _ _ w
    | activatedResBorrow _ _ _ _ w =>
        cases e with
        | loan =>
            exact Value.BoxBorrowIteAlong.of_substLifetimes σ P
              (by simpa [Value.substLifetimes, Value.BoxBorrowIteAlong] using h)
        | deref | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.substLifetimes, Value.BoxBorrowIteAlong] at h
    | resLoan res _ _ _ _ w =>
        cases res with
        | true =>
            cases e with
            | loan =>
                exact Value.BoxBorrowIteAlong.of_substLifetimes σ P
                  (by simpa [Value.substLifetimes, Value.BoxBorrowIteAlong] using h)
            | deref | bot | var | cycle | field _ | ifThenElse =>
                simp [Value.substLifetimes, Value.BoxBorrowIteAlong] at h
        | false => simp [Value.substLifetimes, Value.BoxBorrowIteAlong] at h
    | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
    | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan
    | adt | fnPtr =>
        simp [Value.substLifetimes, Value.BoxBorrowIteAlong] at h

/-- `BC.Value.StructAtI` back along a lifetime substitution (F2). -/
theorem BC.Value.StructAtI.substLifetimes_inv (σ : Lifetime → Lifetime) {τ' u : BC.Value}
    {R : BC.PathElems} (h : BC.Value.StructAtI τ' R u) :
    ∀ {τ : BC.Value}, τ.substLifetimes σ = τ' →
      ∃ u₀, BC.Value.StructAtI τ R u₀ ∧ u₀.substLifetimes σ = u := by
  induction h with
  | nil => exact fun {τ} hτ => ⟨τ, .nil, hτ⟩
  | box _ ih =>
      intro τ hτ
      cases τ with
      | box τ₁ =>
          simp only [BC.Value.substLifetimes, BC.Value.box.injEq] at hτ
          obtain ⟨u₀, hu₀, he⟩ := ih hτ
          exact ⟨u₀, .box hu₀, he⟩
      | _ => simp [BC.Value.substLifetimes] at hτ
  | @tuple τs i τ₁ u P hget _ ih =>
      intro τ hτ
      cases τ with
      | tuple τs₀ =>
          simp only [BC.Value.substLifetimes, BC.Value.tuple.injEq] at hτ
          subst hτ
          rw [List.getElem?_map] at hget
          obtain ⟨τ₀, hτ₀, rfl⟩ := Option.map_eq_some_iff.mp hget
          obtain ⟨u₀, hu₀, he⟩ := ih rfl
          exact ⟨u₀, .tuple hτ₀ hu₀, he⟩
      | _ => simp [BC.Value.substLifetimes] at hτ
  | @cons T n τs υs k υ u P hget _ ih =>
      intro τ hτ
      cases τ with
      | cons T₀ n₀ τs₀ υs₀ =>
          simp only [BC.Value.substLifetimes, BC.Value.cons.injEq] at hτ
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hτ
          rw [List.getElem?_map] at hget
          obtain ⟨υ₀, hυ₀, rfl⟩ := Option.map_eq_some_iff.mp hget
          obtain ⟨u₀, hu₀, he⟩ := ih rfl
          exact ⟨u₀, .cons hυ₀ hu₀, he⟩
      | _ => simp [BC.Value.substLifetimes] at hτ
  | @mutBorrow α τ_p τ_c u P _ ih =>
      intro τ hτ
      cases τ with
      | mutBorrow α₀ τ_p₀ τ_c₀ =>
          simp only [BC.Value.substLifetimes, BC.Value.mutBorrow.injEq] at hτ
          obtain ⟨-, -, hc⟩ := hτ
          obtain ⟨u₀, hu₀, he⟩ := ih hc
          exact ⟨u₀, .mutBorrow hu₀, he⟩
      | _ => simp [BC.Value.substLifetimes] at hτ
  | ite₀ _ ih =>
      intro τ hτ
      cases τ with
      | ifThenElse s₀ τ₀ τ₁ =>
          simp only [BC.Value.substLifetimes, BC.Value.ifThenElse.injEq] at hτ
          obtain ⟨-, h₀, -⟩ := hτ
          obtain ⟨u₀, hu₀, he⟩ := ih h₀
          exact ⟨u₀, .ite₀ hu₀, he⟩
      | _ => simp [BC.Value.substLifetimes] at hτ
  | ite₁ _ ih =>
      intro τ hτ
      cases τ with
      | ifThenElse s₀ τ₀ τ₁ =>
          simp only [BC.Value.substLifetimes, BC.Value.ifThenElse.injEq] at hτ
          obtain ⟨-, -, h₁⟩ := hτ
          obtain ⟨u₀, hu₀, he⟩ := ih h₁
          exact ⟨u₀, .ite₁ hu₀, he⟩
      | _ => simp [BC.Value.substLifetimes] at hτ

/-- Folded spines pull back across a lifetime substitution. -/
theorem Value.FoldedSpineAlong.of_substLifetimes (σ : Lifetime → Lifetime) :
    ∀ (P : PathElems) {v : Value}, (v.substLifetimes σ).FoldedSpineAlong P →
      v.FoldedSpineAlong P
  | [], _, _ => trivial
  | e :: P, v, h => by
    cases v with
    | box w | mutBorrow _ _ _ _ _ w =>
        cases e with
        | deref =>
            exact Value.FoldedSpineAlong.of_substLifetimes σ P
              (by simpa [Value.substLifetimes, Value.FoldedSpineAlong] using h)
        | loan | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.substLifetimes, Value.FoldedSpineAlong] at h
    | fakeMutLoan _ w | shrLoan _ _ _ w | activatedResLoan _ _ _ _ _ w
    | activatedResBorrow _ _ _ _ w =>
        cases e with
        | loan =>
            exact Value.FoldedSpineAlong.of_substLifetimes σ P
              (by simpa [Value.substLifetimes, Value.FoldedSpineAlong] using h)
        | deref | bot | var | cycle | field _ | ifThenElse =>
            simp [Value.substLifetimes, Value.FoldedSpineAlong] at h
    | resLoan res _ _ _ _ w =>
        cases res with
        | true =>
            cases e with
            | loan =>
                exact Value.FoldedSpineAlong.of_substLifetimes σ P
                  (by simpa [Value.substLifetimes, Value.FoldedSpineAlong] using h)
            | deref | bot | var | cycle | field _ | ifThenElse =>
                simp [Value.substLifetimes, Value.FoldedSpineAlong] at h
        | false => simp [Value.substLifetimes, Value.FoldedSpineAlong] at h
    | ifThenElse _ _ w =>
        cases e with
        | ifThenElse =>
            exact Value.FoldedSpineAlong.of_substLifetimes σ P
              (by simpa [Value.substLifetimes, Value.FoldedSpineAlong] using h)
        | deref | loan | bot | var | cycle | field _ =>
            simp [Value.substLifetimes, Value.FoldedSpineAlong] at h
    | tuple vs | adt _ _ _ _ _ vs =>
        cases e with
        | field i =>
            simp only [Value.substLifetimes, Value.FoldedSpineAlong, List.getElem?_map] at h
            obtain ⟨u, hu, hP⟩ := h
            obtain ⟨u₀, hu₀, rfl⟩ := Option.map_eq_some_iff.mp hu
            exact ⟨u₀, hu₀, Value.FoldedSpineAlong.of_substLifetimes σ P hP⟩
        | deref | loan | bot | var | cycle | ifThenElse =>
            simp [Value.substLifetimes, Value.FoldedSpineAlong] at h
    | bot o τ =>
        cases o with
        | none => simp [Value.substLifetimes, Value.FoldedSpineAlong] at h
        | some u => simp [Value.substLifetimes, Value.FoldedSpineAlong] at h
    | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
    | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan
    | fnPtr =>
        simp [Value.substLifetimes, Value.FoldedSpineAlong] at h

/-- **Wrap-crossability pulls back across a lifetime substitution.** -/
theorem Value.WrapCrossableAt.of_substLifetimes (σ : Lifetime → Lifetime) {root : Value}
    {S : PathElems} (h : (root.substLifetimes σ).WrapCrossableAt D S) :
    root.WrapCrossableAt D S := by
  obtain ⟨Q, T, n, αs', θ₀', τs', vs', ηs', ζ', φ, k, hk, R, P₂, rfl, hQ, hrK, hB, hT⟩ := h
  obtain ⟨K, hK, hKe⟩ := Read.substLifetimes_inv σ Q hrK
  cases K with
  | adt T₀ n₀ cons h τs vs ηs ζ φ₀ =>
      cases h with
      | none => simp [Value.substLifetimes] at hKe
      | some hd =>
          obtain ⟨αs, θ₀⟩ := hd
          simp only [Value.substLifetimes, Option.map_some, Value.adt.injEq, Option.some.injEq,
            Prod.mk.injEq] at hKe
          obtain ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ := hKe
          have hk₀ : k < vs.length := by simpa using hk
          have hvk : (vs.map (Value.substLifetimes σ))[k] = vs[k].substLifetimes σ := by simp
          refine ⟨Q, T₀, n₀, αs, θ₀, τs, vs, ηs, ζ, φ₀, k, hk₀, R, P₂, rfl,
            Value.FoldedSpineAlong.of_substLifetimes σ Q hQ, hK,
            Value.BoxBorrowIteAlong.of_substLifetimes σ _ (hvk ▸ hB), ?_⟩
          · intro T_d hTd hk'
            have heta := BC.TypeDecl.fieldTypes_substLifetimes_eta (T_d := T_d) (n := n₀)
              (αs := αs) (τs := τs) (ηs := ηs) σ
            have hk'' : k < (T_d.fieldTypes n₀ (αs.map (Option.map σ))
                (τs.map (BC.Value.substLifetimes σ)) ((ηs.map σ).map some)).length := by
              rw [heta, List.length_map]
              exact hk'
            obtain ⟨A, hst⟩ := hT T_d hTd hk''
            have he : (T_d.fieldTypes n₀ (αs.map (Option.map σ))
                (τs.map (BC.Value.substLifetimes σ)) ((ηs.map σ).map some))[k] =
                ((T_d.fieldTypes n₀ αs τs (ηs.map some))[k]).substLifetimes σ := by
              simp only [heta, List.getElem_map]
            rw [he] at hst
            obtain ⟨u₀, hu₀, hue⟩ := BC.Value.StructAtI.substLifetimes_inv σ hst rfl
            cases u₀ with
            | bot A₀ => exact ⟨A₀, hu₀⟩
            | _ => simp [BC.Value.substLifetimes] at hue
  | bot o τ =>
      cases o with
      | none => simp [Value.substLifetimes] at hKe
      | some u => simp [Value.substLifetimes] at hKe
  | _ => simp [Value.substLifetimes] at hKe

/-- **P3 across a lifetime substitution** (`trackedUncrossable_rename`, the `substLifetimes` row of
    design v17 R24.1). It holds when every outer borrow that becomes tracked was tracked
    (`hσ`). At the producer (`runtime_lifetime_framed`), `hσ` is argued as follows: `σ` fixes the
    frozen lifetimes and moves only non-frozen lifetimes to non-frozen ones. A borrow tracked
    after has its `σ a ∈ L k ⊆ Γ.frozen`, hence `a = σ a`, and `a ∉ Φ k` is the same fact; `Φ`
    itself need not be fixed (it is not a subset of `Γ.frozen`). Round 24: the tracked family may
    change (`L` before, `L'` after). -/
theorem Env.TrackedUncrossable.substLifetimes {L L' Φ : Nat → Finset Lifetime} {Ω : Env}
    (σ : Lifetime → Lifetime) (h : Env.TrackedUncrossable D L Φ Ω)
    (hσ : ∀ (k : Nat) (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
      (α : Option Lifetime) (τ_p_0 τ_p : BC.Value) (w : Value),
      (Env.outFrames^[k] Ω).OutsideCurFrame π →
      (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root) →
      Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ((σ α₀ ∈ L' k ∧ σ α₀ ∉ Φ k) ∨ ∃ a, α.map σ = some a ∧ a ∈ L' k ∧ a ∉ Φ k) →
      (α₀ ∈ L k ∧ α₀ ∉ Φ k) ∨ ∃ a, α = some a ∧ a ∈ L k ∧ a ∉ Φ k) :
    Env.TrackedUncrossable D L' Φ (Ω.substLifetimes σ) := by
  intro d π x root' ℓ α₀' α' τ_p_0' τ_p' w' ho hb hr htr hcr
  rw [Call.Env.iterate_outFrames_substLifetimes] at ho hb
  have ho₀ : (Env.outFrames^[d] Ω).OutsideCurFrame π := by
    unfold Env.OutsideCurFrame at ho ⊢
    rw [Env.curFrame_bindings_substLifetimes, List.length_map] at ho
    exact ho
  rw [Env.bindings_substLifetimes', List.getElem?_map] at hb
  obtain ⟨⟨b, v⟩, hv, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨w₀, hr₀, hw₀⟩ := Read.substLifetimes_inv σ π.projs hr
  cases w₀ with
  | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
      simp only [Value.substLifetimes, Value.mutBorrow.injEq] at hw₀
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hw₀
      exact h d π x v ℓ α₀ α τ_p_0 τ_p w ho₀ hv hr₀
        (hσ d π x v ℓ α₀ α τ_p_0 τ_p w ho₀ hv hr₀ htr)
        (Value.WrapCrossableAt.of_substLifetimes σ hcr)
  | bot o τ =>
      cases o with
      | none => simp [Value.substLifetimes] at hw₀
      | some u => simp [Value.substLifetimes] at hw₀
  | _ => simp [Value.substLifetimes] at hw₀

/-! ### Across a rename `ρ · Ω` (Reorg-Unfold's reveal) -/

/-- **P3 across an injective lifetime substitution fixing the tracked lifetimes** (round 19,
    `reports/bc3-w1-r19.md` part 2): the `substLifetimes` producers (`runtime_lifetime_framed`,
    the reveal normalization of `reveal_sim_framed`, `reorganization_renameHiddenAway_framed`).
    A lifetime tracked after the substitution is `σ a ∈ L k`, fixed by `σ`, so `a = σ a` by
    injectivity, and it was tracked before. -/
theorem Env.TrackedUncrossable.substLifetimes_fix {L Φ : Nat → Finset Lifetime} {Ω : Env}
    {σ : Lifetime → Lifetime} (hinj : Function.Injective σ) (hfix : ∀ k, ∀ a ∈ L k, σ a = a)
    (h : Env.TrackedUncrossable D L Φ Ω) :
    Env.TrackedUncrossable D L Φ (Ω.substLifetimes σ) := by
  have hback : ∀ k a, σ a ∈ L k → σ a = a := fun k a ha => hinj (hfix k (σ a) ha)
  refine h.substLifetimes σ fun k _ _ _ _ α₀ α _ _ _ _ _ _ htr => ?_
  rcases htr with ⟨hl, hn⟩ | ⟨a, ha, hl, hn⟩
  · have he := hback k α₀ hl
    rw [he] at hl hn
    exact .inl ⟨hl, hn⟩
  · cases α with
    | none => simp at ha
    | some b =>
        simp only [Option.map_some, Option.some.injEq] at ha
        subst ha
        have he := hback k b hl
        rw [he] at hl hn
        exact .inr ⟨b, rfl, hl, hn⟩

/-- **P3 across a collapse of lifetimes** (`Env.KillCarry.collapse`, Reorg-CollapseLifetimes in a
    callee: `σ α = β`, `σ` fixing every other lifetime, `α ∉ Γ.frozen ⊇ L k`), **given** that no
    borrow of an outer frame has `α` as its initial lifetime or view (`hnoα`). Round 21,
    `reports/bc3-w1-r21.md` part 3: `hnoα` is **not derivable** from the simulation invariant
    for the borrows P3 reads (inside folded values), only for the BC-visible ones
    (`outer_frozen`). With it, a lifetime tracked after the collapse is `σ a`, with `a ≠ α`, so
    `a = σ a` was tracked before.
    Prepared, unused (round 23): to be wired by the P3 threading. -/
theorem Env.TrackedUncrossable.collapse {L Φ : Nat → Finset Lifetime} {Ω : Env}
    {σ : Lifetime → Lifetime} {α β : Lifetime} (hfix : ∀ a ≠ α, σ a = a)
    (hnoα : ∀ (k : Nat) (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
      (α' : Option Lifetime) (τ_p_0 τ_p : BC.Value) (w : Value),
      (Env.outFrames^[k] Ω).OutsideCurFrame π →
      (Env.outFrames^[k] Ω).bindings[π.pos]? = some (.named x, root) →
      Read root π.projs (.mutBorrow ℓ α₀ α' τ_p_0 τ_p w) → α₀ ≠ α ∧ α' ≠ some α)
    (h : Env.TrackedUncrossable D L Φ Ω) :
    Env.TrackedUncrossable D L Φ (Ω.substLifetimes σ) := by
  refine h.substLifetimes σ fun k π x root ℓ α₀ α' τ_p_0 τ_p w ho hb hr htr => ?_
  obtain ⟨h₀, h₁⟩ := hnoα k π x root ℓ α₀ α' τ_p_0 τ_p w ho hb hr
  rcases htr with ⟨hl, hn⟩ | ⟨a, ha, hl, hn⟩
  · rw [hfix α₀ h₀] at hl hn
    exact .inl ⟨hl, hn⟩
  · cases α' with
    | none => simp at ha
    | some b =>
        simp only [Option.map_some, Option.some.injEq] at ha
        subst ha
        have hb' : b ≠ α := fun he => h₁ (by rw [he])
        rw [hfix b hb'] at hl hn
        exact .inr ⟨b, rfl, hl, hn⟩

end BorrowCheck.LLBCA
