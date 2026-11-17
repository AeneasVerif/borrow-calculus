module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitKillCarry

/-!
# The ACT-TU⁺ write kit (round m120A)

Plan round P3 of `reports/bc3-wI-m115.md` (Checkpoint 3.2), `reports/bc3-wA-m118.md`
Checkpoint 4. Every step of the End exit writes one node `x` over a node `y` at a path `W` of a
named binding, and the new node is either **not passable** (`Value.ActTUNoPass_m120A`: passed
by no visible path, no loan spine, not an activated anchor, not a mutable borrow) or **the same
mutable borrow with the view `∅`** (`Value.ActTUSame_m120A`, ActNORM). Across such a write a
congruence image of a tracked borrow's current in the stored type of a visible activated anchor
(`Value.ActImagedAt_m96C`) after the step is one before the step, for the same borrow, with the
same initial lifetime and a view at least as tracked (`Value.actImagedAt_pullback_m120A`).

The pull-back is a *forward* transport across the reversed write (`Write.reverse_tuD`): the image
lives in the value after the step; writing the old node back gives the value before.

* `guardHead_m120A`: the head of a BC type the transparent type steps of `Value.CongAt_m80I`
  read; it is kept by a write strictly below a node that is not an invisible shared loan
  (`Value.guardHead_setChildTuD_m120A`), and along a loan spine ending at a dereference
  (`Value.guardHead_write_m120A`: a chain of invisible shared loans ends above the write);
* `Value.LoanSpineAlong.write_m120A`, `Value.CongAt_m80I.write_m120A`: the loan spine and the
  congruence image (up to its trailing type steps) across the write;
* `Value.ActImagedAt_m96C.write_m120A`: the image across the write;
* `Value.ActImagedAt_m96C.not_through_m120A`: no image passes strictly below a not-passable node;
* `Value.actImagedAt_pullback_m120A`, `Env.TrackedActUnimaged_m96C.update_m120A`: the
  value-level and environment-level pull-backs.

Proof-only; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only (round m120A): **a node no ACT-TU⁺ image passes or ends at**: no visible path and
    no loan spine enters below it, it is no activated reserved node and no mutable borrow. -/
def Value.ActTUNoPass_m120A (x : Value) : Prop :=
  (∀ e P, ¬ x.VisibleAlong (e :: P)) ∧ (∀ e P, ¬ x.LoanSpineAlong false (e :: P)) ∧
    x.actStored = none ∧ ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w

/-- Proof-only (round m120A): **`x` is the mutable borrow `y` with the view `∅`** (ActNORM). -/
def Value.ActTUSame_m120A (x y : Value) : Prop :=
  ∃ ℓ α₀ α τ_p_0 τ_p w, x = .mutBorrow ℓ α₀ none τ_p_0 τ_p w ∧ y = .mutBorrow ℓ α₀ α τ_p_0 τ_p w

/-- Proof-only (round m120A): the two classes of the End exit's node writes, `x` the new node and
    `y` the replaced one. -/
def Value.ActTUWriteCls_m120A (x y : Value) : Prop :=
  x.ActTUNoPass_m120A ∨ Value.ActTUSame_m120A x y

/-- The head of a BC type read by the transparent type steps of `Value.CongAt_m80I` (their
    guards: "the value's own view is not such a type"). -/
def guardHead_m120A : BC.Ty → Nat
  | .mutLoan _ _ => 1
  | .shrLoan _ _ => 2
  | .resLoan _ _ _ _ _ => 3
  | .resBorrow _ _ _ _ => 4
  | _ => 0

theorem guardHead_mutLoan_m120A {a b : BC.Ty} (h : guardHead_m120A a = guardHead_m120A b)
    (ha : ∀ ρ τ, a ≠ .mutLoan ρ τ) : ∀ ρ τ, b ≠ .mutLoan ρ τ := by
  intro ρ τ hb
  subst hb
  cases a with
  | mutLoan ρ' τ' => exact ha ρ' τ' rfl
  | _ => simp [guardHead_m120A] at h

theorem guardHead_shrLoan_m120A {a b : BC.Ty} (h : guardHead_m120A a = guardHead_m120A b)
    (ha : ∀ ρ τ, a ≠ .shrLoan ρ τ) : ∀ ρ τ, b ≠ .shrLoan ρ τ := by
  intro ρ τ hb
  subst hb
  cases a with
  | shrLoan ρ' τ' => exact ha ρ' τ' rfl
  | _ => simp [guardHead_m120A] at h

theorem guardHead_resLoan_m120A {a b : BC.Ty} (h : guardHead_m120A a = guardHead_m120A b)
    (ha : ∀ α τ_p τ_c β τ_f, a ≠ .resLoan α τ_p τ_c β τ_f) :
    ∀ α τ_p τ_c β τ_f, b ≠ .resLoan α τ_p τ_c β τ_f := by
  intro α τ_p τ_c β τ_f hb
  subst hb
  cases a with
  | resLoan α' τ_p' τ_c' β' τ_f' => exact ha α' τ_p' τ_c' β' τ_f' rfl
  | _ => simp [guardHead_m120A] at h

theorem guardHead_resBorrow_m120A {a b : BC.Ty} (h : guardHead_m120A a = guardHead_m120A b)
    (ha : ∀ α τ_p β τ_f, a ≠ .resBorrow α τ_p β τ_f) :
    ∀ α τ_p β τ_f, b ≠ .resBorrow α τ_p β τ_f := by
  intro α τ_p β τ_f hb
  subst hb
  cases a with
  | resBorrow α' τ_p' β' τ_f' => exact ha α' τ_p' β' τ_f' rfl
  | _ => simp [guardHead_m120A] at h

/-- **A write in a child keeps the guard head of a node** that is not an invisible shared loan
    (the only node whose BC view is its child's). -/
theorem Value.guardHead_setChildTuD_m120A {v c₀ c' : Value} {e : PathElem}
    (hc : v.childAt e = some c₀) (hv : ∀ ℓ a w, v ≠ .shrLoan false ℓ a w) :
    guardHead_m120A (v.setChildTuD e c').toBC = guardHead_m120A v.toBC := by
  cases v with
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow | fnPtr =>
      cases e with
      | _ => simp [Value.childAt] at hc
  | var a u =>
      cases e with
      | var => simp [Value.setChildTuD, Value.toBC, guardHead_m120A]
      | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | box u =>
      cases e with
      | deref => simp [Value.setChildTuD, Value.toBC, guardHead_m120A]
      | var | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | mutBorrow =>
      cases e with
      | deref => simp [Value.setChildTuD, Value.toBC, guardHead_m120A]
      | var | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | pinnedMutBorrow =>
      cases e with
      | deref => simp [Value.setChildTuD, Value.toBC, guardHead_m120A]
      | var | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | cyclicMutBorrow =>
      cases e with
      | cycle => simp [Value.setChildTuD, Value.toBC, guardHead_m120A]
      | var | loan | bot | deref | field | ifThenElse => simp [Value.childAt] at hc
  | virtualMutLoan | fakeMutLoan | activatedResBorrow | activatedResLoan =>
      cases e with
      | loan => simp [Value.setChildTuD, Value.toBC, guardHead_m120A]
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | cyclicResLoan vis =>
      cases e with
      | loan =>
          cases vis with
          | true => simp [Value.setChildTuD, Value.toBC, guardHead_m120A]
          | false => simp [Value.setChildTuD, Value.toBC, guardHead_m120A]
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | resLoan res ℓ α₀ α τ_p w vis =>
      cases e with
      | loan =>
          cases res with
          | true => simp [Value.setChildTuD, Value.toBC, guardHead_m120A]
          | false =>
              cases vis with
              | true => simp [Value.setChildTuD, Value.toBC, guardHead_m120A]
              | false => simp [Value.setChildTuD, Value.toBC, guardHead_m120A]
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | shrLoan vis ℓ a w =>
      cases e with
      | loan =>
          cases vis with
          | true => simp [Value.setChildTuD, Value.toBC, guardHead_m120A]
          | false => exact absurd rfl (hv ℓ a w)
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | bot o τ =>
      cases o with
      | none => simp [Value.childAt] at hc
      | some u =>
          cases e with
          | bot => simp [Value.setChildTuD, Value.toBC, guardHead_m120A]
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c o =>
      cases o with
      | none => simp [Value.childAt] at hc
      | some u =>
          cases e with
          | bot => simp [Value.setChildTuD, Value.toBC, guardHead_m120A]
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | deadShrBorrow α τ₀ τ o =>
      cases o with
      | none => simp [Value.childAt] at hc
      | some u =>
          cases e with
          | bot => simp [Value.setChildTuD, Value.toBC, guardHead_m120A]
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | tuple vs =>
      cases e with
      | field i => simp [Value.setChildTuD, Value.toBC, guardHead_m120A]
      | var | deref | loan | bot | cycle | ifThenElse => simp [Value.childAt] at hc
  | adt T n cn h τs vs ηs ζ φ =>
      cases e with
      | field i =>
          cases cn with
          | true => simp [Value.setChildTuD, Value.toBC, guardHead_m120A]
          | false =>
              cases h with
              | none => simp [Value.setChildTuD, Value.toBC, guardHead_m120A]
              | some p =>
                  obtain ⟨αs, θ₀⟩ := p
                  simp [Value.setChildTuD, Value.toBC, guardHead_m120A]
      | var | deref | loan | bot | cycle | ifThenElse => simp [Value.childAt] at hc
  | ifThenElse s b u τ_i_0 τ =>
      cases e with
      | ifThenElse =>
          cases b with
          | true => simp [Value.setChildTuD, Value.toBC, guardHead_m120A]
          | false => simp [Value.setChildTuD, Value.toBC, guardHead_m120A]
      | var | deref | loan | bot | cycle | field => simp [Value.childAt] at hc

/-- A path that ends at a dereference keeps it after its first element. -/
theorem endDeref_tail_m120A {e : PathElem} {P : PathElems}
    (h : e :: P = [] ∨ ∃ P₀, e :: P = P₀ ++ [.deref]) : P = [] ∨ ∃ P₀, P = P₀ ++ [.deref] := by
  rcases h with h | ⟨P₀, h⟩
  · cases h
  · cases P₀ with
    | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        exact .inl h.2
    | cons a P₀ =>
        simp only [List.cons_append, List.cons.injEq] at h
        exact .inr ⟨P₀, h.2⟩

/-- A one-element path ending at a dereference is `[deref]`. -/
theorem endDeref_single_m120A {e : PathElem} (h : [e] = [] ∨ ∃ P₀, [e] = P₀ ++ [.deref]) :
    e = .deref := by
  rcases h with h | ⟨P₀, h⟩
  · cases h
  · cases P₀ with
    | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        exact h.1
    | cons a P₀ =>
        simp only [List.cons_append, List.cons.injEq] at h
        cases P₀ with
        | nil => simp at h
        | cons b P₀ => simp at h

/-- A loan spine enters a child. -/
theorem Value.LoanSpineAlong.childAt_m120A {act : Bool} {v : Value} {e : PathElem}
    {P : PathElems} (h : v.LoanSpineAlong act (e :: P)) : ∃ d, v.childAt e = some d := by
  cases v with
  | tuple vs =>
      cases e with
      | field i =>
          obtain ⟨w, hw, -⟩ := h
          exact ⟨w, hw⟩
      | _ => exact h.elim
  | adt T n cons hd τs vs ηs ζ φ =>
      cases cons with
      | true =>
          cases e with
          | field i =>
              obtain ⟨w, hw, -⟩ := h
              exact ⟨w, hw⟩
          | _ => exact h.elim
      | false => simp [Value.LoanSpineAlong] at h
  | box | mutBorrow =>
      cases e with
      | deref => exact ⟨_, rfl⟩
      | _ => exact h.elim
  | fakeMutLoan | shrLoan | activatedResBorrow | activatedResLoan =>
      cases e with
      | loan => exact ⟨_, rfl⟩
      | _ => exact h.elim
  | resLoan =>
      cases e with
      | loan => exact ⟨_, rfl⟩
      | _ => simp [Value.LoanSpineAlong] at h
  | ifThenElse =>
      cases e with
      | ifThenElse => exact ⟨_, rfl⟩
      | _ => exact h.elim
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan
  | bot | fnPtr => simp [Value.LoanSpineAlong] at h

/-- A loan spine continues below the child it enters (as `Value.LoanSpineAlong.cons_m116C`). -/
theorem Value.LoanSpineAlong.cons_m120A {act : Bool} {v c : Value} {e : PathElem}
    {Q Q' : PathElems} (h : v.LoanSpineAlong act (e :: Q)) (hc : v.childAt e = some c)
    (h' : c.LoanSpineAlong act Q') : v.LoanSpineAlong act (e :: Q') := by
  cases v with
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          exact ⟨c, hc, h'⟩
      | _ => exact h.elim
  | adt T n cons hd τs vs ηs ζ φ =>
      cases cons with
      | true =>
          cases e with
          | field i =>
              simp only [Value.childAt] at hc
              exact ⟨c, hc, h'⟩
          | _ => exact h.elim
      | false => simp [Value.LoanSpineAlong] at h
  | box | mutBorrow =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h'
      | _ => exact h.elim
  | fakeMutLoan | shrLoan =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h'
      | _ => exact h.elim
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact h'
          | _ => exact h.elim
      | false => simp [Value.LoanSpineAlong] at h
  | activatedResBorrow | activatedResLoan =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ⟨h.1, h'⟩
      | _ => exact h.elim
  | ifThenElse =>
      cases e with
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h'
      | _ => exact h.elim
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan
  | bot | fnPtr => simp [Value.LoanSpineAlong] at h

/-- **A one-step loan spine is kept by a write in a child.** -/
theorem Value.LoanSpineAlong.single_setChildTuD_m120A {act : Bool} {v c' : Value}
    {e₀ e : PathElem} (h : v.LoanSpineAlong act [e]) :
    (v.setChildTuD e₀ c').LoanSpineAlong act [e] := by
  cases v with
  | tuple vs =>
      cases e with
      | field i =>
          obtain ⟨w, hw, -⟩ := h
          have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hw).1
          cases e₀ with
          | field j =>
              simp only [Value.setChildTuD, Value.LoanSpineAlong]
              exact ⟨_, List.getElem?_eq_getElem (by simpa using hi), trivial⟩
          | var | deref | loan | bot | cycle | ifThenElse =>
              simp only [Value.setChildTuD]
              exact ⟨w, hw, trivial⟩
      | _ => exact h.elim
  | box w =>
      cases e with
      | deref =>
          cases e₀ with
          | deref => simp [Value.setChildTuD, Value.LoanSpineAlong]
          | var | field | loan | bot | cycle | ifThenElse => simpa [Value.setChildTuD] using h
      | _ => exact h.elim
  | mutBorrow =>
      cases e with
      | deref =>
          cases e₀ with
          | deref => simp [Value.setChildTuD, Value.LoanSpineAlong]
          | var | field | loan | bot | cycle | ifThenElse => simpa [Value.setChildTuD] using h
      | _ => exact h.elim
  | adt T n cons hd τs vs ηs ζ φ =>
      cases cons with
      | true =>
          cases e with
          | field i =>
              obtain ⟨w, hw, -⟩ := h
              have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hw).1
              cases e₀ with
              | field j =>
                  simp only [Value.setChildTuD, Value.LoanSpineAlong]
                  exact ⟨_, List.getElem?_eq_getElem (by simpa using hi), trivial⟩
              | var | deref | loan | bot | cycle | ifThenElse =>
                  simp only [Value.setChildTuD]
                  exact ⟨w, hw, trivial⟩
          | _ => exact h.elim
      | false => simp [Value.LoanSpineAlong] at h
  | fakeMutLoan =>
      cases e with
      | loan =>
          cases e₀ with
          | loan => simp [Value.setChildTuD, Value.LoanSpineAlong]
          | var | field | deref | bot | cycle | ifThenElse => simpa [Value.setChildTuD] using h
      | _ => exact h.elim
  | shrLoan =>
      cases e with
      | loan =>
          cases e₀ with
          | loan => simp [Value.setChildTuD, Value.LoanSpineAlong]
          | var | field | deref | bot | cycle | ifThenElse => simpa [Value.setChildTuD] using h
      | _ => exact h.elim
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | loan =>
              cases e₀ with
              | loan => simp [Value.setChildTuD, Value.LoanSpineAlong]
              | var | field | deref | bot | cycle | ifThenElse =>
                  simpa [Value.setChildTuD] using h
          | _ => exact h.elim
      | false => simp [Value.LoanSpineAlong] at h
  | ifThenElse =>
      cases e with
      | ifThenElse =>
          cases e₀ with
          | ifThenElse => simp [Value.setChildTuD, Value.LoanSpineAlong]
          | var | field | deref | bot | cycle | loan => simpa [Value.setChildTuD] using h
      | _ => exact h.elim
  | activatedResBorrow =>
      cases e with
      | loan =>
          cases e₀ with
          | loan => simpa [Value.setChildTuD, Value.LoanSpineAlong] using h
          | var | field | deref | bot | cycle | ifThenElse => simpa [Value.setChildTuD] using h
      | _ => exact h.elim
  | activatedResLoan =>
      cases e with
      | loan =>
          cases e₀ with
          | loan => simpa [Value.setChildTuD, Value.LoanSpineAlong] using h
          | var | field | deref | bot | cycle | ifThenElse => simpa [Value.setChildTuD] using h
      | _ => exact h.elim
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan
  | bot | fnPtr => simp [Value.LoanSpineAlong] at h

/-- **A loan spine is kept by a write in a child**, given the spine of the new child. -/
theorem Value.LoanSpineAlong.setChild_m120A {act : Bool} {v c' : Value} {e₀ e : PathElem}
    {P P' : PathElems} (h : v.LoanSpineAlong act (e :: P)) {d : Value}
    (hd : (v.setChildTuD e₀ c').childAt e = some d) (h' : d.LoanSpineAlong act P') :
    (v.setChildTuD e₀ c').LoanSpineAlong act (e :: P') :=
  (Value.LoanSpineAlong.single_setChildTuD_m120A
    (Value.LoanSpineAlong.prefix_m86I [e] (P₂ := P) h)).cons_m120A hd h'

/-- **No write path is empty below a node a loan spine passes**, unless the node is the replaced
    mutable borrow of a same-shape write. -/
theorem Write.ne_nil_of_spine_m120A {v v₁ x y : Value} {W : PathElems} {e : PathElem}
    {P : PathElems} (hw : Write v W y v₁) (hr : Read v W x) (hcls : Value.ActTUWriteCls_m120A x y)
    (hsp : v.LoanSpineAlong false (e :: P))
    (hnm : ∀ ℓ α₀ α τ_p_0 τ_p w, v ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) : W ≠ [] := by
  rintro rfl
  obtain rfl := Read.det hr (.base rfl rfl)
  rcases hcls with hnp | ⟨ℓ, α₀, α, τ_p_0, τ_p, w, rfl, -⟩
  · exact hnp.2.1 e P hsp
  · exact hnm ℓ α₀ none τ_p_0 τ_p w rfl

/-- **The loan spine across a write of the two classes.** -/
theorem Value.LoanSpineAlong.write_m120A {x y : Value} (hcls : Value.ActTUWriteCls_m120A x y) :
    ∀ (P : PathElems) {v v₁ : Value} {W : PathElems}, v.LoanSpineAlong false P →
      Write v W y v₁ → Read v W x → v₁.LoanSpineAlong false P
  | [], _, _, _, _, _, _ => trivial
  | e :: P, v, v₁, W, hsp, hw, hr => by
      cases W with
      | nil =>
          obtain rfl := Write.nil_eq_tuD hw
          obtain rfl := Read.det hr (.base rfl rfl)
          rcases hcls with hnp | ⟨ℓ, α₀, α, τ_p_0, τ_p, w, rfl, rfl⟩
          · exact absurd hsp (hnp.2.1 e P)
          · cases e with
            | deref => exact hsp
            | _ => exact hsp.elim
      | cons e₀ W₀ =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          by_cases he : e = e₀
          · subst he
            have hc' := Value.childAt_setChildTuD_self (c' := c') hc
            exact hsp.setChild_m120A hc'
              (Value.LoanSpineAlong.write_m120A hcls P (hsp.child hc).1 hw'
                (Read.after_child hr hc))
          · obtain ⟨d, hd⟩ := hsp.childAt_m120A
            have hd' : (v.setChildTuD e₀ c').childAt e = some d := by
              rw [Value.childAt_setChildTuD_ne hc he]
              exact hd
            exact hsp.setChild_m120A hd' (hsp.child hd).1

/-- **The guard head of a node on a loan spine ending at a dereference is kept by a write of the
    two classes**: the write is strictly below the node (a loan spine does not pass a
    not-passable node), and a chain of invisible shared loans on the spine ends above the end of
    the spine (a dereference), hence above the write, at a node whose head the write keeps. -/
theorem Value.guardHead_write_m120A {x y : Value} (hcls : Value.ActTUWriteCls_m120A x y) :
    ∀ (P : PathElems) {v v₁ : Value} {W : PathElems}, P ≠ [] → v.LoanSpineAlong false P →
      (P = [] ∨ ∃ P₀, P = P₀ ++ [.deref]) → Write v W y v₁ → Read v W x →
      guardHead_m120A v₁.toBC = guardHead_m120A v.toBC
  | [], _, _, _, hP, _, _, _, _ => absurd rfl hP
  | e :: P, v, v₁, W, _, hsp, hend, hw, hr => by
      cases W with
      | nil =>
          obtain rfl := Write.nil_eq_tuD hw
          obtain rfl := Read.det hr (.base rfl rfl)
          rcases hcls with hnp | ⟨ℓ, α₀, α, τ_p_0, τ_p, w, rfl, rfl⟩
          · exact absurd hsp (hnp.2.1 e P)
          · simp [Value.toBC, guardHead_m120A]
      | cons e₀ W₀ =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          by_cases hv : ∃ ℓ a w, v = .shrLoan false ℓ a w
          · obtain ⟨ℓ, a, w, rfl⟩ := hv
            cases e₀ with
            | loan =>
                simp only [Value.childAt, Option.some.injEq] at hc
                subst hc
                cases e with
                | loan =>
                    have hP : P ≠ [] := by
                      rintro rfl
                      cases endDeref_single_m120A hend
                    have h₁ := Value.guardHead_write_m120A hcls P hP hsp
                      (endDeref_tail_m120A hend) hw' (Read.after_child hr rfl)
                    simpa [Value.setChildTuD, Value.toBC] using h₁
                | _ => exact hsp.elim
            | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
          · exact Value.guardHead_setChildTuD_m120A hc fun ℓ a w he => hv ⟨ℓ, a, w, he⟩

/-- **The congruence image across a write of the two classes** (the image of a loan spine ending
    at a dereference; trailing type steps at the end may be lost: the image is existential). -/
theorem Value.CongAt_m80I.write_m120A {x y : Value} (hcls : Value.ActTUWriteCls_m120A x y)
    {v : Value} {τ : BC.Ty} {P : PathElems} {X : BC.Ty} (h : Value.CongAt_m80I D v τ P X) :
    ∀ {W : PathElems} {v₁ : Value}, Write v W y v₁ → Read v W x → v.LoanSpineAlong false P →
      (P = [] ∨ ∃ P₀, P = P₀ ++ [.deref]) → ∃ X', Value.CongAt_m80I D v₁ τ P X' := by
  induction h with
  | nil => exact fun _ _ _ _ => ⟨_, .nil⟩
  | @box w τ u P h' ih =>
      intro W v₁ hw hr hsp hend
      cases W with
      | nil =>
          exact absurd rfl (Write.ne_nil_of_spine_m120A hw hr hcls hsp
            (fun _ _ _ _ _ _ he => by cases he))
      | cons e₀ W₀ =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          cases e₀ with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              obtain ⟨X', hX'⟩ := ih hw' (Read.after_child hr rfl) hsp (endDeref_tail_m120A hend)
              simp only [Value.setChildTuD]
              exact ⟨X', .box hX'⟩
          | var | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | @mutBorrow ℓ α₀ α τp0 τp w β τ_p τ_c u P h' ih =>
      intro W v₁ hw hr hsp hend
      cases W with
      | nil =>
          obtain rfl := Write.nil_eq_tuD hw
          obtain rfl := Read.det hr (.base rfl rfl)
          rcases hcls with hnp | ⟨ℓ', α₀', α', τp0', τp', w', hx, rfl⟩
          · exact absurd rfl (hnp.2.2.2 ℓ α₀ α τp0 τp w)
          · simp only [Value.mutBorrow.injEq] at hx
            obtain ⟨-, -, -, -, -, rfl⟩ := hx
            exact ⟨u, .mutBorrow h'⟩
      | cons e₀ W₀ =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          cases e₀ with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              obtain ⟨X', hX'⟩ := ih hw' (Read.after_child hr rfl) hsp (endDeref_tail_m120A hend)
              simp only [Value.setChildTuD]
              exact ⟨X', .mutBorrow hX'⟩
          | var | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | @tuple ws τs i w τ u P hwi hτ h' ih =>
      intro W v₁ hw hr hsp hend
      cases W with
      | nil =>
          exact absurd rfl (Write.ne_nil_of_spine_m120A hw hr hcls hsp
            (fun _ _ _ _ _ _ he => by cases he))
      | cons e₀ W₀ =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          cases e₀ with
          | field j =>
              simp only [Value.setChildTuD]
              by_cases hji : j = i
              · subst hji
                have hcw : (Value.tuple ws).childAt (.field j) = some w := hwi
                rw [hcw, Option.some.injEq] at hc
                subst hc
                obtain ⟨X', hX'⟩ := ih hw' (Read.after_child hr hcw) (hsp.child hcw).1
                  (endDeref_tail_m120A hend)
                refine ⟨X', .tuple ?_ hτ hX'⟩
                simp [(List.getElem?_eq_some_iff.mp hwi).1]
              · refine ⟨u, .tuple ?_ hτ h'⟩
                rw [List.getElem?_set_ne hji]
                exact hwi
          | var | deref | loan | bot | cycle | ifThenElse => simp [Value.childAt] at hc
  | @cons T n hh τs' vs ηs ζ φ τs υs k w υ u P hwk hυ h' ih =>
      intro W v₁ hw hr hsp hend
      cases W with
      | nil =>
          exact absurd rfl (Write.ne_nil_of_spine_m120A hw hr hcls hsp
            (fun _ _ _ _ _ _ he => by cases he))
      | cons e₀ W₀ =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          cases e₀ with
          | field j =>
              simp only [Value.setChildTuD]
              by_cases hjk : j = k
              · subst hjk
                have hcw : (Value.adt T n true hh τs' vs ηs ζ φ).childAt (.field j) = some w := hwk
                rw [hcw, Option.some.injEq] at hc
                subst hc
                obtain ⟨X', hX'⟩ := ih hw' (Read.after_child hr hcw) (hsp.child hcw).1
                  (endDeref_tail_m120A hend)
                refine ⟨X', .cons ?_ hυ hX'⟩
                simp [(List.getElem?_eq_some_iff.mp hwk).1]
              · refine ⟨u, .cons ?_ hυ h'⟩
                rw [List.getElem?_set_ne hjk]
                exact hwk
          | var | deref | loan | bot | cycle | ifThenElse => simp [Value.childAt] at hc
  | @adt T n hh τs' vs ηs ζ φ T_d αsT τsT k w τ u P hT hwk hτ h' ih =>
      intro W v₁ hw hr hsp hend
      cases W with
      | nil =>
          exact absurd rfl (Write.ne_nil_of_spine_m120A hw hr hcls hsp
            (fun _ _ _ _ _ _ he => by cases he))
      | cons e₀ W₀ =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          cases e₀ with
          | field j =>
              simp only [Value.setChildTuD]
              by_cases hjk : j = k
              · subst hjk
                have hcw : (Value.adt T n true hh τs' vs ηs ζ φ).childAt (.field j) = some w := hwk
                rw [hcw, Option.some.injEq] at hc
                subst hc
                obtain ⟨X', hX'⟩ := ih hw' (Read.after_child hr hcw) (hsp.child hcw).1
                  (endDeref_tail_m120A hend)
                refine ⟨X', .adt hT ?_ hτ hX'⟩
                simp [(List.getElem?_eq_some_iff.mp hwk).1]
              · refine ⟨u, .adt hT ?_ hτ h'⟩
                rw [List.getElem?_set_ne hjk]
                exact hwk
          | var | deref | loan | bot | cycle | ifThenElse => simp [Value.childAt] at hc
  | @fakeMutLoan γ w β τ u P h' ih =>
      intro W v₁ hw hr hsp hend
      cases W with
      | nil =>
          exact absurd rfl (Write.ne_nil_of_spine_m120A hw hr hcls hsp
            (fun _ _ _ _ _ _ he => by cases he))
      | cons e₀ W₀ =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          cases e₀ with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              obtain ⟨X', hX'⟩ := ih hw' (Read.after_child hr rfl) hsp (endDeref_tail_m120A hend)
              simp only [Value.setChildTuD]
              exact ⟨X', .fakeMutLoan hX'⟩
          | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | @shrLoan ℓ a w β τ u P h' ih =>
      intro W v₁ hw hr hsp hend
      cases W with
      | nil =>
          exact absurd rfl (Write.ne_nil_of_spine_m120A hw hr hcls hsp
            (fun _ _ _ _ _ _ he => by cases he))
      | cons e₀ W₀ =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          cases e₀ with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              obtain ⟨X', hX'⟩ := ih hw' (Read.after_child hr rfl) hsp (endDeref_tail_m120A hend)
              simp only [Value.setChildTuD]
              exact ⟨X', .shrLoan hX'⟩
          | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | @shrLoanInvis ℓ a w τ u P h' ih =>
      intro W v₁ hw hr hsp hend
      cases W with
      | nil =>
          exact absurd rfl (Write.ne_nil_of_spine_m120A hw hr hcls hsp
            (fun _ _ _ _ _ _ he => by cases he))
      | cons e₀ W₀ =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          cases e₀ with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              obtain ⟨X', hX'⟩ := ih hw' (Read.after_child hr rfl) hsp (endDeref_tail_m120A hend)
              simp only [Value.setChildTuD]
              exact ⟨X', .shrLoanInvis hX'⟩
          | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | @resLoan ℓ α₀ α τp w vis β₀ β τf τs α' τ_p τ_c β' τ_f u P h' ih =>
      intro W v₁ hw hr hsp hend
      cases W with
      | nil =>
          exact absurd rfl (Write.ne_nil_of_spine_m120A hw hr hcls hsp
            (fun _ _ _ _ _ _ he => by cases he))
      | cons e₀ W₀ =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          cases e₀ with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              obtain ⟨X', hX'⟩ := ih hw' (Read.after_child hr rfl) hsp (endDeref_tail_m120A hend)
              simp only [Value.setChildTuD]
              exact ⟨X', .resLoan hX'⟩
          | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | @ite s b w τ_i_0 τ' τ₀ τ₁ u P h' ih =>
      intro W v₁ hw hr hsp hend
      cases W with
      | nil =>
          exact absurd rfl (Write.ne_nil_of_spine_m120A hw hr hcls hsp
            (fun _ _ _ _ _ _ he => by cases he))
      | cons e₀ W₀ =>
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          cases e₀ with
          | ifThenElse =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              obtain ⟨X', hX'⟩ := ih hw' (Read.after_child hr rfl) hsp (endDeref_tail_m120A hend)
              simp only [Value.setChildTuD]
              exact ⟨X', .ite hX'⟩
          | var | deref | loan | bot | cycle | field => simp [Value.childAt] at hc
  | @tyMutLoan w ρ τ u P hne h' ih =>
      intro W v₁ hw hr hsp hend
      cases P with
      | nil => exact ⟨_, .nil⟩
      | cons e P =>
          obtain ⟨X', hX'⟩ := ih hw hr hsp hend
          exact ⟨X', .tyMutLoan (guardHead_mutLoan_m120A (Value.guardHead_write_m120A hcls _
            (List.cons_ne_nil _ _) hsp hend hw hr).symm hne) hX'⟩
  | @tyShrLoan w ρ τ u P hne h' ih =>
      intro W v₁ hw hr hsp hend
      cases P with
      | nil => exact ⟨_, .nil⟩
      | cons e P =>
          obtain ⟨X', hX'⟩ := ih hw hr hsp hend
          exact ⟨X', .tyShrLoan (guardHead_shrLoan_m120A (Value.guardHead_write_m120A hcls _
            (List.cons_ne_nil _ _) hsp hend hw hr).symm hne) hX'⟩
  | @tyResLoan w α β τ_p τ_c τ_f u P hne h' ih =>
      intro W v₁ hw hr hsp hend
      cases P with
      | nil => exact ⟨_, .nil⟩
      | cons e P =>
          obtain ⟨X', hX'⟩ := ih hw hr hsp hend
          exact ⟨X', .tyResLoan (guardHead_resLoan_m120A (Value.guardHead_write_m120A hcls _
            (List.cons_ne_nil _ _) hsp hend hw hr).symm hne) hX'⟩
  | @tyResBorrow w α β τ_p τ_f u P hne h' ih =>
      intro W v₁ hw hr hsp hend
      cases P with
      | nil => exact ⟨_, .nil⟩
      | cons e P =>
          obtain ⟨X', hX'⟩ := ih hw hr hsp hend
          exact ⟨X', .tyResBorrow (guardHead_resBorrow_m120A (Value.guardHead_write_m120A hcls _
            (List.cons_ne_nil _ _) hsp hend hw hr).symm hne) hX'⟩

/-- An activated node's only child is its content. -/
theorem Value.actStored_childAt_m120A {u c : Value} {τ : BC.Ty} {e : PathElem}
    (hs : u.actStored = some τ) (hc : u.childAt e = some c) : e = .loan := by
  cases u with
  | activatedResBorrow | activatedResLoan =>
      cases e with
      | loan => rfl
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | _ => simp [Value.actStored] at hs

/-- A write in an activated node's content keeps its stored type. -/
theorem Value.actStored_setChildTuD_m120A {u c' : Value} {τ : BC.Ty} {e : PathElem}
    (hs : u.actStored = some τ) : (u.setChildTuD e c').actStored = some τ := by
  cases u with
  | activatedResBorrow | activatedResLoan =>
      cases e with
      | loan => simpa [Value.setChildTuD, Value.actStored] using hs
      | var | deref | bot | cycle | field | ifThenElse => simpa [Value.setChildTuD] using hs
  | _ => simp [Value.actStored] at hs

/-- **A write in a child keeps the visible children**, the written one replaced. -/
theorem Value.visibleChildAt_setChildTuD_m120A {v d c₀ c' : Value} {e e₀ : PathElem}
    (hv : v.visibleChildAt e = some d) (hc : v.childAt e₀ = some c₀) :
    (v.setChildTuD e₀ c').visibleChildAt e = (v.setChildTuD e₀ c').childAt e ∧
      (v.setChildTuD e₀ c').childAt e = if e = e₀ then some c' else some d := by
  have hw : Write v [e₀] c' (v.setChildTuD e₀ c') := Write.of_cons_tuD hc (.base rfl rfl)
  have h₁ : v.VisibleAlong [e] := Value.visibleAlong_cons.mpr ⟨d, hv, Value.visibleAlong_nil d⟩
  have h₂ := (hw.visibleAlong_iff [e] fun e' S h => by simp at h).mpr h₁
  obtain ⟨d', hd', -⟩ := Value.visibleAlong_cons.mp h₂
  refine ⟨by rw [hd', Value.childAt_of_visibleChildAt hd'], ?_⟩
  by_cases he : e = e₀
  · subst he
    rw [if_pos rfl, Value.childAt_setChildTuD_self hc]
  · rw [if_neg he, Value.childAt_setChildTuD_ne hc he, Value.childAt_of_visibleChildAt hv]

/-- An image below a visible child is an image of the parent. -/
theorem Value.ActImagedAt_m96C.cons_m120A {v d : Value} {e : PathElem} {S : PathElems}
    (hv : v.visibleChildAt e = some d) (h : d.ActImagedAt_m96C D S) :
    v.ActImagedAt_m96C D (e :: S) := by
  obtain ⟨Q, u, τ_s, c, P₁, X, rfl, hvis, hru, hs, hc, hsp, hcg⟩ := h
  exact ⟨e :: Q, u, τ_s, c, P₁, X, rfl, Value.visibleAlong_cons.mpr ⟨d, hv, hvis⟩,
    Read.cons_iff.mpr ⟨d, Value.childAt_of_visibleChildAt hv, hru⟩, hs, hc, hsp, hcg⟩

/-- An image is either at the node itself (an activated anchor) or below a visible child. -/
theorem Value.ActImagedAt_m96C.uncons_m120A {v : Value} {e : PathElem} {S : PathElems}
    (h : v.ActImagedAt_m96C D (e :: S)) :
    (∃ τ_s c X, v.actStored = some τ_s ∧ e = .loan ∧ v.childAt .loan = some c ∧
      c.LoanSpineAlong false (S ++ [.deref]) ∧ Value.CongAt_m80I D c τ_s (S ++ [.deref]) X) ∨
    ∃ d, v.visibleChildAt e = some d ∧ d.ActImagedAt_m96C D S := by
  obtain ⟨Q, u, τ_s, c, P₁, X, hS, hvis, hru, hs, hc, hsp, hcg⟩ := h
  cases Q with
  | nil =>
      obtain rfl := Read.det hru (.base rfl rfl)
      simp only [List.nil_append, List.cons.injEq] at hS
      obtain ⟨rfl, rfl⟩ := hS
      exact .inl ⟨τ_s, c, X, hs, rfl, hc, hsp, hcg⟩
  | cons e' Q =>
      simp only [List.cons_append, List.cons.injEq] at hS
      obtain ⟨rfl, rfl⟩ := hS
      obtain ⟨d, hd, hvd⟩ := Value.visibleAlong_cons.mp hvis
      exact .inr ⟨d, hd, ⟨Q, u, τ_s, c, P₁, X, rfl, hvd,
        Read.after_child hru (Value.childAt_of_visibleChildAt hd), hs, hc, hsp, hcg⟩⟩

/-- **The image across a write of the two classes** (forward form). -/
theorem Value.ActImagedAt_m96C.write_m120A {x y : Value} (hcls : Value.ActTUWriteCls_m120A x y) :
    ∀ (S : PathElems) {v v₁ : Value} {W : PathElems}, v.ActImagedAt_m96C D S →
      Write v W y v₁ → Read v W x → v₁.ActImagedAt_m96C D S
  | [], _, _, _, h, _, _ => by
      obtain ⟨Q, u, τ_s, c, P₁, X, hS, -⟩ := h
      simp at hS
  | e :: S, v, v₁, W, h, hw, hr => by
      cases W with
      | nil =>
          obtain rfl := Write.nil_eq_tuD hw
          obtain rfl := Read.det hr (.base rfl rfl)
          rcases hcls with hnp | ⟨ℓ, α₀, α, τ_p_0, τ_p, w, rfl, rfl⟩
          · rcases h.uncons_m120A with ⟨τ_s, -, -, hs, -⟩ | ⟨d, hd, -⟩
            · rw [hnp.2.2.1] at hs
              cases hs
            · exact (hnp.1 e [] (Value.visibleAlong_cons.mpr
                ⟨d, hd, Value.visibleAlong_nil d⟩)).elim
          · rcases h.uncons_m120A with ⟨τ_s, -, -, hs, -⟩ | ⟨d, hd, hdS⟩
            · simp [Value.actStored] at hs
            · cases e with
              | deref =>
                  simp only [Value.visibleChildAt, Option.some.injEq] at hd
                  subst hd
                  exact Value.ActImagedAt_m96C.cons_m120A rfl hdS
              | _ => simp [Value.visibleChildAt] at hd
      | cons e₀ W₀ =>
          obtain ⟨c₀, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          have hr' := Read.after_child hr hc
          rcases h.uncons_m120A with ⟨τ_s, c, X, hs, rfl, hcl, hsp, hcg⟩ | ⟨d, hd, hdS⟩
          · obtain rfl := Value.actStored_childAt_m120A hs hc
            rw [hcl, Option.some.injEq] at hc
            subst hc
            obtain ⟨X', hX'⟩ := hcg.write_m120A hcls hw' hr' hsp (.inr ⟨S, rfl⟩)
            exact ⟨[], _, τ_s, c', S, X', rfl, Value.visibleAlong_nil _, .base rfl rfl,
              Value.actStored_setChildTuD_m120A hs, Value.childAt_setChildTuD_self hcl,
              Value.LoanSpineAlong.write_m120A hcls _ hsp hw' hr', hX'⟩
          · obtain ⟨hvc, hce⟩ := Value.visibleChildAt_setChildTuD_m120A (c' := c') hd hc
            by_cases he : e = e₀
            · subst he
              rw [if_pos rfl] at hce
              rw [Value.childAt_of_visibleChildAt hd, Option.some.injEq] at hc
              subst hc
              exact Value.ActImagedAt_m96C.cons_m120A (hvc.trans hce)
                (Value.ActImagedAt_m96C.write_m120A hcls S hdS hw' hr')
            · rw [if_neg he] at hce
              exact Value.ActImagedAt_m96C.cons_m120A (hvc.trans hce) hdS

/-- **No image passes strictly below a not-passable node.** -/
theorem Value.ActImagedAt_m96C.not_through_m120A {x : Value} (hnp : x.ActTUNoPass_m120A) :
    ∀ (W : PathElems) {v : Value} {e : PathElem} {R : PathElems},
      v.ActImagedAt_m96C D (W ++ e :: R) → Read v W x → False
  | [], v, e, R, h, hr => by
      obtain rfl := Read.det hr (.base rfl rfl)
      rcases h.uncons_m120A with ⟨τ_s, -, -, hs, -⟩ | ⟨d, hd, -⟩
      · rw [hnp.2.2.1] at hs
        cases hs
      · exact hnp.1 e [] (Value.visibleAlong_cons.mpr ⟨d, hd, Value.visibleAlong_nil d⟩)
  | e₀ :: W₀, v, e, R, h, hr => by
      rcases h.uncons_m120A with ⟨τ_s, c, X, -, rfl, hcl, hsp, -⟩ | ⟨d, hd, hdS⟩
      · have hrc := Read.after_child hr hcl
        have hsp' : c.LoanSpineAlong false (W₀ ++ e :: (R ++ [.deref])) := by
          simpa only [List.append_eq, List.append_assoc, List.cons_append] using hsp
        exact hnp.2.1 e _ (Value.LoanSpineAlong.read_suffix W₀ hsp' hrc)
      · exact Value.ActImagedAt_m96C.not_through_m120A hnp W₀ hdS
          (Read.after_child hr (Value.childAt_of_visibleChildAt hd))

/-- **The value-level pull-back of ACT-TU⁺'s premises across a write of the two classes**
    (`x` the new node, `y` the replaced one): an image after the write is one before it, and the
    tracked borrow read there before has the same initial lifetime and its view, or the view after
    is `∅`. -/
theorem Value.actImagedAt_pullback_m120A {x y root root' : Value} {W S : PathElems}
    (hcls : Value.ActTUWriteCls_m120A x y) (hr : Read root W y) (hw : Write root W x root')
    (himg : root'.ActImagedAt_m96C D S) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hrS : Read root' S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    root.ActImagedAt_m96C D S ∧ ∃ α₁ w₀, Read root S (.mutBorrow ℓ α₀ α₁ τ_p_0 τ_p w₀) ∧
      (α₁ = α ∨ α = none) := by
  refine ⟨Value.ActImagedAt_m96C.write_m120A hcls S himg (Write.reverse_tuD hw hr) hw.readback,
    ?_⟩
  rcases hw.read_cases hrS with ⟨-, h₀⟩ | ⟨S₂, rfl, hn⟩ | ⟨S₄, rfl, hne, old, hold, hwo⟩
  · exact ⟨α, w, h₀, .inl rfl⟩
  · cases S₂ with
    | nil =>
        obtain rfl := Read.det hn (.base rfl rfl)
        rcases hcls with hnp | ⟨ℓ', α₀', α', τ0', τ', w', hx, rfl⟩
        · exact absurd rfl (hnp.2.2.2 ℓ α₀ α τ_p_0 τ_p w)
        · simp only [Value.mutBorrow.injEq] at hx
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hx
          exact ⟨α', w, by simpa using hr, .inr rfl⟩
    | cons e S₃ =>
        rcases hcls with hnp | ⟨ℓ', α₀', α', τ0', τ', w', rfl, rfl⟩
        · exact (himg.not_through_m120A hnp W hw.readback).elim
        · cases e with
          | deref =>
              have hrw := Read.after_child hn rfl
              exact ⟨α, w, hr.append (Read.cons_iff.mpr ⟨w', rfl, hrw⟩), .inl rfl⟩
          | var | loan | bot | cycle | field | ifThenElse =>
              obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hn
              simp [Value.childAt] at hd
  · cases S₄ with
    | nil => exact absurd rfl hne
    | cons e S₅ =>
        obtain ⟨m, hm, hrest⟩ := Read.split hr
        obtain rfl := Read.det hm hold
        obtain ⟨c, c', hc, -, hold'⟩ := Write.cons_tuD (Write.reverse_tuD hwo hrest)
        cases e with
        | deref =>
            simp only [Value.setChildTuD] at hold'
            subst hold'
            exact ⟨α, c', hold, .inl rfl⟩
        | var | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc

/-- **ACT-TU⁺ across a write of the two classes in a binding** (any frame, any binder). -/
theorem Env.TrackedActUnimaged_m96C.update_m120A {L Φ : Nat → Finset Lifetime} {Ω : Env}
    {i : Nat} {b : Binder} {root out x y : Value} {W : PathElems}
    (hTU : Env.TrackedActUnimaged_m96C D L Φ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hr : Read root W y) (hw : Write root W x out) (hcls : Value.ActTUWriteCls_m120A x y) :
    Env.TrackedActUnimaged_m96C D L Φ (Ω.update i out) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hew : EnvWrite Ω ⟨i, W⟩ x (Ω.update i out) := .base hl hw rfl
  have hoff : ∀ d, Call.Env.outOffset d (Ω.update i out) = Call.Env.outOffset d Ω :=
    Call.EnvWrite.outOffset_eq hew
  have hbs : (Ω.update i out).bindings = Ω.bindings.set i (b, out) :=
    Env.bindings_update Ω i out hget
  intro d π x' root' ℓ α₀ α τ_p_0 τ_p w ho hb hrr htr himg
  have hcur : (Env.outFrames^[d] (Ω.update i out)).curFrame.bindings.length =
      (Env.outFrames^[d] Ω).curFrame.bindings.length := by
    have h₁ := Call.Env.outOffset_succ_iterate d (Ω.update i out)
    have h₂ := Call.Env.outOffset_succ_iterate d Ω
    rw [hoff, hoff] at h₁
    omega
  have ho' : (Env.outFrames^[d] Ω).OutsideCurFrame π := by
    unfold Env.OutsideCurFrame at ho ⊢
    rw [← hcur]
    exact ho
  rw [Call.Env.iterate_outFrames_getElem?, hoff, hbs] at hb
  by_cases hj : π.pos + Call.Env.outOffset d Ω = i
  · rw [hj, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨himg₀, α₁, w₀, hr₀, hα⟩ := Value.actImagedAt_pullback_m120A hcls hr hw himg hrr
    have hb₀ : (Env.outFrames^[d] Ω).bindings[π.pos]? = some (.named x', root) := by
      rw [Call.Env.iterate_outFrames_getElem?, hj]
      exact hget
    refine hTU d π x' root ℓ α₀ α₁ τ_p_0 τ_p w₀ ho' hb₀ hr₀ ?_ himg₀
    rcases hα with rfl | rfl
    · exact htr
    · rcases htr with h₀ | ⟨a, ha, -⟩
      · exact .inl h₀
      · cases ha
  · rw [List.getElem?_set_ne (Ne.symm hj)] at hb
    refine hTU d π x' root' ℓ α₀ α τ_p_0 τ_p w ho' ?_ hrr htr himg
    rw [Call.Env.iterate_outFrames_getElem?]
    exact hb

end BorrowCheck.LLBCA

end
