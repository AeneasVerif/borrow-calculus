module

public import BorrowCheck.BC.Callable
public import BorrowCheck.BC.Proofs.HR.FOpen
public import BorrowCheck.BC.Proofs.HR.Open

@[expose] public section

/-! Counterexample E9 (`reports/report-proof-b18-parametric.md`): a pointer call
accepted by BC `Eval-CallPtr` for which no *live* instantiation of a lifetime
parameter of the callee types the arguments, so that LLBCα
`Eval-CallPtr-Body-Return`/`-Stop` (which instantiate the lifetime parameters
with live lifetimes, `BC.LftLive Γ₀ (σ.applyLft α)`) cannot fire.

The callee is `f<'a>(x: fn(for<1> fn(&'a u32))) { abort }`; the pointer is
`f::<l>`, `l` ends, and the pointer is subtyped to `fn(V_x)` with
`V_x = fn(for<1> fn(&⟨0,0⟩ u32))`; `x : V_x` is passed.

* BC accepts the call: `V_x ≤ fn(for<1> fn(&∅ u32))` (`e9.argSubtype`, the
  opened obligation is `&β ≤ &∅`, i.e. `∅ ≤ β`, `Lft-Dead-Le`), and the visible
  signature `fn(V_x)` is callable (`e9.callable`).
* LLBCα needs `x : V_x ≤ fn(for<1> fn(&λ u32))` for a live `λ`; after opening
  the inner binder at a fresh `β`, this is `&β ≤ &λ`, i.e. `λ ≤ β` in
  `Γ ∪ {β}`, which fails for every live `λ` when the opened constraints have no
  free shorter endpoint (none, or the `∅ ≤ ⟨0,0⟩` left by the end of `l`;
  `e9.not_le_fresh`). The step from the subtyping to the opened obligation
  (inversion of `Subtype-FnPtr` through `Subtype-Trans` and the loan rules,
  `Subtype.fnPtr_open`, and of `Subtype-SharedBorrow`, `Subtype.shrBorrow_open`)
  is `e9.no_live_instance`. -/

namespace BorrowCheck.BC

/-- `for<1> fn(&a u32) → ()`. -/
abbrev e9.inner (a : Option LftVar) : Value :=
  .fnPtr 1 [] [.shrBorrow a (.lit .u32)] (.tuple [])

/-- `fn(for<1> fn(&a u32)) → ()`: the declared input type of `x`, instantiated. -/
abbrev e9.arg (a : Option LftVar) : Value :=
  .fnPtr 0 [] [e9.inner a] (.tuple [])

/-- The visible input type `V_x = fn(for<1> fn(&⟨0,0⟩ u32))`. -/
abbrev e9.V : Value := e9.arg (some (.bound ⟨0, 0⟩))

/-- After `l` ends, the signature input `fn(for<1> fn(&∅ u32))` is a supertype of
    `V_x` (inputs are contravariant twice). -/
theorem e9.argSubtype (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) :
    Subtype D Δ Γ Α e9.V (e9.arg none) := by
  refine .fnPtr rfl rfl rfl ∅ ?_ ?_ ?_
  · intro βs _ _ _
    simp [LftVarConstraint.openBody, LftVarConstraint.openLft, LftCtx.SatisfiesList]
  · intro βs hlen _ _ k hk
    match k, hk with
    | 0, _ =>
        have h₀ : βs = [] := List.length_eq_zero_iff.mp hlen
        subst h₀
        simp only [List.getElem_cons_zero, Value.openBody, Value.openLft, List.map,
          LftVar.openLft]
        refine .fnPtr rfl rfl rfl ∅ ?_ ?_ ?_
        · intro βs _ _ _
          simp [LftVarConstraint.openBody, LftVarConstraint.openLft, LftCtx.SatisfiesList]
        · intro βs' hlen' _ _ k' hk'
          match k', hk' with
          | 0, _ =>
              match βs', hlen' with
              | [β], _ =>
                  simp only [List.getElem_cons_zero, Value.openBody, Value.openLft,
                    LftVar.openLft]
                  exact .shrBorrow rfl rfl (.deadLe .empty) (.refl rfl)
        · intro βs' _ _ _
          exact .refl rfl
  · intro βs _ _ _
    exact .refl rfl

/-- The visible signature `fn(V_x) → ()` is callable: its only lifetime is
    bound by an enclosing binder. -/
theorem e9.callable (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    (Value.fnPtr 0 [] [e9.V] (.tuple [])).Callable D Δ Γ := by
  simp [Value.Callable, Value.CallableAt, LftLiveOrBound, LftVar.ClosedIn]

/-- In `Γ ∪ {β}` with constraints that are not free–free (e.g. none, or the
    `∅ ≤ ⟨0,0⟩` left by the end of `l`), only `β` itself and dead lifetimes
    are below a fresh `β`. -/
theorem e9.le_fresh {Γ : LftCtx} {β : Lifetime} {C : List LftVarConstraint}
    (hβ : β ∉ Γ.live)
    (hC : ∀ c ∈ C, ∀ u v, c ≠ ⟨some (.free u), some (.free v)⟩)
    {a b : Option LftVar} (h : LftLe (Γ.extend [β] C) a b) :
    b = some (.free β) → a = b ∨ LftDead (Γ.extend [β] C) a := by
  induction h with
  | refl heq => intro _; exact .inl heq
  | @assum u v hc =>
      intro hv
      simp only [Option.some.injEq, LftVar.free.injEq] at hv
      subst hv
      simp only [LftCtx.extend, LftCtx.killSet, Finset.mem_filter, Finset.mem_union] at hc
      rcases hc.1 with hc' | hc'
      · exact absurd (Γ.liveValid _ hc').2 hβ
      · simp only [List.mem_toFinset, List.mem_filterMap] at hc'
        obtain ⟨⟨⟨s, l⟩, hcC, hcm⟩, -⟩ := hc'
        split at hcm
        · next γ γ' hs hl =>
            simp only at hs hl
            subst hs hl
            exact absurd rfl (hC _ hcC γ γ')
        · cases hcm
  | trans h₁ _ ih₁ ih₂ =>
      intro hb
      rcases ih₂ hb with hm | hm
      · subst hm
        exact ih₁ hb
      · exact .inr (hm.leDead h₁)
  | deadLe hd => intro _; exact .inr hd

/-- A live `λ` is never below a fresh `β` opened with constraints whose shorter
    side is never free (e.g. none, or `∅ ≤ ⟨0,0⟩`). So the LLBCα argument check
    `x : V_x ≤ fn(for<1> fn(&λ u32))`, whose opened obligation is `λ ≤ β`, fails
    for every live `λ`. -/
theorem e9.not_le_fresh {Γ : LftCtx} {β l : Lifetime} {C : List LftVarConstraint}
    (hβ : β ∉ Γ.live) (hl : l ∈ Γ.live)
    (hC : ∀ c ∈ C, ∀ u, c.shorter ≠ some (.free u)) :
    ¬ LftLe (Γ.extend [β] C) (some (.free l)) (some (.free β)) := by
  intro h
  have hC' : ∀ c ∈ C, ∀ u v, c ≠ ⟨some (.free u), some (.free v)⟩ := by
    intro c hc u v heq
    exact hC c hc u (by rw [heq])
  rcases e9.le_fresh hβ hC' h rfl with heq | hd
  · simp only [Option.some.injEq, LftVar.free.injEq] at heq
    subst heq
    exact hβ hl
  · cases hd with
    | mem hn =>
        apply hn
        simp only [LftCtx.extend, LftCtx.killSet, Finset.mem_filter, Finset.mem_union]
        refine ⟨Or.inl hl, ?_⟩
        rintro ⟨α, hα, -⟩
        obtain ⟨-, c, hc, hs, -⟩ := hα
        exact hC c hc α hs

/-- **E9, mechanized.** No live `λ` makes the visible input type
    `V_x = fn(for<1> fn(&⟨0,0⟩ u32))` a subtype of the declared input
    `fn(for<1> fn(&λ u32))`, through any derivation: F-open on the outer
    pointer gives `for<1> fn(&λ u32) ≤ for<1> fn(&⟨0,0⟩ u32)`, F-open on the
    inner one gives `&β u32 ≤ &λ u32` at a fresh `β`, whose inversion is
    `λ ≤ β` in `Γ ∪ {β}`, refuted by `e9.not_le_fresh`. -/
theorem e9.no_live_instance (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet)
    {l : Lifetime} (hl : l ∈ Γ.live) :
    ¬ Subtype D Δ Γ Α e9.V (e9.arg (some (.free l))) := by
  intro h
  rcases Subtype.fnPtr_open h with he | ⟨-, hp⟩
  · simp at he
  obtain ⟨_, _, -, hargs, -⟩ := hp
  have h₁ := hargs [] rfl List.nodup_nil (fun _ hβ => absurd hβ List.not_mem_nil) 0 (by simp)
  simp [Value.openBody, Value.openLft, LftVar.openLft, LftVarConstraint.openBody,
    LftVarConstraint.openLft] at h₁
  rcases Subtype.fnPtr_open h₁ with he | ⟨-, hp₁⟩
  · simp at he
  obtain ⟨_, L, -, hargs₁, -⟩ := hp₁
  obtain ⟨βs, hlen, hnd, hfresh⟩ :=
    Lifetime.exists_fresh_list (L ∪ (Γ.extend [] []).live ∪ {l}) 1
  match βs, hlen with
  | [β], _ =>
      have hβ := hfresh β List.mem_cons_self
      simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hβ
      obtain ⟨⟨hβL, hβΓ⟩, -⟩ := hβ
      have h₂ := hargs₁ [β] rfl hnd (fun β' hβ' => by
        rw [List.mem_singleton] at hβ'
        subst hβ'
        exact hβL) 0 (by simp)
      simp [Value.openBody, Value.openLft, LftVar.openLft, LftVarConstraint.openBody,
        LftVarConstraint.openLft, LftVar.ofOpt] at h₂
      have hle := (Subtype.shrBorrow_open h₂).1
      have hlive : l ∈ (Γ.extend [] []).live :=
        (LftCtx.extend_nil_live Γ [] l).mpr (.inl hl)
      exact e9.not_le_fresh (C := []) hβΓ hlive (fun _ hc => absurd hc List.not_mem_nil) hle

end BorrowCheck.BC

end
