module

public import BorrowCheck.BC.Callable
public import BorrowCheck.BC.Proofs.FnPtrOpen
public import BorrowCheck.BC.Proofs.FreshBelowExtend
public import BorrowCheck.BC.Proofs.HR.Open
public import BorrowCheck.LLBCA.Subtyping

@[expose] public section

/-! Counterexample E9 (`reports/report-proof-b18-parametric.md`,
`reports/ghost-feasibility-2.md` §1.1), **no longer a counterexample** since the γ-replacement
Subtype-FnPtr (re-checked in Session 25, `reports/gamma-wp3.md`).

```text
f<'a>(x: fn(for<1> fn(&'a u32))) { abort }
g(z: for<1> fn(&⟨0,0⟩ u32))      { abort }

main:
  p := fnptr(f, 0, [l], [])   // Rv-FnPtr, l live: p : fn(S_x[l]),  S_x[a] = fn(for<1> fn(&a u32))
  end l                       // End-FnPtr: p : fn(S_x[∅])
  p ≤ fn(V)                   // Reorg-Subtype,  V = fn(for<1> fn(&⟨0,0⟩ u32))
  x := fnptr(g, 0, [], [])    // x : V
  _ := p⟨⟩(x)                 // Eval-CallPtr, n = 0
```

* LLBCα `Eval-CallPtr-Body-*` instantiate `'a` with a live `λ` and need `V ≤ S_x[λ]`; F-open
  twice (`Subtype.fnPtr_open_at`) and the inversion of `Subtype-SharedBorrow`
  (`Subtype.shrBorrow_open`) reduce it to `λ ≤ β` in `(Γ₀ ∪ {β}).freshBelow δ` for fresh `β`,
  `δ`, which is false (`e9.not_le_fresh`): `e9.no_live_instance`, and the premises of
  `Eval-CallPtr-Body-*` for `x` are jointly unsatisfiable
  (`LLBCA.e9.callPtrBody_premises_fail`).
* BC used to accept the step `p ≤ fn(V)` (its contravariant premise `V ≤ S_x[∅]` held by
  `Lft-Dead-Le`). Subtype-FnPtr now first replaces `∅` and the dead lifetimes by a fresh
  `γ` live in `Γ.freshBelow γ`, so the premise becomes `V ≤ S_x[γ]`, refuted by the same
  argument: `e9.ptr_not_subtype`. BC rejects the program, so E9 no longer separates BC from
  LLBCα.

Not imported by any aggregator (a test). -/

namespace BorrowCheck.BC

/-- `for<1> fn(&a u32) → ()`. -/
abbrev e9.inner (a : Option LftVar) : Value :=
  .fnPtr 1 [] [.shrBorrow a (.lit .u32)] (.tuple [])

/-- `fn(for<1> fn(&a u32)) → ()`: the declared input type of `x`, `S_x[a]`. -/
abbrev e9.arg (a : Option LftVar) : Value := .fnPtr 0 [] [e9.inner a] (.tuple [])

/-- The visible input type `V = fn(for<1> fn(&⟨0,0⟩ u32))`. -/
abbrev e9.V : Value := e9.arg (some (.bound ⟨0, 0⟩))

/-- A live `λ` is not below a fresh `β` opened with no constraint, once a fresh `δ` is added
    below the live lifetimes: only `β`, `δ` and dead lifetimes are below `β`. -/
theorem e9.not_le_fresh {Γ : LftCtx} {β l δ : Lifetime} (hβ : β ∉ Γ.live) (hl : l ∈ Γ.live)
    (hne : l ≠ β) (hδ : δ ∉ (Γ.extend [β] []).lifetimes) :
    ¬ LftLe ((Γ.extend [β] []).freshBelow δ) (some l) (some β) := by
  intro h
  have hδl : ∀ c ∈ (Γ.extend [β] []).constraints, c.longer ≠ δ := fun c hc he =>
    hδ ((LftCtx.mem_lifetimes_iff_live _).mpr (he ▸ ((Γ.extend [β] []).liveValid c hc).2))
  have hβl : ∀ c ∈ (Γ.extend [β] []).constraints, c.longer ≠ β := by
    intro c hc he
    rw [LftCtx.extend_eq_killSet] at hc
    simp only [LftCtx.killSet, Finset.mem_filter] at hc
    have := hc.1
    simp only [LftCtx.extendPre, Finset.mem_union] at this
    rcases this with hc' | hc'
    · exact hβ (he ▸ (Γ.liveValid _ hc').2)
    · simp at hc'
  have key : ∀ {a b : Option Lifetime}, LftLe ((Γ.extend [β] []).freshBelow δ) a b →
      (b = some β ∨ b = some δ) →
      a = some β ∨ a = some δ ∨ LftDead ((Γ.extend [β] []).freshBelow δ) a := by
    intro a b h
    induction h with
    | refl heq =>
        intro hb
        subst heq
        rcases hb with hb | hb
        · exact .inl hb
        · exact .inr (.inl hb)
    | @assum u v hc =>
        intro hv
        rcases Finset.mem_union.mp hc with hc | hc
        · rcases hv with hv | hv
          · simp only [Option.some.injEq] at hv
            exact absurd hv (hβl _ hc)
          · simp only [Option.some.injEq] at hv
            exact absurd hv (hδl _ hc)
        · obtain ⟨l', -, he⟩ := Finset.mem_image.mp hc
          have hu : δ = u := congrArg LftConstraint.shorter he
          exact .inr (.inl (by rw [hu]))
    | trans h₁ _ ih₁ ih₂ =>
        intro hb
        rcases ih₂ hb with hm | hm | hm
        · exact ih₁ (.inl hm)
        · exact ih₁ (.inr hm)
        · exact .inr (.inr (hm.leDead h₁))
    | deadLe hd => intro _; exact .inr (.inr hd)
  have hlΞ : l ∈ (Γ.extend [β] []).live := (LftCtx.extend_nil_live Γ [β] l).mpr (.inl hl)
  rcases key h (.inl rfl) with heq | heq | hd
  · simp at heq; exact hne heq
  · simp only [Option.some.injEq] at heq
    subst heq
    exact hδ ((LftCtx.mem_lifetimes_iff_live _).mpr hlΞ)
  · cases hd with
    | mem hn => exact hn (Finset.mem_insert_of_mem hlΞ)

/-- `Γ.substDead γ` keeps a live lifetime. -/
theorem e9.substDead_live {Γ : LftCtx} {γ l : Lifetime} (hl : l ∈ Γ.live) :
    Γ.substDead γ (some l) = some l := by
  unfold LftCtx.substDead
  rw [if_neg]
  intro hd
  cases hd with
  | mem hn => exact hn hl

/-- Inner step: `for<1> fn(&λ u32) ≤ for<1> fn(&⟨0,0⟩ u32)` fails for a live `λ`: F-open
    gives `&β u32 ≤ &λ u32` at a fresh `β`, whose inversion is `λ ≤ β` in
    `(Γ' ∪ {β}).freshBelow δ` (fresh `δ`). -/
theorem e9.inner_not_le (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet)
    {l : Lifetime} (hl : l ∈ Γ.live) :
    ¬ Subtype D Δ Γ Α (e9.inner (some (.free l))) (e9.inner (some (.bound ⟨0, 0⟩))) := by
  intro h₁
  rcases Subtype.fnPtr_open_at h₁ with he | hp₁
  · simp at he
  obtain ⟨γ, hγ⟩ := Lifetime.exists_fresh (Γ.lifetimes ∪
    (e9.inner (some (.free l))).allLifetimes ∪ (e9.inner (some (.bound ⟨0, 0⟩))).allLifetimes)
  obtain ⟨βs, hβs⟩ := Fresh.exists (((Γ.freshBelow γ).lifetimes ∪
    (e9.inner (some (.free l))).allLifetimes ∪
    (e9.inner (some (.bound ⟨0, 0⟩))).allLifetimes) ∪ {l}) 1
  have hlen := hβs.1
  match βs, hlen with
  | [β], _ =>
    have hβ : β ∉ ((Γ.freshBelow γ).lifetimes ∪ (e9.inner (some (.free l))).allLifetimes ∪
        (e9.inner (some (.bound ⟨0, 0⟩))).allLifetimes) ∪ {l} :=
      hβs.not_mem (List.mem_singleton_self _)
    obtain ⟨δ, hδ⟩ := Lifetime.exists_fresh (((Γ.freshBelow γ).extend [β]
      (LftVarConstraint.openFree ([β].map some) (LftVarConstraint.mapFree (Γ.substDead γ) []))).lifetimes ∪
      (e9.inner (some (.free l))).allLifetimes ∪ (e9.inner (some (.bound ⟨0, 0⟩))).allLifetimes)
    obtain ⟨hlen₁, -, ιs, -, -, -, -, hargs₁, -⟩ := hp₁ γ hγ [β]
      (hβs.mono Finset.subset_union_left) δ hδ
    have h₂ := hargs₁ 0 (by simp)
    simp only [List.getElem_cons_zero, List.map, Value.mapOptLifetimes, LftVar.mapFree,
      Option.bind, e9.substDead_live hl, Value.openBody, Value.openLft,
      LftVar.openLft, LftVarConstraint.openFree, LftVarConstraint.openBody,
      LftVarConstraint.openLft, LftVarConstraint.mapFree] at h₂
    simp [SubR] at h₂
    have hle := (Subtype.shrBorrow_open (α := some β) (β := some l) h₂).1
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hβ
    have hβΓ : β ∉ (Γ.freshBelow γ).live := fun h =>
      hβ.1.1.1 (by simp [LftCtx.lifetimes, h])
    have hlive : l ∈ (Γ.freshBelow γ).live := Finset.mem_insert_of_mem hl
    simp only [Finset.mem_union, not_or] at hδ
    exact e9.not_le_fresh hβΓ hlive (fun h => hβ.2 h.symm) (by
      simpa [LftVarConstraint.openFree, LftVarConstraint.openBody, LftVarConstraint.openLft,
        LftVarConstraint.mapFree] using hδ.1.1) hle

/-- **E9, the LLBCα obstruction.** For a live `λ`, `V` is not a subtype of
    `S_x[λ] = fn(for<1> fn(&λ u32))`, through any derivation: F-open on the outer
    pointer gives `for<1> fn(&λ u32) ≤ for<1> fn(&⟨0,0⟩ u32)` (contravariant input), refuted
    by `e9.inner_not_le`. -/
theorem e9.no_live_instance (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet)
    {l : Lifetime} (hl : l ∈ Γ.live) :
    ¬ Subtype D Δ Γ Α e9.V (e9.arg (some (.free l))) := by
  intro h
  rcases Subtype.fnPtr_open_at h with he | hp
  · simp at he
  obtain ⟨γ, hγ⟩ := Lifetime.exists_fresh (Γ.lifetimes ∪ e9.V.allLifetimes ∪
    (e9.arg (some (.free l))).allLifetimes)
  obtain ⟨δ, hδ⟩ := Lifetime.exists_fresh (((Γ.freshBelow γ).extend []
    (LftVarConstraint.openFree ([].map some) (LftVarConstraint.mapFree (Γ.substDead γ) []))).lifetimes ∪
    e9.V.allLifetimes ∪ (e9.arg (some (.free l))).allLifetimes)
  obtain ⟨hlen₀, -, ιs, hιlen, -, -, -, hargs, -⟩ := hp γ hγ [] (by simp [Fresh]) δ hδ
  obtain rfl : ιs = [] := List.eq_nil_of_length_eq_zero hιlen
  have h₁ := hargs 0 (by simp)
  simp only [List.getElem_cons_zero, List.map, Value.mapOptLifetimes, LftVar.mapFree,
    Option.bind, e9.substDead_live hl, Value.openBody, Value.openLft,
    LftVar.openLft, LftVarConstraint.openFree, LftVarConstraint.openBody,
    LftVarConstraint.openLft, LftVarConstraint.mapFree] at h₁
  simp [SubR] at h₁
  exact e9.inner_not_le D Δ _ ∅ (Finset.mem_insert_of_mem
    ((LftCtx.extend_nil_live _ [] l).mpr (.inl (Finset.mem_insert_of_mem hl)))) h₁

/-- **BC rejects E9's step `p ≤ fn(V)`**: Subtype-FnPtr replaces the empty lifetime of
    `S_x[∅]` by a fresh `γ` live in `Γ.freshBelow γ`, and the contravariant premise
    `V ≤ S_x[γ]` is refuted by `e9.no_live_instance`. -/
theorem e9.ptr_not_subtype (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) :
    ¬ Subtype D Δ Γ Α (.fnPtr 0 [] [e9.arg none] (.tuple [])) (.fnPtr 0 [] [e9.V] (.tuple [])) := by
  intro h
  rcases Subtype.fnPtr_open_at h with he | hp
  · simp at he
  obtain ⟨γ, hγ⟩ := Lifetime.exists_fresh (Γ.lifetimes ∪
    (Value.fnPtr 0 [] [e9.arg none] (.tuple [])).allLifetimes ∪
    (Value.fnPtr 0 [] [e9.V] (.tuple [])).allLifetimes)
  obtain ⟨δ, hδ⟩ := Lifetime.exists_fresh (((Γ.freshBelow γ).extend []
    (LftVarConstraint.openFree ([].map some) (LftVarConstraint.mapFree (Γ.substDead γ) []))).lifetimes ∪
    (Value.fnPtr 0 [] [e9.arg none] (.tuple [])).allLifetimes ∪
    (Value.fnPtr 0 [] [e9.V] (.tuple [])).allLifetimes)
  obtain ⟨hlen₀, -, ιs, hιlen, -, -, -, hargs, -⟩ := hp γ hγ [] (by simp [Fresh]) δ hδ
  obtain rfl : ιs = [] := List.eq_nil_of_length_eq_zero hιlen
  have h₁ := hargs 0 (by simp)
  simp only [List.getElem_cons_zero, List.map, Value.mapOptLifetimes, LftVar.mapFree,
    Option.bind, Value.openBody, Value.openLft,
    LftVar.openLft, LftVarConstraint.openFree, LftVarConstraint.openBody,
    LftVarConstraint.openLft, LftVarConstraint.mapFree] at h₁
  simp [SubR, LftCtx.substDead, LftDead.empty, LftVar.openLft] at h₁
  have hγl : γ ∈ (((Γ.freshBelow γ).extend [] []).freshBelow δ).live := Finset.mem_insert_of_mem
    ((LftCtx.extend_nil_live _ [] γ).mpr (.inl (Finset.mem_insert_self _ _)))
  exact e9.no_live_instance D Δ _ ∅ hγl h₁

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- The callee `f<'a>(x: fn(for<1> fn(&'a u32))) { abort }`. -/
def e9.decl : BC.FunDecl where
  lifetimes := [⟨"a"⟩]
  typeVars := []
  inputs := [("x", BC.e9.arg (some (.free ⟨"a"⟩)))]
  output := .tuple []
  locals := []
  body := [.abort]
  move := []
  forget := []
  lifetimeConstraints := []
  callable := []

/-- **E9: `Eval-CallPtr-Body-Return` / `Eval-CallPtr-Body-Stop` cannot fire.**
    Their premises for the lifetime parameter (`σ('a)` live in `Γ₀`) and for the
    argument `x` (`has_type(Γ₀, υ₀, S_x[σ])`) are jointly unsatisfiable when the
    value of `x` has the visible type `V` or any supertype of it (as the pre-call
    reorganization may give it). (BC rejects the preceding step `p ≤ fn(V)`:
    `BC.e9.ptr_not_subtype`.) -/
theorem e9.callPtrBody_premises_fail {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {σ : BC.Subst} {υs : Nat → Value}
    (hlive : ∀ (i : Nat) α, e9.decl.lifetimes[i]? = some α → BC.LftLive Γ₀ (σ.applyLft α))
    (hV : BC.Subtype D Δ.toBC Γ₀ ∅ BC.e9.V (υs 0).toBC)
    (htype : ∀ k < e9.decl.inputs.length, ∀ x τ, e9.decl.inputs[k]? = some (x, τ) →
      HasType D Δ Γ₀ ∅ (υs k) (τ.subst σ)) :
    False := by
  have hl := hlive 0 ⟨"a"⟩ rfl
  have ht := htype 0 (by simp [e9.decl]) "x" _ rfl
  simp only [HasType, BC.Value.subst, BC.Subst.shift, List.map, Option.map,
    BC.LftVar.rename] at ht
  exact BC.e9.no_live_instance D Δ.toBC Γ₀ ∅ hl (.transRule hV ht)

end BorrowCheck.LLBCA

end
