module

public import BorrowCheck.BC.Callable
public import BorrowCheck.BC.Proofs.FnPtrOpen
public import BorrowCheck.BC.Proofs.HR.Open
public import BorrowCheck.LLBCA.Subtyping
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedMeta
public import BorrowCheck.BC.Proofs.Ghost.GhostCtx

@[expose] public section

/-! Counterexample E9 (`reports/report-proof-b18-parametric.md`,
`reports/ghost-feasibility-2.md` §1.1), against the current (open-binders) rules:
a pointer call accepted by BC `Eval-CallPtr` for which no *live* instantiation of
the lifetime parameter of the callee types the argument, so that LLBCα
`Eval-CallPtr-Body-Return` / `Eval-CallPtr-Body-Stop` (which instantiate the
lifetime parameters with live lifetimes, `BC.LftLive Γ₀ (σ.applyLft α)`, and
require `has_type(Γ₀, υ_k, τ_k[σ])`) cannot fire. This is why the pointer-call
simulation B18 is false for the current LLBCα rules.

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

* BC accepts the key steps: `fn(S_x[∅]) ≤ fn(V)` (`e9.ptrSubtype`, whose
  contravariant premise is `V ≤ S_x[∅]`, `e9.argSubtype`: the opened obligation is
  `&β u32 ≤ &∅ u32`, i.e. `∅ ≤ β`, `Lft-Dead-Le`), and the visible signature
  `fn(V)` is callable (`e9.callable`).
* LLBCα needs `V ≤ S_x[λ]` for a live `λ = σ('a)`; F-open twice
  (`Subtype.fnPtr_open_at`) and the inversion of `Subtype-SharedBorrow`
  (`Subtype.shrBorrow_open`) reduce it to `λ ≤ β` in `Γ₀ ∪ {β}` for a fresh `β`,
  which is false (`e9.not_le_fresh`): `e9.no_live_instance`. Hence the premises of
  `Eval-CallPtr-Body-*` for the argument `x` are jointly unsatisfiable, whatever
  supertype of `V` the pre-call reorganization gives to `x`
  (`LLBCA.e9.callPtrBody_premises_fail`).

Since the ghost design, the rules type the arguments in the mixed typing `⊢_G` (`HasTypeMixed`,
at the rule's `G`), whose function-pointer comparisons are read in `kill(Γ₀, G)`. The
obstruction is restated for it: it holds whenever `σ('a)` is live in `kill(Γ₀, G)`
(`LLBCA.e9.callPtrBody_premises_fail`); at `G = ∅` this is the original statement
(`LLBCA.e9.callPtrBody_premises_fail_noGhost`).

Not imported by any aggregator (a test). -/

namespace BorrowCheck.BC

/-- `for<1> fn(&a u32) → ()`. -/
abbrev e9.inner (a : Option LftVar) : Value :=
  .fnPtr 1 [] [.shrBorrow a (.lit .u32)] (.tuple [])

/-- `fn(for<1> fn(&a u32)) → ()`: the declared input type of `x`, `S_x[a]`. -/
abbrev e9.arg (a : Option LftVar) : Value := .fnPtr 0 [] [e9.inner a] (.tuple [])

/-- The visible input type `V = fn(for<1> fn(&⟨0,0⟩ u32))`. -/
abbrev e9.V : Value := e9.arg (some (.bound ⟨0, 0⟩))

/-- `&β u32 ≤ &a u32` (under the inner binder) when `a` is below every fresh `β`. -/
theorem e9.inner_sub (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet)
    (a : Option Lifetime)
    (hle : ∀ (β : Lifetime), β ∉ Γ.lifetimes → (∀ x, a = some x → x ≠ β) →
      LftLe (Γ.extend [β] []) a (some β)) :
    Subtype D Δ Γ Α (e9.inner (LftVar.ofOpt a)) (e9.inner (some (.bound ⟨0, 0⟩))) := by
  classical
  obtain ⟨βs, hlen, hnd, hfr⟩ := Lifetime.exists_fresh_list
    (Γ.lifetimes ∪ (e9.inner (LftVar.ofOpt a)).allLifetimes ∪
      (e9.inner (some (.bound ⟨0, 0⟩))).allLifetimes ∪
      (match a with | some x => {x} | none => ∅)) 1
  match βs, hlen with
  | [β], _ =>
    have hβ := hfr β (List.mem_singleton_self _)
    refine .fnPtr rfl rfl rfl ⟨rfl, hnd, ?_⟩ ?_ rfl ?_ ?_ ?_ ?_
    · ext x
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl h
      exact hβ (by simp_all)
    · simp [LftVarConstraint.Closed, LftVarConstraint.ClosedIn, LftVarConstraint.openBody,
        LftVarConstraint.openLft]
    · simp [LftVarConstraint.Closed, LftVarConstraint.ClosedIn, LftVarConstraint.openBody,
        LftVarConstraint.openLft]
    · simp [LftVarConstraint.openFree, LftVarConstraint.openBody, LftVarConstraint.openLft,
        LftCtx.SatisfiesList]
    · intro k hk
      match k, hk with
      | 0, _ =>
        simp only [List.getElem_cons_zero, Value.openBody, Value.openLft, LftVar.openLft]
        refine .shrBorrow (α := some β) (β := a) (τ := .lit .u32) (τ' := .lit .u32)
          (by simp [LftVar.openLft, LftVar.ofOpt]) ?_ ?_ (.refl rfl)
        · cases a <;> simp [LftVar.openLft, LftVar.ofOpt]
        · have h := hle β (by simp_all) (by intro x hx; subst hx; intro h; subst h; simp_all)
          simpa [LftVarConstraint.openFree, LftVarConstraint.openBody,
            LftVarConstraint.openLft] using h
    · exact .refl rfl

/-- BC side: after `l` ends, `V ≤ S_x[∅]` (`Lft-Dead-Le` for `∅ ≤ β`). This is the
    contravariant premise of the BC subtyping `fn(S_x[∅]) ≤ fn(V)` of `p`. -/
theorem e9.argSubtype (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) :
    Subtype D Δ Γ Α e9.V (e9.arg none) := by
  refine .fnPtr (βs := []) rfl rfl rfl ⟨rfl, List.nodup_nil, by simp⟩ (by
      simp [LftVarConstraint.Closed, LftVarConstraint.ClosedIn, LftVarConstraint.openBody,
        LftVarConstraint.openLft]) rfl (by
      simp [LftVarConstraint.Closed, LftVarConstraint.ClosedIn, LftVarConstraint.openBody,
        LftVarConstraint.openLft]) (by
      simp [LftVarConstraint.openFree, LftVarConstraint.openBody, LftVarConstraint.openLft,
        LftCtx.SatisfiesList]) ?_ (.refl rfl)
  intro k hk
  match k, hk with
  | 0, _ =>
    simp only [List.getElem_cons_zero, Value.openBody, Value.openLft, List.map]
    exact e9.inner_sub D Δ _ ∅ none (fun _ _ _ => .deadLe .empty)

/-- BC `Reorg-Subtype` of the pointer after `l` ends: `fn(S_x[∅]) ≤ fn(V)`
    (inputs are contravariant). -/
theorem e9.ptrSubtype (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) :
    Subtype D Δ Γ Α (.fnPtr 0 [] [e9.arg none] (.tuple [])) (.fnPtr 0 [] [e9.V] (.tuple [])) := by
  refine .fnPtr (βs := []) rfl rfl rfl ⟨rfl, List.nodup_nil, by simp⟩ (by
      simp [LftVarConstraint.Closed, LftVarConstraint.ClosedIn, LftVarConstraint.openBody,
        LftVarConstraint.openLft]) rfl (by
      simp [LftVarConstraint.Closed, LftVarConstraint.ClosedIn, LftVarConstraint.openBody,
        LftVarConstraint.openLft]) (by
      simp [LftVarConstraint.openFree, LftVarConstraint.openBody, LftVarConstraint.openLft,
        LftCtx.SatisfiesList]) ?_ (.refl rfl)
  intro k hk
  match k, hk with
  | 0, _ =>
    simp only [List.getElem_cons_zero, Value.openBody, Value.openLft, List.map]
    have := e9.argSubtype D Δ (Γ.extend [] (LftVarConstraint.openFree [] [])) ∅
    simpa [Value.openBody, Value.openLft, LftVar.openLft, LftVarConstraint.openLft] using this

/-- The visible signature `fn(V) → ()` is callable in any context (its only
    lifetime is bound, opened at a fresh live lifetime). -/
theorem e9.callable (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    (Value.fnPtr 0 [] [e9.V] (.tuple [])).Callable D Δ Γ := by
  classical
  unfold Value.Callable
  refine .fnPtr (βs := []) rfl ⟨rfl, List.nodup_nil, by simp⟩ ?_
    (.tuple (τs := []) (by simp [Value.openBody, Value.openLft]) (by simp))
  intro k hk
  match k, hk with
  | 0, _ =>
    simp only [List.getElem_cons_zero, Value.openBody, Value.openLft, List.map]
    refine .fnPtr (βs := []) rfl ⟨rfl, List.nodup_nil, by simp⟩ ?_
      (.tuple (τs := []) (by simp [Value.openBody, Value.openLft]) (by simp))
    intro k hk
    match k, hk with
    | 0, _ =>
      simp only [List.getElem_cons_zero, Value.openBody, Value.openLft, List.map]
      obtain ⟨βs, hlen, hnd, hfr⟩ := Lifetime.exists_fresh_list
        (((Γ.addLives []).addLives []).lifetimes ∪
          (e9.inner (some (.bound ⟨0, 0⟩))).allLifetimes) 1
      match βs, hlen with
      | [β], _ =>
        have hβ := hfr β (List.mem_singleton_self _)
        refine .fnPtr (βs := [β]) (n := 1) (C := [])
          (τs := [.shrBorrow (some (.bound ⟨0, 0⟩)) (.lit .u32)]) (τ := .tuple [])
          (by simp [LftVar.openLft, LftVarConstraint.openLft]) ⟨rfl, hnd, ?_⟩ ?_
          (.tuple (τs := []) (by simp [Value.openBody, Value.openLft]) (by simp))
        · ext x
          simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
            Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
          rintro rfl h
          rcases Finset.mem_union.mp h with h | h
          · exact hβ (Finset.mem_union_left _ h)
          · simp [Value.allLifetimes, LftVar.openLft, LftVarConstraint.openLft,
              LftVarConstraint.lifetimes, LftVar.freeLifetimes, LftVar.toFree?] at h
        · intro k hk
          match k, hk with
          | 0, _ =>
            simp only [List.getElem_cons_zero, Value.openBody, Value.openLft, List.map]
            refine .shrBorrow (α := some β) (τ := .lit .u32)
              (by simp [LftVar.openLft, LftVar.ofOpt]) ?_ (.lit (τ_lit := .u32) rfl)
            show LftLiveNonempty _ (some β)
            show β ∈ (LftCtx.extend _ [β] []).live
            exact (LftCtx.extend_nil_live _ [β] β).mpr (.inr (List.mem_singleton_self _))

/-- A live `λ` is not below a fresh `β` opened with no constraint. -/
theorem e9.not_le_fresh {Γ : LftCtx} {β l : Lifetime} (hβ : β ∉ Γ.live) (hl : l ∈ Γ.live)
    (hne : l ≠ β) :
    ¬ LftLe (Γ.extend [β] []) (some l) (some β) := by
  intro h
  have key : ∀ {a b : Option Lifetime}, LftLe (Γ.extend [β] []) a b →
      b = some β → a = b ∨ LftDead (Γ.extend [β] []) a := by
    intro a b h
    induction h with
    | refl heq => intro _; exact .inl heq
    | @assum u v hc =>
        intro hv
        simp only [Option.some.injEq] at hv
        subst hv
        rw [LftCtx.extend_eq_killSet] at hc
        simp only [LftCtx.killSet, Finset.mem_filter] at hc
        have := hc.1
        simp only [LftCtx.extendPre, Finset.mem_union] at this
        rcases this with hc' | hc'
        · exact absurd (Γ.liveValid _ hc').2 hβ
        · simp at hc'
    | trans h₁ _ ih₁ ih₂ =>
        intro hb
        rcases ih₂ hb with hm | hm
        · subst hm; exact ih₁ hb
        · exact .inr (hm.leDead h₁)
    | deadLe hd => intro _; exact .inr hd
  rcases key h rfl with heq | hd
  · simp at heq; exact hne heq
  · cases hd with
    | mem hn => exact hn ((LftCtx.extend_nil_live Γ [β] l).mpr (.inl hl))

/-- **E9, the LLBCα obstruction.** For a live `λ`, `V` is not a subtype of
    `S_x[λ] = fn(for<1> fn(&λ u32))`, through any derivation: F-open on the outer
    pointer gives `for<1> fn(&λ u32) ≤ for<1> fn(&⟨0,0⟩ u32)`, F-open on the inner
    one gives `&β u32 ≤ &λ u32` at a fresh `β`, whose inversion is `λ ≤ β` in
    `Γ ∪ {β}`, refuted by `e9.not_le_fresh`. -/
theorem e9.no_live_instance (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet)
    {l : Lifetime} (hl : l ∈ Γ.live) :
    ¬ Subtype D Δ Γ Α e9.V (e9.arg (some (.free l))) := by
  intro h
  rcases Subtype.fnPtr_open_at h with he | ⟨-, hp⟩
  · simp at he
  have hp₀ := hp [] ⟨rfl, List.nodup_nil, by simp⟩
  obtain ⟨hlen₀, -, -, -, hargs, -⟩ := hp₀
  have h₁ := hargs 0 (by simp)
  simp only [List.getElem_cons_zero, Value.openBody, Value.openLft, List.map,
    LftVarConstraint.openFree, LftVarConstraint.openBody, LftVarConstraint.openLft,
    Option.bind, LftVar.openLft, Nat.zero_add] at h₁
  rcases Subtype.fnPtr_open_at h₁ with he | ⟨-, hp₁⟩
  · simp at he
  obtain ⟨βs, hβs⟩ := Fresh.exists (((Γ.extend [] []).lifetimes ∪
    (e9.inner (some (.free l))).allLifetimes ∪
    (e9.inner (some (.bound ⟨0, 0⟩))).allLifetimes) ∪ {l}) 1
  have hlen := hβs.1
  match βs, hlen with
  | [β], _ =>
    have hβ : β ∉ ((Γ.extend [] []).lifetimes ∪ (e9.inner (some (.free l))).allLifetimes ∪
        (e9.inner (some (.bound ⟨0, 0⟩))).allLifetimes) ∪ {l} :=
      hβs.not_mem (List.mem_singleton_self _)
    obtain ⟨hlen₁, -, -, -, hargs₁, -⟩ := hp₁ [β] (hβs.mono Finset.subset_union_left)
    have h₂ := hargs₁ 0 (by simp)
    simp only [List.getElem_cons_zero, Value.openBody, Value.openLft, List.map,
      LftVar.openLft, LftVarConstraint.openFree, LftVarConstraint.openBody,
      LftVarConstraint.openLft] at h₂
    have hle := (Subtype.shrBorrow_open (α := some β) (β := some l) h₂).1
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hβ
    have hβΓ : β ∉ (Γ.extend [] []).live := fun h =>
      hβ.1.1.1 (by simp [LftCtx.lifetimes, h])
    have hlive : l ∈ (Γ.extend [] []).live :=
      (LftCtx.extend_nil_live Γ [] l).mpr (.inl hl)
    exact e9.not_le_fresh hβΓ hlive (fun h => hβ.2 h.symm) hle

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

/-- **E9: `Eval-CallPtr-Body-Return` / `Eval-CallPtr-Body-Stop` cannot fire with a
    lifetime parameter instantiated by a lifetime live in the typing context.**
    The rules type their arguments in the mixed typing `⊢_G` (`HasTypeMixed`, at the rule's
    `G`), whose function-pointer comparisons are BC's in `kill(Γ₀, G)`. Their premise for
    the argument `x` (`⊢_G υ₀ ≤ S_x[σ]`) is unsatisfiable as soon as `σ('a)` is live in
    `kill(Γ₀, G)`, when the value of `x` has the visible type `V` or any supertype of it
    in `Γ₀` (as the pre-call reorganization may give it), whereas BC accepts the call
    (`BC.e9.ptrSubtype`, `BC.e9.argSubtype`, `BC.e9.callable`). So `σ('a)` must be dead
    in the typing context: a ghost of `G` (or below one). -/
theorem e9.callPtrBody_premises_fail {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : LftCtx}
    {G : Finset BC.Lifetime} {σ : BC.Subst} {υs : Nat → Value}
    (hlive : ∀ (i : Nat) α, e9.decl.lifetimes[i]? = some α →
      BC.LftLive (Γ₀.toLftCtx.killSet G) (σ.applyLft α))
    (hV : BC.Subtype D Δ.toBC Γ₀.toLftCtx ∅ BC.e9.V (υs 0).toBC)
    (htype : ∀ k < e9.decl.inputs.length, ∀ x τ, e9.decl.inputs[k]? = some (x, τ) →
      HasTypeMixed D Δ Γ₀ G .circ ∅ (υs k) (τ.subst σ)) :
    False := by
  have hl := hlive 0 ⟨"a"⟩ rfl
  have ht := htype 0 (by simp [e9.decl]) "x" _ rfl
  simp only [HasTypeMixed, BC.Value.subst, BC.Subst.shift, List.map, Option.map,
    BC.LftVar.rename] at ht
  have hV' := BC.Subtype.mono (BC.Ctx.Le.flat Γ₀.toLftCtx G) hV
  exact BC.e9.no_live_instance D Δ.toBC _ ∅ hl (.transRule hV' ht.toKill)

/-- **E9 without ghosts** (the meaning of the original test, against the rules before the
    ghost design): at `G = ∅` the typing context is `Γ₀` itself, and every live
    instantiation fails. -/
theorem e9.callPtrBody_premises_fail_noGhost {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : LftCtx}
    {σ : BC.Subst} {υs : Nat → Value}
    (hlive : ∀ (i : Nat) α, e9.decl.lifetimes[i]? = some α → BC.LftLive Γ₀ (σ.applyLft α))
    (hV : BC.Subtype D Δ.toBC Γ₀.toLftCtx ∅ BC.e9.V (υs 0).toBC)
    (htype : ∀ k < e9.decl.inputs.length, ∀ x τ, e9.decl.inputs[k]? = some (x, τ) →
      HasTypeMixed D Δ Γ₀ ∅ .circ ∅ (υs k) (τ.subst σ)) :
    False :=
  e9.callPtrBody_premises_fail
    (fun i α h => BC.LftLive.killSet_iff.mpr ⟨hlive i α h, by simp⟩) hV htype

end BorrowCheck.LLBCA

end
