module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformGiveBackSharedEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.NoHardShrBorrow
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ReservedEndpointTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cyclic.CmbCreate

@[expose] public section

/-!
# Creating a cyclic pair — `ReorgEnd-MutableBorrow-Cyclic`

`ReorgEnd-MutableBorrow-Cyclic` is the one reorganization rule that turns an
ordinary `(ML, MB)` pair into a `(CML, CMB)` pair. It is a *single*
environment write at the borrow's path `π_b`,

```
EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p τ_c v'_c) Ω₁
```

whose new value carries the borrow's current value `v` with the mutable loan at
the value-internal path `P_l` already replaced by a cyclic mutable loan
(`Write v P_l (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) v'_c`).

Every existing environment-level transport family presupposes that the local
step is a `Subtype`/end step, which this one deliberately is not — it neither
keeps mutable loans mutable (`Value.EndTransform.mutLoanTargets`) nor preserves
the retained value of a cyclic mutable borrow it *creates*
(`Value.CyclicLinks.borrowOrigin`). This module therefore re-establishes the
cross-value half of `Env.WellFormed` for `Ω₁` directly, around the dedicated
path relation `Env.CycledPath`.
-/

namespace BorrowCheck.LLBCA

/-- How a path in the environment after `ReorgEnd-MutableBorrow-Cyclic` relates
    to a path before it. Everything outside the ended borrow stays where it is;
    everything *inside* it is reached through `cycle` instead of `deref`, at the
    very same offset. The relation is therefore `branches`- and
    `borrowTrace`-preserving by construction
    (`PathElems.branches_cycle`, `PathElems.borrowTrace_cycle`), and — on paths
    that carry a read in the written environment — functional
    (`Env.CycledPath.target_eq`). -/
inductive Env.CycledPath (π_b : Path) (source target : Path) : Prop where
  | same :
      target = source →
      Env.CycledPath π_b source target
  | cycled : ∀ {Q : PathElems},
      source = π_b ++ (PathElem.deref :: Q) →
      target = π_b ++ (PathElem.cycle :: Q) →
      Env.CycledPath π_b source target

section CyclicPair

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Alpha : Finset Lifetime} {allowDead : Bool}
  {Ω Ω₁ : Env} {π_b : Path} {P_l : PathElems}
  {vis : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime} {α α'_l : Option Lifetime}
  {τ_p_0 τ_p τ_c τ_f : BC.Value} {τs : List BC.Value} {v v'_c : Value} {Α_c : BC.LftSet}

private theorem Path.self_append_nil (p : Path) :
    p ++ ([] : PathElems) = p := by
  cases p with
  | mk pos projs =>
      show (⟨pos, projs ++ []⟩ : Path) = ⟨pos, projs⟩
      rw [List.append_nil]

/-- A cyclic mutable loan is a leaf: nothing can be read strictly below it. -/
private theorem Read.cyclicMutLoan_nil_cyc
    {P : PathElems} {r : Value}
    (hread : Read (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) P r) :
    P = [] := by
  cases P with
  | nil => rfl
  | cons e P =>
      rw [Read.cons_iff] at hread
      obtain ⟨child, hchild, _⟩ := hread
      cases e with
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | cycle => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild
      | ifThenElse => simp [Value.childAt] at hchild

/-- A cyclic mutable borrow has exactly one child, reached through `cycle`. -/
theorem Read.cyclicMutBorrow_child
    {ℓ' : LoanId} {β : Option Lifetime} {σ_p_0 σ_p σ_c_0 σ_c : BC.Value}
    {w : Value} {e : PathElem} {P : PathElems} {r : Value}
    (hread : Read (.cyclicMutBorrow ℓ' Α' β σ_p_0 σ_p σ_c_0 σ_c w) (e :: P) r) :
    e = PathElem.cycle ∧ Read w P r := by
  rw [Read.cons_iff] at hread
  obtain ⟨child, hchild, hinner⟩ := hread
  cases e with
  | var => simp [Value.childAt] at hchild
  | deref => simp [Value.childAt] at hchild
  | loan => simp [Value.childAt] at hchild
  | bot => simp [Value.childAt] at hchild
  | field i => simp [Value.childAt] at hchild
  | ifThenElse => simp [Value.childAt] at hchild
  | cycle =>
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      exact ⟨rfl, hinner⟩

/-- Nothing can be read under the `deref` child of `π_b` in `Ω₁`: the value
    written there is a cyclic mutable borrow, and a cyclic mutable borrow is
    entered through `cycle`, never through `deref`. -/
private theorem Env.cyclicPair_no_deref_read
    (hwrite : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁)
    {Q : PathElems} {r : Value}
    (hread : EnvRead Ω₁ (π_b ++ (PathElem.deref :: Q)) r) :
    False := by
  have hinner :
      Read (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c)
        (PathElem.deref :: Q) r :=
    (EnvWrite.read_append hwrite).mp hread
  exact absurd (Read.cyclicMutBorrow_child hinner).1 (by simp)

/-- On paths that carry a read in `Ω₁`, `Env.CycledPath` is functional. -/
theorem Env.CycledPath.target_eq
    (hwrite : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁)
    {π₀ π π' : Path} {r r' : Value}
    (hread : EnvRead Ω₁ π r) (hread' : EnvRead Ω₁ π' r')
    (hrel : Env.CycledPath π_b π₀ π)
    (hrel' : Env.CycledPath π_b π₀ π') :
    π' = π := by
  cases hrel with
  | same hsame =>
      cases hrel' with
      | same hsame' => exact hsame'.trans hsame.symm
      | cycled hsource _ =>
          rw [hsame, hsource] at hread
          exact (Env.cyclicPair_no_deref_read hwrite hread).elim
  | @cycled Q hsource htarget =>
      cases hrel' with
      | same hsame' =>
          rw [hsame', hsource] at hread'
          exact (Env.cyclicPair_no_deref_read hwrite hread').elim
      | @cycled R hsource' htarget' =>
          subst π
          subst π'
          have hp := congrArg Path.projs (hsource'.symm.trans hsource)
          have hp' := List.append_cancel_left (as := π_b.projs) hp
          have hQR : R = Q := (List.cons.inj hp').2
          subst hQR
          rfl

/-- Classification of a read in the environment `Ω₁` produced by
    `ReorgEnd-MutableBorrow-Cyclic`. Apart from the two freshly written values
    — the cyclic mutable borrow at `π_b` and the cyclic mutable loan at
    `π_b ++ (.cycle :: P_l)` — every read is either literally a read of `Ω`, at
    a `Env.CycledPath`-related path, or a read of a strict *ancestor* of one of
    the two rewritten positions, which the `Write.…_ancestor` inversions pin
    down constructor by constructor. -/
private theorem Env.cyclicPair_read_cases
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hwriteInner : Write v P_l (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) v'_c)
    (hwrite : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁)
    {π : Path} {r : Value}
    (hread : EnvRead Ω₁ π r) :
    (π = π_b ∧ r = .cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) ∨
    (π = π_b ++ (PathElem.cycle :: P_l) ∧
      r = .cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) ∨
    (∃ π₀, EnvRead Ω π₀ r ∧ Env.CycledPath π_b π₀ π) ∨
    (∃ (π₀ : Path) (old new : Value) (S : PathElems),
      EnvRead Ω π₀ old ∧ S ≠ [] ∧ Write old S new r ∧
      Env.CycledPath π_b π₀ π) := by
  rcases hwrite.read_cases hread with
    ⟨_, hsource⟩ |
    ⟨S, hπ, hnew⟩ |
    ⟨S, _, hS, old, hold, hwriteOld⟩
  · exact Or.inr (Or.inr (Or.inl ⟨π, hsource, .same rfl⟩))
  · cases S with
    | nil =>
        refine Or.inl ⟨?_, ?_⟩
        · rw [hπ, Path.self_append_nil]
        · exact (Read.det hnew (.base rfl rfl)).symm ▸ rfl
    | cons e Q =>
        obtain ⟨he, hinner⟩ := Read.cyclicMutBorrow_child hnew
        subst he
        rcases hwriteInner.read_cases hinner with
          ⟨_, hsourceV⟩ |
          ⟨S', hQ, hnew'⟩ |
          ⟨S', hP, hS', old, hold, hwriteOld⟩
        · exact Or.inr (Or.inr (Or.inl
            ⟨π_b ++ (PathElem.deref :: Q),
              hborrow.append (.derefMutBorrow rfl rfl hsourceV),
              .cycled rfl hπ⟩))
        · have hnil : S' = [] := Read.cyclicMutLoan_nil_cyc hnew'
          subst hnil
          refine Or.inr (Or.inl ⟨?_, Read.det hnew' (.base rfl rfl)⟩)
          rw [hπ, hQ]
          simp
        · exact Or.inr (Or.inr (Or.inr
            ⟨π_b ++ (PathElem.deref :: Q), old, _, S',
              hborrow.append (.derefMutBorrow rfl rfl hold),
              hS', hwriteOld, .cycled rfl hπ⟩))
  · exact Or.inr (Or.inr (Or.inr
      ⟨π, old, _, S, hold, hS, hwriteOld, .same rfl⟩))

/-! ### Origin transports: every read of `Ω₁` comes from a read of `Ω` -/

/-- A mutable loan of `Ω₁` is a mutable loan of `Ω`, unchanged, at a
    `Env.CycledPath`-related path. -/
theorem Env.cyclicPair_mutLoanOrigin
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hwriteInner : Write v P_l (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) v'_c)
    (hwrite : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁)
    {π : Path} {vis' : Bool} {ℓ' : LoanId} {β₀ β : Lifetime}
    {σ_f : BC.Value} {σs : List BC.Value}
    (hread : EnvRead Ω₁ π (.mutLoan vis' ℓ' β₀ β σ_f σs)) :
    ∃ π₀, EnvRead Ω π₀ (.mutLoan vis' ℓ' β₀ β σ_f σs) ∧
      Env.CycledPath π_b π₀ π := by
  rcases Env.cyclicPair_read_cases hborrow hwriteInner hwrite hread with
    ⟨_, hval⟩ | ⟨_, hval⟩ | ⟨π₀, hsource, hrel⟩ |
    ⟨_, _, _, S, _, hS, hwriteOld, _⟩
  · exact absurd hval (by simp)
  · exact absurd hval (by simp)
  · exact ⟨π₀, hsource, hrel⟩
  · exact (hwriteOld.mutLoan_not_ancestor hS).elim

private theorem Write.leaf_not_ancestor {source target new : Value} {P : PathElems}
    (hn : P ≠ []) (hleaf : ∀ e, target.childAt e = none)
    (hw : Write source P new target) : False := by
  cases hw with
  | ifThenElse hs hp ht hi =>
      subst target
      have h := hleaf .ifThenElse
      cases h
  | base hp ht => exact hn hp
  | var hs hp ht hi =>
      subst target
      have h := hleaf .var
      cases h
  | derefBox hs hp ht hi | derefMutBorrow hs hp ht hi =>
      subst target
      have h := hleaf .deref
      cases h
  | cyclicMutBorrow hs hp ht hi =>
      subst target
      have h := hleaf .cycle
      cases h
  | bot hs hp ht hi =>
      subst target
      have h := hleaf .bot
      cases h
  | resLoan hs hp ht hi | cyclicResLoan hs hp ht hi | activatedResLoan hs hp ht hi
  | activatedResBorrow hs hp ht hi | shrLoan hs hp ht hi | virtualMutLoan hs hp ht hi
  | fakeMutLoan hs hp ht hi | ghost hs hp ht hi =>
      subst target
      have h := hleaf .loan
      cases h
  | @fieldTuple source new target inner inner' vs i P Q hs hg hp ht hi =>
      subst target
      have h := hleaf (.field i)
      have hbound := (List.getElem?_eq_some_iff.mp hg).1
      simp only [Value.childAt, List.getElem?_set_self hbound, reduceCtorEq] at h
  | @fieldAdt source new target inner inner' T n cons αs ts vs ηs i P Q hs hg hp ht hi =>
      subst target
      have h := hleaf (.field i)
      have hbound := (List.getElem?_eq_some_iff.mp hg).1
      simp only [Value.childAt, List.getElem?_set_self hbound, reduceCtorEq] at h

theorem Env.cyclicPair_reservedShellOrigin {s : ReservedShell} {current : Value}
    (hb : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hwi : Write v P_l (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) v'_c)
    (hw : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁)
    {π : Path} (hr : EnvRead Ω₁ π (s.wrap current)) :
    ∃ π₀ c₀, EnvRead Ω π₀ (s.wrap c₀) ∧ Env.CycledPath π_b π₀ π := by
  rcases Env.cyclicPair_read_cases hb hwi hw hr with
    ⟨_, he⟩ | ⟨_, he⟩ | ⟨π₀, hr₀, hp⟩ | ⟨π₀, old, new, P, hr₀, hn, hw₀, hp⟩
  · cases s with
    | loan | cyclicLoan | activatedLoan | activatedBorrow => cases he
  · cases s with
    | loan | cyclicLoan | activatedLoan | activatedBorrow => cases he
  · exact ⟨π₀, current, hr₀, hp⟩
  · obtain ⟨c₀, he⟩ := hw₀.reservedShell_ancestor hn
    rw [he] at hr₀
    exact ⟨π₀, c₀, hr₀, hp⟩

theorem Env.cyclicPair_reservedLeafOrigin {r : Value}
    (hb : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hwi : Write v P_l (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) v'_c)
    (hw : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁)
    (hmb : r ≠ .cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c)
    (hml : r ≠ .cyclicMutLoan vis ℓ Α_c α'_l τ_f τs)
    (hleaf : ∀ e, r.childAt e = none)
    {π : Path} (hr : EnvRead Ω₁ π r) :
    ∃ π₀, EnvRead Ω π₀ r ∧ Env.CycledPath π_b π₀ π := by
  rcases Env.cyclicPair_read_cases hb hwi hw hr with
    ⟨_, he⟩ | ⟨_, he⟩ | ⟨π₀, hr₀, hp⟩ | ⟨π₀, old, new, P, hr₀, hn, hw₀, hp⟩
  · exact (hmb he).elim
  · exact (hml he).elim
  · exact ⟨π₀, hr₀, hp⟩
  · exact (hw₀.leaf_not_ancestor hn hleaf).elim

private theorem Env.cyclicPair_symbolicOrigin
    (hb : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hwi : Write v P_l (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) v'_c)
    (hw : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁)
    {π : Path} {s : SymbolId} {transparent : Bool} {lv : Literal}
    (hr : EnvRead Ω₁ π (.lit (some (s, transparent)) lv)) :
    ∃ π₀, EnvRead Ω π₀ (.lit (some (s, transparent)) lv) := by
  have leaf (e : PathElem) :
      (Value.lit (some (s, transparent)) lv).childAt e = none := by
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  obtain ⟨π₀, hs, hp⟩ := Env.cyclicPair_reservedLeafOrigin hb hwi hw
    (by simp) (by simp) leaf hr
  exact ⟨π₀, hs⟩

private theorem Env.cyclicPair_conditionalOrigin
    (hb : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hwi : Write v P_l (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) v'_c)
    (hw : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁)
    {π : Path} {s : SymbolId} {b : Bool} {child : Value} {other₀ other : BC.Value}
    (hr : EnvRead Ω₁ π (.ifThenElse s b child other₀ other)) :
    ∃ π₀ old, EnvRead Ω π₀ (.ifThenElse s b old other₀ other) := by
  rcases Env.cyclicPair_read_cases hb hwi hw hr with
    ⟨_, he⟩ | ⟨_, he⟩ | ⟨π₀, hs, hp⟩ | ⟨π₀, old, new, P, hs, hn, hw₀, hp⟩
  · cases he
  · cases he
  · exact ⟨π₀, child, hs⟩
  · cases hw₀ with
    | base hP ht => exact (hn hP).elim
    | ifThenElse hsource hP ht hi =>
        cases ht
        subst old
        exact ⟨π₀, _, hs⟩
    | var hv hP ht | derefBox hv hP ht | derefMutBorrow hv hP ht
    | cyclicMutBorrow hv hP ht
    | virtualMutLoan hv hP ht | fakeMutLoan hv hP ht | shrLoan hv hP ht | bot hv hP ht
    | resLoan hv hP ht | cyclicResLoan hv hP ht | activatedResLoan hv hP ht
    | activatedResBorrow hv hP ht | fieldTuple hv hg hP ht | fieldAdt hv hg hP ht
    | ghost hv hP ht =>
        cases ht

/-- A shared borrow of `Ω₁` is a shared borrow of `Ω`, unchanged. -/
private theorem Env.cyclicPair_shrBorrowOrigin
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hwriteInner : Write v P_l (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) v'_c)
    (hwrite : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁)
    {π : Path} {ℓ' : LoanId} {β₀ : Lifetime}
    {σ₀ : BC.Value} {β : Option Lifetime} {σ : BC.Value}
    (hread : EnvRead Ω₁ π (.shrBorrow ℓ' β₀ σ₀ β σ)) :
    ∃ π₀, EnvRead Ω π₀ (.shrBorrow ℓ' β₀ σ₀ β σ) ∧
      Env.CycledPath π_b π₀ π := by
  rcases Env.cyclicPair_read_cases hborrow hwriteInner hwrite hread with
    ⟨_, hval⟩ | ⟨_, hval⟩ | ⟨π₀, hsource, hrel⟩ |
    ⟨_, _, _, S, _, hS, hwriteOld, _⟩
  · exact absurd hval (by simp)
  · exact absurd hval (by simp)
  · exact ⟨π₀, hsource, hrel⟩
  · exact (hwriteOld.shrBorrow_not_ancestor hS).elim

/-- A cyclic mutable loan of `Ω₁` is either the freshly created one, at
    `π_b ++ (.cycle :: P_l)`, or a cyclic mutable loan of `Ω`. -/
theorem Env.cyclicPair_cyclicMutLoanOrigin
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hwriteInner : Write v P_l (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) v'_c)
    (hwrite : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁)
    {π : Path} {vis' : Bool} {ℓ' : LoanId} {β : Option Lifetime}
    {σ_f : BC.Value} {σs : List BC.Value}
    (hread : EnvRead Ω₁ π (.cyclicMutLoan vis' ℓ' Α' β σ_f σs)) :
    (π = π_b ++ (PathElem.cycle :: P_l) ∧
      Value.cyclicMutLoan vis' ℓ' Α' β σ_f σs =
        Value.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) ∨
    ∃ π₀, EnvRead Ω π₀ (.cyclicMutLoan vis' ℓ' Α' β σ_f σs) ∧
      Env.CycledPath π_b π₀ π := by
  rcases Env.cyclicPair_read_cases hborrow hwriteInner hwrite hread with
    ⟨_, hval⟩ | ⟨hπ, hval⟩ | ⟨π₀, hsource, hrel⟩ |
    ⟨_, _, _, S, _, hS, hwriteOld, _⟩
  · exact absurd hval (by simp)
  · exact Or.inl ⟨hπ, hval⟩
  · exact Or.inr ⟨π₀, hsource, hrel⟩
  · exact (hwriteOld.cyclicMutLoan_not_ancestor hS).elim

/-- A mutable borrow of `Ω₁` comes from a mutable borrow of `Ω` with the same
    identifier, lifetimes and promise type; only the borrowed value may have
    changed, since the write may have landed strictly inside it. -/
theorem Env.cyclicPair_mutBorrowOrigin
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hwriteInner : Write v P_l (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) v'_c)
    (hwrite : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁)
    {π : Path} {ℓ' : LoanId} {β₀ : Lifetime} {β : Option Lifetime}
    {σ_p_0 σ_p : BC.Value} {current : Value}
    (hread : EnvRead Ω₁ π (.mutBorrow ℓ' β₀ β σ_p_0 σ_p current)) :
    ∃ π₀ w, EnvRead Ω π₀ (.mutBorrow ℓ' β₀ β σ_p_0 σ_p w) ∧
      Env.CycledPath π_b π₀ π := by
  rcases Env.cyclicPair_read_cases hborrow hwriteInner hwrite hread with
    ⟨_, hval⟩ | ⟨_, hval⟩ | ⟨π₀, hsource, hrel⟩ |
    ⟨π₀, old, _, S, hold, hS, hwriteOld, hrel⟩
  · exact absurd hval (by simp)
  · exact absurd hval (by simp)
  · exact ⟨π₀, current, hsource, hrel⟩
  · obtain ⟨w, holdEq⟩ := hwriteOld.mutBorrow_ancestor hS
    subst old
    exact ⟨π₀, w, hold, hrel⟩

/-- A shared loan of `Ω₁` comes from a shared loan of `Ω` with the same
    identifier and lifetime. -/
theorem Env.cyclicPair_shrLoanOrigin
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hwriteInner : Write v P_l (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) v'_c)
    (hwrite : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁)
    {π : Path} {vis' : Bool} {ℓ' : LoanId}
    {β : Option Lifetime} {inner : Value}
    (hread : EnvRead Ω₁ π (.shrLoan vis' ℓ' β inner)) :
    ∃ π₀ w, EnvRead Ω π₀ (.shrLoan vis' ℓ' β w) ∧
      Env.CycledPath π_b π₀ π := by
  rcases Env.cyclicPair_read_cases hborrow hwriteInner hwrite hread with
    ⟨_, hval⟩ | ⟨_, hval⟩ | ⟨π₀, hsource, hrel⟩ |
    ⟨π₀, old, _, S, hold, hS, hwriteOld, hrel⟩
  · exact absurd hval (by simp)
  · exact absurd hval (by simp)
  · exact ⟨π₀, inner, hsource, hrel⟩
  · obtain ⟨w, holdEq⟩ := hwriteOld.shrLoan_ancestor hS
    subst old
    exact ⟨π₀, w, hold, hrel⟩

/-- A cyclic mutable borrow of `Ω₁` is either the freshly created one, at
    `π_b`, or comes from a cyclic mutable borrow of `Ω` with the same
    identifier and stored types. -/
theorem Env.cyclicPair_cyclicMutBorrowOrigin
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hwriteInner : Write v P_l (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) v'_c)
    (hwrite : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁)
    {π : Path} {ℓ' : LoanId} {β : Option Lifetime}
    {σ_p_0 σ_p σ_c_0 σ_c : BC.Value} {w_c : Value}
    (hread : EnvRead Ω₁ π (.cyclicMutBorrow ℓ' Α' β σ_p_0 σ_p σ_c_0 σ_c w_c)) :
    (π = π_b ∧
      Value.cyclicMutBorrow ℓ' Α' β σ_p_0 σ_p σ_c_0 σ_c w_c =
        Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) ∨
    ∃ π₀ w, EnvRead Ω π₀ (.cyclicMutBorrow ℓ' Α' β σ_p_0 σ_p σ_c_0 σ_c w) ∧
      Env.CycledPath π_b π₀ π := by
  rcases Env.cyclicPair_read_cases hborrow hwriteInner hwrite hread with
    ⟨hπ, hval⟩ | ⟨_, hval⟩ | ⟨π₀, hsource, hrel⟩ |
    ⟨π₀, old, _, S, hold, hS, hwriteOld, hrel⟩
  · exact Or.inl ⟨hπ, hval⟩
  · exact absurd hval (by simp)
  · exact Or.inr ⟨π₀, w_c, hsource, hrel⟩
  · obtain ⟨R, w, hSeq, holdEq, _⟩ := hwriteOld.cyclicMutBorrow_ancestor hS
    subst old
    exact Or.inr ⟨π₀, w, hold, hrel⟩

/-! ### Target transports: every read of `Ω` survives into `Ω₁` -/

/-- A mutable loan is a leaf: nothing can be read strictly below it. -/
private theorem Read.mutLoan_nil_cyc
    {β₀ β : Lifetime} {σ_f : BC.Value} {σs : List BC.Value}
    {P : PathElems} {r : Value}
    (hread : Read (.mutLoan vis ℓ β₀ β σ_f σs) P r) :
    P = [] := by
  cases P with
  | nil => rfl
  | cons e P =>
      rw [Read.cons_iff] at hread
      obtain ⟨child, hchild, _⟩ := hread
      cases e with
      | var => simp [Value.childAt] at hchild
      | deref => simp [Value.childAt] at hchild
      | loan => simp [Value.childAt] at hchild
      | bot => simp [Value.childAt] at hchild
      | cycle => simp [Value.childAt] at hchild
      | field i => simp [Value.childAt] at hchild
      | ifThenElse => simp [Value.childAt] at hchild

/-- Transport of a read *strictly inside* the ended borrow. Away from the
    rewritten leaf the value is untouched; on a strict ancestor of the leaf it
    is rewritten by the very same inner write, which is what carries the
    `EndWriteData` side conditions down. -/
private theorem Env.cyclicPair_inside_target
    (hreadInner : Read v P_l (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hwriteInner : Write v P_l (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) v'_c)
    (hwrite : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁)
    {Q : PathElems} {r : Value}
    (hreadQ : Read v Q r)
    (hne : Q ≠ P_l) :
    EnvRead Ω₁ (π_b ++ (PathElem.cycle :: Q)) r ∨
    ∃ out S, EnvRead Ω₁ (π_b ++ (PathElem.cycle :: Q)) out ∧ S ≠ [] ∧
      Read r S (.mutLoan vis ℓ α₀ α_l τ_f τs) ∧
      Write r S (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) out := by
  rcases Classical.em (P_l <+: Q) with ⟨S, hSeq⟩ | hnp
  · subst Q
    obtain ⟨mid, hhead, htail⟩ := hreadQ.split
    have hmid := Read.det hhead hreadInner
    subst mid
    have hSnil : S = [] := Read.mutLoan_nil_cyc htail
    subst S
    exact absurd (by simp) hne
  · rcases Classical.em (Q <+: P_l) with ⟨S, hSeq⟩ | hnq
    · subst P_l
      have hS : S ≠ [] := by
        rintro rfl
        exact hne (by simp)
      obtain ⟨mid, mid', hheadRead, hinnerWrite, houterWrite⟩ :=
        Write.split hwriteInner
      have hmid := Read.det hheadRead hreadQ
      subst mid
      obtain ⟨x, hheadRead', htailRead⟩ := hreadInner.split
      have hx := Read.det hheadRead' hreadQ
      subst x
      refine Or.inr ⟨mid', S, ?_, hS, htailRead, hinnerWrite⟩
      exact hwrite.read_written.append
        (.cyclicMutBorrow rfl rfl (Write.readback houterWrite))
    · refine Or.inl (hwrite.read_written.append
        (.cyclicMutBorrow rfl rfl ?_))
      exact (Write.read_disjoint_value hwriteInner ⟨hnp, hnq⟩).mpr hreadQ

private theorem EnvWrite.target_outside_cases {Ω Ω' : Env} {p q : Path} {old new r : Value}
    (hr : EnvRead Ω p old) (hw : EnvWrite Ω p new Ω')
    (hq : EnvRead Ω q r) (hn : ¬ Path.IsPrefix p q) :
    EnvRead Ω' q r ∨ ∃ out S, EnvRead Ω' q out ∧ S ≠ [] ∧
      Read r S old ∧ Write r S new out := by
  by_cases hp : Path.IsPrefix q p
  · obtain ⟨S, hS⟩ := hp.2
    have hne : S ≠ [] := by
      rintro rfl
      simp only [List.append_nil] at hS
      exact hn ⟨hp.1.symm, hS ▸ List.prefix_rfl⟩
    have he : p = ⟨q.pos, q.projs ++ S⟩ := by
      have hpos := hp.1.symm
      cases p
      simp_all
    subst p
    have hqeq : (⟨q.pos, q.projs⟩ : Path) = q := by cases q; rfl
    obtain ⟨r₀, out, hr₀, hwS, hw₀⟩ := EnvWrite.split hw
    rw [hqeq] at hr₀ hw₀
    have he := hr₀.det hq
    subst r₀
    obtain ⟨mid, hm, hi⟩ := hr.split
    rw [hqeq] at hm
    have he := hm.det hq
    subst mid
    exact .inr ⟨out, S, hw₀.read_written, hne, hi, hwS⟩
  · exact .inl ((hw.read_disjoint ⟨hn, hp⟩).mpr hq)

private theorem Env.cyclicPair_target_cases
    (hb : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hri : Read v P_l (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hwi : Write v P_l (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) v'_c)
    (hw : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁)
    {π : Path} {r : Value} (hr : EnvRead Ω π r)
    (hn_b : r ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p v)
    (hn_l : r ≠ .mutLoan vis ℓ α₀ α_l τ_f τs) :
    ∃ π' out, EnvRead Ω₁ π' out ∧ Env.CycledPath π_b π π' ∧
      (out = r ∨
       (∃ S, S ≠ [] ∧ Read r S (.mutLoan vis ℓ α₀ α_l τ_f τs) ∧
         Write r S (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) out) ∨
       (∃ S, S ≠ [] ∧ Read r S (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) ∧
         Write r S (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) out)) := by
  by_cases hp : Path.IsPrefix π_b π
  · have hn : π ≠ π_b := by
      intro he
      subst π
      exact hn_b (hr.det hb)
    obtain ⟨Q, hπ, hQ⟩ := hb.mutBorrow_prefix_inner hr hp hn
    have hne : Q ≠ P_l := by
      rintro rfl
      exact hn_l (hQ.det hri)
    rcases Env.cyclicPair_inside_target hri hwi hw hQ hne with
      hout | ⟨out, S, hout, hn, hread, hwrite⟩
    · exact ⟨_, r, hout, .cycled hπ rfl, .inl rfl⟩
    · exact ⟨_, out, hout, .cycled hπ rfl, .inr (.inl ⟨S, hn, hread, hwrite⟩)⟩
  · rcases hw.target_outside_cases hb hr hp with
      hout | ⟨out, S, hout, hn, hread, hwrite⟩
    · exact ⟨π, r, hout, .same rfl, .inl rfl⟩
    · exact ⟨π, out, hout, .same rfl, .inr (.inr ⟨S, hn, hread, hwrite⟩)⟩

private theorem Read.leaf_nil {v out : Value} {P : PathElems}
    (hr : Read v P out) (hleaf : ∀ e, v.childAt e = none) : P = [] := by
  cases P with
  | nil => rfl
  | cons e P =>
      obtain ⟨c, hc, hi⟩ := Read.cons_iff.mp hr
      rw [hleaf e] at hc
      cases hc

private theorem Env.cyclicPair_reservedLeafTarget
    (hb : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hri : Read v P_l (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hwi : Write v P_l (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) v'_c)
    (hw : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁)
    {π : Path} {r : Value} (hr : EnvRead Ω π r)
    (hn_b : r ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p v)
    (hn_l : r ≠ .mutLoan vis ℓ α₀ α_l τ_f τs)
    (hleaf : ∀ e, r.childAt e = none) :
    ∃ π', EnvRead Ω₁ π' r := by
  obtain ⟨π', out, hout, hp, he | ⟨S, hn, hr, hw⟩ | ⟨S, hn, hr, hw⟩⟩ :=
    Env.cyclicPair_target_cases hb hri hwi hw hr hn_b hn_l
  · subst out
    exact ⟨π', hout⟩
  · exact (hn (hr.leaf_nil hleaf)).elim
  · exact (hn (hr.leaf_nil hleaf)).elim

private theorem Env.cyclicPair_reservedShellTarget {s : ReservedShell} {current : Value}
    (hb : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hri : Read v P_l (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hwi : Write v P_l (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) v'_c)
    (hw : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁)
    {π : Path} (hr : EnvRead Ω π (s.wrap current)) :
    ∃ π' c', EnvRead Ω₁ π' (s.wrap c') := by
  have hn_b : s.wrap current ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p v := by
    cases s with
    | loan | cyclicLoan | activatedLoan | activatedBorrow => simp [ReservedShell.wrap]
  have hn_l : s.wrap current ≠ .mutLoan vis ℓ α₀ α_l τ_f τs := by
    cases s with
    | loan | cyclicLoan | activatedLoan | activatedBorrow => simp [ReservedShell.wrap]
  obtain ⟨π', out, hout, hp, he | ⟨S, hn, hr, hw⟩ | ⟨S, hn, hr, hw⟩⟩ :=
    Env.cyclicPair_target_cases hb hri hwi hw hr hn_b hn_l
  · subst out
    exact ⟨π', current, hout⟩
  · obtain ⟨Q, c', hQ, he, hi⟩ := hw.reservedShell_target hn
    rw [he] at hout
    exact ⟨π', c', hout⟩

  · obtain ⟨Q, c', hQ, he, hi⟩ := hw.reservedShell_target hn
    rw [he] at hout
    exact ⟨π', c', hout⟩

private theorem EndWriteData.reservedCurrent_subtype
    {s : ReservedShell} {current out old new : Value} {P : PathElems}
    (hd : EndWriteData D Δ Γ Alpha old new allowDead)
    (hr : Read (s.wrap current) P old) (hw : Write (s.wrap current) P new out)
    (hn : P ≠ []) (hcw : current.WeakWellFormed D Δ) :
    ∃ c', out = s.wrap c' ∧
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ c'.toBC current.toBC := by
  obtain ⟨Q, c', hP, he, hwrite⟩ := hw.reservedShell_target hn
  subst P
  have hread := hr.after_child (s.childAt_loan current)
  exact ⟨c', he, Value.write_subtype_back hread hwrite hd.newSubtype hcw.annotationsWf⟩

private theorem Write.reservedCurrent_hiddenOf
    {s : ReservedShell} {current out old new : Value} {P : PathElems}
    (hadt : old.hiddenAdt ⊆ new.hiddenAdt) (hret : old.retained ≤ new.retained)
    (hr : Read (s.wrap current) P old) (hw : Write (s.wrap current) P new out)
    (hn : P ≠ []) :
    ∃ c', out = s.wrap c' ∧ current.hiddenOf ≤ c'.hiddenOf := by
  obtain ⟨Q, c', hP, he, hwrite⟩ := hw.reservedShell_target hn
  subst P
  have hread := hr.after_child (s.childAt_loan current)
  exact ⟨c', he, hwrite.hiddenOf_mono hread hadt hret⟩

private theorem Env.cyclicPair_cyclicResLoanTarget
    (hD : D.WellFormed)
    (hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω allowDead)
    (hb : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hri : Read v P_l (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hwi : Write v P_l (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) v'_c)
    (hw : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁)
    (hdi : EndWriteData D Δ Γ Alpha
      (.mutLoan vis ℓ α₀ α_l τ_f τs) (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) allowDead)
    (hdo : EndWriteData D Δ Γ Alpha
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) allowDead)
    {π : Path} {vis' : Bool} {ℓ' : LoanId} {β₀ β : Lifetime}
    {f : BC.Value} {ts : List BC.Value} {current : Value} {Α' : BC.LftSet}
    (hr : EnvRead Ω π (.cyclicResLoan vis' ℓ' Α' β₀ β f ts current)) :
    ∃ π' c', EnvRead Ω₁ π' (.cyclicResLoan vis' ℓ' Α' β₀ β f ts c') ∧
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ c'.toBC current.toBC ∧
      current.hiddenOf ≤ c'.hiddenOf := by
  have hcw : current.WeakWellFormed D Δ :=
    (hr.weak_value fun p hp => (hwf.bindingsWf p hp).weak hD).1
  have hhidInner : (Value.mutLoan vis ℓ α₀ α_l τ_f τs).hiddenAdt ⊆
      (Value.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs).hiddenAdt := by
    simp only [Value.hiddenAdt, subset_refl]
  have hhidOuter : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).hiddenAdt ⊆
      (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c).hiddenAdt := by
    simp only [Value.hiddenAdt]
    exact hwi.hiddenAdt_mono hri hhidInner
  have hretInner : (Value.mutLoan vis ℓ α₀ α_l τ_f τs).retained ≤
      (Value.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs).retained := by
    simp only [Value.retained, le_refl]
  have hretOuter : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).retained ≤
      (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c).retained := by
    simp only [Value.retained]
    exact hwi.retained_mono hri hretInner
  obtain ⟨π', out, hout, hp, he | ⟨S, hn, hrS, hwS⟩ | ⟨S, hn, hrS, hwS⟩⟩ :=
    Env.cyclicPair_target_cases hb hri hwi hw hr (by simp) (by simp)
  · subst out
    exact ⟨π', current, hout, .refl rfl, le_rfl⟩
  · obtain ⟨c', he, hs⟩ := hdi.reservedCurrent_subtype
      (s := .cyclicLoan vis' ℓ' _ β₀ β f ts) hrS hwS hn hcw
    obtain ⟨c'', he', hh⟩ := Write.reservedCurrent_hiddenOf
      (s := .cyclicLoan vis' ℓ' _ β₀ β f ts) hhidInner hretInner hrS hwS hn
    rw [he] at hout he'
    obtain rfl : c' = c'' := by
      have h := congrArg (fun x => Value.childAt x .loan) he'
      simpa only [ReservedShell.childAt_loan, Option.some.injEq] using h
    exact ⟨π', _, hout, hs, hh⟩
  · obtain ⟨c', he, hs⟩ := hdo.reservedCurrent_subtype
      (s := .cyclicLoan vis' ℓ' _ β₀ β f ts) hrS hwS hn hcw
    obtain ⟨c'', he', hh⟩ := Write.reservedCurrent_hiddenOf
      (s := .cyclicLoan vis' ℓ' _ β₀ β f ts) hhidOuter hretOuter hrS hwS hn
    rw [he] at hout he'
    obtain rfl : c' = c'' := by
      have h := congrArg (fun x => Value.childAt x .loan) he'
      simpa only [ReservedShell.childAt_loan, Option.some.injEq] using h
    exact ⟨π', _, hout, hs, hh⟩

/-- A cyclic mutable loan is a leaf, so nothing sits strictly below it. -/
private theorem EnvRead.cyclicMutLoan_prefix_eq_cyc
    {π_l π : Path} {vis' : Bool} {ℓ' : LoanId} {β : Option Lifetime}
    {σ_f : BC.Value} {σs : List BC.Value} {r : Value}
    (hloan : EnvRead Ω π_l (.cyclicMutLoan vis' ℓ' Α' β σ_f σs))
    (hread : EnvRead Ω π r)
    (hprefix : Path.IsPrefix π_l π) :
    π = π_l ∧ r = .cyclicMutLoan vis' ℓ' Α' β σ_f σs := by
  cases hloan with
  | base hlook hloanValue =>
      cases hread with
      | base hlook' hreadValue =>
          rw [hprefix.1, hlook'] at hlook
          injection hlook
          subst_vars
          obtain ⟨S, hprojs⟩ := hprefix.2
          rw [← hprojs] at hreadValue
          obtain ⟨mid, hhead, htail⟩ := hreadValue.split
          have hmid := Read.det hhead hloanValue
          subst mid
          have hS := Read.cyclicMutLoan_nil_cyc htail
          subst S
          refine ⟨?_, Read.det htail (.base rfl rfl)⟩
          cases π
          cases π_l
          cases hprefix.1
          simpa using hprojs.symm

/-- A mutable loan of `Ω` other than the one being converted survives into
    `Ω₁`, unchanged. -/
theorem Env.cyclicPair_mutLoanTarget
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hreadInner : Read v P_l (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hwriteInner : Write v P_l (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) v'_c)
    (hwrite : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁)
    {π : Path} {vis' : Bool} {ℓ' : LoanId} {β₀ β : Lifetime}
    {σ_f : BC.Value} {σs : List BC.Value}
    (hread : EnvRead Ω π (.mutLoan vis' ℓ' β₀ β σ_f σs))
    (hne_l : π ≠ π_b ++ (PathElem.deref :: P_l)) :
    ∃ π', EnvRead Ω₁ π' (.mutLoan vis' ℓ' β₀ β σ_f σs) ∧
      Env.CycledPath π_b π π' := by
  by_cases hprefix : Path.IsPrefix π_b π
  · have hne_b : π ≠ π_b := by
      intro heq
      subst π
      exact absurd (EnvRead.det hborrow hread) (by simp)
    obtain ⟨Q, hπ, hreadQ⟩ :=
      hborrow.mutBorrow_prefix_inner hread hprefix hne_b
    have hQ : Q ≠ P_l := by
      rintro rfl
      exact hne_l hπ
    rcases Env.cyclicPair_inside_target hreadInner hwriteInner hwrite
        hreadQ hQ with
      h | ⟨_, S, _, hS, hreadS, _⟩
    · exact ⟨_, h, .cycled hπ rfl⟩
    · exact absurd (Read.mutLoan_nil_cyc hreadS) hS
  · by_cases hanc : Path.IsPrefix π π_b
    · exact absurd (EnvRead.mutLoan_prefix_eq hread hborrow hanc).2 (by simp)
    · exact ⟨π, (EnvWrite.read_disjoint hwrite ⟨hprefix, hanc⟩).mpr hread,
        .same rfl⟩

/-- A cyclic mutable loan of `Ω` survives into `Ω₁`, unchanged. -/
theorem Env.cyclicPair_cyclicMutLoanTarget
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hreadInner : Read v P_l (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hwriteInner : Write v P_l (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) v'_c)
    (hwrite : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁)
    {π : Path} {vis' : Bool} {ℓ' : LoanId} {β : Option Lifetime}
    {σ_f : BC.Value} {σs : List BC.Value}
    (hread : EnvRead Ω π (.cyclicMutLoan vis' ℓ' Α' β σ_f σs)) :
    ∃ π', EnvRead Ω₁ π' (.cyclicMutLoan vis' ℓ' Α' β σ_f σs) ∧
      Env.CycledPath π_b π π' := by
  by_cases hprefix : Path.IsPrefix π_b π
  · have hne_b : π ≠ π_b := by
      intro heq
      subst π
      exact absurd (EnvRead.det hborrow hread) (by simp)
    obtain ⟨Q, hπ, hreadQ⟩ :=
      hborrow.mutBorrow_prefix_inner hread hprefix hne_b
    have hQ : Q ≠ P_l := by
      rintro rfl
      exact absurd (Read.det hreadQ hreadInner) (by simp)
    rcases Env.cyclicPair_inside_target hreadInner hwriteInner hwrite
        hreadQ hQ with
      h | ⟨_, S, _, hS, hreadS, _⟩
    · exact ⟨_, h, .cycled hπ rfl⟩
    · exact absurd (Read.cyclicMutLoan_nil_cyc hreadS) hS
  · by_cases hanc : Path.IsPrefix π π_b
    · exact absurd
        (EnvRead.cyclicMutLoan_prefix_eq_cyc hread hborrow hanc).2 (by simp)
    · exact ⟨π, (EnvWrite.read_disjoint hwrite ⟨hprefix, hanc⟩).mpr hread,
        .same rfl⟩

/-- A mutable borrow of `Ω` other than the one being ended survives into `Ω₁`
    with its identifier, lifetimes and promise type fixed. -/
theorem Env.cyclicPair_mutBorrowTarget
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hreadInner : Read v P_l (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hwriteInner : Write v P_l (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) v'_c)
    (hwrite : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁)
    {π : Path} {ℓ' : LoanId} {β₀ : Lifetime} {β : Option Lifetime}
    {σ_p_0 σ_p : BC.Value} {current : Value}
    (hread : EnvRead Ω π (.mutBorrow ℓ' β₀ β σ_p_0 σ_p current))
    (hne_b : π ≠ π_b) :
    ∃ π' w, EnvRead Ω₁ π' (.mutBorrow ℓ' β₀ β σ_p_0 σ_p w) ∧
      Env.CycledPath π_b π π' := by
  by_cases hprefix : Path.IsPrefix π_b π
  · obtain ⟨Q, hπ, hreadQ⟩ :=
      hborrow.mutBorrow_prefix_inner hread hprefix hne_b
    have hQ : Q ≠ P_l := by
      rintro rfl
      exact absurd (Read.det hreadQ hreadInner) (by simp)
    rcases Env.cyclicPair_inside_target hreadInner hwriteInner hwrite
        hreadQ hQ with
      h | ⟨out, S, hout, hS, _, hwriteS⟩
    · exact ⟨_, current, h, .cycled hπ rfl⟩
    · obtain ⟨w, houtEq⟩ := hwriteS.mutBorrow_target hS
      subst out
      exact ⟨_, w, hout, .cycled hπ rfl⟩
  · obtain ⟨w, hout⟩ := hwrite.mutBorrowTarget_outside hread hprefix
    exact ⟨π, w, hout, .same rfl⟩

/-- A cyclic mutable borrow of `Ω` survives into `Ω₁` with its identifier and
    stored types fixed. Its *retained* value need not be fixed — `cycle` is an
    ordinary path step, so the inner write may land strictly inside it — but its
    BC image still subtypes the old one, which is exactly what the `HasType`
    payload of `Env.WellFormed.{cmlToCmb,cmbToCml}` needs. -/
private theorem Env.cyclicPair_cyclicMutBorrowTarget
    (hD : D.WellFormed)
    (hbindingsWf :
      ∀ x ∈ Ω.bindings, x.2.WellFormed D Δ (Γ.killSet Alpha) ∅ allowDead)
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hreadInner : Read v P_l (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hwriteInner : Write v P_l (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) v'_c)
    (hwrite : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁)
    (hdataInner : EndWriteData D Δ Γ Alpha
      (.mutLoan vis ℓ α₀ α_l τ_f τs)
      (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) allowDead)
    (hdataOuter : EndWriteData D Δ Γ Alpha
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p v)
      (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) allowDead)
    {π : Path} {ℓ' : LoanId} {β : Option Lifetime}
    {σ_p_0 σ_p σ_c_0 σ_c : BC.Value} {w_c : Value} {Α' : BC.LftSet}
    (hread : EnvRead Ω π (.cyclicMutBorrow ℓ' Α' β σ_p_0 σ_p σ_c_0 σ_c w_c))
    (hne_b : π ≠ π_b) :
    ∃ π' w, EnvRead Ω₁ π' (.cyclicMutBorrow ℓ' Α' β σ_p_0 σ_p σ_c_0 σ_c w) ∧
      BC.Subtype D Δ.toBC (Γ.killSet Alpha) ∅ w.toBC w_c.toBC ∧
      Env.CycledPath π_b π π' ∧ w_c.hiddenOf ≤ w.hiddenOf := by
  have hhidInner : (Value.mutLoan vis ℓ α₀ α_l τ_f τs).hiddenAdt ⊆
      (Value.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs).hiddenAdt := by
    simp only [Value.hiddenAdt, subset_refl]
  have hretInner : (Value.mutLoan vis ℓ α₀ α_l τ_f τs).retained ≤
      (Value.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs).retained := by
    simp only [Value.retained, le_refl]
  by_cases hprefix : Path.IsPrefix π_b π
  · obtain ⟨Q, hπ, hreadQ⟩ :=
      hborrow.mutBorrow_prefix_inner hread hprefix hne_b
    have hQ : Q ≠ P_l := by
      rintro rfl
      exact absurd (Read.det hreadQ hreadInner) (by simp)
    rcases Env.cyclicPair_inside_target hreadInner hwriteInner hwrite
        hreadQ hQ with
      h | ⟨out, S, hout, hS, hreadS, hwriteS⟩
    · exact ⟨_, w_c, h, .refl rfl, .cycled hπ rfl, le_rfl⟩
    · obtain ⟨R, w, hSeq, houtEq, hinnerWrite⟩ :=
        hwriteS.cyclicMutBorrow_target hS
      subst hSeq
      subst out
      have hinnerRead : Read w_c R (.mutLoan vis ℓ α₀ α_l τ_f τs) :=
        (Read.cyclicMutBorrow_child hreadS).2
      exact ⟨_, w, hout,
        Value.write_subtype_back hinnerRead hinnerWrite hdataInner.newSubtype
          (hread.weak_value fun p hp => (hbindingsWf p hp).weak hD).2.2.1.annotationsWf,
        .cycled hπ rfl, hinnerWrite.hiddenOf_mono hinnerRead hhidInner hretInner⟩
  · obtain ⟨w, hout, hsub⟩ :=
      hwrite.cyclicMutBorrowTarget_subtype hD hbindingsWf hborrow
        hdataOuter.newSubtype hread hprefix
    have hhidOuter : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).hiddenAdt ⊆
        (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c).hiddenAdt := by
      simp only [Value.hiddenAdt]
      exact hwriteInner.hiddenAdt_mono hreadInner hhidInner
    have hretOuter : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).retained ≤
        (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c).retained := by
      simp only [Value.retained]
      exact hwriteInner.retained_mono hreadInner hretInner
    obtain ⟨w', hout', hh⟩ :=
      hwrite.read_hiddenOf_mono hborrow hhidOuter hretOuter hread hprefix
    have he := EnvRead.det hout' hout
    subst he
    exact ⟨π, w, hout, hsub, .same rfl, by simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hh⟩

/-- The typing transport of the retained value of a cyclic mutable borrow other than the
    created one: unchanged, or the loan `ML → CML` written below it
    (`HasType.cmlCreate_write_back`), or the ended borrow `MB → CMB` written below it. -/
private theorem Env.cyclicPair_cyclicMutBorrowTarget_hasType
    (hD : D.WellFormed)
    (hbindingsWf :
      ∀ x ∈ Ω.bindings, x.2.WellFormed D Δ (Γ.killSet Alpha) ∅ allowDead)
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hreadInner : Read v P_l (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hwriteInner : Write v P_l (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) v'_c)
    (hwrite : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁)
    (hdataOuter : EndWriteData D Δ Γ Alpha
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p v)
      (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) allowDead)
    (hα' : α'_l = some α_l ∨ α'_l = none) (hΑ_c : Α_c = ∅)
    (hfixed : BC.LftDead (Γ.killSet Alpha) (some α₀)) (hτc : τ_c = v'_c.toBC)
    (hdist : v.HiddenDistinct)
    {π : Path} {ℓ' : LoanId} {β : Option Lifetime}
    {σ_p_0 σ_p σ_c_0 σ_c : BC.Value} {w_c : Value} {Α' : BC.LftSet}
    (hread : EnvRead Ω π (.cyclicMutBorrow ℓ' Α' β σ_p_0 σ_p σ_c_0 σ_c w_c))
    (hne_b : π ≠ π_b) :
    ∃ π' w, EnvRead Ω₁ π' (.cyclicMutBorrow ℓ' Α' β σ_p_0 σ_p σ_c_0 σ_c w) ∧
      Env.CycledPath π_b π π' ∧
      ∀ {τ : BC.Value}, HasType D Δ (Γ.killSet Alpha) ∅ w_c τ →
        HasType D Δ (Γ.killSet Alpha) ∅ w τ := by
  subst hΑ_c hτc
  have hwc : w_c.WeakWellFormed D Δ :=
    (hread.weak_value fun p hp => (hbindingsWf p hp).weak hD).2.2.1
  have hdeadα : BC.LftDead (Γ.killSet Alpha) α :=
    hfixed.leDead (Env.wellFormed_read_at hbindingsWf hborrow hD).1
  by_cases hprefix : Path.IsPrefix π_b π
  · obtain ⟨Q, hπ, hreadQ⟩ :=
      hborrow.mutBorrow_prefix_inner hread hprefix hne_b
    have hQ : Q ≠ P_l := by
      rintro rfl
      exact absurd (Read.det hreadQ hreadInner) (by simp)
    rcases Env.cyclicPair_inside_target hreadInner hwriteInner hwrite
        hreadQ hQ with
      h | ⟨out, S, hout, hS, hreadS, hwriteS⟩
    · exact ⟨_, w_c, h, .cycled hπ rfl, fun ht => ht⟩
    · obtain ⟨R, w, hSeq, houtEq, hinnerWrite⟩ :=
        hwriteS.cyclicMutBorrow_target hS
      subst hSeq
      subst out
      have hinnerRead : Read w_c R (.mutLoan vis ℓ α₀ α_l τ_f τs) :=
        (Read.cyclicMutBorrow_child hreadS).2
      exact ⟨_, w, hout, .cycled hπ rfl,
        fun ht => HasType.cmlCreate_write_back hD hα' hwc ht hinnerRead hinnerWrite⟩
  · by_cases hbelow : Path.IsPrefix π π_b
    · obtain ⟨S, hS⟩ := PathElems.isPrefix_exists_append hbelow.2
      have he : π_b = π ++ S := congrArg₂ Path.mk hbelow.1.symm hS
      have hw' := he ▸ hwrite
      obtain ⟨mid, out, hmid, hinner, houter⟩ := hw'.split
      have hm := hmid.det hread
      subst mid
      have hnon : S ≠ [] := by
        rintro rfl
        exact hne_b (by rw [he]; exact (Path.self_append_nil π).symm)
      obtain ⟨R, w, hSeq, houtEq, hinnerWrite⟩ := hinner.cyclicMutBorrow_target hnon
      subst hSeq houtEq
      have hrMB : Read w_c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) := by
        have hb := he ▸ hborrow
        obtain ⟨mid', hmid', hi⟩ := hb.split
        have hm' := hmid'.det hread
        subst mid'
        exact (Read.cyclicMutBorrow_child hi).2
      exact ⟨π, w, houter.read_written, .same rfl,
        fun ht => HasType.cmbCreate_write_back hD hreadInner hwriteInner hα' hdeadα hfixed hwc hdist ht hrMB
          hinnerWrite⟩
    · exact ⟨π, w_c, (hwrite.read_disjoint ⟨hprefix, hbelow⟩).mpr hread, .same rfl,
        fun ht => ht⟩

/-- The typing transport of the retained value of a cyclic reserved loan: unchanged, or the
    loan `ML → CML` written below it (`HasType.cmlCreate_write_back`), or the ended borrow
    `MB → CMB` written below it. -/
private theorem Env.cyclicPair_cyclicResLoanTarget_hasType
    (hD : D.WellFormed)
    (hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω allowDead)
    (hb : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hri : Read v P_l (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hwi : Write v P_l (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) v'_c)
    (hw : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁)
    (hα' : α'_l = some α_l ∨ α'_l = none) (hΑ_c : Α_c = ∅)
    (hfixed : BC.LftDead (Γ.killSet Alpha) (some α₀)) (hτc : τ_c = v'_c.toBC)
    (hdist : v.HiddenDistinct)
    {π : Path} {vis' : Bool} {ℓ' : LoanId} {β₀ β : Lifetime}
    {f : BC.Value} {ts : List BC.Value} {current : Value} {Α' : BC.LftSet}
    (hr : EnvRead Ω π (.cyclicResLoan vis' ℓ' Α' β₀ β f ts current)) :
    ∃ π' c', EnvRead Ω₁ π' (.cyclicResLoan vis' ℓ' Α' β₀ β f ts c') ∧
      ∀ {τ : BC.Value}, HasType D Δ (Γ.killSet Alpha) ∅ current τ →
        HasType D Δ (Γ.killSet Alpha) ∅ c' τ := by
  subst hΑ_c hτc
  have hcw : current.WeakWellFormed D Δ :=
    (hr.weak_value fun p hp => (hwf.bindingsWf p hp).weak hD).1
  have hdeadα : BC.LftDead (Γ.killSet Alpha) α :=
    hfixed.leDead (Env.wellFormed_read_at hwf.bindingsWf hb hD).1
  obtain ⟨π', out, hout, hp, he | ⟨S, hn, hrS, hwS⟩ | ⟨S, hn, hrS, hwS⟩⟩ :=
    Env.cyclicPair_target_cases hb hri hwi hw hr (by simp) (by simp)
  · subst out
    exact ⟨π', current, hout, fun ht => ht⟩
  · obtain ⟨Q, c', hP, he, hwrite⟩ :=
      hwS.reservedShell_target (s := .cyclicLoan vis' ℓ' _ β₀ β f ts) hn
    subst S
    have hread := hrS.after_child (ReservedShell.childAt_loan
      (s := .cyclicLoan vis' ℓ' _ β₀ β f ts) current)
    rw [he] at hout
    exact ⟨π', c', hout, fun ht => HasType.cmlCreate_write_back hD hα' hcw ht hread hwrite⟩
  · obtain ⟨Q, c', hP, he, hwrite⟩ :=
      hwS.reservedShell_target (s := .cyclicLoan vis' ℓ' _ β₀ β f ts) hn
    subst S
    have hread := hrS.after_child (ReservedShell.childAt_loan
      (s := .cyclicLoan vis' ℓ' _ β₀ β f ts) current)
    rw [he] at hout
    exact ⟨π', c', hout,
      fun ht => HasType.cmbCreate_write_back hD hri hwi hα' hdeadα hfixed hcw hdist ht hread hwrite⟩

/-! ### The cross-value fields of `Env.WellFormed` for `Ω₁` -/

/-- The ended mutable borrow is gone from `Ω₁`, so no mutable borrow of `Ω₁`
    pulls back to `π_b`. -/
theorem Env.cyclicPair_origin_ne_borrow
    (hwrite : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁)
    {π π₀ : Path} {ℓ' : LoanId} {β₀ : Lifetime} {β : Option Lifetime}
    {σ_p_0 σ_p : BC.Value} {w : Value}
    (hread : EnvRead Ω₁ π (.mutBorrow ℓ' β₀ β σ_p_0 σ_p w))
    (hrel : Env.CycledPath π_b π₀ π) :
    π₀ ≠ π_b := by
  intro heq
  subst π₀
  have hnew : EnvRead Ω₁ π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) :=
    hwrite.read_written
  have hpath := Env.CycledPath.target_eq hwrite hread hnew hrel (.same rfl)
  rw [← hpath] at hread
  exact absurd (EnvRead.det hread hnew) (by simp)

/-- The converted mutable loan is gone from `Ω₁`, so no mutable loan of `Ω₁`
    pulls back to `π_b ++ (.deref :: P_l)`. -/
theorem Env.cyclicPair_origin_ne_loan
    (hwriteInner : Write v P_l (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) v'_c)
    (hwrite : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁)
    {π π₀ : Path} {vis' : Bool} {ℓ' : LoanId} {β₀ β : Lifetime}
    {σ_f : BC.Value} {σs : List BC.Value}
    (hread : EnvRead Ω₁ π (.mutLoan vis' ℓ' β₀ β σ_f σs))
    (hrel : Env.CycledPath π_b π₀ π) :
    π₀ ≠ π_b ++ (PathElem.deref :: P_l) := by
  intro heq
  subst π₀
  have hnew : EnvRead Ω₁ (π_b ++ (PathElem.cycle :: P_l))
      (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) :=
    hwrite.read_written.append
      (.cyclicMutBorrow rfl rfl (Write.readback hwriteInner))
  have hpath :=
    Env.CycledPath.target_eq hwrite hread hnew hrel (.cycled rfl rfl)
  rw [← hpath] at hread
  exact absurd (EnvRead.det hread hnew) (by simp)

/-- `Env.WellFormed.mlToMb` for `Ω₁`. -/
private theorem Env.cyclicPair_mlToMb
    (hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω allowDead)
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hloan : EnvRead Ω (π_b ++ (PathElem.deref :: P_l))
      (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hreadInner : Read v P_l (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hwriteInner : Write v P_l (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) v'_c)
    (hwrite : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁) :
    ∀ {π_l : Path} {vis' : Bool} {ℓ' : LoanId} {β₀ β : Lifetime}
      {σ_f : BC.Value} {σs : List BC.Value},
      EnvRead Ω₁ π_l (.mutLoan vis' ℓ' β₀ β σ_f σs) →
      ∃ (π' : Path) (γ₀ : Lifetime) (γ : Option Lifetime)
        (σ_p_0 σ_p : BC.Value) (w : Value),
        EnvRead Ω₁ π' (.mutBorrow ℓ' γ₀ γ σ_p_0 σ_p w) ∧
        relatedMutb D Δ (Γ.killSet Alpha) β₀ γ₀ σ_f σ_p := by
  intro π_l vis' ℓ' β₀ β σ_f σs hread
  obtain ⟨π₀, hsource, hrel⟩ :=
    Env.cyclicPair_mutLoanOrigin hborrow hwriteInner hwrite hread
  have hne0 :=
    Env.cyclicPair_origin_ne_loan hwriteInner hwrite hread hrel
  obtain ⟨π_b', γ₀, γ, σ_p₀, σ_p, w, hmb, hrelated⟩ := hwf.mlToMb hsource
  have hne_b : π_b' ≠ π_b := by
    intro heq
    subst π_b'
    have hval := EnvRead.det hborrow hmb
    injection hval with hℓ _ _ _ _
    subst hℓ
    exact hne0 (hwf.loanUnique hsource hloan rfl rfl).symm
  obtain ⟨π', w', hmb', _⟩ :=
    Env.cyclicPair_mutBorrowTarget hborrow hreadInner hwriteInner hwrite
      hmb hne_b
  exact ⟨π', γ₀, γ, σ_p₀, σ_p, w', hmb', hrelated⟩

/-- `Env.WellFormed.mbToMl` for `Ω₁`. -/
private theorem Env.cyclicPair_mbToMl
    (hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω allowDead)
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hloan : EnvRead Ω (π_b ++ (PathElem.deref :: P_l))
      (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hreadInner : Read v P_l (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hwriteInner : Write v P_l (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) v'_c)
    (hwrite : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁) :
    ∀ {π : Path} {ℓ' : LoanId} {γ₀ : Lifetime} {γ : Option Lifetime}
      {σ_p_0 σ_p : BC.Value} {w : Value},
      EnvRead Ω₁ π (.mutBorrow ℓ' γ₀ γ σ_p_0 σ_p w) →
      ∃ (π' : Path) (vis' : Bool) (β₀ β : Lifetime)
        (σ_f : BC.Value) (σs : List BC.Value),
        EnvRead Ω₁ π' (.mutLoan vis' ℓ' β₀ β σ_f σs) ∧
        relatedMutb D Δ (Γ.killSet Alpha) β₀ γ₀ σ_f σ_p := by
  intro π ℓ' γ₀ γ σ_p_0 σ_p w hread
  obtain ⟨π₀, w₀, hsource, hrel⟩ :=
    Env.cyclicPair_mutBorrowOrigin hborrow hwriteInner hwrite hread
  have hne0 := Env.cyclicPair_origin_ne_borrow hwrite hread hrel
  obtain ⟨π_l', vis', β₀, β, σ_f, σs, hml, hrelated⟩ := hwf.mbToMl hsource
  have hne_l : π_l' ≠ π_b ++ (PathElem.deref :: P_l) := by
    intro heq
    subst π_l'
    have hval := EnvRead.det hloan hml
    injection hval with _ hℓ _ _ _ _
    subst hℓ
    exact hne0 (hwf.borrowUnique hborrow hsource rfl rfl)
  obtain ⟨π', hml', _⟩ :=
    Env.cyclicPair_mutLoanTarget hborrow hreadInner hwriteInner hwrite
      hml hne_l
  exact ⟨π', vis', β₀, β, σ_f, σs, hml', hrelated⟩

/-- `Env.WellFormed.loanUnique` for `Ω₁`. Every loan of `Ω₁` pulls back to a
    loan of `Ω` with the same identifier — the freshly created cyclic mutable
    loan pulls back to the mutable loan it replaced — so `Ω`'s own UNICITY
    identifies the two sources, and `Env.CycledPath.target_eq` identifies the
    two targets. -/
theorem Env.cyclicPair_loanUnique
    (hunique : ∀ {π π' : Path} {k : LoanId} {u u' : Value},
      EnvRead Ω π u → EnvRead Ω π' u' →
      u.loanId = some k → u'.loanId = some k → π' = π)
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hloan : EnvRead Ω (π_b ++ (PathElem.deref :: P_l))
      (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hwriteInner : Write v P_l (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) v'_c)
    (hwrite : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁) :
    ∀ {π π' : Path} {ℓ' : LoanId} {u u' : Value},
      EnvRead Ω₁ π u → EnvRead Ω₁ π' u' →
      u.loanId = some ℓ' → u'.loanId = some ℓ' → π' = π := by
  have pullback : ∀ {π : Path} {ℓ' : LoanId} {u : Value},
      EnvRead Ω₁ π u → u.loanId = some ℓ' →
      ∃ (π₀ : Path) (u₀ : Value),
        EnvRead Ω π₀ u₀ ∧ u₀.loanId = some ℓ' ∧
        Env.CycledPath π_b π₀ π := by
    intro π ℓ' u hread hid
    rcases Value.loanId_eq_some_iff.mp hid with
      ⟨vis', β₀, β, σ_f, σs, rfl⟩ | ⟨vis', A, β, σ_f, σs, rfl⟩ |
      ⟨vis', β, w, rfl⟩ | ⟨res', a₀, a, p, c, vis', b₀, b, f, ts, rfl⟩ |
      ⟨vis', A, b₀, b, f, ts, c, rfl⟩
    · obtain ⟨π₀, hsource, hrel⟩ :=
        Env.cyclicPair_mutLoanOrigin hborrow hwriteInner hwrite hread
      exact ⟨π₀, _, hsource, rfl, hrel⟩
    · rcases Env.cyclicPair_cyclicMutLoanOrigin hborrow hwriteInner hwrite
          hread with
        ⟨hπ, hval⟩ | ⟨π₀, hsource, hrel⟩
      · injection hval with _ hℓ _ _ _ _
        subst hℓ
        exact ⟨π_b ++ (PathElem.deref :: P_l), _, hloan, rfl,
          .cycled rfl hπ⟩
      · exact ⟨π₀, _, hsource, rfl, hrel⟩
    · obtain ⟨π₀, w₀, hsource, hrel⟩ :=
        Env.cyclicPair_shrLoanOrigin hborrow hwriteInner hwrite hread
      exact ⟨π₀, _, hsource, rfl, hrel⟩
    · obtain ⟨π₀, c₀, hr₀, hp⟩ := Env.cyclicPair_reservedShellOrigin
        (s := .loan res' ℓ' a₀ a p vis' b₀ b f ts) hborrow hwriteInner hwrite hread
      exact ⟨π₀, _, hr₀, rfl, hp⟩
    · obtain ⟨π₀, c₀, hr₀, hp⟩ := Env.cyclicPair_reservedShellOrigin
        (s := .cyclicLoan vis' ℓ' _ b₀ b f ts) hborrow hwriteInner hwrite hread
      exact ⟨π₀, _, hr₀, rfl, hp⟩
  intro π π' ℓ' u u' hread hread' hid hid'
  obtain ⟨π₀, u₀, hsource, hid₀, hrel⟩ := pullback hread hid
  obtain ⟨π₀', u₀', hsource', hid₀', hrel'⟩ := pullback hread' hid'
  have hpath : π₀' = π₀ := hunique hsource hsource' hid₀ hid₀'
  subst hpath
  exact Env.CycledPath.target_eq hwrite hread hread' hrel hrel'

/-- `Env.WellFormed.borrowUnique` for `Ω₁`. -/
theorem Env.cyclicPair_borrowUnique
    (hunique : ∀ {π π' : Path} {k : LoanId} {u u' : Value},
      EnvRead Ω π u → EnvRead Ω π' u' →
      u.mutBorrowId = some k → u'.mutBorrowId = some k → π' = π)
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hwriteInner : Write v P_l (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) v'_c)
    (hwrite : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁) :
    ∀ {π π' : Path} {ℓ' : LoanId} {u u' : Value},
      EnvRead Ω₁ π u → EnvRead Ω₁ π' u' →
      u.mutBorrowId = some ℓ' → u'.mutBorrowId = some ℓ' → π' = π := by
  have pullback : ∀ {π : Path} {ℓ' : LoanId} {u : Value},
      EnvRead Ω₁ π u → u.mutBorrowId = some ℓ' →
      ∃ (π₀ : Path) (u₀ : Value),
        EnvRead Ω π₀ u₀ ∧ u₀.mutBorrowId = some ℓ' ∧
        Env.CycledPath π_b π₀ π := by
    intro π ℓ' u hread hid
    rcases Value.mutBorrowId_eq_some_iff.mp hid with
      ⟨γ₀, γ, σ_p₀, σ_p, w, rfl⟩ | ⟨A, γ, _, σ_p, _, σ_c, w, rfl⟩ |
      ⟨_, a₀, a, p, ts, b₀, b, f₀, f, rfl⟩ | ⟨A, b₀, b, f₀, f, p, ts, rfl⟩
    · obtain ⟨π₀, w₀, hsource, hrel⟩ :=
        Env.cyclicPair_mutBorrowOrigin hborrow hwriteInner hwrite hread
      exact ⟨π₀, _, hsource, rfl, hrel⟩
    · rcases Env.cyclicPair_cyclicMutBorrowOrigin hborrow hwriteInner hwrite
          hread with
        ⟨hπ, hval⟩ | ⟨π₀, w₀, hsource, hrel⟩
      · injection hval with hℓ _ _ _ _ _
        subst hℓ
        exact ⟨π_b, _, hborrow, rfl, .same hπ⟩
      · exact ⟨π₀, _, hsource, rfl, hrel⟩
    · obtain ⟨π₀, hr₀, hp⟩ := Env.cyclicPair_reservedLeafOrigin hborrow hwriteInner hwrite
        (by simp) (by simp) (fun e => by
          cases e with
          | var | deref | bot | loan | cycle | field | ifThenElse => rfl) hread
      exact ⟨π₀, _, hr₀, rfl, hp⟩
    · obtain ⟨π₀, hr₀, hp⟩ := Env.cyclicPair_reservedLeafOrigin hborrow hwriteInner hwrite
        (by simp) (by simp) (fun e => by
          cases e with
          | var | deref | bot | loan | cycle | field | ifThenElse => rfl) hread
      exact ⟨π₀, _, hr₀, rfl, hp⟩
  intro π π' ℓ' u u' hread hread' hid hid'
  obtain ⟨π₀, u₀, hsource, hid₀, hrel⟩ := pullback hread hid
  obtain ⟨π₀', u₀', hsource', hid₀', hrel'⟩ := pullback hread' hid'
  have hpath : π₀' = π₀ := hunique hsource hsource' hid₀ hid₀'
  subst hpath
  exact Env.CycledPath.target_eq hwrite hread hread' hrel hrel'

/-- The write creates no shared borrow, so `Env.NoHardShrBorrow` transports. -/
private theorem Env.cyclicPair_noHardShrBorrow {Ξ : BC.LftCtx}
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hwriteInner : Write v P_l (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) v'_c)
    (hwrite : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁)
    (hnosb : Ω.NoHardShrBorrow Ξ) :
    Ω₁.NoHardShrBorrow Ξ := by
  intro π ℓ' β₀ σ₀ β σ hread
  obtain ⟨π₀, hsource, _⟩ :=
    Env.cyclicPair_shrBorrowOrigin hborrow hwriteInner hwrite hread
  exact hnosb hsource

/-! ### The shared layer

`sbToSl` is re-established through `Env.SharedTransform`, whose three fields the
single write satisfies: outside the ended borrow by the generic
`EnvWrite.{sharedLoanTarget,cyclicMutBorrowTarget}_outside`, inside it by
`Env.cyclicPair_inside_target` plus `Value.sharedTransform_write`. -/

/-- Writing strictly inside a shared loan leaves the loan header untouched, and
    exposes the inner write. -/
private theorem Write.shrLoan_target_inner
    {new target : Value} {S : PathElems} {vis' : Bool}
    {ℓ' : LoanId} {β : Option Lifetime} {inner : Value}
    (hS : S ≠ [])
    (hwrite : Write (.shrLoan vis' ℓ' β inner) S new target) :
    ∃ R inner', S = .loan :: R ∧
      target = .shrLoan vis' ℓ' β inner' ∧
      Write inner R new inner' := by
  cases hwrite with
  | ifThenElse hv => cases hv
  | base hQ hout => exact (hS hQ).elim
  | resLoan hv | cyclicResLoan hv | activatedResLoan hv | activatedResBorrow hv | ghost hv =>
      cases hv
  | var hv _ _ _ => cases hv
  | derefBox hv _ _ _ => cases hv
  | derefMutBorrow hv _ _ _ => cases hv
  | cyclicMutBorrow hv _ _ _ => cases hv
  | virtualMutLoan hv _ _ _ => cases hv
  | fakeMutLoan hv _ _ _ => cases hv
  | bot hv _ _ _ => cases hv
  | shrLoan hv hQ hout hinner =>
      injection hv with hvis hℓ hβ hv'
      subst_vars
      exact ⟨_, _, rfl, rfl, hinner⟩
  | fieldTuple hv _ _ _ _ => cases hv
  | fieldAdt hv _ _ _ _ => cases hv

/-- A read that enters a shared loan goes through its `loan` child. -/
private theorem Read.shrLoan_child
    {vis' : Bool} {ℓ' : LoanId} {β : Option Lifetime} {inner : Value}
    {e : PathElem} {P : PathElems} {r : Value}
    (hread : Read (.shrLoan vis' ℓ' β inner) (e :: P) r) :
    e = PathElem.loan ∧ Read inner P r := by
  rw [Read.cons_iff] at hread
  obtain ⟨child, hchild, hinner⟩ := hread
  cases e with
  | var => simp [Value.childAt] at hchild
  | deref => simp [Value.childAt] at hchild
  | bot => simp [Value.childAt] at hchild
  | cycle => simp [Value.childAt] at hchild
  | field i => simp [Value.childAt] at hchild
  | ifThenElse => simp [Value.childAt] at hchild
  | loan =>
      simp only [Value.childAt, Option.some.injEq] at hchild
      subst child
      exact ⟨rfl, hinner⟩

/-- `SharedSubtype-MutableLoan` implies `SharedSubtype-CyclicMutableLoan` at the
    same base future type: the cyclic rule has *no* lower bound on the shared
    view's lifetime, so the loan's initial lifetime premise is simply dropped. -/
private theorem Value.cycleMutLoan_sharedView {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet}
    (hD : D.WellFormed)
    (hsourceWf :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs).WellFormed D Δ Γ Α true)
    (hshape : (Value.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs).toBC.shape =
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC.shape) :
    ∀ {U : List (Option Lifetime)} {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
      SharedSubtypeVTB D Δ U Γ' m (.mutLoan vis ℓ α₀ α_l τ_f τs) τ →
      SharedSubtypeVTB D Δ U Γ' m (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) τ := by
  intro U Γ' m τ hm hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (Value.mutLoan vis ℓ α₀ α_l τ_f τs) σ →
      CompatType D (Value.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) σ := by
    intro σ hcompat
    have hwfσ : BC.Value.WellFormedL D Δ.toBC σ :=
      CompatType.wellFormedL_target hD hsourceWf hcompat
    have hsourceShape :
        (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC.shape = σ.shape :=
      hcompat.toShape
    exact BC.Compat.ofShapeRec htargetWf.toBC hwfσ (htargetWf.weak hD).toBC_closed
      ((BC.Compat.closed_iff hD hcompat).mp (hsourceWf.weak hD).toBC_closed)
      (hshape.trans hsourceShape)
  generalize hsrc : Value.mutLoan vis ℓ α₀ α_l τ_f τs = w at hview
  induction hview with
  | resLoanDeadRight ht hd hp hf hi ih =>
      subst ht
      exact .resLoanDeadRight rfl hd hp hf (ih hm hsrc)
  | resBorrowRight ht hi ih =>
      subst ht
      exact .resBorrowRight rfl (ih hm hsrc)
  | bot hτ hcompat =>
      subst hsrc
      exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner ih =>
      exact .mutLoanRight hτ (ih BC.ExtSubtypeMode.isShared_sharedStrict hsrc)
  | shrLoanRight hτ hinner ih =>
      exact .shrLoanRight hτ (ih hm hsrc)
  | mutLoanRightExists hτ hmρ hinner hsub ih =>
      exact .mutLoanRightExists hτ hmρ (ih hm hsrc) hsub
  | resBorrowRightExists hτ hmρ hinner hsub ih =>
      exact .resBorrowRightExists hτ hmρ (ih hm hsrc) hsub
  | lower hmρ hle hU hinner ih =>
      exact .lower hmρ hle hU (ih (BC.ExtSubtypeMode.isShared_sharedExists _) hsrc)
  | mutLoan he hle hmem hshared =>
      subst he
      cases hsrc
      exact .cyclicMutLoan rfl hmem (.of_ext hshared)
  | mutLoanExists he hmρ hle hmem hshared =>
      subst he
      cases hsrc
      exact .cyclicMutLoan rfl hmem (.of_ext hshared)
  | lit he | var he | mutBorrow he | mutBorrowExists he | cyclicMutBorrow he
  | cyclicMutBorrowExists he | deadMutBorrow he | deadMutBorrowExists he | shrBorrow he
  | deadShrBorrow he | virtualMutLoan he | virtualMutLoanExists he | cyclicMutLoan he
  | fakeMutLoan he | fakeMutLoanExists he | virtualMutLoanSkip he | fakeMutLoanSkip he
  | shrLoan he | resBorrow he | resBorrowExists he | cyclicResBorrow he
  | cyclicResBorrowExists he | activatedResBorrow he | activatedResBorrowSkip he | resLoan he
  | resLoanExists he | cyclicResLoan he | cyclicResLoanExists he | activatedResLoan he
  | activatedResLoanSkip he | box he | tuple he | fnPtr he | botBot he | botEnter he
  | shrLoanLeft he | adt he | adtView he | cons he | symbolicElim he | symbolicSubtype he
  | ifThenElseTrue he | ifThenElseFalse he | ghost he =>
      subst he
      cases hsrc

/-- The local shared-layer step of `ReorgEnd-MutableBorrow-Cyclic` at the loan:
    a mutable loan becomes a cyclic mutable loan. Place evaluation never enters
    a mutable loan, so only the shared view has anything to check. -/
private theorem Value.SharedTransform.cycleMutLoan {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet}
    (hD : D.WellFormed)
    (hsourceWf :
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs).WellFormed D Δ Γ Α true)
    (hsub : BC.Subtype D Δ.toBC Γ ∅
      (Value.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs).toBC
      (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC) :
    Value.SharedTransform D Δ Γ
      (.mutLoan vis ℓ α₀ α_l τ_f τs)
      (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) := by
  have hshape :
      (Value.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs).toBC.shape =
        (Value.mutLoan vis ℓ α₀ α_l τ_f τs).toBC.shape :=
    (hsub.toCompatRec hD htargetWf.toBC htargetWf.toBC_closed).toShape
  exact {
    sourceWf := ⟨Α, hsourceWf⟩
    targetWf := ⟨Α, htargetWf⟩
    shape := hshape
    sharedView := fun hm _ _ hview =>
      Value.cycleMutLoan_sharedView hD hsourceWf htargetWf hshape hm hview
    shcRev := Value.ShcRev.of_empty (fun _ _ => Value.sharedHiddenConstraints_mutLoan _ _ _ _ _ _)
    segLive := .of_mutLoan
  }

/-- Shared views of a mutable borrow whose fixed lifetime is dead survive its
    conversion into a *cyclic* mutable borrow, exactly as for
    `ReorgEnd-MutableBorrow-Kill`. Both are `mut_borrow ∅ τ_p τ_c` in BC. -/
private theorem Value.cyclicPairBorrow_sharedView {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet}
    (hD : D.WellFormed)
    (hfixed : BC.LftDead Γ (some α₀))
    (hcore : (v.sharedCore D) = τ_c_0)
    (hsourceWf : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c).WellFormed D Δ Γ Α true)
    (hshape : (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c).toBC.shape =
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).toBC.shape) :
    ∀ {U : List (Option Lifetime)} {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {τ : BC.Value}, m.IsShared →
      BC.Ctx.Le Γ Γ' →
      SharedSubtypeVTB D Δ U Γ' m (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) τ →
      SharedSubtypeVTB D Δ U Γ' m (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) τ := by
  intro U Γ' m τ hm hΓΓ' hview
  have hcompatTarget : ∀ {σ : BC.Value},
      CompatType D (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v) σ →
      CompatType D (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) σ := by
    intro σ hcompat
    have hwfσ : BC.Value.WellFormedL D Δ.toBC σ :=
      CompatType.wellFormedL_target hD hsourceWf hcompat
    have hsourceShape :
        (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).toBC.shape = σ.shape :=
      hcompat.toShape
    exact BC.Compat.ofShapeRec htargetWf.toBC hwfσ (htargetWf.weak hD).toBC_closed
      ((BC.Compat.closed_iff hD hcompat).mp (hsourceWf.weak hD).toBC_closed)
      (hshape.trans hsourceShape)
  generalize hsrc : Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v = w at hview
  induction hview with
  | resLoanDeadRight ht hd hp hf hi ih =>
      subst ht
      exact .resLoanDeadRight rfl hd hp hf (ih hm hΓΓ' hsrc)
  | resBorrowRight ht hi ih =>
      subst ht
      exact .resBorrowRight rfl (ih hm hΓΓ' hsrc)
  | bot hτ hcompat =>
      subst hsrc
      exact .bot hτ (hcompatTarget hcompat)
  | mutLoanRight hτ hinner ih =>
      exact .mutLoanRight hτ (ih BC.ExtSubtypeMode.isShared_sharedStrict
        (by rw [LftCtx.kill_toLftCtx]; exact hΓΓ'.trans (BC.Ctx.Le.kill_self _ _)) hsrc)
  | shrLoanRight hτ hinner ih =>
      exact .shrLoanRight hτ (ih hm hΓΓ' hsrc)
  | mutLoanRightExists hτ hmρ hinner hsub ih =>
      exact .mutLoanRightExists hτ hmρ (ih hm hΓΓ' hsrc) hsub
  | resBorrowRightExists hτ hmρ hinner hsub ih =>
      exact .resBorrowRightExists hτ hmρ (ih hm hΓΓ' hsrc) hsub
  | lower hmρ hle hU hinner ih =>
      exact .lower hmρ hle hU (ih (BC.ExtSubtypeMode.isShared_sharedExists _) hΓΓ' hsrc)
  | mutBorrow he hτ hle hpromise hinner ih =>
      subst he
      cases hsrc
      subst hτ
      have hcoreLe := hinner.toVT.toSharedCore_le hm.strict_isShared hD hsourceWf.2.2.2.1 hΓΓ'
      rw [hcore] at hcoreLe
      exact .cyclicMutBorrow rfl rfl (.deadLe ((hΓΓ'.lftDead hfixed).leDead hle)) hpromise
        hcoreLe
  | mutBorrowExists he hτ hmρ hγ hβ hcomp hinner hsub ih =>
      have hτw := ((SharedSubtypeVTB.mutBorrowExists he hτ hmρ hγ hβ hcomp hinner hsub).toVT.wellFormed
        hD (hsrc ▸ hsourceWf)).toWF ((SharedSubtypeVTB.mutBorrowExists he hτ hmρ hγ hβ hcomp
          hinner hsub).toVT.closed hD (hsrc ▸ hsourceWf))
      subst he
      cases hsrc
      subst hτ
      subst hmρ
      have hcoreLe :=
        hinner.toVT.toSharedCore_le (BC.ExtSubtypeMode.IsShared.cross_isShared hm _ _) hD
          hsourceWf.2.2.2.1 hΓΓ'
      rw [hcore] at hcoreLe
      have hγdead := (hΓΓ'.lftDead hfixed).leDead hγ
      exact .cyclicMutBorrowExists rfl rfl rfl
        (.deadLe ((hΓΓ'.lftDead hfixed).leDead hβ))
        (mutBorrowExists_pin_compat hD hsourceWf.2.2.1 hsourceWf.2.2.2.2 htargetWf.1
          htargetWf.2.2.2.2.2.2.2.1 htargetWf.2.2.2.2.2.2.2.2 hcomp hγdead hcoreLe hsub)
        (PinB.snoc hD (hsub.wf_bwd hD hτw) (Chain.mutBorrowExists_liftB hD
          htargetWf.2.2.2.2.2.2.2.2 hcomp hγdead hcoreLe) hsub)
  | lit he | var he | cyclicMutBorrow he | cyclicMutBorrowExists he | deadMutBorrow he
  | deadMutBorrowExists he | shrBorrow he | deadShrBorrow he | mutLoan he | mutLoanExists he
  | virtualMutLoan he | virtualMutLoanExists he | cyclicMutLoan he | fakeMutLoan he
  | fakeMutLoanExists he | virtualMutLoanSkip he | fakeMutLoanSkip he | shrLoan he
  | resBorrow he | resBorrowExists he | cyclicResBorrow he | cyclicResBorrowExists he
  | activatedResBorrow he | activatedResBorrowSkip he | resLoan he | resLoanExists he
  | cyclicResLoan he | cyclicResLoanExists he | activatedResLoan he | activatedResLoanSkip he
  | box he | tuple he | fnPtr he | botBot he | botEnter he | shrLoanLeft he | adt he
  | adtView he | cons he | symbolicElim he | symbolicSubtype he | ifThenElseTrue he
  | ifThenElseFalse he | ghost he =>
      subst he
      cases hsrc

/-- The local shared-layer step of `ReorgEnd-MutableBorrow-Cyclic` at the
    borrow. Place evaluation cannot enter the resulting cyclic mutable borrow,
    but it could not enter the source either: the borrow's fixed lifetime is
    dead, so `PlaceProj-MutableBorrow` cannot fire. -/
private theorem Value.SharedTransform.cyclicPairBorrow {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet}
    (hD : D.WellFormed)
    (hfixed : BC.LftDead Γ (some α₀))
    (hcore : (v.sharedCore D) = τ_c_0)
    (hsourceWf : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).WellFormed D Δ Γ Α true)
    (htargetWf :
      (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c).WellFormed D Δ Γ Α true)
    (hsub : BC.Subtype D Δ.toBC Γ ∅
      (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c).toBC
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).toBC) :
    Value.SharedTransform D Δ Γ
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p v)
      (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) := by
  have hshape :
      (Value.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c).toBC.shape =
        (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v).toBC.shape :=
    (hsub.toCompatRec hD htargetWf.toBC htargetWf.toBC_closed).toShape
  exact {
    sourceWf := ⟨Α, hsourceWf⟩
    targetWf := ⟨Α, htargetWf⟩
    shape := hshape
    sharedView := fun hm hΓ _ hview =>
      Value.cyclicPairBorrow_sharedView hD hfixed hcore hsourceWf htargetWf hshape hm hΓ hview
    shcRev := Value.ShcRev.of_deadMutBorrow hfixed
    segLive := .of_deadMutBorrow hfixed
  }

/-- The root value written at `π_b` is well formed, packaged the way
    `EnvWrite.{sharedLoanTarget,cyclicMutBorrowTarget}_outside` want it. -/
private theorem Env.cyclicPair_targetRootWf
    (hbindings :
      ∀ p ∈ Ω₁.bindings, p.2.WellFormed D Δ (Γ.killSet Alpha) ∅ allowDead)
    (hwrite : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁)
    (hD : D.WellFormed := by assumption) :
    ∀ {root out : Value},
      Ω.lookup π_b.pos = some root →
      Write root π_b.projs (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) out →
      ∃ Α : BC.LftSet, out.WellFormed D Δ (Γ.killSet Alpha) Α true := by
  intro root out hlook hwriteRoot
  have hgenerated :
      EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c)
        (Ω.update π_b.pos out) :=
    .base hlook hwriteRoot rfl
  have henv : Ω.update π_b.pos out = Ω₁ := EnvWrite.det hgenerated hwrite
  obtain ⟨Α, hout⟩ :=
    Env.wellFormed_read_of_bindings hbindings
      (henv ▸ EnvRead.base (π := ⟨π_b.pos, []⟩)
        (Env.lookup_update_self hlook) (.base rfl rfl))
  exact ⟨Α, hout.to_allowDead⟩

/-- The shared layer transports across the write that creates the cyclic
    pair. -/
private theorem Env.cyclicPair_sharedTransform
    (hD : D.WellFormed)
    (hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω allowDead)
    (hbindings :
      ∀ p ∈ Ω₁.bindings, p.2.WellFormed D Δ (Γ.killSet Alpha) ∅ allowDead)
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hreadInner : Read v P_l (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hwriteInner : Write v P_l (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) v'_c)
    (hwrite : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁)
    (hlocalLoan : Value.SharedTransform D Δ (Γ.killSet Alpha)
      (.mutLoan vis ℓ α₀ α_l τ_f τs)
      (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs))
    (hlocalBorrow : Value.SharedTransform D Δ (Γ.killSet Alpha)
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p v)
      (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c)) :
    Env.SharedTransform D Δ (Γ.killSet Alpha) Ω Ω₁ := by
  have hrootWf : ∀ {root out : Value},
      Ω.lookup π_b.pos = some root →
      Write root π_b.projs (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) out →
      ∃ Α : BC.LftSet, out.WellFormed D Δ (Γ.killSet Alpha) Α true :=
    Env.cyclicPair_targetRootWf hbindings hwrite
  exact {
    cyclicResLoanTarget := by
      intro π vis' ℓ' A b₀ b f ts current hr
      by_cases hp : Path.IsPrefix π_b π
      · have hn : π ≠ π_b := by
          intro he
          subst π
          have hv := hborrow.det hr
          cases hv
        obtain ⟨Q, hπ, hQread⟩ := hborrow.mutBorrow_prefix_inner hr hp hn
        have hQ : Q ≠ P_l := by
          rintro rfl
          have hv := hQread.det hreadInner
          cases hv
        obtain ⟨Α_s, hs⟩ := Env.wellFormed_read_of_bindings hwf.bindingsWf
          (hr.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
        rcases Env.cyclicPair_inside_target hreadInner hwriteInner hwrite hQread hQ with
          hout | ⟨out, S, hout, hn, hreadS, hwS⟩
        · exact ⟨_, vis', b, ts, current, hout, Value.SharedTransform.refl hs⟩
        · obtain ⟨R, c', hS, he, hwc⟩ :=
            hwS.reservedShell_target (s := .cyclicLoan vis' ℓ' _ b₀ b f ts) hn
          subst S
          subst out
          have hrc : Read current R (.mutLoan vis ℓ α₀ α_l τ_f τs) :=
            hreadS.after_child rfl
          obtain ⟨Α_t, ht⟩ := Env.wellFormed_read_of_bindings hbindings
            (hout.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
          exact ⟨_, vis', b, ts, c', hout, Value.sharedTransform_write hD
            (hs.mono_alpha Finset.subset_union_left) (ht.mono_alpha Finset.subset_union_right)
            hrc hwc hlocalLoan⟩
      · obtain ⟨c', hr', hc⟩ := hwrite.cyclicResLoanTarget_outside
          hD hwf.bindingsWf hborrow hlocalBorrow hrootWf hr hp
        exact ⟨π, vis', b, ts, c', hr', hc⟩
    sharedLoanTarget := by
      intro π vis' ℓ' γ inner hread _
      by_cases hprefix : Path.IsPrefix π_b π
      · have hne_b : π ≠ π_b := by
          intro heq
          subst π
          exact absurd (EnvRead.det hborrow hread) (by simp)
        obtain ⟨Q, hπ, hreadQ⟩ :=
          hborrow.mutBorrow_prefix_inner hread hprefix hne_b
        have hQ : Q ≠ P_l := by
          rintro rfl
          exact absurd (Read.det hreadQ hreadInner) (by simp)
        obtain ⟨Α_s, hinnerWf⟩ :=
          Env.wellFormed_read_of_bindings hwf.bindingsWf
            (hread.append (.shrLoan rfl rfl (.base rfl rfl)))
        rcases Env.cyclicPair_inside_target hreadInner hwriteInner hwrite
            hreadQ hQ with
          h | ⟨out, S, hout, hS, hreadS, hwriteS⟩
        · exact ⟨_, vis', γ, inner, h, .refl rfl,
            Value.SharedTransform.refl hinnerWf.to_allowDead⟩
        · obtain ⟨R, inner', hSeq, houtEq, hinnerWrite⟩ :=
            hwriteS.shrLoan_target_inner hS
          subst hSeq
          subst out
          have hinnerRead : Read inner R (.mutLoan vis ℓ α₀ α_l τ_f τs) :=
            (Read.shrLoan_child hreadS).2
          obtain ⟨Α_t, hinner'Wf⟩ :=
            Env.wellFormed_read_of_bindings hbindings
              (hout.append (.shrLoan rfl rfl (.base rfl rfl)))
          exact ⟨_, vis', γ, inner', hout, .refl rfl,
            Value.sharedTransform_write hD
              (hinnerWf.to_allowDead.mono_alpha Finset.subset_union_left)
              (hinner'Wf.to_allowDead.mono_alpha Finset.subset_union_right)
              hinnerRead hinnerWrite hlocalLoan⟩
      · obtain ⟨inner', hout, htrans⟩ :=
          hwrite.sharedLoanTarget_outside hD hwf.bindingsWf hborrow
            hlocalBorrow hrootWf hread hprefix
        exact ⟨π, vis', γ, inner', hout, .refl rfl, htrans⟩
    sharedBorrowOrigin := by
      intro π ℓ' γ₀ σ₀ γ σ hread
      obtain ⟨π₀, hsource, _⟩ :=
        Env.cyclicPair_shrBorrowOrigin hborrow hwriteInner hwrite hread
      exact ⟨π₀, γ, σ, hsource, .refl rfl, .refl⟩
    cyclicMutBorrowTarget := by
      intro π ℓ' A γ σ_p_0 σ_p σ_c_0 σ_c w_c hread
      by_cases hprefix : Path.IsPrefix π_b π
      · have hne_b : π ≠ π_b := by
          intro heq
          subst π
          exact absurd (EnvRead.det hborrow hread) (by simp)
        obtain ⟨Q, hπ, hreadQ⟩ :=
          hborrow.mutBorrow_prefix_inner hread hprefix hne_b
        have hQ : Q ≠ P_l := by
          rintro rfl
          exact absurd (Read.det hreadQ hreadInner) (by simp)
        obtain ⟨Α_s, hw_cWf⟩ :=
          Env.wellFormed_read_of_bindings hwf.bindingsWf
            (hread.append (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
        rcases Env.cyclicPair_inside_target hreadInner hwriteInner hwrite
            hreadQ hQ with
          h | ⟨out, S, hout, hS, hreadS, hwriteS⟩
        · exact ⟨_, γ, σ_p_0, σ_p, σ_c_0, σ_c, w_c, h,
            Value.SharedTransform.refl hw_cWf.to_allowDead⟩
        · obtain ⟨R, w, hSeq, houtEq, hinnerWrite⟩ :=
            hwriteS.cyclicMutBorrow_target hS
          subst hSeq
          subst out
          have hinnerRead : Read w_c R (.mutLoan vis ℓ α₀ α_l τ_f τs) :=
            (Read.cyclicMutBorrow_child hreadS).2
          obtain ⟨Α_t, hwWf⟩ :=
            Env.wellFormed_read_of_bindings hbindings
              (hout.append (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
          exact ⟨_, γ, σ_p_0, σ_p, σ_c_0, σ_c, w, hout,
            Value.sharedTransform_write hD
              (hw_cWf.to_allowDead.mono_alpha Finset.subset_union_left)
              (hwWf.to_allowDead.mono_alpha Finset.subset_union_right)
              hinnerRead hinnerWrite hlocalLoan⟩
      · obtain ⟨w, hout, htrans⟩ :=
          hwrite.cyclicMutBorrowTarget_outside hD hwf.bindingsWf hborrow
            hlocalBorrow hrootWf hread hprefix
        exact ⟨π, γ, σ_p_0, σ_p, σ_c_0, σ_c, w, hout, htrans⟩
  }

/-! ### The cyclic cross-links -/

/-- `Env.WellFormed.cmlToCmb` for `Ω₁`. The freshly created cyclic mutable loan
    is matched by the freshly created cyclic mutable borrow at `π_b`, whose
    current type is compatible with the loan's base future type (`hcompat`); every
    other cyclic mutable loan keeps its partner, whose stored types are unchanged. -/
private theorem Env.cyclicPair_cmlToCmb
    (hD : D.WellFormed)
    (hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω allowDead)
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hreadInner : Read v P_l (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hwriteInner : Write v P_l (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) v'_c)
    (hwrite : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁)
    (hcompat : BC.Compat D τ_c τ_f)
    (hdataInner : EndWriteData D Δ Γ Alpha
      (.mutLoan vis ℓ α₀ α_l τ_f τs)
      (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) allowDead)
    (hdataOuter : EndWriteData D Δ Γ Alpha
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p v)
      (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) allowDead) :
    ∀ {π : Path} {Α' : BC.LftSet} {vis' : Bool} {ℓ' : LoanId} {γ : Option Lifetime}
      {σ_f : BC.Value} {σs : List BC.Value},
      EnvRead Ω₁ π (.cyclicMutLoan vis' ℓ' Α' γ σ_f σs) →
      ∃ (π' : Path) (δ : Option Lifetime) (θ_p_0 θ_p θ_c_0 θ_c : BC.Value) (w : Value),
        EnvRead Ω₁ π' (.cyclicMutBorrow ℓ' Α' δ θ_p_0 θ_p θ_c_0 θ_c w) ∧
        BC.Compat D θ_c σ_f := by
  intro π Α' vis' ℓ' γ σ_f σs hread
  rcases Env.cyclicPair_cyclicMutLoanOrigin hborrow hwriteInner hwrite
      hread with
    ⟨_, hval⟩ | ⟨π₀, hsource, _⟩
  · injection hval with _ hℓ hA _ hσf _
    subst hℓ
    subst hA
    subst hσf
    exact ⟨π_b, none, τ_p_0, τ_p, τ_c_0, τ_c, v'_c, hwrite.read_written, hcompat⟩
  · obtain ⟨π_b', δ, θ_p_0, θ_p, θ_c_0, θ_c, w₀, hcmb, htype⟩ := hwf.cmlToCmb hsource
    have hne_b : π_b' ≠ π_b := by
      intro heq
      subst π_b'
      exact absurd (EnvRead.det hborrow hcmb) (by simp)
    obtain ⟨π', w, hcmb', -⟩ :=
      Env.cyclicPair_cyclicMutBorrowTarget hD hwf.bindingsWf hborrow
        hreadInner hwriteInner hwrite hdataInner hdataOuter hcmb hne_b
    exact ⟨π', δ, θ_p_0, θ_p, θ_c_0, θ_c, w, hcmb', htype⟩

/-- `Env.WellFormed.cmbToCml` for `Ω₁`. -/
private theorem Env.cyclicPair_cmbToCml
    (hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω allowDead)
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hreadInner : Read v P_l (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hwriteInner : Write v P_l (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) v'_c)
    (hwrite : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁)
    (hcompat : BC.Compat D τ_c τ_f) :
    ∀ {π : Path} {Α' : BC.LftSet} {ℓ' : LoanId} {δ : Option Lifetime}
      {θ_p_0 θ_p θ_c_0 θ_c : BC.Value} {w : Value},
      EnvRead Ω₁ π (.cyclicMutBorrow ℓ' Α' δ θ_p_0 θ_p θ_c_0 θ_c w) →
      ∃ (π' : Path) (vis' : Bool) (γ : Option Lifetime)
        (σ_f : BC.Value) (σs : List BC.Value),
        EnvRead Ω₁ π' (.cyclicMutLoan vis' ℓ' Α' γ σ_f σs) ∧
        BC.Compat D θ_c σ_f := by
  intro π Α' ℓ' δ θ_p_0 θ_p θ_c_0 θ_c w hread
  rcases Env.cyclicPair_cyclicMutBorrowOrigin hborrow hwriteInner hwrite
      hread with
    ⟨_, hval⟩ | ⟨π₀, w₀, hsource, _⟩
  · injection hval with hℓ hA _ _ _ _ hτ hw
    subst hℓ
    subst hA
    subst hτ
    subst hw
    exact ⟨π_b ++ (PathElem.cycle :: P_l), vis, α'_l, τ_f, τs,
      hwrite.read_written.append
        (.cyclicMutBorrow rfl rfl (Write.readback hwriteInner)),
      hcompat⟩
  · obtain ⟨π_l₀, vis₀, γ₀, σ_f, σs, hcml, htype⟩ := hwf.cmbToCml hsource
    obtain ⟨π_l', hcml', _⟩ :=
      Env.cyclicPair_cyclicMutLoanTarget hborrow hreadInner hwriteInner
        hwrite hcml
    exact ⟨π_l', vis₀, γ₀, σ_f, σs, hcml', htype⟩

/-- `Env.WellFormed.cmbContent` (P-SHV) for `Ω₁`: the new pair's retained value is typed at
    `τ_f` by `hfuture`; every other retained value moves down BC subtyping. -/
private theorem Env.cyclicPair_cmbContent
    (hD : D.WellFormed)
    (hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω allowDead)
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hreadInner : Read v P_l (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hwriteInner : Write v P_l (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) v'_c)
    (hwrite : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁)
    (hfuture : HasType D Δ (Γ.killSet Alpha) ∅ v'_c τ_f)
    (hdataOuter : EndWriteData D Δ Γ Alpha
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p v)
      (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) allowDead)
    (hα' : α'_l = some α_l ∨ α'_l = none) (hΑ_c : Α_c = ∅)
    (hfixed : BC.LftDead (Γ.killSet Alpha) (some α₀)) (hτc : τ_c = v'_c.toBC)
    (hdist : v.HiddenDistinct) :
    ∀ {π : Path} {ℓ' : LoanId} {Α' : BC.LftSet} {δ : Option Lifetime}
      {θ_p_0 θ_p θ_c_0 θ_c : BC.Value} {w : Value},
      EnvRead Ω₁ π (.cyclicMutBorrow ℓ' Α' δ θ_p_0 θ_p θ_c_0 θ_c w) →
      ∃ (π' : Path) (vis' : Bool) (γ : Option Lifetime)
        (σ_f : BC.Value) (σs : List BC.Value),
        EnvRead Ω₁ π' (.cyclicMutLoan vis' ℓ' Α' γ σ_f σs) ∧
        HasType D Δ (Γ.killSet Alpha) ∅ w σ_f := by
  intro π ℓ' Α' δ θ_p_0 θ_p θ_c_0 θ_c w hread
  rcases Env.cyclicPair_cyclicMutBorrowOrigin hborrow hwriteInner hwrite
      hread with
    ⟨_, hval⟩ | ⟨π₀, w₀, hsource, _⟩
  · injection hval with hℓ hA _ _ _ _ _ hw
    subst hℓ
    subst hA
    subst hw
    exact ⟨π_b ++ (PathElem.cycle :: P_l), vis, α'_l, τ_f, τs,
      hwrite.read_written.append
        (.cyclicMutBorrow rfl rfl (Write.readback hwriteInner)),
      hfuture⟩
  · obtain ⟨π_l₀, vis₀, γ₀, σ_f, σs, hcml, htype⟩ := hwf.cmbContent hsource
    obtain ⟨π_l', hcml', _⟩ :=
      Env.cyclicPair_cyclicMutLoanTarget hborrow hreadInner hwriteInner
        hwrite hcml
    have hne_b : π₀ ≠ π_b := by
      intro heq
      subst π₀
      exact absurd (EnvRead.det hborrow hsource) (by simp)
    obtain ⟨π', w', hcmb', _, htr⟩ :=
      Env.cyclicPair_cyclicMutBorrowTarget_hasType hD hwf.bindingsWf hborrow
        hreadInner hwriteInner hwrite hdataOuter hα' hΑ_c hfixed hτc hdist hsource hne_b
    have hpath : π' = π :=
      Env.cyclicPair_borrowUnique hwf.borrowUnique hborrow hwriteInner hwrite
        hread hcmb' rfl rfl
    subst hpath
    have hvalue := EnvRead.det hread hcmb'
    injection hvalue with _ _ _ _ _ _ _ hv
    subst hv
    exact ⟨π_l', vis₀, γ₀, σ_f, σs, hcml', htr htype⟩

/-! ### `ReorgEnd-MutableBorrow-Cyclic` preserves `Env.WellFormed` -/

/-- **`ReorgEnd-MutableBorrow-Cyclic` preserves `Env.WellFormed`** — the
    cross-value half, for the one environment write that *creates* a cyclic
    pair.

    * `cmlToCmb` / `cmbToCml`: the freshly written cyclic mutable loan sits at
      `π_b ++ (.cycle :: P_l)` in `Ω₁` and the freshly written cyclic mutable
      borrow at `π_b`, both carrying the identifier `ℓ`; `hfuture` types the
      retained value `v'_c` at the loan's base future type `τ_f`, and the new
      borrow's own typing at its current type `τ_c` makes the two compatible. Every
      *other* cyclic pair is transported by `Env.cyclicPair_cyclicMutBorrowTarget`,
      which keeps the identifier and the stored types, hence the compatibility link.
    * `loanUnique` / `borrowUnique`: the write neither creates nor destroys an
      identifier — `ℓ` moves from a `(mutLoan, mutBorrow)` pair to a
      `(cyclicMutLoan, cyclicMutBorrow)` pair at `Env.CycledPath`-related paths
      — and `Env.CycledPath` is functional on paths carrying a read of `Ω₁`.
    * `mlToMb` / `mbToMl`: the only mutable loan and mutable borrow that
      disappear are `ℓ`'s own pair, and they disappear together.
    * `sbToSl`: no shared loan or shared borrow is created or destroyed. Place
      evaluation could not enter the ended mutable borrow in the first place —
      its fixed lifetime `α₀` is dead — and it may not enter the resulting
      cyclic mutable borrow either, so only the shared *views* have to be
      transported: `SharedSubtype-MutableLoan` becomes
      `SharedSubtype-CyclicMutableLoan`, and `SharedSubtype-MutableBorrow`
      becomes `SharedSubtype-MutableBorrow-Dead-Right`.
    * `NoHardShrBorrow`: no shared borrow is created. -/
theorem Env.cyclicPairCreated
    (hwf : Env.WellFormed D Δ (Γ.killSet Alpha) Ω allowDead)
    (hnosb : Ω.NoHardShrBorrow (Γ.killSet Alpha))
    (hbindings :
      ∀ p ∈ Ω₁.bindings, p.2.WellFormed D Δ (Γ.killSet Alpha) ∅ allowDead)
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hloan : EnvRead Ω (π_b ++ (PathElem.deref :: P_l))
      (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hfixed : BC.LftDead (Γ.killSet Alpha) (some α₀))
    (hcore : (v.sharedCore D) = τ_c_0)
    (hfuture : HasType D Δ (Γ.killSet Alpha) ∅ v'_c τ_f)
    (hwriteInner : Write v P_l (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) v'_c)
    (hwrite : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁)
    (hdataInner : EndWriteData D Δ Γ Alpha
      (.mutLoan vis ℓ α₀ α_l τ_f τs)
      (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) allowDead)
    (hdataOuter : EndWriteData D Δ Γ Alpha
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p v)
      (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) allowDead)
    (hα' : α'_l = some α_l ∨ α'_l = none) (hτc : τ_c = v'_c.toBC) (hΑ_c : Α_c = ∅)
    (hdist : v.HiddenDistinct) :
    Env.WellFormed D Δ (Γ.killSet Alpha) Ω₁ allowDead ∧
      Ω₁.NoHardShrBorrow (Γ.killSet Alpha) := by
  have hreadInner : Read v P_l (.mutLoan vis ℓ α₀ α_l τ_f τs) :=
    hborrow.mutBorrow_inner_read hloan
  have hnosb₁ : Ω₁.NoHardShrBorrow (Γ.killSet Alpha) :=
    Env.cyclicPair_noHardShrBorrow hborrow hwriteInner hwrite hnosb
  have hD : D.WellFormed := hwf.declsWf
  have hcompat : BC.Compat D τ_c τ_f :=
    (Value.cyclicMutBorrow_compat_of_hasType hD
      (Env.wellFormed_read_at hbindings hwrite.read_written hD) hfuture).symm
  obtain ⟨Α_l, hloanWf⟩ := hwf.wellFormed_read hloan
  obtain ⟨Α_b, hborrowWf⟩ := hwf.wellFormed_read hborrow
  have hlocalLoan :=
    Value.SharedTransform.cycleMutLoan hwf.declsWf
      hloanWf.to_allowDead (hdataInner.newWf (fun _ => rfl) hloanWf.to_allowDead).to_allowDead
      hdataInner.newSubtype
  have hlocalBorrow :=
    Value.SharedTransform.cyclicPairBorrow hwf.declsWf hfixed hcore
      hborrowWf.to_allowDead (hdataOuter.newWf (fun _ => rfl) hborrowWf.to_allowDead).to_allowDead
      hdataOuter.newSubtype
  have htransform :=
    Env.cyclicPair_sharedTransform hwf.declsWf hwf hbindings hborrow
      hreadInner hwriteInner hwrite hlocalLoan hlocalBorrow
  have hlive : ∀ {π π' : Path} {k : LoanId}
      {γ₀ : Lifetime} {σ₀ : BC.Value}
      {γ γ' : Option Lifetime} {σ σ' : BC.Value},
      EnvRead Ω π (.shrBorrow k γ₀ σ₀ γ σ) →
      EnvRead Ω₁ π' (.shrBorrow k γ₀ σ₀ γ' σ') →
      BC.LftLive (Γ.killSet Alpha) γ₀ := by
    intro π π' k γ₀ σ₀ γ γ' σ σ' hread _
    exact hnosb hread
  refine ⟨{
    declsWf := hwf.declsWf
    tyVarsWf := hwf.tyVarsWf
    bindingsWf := hbindings
    symbolicAgreement := fun hr hr' => by
      obtain ⟨π₀, hs⟩ := Env.cyclicPair_symbolicOrigin hborrow hwriteInner hwrite hr
      obtain ⟨π₁, hs'⟩ := Env.cyclicPair_symbolicOrigin hborrow hwriteInner hwrite hr'
      exact hwf.symbolicAgreement hs hs'
    symbolicConditionalAgreement := fun hr hr' => by
      obtain ⟨π₀, hs⟩ := Env.cyclicPair_symbolicOrigin hborrow hwriteInner hwrite hr
      obtain ⟨π₁, old, hs'⟩ := Env.cyclicPair_conditionalOrigin hborrow hwriteInner hwrite hr'
      exact hwf.symbolicConditionalAgreement hs hs'
    conditionalAgreement := fun hr hr' => by
      obtain ⟨π₀, old, hs⟩ := Env.cyclicPair_conditionalOrigin hborrow hwriteInner hwrite hr
      obtain ⟨π₁, old', hs'⟩ := Env.cyclicPair_conditionalOrigin hborrow hwriteInner hwrite hr'
      exact hwf.conditionalAgreement hs hs'
    rlToRb := by
      intro π res_r vis_r k a₀ b₀ b a p f ts current hr
      obtain ⟨π₀, c₀, hr₀, hp⟩ := Env.cyclicPair_reservedShellOrigin
        (s := .loan res_r k a₀ a p vis_r b₀ b f ts) hborrow hwriteInner hwrite hr
      obtain ⟨π_rb, res_b, a_b, b_b, p_b, f_b₀, f_b, ts_b, hb, hpb, hfb⟩ := hwf.rlToRb hr₀
      obtain ⟨π_rb', hb'⟩ := Env.cyclicPair_reservedLeafTarget
        hborrow hreadInner hwriteInner hwrite hb (by simp) (by simp) (fun e => by
          cases e with
          | var | deref | loan | bot | cycle | field | ifThenElse => rfl)
      exact ⟨π_rb', res_b, a_b, b_b, p_b, f_b₀, f_b, ts_b, hb', hpb, hfb⟩
    rbToRl := by
      intro π res_b k a₀ a b₀ b p f₀ f ts hr
      obtain ⟨π₀, hr₀, hp⟩ := Env.cyclicPair_reservedLeafOrigin
        hborrow hwriteInner hwrite (by simp) (by simp) (fun e => by
          cases e with
          | var | deref | loan | bot | cycle | field | ifThenElse => rfl) hr
      obtain ⟨π_rl, res_r, vis_r, a_l, b_l, p_l, f_l, ts_l, current, hl, hpl, hfl⟩ := hwf.rbToRl hr₀
      obtain ⟨π_rl', c', hl'⟩ := Env.cyclicPair_reservedShellTarget
        (s := .loan res_r k a₀ a_l p_l vis_r b₀ b_l f_l ts_l)
        hborrow hreadInner hwriteInner hwrite hl
      exact ⟨π_rl', res_r, vis_r, a_l, b_l, p_l, f_l, ts_l, c', hl', hpl, hfl⟩
    crlToCrb := by
      intro π vis_r k A b₀ b f ts current hr
      obtain ⟨π₀, c₀, hr₀, hp⟩ := Env.cyclicPair_reservedShellOrigin
        (s := .cyclicLoan vis_r k A b₀ b f ts) hborrow hwriteInner hwrite hr
      obtain ⟨π_rb, b_b, f_b₀, f_b, p_b, ts_b, hb, htype, hfb⟩ := hwf.crlToCrb hr₀
      obtain ⟨π_rb', hb'⟩ := Env.cyclicPair_reservedLeafTarget
        hborrow hreadInner hwriteInner hwrite hb (by simp) (by simp) (fun e => by
          cases e with
          | var | deref | loan | bot | cycle | field | ifThenElse => rfl)
      obtain ⟨π_rl', c', hl', hsub, hhid⟩ := Env.cyclicPair_cyclicResLoanTarget
        hwf.declsWf hwf hborrow hreadInner hwriteInner hwrite hdataInner hdataOuter hr₀
      have hπ := Env.cyclicPair_loanUnique hwf.loanUnique hborrow hloan
        hwriteInner hwrite hr hl' rfl rfl
      subst π_rl'
      have he := hr.det hl'
      cases he
      exact ⟨π_rb', b_b, f_b₀, f_b, p_b, ts_b, hb',
        Value.CompatTransport.of_subtypeBack hwf.declsWf
          (hr₀.weak_value fun p hp => (hwf.bindingsWf p hp).weak hwf.declsWf).1 hsub htype, hfb⟩
    crbToCrl := by
      intro π k A b₀ b f₀ f p ts hr
      obtain ⟨π₀, hr₀, hp⟩ := Env.cyclicPair_reservedLeafOrigin
        hborrow hwriteInner hwrite (by simp) (by simp) (fun e => by
          cases e with
          | var | deref | loan | bot | cycle | field | ifThenElse => rfl) hr
      obtain ⟨π_rl, vis_r, b_l, f_l, ts_l, current, hl, ht, hf⟩ := hwf.crbToCrl hr₀
      obtain ⟨π_rl', c', hl', hsub, hhid⟩ := Env.cyclicPair_cyclicResLoanTarget
        hwf.declsWf hwf hborrow hreadInner hwriteInner hwrite hdataInner hdataOuter hl
      exact ⟨π_rl', vis_r, b_l, f_l, ts_l, c', hl',
        Value.CompatTransport.of_subtypeBack hwf.declsWf
          (hl.weak_value fun p hp => (hwf.bindingsWf p hp).weak hwf.declsWf).1 hsub ht, hf⟩
    mlToMb :=
      Env.cyclicPair_mlToMb hwf hborrow hloan hreadInner hwriteInner hwrite
    mbToMl :=
      Env.cyclicPair_mbToMl hwf hborrow hloan hreadInner hwriteInner hwrite
    cmlToCmb :=
      Env.cyclicPair_cmlToCmb hwf.declsWf hwf hborrow hreadInner
        hwriteInner hwrite hcompat hdataInner hdataOuter
    cmbToCml :=
      Env.cyclicPair_cmbToCml hwf hborrow hreadInner hwriteInner hwrite hcompat
    cmbContent :=
      Env.cyclicPair_cmbContent hwf.declsWf hwf hborrow hreadInner hwriteInner hwrite hfuture
        hdataOuter hα' hΑ_c hfixed hτc hdist
    crlContent := by
      intro π vis_r k A b₀ b f ts current hr
      obtain ⟨π₀, c₀, hr₀, hp⟩ := Env.cyclicPair_reservedShellOrigin
        (s := .cyclicLoan vis_r k A b₀ b f ts) hborrow hwriteInner hwrite hr
      obtain ⟨π_rb, b_b, f_b₀, f_b, p_b, ts_b, hb, htype⟩ := hwf.crlContent hr₀
      obtain ⟨π_rb', hb'⟩ := Env.cyclicPair_reservedLeafTarget
        hborrow hreadInner hwriteInner hwrite hb (by simp) (by simp) (fun e => by
          cases e with
          | var | deref | loan | bot | cycle | field | ifThenElse => rfl)
      obtain ⟨π_rl', c', hl', htr⟩ := Env.cyclicPair_cyclicResLoanTarget_hasType
        hwf.declsWf hwf hborrow hreadInner hwriteInner hwrite hα' hΑ_c hfixed hτc hdist hr₀
      have hπ := Env.cyclicPair_loanUnique hwf.loanUnique hborrow hloan
        hwriteInner hwrite hr hl' rfl rfl
      subst π_rl'
      have he := hr.det hl'
      cases he
      exact ⟨π_rb', b_b, f_b₀, f_b, p_b, ts_b, hb', htr htype⟩
    loanUnique :=
      Env.cyclicPair_loanUnique hwf.loanUnique hborrow hloan hwriteInner hwrite
    borrowUnique :=
      Env.cyclicPair_borrowUnique hwf.borrowUnique hborrow hwriteInner hwrite
    sbToSl := htransform.sbToSl hwf hlive
      (Env.cyclicPair_loanUnique hwf.loanUnique hborrow hloan hwriteInner hwrite)
  }, hnosb₁⟩

theorem EnvWrite.cyclicBorrow_target_geometry
    {Ω Ω' : Env} {p q : Path} {new : Value}
    {k : LoanId} {β : Option Lifetime} {tp₀ tp tc₀ tc : BC.Value} {vc : Value}
    (hw : EnvWrite Ω p new Ω') (hr : EnvRead Ω q (.cyclicMutBorrow k Α_c β tp₀ tp tc₀ tc vc))
    (hn : ¬ Path.IsPrefix p q) :
    ∃ vc', EnvRead Ω' q (.cyclicMutBorrow k Α_c β tp₀ tp tc₀ tc vc') := by
  by_cases hp : Path.IsPrefix q p
  · obtain ⟨S, hS⟩ := PathElems.isPrefix_exists_append hp.2
    have he : p = q ++ S := congrArg₂ Path.mk hp.1.symm hS
    have hw' : EnvWrite Ω (q ++ S) new Ω' := he ▸ hw
    obtain ⟨mid, out, hmid, hinner, houter⟩ := hw'.split
    have hm := hmid.det hr
    subst mid
    have hnon : S ≠ [] := by
      intro hnil
      subst S
      apply hn
      rw [he]
      exact ⟨rfl, by simp⟩
    obtain ⟨R, vc', hpath, hout, hwrite⟩ := hinner.cyclicMutBorrow_target hnon
    subst out
    exact ⟨vc', houter.read_written⟩
  · exact ⟨vc, (EnvWrite.read_disjoint hw ⟨hn, hp⟩).mpr hr⟩

theorem Env.cyclicPair_cyclicBorrowTarget_geometry
    (hborrow : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v))
    (hreadInner : Read v P_l (.mutLoan vis ℓ α₀ α_l τ_f τs))
    (hwriteInner : Write v P_l (.cyclicMutLoan vis ℓ Α_c α'_l τ_f τs) v'_c)
    (hwrite : EnvWrite Ω π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p τ_c_0 τ_c v'_c) Ω₁)
    {π : Path} {ℓ' : LoanId} {β : Option Lifetime} {σ_p_0 σ_p σ_c_0 σ_c : BC.Value} {w_c : Value}
    (hread : EnvRead Ω π (.cyclicMutBorrow ℓ' Α' β σ_p_0 σ_p σ_c_0 σ_c w_c))
    (hne : π ≠ π_b) :
    ∃ π' w, EnvRead Ω₁ π' (.cyclicMutBorrow ℓ' Α' β σ_p_0 σ_p σ_c_0 σ_c w) ∧
      Env.CycledPath π_b π π' := by
  by_cases hp : Path.IsPrefix π_b π
  · obtain ⟨Q, hπ, hreadQ⟩ := hborrow.mutBorrow_prefix_inner hread hp hne
    have hQ : Q ≠ P_l := by
      intro he
      subst Q
      have hv := hreadQ.det hreadInner
      cases hv
    rcases Env.cyclicPair_inside_target hreadInner hwriteInner hwrite hreadQ hQ with
      hr | ⟨out, S, hout, hS, hreadS, hwriteS⟩
    · exact ⟨_, w_c, hr, .cycled hπ rfl⟩
    · obtain ⟨R, w, hpath, he, hw⟩ := hwriteS.cyclicMutBorrow_target hS
      subst out
      exact ⟨_, w, hout, .cycled hπ rfl⟩
  · obtain ⟨w, hw⟩ := hwrite.cyclicBorrow_target_geometry hread hp
    exact ⟨π, w, hw, .same rfl⟩

end CyclicPair

end BorrowCheck.LLBCA

end
