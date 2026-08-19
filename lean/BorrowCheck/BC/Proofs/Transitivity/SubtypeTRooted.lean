/-
  BorrowCheck.BC.Proofs.Transitivity.SubtypeTRooted — the roots invariant, threaded through
  the descents, and the chain operations the case analysis still needs.

  `BC.Proofs.SubtypeTRoots` defines `comp₁` as `Roots.npromo` of a carried list
  of roots and `GenChain.Rooted` as the invariant that ties the two together.
  What the construction needs from every descent is one clause: *the chain it
  produces is still covered by the same roots*.  Rather than adding that clause
  to each of the 165 declarations of `BC.Proofs.Transitivity.Step` — which would be a
  rewrite of that module — it is stated here, once, as a relation between two
  chains:

      c'.Covered c  ↔  every derivation `c'` holds is covered by `c.roots`

  `GenChain.Rooted.of_covered` then transfers the invariant, and `Covered` is
  reflexive and transitive, so a descent composed with a normalisation is again
  a `Covered`.  This is the additive form of §55.7 of
  `reports/report-main-subtype-trans-height-bound.md`.

  It also holds `GenChain.unsnoc`, which the five right-end views need: they are
  stated on a single `SubtypeT`, i.e. on the chain's *last* element, and nothing
  reached it before.
-/
import BorrowCheck.BC.Proofs.Transitivity.Step.Normalise
import BorrowCheck.BC.Proofs.Transitivity.Step.Shapes
import BorrowCheck.BC.Proofs.Transitivity.Step.Forget
import BorrowCheck.BC.Proofs.Transitivity.Step.Adt
import BorrowCheck.BC.Proofs.Transitivity.Step.Loans
import BorrowCheck.BC.Proofs.Transitivity.Step.Fields
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTRoots

namespace BorrowCheck.BC

/-! ## Covering, composed

`Roots.Covers` is not transitive as stated — it relates a list to a single root.
What makes the invariant compose is that covering *by a list that is itself
covered* is again covering, which is `Roots.Covers.bind`. -/

/-! ## A descent's roots obligation

`Covered` is exactly what a descent owes.  It says nothing about the measure —
that is the business of `Descends` / `MLe`, which `BC.Proofs.Transitivity.Step`
already proves — and it is *not* the subset relation: several descents build a
fresh premise-free derivation rather than returning a sub-derivation (§55.6), and
`Roots.Covers`'s first disjunct is what admits those. -/

/-- **What a descent owes the roots invariant**: everything the new chain holds
    is covered by what the old one held. -/
def GenChain.Covered {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p p' : Variance} {a b a' b' : Value} (c' : GenChain D Δ Γ' p' a' b')
    (c : GenChain D Δ Γ p a b) : Prop :=
  ∀ s ∈ c'.roots, Roots.Covers c.roots s

theorem GenChain.Covered.rfl {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b) : c.Covered c :=
  fun _ hs => Roots.Covers.refl hs

theorem GenChain.Covered.trans {D : DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' Γ'' : LftCtx} {p p' p'' : Variance} {a b a' b' a'' b'' : Value}
    {c'' : GenChain D Δ Γ'' p'' a'' b''} {c' : GenChain D Δ Γ' p' a' b'}
    {c : GenChain D Δ Γ p a b} (h : c''.Covered c') (h' : c'.Covered c) :
    c''.Covered c :=
  fun s hs => (h s hs).bind h'

/-- **The invariant transfers along a descent.**  This is what makes `comp₁` the
    *same number* on both sides of an ordinary descent: the root list does not
    move. -/
theorem GenChain.Rooted.of_covered {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p p' : Variance} {a b a' b' : Value} {c : GenChain D Δ Γ p a b}
    {c' : GenChain D Δ Γ' p' a' b'} {rs : List (Root D Δ)} (h : c.Rooted rs)
    (hc : c'.Covered c) : c'.Rooted rs :=
  fun s hs => (hc s hs).bind h

/-- A chain built out of roots the old chain held is covered by it — the common
    shape when a descent's answer is assembled from sub-chains. -/
theorem GenChain.Covered.of_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p p' : Variance} {a b a' b' : Value} {c' : GenChain D Δ Γ' p' a' b'}
    {c : GenChain D Δ Γ p a b} (h : c'.roots ⊆ c.roots) : c'.Covered c :=
  fun _ hs => Roots.Covers.refl (h hs)

/-! ## Weakening the lifetime context

`Subtype-MutableLoan-Right` states its subtyping premise at `Γ.kill α` and
`Forgettable-MutableBorrow` states its at `Γ.kill β`, so peeling either moves the
**rest of the chain** with `GenChain.mono`.  Every derivation the chain holds is
then replaced by its weakening, which is a premise of nothing and is not
node-free, so neither disjunct of `Roots.Covers` reached it before
`Root.Desc.monoSub` / `.monoForget` were added
(`BC.Proofs.SubtypeTRoots`).  With them, weakening is `Covered`, and it costs
nothing: `SubtypeT.npromo_mono` makes the charge *equal*, not merely smaller. -/

/-- Membership-wise covering for an indexed family of root lists. -/
theorem Roots.ofFamL_covered {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ (n : Nat) (f g : (i : Nat) → i < n → List (Root D Δ)),
      (∀ i hi, ∀ s ∈ f i hi, Roots.Covers (g i hi) s) →
      ∀ s ∈ Roots.ofFamL n f, Roots.Covers (Roots.ofFamL n g) s
  | 0, _, _, _, _, hs => by simp only [Roots.ofFamL, List.not_mem_nil] at hs
  | n + 1, f, g, h, s, hs => by
      simp only [Roots.ofFamL, List.mem_append] at hs
      rcases hs with hs | hs
      · refine (h n (Nat.lt_succ_self n) s hs).mono ?_
        intro x hx
        simp only [Roots.ofFamL, List.mem_append]
        exact Or.inl hx
      · refine (Roots.ofFamL_covered n (fun i hi => f i (Nat.lt_succ_of_lt hi))
          (fun i hi => g i (Nat.lt_succ_of_lt hi))
          (fun i hi => h i (Nat.lt_succ_of_lt hi)) s hs).mono ?_
        intro x hx
        simp only [Roots.ofFamL, List.mem_append]
        exact Or.inr hx

/-- A weakened variance-indexed premise is covered by the original. -/
theorem SubtypeVT.ofV_mono_covered {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) (hΓ : Ctx.Le Γ Γ') :
    ∀ s ∈ Root.ofV (h.mono hΓ), Roots.Covers (Root.ofV h) s := by
  cases h with
  | covariant h₀ =>
      intro s hs
      simp only [SubtypeVT.mono, Root.ofV, List.mem_cons, List.not_mem_nil,
        or_false] at hs
      subst hs
      exact Or.inr ⟨Root.sub h₀, by simp only [Root.ofV, List.mem_cons, List.not_mem_nil,
        or_false], Root.Desc.monoSub hΓ (.refl _)⟩
  | contravariant h₀ =>
      intro s hs
      simp only [SubtypeVT.mono, Root.ofV, List.mem_cons, List.not_mem_nil,
        or_false] at hs
      subst hs
      exact Or.inr ⟨Root.sub h₀, by simp only [Root.ofV, List.mem_cons, List.not_mem_nil,
        or_false], Root.Desc.monoSub hΓ (.refl _)⟩
  | invariant h₀ h₁ =>
      intro s hs
      simp only [SubtypeVT.mono, Root.ofV, List.mem_cons, List.not_mem_nil,
        or_false] at hs
      rcases hs with hs | hs <;> subst hs
      · exact Or.inr ⟨Root.sub h₀, by simp only [Root.ofV, List.mem_cons,
          List.not_mem_nil, or_false, true_or], Root.Desc.monoSub hΓ (.refl _)⟩
      · exact Or.inr ⟨Root.sub h₁, by simp only [Root.ofV, List.mem_cons,
          List.not_mem_nil, or_false, or_true], Root.Desc.monoSub hΓ (.refl _)⟩

/-- A weakened element is covered by the element it came from. -/
theorem Gen.mono_covered {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) (hΓ : Ctx.Le Γ Γ') :
    ∀ s ∈ (g.mono hΓ).roots, Roots.Covers g.roots s := by
  induction g with
  | base h =>
      simp only [Gen.mono, Gen.roots]
      exact h.ofV_mono_covered hΓ
  | subst _ _ _ _ _ _ _ _ _ _ _ _ ps =>
      simp only [Gen.mono, Gen.roots]
      exact Roots.ofFamL_covered _ _ _
        fun i hi => (ps i hi).ofV_mono_covered hΓ
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      intro s hs
      simp only [Gen.mono, Gen.roots, List.not_mem_nil] at hs
  | flip _ ih =>
      simp only [Gen.mono, Gen.roots]
      exact ih
  | both _ _ ih ih' =>
      intro s hs
      simp only [Gen.mono, Gen.roots, List.mem_append] at hs
      rcases hs with hs | hs
      · refine (ih s hs).mono ?_
        intro x hx
        simp only [Gen.roots, List.mem_append]
        exact Or.inl hx
      · refine (ih' s hs).mono ?_
        intro x hx
        simp only [Gen.roots, List.mem_append]
        exact Or.inr hx

/-- **Weakening a chain is a descent as far as the roots are concerned.**  This
    is what the loan-introduction cases and `forgetBack`'s mutable-borrow case
    need: they state their premise at `Γ.kill α` and carry the rest of the chain
    across with `GenChain.mono`. -/
theorem GenChain.mono_covered {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b) (hΓ : Ctx.Le Γ Γ') :
    (c.mono hΓ).Covered c := by
  induction c with
  | single g =>
      simp only [GenChain.mono]
      exact g.mono_covered hΓ
  | cons g _ ih =>
      intro s hs
      simp only [GenChain.mono, GenChain.roots, List.mem_append] at hs
      rcases hs with hs | hs
      · refine (g.mono_covered hΓ s hs).mono ?_
        intro x hx
        simp only [GenChain.roots, List.mem_append]
        exact Or.inl hx
      · refine (ih s hs).mono ?_
        intro x hx
        simp only [GenChain.roots, List.mem_append]
        exact Or.inr hx

/-! ## Splitting off the last element

The five *total* right-end views — `SubtypeT.mutLoanRightView`,
`shrLoanRightView`, `mutBorrowRightView`, `shrBorrowRightView`, `botRightView` —
are stated on a single `SubtypeT`, so the loan / borrow / `⊥` cases of the
construction have to reach the chain's **last** element.  `unsnoc` is that
access.

It is measure-preserving *on the nose*: nothing is built and nothing is dropped,
so all three components split exactly, and the roots split exactly too.  The
`⊕'` is unavoidable — `GenChain` has no empty chain, so a one-element chain has
no init — and the left branch carries the same three equalities so that the
recursive step can use them. -/

/-- The chain's init, its last element, and the three measure equalities.

    A structure rather than a nest of `PSigma`s (gotcha 13 of §45.4), and
    parameterised by the measure components as plain `Nat`s rather than by the
    parent chain, so that a caller that has already rewritten its measure can
    still use it. -/
structure Unsnoc (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p : Variance)
    (a b : Value) (n d m : Nat) (rs : List (Root D Δ)) : Type where
  /-- The value the init chain ends at. -/
  mid : Value
  /-- Everything but the last element. -/
  init : GenChain D Δ Γ p a mid
  /-- The last element. -/
  last : Gen D Δ Γ p mid b
  /-- `comp₁` splits exactly. -/
  hnpromo : init.npromoAt + last.npromoAt = n
  /-- `comp₂` splits exactly. -/
  hdecl : init.decl + last.declSize = d
  /-- `comp₃` splits exactly. -/
  hmass : init.mass + last.mass = m
  /-- …and so do the roots. -/
  hroots : init.roots ++ last.roots = rs

/-- **Splitting a chain's last element off.**  `.inl` when the chain has exactly
    one element, in which case that element *is* the whole chain and carries its
    measure; `.inr` otherwise.

    A plain structural recursion: `single g ↦ .inl g`, `cons g c ↦` recurse and
    put `g` back on the front of the init. -/
noncomputable def GenChain.unsnoc {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : {a b : Value} → (c : GenChain D Δ Γ p a b) →
    { g : Gen D Δ Γ p a b //
        g.npromoAt = c.npromoAt ∧ g.declSize = c.decl ∧ g.mass = c.mass ∧
          g.roots = c.roots } ⊕'
      Unsnoc D Δ Γ p a b c.npromoAt c.decl c.mass c.roots
  | _, _, .single g => .inl ⟨g, _root_.rfl, _root_.rfl, _root_.rfl, _root_.rfl⟩
  | _, _, .cons g t =>
      match t.unsnoc with
      | .inl w =>
          .inr { mid := _, init := .single g, last := w.1
                 hnpromo := by
                   simp only [GenChain.npromoAt, w.2.1]
                 hdecl := by
                   simp only [GenChain.decl, w.2.2.1]
                 hmass := by
                   simp only [GenChain.mass, w.2.2.2.1]
                 hroots := by
                   simp only [GenChain.roots, w.2.2.2.2] }
      | .inr v =>
          .inr { mid := v.mid, init := .cons g v.init, last := v.last
                 hnpromo := by
                   have h := v.hnpromo
                   simp only [GenChain.npromoAt]
                   omega
                 hdecl := by
                   have h := v.hdecl
                   simp only [GenChain.decl]
                   omega
                 hmass := by
                   have h := v.hmass
                   simp only [GenChain.mass]
                   omega
                 hroots := by
                   have h := v.hroots
                   simp only [GenChain.roots, ← h, List.append_assoc] }


/-! ## The state, and what a descent does to it

`RootedChain` is `GenChain` plus the roots that cover it, and `comp₁` reads the
roots rather than the chain.  An **ordinary descent keeps the root list**, so it
is `RootedChain.descend`: the new state is the descended chain with the *same*
roots, and its `comp₁` is literally the same number.  That is what
`Descends.reroot` / `MLe.reroot` (`BC.Proofs.SubtypeTRoots`) exploit.

⚠ There is deliberately **no `MLt.reroot`**, and there cannot be: `MLt` allows
`comp₁` to be the thing that dropped, in which case it says nothing at all about
`comp₂` and `comp₃`, so it does not survive being re-read at a common `comp₁`.
Only `Descends` and `MLe` — both of which constrain `comp₂`/`comp₃`
unconditionally — reroot.  The one step that moves `comp₁` is block birth, and it
is ordered by `RootedChain.measure_lt_of_roots_lt` instead. -/

/-- **Taking a descent on the state.**  The chain moves, the roots do not. -/
noncomputable def RootedChain.descend {D : DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {p p' : Variance} {a b a' b' : Value}
    (s : RootedChain D Δ Γ p a b) (c' : GenChain D Δ Γ' p' a' b')
    (h : c'.Covered s.chain) : RootedChain D Δ Γ' p' a' b' where
  chain := c'
  roots := s.roots
  rooted := s.rooted.of_covered h

@[simp] theorem RootedChain.measure_descend {D : DeclCtx} {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {p p' : Variance} {a b a' b' : Value}
    (s : RootedChain D Δ Γ p a b) (c' : GenChain D Δ Γ' p' a' b')
    (h : c'.Covered s.chain) :
    (s.descend c' h).measure = (Roots.npromo s.roots, c'.decl, c'.mass) := rfl

/-- **An ordinary descent orders the recursion.**  `comp₁` is the same number on
    both sides, so the `Descends` the descent already proved — composed with the
    `MLe` normalisation produced — is the whole decrease. -/
theorem RootedChain.mlt_of_descends {k d d' m m' n n' : Nat}
    (h : Descends (n', d', m') (n, d, m)) : MLt (k, d', m') (k, d, m) :=
  (Descends.reroot h k).toMLt

/-- **The decrease every recursive call of `composeFuel` exhibits.**  A descent
    against the *normalised* chain, composed with the normalisation's own `MLe`,
    both re-read at the state's `comp₁` — which does not move, because an
    ordinary descent keeps the root list. -/
theorem RootedChain.mlt_of_descends_normalised {k : Nat}
    {d₀ d₁ d₂ m₀ m₁ m₂ n₀ n₁ n₂ : Nat}
    (hd : Descends (n₂, d₂, m₂) (n₁, d₁, m₁))
    (hn : MLe (n₁, d₁, m₁) (n₀, d₀, m₀)) : MLt (k, d₂, m₂) (k, d₀, m₀) :=
  Descends.trans_MLe (Descends.reroot hd k) (MLe.reroot hn k)

/-! ## What `unsnoc` gives the invariant

Both halves are covered by the chain they came from, since the root list splits
exactly.  Neither is a `Covers`-with-content — this is the plain subset case. -/

theorem Unsnoc.init_covered {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ₀ : LftCtx}
    {p p₀ : Variance} {a b a₀ b₀ : Value} {n d m : Nat} {rs : List (Root D Δ)}
    (w : Unsnoc D Δ Γ p a b n d m rs) {c : GenChain D Δ Γ₀ p₀ a₀ b₀}
    (hrs : rs = c.roots) : w.init.Covered c := by
  refine GenChain.Covered.of_subset ?_
  intro x hx
  rw [← hrs, ← w.hroots]
  simp only [List.mem_append]
  exact Or.inl hx

theorem Unsnoc.last_covered {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ₀ : LftCtx}
    {p p₀ : Variance} {a b a₀ b₀ : Value} {n d m : Nat} {rs : List (Root D Δ)}
    (w : Unsnoc D Δ Γ p a b n d m rs) {c : GenChain D Δ Γ₀ p₀ a₀ b₀}
    (hrs : rs = c.roots) :
    ∀ s ∈ w.last.roots, Roots.Covers c.roots s := by
  intro x hx
  refine Roots.Covers.refl ?_
  rw [← hrs, ← w.hroots]
  simp only [List.mem_append]
  exact Or.inr hx

/-! ## Where the box and tuple obligations went

`SubtypeT.descBox_covered`, `SubtypeVT.descBox_covered` and their tuple
counterparts were first developed here, externally.  They now live in
`BC.Proofs.Transitivity.Step` beside the descents they are about, because
`Gen.baseBox` / `Gen.baseTuple` / `Gen.asBox?` / `Gen.asTuple?` carry the
obligation *inside* their postconditions and so need them earlier in the import
order.  See §8 of `reports/report-trans-proof-agent.md`. -/

end BorrowCheck.BC
