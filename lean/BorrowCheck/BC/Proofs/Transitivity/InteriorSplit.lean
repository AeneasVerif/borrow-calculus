import BorrowCheck.BC.Proofs.Transitivity.Step.LoansFlipChain
-- ⭐ for `GenChain.asMutLoanRight?` (the killed-context prefix reader) and
-- `Ctx.Le.kill_dead`; `MutLoanRight.lean` imports only `GenNodes`, so no cycle.
import BorrowCheck.BC.Proofs.Transitivity.MutLoanRight

/-! # Interior chain splits

Position-independent splits shared by direct interior composition arms.
-/

namespace BorrowCheck.BC

/-- A nonempty prefix and suffix decomposition carrying an arbitrary reader on
the prefix. -/
structure GenChain.InteriorSplit {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value}
    (P : {x y : Value} → GenChain D Δ Γ p x y → Prop)
    (c : GenChain D Δ Γ p a b) where
  mid : Value
  left : GenChain D Δ Γ p a mid
  right : GenChain D Δ Γ p mid b
  whole : left.append right = c
  left_read : P left

/-- The shared mutable-borrow-prefix instantiation. -/
abbrev GenChain.MutBorrowBlkFFInteriorSplit
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} (c : GenChain D Δ Γ p a b) :=
  GenChain.InteriorSplit
    (fun q => (GenChain.asMutBorrowBlkFF? q).isSome = true) c

/-- A covariant prefix on which the extended mutable-loan end reader fires. -/
abbrev GenChain.MutLoanSameInteriorSplit
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (c : GenChain D Δ Γ .covariant a b) :=
  GenChain.InteriorSplit
    (fun q => (GenChain.asMutLoanSame? q).isSome = true) c

/-- The two view certificates for the interior mutable-loan-block descent:
the prefix loses its final loan introduction/block and the suffix descends
structurally through the mutable loan. -/
structure GenChain.MutLoanSameInteriorData
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (c : GenChain D Δ Γ .covariant a b) where
  split : c.MutLoanSameInteriorSplit
  right_read : split.right.asMutLoan?.isSome = true

namespace GenChain.MutLoanSameInteriorData

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
  {a b : Value} {c : GenChain D Δ Γ .covariant a b}

noncomputable def leftPayload (d : c.MutLoanSameInteriorData) :=
  d.split.left.asMutLoanSame?.get d.split.left_read

theorem leftPayload_mem (d : c.MutLoanSameInteriorData) :
    d.leftPayload ∈ d.split.left.asMutLoanSame? :=
  Option.get_mem _

noncomputable def rightPayload (d : c.MutLoanSameInteriorData) :=
  d.split.right.asMutLoan?.get d.right_read

theorem rightPayload_mem (d : c.MutLoanSameInteriorData) :
    d.rightPayload ∈ d.split.right.asMutLoan? :=
  Option.get_mem _

theorem content_eq (d : c.MutLoanSameInteriorData) :
    d.rightPayload.2.1 = d.leftPayload.2.1 := by
  have h := d.rightPayload.2.2.2.2.1.down.symm.trans
    d.leftPayload.2.2.2.1.down
  rw [Value.mutLoan.injEq] at h
  exact h.2

/-- The one recursive child: prefix content followed by suffix content. -/
noncomputable def child (d : c.MutLoanSameInteriorData) :
    GenChain D Δ Γ .covariant a d.rightPayload.2.2.2.1 :=
  d.leftPayload.2.2.2.2.1.append
    (GenChain.castLeft d.content_eq
      d.rightPayload.2.2.2.2.2.2.2.1).1

end GenChain.MutLoanSameInteriorData

/-! ## The loan-CANCELLATION suffix views

`GenChain.asMutLoanDeadLeft?` is a pure head-read: it fires only when the very
first element is a dead-loan elimination.  The views below scan forward through
a run of structural mutable and shared loan elements — comparisons and `subst`
blocks alike, since `Gen.asMutLoanBlk?` reads a block whose declared type is a
loan — and fire when that run ends in the elimination.  They are strictly wider
than the head-reads (`asMutLoanRunDeadLeft?_isSome_of_head` below).

The payload is the elimination's content chain preceded by the run's content
chains, so the whole view already runs from the run's *content* to the chain's
own right endpoint.  No lifetime bound survives the elimination, so — unlike
`asMutLoan?` — the view carries no `LftComp`. -/

/-- **A run of structural mutable loans ending in a dead-loan elimination.** -/
noncomputable def GenChain.asMutLoanRunDeadLeft? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} : {a b : Value} → (c : GenChain D Δ Γ p a b) →
    Option ((α : Option Lifetime) ×' (τ : Value) ×'
      PLift (a = .mutLoan α τ) ×'
      { c' : GenChain D Δ Γ p τ b //
        Descends c'.measure c.measure ∧ c'.nodes.Sublist c.nodes })
  | _, _, .single g =>
      match g.asMutLoanDeadLeftFirst? with
      | none => none
      | some w =>
          some ⟨w.1, w.2.1, w.2.2.2.1, .single w.2.2.2.2.1,
            w.2.2.2.2.2.1, w.2.2.2.2.2.2⟩
  | _, _, .cons g t =>
      match g.asMutLoanDeadLeftFirst? with
      | some w =>
          some ⟨w.1, w.2.1, w.2.2.2.1, .cons w.2.2.2.2.1 t,
            Descends.consHead t w.2.2.2.2.2.1,
            by simp only [GenChain.nodes]
               exact append_sublist_append w.2.2.2.2.2.2
                 (List.Sublist.refl _)⟩
      | none =>
          match g.asMutLoanB?, t.asMutLoanRunDeadLeft? with
          | some w, some v => by
              have hmid : Value.mutLoan w.2.2.1 w.2.2.2.1
                  = Value.mutLoan v.1 v.2.1 :=
                w.2.2.2.2.2.1.down.symm.trans v.2.2.1.down
              have hτ : w.2.2.2.1 = v.2.1 := by injection hmid
              exact some ⟨w.1, w.2.1, w.2.2.2.2.1,
                .cons w.2.2.2.2.2.2.2.1
                  (GenChain.castLeft hτ.symm v.2.2.2.1).1,
                by simp only [GenChain.measure_cons,
                     (GenChain.castLeft hτ.symm v.2.2.2.1).2.1]
                   exact Descends.add w.2.2.2.2.2.2.2.2.1 v.2.2.2.2.1,
                by simp only [GenChain.nodes,
                     (GenChain.castLeft hτ.symm v.2.2.2.1).2.2]
                   exact append_sublist_append w.2.2.2.2.2.2.2.2.2
                     v.2.2.2.2.2⟩
          | _, _ => none

/-- **A run of structural shared loans ending in a dead-loan elimination.** -/
noncomputable def GenChain.asShrLoanRunDeadLeft? {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {p : Variance} : {a b : Value} → (c : GenChain D Δ Γ p a b) →
    Option ((α : Option Lifetime) ×' (τ : Value) ×'
      PLift (a = .shrLoan α τ) ×'
      { c' : GenChain D Δ Γ p τ b //
        Descends c'.measure c.measure ∧ c'.nodes.Sublist c.nodes })
  | _, _, .single g =>
      match g.asShrLoanDeadLeftFirst? with
      | none => none
      | some w =>
          some ⟨w.1, w.2.1, w.2.2.2.1, .single w.2.2.2.2.1,
            w.2.2.2.2.2.1, w.2.2.2.2.2.2⟩
  | _, _, .cons g t =>
      match g.asShrLoanDeadLeftFirst? with
      | some w =>
          some ⟨w.1, w.2.1, w.2.2.2.1, .cons w.2.2.2.2.1 t,
            Descends.consHead t w.2.2.2.2.2.1,
            by simp only [GenChain.nodes]
               exact append_sublist_append w.2.2.2.2.2.2
                 (List.Sublist.refl _)⟩
      | none =>
          match g.asShrLoanB?, t.asShrLoanRunDeadLeft? with
          | some w, some v => by
              have hmid : Value.shrLoan w.2.2.1 w.2.2.2.1
                  = Value.shrLoan v.1 v.2.1 :=
                w.2.2.2.2.2.1.down.symm.trans v.2.2.1.down
              have hτ : w.2.2.2.1 = v.2.1 := by injection hmid
              exact some ⟨w.1, w.2.1, w.2.2.2.2.1,
                .cons w.2.2.2.2.2.2.2.1
                  (GenChain.castLeft hτ.symm v.2.2.2.1).1,
                by simp only [GenChain.measure_cons,
                     (GenChain.castLeft hτ.symm v.2.2.2.1).2.1]
                   exact Descends.add w.2.2.2.2.2.2.2.2.1 v.2.2.2.2.1,
                by simp only [GenChain.nodes,
                     (GenChain.castLeft hτ.symm v.2.2.2.1).2.2]
                   exact append_sublist_append w.2.2.2.2.2.2.2.2.2
                     v.2.2.2.2.2⟩
          | _, _ => none

/-- Shared-loan mirror of `MutLoanSameInteriorSplit`. -/
abbrev GenChain.ShrLoanRightInteriorSplit
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (c : GenChain D Δ Γ .covariant a b) :=
  GenChain.InteriorSplit
    (fun q => (GenChain.asShrLoanRight? q).isSome = true) c

structure GenChain.ShrLoanRightInteriorData
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (c : GenChain D Δ Γ .covariant a b) where
  split : c.ShrLoanRightInteriorSplit
  right_read : split.right.asShrLoan?.isSome = true

namespace GenChain.ShrLoanRightInteriorData

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
  {a b : Value} {c : GenChain D Δ Γ .covariant a b}

noncomputable def leftPayload (d : c.ShrLoanRightInteriorData) :=
  d.split.left.asShrLoanRight?.get d.split.left_read

theorem leftPayload_mem (d : c.ShrLoanRightInteriorData) :
    d.leftPayload ∈ d.split.left.asShrLoanRight? :=
  Option.get_mem _

noncomputable def rightPayload (d : c.ShrLoanRightInteriorData) :=
  d.split.right.asShrLoan?.get d.right_read

theorem rightPayload_mem (d : c.ShrLoanRightInteriorData) :
    d.rightPayload ∈ d.split.right.asShrLoan? :=
  Option.get_mem _

theorem content_eq (d : c.ShrLoanRightInteriorData) :
    d.rightPayload.2.1 = d.leftPayload.2.1 := by
  have h := d.rightPayload.2.2.2.2.1.down.symm.trans
    d.leftPayload.2.2.2.1.down
  rw [Value.shrLoan.injEq] at h
  exact h.2

noncomputable def child (d : c.ShrLoanRightInteriorData) :
    GenChain D Δ Γ .covariant a d.rightPayload.2.2.2.1 :=
  d.leftPayload.2.2.2.2.1.append
    (GenChain.castLeft d.content_eq
      d.rightPayload.2.2.2.2.2.2.2.1).1

end GenChain.ShrLoanRightInteriorData

/-! ## The interior loan-cancellation data

The prefix ends in a loan introduction (possibly followed by one block, via the
extended end reader) and the suffix is a loan run closed by a dead-loan
elimination.  Both content children run to the *same* value — the loan's
content, read off the shared midpoint — so their append is a chain with the
**parent's own endpoints**: this descent rewrites rather than descends, exactly
as `asLoanCancel?` does. -/

/-- The head-read is subsumed: a chain whose first element is a dead mutable-loan
elimination is a zero-length run followed by that elimination. -/
theorem GenChain.asMutLoanRunDeadLeft?_isSome_of_head {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) (h : c.asMutLoanDeadLeft?.isSome = true) :
    c.asMutLoanRunDeadLeft?.isSome = true := by
  cases c with
  | single g =>
      cases hg : g.asMutLoanDeadLeftFirst? with
      | none =>
          simp only [GenChain.asMutLoanDeadLeft?, hg,
            Option.isSome_none] at h
          exact Bool.noConfusion h
      | some w => simp only [GenChain.asMutLoanRunDeadLeft?, hg, Option.isSome_some]
  | cons g t =>
      cases hg : g.asMutLoanDeadLeftFirst? with
      | none =>
          simp only [GenChain.asMutLoanDeadLeft?, hg,
            Option.isSome_none] at h
          exact Bool.noConfusion h
      | some w => simp only [GenChain.asMutLoanRunDeadLeft?, hg, Option.isSome_some]

theorem GenChain.asShrLoanRunDeadLeft?_isSome_of_head {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {a b : Value}
    (c : GenChain D Δ Γ p a b) (h : c.asShrLoanDeadLeft?.isSome = true) :
    c.asShrLoanRunDeadLeft?.isSome = true := by
  cases c with
  | single g =>
      cases hg : g.asShrLoanDeadLeftFirst? with
      | none =>
          simp only [GenChain.asShrLoanDeadLeft?, hg,
            Option.isSome_none] at h
          exact Bool.noConfusion h
      | some w => simp only [GenChain.asShrLoanRunDeadLeft?, hg, Option.isSome_some]
  | cons g t =>
      cases hg : g.asShrLoanDeadLeftFirst? with
      | none =>
          simp only [GenChain.asShrLoanDeadLeft?, hg,
            Option.isSome_none] at h
          exact Bool.noConfusion h
      | some w => simp only [GenChain.asShrLoanRunDeadLeft?, hg, Option.isSome_some]

/-- The mutable interior loan-cancellation certificate. -/
structure GenChain.MutLoanCancelInteriorData
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (c : GenChain D Δ Γ .covariant a b) where
  split : c.MutLoanSameInteriorSplit
  right_read : split.right.asMutLoanRunDeadLeft?.isSome = true

namespace GenChain.MutLoanCancelInteriorData

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
  {a b : Value} {c : GenChain D Δ Γ .covariant a b}

noncomputable def leftPayload (d : c.MutLoanCancelInteriorData) :=
  d.split.left.asMutLoanSame?.get d.split.left_read

theorem leftPayload_mem (d : c.MutLoanCancelInteriorData) :
    d.leftPayload ∈ d.split.left.asMutLoanSame? :=
  Option.get_mem _

noncomputable def rightPayload (d : c.MutLoanCancelInteriorData) :=
  d.split.right.asMutLoanRunDeadLeft?.get d.right_read

theorem rightPayload_mem (d : c.MutLoanCancelInteriorData) :
    d.rightPayload ∈ d.split.right.asMutLoanRunDeadLeft? :=
  Option.get_mem _

theorem content_eq (d : c.MutLoanCancelInteriorData) :
    d.rightPayload.2.1 = d.leftPayload.2.1 := by
  have h := d.rightPayload.2.2.1.down.symm.trans
    d.leftPayload.2.2.2.1.down
  rw [Value.mutLoan.injEq] at h
  exact h.2

/-- The one recursive child — the parent's own endpoints. -/
noncomputable def child (d : c.MutLoanCancelInteriorData) :
    GenChain D Δ Γ .covariant a b :=
  d.leftPayload.2.2.2.2.1.append
    (GenChain.castLeft d.content_eq d.rightPayload.2.2.2.1).1

end GenChain.MutLoanCancelInteriorData

/-- The shared interior loan-cancellation certificate. -/
structure GenChain.ShrLoanCancelInteriorData
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (c : GenChain D Δ Γ .covariant a b) where
  split : c.ShrLoanRightInteriorSplit
  right_read : split.right.asShrLoanRunDeadLeft?.isSome = true

namespace GenChain.ShrLoanCancelInteriorData

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
  {a b : Value} {c : GenChain D Δ Γ .covariant a b}

noncomputable def leftPayload (d : c.ShrLoanCancelInteriorData) :=
  d.split.left.asShrLoanRight?.get d.split.left_read

theorem leftPayload_mem (d : c.ShrLoanCancelInteriorData) :
    d.leftPayload ∈ d.split.left.asShrLoanRight? :=
  Option.get_mem _

noncomputable def rightPayload (d : c.ShrLoanCancelInteriorData) :=
  d.split.right.asShrLoanRunDeadLeft?.get d.right_read

theorem rightPayload_mem (d : c.ShrLoanCancelInteriorData) :
    d.rightPayload ∈ d.split.right.asShrLoanRunDeadLeft? :=
  Option.get_mem _

theorem content_eq (d : c.ShrLoanCancelInteriorData) :
    d.rightPayload.2.1 = d.leftPayload.2.1 := by
  have h := d.rightPayload.2.2.1.down.symm.trans
    d.leftPayload.2.2.2.1.down
  rw [Value.shrLoan.injEq] at h
  exact h.2

noncomputable def child (d : c.ShrLoanCancelInteriorData) :
    GenChain D Δ Γ .covariant a b :=
  d.leftPayload.2.2.2.2.1.append
    (GenChain.castLeft d.content_eq d.rightPayload.2.2.2.1).1

end GenChain.ShrLoanCancelInteriorData

/-- The killed-context mirror: a covariant prefix on which the `mutLoanRight`
end reader fires.  ⚠ Its content child lives at `Γ.kill α`, not `Γ` — which is
why this family needed the dead-lifetime transport below. -/
abbrev GenChain.MutLoanRightInteriorSplit
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (c : GenChain D Δ Γ .covariant a b) :=
  GenChain.InteriorSplit
    (fun q => (GenChain.asMutLoanRight? q).isSome = true) c

/-- The `Subtype-MutableLoan-Right` interior loan-cancellation certificate.

⭐ **The `dead` field is what makes this splice-free.**  `asMutLoanRight?`'s
content child is stated at `Γ.kill α`, and `Ctx.Le.kill_self` only weakens
`Γ → Γ.kill α`.  The transport that is actually needed runs the other way, and
`Ctx.Le.kill_dead : LftDead Γ α → Ctx.Le (Γ.kill α) Γ` supplies it — so no
forgettability transport, no `FrozenGC.splice?`, and no `GCForgetRec` is
involved.

⚠ The deadness is not an extra assumption about the world: in this family the
terminal elimination carries `LftDead Γ α_end`, and every element of the loan run
exports `LftComp Γ p.reverse α β` (at covariant, `LftLe Γ α β`), so
`LftDead.leDead` walks deadness backwards along the run to the head
(`Block1LoanCancelClosure.lftDead_of_asMutLoanRunDeadLeft?`).  It is carried as a
field because the run view does not export it.

⭐ **It is stated at the RUN's `α`, not the head's.**  The two are equal
(`alpha_eq`), but the run side is the one that survives `cons` untouched — which
is what makes `W6Escape` closed under prefixing without any transport. -/
structure GenChain.MutLoanRightCancelInteriorData
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a b : Value} (c : GenChain D Δ Γ .covariant a b) where
  split : c.MutLoanRightInteriorSplit
  right_read : split.right.asMutLoanRunDeadLeft?.isSome = true
  dead : LftDead Γ (split.right.asMutLoanRunDeadLeft?.get right_read).1

namespace GenChain.MutLoanRightCancelInteriorData

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
  {a b : Value} {c : GenChain D Δ Γ .covariant a b}

noncomputable def leftPayload (d : c.MutLoanRightCancelInteriorData) :=
  d.split.left.asMutLoanRight?.get d.split.left_read

theorem leftPayload_mem (d : c.MutLoanRightCancelInteriorData) :
    d.leftPayload ∈ d.split.left.asMutLoanRight? :=
  Option.get_mem _

noncomputable def rightPayload (d : c.MutLoanRightCancelInteriorData) :=
  d.split.right.asMutLoanRunDeadLeft?.get d.right_read

theorem rightPayload_mem (d : c.MutLoanRightCancelInteriorData) :
    d.rightPayload ∈ d.split.right.asMutLoanRunDeadLeft? :=
  Option.get_mem _

theorem content_eq (d : c.MutLoanRightCancelInteriorData) :
    d.rightPayload.2.1 = d.leftPayload.2.1 := by
  have h := d.rightPayload.2.2.1.down.symm.trans
    d.leftPayload.2.2.2.1.down
  rw [Value.mutLoan.injEq] at h
  exact h.2

/-- The run's loan lifetime **is** the head's: both name the split's midpoint. -/
theorem alpha_eq (d : c.MutLoanRightCancelInteriorData) :
    d.rightPayload.1 = d.leftPayload.1 := by
  have h := d.rightPayload.2.2.1.down.symm.trans
    d.leftPayload.2.2.2.1.down
  rw [Value.mutLoan.injEq] at h
  exact h.1

/-- The deadness, read at the head's lifetime. -/
theorem deadLeft (d : c.MutLoanRightCancelInteriorData) :
    LftDead Γ d.leftPayload.1 :=
  d.alpha_eq ▸ d.dead

/-- The one recursive child — the parent's own endpoints, after transporting the
killed-context prefix child back to `Γ`. -/
noncomputable def child (d : c.MutLoanRightCancelInteriorData) :
    GenChain D Δ Γ .covariant a b :=
  (d.leftPayload.2.2.2.2.1.mono (Ctx.Le.kill_dead d.deadLeft)).append
    (GenChain.castLeft d.content_eq d.rightPayload.2.2.2.1).1

end GenChain.MutLoanRightCancelInteriorData

/-- ⛔ **The FROZEN W5 snapshot of the loan-cancellation sum.**

⚠ This type exists for one reason: `Block1HloanW5.W5Escape`,
`…LoanPrefixScanW5` and `…GateFreeLoanDichotomyW5` are the propositions the
**W6 refutation** (`Block1HloanClose.not_LoanPrefixScanW5` and its two
siblings) refutes, and a refutation is only a fact about the proposition *as it
stood*.  Widening the sum those statements mention would silently turn each
named negative fact into a claim about a **different, wider** proposition — and
in this case a false one, since the `mutRight` arm is precisely what serves the
W6 witness.

⇒ The escape-versioning discipline extends to the data: **W5 statements name
this frozen snapshot; the live sum below is free to grow.**  The two agree on
`child` (`child_toFull`), so nothing downstream is duplicated. -/
inductive GenChain.LoanCancelInteriorDataW5 {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Value} (c : GenChain D Δ Γ .covariant a b) : Type where
  | mutable (d : c.MutLoanCancelInteriorData) : c.LoanCancelInteriorDataW5
  | shared (d : c.ShrLoanCancelInteriorData) : c.LoanCancelInteriorDataW5

/-- The loan-cancellation certificates, as one **Type-level** sum: a
`Prop`-level `Or` could not be eliminated into the arm's `SubtypeVT` result.

⭐ `mutRight` is the **W6** widening: a `Subtype-MutableLoan-Right` head, whose
content child lives at `Γ.kill α` and is transported back by `Ctx.Le.kill_dead`.
It is splice-free and needs no `GCForgetRec`. -/
inductive GenChain.LoanCancelInteriorData {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {a b : Value} (c : GenChain D Δ Γ .covariant a b) : Type where
  | mutable (d : c.MutLoanCancelInteriorData) : c.LoanCancelInteriorData
  | shared (d : c.ShrLoanCancelInteriorData) : c.LoanCancelInteriorData
  | mutRight (d : c.MutLoanRightCancelInteriorData) : c.LoanCancelInteriorData

noncomputable def GenChain.LoanCancelInteriorData.child {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}
    {c : GenChain D Δ Γ .covariant a b} :
    c.LoanCancelInteriorData → GenChain D Δ Γ .covariant a b
  | .mutable d => d.child
  | .shared d => d.child
  | .mutRight d => d.child

noncomputable def GenChain.LoanCancelInteriorDataW5.child {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}
    {c : GenChain D Δ Γ .covariant a b} :
    c.LoanCancelInteriorDataW5 → GenChain D Δ Γ .covariant a b
  | .mutable d => d.child
  | .shared d => d.child

/-- The frozen snapshot injects into the live sum: the widening is **additive**,
so every W5 escape is still an escape. -/
def GenChain.LoanCancelInteriorDataW5.toFull {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}
    {c : GenChain D Δ Γ .covariant a b} :
    c.LoanCancelInteriorDataW5 → c.LoanCancelInteriorData
  | .mutable d => .mutable d
  | .shared d => .shared d

theorem GenChain.LoanCancelInteriorDataW5.child_toFull {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}
    {c : GenChain D Δ Γ .covariant a b} (d : c.LoanCancelInteriorDataW5) :
    d.toFull.child = d.child := by
  cases d with
  | mutable d => rfl
  | shared d => rfl
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.GenChain.InteriorSplit
#print axioms BorrowCheck.BC.GenChain.MutBorrowBlkFFInteriorSplit
#print axioms BorrowCheck.BC.GenChain.MutLoanSameInteriorSplit
#print axioms BorrowCheck.BC.GenChain.MutLoanSameInteriorData
#print axioms BorrowCheck.BC.GenChain.MutLoanSameInteriorData.child
#print axioms BorrowCheck.BC.GenChain.ShrLoanRightInteriorSplit
#print axioms BorrowCheck.BC.GenChain.ShrLoanRightInteriorData
#print axioms BorrowCheck.BC.GenChain.ShrLoanRightInteriorData.child
#print axioms BorrowCheck.BC.GenChain.asMutLoanRunDeadLeft?
#print axioms BorrowCheck.BC.GenChain.asShrLoanRunDeadLeft?
#print axioms BorrowCheck.BC.GenChain.asMutLoanRunDeadLeft?_isSome_of_head
#print axioms BorrowCheck.BC.GenChain.asShrLoanRunDeadLeft?_isSome_of_head
#print axioms BorrowCheck.BC.GenChain.MutLoanCancelInteriorData
#print axioms BorrowCheck.BC.GenChain.ShrLoanCancelInteriorData
#print axioms BorrowCheck.BC.GenChain.LoanCancelInteriorData.child
#print axioms BorrowCheck.BC.GenChain.LoanCancelInteriorDataW5
#print axioms BorrowCheck.BC.GenChain.LoanCancelInteriorDataW5.child
#print axioms BorrowCheck.BC.GenChain.LoanCancelInteriorDataW5.toFull
#print axioms BorrowCheck.BC.GenChain.LoanCancelInteriorDataW5.child_toFull
#print axioms BorrowCheck.BC.GenChain.MutLoanRightCancelInteriorData
#print axioms BorrowCheck.BC.GenChain.MutLoanRightCancelInteriorData.alpha_eq
#print axioms BorrowCheck.BC.GenChain.MutLoanRightCancelInteriorData.deadLeft
#print axioms BorrowCheck.BC.GenChain.MutLoanRightCancelInteriorData.child
end Audit
