/-
  BorrowCheck.LLBCA.Proofs.Typing.SizedValue — a derivation-size budget for
  LLBCα values.

  `transportSubtypeBackward` transports an LLBCα value along a BC subtyping
  derivation.  Its recursion has two dimensions that no single obvious measure
  dominates:

  * it recurses on the *premises* of the BC derivation, at the same or a smaller
    LLBCα value, and
  * at a virtual mutable loan it first *exposes* the loan — transporting the
    value it hides along the subtype chain the loan has stored — and then
    continues at the exposed value, which is neither a subvalue of the original
    nor related to the derivation being consumed.

  The original proof used `v.transportWork + bcValueWork τ'`, a measure that
  mentions the *size of the BC types*.  `Subtype-Trans` breaks it: composing
  `τ ≤ m ≤ τ'` costs `bcValueWork m`, and the intermediate `m` is unbounded.

  The fix is to measure *derivations* rather than types.  Derivation size is
  additive (`Subtype-Trans` has size `1 + n₀ + n₁`), so composing two transports
  stays inside the budget, and the intermediate type's cost is already accounted
  for inside the size of the derivation that produced it.

  `Value.SizedLe D Δ Γ v k` reads "`k` is a budget for `v`": it bounds the sizes
  of the subtyping derivations `v` stores, in the only place the transport ever
  recurses into them — the chain hidden by a virtual mutable loan.  Every other
  constructor simply passes the budget to its subvalues, so `SizedLe` is
  monotone and a budget always exists for a well-formed value.
-/
import BorrowCheck.BC.Proofs.SubtypeH
import BorrowCheck.LLBCA.Proofs.WellFormed

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! ### Sized subtype chains -/

/-- Size-indexed mirror of `subtypeSequence`: `n` bounds the total node count of
    the derivations witnessing the chain, with one unit charged per link so that
    the index also dominates the chain's length. -/
inductive subtypeSeqH (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    Nat → BC.Value → List BC.Value → Prop where
  | nil : ∀ {n : Nat} {τ : BC.Value}, subtypeSeqH D Δ Γ n τ []
  | cons : ∀ {n n₀ n₁ : Nat} {τ τ' : BC.Value} {τs : List BC.Value},
      BC.SubtypeH D Δ.toBC n₀ Γ τ τ' →
      subtypeSeqH D Δ Γ n₁ τ' τs →
      n₀ + n₁ + 1 ≤ n →
      subtypeSeqH D Δ Γ n τ (τ' :: τs)

theorem subtypeSeqH.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {n n' : Nat} {τ : BC.Value} {τs : List BC.Value}
    (h : subtypeSeqH D Δ Γ n τ τs) (hle : n ≤ n') :
    subtypeSeqH D Δ Γ n' τ τs := by
  cases h with
  | nil => exact .nil
  | cons hhd htl hsum => exact .cons hhd htl (by omega)

/-- A sized chain is a chain. -/
theorem subtypeSeqH.toSeq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {n : Nat} {τ : BC.Value} {τs : List BC.Value}
    (h : subtypeSeqH D Δ Γ n τ τs) : subtypeSequence D Δ Γ τ τs := by
  induction τs generalizing τ n with
  | nil => trivial
  | cons τ' τs ih =>
      cases h with
      | cons hhd htl _ => exact ⟨hhd.toSubtype, ih htl⟩

/-- Every chain has a size. -/
theorem subtypeSequence.exists_sized {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {τ : BC.Value} {τs : List BC.Value}
    (h : subtypeSequence D Δ Γ τ τs) :
    ∃ n, subtypeSeqH D Δ Γ n τ τs := by
  induction τs generalizing τ with
  | nil => exact ⟨0, .nil⟩
  | cons τ' τs ih =>
      obtain ⟨n₀, h₀⟩ := h.1.exists_sized
      obtain ⟨n₁, h₁⟩ := ih h.2
      exact ⟨n₀ + n₁ + 1, .cons h₀ h₁ (by omega)⟩

/-- Extending a sized chain by one link. -/
theorem subtypeSeqH.append_one {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {n m : Nat} {τ_f τ' : BC.Value} {τs : List BC.Value}
    (hseq : subtypeSeqH D Δ Γ n τ_f τs)
    (hsub : BC.SubtypeH D Δ.toBC m Γ (latestFuture τ_f τs) τ') :
    subtypeSeqH D Δ Γ (n + m + 1) τ_f (τs ++ [τ']) := by
  induction τs generalizing τ_f n with
  | nil => exact .cons hsub (.nil (n := 0)) (by omega)
  | cons τ τs ih =>
      cases hseq with
      | cons hhd htl hsum => exact .cons hhd (ih htl hsub) (by omega)

/-! ### Budgets for LLBCα values -/

mutual
/-- `v.SizedLe D Δ Γ k`: `k` is a derivation-size budget for `v`.

    The only informative clause is the one for a virtual mutable loan, whose
    hidden value and stored subtype chain the transport proof recurses into;
    it charges the budget for the value, for the chain, and — when the loan's
    fixed lifetime is dead, the only situation in which the loan is exposed —
    for the derivation linking the hidden value's own type to the chain's base,
    plus one unit for the link that exposing the loan prepends to the chain.
    Every other constructor just passes the budget down. -/
def Value.SizedLe (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    Value → Nat → Prop
  | .lit _, _ => True
  | .var _ v, k => v.SizedLe D Δ Γ k
  | .tuple vs, k => Values.SizedLe D Δ Γ vs k
  | .mutLoan _ _ _ _ _, _ => True
  | .mutBorrow _ _ _ _ v, k => v.SizedLe D Δ Γ k
  | .deadMutBorrow _ _ _ none, _ => True
  | .deadMutBorrow _ _ _ (some v), k => v.SizedLe D Δ Γ k
  | .virtualMutLoan α₀ _ v τ_f τs, k =>
      ∃ k₀ m₀ m, v.SizedLe D Δ Γ k₀ ∧
        (BC.LftDead Γ (some α₀) →
          ∀ τ_v, ToBC v τ_v → BC.SubtypeH D Δ.toBC m₀ Γ τ_v τ_f) ∧
        subtypeSeqH D Δ Γ m τ_f τs ∧
        k₀ + m₀ + m + 1 ≤ k
  | .fakeMutLoan _ v, k => v.SizedLe D Δ Γ k
  | .shrLoan _ _ v, k => v.SizedLe D Δ Γ k
  | .shrBorrow _ _ _ _ _ _, _ => True
  | .deadShrBorrow _ _ none, _ => True
  | .deadShrBorrow _ _ (some v), k => v.SizedLe D Δ Γ k
  | .box v, k => v.SizedLe D Δ Γ k
  | .adt _ _ _ _ _ _ _ vs, k => Values.SizedLe D Δ Γ vs k
  | .bot none _, _ => True
  | .bot (some v) _, k => v.SizedLe D Δ Γ k

def Values.SizedLe (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    List Value → Nat → Prop
  | [], _ => True
  | v :: vs, k => v.SizedLe D Δ Γ k ∧ Values.SizedLe D Δ Γ vs k
end

mutual
/-- A budget can always be raised. -/
theorem Value.SizedLe.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v : Value} {k k' : Nat} (h : v.SizedLe D Δ Γ k) (hle : k ≤ k') :
    v.SizedLe D Δ Γ k' := by
  match v with
  | .lit _ => trivial
  | .var _ v => exact Value.SizedLe.mono (v := v) h hle
  | .tuple vs => exact Values.SizedLe.mono (vs := vs) h hle
  | .mutLoan _ _ _ _ _ => trivial
  | .mutBorrow _ _ _ _ v => exact Value.SizedLe.mono (v := v) h hle
  | .deadMutBorrow _ _ _ none => trivial
  | .deadMutBorrow _ _ _ (some v) => exact Value.SizedLe.mono (v := v) h hle
  | .virtualMutLoan _ _ v _ _ =>
      obtain ⟨k₀, m₀, m, hv, hbase, hseq, hsum⟩ := h
      exact ⟨k₀, m₀, m, hv, hbase, hseq, by omega⟩
  | .fakeMutLoan _ v => exact Value.SizedLe.mono (v := v) h hle
  | .shrLoan _ _ v => exact Value.SizedLe.mono (v := v) h hle
  | .shrBorrow _ _ _ _ _ _ => trivial
  | .deadShrBorrow _ _ none => trivial
  | .deadShrBorrow _ _ (some v) => exact Value.SizedLe.mono (v := v) h hle
  | .box v => exact Value.SizedLe.mono (v := v) h hle
  | .adt _ _ _ _ _ _ _ vs => exact Values.SizedLe.mono (vs := vs) h hle
  | .bot none _ => trivial
  | .bot (some v) _ => exact Value.SizedLe.mono (v := v) h hle

theorem Values.SizedLe.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {vs : List Value} {k k' : Nat} (h : Values.SizedLe D Δ Γ vs k)
    (hle : k ≤ k') : Values.SizedLe D Δ Γ vs k' := by
  match vs with
  | [] => trivial
  | v :: vs =>
      exact ⟨Value.SizedLe.mono (v := v) h.1 hle,
        Values.SizedLe.mono (vs := vs) h.2 hle⟩
end

theorem Values.SizedLe.get {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {vs : List Value} {k : Nat} (h : Values.SizedLe D Δ Γ vs k)
    (i : Nat) (hi : i < vs.length) : vs[i].SizedLe D Δ Γ k := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => exact h.1
      | succ j => exact ih h.2 j (by simpa using hi)

theorem Values.SizedLe.append_one {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {vs : List Value} {v : Value} {k : Nat} (h : Values.SizedLe D Δ Γ vs k)
    (hv : v.SizedLe D Δ Γ k) : Values.SizedLe D Δ Γ (vs ++ [v]) k := by
  induction vs with
  | nil => exact ⟨hv, trivial⟩
  | cons w vs ih => exact ⟨h.1, ih h.2⟩

theorem Values.SizedLe.of_get {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {vs : List Value} {k : Nat}
    (h : ∀ i (hi : i < vs.length), vs[i].SizedLe D Δ Γ k) :
    Values.SizedLe D Δ Γ vs k := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp),
        ih (fun i hi => h (i + 1) (by simpa using hi))⟩

mutual
/-- **A well-formed value has a budget.**  This is what lets the transport proof
    start: well-formedness supplies the stored chains, `Subtype.exists_sized`
    turns each of them into a sized derivation, and the budget is their sum. -/
theorem Value.WellFormed.exists_sizedLe {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {v : Value} (h : v.WellFormed D Δ Γ) :
    ∃ k, v.SizedLe D Δ Γ k := by
  match v with
  | .lit _ => exact ⟨0, trivial⟩
  | .var _ v =>
      obtain ⟨_, _, hv, _⟩ := h
      exact Value.WellFormed.exists_sizedLe (v := v) hv
  | .tuple vs => exact Values.WellFormed.exists_sizedLe (vs := vs) h
  | .mutLoan _ _ _ _ _ => exact ⟨0, trivial⟩
  | .mutBorrow _ _ _ _ v =>
      exact Value.WellFormed.exists_sizedLe (v := v) h.2.2.1
  | .deadMutBorrow _ _ _ none => exact ⟨0, trivial⟩
  | .deadMutBorrow _ _ _ (some v) =>
      exact Value.WellFormed.exists_sizedLe (v := v) h.2.2.2.2.1
  | .virtualMutLoan α₀ _ v τ_f τs =>
      obtain ⟨k₀, hk₀⟩ := Value.WellFormed.exists_sizedLe (v := v) h.1
      obtain ⟨m, hm⟩ := subtypeSequence.exists_sized h.2.2.2.1
      by_cases hdead : BC.LftDead Γ (some α₀)
      · obtain ⟨τ_v, htoInner, hbase⟩ := h.2.2.1
        obtain ⟨m₀, hm₀⟩ :=
          (hbase.mono (BC.Ctx.Le.kill_dead_reverse hdead)).exists_sized
        refine ⟨k₀ + m₀ + m + 1, k₀, m₀, m, hk₀, ?_, hm, by omega⟩
        intro _ τ_v' hto'
        exact (htoInner.toBC_eq.symm.trans hto'.toBC_eq) ▸ hm₀
      · exact ⟨k₀ + m + 1, k₀, 0, m, hk₀, fun hd => absurd hd hdead, hm,
          by omega⟩
  | .fakeMutLoan _ v => exact Value.WellFormed.exists_sizedLe (v := v) h
  | .shrLoan _ _ v => exact Value.WellFormed.exists_sizedLe (v := v) h
  | .shrBorrow _ _ _ _ _ _ => exact ⟨0, trivial⟩
  | .deadShrBorrow _ _ none => exact ⟨0, trivial⟩
  | .deadShrBorrow _ _ (some v) =>
      exact Value.WellFormed.exists_sizedLe (v := v) h.2.2.2.1
  | .box v => exact Value.WellFormed.exists_sizedLe (v := v) h
  | .adt _ _ _ _ _ _ _ vs =>
      exact Values.WellFormed.exists_sizedLe (vs := vs) h.2.1
  | .bot none _ => exact ⟨0, trivial⟩
  | .bot (some v) _ =>
      exact Value.WellFormed.exists_sizedLe (v := v) h.2.2.1

theorem Values.WellFormed.exists_sizedLe {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {vs : List Value} (h : Values.WellFormed D Δ Γ vs) :
    ∃ k, Values.SizedLe D Δ Γ vs k := by
  match vs with
  | [] => exact ⟨0, trivial⟩
  | v :: vs =>
      obtain ⟨k₀, hk₀⟩ := Value.WellFormed.exists_sizedLe (v := v) h.1
      obtain ⟨k₁, hk₁⟩ := Values.WellFormed.exists_sizedLe (vs := vs) h.2
      exact ⟨k₀ + k₁,
        Value.SizedLe.mono (v := v) hk₀ (by omega),
        Values.SizedLe.mono (vs := vs) hk₁ (by omega)⟩
end

end BorrowCheck.LLBCA
