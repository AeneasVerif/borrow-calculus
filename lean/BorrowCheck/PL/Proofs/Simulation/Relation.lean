module

public import BorrowCheck.PL.Proofs.Simulation.Storage

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Depth-indexed relation

See `doc/Proofs/PL_sim.typ`, section *Depth-indexed relation*. Depth counts
pointer dereferences and CML lookups, not fields or transparent loan wrappers.
The rules use one fixed `σ`, one PL heap `H` and one ambient LLBC environment
`Ω`, including anonymous bindings. Reads `⊢ H[π] = v` are `PL.HeapRead`;
occurrences `⊢ Ω[ρ] = v` are `LLBC.EnvRead`.

Every rule concludes on variables, with equality premises for the shape of the
related values and for the positive depth `n + 1`; the related values of a
conclusion are named `w_l` and `w_r` whenever the reference's conclusion is not
literally a variable. -/

/-- The common premise of every positive-depth value rule:
    `∃ τ_l τ_r, layout(v_l) = τ_l ∧ layout(v_r) = τ_r ∧ 𝒟 ⊢ τ_l ~ τ_r`. -/
def LayoutCompat (D : BC.DeclCtx) (v_l : Value) (v_r : LLBC.Value) : Prop :=
  ∃ τ_l τ_r, v_l.layout D = some τ_l ∧ v_r.layout D = some τ_r ∧ BC.Compat D τ_l τ_r

mutual

/-- The PL / LLBC value relation `𝒟, H, Ω, π ⊢_σ^n v_l ~ v_r`. -/
inductive Rel (D : BC.DeclCtx) (H : Heap) (Ω : LLBC.Env) (σ : IdSubst) :
    Nat → Path → Value → LLBC.Value → Prop where
  /-- Rel-Zero -/
  | zero : ∀ {m : Nat} {π : Path} {v_l : Value} {v_r : LLBC.Value},
      m = 0 →
      Rel D H Ω σ m π v_l v_r
  /-- Rel-Literal -/
  | literal : ∀ {m n : Nat} {π : Path} {w_l : Value} {w_r : LLBC.Value}
      {v_lit : BC.Literal.Val},
      m = n + 1 → w_l = .lit v_lit → w_r = .lit v_lit →
      LayoutCompat D w_l w_r →
      Rel D H Ω σ m π w_l w_r
  /-- Rel-Tuple -/
  | tuple : ∀ {m n : Nat} {π : Path} {w_l : Value} {w_r : LLBC.Value}
      {vs_l : List Value} {vs_r : List LLBC.Value},
      m = n + 1 → w_l = .tuple vs_l → w_r = .tuple vs_r →
      (hlen : vs_l.length = vs_r.length) →
      (∀ i (hi : i < vs_l.length),
        Rel D H Ω σ (n + 1) (π ++ [PathElem.field i]) vs_l[i] vs_r[i]) →
      LayoutCompat D w_l w_r →
      Rel D H Ω σ m π w_l w_r
  /-- Rel-Adt -/
  | adt : ∀ {m n : Nat} {π : Path} {w_l : Value} {w_r : LLBC.Value}
      {T : String} {c : Nat} {τs : List BC.Value}
      {vs_l : List Value} {vs_r : List LLBC.Value},
      m = n + 1 → w_l = .adt T c τs vs_l → w_r = .adt T c τs vs_r →
      (hlen : vs_l.length = vs_r.length) →
      (∀ i (hi : i < vs_l.length),
        Rel D H Ω σ (n + 1) (π ++ [PathElem.field i]) vs_l[i] vs_r[i]) →
      LayoutCompat D w_l w_r →
      Rel D H Ω σ m π w_l w_r
  /-- Rel-FnPtr -/
  | fnPtr : ∀ {m n : Nat} {π : Path} {w_l : Value} {w_r : LLBC.Value}
      {f : String} {τs : List BC.Value},
      m = n + 1 → w_l = .fnPtr f τs → w_r = .fnPtr f τs →
      LayoutCompat D w_l w_r →
      Rel D H Ω σ m π w_l w_r
  /-- Rel-Bottom -/
  | bottom : ∀ {m n : Nat} {π : Path} {v_l : Value} {w_r : LLBC.Value}
      {τ : BC.Value},
      m = n + 1 → w_r = .bot τ →
      v_l.Compatible D τ →
      LayoutCompat D v_l w_r →
      Rel D H Ω σ m π v_l w_r
  /-- Rel-SharedLoan -/
  | shrLoan : ∀ {m n : Nat} {π : Path} {v_l : Value} {w_r v_r : LLBC.Value}
      {ℓ : LLBC.LoanId},
      m = n + 1 → w_r = .shrLoan ℓ v_r →
      σ.loan ℓ = some π → Rel D H Ω σ (n + 1) π v_l v_r →
      LayoutCompat D v_l w_r →
      Rel D H Ω σ m π v_l w_r
  /-- Rel-MutableLoan -/
  | mutLoan : ∀ {m n : Nat} {π : Path} {v_l : Value} {w_r v_r : LLBC.Value}
      {ℓ : LLBC.LoanId} {τ : BC.Value} {ρ_b : LLBC.Path},
      m = n + 1 → w_r = .mutLoan ℓ τ →
      σ.loan ℓ = some π → LLBC.EnvRead Ω ρ_b (.mutBorrow ℓ v_r) →
      Rel D H Ω σ (n + 1) π v_l v_r →
      LayoutCompat D v_l w_r →
      Rel D H Ω σ m π v_l w_r
  /-- Rel-MutableBorrow -/
  | mutBorrow : ∀ {m n : Nat} {π π' : Path} {w_l v_l : Value}
      {w_r v_r : LLBC.Value} {ℓ : LLBC.LoanId} {τ : BC.Value},
      m = n + 1 → w_l = .ptr π' τ → w_r = .mutBorrow ℓ v_r →
      σ.loan ℓ = some π' → HeapRead H π' v_l →
      Rel D H Ω σ n π' v_l v_r →
      LayoutCompat D w_l w_r →
      Rel D H Ω σ m π w_l w_r
  /-- Rel-SharedBorrow. A dangling shared borrow only fixes the pointer
      target. -/
  | shrBorrow : ∀ {m n : Nat} {π π' : Path} {w_l : Value} {w_r : LLBC.Value}
      {ℓ : LLBC.LoanId} {τ_l τ_r : BC.Value},
      m = n + 1 → w_l = .ptr π' τ_l → w_r = .shrBorrow ℓ τ_r →
      σ.loan ℓ = some π' →
      (∀ (ρ_l : LLBC.Path) (v_r : LLBC.Value), LLBC.EnvRead Ω ρ_l (.shrLoan ℓ v_r) →
        ShrBorrowTarget D H Ω σ n π' τ_r v_r) →
      LayoutCompat D w_l w_r →
      Rel D H Ω σ m π w_l w_r
  /-- Rel-ReservedLoan -/
  | resLoan : ∀ {m n : Nat} {π : Path} {v_l : Value} {w_r v_r : LLBC.Value}
      {ℓ : LLBC.LoanId} {τ : BC.Value},
      m = n + 1 → w_r = .resLoan ℓ v_r τ →
      σ.loan ℓ = some π → Rel D H Ω σ (n + 1) π v_l v_r →
      LayoutCompat D v_l w_r →
      Rel D H Ω σ m π v_l w_r
  /-- Rel-ReservedBorrow -/
  | resBorrow : ∀ {m n : Nat} {π π' : Path} {w_l v_l : Value}
      {w_r v_r : LLBC.Value} {ℓ : LLBC.LoanId} {τ_l τ_r τ_f : BC.Value}
      {ρ_l : LLBC.Path},
      m = n + 1 → w_l = .ptr π' τ_l → w_r = .resBorrow ℓ τ_r →
      σ.loan ℓ = some π' → LLBC.EnvRead Ω ρ_l (.resLoan ℓ v_r τ_f) →
      HeapRead H π' v_l → v_l.Compatible D τ_r →
      Rel D H Ω σ n π' v_l v_r →
      LayoutCompat D w_l w_r →
      Rel D H Ω σ m π w_l w_r
  /-- Rel-CyclicMutableLoan -/
  | cyclicMutLoan : ∀ {m n : Nat} {π : Path} {v_l : Value} {w_r v_r : LLBC.Value}
      {ℓ : LLBC.LoanId} {τ_l τ_b : BC.Value} {ρ_b : LLBC.Path},
      m = n + 1 → w_r = .cyclicMutLoan ℓ τ_l →
      σ.loan ℓ = some π → LLBC.EnvRead Ω ρ_b (.cyclicMutBorrow ℓ τ_b v_r) →
      Rel D H Ω σ n π v_l v_r →
      LayoutCompat D v_l w_r →
      Rel D H Ω σ m π v_l w_r
  /-- Rel-CyclicMutableBorrow. An ended CMB's stale pointer is not followed;
      its retained value is checked when traversing the matching CML. -/
  | cyclicMutBorrow : ∀ {m n : Nat} {π : Path} {v_l : Value} {w_r v_r : LLBC.Value}
      {ℓ : LLBC.LoanId} {τ_r : BC.Value},
      m = n + 1 → w_r = .cyclicMutBorrow ℓ τ_r v_r →
      v_l.Compatible D τ_r →
      LayoutCompat D v_l w_r →
      Rel D H Ω σ m π v_l w_r
  /-- Rel-CyclicReservedLoan -/
  | cyclicResLoan : ∀ {m n : Nat} {π : Path} {v_l : Value} {w_r v_r : LLBC.Value}
      {ℓ : LLBC.LoanId} {τ : BC.Value},
      m = n + 1 → w_r = .cyclicResLoan ℓ τ v_r →
      σ.loan ℓ = some π → Rel D H Ω σ (n + 1) π v_l v_r →
      LayoutCompat D v_l w_r →
      Rel D H Ω σ m π v_l w_r
  /-- Rel-CyclicReservedBorrow -/
  | cyclicResBorrow : ∀ {m n : Nat} {π π' : Path} {w_l v_l : Value}
      {w_r v_r : LLBC.Value} {ℓ : LLBC.LoanId} {τ_l τ_r τ_f : BC.Value}
      {ρ_l : LLBC.Path},
      m = n + 1 → w_l = .ptr π' τ_l → w_r = .cyclicResBorrow ℓ τ_r →
      σ.loan ℓ = some π' → LLBC.EnvRead Ω ρ_l (.cyclicResLoan ℓ τ_f v_r) →
      HeapRead H π' v_l → v_l.Compatible D τ_r →
      Rel D H Ω σ n π' v_l v_r →
      LayoutCompat D w_l w_r →
      Rel D H Ω σ m π w_l w_r
  /-- Rel-Box -/
  | box : ∀ {m n : Nat} {π : Path} {w_l v_l : Value} {w_r v_r : LLBC.Value}
      {b : LLBC.BoxId} {id_block : BlockId} {τ : BC.Value},
      m = n + 1 → w_l = .ptr ⟨id_block, []⟩ τ → w_r = .box b v_r →
      σ.box b = some id_block → HeapRead H ⟨id_block, []⟩ v_l →
      Rel D H Ω σ n ⟨id_block, []⟩ v_l v_r →
      LayoutCompat D w_l w_r →
      Rel D H Ω σ m π w_l w_r

/-- The existential conclusion of the second premise of `Rel-SharedBorrow`:
    `∃ v_l, ⊢ H[π'] = v_l ∧ 𝒟 ⊢ v_l ~ τ_r ∧ 𝒟, H, Ω, π' ⊢_σ^n v_l ~ v_r`.

    Lean's kernel rejects a recursive occurrence of `Rel` nested inside `∃` and
    `∧`, so this existential is a separate, mutually defined inductive whose
    single rule has exactly these three premises; it is equivalent to the
    reference's existential. -/
inductive ShrBorrowTarget (D : BC.DeclCtx) (H : Heap) (Ω : LLBC.Env) (σ : IdSubst) :
    Nat → Path → BC.Value → LLBC.Value → Prop where
  | intro : ∀ {n : Nat} {π' : Path} {τ_r : BC.Value} {v_l : Value} {v_r : LLBC.Value},
      HeapRead H π' v_l → v_l.Compatible D τ_r → Rel D H Ω σ n π' v_l v_r →
      ShrBorrowTarget D H Ω σ n π' τ_r v_r

end

/-- The PL / LLBC environment relation `𝒟, H, Ω ⊢_σ^n Ω_l ~ Ω_r`. It preserves
    frames, matches named binders in order, and skips anonymous LLBC
    bindings. -/
inductive EnvRel (D : BC.DeclCtx) (H : Heap) (Ω : LLBC.Env) (σ : IdSubst) :
    Nat → Env → LLBC.Env → Prop where
  /-- Rel-EnvZero -/
  | envZero : ∀ {m : Nat} {Ω_l : Env} {Ω_r : LLBC.Env},
      m = 0 →
      EnvRel D H Ω σ m Ω_l Ω_r
  /-- Rel-Empty -/
  | empty : ∀ {m n : Nat} {Ω'_l : Env} {Ω'_r : LLBC.Env},
      m = n + 1 → Ω'_l = [] → Ω'_r = LLBC.Env.empty →
      EnvRel D H Ω σ m Ω'_l Ω'_r
  /-- Rel-Frame -/
  | frame : ∀ {m n : Nat} {Ω_l Ω'_l : Env} {Ω_r Ω'_r : LLBC.Env},
      m = n + 1 → Ω'_l = .frame :: Ω_l → Ω'_r = Ω_r.pushFrame →
      EnvRel D H Ω σ (n + 1) Ω_l Ω_r →
      EnvRel D H Ω σ m Ω'_l Ω'_r
  /-- Rel-Binder -/
  | binder : ∀ {m n : Nat} {Ω_l Ω'_l : Env} {Ω_r Ω'_r : LLBC.Env} {x : String}
      {id_block : BlockId} {v_l : Value} {v_r : LLBC.Value},
      m = n + 1 → Ω'_l = .binding x id_block :: Ω_l →
      Ω'_r = Ω_r.cons (.named x) v_r →
      HeapRead H ⟨id_block, []⟩ v_l →
      Rel D H Ω σ (n + 1) ⟨id_block, []⟩ v_l v_r →
      EnvRel D H Ω σ (n + 1) Ω_l Ω_r →
      EnvRel D H Ω σ m Ω'_l Ω'_r
  /-- Rel-Anon -/
  | anon : ∀ {m n : Nat} {Ω_l : Env} {Ω_r Ω'_r : LLBC.Env} {v_r : LLBC.Value},
      m = n + 1 → Ω'_r = Ω_r.cons .anon v_r →
      EnvRel D H Ω σ (n + 1) Ω_l Ω_r →
      EnvRel D H Ω σ m Ω_l Ω'_r

end BorrowCheck.PL.Sim

end
