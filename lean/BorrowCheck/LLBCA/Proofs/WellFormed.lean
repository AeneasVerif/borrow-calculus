module

public import BorrowCheck.LLBCA.Proofs.Subtyping
public import BorrowCheck.LLBCA.Path
public import BorrowCheck.LLBCA.Proofs.Lifetime
public import BorrowCheck.BC.Proofs.Transitivity
public import BorrowCheck.LLBCA.Proofs.Frozen

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

mutual
/-- Recursive local consistency obligations for LLBCα values.

    Besides the LLBCα-specific obligations, every BC type an LLBCα value carries
    (loan and borrow annotations, the type arguments of an ADT, the
    type recorded by a bottom, and the type a type variable stands for) is
    required to be well formed in BC (`BC.Value.WellFormed`). -/
def Value.WellFormed (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : BC.LftSet)
    (v : Value) (allowDead : Bool := false) : Prop :=
  match v with
  | .lit _ => True
  | .var name v =>
      ∃ τ, Δ.types name = some τ ∧
        v.WellFormed D Δ Γ Α true ∧ HasType D Δ Γ Α v τ ∧ v.Frozen Γ ∧
        BC.Value.WellFormed D Δ.toBC τ ∧
        -- BC only ever sees the opaque `a`, so the forget constraints declared for
        -- the type variable are the sole link to the concrete value it stands for:
        -- record here that the concrete value satisfies them.
        (∀ inside, TyVarForget Δ name inside → Forgettable D Δ Γ ∅ inside v)
  | .tuple vs => Values.WellFormed D Δ Γ Α vs allowDead
  | .mutLoan vis _ α₀ α τ_f τs =>
      BC.LftLe Γ (some α₀) (some α) ∧
      /- A hidden loan is invisible to BC, so it may only exist while its current
         lifetime is dead; outside reorganization every lifetime a value mentions
         is live, hence every loan is visible. -/
      (vis = false → BC.LftDead Γ (some α)) ∧
      subtypeSequence D Δ Γ Α τ_f τs ∧
      BC.Value.WellFormed D Δ.toBC τ_f ∧
      ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ
  | .mutBorrow _ α₀ α τ_p v =>
      BC.LftLe Γ α (some α₀) ∧
      CompatType D v τ_p ∧
      /- The borrowed value sits behind a borrow indirection, so `Α` resets,
         exactly as in `Subtype-MutableBorrow`. -/
      v.WellFormed D Δ Γ ∅ allowDead ∧
      BC.Value.WellFormed D Δ.toBC τ_p
  | .deadMutBorrow α τ_p τ_c none =>
      BC.Compat D τ_p τ_c ∧ BC.LftDead Γ α ∧
      BC.Value.WellFormed D Δ.toBC τ_p ∧ BC.Value.WellFormed D Δ.toBC τ_c
  | .deadMutBorrow α τ_p τ_c (some v) =>
      BC.Compat D τ_p τ_c ∧
      BC.LftDead Γ α ∧
      /- Subtyping, not mere compatibility: `Subtype-DeadMutableBorrow` moves
         `τ_p` contravariantly and `τ_c` covariantly, so the whole borrow type
         only ever goes *up* and `v.toBC ≤ …` survives the step. -/
      HasType D Δ Γ Α v (.mutBorrow α τ_p τ_c) ∧
      Forgettable D Δ Γ Α false v ∧
      v.WellFormed D Δ Γ Α true ∧
      BC.Value.WellFormed D Δ.toBC τ_p ∧ BC.Value.WellFormed D Δ.toBC τ_c
  | .cyclicMutLoan vis _ α τ_f τs =>
      /- The cyclic loan has no initial lifetime: the borrow it belongs to has
         already ended. As for an ordinary mutable loan, hiding it from BC is
         only allowed while its current lifetime is dead. -/
      (vis = false → BC.LftDead Γ α) ∧
      subtypeSequence D Δ Γ Α τ_f τs ∧
      BC.Value.WellFormed D Δ.toBC τ_f ∧
      ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ
  | .cyclicMutBorrow _ β τ_p τ_c v =>
      /- Only compatibility: `Subtype-CyclicMutableBorrow` moves `τ_p` and `τ_c`
         to arbitrary *compatible* types, so no subtyping relation between them
         is preserved. The typing link is cross-value and lives in
         `Env.WellFormed.cmbToCml`: `v` is typed at the matching cyclic mutable
         loan's base future type. -/
      BC.Compat D τ_p τ_c ∧
      BC.LftDead Γ β ∧
      /- Subtyping, not mere compatibility: `Subtype-CyclicMutableBorrow` moves
         `τ_c` covariantly and leaves `v` alone, so `v.toBC ≤ τ_c ≤ τ'_c`
         survives the step. Note this subsumes the `CompatType` conjunct that
         the mutable-borrow clause above carries. -/
      HasType D Δ Γ ∅ v τ_c ∧
      /- `v` is the *borrowed* value the cyclic pair retains in place, like a
         mutable borrow's content — not a wrapped source value as in
         `DMB`/`DSB` — so `Α` resets. -/
      v.WellFormed D Δ Γ ∅ true ∧
      BC.Value.WellFormed D Δ.toBC τ_p ∧ BC.Value.WellFormed D Δ.toBC τ_c
  | .virtualMutLoan α₀ α v τ_f τs =>
      v.WellFormed D Δ Γ Α allowDead ∧
      BC.LftLe Γ (some α₀) (some α) ∧
      HasType D Δ (Γ.kill (some α₀)) Α v τ_f ∧
      subtypeSequence D Δ Γ Α τ_f τs ∧
      Forgettable D Δ Γ ∅ true v ∧
      BC.Value.WellFormed D Δ.toBC τ_f ∧
      ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ
  | .fakeMutLoan _ v => v.WellFormed D Δ Γ Α allowDead
  | .shrLoan vis _ α v =>
      -- If the loan is hidden, then either: it is dead (and `allowDead` is true),
      -- or it is subsumed.
      (vis = false →
        (allowDead ∧ BC.LftDead Γ α) ∨
        ∃ γ ∈ Α, BC.LftLe Γ α γ ∧ ¬ BC.LftDead Γ γ) ∧
      v.WellFormed D Δ Γ (if vis then insert α Α else Α) allowDead
  | .shrBorrow _ _ α₀ τ₀ α τ =>
      BC.LftLe Γ α (some α₀) ∧ BC.SharedSubtype D Δ.toBC Γ τ₀ τ ∧
      BC.Value.WellFormed D Δ.toBC τ₀ ∧ BC.Value.WellFormed D Δ.toBC τ
  | .deadShrBorrow α τ none =>
      BC.LftDead Γ α ∧ BC.Value.WellFormed D Δ.toBC τ
  | .deadShrBorrow α τ (some v) =>
      BC.LftDead Γ α ∧
      CompatType D v (.shrBorrow α τ) ∧
      Forgettable D Δ Γ Α false v ∧
      v.WellFormed D Δ Γ Α true ∧
      BC.Value.WellFormed D Δ.toBC τ
  | .box v => v.WellFormed D Δ Γ Α allowDead
  | .adt T n? cons αs τs vs =>
      (∃ T_d, D.HasTypeDecl T T_d ∧
        -- the arguments have the arity declared for `T`
        αs.length = T_d.lifetimes.length ∧
        τs.length = T_d.typeVars.length ∧
        -- an ADT value always have a constructor (an ADT with no constructor
        -- can't be constructed in the first place)
        (∃ n, n? = some n ∧
           n < T_d.constructors.length ∧
           ∀ τf, T_d.fieldTypes n αs τs = τf →
             vs.length = τf.length ∧
             -- the field values always have the declared layout
             (∀ k (hk : k < vs.length) (hk' : k < τf.length),
               CompatType D vs[k] τf[k]) ∧
             -- and, unless the value is seen as a constructor application in
             -- BC, they also have the declared type
             (cons = false →
               ∀ k (hk : k < vs.length) (hk' : k < τf.length),
                 HasType D Δ Γ Α vs[k] τf[k]))) ∧
      Values.WellFormed D Δ Γ Α vs allowDead ∧
      BC.Value.WellFormed D Δ.toBC (.adt T αs τs)
  | .bot none τ => BC.Value.WellFormed D Δ.toBC τ
  | .bot (some v) τ =>
      Forgettable D Δ Γ Α false v ∧
      CompatType D v τ ∧
      v.WellFormed D Δ Γ Α allowDead ∧
      BC.Value.WellFormed D Δ.toBC τ

def Values.WellFormed (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : BC.LftSet)
    (vs : List Value) (allowDead : Bool := false) : Prop :=
  match vs with
  | [] => True
  | v :: tl => v.WellFormed D Δ Γ Α allowDead ∧ Values.WellFormed D Δ Γ Α tl allowDead
end

theorem Values.WellFormed.get {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool} {vs : List Value}
    (h : Values.WellFormed D Δ Γ Α vs allowDead) (i : Nat) (hi : i < vs.length) :
    vs[i].WellFormed D Δ Γ Α allowDead := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

/-- **A subsumed hidden shared loan is justified without a liveness check.**

    The shared-loan clause of `Value.WellFormed` demands a *live* justifier, but
    that demand costs nothing: a dead justifier `γ` above `α` makes `α` itself
    dead (`Lft-Le-Dead`), which is the clause's other disjunct. So the plain
    subsumption `∃ γ ∈ Α, α ⊑ γ` — the form every LLBCα subtyping rule and every
    `Α`-retargeting hypothesis carries — always yields the clause's shape. -/
theorem hiddenJustifyLive {Γ : LftCtx} {Α : BC.LftSet} {α : Option Lifetime}
    (h : ∃ γ ∈ Α, BC.LftLe Γ α γ) :
    BC.LftDead Γ α ∨ ∃ γ ∈ Α, BC.LftLe Γ α γ ∧ ¬ BC.LftDead Γ γ := by
  obtain ⟨γ, hγ, hle⟩ := h
  by_cases hdγ : BC.LftDead Γ γ
  · exact Or.inl (BC.LftDead.leDead hdγ hle)
  · exact Or.inr ⟨γ, hγ, hle, hdγ⟩

/-- The permissive-mode packaging of `hiddenJustifyLive`: at `allowDead = true`
    the shared-loan clause is *equivalent* to the liveness-free
    `LftDead Γ α ∨ ∃ γ ∈ Α, α ⊑ γ`, since the deadness disjunct absorbs a dead
    justifier. -/
theorem hiddenJustify {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool}
    {α : Option Lifetime} (hmode : allowDead = true)
    (h : BC.LftDead Γ α ∨ ∃ γ ∈ Α, BC.LftLe Γ α γ) :
    (allowDead = true ∧ BC.LftDead Γ α) ∨
      ∃ γ ∈ Α, BC.LftLe Γ α γ ∧ ¬ BC.LftDead Γ γ := by
  rcases h with hd | hex
  · exact Or.inl ⟨hmode, hd⟩
  · exact (hiddenJustifyLive hex).imp (fun hd => ⟨hmode, hd⟩) id

mutual
/-- Well-formed values are convertible to BC: in particular they never carry the
    degenerate ADT shape `Adt T ∅ true …`, which has no conversion rule. -/
theorem Value.WellFormed.consIndexed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} :
    ∀ (v : Value), v.WellFormed D Δ Γ Α allowDead → v.ConsIndexed
  | .lit _, _ => trivial
  | .var _ _, _ => trivial
  | .tuple vs, h => Values.WellFormed.consIndexed (D := D) (Δ := Δ) (Γ := Γ) vs h
  | .mutLoan .., _ => trivial
  | .mutBorrow _ _ _ _ v, h =>
      Value.WellFormed.consIndexed (D := D) (Δ := Δ) (Γ := Γ) v h.2.2.1
  | .deadMutBorrow .., _ => trivial
  | .cyclicMutLoan .., _ => trivial
  | .cyclicMutBorrow .., _ => trivial
  | .virtualMutLoan .., _ => trivial
  | .fakeMutLoan _ v, h =>
      Value.WellFormed.consIndexed (D := D) (Δ := Δ) (Γ := Γ) v h
  | .shrLoan _ _ _ v, h =>
      Value.WellFormed.consIndexed (D := D) (Δ := Δ) (Γ := Γ) v h.2
  | .shrBorrow .., _ => trivial
  | .deadShrBorrow .., _ => trivial
  | .box v, h => Value.WellFormed.consIndexed (D := D) (Δ := Δ) (Γ := Γ) v h
  | .adt _ _ _ _ _ vs, h => by
      intro _
      obtain ⟨_, _, _, _, _, hn, _⟩ := h.1
      exact ⟨by simp [hn],
        Values.WellFormed.consIndexed (D := D) (Δ := Δ) (Γ := Γ) vs h.2.1⟩
  | .bot .., _ => trivial

private theorem Values.WellFormed.consIndexed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} :
    ∀ (vs : List Value), Values.WellFormed D Δ Γ Α vs allowDead → Values.ConsIndexed vs
  | [], _ => trivial
  | v :: vs, h =>
      ⟨Value.WellFormed.consIndexed (D := D) (Δ := Δ) (Γ := Γ) v h.1,
        Values.WellFormed.consIndexed (D := D) (Δ := Δ) (Γ := Γ) vs h.2⟩
end

theorem Values.AllValidLifetimes.get {Γ : LftCtx} {vs : List Value}
    (h : Values.AllValidLifetimes Γ vs) (i : Nat)
    (hi : i < vs.length) :
    Value.AllValidLifetimes Γ vs[i] := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

private theorem Values.MutLoansLive.get {Γ : LftCtx} {vs : List Value}
    (h : Values.MutLoansLive Γ vs) (i : Nat) (hi : i < vs.length) :
    vs[i].MutLoansLive Γ := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

theorem Value.WellFormed.deadMutBorrow_lifetime_eq_none {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool}
    {α : Option Lifetime} {τ_p τ_c : BC.Value}
    {v : Option Value}
    (hΓ : LftCtxWellFormed Γ)
    (hwf : (Value.deadMutBorrow α τ_p τ_c v).WellFormed D Δ Γ Α allowDead)
    (hal : Value.AllValidLifetimes Γ
      (.deadMutBorrow α τ_p τ_c v)) :
    α = none := by
  cases α with
  | none => rfl
  | some α =>
      cases v with
      | none =>
          exact (hΓ.not_live_of_dead hwf.2.1 hal.1).elim
      | some v =>
          exact (hΓ.not_live_of_dead hwf.2.1 hal.1).elim

theorem Value.WellFormed.deadShrBorrow_lifetime_eq_none {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool}
    {α : Option Lifetime} {τ : BC.Value}
    {v : Option Value}
    (hΓ : LftCtxWellFormed Γ)
    (hwf : (Value.deadShrBorrow α τ v).WellFormed D Δ Γ Α allowDead)
    (hal : Value.AllValidLifetimes Γ (.deadShrBorrow α τ v)) :
    α = none := by
  cases α with
  | none => rfl
  | some α =>
      cases v with
      | none =>
          exact (hΓ.not_live_of_dead hwf.1 hal.1).elim
      | some v =>
          exact (hΓ.not_live_of_dead hwf.1 hal.1).elim

/-- The enclosing-shared-loan index the well-formedness descent reaches at the
    end of the path `P`, started from the ambient index `Α` at `v`.

    This mirrors, clause by clause, the way `Value.WellFormed` threads `Α` into
    its sub-values: `∅` behind a borrow indirection into borrowed content
    (`.mutBorrow`, `.cyclicMutBorrow`), `insert α Α` under a *visible* shared
    loan, and `Α` unchanged through every wrapper (`.var`, `.fakeMutLoan`,
    `.bot`, `.deadMutBorrow`, `.deadShrBorrow`, a *hidden* shared loan) and
    through ADT and tuple fields. Off-shape steps (a path element that selects
    no child) are irrelevant — nothing is ever read along them — and answer the
    ambient index.

    It exists only to *state* `Value.WellFormed.read_at`, the deterministic
    companion of `Value.WellFormed.read`: a caller that reads at a path and a
    caller that writes at the same path then agree on the index syntactically,
    which an existentially quantified index can never provide. -/
def Value.alphaAt : BC.LftSet → Value → PathElems → BC.LftSet
  | Α, _, [] => Α
  | Α, .var _ v, .var :: P => Value.alphaAt Α v P
  | Α, .box v, .deref :: P => Value.alphaAt Α v P
  | _, .mutBorrow _ _ _ _ v, .deref :: P => Value.alphaAt ∅ v P
  | _, .cyclicMutBorrow _ _ _ _ v, .cycle :: P => Value.alphaAt ∅ v P
  | Α, .deadMutBorrow _ _ _ (some v), .bot :: P => Value.alphaAt Α v P
  | Α, .deadShrBorrow _ _ (some v), .bot :: P => Value.alphaAt Α v P
  | Α, .bot (some v) _, .bot :: P => Value.alphaAt Α v P
  | Α, .virtualMutLoan _ _ v _ _, .loan :: P => Value.alphaAt Α v P
  | Α, .fakeMutLoan _ v, .loan :: P => Value.alphaAt Α v P
  | Α, .shrLoan vis _ α v, .loan :: P =>
      Value.alphaAt (if vis then insert α Α else Α) v P
  | Α, .tuple vs, .field i :: P =>
      match vs[i]? with
      | some v => Value.alphaAt Α v P
      | none => Α
  | Α, .adt _ _ _ _ _ vs, .field i :: P =>
      match vs[i]? with
      | some v => Value.alphaAt Α v P
      | none => Α
  | Α, _, _ => Α

/-- **The permissive mode is weaker.** `allowDead` occurs only positively — it
    guards the deadness disjunct of the hidden shared loan's justification, and
    nowhere else — so strict well-formedness implies permissive
    well-formedness. This is the step `Reorg-EndLifetimes` takes on entry, when
    it moves from the simulation invariant to `Env.ReorgInvariant`. -/
theorem Value.WellFormed.mono_allowDead {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {v : Value} (h : v.WellFormed D Δ Γ Α false) :
    v.WellFormed D Δ Γ Α true := by
  have key : ∀ n, ∀ {v : Value} {Α : BC.LftSet},
      v.WellFormed D Δ Γ Α false → sizeOf v < n → v.WellFormed D Δ Γ Α true := by
    intro n
    induction n with
    | zero =>
        intro v Α hwf hsize
        omega
    | succ n ih =>
        intro v Α hwf hsize
        cases v with
        | lit _ => trivial
        | var name w =>
            obtain ⟨τ, hlookup, hwfInner, htype, hfrozen, hwfτ, hforget⟩ := hwf
            exact ⟨τ, hlookup, hwfInner,
              htype, hfrozen, hwfτ, hforget⟩
        | tuple vs =>
            have listKey : ∀ vs : List Value,
                Values.WellFormed D Δ Γ Α vs false →
                sizeOf vs < n + 1 →
                Values.WellFormed D Δ Γ Α vs true := by
              intro vs
              induction vs with
              | nil => intro _ _; trivial
              | cons w ws ihTail =>
                  intro hws hsz
                  exact ⟨ih hws.1 (by simp at hsz; omega),
                    ihTail hws.2 (by simp at hsz ⊢; omega)⟩
            exact listKey vs hwf (by
              simp only [Value.tuple.sizeOf_spec] at hsize; omega)
        | mutLoan _ _ _ _ _ _ => exact hwf
        | mutBorrow _ _ _ _ w =>
            exact ⟨hwf.1, hwf.2.1, ih hwf.2.2.1 (by simp_all; omega), hwf.2.2.2⟩
        | deadMutBorrow _ _ _ wopt =>
            cases wopt with
            | none => exact hwf
            | some w =>
                exact ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
                  hwf.2.2.2.2.1,
                  hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2⟩
        | cyclicMutLoan _ _ _ _ _ => exact hwf
        | cyclicMutBorrow _ _ _ _ w =>
            exact ⟨hwf.1, hwf.2.1, hwf.2.2.1,
              hwf.2.2.2.1,
              hwf.2.2.2.2.1, hwf.2.2.2.2.2⟩
        | virtualMutLoan α₀ α w τ_f τs =>
            exact ⟨ih hwf.1 (by simp_all; omega), hwf.2.1, hwf.2.2.1,
              hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2⟩
        | fakeMutLoan α w =>
            change w.WellFormed D Δ Γ Α false at hwf
            have hwSize : sizeOf w < n := by
              have hwBound :
                  sizeOf w + 1 ≤ sizeOf (Value.fakeMutLoan α w) := by
                simp only [Value.fakeMutLoan.sizeOf_spec]
                omega
              omega
            exact ih (v := w) hwf hwSize
        | shrLoan vis ℓ α w =>
            have hwSize : sizeOf w < n := by
              have hwBound :
                  sizeOf w + 1 ≤ sizeOf (Value.shrLoan vis ℓ α w) := by
                simp only [Value.shrLoan.sizeOf_spec]
                omega
              omega
            refine ⟨fun hvis => ?_, ih hwf.2 hwSize⟩
            rcases hwf.1 hvis with hdead | hex
            · exact Or.inl ⟨rfl, hdead.2⟩
            · exact Or.inr hex
        | shrBorrow _ _ _ _ _ _ => exact hwf
        | deadShrBorrow _ _ wopt =>
            cases wopt with
            | none => exact hwf
            | some w =>
                exact ⟨hwf.1, hwf.2.1, hwf.2.2.1,
                  hwf.2.2.2.1, hwf.2.2.2.2⟩
        | box w =>
            change w.WellFormed D Δ Γ Α false at hwf
            have hwSize : sizeOf w < n := by
              have hwBound : sizeOf w + 1 ≤ sizeOf (Value.box w) := by
                simp only [Value.box.sizeOf_spec]
                omega
              omega
            exact ih (v := w) hwf hwSize
        | bot wopt τ =>
            cases wopt with
            | none => exact hwf
            | some w =>
                exact ⟨hwf.1, hwf.2.1, ih hwf.2.2.1 (by simp_all; omega),
                  hwf.2.2.2⟩
        | adt T n? cons αs τs vs =>
            simp only [Value.WellFormed] at hwf ⊢
            obtain ⟨hshape, hvs, hwfa⟩ := hwf
            have listKey : ∀ vs : List Value,
                Values.WellFormed D Δ Γ Α vs false →
                sizeOf vs < n + 1 →
                Values.WellFormed D Δ Γ Α vs true := by
              intro vs
              induction vs with
              | nil => intro _ _; trivial
              | cons w ws ihTail =>
                  intro hws hsz
                  exact ⟨ih hws.1 (by simp at hsz; omega),
                    ihTail hws.2 (by simp at hsz ⊢; omega)⟩
            have hvsSize : sizeOf vs < n + 1 := by
              simp only [Value.adt.sizeOf_spec] at hsize
              omega
            exact ⟨hshape, listKey vs hvs hvsSize, hwfa⟩
  exact key (sizeOf v + 1) h (Nat.lt_succ_self _)

/-- The list counterpart of `Value.WellFormed.mono_allowDead`. -/
theorem Values.WellFormed.mono_allowDead {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {vs : List Value}
    (h : Values.WellFormed D Δ Γ Α vs false) :
    Values.WellFormed D Δ Γ Α vs true := by
  induction vs with
  | nil => trivial
  | cons w ws ih => exact ⟨h.1.mono_allowDead, ih h.2⟩

/-- `Value.WellFormed.mono_allowDead` with the source mode left open: the
    permissive mode is implied by *either* mode. -/
theorem Value.WellFormed.to_allowDead {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ Α allowDead) :
    v.WellFormed D Δ Γ Α true := by
  cases allowDead with
  | false => exact h.mono_allowDead
  | true => exact h

/-- The list counterpart of `Value.WellFormed.to_allowDead`. -/
theorem Values.WellFormed.to_allowDead {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (h : Values.WellFormed D Δ Γ Α vs allowDead) :
    Values.WellFormed D Δ Γ Α vs true := by
  cases allowDead with
  | false => exact h.mono_allowDead
  | true => exact h

/-- Every value reachable inside a well-formed value is well-formed, at the
    index the descent reaches — `Value.alphaAt`.

    The enclosing shared-loan set of the reached value is *not* the ambient one:
    descending through a visible shared loan grows it, descending through a
    borrow resets it to `∅`. -/
private theorem Value.WellFormed.read_at_true {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet}
    {v r : Value} {P : PathElems} (hwf : v.WellFormed D Δ Γ Α true)
    (hread : Read v P r) :
    r.WellFormed D Δ Γ (Value.alphaAt Α v P) true := by
  induction hread generalizing Α with
  | base hP hv =>
      subst hv
      subst hP
      exact hwf
  | var hv hP _ ih =>
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      obtain ⟨_, _, hwfInner, _, _⟩ := hwf
      simpa only [Value.alphaAt] using ih hwfInner
  | derefBox hv hP _ ih =>
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      simpa only [Value.alphaAt] using ih hwf
  | derefMutBorrow hv hP _ ih =>
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      simpa only [Value.alphaAt] using ih hwf.2.2.1
  | deadMutBorrow hv hP _ ih =>
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      simpa only [Value.alphaAt] using ih hwf.2.2.2.2.1
  | deadShrBorrow hv hP _ ih =>
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      simpa only [Value.alphaAt] using ih hwf.2.2.2.1
  | cyclicMutBorrow hv hP _ ih =>
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      simpa only [Value.alphaAt] using ih hwf.2.2.2.1
  | virtualMutLoan hv hP _ ih =>
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      simpa only [Value.alphaAt] using ih hwf.1
  | fakeMutLoan hv hP _ ih =>
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      simpa only [Value.alphaAt] using ih hwf
  | bot hv hP _ ih =>
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      simpa only [Value.alphaAt] using ih hwf.2.2.1
  | shrLoan hv hP _ ih =>
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      simpa only [Value.alphaAt] using ih hwf.2
  | fieldTuple hv hlookup hP _ ih =>
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      subst hget
      simpa only [Value.alphaAt, hlookup] using
        ih (Values.WellFormed.get hwf _ hi)
  | fieldAdt hv hlookup hP _ ih =>
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      subst hget
      simpa only [Value.alphaAt, hlookup] using
        ih (Values.WellFormed.get hwf.2.1 _ hi)

/-- Every value reachable inside a well-formed value is well-formed, at the
    *permissive* mode.

    The mode cannot be `allowDead`: a read may descend into the retained value
    of a dead mutable borrow, of a dead shared borrow or of a cyclic mutable
    borrow, and `Value.WellFormed` checks those at the permissive mode
    unconditionally — no subtyping rule can repair them, so nothing stronger is
    preserved there (see the clause comments). -/
theorem Value.WellFormed.read_at {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool}
    {v r : Value} {P : PathElems} (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hread : Read v P r) :
    r.WellFormed D Δ Γ (Value.alphaAt Α v P) true :=
  Value.WellFormed.read_at_true hwf.to_allowDead hread

/-- Every value reachable inside a well-formed value is well-formed.

    Only the existence of a set is claimed, which is everything the
    index-insensitive consequences of well-formedness need; consumers that must
    *name* the index use `Value.WellFormed.read_at` instead. -/
theorem Value.WellFormed.read {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool}
    {v r : Value} {P : PathElems} (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hread : Read v P r) :
    ∃ Α', r.WellFormed D Δ Γ Α' true :=
  ⟨_, hwf.read_at hread⟩

/-- `Value.alphaAt` composes along a read: descending to `r` along `P` and then
    continuing along `Q` reaches the same index as descending `P ++ Q` in one
    go.

    Only the *reached* value is fixed by the read; the continuation `Q` is
    arbitrary, and an off-shape `Q` answers the index reached at `r`, on both
    sides. -/
theorem Value.alphaAt_append {v r : Value} {P : PathElems}
    (hread : Read v P r) :
    ∀ {Α : BC.LftSet} {Q : PathElems},
      Value.alphaAt Α v (P ++ Q) = Value.alphaAt (Value.alphaAt Α v P) r Q := by
  induction hread with
  | base hP hv =>
      intro Α Q
      subst hv
      subst hP
      rfl
  | var hv hP _ ih =>
      intro Α Q
      subst hv
      subst hP
      exact ih
  | derefBox hv hP _ ih =>
      intro Α Q
      subst hv
      subst hP
      exact ih
  | derefMutBorrow hv hP _ ih =>
      intro Α Q
      subst hv
      subst hP
      exact ih
  | deadMutBorrow hv hP _ ih =>
      intro Α Q
      subst hv
      subst hP
      exact ih
  | deadShrBorrow hv hP _ ih =>
      intro Α Q
      subst hv
      subst hP
      exact ih
  | cyclicMutBorrow hv hP _ ih =>
      intro Α Q
      subst hv
      subst hP
      exact ih
  | virtualMutLoan hv hP _ ih =>
      intro Α Q
      subst hv
      subst hP
      exact ih
  | fakeMutLoan hv hP _ ih =>
      intro Α Q
      subst hv
      subst hP
      exact ih
  | bot hv hP _ ih =>
      intro Α Q
      subst hv
      subst hP
      exact ih
  | shrLoan hv hP _ ih =>
      intro Α Q
      subst hv
      subst hP
      exact ih
  | fieldTuple hv hlookup hP _ ih =>
      intro Α Q
      subst hv
      subst hP
      simp only [Value.alphaAt, List.cons_append, hlookup]
      exact ih
  | fieldAdt hv hlookup hP _ ih =>
      intro Α Q
      subst hv
      subst hP
      simp only [Value.alphaAt, List.cons_append, hlookup]
      exact ih

/-- Every component of a frozen list of values is frozen. -/
theorem Values.Frozen.get {Γ : LftCtx} {vs : List Value}
    (h : Values.Frozen Γ vs) (i : Nat) (hi : i < vs.length) :
    (vs[i]'hi).Frozen Γ := by
  induction vs generalizing i with
  | nil => exact absurd hi (by simp)
  | cons w ws ih =>
      cases i with
      | zero => exact h.1
      | succ n => exact ih h.2 n (by simpa using hi)

/-- Frozenness is inherited by every value a read reaches: `Value.Frozen`
    descends into every child a path element can select. -/
theorem Value.Frozen.read {Γ : LftCtx} {v r : Value} {P : PathElems}
    (hfrozen : v.Frozen Γ) (hread : Read v P r) : r.Frozen Γ := by
  induction hread with
  | base _ hv =>
      subst hv
      exact hfrozen
  | var hv _ _ ih =>
      subst hv
      exact ih (by simpa only [Value.Frozen] using hfrozen)
  | derefBox hv _ _ ih =>
      subst hv
      exact ih (by simpa only [Value.Frozen] using hfrozen)
  | derefMutBorrow hv _ _ ih =>
      subst hv
      exact ih (by simpa only [Value.Frozen] using hfrozen.2.2.2)
  | deadMutBorrow hv _ _ ih =>
      subst hv
      exact ih (by simpa only [Value.Frozen] using hfrozen.2.2.2)
  | deadShrBorrow hv _ _ ih =>
      subst hv
      exact ih (by simpa only [Value.Frozen] using hfrozen.2.2)
  | cyclicMutBorrow hv _ _ ih =>
      subst hv
      exact ih (by simpa only [Value.Frozen] using hfrozen.2.2.2)
  | virtualMutLoan hv _ _ ih =>
      subst hv
      exact ih (by simpa only [Value.Frozen] using hfrozen.2.2.1)
  | fakeMutLoan hv _ _ ih =>
      subst hv
      exact ih (by simpa only [Value.Frozen] using hfrozen.2)
  | bot hv _ _ ih =>
      subst hv
      exact ih (by simpa only [Value.Frozen] using hfrozen)
  | shrLoan hv _ _ ih =>
      subst hv
      exact ih (by simpa only [Value.Frozen] using hfrozen.2)
  | fieldTuple hv hlookup _ _ ih =>
      subst hv
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      subst hget
      exact ih
        (Values.Frozen.get (by simpa only [Value.Frozen] using hfrozen) _ hi)
  | fieldAdt hv hlookup _ _ ih =>
      subst hv
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      subst hget
      exact ih
        (Values.Frozen.get (by simpa only [Value.Frozen] using hfrozen.2.2) _ hi)

/-- The environment-level descent index: the index `Value.alphaAt` reaches at
    `π.projs` inside the binding `π.pos` names, started from `∅` — the index at
    which `Env.WellFormed.bindingsWf` states a root's well-formedness. -/
def Env.alphaAt (Ω : Env) (π : Path) : BC.LftSet :=
  match Ω.lookup π.pos with
  | some v => Value.alphaAt ∅ v π.projs
  | none => ∅

/-- The deterministic companion of `Env.wellFormed_read_of_bindings`. -/
theorem Env.wellFormed_read_at {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {allowDead : Bool}
    (hwf : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γ ∅ allowDead)
    {π : Path} {v : Value} (hread : EnvRead Ω π v) :
    v.WellFormed D Δ Γ (Ω.alphaAt π) true := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook
      have hroot := hwf (b, _) hmem
      simpa only [Env.alphaAt, hlook] using hroot.read_at hinner

/-- `Env.alphaAt` composes with a further descent, exactly as `Value.alphaAt`
    does. -/
theorem Env.alphaAt_append {Ω : Env} {π : Path} {v : Value} {Q : PathElems}
    (hread : EnvRead Ω π v) :
    Ω.alphaAt (π ++ Q) = Value.alphaAt (Ω.alphaAt π) v Q := by
  cases hread with
  | base hlook hroot =>
      have hpos : (π ++ Q).pos = π.pos := rfl
      have hprojs : (π ++ Q).projs = π.projs ++ Q := rfl
      simp only [Env.alphaAt, hpos, hprojs, hlook]
      exact Value.alphaAt_append hroot


theorem Value.AllValidLifetimes.read {Γ : LftCtx} {w r : Value}
    {P : PathElems} (hal : Value.AllValidLifetimes Γ w)
    (hr : Read w P r) : Value.AllValidLifetimes Γ r := by
  induction hr with
  | base _ hv =>
      subst hv
      exact hal
  | var he0 _ _ ih =>
      subst he0
      simp only [Value.AllValidLifetimes] at hal
      exact ih hal
  | derefBox he0 _ _ ih =>
      subst he0
      simp only [Value.AllValidLifetimes] at hal
      exact ih hal
  | derefMutBorrow he0 _ _ ih =>
      subst he0
      simp only [Value.AllValidLifetimes] at hal
      exact ih hal.2.2.2
  | deadMutBorrow he0 _ _ ih =>
      subst he0
      simp only [Value.AllValidLifetimes] at hal
      exact ih hal.2.2.2
  | deadShrBorrow he0 _ _ ih =>
      subst he0
      simp only [Value.AllValidLifetimes] at hal
      exact ih hal.2.2
  | cyclicMutBorrow he0 _ _ ih =>
      subst he0
      simp only [Value.AllValidLifetimes] at hal
      exact ih hal.2.2.2
  | virtualMutLoan he0 _ _ ih =>
      subst he0
      simp only [Value.AllValidLifetimes] at hal
      exact ih hal.2.2.1
  | fakeMutLoan he0 _ _ ih =>
      subst he0
      simp only [Value.AllValidLifetimes] at hal
      exact ih hal.2
  | bot he0 _ _ ih =>
      subst he0
      simp only [Value.AllValidLifetimes] at hal
      exact ih hal
  | shrLoan he0 _ _ ih =>
      subst he0
      simp only [Value.AllValidLifetimes] at hal
      exact ih hal.2
  | fieldTuple he0 hlookup _ _ ih =>
      subst he0
      simp only [Value.AllValidLifetimes] at hal
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      subst hget
      exact ih (Values.AllValidLifetimes.get hal _ hi)
  | fieldAdt he0 hlookup _ _ ih =>
      subst he0
      simp only [Value.AllValidLifetimes] at hal
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      subst hget
      exact ih (Values.AllValidLifetimes.get hal.2.2 _ hi)

/-- Future-view sequences are preserved by lifetime-context weakening. -/
theorem subtypeSequence.mono {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : BC.LftSet}
    {τ_f : BC.Value}
    {τs : List BC.Value} (hΓΓ' : BC.Ctx.Le Γ Γ')
    (h : subtypeSequence D Δ Γ Α τ_f τs) :
    subtypeSequence D Δ Γ' Α τ_f τs := by
  induction τs generalizing τ_f with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨h.1.mono hΓΓ', ih h.2⟩

/-- Every future view in a well-formed sequence is a well-formed BC type:
    subtyping preserves BC well-formedness along the chain. -/
theorem subtypeSequence.wellFormed {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    (hD : D.WellFormed) {τ_f : BC.Value} {τs : List BC.Value}
    (hseq : subtypeSequence D Δ Γ Α τ_f τs)
    (hwf : BC.Value.WellFormed D Δ.toBC τ_f) :
    ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ := by
  induction τs generalizing τ_f with
  | nil => intro τ hτ; simp at hτ
  | cons τ₀ τs ih =>
      intro τ hτ
      have hwf₀ : BC.Value.WellFormed D Δ.toBC τ₀ :=
        (BC.Subtype.wellFormed_compat hD hseq.1).1.mp hwf
      rcases List.mem_cons.mp hτ with rfl | hmem
      · exact hwf₀
      · exact ih hseq.2 hwf₀ τ hmem

/-- **Retargeting the enclosing shared-loan set of a future-view sequence.**
    Each step of the chain is a BC subtyping derivation at the ambient `Α`, so
    the sequence retargets exactly as a BC derivation does. -/
theorem subtypeSequence.retarget_alpha {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {τ_f : BC.Value} {τs : List BC.Value}
    (h : subtypeSequence D Δ Γ Α τ_f τs)
    (hΑ : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ) :
    subtypeSequence D Δ Γ Α' τ_f τs := by
  induction τs generalizing τ_f with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨BC.Subtype.retarget_alpha h.1 hΑ, ih h.2⟩

/-- **Relaxing the enclosing shared-loan set of a future-view sequence upwards.**
    The special case of `subtypeSequence.retarget_alpha` in which no lifetime is
    dropped. -/
theorem subtypeSequence.relax_alpha {Δ : TyVarCtx} {Γ : LftCtx} {Α Α' : BC.LftSet}
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : subtypeSequence D Δ Γ Α τ_f τs)
    (hΑ : ∀ β ∈ Α, ∃ γ ∈ Α', BC.LftLe Γ β γ) :
    subtypeSequence D Δ Γ Α' τ_f τs :=
  h.retarget_alpha (fun β hβ => Or.inr (hΑ β hβ))

/-- LLBCα typing is preserved by lifetime-context weakening. -/
theorem HasType.mono {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : BC.LftSet} {v : Value}
    {τ : BC.Value}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (h : HasType D Δ Γ Α v τ) :
    HasType D Δ Γ' Α v τ := by
  obtain ⟨τ_v, hto, hsub⟩ := h
  exact ⟨τ_v, hto, hsub.mono hΓΓ'⟩

/-- **Retargeting the enclosing shared-loan set of a typing.** `HasType` is a
    single BC subtyping derivation at `Α`, so it retargets with it. -/
theorem HasType.retarget_alpha {Δ : TyVarCtx} {Γ : LftCtx} {Α Α' : BC.LftSet}
    {v : Value} {τ : BC.Value}
    (h : HasType D Δ Γ Α v τ)
    (hΑ : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ) :
    HasType D Δ Γ Α' v τ := by
  obtain ⟨τ_v, hto, hsub⟩ := h
  exact ⟨τ_v, hto, BC.Subtype.retarget_alpha hsub hΑ⟩

/-- **Relaxing the enclosing shared-loan set of a typing upwards.** The special
    case of `HasType.retarget_alpha` in which no lifetime is dropped. -/
theorem HasType.relax_alpha {Δ : TyVarCtx} {Γ : LftCtx} {Α Α' : BC.LftSet}
    {v : Value} {τ : BC.Value}
    (h : HasType D Δ Γ Α v τ)
    (hΑ : ∀ β ∈ Α, ∃ γ ∈ Α', BC.LftLe Γ β γ) :
    HasType D Δ Γ Α' v τ :=
  h.retarget_alpha (fun β hβ => Or.inr (hΑ β hβ))

/-- Typing descends along a BC subtyping step into the *source*: if `target`'s
    BC image is below `source`'s and `source` is typed at `τ`, then so is
    `target`. This is the shape every end-transform takes — the rewritten value
    is a BC subtype of the value it replaces — so it is what carries
    `Value.WellFormed`'s `HasType` conjuncts through a write. -/
theorem HasType.ofSubtypeBack {Δ : TyVarCtx} {Γ : LftCtx} {Α Α₀ : BC.LftSet}
    {allowDead : Bool} {source target : Value} {τ : BC.Value}
    (hwfTarget : target.WellFormed D Δ Γ Α₀ allowDead)
    (hback : BC.Subtype D Δ.toBC Γ ∅ target.toBC source.toBC)
    (h : HasType D Δ Γ Α source τ) :
    HasType D Δ Γ Α target τ := by
  obtain ⟨τ_v, hto, hsub⟩ := h
  exact ⟨target.toBC,
    ToBC.total (v := target)
      (Value.WellFormed.consIndexed _ hwfTarget),
    BC.Subtype.trans (by simpa [hto.toBC_eq] using hback.of_empty_alpha) hsub⟩

/-- **Retargeting the enclosing shared-loan set** for LLBCα forgettability: the
    exact counterpart of `BC.Forgettable.change_alpha`, and the primitive from
    which both weakening in `Α` and collapsing to `∅` follow.

    The only LLBCα rule that reads `Α` is `Forgettable-SharedLoan`, and its side
    condition composes: a lifetime subsumed by some `β ∈ Α` is itself dead as
    soon as `β` is, and otherwise subsumed by whatever subsumes `β` in `Α'`.
    Every other rule either threads `Α` into a BC premise -- retargeted by
    `BC.Forgettable.change_alpha` under the very same hypothesis -- or resets it
    to `∅`. -/
theorem Forgettable.change_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ Α inside v)
    (hΑ : ∀ β ∈ Α, inside = true ∨ BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ) :
    Forgettable D Δ Γ Α' inside v := by
  revert Α'
  apply Forgettable.rec (t := h)
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun Α inside v _ =>
      ∀ Α' : BC.LftSet,
        (∀ β ∈ Α, inside = true ∨ BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ) →
        Forgettable D Δ Γ Α' inside v)
  case refl => intros; trivial
  case transRule => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case mutLoan => intros; trivial
  case cyclicMutLoan => intros; trivial
  case cyclicMutBorrow => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case virtualMutLoanDeadLeft => intros; trivial
  case fakeMutLoanDeadLeft => intros; trivial
  case shrLoan => intros; trivial
  case shrLoanDeadLeft => intros; trivial
  case box => intros; trivial
  case tuple => intros; trivial
  case bot => intros; trivial
  case botBotEmpty => intros; trivial
  case botBotValue => intros; trivial
  case mutBorrowDeadRight => intros; trivial
  case shrBorrowDeadRight => intros; trivial
  case virtualMutLoanRight => intros; trivial
  case fakeMutLoanRight => intros; trivial
  case shrLoanRight => intros; trivial
  case adt => intros; trivial
  case lit =>
    intros
    rename_i hv _ _
    exact .lit hv
  case var =>
    intros
    rename_i hv hconstraint hmono _ _
    exact .var hv hconstraint hmono
  case tuple =>
    intros
    rename_i hv _ ih Α'' hΑ''
    exact .tuple hv (fun i hi => ih i hi Α'' hΑ'')
  case mutBorrow =>
    -- `Forgettable-MutableBorrow` resets the index, so its premises are reused
    intros
    rename_i hv hto hsub hinner _ _ _
    exact .mutBorrow hv hto hsub hinner
  case deadMutBorrow =>
    intros
    rename_i hv hbc _ hΑ''
    exact .deadMutBorrow hv (hbc.change_alpha hΑ'')
  case mutLoan =>
    intros
    rename_i hv hbc _ hΑ''
    exact .mutLoan hv (hbc.change_alpha hΑ'')
  case cyclicMutLoan =>
    intros
    rename_i hv hbc _ hΑ''
    exact .cyclicMutLoan hv (hbc.change_alpha hΑ'')
  case cyclicMutBorrow =>
    -- the BC premise sits at `inside = true`, where the index is inert
    intros
    rename_i hv hsub hbc _ _
    exact .cyclicMutBorrow hv hsub hbc.change_alpha_inside
  case virtualMutLoan =>
    intros
    rename_i hv hbc _ ih Α'' hΑ''
    exact .virtualMutLoan hv (hbc.change_alpha hΑ'') (ih Α'' hΑ'')
  case fakeMutLoan =>
    intros
    rename_i hv hallow _ ih Α'' hΑ''
    exact .fakeMutLoan hv hallow (ih Α'' hΑ'')
  case shrLoan =>
    intros
    rename_i hv hvis _ ih Α'' hΑ''
    refine .shrLoan hv (fun hvistrue => ?_) (ih Α'' hΑ'')
    rcases hvis hvistrue with hin | hdead | ⟨γ, hγ, hle⟩
    · exact Or.inl hin
    · exact Or.inr (Or.inl hdead)
    · rcases hΑ'' γ hγ with hin | hdead | ⟨δ, hδ, hle'⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl (BC.LftDead.leDead hdead hle))
      · exact Or.inr (Or.inr ⟨δ, hδ, BC.LftLe.trans hle hle'⟩)
  case shrBorrow =>
    intros
    rename_i hv _ _
    exact .shrBorrow hv
  case deadShrBorrow =>
    intros
    rename_i hv _ _
    exact .deadShrBorrow hv
  case box =>
    intros
    rename_i hv _ ih Α'' hΑ''
    exact .box hv (ih Α'' hΑ'')
  case adt =>
    intros
    rename_i hv hd hlenα hlenτ hidx hm hlenvs hclause _ ih Α'' hΑ''
    exact .adt hv hd hlenα hlenτ hidx hm hlenvs
      (fun hc => (hclause hc).change_alpha hΑ'')
      (fun k hk => ih k hk Α'' hΑ'')
  case bot =>
    intros
    rename_i hv _ _
    exact .bot hv

/-- A forgettability derivation with no enclosing shared loan is a derivation at
    any `Α`. -/
theorem Forgettable.of_empty_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ ∅ inside v) :
    Forgettable D Δ Γ Α inside v :=
  h.change_alpha (fun β hβ => absurd hβ (Finset.notMem_empty β))

/-- The `BC.AlphaRetarget`-shaped special case of `Forgettable.change_alpha`:
    every lifetime of `Α` is either dead or subsumed by one of `Α'`, whatever
    `inside` is. -/
theorem Forgettable.retarget_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ Α inside v)
    (hΑ : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ) :
    Forgettable D Δ Γ Α' inside v :=
  h.change_alpha (fun β hβ => Or.inr (hΑ β hβ))

/-- **Retargeting the enclosing shared-loan set** for LLBCα well-formedness: the
    counterpart of `BC.Subtype.change_alpha` and `BC.Subtype.relax_alpha` taken
    together, and the primitive from which weakening in `Α`, lifting from `∅`
    and collapsing to `∅` all follow.

    `Α` occurs only *positively* in `Value.WellFormed`. The sole clause that
    reads it is the hidden shared loan's
    `dead(α?) ∨ ∃ γ ∈ Α, α? ≤ γ?`, whose two disjuncts compose with `hΑ` —
    the first is already the conclusion, and the second either inherits `hΑ`'s
    deadness downwards (`BC.LftDead.leDead`) or its subsumption by
    transitivity. Every other occurrence is either `insert α? Α` — which
    retargets pointwise, the head by reflexivity — or a `HasType` /
    `subtypeSequence` / `Forgettable` premise at `Α`, retargeted under the very
    same hypothesis.

    The `LftDead Γ β` disjunct is exactly what
    `Subtype-SharedLoan-Dead-Left` needs: dropping an enclosing shared loan of a
    dead lifetime moves the payload from `insert α Α` back to `Α`. It carries
    **no** `allowDead` condition, and that is the point of the clause's liveness
    requirement on the justifier: a *dead* `β` is never anybody's justifier, so
    removing it from `Α` cannot strand a hidden loan, whatever the mode. -/
theorem Value.WellFormed.change_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ Α allowDead)
    (hΑ : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ) :
    v.WellFormed D Δ Γ Α' allowDead := by
  have key : ∀ n, ∀ {v : Value} {Α Α' : BC.LftSet} {allowDead : Bool},
      v.WellFormed D Δ Γ Α allowDead →
      (∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ) →
      sizeOf v < n → v.WellFormed D Δ Γ Α' allowDead := by
    intro n
    induction n with
    | zero =>
        intro v Α Α' allowDead hwf hΑ hsize
        omega
    | succ n ih =>
        intro v Α Α' allowDead hwf hΑ hsize
        have hΑ' : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ := hΑ
        cases v with
        | lit _ => trivial
        | var name w =>
            obtain ⟨τ, hlookup, hwfInner, htype, hfrozen, hwfτ, hforget⟩ := hwf
            exact ⟨τ, hlookup,
              ih hwfInner hΑ (by simp_all; omega),
              htype.retarget_alpha hΑ', hfrozen, hwfτ, hforget⟩
        | tuple vs =>
            have listKey : ∀ vs : List Value,
                Values.WellFormed D Δ Γ Α vs allowDead →
                sizeOf vs < n + 1 →
                Values.WellFormed D Δ Γ Α' vs allowDead := by
              intro vs
              induction vs with
              | nil => intro _ _; trivial
              | cons w ws ihTail =>
                  intro hws hsz
                  exact ⟨ih hws.1 hΑ (by simp at hsz; omega),
                    ihTail hws.2 (by simp at hsz ⊢; omega)⟩
            exact listKey vs hwf (by
              simp only [Value.tuple.sizeOf_spec] at hsize; omega)
        | mutLoan _ _ _ _ _ _ =>
            exact ⟨hwf.1, hwf.2.1, hwf.2.2.1.retarget_alpha hΑ',
              hwf.2.2.2.1, hwf.2.2.2.2⟩
        | mutBorrow _ _ _ _ w => exact hwf
        | deadMutBorrow _ _ _ wopt =>
            cases wopt with
            | none => exact hwf
            | some w =>
                exact ⟨hwf.1, hwf.2.1, hwf.2.2.1.retarget_alpha hΑ',
                  hwf.2.2.2.1.retarget_alpha hΑ',
                  ih hwf.2.2.2.2.1 hΑ (by simp_all; omega),
                  hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2⟩
        | cyclicMutLoan _ _ _ _ _ =>
            exact ⟨hwf.1, hwf.2.1.retarget_alpha hΑ', hwf.2.2.1, hwf.2.2.2⟩
        | cyclicMutBorrow _ _ _ _ w => exact hwf
        | virtualMutLoan α₀ α w τ_f τs =>
            refine ⟨ih hwf.1 hΑ (by simp_all; omega), hwf.2.1,
              hwf.2.2.1.retarget_alpha ?_, hwf.2.2.2.1.retarget_alpha hΑ',
              hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2⟩
            intro β hβ
            rcases hΑ β hβ with hdead | ⟨γ, hγ, hle⟩
            · exact Or.inl ((BC.Ctx.Le.kill_self Γ (some α₀)).lftDead hdead)
            · exact Or.inr ⟨γ, hγ, (BC.Ctx.Le.kill_self Γ (some α₀)).lftLe hle⟩
        | fakeMutLoan α w =>
            change w.WellFormed D Δ Γ Α allowDead at hwf
            have hwSize : sizeOf w < n := by
              have hwBound :
                  sizeOf w + 1 ≤ sizeOf (Value.fakeMutLoan α w) := by
                simp only [Value.fakeMutLoan.sizeOf_spec]
                omega
              omega
            exact ih (v := w) hwf hΑ hwSize
        | shrLoan vis ℓ α w =>
            have hwSize : sizeOf w < n := by
              have hwBound :
                  sizeOf w + 1 ≤ sizeOf (Value.shrLoan vis ℓ α w) := by
                simp only [Value.shrLoan.sizeOf_spec]
                omega
              omega
            refine ⟨fun hvis => ?_, ih hwf.2 ?_ hwSize⟩
            · rcases hwf.1 hvis with hdead | ⟨γ, hγ, hle, hnd⟩
              · exact Or.inl hdead
              · rcases hΑ γ hγ with hdeadγ | ⟨δ, hδ, hle'⟩
                · exact absurd hdeadγ hnd
                · exact Or.inr ⟨δ, hδ, BC.LftLe.trans hle hle',
                    fun hdδ => hnd (BC.LftDead.leDead hdδ hle')⟩
            · cases vis with
              | false => exact hΑ
              | true =>
                  intro β hβ
                  rcases Finset.mem_insert.mp hβ with rfl | hβ
                  · exact Or.inr ⟨β, Finset.mem_insert_self _ _, BC.LftLe.refl rfl⟩
                  · rcases hΑ β hβ with hdead | ⟨γ, hγ, hle⟩
                    · exact Or.inl hdead
                    · exact Or.inr ⟨γ, Finset.mem_insert_of_mem hγ, hle⟩
        | shrBorrow _ _ _ _ _ _ => exact hwf
        | deadShrBorrow _ _ wopt =>
            cases wopt with
            | none => exact hwf
            | some w =>
                exact ⟨hwf.1, hwf.2.1, hwf.2.2.1.retarget_alpha hΑ',
                  ih hwf.2.2.2.1 hΑ (by simp_all; omega), hwf.2.2.2.2⟩
        | box w =>
            change w.WellFormed D Δ Γ Α allowDead at hwf
            have hwSize : sizeOf w < n := by
              have hwBound : sizeOf w + 1 ≤ sizeOf (Value.box w) := by
                simp only [Value.box.sizeOf_spec]
                omega
              omega
            exact ih (v := w) hwf hΑ hwSize
        | bot wopt τ =>
            cases wopt with
            | none => exact hwf
            | some w =>
                exact ⟨hwf.1.retarget_alpha hΑ', hwf.2.1,
                  ih hwf.2.2.1 hΑ (by simp_all; omega), hwf.2.2.2⟩
        | adt T n? cons αs τs vs =>
            simp only [Value.WellFormed] at hwf ⊢
            obtain ⟨⟨T_d, hd, hα, hτ, hmatch⟩, hvs, hwfa⟩ := hwf
            have listKey : ∀ vs : List Value,
                Values.WellFormed D Δ Γ Α vs allowDead →
                sizeOf vs < n + 1 →
                Values.WellFormed D Δ Γ Α' vs allowDead := by
              intro vs
              induction vs with
              | nil => intro _ _; trivial
              | cons w ws ihTail =>
                  intro hws hsz
                  exact ⟨ih hws.1 hΑ (by simp at hsz; omega),
                    ihTail hws.2 (by simp at hsz ⊢; omega)⟩
            have hvsSize : sizeOf vs < n + 1 := by
              simp only [Value.adt.sizeOf_spec] at hsize
              omega
            refine ⟨⟨T_d, hd, hα, hτ, ?_⟩, listKey vs hvs hvsSize, hwfa⟩
            obtain ⟨m, hm, hmlt, hrest⟩ := hmatch
            refine ⟨m, hm, hmlt, fun τf hτf => ?_⟩
            obtain ⟨hlen, hcompat, htype⟩ := hrest τf hτf
            exact ⟨hlen, hcompat,
              fun hc k hk hk' => (htype hc k hk hk').retarget_alpha hΑ'⟩
  exact key (sizeOf v + 1) h hΑ (Nat.lt_succ_self _)

/-- **Relaxing the enclosing shared-loan set upwards.** The special case of
    `Value.WellFormed.change_alpha` in which no lifetime is dropped: every
    lifetime of `Α` is replaced by one above it in `Α'`. -/
theorem Value.WellFormed.relax_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ Α allowDead)
    (hΑ : ∀ β ∈ Α, ∃ γ ∈ Α', BC.LftLe Γ β γ) :
    v.WellFormed D Δ Γ Α' allowDead :=
  h.change_alpha (fun β hβ => Or.inr (hΑ β hβ))

/-- Well-formedness only ever *weakens* as the enclosing shared-loan set grows:
    the set is tested positively, by the hidden shared loan's subsumption side
    condition. -/
theorem Value.WellFormed.mono_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ Α allowDead) (hsub : Α ⊆ Α') :
    v.WellFormed D Δ Γ Α' allowDead :=
  h.change_alpha (fun β hβ => Or.inr ⟨β, hsub hβ, BC.LftLe.refl rfl⟩)

/-- A value well formed with no enclosing shared loan is well formed at any
    `Α`. -/
theorem Value.WellFormed.of_empty_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ ∅ allowDead) :
    v.WellFormed D Δ Γ Α allowDead :=
  h.mono_alpha (Finset.empty_subset Α)

/-- A value all of whose enclosing shared loans are dead is well formed at `∅`,
    **at either mode**: since the clause demands a *live* justifier, a dead
    enclosing loan justifies nothing, so deleting it costs nothing. -/
theorem Value.WellFormed.to_empty_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ Α allowDead)
    (hdead : ∀ β ∈ Α, BC.LftDead Γ β) :
    v.WellFormed D Δ Γ ∅ allowDead :=
  h.change_alpha (fun β hβ => Or.inl (hdead β hβ))

/-- The list counterpart of `Value.WellFormed.change_alpha`. -/
theorem Values.WellFormed.change_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (h : Values.WellFormed D Δ Γ Α vs allowDead)
    (hΑ : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ) :
    Values.WellFormed D Δ Γ Α' vs allowDead := by
  induction vs with
  | nil => trivial
  | cons w ws ih => exact ⟨h.1.change_alpha hΑ, ih h.2⟩

/-- The list counterpart of `Value.WellFormed.relax_alpha`. -/
theorem Values.WellFormed.relax_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (h : Values.WellFormed D Δ Γ Α vs allowDead)
    (hΑ : ∀ β ∈ Α, ∃ γ ∈ Α', BC.LftLe Γ β γ) :
    Values.WellFormed D Δ Γ Α' vs allowDead :=
  h.change_alpha (fun β hβ => Or.inr (hΑ β hβ))

/-- The list counterpart of `Value.WellFormed.mono_alpha`. -/
theorem Values.WellFormed.mono_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (h : Values.WellFormed D Δ Γ Α vs allowDead) (hsub : Α ⊆ Α') :
    Values.WellFormed D Δ Γ Α' vs allowDead :=
  h.change_alpha (fun β hβ => Or.inr ⟨β, hsub hβ, BC.LftLe.refl rfl⟩)

/-- The list counterpart of `Value.WellFormed.of_empty_alpha`. -/
theorem Values.WellFormed.of_empty_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (h : Values.WellFormed D Δ Γ ∅ vs allowDead) :
    Values.WellFormed D Δ Γ Α vs allowDead :=
  h.mono_alpha (Finset.empty_subset Α)

/-- The list counterpart of `Value.WellFormed.to_empty_alpha`. -/
theorem Values.WellFormed.to_empty_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (h : Values.WellFormed D Δ Γ Α vs allowDead)
    (hdead : ∀ β ∈ Α, BC.LftDead Γ β) :
    Values.WellFormed D Δ Γ ∅ vs allowDead :=
  h.change_alpha (fun β hβ => Or.inl (hdead β hβ))


/-- LLBCα forgettability is preserved by lifetime-context weakening. -/
theorem Forgettable.mono {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : BC.LftSet}
    {inside : Bool} {v : Value}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (h : Forgettable D Δ Γ Α inside v) :
    Forgettable D Δ Γ' Α inside v := by
  apply Forgettable.rec (t := h)
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun Α inside v _ => Forgettable D Δ Γ' Α inside v)
  case refl => intros; trivial
  case transRule => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case mutLoan => intros; trivial
  case cyclicMutLoan => intros; trivial
  case cyclicMutBorrow => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case virtualMutLoanDeadLeft => intros; trivial
  case fakeMutLoanDeadLeft => intros; trivial
  case shrLoan => intros; trivial
  case shrLoanDeadLeft => intros; trivial
  case box => intros; trivial
  case tuple => intros; trivial
  case bot => intros; trivial
  case botBotEmpty => intros; trivial
  case botBotValue => intros; trivial
  case mutBorrowDeadRight => intros; trivial
  case shrBorrowDeadRight => intros; trivial
  case virtualMutLoanRight => intros; trivial
  case fakeMutLoanRight => intros; trivial
  case shrLoanRight => intros; trivial
  case adt => intros; trivial
  case lit =>
    intros
    exact .lit (by assumption)
  case var =>
    intros
    exact .var (by assumption) (by assumption) (by assumption)
  case tuple =>
    intros
    exact .tuple (by assumption) (by aesop)
  case mutBorrow =>
    intros
    exact .mutBorrow (by assumption) (by assumption)
      ((by assumption : BC.Subtype _ _ _ _ _ _).mono (hΓΓ'.kill _))
      (by assumption)
  case deadMutBorrow =>
    intros
    exact .deadMutBorrow (by assumption)
      ((by assumption : BC.Forgettable _ _ _ _ _ _).mono hΓΓ')
  case mutLoan =>
    intros
    exact .mutLoan (by assumption)
      ((by assumption : BC.Forgettable _ _ _ _ _ _).mono hΓΓ')
  case cyclicMutLoan =>
    intros
    exact .cyclicMutLoan (by assumption)
      ((by assumption : BC.Forgettable _ _ _ _ _ _).mono hΓΓ')
  case cyclicMutBorrow =>
    intros
    exact .cyclicMutBorrow (by assumption)
      ((by assumption : BC.Subtype _ _ _ _ _ _).mono hΓΓ')
      ((by assumption : BC.Forgettable _ _ _ _ _ _).mono hΓΓ')
  case virtualMutLoan =>
    intros
    exact .virtualMutLoan (by assumption)
      ((by assumption : BC.Forgettable _ _ _ _ _ _).mono hΓΓ')
      (by assumption)
  case fakeMutLoan =>
    intros
    exact .fakeMutLoan (by assumption)
      ((by assumption : _ ∨ _).imp_right hΓΓ'.lftDead)
      (by assumption)
  case shrLoan =>
    intros
    rename_i he hvis _ ih
    refine .shrLoan he (fun hv => ?_) ih
    rcases hvis hv with hin | hdead | ⟨γ, hγ, hle⟩
    · exact Or.inl hin
    · exact Or.inr (Or.inl (hΓΓ'.lftDead hdead))
    · exact Or.inr (Or.inr ⟨γ, hγ, hΓΓ'.lftLe hle⟩)
  case shrBorrow =>
    intros
    exact .shrBorrow (by assumption)
  case deadShrBorrow =>
    intros
    exact .deadShrBorrow (by assumption)
  case box =>
    intros
    exact .box (by assumption) (by assumption)
  case adt =>
    intros
    rename_i he hd hlenβ hlenτ' hidx hm hlenvs hclause _ ih
    exact .adt he hd hlenβ hlenτ' hidx hm hlenvs
      (fun hc => (hclause hc).mono hΓΓ') ih
  case bot =>
    intros
    exact .bot (by assumption)

/-- Deep frozen BC types remain frozen when the frozen set grows. -/
private theorem BCValueAllFrozenDeep.mono {Γ Γ' : LftCtx} {τ : BC.Value}
    (hΓΓ' : Γ.frozen ⊆ Γ'.frozen)
    (h : BCValueAllFrozenDeep Γ τ) :
    BCValueAllFrozenDeep Γ' τ := by
  have hopt : ∀ {α : Option Lifetime},
      BC.LftFrozenOpt Γ α → BC.LftFrozenOpt Γ' α := by
    intro α hα
    cases α with
    | none => exact hα.elim
    | some α => exact hΓΓ' hα
  induction τ using BC.Value.induct with
  | lit => simp only [BCValueAllFrozenDeep]
  | var => simp only [BCValueAllFrozenDeep]
  | tuple τs ihs =>
      simp only [BCValueAllFrozenDeep] at h ⊢
      intro τ hmem
      exact ihs τ hmem (h τ hmem)
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [BCValueAllFrozenDeep] at h ⊢
      exact ⟨hopt h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih
  | mutLoan α τ ih
  | shrLoan α τ ih =>
      simp only [BCValueAllFrozenDeep] at h ⊢
      exact ⟨hopt h.1, ih h.2⟩
  | box τ ih =>
      simp only [BCValueAllFrozenDeep] at h ⊢
      exact ih h
  | bot τ ih =>
      simp only [BCValueAllFrozenDeep]
  | adt _ αs τs ihs =>
      simp only [BCValueAllFrozenDeep] at h ⊢
      exact ⟨fun α hα => hopt (h.1 α hα), fun τ hτ => ihs τ hτ (h.2 τ hτ)⟩
  | cons _ _ αs τs υs ihτ ihυ =>
      simp only [BCValueAllFrozenDeep] at h ⊢
      exact ⟨fun α hα => hopt (h.1 α hα), fun τ hτ => ihτ τ hτ (h.2.1 τ hτ),
        fun υ hυ => ihυ υ hυ (h.2.2 υ hυ)⟩

/-- Frozen LLBCα values remain frozen when the frozen set grows. -/
theorem Value.Frozen.mono {Γ Γ' : LftCtx} {v : Value}
    (hΓΓ' : Γ.frozen ⊆ Γ'.frozen) (h : v.Frozen Γ) :
    v.Frozen Γ' := by
  have hopt : ∀ {α : Option Lifetime},
      BC.LftFrozenOpt Γ α → BC.LftFrozenOpt Γ' α := by
    intro α hα
    cases α with
    | none => exact hα.elim
    | some α => exact hΓΓ' hα
  have key : ∀ n, ∀ {v : Value}, v.Frozen Γ →
      sizeOf v < n → v.Frozen Γ' := by
    intro n
    induction n with
    | zero =>
        intro v h hsize
        omega
    | succ n ih =>
        intro v h hsize
        cases v with
        | lit _ => trivial
        | var name v =>
            change v.Frozen Γ at h
            apply ih h
            have hvBound :
                sizeOf v + 1 ≤ sizeOf (Value.var name v) := by
              simp only [Value.var.sizeOf_spec]
              omega
            omega
        | tuple vs =>
            have listKey : ∀ vs : List Value,
                Values.Frozen Γ vs →
                sizeOf (Value.tuple vs) < n + 1 →
                Values.Frozen Γ' vs := by
              intro vs
              induction vs with
              | nil =>
                  intro h hsize
                  trivial
              | cons v vs ihTail =>
                  intro h hsize
                  exact ⟨ih h.1 (by simp at hsize; omega),
                    ihTail h.2 (by simp at hsize ⊢; omega)⟩
            exact listKey vs h hsize
        | mutLoan _ _ _ _ _ _ =>
            exact ⟨hΓΓ' h.1, hΓΓ' h.2.1,
              BCValueAllFrozenDeep.mono hΓΓ' h.2.2.1,
              fun τ hmem =>
                BCValueAllFrozenDeep.mono hΓΓ' (h.2.2.2 τ hmem)⟩
        | mutBorrow _ _ _ _ v =>
            exact ⟨hΓΓ' h.1, hopt h.2.1,
              BCValueAllFrozenDeep.mono hΓΓ' h.2.2.1,
              ih h.2.2.2 (by simp_all; omega)⟩
        | deadMutBorrow _ _ _ vopt =>
            cases vopt with
            | none =>
                exact ⟨hopt h.1,
                  BCValueAllFrozenDeep.mono hΓΓ' h.2.1,
                  BCValueAllFrozenDeep.mono hΓΓ' h.2.2⟩
            | some v =>
                exact ⟨hopt h.1,
                  BCValueAllFrozenDeep.mono hΓΓ' h.2.1,
                  BCValueAllFrozenDeep.mono hΓΓ' h.2.2.1,
                  ih h.2.2.2 (by simp_all; omega)⟩
        | cyclicMutLoan _ _ _ _ _ =>
            -- `Value.Frozen` of a cyclic mutable loan is `False`, so there is
            -- nothing to transport.
            exact h.elim
        | cyclicMutBorrow _ _ _ _ v =>
            exact ⟨hopt h.1,
              BCValueAllFrozenDeep.mono hΓΓ' h.2.1,
              BCValueAllFrozenDeep.mono hΓΓ' h.2.2.1,
              ih h.2.2.2 (by simp_all; omega)⟩
        | virtualMutLoan _ _ v _ _ =>
            exact ⟨hΓΓ' h.1, hΓΓ' h.2.1,
              ih h.2.2.1 (by simp_all; omega),
              BCValueAllFrozenDeep.mono hΓΓ' h.2.2.2.1,
              fun τ hmem =>
                BCValueAllFrozenDeep.mono hΓΓ' (h.2.2.2.2 τ hmem)⟩
        | fakeMutLoan _ v
        | shrLoan _ _ v =>
            exact ⟨hopt h.1, ih h.2 (by simp_all; omega)⟩
        | shrBorrow _ _ _ _ _ _ =>
            exact ⟨hΓΓ' h.1,
              BCValueAllFrozenDeep.mono hΓΓ' h.2.1,
              hopt h.2.2.1,
              BCValueAllFrozenDeep.mono hΓΓ' h.2.2.2⟩
        | deadShrBorrow _ _ vopt =>
            cases vopt with
            | none =>
                exact ⟨hopt h.1,
                  BCValueAllFrozenDeep.mono hΓΓ' h.2⟩
            | some v =>
                exact ⟨hopt h.1,
                  BCValueAllFrozenDeep.mono hΓΓ' h.2.1,
                  ih h.2.2 (by simp_all; omega)⟩
        | box v =>
            change v.Frozen Γ at h
            apply ih h
            have hvBound : sizeOf v + 1 ≤ sizeOf (Value.box v) := by
              simp only [Value.box.sizeOf_spec]
              omega
            omega
        | bot vopt τ =>
            cases vopt with
            | none => trivial
            | some v =>
                change v.Frozen Γ at h
                apply ih h
                have hvBound :
                    sizeOf v + 1 ≤ sizeOf (Value.bot (some v) τ) := by
                  simp only [Value.bot.sizeOf_spec,
                    Option.some.sizeOf_spec]
                  omega
                omega
        | adt _ _ _ αs τs vs =>
            have listKey : ∀ vs : List Value,
                Values.Frozen Γ vs →
                sizeOf vs < n + 1 →
                Values.Frozen Γ' vs := by
              intro vs
              induction vs with
              | nil =>
                  intro h hsize
                  trivial
              | cons v vs ihTail =>
                  intro h hsize
                  exact ⟨ih h.1 (by simp at hsize; omega),
                    ihTail h.2 (by simp at hsize ⊢; omega)⟩
            refine ⟨fun α hα => hopt (h.1 α hα),
              fun τ hτ => BCValueAllFrozenDeep.mono hΓΓ' (h.2.1 τ hτ),
              listKey vs h.2.2 ?_⟩
            simp only [Value.adt.sizeOf_spec] at hsize
            omega
  exact key (sizeOf v + 1) h (Nat.lt_succ_self _)

/-- Value well-formedness is preserved by lifetime-context weakening.

    The shared-loan clause requires a hidden loan's justifier to be *live*, and
    that is an *anti*-monotone condition: a weakening may kill lifetimes,
    turning a legal live justifier into a dead one. At the permissive mode the
    loan then falls back on the deadness disjunct — killing the justifier kills
    the loan's own lifetime too, by `Lft-Le-Dead` — so the extra premise
    `hDeadBack`, which says the weakening kills nothing, is only needed at the
    strict mode. -/
theorem Value.WellFormed.mono {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool} {v : Value}
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hFrozenSubset : Γ.frozen ⊆ Γ'.frozen)
    (hDeadBack : allowDead = false →
      ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α)
    (hwf : v.WellFormed D Δ Γ Α allowDead) :
    v.WellFormed D Δ Γ' Α allowDead := by
  have key : ∀ n, ∀ {v : Value} {Α : BC.LftSet} {allowDead : Bool},
      (allowDead = false →
        ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α) →
      v.WellFormed D Δ Γ Α allowDead →
      sizeOf v < n → v.WellFormed D Δ Γ' Α allowDead := by
    intro n
    induction n with
    | zero =>
        intro v Α allowDead hDeadBack hwf hsize
        omega
    | succ n ih =>
        intro v Α allowDead hDeadBack hwf hsize
        cases v with
        | lit _ => trivial
        | var name v =>
            obtain ⟨τ, hlookup, hwfInner, htype, hvalueFrozen, hwfτ,
              hforget⟩ := hwf
            exact ⟨τ, hlookup,
              ih (fun h => absurd h (by simp)) hwfInner (by simp_all; omega),
              htype.mono hΓΓ', hvalueFrozen.mono hFrozenSubset, hwfτ,
              fun inside hinside => (hforget inside hinside).mono hΓΓ'⟩
        | tuple vs =>
            have listKey : ∀ vs : List Value,
                Values.WellFormed D Δ Γ Α vs allowDead →
                sizeOf (Value.tuple vs) < n + 1 →
                Values.WellFormed D Δ Γ' Α vs allowDead := by
              intro vs
              induction vs with
              | nil =>
                  intro hwf hsize
                  trivial
              | cons v vs ihTail =>
                  intro hwf hsize
                  exact ⟨ih hDeadBack hwf.1 (by simp at hsize; omega),
                    ihTail hwf.2 (by simp at hsize ⊢; omega)⟩
            exact listKey vs hwf hsize
        | mutLoan _ _ _ _ _ _ =>
            exact ⟨hΓΓ'.lftLe hwf.1,
              fun hvis => hΓΓ'.lftDead (hwf.2.1 hvis),
              hwf.2.2.1.mono hΓΓ',
              hwf.2.2.2.1, hwf.2.2.2.2⟩
        | mutBorrow _ _ _ _ v =>
            exact ⟨hΓΓ'.lftLe hwf.1, hwf.2.1,
              ih hDeadBack hwf.2.2.1 (by simp_all; omega), hwf.2.2.2⟩
        | deadMutBorrow _ _ _ vopt =>
            cases vopt with
            | none =>
                exact ⟨hwf.1, hΓΓ'.lftDead hwf.2.1, hwf.2.2.1, hwf.2.2.2⟩
            | some v =>
                exact ⟨hwf.1, hΓΓ'.lftDead hwf.2.1,
                  hwf.2.2.1.mono hΓΓ',
                  hwf.2.2.2.1.mono hΓΓ',
                  ih (fun h => absurd h (by simp)) hwf.2.2.2.2.1 (by simp_all; omega),
                  hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2⟩
        | cyclicMutLoan _ _ _ _ _ =>
            exact ⟨fun hvis => hΓΓ'.lftDead (hwf.1 hvis),
              hwf.2.1.mono hΓΓ',
              hwf.2.2.1, hwf.2.2.2⟩
        | cyclicMutBorrow _ _ _ _ v =>
            exact ⟨hwf.1, hΓΓ'.lftDead hwf.2.1,
              hwf.2.2.1.mono hΓΓ',
              ih (fun h => absurd h (by simp)) hwf.2.2.2.1 (by simp_all; omega),
              hwf.2.2.2.2.1, hwf.2.2.2.2.2⟩
        | virtualMutLoan _ _ v _ _ =>
            exact ⟨ih hDeadBack hwf.1 (by simp_all; omega),
              hΓΓ'.lftLe hwf.2.1,
              hwf.2.2.1.mono (hΓΓ'.kill _),
              hwf.2.2.2.1.mono hΓΓ',
              hwf.2.2.2.2.1.mono hΓΓ',
              hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2⟩
        | fakeMutLoan α v =>
            change v.WellFormed D Δ Γ Α allowDead at hwf
            apply ih hDeadBack hwf
            have hvBound :
                sizeOf v + 1 ≤ sizeOf (Value.fakeMutLoan α v) := by
              simp only [Value.fakeMutLoan.sizeOf_spec]
              omega
            have hvSucc := lt_of_le_of_lt hvBound hsize
            omega
        | shrLoan vis ℓ α v =>
            have hvSize : sizeOf v < n := by
              have hvBound :
                  sizeOf v + 1 ≤ sizeOf (Value.shrLoan vis ℓ α v) := by
                simp only [Value.shrLoan.sizeOf_spec]
                omega
              have hvSucc := lt_of_le_of_lt hvBound hsize
              omega
            refine ⟨fun hvis => ?_, ih hDeadBack hwf.2 hvSize⟩
            rcases hwf.1 hvis with hdead | ⟨γ, hγ, hle, hnd⟩
            · exact Or.inl ⟨hdead.1, hΓΓ'.lftDead hdead.2⟩
            · by_cases hdγ : BC.LftDead Γ' γ
              · by_cases hAD : allowDead = true
                · exact Or.inl ⟨hAD, BC.LftDead.leDead hdγ (hΓΓ'.lftLe hle)⟩
                · exact absurd (hDeadBack (by simpa using hAD) γ hdγ) hnd
              · exact Or.inr ⟨γ, hγ, hΓΓ'.lftLe hle, hdγ⟩
        | shrBorrow _ _ _ _ _ _ =>
            exact ⟨hΓΓ'.lftLe hwf.1, hwf.2.1.mono hΓΓ',
              hwf.2.2.1, hwf.2.2.2⟩
        | deadShrBorrow _ _ vopt =>
            cases vopt with
            | none => exact ⟨hΓΓ'.lftDead hwf.1, hwf.2⟩
            | some v =>
                exact ⟨hΓΓ'.lftDead hwf.1, hwf.2.1,
                  hwf.2.2.1.mono hΓΓ',
                  ih (fun h => absurd h (by simp)) hwf.2.2.2.1 (by simp_all; omega),
                  hwf.2.2.2.2⟩
        | box v =>
            change v.WellFormed D Δ Γ Α allowDead at hwf
            apply ih hDeadBack hwf
            have hvBound : sizeOf v + 1 ≤ sizeOf (Value.box v) := by
              simp only [Value.box.sizeOf_spec]
              omega
            have hvSucc := lt_of_le_of_lt hvBound hsize
            omega
        | bot vopt _ =>
            cases vopt with
            | none => exact hwf
            | some v =>
                exact ⟨hwf.1.mono hΓΓ', hwf.2.1,
                  ih hDeadBack hwf.2.2.1 (by simp_all; omega), hwf.2.2.2⟩
        | adt T n? cons αs τs vs =>
            simp only [Value.WellFormed] at hwf ⊢
            obtain ⟨⟨T_d, hd, hα, hτ, hmatch⟩, hvs, hwfa⟩ := hwf
            have listKey : ∀ vs : List Value,
                Values.WellFormed D Δ Γ Α vs allowDead →
                sizeOf vs < n + 1 →
                Values.WellFormed D Δ Γ' Α vs allowDead := by
              intro vs
              induction vs with
              | nil =>
                  intro hwf hsize
                  trivial
              | cons v vs ihTail =>
                  intro hwf hsize
                  exact ⟨ih hDeadBack hwf.1 (by simp at hsize; omega),
                    ihTail hwf.2 (by simp at hsize ⊢; omega)⟩
            have hvsSize : sizeOf vs < n + 1 := by
              simp only [Value.adt.sizeOf_spec] at hsize
              omega
            refine ⟨⟨T_d, hd, hα, hτ, ?_⟩,
              listKey vs hvs hvsSize, hwfa⟩
            obtain ⟨m, hm, hmlt, hrest⟩ := hmatch
            refine ⟨m, hm, hmlt, fun τf hτf => ?_⟩
            obtain ⟨hlen, hcompat, htype⟩ := hrest τf hτf
            exact ⟨hlen, hcompat,
              fun hc k hk hk' => (htype hc k hk hk').mono hΓΓ'⟩
  exact key (sizeOf v + 1) hDeadBack hwf (Nat.lt_succ_self _)
theorem subtypeSequence.baseToLatest {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {τ_f : BC.Value}
    (hD : D.WellFormed)
    {τs : List BC.Value} (hwf : BC.Value.WellFormed D Δ.toBC τ_f)
    (h : subtypeSequence D Δ Γ Α τ_f τs) :
    BC.Subtype D Δ.toBC Γ Α τ_f (latestFuture τ_f τs) := by
  induction τs generalizing τ_f with
  | nil => exact .refl rfl
  | cons τ τs ih =>
      exact BC.Subtype.trans h.1
        (ih ((h.1.wellFormed_iff hD).mp hwf) h.2)

private theorem subtypeSequence.ofAppend {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {τ_f : BC.Value}
    {τs τs' : List BC.Value}
    (h : subtypeSequence D Δ Γ Α τ_f (τs ++ τs')) :
    subtypeSequence D Δ Γ Α (latestFuture τ_f τs) τs' := by
  induction τs generalizing τ_f with
  | nil => exact h
  | cons τ τs ih => exact ih h.2

theorem subtypeSequence.prefixLatest {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {τ_f : BC.Value}
    (hD : D.WellFormed)
    {τs τs' : List BC.Value} (hp : List.IsPrefix τs τs')
    (hwf : BC.Value.WellFormed D Δ.toBC τ_f)
    (h : subtypeSequence D Δ Γ Α τ_f τs') :
    BC.Subtype D Δ.toBC Γ Α (latestFuture τ_f τs) (latestFuture τ_f τs') := by
  obtain ⟨suffix, rfl⟩ := hp
  induction τs generalizing τ_f with
  | nil => exact subtypeSequence.baseToLatest hD hwf h
  | cons τ τs ih => exact ih ((h.1.wellFormed_iff hD).mp hwf) h.2

/-- The shape of the latest future is the shape of the base type. Unlike
`subtypeSequence.baseToLatest` this needs no well-formedness, because shapes are
`𝒟`-free. -/
theorem subtypeSequence.latestFuture_shape {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {τ_f : BC.Value}
    {τs : List BC.Value} (h : subtypeSequence D Δ Γ Α τ_f τs) :
    (latestFuture τ_f τs).shape = τ_f.shape := by
  induction τs generalizing τ_f with
  | nil => rfl
  | cons τ τs ih =>
      simp only [latestFuture]
      exact (ih h.2).trans (BC.Subtype.toShape h.1).symm

/-- Shape-only counterpart of `subtypeSequence.prefixLatest`. -/
theorem subtypeSequence.prefixLatest_shape {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {τ_f : BC.Value}
    {τs τs' : List BC.Value} (hp : List.IsPrefix τs τs')
    (h : subtypeSequence D Δ Γ Α τ_f τs') :
    (latestFuture τ_f τs).shape = (latestFuture τ_f τs').shape := by
  obtain ⟨suffix, rfl⟩ := hp
  induction τs generalizing τ_f with
  | nil => exact (subtypeSequence.latestFuture_shape h).symm
  | cons τ τs ih =>
      simp only [latestFuture]
      exact ih h.2

/-- LLBC^α shared subtyping is preserved by context weakening. -/
theorem SharedSubtypeVT.mono {Δ : TyVarCtx} {Γ Γ' : LftCtx} {v : Value} {τ : BC.Value}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (h : SharedSubtypeVT D Δ Γ v τ) :
    SharedSubtypeVT D Δ Γ' v τ := by
  induction h generalizing Γ' with
  | lit hv hτ => exact .lit hv hτ
  | var hv hτ hcontains => exact .var hv hτ hcontains
  | tuple hv hτ hlen _ ih =>
      exact .tuple hv hτ hlen (fun i hi => ih i hi hΓΓ')
  | mutBorrow hv hτ hα hcompat _ ih =>
      exact .mutBorrow hv hτ (hΓΓ'.lftLe hα) hcompat (ih hΓΓ')
  | cyclicMutBorrow hv hτ hα hpromise hcurrent =>
      exact .cyclicMutBorrow hv hτ (hΓΓ'.lftLe hα)
        hpromise (hcurrent.mono hΓΓ')
  | deadMutBorrow hv hτ hα hpromise hcurrent =>
      exact .deadMutBorrow hv hτ (hΓΓ'.lftLe hα)
        hpromise (hcurrent.mono hΓΓ')
  | deadMutBorrowSkip hv _ ih =>
      exact .deadMutBorrowSkip hv (ih hΓΓ')
  | shrBorrow hv hτ hα hshared =>
      exact .shrBorrow hv hτ (hΓΓ'.lftLe hα) (hshared.mono hΓΓ')
  | deadShrBorrow hv hτ hα hshared =>
      exact .deadShrBorrow hv hτ (hΓΓ'.lftLe hα)
        (hshared.mono hΓΓ')
  | deadShrBorrowSkip hv _ ih =>
      exact .deadShrBorrowSkip hv (ih hΓΓ')
  | mutLoan hv hα hmem hshared =>
      exact .mutLoan hv (hΓΓ'.lftLe hα) hmem (hshared.mono hΓΓ')
  | cyclicMutLoan hv hmem hshared =>
      exact .cyclicMutLoan hv hmem (hshared.mono hΓΓ')
  | virtualMutLoan hv hα hmem hshared =>
      exact .virtualMutLoan hv (hΓΓ'.lftLe hα) hmem (hshared.mono hΓΓ')
  | fakeMutLoan hv hτ hα _ ih =>
      exact .fakeMutLoan hv hτ (hΓΓ'.lftLe hα) (ih hΓΓ')
  | virtualMutLoanSkip hv _ ih =>
      exact .virtualMutLoanSkip hv (ih hΓΓ')
  | fakeMutLoanSkip hv _ ih =>
      exact .fakeMutLoanSkip hv (ih hΓΓ')
  | shrLoan hv hτ _ ih =>
      exact .shrLoan hv hτ (ih hΓΓ')
  | box hv hτ _ ih => exact .box hv hτ (ih hΓΓ')
  | botBot hv hτ hcompat => exact .botBot hv hτ hcompat
  | botEnter hv _ ih => exact .botEnter hv (ih hΓΓ')
  | bot hτ hcompat => exact .bot hτ hcompat
  | shrLoanLeft hv _ ih => exact .shrLoanLeft hv (ih hΓΓ')
  | mutLoanRight hτ _ ih =>
      exact .mutLoanRight hτ (ih (hΓΓ'.kill _))
  | shrLoanRight hτ _ ih =>
      exact .shrLoanRight hτ (ih hΓΓ')
  | mutBorrowDeadRight hτ hdead hcompat =>
      exact .mutBorrowDeadRight hτ (hΓΓ'.lftDead hdead) hcompat
  | shrBorrowDeadRight hτ hdead hcompat =>
      exact .shrBorrowDeadRight hτ (hΓΓ'.lftDead hdead) hcompat
  | adt hv hτ hd hcompat hidx hm hfield hlen _ ih =>
      exact .adt hv hτ hd hcompat hidx hm hfield hlen
        (fun k hk hk' => ih k hk hk' hΓΓ')
  | cons hv hτ hcompat hlen _ ih =>
      exact .cons hv hτ hcompat hlen (fun k hk => ih k hk hΓΓ')

mutual
/-- A well-formed value satisfies the deep convertibility invariant: the fields of an
    ADT are well formed whatever its `cons` flag. -/
theorem Value.WellFormed.consIndexedDeep {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool} :
    ∀ (v : Value), v.WellFormed D Δ Γ Α allowDead → v.ConsIndexedDeep
  | .lit _, _ => trivial
  | .var _ _, _ => trivial
  | .tuple vs, h => Values.WellFormed.consIndexedDeep (Δ := Δ) (Γ := Γ) vs h
  | .mutLoan .., _ => trivial
  | .mutBorrow _ _ _ _ v, h =>
      Value.WellFormed.consIndexedDeep (Δ := Δ) (Γ := Γ) v h.2.2.1
  | .deadMutBorrow .., _ => trivial
  | .cyclicMutLoan .., _ => trivial
  | .cyclicMutBorrow _ _ _ _ v, h =>
      Value.WellFormed.consIndexedDeep (Δ := Δ) (Γ := Γ) v h.2.2.2.1
  | .virtualMutLoan _ _ v _ _, h =>
      Value.WellFormed.consIndexedDeep (Δ := Δ) (Γ := Γ) v h.1
  | .fakeMutLoan _ v, h =>
      Value.WellFormed.consIndexedDeep (Δ := Δ) (Γ := Γ) v h
  | .shrLoan _ _ _ v, h =>
      Value.WellFormed.consIndexedDeep (Δ := Δ) (Γ := Γ) v h.2
  | .shrBorrow .., _ => trivial
  | .deadShrBorrow .., _ => trivial
  | .box v, h => Value.WellFormed.consIndexedDeep (Δ := Δ) (Γ := Γ) v h
  | .adt _ _ _ _ _ vs, h => by
      show (_ = true → _) ∧ Values.ConsIndexedDeep vs
      obtain ⟨_, _, _, _, _, hn, _⟩ := h.1
      exact ⟨fun _ => by simp [hn],
        Values.WellFormed.consIndexedDeep (Δ := Δ) (Γ := Γ) vs h.2.1⟩
  | .bot .., _ => trivial

private theorem Values.WellFormed.consIndexedDeep {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} :
    ∀ (vs : List Value), Values.WellFormed D Δ Γ Α vs allowDead → Values.ConsIndexedDeep vs
  | [], _ => trivial
  | v :: vs, h =>
      ⟨Value.WellFormed.consIndexedDeep (Δ := Δ) (Γ := Γ) v h.1,
        Values.WellFormed.consIndexedDeep (Δ := Δ) (Γ := Γ) vs h.2⟩
end

/-- Ordinary subtyping preserves the deep convertibility invariant.

    The interesting case is `Subtype-Adt`: its `cons' ⇒ isSome(n^?)` premise supplies
    the target's constructor index, and its field premises supply the fields by
    induction. Because `Value.ConsIndexedDeep` constrains the fields whatever the
    `cons` flag, the induction hypothesis applies even across a fold/unfold step, which
    is what lets the statement pass through `Subtype-Trans`. -/
theorem Subtype.consIndexedDeep {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γ Α Λ v v') (hv : v.ConsIndexedDeep) : v'.ConsIndexedDeep := by
  revert hv
  apply Subtype.rec (t := hsub)
    (motive_1 := fun _ _ v v' _ => v.ConsIndexedDeep → v'.ConsIndexedDeep)
    (motive_2 := fun _ _ _ _ => True)
  case adt =>
    intro _ Λ' v v' T n? cons cons' αs αs' τs τs' vs vs'
      hv hv' hsub hlen hsubs htyped hcons ih hdeep
    subst v
    subst v'
    exact ⟨hcons, Values.ConsIndexedDeep.of_get vs' (fun k hk =>
      ih k (by omega) (Values.ConsIndexedDeep.get hdeep.2 k (by omega)))⟩
  case tuple =>
    intro _ _ v v' vs vs' hv hv' hlen _ ih hdeep
    subst v; subst v'
    exact Values.ConsIndexedDeep.of_get vs' (fun k hk =>
      ih k (by omega) (Values.ConsIndexedDeep.get hdeep k (by omega)))
  case virtualMutLoanDeadLeft =>
    intro _ Λ' v v' v_inner α₀ α τ_f τ_seq vl
      hv hdead hlen hfirst hlast _ _ ih hdeep
    subst v
    subst hlast
    -- walk the chain from its first element, which is the payload
    have hc : (τ_f :: τ_seq).length = τ_seq.length + 1 := rfl
    have key : ∀ i (hi : i < vl.length), vl[i].ConsIndexedDeep := by
      intro i
      induction i with
      | zero => intro _; rw [hfirst]; exact hdeep
      | succ i ihi =>
          intro hi
          exact ih i (by omega) (ihi (by omega))
    exact key (τ_seq.length + 1) (by omega)
  all_goals (intros; subst_vars; first
    | trivial
    | assumption
    | simp_all [Value.ConsIndexedDeep])

/-- Ordinary subtyping keeps a well-formed value convertible to BC. -/
private theorem Subtype.consIndexed {Δ : TyVarCtx} {Γ : LftCtx} {Α Α₀ : BC.LftSet}
    {Λ : Finset LoanId} {allowDead : Bool} {v v' : Value}
    (hsub : Subtype D Δ Γ Α Λ v v') (hwf : v.WellFormed D Δ Γ Α₀ allowDead) :
    v'.ConsIndexed :=
  Value.ConsIndexedDeep.toConsIndexed _
    (hsub.consIndexedDeep (Value.WellFormed.consIndexedDeep _ hwf))

/-- LLBCα subtyping preserves liveness of every concrete mutable loan. -/
private theorem Values.MutLoansLive.pointwise {Γ : LftCtx} :
    ∀ (vs vs' : List Value) (hlen : vs.length = vs'.length),
      (∀ i (hi : i < vs.length),
        vs[i].MutLoansLive Γ → vs'[i].MutLoansLive Γ) →
      Values.MutLoansLive Γ vs → Values.MutLoansLive Γ vs' := by
  intro vs
  induction vs with
  | nil =>
      intro vs' hlen _ _
      cases vs' with
      | nil => trivial
      | cons v vs => simp at hlen
  | cons v vs ihTail =>
      intro vs' hlen hpoint h
      cases vs' with
      | nil => simp at hlen
      | cons v' vs' =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          exact ⟨hpoint 0 (by simp) h.1,
            ihTail vs' hlen
              (fun i hi hlive => hpoint (Nat.succ i) (by simp; omega) hlive)
              h.2⟩

/-- LLBCα subtyping preserves liveness of every concrete mutable loan. -/
private theorem Value.MutLoansLive.subtype {Δ : TyVarCtx} {Γ : LftCtx}
    (hΓ : LftCtxWellFormed Γ) {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (h : v.MutLoansLive Γ) (hsub : Subtype D Δ Γ Α Λ v v') :
    v'.MutLoansLive Γ := by
  revert h
  apply Subtype.rec (t := hsub)
    (motive_1 := fun _ _ v v' _ =>
      v.MutLoansLive Γ → v'.MutLoansLive Γ)
    (motive_2 := fun _ _ _ _ => True)
  case refl =>
    intro _ Λ v v' hv h
    subst v'
    exact h
  case transRule =>
    intro _ Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂ h
    exact ih₁₂ (ih₀₁ h)
  case mutBorrow =>
    intro _ Λ v v' ℓ α₀ α β τ_p τ'_p v_c v'_c
      hv hv' hα hpromise hinner ih h
    subst v
    subst v'
    exact ih h
  case cyclicMutBorrow =>
    intro _ Λ v v' ℓ α β τ_p τ_c τ'_p τ'_c v_c
      hv hv' hα hpromise hcurrent h
    subst v
    subst v'
    exact h
  case deadMutBorrow =>
    intro _ Λ v v' α β τ_p τ'_p τ_c τ'_c v_inner
      hv hv' hα hpromise hcurrent h
    subst v
    subst v'
    cases v_inner with
    | none => trivial
    | some v_inner => exact h
  case shrBorrow =>
    intros
    subst_vars
    trivial
  case deadShrBorrow =>
    intro _ Λ v v' α β τ τ' v_inner hv hv' hα hshared h
    subst v
    subst v'
    cases v_inner with
    | none => trivial
    | some v_inner => exact h
  case mutLoan =>
    intro _ Λ v v' vis vis' ℓ α₀ α β τ_f τs τs'
      hv hv' hα hprefix hseq hdead h
    subst v
    subst v'
    exact hΓ.2 α β h hα
  case cyclicMutLoan =>
    intros
    subst_vars
    trivial
  case virtualMutLoan =>
    intro _ Λ v v' v_inner v'_inner α₀ α β τ_f τ_v
      τs τs' hv hv' hα hprefix hinner hseq hto hbase
      hforget ih _ h
    subst v
    subst v'
    change v_inner.MutLoansLive Γ at h
    exact ih h
  case fakeMutLoan =>
    intro _ Λ v v' v_inner v'_inner α β
      hv hv' hα hinner ih h
    subst v
    subst v'
    exact ih h
  case virtualMutLoanDeadLeft =>
    intro _ Λ v v' v_inner α₀ α τ_f τs vl
      hv hdead hlen hfirst hlast hsubs htos ih h
    subst v
    change v_inner.MutLoansLive Γ at h
    have hmll : ∀ i (hi : i ≤ (τ_f :: τs).length),
        vl[i].MutLoansLive Γ := by
      intro i hi
      induction i with
      | zero =>
          rw [hfirst]
          exact h
      | succ i ihIndex =>
          exact ih i (Nat.lt_of_succ_le hi)
            (ihIndex (Nat.le_of_succ_le hi))
    have hlastMll :=
      hmll (τ_f :: τs).length (Nat.le_refl _)
    rw [hlast] at hlastMll
    exact hlastMll
  case fakeMutLoanDeadLeft =>
    intro _ Λ v v' v_inner α hv hdead hinner ih h
    subst v
    exact ih h
  case shrLoan =>
    intro _ Λ v v' v_inner v'_inner _ _ ℓ α β
      hv hv' hα _ hinner ih h
    subst v
    subst v'
    exact ih h
  case shrLoanDeadLeft =>
    intro _ Λ v v' v_inner _ ℓ α hv hdead hinner ih h
    subst v
    exact ih h
  case box =>
    intro _ Λ v v' v_inner v'_inner hv hv' hinner ih h
    subst v
    subst v'
    exact ih h
  case tuple =>
    intro _ Λ v v' vs vs' hv hv' hlen hsubs ih h
    subst v
    subst v'
    exact Values.MutLoansLive.pointwise vs vs' hlen (fun i hi => ih i hi) h
  case adt =>
    intros
    rename_i hv hv' _ hlen _ _ _ ih h
    subst hv
    subst hv'
    exact Values.MutLoansLive.pointwise _ _ hlen (fun i hi => ih i hi) h
  case bot =>
    intro _ Λ v v' v_inner v'_inner τ hv hv' hinner
      hforget hcompat ih _ h
    subst v
    subst v'
    exact ih h
  case botBotEmpty =>
    intros
    subst_vars
    trivial
  case botBotValue =>
    intro _ Λ v v' v_inner w_inner τ τ' hv hv' hcompat
      hinner hforget hinnerCompat ih _ h
    subst v
    subst v'
    exact ih h
  case mutBorrowDeadRight =>
    intro _ Λ v v' α τ_p τ_c hv' hdead hforget hpc hcompat _ h
    subst v'
    exact h
  case shrBorrowDeadRight =>
    intro _ Λ v v' α τ hv' hdead hforget hcompat _ h
    subst v'
    exact h
  case virtualMutLoanRight =>
    intro _ Λ v v' v_inner v'_inner α τ_f τ_v τs
      hv hv' hlive hinner hforget hto hbase hseq ih _ h
    subst v
    subst v'
    exact ih h
  case fakeMutLoanRight =>
    intro _ Λ v v' v_inner v'_inner α hv hv' hinner ih h
    subst v
    subst v'
    exact ih h
  case shrLoanRight =>
    intro _ Λ v v' v_inner v'_inner _ ℓ α hv hv' hfresh
      _ _ hinner ih h
    subst v
    subst v'
    exact ih h
  case lit => intros; trivial
  case var => intros; trivial
  case tuple => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case cyclicMutLoan => intros; trivial
  case cyclicMutBorrow => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial
  case adt => intros; trivial

theorem latestFuture_mem (τ_f : BC.Value) (τs : List BC.Value) :
    latestFuture τ_f τs ∈ τ_f :: τs := by
  induction τs generalizing τ_f with
  | nil => simp [latestFuture]
  | cons τ τs ih =>
      simp only [latestFuture]
      exact List.mem_cons_of_mem τ_f (ih τ)

/-- **The BC conversion of a well-formed LLBCα value is a well-formed BC type.**
This is exactly what the `BC.Value.WellFormed` conjuncts of `Value.WellFormed`
are for: every BC type an LLBCα value carries is well formed, and the remaining
obligations of the converted type are the LLBCα-specific ones the definition
already records. -/
theorem Value.WellFormed.toBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (hwf : v.WellFormed D Δ Γ Α allowDead) :
    BC.Value.WellFormed D Δ.toBC v.toBC := by
  have key : ∀ n, ∀ {v : Value} {Α : BC.LftSet},
      v.WellFormed D Δ Γ Α allowDead →
      sizeOf v < n → BC.Value.WellFormed D Δ.toBC v.toBC := by
    intro n
    induction n with
    | zero =>
        intro v Α hwf hsize
        omega
    | succ n ih =>
        intro v Α hwf hsize
        cases v with
        | lit lv =>
            simp only [Value.toBC, BC.Literal.Val.toType,
              BC.Value.WellFormed.lit_iff]
        | var name v =>
            obtain ⟨τ, hlookup, _⟩ := hwf
            simpa only [Value.toBC, BC.Value.WellFormed.var_iff,
              TyVarCtx.toBC] using ⟨τ, hlookup⟩
        | tuple vs =>
            have listKey : ∀ vs : List Value,
                Values.WellFormed D Δ Γ Α vs allowDead →
                sizeOf vs < n + 1 →
                ∀ w ∈ vs, BC.Value.WellFormed D Δ.toBC w.toBC := by
              intro vs
              induction vs with
              | nil => intro _ _ w hw; simp at hw
              | cons v vs ihTail =>
                  intro hwf hsize w hw
                  rcases List.mem_cons.mp hw with rfl | hmem
                  · exact ih hwf.1 (by simp at hsize; omega)
                  · exact ihTail hwf.2 (by simp at hsize; omega) w hmem
            simp only [Value.toBC, BC.Value.WellFormed.tuple_iff]
            intro τ hτ
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hτ
            exact listKey vs hwf (by
              simp only [Value.tuple.sizeOf_spec] at hsize
              omega) w hw
        | mutLoan vis ℓ α₀ α τ_f τs =>
            /- ToBc-MutLoan-Visible wraps the loan's latest future view in a BC
               mutable loan; ToBc-MutLoan-Hidden exposes that view directly. Both
               images are well formed for the same reason. -/
            have hlatest : BC.Value.WellFormed D Δ.toBC (latestFuture τ_f τs) := by
              rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with heq | hmem
              · rw [heq]; exact hwf.2.2.2.1
              · exact hwf.2.2.2.2 _ hmem
            cases vis with
            | false =>
                simp only [Value.toBC]
                exact hlatest
            | true =>
                simp only [Value.toBC, BC.Value.WellFormed.mutLoan_iff]
                exact hlatest
        | mutBorrow ℓ α₀ α τ_p v =>
            obtain ⟨τ_v, hto, hcompat⟩ := hwf.2.1
            simp only [Value.toBC, BC.Value.WellFormed.mutBorrow_iff]
            refine ⟨?_, hwf.2.2.2, ih hwf.2.2.1 (by simp_all; omega)⟩
            rw [hto.toBC_eq]
            exact hcompat.symm
        | deadMutBorrow α τ_p τ_c v_inner =>
            cases v_inner with
            | none =>
                simp only [Value.toBC, BC.Value.WellFormed.mutBorrow_iff]
                exact ⟨hwf.1, hwf.2.2.1, hwf.2.2.2⟩
            | some v =>
                simp only [Value.toBC, BC.Value.WellFormed.mutBorrow_iff]
                exact ⟨hwf.1, hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2⟩
        | cyclicMutLoan vis ℓ α τ_f τs =>
            /- Exactly as for `mutLoan`: the visible image is the BC mutable
               loan over the latest future view, the hidden image is that view
               itself. -/
            have hlatest : BC.Value.WellFormed D Δ.toBC (latestFuture τ_f τs) := by
              rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with heq | hmem
              · rw [heq]; exact hwf.2.2.1
              · exact hwf.2.2.2 _ hmem
            cases vis with
            | false =>
                simp only [Value.toBC]
                exact hlatest
            | true =>
                simp only [Value.toBC, BC.Value.WellFormed.mutLoan_iff]
                exact hlatest
        | cyclicMutBorrow ℓ β τ_p τ_c v =>
            /- A cyclic mutable borrow converts like a dead one: BC sees the
               stored promise/current pair only. -/
            simp only [Value.toBC, BC.Value.WellFormed.mutBorrow_iff]
            exact ⟨hwf.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2⟩
        | virtualMutLoan α₀ α v τ_f τs =>
            simp only [Value.toBC, BC.Value.WellFormed.mutLoan_iff]
            rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with heq | hmem
            · rw [heq]; exact hwf.2.2.2.2.2.1
            · exact hwf.2.2.2.2.2.2 _ hmem
        | fakeMutLoan α v =>
            change v.WellFormed D Δ Γ Α allowDead at hwf
            simp only [Value.toBC, BC.Value.WellFormed.mutLoan_iff]
            exact ih hwf (by
              simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
              omega)
        | shrLoan vis ℓ α v =>
            /- ToBc-SharedLoan-Visible wraps the converted content in a BC shared
               loan; ToBc-SharedLoan-Hidden exposes that content directly. Both
               images are well formed for the same reason. -/
            have hinner : BC.Value.WellFormed D Δ.toBC v.toBC :=
              ih hwf.2 (by
                simp only [Value.shrLoan.sizeOf_spec] at hsize
                omega)
            cases vis with
            | false =>
                simp only [Value.toBC]
                exact hinner
            | true =>
                simp only [Value.toBC, BC.Value.WellFormed.shrLoan_iff]
                exact hinner
        | shrBorrow ℓ P α₀ τ₀ α τ =>
            simp only [Value.toBC, BC.Value.WellFormed.shrBorrow_iff]
            exact hwf.2.2.2
        | deadShrBorrow α τ v_inner =>
            cases v_inner with
            | none =>
                simp only [Value.toBC, BC.Value.WellFormed.shrBorrow_iff]
                exact hwf.2
            | some v =>
                simp only [Value.toBC, BC.Value.WellFormed.shrBorrow_iff]
                exact hwf.2.2.2.2
        | box v =>
            change v.WellFormed D Δ Γ Α allowDead at hwf
            simp only [Value.toBC, BC.Value.WellFormed.box_iff]
            exact ih hwf (by
              simp only [Value.box.sizeOf_spec] at hsize
              omega)
        | bot v_inner τ =>
            cases v_inner with
            | none =>
                simp only [Value.toBC, BC.Value.WellFormed.bot_iff]
                exact hwf
            | some v =>
                simp only [Value.toBC, BC.Value.WellFormed.bot_iff]
                exact hwf.2.2.2
        | adt T n? cons αs τs vs =>
            obtain ⟨⟨T_d, hd, hlenα, hlenτ, hmatch⟩, hvs, hwfa⟩ := hwf
            have hfields : ∀ k (hk : k < vs.length),
                BC.Value.WellFormed D Δ.toBC vs[k].toBC := by
              intro k hk
              refine ih (Values.WellFormed.get hvs k hk) ?_
              have hcomponent := Values.getElem_sizeOf_lt vs k hk
              simp only [Value.adt.sizeOf_spec] at hsize
              omega
            match hn : n?, hc : cons with
            | some m, true =>
                subst hn; subst hc
                obtain ⟨m', hm', hmlt, hrest⟩ := hmatch
                injection hm' with hm'
                subst hm'
                obtain ⟨hlenf, hcompat, _⟩ := hrest _ rfl
                simp only [Value.toBC]
                refine BC.Value.WellFormed.cons_iff.mpr
                  ⟨hwfa, ⟨T_d, hd, hmlt, ?_, ?_⟩, ?_⟩
                · simpa using hlenf.symm
                · intro k hk hk'
                  simp only [List.length_map] at hk'
                  obtain ⟨τ_v, hto, hc⟩ := hcompat k hk' (by omega)
                  simpa only [List.getElem_map, hto.toBC_eq] using hc.symm
                · intro υ hυ
                  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hυ
                  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
                  exact hfields k hk
            | some m, false =>
                subst hn; subst hc
                simpa only [Value.toBC] using hwfa
            | none, _ =>
                subst hn
                simpa only [Value.toBC] using hwfa
  exact key (sizeOf v + 1) hwf (Nat.lt_succ_self _)


/-- The BC type a well-formed LLBCα value is compatible with is itself well
    formed: the value's conversion is well formed and `Compat` preserves that. -/
theorem CompatType.wellFormed_target {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α allowDead) (hcompat : CompatType D v τ) :
    BC.Value.WellFormed D Δ.toBC τ := by
  obtain ⟨τ_v, hto, hc⟩ := hcompat
  exact (BC.Compat.wellFormed_iff hD hc).mp (hto.toBC_eq ▸ hwf.toBC)

/-! ### Inversion of `Value.WellFormed` at the value shapes carrying an optional
hidden value, where the predicate branches on that option. -/

theorem deadMutBorrow_wf_inv {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool}
    {α : Option Lifetime} {τ_p τ_c : BC.Value} {v? : Option Value}
    (h : (Value.deadMutBorrow α τ_p τ_c v?).WellFormed D Δ Γ Α allowDead) :
    BC.Compat D τ_p τ_c ∧ BC.Value.WellFormed D Δ.toBC τ_p ∧
      BC.Value.WellFormed D Δ.toBC τ_c := by
  cases v? with
  | none => exact ⟨h.1, h.2.2.1, h.2.2.2⟩
  | some _ => exact ⟨h.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

theorem deadShrBorrow_wf_inv {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool}
    {α : Option Lifetime} {τ_b : BC.Value} {v? : Option Value}
    (h : (Value.deadShrBorrow α τ_b v?).WellFormed D Δ Γ Α allowDead) :
    BC.Value.WellFormed D Δ.toBC τ_b := by
  cases v? with
  | none => exact h.2
  | some _ => exact h.2.2.2.2

theorem bot_wf_inv {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool} {τ₀ : BC.Value} {v? : Option Value}
    (h : (Value.bot v? τ₀).WellFormed D Δ Γ Α allowDead) :
    BC.Value.WellFormed D Δ.toBC τ₀ := by
  cases v? with
  | none => exact h
  | some _ => exact h.2.2.2


/-- Every stored future view of a well-formed concrete mutable loan is a well
    formed BC type. -/
theorem mutLoan_wf_view {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {vis : Bool}
    {allowDead : Bool}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_f τ_view : BC.Value} {τs : List BC.Value}
    (h : (Value.mutLoan vis ℓ α₀ α τ_f τs).WellFormed D Δ Γ Α allowDead)
    (hmem : τ_view ∈ τ_f :: τs) :
    BC.Value.WellFormed D Δ.toBC τ_view := by
  rcases List.mem_cons.mp hmem with heq | hmem'
  · rw [heq]; exact h.2.2.2.1
  · exact h.2.2.2.2 _ hmem'

/-- Every stored future view of a well-formed cyclic mutable loan is a well
    formed BC type. -/
theorem cyclicMutLoan_wf_view {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {vis : Bool} {allowDead : Bool}
    {ℓ : LoanId} {α : Option Lifetime} {τ_f τ_view : BC.Value}
    {τs : List BC.Value}
    (h : (Value.cyclicMutLoan vis ℓ α τ_f τs).WellFormed D Δ Γ Α allowDead)
    (hmem : τ_view ∈ τ_f :: τs) :
    BC.Value.WellFormed D Δ.toBC τ_view := by
  rcases List.mem_cons.mp hmem with heq | hmem'
  · rw [heq]; exact h.2.2.1
  · exact h.2.2.2 _ hmem'

/-- Every stored future view of a well-formed virtual mutable loan is a well
    formed BC type. -/
theorem virtualMutLoan_wf_view {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool}
    {α₀ α : Lifetime} {v : Value} {τ_f τ_view : BC.Value} {τs : List BC.Value}
    (h : (Value.virtualMutLoan α₀ α v τ_f τs).WellFormed D Δ Γ Α allowDead)
    (hmem : τ_view ∈ τ_f :: τs) :
    BC.Value.WellFormed D Δ.toBC τ_view := by
  rcases List.mem_cons.mp hmem with heq | hmem'
  · rw [heq]; exact h.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2 _ hmem'

/-! ### The lifetime-context-independent part of `Value.WellFormed`

`Value.WellFormed` records, at every node, that the BC types the value carries
are well formed in BC. Those conjuncts do not mention the lifetime context,
whereas the surrounding definition does (through `BC.LftLe`, `BC.LftDead`,
`HasType` and `Frozen`). The `EndLifetimes` transport lemmas recurse
through rules such as `SharedSubtype-MutableLoan-Right` that *shrink* the
lifetime context, so they cannot carry `Value.WellFormed` itself; they carry
this projection instead. -/

mutual

/-- Every BC type embedded in an LLBCα value is well formed. -/
def Value.BCWellFormed (D : BC.DeclCtx) (Δ : TyVarCtx) : Value → Prop
  | .lit _ => True
  | .var name v =>
      (∃ τ, Δ.types name = some τ ∧ BC.Value.WellFormed D Δ.toBC τ) ∧
      v.BCWellFormed D Δ
  | .tuple vs => Values.BCWellFormed D Δ vs
  | .mutLoan _ _ _ _ τ_f τs =>
      BC.Value.WellFormed D Δ.toBC τ_f ∧
      ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ
  | .mutBorrow _ _ _ τ_p v =>
      CompatType D v τ_p ∧
      BC.Value.WellFormed D Δ.toBC τ_p ∧ v.BCWellFormed D Δ
  | .deadMutBorrow _ τ_p τ_c none =>
      BC.Compat D τ_p τ_c ∧
      BC.Value.WellFormed D Δ.toBC τ_p ∧ BC.Value.WellFormed D Δ.toBC τ_c
  | .deadMutBorrow _ τ_p τ_c (some v) =>
      BC.Compat D τ_p τ_c ∧
      BC.Value.WellFormed D Δ.toBC τ_p ∧ BC.Value.WellFormed D Δ.toBC τ_c ∧
      v.BCWellFormed D Δ
  | .cyclicMutLoan _ _ _ τ_f τs =>
      BC.Value.WellFormed D Δ.toBC τ_f ∧
      ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ
  | .cyclicMutBorrow _ _ τ_p τ_c v =>
      BC.Compat D τ_p τ_c ∧
      BC.Value.WellFormed D Δ.toBC τ_p ∧ BC.Value.WellFormed D Δ.toBC τ_c ∧
      v.BCWellFormed D Δ
  | .virtualMutLoan _ _ v τ_f τs =>
      v.BCWellFormed D Δ ∧
      BC.Value.WellFormed D Δ.toBC τ_f ∧
      ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ
  | .fakeMutLoan _ v => v.BCWellFormed D Δ
  | .shrLoan _ _ _ v => v.BCWellFormed D Δ
  | .shrBorrow _ _ _ τ₀ _ τ =>
      BC.Value.WellFormed D Δ.toBC τ₀ ∧ BC.Value.WellFormed D Δ.toBC τ
  | .deadShrBorrow _ τ none => BC.Value.WellFormed D Δ.toBC τ
  | .deadShrBorrow _ τ (some v) =>
      BC.Value.WellFormed D Δ.toBC τ ∧ v.BCWellFormed D Δ
  | .box v => v.BCWellFormed D Δ
  | .adt T n? _ αs τs vs =>
      (∃ T_d, D.HasTypeDecl T T_d ∧ ∃ n, n? = some n ∧
        n < T_d.constructors.length ∧
        ∀ τf, T_d.fieldTypes n αs τs = τf →
          vs.length = τf.length ∧
          ∀ k (hk : k < vs.length) (hk' : k < τf.length),
            CompatType D vs[k] τf[k]) ∧
      BC.Value.WellFormed D Δ.toBC (.adt T αs τs) ∧
      Values.BCWellFormed D Δ vs
  | .bot none τ => BC.Value.WellFormed D Δ.toBC τ
  | .bot (some v) τ =>
      BC.Value.WellFormed D Δ.toBC τ ∧ v.BCWellFormed D Δ

def Values.BCWellFormed (D : BC.DeclCtx) (Δ : TyVarCtx) : List Value → Prop
  | [] => True
  | v :: vs => v.BCWellFormed D Δ ∧ Values.BCWellFormed D Δ vs
end

theorem Values.BCWellFormed.get {D : BC.DeclCtx} {Δ : TyVarCtx} {vs : List Value}
    (h : Values.BCWellFormed D Δ vs) (i : Nat) (hi : i < vs.length) :
    vs[i].BCWellFormed D Δ := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons w ws ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

/-- `Value.WellFormed` implies its lifetime-context-independent part. -/
theorem Value.WellFormed.bcWellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (hwf : v.WellFormed D Δ Γ Α allowDead) :
    v.BCWellFormed D Δ := by
  have key : ∀ n, ∀ {v : Value} {Α : BC.LftSet} {allowDead : Bool},
      v.WellFormed D Δ Γ Α allowDead →
      sizeOf v < n → v.BCWellFormed D Δ := by
    intro n
    induction n with
    | zero => intro v _ _ _ hsize; omega
    | succ n ih =>
        intro v Α allowDead hwf hsize
        have listKey : ∀ vs : List Value,
            Values.WellFormed D Δ Γ Α vs allowDead →
            sizeOf vs < n + 1 →
            Values.BCWellFormed D Δ vs := by
          intro vs
          induction vs with
          | nil => intro _ _; trivial
          | cons w ws ihTail =>
              intro hws hsz
              exact ⟨ih hws.1 (by simp at hsz; omega),
                ihTail hws.2 (by simp at hsz; omega)⟩
        cases v with
        | lit lv => simp only [Value.BCWellFormed]
        | var name w =>
            obtain ⟨τ, hlookup, hw, _, _, hwfτ, _⟩ := hwf
            simp only [Value.BCWellFormed]
            exact ⟨⟨τ, hlookup, hwfτ⟩, ih hw (by
              simp only [Value.var.sizeOf_spec] at hsize; omega)⟩
        | tuple vs =>
            simp only [Value.BCWellFormed]
            exact listKey vs hwf (by
              simp only [Value.tuple.sizeOf_spec] at hsize; omega)
        | mutLoan vis ℓ α₀ α τ_f τs =>
            simp only [Value.BCWellFormed]
            exact ⟨hwf.2.2.2.1, hwf.2.2.2.2⟩
        | mutBorrow ℓ α₀ α τ_p w =>
            simp only [Value.BCWellFormed]
            exact ⟨hwf.2.1, hwf.2.2.2, ih hwf.2.2.1 (by
              simp only [Value.mutBorrow.sizeOf_spec] at hsize; omega)⟩
        | deadMutBorrow α τ_p τ_c inner =>
            cases inner with
            | none =>
                simp only [Value.BCWellFormed]
                exact ⟨hwf.1, hwf.2.2.1, hwf.2.2.2⟩
            | some w =>
                simp only [Value.BCWellFormed]
                exact ⟨hwf.1, hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2,
                  ih hwf.2.2.2.2.1 (by
                    simp only [Value.deadMutBorrow.sizeOf_spec,
                      Option.some.sizeOf_spec] at hsize
                    omega)⟩
        | cyclicMutLoan vis ℓ α τ_f τs =>
            simp only [Value.BCWellFormed]
            exact ⟨hwf.2.2.1, hwf.2.2.2⟩
        | cyclicMutBorrow ℓ β τ_p τ_c w =>
            simp only [Value.BCWellFormed]
            exact ⟨hwf.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2,
              ih hwf.2.2.2.1 (by
                simp only [Value.cyclicMutBorrow.sizeOf_spec] at hsize
                omega)⟩
        | virtualMutLoan α₀ α w τ_f τs =>
            simp only [Value.BCWellFormed]
            exact ⟨ih hwf.1 (by
                simp only [Value.virtualMutLoan.sizeOf_spec] at hsize; omega),
              hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2⟩
        | fakeMutLoan α w =>
            change w.WellFormed D Δ Γ Α allowDead at hwf
            simp only [Value.BCWellFormed]
            exact ih hwf (by
              simp only [Value.fakeMutLoan.sizeOf_spec] at hsize; omega)
        | shrLoan vis ℓ α w =>
            simp only [Value.BCWellFormed]
            exact ih hwf.2 (by
              simp only [Value.shrLoan.sizeOf_spec] at hsize; omega)
        | shrBorrow ℓ P α₀ τ₀ α τ =>
            simp only [Value.BCWellFormed]
            exact ⟨hwf.2.2.1, hwf.2.2.2⟩
        | deadShrBorrow α τ inner =>
            cases inner with
            | none => simp only [Value.BCWellFormed]; exact hwf.2
            | some w =>
                simp only [Value.BCWellFormed]
                exact ⟨hwf.2.2.2.2, ih hwf.2.2.2.1 (by
                  simp only [Value.deadShrBorrow.sizeOf_spec,
                    Option.some.sizeOf_spec] at hsize
                  omega)⟩
        | box w =>
            change w.WellFormed D Δ Γ Α allowDead at hwf
            simp only [Value.BCWellFormed]
            exact ih hwf (by
              simp only [Value.box.sizeOf_spec] at hsize; omega)
        | adt T n? cns αs τs vs =>
            obtain ⟨⟨T_d, hd, _, _, n, hn, hnlt, hrest⟩, hvs, hwfa⟩ := hwf
            simp only [Value.BCWellFormed]
            refine ⟨⟨T_d, hd, n, hn, hnlt, fun τf hτf =>
                ⟨(hrest τf hτf).1, (hrest τf hτf).2.1⟩⟩, hwfa,
              listKey vs hvs (by
                simp only [Value.adt.sizeOf_spec] at hsize; omega)⟩
        | bot inner τ =>
            cases inner with
            | none => simp only [Value.BCWellFormed]; exact hwf
            | some w =>
                simp only [Value.BCWellFormed]
                exact ⟨hwf.2.2.2, ih hwf.2.2.1 (by
                  simp only [Value.bot.sizeOf_spec,
                    Option.some.sizeOf_spec] at hsize
                  omega)⟩
  exact key (sizeOf v + 1) hwf (Nat.lt_succ_self _)

/-- **The BC conversion of a value whose embedded BC types are well formed is a
well-formed BC type.**  This is `Value.WellFormed.toBC` weakened to the
lifetime-context-independent hypothesis: the conversion never looks at the
lifetime context, so the proof only ever consults the conjuncts recorded by
`Value.BCWellFormed`. -/
theorem Value.BCWellFormed.toBC {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v : Value} (hwf : v.BCWellFormed D Δ) :
    BC.Value.WellFormed D Δ.toBC v.toBC := by
  have key : ∀ n, ∀ {v : Value}, v.BCWellFormed D Δ →
      sizeOf v < n → BC.Value.WellFormed D Δ.toBC v.toBC := by
    intro n
    induction n with
    | zero => intro v _ hsize; omega
    | succ n ih =>
        intro v hwf hsize
        cases v with
        | lit lv =>
            simp only [Value.toBC, BC.Literal.Val.toType,
              BC.Value.WellFormed.lit_iff]
        | var name w =>
            obtain ⟨⟨τ, hlookup, _⟩, _⟩ := hwf
            simpa only [Value.toBC, BC.Value.WellFormed.var_iff,
              TyVarCtx.toBC] using ⟨τ, hlookup⟩
        | tuple vs =>
            have listKey : ∀ vs : List Value,
                Values.BCWellFormed D Δ vs →
                sizeOf vs < n + 1 →
                ∀ w ∈ vs, BC.Value.WellFormed D Δ.toBC w.toBC := by
              intro vs
              induction vs with
              | nil => intro _ _ w hw; simp at hw
              | cons w ws ihTail =>
                  intro hws hsz u hu
                  rcases List.mem_cons.mp hu with rfl | hmem
                  · exact ih hws.1 (by simp at hsz; omega)
                  · exact ihTail hws.2 (by simp at hsz; omega) u hmem
            simp only [Value.toBC, BC.Value.WellFormed.tuple_iff]
            intro τ hτ
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hτ
            exact listKey vs hwf (by
              simp only [Value.tuple.sizeOf_spec] at hsize
              omega) w hw
        | mutLoan vis ℓ α₀ α τ_f τs =>
            /- ToBc-MutLoan-Visible and ToBc-MutLoan-Hidden differ only by the
               BC mutable-loan wrapper, which carries no BC type of its own. -/
            have hlatest : BC.Value.WellFormed D Δ.toBC (latestFuture τ_f τs) := by
              rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with heq | hmem
              · rw [heq]; exact hwf.1
              · exact hwf.2 _ hmem
            cases vis with
            | false =>
                simp only [Value.toBC]
                exact hlatest
            | true =>
                simp only [Value.toBC, BC.Value.WellFormed.mutLoan_iff]
                exact hlatest
        | mutBorrow ℓ α₀ α τ_p w =>
            obtain ⟨τ_v, hto, hcompat⟩ := hwf.1
            simp only [Value.toBC, BC.Value.WellFormed.mutBorrow_iff]
            refine ⟨?_, hwf.2.1, ih hwf.2.2 (by
              simp only [Value.mutBorrow.sizeOf_spec] at hsize; omega)⟩
            rw [hto.toBC_eq]
            exact hcompat.symm
        | deadMutBorrow α τ_p τ_c inner =>
            cases inner with
            | none =>
                simp only [Value.toBC, BC.Value.WellFormed.mutBorrow_iff]
                exact ⟨hwf.1, hwf.2.1, hwf.2.2⟩
            | some w =>
                simp only [Value.toBC, BC.Value.WellFormed.mutBorrow_iff]
                exact ⟨hwf.1, hwf.2.1, hwf.2.2.1⟩
        | cyclicMutLoan vis ℓ α τ_f τs =>
            have hlatest : BC.Value.WellFormed D Δ.toBC (latestFuture τ_f τs) := by
              rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with heq | hmem
              · rw [heq]; exact hwf.1
              · exact hwf.2 _ hmem
            cases vis with
            | false =>
                simp only [Value.toBC]
                exact hlatest
            | true =>
                simp only [Value.toBC, BC.Value.WellFormed.mutLoan_iff]
                exact hlatest
        | cyclicMutBorrow ℓ β τ_p τ_c w =>
            simp only [Value.toBC, BC.Value.WellFormed.mutBorrow_iff]
            exact ⟨hwf.1, hwf.2.1, hwf.2.2.1⟩
        | virtualMutLoan α₀ α w τ_f τs =>
            simp only [Value.toBC, BC.Value.WellFormed.mutLoan_iff]
            rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with heq | hmem
            · rw [heq]; exact hwf.2.1
            · exact hwf.2.2 _ hmem
        | fakeMutLoan α w =>
            change w.BCWellFormed D Δ at hwf
            simp only [Value.toBC, BC.Value.WellFormed.mutLoan_iff]
            exact ih hwf (by
              simp only [Value.fakeMutLoan.sizeOf_spec] at hsize; omega)
        | shrLoan vis ℓ α w =>
            /- As in `Value.WellFormed.toBC`: the visible image is the BC shared
               loan over the converted content, the hidden image is that content
               itself. -/
            change w.BCWellFormed D Δ at hwf
            have hinner : BC.Value.WellFormed D Δ.toBC w.toBC :=
              ih hwf (by
                simp only [Value.shrLoan.sizeOf_spec] at hsize; omega)
            cases vis with
            | false =>
                simp only [Value.toBC]
                exact hinner
            | true =>
                simp only [Value.toBC, BC.Value.WellFormed.shrLoan_iff]
                exact hinner
        | shrBorrow ℓ P α₀ τ₀ α τ =>
            simp only [Value.toBC, BC.Value.WellFormed.shrBorrow_iff]
            exact hwf.2
        | deadShrBorrow α τ inner =>
            cases inner with
            | none =>
                simp only [Value.toBC, BC.Value.WellFormed.shrBorrow_iff]
                exact hwf
            | some w =>
                simp only [Value.toBC, BC.Value.WellFormed.shrBorrow_iff]
                exact hwf.1
        | box w =>
            change w.BCWellFormed D Δ at hwf
            simp only [Value.toBC, BC.Value.WellFormed.box_iff]
            exact ih hwf (by
              simp only [Value.box.sizeOf_spec] at hsize; omega)
        | bot inner τ =>
            cases inner with
            | none =>
                simp only [Value.toBC, BC.Value.WellFormed.bot_iff]
                exact hwf
            | some w =>
                simp only [Value.toBC, BC.Value.WellFormed.bot_iff]
                exact hwf.1
        | adt T n? cns αs τs vs =>
            obtain ⟨hmatch, hwfa, hvs⟩ := hwf
            have hfields : ∀ k (hk : k < vs.length),
                BC.Value.WellFormed D Δ.toBC vs[k].toBC := by
              intro k hk
              refine ih (Values.BCWellFormed.get hvs k hk) ?_
              have hcomponent := Values.getElem_sizeOf_lt vs k hk
              simp only [Value.adt.sizeOf_spec] at hsize
              omega
            match hn : n?, hc : cns with
            | some m, true =>
                subst hn; subst hc
                obtain ⟨T_d, hd, m', hm', hmlt, hrest⟩ := hmatch
                injection hm' with hm'
                subst hm'
                obtain ⟨hlenf, hcompat⟩ := hrest _ rfl
                simp only [Value.toBC]
                refine BC.Value.WellFormed.cons_iff.mpr
                  ⟨hwfa, ⟨T_d, hd, hmlt, ?_, ?_⟩, ?_⟩
                · simpa using hlenf.symm
                · intro k hk hk'
                  simp only [List.length_map] at hk'
                  obtain ⟨τ_v, hto, hc⟩ := hcompat k hk' (by omega)
                  simpa only [List.getElem_map, hto.toBC_eq] using hc.symm
                · intro υ hυ
                  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hυ
                  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
                  exact hfields k hk
            | some m, false =>
                subst hn; subst hc
                simpa only [Value.toBC] using hwfa
            | none, _ =>
                subst hn
                simpa only [Value.toBC] using hwfa
  exact key (sizeOf v + 1) hwf (Nat.lt_succ_self _)

end BorrowCheck.LLBCA

end

