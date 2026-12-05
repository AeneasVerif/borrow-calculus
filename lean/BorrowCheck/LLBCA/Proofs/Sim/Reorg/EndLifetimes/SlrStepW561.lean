module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SlrStep453
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.LeafRel561
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.ShrWrap

/-!
# SLR-W at the End exit: the generalized SLR-DEMOTE step (round m561A)

`reports/bc3-wA-m561.md`; P4-X of `reports/bc3-wI-m557.md`, P4-A of `reports/bc3-wI-m553.md`, C3 of
`reports/bc3-wC-m558.md`. m453B's SLR-DEMOTE (`Env.ExitWrapVStepSlr_m453B`, a fold field) and m512A's
(`Env.ExitWrapVStepSlrA_m512A`, activated content) materialize ONE visible shared loan above the live
reservation and hide covered visible shared loans of its current below no mutable borrow
(`Value.Hides_m453B`). Their general form, SLR-W, writes in place of the live reservation
`N = RL(true, ℓ, a₀, a, τ_p){v_c}{vis, b₀, b, τ_f, τ⃗}` the leaf of the walk-side ACT-LIFT
(`Value.ActLeaf_m452I`'s fourth leaf, `reports/bc3-wA-m531.md`):

  `shrWrap L (RL(false, ℓ, a₀, ∅, τ_p){v'_c}{true, b₀, b, τ_f, τ⃗})`

— a LIST `L` of fresh visible shared loans (`Value.shrWrap_m117C`) and a content related to the old
one by the ACT-LIFT interface `Value.LeafRel_m531A` in `Γ^Ω` with no live reservation added (the
value-level guided erasure of `Value.slrLeaf_m508I` gives both from X2's data ALONE: no cover, no
hide shape, no single `γ`). The node's LLBCα subtyping at its index and at `Ω.loanSet`, the new
node's well-formedness and validity, and the container's re-check are recorded as such. The two
containers are `Env.ExitWrapVStepSlrW_m561A` (a fold field) and `Env.ExitWrapVStepSlrWA_m561A`
(activated content); their common write form is `Env.SlrWriteW_m561A`. Like SLR-DEMOTE the step
INSERTS nodes, so it is a terminal outcome of the walk (the third arm of the witnessed WRAP-V,
`Env.ExitWrapVStepSlrG_m512A`), not a cascade kind. Proof-side; no rule or invariant changes.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only (round m561A): **SLR-W in a fold field** (the general SLR-DEMOTE, P4-X). In the
    named binding `i` of the CURRENT frame, inside the field `k` of the folded value read at the
    folded spine `Q`, the live reservation `N` at the loan spine `P` of the field is rewritten into
    the SLR-W leaf `shrWrap L (RL(false, ℓ, a₀, ∅, τ_p){v'_c}{true, …})` with `v'_c` related to the
    current `v_c` by `Value.LeafRel_m531A` (in `Γ^Ω`) and adding no live reservation, the node's
    LLBCα subtyping at its index (at `Ω.loanSet`), the leaf well formed at the node's index and
    valid, the new field re-checked against the fold's field type, and (CF) at the write position. -/
def Env.ExitWrapVStepSlrW_m561A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (L : List (LoanId × Option Lifetime)) (ℓ : LoanId) (a₀ b₀ : Lifetime)
    (a b : Option Lifetime) (τ_p τ_f : BC.Ty) (τs_f : List BC.Ty) (v_c v'_c : Value) (vis : Bool)
    (f' : Value),
    Ω.bindings[i]? = some (.named x, root) ∧ i < Ω.curFrame.bindings.length ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    vs[k].LoanSpineAlong false P ∧
    Read vs[k] P (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f) ∧
    Write vs[k] P (Value.shrWrap_m117C L (.resLoan false ℓ a₀ none τ_p v'_c true b₀ b τ_f τs_f)) f' ∧
    Value.LeafRel_m531A D Δ (Env.hctx Γ Ω) v_c v'_c ∧ v'_c.rlTrueCount ≤ v_c.rlTrueCount ∧
    Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) Ω.loanSet
      (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f)
      (Value.shrWrap_m117C L (.resLoan false ℓ a₀ none τ_p v'_c true b₀ b τ_f τs_f)) ∧
    (Value.shrWrap_m117C L (.resLoan false ℓ a₀ none τ_p v'_c true b₀ b τ_f τs_f)).WellFormed D Δ
      (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    (Value.shrWrap_m117C L (.resLoan false ℓ a₀ none τ_p v'_c true b₀ b τ_f τs_f)).AllValidLifetimes
      (Env.hctx Γ Ω) ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .field k :: P⟩ ∧
    Ω' = Ω.update i out

/-- Proof-only (round m561A): **SLR-W in activated content** (the general activated SLR-DEMOTE,
    P4-A). In the named binding `i` of the CURRENT frame, inside the content `c` of the activated
    reserved node `u₀` read at the folded spine `Q`, the live reservation `N` at the loan spine `P` of
    `c` is rewritten into the SLR-W leaf (as `Env.ExitWrapVStepSlrW_m561A`), the new content
    re-checked against `u₀`'s stored type at `u₀`'s index, and (CF) at the write position. -/
def Env.ExitWrapVStepSlrWA_m561A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (u₀ c c' : Value) (τ_s : BC.Ty)
    (P : PathElems) (L : List (LoanId × Option Lifetime)) (ℓ : LoanId) (a₀ b₀ : Lifetime)
    (a b : Option Lifetime) (τ_p τ_f : BC.Ty) (τs_f : List BC.Ty) (v_c v'_c : Value) (vis : Bool),
    Ω.bindings[i]? = some (.named x, root) ∧ i < Ω.curFrame.bindings.length ∧
    root.FoldedSpineAlong Q ∧ Read root Q u₀ ∧ Write root Q (u₀.actSet c') out ∧
    u₀.actStored = some τ_s ∧ u₀.childAt .loan = some c ∧
    u₀.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    c.LoanSpineAlong false P ∧
    Read c P (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f) ∧
    Write c P (Value.shrWrap_m117C L (.resLoan false ℓ a₀ none τ_p v'_c true b₀ b τ_f τs_f)) c' ∧
    Value.LeafRel_m531A D Δ (Env.hctx Γ Ω) v_c v'_c ∧ v'_c.rlTrueCount ≤ v_c.rlTrueCount ∧
    Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P) Ω.loanSet
      (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f)
      (Value.shrWrap_m117C L (.resLoan false ℓ a₀ none τ_p v'_c true b₀ b τ_f τs_f)) ∧
    (Value.shrWrap_m117C L (.resLoan false ℓ a₀ none τ_p v'_c true b₀ b τ_f τs_f)).WellFormed D Δ
      (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P) ∧
    (Value.shrWrap_m117C L (.resLoan false ℓ a₀ none τ_p v'_c true b₀ b τ_f τs_f)).AllValidLifetimes
      (Env.hctx Γ Ω) ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC τ_s ∧
    Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .loan :: P⟩ ∧
    Ω' = Ω.update i out

/-- Proof-only (round m561A): **SLR-W, in a fold field or in activated content.** -/
def Env.ExitWrapVStepSlrWG_m561A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω Ω' : Env) : Prop :=
  Env.ExitWrapVStepSlrW_m561A D Δ Γ Ω Ω' ∨ Env.ExitWrapVStepSlrWA_m561A D Δ Γ Ω Ω'

/-- **The common write form of SLR-W** (both containers; the twin of m512A's `Env.SlrWriteG_m512A`
    for the SLR-W leaf): a current-frame named binding, the reservation read at the invisible
    position `W` (no `var`, no `⊥`, no virtual loan on it) and the written leaf, the binding's BC view
    kept, the content relation, no live reservation added, and (CF) at `W`. -/
def Env.SlrWriteW_m561A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (W : PathElems)
    (L : List (LoanId × Option Lifetime)) (ℓ : LoanId)
    (a₀ b₀ : Lifetime) (a b : Option Lifetime) (τ_p τ_f : BC.Ty) (τs_f : List BC.Ty)
    (v_c v'_c : Value) (vis : Bool),
    Ω.bindings[i]? = some (.named x, root) ∧ i < Ω.curFrame.bindings.length ∧
    Read root W (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f) ∧
    Write root W (Value.shrWrap_m117C L (.resLoan false ℓ a₀ none τ_p v'_c true b₀ b τ_f τs_f))
      out ∧
    out.toBC = root.toBC ∧ Value.LeafRel_m531A D Δ (Env.hctx Γ Ω) v_c v'_c ∧
    v'_c.rlTrueCount ≤ v_c.rlTrueCount ∧
    Env.CrossNonSubj_m230I Γ Ω ⟨i, W⟩ ∧ PathElem.var ∉ W ∧ PathElem.bot ∉ W ∧
    root.NoVmlAlong W ∧ ¬ root.VisibleAlong W ∧ Ω' = Ω.update i out

/-! ### The leaf -/

/-- The head of the SLR-W leaf: the settled loan, or a visible shared loan (a wrap). -/
theorem Value.shrWrap_head_m561A {ℓ : LoanId} {a₀ b₀ : Lifetime} {b : Option Lifetime}
    {τ_p τ_f : BC.Ty} {τs_f : List BC.Ty} {v'_c : Value} :
    ∀ L : List (LoanId × Option Lifetime),
      Value.shrWrap_m117C L (.resLoan false ℓ a₀ none τ_p v'_c true b₀ b τ_f τs_f) =
        .resLoan false ℓ a₀ none τ_p v'_c true b₀ b τ_f τs_f ∨
      ∃ ℓ' γ w', Value.shrWrap_m117C L (.resLoan false ℓ a₀ none τ_p v'_c true b₀ b τ_f τs_f) =
        .shrLoan true ℓ' γ w'
  | [] => .inl rfl
  | (ℓ', γ) :: _ => .inr ⟨ℓ', γ, _, rfl⟩

/-- The SLR-W leaf is no mutable borrow. -/
theorem Value.slrW_ne_mutBorrow_m561A {L : List (LoanId × Option Lifetime)} {ℓ : LoanId}
    {a₀ b₀ : Lifetime} {b : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_f : List BC.Ty} {v'_c : Value}
    (ℓ' : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p' : BC.Ty) (w : Value) :
    Value.shrWrap_m117C L (.resLoan false ℓ a₀ none τ_p v'_c true b₀ b τ_f τs_f) ≠
      .mutBorrow ℓ' α₀ α τ_p_0 τ_p' w := by
  rcases Value.shrWrap_head_m561A (ℓ := ℓ) (a₀ := a₀) (b₀ := b₀) (b := b) (τ_p := τ_p)
    (τ_f := τ_f) (τs_f := τs_f) (v'_c := v'_c) L with he | ⟨ℓ₂, γ₂, w₂, he⟩
  · rw [he]
    exact fun h => by cases h
  · rw [he]
    exact fun h => by cases h

/-- The SLR-W leaf is no activated reserved loan. -/
theorem Value.slrW_ne_arl_m561A {L : List (LoanId × Option Lifetime)} {ℓ : LoanId}
    {a₀ b₀ : Lifetime} {b : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_f : List BC.Ty} {v'_c : Value}
    (a' : Option Lifetime) (τ_p₁ τ_c₁ : BC.Ty) (β : Option Lifetime) (τ_f' : BC.Ty) (c : Value) :
    Value.shrWrap_m117C L (.resLoan false ℓ a₀ none τ_p v'_c true b₀ b τ_f τs_f) ≠
      .activatedResLoan a' τ_p₁ τ_c₁ β τ_f' c := by
  rcases Value.shrWrap_head_m561A (ℓ := ℓ) (a₀ := a₀) (b₀ := b₀) (b := b) (τ_p := τ_p)
    (τ_f := τ_f) (τs_f := τs_f) (v'_c := v'_c) L with he | ⟨ℓ₂, γ₂, w₂, he⟩
  · rw [he]
    exact fun h => by cases h
  · rw [he]
    exact fun h => by cases h

/-- **The SLR-W leaf: a pin path entering it reaches no live mutable borrow** (the list twin of
    `Value.slr_pin_m453B`: the wraps' pin child is the next wrap, the settled loan has none). -/
theorem Value.slrW_pin_m561A {ℓ : LoanId} {a₀ b₀ : Lifetime} {b : Option Lifetime}
    {τ_p τ_f : BC.Ty} {τs_f : List BC.Ty} {v'_c : Value} :
    ∀ (L : List (LoanId × Option Lifetime)) (e : PathElem) (U : PathElems),
      (Value.shrWrap_m117C L (.resLoan false ℓ a₀ none τ_p v'_c true b₀ b τ_f τs_f)).PinAlong
        (e :: U) → ∀ (y : Value),
      Read (Value.shrWrap_m117C L (.resLoan false ℓ a₀ none τ_p v'_c true b₀ b τ_f τs_f)) (e :: U) y →
      ∀ (ℓ' : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p' : BC.Ty) (w : Value),
        y ≠ .mutBorrow ℓ' α₀ (some α) τ_p_0 τ_p' w
  | [], e, U, hp, _, _, _, _, _, _, _, _ => by
      obtain ⟨c, hc, -⟩ := Value.pinAlong_cons.mp hp
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp [Value.shrWrap_m117C, Value.pinChildAt] at hc
  | (ℓn, γ) :: L, e, U, hp, y, hy, ℓ', α₀, α, τ_p_0, τ_p', w => by
      rintro rfl
      obtain ⟨c, hc, hcU⟩ := Value.pinAlong_cons.mp hp
      cases e with
      | loan =>
          simp only [Value.shrWrap_m117C, Value.pinChildAt, Option.some.injEq] at hc
          subst hc
          obtain ⟨d, hd, hdU⟩ := Read.cons_iff.mp hy
          simp only [Value.shrWrap_m117C, Value.childAt, Option.some.injEq] at hd
          subst hd
          cases U with
          | nil =>
              exact Value.slrW_ne_mutBorrow_m561A (L := L) ℓ' α₀ (some α) τ_p_0 τ_p' w
                (Read.det (.base rfl rfl) hdU)
          | cons e₂ U =>
              exact Value.slrW_pin_m561A L e₂ U hcU _ hdU ℓ' α₀ α τ_p_0 τ_p' w rfl
      | var | deref | cycle | bot | field | ifThenElse =>
          simp [Value.shrWrap_m117C, Value.pinChildAt] at hc

/-- The stack of wraps keeps the `RL(true)` count. -/
theorem Value.shrWrap_rlTrueCount_m561A (w : Value) :
    ∀ L : List (LoanId × Option Lifetime),
      (Value.shrWrap_m117C L w).rlTrueCount = w.rlTrueCount
  | [] => rfl
  | (ℓ, γ) :: L => by
      simp only [Value.shrWrap_m117C, Value.rlTrueCount]
      exact Value.shrWrap_rlTrueCount_m561A w L

/-- **The SLR-W leaf has fewer `RL(true)` nodes than the reservation it replaces**: the
    reservation is settled and its content adds none. -/
theorem Value.slrW_rlTrueCount_lt_m561A {L : List (LoanId × Option Lifetime)} {ℓ : LoanId}
    {a₀ b₀ : Lifetime} {a b : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_f : List BC.Ty}
    {v_c v'_c : Value} {vis : Bool} (hle : v'_c.rlTrueCount ≤ v_c.rlTrueCount) :
    (Value.shrWrap_m117C L (.resLoan false ℓ a₀ none τ_p v'_c true b₀ b τ_f τs_f)).rlTrueCount <
      (Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).rlTrueCount := by
  rw [Value.shrWrap_rlTrueCount_m561A]
  simp only [Value.rlTrueCount]
  omega

/-- **The SLR-W leaf does not raise the open mutable borrows.** -/
theorem Value.slrW_openMbCount_le_m561A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {L : List (LoanId × Option Lifetime)} {ℓ : LoanId}
    {a₀ b₀ : Lifetime} {a b : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_f : List BC.Ty}
    {v_c v'_c : Value} {vis : Bool} (hh : Value.LeafRel_m531A D Δ Γh v_c v'_c) :
    (Value.shrWrap_m117C L (.resLoan false ℓ a₀ none τ_p v'_c true b₀ b τ_f τs_f)).openMbCount ≤
      (Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).openMbCount := by
  rw [Value.shrWrap_openMbCount_m121D]
  simp only [Value.openMbCount]
  exact hh.counts.1

/-! ### The write form -/

/-- The fold-field arm has the common write form. -/
theorem Env.ExitWrapVStepSlrW_m561A.writeW {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ExitWrapVStepSlrW_m561A D Δ Γ Ω Ω') : Env.SlrWriteW_m561A D Δ Γ Ω Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, L, ℓ, a₀, b₀, a, b,
    τ_p, τ_f, τs_f, v_c, v'_c, vis, f', hget, hi, hQ, hrK, hwK, -, hP, hrN, hwP, hhs, hrl, -, -,
    -, -, hcf, rfl⟩ := h
  have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hPf : vs[k].FoldedSpineAlong P := Value.LoanSpineAlong.foldedSpine P hP
  refine ⟨i, x, root, out, Q ++ .field k :: P, L, ℓ, a₀, b₀, a, b, τ_p, τ_f, τs_f, v_c, v'_c,
    vis, hget, hi, hrK.append (.fieldAdt rfl hget' rfl hrN),
    Write.append hrK (.fieldAdt rfl hget' rfl rfl hwP) hwK,
    hwK.toBC_congr hrK (Value.toBC_wrapFoldedField k _), hhs, hrl, hcf, ?_, ?_, ?_,
    Value.notVisible_fold_m437A hrK _ _, rfl⟩
  · simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.1, hPf.var_bot_not_mem.1⟩
  · simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.2, hPf.var_bot_not_mem.2⟩
  · exact (Value.FoldedSpineAlong.noVml hQ).append hrK
      (Value.NoVmlAlong.cons (fun _ _ _ _ _ he => by cases he)
        (by simp [Value.childAt, hget']) (Value.FoldedSpineAlong.noVml hPf))

/-- The activated arm has the common write form. -/
theorem Env.ExitWrapVStepSlrWA_m561A.writeW {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : Env.ExitWrapVStepSlrWA_m561A D Δ Γ Ω Ω') :
    Env.SlrWriteW_m561A D Δ Γ Ω Ω' := by
  obtain ⟨i, x, root, out, Q, u₀, c, c', τ_s, P, L, ℓ, a₀, b₀, a, b, τ_p, τ_f, τs_f, v_c,
    v'_c, vis, hget, hi, hQ, hrK, hwK, hs, hc, -, hP, hrN, hwP, hhs, hrl, -, -, -, -, hcf, rfl⟩ := h
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrN hwP
  have hPf : c.FoldedSpineAlong P := Value.LoanSpineAlong.foldedSpine P hP
  refine ⟨i, x, root, out, Q ++ .loan :: P, L, ℓ, a₀, b₀, a, b, τ_p, τ_f, τs_f, v_c, v'_c,
    vis, hget, hi, hrAll, hwAll, hwK.toBC_congr hrK (Value.actStored_toBC hs c'), hhs, hrl, hcf, ?_,
    ?_, ?_, Value.notVisible_act_m437A hrK hs _ _, rfl⟩
  · simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.1, hPf.var_bot_not_mem.1⟩
  · simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.2, hPf.var_bot_not_mem.2⟩
  · exact (Value.FoldedSpineAlong.noVml hQ).append hrK
      (Value.NoVmlAlong.cons (fun _ _ _ _ _ he => by subst he; simp [Value.actStored] at hs) hc
        (Value.FoldedSpineAlong.noVml hPf))

/-- Either arm has the common write form. -/
theorem Env.ExitWrapVStepSlrWG_m561A.writeW {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : Env.ExitWrapVStepSlrWG_m561A D Δ Γ Ω Ω') :
    Env.SlrWriteW_m561A D Δ Γ Ω Ω' := by
  rcases h with h | h
  · exact h.writeW
  · exact h.writeW

/-- **The write form is a current-frame update.** -/
theorem Env.SlrWriteW_m561A.cur {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.SlrWriteW_m561A D Δ Γ Ω Ω') :
    ∃ i out, i < Ω.curFrame.bindings.length ∧ Ω' = Ω.update i out := by
  obtain ⟨i, x, root, out, W, L, ℓ, a₀, b₀, a, b, τ_p, τ_f, τs_f, v_c, v'_c, vis, -, hi, -, -,
    -, -, -, -, -, -, -, -, rfl⟩ := h
  exact ⟨i, out, hi, rfl⟩

/-- **SLR-W does not raise the open mutable borrows** (a shared loan and a settled loan count their
    child, the content relation does not raise the current's count). -/
theorem Env.SlrWriteW_m561A.openMbCount_le {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.SlrWriteW_m561A D Δ Γ Ω Ω') : Ω'.openMbCount ≤ Ω.openMbCount := by
  obtain ⟨i, x, root, out, W, L, ℓ, a₀, b₀, a, b, τ_p, τ_f, τs_f, v_c, v'_c, vis, hget, -,
    hrAll, hwAll, -, hhs, -, -, -, hbot, hnv, -, rfl⟩ := h
  have hcnt := Value.slrW_openMbCount_le_m561A (L := L) (ℓ := ℓ) (a₀ := a₀) (b₀ := b₀) (a := a)
    (b := b) (τ_p := τ_p) (τ_f := τ_f) (τs_f := τs_f) (vis := vis) hhs
  have h1 := hwAll.openMbCount_add hrAll hbot hnv
  rcases Nat.lt_or_eq_of_le (show out.openMbCount ≤ root.openMbCount by omega) with hlt | heq
  · exact (Env.openMbCount_update_lt hget hlt).le
  · exact (Env.openMbCount_update_eq hget heq).le

/-- **SLR-W strictly decreases the walk measure's `rlTrueCount`** (round m561A, C4 of
    `reports/bc3-wC-m558.md`: the step records that the content adds no live reservation). -/
theorem Env.SlrWriteW_m561A.rlTrueCount_lt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.SlrWriteW_m561A D Δ Γ Ω Ω') : Ω'.rlTrueCount < Ω.rlTrueCount := by
  obtain ⟨i, x, root, out, W, L, ℓ, a₀, b₀, a, b, τ_p, τ_f, τs_f, v_c, v'_c, vis, hget, -,
    hrAll, hwAll, -, -, hrl, -, -, -, -, -, rfl⟩ := h
  have hcnt := Value.slrW_rlTrueCount_lt_m561A (L := L) (ℓ := ℓ) (a₀ := a₀) (b₀ := b₀) (a := a)
    (b := b) (τ_p := τ_p) (τ_f := τ_f) (τs_f := τs_f) (vis := vis) hrl
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hroot := Write.rlTrueCount_add hwAll hrAll
  have henv := EnvWrite.rlTrueCount_add (π := ⟨i, []⟩) (nv := out) (.base hl (.base rfl rfl))
    (.base hl (Write.base rfl rfl) rfl)
  change (Ω.update i out).rlTrueCount + root.rlTrueCount = Ω.rlTrueCount + out.rlTrueCount at henv
  omega

end BorrowCheck.LLBCA

end
