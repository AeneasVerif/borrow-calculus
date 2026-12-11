module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesSpineLow
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesResInPath
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FoldProv490

@[expose] public section

/-! # The descent from a fold drop to a realization row (round m73D, S1/S2)

`reports/bc3-wD-m73.md`. Round m72D's open selection obligation `Env.DropSelect_m72D` asks, for
every fold drop of an unrealized hidden subject, for a row of `Env.DropRow_m72D`. This file
decomposes the field typing along the subject's path by a **descent**: a state
(`Env.DescState_m73D`) at a node `N` of the field, reached by a loan path (`Value.SLPathFP`),
with a target type `t`, an index, and

* the trans-free relation `toBC N ≤ t` with an **abstract rebuild** of the field typing for any
  replacement of `N`'s view typed at `t` (closed under every congruence and every transparent
  one-sided step, so no twin of `BC.LoanCongrFP` is needed);
* a **walk context** `Γw ≥ Γ^Ω`, separate from the subtyping context, in which `toBC N` reflects
  the subject's lifetime along the rest of the type path and `t` does not;
* a **`⊥` closure**: a landing walk from `N` at `t` to a `⊥` along a prefix of the rest of the path
  would land the subject.

The descent moves down the subject's path; at each node the relation's rule gives a row
(DEAD-RIGHT-F, the EC wrap), a contradiction, a peel of the target (same node, smaller target) or
a child state. The cases that stay open are explicit hypotheses (`Env.DropOpenRows_m73D`).

Round m89A (`reports/bc3-wA-m89.md`, round m79C's plan P0): the engine is generic in a second flag
`c` (the `⊥` closure is carried only when `c = true`, `Env.DescStateC_m89A`) and in its goal `G`:
the rows it produces are hooks of `Env.DescOpen_m89A` (`dr`, `wrap`), and the subject's path is
only asked to lie on the root's folded spine out of activated content (no `¬ LandedAt`). The
promise descent is the kind `(false, false)`, where Subtype-Bot is the field `bot` (the `⊥` row);
round m82A's kinds are `(b, !b)` (`Env.DropOpenB_m82A.toC_m89A`). -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## The descent state (the fold site `Env.FoldSite_m73D` is in `HidingShapesResInPath.lean`) -/

/-- Proof-only (round m73D): **the state of the descent** at the node `N` of the field of the fold
    site `F`, for the subject of lifetime `a` at the path `P` of the binding (landing node `u`):
    * `N` is read at the loan path `R` of the field (BC path `R'` of the field's view), and the
      subject's path is `Q₀ ++ field k :: (R ++ Rrest)`, `Rrest` a spine path of `N` to `u` with
      type path `π`;
    * `toBC N ≤ t` (trans-free, in `Γ^Ω`, at the index `Αn`), and the field typing is rebuilt
      for any replacement of `N`'s view typed at `t` (`reb`);
    * `t` is well formed and valid in `Γ^Ω`;
    * in the walk context `Γw ≥ Γ^Ω`, `toBC N` reflects `a` along `π` and `t` does not;
    * no landing walk from `N` at `t` reaches a `⊥` along a prefix of `Rrest` (`nobot`). -/
def Env.DescState_m73D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat)
    (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value) (R : PathElems)
    (R' : BC.PathElems) (N : Value) (Rrest : PathElems) (π : List HStep_m61D) (t : BC.Ty)
    (Αn : BC.LftSet) (Γw : BC.LftCtx) : Prop :=
  F.fld.SLPathFP R R' ∧ Read F.fld R N ∧ P = F.Q₀ ++ .field F.k :: (R ++ Rrest) ∧
  SpineTo_m62D N Rrest π u ∧
  BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn N.toBC t ∧
  (∀ w σ', BC.Ty.LoanReplaceFP F.fld.toBC R' N.toBC w σ' →
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w t →
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (F.ΑD Δ Γ) σ' F.τk) ∧
  t.WellFormed D Δ.toBC ∧ t.ValidLifetimes (Env.hctx Γ Ω) ∧
  BC.Ctx.Le (Env.hctx Γ Ω) Γw ∧ Sees_m61D D Γw N.toBC π (some a) ∧
  ¬ Sees_m61D D Γw t π (some a) ∧
  (∀ (A : BC.Ty) (S : PathElems), Value.StructAtD D true N t S (.bot A) → S <+: Rrest → False)

/-- Proof-only (round m73D): **a row at some current-frame binding** (the goal of the
    selection). -/
def Env.RowAt_m73D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∃ j, j < Ω.curFrame.bindings.length ∧ Env.DropRow_m72D D Δ Γ Ω j

/-! ## The descent of kind `b` (round m82A)

Round m82A makes the descent generic in a kind `b : Bool`: `false` is round m73D's descent
(loan paths `Value.SLPathFP`, rebuild along `BC.Ty.LoanReplaceFP`, the `⊥` closure, goal
`Env.RowAt_m73D`); `true` is the descent **inside reserved content** (loan paths entering live
reservations, `Value.SLPathR_m82A`, rebuild along `BC.Ty.LoanReplaceR_m82A`, no `⊥` closure, goal
`Env.RowAt_m73D ∨ Env.RowAtR_m82A`). The state of kind `false` is `Env.DescState_m73D` by
definition (`Env.DescState_m73D.toB_m82A`), so the 33-rule dispatch below serves both. -/

/-- Proof-only (round m82A): the `⊥` closure of the descent of kind `b` (none for `true`: a
    content state is entered at a live reservation, where the landing walk does not pass the
    holders above it). -/
def Env.NoBotB_m82A : Bool → BC.DeclCtx → Value → BC.Ty → PathElems → Prop
  | false => fun D N t Rrest =>
      ∀ (A : BC.Ty) (S : PathElems), Value.StructAtD D true N t S (.bot A) → S <+: Rrest → False
  | true => fun _ _ _ _ => True

/-- Proof-only (round m89A): the `⊥` closure carried by the descent when `c = true` (round
    m73D's conjunct `nobot`); nothing when `c = false` (the promise descent of round m89A, where
    Subtype-Bot on the path is a row, and the descent inside reserved content). -/
def Env.NoBotC_m89A : Bool → BC.DeclCtx → Value → BC.Ty → PathElems → Prop
  | true => fun D N t Rrest =>
      ∀ (A : BC.Ty) (S : PathElems), Value.StructAtD D true N t S (.bot A) → S <+: Rrest → False
  | false => fun _ _ _ _ => True

/-- Proof-only (round m89A): **the state of the descent of kind `(b, c)`**: round m73D's state
    with the loan path and the rebuild of kind `b` (round m82A) and the `⊥` closure only when
    `c = true` (round m79C's plan P0: the promise descent drops `nobot`). -/
def Env.DescStateC_m89A (b c : Bool) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value)
    (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems) (π : List HStep_m61D)
    (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx) : Prop :=
  F.fld.SLPathB_m82A b R R' ∧ Read F.fld R N ∧ P = F.Q₀ ++ .field F.k :: (R ++ Rrest) ∧
  SpineTo_m62D N Rrest π u ∧
  BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn N.toBC t ∧
  (∀ w σ', BC.Ty.LoanReplaceB_m82A b F.fld.toBC R' N.toBC w σ' →
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w t →
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (F.ΑD Δ Γ) σ' F.τk) ∧
  t.WellFormed D Δ.toBC ∧ t.ValidLifetimes (Env.hctx Γ Ω) ∧
  BC.Ctx.Le (Env.hctx Γ Ω) Γw ∧ Sees_m61D D Γw N.toBC π (some a) ∧
  ¬ Sees_m61D D Γw t π (some a) ∧ Env.NoBotC_m89A c D N t Rrest

/-- Proof-only (round m82A): **the state of the descent of kind `b`** (`Env.DescState_m73D` with
    the loan path, the rebuild and the `⊥` closure of kind `b`). Round m89A: the state of kind
    `(b, !b)` of `Env.DescStateC_m89A`. -/
def Env.DescStateB_m82A (b : Bool) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value)
    (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems) (π : List HStep_m61D)
    (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx) : Prop :=
  Env.DescStateC_m89A b (!b) D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw

/-- Forgetting the `⊥` closure (round m89A): a state carrying it is a state of kind `false` in
    `c`. -/
theorem Env.DescStateC_m89A.forget_m89A {b c : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {F : Env.FoldSite_m73D D Ω i} {P : PathElems} {a : Lifetime} {u : Value}
    {R : PathElems} {R' : BC.PathElems} {N : Value} {Rrest : PathElems} {π : List HStep_m61D}
    {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (h : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw) :
    Env.DescStateC_m89A b false D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, trivial⟩

/-- Round m73D's state is the state of kind `false` (by definition). -/
theorem Env.DescState_m73D.toB_m82A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {F : Env.FoldSite_m73D D Ω i} {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems}
    {R' : BC.PathElems} {N : Value} {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty}
    {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (h : Env.DescState_m73D D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw) :
    Env.DescStateB_m82A false D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw := h

/-- The state of kind `false` is round m73D's (by definition). -/
theorem Env.DescStateB_m82A.toM73D_m82A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {F : Env.FoldSite_m73D D Ω i} {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems}
    {R' : BC.PathElems} {N : Value} {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty}
    {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (h : Env.DescStateB_m82A false D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw) :
    Env.DescState_m73D D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw := h

/-- Proof-only (round m82A): **the goal of the descent of kind `b`**: a row of round m72D, and
    for `true` also a row inside reserved content (`Env.RowAtR_m82A`). -/
def Env.GoalB_m82A : Bool → BC.DeclCtx → TyVarCtx → BC.LftCtx → Env → Prop
  | false => Env.RowAt_m73D
  | true => fun D Δ Γ Ω => Env.RowAt_m73D D Δ Γ Ω ∨ Env.RowAtR_m82A D Δ Γ Ω

/-- A row is a goal of either kind. -/
theorem Env.RowAt_m73D.toGoalB_m82A {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.RowAt_m73D D Δ Γ Ω) : Env.GoalB_m82A b D Δ Γ Ω := by
  cases b with
  | false => exact h
  | true => exact .inl h

/-! ## Generic facts -/

/-- **The rebuild moves to a child**: if the node's view `s` (at `R'`) is rebuilt at `t`, and a
    replacement of the node's part `c` at `S'` typed at `tc` (index `Αc`) re-checks the node
    against `t`, then the field is rebuilt for any replacement of `c` typed at `tc`. -/
theorem reb_child_m73D {Δ : BC.TyVarCtx} {Γh : BC.LftCtx} {ΑK Αn Αc : BC.LftSet}
    {σ τk s c t tc : BC.Ty} {R' S' : BC.PathElems} (hat : BC.Ty.LoanAtFP σ R' s)
    (hreb : ∀ w σ', BC.Ty.LoanReplaceFP σ R' s w σ' → BC.SubtypeTF D Δ Γh Αn w t →
      BC.SubtypeTF D Δ Γh ΑK σ' τk)
    (hstep : ∀ w s', BC.Ty.LoanReplaceFP s S' c w s' → BC.SubtypeTF D Δ Γh Αc w tc →
      BC.SubtypeTF D Δ Γh Αn s' t) :
    ∀ w σ', BC.Ty.LoanReplaceFP σ (R' ++ S') c w σ' → BC.SubtypeTF D Δ Γh Αc w tc →
      BC.SubtypeTF D Δ Γh ΑK σ' τk := by
  intro w σ' hr hw
  obtain ⟨s₁, hr₁, hr₂⟩ := BC.Ty.LoanReplaceFP.split_m69D hat hr
  exact hreb s₁ σ' hr₂ (hstep w s₁ hr₁ hw)

/- `Value.FoldedSpineAlong.prefix_m73D` is in `Environment/HidingShapesSpineLow.lean` (round m203A:
   moved, unchanged). -/

/-- A replacement at the empty path is the new value. -/
theorem _root_.BorrowCheck.BC.Ty.LoanReplaceFP.nil_inv_m73D {σ u w σ' : BC.Ty}
    (h : BC.Ty.LoanReplaceFP σ [] u w σ') : σ' = w := by
  cases h
  rfl

/-- A dead lifetime makes every type reflect it along the empty path. -/
theorem sees_nil_of_dead_m73D {Γw : BC.LftCtx} {τ : BC.Ty} {a : Lifetime}
    (h : BC.LftDead Γw (some a)) : Sees_m61D D Γw τ [] (some a) :=
  ⟨Γw, τ, .nil, h⟩

/-! ## The seed: a fold drop starts a descent -/

/-- **A fold drop starts a descent** (round m73D): the fold of the drop is a fold site, and at the
    field itself (`R = []`) the descent state holds: the field typing is read off the fold's
    well-formedness (rebuild: the identity), the declared type is well formed and valid
    (`Env.fieldNode_wf_valid_m69D`), the walk context and the two reflection facts are the drop's,
    and a landing walk from the field at its declared type to a `⊥` along a prefix of the rest of
    the path would make the subject `BelowBotD` (the declared field type is a typing anchor),
    hence landed. -/
theorem Env.descSeed_m73D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {P : PathElems}
    {a : Lifetime} {u : Value} (hb : Ω.bindings[i]? = some (.named x, root))
    (hi : i < Ω.curFrame.bindings.length) (hla : ¬ root.LandedAt D Ω P a)
    (hsp : root.FoldedSpineAlong P)
    (hdrop : Value.FoldDrop_m70D D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a) :
    ∃ (F : Env.FoldSite_m73D D Ω i) (Rrest : PathElems) (π : List HStep_m61D)
      (Γw : BC.LftCtx), F.root = root ∧
      Env.DescState_m73D D Δ Γ Ω i F P a u [] [] F.fld Rrest π F.τk (F.ΑD Δ Γ) Γw := by
  obtain ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R', π', T_d₀, hk'₀, Γk, Α', hR, hr, hsp',
    hT₀, hΓ, -, -, hse, hns, -⟩ := hdrop
  have hwf := hs.1
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hQ : root.FoldedSpineAlong Q₀ := Value.FoldedSpineAlong.prefix_m73D (hR ▸ hsp)
  have hwfK := Value.WellFormed.read_at_spine hr (hwf.bindingsWf _ hmem) hQ
  obtain ⟨T_d, hT, -, -, -, -, -, -, hlen, -, hty, hvs, -⟩ := hwfK
  cases hT₀.unique hT
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hty
  have hwfk := Values.WellFormed.get hvs k hk
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := (hwfk.weak hD).toBCWF
  /- round m490B: the seed is the chosen provider's typing, at `∅` when R10.3 holds -/
  have hsubBC : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Env.foldIdx_m490B D Δ Γ Ω root Q₀)
      vs[k].toBC (T_d₀.fieldTypesExists n αs τs (ηs.map some))[k] :=
    Env.foldTyping_idx_m490B hs i x root Q₀ T n αs θ₀ τs vs ηs φ T_d₀ hb hQ hr hT₀ k hk hk'₀
  obtain ⟨hτw, hτv⟩ := Env.fieldNode_wf_valid_m69D hwf hb hQ hr hT hk'₀ .nil
  have hread : Read root (Q₀ ++ [.field k]) vs[k] :=
    hr.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl))
  refine ⟨⟨x, root, Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, T_d₀, hi, hb, hQ, hr, hk, hT, hk'₀⟩,
    R', π', Γk, rfl, .nil, .base rfl rfl, by simp [hR], hsp', hsubBC.toTransFree hD hfwf,
    fun w σ' hrep hw => ?_, hτw, hτv, hΓ, hse, hns, fun A S hst hpre => ?_⟩
  · rw [hrep.nil_inv_m73D]
    exact hw
  · obtain ⟨rest, hrest⟩ := hpre
    refine hla (.inr (.inl ⟨Q₀ ++ [.field k], vs[k], _, S, rest, A, ?_, ⟨Q₀, hQ, hread,
      .inl ⟨k, T, n, αs, θ₀, τs, vs, ηs, none, φ, T_d₀, rfl, hr, hT,
        List.getElem?_eq_getElem hk'₀⟩⟩, hst⟩))
    rw [hR, ← hrest]
    simp

/-! ## The two rows the descent produces -/

/-- **DEAD-RIGHT-F at a descent node** (round m73D): a mutable borrow `M` at the loan path `R` of
    the field whose view is related to the target `&β mut (τ'_p | τ'_c)` by
    Subtype-MutableBorrow-Dead-Right (`β` dead in `Γ^Ω`, `M`'s view forgettable and compatible),
    with the target well formed and valid and the field rebuilt at the target, is a
    DEAD-RIGHT-F instance (`Env.DRInstance_m69D`), hence a row. The rebuild is used with the
    target itself (Subtype-Refl). -/
theorem Env.descRowDR_m73D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (F : Env.FoldSite_m73D D Ω i) {R : PathElems} {R' : BC.PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {β : Option Lifetime} {τ'_p τ'_c : BC.Ty} {Αn : BC.LftSet}
    (hpath : F.fld.SLPathFP R R') (hread : Read F.fld R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hβ : BC.LftDead (Env.hctx Γ Ω) β)
    (hτw : (BC.Ty.mutBorrow β τ'_p τ'_c).WellFormed D Δ.toBC)
    (hτv : BC.Ty.ValidLifetimes (Env.hctx Γ Ω) (.mutBorrow β τ'_p τ'_c))
    (hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false (.mutBorrow α τ_p w.toBC))
    (hcomp : BC.Compat D (.mutBorrow α τ_p w.toBC) (.mutBorrow β τ'_p τ'_c))
    (hreb : ∀ w' σ', BC.Ty.LoanReplaceFP F.fld.toBC R' (.mutBorrow α τ_p w.toBC) w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w' (.mutBorrow β τ'_p τ'_c) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (F.ΑD Δ Γ) σ' F.τk) :
    Env.RowAt_m73D D Δ Γ Ω := by
  refine ⟨i, F.hcur, .inl (.inl ⟨_, F.x, F.root, F.Q₀, F.T, F.n, F.αs, F.θ₀, F.τs, F.vs, F.ηs,
    F.φ, F.k, F.hk, R, R', ℓ, α₀, α, τ_p_0, τ_p, w, β, τ'_p, τ'_c, Αn, rfl, F.hget, F.hQ, F.hrK,
    hpath, hread, hβ, hτw, hτv, hfB, hcomp, fun σ' hrep T_d' hT' hk'' => ?_⟩)⟩
  cases F.hT.unique hT'
  exact (hreb _ σ' hrep (.refl rfl)).toSubtype

/-- **The EC wrap at a descent node** (round m73D): a node `N` at the loan path `R` of the field
    related to the target `mut_loan ρ τ'` (`ρ` live) by Subtype-MutableLoan-RightForget (its two
    premises), with the field rebuilt at the target and an open site, gives the row `wrapvOpen`
    (`Env.FoldWrapVStepEC_m72D.of_selfTyped_m72D`; the new field re-checks through the rebuild
    with the leaf `BC.SubtypeTF.selfRecheck_fwv`). -/
theorem Env.descRowWrap_m73D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {R : PathElems}
    {R' : BC.PathElems} {N : Value} {ρ : Lifetime} {τ' : BC.Ty} {Αn : BC.LftSet}
    (hpath : F.fld.SLPathFP R R') (hread : Read F.fld R N)
    (hρ : BC.LftLive (Env.hctx Γ Ω) ρ)
    (hkill : BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ)) Αn N.toBC τ')
    (hfN : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn true N.toBC)
    (hreb : ∀ w' σ', BC.Ty.LoanReplaceFP F.fld.toBC R' N.toBC w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w' (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ') →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (F.ΑD Δ Γ) σ' F.τk)
    (hop : Env.WrapSiteOpen_m72D Ω i (F.Q₀ ++ .field F.k :: R)) :
    Env.RowAt_m73D D Δ Γ Ω := by
  have hv : (Value.virtualMutLoan ρ ρ N N.toBC []).toBC =
      .mutLoan (BC.LftVar.ofOpt (some ρ)) N.toBC := by
    simp [Value.toBC, latestFuture]
  obtain ⟨out, hat, hw⟩ := Env.FoldWrapVStepEC_m72D.of_selfTypedW_m493B (Mb := fun _ => True) hs.1
    hs.2.1 F.hcur F.hget F.hQ F.hrK F.hk hpath.loanSpine hread hρ hfN
    (fun T_d' hT' hk'' f' hwP => by
      cases F.hT.unique hT'
      have hrep := hpath.write_toBC hread hwP
      rw [hv] at hrep
      exact (F.upTF_m490B (hreb _ _ hrep (BC.SubtypeTF.selfRecheck_fwv hkill hfN))).toSubtype)
    trivial
  exact ⟨i, F.hcur, .inr (.inr (.inl ⟨_, i, _, hat, hop, fun hff =>
    F.stepFF_m493B (b := false) hpath hread hw rfl (fun hN => by simpa only [Value.FFAR] using hN)
      (fun σ' hrep => by
        rw [hv] at hrep
        exact (hreb _ _ hrep (BC.SubtypeTF.selfRecheck_fwv hkill hfN)).toSubtype) hff⟩))⟩

/-- **DEAD-RIGHT-F at a descent node of either kind** (round m82A): round m73D's row for
    `false`, the restricted rewrite inside reserved content for `true`
    (`Env.descRowDRR_m82A`). -/
theorem Env.descRowDRB_m82A {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    (F : Env.FoldSite_m73D D Ω i) {R : PathElems} {R' : BC.PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {β : Option Lifetime} {τ'_p τ'_c : BC.Ty} {Αn : BC.LftSet}
    (hpath : F.fld.SLPathB_m82A b R R') (hread : Read F.fld R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hβ : BC.LftDead (Env.hctx Γ Ω) β)
    (hτw : (BC.Ty.mutBorrow β τ'_p τ'_c).WellFormed D Δ.toBC)
    (hτv : BC.Ty.ValidLifetimes (Env.hctx Γ Ω) (.mutBorrow β τ'_p τ'_c))
    (hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false (.mutBorrow α τ_p w.toBC))
    (hcomp : BC.Compat D (.mutBorrow α τ_p w.toBC) (.mutBorrow β τ'_p τ'_c))
    (hreb : ∀ w' σ', BC.Ty.LoanReplaceB_m82A b F.fld.toBC R' (.mutBorrow α τ_p w.toBC) w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w' (.mutBorrow β τ'_p τ'_c) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (F.ΑD Δ Γ) σ' F.τk) :
    Env.GoalB_m82A b D Δ Γ Ω := by
  cases b with
  | false => exact Env.descRowDR_m73D F hpath hread hβ hτw hτv hfB hcomp hreb
  | true =>
      exact .inr (Env.descRowDRR_m82A hs F hpath hread hβ hτw hτv hfB hcomp
        (fun σ' hr => hreb _ σ' hr (.refl rfl)))

/-- **The EC wrap at a descent node of either kind** (round m82A). -/
theorem Env.descRowWrapB_m82A {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {R : PathElems}
    {R' : BC.PathElems} {N : Value} {ρ : Lifetime} {τ' : BC.Ty} {Αn : BC.LftSet}
    (hpath : F.fld.SLPathB_m82A b R R') (hread : Read F.fld R N)
    (hρ : BC.LftLive (Env.hctx Γ Ω) ρ)
    (hkill : BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ)) Αn N.toBC τ')
    (hfN : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn true N.toBC)
    (hreb : ∀ w' σ', BC.Ty.LoanReplaceB_m82A b F.fld.toBC R' N.toBC w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w' (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ') →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (F.ΑD Δ Γ) σ' F.τk)
    (hop : Env.WrapSiteOpen_m72D Ω i (F.Q₀ ++ .field F.k :: R)) :
    Env.GoalB_m82A b D Δ Γ Ω := by
  cases b with
  | false => exact Env.descRowWrap_m73D hs F hpath hread hρ hkill hfN hreb hop
  | true => exact .inr (Env.descRowWrapR_m82A hs F hpath hread hρ hkill hfN hreb hop)

/-! ## Moving the state: children and peels -/

/-- **The state moves to a child** `N'` of `N` (path element `e`, BC path `S'` of `N`'s view): the
    child's relation `toBC N' ≤ tc` at `Αc`, a re-check of `N`'s view against `t` for any
    replacement of the child typed at `tc` (`hstep`), the child target's well-formedness and
    validity, the new walk context with the two reflection facts, and the `⊥` step. -/
theorem Env.DescStateC_m89A.child {b c : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {F : Env.FoldSite_m73D D Ω i} {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems}
    {R' : BC.PathElems} {N : Value} {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty}
    {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    {e : PathElem} {S' : BC.PathElems} {N' : Value} {Rrest' : PathElems} {π' : List HStep_m61D}
    {sN tc : BC.Ty} {Αc : BC.LftSet} {Γw' : BC.LftCtx}
    (hc : N.childAt e = some N') (hpe : N.SLPathFP [e] S') (hRr : Rrest = e :: Rrest')
    (hsp' : SpineTo_m62D N' Rrest' π' u) (hN : N.toBC = sN)
    (hsub' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αc N'.toBC tc)
    (hstep : ∀ w s', BC.Ty.LoanReplaceFP sN S' N'.toBC w s' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αc w tc →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn s' t)
    (htw : tc.WellFormed D Δ.toBC) (htv : tc.ValidLifetimes (Env.hctx Γ Ω))
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) Γw') (hse : Sees_m61D D Γw' N'.toBC π' (some a))
    (hns : ¬ Sees_m61D D Γw' tc π' (some a))
    (hb : ∀ (A : BC.Ty) (S : PathElems), Value.StructAtD D true N' tc S (.bot A) →
      Value.StructAtD D true N t (e :: S) (.bot A)) :
    Env.DescStateC_m89A b c D Δ Γ Ω i F P a u (R ++ [e]) (R' ++ S') N' Rrest' π' tc Αc Γw' := by
  obtain ⟨hpath, hread, hP, -, -, hreb, -, -, -, -, -, hnb⟩ := hst
  subst hN
  subst hRr
  refine ⟨hpath.append_m73D hread hpe, hread.append (Read.cons_iff.mpr ⟨N', hc, .base rfl rfl⟩),
    by rw [hP]; simp, hsp', hsub', reb_childB_m82A (hpath.read_toBC hread)
      (hpe.read_toBC (Read.cons_iff.mpr ⟨N', hc, .base rfl rfl⟩)) hreb hstep, htw, htv,
    hle, hse, hns, ?_⟩
  cases c with
  | true =>
      simp only [Env.NoBotC_m89A] at hnb ⊢
      exact fun A S h hpre => hnb A (e :: S) (hb A S h) ((List.prefix_cons_inj e).mpr hpre)
  | false => trivial

/-- **The state peels the target** at the same node: a new target `t'` (index `Αn'`, walk context
    `Γw'`) such that every subtype of `t'` at `Αn'` is a subtype of `t` at `Αn` (`hw`), with the
    reflection facts and the `⊥` step. -/
theorem Env.DescStateC_m89A.peel {b c : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {F : Env.FoldSite_m73D D Ω i} {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems}
    {R' : BC.PathElems} {N : Value} {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty}
    {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    {t' : BC.Ty} {Αn' : BC.LftSet} {Γw' : BC.LftCtx}
    (hsub' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn' N.toBC t')
    (hw : ∀ w, BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn' w t' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w t)
    (htw : t'.WellFormed D Δ.toBC) (htv : t'.ValidLifetimes (Env.hctx Γ Ω))
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) Γw') (hse : Sees_m61D D Γw' N.toBC π (some a))
    (hns : ¬ Sees_m61D D Γw' t' π (some a))
    (hb : ∀ (A : BC.Ty) (S : PathElems), Value.StructAtD D true N t' S (.bot A) → S <+: Rrest →
      Value.StructAtD D true N t S (.bot A)) :
    Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t' Αn' Γw' := by
  obtain ⟨hpath, hread, hP, hsp, -, hreb, -, -, -, -, -, hnb⟩ := hst
  refine ⟨hpath, hread, hP, hsp, hsub', fun w σ' hr h => hreb w σ' hr (hw w h), htw, htv, hle,
    hse, hns, ?_⟩
  cases c with
  | true =>
      simp only [Env.NoBotC_m89A] at hnb ⊢
      exact fun A S h hpre => hnb A S (hb A S h hpre) hpre
  | false => trivial

/-! ## The first step of the subject's path -/

/-- Proof-only (round m73D): **the first step of a spine path at a node the descent analyses by
    the field typing's rule**: the end of the path, or a box, a mutable borrow, a tuple, a
    constructed ADT, a fake mutable loan, a visible shared loan or a conditional (hidden shared
    loans, folded ADTs and live reservations are dispatched before). -/
inductive SpineStep_m73D : Value → PathElems → List HStep_m61D → Value → Prop
  | nil {u : Value} : SpineStep_m73D u [] [] u
  | box {w u : Value} {R : PathElems} {π : List HStep_m61D} :
      SpineTo_m62D w R π u → SpineStep_m73D (.box w) (.deref :: R) (.deref :: π) u
  | mutBorrow {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τp0 τp : BC.Ty} {w u : Value}
      {R : PathElems} {π : List HStep_m61D} :
      SpineTo_m62D w R π u →
      SpineStep_m73D (.mutBorrow ℓ α₀ α τp0 τp w) (.deref :: R) (.deref :: π) u
  | tuple {ws : List Value} {i : Nat} {w u : Value} {R : PathElems} {π : List HStep_m61D} :
      ws[i]? = some w → SpineTo_m62D w R π u →
      SpineStep_m73D (.tuple ws) (.field i :: R) (.field 0 [] i :: π) u
  | cons {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
      {ηs : List Lifetime} {φ : Bool} {k : Nat} {w u : Value} {R : PathElems}
      {π : List HStep_m61D} :
      vs[k]? = some w → SpineTo_m62D w R π u →
      SpineStep_m73D (.adt T n true h τs vs ηs none φ) (.field k :: R) (.field n [] k :: π) u
  | variants {T : String} {n : Nat} {τs : List BC.Ty} {vs : List Value}
      {V : List (Option (List BC.Ty))} {k : Nat} {w u : Value} {R : PathElems}
      {π : List HStep_m61D} :
      vs[k]? = some w → SpineTo_m62D w R π u →
      SpineStep_m73D (.variants T n τs vs V) (.field k :: R) (.field n [] k :: π) u
  | fakeMutLoan {a : Option Lifetime} {w u : Value} {R : PathElems} {π : List HStep_m61D} :
      SpineTo_m62D w R π u → SpineStep_m73D (.fakeMutLoan a w) (.loan :: R) π u
  | shrLoanVis {ℓ : LoanId} {a : Option Lifetime} {w u : Value} {R : PathElems}
      {π : List HStep_m61D} :
      SpineTo_m62D w R π u → SpineStep_m73D (.shrLoan true ℓ a w) (.loan :: R) π u
  | ite {s : SymbolicId} {b : Bool} {w : Value} {τ₀ τ : BC.Ty} {u : Value} {R : PathElems}
      {π : List HStep_m61D} :
      SpineTo_m62D w R π u →
      SpineStep_m73D (.ifThenElse s b w τ₀ τ) (.ifThenElse :: R) (.branch b :: π) u

/-- **Classifying the first step** of a spine path: an analysed step (`SpineStep_m73D`), a hidden
    shared loan (transparent to `toBC`), a folded ADT, or a live reservation. -/
theorem SpineTo_m62D.classify_m73D {N u : Value} {Rrest : PathElems} {π : List HStep_m61D}
    (h : SpineTo_m62D N Rrest π u) :
    SpineStep_m73D N Rrest π u ∨
    (∃ (ℓ : LoanId) (α : Option Lifetime) (w : Value) (R₁ : PathElems),
      N = .shrLoan false ℓ α w ∧ Rrest = .loan :: R₁ ∧ SpineTo_m62D w R₁ π u) ∨
    (∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
      (ηs : List Lifetime) (φ : Bool), N = .adt T n false hd τs vs ηs none φ) ∨
    N.IsLiveRes := by
  cases h with
  | nil => exact .inl .nil
  | box h => exact .inl (.box h)
  | mutBorrow h => exact .inl (.mutBorrow h)
  | tuple hget h => exact .inl (.tuple hget h)
  | @adt T n c hd τs vs ηs φ k w u R π hget h =>
      cases c with
      | true => exact .inl (.cons hget h)
      | false => exact .inr (.inr (.inl ⟨T, n, hd, τs, vs, ηs, φ, rfl⟩))
  | variants hget h => exact .inl (.variants hget h)
  | fakeMutLoan h => exact .inl (.fakeMutLoan h)
  | @shrLoan vis ℓ a w u R π h =>
      cases vis with
      | true => exact .inl (.shrLoanVis h)
      | false => exact .inr (.inl ⟨ℓ, a, w, R, rfl, rfl, h⟩)
  | resLoan h => exact .inr (.inr (.inr trivial))
  | ite h => exact .inl (.ite h)

/-- Proof-only (round m73D): the head shapes of the views of `SpineStep_m73D`'s non-final
    nodes. -/
def _root_.BorrowCheck.BC.Ty.DescHead_m73D : BC.Ty → Prop
  | .box _ | .mutBorrow .. | .tuple _ | .cons .. | .variants .. | .mutLoan .. | .shrLoan ..
  | .ifThenElse .. => True
  | _ => False

/-! ## The end of the path: the landing node -/

/-- **The landing node's view** (round m73D): a well-formed landing node of lifetime `a` that is
    no live reservation either has `a` dead in its context (an invisible loan) or has the view
    `mut_loan b X` with `a ≤ b` (a visible loan, virtual loan, non-live reservation or cyclic
    reserved loan). -/
theorem Value.endNode_m73D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {ad : Bool}
    {u : Value} {a : Lifetime} (hwf : u.WellFormed D Δ Γ Α ad) (hn : u.LandNode_m62D a)
    (hnr : ¬ u.IsLiveRes) :
    BC.LftDead Γ (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe Γ (some a) b := by
  cases u with
  | mutLoan vis ℓ α₀ α τ_f τs =>
      change α₀ = a at hn
      subst hn
      simp only [Value.WellFormed] at hwf
      obtain ⟨hle, hvis, -⟩ := hwf
      cases vis with
      | true => exact .inr ⟨some α, latestFuture τ_f τs, by simp [Value.toBC], hle⟩
      | false => exact .inl (BC.LftDead.leDead (hvis rfl) hle)
  | virtualMutLoan α₀ α v τ_f τs =>
      change α₀ = a at hn
      subst hn
      simp only [Value.WellFormed] at hwf
      obtain ⟨-, hle, -⟩ := hwf
      exact .inr ⟨some α, latestFuture τ_f τs, by simp [Value.toBC], hle⟩
  | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      cases res with
      | true => exact absurd trivial hnr
      | false =>
          change α₀ = a at hn
          subst hn
          simp only [Value.WellFormed] at hwf
          obtain ⟨-, hβ, hαβ, -, -, -, -, -, hvis, -⟩ := hwf
          have hβ₀ : BC.LftLe Γ (some α₀) β := BC.LftLe.trans hαβ hβ
          cases vis with
          | true =>
              exact .inr ⟨β, latestFuture τ_f τs, by simp [Value.toBC], hβ₀⟩
          | false => exact .inl (BC.LftDead.leDead (hvis rfl) hβ₀)
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
      change β₀ = a at hn
      subst hn
      simp only [Value.WellFormed] at hwf
      obtain ⟨hle, hvis, -⟩ := hwf
      cases vis with
      | true => exact .inr ⟨some β, latestFuture τ_f τs, by simp [Value.toBC], hle⟩
      | false => exact .inl (BC.LftDead.leDead (hvis rfl) hle)
  | lit | var | tuple | variants | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | activatedResLoan | box | adt | bot | fnPtr
  | ifThenElse => exact hn.elim

/-! ## The induction hypothesis and the open cases -/

/-- Proof-only (round m89A): **the descent's induction hypothesis of kind `(b, c)`** for the goal
    `G` at the rest `Rrest` of the path and the target `t`: every state there gives `G`. -/
def Env.DescIHC_m89A (b c : Bool) (G : Prop) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω : Env) (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value)
    (Rrest : PathElems) (t : BC.Ty) : Prop :=
  ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (π : List HStep_m61D) (Αn : BC.LftSet)
    (Γw : BC.LftCtx), Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw → G

/-- Proof-only (round m73D): **the descent's induction hypothesis** (kind `b`, round m82A) at the rest `Rrest` of the path
    and the target `t`: every state there has a row. -/
def Env.DescIHB_m82A (b : Bool) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value)
    (Rrest : PathElems) (t : BC.Ty) : Prop :=
  ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (π : List HStep_m61D) (Αn : BC.LftSet)
    (Γw : BC.LftCtx), Env.DescStateB_m82A b D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw →
    Env.GoalB_m82A b D Δ Γ Ω

/-- Proof-only (round m73D): **the open cases of the descent** (`reports/bc3-wD-m73.md`): each
    field asks for a row at a descent state of a given kind. They are what remains of
    `Env.DropSelect_m72D` (`Env.dropSelect_of_open_m73D`):
    * `fold` — the node is a nested folded ADT (Subtype-Adt / Adt-Struct / the structure round
      trip on the path; rows `ta`, crate TA; S2);
    * `res` — the node holds a live reservation (reservation shapes; rows `dres` / `arlOpen`;
      crates R1, R2; S2);
    * `vmlSelf` — the subject itself is a virtual mutable loan and its own relation is
      RightForget at a live lifetime (the W2 gap: the wrap row's measure needs a non-wrapper).
      Round m74D: **vacuous** (`Env.vmlSelf_m74D`, `HidingShapesOpen.lean`);
    * `drOther` — a conditional whose view has a borrow shape (its first branch's) related to a
      dead borrow type by Dead-Right (DEAD-RIGHT-F rewrites mutable borrows only). Round m74D:
      the field also receives the conditional's Dead-Right premises and `¬ N.HoldsLiveRes`, and
      it is **proved** (`Env.drOther_m74D`, `HidingShapesOpen.lean`).
    (Not open: Subtype-Cons-Adt, `Env.descConsAdt_m73D`; ReservedLoan-Right,
    `Env.descPeelResLoan_m73D`.) -/
structure Env.DropOpen_m73D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value) :
    Prop where
  fold : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescState_m73D D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw →
    (∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
      (ηs : List Lifetime) (φ : Bool), N = .adt T n false hd τs vs ηs none φ) →
    Env.RowAt_m73D D Δ Γ Ω
  res : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescState_m73D D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw → N.HoldsLiveRes →
    Env.RowAt_m73D D Δ Γ Ω
  vmlSelf : ∀ (R : PathElems) (R' : BC.PathElems) (π : List HStep_m61D) (Αn : BC.LftSet)
    (Γw : BC.LftCtx) (ρ : Lifetime) (τ' : BC.Ty),
    Env.DescState_m73D D Δ Γ Ω i F P a u R R' u [] π (.mutLoan (some ρ) τ') Αn Γw →
    (∃ (α₀ α : Lifetime) (v : Value) (τ_f : BC.Ty) (τs : List BC.Ty),
      u = .virtualMutLoan α₀ α v τ_f τs) →
    BC.LftLive (Env.hctx Γ Ω) ρ →
    BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ)) Αn u.toBC τ' →
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn true u.toBC →
    Env.RowAt_m73D D Δ Γ Ω
  drOther : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescState_m73D D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw →
    (∃ (s : SymbolicId) (b : Bool) (w : Value) (τ₀ τ : BC.Ty), N = .ifThenElse s b w τ₀ τ) →
    ¬ N.HoldsLiveRes → BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC →
    BC.Compat D N.toBC t →
    ((∃ (β : Option Lifetime) (τ_p τ_c : BC.Ty), t = .mutBorrow β τ_p τ_c ∧
        BC.LftDead (Env.hctx Γ Ω) β) ∨
      ∃ (β : Option Lifetime) (τ : BC.Ty), t = .shrBorrow β τ ∧ BC.LftDead (Env.hctx Γ Ω) β) →
    Env.RowAt_m73D D Δ Γ Ω

/-- Proof-only (round m82A): **the open cases of the descent of kind `b`** — the fields of
    `Env.DropOpen_m73D` at states and goals of kind `b`, plus `bot`: Subtype-Bot at a node of a
    content state (kind `true`, which has no `⊥` closure; for `false` it is a contradiction,
    `Env.descBot_m73D`). -/
structure Env.DropOpenB_m82A (b : Bool) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value) :
    Prop where
  fold : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescStateB_m82A b D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw →
    (∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
      (ηs : List Lifetime) (φ : Bool), N = .adt T n false hd τs vs ηs none φ) →
    Env.GoalB_m82A b D Δ Γ Ω
  res : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescStateB_m82A b D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw → N.HoldsLiveRes →
    Env.GoalB_m82A b D Δ Γ Ω
  vmlSelf : ∀ (R : PathElems) (R' : BC.PathElems) (π : List HStep_m61D) (Αn : BC.LftSet)
    (Γw : BC.LftCtx) (ρ : Lifetime) (τ' : BC.Ty),
    Env.DescStateB_m82A b D Δ Γ Ω i F P a u R R' u [] π (.mutLoan (some ρ) τ') Αn Γw →
    (∃ (α₀ α : Lifetime) (v : Value) (τ_f : BC.Ty) (τs : List BC.Ty),
      u = .virtualMutLoan α₀ α v τ_f τs) →
    BC.LftLive (Env.hctx Γ Ω) ρ →
    BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ)) Αn u.toBC τ' →
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn true u.toBC →
    Env.GoalB_m82A b D Δ Γ Ω
  drOther : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescStateB_m82A b D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw →
    (∃ (s : SymbolicId) (b : Bool) (w : Value) (τ₀ τ : BC.Ty), N = .ifThenElse s b w τ₀ τ) →
    ¬ N.HoldsLiveRes → BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC →
    BC.Compat D N.toBC t →
    ((∃ (β : Option Lifetime) (τ_p τ_c : BC.Ty), t = .mutBorrow β τ_p τ_c ∧
        BC.LftDead (Env.hctx Γ Ω) β) ∨
      ∃ (β : Option Lifetime) (τ : BC.Ty), t = .shrBorrow β τ ∧ BC.LftDead (Env.hctx Γ Ω) β) →
    Env.GoalB_m82A b D Δ Γ Ω
  bot : b = true → ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (τ_b : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescStateB_m82A b D Δ Γ Ω i F P a u R R' N Rrest π (.bot τ_b) Αn Γw →
    ¬ N.HoldsLiveRes → BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC →
    BC.Compat D τ_b N.toBC → τ_b.WellFormed D Δ.toBC → Env.GoalB_m82A b D Δ Γ Ω

/-- Round m73D's open cases are the open cases of kind `false` (the field `bot` is vacuous). -/
theorem Env.DropOpen_m73D.toB_m82A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {F : Env.FoldSite_m73D D Ω i} {P : PathElems} {a : Lifetime} {u : Value}
    (h : Env.DropOpen_m73D D Δ Γ Ω i F P a u) : Env.DropOpenB_m82A false D Δ Γ Ω i F P a u :=
  ⟨h.fold, h.res, h.vmlSelf, h.drOther, fun hb => by cases hb⟩

/-- Proof-only (round m89A): **the DEAD-RIGHT-F hook** of kind `b` for the goal `G`: a mutable
    borrow at a loan path of the field related by Subtype-MutableBorrow-Dead-Right to a dead
    borrow type, with the field re-checked at that target, gives `G`. -/
def Env.DRHook_m89A (b : Bool) (G : Prop) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω : Env) (i : Nat) (F : Env.FoldSite_m73D D Ω i) : Prop :=
  ∀ (R : PathElems) (R' : BC.PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value) (β : Option Lifetime) (τ'_p τ'_c : BC.Ty) (Αn : BC.LftSet),
    F.fld.SLPathB_m82A b R R' → Read F.fld R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    BC.LftDead (Env.hctx Γ Ω) β →
    (BC.Ty.mutBorrow β τ'_p τ'_c).WellFormed D Δ.toBC →
    BC.Ty.ValidLifetimes (Env.hctx Γ Ω) (.mutBorrow β τ'_p τ'_c) →
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false (.mutBorrow α τ_p w.toBC) →
    BC.Compat D (.mutBorrow α τ_p w.toBC) (.mutBorrow β τ'_p τ'_c) →
    (∀ σ', BC.Ty.LoanReplaceB_m82A b F.fld.toBC R' (.mutBorrow α τ_p w.toBC)
      (.mutBorrow β τ'_p τ'_c) σ' → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (F.ΑD Δ Γ) σ' F.τk) → G

/-- Proof-only (round m89A): **the hooks and open cases of the descent of kind `(b, c)` for the
    goal `G`**. The descent is generic in its goal: the two rows it produces are hooks
    (`dr`: a DEAD-RIGHT-F instance at a mutable borrow of the path, re-checked at its own target;
    `wrap`: the EC wrap of a node of the path at an open site, which is not a `⊥` node — what a
    measure that counts a `⊥` wrapper as a wrapper needs), and the cases it does not decide are
    fields as in `Env.DropOpenB_m82A` (`fold`, `res`, `vmlSelf`, `drOther`) plus `bot`
    (Subtype-Bot at a node of the path, when no `⊥` closure is carried: the `⊥` row of round
    m79C for the promise descent). Round m82A's open cases are the instance
    `Env.DropOpenB_m82A.toC_m89A` (kind `(b, !b)`, goal `Env.GoalB_m82A b`). -/
structure Env.DescOpen_m89A (b c : Bool) (G : Prop) (D : BC.DeclCtx) (Δ : TyVarCtx)
    (Γ : BC.LftCtx) (Ω : Env) (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems)
    (a : Lifetime) (u : Value) : Prop where
  dr : Env.DRHook_m89A b G D Δ Γ Ω i F
  wrap : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (ρ : Lifetime) (τ' : BC.Ty)
    (Αn : BC.LftSet),
    F.fld.SLPathB_m82A b R R' → Read F.fld R N → (∀ (o : Option Value) (A : BC.Ty), N ≠ .bot o A) →
    BC.LftLive (Env.hctx Γ Ω) ρ →
    BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ)) Αn N.toBC τ' →
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn true N.toBC →
    (∀ w' σ', BC.Ty.LoanReplaceB_m82A b F.fld.toBC R' N.toBC w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w' (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ') →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (F.ΑD Δ Γ) σ' F.τk) →
    Env.WrapSiteOpen_m72D Ω i (F.Q₀ ++ .field F.k :: R) → G
  fold : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw →
    (∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
      (ηs : List Lifetime) (φ : Bool), N = .adt T n false hd τs vs ηs none φ) → G
  res : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw → N.HoldsLiveRes → G
  vmlSelf : ∀ (R : PathElems) (R' : BC.PathElems) (π : List HStep_m61D) (Αn : BC.LftSet)
    (Γw : BC.LftCtx) (ρ : Lifetime) (τ' : BC.Ty),
    Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' u [] π (.mutLoan (some ρ) τ') Αn Γw →
    (∃ (α₀ α : Lifetime) (v : Value) (τ_f : BC.Ty) (τs : List BC.Ty),
      u = .virtualMutLoan α₀ α v τ_f τs) →
    BC.LftLive (Env.hctx Γ Ω) ρ →
    BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ)) Αn u.toBC τ' →
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn true u.toBC → G
  drOther : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw →
    (∃ (s : SymbolicId) (b : Bool) (w : Value) (τ₀ τ : BC.Ty), N = .ifThenElse s b w τ₀ τ) →
    ¬ N.HoldsLiveRes → BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC →
    BC.Compat D N.toBC t →
    ((∃ (β : Option Lifetime) (τ_p τ_c : BC.Ty), t = .mutBorrow β τ_p τ_c ∧
        BC.LftDead (Env.hctx Γ Ω) β) ∨
      ∃ (β : Option Lifetime) (τ : BC.Ty), t = .shrBorrow β τ ∧ BC.LftDead (Env.hctx Γ Ω) β) → G
  bot : c = false → ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (τ_b : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π (.bot τ_b) Αn Γw →
    ¬ N.HoldsLiveRes → BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC →
    BC.Compat D τ_b N.toBC → τ_b.WellFormed D Δ.toBC → G

/-- Proof-only (round m102D): **the hooks and the node-level open cases of the descent** — the
    fields of `Env.DescOpen_m89A` without `fold` and `res` (the two cases the descent dispatches
    before analysing the node's rule, `Env.descendC_m89A`). The node dispatch
    (`Env.descNode_m73D` and its rule lemmas) only reads these, so a descent whose `fold` / `res`
    cases need the descent's own induction hypothesis (`Env.descendCI_m102D`) can use it. -/
structure Env.DescHooks_m102D (b c : Bool) (G : Prop) (D : BC.DeclCtx) (Δ : TyVarCtx)
    (Γ : BC.LftCtx) (Ω : Env) (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems)
    (a : Lifetime) (u : Value) : Prop where
  dr : Env.DRHook_m89A b G D Δ Γ Ω i F
  wrap : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (ρ : Lifetime) (τ' : BC.Ty)
    (Αn : BC.LftSet),
    F.fld.SLPathB_m82A b R R' → Read F.fld R N → (∀ (o : Option Value) (A : BC.Ty), N ≠ .bot o A) →
    BC.LftLive (Env.hctx Γ Ω) ρ →
    BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ)) Αn N.toBC τ' →
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn true N.toBC →
    (∀ w' σ', BC.Ty.LoanReplaceB_m82A b F.fld.toBC R' N.toBC w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w' (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ') →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (F.ΑD Δ Γ) σ' F.τk) →
    Env.WrapSiteOpen_m72D Ω i (F.Q₀ ++ .field F.k :: R) → G
  vmlSelf : ∀ (R : PathElems) (R' : BC.PathElems) (π : List HStep_m61D) (Αn : BC.LftSet)
    (Γw : BC.LftCtx) (ρ : Lifetime) (τ' : BC.Ty),
    Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' u [] π (.mutLoan (some ρ) τ') Αn Γw →
    (∃ (α₀ α : Lifetime) (v : Value) (τ_f : BC.Ty) (τs : List BC.Ty),
      u = .virtualMutLoan α₀ α v τ_f τs) →
    BC.LftLive (Env.hctx Γ Ω) ρ →
    BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ)) Αn u.toBC τ' →
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn true u.toBC → G
  drOther : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw →
    (∃ (s : SymbolicId) (b : Bool) (w : Value) (τ₀ τ : BC.Ty), N = .ifThenElse s b w τ₀ τ) →
    ¬ N.HoldsLiveRes → BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC →
    BC.Compat D N.toBC t →
    ((∃ (β : Option Lifetime) (τ_p τ_c : BC.Ty), t = .mutBorrow β τ_p τ_c ∧
        BC.LftDead (Env.hctx Γ Ω) β) ∨
      ∃ (β : Option Lifetime) (τ : BC.Ty), t = .shrBorrow β τ ∧ BC.LftDead (Env.hctx Γ Ω) β) → G
  bot : c = false → ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (τ_b : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π (.bot τ_b) Αn Γw →
    ¬ N.HoldsLiveRes → BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC →
    BC.Compat D τ_b N.toBC → τ_b.WellFormed D Δ.toBC → G

/-- The hooks of the open cases (round m102D). -/
theorem Env.DescOpen_m89A.hooks_m102D {b c : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {F : Env.FoldSite_m73D D Ω i} {P : PathElems} {a : Lifetime} {u : Value}
    (h : Env.DescOpen_m89A b c G D Δ Γ Ω i F P a u) :
    Env.DescHooks_m102D b c G D Δ Γ Ω i F P a u :=
  ⟨h.dr, h.wrap, h.vmlSelf, h.drOther, h.bot⟩

/-- **DEAD-RIGHT-F at a descent node of either kind, re-checked at its own target** (round m89A;
    the statement of round m82A's `Env.descRowDR0B_m82A`, here so that the descent's `dr` hook has
    an instance for round m82A's goals). -/
theorem Env.descRowDR0C_m89A {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    (F : Env.FoldSite_m73D D Ω i) {R : PathElems} {R' : BC.PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {β : Option Lifetime} {τ'_p τ'_c : BC.Ty} {Αn : BC.LftSet}
    (hpath : F.fld.SLPathB_m82A b R R') (hread : Read F.fld R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hβ : BC.LftDead (Env.hctx Γ Ω) β)
    (hτw : (BC.Ty.mutBorrow β τ'_p τ'_c).WellFormed D Δ.toBC)
    (hτv : BC.Ty.ValidLifetimes (Env.hctx Γ Ω) (.mutBorrow β τ'_p τ'_c))
    (hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false (.mutBorrow α τ_p w.toBC))
    (hcomp : BC.Compat D (.mutBorrow α τ_p w.toBC) (.mutBorrow β τ'_p τ'_c))
    (hreb : ∀ σ', BC.Ty.LoanReplaceB_m82A b F.fld.toBC R' (.mutBorrow α τ_p w.toBC)
      (.mutBorrow β τ'_p τ'_c) σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (F.ΑD Δ Γ) σ' F.τk) :
    Env.GoalB_m82A b D Δ Γ Ω := by
  cases b with
  | false =>
      refine ⟨i, F.hcur, .inl (.inl ⟨_, F.x, F.root, F.Q₀, F.T, F.n, F.αs, F.θ₀, F.τs, F.vs,
        F.ηs, F.φ, F.k, F.hk, R, R', ℓ, α₀, α, τ_p_0, τ_p, w, β, τ'_p, τ'_c, Αn, rfl, F.hget,
        F.hQ, F.hrK, hpath, hread, hβ, hτw, hτv, hfB, hcomp, fun σ' hrep T_d' hT' hk'' => ?_⟩)⟩
      cases F.hT.unique hT'
      exact (hreb σ' hrep).toSubtype
  | true => exact .inr (Env.descRowDRR_m82A hs F hpath hread hβ hτw hτv hfB hcomp hreb)

/-- **Round m82A's open cases are hooks and open cases of kind `(b, !b)` for the goal
    `Env.GoalB_m82A b`** (round m89A): the hooks are round m82A's row producers. -/
theorem Env.DropOpenB_m82A.toC_m89A {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} (hs : Env.RealState_m68D D Δ Γ Ω) {F : Env.FoldSite_m73D D Ω i} {P : PathElems}
    {a : Lifetime} {u : Value} (h : Env.DropOpenB_m82A b D Δ Γ Ω i F P a u) :
    Env.DescOpen_m89A b (!b) (Env.GoalB_m82A b D Δ Γ Ω) D Δ Γ Ω i F P a u := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ hpath hread hβ hτw hτv hfB hcomp hreb =>
      Env.descRowDR0C_m89A hs F hpath hread hβ hτw hτv hfB hcomp hreb,
    fun _ _ _ _ _ _ hpath hread _ hρ hkill hfN hreb hop =>
      Env.descRowWrapB_m82A hs F hpath hread hρ hkill hfN hreb hop,
    h.fold, h.res, h.vmlSelf, h.drOther, fun hc => ?_⟩
  cases b with
  | false => exact absurd hc (by decide)
  | true => exact h.bot rfl

/-! ## Contradictions -/

/-- A size bound for optional values. -/
theorem sizeOf_opt_pos_m73D {X : Type} [SizeOf X] (o : Option X) : 0 < sizeOf o := by
  cases o with
  | none => simp
  | some x =>
      simp only [Option.some.sizeOf_spec]
      omega

/-- **Subtype-Refl at a descent node is impossible**: the target would reflect the subject. -/
theorem Env.descRefl_m73D {b c : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {F : Env.FoldSite_m73D D Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (he : N.toBC = t) : False := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hse, hns, -⟩ := hst
  exact hns (he ▸ hse)

/-- **Subtype-Bot at a descent node**: impossible when the `⊥` closure is carried (`c = true`:
    the subject would be below `⊥`); otherwise the field `bot` (round m89A: for the promise
    descent, the `⊥` row). -/
theorem Env.descBot_m73D {b c : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {F : Env.FoldSite_m73D D Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (hopen : Env.DescHooks_m102D b c G D Δ Γ Ω i F P a u) (hnr : ¬ N.HoldsLiveRes)
    {τ_b : BC.Ty} (ht : t = .bot τ_b)
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC)
    (hc : BC.Compat D τ_b N.toBC) (hwb : τ_b.WellFormed D Δ.toBC) : G := by
  subst ht
  cases c with
  | true =>
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hnb⟩ := hst
      simp only [Env.NoBotC_m89A] at hnb
      exact (hnb τ_b [] .nil (List.nil_prefix)).elim
  | false => exact hopen.bot rfl _ _ _ _ _ _ _ _ hst hnr hf hc hwb

/-- **At the end of the path, a source that is not the landing node's loan view is impossible.** -/
theorem descEndNe_m73D {Γh Γw : BC.LftCtx} {u : Value} {t τ : BC.Ty} {a : Lifetime}
    (hle : BC.Ctx.Le Γh Γw) (hns : ¬ Sees_m61D D Γw t [] (some a))
    (hend : BC.LftDead Γh (some a) ∨ ∃ (b : Option Lifetime) (X : BC.Ty),
      u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧ BC.LftLe Γh (some a) b)
    (hN : u.toBC = τ) (hτ : ∀ b X, τ ≠ .mutLoan (BC.LftVar.ofOpt b) X) : False := by
  rcases hend with hd | ⟨b, X, hu, -⟩
  · exact hns ⟨Γw, t, .nil, hle.lftDead hd⟩
  · exact hτ b X (hN.symm.trans hu)

/-- **A source outside the analysed heads is impossible** at an analysed step. -/
theorem Env.descNoHead_m73D {b c : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {F : Env.FoldSite_m73D D Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (hstep : SpineStep_m73D N Rrest π u) (hnr : ¬ N.HoldsLiveRes)
    (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    {τ : BC.Ty} (hN : N.toBC = τ) (hτ : ¬ τ.DescHead_m73D)
    (hτ' : ∀ b X, τ ≠ .mutLoan (BC.LftVar.ofOpt b) X) : False := by
  obtain ⟨-, -, -, -, -, -, -, -, hle, -, hns, -⟩ := hst
  cases hstep with
  | nil => exact descEndNe_m73D hle hns (hend (fun h => hnr h.holds)) hN hτ'
  | ite =>
      rw [← hN] at hτ
      simp only [Value.toBC] at hτ
      split at hτ
      · exact hτ trivial
      · exact hτ trivial
  | _ =>
      rw [← hN] at hτ
      simp [Value.toBC, BC.Ty.DescHead_m73D] at hτ

/-- A landing node that is a wrapper is a virtual mutable loan. -/
theorem Value.isWrap_landNode_m73D {u : Value} {a : Lifetime} (hun : u.LandNode_m62D a)
    (hw : u.IsWrap_m72D) :
    ∃ (α₀ α : Lifetime) (v : Value) (τ_f : BC.Ty) (τs : List BC.Ty),
      u = .virtualMutLoan α₀ α v τ_f τs := by
  cases u with
  | virtualMutLoan α₀ α v τ_f τs => exact ⟨α₀, α, v, τ_f, τs, rfl⟩
  | activatedResLoan => exact hun.elim
  | _ => exact hw.elim

/-! ## Peels of the target -/

/-- **MutableLoan-Right (and RightForget at `∅`)**: peel the target's loan layer; the walk
    context passes the layer (`kill α`), the subtyping context does not change. -/
theorem Env.descPeelMut_m73D {b c : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {F : Env.FoldSite_m73D D Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.DescIHC_m89A b c G D Δ Γ Ω i F P a u Rrest t')
    {α : Option Lifetime} {τ' : BC.Ty} (ht : t = .mutLoan α τ')
    (hsub' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn N.toBC τ') : G := by
  subst ht
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns, -⟩ := id hst
  exact ihT τ' (by simp only [BC.Ty.mutLoan.sizeOf_spec]; omega) R R' N π Αn (Γw.killOpt α)
    (hst.peel hsub' (fun w hw => .mutLoanRight rfl rfl hw) (BC.Ty.WellFormed.mutLoan_iff.mp htw).1
      (BC.Ty.ValidLifetimes_mutLoan.mp htv).2 (hle.trans (BC.Ctx.Le.kill_self Γw α))
      (hse.mono (BC.Ctx.Le.kill_self Γw α))
      (fun ⟨Γe, τe, hw, hd⟩ => hns ⟨Γe, τe, .mutLoanL (BC.LftVar.monadLift_eq_ofOpt α) hw, hd⟩)
      (fun _ _ h _ => .tyMutLoan rfl h))

/-- **SharedLoan-Right**: peel the target's shared-loan layer (index grown by its lifetime). -/
theorem Env.descPeelShr_m73D {b c : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {F : Env.FoldSite_m73D D Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.DescIHC_m89A b c G D Δ Γ Ω i F P a u Rrest t')
    {α : Option Lifetime} {τ' : BC.Ty} (ht : t = .shrLoan α τ')
    (hsub' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (insert α Αn) N.toBC τ') :
    G := by
  subst ht
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns, -⟩ := id hst
  exact ihT τ' (by simp only [BC.Ty.shrLoan.sizeOf_spec]; omega) R R' N π (insert α Αn) Γw
    (hst.peel hsub' (fun w hw => .shrLoanRight rfl rfl hw) (BC.Ty.WellFormed.shrLoan_iff.mp htw).1
      (BC.Ty.ValidLifetimes_shrLoan.mp htv).2 hle hse
      (fun ⟨Γe, τe, hw, hd⟩ => hns ⟨Γe, τe, .shrLoanL hw, hd⟩)
      (fun _ _ h _ => .tyShrLoan rfl h))

/-- **ReservedBorrow-Right**: the target `&α res τ_p β τ_f` is read as `&β mut (τ_f | τ_p)`. -/
theorem Env.descPeelResBorrow_m73D {b c : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {F : Env.FoldSite_m73D D Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.DescIHC_m89A b c G D Δ Γ Ω i F P a u Rrest t')
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} (ht : t = .resBorrow α τ_p β τ_f)
    (hsub' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn N.toBC (.mutBorrow β τ_f τ_p))
    (hwf : τ_f.WellFormed D Δ.toBC) : G := by
  subst ht
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns, -⟩ := id hst
  obtain ⟨hpf, hwp, hwf', -, hβc⟩ := BC.Ty.WellFormed.resBorrow_iff.mp htw
  obtain ⟨-, hβv, hpv, hfv⟩ := BC.Ty.ValidLifetimes_resBorrow.mp htv
  have hα := sizeOf_opt_pos_m73D (α >>= fun x => pure (BC.LftVar.free x))
  refine ihT _ (by simp only [BC.Ty.mutBorrow.sizeOf_spec, BC.Ty.resBorrow.sizeOf_spec]; omega)
    R R' N π Αn Γw (hst.peel hsub' (fun w hw => .resBorrowRight rfl hw hwf)
      (BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨BC.Compat.symm hpf, hwf', hwp, hβc⟩)
      (BC.Ty.ValidLifetimes_mutBorrow.mpr ⟨hβv, hfv, hpv⟩) hle hse (fun hs' => ?_)
      (fun A S h _ => ?_))
  · obtain ⟨Γe, τe, hw, hd⟩ := hs'
    cases hw with
    | nil => exact hns ⟨_, _, .nil, hd⟩
    | mutBorrow hk => exact hns ⟨Γe, τe, .resBorrow hk, hd⟩
  · rcases Value.StructAtD.resBorrow_of_mutBorrow h rfl with h' | ⟨hu, -⟩
    · exact h'
    · cases hu


/-- **The `⊥` closure across a reserved-loan target read at its future**: a landing walk from a
    spine node holding no live reservation, at `mut_loan β τ_f`, to a `⊥` along a prefix of the
    spine path, is (after the same value-level steps, which pass fake and shared loans and
    conditionals only, so no live reservation is reached) a walk at the reserved-loan type
    `&α res(τ_p, τ_c, β) τ_f`, read at its future (`tyResLoan`). -/
theorem Value.StructAtD.toResLoan_m73D {v : Value} {τ : BC.Ty} {S : PathElems} {A : BC.Ty}
    (h : Value.StructAtD D true v τ S (.bot A)) :
    ∀ {β α : Option BC.LftVar} {τ_p τ_c τ_f : BC.Ty}, τ = .mutLoan β τ_f →
      ∀ {Rr : PathElems} {π : List HStep_m61D} {u : Value}, SpineTo_m62D v Rr π u →
        S <+: Rr → ¬ v.HoldsLiveRes →
        Value.StructAtD D true v (.resLoan α τ_p τ_c β τ_f) S (.bot A) := by
  generalize hb : BC.Ty.bot A = ub at h
  induction h with
  | nil =>
      intro β α τ_p τ_c τ_f hτ
      subst hb
      cases hτ
  | tyIte => intro β α τ_p τ_c τ_f hτ; cases hτ
  | botBelow => intro β α τ_p τ_c τ_f hτ; cases hτ
  | tyMutLoan hlt h' =>
      intro β α τ_p τ_c τ_f hτ Rr π u _ _ hnr
      simp only [BC.Ty.mutLoan.injEq] at hτ
      obtain ⟨rfl, rfl⟩ := hτ
      subst hb
      exact .tyResLoan hlt hnr h'
  | tyShrLoan => intro β α τ_p τ_c τ_f hτ; cases hτ
  | tyMutLoanE h' =>
      intro β α τ_p τ_c τ_f hτ Rr π u _ _ hnr
      simp only [BC.Ty.mutLoan.injEq] at hτ
      obtain ⟨rfl, rfl⟩ := hτ
      subst hb
      exact .tyResLoan rfl hnr h'
  | tyShrLoanE => intro β α τ_p τ_c τ_f hτ; cases hτ
  | tyResLoan => intro β α τ_p τ_c τ_f hτ; cases hτ
  | resLoanCur => intro β α τ_p τ_c τ_f hτ; cases hτ
  | ite => intro β α τ_p τ_c τ_f hτ; cases hτ
  | vIte h' ih =>
      intro β α τ_p τ_c τ_f hτ Rr π u hsp hpre hnr
      cases hsp with
      | nil => exact absurd hpre (by simp)
      | ite hsp' =>
          exact .vIte (ih hb hτ hsp' ((List.prefix_cons_inj _).mp hpre) hnr)
  | vLoan hc hlt hnl h' ih =>
      intro β α τ_p τ_c τ_f hτ Rr π u hsp hpre hnr
      cases hsp with
      | nil => exact absurd hpre (by simp)
      | fakeMutLoan hsp' =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .vLoan rfl hlt hnl (ih hb hτ hsp' ((List.prefix_cons_inj _).mp hpre) hnr)
      | shrLoan hsp' =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .vLoan rfl hlt hnl (ih hb hτ hsp' ((List.prefix_cons_inj _).mp hpre) hnr)
      | resLoan => exact absurd trivial hnl
      | box | mutBorrow | tuple | variants | adt | ite => simp at hpre
  | box => intro β α τ_p τ_c τ_f hτ; cases hτ
  | mutBorrow => intro β α τ_p τ_c τ_f hτ; cases hτ
  | resBorrow => intro β α τ_p τ_c τ_f hτ; cases hτ
  | tuple => intro β α τ_p τ_c τ_f hτ; cases hτ
  | cons => intro β α τ_p τ_c τ_f hτ; cases hτ
  | variants  => intro β α τ_p τ_c τ_f hτ; cases hτ
  | adt => intro β α τ_p τ_c τ_f hτ; cases hτ
  | vField _ _ hυ =>
      intro β α τ_p τ_c τ_f hτ
      subst hτ
      cases hυ

/-- **ReservedLoan-Right** (focused: a reserved-loan target of dead reservation lifetime, read
    as `mut_loan β τ_f`): a peel, at a node holding no live reservation. -/
theorem Env.descPeelResLoan_m73D {b c : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {F : Env.FoldSite_m73D D Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.DescIHC_m89A b c G D Δ Γ Ω i F P a u Rrest t') (hnr : ¬ N.HoldsLiveRes)
    {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty} (ht : t = .resLoan α τ_p τ_c β τ_f)
    (hd : BC.LftDead (Env.hctx Γ Ω) α) (hpc : BC.Compat D τ_p τ_c) (hcf : BC.Compat D τ_c τ_f)
    (hsub' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn N.toBC (.mutLoan β τ_f))
    (hwp : τ_p.WellFormed D Δ.toBC) (hwc : τ_c.WellFormed D Δ.toBC) :
    G := by
  subst ht
  obtain ⟨-, -, -, hsp, -, -, htw, htv, hle, hse, hns, -⟩ := id hst
  obtain ⟨-, -, -, -, hwf', -, hβc⟩ := BC.Ty.WellFormed.resLoan_iff.mp htw
  obtain ⟨-, hβv, -, -, hfv⟩ := BC.Ty.ValidLifetimes_resLoan.mp htv
  have hα := sizeOf_opt_pos_m73D (α >>= fun x => pure (BC.LftVar.free x))
  refine ihT _ (by simp only [BC.Ty.mutLoan.sizeOf_spec, BC.Ty.resLoan.sizeOf_spec]; omega)
    R R' N π Αn Γw (hst.peel hsub' (fun w hw => .resLoanRight rfl hd hpc hcf hw hwp hwc)
      (BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hwf', hβc⟩)
      (BC.Ty.ValidLifetimes_mutLoan.mpr ⟨hβv, hfv⟩) hle hse (fun hs' => ?_)
      (fun A S h hpre => Value.StructAtD.toResLoan_m73D h rfl hsp hpre hnr))
  obtain ⟨Γe, τe, hw, hd'⟩ := hs'
  cases hw with
  | nil => exact hns ⟨_, _, .nil, hd'⟩
  | mutLoanL he hk => exact hns ⟨Γe, τe, .resLoanF he hk, hd'⟩

/-- **A spine node is not a `⊥` node** (round m89A): the spine path ends at a landing node, and a
    `⊥` node has no spine child. -/
theorem SpineTo_m62D.ne_bot_m89A {N u : Value} {Rrest : PathElems} {π : List HStep_m61D}
    {a : Lifetime} (h : SpineTo_m62D N Rrest π u) (hun : u.LandNode_m62D a) :
    ∀ (o : Option Value) (A : BC.Ty), N ≠ .bot o A := by
  intro o A he
  subst he
  cases h with
  | nil => exact hun.elim

/-- **The site is open on a folded spine out of activated content** (round m89A; the twin of
    `Value.wrapSiteOpen_of_unlanded_m72D` from the two facts its proof uses: no virtual loan
    strictly above stops a folded spine, and an activated reserved loan strictly above puts the
    path in its content). -/
theorem Value.wrapSiteOpen_of_spine_m89A {root : Value} {π R : PathElems} {e : PathElem}
    (hsp : root.FoldedSpineAlong (π ++ e :: R)) (harl : ¬ root.InArlArbContent (π ++ e :: R)) :
    root.NoWrapAlong_m72D (π ++ e :: R) := by
  intro P₁ e₁ P₂ x hP hr hx
  rw [hP] at hsp
  have hs := Value.FoldedSpineAlong.suffix_m68D hsp hr
  cases x with
  | virtualMutLoan =>
      cases e₁ with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp [Value.FoldedSpineAlong] at hs
  | activatedResLoan α τ_p τ_c β τ_f c =>
      cases e₁ with
      | loan => exact harl ⟨P₁, P₂, _, hP, hr, .inr ⟨α, τ_p, τ_c, β, τ_f, c, rfl⟩⟩
      | var | deref | cycle | bot | field | ifThenElse =>
          simp [Value.FoldedSpineAlong] at hs
  | lit | var | tuple | variants | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | resLoan | cyclicResLoan | box | adt | bot | fnPtr
  | ifThenElse => exact hx

/-- **An open site strictly above a subject on a folded spine out of activated content**
    (round m89A; the twin of `Env.wrapSiteOpen_of_unlanded_m72D`). -/
theorem Env.wrapSiteOpen_of_spine_m89A {Ω : Env} {i : Nat} {x : String} {root : Value}
    {π R : PathElems} {e : PathElem} (hget : Ω.bindings[i]? = some (.named x, root))
    (hsp : root.FoldedSpineAlong (π ++ e :: R)) (harl : ¬ root.InArlArbContent (π ++ e :: R)) :
    Env.WrapSiteOpen_m72D Ω i π := by
  have hnw := Value.wrapSiteOpen_of_spine_m89A hsp harl
  exact ⟨x, root, hget, (by
    have h' : root.NoWrapAlong_m72D (π ++ (e :: R)) := hnw
    exact Value.NoWrapAlong_m72D.prefix h'), fun N hr => hnw π e R N rfl hr⟩

/-! ## Round m392B: wrap sites below a wrapper (V1's order)

The fold-site pipeline consumes `¬ InArlArbContent` only to build `Env.WrapSiteOpen_m72D` for its
wrap rows (round m72D's order needs no wrapper above the wrapped node). V1's 7-key does not:
below an activated reserved loan the 7th count still sees the wrapped node. The pipeline's lemmas
are generalized by a guard `κ` (`harl : κ → ¬ InArlArbContent`): at `κ = True` the old pipeline,
at `κ = False` the wrap rows are answered by `Env.WrapGoalA_m392B` (V1's wrap sites). -/

/-- Proof-only (round m392B): **a wrap site for V1's order**: the binding `i` is named and the node
    read at `π` is no wrapper of V1's 7th count (no virtual loan, no `⊥(some _)` node). Nothing is
    asked of the nodes above `π`. -/
def Env.WrapSiteA_m392B (Ω : Env) (i : Nat) (π : PathElems) : Prop :=
  ∃ (x : String) (root : Value), Ω.bindings[i]? = some (.named x, root) ∧
    ∀ N, Read root π N → (∀ α₀ α v τ τs, N ≠ .virtualMutLoan α₀ α v τ τs) ∧
      ∀ w A, N ≠ .bot (some w) A

/-- Proof-only (round m392B): **the EC wrap rows below a wrapper reach the goal** when the guard
    `κ` fails: every located EC wrap at a V1 wrap site gives `G`. Round m493B: the wrap comes with
    its R10.3 data under R10.3 (`Env.StepFF_m490B`). -/
def Env.WrapGoalA_m392B (κ : Prop) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (G : Prop) : Prop :=
  ¬ κ → ∀ (Ω' : Env) (j : Nat) (π : PathElems),
    Env.FoldWrapVAtEC_m72D (fun _ => True) D Δ Γ Ω Ω' j π →
    (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω → Env.StepFF_m490B D Δ Γ Ω Ω') →
    Env.WrapSiteA_m392B Ω j π → G

/-- At `κ = True` the hypothesis is vacuous. -/
theorem Env.WrapGoalA_m392B.ofTrue {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {G : Prop} :
    Env.WrapGoalA_m392B True D Δ Γ Ω G :=
  fun h => (h trivial).elim

/-- A node of a spine path above a landing node, no wrapper when it is the subject itself, is no
    wrapper of V1's 7th count. -/
theorem SpineTo_m62D.notWrapA_m392B {N u : Value} {Rrest : PathElems} {π : List HStep_m61D}
    {a : Lifetime} (h : SpineTo_m62D N Rrest π u) (hun : u.LandNode_m62D a)
    (hself : Rrest = [] → ¬ N.IsWrap_m72D) :
    (∀ α₀ α v τ τs, N ≠ .virtualMutLoan α₀ α v τ τs) ∧ ∀ w A, N ≠ .bot (some w) A := by
  refine ⟨fun α₀ α v τ τs he => ?_, fun w A he => SpineTo_m62D.ne_bot_m89A h hun (some w) A he⟩
  subst he
  cases h with
  | nil => exact hself rfl trivial

/-- **A V1 wrap site at a read node** that is no wrapper of the 7th count. -/
theorem Env.wrapSiteA_of_read_m392B {Ω : Env} {i : Nat} {x : String} {root N : Value}
    {π : PathElems} (hget : Ω.bindings[i]? = some (.named x, root)) (hr : Read root π N)
    (hN : (∀ α₀ α v τ τs, N ≠ .virtualMutLoan α₀ α v τ τs) ∧ ∀ w A, N ≠ .bot (some w) A) :
    Env.WrapSiteA_m392B Ω i π :=
  ⟨x, root, hget, fun N' hr' => by rw [Read.det hr' hr]; exact hN⟩

/-- A path off the folded spine, or in activated content, lands the subject (the first and third
    disjuncts of `Value.LandedAt`): the two facts the descent uses of an unlanded subject. -/
theorem Value.spine_of_unlanded_m89A {Ω : Env} {root : Value} {P : PathElems} {a : Lifetime}
    (h : ¬ root.LandedAt D Ω P a) : root.FoldedSpineAlong P ∧ ¬ root.InArlArbContent P :=
  ⟨by
    by_contra hn
    exact h (.inl hn), fun hc => h (.inr (.inr (.inl hc)))⟩

/-- **RightForget**: at `∅` a peel (the relation `toBC N ≤ τ'` is in `kill ∅ = Γ^Ω`, re-checked by
    MutableLoan-Right); at a live `ρ` the EC wrap of `N` (`Env.descRowWrap_m73D`) at an open site
    (strictly above the subject; at the subject itself unless it is a virtual loan: open case
    `vmlSelf`). -/
theorem Env.descRightForget_m73D {b c : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {F : Env.FoldSite_m73D D Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.DescIHC_m89A b c G D Δ Γ Ω i F P a u Rrest t')
    (hopen : Env.DescHooks_m102D b c G D Δ Γ Ω i F P a u) (hspP : F.root.FoldedSpineAlong P)
    (harl : ¬ F.root.InArlArbContent P) (hun : u.LandNode_m62D a)
    {α : Option Lifetime} {τ' : BC.Ty} (ht : t = .mutLoan α τ')
    (hkill : BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt α) Αn N.toBC τ')
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn true N.toBC) : G := by
  cases α with
  | none => exact Env.descPeelMut_m73D hst ihT ht hkill
  | some ρ =>
      subst ht
      obtain ⟨hpath, hread, hP, hsp, -, hreb, -, htv, -, -, -, -⟩ := id hst
      have hρ : BC.LftLive (Env.hctx Γ Ω) ρ := by
        have hv := (BC.Ty.ValidLifetimes_mutLoan.mp htv).1
        rw [BC.LftVar.monadLift_eq_ofOpt, BC.LftValidV_ofOpt] at hv
        rcases hv with hv | hv
        · cases hv
        · exact hv
      have hreb' : ∀ w' σ', BC.Ty.LoanReplaceB_m82A b F.fld.toBC R' N.toBC w' σ' →
          BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w' (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ') →
          BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (F.ΑD Δ Γ) σ' F.τk := by
        intro w' σ' hr hw
        refine hreb w' σ' hr ?_
        rw [BC.LftVar.monadLift_eq_ofOpt]
        exact hw
      have hreadAll : Read F.root (F.Q₀ ++ .field F.k :: R) N :=
        F.hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem F.hk) rfl hread)
      by_cases hRr : Rrest = []
      · subst hRr
        obtain ⟨rfl, rfl⟩ : N = u ∧ π = [] := by
          cases hsp
          exact ⟨rfl, rfl⟩
        by_cases hv : ∃ (α₀ α : Lifetime) (v : Value) (τ_f : BC.Ty) (τs : List BC.Ty),
            N = .virtualMutLoan α₀ α v τ_f τs
        · exact hopen.vmlSelf R R' [] Αn Γw ρ τ' hst hv hρ hkill hf
        · have hsp' : F.root.FoldedSpineAlong (F.Q₀ ++ .field F.k :: R) := by
            rw [hP] at hspP
            simpa using hspP
          have harl' : ¬ F.root.InArlArbContent (F.Q₀ ++ .field F.k :: R) := by
            rw [hP] at harl
            simpa using harl
          refine hopen.wrap R R' N ρ τ' Αn hpath hread (SpineTo_m62D.ne_bot_m89A .nil hun) hρ
            hkill hf hreb' ⟨F.x, F.root, F.hget,
            Value.wrapSiteOpen_of_spine_m89A (π := F.Q₀) (e := .field F.k) (R := R) hsp' harl',
            fun N' hr' => ?_⟩
          rw [Read.det hr' hreadAll]
          exact fun hw => hv (Value.isWrap_landNode_m73D hun hw)
      · obtain ⟨e, rest, rfl⟩ := List.exists_cons_of_ne_nil hRr
        have hsp' : F.root.FoldedSpineAlong ((F.Q₀ ++ .field F.k :: R) ++ e :: rest) := by
          rw [hP] at hspP
          simpa using hspP
        have harl' : ¬ F.root.InArlArbContent ((F.Q₀ ++ .field F.k :: R) ++ e :: rest) := by
          rw [hP] at harl
          simpa using harl
        exact hopen.wrap R R' N ρ τ' Αn hpath hread (SpineTo_m62D.ne_bot_m89A hsp hun) hρ hkill hf
          hreb' (Env.wrapSiteOpen_of_spine_m89A F.hget hsp' harl')

/-- **The located EC wrap at a descent node of either kind** (round m392B): the step of
    `Env.descRowWrapB_m82A`, without its site condition. Round m493B: with its R10.3 data. -/
theorem Env.descWrapAtB_m392B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {R : PathElems}
    {R' : BC.PathElems} {N : Value} {ρ : Lifetime} {τ' : BC.Ty} {Αn : BC.LftSet}
    (hpath : F.fld.SLPathB_m82A b R R') (hread : Read F.fld R N)
    (hρ : BC.LftLive (Env.hctx Γ Ω) ρ)
    (hkill : BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ)) Αn N.toBC τ')
    (hfN : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn true N.toBC)
    (hreb : ∀ w' σ', BC.Ty.LoanReplaceB_m82A b F.fld.toBC R' N.toBC w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w' (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ') →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (F.ΑD Δ Γ) σ' F.τk) :
    ∃ Ω', Env.FoldWrapVAtEC_m72D (fun _ => True) D Δ Γ Ω Ω' i (F.Q₀ ++ .field F.k :: R) ∧
      (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω → Env.StepFF_m490B D Δ Γ Ω Ω') := by
  have hv : (Value.virtualMutLoan ρ ρ N N.toBC []).toBC =
      .mutLoan (BC.LftVar.ofOpt (some ρ)) N.toBC := by
    simp [Value.toBC, latestFuture]
  obtain ⟨out, hat, hw⟩ := Env.FoldWrapVStepEC_m72D.of_selfTypedW_m493B (Mb := fun _ => True) hs.1
    hs.2.1 F.hcur F.hget F.hQ F.hrK F.hk hpath.loanSpine hread hρ hfN
    (fun T_d' hT' hk'' f' hwP => by
      cases F.hT.unique hT'
      have hrep := hpath.write_toBC hread hwP
      rw [hv] at hrep
      exact (F.upTF_m490B (hreb _ _ hrep (BC.SubtypeTF.selfRecheck_fwv hkill hfN))).toSubtype)
    trivial
  exact ⟨_, hat, fun hff => F.stepFF_m493B hpath hread hw rfl
    (fun hN => by simpa only [Value.FFAR] using hN)
    (fun σ' hrep => by
      rw [hv] at hrep
      exact (hreb _ _ hrep (BC.SubtypeTF.selfRecheck_fwv hkill hfN)).toSubtype) hff⟩

/-- **RightForget, guarded** (round m392B): `Env.descRightForget_m73D` with the subject's path
    out of activated content only under the guard `κ`; when `κ` fails, the EC wrap at a live `ρ`
    is answered by `hGA` (V1's wrap site: the wrapped node is no virtual loan and no `⊥`). -/
theorem Env.descRightForgetK_m392B {b c : Bool} {G : Prop} {κ : Prop} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {F : Env.FoldSite_m73D D Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.DescIHC_m89A b c G D Δ Γ Ω i F P a u Rrest t')
    (hopen : Env.DescHooks_m102D b c G D Δ Γ Ω i F P a u) (hspP : F.root.FoldedSpineAlong P)
    (harl : κ → ¬ F.root.InArlArbContent P) (hGA : Env.WrapGoalA_m392B κ D Δ Γ Ω G)
    (hun : u.LandNode_m62D a)
    {α : Option Lifetime} {τ' : BC.Ty} (ht : t = .mutLoan α τ')
    (hkill : BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt α) Αn N.toBC τ')
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn true N.toBC) : G := by
  by_cases hκ : κ
  · exact Env.descRightForget_m73D hst ihT hopen hspP (harl hκ) hun ht hkill hf
  cases α with
  | none => exact Env.descPeelMut_m73D hst ihT ht hkill
  | some ρ =>
      subst ht
      obtain ⟨hpath, hread, -, hsp, -, hreb, -, htv, -, -, -, -⟩ := id hst
      have hρ : BC.LftLive (Env.hctx Γ Ω) ρ := by
        have hv := (BC.Ty.ValidLifetimes_mutLoan.mp htv).1
        rw [BC.LftVar.monadLift_eq_ofOpt, BC.LftValidV_ofOpt] at hv
        rcases hv with hv | hv
        · cases hv
        · exact hv
      have hreb' : ∀ w' σ', BC.Ty.LoanReplaceB_m82A b F.fld.toBC R' N.toBC w' σ' →
          BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w' (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ') →
          BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (F.ΑD Δ Γ) σ' F.τk := by
        intro w' σ' hr hw
        refine hreb w' σ' hr ?_
        rw [BC.LftVar.monadLift_eq_ofOpt]
        exact hw
      have hreadAll : Read F.root (F.Q₀ ++ .field F.k :: R) N :=
        F.hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem F.hk) rfl hread)
      by_cases hv : Rrest = [] ∧ ∃ (α₀ α : Lifetime) (v : Value) (τ_f : BC.Ty) (τs : List BC.Ty),
          N = .virtualMutLoan α₀ α v τ_f τs
      · obtain ⟨rfl, hv⟩ := hv
        obtain ⟨rfl, rfl⟩ : N = u ∧ π = [] := by
          cases hsp
          exact ⟨rfl, rfl⟩
        exact hopen.vmlSelf R R' [] Αn Γw ρ τ' hst hv hρ hkill hf
      · obtain ⟨Ω', hat, hFF⟩ := Env.descWrapAtB_m392B hs F hpath hread hρ hkill hf hreb'
        refine hGA hκ Ω' i _ hat hFF (Env.wrapSiteA_of_read_m392B F.hget hreadAll
          (hsp.notWrapA_m392B hun fun hR hw => hv ⟨hR, ?_⟩))
        subst hR
        cases hsp
        exact Value.isWrap_landNode_m73D hun hw

/-! ## Descending through loans of the source -/

/-- **A fake mutable loan of dead lifetime** (Subtype-MutableLoan-Dead-Left, or Dead-Right at a
    fake loan, whose forgettability makes the loan dead): the state moves to the loan's content
    with the same target; the walk context is unchanged (killing a dead lifetime). -/
theorem Env.descFakeDead_m73D {b c : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {F : Env.FoldSite_m73D D Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHC_m89A b c G D Δ Γ Ω i F P a u Rrest' t')
    {a₁ : Option Lifetime} {w : Value} {Rrest' : PathElems} (hN : N = .fakeMutLoan a₁ w)
    (hRr : Rrest = .loan :: Rrest') (hsp' : SpineTo_m62D w Rrest' π u)
    (had : BC.LftDead (Env.hctx Γ Ω) a₁)
    (hsubc : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w.toBC t) : G := by
  subst hN
  subst hRr
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns, -⟩ := id hst
  have hse' : Sees_m61D D Γw w.toBC π (some a) := by
    have hse₀ : Sees_m61D D Γw (.mutLoan a₁ w.toBC) π (some a) := by
      simpa only [Value.toBC] using hse
    obtain ⟨Γe, τe, hw, hd⟩ := hse₀
    cases hw with
    | nil => exact absurd ⟨_, _, .nil, hd⟩ hns
    | mutLoanL he hk =>
        cases ofOpt_eq_m61D he
        rw [BC.LftCtx.kill_eq_of_dead (hle.lftDead had)] at hk
        exact ⟨Γe, τe, hk, hd⟩
  exact ihR Rrest' (by simp) t (R ++ [.loan]) (R' ++ [.loan]) w π Αn Γw
    (hst.child (sN := .mutLoan a₁ w.toBC) rfl (.fakeMutLoan .nil) rfl hsp'
      (by simp only [Value.toBC]) hsubc
      (fun w' s' hr hw => by
        cases hr with
        | mutLoan hr' =>
            rw [hr'.nil_inv_m73D]
            exact .mutLoanDeadLeft rfl rfl had hw)
      htw htv hle hse' hns (fun _ _ h => .vLoan rfl (fun h' => by cases h') id h))

/-- **A visible shared loan passed one-sidedly** (Subtype-SharedLoan-Dead-Left or
    -Subsumed: `hre` re-checks the loan from its content at the same target and index): the state
    moves to the content; shared-loan layers do not touch the walk context. -/
theorem Env.descShrDown_m73D {b c : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {F : Env.FoldSite_m73D D Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHC_m89A b c G D Δ Γ Ω i F P a u Rrest' t')
    {ℓ : LoanId} {a₁ : Option Lifetime} {w : Value} {Rrest' : PathElems}
    (hN : N = .shrLoan true ℓ a₁ w) (hRr : Rrest = .loan :: Rrest')
    (hsp' : SpineTo_m62D w Rrest' π u)
    (hsubc : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w.toBC t)
    (hre : ∀ w', BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w' t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (.shrLoan a₁ w') t) :
    G := by
  subst hN
  subst hRr
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns, -⟩ := id hst
  have hse' : Sees_m61D D Γw w.toBC π (some a) := by
    have hse₀ : Sees_m61D D Γw (.shrLoan a₁ w.toBC) π (some a) := by
      simpa only [Value.toBC] using hse
    obtain ⟨Γe, τe, hw, hd⟩ := hse₀
    cases hw with
    | nil => exact absurd ⟨_, _, .nil, hd⟩ hns
    | shrLoanL hk => exact ⟨Γe, τe, hk, hd⟩
  exact ihR Rrest' (by simp) t (R ++ [.loan]) (R' ++ [.loan]) w π Αn Γw
    (hst.child (sN := .shrLoan a₁ w.toBC) rfl (.shrLoanVis .nil) rfl hsp'
      (by simp only [Value.toBC]) hsubc
      (fun w' s' hr hw => by
        cases hr with
        | shrLoan hr' =>
            rw [hr'.nil_inv_m73D]
            exact hre w' hw)
      htw htv hle hse' hns (fun _ _ h => .vLoan rfl (fun h' => by cases h') id h))

/-! ## Dead-Right at a descent node -/

/-- The content of a shared-loan type is compatible with what the loan is compatible with. -/
theorem compat_shrLoan_left_m73D {α : Option Lifetime} {τ τ' : BC.Ty}
    (h : BC.Compat D (.shrLoan α τ) τ') : BC.Compat D τ τ' :=
  BC.Compat.trans (BC.Compat.symm (BC.Compat.shrLoan rfl (BC.Compat.reflOld rfl))) h

/-- **Subtype-MutableBorrow-Dead-Right at a descent node**: at a mutable borrow, DEAD-RIGHT-F
    (`Env.descRowDR_m73D`); at a fake loan, its forgettability makes the loan dead and the relation
    moves to the content (Dead-Left above, Dead-Right below); at the landing node the
    forgettability would kill the subject's lifetime; boxes, tuples and constructed ADTs have the
    wrong shape; at a visible shared loan, its forgettability makes it dead or subsumed and the
    relation moves to the content (the content's forgettability retargeted to the index,
    `Forgettable.retargetOr`); conditionals are the open case `drOther`. -/
theorem Env.descDeadRight_m73D {b c : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {F : Env.FoldSite_m73D D Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (hs : Env.RealState_m68D D Δ Γ Ω) (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHC_m89A b c G D Δ Γ Ω i F P a u Rrest' t')
    (hopen : Env.DescHooks_m102D b c G D Δ Γ Ω i F P a u)
    (hstep : SpineStep_m73D N Rrest π u) (hnr : ¬ N.HoldsLiveRes) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    {β : Option Lifetime} {τ_p τ_c : BC.Ty} (ht : t = .mutBorrow β τ_p τ_c)
    (hd : BC.LftDead (Env.hctx Γ Ω) β)
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC)
    (hpc : BC.Compat D τ_p τ_c) (hc : BC.Compat D N.toBC (.mutBorrow β τ_p τ_c)) :
    G := by
  subst ht
  obtain ⟨hpath, hread, -, -, -, hreb, htw, htv, hle, -, hns, -⟩ := id hst
  have hD : D.WellFormed := hs.1.declsWf
  have hNwf : N.toBC.WellFormed D Δ.toBC :=
    (hpath.read_toBC hread).wellFormed (Env.field_toBC_wf_m69D hs.1 F.hget F.hQ F.hrK F.hk)
  cases hstep with
  | nil =>
      rcases hend (fun h => hnr h.holds) with hdead | ⟨b, X, hu, hab⟩
      · exact (hns ⟨Γw, _, .nil, hle.lftDead hdead⟩).elim
      · rw [hu] at hf hNwf
        have hh := hf.forgetHead hD hNwf
        simp only [BC.ForgetHead, BC.LftVar.toFree?_ofOpt] at hh
        obtain ⟨hdb | hdb, -⟩ := hh
        · cases hdb
        · exact (hns ⟨Γw, _, .nil, hle.lftDead (BC.LftDead.leDead hdb hab)⟩).elim
  | mutBorrow hsp' =>
      simp only [Value.toBC] at hf hc hreb
      exact hopen.dr R R' _ _ _ _ _ _ _ _ _ Αn hpath hread hd htw htv hf hc
        (fun σ' hr => hreb _ σ' hr (.refl rfl))
  | fakeMutLoan hsp' =>
      simp only [Value.toBC] at hc
      have hh := hf.forgetHead hD hNwf
      simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hh
      obtain ⟨hda | hda, hfw, -⟩ := hh
      · cases hda
      · exact Env.descFakeDead_m73D hst ihR rfl rfl hsp' hda
          (.mutBorrowDeadRight rfl hd hfw hpc (BC.Compat.mutLoan_left hc))
  | @shrLoanVis ℓ a₁ w _ R₁ _ hsp' =>
      simp only [Value.toBC] at hc
      have hh := hf.forgetHead hD hNwf
      simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hh
      obtain ⟨hside, hfw, -⟩ := hh
      have hside' : BC.LftDead (Env.hctx Γ Ω) a₁ ∨ ∃ γ ∈ Αn, BC.LftLe (Env.hctx Γ Ω) a₁ γ := by
        rcases hside with h | h | h
        · cases h
        · exact .inl h
        · exact .inr h
      have hfw' := hfw.retargetOr
        (.inr (BC.LftSet.retarget_insert_side hside' (Finset.Subset.refl _)))
      exact Env.descShrDown_m73D hst ihR rfl rfl hsp'
        (.mutBorrowDeadRight rfl hd hfw' hpc (compat_shrLoan_left_m73D hc))
        (fun w' hw => by
          rcases hside' with hdd | ⟨γ, hγ, hle'⟩
          · exact .shrLoanDeadLeft rfl rfl hdd hw
          · exact .shrLoanSubsumed rfl rfl hγ hle' hw)
  | ite hsp' =>
      exact hopen.drOther _ _ _ _ _ _ _ _ hst ⟨_, _, _, _, _, rfl⟩ hnr hf hc
        (.inl ⟨β, τ_p, τ_c, rfl, hd⟩)
  | box _ | tuple _ _ | cons _ _ | variants _ _ =>
      have hsh := hc.toShape
      simp [Value.toBC, BC.Ty.shape] at hsh

/-- **Subtype-SharedBorrow-Dead-Right at a descent node**: as `Env.descDeadRight_m73D`; no
    mutable borrow has a shared-borrow shape. -/
theorem Env.descShrDeadRight_m73D {b c : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {F : Env.FoldSite_m73D D Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (hs : Env.RealState_m68D D Δ Γ Ω) (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHC_m89A b c G D Δ Γ Ω i F P a u Rrest' t')
    (hopen : Env.DescHooks_m102D b c G D Δ Γ Ω i F P a u)
    (hstep : SpineStep_m73D N Rrest π u) (hnr : ¬ N.HoldsLiveRes) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    {β : Option Lifetime} {τ : BC.Ty} (ht : t = .shrBorrow β τ)
    (hd : BC.LftDead (Env.hctx Γ Ω) β)
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC)
    (hc : BC.Compat D N.toBC (.shrBorrow β τ)) : G := by
  subst ht
  obtain ⟨hpath, hread, -, -, -, -, -, -, hle, -, hns, -⟩ := id hst
  have hD : D.WellFormed := hs.1.declsWf
  have hNwf : N.toBC.WellFormed D Δ.toBC :=
    (hpath.read_toBC hread).wellFormed (Env.field_toBC_wf_m69D hs.1 F.hget F.hQ F.hrK F.hk)
  cases hstep with
  | nil =>
      rcases hend (fun h => hnr h.holds) with hdead | ⟨b, X, hu, hab⟩
      · exact (hns ⟨Γw, _, .nil, hle.lftDead hdead⟩).elim
      · rw [hu] at hf hNwf
        have hh := hf.forgetHead hD hNwf
        simp only [BC.ForgetHead, BC.LftVar.toFree?_ofOpt] at hh
        obtain ⟨hdb | hdb, -⟩ := hh
        · cases hdb
        · exact (hns ⟨Γw, _, .nil, hle.lftDead (BC.LftDead.leDead hdb hab)⟩).elim
  | fakeMutLoan hsp' =>
      simp only [Value.toBC] at hc
      have hh := hf.forgetHead hD hNwf
      simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hh
      obtain ⟨hda | hda, hfw, -⟩ := hh
      · cases hda
      · exact Env.descFakeDead_m73D hst ihR rfl rfl hsp' hda
          (.shrBorrowDeadRight rfl hd hfw (BC.Compat.mutLoan_left hc))
  | @shrLoanVis ℓ a₁ w _ R₁ _ hsp' =>
      simp only [Value.toBC] at hc
      have hh := hf.forgetHead hD hNwf
      simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hh
      obtain ⟨hside, hfw, -⟩ := hh
      have hside' : BC.LftDead (Env.hctx Γ Ω) a₁ ∨ ∃ γ ∈ Αn, BC.LftLe (Env.hctx Γ Ω) a₁ γ := by
        rcases hside with h | h | h
        · cases h
        · exact .inl h
        · exact .inr h
      have hfw' := hfw.retargetOr
        (.inr (BC.LftSet.retarget_insert_side hside' (Finset.Subset.refl _)))
      exact Env.descShrDown_m73D hst ihR rfl rfl hsp'
        (.shrBorrowDeadRight rfl hd hfw' (compat_shrLoan_left_m73D hc))
        (fun w' hw => by
          rcases hside' with hdd | ⟨γ, hγ, hle'⟩
          · exact .shrLoanDeadLeft rfl rfl hdd hw
          · exact .shrLoanSubsumed rfl rfl hγ hle' hw)
  | ite hsp' =>
      exact hopen.drOther _ _ _ _ _ _ _ _ hst ⟨_, _, _, _, _, rfl⟩ hnr hf hc
        (.inr ⟨β, τ, rfl, hd⟩)
  | box _ | mutBorrow _ | tuple _ _ | cons _ _ | variants _ _ =>
      have hsh := hc.toShape
      simp [Value.toBC, BC.Ty.shape] at hsh

/-! ## The congruences: the state moves to the child on the subject's path -/

/-- **Subtype-Box.** -/
theorem Env.descBox_m73D {b c : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {F : Env.FoldSite_m73D D Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHC_m89A b c G D Δ Γ Ω i F P a u Rrest' t')
    (hstep : SpineStep_m73D N Rrest π u) (hnr : ¬ N.HoldsLiveRes) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    {τ τ' : BC.Ty} (hN : N.toBC = .box τ) (ht : t = .box τ')
    (hsub' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn τ τ') : G := by
  subst ht
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns, -⟩ := id hst
  cases hstep with
  | nil =>
      exact (descEndNe_m73D hle hns (hend (fun h => hnr h.holds)) hN (fun b X h => by cases h)).elim
  | @box w _ R₁ π₁ hsp' =>
      simp only [Value.toBC, BC.Ty.box.injEq] at hN
      subst hN
      have hse' : Sees_m61D D Γw w.toBC π₁ (some a) := by
        have hse₀ : Sees_m61D D Γw (.box w.toBC) (.deref :: π₁) (some a) := by
          simpa only [Value.toBC] using hse
        obtain ⟨Γe, τe, hw, hd⟩ := hse₀
        cases hw with
        | box hk => exact ⟨Γe, τe, hk, hd⟩
      exact ihR R₁ (by simp) τ' (R ++ [.deref]) (R' ++ [.deref]) w π₁ Αn Γw
        (hst.child (sN := .box w.toBC) rfl (.box .nil) rfl hsp' (by simp only [Value.toBC]) hsub'
          (fun w' s' hr hw => by
            cases hr with
            | box hr' =>
                rw [hr'.nil_inv_m73D]
                exact .box rfl rfl hw)
          (BC.Ty.WellFormed.box_iff.mp htw) (BC.Ty.ValidLifetimes_box.mp htv) hle hse'
          (fun ⟨Γe, τe, hw, hd⟩ => hns ⟨Γe, τe, .box hw, hd⟩) (fun _ _ h => .box h))
  | _ => simp [Value.toBC, ite_eq_iff] at hN

/-- **Subtype-MutableBorrow** (the content at the filtered index). -/
theorem Env.descMutBorrow_m73D {b c : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {F : Env.FoldSite_m73D D Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHC_m89A b c G D Δ Γ Ω i F P a u Rrest' t')
    (hstep : SpineStep_m73D N Rrest π u) (hnr : ¬ N.HoldsLiveRes) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : BC.Ty} (hN : N.toBC = .mutBorrow α τ_p τ_c)
    (ht : t = .mutBorrow β τ'_p τ'_c) (hge : BC.LftGe (Env.hctx Γ Ω) α β)
    (hp : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ τ'_p τ_p)
    (hc : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn) τ_c τ'_c)
    (hwf : τ'_p.WellFormed D Δ.toBC) : G := by
  subst ht
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns, -⟩ := id hst
  cases hstep with
  | nil =>
      exact (descEndNe_m73D hle hns (hend (fun h => hnr h.holds)) hN (fun b X h => by cases h)).elim
  | @mutBorrow ℓ α₀ α' τp0 τp' w _ R₁ π₁ hsp' =>
      simp only [Value.toBC, BC.Ty.mutBorrow.injEq, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.ofOpt_inj] at hN
      obtain ⟨rfl, rfl, rfl⟩ := hN
      have hse' : Sees_m61D D Γw w.toBC π₁ (some a) := by
        have hse₀ : Sees_m61D D Γw (.mutBorrow α' τp' w.toBC) (.deref :: π₁) (some a) := by
          simpa only [Value.toBC] using hse
        obtain ⟨Γe, τe, hw, hd⟩ := hse₀
        cases hw with
        | mutBorrow hk => exact ⟨Γe, τe, hk, hd⟩
      exact ihR R₁ (by simp) τ'_c (R ++ [.deref]) (R' ++ [.deref]) w π₁ _ Γw
        (hst.child (sN := .mutBorrow α' τp' w.toBC) rfl (.mutBorrow .nil) rfl hsp'
          (by simp only [Value.toBC]) hc
          (fun w' s' hr hw => by
            cases hr with
            | mutBorrow hr' =>
                rw [hr'.nil_inv_m73D]
                exact .mutBorrow rfl rfl hge hp hw hwf)
          (BC.Ty.WellFormed.mutBorrow_iff.mp htw).2.2.1 (BC.Ty.ValidLifetimes_mutBorrow.mp htv).2.2
          hle hse' (fun ⟨Γe, τe, hw, hd⟩ => hns ⟨Γe, τe, .mutBorrow hw, hd⟩)
          (fun _ _ h => .mutBorrow h))
  | _ => simp [Value.toBC, ite_eq_iff] at hN

/-- **Subtype-Tuple.** -/
theorem Env.descTuple_m73D {b c : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {F : Env.FoldSite_m73D D Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHC_m89A b c G D Δ Γ Ω i F P a u Rrest' t')
    (hstep : SpineStep_m73D N Rrest π u) (hnr : ¬ N.HoldsLiveRes) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    {τs τs' : List BC.Ty} (hN : N.toBC = .tuple τs) (ht : t = .tuple τs')
    (hlen : τs.length = τs'.length)
    (hall : ∀ j (hj : j < τs.length), BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn τs[j] τs'[j]) :
    G := by
  subst ht
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns, -⟩ := id hst
  cases hstep with
  | nil =>
      exact (descEndNe_m73D hle hns (hend (fun h => hnr h.holds)) hN (fun b X h => by cases h)).elim
  | @tuple ws j w _ R₁ π₁ hget hsp' =>
      simp only [Value.toBC, BC.Ty.tuple.injEq] at hN
      subst hN
      obtain ⟨hj, hwj⟩ := List.getElem?_eq_some_iff.mp hget
      have hjm : j < (ws.map Value.toBC).length := by simpa using hj
      have hj' : j < τs'.length := hlen ▸ hjm
      have hg' : (ws.map Value.toBC)[j]? = some w.toBC := by simp [hget]
      have hsubj : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w.toBC τs'[j] := by
        have h := hall j hjm
        simp only [List.getElem_map, hwj] at h
        exact h
      have hse' : Sees_m61D D Γw w.toBC π₁ (some a) := by
        have hse₀ : Sees_m61D D Γw (.tuple (ws.map Value.toBC)) (.field 0 [] j :: π₁) (some a) := by
          simpa only [Value.toBC] using hse
        obtain ⟨Γe, τe, hw, hd⟩ := hse₀
        cases hw with
        | tuple hk hk' =>
            rw [hg'] at hk
            cases hk
            exact ⟨Γe, τe, hk', hd⟩
      exact ihR R₁ (by simp) τs'[j] (R ++ [.field j]) (R' ++ [.field j]) w π₁ Αn Γw
        (hst.child (sN := .tuple (ws.map Value.toBC)) (by simp [Value.childAt, hget])
          (.tuple hget .nil) rfl hsp' (by simp only [Value.toBC]) hsubj
          (fun w' s' hr hw => by
            cases hr with
            | @tuple _ _ σ₁ σ₁' _ _ _ hg hr' =>
                rw [hg'] at hg
                cases hg
                rw [hr'.nil_inv_m73D]
                refine .tuple rfl rfl (by simpa using hlen) fun k hk => ?_
                have hk' : k < (ws.map Value.toBC).length := by simpa using hk
                by_cases hkj : k = j
                · subst hkj
                  simp only [List.getElem_set_self]
                  exact hw
                · simp only [List.getElem_set_ne (Ne.symm hkj)]
                  exact hall k hk')
          (BC.Ty.WellFormed.tuple_iff.mp htw _ (List.getElem_mem hj'))
          (BC.Ty.ValidLifetimes_tuple.mp htv _ (List.getElem_mem hj')) hle hse'
          (fun ⟨Γe, τe, hw, hd⟩ => hns ⟨Γe, τe, .tuple (List.getElem?_eq_getElem hj') hw, hd⟩)
          (fun _ _ h => .tuple hget (List.getElem?_eq_getElem hj') h))
  | _ => simp [Value.toBC, ite_eq_iff] at hN

/-- **Subtype-Cons** (a constructed ADT, field-wise). -/
theorem Env.descCons_m73D {b c : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {F : Env.FoldSite_m73D D Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHC_m89A b c G D Δ Γ Ω i F P a u Rrest' t')
    (hstep : SpineStep_m73D N Rrest π u) (hnr : ¬ N.HoldsLiveRes) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    {T : String} {n : Nat} {τs τs' υs υs' : List BC.Ty} (hN : N.toBC = .cons T n τs υs)
    (ht : t = .cons T n τs' υs') (hlenτ : τs.length = τs'.length)
    (hcomp : ∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j])
    (hlenυ : υs.length = υs'.length)
    (hall : ∀ k (hk : k < υs.length), BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn υs[k] υs'[k])
    (hwf : ∀ j (hj : j < τs'.length), BC.Ty.WellFormed D Δ.toBC τs'[j]) :
    G := by
  subst ht
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns, -⟩ := id hst
  cases hstep with
  | nil =>
      exact (descEndNe_m73D hle hns (hend (fun h => hnr h.holds)) hN (fun b X h => by cases h)).elim
  | @cons T₁ n₁ h₁ τs₁ vs₁ ηs₁ φ₁ k w _ R₁ π₁ hget hsp' =>
      simp only [Value.toBC, BC.Ty.cons.injEq] at hN
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hN
      obtain ⟨hk, hwk⟩ := List.getElem?_eq_some_iff.mp hget
      have hkm : k < (vs₁.map Value.toBC).length := by simpa using hk
      have hk' : k < υs'.length := hlenυ ▸ hkm
      have hg' : (vs₁.map Value.toBC)[k]? = some w.toBC := by simp [hget]
      have hsubk : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w.toBC υs'[k] := by
        have h := hall k hkm
        simp only [List.getElem_map, hwk] at h
        exact h
      have hse' : Sees_m61D D Γw w.toBC π₁ (some a) := by
        have hse₀ : Sees_m61D D Γw (.cons T₁ n₁ τs₁ (vs₁.map Value.toBC)) (.field n₁ [] k :: π₁)
            (some a) := by
          simpa only [Value.toBC] using hse
        obtain ⟨Γe, τe, hw, hd⟩ := hse₀
        cases hw with
        | cons hk₁ hk₂ =>
            rw [hg'] at hk₁
            cases hk₁
            exact ⟨Γe, τe, hk₂, hd⟩
      exact ihR R₁ (by simp) υs'[k] (R ++ [.field k]) (R' ++ [.field k]) w π₁ Αn Γw
        (hst.child (sN := .cons T₁ n₁ τs₁ (vs₁.map Value.toBC)) (by simp [Value.childAt, hget])
          (.adt hget .nil) rfl hsp' (by simp only [Value.toBC]) hsubk
          (fun w' s' hr hw => by
            cases hr with
            | @cons _ _ _ _ _ σ₁ σ₁' _ _ _ hg hr' =>
                rw [hg'] at hg
                cases hg
                rw [hr'.nil_inv_m73D]
                refine .cons rfl rfl hlenτ hcomp (by simpa using hlenυ) (fun j hj => ?_) hwf
                have hj' : j < (vs₁.map Value.toBC).length := by simpa using hj
                by_cases hjk : j = k
                · subst hjk
                  simp only [List.getElem_set_self]
                  exact hw
                · simp only [List.getElem_set_ne (Ne.symm hjk)]
                  exact hall j hj')
          ((BC.Ty.WellFormed.cons_iff.mp htw).2.2 _ (List.getElem_mem hk'))
          (BC.Ty.ValidLifetimes_cons.mp htv _ (List.getElem_mem hk')) hle hse'
          (fun ⟨Γe, τe, hw, hd⟩ => hns ⟨Γe, τe, .cons (List.getElem?_eq_getElem hk') hw, hd⟩)
          (fun _ _ h => .cons hget (List.getElem?_eq_getElem hk') h))
  | _ => simp [Value.toBC, ite_eq_iff] at hN

/-- **Subtype-MutableLoan** (at a fake loan: the content, the walk context killing the target's
    lifetime; at the landing node the target reflects the subject: impossible). -/
theorem Env.descMutLoan_m73D {b c : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {F : Env.FoldSite_m73D D Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHC_m89A b c G D Δ Γ Ω i F P a u Rrest' t')
    (hstep : SpineStep_m73D N Rrest π u) (hnr : ¬ N.HoldsLiveRes) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    {α β : Option Lifetime} {τ τ' : BC.Ty} (hN : N.toBC = .mutLoan α τ)
    (ht : t = .mutLoan β τ') (hle' : BC.LftLe (Env.hctx Γ Ω) α β)
    (hsub' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn τ τ') : G := by
  subst ht
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns, -⟩ := id hst
  cases hstep with
  | nil =>
      rcases hend (fun h => hnr h.holds) with hdead | ⟨b, X, hu, hab⟩
      · exact (hns ⟨Γw, _, .nil, hle.lftDead hdead⟩).elim
      · rw [hu] at hN
        simp only [BC.Ty.mutLoan.injEq, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_inj] at hN
        obtain ⟨rfl, -⟩ := hN
        exact (hns ⟨_, _, .mutLoanL (BC.LftVar.monadLift_eq_ofOpt β) .nil,
          BC.LftDead.of_le_kill (BC.LftLe.kill_mono β (hle.lftLe (BC.LftLe.trans hab hle')))⟩).elim
  | @fakeMutLoan a₁ w _ R₁ π hsp' =>
      simp only [Value.toBC, BC.Ty.mutLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.ofOpt_inj] at hN
      obtain ⟨rfl, rfl⟩ := hN
      have hse' : Sees_m61D D (Γw.killOpt β) w.toBC π (some a) := by
        have hse₀ : Sees_m61D D Γw (.mutLoan a₁ w.toBC) π (some a) := by
          simpa only [Value.toBC] using hse
        obtain ⟨Γe, τe, hw, hd⟩ := hse₀
        cases hw with
        | nil => exact absurd ⟨_, _, .nil, hd⟩ hns
        | mutLoanL he hk =>
            cases ofOpt_eq_m61D he
            exact Sees_m61D.mono ⟨Γe, τe, hk, hd⟩ (BC.Ctx.Le.kill_le (hle.lftLe hle'))
      exact ihR R₁ (by simp) τ' (R ++ [.loan]) (R' ++ [.loan]) w π Αn (Γw.killOpt β)
        (hst.child (sN := .mutLoan a₁ w.toBC) rfl (.fakeMutLoan .nil) rfl hsp'
          (by simp only [Value.toBC]) hsub'
          (fun w' s' hr hw => by
            cases hr with
            | mutLoan hr' =>
                rw [hr'.nil_inv_m73D]
                exact .mutLoan rfl rfl hle' hw)
          (BC.Ty.WellFormed.mutLoan_iff.mp htw).1 (BC.Ty.ValidLifetimes_mutLoan.mp htv).2
          (hle.trans (BC.Ctx.Le.kill_self Γw β)) hse'
          (fun ⟨Γe, τe, hw, hd⟩ =>
            hns ⟨Γe, τe, .mutLoanL (BC.LftVar.monadLift_eq_ofOpt β) hw, hd⟩)
          (fun _ _ h => .tyMutLoan rfl (.vLoan rfl (fun h' => by cases h') id h)))
  | _ => simp [Value.toBC, ite_eq_iff] at hN

/-- **Subtype-MutableLoan-Dead-Left** (at a fake loan: the content; at the landing node the
    subject's lifetime would be dead: impossible). -/
theorem Env.descMutLoanDeadLeft_m73D {b c : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {F : Env.FoldSite_m73D D Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHC_m89A b c G D Δ Γ Ω i F P a u Rrest' t')
    (hstep : SpineStep_m73D N Rrest π u) (hnr : ¬ N.HoldsLiveRes) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    {α : Option Lifetime} {τ : BC.Ty} (hN : N.toBC = .mutLoan α τ)
    (hd : BC.LftDead (Env.hctx Γ Ω) α)
    (hsub' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn τ t) : G := by
  obtain ⟨-, -, -, -, -, -, -, -, hle, -, hns, -⟩ := id hst
  cases hstep with
  | nil =>
      rcases hend (fun h => hnr h.holds) with hdead | ⟨b, X, hu, hab⟩
      · exact (hns ⟨Γw, _, .nil, hle.lftDead hdead⟩).elim
      · rw [hu] at hN
        simp only [BC.Ty.mutLoan.injEq, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_inj] at hN
        obtain ⟨rfl, -⟩ := hN
        exact (hns ⟨Γw, _, .nil, hle.lftDead (BC.LftDead.leDead hd hab)⟩).elim
  | @fakeMutLoan a₁ w _ R₁ π₁ hsp' =>
      simp only [Value.toBC, BC.Ty.mutLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.ofOpt_inj] at hN
      obtain ⟨rfl, rfl⟩ := hN
      exact Env.descFakeDead_m73D hst ihR rfl rfl hsp' hd hsub'
  | _ => simp [Value.toBC, ite_eq_iff] at hN

/-- **Subtype-SharedLoan** (at a visible shared loan: the content at the grown index). -/
theorem Env.descShrLoan_m73D {b c : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {F : Env.FoldSite_m73D D Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHC_m89A b c G D Δ Γ Ω i F P a u Rrest' t')
    (hstep : SpineStep_m73D N Rrest π u) (hnr : ¬ N.HoldsLiveRes) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    {α β : Option Lifetime} {τ τ' : BC.Ty} (hN : N.toBC = .shrLoan α τ)
    (ht : t = .shrLoan β τ') (hle' : BC.LftLe (Env.hctx Γ Ω) α β)
    (hsub' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (insert β Αn) τ τ') :
    G := by
  subst ht
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns, -⟩ := id hst
  cases hstep with
  | nil =>
      exact (descEndNe_m73D hle hns (hend (fun h => hnr h.holds)) hN (fun b X h => by cases h)).elim
  | @shrLoanVis ℓ a₁ w _ R₁ π hsp' =>
      simp only [Value.toBC, BC.Ty.shrLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.ofOpt_inj] at hN
      obtain ⟨rfl, rfl⟩ := hN
      have hse' : Sees_m61D D Γw w.toBC π (some a) := by
        have hse₀ : Sees_m61D D Γw (.shrLoan a₁ w.toBC) π (some a) := by
          simpa only [Value.toBC] using hse
        obtain ⟨Γe, τe, hw, hd⟩ := hse₀
        cases hw with
        | nil => exact absurd ⟨_, _, .nil, hd⟩ hns
        | shrLoanL hk => exact ⟨Γe, τe, hk, hd⟩
      exact ihR R₁ (by simp) τ' (R ++ [.loan]) (R' ++ [.loan]) w π _ Γw
        (hst.child (sN := .shrLoan a₁ w.toBC) rfl (.shrLoanVis .nil) rfl hsp'
          (by simp only [Value.toBC]) hsub'
          (fun w' s' hr hw => by
            cases hr with
            | shrLoan hr' =>
                rw [hr'.nil_inv_m73D]
                exact .shrLoan rfl rfl hle' hw)
          (BC.Ty.WellFormed.shrLoan_iff.mp htw).1 (BC.Ty.ValidLifetimes_shrLoan.mp htv).2 hle hse'
          (fun ⟨Γe, τe, hw, hd⟩ => hns ⟨Γe, τe, .shrLoanL hw, hd⟩)
          (fun _ _ h => .tyShrLoan rfl (.vLoan rfl (fun h' => by cases h') id h)))
  | _ => simp [Value.toBC, ite_eq_iff] at hN

/-- **Subtype-SharedLoan-Dead-Left** (at a visible shared loan: the content). -/
theorem Env.descShrLoanDeadLeft_m73D {b c : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {F : Env.FoldSite_m73D D Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHC_m89A b c G D Δ Γ Ω i F P a u Rrest' t')
    (hstep : SpineStep_m73D N Rrest π u) (hnr : ¬ N.HoldsLiveRes) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    {α : Option Lifetime} {τ : BC.Ty} (hN : N.toBC = .shrLoan α τ)
    (hd : BC.LftDead (Env.hctx Γ Ω) α)
    (hsub' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn τ t) : G := by
  obtain ⟨-, -, -, -, -, -, -, -, hle, -, hns, -⟩ := id hst
  cases hstep with
  | nil =>
      exact (descEndNe_m73D hle hns (hend (fun h => hnr h.holds)) hN (fun b X h => by cases h)).elim
  | @shrLoanVis ℓ a₁ w _ R₁ π₁ hsp' =>
      simp only [Value.toBC, BC.Ty.shrLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.ofOpt_inj] at hN
      obtain ⟨rfl, rfl⟩ := hN
      exact Env.descShrDown_m73D hst ihR rfl rfl hsp' hsub'
        (fun w' hw => .shrLoanDeadLeft rfl rfl hd hw)
  | _ => simp [Value.toBC, ite_eq_iff] at hN

/-- **Subtype-SharedLoan-Subsumed** (at a visible shared loan: the content). -/
theorem Env.descShrLoanSubsumed_m73D {b c : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {F : Env.FoldSite_m73D D Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHC_m89A b c G D Δ Γ Ω i F P a u Rrest' t')
    (hstep : SpineStep_m73D N Rrest π u) (hnr : ¬ N.HoldsLiveRes) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    {α β : Option Lifetime} {τ : BC.Ty} (hN : N.toBC = .shrLoan α τ) (hmem : β ∈ Αn)
    (hle' : BC.LftLe (Env.hctx Γ Ω) α β)
    (hsub' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn τ t) : G := by
  obtain ⟨-, -, -, -, -, -, -, -, hle, -, hns, -⟩ := id hst
  cases hstep with
  | nil =>
      exact (descEndNe_m73D hle hns (hend (fun h => hnr h.holds)) hN (fun b X h => by cases h)).elim
  | @shrLoanVis ℓ a₁ w _ R₁ π₁ hsp' =>
      simp only [Value.toBC, BC.Ty.shrLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.ofOpt_inj] at hN
      obtain ⟨rfl, rfl⟩ := hN
      exact Env.descShrDown_m73D hst ihR rfl rfl hsp' hsub'
        (fun w' hw => .shrLoanSubsumed rfl rfl hmem hle' hw)
  | _ => simp [Value.toBC, ite_eq_iff] at hN

/-- **Subtype-IfThenElse** (the branch the value holds). -/
theorem Env.descIte_m73D {b c : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {F : Env.FoldSite_m73D D Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHC_m89A b c G D Δ Γ Ω i F P a u Rrest' t')
    (hstep : SpineStep_m73D N Rrest π u) (hnr : ¬ N.HoldsLiveRes) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    {s : SymbolicId} {τ₀ τ₁ τ'₀ τ'₁ : BC.Ty} (hN : N.toBC = .ifThenElse s τ₀ τ₁)
    (ht : t = .ifThenElse s τ'₀ τ'₁)
    (h₀ : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn τ₀ τ'₀)
    (h₁ : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn τ₁ τ'₁) : G := by
  subst ht
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns, -⟩ := id hst
  cases hstep with
  | nil =>
      exact (descEndNe_m73D hle hns (hend (fun h => hnr h.holds)) hN (fun b X h => by cases h)).elim
  | @ite s' b w τi τo _ R₁ π₁ hsp' =>
      cases b with
      | true =>
          simp only [Value.toBC, ↓reduceIte, BC.Ty.ifThenElse.injEq] at hN
          obtain ⟨rfl, rfl, rfl⟩ := hN
          have hse' : Sees_m61D D Γw w.toBC π₁ (some a) := by
            have hse₀ : Sees_m61D D Γw (.ifThenElse s' w.toBC τo) (.branch true :: π₁)
                (some a) := by
              simpa only [Value.toBC, ↓reduceIte] using hse
            obtain ⟨Γe, τe, hw, hd⟩ := hse₀
            cases hw with
            | ite hk => exact ⟨Γe, τe, by simpa using hk, hd⟩
          exact ihR R₁ (by simp) τ'₀ (R ++ [.ifThenElse]) (R' ++ [.field 0]) w π₁ Αn Γw
            (hst.child (sN := .ifThenElse s' w.toBC τo) rfl (.iteT .nil) rfl hsp'
              (by simp only [Value.toBC, ↓reduceIte]) h₀
              (fun w' s'' hr hw => by
                cases hr with
                | ite0 hr' =>
                    rw [hr'.nil_inv_m73D]
                    exact .ifThenElse rfl rfl hw h₁)
              (BC.Ty.WellFormed.ifThenElse_iff.mp htw).2.1
              (BC.Ty.ValidLifetimes_ifThenElse.mp htv).1 hle hse'
              (fun ⟨Γe, τe, hw, hd⟩ => hns ⟨Γe, τe, .ite (by simpa using hw), hd⟩)
              (fun _ _ h => .ite (by simpa using h)))
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Ty.ifThenElse.injEq] at hN
          obtain ⟨rfl, rfl, rfl⟩ := hN
          have hse' : Sees_m61D D Γw w.toBC π₁ (some a) := by
            have hse₀ : Sees_m61D D Γw (.ifThenElse s' τo w.toBC) (.branch false :: π₁)
                (some a) := by
              simpa only [Value.toBC, Bool.false_eq_true, ↓reduceIte] using hse
            obtain ⟨Γe, τe, hw, hd⟩ := hse₀
            cases hw with
            | ite hk => exact ⟨Γe, τe, by simpa using hk, hd⟩
          exact ihR R₁ (by simp) τ'₁ (R ++ [.ifThenElse]) (R' ++ [.field 1]) w π₁ Αn Γw
            (hst.child (sN := .ifThenElse s' τo w.toBC) rfl (.iteF .nil) rfl hsp'
              (by simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]) h₁
              (fun w' s'' hr hw => by
                cases hr with
                | ite1 hr' =>
                    rw [hr'.nil_inv_m73D]
                    exact .ifThenElse rfl rfl h₀ hw)
              (BC.Ty.WellFormed.ifThenElse_iff.mp htw).2.2
              (BC.Ty.ValidLifetimes_ifThenElse.mp htv).2 hle hse'
              (fun ⟨Γe, τe, hw, hd⟩ => hns ⟨Γe, τe, .ite (by simpa using hw), hd⟩)
              (fun _ _ h => .ite (by simpa using h)))
  | _ => simp [Value.toBC] at hN


/-- **Subtype-Cons-Adt** (a constructed value of a declaration without existential lifetimes
    against the folded type: field-wise at the instantiated field types; the walk's `adt` step
    reads the same field types, `TypeDecl.fieldTypes_of_ctorExists_nil`). -/
theorem Env.descConsAdt_m73D {b c : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {F : Env.FoldSite_m73D D Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (hs : Env.RealState_m68D D Δ Γ Ω) (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHC_m89A b c G D Δ Γ Ω i F P a u Rrest' t')
    (hstep : SpineStep_m73D N Rrest π u) (hnr : ¬ N.HoldsLiveRes) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    {T : String} {T_d : BC.TypeDecl} {n : Nat} {αs' : List (Option Lifetime)}
    {τs τs' υs τf : List BC.Ty} (hlen : τs'.length = T_d.typeVars.length)
    (hN : N.toBC = .cons T n τs υs) (ht : t = .adt T (αs'.map BC.LftVar.ofOpt) τs')
    (hT : D.HasTypeDecl T T_d) (hαlen : αs'.length = T_d.lifetimes.length)
    (hlenτ : τs.length = τs'.length)
    (hcomp : ∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j])
    (hwf : ∀ j (hj : j < τs'.length), BC.Ty.WellFormed D Δ.toBC τs'[j])
    (hn : n < T_d.constructors.length) (hex : T_d.ctorExists n = [])
    (hf : T_d.fieldTypes n αs' τs' = τf) (hlenυ : υs.length = τf.length)
    (hall : ∀ k (hk : k < υs.length), BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn υs[k] τf[k]) :
    G := by
  subst ht
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns, -⟩ := id hst
  have hD : D.WellFormed := hs.1.declsWf
  cases hstep with
  | nil =>
      exact (descEndNe_m73D hle hns (hend (fun h => hnr h.holds)) hN (fun b X h => by cases h)).elim
  | @cons T₁ n₁ h₁ τs₁ vs₁ ηs₁ φ₁ k w _ R₁ π₁ hget hsp' =>
      simp only [Value.toBC, BC.Ty.cons.injEq] at hN
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hN
      obtain ⟨hk, hwk⟩ := List.getElem?_eq_some_iff.mp hget
      have hkm : k < (vs₁.map Value.toBC).length := by simpa using hk
      have hk' : k < τf.length := hlenυ ▸ hkm
      have hg' : (vs₁.map Value.toBC)[k]? = some w.toBC := by simp [hget]
      have hsubk : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w.toBC τf[k] := by
        have h := hall k hkm
        simp only [List.getElem_map, hwk] at h
        exact h
      have hfe : (T_d.fieldTypesExists n₁ αs' τs' [])[k]? = some τf[k] := by
        rw [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex, hf]
        exact List.getElem?_eq_getElem hk'
      have hse' : Sees_m61D D Γw w.toBC π₁ (some a) := by
        have hse₀ : Sees_m61D D Γw (.cons T₁ n₁ τs₁ (vs₁.map Value.toBC)) (.field n₁ [] k :: π₁)
            (some a) := by
          simpa only [Value.toBC] using hse
        obtain ⟨Γe, τe, hw, hd⟩ := hse₀
        cases hw with
        | cons hk₁ hk₂ =>
            rw [hg'] at hk₁
            cases hk₁
            exact ⟨Γe, τe, hk₂, hd⟩
      obtain ⟨hαv, hτv⟩ := BC.Ty.ValidLifetimes_adt.mp htv
      have htcv : BC.Ty.ValidLifetimes (Env.hctx Γ Ω) τf[k] := by
        refine BC.TypeDecl.fieldTypesExists_allLive (T_d := T_d) (αs := αs') (τs := τs')
          (γs := []) (fun α hα => ?_) hτv n₁ (fun γ hγ => by simp at hγ) ?_
        · have h := hαv _ (List.mem_map.mpr ⟨α, hα, rfl⟩)
          exact BC.LftValidV_ofOpt.mp h
        · rw [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex, hf]
          exact List.getElem_mem hk'
      exact ihR R₁ (by simp) τf[k] (R ++ [.field k]) (R' ++ [.field k]) w π₁ Αn Γw
        (hst.child (sN := .cons T₁ n₁ τs₁ (vs₁.map Value.toBC)) (by simp [Value.childAt, hget])
          (.adt hget .nil) rfl hsp' (by simp only [Value.toBC]) hsubk
          (fun w' s' hr hw => by
            cases hr with
            | @cons _ _ _ _ _ σ₁ σ₁' _ _ _ hg hr' =>
                rw [hg'] at hg
                cases hg
                rw [hr'.nil_inv_m73D]
                refine .consAdt hlen rfl rfl hT hαlen hlenτ hcomp hwf hn hex hf
                  (by simpa using hlenυ) (fun j hj => ?_)
                have hj' : j < (vs₁.map Value.toBC).length := by simpa using hj
                by_cases hjk : j = k
                · subst hjk
                  simp only [List.getElem_set_self]
                  exact hw
                · simp only [List.getElem_set_ne (Ne.symm hjk)]
                  exact hall j hj')
          (fieldTypesExists_wf_m67D hD hT htw hfe) htcv hle hse'
          (fun ⟨Γe, τe, hw, hd⟩ => hns ⟨Γe, τe, .adt rfl hT hfe hw, hd⟩)
          (fun _ _ h => .adt hT hget (by simpa using hfe) h))
  | _ => simp [Value.toBC, ite_eq_iff] at hN

/-- Proof-only (merge m639A): **the walk enters the target node of a variant's field**: a walk
    from the target node `τ₀` of the field `k` of the variant `n` in a structural target `t`
    (`BC.Ty.VariantsFieldStep_m638`) is a walk from `t` along `field n [] k`. -/
theorem walk_variantsFieldStep_m639 {Γ Γe : BC.LftCtx} {T : String} {n k : Nat} {t τ₀ τe : BC.Ty}
    {π : List HStep_m61D} (hfs : BC.Ty.VariantsFieldStep_m638 D T n k t τ₀)
    (hw : WalkTo_m61D D Γ τ₀ π Γe τe) : WalkTo_m61D D Γ t (.field n [] k :: π) Γe τe := by
  rcases hfs with ⟨τs', V', υs', rfl, hl, hk⟩ | ⟨T_d, αs', τs', rfl, hT, hex, hF⟩ |
    ⟨τs', υs', rfl, hk⟩
  · exact .variants hl hk hw
  · refine .adt rfl hT ?_ hw
    rw [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex]
    exact hF
  · exact .cons hk hw

/-- **Subtype-Variants, -Variants-Adt, -Variants-Struct, -Variants-Cons** (merge m639A): a set of
    variants below a structural target. The subject's path enters the field `k` of the actual
    variant `n` (present in the view: the walk of the source reaches it); its target node is the
    target's field `τ₀` (`BC.SubtypeTF.variants_fieldStep_m638`), and every field below `τ₀`
    rebuilds the relation. -/
theorem Env.descVariants_m639 {b c : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {F : Env.FoldSite_m73D D Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (hs : Env.RealState_m68D D Δ Γ Ω) (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHC_m89A b c G D Δ Γ Ω i F P a u Rrest' t')
    (hstep : SpineStep_m73D N Rrest π u) (hnr : ¬ N.HoldsLiveRes) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    {T : String} {τs : List BC.Ty} {V : List (Option (List BC.Ty))}
    (hN : N.toBC = .variants T τs V)
    (hstr : (∃ T' τs' V', t = .variants T' τs' V') ∨ (∃ T' αs' τs', t = .adt T' αs' τs') ∨
      ∃ T' n' τs' υs', t = .cons T' n' τs' υs') : G := by
  obtain ⟨hpath, hread, -, -, hsub, -, htw, htv, hle, hse, hns, -⟩ := id hst
  have hD : D.WellFormed := hs.1.declsWf
  have hNwf : N.toBC.WellFormed D Δ.toBC :=
    (hpath.read_toBC hread).wellFormed (Env.field_toBC_wf_m69D hs.1 F.hget F.hQ F.hrK F.hk)
  cases hstep with
  | nil =>
      exact (descEndNe_m73D hle hns (hend (fun h => hnr h.holds)) hN (fun b X h => by cases h)).elim
  | @variants T₁ n₁ τs₁ vs₁ V₁ k w _ R₁ π₁ hget hsp' =>
      simp only [Value.toBC, BC.Ty.variants.injEq] at hN
      obtain ⟨rfl, rfl, rfl⟩ := hN
      have hg' : (vs₁.map Value.toBC)[k]? = some w.toBC := by simp [hget]
      have hse₀ : Sees_m61D D Γw (.variants T₁ τs₁ (V₁.set n₁ (some (vs₁.map Value.toBC))))
          (.field n₁ [] k :: π₁) (some a) := by
        simpa only [Value.toBC] using hse
      obtain ⟨Γe, τe, hw, hd⟩ := hse₀
      cases hw with
      | variants hl hk hw' =>
          have hnV : n₁ < V₁.length := by
            simpa using BC.Variants.lt_length_of_lookup hl
          have hl₀ : BC.Variants.lookup (V₁.set n₁ (some (vs₁.map Value.toBC))) n₁ =
              some (vs₁.map Value.toBC) := BC.Variants.lookup_set_self hnV
          rw [hl₀] at hl
          cases hl
          rw [hg'] at hk
          cases hk
          have hsubN : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn
              (.variants T₁ τs₁ (V₁.set n₁ (some (vs₁.map Value.toBC)))) t := by
            simpa only [Value.toBC] using hsub
          have hwfN : (BC.Ty.variants T₁ τs₁ (V₁.set n₁ (some (vs₁.map Value.toBC)))).WellFormed
              D Δ.toBC := by
            simpa only [Value.toBC] using hNwf
          obtain ⟨τ₀, hsub₀, hdt, hfs, hreb₀⟩ :=
            BC.SubtypeTF.variants_fieldStep_m638 hD hwfN hsubN hstr hl₀ hg'
          exact ihR R₁ (by simp) τ₀ (R ++ [.field k]) (R' ++ [.field n₁, .field k]) w π₁ Αn Γw
            (hst.child (sN := .variants T₁ τs₁ (V₁.set n₁ (some (vs₁.map Value.toBC))))
              (by simp [Value.childAt, hget]) (.variants hnV hget .nil) rfl hsp'
              (by simp only [Value.toBC]) hsub₀
              (fun w' s' hr hw => by
                cases hr with
                | variants hl' hk' hr' =>
                    rw [hl₀] at hl'
                    cases hl'
                    rw [hg'] at hk'
                    cases hk'
                    rw [hr'.nil_inv_m73D]
                    exact hreb₀ w' hw)
              (hdt.1 hD htw) (hdt.2 _ htv) hle ⟨Γe, τe, hw', hd⟩
              (fun ⟨Γe', τe', hw₁, hd₁⟩ => hns ⟨Γe', τe', walk_variantsFieldStep_m639 hfs hw₁, hd₁⟩)
              (fun _ _ h => .vField rfl hget (BC.Ty.VariantsFieldStep_m638.vFieldTy_m639 hfs) h))
  | _ => simp [Value.toBC, ite_eq_iff] at hN

/-- **Subtype-Cons-Variants** (merge m639A): a constructed ADT below a set of variants containing
    its constructor `n`, field-wise against the fields of the variant `n`. -/
theorem Env.descConsVariants_m639 {b c : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {F : Env.FoldSite_m73D D Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (hs : Env.RealState_m68D D Δ Γ Ω) (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHC_m89A b c G D Δ Γ Ω i F P a u Rrest' t')
    (hstep : SpineStep_m73D N Rrest π u) (hnr : ¬ N.HoldsLiveRes) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    {T : String} {n : Nat} {τs τs' υs υs' : List BC.Ty} {V' : List (Option (List BC.Ty))}
    (hN : N.toBC = .cons T n τs υs) (ht : t = .variants T τs' V')
    (hcore : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Αn N.toBC t)
    (hlk : BC.Variants.lookup V' n = some υs') (hlenυ : υs.length = υs'.length)
    (hall : ∀ k (hk : k < υs.length), BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn υs[k] υs'[k]) :
    G := by
  subst ht
  obtain ⟨hpath, hread, -, -, -, -, htw, htv, hle, hse, hns, -⟩ := id hst
  have hD : D.WellFormed := hs.1.declsWf
  have hNwf : N.toBC.WellFormed D Δ.toBC :=
    (hpath.read_toBC hread).wellFormed (Env.field_toBC_wf_m69D hs.1 F.hget F.hQ F.hrK F.hk)
  rw [hN] at hcore hNwf
  cases hstep with
  | nil =>
      exact (descEndNe_m73D hle hns (hend (fun h => hnr h.holds)) hN (fun b X h => by cases h)).elim
  | @cons T₁ n₁ h₁ τs₁ vs₁ ηs₁ φ₁ k w _ R₁ π₁ hget hsp' =>
      simp only [Value.toBC, BC.Ty.cons.injEq] at hN
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hN
      obtain ⟨hk, hwk⟩ := List.getElem?_eq_some_iff.mp hget
      have hkm : k < (vs₁.map Value.toBC).length := by simpa using hk
      have hk' : k < υs'.length := hlenυ ▸ hkm
      have hg' : (vs₁.map Value.toBC)[k]? = some w.toBC := by simp [hget]
      have hsubk : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w.toBC υs'[k] := by
        have h := hall k hkm
        simp only [List.getElem_map, hwk] at h
        exact h
      have hse' : Sees_m61D D Γw w.toBC π₁ (some a) := by
        have hse₀ : Sees_m61D D Γw (.cons T₁ n₁ τs₁ (vs₁.map Value.toBC)) (.field n₁ [] k :: π₁)
            (some a) := by
          simpa only [Value.toBC] using hse
        obtain ⟨Γe, τe, hw, hd⟩ := hse₀
        cases hw with
        | cons hk₁ hk₂ =>
            rw [hg'] at hk₁
            cases hk₁
            exact ⟨Γe, τe, hk₂, hd⟩
      exact ihR R₁ (by simp) υs'[k] (R ++ [.field k]) (R' ++ [.field k]) w π₁ Αn Γw
        (hst.child (sN := .cons T₁ n₁ τs₁ (vs₁.map Value.toBC)) (by simp [Value.childAt, hget])
          (.adt hget .nil) rfl hsp' (by simp only [Value.toBC]) hsubk
          (fun w' s' hr hw => by
            cases hr with
            | @cons _ _ _ _ _ σ₁ σ₁' _ _ _ hg hr' =>
                rw [hg'] at hg
                cases hg
                rw [hr'.nil_inv_m73D]
                have hfld : ∀ j (hj : j < ((vs₁.map Value.toBC).set k w').length)
                    (hj' : j < υs'.length),
                    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn ((vs₁.map Value.toBC).set k w')[j]
                      υs'[j] := by
                  intro j hj hj'
                  have hj₀ : j < (vs₁.map Value.toBC).length := by simpa using hj
                  by_cases hjk : j = k
                  · subst hjk
                    simp only [List.getElem_set_self]
                    exact hw
                  · simp only [List.getElem_set_ne (Ne.symm hjk)]
                    exact hall j hj₀
                have hlen' : ((vs₁.map Value.toBC).set k w').length = υs'.length := by
                  simpa using hlenυ
                exact .consVariants rfl rfl
                  (BC.Subtype.cons_variants_fields hD hcore hNwf hlk hlen'
                    fun j hj hj' => (hfld j hj hj').toSubtype)
                  hlk hlen' fun j hj => hfld j hj (hlen' ▸ hj))
          ((BC.Ty.WellFormed.variants_inv htw).2 n₁ υs' hlk k hk')
          (BC.Ty.ValidLifetimes_variants.mp htv υs' (BC.Variants.lookup_mem hlk) _
            (List.getElem_mem hk')) hle hse'
          (fun ⟨Γe, τe, hw, hd⟩ =>
            hns ⟨Γe, τe, .variants hlk (List.getElem?_eq_getElem hk') hw, hd⟩)
          (fun _ _ h => .variants rfl hlk hget (List.getElem?_eq_getElem hk') h))
  | _ => simp [Value.toBC, ite_eq_iff] at hN

/-! ## One step of the descent: the rule of the node's relation -/

/-- **One step of the descent** (round m73D): at an analysed node, the rule relating its view to
    the target gives a row, a contradiction, a peel (`ihT`), a child state (`ihR`), or an open
    case. -/
theorem Env.descNodeK_m392B {b c : Bool} {G : Prop} {κ : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {F : Env.FoldSite_m73D D Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (hs : Env.RealState_m68D D Δ Γ Ω) (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHC_m89A b c G D Δ Γ Ω i F P a u Rrest' t')
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.DescIHC_m89A b c G D Δ Γ Ω i F P a u Rrest t')
    (hopen : Env.DescHooks_m102D b c G D Δ Γ Ω i F P a u) (hspP : F.root.FoldedSpineAlong P)
    (harl : κ → ¬ F.root.InArlArbContent P) (hGA : Env.WrapGoalA_m392B κ D Δ Γ Ω G)
    (hun : u.LandNode_m62D a) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    (hstep : SpineStep_m73D N Rrest π u) (hnr : ¬ N.HoldsLiveRes) : G := by
  have hsub := hst.2.2.2.2.1
  cases hsub with
  | refl he => exact (Env.descRefl_m73D hst he).elim
  | literalValue h0 =>
      exact (Env.descNoHead_m73D hst hstep hnr hend h0 (by simp [BC.Ty.DescHead_m73D])
        (fun b X h => by cases h)).elim
  | symbolicElim h0 =>
      exact (Env.descNoHead_m73D hst hstep hnr hend h0 (by simp [BC.Ty.DescHead_m73D])
        (fun b X h => by cases h)).elim
  | symbolicSubtype h0 =>
      exact (Env.descNoHead_m73D hst hstep hnr hend h0 (by simp [BC.Ty.DescHead_m73D])
        (fun b X h => by cases h)).elim
  | ifThenElse h0 h1 h₀ h₁ => exact Env.descIte_m73D hst ihR hstep hnr hend h0 h1 h₀ h₁
  | symbolicLeft h0 =>
      exact (Env.descNoHead_m73D hst hstep hnr hend h0 (by simp [BC.Ty.DescHead_m73D])
        (fun b X h => by cases h)).elim
  | mutBorrow h0 h1 hge hp hc hwf =>
      exact Env.descMutBorrow_m73D hst ihR hstep hnr hend h0 h1 hge hp hc hwf
  | shrBorrow h0 =>
      exact (Env.descNoHead_m73D hst hstep hnr hend h0 (by simp [BC.Ty.DescHead_m73D])
        (fun b X h => by cases h)).elim
  | mutLoan h0 h1 hle hsub' => exact Env.descMutLoan_m73D hst ihR hstep hnr hend h0 h1 hle hsub'
  | shrLoan h0 h1 hle hsub' => exact Env.descShrLoan_m73D hst ihR hstep hnr hend h0 h1 hle hsub'
  | resLoan h0 =>
      exact (Env.descNoHead_m73D hst hstep hnr hend h0 (by simp [BC.Ty.DescHead_m73D])
        (fun b X h => by cases h)).elim
  | resBorrow h0 =>
      exact (Env.descNoHead_m73D hst hstep hnr hend h0 (by simp [BC.Ty.DescHead_m73D])
        (fun b X h => by cases h)).elim
  | resLoanLeft h0 =>
      exact (Env.descNoHead_m73D hst hstep hnr hend h0 (by simp [BC.Ty.DescHead_m73D])
        (fun b X h => by cases h)).elim
  | resBorrowLeft h0 =>
      exact (Env.descNoHead_m73D hst hstep hnr hend h0 (by simp [BC.Ty.DescHead_m73D])
        (fun b X h => by cases h)).elim
  | resLoanRight h1 hd hpc hcf hsub' hwp hwc =>
      exact Env.descPeelResLoan_m73D hst ihT hnr h1 hd hpc hcf hsub' hwp hwc
  | resBorrowRight h1 hsub' hwf => exact Env.descPeelResBorrow_m73D hst ihT h1 hsub' hwf
  | shrLoanSubsumed h0 h1 hmem hle hsub' =>
      subst h1
      exact Env.descShrLoanSubsumed_m73D hst ihR hstep hnr hend h0 hmem hle hsub'
  | box h0 h1 hc => exact Env.descBox_m73D hst ihR hstep hnr hend h0 h1 hc
  | tuple h0 h1 hlen hall => exact Env.descTuple_m73D hst ihR hstep hnr hend h0 h1 hlen hall
  | bot h0 h1 hf hc hwb =>
      subst h0
      exact Env.descBot_m73D hst hopen hnr h1 hf hc hwb
  | mutBorrowDeadRight h1 hd hf hpc hc =>
      exact Env.descDeadRight_m73D hst hs ihR hopen hstep hnr hend h1 hd hf hpc hc
  | shrBorrowDeadRight h1 hd hf hc =>
      exact Env.descShrDeadRight_m73D hst hs ihR hopen hstep hnr hend h1 hd hf hc
  | mutLoanDeadLeft h0 h1 hd hsub' =>
      subst h1
      exact Env.descMutLoanDeadLeft_m73D hst ihR hstep hnr hend h0 hd hsub'
  | shrLoanDeadLeft h0 h1 hd hsub' =>
      subst h1
      exact Env.descShrLoanDeadLeft_m73D hst ihR hstep hnr hend h0 hd hsub'
  | mutLoanRightForget h0 h1 hsub' hf =>
      subst h0
      exact Env.descRightForgetK_m392B hs hst ihT hopen hspP harl hGA hun h1 hsub' hf
  | mutLoanRight h0 h1 hsub' =>
      subst h0
      exact Env.descPeelMut_m73D hst ihT h1 hsub'
  | shrLoanRight h0 h1 hsub' =>
      subst h0
      exact Env.descPeelShr_m73D hst ihT h1 hsub'
  | adt h0 =>
      exact (Env.descNoHead_m73D hst hstep hnr hend h0 (by simp [BC.Ty.DescHead_m73D])
        (fun b X h => by cases h)).elim
  | adtVariants h0 =>
      exact (Env.descNoHead_m73D hst hstep hnr hend h0 (by simp [BC.Ty.DescHead_m73D])
        (fun b X h => by cases h)).elim
  | variants h0 h1 =>
      exact Env.descVariants_m639 hst hs ihR hstep hnr hend h0 (.inl ⟨_, _, _, h1⟩)
  | variantsAdt h0 h1 =>
      exact Env.descVariants_m639 hst hs ihR hstep hnr hend h0 (.inr (.inl ⟨_, _, _, h1⟩))
  | variantsStruct h0 h1 =>
      exact Env.descVariants_m639 hst hs ihR hstep hnr hend h0 (.inr (.inr ⟨_, _, _, _, h1⟩))
  | variantsCons h0 h1 =>
      exact Env.descVariants_m639 hst hs ihR hstep hnr hend h0 (.inr (.inr ⟨_, _, _, _, h1⟩))
  | consVariants h0 h1 hcore hlk hlenυ hall =>
      exact Env.descConsVariants_m639 hst hs ihR hstep hnr hend h0 h1 hcore hlk hlenυ hall
  | cons h0 h1 hlenτ hcomp hlenυ hall hwf =>
      exact Env.descCons_m73D hst ihR hstep hnr hend h0 h1 hlenτ hcomp hlenυ hall hwf
  | consAdt hlen h0 h1 hT hαlen hlenτ hcomp hwf hn hex hf hlenυ hall =>
      exact Env.descConsAdt_m73D hst hs ihR hstep hnr hend hlen h0 h1 hT hαlen hlenτ hcomp hwf hn
        hex hf hlenυ hall
  | adtStruct _ h0 =>
      exact (Env.descNoHead_m73D hst hstep hnr hend h0 (by simp [BC.Ty.DescHead_m73D])
        (fun b X h => by cases h)).elim
  | adtStructAdt _ h0 =>
      exact (Env.descNoHead_m73D hst hstep hnr hend h0 (by simp [BC.Ty.DescHead_m73D])
        (fun b X h => by cases h)).elim
  | fnPtr h0 =>
      exact (Env.descNoHead_m73D hst hstep hnr hend h0 (by simp [BC.Ty.DescHead_m73D])
        (fun b X h => by cases h)).elim

/-- **One step of the descent** (round m73D): `Env.descNodeK_m392B` at `κ = True`. -/
theorem Env.descNode_m73D {b c : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {F : Env.FoldSite_m73D D Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (hs : Env.RealState_m68D D Δ Γ Ω) (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHC_m89A b c G D Δ Γ Ω i F P a u Rrest' t')
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.DescIHC_m89A b c G D Δ Γ Ω i F P a u Rrest t')
    (hopen : Env.DescHooks_m102D b c G D Δ Γ Ω i F P a u) (hspP : F.root.FoldedSpineAlong P)
    (harl : ¬ F.root.InArlArbContent P) (hun : u.LandNode_m62D a) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    (hstep : SpineStep_m73D N Rrest π u) (hnr : ¬ N.HoldsLiveRes) : G :=
  Env.descNodeK_m392B hst hs ihR ihT hopen hspP (fun _ => harl) Env.WrapGoalA_m392B.ofTrue hun hend
    hstep hnr

/-! ## The descent -/

/-- A spine path is a read. -/
theorem SpineTo_m62D.read_m73D {v u : Value} {R : PathElems} {π : List HStep_m61D}
    (h : SpineTo_m62D v R π u) : Read v R u := by
  induction h with
  | nil => exact .base rfl rfl
  | box _ ih => exact Read.cons_iff.mpr ⟨_, rfl, ih⟩
  | mutBorrow _ ih => exact Read.cons_iff.mpr ⟨_, rfl, ih⟩
  | tuple hget _ ih => exact Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hget], ih⟩
  | adt hget _ ih => exact Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hget], ih⟩
  | variants hget _ ih => exact Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hget], ih⟩
  | fakeMutLoan _ ih => exact Read.cons_iff.mpr ⟨_, rfl, ih⟩
  | shrLoan _ ih => exact Read.cons_iff.mpr ⟨_, rfl, ih⟩
  | resLoan _ ih => exact Read.cons_iff.mpr ⟨_, rfl, ih⟩
  | ite _ ih => exact Read.cons_iff.mpr ⟨_, rfl, ih⟩

/-- Proof-only (round m102D): the descent's induction hypothesis for the rests strictly shorter
    than `Rrest` (what the `fold` / `res` cases of `Env.descendCI_m102D` receive). -/
def Env.DescIHLt_m102D (b c : Bool) (G : Prop) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω : Env) (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value)
    (Rrest : PathElems) : Prop :=
  ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHC_m89A b c G D Δ Γ Ω i F P a u Rrest' t'

/-- **The descent with an induction-aware `fold` / `res`** (round m102D): as
    `Env.descendC_m89A`, from the hooks (`Env.DescHooks_m102D`) and the two cases dispatched before
    the node's rule — a nested folded ADT (`hfold`) and a node holding a live reservation
    (`hres`) — which may use the descent's own induction hypothesis at strictly shorter rests of
    the path (the reservation mode enters the reserved content, whose content descent is such a
    state). The rests are bounded by `B` (the callers' own inductions need it: a case met at a
    rest `Rrest` is answered for `Rrest.length ≤ B` only). -/
theorem Env.descendCIK_m392B {b c : Bool} {G : Prop} {κ : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} (hk : Env.DescHooks_m102D b c G D Δ Γ Ω i F P a u) (B : Nat)
    (hfold : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
      (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx), Rrest.length ≤ B →
      Env.DescIHLt_m102D b c G D Δ Γ Ω i F P a u Rrest →
      Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw →
      (∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (φ : Bool), N = .adt T n false hd τs vs ηs none φ) → G)
    (hres : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
      (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx), Rrest.length ≤ B →
      Env.DescIHLt_m102D b c G D Δ Γ Ω i F P a u Rrest →
      Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw → N.HoldsLiveRes → G)
    (hspP : F.root.FoldedSpineAlong P) (harl : κ → ¬ F.root.InArlArbContent P)
    (hGA : Env.WrapGoalA_m392B κ D Δ Γ Ω G)
    (hun : u.LandNode_m62D a) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b) :
    ∀ (m : Nat) (Rrest : PathElems), Rrest.length = m → m ≤ B → ∀ (sz : Nat) (t : BC.Ty),
      sizeOf t = sz → Env.DescIHC_m89A b c G D Δ Γ Ω i F P a u Rrest t := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro Rrest hm hmB sz
  induction sz using Nat.strong_induction_on with
  | _ sz ihsz =>
  intro t hsz R R' N π Αn Γw hst
  have ihR : Env.DescIHLt_m102D b c G D Δ Γ Ω i F P a u Rrest :=
    fun Rrest' hlt t' => ihm Rrest'.length (hm ▸ hlt) Rrest' rfl (by omega) (sizeOf t') t' rfl
  have ihT : ∀ t', sizeOf t' < sizeOf t → Env.DescIHC_m89A b c G D Δ Γ Ω i F P a u Rrest t' :=
    fun t' hlt => ihsz (sizeOf t') (hsz ▸ hlt) t' rfl
  by_cases hnr : N.HoldsLiveRes
  · exact hres R R' N Rrest π t Αn Γw (hm ▸ hmB) ihR hst hnr
  rcases SpineTo_m62D.classify_m73D hst.2.2.2.1 with hstep | ⟨ℓ, α, w, R₁, rfl, rfl, hsp'⟩ |
      hfold' | hres'
  · exact Env.descNodeK_m392B hst hs ihR ihT hk hspP harl hGA hun hend hstep hnr
  · obtain ⟨-, -, -, -, hsub, -, htw, htv, hle, hse, hns, -⟩ := id hst
    exact ihR R₁ (by simp) t (R ++ [.loan]) (R' ++ []) w π Αn Γw
      (hst.child (sN := w.toBC) rfl (.shrLoanHid .nil) rfl hsp' (by simp only [Value.toBC])
        (by simpa only [Value.toBC] using hsub)
        (fun w' s' hr hw => by
          rw [hr.nil_inv_m73D]
          exact hw)
        htw htv hle (by simpa only [Value.toBC] using hse) hns
        (fun _ _ h => .vLoan rfl (fun h' => by cases h') id h))
  · exact hfold R R' N Rrest π t Αn Γw (hm ▸ hmB) ihR hst hfold'
  · exact (hnr hres'.holds).elim

/-- **The descent with an induction-aware `fold` / `res`** (round m102D): `Env.descendCIK_m392B`
    at `κ = True`. -/
theorem Env.descendCI_m102D {b c : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} (hk : Env.DescHooks_m102D b c G D Δ Γ Ω i F P a u) (B : Nat)
    (hfold : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
      (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx), Rrest.length ≤ B →
      Env.DescIHLt_m102D b c G D Δ Γ Ω i F P a u Rrest →
      Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw →
      (∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (φ : Bool), N = .adt T n false hd τs vs ηs none φ) → G)
    (hres : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
      (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx), Rrest.length ≤ B →
      Env.DescIHLt_m102D b c G D Δ Γ Ω i F P a u Rrest →
      Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw → N.HoldsLiveRes → G)
    (hspP : F.root.FoldedSpineAlong P) (harl : ¬ F.root.InArlArbContent P)
    (hun : u.LandNode_m62D a) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b) :
    ∀ (m : Nat) (Rrest : PathElems), Rrest.length = m → m ≤ B → ∀ (sz : Nat) (t : BC.Ty),
      sizeOf t = sz → Env.DescIHC_m89A b c G D Δ Γ Ω i F P a u Rrest t :=
  Env.descendCIK_m392B hs F hk B hfold hres hspP (fun _ => harl) Env.WrapGoalA_m392B.ofTrue hun
    hend

/-- **The descent** (round m73D; round m82A: of kind `b`; round m89A: of kind `(b, c)` and for any
    goal `G` reached by the hooks of `Env.DescOpen_m89A`): by strong induction on the rest of the
    path, then on the size of the target, every descent state gives the goal, given the hooks and
    open cases. Hidden shared loans are passed (their view is their content's); folded ADTs and
    live reservations are open cases; every other node is `Env.descNode_m73D`. The subject's path
    is only asked to lie on the root's folded spine, out of activated content (`hspP`, `harl`).
    Round m102D: the instance of `Env.descendCI_m102D` whose `fold` / `res` ignore the induction
    hypothesis. -/
theorem Env.descendC_m89A {b c : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} (hopen : Env.DescOpen_m89A b c G D Δ Γ Ω i F P a u)
    (hspP : F.root.FoldedSpineAlong P) (harl : ¬ F.root.InArlArbContent P)
    (hun : u.LandNode_m62D a) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b) :
    ∀ (m : Nat) (Rrest : PathElems), Rrest.length = m → ∀ (sz : Nat) (t : BC.Ty),
      sizeOf t = sz → Env.DescIHC_m89A b c G D Δ Γ Ω i F P a u Rrest t :=
  fun m Rrest hm =>
    Env.descendCI_m102D hs F hopen.hooks_m102D m
      (fun R R' N Rrest π t Αn Γw _ _ hst hN => hopen.fold R R' N Rrest π t Αn Γw hst hN)
      (fun R R' N Rrest π t Αn Γw _ _ hst hh => hopen.res R R' N Rrest π t Αn Γw hst hh)
      hspP harl hun hend m Rrest hm le_rfl

/-- **The descent, guarded** (round m392B): `Env.descendC_m89A` with the subject's path out of
    activated content only under the guard `κ`, the EC wraps below a wrapper answered by `hGA`. -/
theorem Env.descendCK_m392B {b c : Bool} {G : Prop} {κ : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i)
    {P : PathElems} {a : Lifetime} {u : Value} (hopen : Env.DescOpen_m89A b c G D Δ Γ Ω i F P a u)
    (hspP : F.root.FoldedSpineAlong P) (harl : κ → ¬ F.root.InArlArbContent P)
    (hGA : Env.WrapGoalA_m392B κ D Δ Γ Ω G)
    (hun : u.LandNode_m62D a) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b) :
    ∀ (m : Nat) (Rrest : PathElems), Rrest.length = m → ∀ (sz : Nat) (t : BC.Ty),
      sizeOf t = sz → Env.DescIHC_m89A b c G D Δ Γ Ω i F P a u Rrest t :=
  fun m Rrest hm =>
    Env.descendCIK_m392B hs F hopen.hooks_m102D m
      (fun R R' N Rrest π t Αn Γw _ _ hst hN => hopen.fold R R' N Rrest π t Αn Γw hst hN)
      (fun R R' N Rrest π t Αn Γw _ _ hst hh => hopen.res R R' N Rrest π t Αn Γw hst hh)
      hspP harl hGA hun hend m Rrest hm le_rfl

/-- **The descent of kind `b`** (round m82A; round m89A: the instance `(b, !b)` of
    `Env.descendC_m89A` with round m82A's hooks). -/
theorem Env.descendB_m82A {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} (hopen : Env.DropOpenB_m82A b D Δ Γ Ω i F P a u)
    (hla : ¬ F.root.LandedAt D Ω P a) (hun : u.LandNode_m62D a)
    (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b) :
    ∀ (m : Nat) (Rrest : PathElems), Rrest.length = m → ∀ (sz : Nat) (t : BC.Ty),
      sizeOf t = sz → Env.DescIHB_m82A b D Δ Γ Ω i F P a u Rrest t :=
  fun m Rrest hm sz t hsz R R' N π Αn Γw hst =>
    Env.descendC_m89A hs F (hopen.toC_m89A hs) (Value.spine_of_unlanded_m89A hla).1
      (Value.spine_of_unlanded_m89A hla).2 hun hend m Rrest hm sz t hsz R R' N π Αn Γw hst

/-- Proof-only (round m73D): **the descent's induction hypothesis** at the rest `Rrest` of the
    path and the target `t`: every state there has a row (kind `false` of
    `Env.DescIHB_m82A`). -/
def Env.DescIH_m73D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat)
    (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value) (Rrest : PathElems)
    (t : BC.Ty) : Prop :=
  ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (π : List HStep_m61D) (Αn : BC.LftSet)
    (Γw : BC.LftCtx), Env.DescState_m73D D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw →
    Env.RowAt_m73D D Δ Γ Ω

/-- **The descent** (round m73D; round m82A: the kind `false` of `Env.descendB_m82A`). -/
theorem Env.descend_m73D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} (hopen : Env.DropOpen_m73D D Δ Γ Ω i F P a u)
    (hla : ¬ F.root.LandedAt D Ω P a) (hun : u.LandNode_m62D a)
    (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b) :
    ∀ (m : Nat) (Rrest : PathElems), Rrest.length = m → ∀ (sz : Nat) (t : BC.Ty),
      sizeOf t = sz → Env.DescIH_m73D D Δ Γ Ω i F P a u Rrest t :=
  fun m Rrest hm sz t hsz R R' N π Αn Γw hst =>
    Env.descendB_m82A (b := false) hs F hopen.toB_m82A hla hun hend m Rrest hm sz t hsz R R' N π
      Αn Γw hst

/-! ## The selection from the open cases -/

/-- Proof-only (round m73D): **the open cases at every fold site and subject** of the state
    (round m74D: for hidden subjects only, `a ∈ Ω.hidden`, which is what the selection has). -/
def Env.DropOpenAll_m73D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value),
    a ∈ Ω.hidden → ¬ F.root.LandedAt D Ω P a → u.LandNode_m62D a →
    Env.DropOpen_m73D D Δ Γ Ω i F P a u

/-- **The selection obligation of round m72D from the open cases** (proved): at a state with
    `Env.RealState_m68D`, every fold drop of an unlanded hidden subject has a row, given the
    descent's open cases (`Env.DropOpenAll_m73D`). -/
theorem Env.dropSelect_of_open_m73D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) (hopen : Env.DropOpenAll_m73D D Δ Γ Ω) :
    Env.DropSelect_m72D D Δ Γ Ω := by
  intro i x root P a u hb hi hl ha hla hun hsp hdrop
  obtain ⟨F, Rrest, π, Γw, hroot, hst⟩ := Env.descSeed_m73D hs hb hi hla hsp hdrop
  subst hroot
  have hmem : (BC.Binder.named F.x, F.root) ∈ Ω.bindings := List.mem_of_getElem? F.hget
  have hrd : Read F.root P u := by
    obtain ⟨-, -, hP, hsp', -⟩ := hst
    rw [hP]
    exact F.hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem F.hk) rfl hsp'.read_m73D)
  have hwfu := Value.WellFormed.read_at_spine hrd (hs.1.bindingsWf _ hmem) hsp
  exact Env.descend_m73D hs F (hopen i F P a u ha hla hun) hla hun
    (fun hnr => Value.endNode_m73D hwfu hun hnr) _ Rrest rfl _ F.τk rfl [] [] F.fld π
    (F.ΑD Δ Γ) Γw hst

/-- **The hidden phase of REAL from the open cases of the descent** (proved; the open parts are
    `Env.DropOpenAll_m73D` along the run and `Env.RealStepKeeps_m72D`). -/
theorem Env.hiddenPhase_of_open_m73D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (hopen : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealRel_m68D Ω₀ Ω →
      ¬ Env.HiddenRealized_m65D D Ω → Env.DropOpenAll_m73D D Δ Γ Ω)
    (hkeep : Env.RealStepKeeps_m72D D Δ Γ) (h₀ : Env.SimInvariantEC_m68D D Δ Γ [] Ω₀) :
    ∃ Ω', Reorg D Δ Γ Ω₀ Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧
      Env.RealRel_m68D Ω₀ Ω' ∧ Env.HiddenRealized_m65D D Ω' :=
  Env.hiddenPhase_of_dropSelect_m72D
    (fun Ω hI hrel hn => Env.dropSelect_of_open_m73D hI.realState_m68D (hopen Ω hI hrel hn))
    hkeep h₀

end BorrowCheck.LLBCA

end
