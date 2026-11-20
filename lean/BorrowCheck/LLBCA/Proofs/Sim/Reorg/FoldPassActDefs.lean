module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActNorm

/-!
# The End exit's activated WRAP, upstream of the fold pass (round m152A)

Round m152A (plan P5 of `reports/bc3-wD-m147.md` Checkpoint 5): the fold pass gains the End exit's
activated `⊥`-wrap as a move (`Env.FoldPassMove.actWrap`, `FoldPass.lean`). Its definition,
`Env.ExitWrapStepAct`, was in `EndLifetimes/ExitWrapStep.lean`, which imports `FoldPass.lean`; it is
moved here **unchanged**, with the two definitions it names that were downstream of the fold pass's
moves: `Env.WrapCrossHAtIn` (from `ExitWrapStep.lean`) and `Value.NoVmlAlong` (from `FoldPass.lean`).
Both files import this one; their lemmas about the three definitions stay where they were.
Round m185B (round 8b of `reports/bc3-wC-m179.md`): likewise for the End exit's activated W-DR
step, a move of the pass since then (`Env.FoldPassMove.actWrapDR`): `Value.DeadWrapOf` (from
`EndLifetimes/ExitWrapDRKit.lean`) and `Env.ExitWrapDRStepAct` (from
`EndLifetimes/ExitWrapDR.lean`) are moved here **unchanged**.
Proof-only; nothing of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only: **`P` crosses no virtual mutable loan of `v`** (R27.35 §3, refuter F6): no node
    read at a strict prefix of `P` is a VML. (Round m152A: moved unchanged from `FoldPass.lean`.) -/
def Value.NoVmlAlong (v : Value) (P : PathElems) : Prop :=
  ∀ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (x : Value), P = P₁ ++ e :: P₂ →
    Read v P₁ x → ∀ a b c τ l, x ≠ .virtualMutLoan a b c τ l

/-- Proof-only (round 41, PIN-E of `reports/bc3-inv-d2pp.md` §2.3 item 4): **the crossing fact of
    the dead borrows whose full form is an obligation, crossed by a ⊥-wrap, in one context `G`**
    (`Call.Env.WrapCrossHAt` at `G`; its only consumer, `Call.Env.OuterFormsCarry.outerActWrap_oft`,
    reads it at `Γ^Ω` thawed). Round 53 (`reports/bc3-inv-kc1.md` §6.2, ADOPTED): the guard is
    widened from a hidden initial lifetime to "the full form is an obligation" — hidden, or not
    frozen in `F` (FKS v2's `FksMain` at a view `∅`, which covers a hidden `α₀` renamed by a
    callee's Unfold, R4(ii)); PIN-E (`Env.exitLiveWalk_arlCross_pinE`) takes the pin premise from
    the failure either way. (Round m152A: moved unchanged from `ExitWrapStep.lean`.) -/
def Env.WrapCrossHAtIn (D : BC.DeclCtx) (Δ : TyVarCtx) (Ω : Env) (v : Value) (P : PathElems)
    (c : Value) (τ_b : BC.Ty) (G : BC.LftCtx) (F : Finset Lifetime) : Prop :=
  ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w w' : Value),
    P = P₁ ++ .deref :: P₂ → Read v P₁ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
    Write w P₂ (.bot (some c) τ_b) w' → (α₀ ∈ Ω.hidden ∨ α₀ ∉ F) →
    HasType D Δ G ∅ w τ_p → HasType D Δ G ∅ w' τ_p

/-- Proof-only (round m233A, round C5 of `reports/bc3-wI-m230.md`): **the crossing clause of an
    activated rewrite of the node at `P` of the content `c` (new content `c'`) written at `π`**: in
    an outer frame the kept form (every crossed mutable borrow keeps its typings in every killed
    context of `Γ^Ω`, `Env.ActCrossKeptT_m131A`); in the current frame the kept form or (CF)
    (`Env.CrossNonSubj_m230I`: the crossed borrows are no subjects of the hidden gate). -/
abbrev Env.ActCrossKC_m233A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat)
    (c c' : Value) (P : PathElems) (π : Path) : Prop :=
  (Ω.curFrame.bindings.length ≤ i →
      Env.ActCrossKeptT_m131A D Δ (Env.hctx Γ Ω) (fun _ _ => True) c c' P) ∧
    (¬ Ω.curFrame.bindings.length ≤ i →
      Env.ActCrossKeptT_m131A D Δ (Env.hctx Γ Ω) (fun _ _ => True) c c' P ∨
        Env.CrossNonSubj_m230I Γ Ω π)

/-- The activated arm of `Env.ExitWrapStep`. Round m86I (`reports/bc3-wI-m86.md`, plan R2 of
    `reports/bc3-wI-m80.md`): in an outer frame the step recorded the image clause
    `Env.ActWrapCrossImg_m80I` (every crossed mutable borrow above a congruence `⊥` of `τ_s`),
    read by ACT-TU's consumer only; **removed in round m137A** (no reader since round m133A; with
    it, the WRAP of the violator `M` crossing a borrow with no image — m134's crate KW-A — was
    not an `ExitWrapStepAct`). Round m94A (plan R2″ of
    `reports/bc3-wC-m85.md` (c)): in an outer frame the step also records that **no node strictly
    above the wrapped node on `P` has a hard initial lifetime** (P37 strengthened; the only producer
    `Env.ExitWrapStep.of_arlWrapM_arlShapes` wraps along a structural path below a fake loan,
    `Value.fakeMutLoan_struct_hardInit_wdr`), so the covers premise of the carry
    (`Env.ExitWrapStepAct.killCarry_m133A` since round m133A) is no longer a hypothesis. Round m100A (plan R3a
    of `reports/bc3-wC-m96.md`): in an outer frame a crossed anchor is BC-visible
    (`Env.CrossVisible_m100A`), so ACT-TU⁺ (visible anchors) applies to every crossed borrow.
    The visibility clause was read by the residue row
    `crossGapTracked_m131A` (both deleted in round m213A). Round m128C's hidden-below clause
    (`Env.ActHidBelow_m128C`, read by ACT-HF's consumer only) was removed in round m137A.
    Round m133A (design KEEP, `reports/bc3-wA-m131.md`
    Checkpoint 5): in an outer frame the step also records the crossing clause
    `Env.ActCrossKeepG_m131A` — every mutable borrow of `c` crossed by `P` keeps its typings in
    every killed context of `Γ^Ω`, or is in the WRAP gap `Env.WrapGap_m133A` of `n` (the producers
    compute it with `Env.wrapCross_retype_or_recE`) — read by the kill carry
    (`Env.ExitWrapStepAct.killCarry_m133A`). Round m150D (plan P4 of `reports/bc3-wD-m147.md`):
    the outer clause has a second disjunct, the **kept form** — every crossed mutable borrow keeps
    its typings in every killed context of `Γ^Ω` (`Env.ActCrossKeptT_m131A` at the trivial class);
    for a step in that form the carry reads no residue row
    (`Env.CrossGapTracked_m131A.of_kept_m147D`). The producers of the End exit's candidate
    (`Env.ActWrapCand_m147D`) supply it; the older producers supply the first disjunct.
    Round m213A (round G0 of `reports/bc3-wC-m209.md`): **the outer clause is the kept form
    only** — the visibility clause and the gap disjunct are deleted with the residue row
    `crossGapTracked_m131A` that read them. Every producer of the former gap disjunct has the walk's
    violator at a structural path of the given-back value of an activated reserved loan, so a
    crossing makes the frame not outer (`Env.WalkViolator.actCrossKept_outer_m209C`, from
    `Env.WalkViolator.not_outer_arlStruct_m146D`, i.e. OSV / the stored `outer_anchor`).
    Round m152A: moved unchanged from `ExitWrapStep.lean` (it is also a move of the fold pass,
    `Env.FoldPassMove.actWrap`).
    Round m233A (round C5 of `reports/bc3-wI-m230.md`): the crossing clause has a CURRENT-frame
    half: the kept form or (CF) at the write position (`Env.CrossNonSubj_m230I`: every borrow
    crossed strictly above the wrapped node with a hidden unprotected initial lifetime lies inside
    a fold hiding it or its chain). The fold pass's producer (`Env.ExitWrapStepAct.of_cand_m150D`,
    (K) in every frame) gives the kept form; the End exit's current-frame producers with crossings
    give (CF) from the walk's violator (`Env.WalkViolator.crossNonSubj_m230I`). Read by the End kit
    (`Env.EndKit_m196C.exitWrap_m216A`, F‴ₕ: `Env.FksViewHidUnprot_m112D.wrapBackCF_m230I`).
    Round m233A (`reports/bc3-wI-m230.md` Checkpoint 5): P37 (no crossed forget-free node with a
    hard initial lifetime neither frozen nor hidden) is asked in an OUTER frame only: its one
    reader (`Env.ExitWrapStep.facts`, for `Env.OuterRevealedCovered`, which speaks of the outer
    frames) takes the conjunct from the unchanged outer frames in the current frame. -/
abbrev Env.ExitWrapStepAct (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (u c c' : Value)
      (τ_s : BC.Ty) (P : PathElems) (n : Value) (τ_b : BC.Ty),
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q u ∧ Write root Q (u.actSet c') out ∧
    u.actStored = some τ_s ∧ u.childAt .loan = some c ∧
    u.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    c.LoanSpineAlong false P ∧
    Read c P n ∧ Write c P (.bot (some n) τ_b) c' ∧
    n.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P) ∧
    Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P) false n ∧
    CompatType D n τ_b ∧ BC.Ty.WellFormed D Δ.toBC τ_b ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC τ_s ∧
    (Ω.curFrame.bindings.length ≤ i → ∀ P' S y, P = P' ++ S → Read c P' y → c.ForgetFreeAlong P' →
      ∀ a ∈ y.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) ∧
    (∃ (R : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (v : Value),
      Read n R (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) ∧ PathElem.bot ∉ R ∧ n.NoVmlAlong R) ∧
    (Ω.curFrame.bindings.length ≤ i →
      Env.WrapCrossHAtIn D Δ Ω c P n τ_b (Env.hctx Γ.thaw Ω) Γ.frozen) ∧
    (Ω.curFrame.bindings.length ≤ i →
      ∀ P' S y, P = P' ++ S → S ≠ [] → Read c P' y → y.hardInitLfts = ∅) ∧
    Env.ActCrossKC_m233A D Δ Γ Ω i c c' P ⟨i, Q ++ .loan :: P⟩ ∧
    Ω' = Ω.update i out

/-- The kept form in every frame gives both halves of the crossing clause. -/
theorem Env.ActCrossKC_m233A.of_kept {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {c c' : Value} {P : PathElems} {π : Path}
    (h : Env.ActCrossKeptT_m131A D Δ (Env.hctx Γ Ω) (fun _ _ => True) c c' P) :
    Env.ActCrossKC_m233A D Δ Γ Ω i c c' P π :=
  ⟨fun _ => h, fun _ => .inl h⟩

/-- The kept form in an outer frame and (CF) in the current one give the crossing clause. -/
theorem Env.ActCrossKC_m233A.of_cf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {c c' : Value} {P : PathElems} {π : Path}
    (hk : Ω.curFrame.bindings.length ≤ i →
      Env.ActCrossKeptT_m131A D Δ (Env.hctx Γ Ω) (fun _ _ => True) c c' P)
    (hcf : ¬ Ω.curFrame.bindings.length ≤ i → Env.CrossNonSubj_m230I Γ Ω π) :
    Env.ActCrossKC_m233A D Δ Γ Ω i c c' P π :=
  ⟨hk, fun h => .inr (hcf h)⟩

/-- Proof-only: **`d` is a dead borrow retaining `n`** with its pinned views equal to its views:
    the leaf of LLBCα Subtype-MutableBorrow-Dead-Right (`DMB(β, τ'_p, τ'_p, τ'_c, τ'_c, some n)`)
    or Subtype-SharedBorrow-Dead-Right (`DSB(β, τ', τ', some n)`). -/
def Value.DeadWrapOf (d n : Value) : Prop :=
  (∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty), d = .deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some n)) ∨
    ∃ (β : Option Lifetime) (τ' : BC.Ty), d = .deadShrBorrow β τ' τ' (some n)

/-- Proof-only: **WRAP-DR in an activated node's content.** The activated reserved node `u` at the
    folded spine `Q` of a named binding has content `c`; the node `n` at the loan spine `P` of `c`
    (holding a mutable borrow off a `⊥`, for the measure; no crossed node, itself included, has a
    hard initial lifetime, P37) is rewritten into a dead borrow `d`
    retaining it (`Value.DeadWrapOf`; LLBCα Subtype-MutableBorrow/SharedBorrow-Dead-Right, the
    leaf `hleaf`), and the new content re-checks against `u`'s stored type. Round m5: any node
    (was: a mutable borrow `M`, `d = DMB(…, some M)`). Round m128C recorded, in an outer frame, a
    hidden-view borrow at or below `n` (`Env.ActHidBelow_m128C`, read by ACT-HF's transport, both
    deleted with design KEEP); round m137A removed the clause (no reader). Round m243A (CUR-5): in
    the CURRENT frame the step records the kept form (K) of its crossed borrows (the fold pass's
    producer) or (CF) at its own position (`Env.CrossNonSubj_m230I`, the End exit's walk producers,
    from the violator); read by `Env.ExitWrapDRStep.gateOrCur_m243A`, which makes the W-DR gate
    asked in outer frames only. -/
def Env.ExitWrapDRStepAct (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) :
    Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (u c c' : Value) (τ_s : BC.Ty)
    (P : PathElems) (n d : Value),
    Ω.bindings[i]? = some (.named x, root) ∧ root.FoldedSpineAlong Q ∧
    Read root Q u ∧ Write root Q (u.actSet c') out ∧
    u.actStored = some τ_s ∧ u.childAt .loan = some c ∧
    u.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    c.LoanSpineAlong false P ∧ Read c P n ∧ d.DeadWrapOf n ∧ Write c P d c' ∧
    (∀ Λ, Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P) Λ n d) ∧
    d.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P) ∧
    d.AllValidLifetimes (Env.hctx Γ Ω) ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC τ_s ∧
    (∀ P' S y, P = P' ++ S → Read c P' y → y.hardInitLfts = ∅) ∧
    (∃ (R : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (v : Value),
      Read n R (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) ∧ PathElem.bot ∉ R ∧ n.NoVmlAlong R) ∧
    (¬ Ω.curFrame.bindings.length ≤ i →
      Env.ActCrossKeptT_m131A D Δ (Env.hctx Γ Ω) (fun _ _ => True) c c' P ∨
        Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .loan :: P⟩) ∧
    Ω' = Ω.update i out

end BorrowCheck.LLBCA

end
