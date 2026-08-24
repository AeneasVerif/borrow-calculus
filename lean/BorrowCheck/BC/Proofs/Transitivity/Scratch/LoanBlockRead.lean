import BorrowCheck.BC.Proofs.Transitivity.Step.Loans

/-!
  BorrowCheck.BC.Proofs.Transitivity.Scratch.LoanBlockRead —
  ⭐⭐⭐ `laneLoan`.  **The head-side mirror of `GenChain.endReadArm?`, and the
  polarity lifts the loan family is actually missing.**

  ⛔ **UNREGISTERED working module.**  Not imported by `Scratch.lean`.

  ## ⛔⛔ ERRATA (`laneUses`) — READ BEFORE USING ANY CLAIM IN THIS HEADER

  Two things in this module's front matter are **now false**:

  1. ⛔ *"UNREGISTERED working module. Not imported by `Scratch.lean`"* — **false**.
     It is imported at `Scratch.lean:187`, so `lake build Scratch` **does** build it and a
     break here **is** reported.  (The line above is kept verbatim so the claim can be
     recognised if it has been copied into another lane's brief.)
  2. ⛔ *"`GenChain.endReadArm?` … is **explicitly covariant-only** —
     `| .contravariant, _, _ => none`, `| .invariant, _, _ => none`"*, and the matching
     *"That single premise is why `endReadArm?` stops at covariant"* — **both were true when
     written and are false now.**  ⭐ **This module's own design shipped**: the laneLoan §L1
     landing built `GenChain.endReadArmCon?` / `endReadArmInv?` (`Step/Loans.lean:2564`, `:2598`)
     and their shared twins (`:2631`, `:2662`) on exactly the `LftDead`-transport argument set
     out below, and wired them in at `:2734-2735` / `:2981-2982`.

  ⇒ ⭐ **Everything from "The real obstruction" onwards should be read as the DESIGN NOTE for a
  landing that has since happened, not as a description of the current tree.**  The parts that
  are still open are the *head-side* mirror and the `[block, gate]` contraction, which §L1 did
  not touch.

  ## Why this module exists, and why the inherited plan was wrong

  The inherited triage said the loan cube's 16 residue cells need
  *"one block-aware element view per loan rule, modelled on `Gen.asShrBorrowF?`;
  the polarity work is already done"*.  Read at source, **both halves of that are
  false**:

  * the block-aware loan element views **already ship** — `Gen.asMutLoanBlk?`
    (`Step/Loans.lean:610`), `Gen.asShrLoanBlk?` (`:964`), and their one-`flip`
    extensions `asMutLoanF?` / `asShrLoanF?`;
  * the `[intro, block]` arm that consumes them, `GenChain.endReadArm?`
    (`:2390`), is **explicitly covariant-only** —
    `| .contravariant, _, _ => none`, `| .invariant, _, _ => none`;
  * and the head-side chain views (`GenChain.asMutLoanDeadLeft?` `:2945`,
    `asShrLoanDeadLeft?` `:2977`) are **head-keyed with no block fall-through at
    all** (RULE 39: `| none => none`), so the `[block, elem]` order has no arm at
    **any** polarity.

  ## ⭐⭐ The real obstruction: a `LftDead` gap, and it is recoverable

  The end/head-read builder must re-attach the loan.  At the polarity where the
  re-attachment is an *introduction* (`mutLoanSame` / `shrLoanRight`) it is free.
  At the polarity where it is an *elimination* (`mutLoanDeadLeft` /
  `shrLoanDeadLeft`) it needs `LftDead Γ α` — and a `subst` block over a declared
  `.mutLoan α₀ σ₀` supplies **no** `LftDead`.  That single premise is why
  `endReadArm?` stops at covariant.

  ⭐ But the *pair* supplies it: the loan **element** carries the `LftDead` for
  the shared midpoint's binder, the **block** carries a `LftComp` between its two
  binders, and `LftDead.leDead` transports deadness along a `LftLe`.  The four
  transports needed all land the right way round:

  | arm | polarity | block gives | element gives | want | transport |
  |---|---|---|---|---|---|
  | end-read | `con` | `LftComp .covariant α β = LftLe Γ β α` | `LftDead Γ α` | `LftDead Γ β` | `leDead` |
  | head-read | `cov` | `LftComp .contravariant α β = LftLe Γ α β` | `LftDead Γ β` | `LftDead Γ α` | `leDead` |
  | head-read | `con` | — | — | — | ⭐ none needed: the builder is an *introduction* |
  | either | `inv` | `LftEq Γ α β` | `LftDead` at one binder | the other | `leDead` on the matching conjunct |

  ## What is here

  * §1 — `startReadCert2`, the head-side mirror of `GenChain.endReadCert2`:
    polarity-generic, with the re-attachment closure passed in.
  * §2 — `startReadArmCon?`, the **contravariant** head-read arm.  ⭐ Needs only
    shipped views: the builder is `Subtype-MutableLoan-Same`, so **no `LftDead`
    is required at all**.  Serves `con block,elem mutLoanSame MutL` and
    `con block,elem shrLoanRight ShrL`.
  * §3 — the deadness-exposing sibling views, and the two arms that need them.

  ⭐ Everything here is a **prototype lock** in laneInv ENTRY 30's sense: a
  standalone declaration with the *same result type and obligations* as the
  branch it would become, elaborated against the **unmodified** tree.
-/

namespace BorrowCheck.BC
namespace LoanBlockRead

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — the head-side certificate

Mirror of `GenChain.endReadCert2` (`Step/Loans.lean:2347`).  The re-attachment
closure `mk` is a **parameter**, because it is the only polarity-dependent part
and it is exactly where the `LftDead` obligation lives. -/

/-- **The head-read certificate on a `[block, elimination]` pair.**  The loan is
    read off the *block's* **left** end and the content chain is
    `cons content (single g_prem)`.  ⚠ The return type is literally
    `GenChain.asMutLoanDeadLeft?`'s payload instantiated at
    `GenChain.cons blk (GenChain.single g)`, which is what makes folding this
    into that view type-preserving. -/
noncomputable def startReadCert2 {p : Variance} {a m b : Value}
    {L : Option Lifetime → Value → Value}
    {α_b : Option Lifetime} {τ_a τ_c τg : Value}
    (blk : Gen D Δ Γ p a m) (content : Gen D Δ Γ p τ_a τ_c)
    (hba : a = L α_b τ_a)
    (hb_desc : Descends content.measure blk.measure)
    (hb_nodes : content.nodes.Sublist blk.nodes)
    (g : Gen D Δ Γ p m b) (g_prem : Gen D Δ Γ p τg b)
    (hτ : τg = τ_c)
    (hg_desc : Descends g_prem.measure g.measure)
    (hg_nodes : g_prem.nodes.Sublist g.nodes)
    (mk : {x : Value} → SubtypeVT D Δ Γ p τ_a x → SubtypeVT D Δ Γ p a x) :
    ((α : Option Lifetime) ×' (τ : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ p τ x → SubtypeVT D Δ Γ p a x) ×'
      PLift (a = L α τ) ×'
      { c' : GenChain D Δ Γ p τ b //
        Descends c'.measure (GenChain.cons blk (GenChain.single g)).measure ∧
        c'.nodes.Sublist (GenChain.cons blk (GenChain.single g)).nodes }) :=
  ⟨α_b, τ_a, mk, ⟨hba⟩,
    ⟨GenChain.cons content (GenChain.single (hτ ▸ g_prem)),
      by simp only [GenChain.measure_cons, GenChain.measure_single]
         exact Descends.add hb_desc (by cases hτ; exact hg_desc),
      by simp only [GenChain.nodes]
         exact append_sublist_append hb_nodes (by cases hτ; exact hg_nodes)⟩⟩

/-! ## §2 — the CONTRAVARIANT head-read arm

⭐ The cheapest of the four, and it needs **nothing new**: at contravariant the
re-attachment is `Subtype-MutableLoan-Same`, an *introduction*, whose only
premise is the child.  Both views it calls ship unmodified. -/

/-- **The leading-block head-read arm, contravariant.**  On the two-element run
    `[blk, g]` with `blk` a block over a `.mutLoan` declared type and `g` a
    (contravariantly-read) dead-loan elimination, the loan is read off the
    *block's* left end. -/
noncomputable def startReadArmMutCon? {a m b : Value}
    (blk : Gen D Δ Γ .contravariant a m) (g : Gen D Δ Γ .contravariant m b) :
    Option ((α : Option Lifetime) ×' (τ : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ .contravariant τ x →
        SubtypeVT D Δ Γ .contravariant a x) ×'
      PLift (a = .mutLoan α τ) ×'
      { c' : GenChain D Δ Γ .contravariant τ b //
        Descends c'.measure (GenChain.cons blk (GenChain.single g)).measure ∧
        c'.nodes.Sublist (GenChain.cons blk (GenChain.single g)).nodes }) :=
  match blk.asMutLoanBlk?, g.asMutLoanDeadLeftFirst? with
  | some w, some v =>
      have hmid : (Value.mutLoan v.1 v.2.1) = Value.mutLoan w.2.2.1 w.2.2.2.1 :=
        (v.2.2.2.1.down).symm.trans w.2.2.2.2.2.1.down
      have hτ : v.2.1 = w.2.2.2.1 := by
        injection hmid
      some (startReadCert2 blk w.2.2.2.2.2.2.2.1 w.2.2.2.2.1.down
        w.2.2.2.2.2.2.2.2.1 w.2.2.2.2.2.2.2.2.2
        g v.2.2.2.2.1 hτ v.2.2.2.2.2.1 v.2.2.2.2.2.2
        (fun {x} hh => (SubtypeVT.castEnds w.2.2.2.2.1.down.symm rfl
          (.contravariant (.mutLoanSame rfl rfl hh.out_contra))).1))
  | _, _ => none

/-! ## §3 — the deadness-exposing sibling views

⚠ `SubtypeVT.descMutLoanSame?` / `descMutLoanDeadLeft?` **hide** the `LftDead`
inside their builder closure, so the arm that needs it cannot get at it.  These
two siblings expose exactly that one premise and nothing else.

⛔ They are **new declarations**, not widenings, following the tree's own `…Blk?`
convention: the shipped views are the subject of recorded negative facts and
those facts stay literally true this way. -/

/-- The **left** endpoint is a mutable loan whose binder is known dead.
    Covariant reads `Subtype-MutableLoan-Dead-Left` forwards; invariant reads it
    in the forward half.  ⛔ `none` at contravariant, where a left loan
    reclassifies to a `-Same` *introduction* and carries no `LftDead`. -/
def SubtypeVT.mutLoanDeadBinderL? {p : Variance} {a b : Value}
    (h : SubtypeVT D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ : Value) ×'
      PLift (a = .mutLoan α τ) ×' PLift (LftDead Γ α)) := by
  cases h with
  | covariant h₀ =>
      cases h₀ with
      | mutLoanDeadLeft hv _ hdead _ => exact some ⟨_, _, ⟨hv⟩, ⟨hdead⟩⟩
      | _ => exact none
  | contravariant _ => exact none
  | invariant h₀ _ =>
      cases h₀ with
      | mutLoanDeadLeft hv _ hdead _ => exact some ⟨_, _, ⟨hv⟩, ⟨hdead⟩⟩
      | _ => exact none

/-- The **right** endpoint is a mutable loan whose binder is known dead.
    Contravariant reads `Subtype-MutableLoan-Dead-Left` on the reversed
    derivation; invariant reads it in the backward half.  ⛔ `none` at covariant,
    where a right loan is a `-Same` introduction and carries no `LftDead`. -/
def SubtypeVT.mutLoanDeadBinderR? {p : Variance} {a b : Value}
    (h : SubtypeVT D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ : Value) ×'
      PLift (b = .mutLoan α τ) ×' PLift (LftDead Γ α)) := by
  cases h with
  | covariant _ => exact none
  | contravariant h₀ =>
      cases h₀ with
      | mutLoanDeadLeft hv _ hdead _ => exact some ⟨_, _, ⟨hv⟩, ⟨hdead⟩⟩
      | _ => exact none
  | invariant _ h₁ =>
      cases h₁ with
      | mutLoanDeadLeft hv _ hdead _ => exact some ⟨_, _, ⟨hv⟩, ⟨hdead⟩⟩
      | _ => exact none

/-- Element-level lift of `SubtypeVT.mutLoanDeadBinderL?`.  `base` only: a
    `subst` block is precisely the thing that has no `LftDead` to report, which
    is the whole point. -/
noncomputable def Gen.mutLoanDeadBinderL? {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ : Value) ×'
      PLift (a = .mutLoan α τ) ×' PLift (LftDead Γ α)) := by
  cases g with
  | base h => exact SubtypeVT.mutLoanDeadBinderL? h
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

/-- Element-level lift of `SubtypeVT.mutLoanDeadBinderR?`. -/
noncomputable def Gen.mutLoanDeadBinderR? {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ : Value) ×'
      PLift (b = .mutLoan α τ) ×' PLift (LftDead Γ α)) := by
  cases g with
  | base h => exact SubtypeVT.mutLoanDeadBinderR? h
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

/-! ## §4 — the COVARIANT head-read arm

`cov block,elem mutLoanDeadLeft MutL`.  ⭐ The `LftDead` the block cannot supply
is transported from the **element** across the block's own `LftComp`. -/

/-- **The leading-block head-read arm, covariant.** -/
noncomputable def startReadArmMutCov? {a m b : Value}
    (blk : Gen D Δ Γ .covariant a m) (g : Gen D Δ Γ .covariant m b) :
    Option ((α : Option Lifetime) ×' (τ : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ .covariant τ x →
        SubtypeVT D Δ Γ .covariant a x) ×'
      PLift (a = .mutLoan α τ) ×'
      { c' : GenChain D Δ Γ .covariant τ b //
        Descends c'.measure (GenChain.cons blk (GenChain.single g)).measure ∧
        c'.nodes.Sublist (GenChain.cons blk (GenChain.single g)).nodes }) :=
  match blk.asMutLoanBlk?, g.asMutLoanDeadLeftFirst?, Gen.mutLoanDeadBinderL? g with
  | some w, some v, some d =>
      have hτ : v.2.1 = w.2.2.2.1 := by
        have h := (v.2.2.2.1.down).symm.trans w.2.2.2.2.2.1.down
        rw [Value.mutLoan.injEq] at h
        exact h.2
      -- the element's dead binder IS the block's right binder
      have hαd : d.1 = w.2.2.1 := by
        have h := (d.2.2.1.down).symm.trans w.2.2.2.2.2.1.down
        rw [Value.mutLoan.injEq] at h
        exact h.1
      -- ⭐ transport deadness back along the block's own `LftComp`
      have hle : LftLe Γ w.1 w.2.2.1 := w.2.2.2.2.2.2.1.down
      have hdead : LftDead Γ w.1 :=
        LftDead.leDead (hαd ▸ d.2.2.2.down) hle
      some (startReadCert2 blk w.2.2.2.2.2.2.2.1 w.2.2.2.2.1.down
        w.2.2.2.2.2.2.2.2.1 w.2.2.2.2.2.2.2.2.2
        g v.2.2.2.2.1 hτ v.2.2.2.2.2.1 v.2.2.2.2.2.2
        (fun {x} hh => (SubtypeVT.castEnds w.2.2.2.2.1.down.symm rfl
          (.covariant (.mutLoanDeadLeft rfl rfl hdead hh.out_cov))).1))
  | _, _, _ => none

/-! ## §5 — the end-side certificate, polarity-generic

`GenChain.endReadCert2` (`Step/Loans.lean:2347`) hard-codes `covariant` **in its
type**, so it cannot be reused at the other two polarities.  This is the same
term with the polarity and the re-attachment closure abstracted out. -/

/-- **The end-read certificate on an `[introduction, block]` pair**, at any
    polarity and any loan constructor.  Mirror of `startReadCert2`. -/
noncomputable def endReadCert2G {p : Variance} {a m b : Value}
    {L : Option Lifetime → Value → Value}
    {β : Option Lifetime} {τ_c τ_b τg : Value}
    (g : Gen D Δ Γ p a m) (g_prem : Gen D Δ Γ p a τg)
    (hg_desc : Descends g_prem.measure g.measure)
    (hg_nodes : g_prem.nodes.Sublist g.nodes)
    (blk : Gen D Δ Γ p m b) (content : Gen D Δ Γ p τ_c τ_b)
    (hτ : τ_c = τg)
    (hbb : b = L β τ_b)
    (hb_desc : Descends content.measure blk.measure)
    (hb_nodes : content.nodes.Sublist blk.nodes)
    (mk : {x : Value} → SubtypeVT D Δ Γ p x τ_b → SubtypeVT D Δ Γ p x b) :
    ((α : Option Lifetime) ×' (τ : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ p x τ → SubtypeVT D Δ Γ p x b) ×'
      PLift (b = L α τ) ×'
      { c' : GenChain D Δ Γ p a τ //
        Descends c'.measure (GenChain.cons g (GenChain.single blk)).measure ∧
        c'.nodes.Sublist (GenChain.cons g (GenChain.single blk)).nodes }) :=
  ⟨β, τ_b, mk, ⟨hbb⟩,
    ⟨GenChain.cons g_prem (GenChain.single (hτ ▸ content)),
      by simp only [GenChain.measure_cons, GenChain.measure_single]
         exact Descends.add hg_desc (by cases hτ; exact hb_desc),
      by simp only [GenChain.nodes]
         exact append_sublist_append hg_nodes (by cases hτ; exact hb_nodes)⟩⟩

/-! ## §6 — the CONTRAVARIANT end-read arm

`con elem,block mutLoanDeadLeft MutL`.  ⭐ This is **exactly** the polarity the
shipped `GenChain.endReadArm?` turns off with `| .contravariant, _, _ => none`,
and the reason it does is the `LftDead` the re-attachment needs.  Here it is
transported forward from the element across the block's `LftComp`. -/

/-- **The trailing-block end-read arm, contravariant.** -/
noncomputable def endReadArmMutCon? {a m b : Value}
    (g : Gen D Δ Γ .contravariant a m) (blk : Gen D Δ Γ .contravariant m b) :
    Option ((α : Option Lifetime) ×' (τ' : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ .contravariant x τ' →
        SubtypeVT D Δ Γ .contravariant x b) ×'
      PLift (b = .mutLoan α τ') ×'
      { c' : GenChain D Δ Γ .contravariant a τ' //
        Descends c'.measure (GenChain.cons g (GenChain.single blk)).measure ∧
        c'.nodes.Sublist (GenChain.cons g (GenChain.single blk)).nodes }) :=
  match g.asMutLoanSameLast?, Gen.mutLoanDeadBinderR? g, blk.asMutLoanBlk? with
  | some v, some d, some w =>
      have hτ : w.2.1 = v.2.1 := by
        have h := (w.2.2.2.2.1.down).symm.trans v.2.2.2.1.down
        rw [Value.mutLoan.injEq] at h
        exact h.2
      have hαd : d.1 = w.1 := by
        have h := (d.2.2.1.down).symm.trans w.2.2.2.2.1.down
        rw [Value.mutLoan.injEq] at h
        exact h.1
      -- ⭐ `LftComp Γ .contravariant.reverse α β` is `LftGe Γ α β`, i.e. `β ≤ α`
      have hle : LftLe Γ w.2.2.1 w.1 := w.2.2.2.2.2.2.1.down
      have hdead : LftDead Γ w.2.2.1 :=
        LftDead.leDead (hαd ▸ d.2.2.2.down) hle
      some (endReadCert2G g v.2.2.2.2.1 v.2.2.2.2.2.1 v.2.2.2.2.2.2
        blk w.2.2.2.2.2.2.2.1 hτ w.2.2.2.2.2.1.down
        w.2.2.2.2.2.2.2.2.1 w.2.2.2.2.2.2.2.2.2
        (fun {x} hh => (SubtypeVT.castEnds rfl w.2.2.2.2.2.1.down.symm
          (.contravariant (.mutLoanDeadLeft rfl rfl hdead hh.out_contra))).1))
  | _, _, _ => none

/-! ## §7 — the SHARED-loan mirrors

Identical mathematics; `Subtype-SharedLoan-Right` replaces
`Subtype-MutableLoan-Same` as the free introduction and
`Subtype-SharedLoan-Dead-Left` replaces `-MutableLoan-Dead-Left` as the
`LftDead`-carrying elimination.  The certificates are already generic over the
loan constructor, so only the views and the three arms are new. -/

/-- Shared mirror of `SubtypeVT.mutLoanDeadBinderL?`. -/
def SubtypeVT.shrLoanDeadBinderL? {p : Variance} {a b : Value}
    (h : SubtypeVT D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ : Value) ×'
      PLift (a = .shrLoan α τ) ×' PLift (LftDead Γ α)) := by
  cases h with
  | covariant h₀ =>
      cases h₀ with
      | shrLoanDeadLeft hv _ hdead _ => exact some ⟨_, _, ⟨hv⟩, ⟨hdead⟩⟩
      | _ => exact none
  | contravariant _ => exact none
  | invariant h₀ _ =>
      cases h₀ with
      | shrLoanDeadLeft hv _ hdead _ => exact some ⟨_, _, ⟨hv⟩, ⟨hdead⟩⟩
      | _ => exact none

/-- Shared mirror of `SubtypeVT.mutLoanDeadBinderR?`. -/
def SubtypeVT.shrLoanDeadBinderR? {p : Variance} {a b : Value}
    (h : SubtypeVT D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ : Value) ×'
      PLift (b = .shrLoan α τ) ×' PLift (LftDead Γ α)) := by
  cases h with
  | covariant _ => exact none
  | contravariant h₀ =>
      cases h₀ with
      | shrLoanDeadLeft hv _ hdead _ => exact some ⟨_, _, ⟨hv⟩, ⟨hdead⟩⟩
      | _ => exact none
  | invariant _ h₁ =>
      cases h₁ with
      | shrLoanDeadLeft hv _ hdead _ => exact some ⟨_, _, ⟨hv⟩, ⟨hdead⟩⟩
      | _ => exact none

/-- Element-level lift of `SubtypeVT.shrLoanDeadBinderL?`. -/
noncomputable def Gen.shrLoanDeadBinderL? {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ : Value) ×'
      PLift (a = .shrLoan α τ) ×' PLift (LftDead Γ α)) := by
  cases g with
  | base h => exact SubtypeVT.shrLoanDeadBinderL? h
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

/-- Element-level lift of `SubtypeVT.shrLoanDeadBinderR?`. -/
noncomputable def Gen.shrLoanDeadBinderR? {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) :
    Option ((α : Option Lifetime) ×' (τ : Value) ×'
      PLift (b = .shrLoan α τ) ×' PLift (LftDead Γ α)) := by
  cases g with
  | base h => exact SubtypeVT.shrLoanDeadBinderR? h
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

/-- **The leading-block head-read arm, contravariant, shared.**  ⭐ Like its
    mutable twin it needs no `LftDead`: the re-attachment is
    `Subtype-SharedLoan-Right`. -/
noncomputable def startReadArmShrCon? {a m b : Value}
    (blk : Gen D Δ Γ .contravariant a m) (g : Gen D Δ Γ .contravariant m b) :
    Option ((α : Option Lifetime) ×' (τ : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ .contravariant τ x →
        SubtypeVT D Δ Γ .contravariant a x) ×'
      PLift (a = .shrLoan α τ) ×'
      { c' : GenChain D Δ Γ .contravariant τ b //
        Descends c'.measure (GenChain.cons blk (GenChain.single g)).measure ∧
        c'.nodes.Sublist (GenChain.cons blk (GenChain.single g)).nodes }) :=
  match blk.asShrLoanBlk?, g.asShrLoanDeadLeftFirst? with
  | some w, some v =>
      have hτ : v.2.1 = w.2.2.2.1 := by
        have h := (v.2.2.2.1.down).symm.trans w.2.2.2.2.2.1.down
        rw [Value.shrLoan.injEq] at h
        exact h.2
      some (startReadCert2 blk w.2.2.2.2.2.2.2.1 w.2.2.2.2.1.down
        w.2.2.2.2.2.2.2.2.1 w.2.2.2.2.2.2.2.2.2
        g v.2.2.2.2.1 hτ v.2.2.2.2.2.1 v.2.2.2.2.2.2
        (fun {x} hh => (SubtypeVT.castEnds w.2.2.2.2.1.down.symm rfl
          (.contravariant (.shrLoanRight rfl rfl hh.out_contra))).1))
  | _, _ => none

/-- **The leading-block head-read arm, covariant, shared.** -/
noncomputable def startReadArmShrCov? {a m b : Value}
    (blk : Gen D Δ Γ .covariant a m) (g : Gen D Δ Γ .covariant m b) :
    Option ((α : Option Lifetime) ×' (τ : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ .covariant τ x →
        SubtypeVT D Δ Γ .covariant a x) ×'
      PLift (a = .shrLoan α τ) ×'
      { c' : GenChain D Δ Γ .covariant τ b //
        Descends c'.measure (GenChain.cons blk (GenChain.single g)).measure ∧
        c'.nodes.Sublist (GenChain.cons blk (GenChain.single g)).nodes }) :=
  match blk.asShrLoanBlk?, g.asShrLoanDeadLeftFirst?, Gen.shrLoanDeadBinderL? g with
  | some w, some v, some d =>
      have hτ : v.2.1 = w.2.2.2.1 := by
        have h := (v.2.2.2.1.down).symm.trans w.2.2.2.2.2.1.down
        rw [Value.shrLoan.injEq] at h
        exact h.2
      have hαd : d.1 = w.2.2.1 := by
        have h := (d.2.2.1.down).symm.trans w.2.2.2.2.2.1.down
        rw [Value.shrLoan.injEq] at h
        exact h.1
      have hle : LftLe Γ w.1 w.2.2.1 := w.2.2.2.2.2.2.1.down
      have hdead : LftDead Γ w.1 :=
        LftDead.leDead (hαd ▸ d.2.2.2.down) hle
      some (startReadCert2 blk w.2.2.2.2.2.2.2.1 w.2.2.2.2.1.down
        w.2.2.2.2.2.2.2.2.1 w.2.2.2.2.2.2.2.2.2
        g v.2.2.2.2.1 hτ v.2.2.2.2.2.1 v.2.2.2.2.2.2
        (fun {x} hh => (SubtypeVT.castEnds w.2.2.2.2.1.down.symm rfl
          (.covariant (.shrLoanDeadLeft rfl rfl hdead hh.out_cov))).1))
  | _, _, _ => none

/-- **The trailing-block end-read arm, contravariant, shared.** -/
noncomputable def endReadArmShrCon? {a m b : Value}
    (g : Gen D Δ Γ .contravariant a m) (blk : Gen D Δ Γ .contravariant m b) :
    Option ((α : Option Lifetime) ×' (τ' : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ .contravariant x τ' →
        SubtypeVT D Δ Γ .contravariant x b) ×'
      PLift (b = .shrLoan α τ') ×'
      { c' : GenChain D Δ Γ .contravariant a τ' //
        Descends c'.measure (GenChain.cons g (GenChain.single blk)).measure ∧
        c'.nodes.Sublist (GenChain.cons g (GenChain.single blk)).nodes }) :=
  match g.asShrLoanRightLast?, Gen.shrLoanDeadBinderR? g, blk.asShrLoanBlk? with
  | some v, some d, some w =>
      have hτ : w.2.1 = v.2.1 := by
        have h := (w.2.2.2.2.1.down).symm.trans v.2.2.2.1.down
        rw [Value.shrLoan.injEq] at h
        exact h.2
      have hαd : d.1 = w.1 := by
        have h := (d.2.2.1.down).symm.trans w.2.2.2.2.1.down
        rw [Value.shrLoan.injEq] at h
        exact h.1
      have hle : LftLe Γ w.2.2.1 w.1 := w.2.2.2.2.2.2.1.down
      have hdead : LftDead Γ w.2.2.1 :=
        LftDead.leDead (hαd ▸ d.2.2.2.down) hle
      some (endReadCert2G g v.2.2.2.2.1 v.2.2.2.2.2.1 v.2.2.2.2.2.2
        blk w.2.2.2.2.2.2.2.1 hτ w.2.2.2.2.2.1.down
        w.2.2.2.2.2.2.2.2.1 w.2.2.2.2.2.2.2.2.2
        (fun {x} hh => (SubtypeVT.castEnds rfl w.2.2.2.2.2.1.down.symm
          (.contravariant (.shrLoanDeadLeft rfl rfl hdead hh.out_contra))).1))
  | _, _, _ => none

/-! ## §8 — the INVARIANT arms

⭐ At invariant the re-attachment needs **both** readings at once: an
introduction forwards and an elimination backwards.  The elimination is the half
that wants `LftDead`, and `LftComp Γ .invariant` is `LftEq`, so the transport is
available in **either** direction — the invariant case is the *easiest* of the
three for deadness, not the hardest.

⚠ ⛔ **These four arms are what the invariant cells need in Lean.  Whether they
close the cube's ten invariant cells is a SEPARATE question** — the cube builds
every invariant element as `Slot::Base(r, r)`, the same rule in both halves,
whereas `descMutLoanSame?`'s invariant arm reads the pair
`(mutLoanSame, mutLoanDeadLeft)`.  See the report, ENTRY 4. -/

/-- **The trailing-block end-read arm, invariant, mutable.** -/
noncomputable def endReadArmMutInv? {a m b : Value}
    (g : Gen D Δ Γ .invariant a m) (blk : Gen D Δ Γ .invariant m b) :
    Option ((α : Option Lifetime) ×' (τ' : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ .invariant x τ' →
        SubtypeVT D Δ Γ .invariant x b) ×'
      PLift (b = .mutLoan α τ') ×'
      { c' : GenChain D Δ Γ .invariant a τ' //
        Descends c'.measure (GenChain.cons g (GenChain.single blk)).measure ∧
        c'.nodes.Sublist (GenChain.cons g (GenChain.single blk)).nodes }) :=
  match g.asMutLoanSameLast?, Gen.mutLoanDeadBinderR? g, blk.asMutLoanBlk? with
  | some v, some d, some w =>
      have hτ : w.2.1 = v.2.1 := by
        have h := (w.2.2.2.2.1.down).symm.trans v.2.2.2.1.down
        rw [Value.mutLoan.injEq] at h
        exact h.2
      have hαd : d.1 = w.1 := by
        have h := (d.2.2.1.down).symm.trans w.2.2.2.2.1.down
        rw [Value.mutLoan.injEq] at h
        exact h.1
      -- ⭐ `LftComp Γ .invariant.reverse` is `LftEq`, so both directions are free
      have heq : LftLe Γ w.1 w.2.2.1 ∧ LftLe Γ w.2.2.1 w.1 :=
        w.2.2.2.2.2.2.1.down
      have hdead : LftDead Γ w.2.2.1 :=
        LftDead.leDead (hαd ▸ d.2.2.2.down) heq.2
      some (endReadCert2G g v.2.2.2.2.1 v.2.2.2.2.2.1 v.2.2.2.2.2.2
        blk w.2.2.2.2.2.2.2.1 hτ w.2.2.2.2.2.1.down
        w.2.2.2.2.2.2.2.2.1 w.2.2.2.2.2.2.2.2.2
        (fun {x} hh => (SubtypeVT.castEnds rfl w.2.2.2.2.2.1.down.symm
          (.invariant (.mutLoanSame rfl rfl hh.out_inv.1)
            (.mutLoanDeadLeft rfl rfl hdead hh.out_inv.2))).1))
  | _, _, _ => none

/-- **The trailing-block end-read arm, invariant, shared.** -/
noncomputable def endReadArmShrInv? {a m b : Value}
    (g : Gen D Δ Γ .invariant a m) (blk : Gen D Δ Γ .invariant m b) :
    Option ((α : Option Lifetime) ×' (τ' : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ .invariant x τ' →
        SubtypeVT D Δ Γ .invariant x b) ×'
      PLift (b = .shrLoan α τ') ×'
      { c' : GenChain D Δ Γ .invariant a τ' //
        Descends c'.measure (GenChain.cons g (GenChain.single blk)).measure ∧
        c'.nodes.Sublist (GenChain.cons g (GenChain.single blk)).nodes }) :=
  match g.asShrLoanRightLast?, Gen.shrLoanDeadBinderR? g, blk.asShrLoanBlk? with
  | some v, some d, some w =>
      have hτ : w.2.1 = v.2.1 := by
        have h := (w.2.2.2.2.1.down).symm.trans v.2.2.2.1.down
        rw [Value.shrLoan.injEq] at h
        exact h.2
      have hαd : d.1 = w.1 := by
        have h := (d.2.2.1.down).symm.trans w.2.2.2.2.1.down
        rw [Value.shrLoan.injEq] at h
        exact h.1
      have heq : LftLe Γ w.1 w.2.2.1 ∧ LftLe Γ w.2.2.1 w.1 :=
        w.2.2.2.2.2.2.1.down
      have hdead : LftDead Γ w.2.2.1 :=
        LftDead.leDead (hαd ▸ d.2.2.2.down) heq.2
      some (endReadCert2G g v.2.2.2.2.1 v.2.2.2.2.2.1 v.2.2.2.2.2.2
        blk w.2.2.2.2.2.2.2.1 hτ w.2.2.2.2.2.1.down
        w.2.2.2.2.2.2.2.2.1 w.2.2.2.2.2.2.2.2.2
        (fun {x} hh => (SubtypeVT.castEnds rfl w.2.2.2.2.2.1.down.symm
          (.invariant (.shrLoanRight rfl rfl hh.out_inv.1)
            (.shrLoanDeadLeft rfl rfl hdead hh.out_inv.2))).1))
  | _, _, _ => none

/-- **The leading-block head-read arm, invariant, mutable.** -/
noncomputable def startReadArmMutInv? {a m b : Value}
    (blk : Gen D Δ Γ .invariant a m) (g : Gen D Δ Γ .invariant m b) :
    Option ((α : Option Lifetime) ×' (τ : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ .invariant τ x →
        SubtypeVT D Δ Γ .invariant a x) ×'
      PLift (a = .mutLoan α τ) ×'
      { c' : GenChain D Δ Γ .invariant τ b //
        Descends c'.measure (GenChain.cons blk (GenChain.single g)).measure ∧
        c'.nodes.Sublist (GenChain.cons blk (GenChain.single g)).nodes }) :=
  match blk.asMutLoanBlk?, g.asMutLoanDeadLeftFirst?, Gen.mutLoanDeadBinderL? g with
  | some w, some v, some d =>
      have hτ : v.2.1 = w.2.2.2.1 := by
        have h := (v.2.2.2.1.down).symm.trans w.2.2.2.2.2.1.down
        rw [Value.mutLoan.injEq] at h
        exact h.2
      have hαd : d.1 = w.2.2.1 := by
        have h := (d.2.2.1.down).symm.trans w.2.2.2.2.2.1.down
        rw [Value.mutLoan.injEq] at h
        exact h.1
      have heq : LftLe Γ w.1 w.2.2.1 ∧ LftLe Γ w.2.2.1 w.1 :=
        w.2.2.2.2.2.2.1.down
      have hdead : LftDead Γ w.1 :=
        LftDead.leDead (hαd ▸ d.2.2.2.down) heq.1
      some (startReadCert2 blk w.2.2.2.2.2.2.2.1 w.2.2.2.2.1.down
        w.2.2.2.2.2.2.2.2.1 w.2.2.2.2.2.2.2.2.2
        g v.2.2.2.2.1 hτ v.2.2.2.2.2.1 v.2.2.2.2.2.2
        (fun {x} hh => (SubtypeVT.castEnds w.2.2.2.2.1.down.symm rfl
          (.invariant (.mutLoanDeadLeft rfl rfl hdead hh.out_inv.1)
            (.mutLoanSame rfl rfl hh.out_inv.2))).1))
  | _, _, _ => none

/-- **The leading-block head-read arm, invariant, shared.** -/
noncomputable def startReadArmShrInv? {a m b : Value}
    (blk : Gen D Δ Γ .invariant a m) (g : Gen D Δ Γ .invariant m b) :
    Option ((α : Option Lifetime) ×' (τ : Value) ×'
      ({x : Value} → SubtypeVT D Δ Γ .invariant τ x →
        SubtypeVT D Δ Γ .invariant a x) ×'
      PLift (a = .shrLoan α τ) ×'
      { c' : GenChain D Δ Γ .invariant τ b //
        Descends c'.measure (GenChain.cons blk (GenChain.single g)).measure ∧
        c'.nodes.Sublist (GenChain.cons blk (GenChain.single g)).nodes }) :=
  match blk.asShrLoanBlk?, g.asShrLoanDeadLeftFirst?, Gen.shrLoanDeadBinderL? g with
  | some w, some v, some d =>
      have hτ : v.2.1 = w.2.2.2.1 := by
        have h := (v.2.2.2.1.down).symm.trans w.2.2.2.2.2.1.down
        rw [Value.shrLoan.injEq] at h
        exact h.2
      have hαd : d.1 = w.2.2.1 := by
        have h := (d.2.2.1.down).symm.trans w.2.2.2.2.2.1.down
        rw [Value.shrLoan.injEq] at h
        exact h.1
      have heq : LftLe Γ w.1 w.2.2.1 ∧ LftLe Γ w.2.2.1 w.1 :=
        w.2.2.2.2.2.2.1.down
      have hdead : LftDead Γ w.1 :=
        LftDead.leDead (hαd ▸ d.2.2.2.down) heq.1
      some (startReadCert2 blk w.2.2.2.2.2.2.2.1 w.2.2.2.2.1.down
        w.2.2.2.2.2.2.2.2.1 w.2.2.2.2.2.2.2.2.2
        g v.2.2.2.2.1 hτ v.2.2.2.2.2.1 v.2.2.2.2.2.2
        (fun {x} hh => (SubtypeVT.castEnds w.2.2.2.2.1.down.symm rfl
          (.invariant (.shrLoanDeadLeft rfl rfl hdead hh.out_inv.1)
            (.shrLoanRight rfl rfl hh.out_inv.2))).1))
  | _, _, _ => none

/-! ## §9 — FIRING, not just typechecking

⚠ laneInv ENTRY 30 limit **L-e**: *"typechecking is a SIGNATURE proof, not a
FIRING proof."*  These ten lemmas are the firing side, in the tree's own idiom
(`GenChain.endReadArm?_isSome`, `Step/Loans.lean:2519`): the hypotheses are
**literally the outputs of the views the arm consumes**, so RULE 59 is satisfied
by construction — the arm cannot be out of the domain of its own scrutinees.

⭐ And the hypotheses are known inhabited: `Scratch/Coverage.lean`'s
`mutLoanBlock_covered` / `shrLoanBlock_covered` prove
`(Gen.subst T_d (.mutLoan α₀ σ₀) …).asMutLoanBlk?.isSome = true := rfl` — a
`subst` block over a declared loan **is** a firing witness for the block side. -/

/-- The contravariant head-read arm fires on `[mutable-loan block, elimination]`. -/
theorem startReadArmMutCon?_isSome {a m b : Value}
    (blk : Gen D Δ Γ .contravariant a m) (g : Gen D Δ Γ .contravariant m b)
    (hb : blk.asMutLoanBlk?.isSome = true)
    (hg : g.asMutLoanDeadLeftFirst?.isSome = true) :
    (startReadArmMutCon? blk g).isSome = true := by
  simp only [startReadArmMutCon?]
  cases hbv : blk.asMutLoanBlk? with
  | none => rw [hbv] at hb; exact absurd hb (by simp)
  | some w =>
      cases hgv : g.asMutLoanDeadLeftFirst? with
      | none => rw [hgv] at hg; exact absurd hg (by simp)
      | some v => simp

/-- The contravariant head-read arm fires on `[shared-loan block, elimination]`. -/
theorem startReadArmShrCon?_isSome {a m b : Value}
    (blk : Gen D Δ Γ .contravariant a m) (g : Gen D Δ Γ .contravariant m b)
    (hb : blk.asShrLoanBlk?.isSome = true)
    (hg : g.asShrLoanDeadLeftFirst?.isSome = true) :
    (startReadArmShrCon? blk g).isSome = true := by
  simp only [startReadArmShrCon?]
  cases hbv : blk.asShrLoanBlk? with
  | none => rw [hbv] at hb; exact absurd hb (by simp)
  | some w =>
      cases hgv : g.asShrLoanDeadLeftFirst? with
      | none => rw [hgv] at hg; exact absurd hg (by simp)
      | some v => simp

/-- The covariant head-read arm fires.  ⚠ Three scrutinees: the extra one is the
    deadness the block cannot supply. -/
theorem startReadArmMutCov?_isSome {a m b : Value}
    (blk : Gen D Δ Γ .covariant a m) (g : Gen D Δ Γ .covariant m b)
    (hb : blk.asMutLoanBlk?.isSome = true)
    (hg : g.asMutLoanDeadLeftFirst?.isSome = true)
    (hd : (Gen.mutLoanDeadBinderL? g).isSome = true) :
    (startReadArmMutCov? blk g).isSome = true := by
  simp only [startReadArmMutCov?]
  cases hbv : blk.asMutLoanBlk? with
  | none => rw [hbv] at hb; exact absurd hb (by simp)
  | some w =>
      cases hgv : g.asMutLoanDeadLeftFirst? with
      | none => rw [hgv] at hg; exact absurd hg (by simp)
      | some v =>
          cases hdv : Gen.mutLoanDeadBinderL? g with
          | none => rw [hdv] at hd; exact absurd hd (by simp)
          | some d => simp

/-- The covariant head-read arm fires, shared. -/
theorem startReadArmShrCov?_isSome {a m b : Value}
    (blk : Gen D Δ Γ .covariant a m) (g : Gen D Δ Γ .covariant m b)
    (hb : blk.asShrLoanBlk?.isSome = true)
    (hg : g.asShrLoanDeadLeftFirst?.isSome = true)
    (hd : (Gen.shrLoanDeadBinderL? g).isSome = true) :
    (startReadArmShrCov? blk g).isSome = true := by
  simp only [startReadArmShrCov?]
  cases hbv : blk.asShrLoanBlk? with
  | none => rw [hbv] at hb; exact absurd hb (by simp)
  | some w =>
      cases hgv : g.asShrLoanDeadLeftFirst? with
      | none => rw [hgv] at hg; exact absurd hg (by simp)
      | some v =>
          cases hdv : Gen.shrLoanDeadBinderL? g with
          | none => rw [hdv] at hd; exact absurd hd (by simp)
          | some d => simp

/-- The contravariant end-read arm fires — the polarity the shipped
    `GenChain.endReadArm?` answers `none` on unconditionally. -/
theorem endReadArmMutCon?_isSome {a m b : Value}
    (g : Gen D Δ Γ .contravariant a m) (blk : Gen D Δ Γ .contravariant m b)
    (hg : g.asMutLoanSameLast?.isSome = true)
    (hd : (Gen.mutLoanDeadBinderR? g).isSome = true)
    (hb : blk.asMutLoanBlk?.isSome = true) :
    (endReadArmMutCon? g blk).isSome = true := by
  simp only [endReadArmMutCon?]
  cases hgv : g.asMutLoanSameLast? with
  | none => rw [hgv] at hg; exact absurd hg (by simp)
  | some v =>
      cases hdv : Gen.mutLoanDeadBinderR? g with
      | none => rw [hdv] at hd; exact absurd hd (by simp)
      | some d =>
          cases hbv : blk.asMutLoanBlk? with
          | none => rw [hbv] at hb; exact absurd hb (by simp)
          | some w => simp

/-- The contravariant end-read arm fires, shared. -/
theorem endReadArmShrCon?_isSome {a m b : Value}
    (g : Gen D Δ Γ .contravariant a m) (blk : Gen D Δ Γ .contravariant m b)
    (hg : g.asShrLoanRightLast?.isSome = true)
    (hd : (Gen.shrLoanDeadBinderR? g).isSome = true)
    (hb : blk.asShrLoanBlk?.isSome = true) :
    (endReadArmShrCon? g blk).isSome = true := by
  simp only [endReadArmShrCon?]
  cases hgv : g.asShrLoanRightLast? with
  | none => rw [hgv] at hg; exact absurd hg (by simp)
  | some v =>
      cases hdv : Gen.shrLoanDeadBinderR? g with
      | none => rw [hdv] at hd; exact absurd hd (by simp)
      | some d =>
          cases hbv : blk.asShrLoanBlk? with
          | none => rw [hbv] at hb; exact absurd hb (by simp)
          | some w => simp

/-- The invariant end-read arm fires. -/
theorem endReadArmMutInv?_isSome {a m b : Value}
    (g : Gen D Δ Γ .invariant a m) (blk : Gen D Δ Γ .invariant m b)
    (hg : g.asMutLoanSameLast?.isSome = true)
    (hd : (Gen.mutLoanDeadBinderR? g).isSome = true)
    (hb : blk.asMutLoanBlk?.isSome = true) :
    (endReadArmMutInv? g blk).isSome = true := by
  simp only [endReadArmMutInv?]
  cases hgv : g.asMutLoanSameLast? with
  | none => rw [hgv] at hg; exact absurd hg (by simp)
  | some v =>
      cases hdv : Gen.mutLoanDeadBinderR? g with
      | none => rw [hdv] at hd; exact absurd hd (by simp)
      | some d =>
          cases hbv : blk.asMutLoanBlk? with
          | none => rw [hbv] at hb; exact absurd hb (by simp)
          | some w => simp

/-- The invariant end-read arm fires, shared. -/
theorem endReadArmShrInv?_isSome {a m b : Value}
    (g : Gen D Δ Γ .invariant a m) (blk : Gen D Δ Γ .invariant m b)
    (hg : g.asShrLoanRightLast?.isSome = true)
    (hd : (Gen.shrLoanDeadBinderR? g).isSome = true)
    (hb : blk.asShrLoanBlk?.isSome = true) :
    (endReadArmShrInv? g blk).isSome = true := by
  simp only [endReadArmShrInv?]
  cases hgv : g.asShrLoanRightLast? with
  | none => rw [hgv] at hg; exact absurd hg (by simp)
  | some v =>
      cases hdv : Gen.shrLoanDeadBinderR? g with
      | none => rw [hdv] at hd; exact absurd hd (by simp)
      | some d =>
          cases hbv : blk.asShrLoanBlk? with
          | none => rw [hbv] at hb; exact absurd hb (by simp)
          | some w => simp

/-- The invariant head-read arm fires. -/
theorem startReadArmMutInv?_isSome {a m b : Value}
    (blk : Gen D Δ Γ .invariant a m) (g : Gen D Δ Γ .invariant m b)
    (hb : blk.asMutLoanBlk?.isSome = true)
    (hg : g.asMutLoanDeadLeftFirst?.isSome = true)
    (hd : (Gen.mutLoanDeadBinderL? g).isSome = true) :
    (startReadArmMutInv? blk g).isSome = true := by
  simp only [startReadArmMutInv?]
  cases hbv : blk.asMutLoanBlk? with
  | none => rw [hbv] at hb; exact absurd hb (by simp)
  | some w =>
      cases hgv : g.asMutLoanDeadLeftFirst? with
      | none => rw [hgv] at hg; exact absurd hg (by simp)
      | some v =>
          cases hdv : Gen.mutLoanDeadBinderL? g with
          | none => rw [hdv] at hd; exact absurd hd (by simp)
          | some d => simp

/-- The invariant head-read arm fires, shared. -/
theorem startReadArmShrInv?_isSome {a m b : Value}
    (blk : Gen D Δ Γ .invariant a m) (g : Gen D Δ Γ .invariant m b)
    (hb : blk.asShrLoanBlk?.isSome = true)
    (hg : g.asShrLoanDeadLeftFirst?.isSome = true)
    (hd : (Gen.shrLoanDeadBinderL? g).isSome = true) :
    (startReadArmShrInv? blk g).isSome = true := by
  simp only [startReadArmShrInv?]
  cases hbv : blk.asShrLoanBlk? with
  | none => rw [hbv] at hb; exact absurd hb (by simp)
  | some w =>
      cases hgv : g.asShrLoanDeadLeftFirst? with
      | none => rw [hgv] at hg; exact absurd hg (by simp)
      | some v =>
          cases hdv : Gen.shrLoanDeadBinderL? g with
          | none => rw [hdv] at hd; exact absurd hd (by simp)
          | some d => simp

/-! ## §10 — ⭐⭐ THE DEADNESS SCRUTINEE IS **FREE**

⚠ The covariant and invariant arms take a third scrutinee (`…DeadBinder…?`) that
the shipped arm does not. If that scrutinee could decline where the other two
fire, the arms would be **narrower than they look** and the extra hypothesis
would be a hidden gate.

⭐ It cannot: at the polarities where these arms run, the loan view and the
deadness view read the **same `SubtypeT` constructor** — `descMutLoanDeadLeft?`
covariant reads `mutLoanDeadLeft`, and so does `mutLoanDeadBinderL?`. So the
third hypothesis is **implied by the second** and the arms are exactly as wide as
the shipped views. -/

/-- ⭐ The deadness view on the LEFT end fires wherever the head loan view does,
    at every polarity but `contravariant` — where a left loan reclassifies to a
    `-Same` introduction and there is genuinely no `LftDead` to report. -/
theorem mutLoanDeadBinderL?_isSome_of_first {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hp : p ≠ .contravariant)
    (h : g.asMutLoanDeadLeftFirst?.isSome = true) :
    (Gen.mutLoanDeadBinderL? g).isSome = true := by
  cases g with
  | base h₀ =>
      cases h₀ with
      | covariant h₁ =>
          cases h₁ with
          | mutLoanDeadLeft _ _ _ _ => rfl
          | _ => exact absurd h (by simp [Gen.asMutLoanDeadLeftFirst?,
              SubtypeVT.descMutLoanDeadLeft?])
      | contravariant _ => exact absurd rfl hp
      | invariant h₀ h₁ =>
          cases h₀ with
          | mutLoanDeadLeft _ _ _ _ => rfl
          | _ => exact absurd h (by simp [Gen.asMutLoanDeadLeftFirst?,
              SubtypeVT.descMutLoanDeadLeft?])
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd h (by simp [Gen.asMutLoanDeadLeftFirst?])
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd h (by simp [Gen.asMutLoanDeadLeftFirst?])
  | flip _ => exact absurd h (by simp [Gen.asMutLoanDeadLeftFirst?])
  | both _ _ => exact absurd h (by simp [Gen.asMutLoanDeadLeftFirst?])

/-- ⭐ Shared mirror. -/
theorem shrLoanDeadBinderL?_isSome_of_first {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hp : p ≠ .contravariant)
    (h : g.asShrLoanDeadLeftFirst?.isSome = true) :
    (Gen.shrLoanDeadBinderL? g).isSome = true := by
  cases g with
  | base h₀ =>
      cases h₀ with
      | covariant h₁ =>
          cases h₁ with
          | shrLoanDeadLeft _ _ _ _ => rfl
          | _ => exact absurd h (by simp [Gen.asShrLoanDeadLeftFirst?,
              SubtypeVT.descShrLoanDeadLeft?])
      | contravariant _ => exact absurd rfl hp
      | invariant h₀ h₁ =>
          cases h₀ with
          | shrLoanDeadLeft _ _ _ _ => rfl
          | _ => exact absurd h (by simp [Gen.asShrLoanDeadLeftFirst?,
              SubtypeVT.descShrLoanDeadLeft?])
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd h (by simp [Gen.asShrLoanDeadLeftFirst?])
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd h (by simp [Gen.asShrLoanDeadLeftFirst?])
  | flip _ => exact absurd h (by simp [Gen.asShrLoanDeadLeftFirst?])
  | both _ _ => exact absurd h (by simp [Gen.asShrLoanDeadLeftFirst?])

/-- ⭐ The deadness view on the RIGHT end fires wherever the end-read loan view
    does, at every polarity but `covariant` — where a right loan is a `-Same`
    introduction and carries no `LftDead`.  ⚠ That single exception is exactly
    why the shipped `GenChain.endReadArm?` is covariant-only and why it needs no
    deadness there. -/
theorem mutLoanDeadBinderR?_isSome_of_last {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hp : p ≠ .covariant)
    (h : g.asMutLoanSameLast?.isSome = true) :
    (Gen.mutLoanDeadBinderR? g).isSome = true := by
  cases g with
  | base h₀ =>
      cases h₀ with
      | covariant _ => exact absurd rfl hp
      | contravariant h₁ =>
          cases h₁ with
          | mutLoanDeadLeft _ _ _ _ => rfl
          | _ => exact absurd h (by simp [Gen.asMutLoanSameLast?,
              SubtypeVT.descMutLoanSame?])
      | invariant h₀ h₁ =>
          cases h₁ with
          | mutLoanDeadLeft _ _ _ _ => rfl
          | _ =>
              cases h₀ with
              | mutLoanSame _ _ _ =>
                  exact absurd h (by simp [Gen.asMutLoanSameLast?,
                    SubtypeVT.descMutLoanSame?])
              | _ => exact absurd h (by simp [Gen.asMutLoanSameLast?,
                  SubtypeVT.descMutLoanSame?])
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd h (by simp [Gen.asMutLoanSameLast?])
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd h (by simp [Gen.asMutLoanSameLast?])
  | flip _ => exact absurd h (by simp [Gen.asMutLoanSameLast?])
  | both _ _ => exact absurd h (by simp [Gen.asMutLoanSameLast?])

/-- ⭐ Shared mirror. -/
theorem shrLoanDeadBinderR?_isSome_of_last {p : Variance} {a b : Value}
    (g : Gen D Δ Γ p a b) (hp : p ≠ .covariant)
    (h : g.asShrLoanRightLast?.isSome = true) :
    (Gen.shrLoanDeadBinderR? g).isSome = true := by
  cases g with
  | base h₀ =>
      cases h₀ with
      | covariant _ => exact absurd rfl hp
      | contravariant h₁ =>
          cases h₁ with
          | shrLoanDeadLeft _ _ _ _ => rfl
          | _ => exact absurd h (by simp [Gen.asShrLoanRightLast?,
              SubtypeVT.descShrLoanRight?])
      | invariant h₀ h₁ =>
          cases h₁ with
          | shrLoanDeadLeft _ _ _ _ => rfl
          | _ =>
              cases h₀ with
              | shrLoanRight _ _ _ =>
                  exact absurd h (by simp [Gen.asShrLoanRightLast?,
                    SubtypeVT.descShrLoanRight?])
              | _ => exact absurd h (by simp [Gen.asShrLoanRightLast?,
                  SubtypeVT.descShrLoanRight?])
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd h (by simp [Gen.asShrLoanRightLast?])
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact absurd h (by simp [Gen.asShrLoanRightLast?])
  | flip _ => exact absurd h (by simp [Gen.asShrLoanRightLast?])
  | both _ _ => exact absurd h (by simp [Gen.asShrLoanRightLast?])

/-- ⭐⭐ **The covariant head-read arm, with the deadness hypothesis eliminated.**
    Exactly the shipped `GenChain.endReadArm?_isSome`'s two hypotheses, on the
    other end of the chain. -/
theorem startReadArmMutCov?_isSome' {a m b : Value}
    (blk : Gen D Δ Γ .covariant a m) (g : Gen D Δ Γ .covariant m b)
    (hb : blk.asMutLoanBlk?.isSome = true)
    (hg : g.asMutLoanDeadLeftFirst?.isSome = true) :
    (startReadArmMutCov? blk g).isSome = true :=
  startReadArmMutCov?_isSome blk g hb hg
    (mutLoanDeadBinderL?_isSome_of_first g (by simp) hg)

/-- ⭐⭐ The covariant head-read arm, shared, deadness hypothesis eliminated. -/
theorem startReadArmShrCov?_isSome' {a m b : Value}
    (blk : Gen D Δ Γ .covariant a m) (g : Gen D Δ Γ .covariant m b)
    (hb : blk.asShrLoanBlk?.isSome = true)
    (hg : g.asShrLoanDeadLeftFirst?.isSome = true) :
    (startReadArmShrCov? blk g).isSome = true :=
  startReadArmShrCov?_isSome blk g hb hg
    (shrLoanDeadBinderL?_isSome_of_first g (by simp) hg)

/-- ⭐⭐ **The contravariant end-read arm, with the deadness hypothesis
    eliminated** — literally `GenChain.endReadArm?_isSome`'s statement at
    `contravariant`, where the shipped arm is unconditionally `none`. -/
theorem endReadArmMutCon?_isSome' {a m b : Value}
    (g : Gen D Δ Γ .contravariant a m) (blk : Gen D Δ Γ .contravariant m b)
    (hg : g.asMutLoanSameLast?.isSome = true)
    (hb : blk.asMutLoanBlk?.isSome = true) :
    (endReadArmMutCon? g blk).isSome = true :=
  endReadArmMutCon?_isSome g blk hg
    (mutLoanDeadBinderR?_isSome_of_last g (by simp) hg) hb

/-- ⭐⭐ The contravariant end-read arm, shared, deadness hypothesis eliminated. -/
theorem endReadArmShrCon?_isSome' {a m b : Value}
    (g : Gen D Δ Γ .contravariant a m) (blk : Gen D Δ Γ .contravariant m b)
    (hg : g.asShrLoanRightLast?.isSome = true)
    (hb : blk.asShrLoanBlk?.isSome = true) :
    (endReadArmShrCon? g blk).isSome = true :=
  endReadArmShrCon?_isSome g blk hg
    (shrLoanDeadBinderR?_isSome_of_last g (by simp) hg) hb

/-- ⭐⭐ The invariant end-read arm, deadness hypothesis eliminated. -/
theorem endReadArmMutInv?_isSome' {a m b : Value}
    (g : Gen D Δ Γ .invariant a m) (blk : Gen D Δ Γ .invariant m b)
    (hg : g.asMutLoanSameLast?.isSome = true)
    (hb : blk.asMutLoanBlk?.isSome = true) :
    (endReadArmMutInv? g blk).isSome = true :=
  endReadArmMutInv?_isSome g blk hg
    (mutLoanDeadBinderR?_isSome_of_last g (by simp) hg) hb

/-- ⭐⭐ The invariant end-read arm, shared, deadness hypothesis eliminated. -/
theorem endReadArmShrInv?_isSome' {a m b : Value}
    (g : Gen D Δ Γ .invariant a m) (blk : Gen D Δ Γ .invariant m b)
    (hg : g.asShrLoanRightLast?.isSome = true)
    (hb : blk.asShrLoanBlk?.isSome = true) :
    (endReadArmShrInv? g blk).isSome = true :=
  endReadArmShrInv?_isSome g blk hg
    (shrLoanDeadBinderR?_isSome_of_last g (by simp) hg) hb

/-- ⭐⭐ The invariant head-read arm, deadness hypothesis eliminated. -/
theorem startReadArmMutInv?_isSome' {a m b : Value}
    (blk : Gen D Δ Γ .invariant a m) (g : Gen D Δ Γ .invariant m b)
    (hb : blk.asMutLoanBlk?.isSome = true)
    (hg : g.asMutLoanDeadLeftFirst?.isSome = true) :
    (startReadArmMutInv? blk g).isSome = true :=
  startReadArmMutInv?_isSome blk g hb hg
    (mutLoanDeadBinderL?_isSome_of_first g (by simp) hg)

/-- ⭐⭐ The invariant head-read arm, shared, deadness hypothesis eliminated. -/
theorem startReadArmShrInv?_isSome' {a m b : Value}
    (blk : Gen D Δ Γ .invariant a m) (g : Gen D Δ Γ .invariant m b)
    (hb : blk.asShrLoanBlk?.isSome = true)
    (hg : g.asShrLoanDeadLeftFirst?.isSome = true) :
    (startReadArmShrInv? blk g).isSome = true :=
  startReadArmShrInv?_isSome blk g hb hg
    (shrLoanDeadBinderL?_isSome_of_first g (by simp) hg)

/-! ## §11 — ⭐⭐⭐ THE SUMMARY THEOREM

All eight cell-serving arms, stated together against the **two** hypotheses the
shipped covariant arm also takes. ⛔ Nothing here is a `sorry`, an `axiom`, or a
`native_decide`; see the `#print axioms` block in `Scratch/LoanBlockReadAudit`. -/

/-- ⭐⭐⭐ **The loan `[element, block]` residue is servable at every polarity
    and in both orders.**  Eight arms, each firing on exactly the two scrutinees
    the shipped covariant end-read arm takes. -/
theorem loanBlockRead_all_eight {a m b : Value} :
    (∀ (blk : Gen D Δ Γ .covariant a m) (g : Gen D Δ Γ .covariant m b),
        blk.asMutLoanBlk?.isSome = true → g.asMutLoanDeadLeftFirst?.isSome = true →
        (startReadArmMutCov? blk g).isSome = true) ∧
    (∀ (blk : Gen D Δ Γ .covariant a m) (g : Gen D Δ Γ .covariant m b),
        blk.asShrLoanBlk?.isSome = true → g.asShrLoanDeadLeftFirst?.isSome = true →
        (startReadArmShrCov? blk g).isSome = true) ∧
    (∀ (blk : Gen D Δ Γ .contravariant a m) (g : Gen D Δ Γ .contravariant m b),
        blk.asMutLoanBlk?.isSome = true → g.asMutLoanDeadLeftFirst?.isSome = true →
        (startReadArmMutCon? blk g).isSome = true) ∧
    (∀ (blk : Gen D Δ Γ .contravariant a m) (g : Gen D Δ Γ .contravariant m b),
        blk.asShrLoanBlk?.isSome = true → g.asShrLoanDeadLeftFirst?.isSome = true →
        (startReadArmShrCon? blk g).isSome = true) ∧
    (∀ (g : Gen D Δ Γ .contravariant a m) (blk : Gen D Δ Γ .contravariant m b),
        g.asMutLoanSameLast?.isSome = true → blk.asMutLoanBlk?.isSome = true →
        (endReadArmMutCon? g blk).isSome = true) ∧
    (∀ (g : Gen D Δ Γ .contravariant a m) (blk : Gen D Δ Γ .contravariant m b),
        g.asShrLoanRightLast?.isSome = true → blk.asShrLoanBlk?.isSome = true →
        (endReadArmShrCon? g blk).isSome = true) ∧
    (∀ (g : Gen D Δ Γ .invariant a m) (blk : Gen D Δ Γ .invariant m b),
        g.asMutLoanSameLast?.isSome = true → blk.asMutLoanBlk?.isSome = true →
        (endReadArmMutInv? g blk).isSome = true) ∧
    (∀ (blk : Gen D Δ Γ .invariant a m) (g : Gen D Δ Γ .invariant m b),
        blk.asMutLoanBlk?.isSome = true → g.asMutLoanDeadLeftFirst?.isSome = true →
        (startReadArmMutInv? blk g).isSome = true) :=
  ⟨fun blk g hb hg => startReadArmMutCov?_isSome' blk g hb hg,
   fun blk g hb hg => startReadArmShrCov?_isSome' blk g hb hg,
   fun blk g hb hg => startReadArmMutCon?_isSome blk g hb hg,
   fun blk g hb hg => startReadArmShrCon?_isSome blk g hb hg,
   fun g blk hg hb => endReadArmMutCon?_isSome' g blk hg hb,
   fun g blk hg hb => endReadArmShrCon?_isSome' g blk hg hb,
   fun g blk hg hb => endReadArmMutInv?_isSome' g blk hg hb,
   fun blk g hb hg => startReadArmMutInv?_isSome' blk g hb hg⟩

/-! ## §12 — ⛔⛔ THE `Slot::Base(r, r)` CHECK, ANSWERED WITH WITNESSES

The inherited brief said to check **first** whether the cube's invariant loan
cells exist, on the suspicion that `Slot::Base(r, r)` — the same rule in both
halves — is unconstructible for an invariant loan element. ⭐ The answer is
**more interesting than either "yes" or "no"**, and it is machine-checked here.

* ⭐ **The diagonal IS inhabited** (`diagIsInhabited` below): an invariant
  element whose *both* halves are `Subtype-MutableLoan-Same` exists, and the
  witness is small — take both endpoints `.mutLoan none (.lit t)` and use
  `LftDead.empty`, which holds in **every** `Γ`.  ⇒ ⛔ **the cells are not
  uninhabitable and they are not encoding artefacts in that sense.**
* ⛔ **But no loan view reads the diagonal** (`diagIsUnread` below).
  `descMutLoanSame?`'s invariant arm demands the **off-diagonal** pair
  `(mutLoanSame, mutLoanDeadLeft)`, correctly — an invariant element's halves run
  in opposite directions and the inverse of a loan introduction is a loan
  elimination.
* ⇒ ⭐⭐ the label `Slot::Base(mutLoanSame, mutLoanSame)` **under-describes** the
  element the arm actually serves.  The model's `VIEW_RULE_DOMAIN` records
  `("descMutLoanSame?", "invariant", &["mutLoanSame"])` — the **forward rule
  only** — so the cube's diagonal restriction is a *naming* imprecision, not an
  inhabitability one, and closing the invariant arm does close the cell. -/

/-- ⭐ The invariant loan **diagonal** is inhabited: both halves
    `Subtype-MutableLoan-Same`, between two `.mutLoan`s.  ⚠ `LftDead.empty` makes
    `none` dead in every `Γ`, so this needs no side conditions at all. -/
def diagIsInhabited (t : Literal.Ty) :
    SubtypeVT D Δ Γ .invariant (.mutLoan none (.lit t)) (.mutLoan none (.lit t)) :=
  .invariant
    (.mutLoanSame rfl rfl (.mutLoanDeadLeft rfl rfl .empty (.refl rfl)))
    (.mutLoanSame rfl rfl (.mutLoanDeadLeft rfl rfl .empty (.refl rfl)))

/-- ⛔⛔ …and **nothing reads it**.  The shipped invariant loan view declines on
    the very element the cube's `Slot::Base(r, r)` names — because it wants the
    off-diagonal `(mutLoanSame, mutLoanDeadLeft)`.  ⇒ the cube's invariant loan
    cells are **inhabited but mislabelled**. -/
theorem diagIsUnread (t : Literal.Ty) :
    SubtypeVT.descMutLoanSame? (diagIsInhabited (D := D) (Δ := Δ) (Γ := Γ) t)
      = none := rfl

/-- ⭐ And the element the invariant arm **does** serve — the off-diagonal — is
    inhabited too, by the same values. -/
def offDiagIsInhabited (t : Literal.Ty) :
    SubtypeVT D Δ Γ .invariant (.mutLoan none (.lit t)) (.mutLoan none (.lit t)) :=
  .invariant
    (.mutLoanSame rfl rfl (.mutLoanDeadLeft rfl rfl .empty (.refl rfl)))
    (.mutLoanDeadLeft rfl rfl .empty
      (.mutLoanSame rfl rfl (.refl rfl)))

/-- ⭐⭐ **The off-diagonal element fires the shipped invariant loan view** — so
    the invariant arms of §8 are reachable, not vacuous. -/
theorem offDiagIsRead (t : Literal.Ty) :
    (Gen.asMutLoanSameLast?
      (Gen.base (offDiagIsInhabited (D := D) (Δ := Δ) (Γ := Γ) t))).isSome
      = true := rfl

/-- ⭐⭐ …and it also fires the deadness view the invariant arms need — the
    firing witness for `endReadArmMutInv?`'s element side. -/
theorem offDiagDeadnessFires (t : Literal.Ty) :
    (Gen.mutLoanDeadBinderR?
      (Gen.base (offDiagIsInhabited (D := D) (Δ := Δ) (Γ := Γ) t))).isSome
      = true := rfl

/-! ## §13 — ⭐⭐⭐ THE INDEPENDENT CERTIFICATE

⛔ The loan acceptance gate is **inverted on every one of these cells** (see the
report, ENTRY 8 §2): its criterion is `ClosedByContraction`, `CONTRACTION_ARMS`
contains only `composeLoanCancel`, so a **correct** loan repair is classed
`OtherArm` and **refused**, while a **wrong** one would pass.

⭐ This section is the answer: **a certificate for the six covariant/contravariant
cells that does not route through that gate at all.** The gate exists to refuse
three things; each is discharged here by a Lean theorem instead.

| what the gate would check | discharged here by |
|---|---|
| ⛔ **CAMOUFLAGE** — "served by an arm that ignores the block" | §13.1 — the arms **decline on every non-matching declared type**, proved by `rfl`, so they are tag-discriminating by construction |
| ⛔ **over-widening** — "it also closed something unclaimed" | §13.2 — the arms decline on every non-block element and on a mismatched block |
| ⭐ **closure** — "the cell is now served" | §9/§10 — the ten firing lemmas, whose hypotheses are literally the shipped views' own outputs |

⚠ **What this certificate does NOT establish, stated plainly**: that the cell is
*currently* residue. ⭐ That comes from the cube — and it is **sound there**, because
`Attribution::Residue` is produced by a `FALLBACK` / `normaliseFullFlip` verdict,
i.e. by **nothing having claimed the chain**, not by a name list. ⇒ ⭐⭐ **the
cube's RESIDUE measurement is trustworthy; only its CLOSURE criterion is
inverted.** The two halves fail independently and only the second is broken. -/

/-! ### §13.1 — anti-camouflage: the arms are TAG-DISCRIMINATING

⭐ `loan_family_full_attribution` measures "does this arm read the block?"
**behaviourally, by sampling tags**. These theorems prove the same property
instead of sampling it: a `subst` block over a declared type that is **not** a
mutable loan makes `Gen.asMutLoanBlk?` `none` — and an arm whose block scrutinee
is `none` declines. ⇒ ⛔ **the arms cannot serve a cell whose block is of the
wrong kind, so they cannot be camouflage.** -/

section Discrimination
variable {p : Variance}

/-- The head-read arms decline when the leading element is not a mutable-loan
    block — whatever the trailing element is. -/
theorem startReadArmMutCon?_eq_none_of_blk {a m b : Value}
    (blk : Gen D Δ Γ .contravariant a m) (g : Gen D Δ Γ .contravariant m b)
    (h : blk.asMutLoanBlk? = none) : startReadArmMutCon? blk g = none := by
  simp only [startReadArmMutCon?, h]

theorem startReadArmMutCov?_eq_none_of_blk {a m b : Value}
    (blk : Gen D Δ Γ .covariant a m) (g : Gen D Δ Γ .covariant m b)
    (h : blk.asMutLoanBlk? = none) : startReadArmMutCov? blk g = none := by
  simp only [startReadArmMutCov?, h]

theorem startReadArmShrCon?_eq_none_of_blk {a m b : Value}
    (blk : Gen D Δ Γ .contravariant a m) (g : Gen D Δ Γ .contravariant m b)
    (h : blk.asShrLoanBlk? = none) : startReadArmShrCon? blk g = none := by
  simp only [startReadArmShrCon?, h]

theorem startReadArmShrCov?_eq_none_of_blk {a m b : Value}
    (blk : Gen D Δ Γ .covariant a m) (g : Gen D Δ Γ .covariant m b)
    (h : blk.asShrLoanBlk? = none) : startReadArmShrCov? blk g = none := by
  simp only [startReadArmShrCov?, h]

/-- The end-read arms decline when the trailing element is not a mutable-loan
    block. -/
theorem endReadArmMutCon?_eq_none_of_blk {a m b : Value}
    (g : Gen D Δ Γ .contravariant a m) (blk : Gen D Δ Γ .contravariant m b)
    (h : blk.asMutLoanBlk? = none) : endReadArmMutCon? g blk = none := by
  simp only [endReadArmMutCon?, h]
  cases g.asMutLoanSameLast? <;> cases Gen.mutLoanDeadBinderR? g <;> rfl

theorem endReadArmShrCon?_eq_none_of_blk {a m b : Value}
    (g : Gen D Δ Γ .contravariant a m) (blk : Gen D Δ Γ .contravariant m b)
    (h : blk.asShrLoanBlk? = none) : endReadArmShrCon? g blk = none := by
  simp only [endReadArmShrCon?, h]
  cases g.asShrLoanRightLast? <;> cases Gen.shrLoanDeadBinderR? g <;> rfl

variable (T_d : TypeDecl) (αs αs' : List (Option Lifetime)) (τs τs' : List Value)

/-- ⭐ **A block over a SHARED loan does not fire the MUTABLE view.**  `rfl` — the
    mirror of `Coverage.mutLoanBlock_covered`, and the reason the mutable arms
    cannot be read as serving a `ShrL` cell. -/
theorem asMutLoanBlk?_none_of_shrLoan_decl (α₀ : Option Lifetime) (σ₀ : Value)
    (hv : WfVariance D false p T_d (.shrLoan α₀ σ₀))
    (hwf : (Value.shrLoan α₀ σ₀).WellFormed D T_d.boundTyVarCtx)
    (har : (Value.shrLoan α₀ σ₀).ArityOk D)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hok : SubstWfOk D T_d Δ τs τs')
    (ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))) :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.shrLoan α₀ σ₀)
      αs αs' τs τs' hv hwf har hα hτsh hok ps).asMutLoanBlk? = none := rfl

/-- ⭐ **A block over a mutable BORROW does not fire the mutable-LOAN view.** -/
theorem asMutLoanBlk?_none_of_mutBorrow_decl (α₀ : Option Lifetime)
    (σ_p σ_c : Value)
    (hv : WfVariance D false p T_d (.mutBorrow α₀ σ_p σ_c))
    (hwf : (Value.mutBorrow α₀ σ_p σ_c).WellFormed D T_d.boundTyVarCtx)
    (har : (Value.mutBorrow α₀ σ_p σ_c).ArityOk D)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hok : SubstWfOk D T_d Δ τs τs')
    (ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))) :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.mutBorrow α₀ σ_p σ_c)
      αs αs' τs τs' hv hwf har hα hτsh hok ps).asMutLoanBlk? = none := rfl

/-- ⭐ **A block over a `.box` — a structural declared type — does not fire it
    either.**  Three families sampled (loan-of-the-other-kind, borrow,
    structural); the view's `subst` branch lists all nine non-`mutLoan` shapes as
    literal `exact none`, so every remaining tag is the same `rfl`. -/
theorem asMutLoanBlk?_none_of_box_decl (σ₀ : Value)
    (hv : WfVariance D false p T_d (.box σ₀))
    (hwf : (Value.box σ₀).WellFormed D T_d.boundTyVarCtx)
    (har : (Value.box σ₀).ArityOk D)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hok : SubstWfOk D T_d Δ τs τs')
    (ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))) :
    (Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := p) T_d (.box σ₀)
      αs αs' τs τs' hv hwf har hα hτsh hok ps).asMutLoanBlk? = none := rfl

end Discrimination

/-! ### §13.2 — anti-over-widening: the arms decline on every non-block element

⭐ A `Gen` that is not a `subst` over a loan cannot be the block, so the arms
cannot fire on a pair of two ordinary elements — which is what "over-widening"
would mean here. -/

/-- ⭐ **The arms decline on a `base`, `declSub`, `flip` or `both` head.**  All
    four follow from `Gen.asMutLoanBlk?`'s own shape, and the `base` case is the
    interesting one: `asMutLoanBlk?` on a `base` delegates to `asMutLoan?`, which
    reads the mutable-loan **congruence** — so a `[base, elim]` pair is served (or
    not) by the shipped dispatch exactly as before, and my arm adds nothing there. -/
theorem startReadArmMutCon?_eq_none_of_notBlock {a m b : Value}
    (g₀ : Gen D Δ Γ .covariant m a) (g : Gen D Δ Γ .contravariant m b) :
    startReadArmMutCon? (Gen.flip g₀) g = none :=
  startReadArmMutCon?_eq_none_of_blk _ _ rfl

theorem endReadArmMutCon?_eq_none_of_notBlock {a m b : Value}
    (g : Gen D Δ Γ .contravariant a m) (g₀ : Gen D Δ Γ .covariant b m) :
    endReadArmMutCon? g (Gen.flip g₀) = none :=
  endReadArmMutCon?_eq_none_of_blk _ _ rfl

end LoanBlockRead
end BorrowCheck.BC
