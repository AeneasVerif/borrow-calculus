module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesSpineLow
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KitValue

@[expose] public section

/-! # The rider of a REAL rewrite step (round m119D)

Proof-only (`reports/bc3-wD-m119.md`). `Value.MbFoldBack_m119D N u`: every live mutable borrow of
the new node `u` of a rewrite is one of the old node `N` (same header and content), and the folds
of `N` hiding a chain above it are matched in `u`. It is what F‴ₕ (`Env.FksViewHidUnprot_m112D`)
needs across a rewrite of a node (`Env.FksViewHidUnprot_m112D.rewrite_m119D`,
`HidingShapesKeepHid119.lean`); the two rewrite classes `rewriteK` / `rewriteAt` of
`Env.RealStepClass_m75D` carry it, and every producer meets it:

* `Value.MbFoldBack_m119D.wrap` — a wrap with one child (DEAD-RIGHT-F, ARL-WRAP, WRAP-V-F, the `⊥`
  wrap `Value.MbFoldBack_m119D.botWrap_m119D`, the materialization of a shared loan
  `Value.MbFoldBack_m119D.shrWrap_m119D`);
* `Value.MbFoldBack_m119D.same` — a rewrite keeping the children (D-RES, the hide and the lengthen
  of a shared loan `Value.MbFoldBack_m119D.shrLoan_m119D`, the nested header retarget
  `Value.MbFoldBack_m119D.retarget_m119D`, the nested unfold of a fold hiding nothing
  `Value.MbFoldBack_m119D.unfold_m119D`).
-/

namespace BorrowCheck.LLBCA

/-! ## The rider of a node rewrite -/

/-- Proof-only (round m119D): **every live mutable borrow of the new node `u` is one of the old
    node `N`**, with the same content, and every fold of `N` hiding a chain above it is matched by
    one of `u` (the folds hiding a chain are kept forward); and **every variable node of `u` is
    one of `N`** (same name and payload: the pass builds no `.var` payload). -/
def Value.MbFoldBack_m119D (N u : Value) : Prop :=
  (∀ (R : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    Read u R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
    ∃ R', Read N R' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧
      ∀ x ch, N.InsideFoldedHidingIn x ch R' → u.InsideFoldedHidingIn x ch R) ∧
  ∀ (R : PathElems) (name : String) (w : Value), Read u R (.var name w) →
    ∃ R', Read N R' (.var name w)

/-- **The rider of a wrap**: the new node is no mutable borrow and has the old one as its only
    child. -/
theorem Value.MbFoldBack_m119D.wrap {N u : Value} {e₀ : PathElem}
    (hchild : ∀ e c, u.childAt e = some c ↔ e = e₀ ∧ c = N)
    (hnt : ∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hnv : ∀ x w, u ≠ .var x w) :
    Value.MbFoldBack_m119D N u := by
  refine ⟨fun R ℓ α₀ a τ_p_0 τ_p w h => ?_, fun R name w h => ?_⟩
  rotate_left
  · rcases Read.head_cases_frf h with ⟨-, he⟩ | ⟨e, R', c, rfl, hc, hcr⟩
    · exact absurd he.symm (hnv _ _)
    · obtain ⟨-, rfl⟩ := (hchild e c).mp hc
      exact ⟨R', hcr⟩
  rcases Read.head_cases_frf h with ⟨-, he⟩ | ⟨e, R', c, rfl, hc, hcr⟩
  · exact absurd he.symm (hnt _ _ _ _ _ _)
  · obtain ⟨-, rfl⟩ := (hchild e c).mp hc
    refine ⟨R', hcr, fun _ _ hi => ?_⟩
    obtain ⟨Q_f, e', S', T, n, αs, τs, υs, ηs, ζ, φ, rfl, hrf, hη⟩ := hi
    exact ⟨e :: Q_f, e', S', T, n, αs, τs, υs, ηs, ζ, φ, rfl, Read.cons_iff.mpr ⟨_, hc, hrf⟩,
      hη⟩

/-- **The rider of a rewrite keeping the children**: the new node is no mutable borrow, and a
    folded old node hiding something stays folded with the same hidden lifetimes. -/
theorem Value.MbFoldBack_m119D.same {N u : Value} (hch : ∀ e, u.childAt e = N.childAt e)
    (hnt : ∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hfold : ∀ T n h τs vs ηs ζ φ, N = .adt T n false h τs vs ηs ζ φ →
      ηs = [] ∨ ∃ T' n' h' τs' vs' ζ' φ', u = .adt T' n' false h' τs' vs' ηs ζ' φ')
    (hnv : ∀ x w, u ≠ .var x w) :
    Value.MbFoldBack_m119D N u := by
  refine ⟨fun R ℓ α₀ a τ_p_0 τ_p w h => ?_, fun R name w h => ?_⟩
  rotate_left
  · rcases Read.head_cases_frf h with ⟨-, he⟩ | ⟨e, R', c, rfl, hc, hcr⟩
    · exact absurd he.symm (hnv _ _)
    · exact ⟨e :: R', Read.cons_iff.mpr ⟨c, (hch e).symm.trans hc, hcr⟩⟩
  rcases Read.head_cases_frf h with ⟨-, he⟩ | ⟨e, R', c, rfl, hc, hcr⟩
  · exact absurd he.symm (hnt _ _ _ _ _ _)
  · refine ⟨e :: R', Read.cons_iff.mpr ⟨c, (hch e).symm.trans hc, hcr⟩, fun _ _ hi => ?_⟩
    obtain ⟨Q_f, e', S', T, n, αs, τs, υs, ηs, ζ, φ, hQ, hrf, hη⟩ := hi
    cases Q_f with
    | nil =>
        have hN : N = .adt T n false αs τs υs ηs ζ φ := Read.det (.base rfl rfl) hrf
        rcases hfold T n αs τs υs ηs ζ φ hN with hnil | ⟨T', n', h', τs', vs', ζ', φ', hu⟩
        · subst hnil
          simp at hη
        · refine ⟨[], e', S', T', n', h', τs', vs', ηs, ζ', φ', hQ, ?_, hη⟩
          rw [hu]
          exact .base rfl rfl
    | cons e₁ Q₁ =>
        obtain ⟨c₁, hc₁, hcr₁⟩ := Read.cons_iff.mp hrf
        exact ⟨e₁ :: Q₁, e', S', T, n, αs, τs, υs, ηs, ζ, φ, hQ,
          Read.cons_iff.mpr ⟨c₁, (hch e₁).trans hc₁, hcr₁⟩, hη⟩

/-- The children of two ADT values with the same fields. -/
theorem Value.childAt_adtFields_m119D {T T' : String} {n n' : Nat} {c c' : Bool}
    {h h' : Option AdtHeader} {τs τs' : List BC.Ty} {ws : List Value} {ηs ηs' : List Lifetime}
    {ζ ζ' : Option Lifetime} {φ φ' : Bool} (e : PathElem) :
    (Value.adt T' n' c' h' τs' ws ηs' ζ' φ').childAt e =
      (Value.adt T n c h τs ws ηs ζ φ).childAt e := by
  cases e with
  | field f => rfl
  | var | deref | loan | cycle | bot | ifThenElse => rfl

/-- **The nested header retarget** keeps the fields and the hidden lifetimes. -/
theorem Value.MbFoldBack_m119D.retarget_m119D {T : String} {n : Nat} {h h' : Option AdtHeader}
    {τs τs' : List BC.Ty} {ws : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} :
    Value.MbFoldBack_m119D (.adt T n false h τs ws ηs ζ φ) (.adt T n false h' τs' ws ηs ζ φ) :=
  Value.MbFoldBack_m119D.same Value.childAt_adtFields_m119D (fun _ _ _ _ _ _ he => by cases he)
    (fun _ _ _ _ _ _ _ _ he => by
      cases he
      exact .inr ⟨T, n, h', τs', ws, ζ, φ, rfl⟩) (fun _ _ he => by cases he)

/-- **The nested unfold of a fold hiding nothing** keeps the fields. -/
theorem Value.MbFoldBack_m119D.unfold_m119D {T : String} {n : Nat} {h h' : Option AdtHeader}
    {τs τs' : List BC.Ty} {ws : List Value} {ζ ζ' : Option Lifetime} {φ φ' : Bool} {c : Bool} :
    Value.MbFoldBack_m119D (.adt T n false h τs ws [] ζ φ) (.adt T n c h' τs' ws [] ζ' φ') :=
  Value.MbFoldBack_m119D.same Value.childAt_adtFields_m119D (fun _ _ _ _ _ _ he => by cases he)
    (fun _ _ _ _ _ _ _ _ he => by
      cases he
      exact .inl rfl) (fun _ _ he => by cases he)

/-- **A shared loan rewritten into a shared loan with the same content** (the hide, the
    lengthen). -/
theorem Value.MbFoldBack_m119D.shrLoan_m119D {r r' : Bool} {ℓ ℓ' : LoanId}
    {α β : Option Lifetime} {w : Value} :
    Value.MbFoldBack_m119D (.shrLoan r ℓ α w) (.shrLoan r' ℓ' β w) :=
  Value.MbFoldBack_m119D.same (fun e => by
      cases e with
      | loan => rfl
      | var | deref | bot | cycle | field | ifThenElse => rfl)
    (fun _ _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ _ _ he => by cases he)
    (fun _ _ he => by cases he)

/-- **The `⊥` wrap** (its only child is the old node, at `.bot`). -/
theorem Value.MbFoldBack_m119D.botWrap_m119D {N : Value} {A : BC.Ty} :
    Value.MbFoldBack_m119D N (.bot (some N) A) :=
  Value.MbFoldBack_m119D.wrap (e₀ := .bot) (fun e c => by
      cases e with
      | bot => simp [Value.childAt, eq_comm]
      | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt])
    (fun _ _ _ _ _ _ he => by cases he) (fun _ _ he => by cases he)

/-- **The materialization of a shared loan** (round m109's rider R1: the new `.loan` step is a
    wrap with one child). -/
theorem Value.MbFoldBack_m119D.shrWrap_m119D {N : Value} {r : Bool} {ℓ : LoanId}
    {β : Option Lifetime} :
    Value.MbFoldBack_m119D N (.shrLoan r ℓ β N) :=
  Value.MbFoldBack_m119D.wrap (e₀ := .loan) (fun e c => by
      cases e with
      | loan => simp [Value.childAt, eq_comm]
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt])
    (fun _ _ _ _ _ _ he => by cases he) (fun _ _ he => by cases he)

/-- **DEAD-RIGHT-F**: the dead borrow keeps the old node as its only child (at `.bot`). -/
theorem Value.MbFoldBack_m119D.dmbWrap_m119D {N : Value} {β : Option Lifetime}
    {a b c d : BC.Ty} : Value.MbFoldBack_m119D N (.deadMutBorrow β a b c d (some N)) :=
  Value.MbFoldBack_m119D.wrap (e₀ := .bot) (fun e c => by
      cases e with
      | bot => simp [Value.childAt, eq_comm]
      | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt])
    (fun _ _ _ _ _ _ he => by cases he) (fun _ _ he => by cases he)

/-- **ARL-WRAP**: the activated loan keeps the old node as its only child (at `.loan`). -/
theorem Value.MbFoldBack_m119D.arlWrap_m119D {N : Value} {α β : Option Lifetime}
    {a b X : BC.Ty} : Value.MbFoldBack_m119D N (.activatedResLoan α a b β X N) :=
  Value.MbFoldBack_m119D.wrap (e₀ := .loan) (fun e c => by
      cases e with
      | loan => simp [Value.childAt, eq_comm]
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt])
    (fun _ _ _ _ _ _ he => by cases he) (fun _ _ he => by cases he)

/-- **WRAP-V-F**: the virtual loan keeps the old node as its only child (at `.loan`). -/
theorem Value.MbFoldBack_m119D.vmlWrap_m119D {N : Value} {ρ ρ' : Lifetime} {τ : BC.Ty}
    {ls : List BC.Ty} : Value.MbFoldBack_m119D N (.virtualMutLoan ρ ρ' N τ ls) :=
  Value.MbFoldBack_m119D.wrap (e₀ := .loan) (fun e c => by
      cases e with
      | loan => simp [Value.childAt, eq_comm]
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt])
    (fun _ _ _ _ _ _ he => by cases he) (fun _ _ he => by cases he)

/-- **D-RES**: the reservation keeps its content. -/
theorem Value.MbFoldBack_m119D.resFlip_m119D {r r' : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α α' β : Option Lifetime} {τ_p τ_f : BC.Ty} {v_c : Value} {vis : Bool} {τs_l : List BC.Ty} :
    Value.MbFoldBack_m119D (.resLoan r ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)
      (.resLoan r' ℓ α₀ α' τ_p v_c vis β₀ β τ_f τs_l) :=
  Value.MbFoldBack_m119D.same (fun e => by
      cases e with
      | loan => rfl
      | var | deref | bot | cycle | field | ifThenElse => rfl)
    (fun _ _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ _ _ he => by cases he)
    (fun _ _ he => by cases he)

/-! ## The relaxed rider (round m121D)

A rewrite whose new node RETYPES the content of a borrow (ACT-LIFT's relaxed reservation content,
`reports/bc3-wC-m117.md`) does not meet `Value.MbFoldBack_m119D` ("same content"). What F‴ₕ
reads of a borrow is only the typing of its content against its promise in a context with its
current lifetime killed (`Env.FksViewHidUnprot_m112D`), so the rider of the class `rewriteAt` is
relaxed to: every live mutable borrow of the new node is one of the old node with the SAME
header, its content's typings at `∅` transported (any context, any type), and the folds hiding
a chain above it kept; every variable node of `u` is one of `N`. -/

/-- Proof-only (round m121D): **the relaxed rider of a node rewrite**: as
    `Value.MbFoldBack_m119D`, but the content `w'` of a live mutable borrow of `u` need only have
    every typing at `∅` of the content `w` of the matching borrow of `N`. -/
def Value.MbFoldBackLe_m121D (D : BC.DeclCtx) (Δ : TyVarCtx) (N u : Value) : Prop :=
  (∀ (R : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w' : Value),
    Read u R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') →
    ∃ R' w, Read N R' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧
      (∀ (Γk : BC.LftCtx) (τ : BC.Ty), HasType D Δ Γk ∅ w τ → HasType D Δ Γk ∅ w' τ) ∧
      ∀ x ch, N.InsideFoldedHidingIn x ch R' → u.InsideFoldedHidingIn x ch R) ∧
  ∀ (R : PathElems) (name : String) (w : Value), Read u R (.var name w) →
    ∃ R', Read N R' (.var name w)

/-- The rider of round m119D is the relaxed one (same content). -/
theorem Value.MbFoldBack_m119D.toLe_m121D {D : BC.DeclCtx} {Δ : TyVarCtx} {N u : Value}
    (h : Value.MbFoldBack_m119D N u) : Value.MbFoldBackLe_m121D D Δ N u :=
  ⟨fun R ℓ α₀ a τ_p_0 τ_p w' hr => by
      obtain ⟨R', hR', hb⟩ := h.1 R ℓ α₀ a τ_p_0 τ_p w' hr
      exact ⟨R', w', hR', fun _ _ hw => hw, hb⟩,
    h.2⟩

/-! ## The rider at F‴ₕ's contexts (round m126D)

`Env.FksViewHidUnprot_m112D` reads the content of a borrow of current lifetime `a` only in the
state's hidden context with `a` killed, `(Env.hctx Γ Ω).killOpt (some a)`. Round m126D restricts
the content clause of the relaxed rider to that context (`reports/bc3-wD-m126.md`): every
"every context" form is false for an in-place unfold whose fields are typed below the declared
field types only in the state's context (`Tests/M126DRiderCrateScratch.lean`), while a typing at
`∅` in the state's context moves to the killed one (`BC.Subtype.kill_mono`). -/

/-- Proof-only (round m126D): **the relaxed rider at the killed hidden context `Γh.killOpt (some
    a)`** (`Γh` the state's hidden context, `a` the borrow's current lifetime): as
    `Value.MbFoldBackLe_m121D`, with the content typings transported in that context only. -/
def Value.MbFoldBackLeK_m126D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (N u : Value) :
    Prop :=
  (∀ (R : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w' : Value),
    Read u R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') →
    ∃ R' w, Read N R' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧
      (∀ τ : BC.Ty, HasType D Δ (Γh.killOpt (some a)) ∅ w τ →
        HasType D Δ (Γh.killOpt (some a)) ∅ w' τ) ∧
      ∀ x ch, N.InsideFoldedHidingIn x ch R' → u.InsideFoldedHidingIn x ch R) ∧
  ∀ (R : PathElems) (name : String) (w : Value), Read u R (.var name w) →
    ∃ R', Read N R' (.var name w)

/-- The every-context rider gives the rider at any killed hidden context. -/
theorem Value.MbFoldBackLe_m121D.toK_m126D {D : BC.DeclCtx} {Δ : TyVarCtx} {N u : Value}
    (h : Value.MbFoldBackLe_m121D D Δ N u) (Γh : BC.LftCtx) :
    Value.MbFoldBackLeK_m126D D Δ Γh N u :=
  ⟨fun R ℓ α₀ a τ_p_0 τ_p w' hr => by
      obtain ⟨R', w, hR', htr, hb⟩ := h.1 R ℓ α₀ a τ_p_0 τ_p w' hr
      exact ⟨R', w, hR', fun τ hw => htr _ τ hw, hb⟩,
    h.2⟩

/-- The rider of round m119D at any killed hidden context. -/
theorem Value.MbFoldBack_m119D.toK_m126D {D : BC.DeclCtx} {Δ : TyVarCtx} {N u : Value}
    (h : Value.MbFoldBack_m119D N u) (Γh : BC.LftCtx) : Value.MbFoldBackLeK_m126D D Δ Γh N u :=
  (h.toLe_m121D (D := D) (Δ := Δ)).toK_m126D Γh

end BorrowCheck.LLBCA

end
