module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ActRaiseKit276
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassInvisible
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesExist

/-!
# The ActRAISE producer on structural field paths (round m276A, S2-1)

`reports/bc3-wA-m276.md` task 2; design `reports/bc3-wI-m264.md` (S2-1) as corrected by
`reports/bc3-wC-m267.md` (the step is `Env.ActRaiseStep_m267C`, an `Env.FoldFieldRewrite` at an
activated reserved loan; the producer picks the leaf by the field type at the node).

Setting: an activated reserved loan `N = ARL(a, τ_p, τ_c, β, τ_f, c)` read at a STRUCTURAL path `P`
of the field `k` of a folded value `K` (anchor `ζ = none`) on the folded spine `Q₀` of a named
binding of the current frame. The field typing of `K` is inverted along `P`
(`BC.SubtypeTF.structPath_inv`); in the congruent outcome the field type has a node `τQ` at the
node's position with `N`'s view below it (trans-free), and the producer dispatches on that
judgement (`Env.actRaise_produce_m276A`):

* **raise** (Subtype-ReservedLoan, Refl, ReservedLoan-Right; `τQ = ⌊α' res (P'|C') β' F⌋`): the
  node becomes `ARL(a, P', C', β', F, c')`, keeping its dead reservation lifetime `a`, for any
  content `c'` realized at the target `mut_loan β' F` (`Value.ContentRealTo_m276A`);
* **eliminate** (the focused activation Subtype-ReservedLoan-Left): the node becomes its realized
  content `w`, exact at the node's own `mut_loan β τ_f` (LLBCα `activatedResLoan` to the empty
  reservation, then `activatedResLoanLeft`);
* **⊥-wrap** (Subtype-Bot at the node, `τQ = ⊥A`): the node becomes `⊥(some N) A`; forgettability
  from BC by `Forgettable.of_toBC` (gap c of m264). No content is needed;
* **⊥-above** (the field type has a `⊥` strictly above the node): the structural ancestor at that
  position is `⊥`-wrapped (`Env.actRaise_botAbove_m276A`), burying the node;
* a target-only mutable loan layer (Subtype-MutableLoan-Right) is peeled and the dispatch repeated
  below it (`Env.actRaise_nodeAux_m276A`, induction on the size of `τQ`).

The raise and the elimination are returned as a TARGET (a content type) together with the step
for every content realized there: realizing the content is the recursion of S2-4 (REAL in
content), not this producer's job. Every step is an `Env.FoldFieldRewrite` (so
`Env.ActRaiseStep_m267C`), with `Env.FoldFieldRewrite.reorg`'s bundle and the m269A `act_realized`
clause discharged (section `ActRealizedIface`, isolated: it uses only the names
`Value.ActRealized0_m257I`, `Value.ArlOk0_m257I` and the m269A node lemmas).

Named residues (not rows, not sorries):
* in the PREMISES: gap **e** (an anchored fold) is excluded by `ζ = none` in `hrK`; gap **f** (a
  live reservation with a current on the field path) by `hP : vs[k].StructAlong P` (a reservation
  is not structural); gap **k** (nested folds: an inner header not yet raised) by
  `hnest : ¬ root.FoldAboveAlong_m276A Q₀` (no folded value strictly above `K`; carried to the
  post-state);
* in the OUTCOME (`Env.ActRaiseResidue_m276A`): a Dead-Right crossing on `P` (DEAD-RIGHT-F first),
  a non-structural field-type head other than `⊥` strictly above the node (the existing leaves at
  the prefix), Dead-Right / ReservedBorrow-Right AT the node (`τQ` a borrow type), a target-only
  loan layer at the node that is not peeled (`τQ` a loan type: RightForget, SharedLoan-Right, or
  MutableLoan-Right layers over one of the residue shapes).
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck

/-! ## The `act_realized` interface (isolated; repair here if the definitions change) -/

section ActRealizedIface

/-- The content of an activated reserved loan is read at `[loan]`. -/
theorem Read.arlContent_m276A {a β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty} {c : Value} :
    Read (Value.activatedResLoan a τ_p τ_c β τ_f c) [.loan] c :=
  Read.cons_iff.mpr ⟨c, by simp [Value.childAt], .base rfl rfl⟩

/-- An exact content keeps the kills of its re-check type. Unfolds `Value.ArlOk0_m257I`. -/
theorem Value.arlOk0_of_exact_m276A {c : Value} {β : Option Lifetime} {F : BC.Ty}
    (h : c.toBC = .mutLoan β F) : c.ArlOk0_m257I β F := by
  unfold Value.ArlOk0_m257I
  refine .inl (TyRef0_m257I.spineView_of_toBC_m275B ?_)
  rw [h, BC.LftVar.monadLift_eq_ofOpt]
  exact TyRef0_m257I.refl _

/-- **The raise leaf keeps `act_realized`**: the old node's content is realized, the new content
    keeps it (`hc`) and is exact at the new re-check type. -/
theorem Value.actRealized0_raise_m276A {a a' β β' : Option Lifetime}
    {τ_p τ_c τ_f τ_p' τ_c' τ_f' : BC.Ty} {c c' : Value}
    (hN : (Value.activatedResLoan a τ_p τ_c β τ_f c).ActRealized0_m257I)
    (hc : c.ActRealized0_m257I → c'.ActRealized0_m257I) (hex : c'.toBC = .mutLoan β' τ_f') :
    (Value.activatedResLoan a' τ_p' τ_c' β' τ_f' c').ActRealized0_m257I :=
  Value.ActRealized0_m257I.arl_m269A
    (hc (hN.of_read_m269A Read.arlContent_m276A))
    (Value.arlOk0_of_exact_m276A hex)

/-- **The elimination leaf keeps `act_realized`**: the node's content is realized, the new node
    (the realized content) keeps it. -/
theorem Value.actRealized0_elim_m276A {a β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty}
    {c w : Value} (hN : (Value.activatedResLoan a τ_p τ_c β τ_f c).ActRealized0_m257I)
    (hc : c.ActRealized0_m257I → w.ActRealized0_m257I) : w.ActRealized0_m257I :=
  hc (hN.of_read_m269A Read.arlContent_m276A)

/-- **The `⊥`-wrap leaf keeps `act_realized`.** -/
theorem Value.actRealized0_bot_m276A {N : Value} (A : BC.Ty) (h : N.ActRealized0_m257I) :
    (Value.bot (some N) A).ActRealized0_m257I :=
  Value.ActRealized0_m257I.bot_m269A A h

end ActRealizedIface

/-! ## Definitions -/

/-- Proof-only: **`c'` realizes the content `c` at the re-check type `mut_loan β' F`** (at the
    lifetime context `Γ` and index `Α` of the node): `c ≤ c'` for every loan set, `c'` EXACT at
    `mut_loan β' F`, well formed and valid there, its borrows are `c`'s, its fold anchors are
    `c`'s, and it keeps `act_realized` of `c`. The input of the raise and elimination leaves; its
    producer is the content realization of S2-4 (or `c' = c` when `c` is already exact,
    `Value.ContentRealTo_m276A.self`). -/
def Value.ContentRealTo_m276A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Α : BC.LftSet)
    (c c' : Value) (β' : Option Lifetime) (F : BC.Ty) : Prop :=
  (∀ Λ, Subtype D Δ Γ Α Λ c c') ∧ c'.toBC = .mutLoan β' F ∧ c'.WellFormed D Δ Γ Α ∧
    c'.AllValidLifetimes Γ ∧
    (∀ {R : PathElems} {y : Value}, Read c' R y →
      ((∀ ℓ a₀ a p0 p w, y ≠ .mutBorrow ℓ a₀ a p0 p w) ∧
        (∀ ℓ a₀ t₀ a t, y ≠ .shrBorrow ℓ a₀ t₀ a t)) ∨ ∃ R', Read c R' y) ∧
    (∀ {Γa : BC.LftCtx}, (c.AnchorsDead Γa → c'.AnchorsDead Γa) ∧
      (c.AnchorsContained Γa → c'.AnchorsContained Γa)) ∧
    (c.ActRealized0_m257I → c'.ActRealized0_m257I)

/-- An exact well-formed valid content realizes itself. -/
theorem Value.ContentRealTo_m276A.self {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {c : Value} {β' : Option Lifetime} {F : BC.Ty}
    (hex : c.toBC = .mutLoan β' F) (hwf : c.WellFormed D Δ Γ Α) (hal : c.AllValidLifetimes Γ) :
    Value.ContentRealTo_m276A D Δ Γ Α c c β' F :=
  ⟨fun _ => .refl rfl, hex, hwf, hal, fun {R} {_} hr => .inr ⟨R, hr⟩, fun {_} => ⟨id, id⟩, id⟩

/-- Proof-only: **a folded value strictly above `Q₀`** (gap k of m267C: nested folds). The
    producer's premise is its negation: the fold `K` at `Q₀` is the outermost fold on its
    binding's path, so its header is the one BC sees (an inner fold's header may be stale after a
    raise of an enclosing header, which retains its fields). -/
def Value.FoldAboveAlong_m276A (root : Value) (Q₀ : PathElems) : Prop :=
  ∃ (S : PathElems) (e : PathElem) (S' : PathElems) (T : String) (n : Nat)
    (h : Option AdtHeader) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime)
    (ζ : Option Lifetime) (φ : Bool),
    Q₀ = S ++ e :: S' ∧ Read root S (.adt T n false h τs vs ηs ζ φ)

/-- Proof-only: **a done ActRAISE step**: an `Env.FoldFieldRewrite` of `N` into `u` (so, for an
    activated `N`, an `Env.ActRaiseStep_m267C`) with `Env.FoldFieldRewrite.reorg`'s bundle; the
    rewritten binding `i` reads `u` at the node's position `Q₀ ++ π` and still has no folded value
    strictly above `Q₀` (gap k stays excluded). -/
def Env.ActRaiseDone_m276A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (N u : Value)
    (Ω : Env) (i : Nat) (Q₀ π : PathElems) : Prop :=
  ∃ Ω', Env.FoldFieldRewrite D Δ Γ N u Ω Ω' ∧ Reorg D Δ Γ Ω Γ Ω' ∧
    Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧ Ω'.ClosedCycles ∧
    Ω'.toBC = Ω.toBC ∧ Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors ∧
    ∃ (x : String) (root' : Value), Ω'.bindings[i]? = some (.named x, root') ∧
      Read root' (Q₀ ++ π) u ∧ ¬ root'.FoldAboveAlong_m276A Q₀

/-- Proof-only: **the three ActRAISE leaf outcomes** at the activated node
    `N = ARL(a, τ_p, τ_c, β, τ_f, c)` read at the path `P` of the field `f` (the `k`-th) of the
    folded value at `Q₀` of the binding `i` (root `root`), at the node's index: the **⊥-wrap**
    done (`N ↦ ⊥(some N) A`); the **raise**: a target `mut_loan β' F` (below which `c`'s view lies,
    well formed and valid) and, for every content `c'` realized there, the done step
    `N ↦ ARL(a, P', C', β', F, c')`; the **elimination**: the target `mut_loan β τ_f` and, for every
    content `w` realized there, the done step `N ↦ w`. -/
abbrev Env.ActRaiseLeafOut_m276A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (i : Nat) (root : Value) (Q₀ : PathElems) (f : Value) (k : Nat) (P : PathElems)
    (a : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty) (c : Value) :
    Prop :=
  (∃ A, Env.ActRaiseDone_m276A D Δ Γ (.activatedResLoan a τ_p τ_c β τ_f c)
      (.bot (some (.activatedResLoan a τ_p τ_c β τ_f c)) A) Ω i Q₀ (.field k :: P)) ∨
    (∃ (P' C' : BC.Ty) (β' : Option Lifetime) (F : BC.Ty),
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
          (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f P)
          c.toBC (.mutLoan β' F) ∧
        F.WellFormed D Δ.toBC ∧ F.ValidLifetimes (Env.hctx Γ Ω) ∧
        BC.LftValid (Env.hctx Γ Ω) β' ∧
        ∀ c', Value.ContentRealTo_m276A D Δ (Env.hctx Γ Ω)
            (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f P)
            c c' β' F →
          Env.ActRaiseDone_m276A D Δ Γ (.activatedResLoan a τ_p τ_c β τ_f c)
            (.activatedResLoan a P' C' β' F c') Ω i Q₀ (.field k :: P)) ∨
    (BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f P)
        c.toBC (.mutLoan β τ_f) ∧
      τ_f.WellFormed D Δ.toBC ∧ τ_f.ValidLifetimes (Env.hctx Γ Ω) ∧
      BC.LftValid (Env.hctx Γ Ω) β ∧
      ∀ w, Value.ContentRealTo_m276A D Δ (Env.hctx Γ Ω)
          (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f P)
          c w β τ_f →
        Env.ActRaiseDone_m276A D Δ Γ (.activatedResLoan a τ_p τ_c β τ_f c) w Ω i Q₀
          (.field k :: P))

/-- A done ActRAISE step at an activated reserved loan is an `Env.ActRaiseStep_m267C`. -/
theorem Env.ActRaiseDone_m276A.actRaiseStep {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {a β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty} {c u : Value} {Ω : Env} {i : Nat}
    {Q₀ π : PathElems}
    (h : Env.ActRaiseDone_m276A D Δ Γ (.activatedResLoan a τ_p τ_c β τ_f c) u Ω i Q₀ π) :
    ∃ Ω', Env.ActRaiseStep_m267C D Δ Γ Ω Ω' ∧ Reorg D Δ Γ Ω Γ Ω' := by
  obtain ⟨Ω', hFR, hr, -⟩ := h
  exact ⟨Ω', ⟨a, τ_p, τ_c, β, τ_f, c, u, hFR⟩, hr⟩

/-- Proof-only: **the named residues of the producer's outcome** (no ActRAISE leaf applies):
    `crossDR` — a mutable borrow crossed by `P` is related to the field type only by
    Subtype-MutableBorrow-Dead-Right (DEAD-RIGHT-F rewrites the crossing first,
    `Env.FoldDeadRightStep.of_deadRightAlong`); `above` — the field type leaves the structural
    heads strictly above the node at a head other than `⊥` (a loan layer, an ADT header, a
    shared / reserved borrow: the node is not reached congruently; a `⊥` above is the producer's
    ⊥-above outcome); `drNode` — the field type at the node is a
    borrow type (Dead-Right AT the node, or a reserved-borrow type above it by
    ReservedBorrow-Right); `tlNode` — the field type at the node is a loan type
    reached by a target-only loan layer (RightForget, MutableLoan-Right, SharedLoan-Right). -/
def Env.ActRaiseResidue_m276A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Α : BC.LftSet)
    (σ τ : BC.Ty) (Q : BC.PathElems) : Prop :=
  BC.SubtypeTF.DeadRightAlong D Δ.toBC Γ Α σ τ Q ∨
  (∃ Q₁ e Q₂ τ₁, Q = Q₁ ++ e :: Q₂ ∧ BC.Ty.StructAt τ Q₁ τ₁ ∧ ¬ τ₁.StructHead ∧
    ∀ A, τ₁ ≠ .bot A) ∨
  (∃ τQ, BC.Ty.StructAt τ Q τQ ∧
    ((∃ α p c', τQ = .mutBorrow α p c') ∨ (∃ α t, τQ = .shrBorrow α t) ∨
      (∃ α p β f, τQ = .resBorrow α p β f))) ∨
  (∃ τQ, BC.Ty.StructAt τ Q τQ ∧
    ((∃ α t, τQ = .mutLoan α t) ∨ (∃ α t, τQ = .shrLoan α t)))

/-! ## Small helpers -/

/-- A structural type path is a path through loans. -/
theorem BC.Ty.StructAt.loanAtFP_m276A {τ u : BC.Ty} {P : BC.PathElems}
    (h : BC.Ty.StructAt τ P u) : BC.Ty.LoanAtFP τ P u := by
  induction h with
  | nil => exact .nil
  | box _ ih => exact .box ih
  | tuple hg _ ih => exact .tuple hg ih
  | cons hg _ ih => exact .cons hg ih
  | mutBorrow _ ih => exact .mutBorrow ih

/-- **A write below `Q₀` keeps "no folded value strictly above `Q₀`"** (the nodes at strict
    prefixes of the write path keep their head constructor). -/
theorem Value.not_foldAboveAlong_write_m276A {root out nv : Value} {Q₀ R : PathElems}
    (hw : Write root (Q₀ ++ R) nv out) (h : ¬ root.FoldAboveAlong_m276A Q₀) :
    ¬ out.FoldAboveAlong_m276A Q₀ := by
  rintro ⟨S, e, S', T, n, hd, τs, vs, ηs, ζ, φ, rfl, hr⟩
  apply h
  rcases Write.read_cases hw hr with ⟨hdis, -⟩ | ⟨S₂, hS₂, -⟩ | ⟨S₂, hS₂, hne, old, hro, hwo⟩
  · exact absurd ⟨e :: S' ++ R, by simp⟩ hdis.2
  · have hl := congrArg List.length hS₂
    simp only [List.length_append, List.length_cons] at hl
    omega
  · obtain ⟨-, -, -, -, vs₀, -, hold, -, -, -⟩ := Write.adt_back hwo hne rfl
    rw [hold] at hro
    exact ⟨S, e, S', T, n, hd, τs, vs₀, ηs, ζ, φ, rfl, hro⟩

/-- **The BC index of the field typing along a structural path is below the node's LLBCα index**
    (`Value.alphaS_le_alphaAt_foldPass`; the views of the crossed borrows are below their initial
    lifetimes, `Env.WellFormed.view_le_init`). -/
theorem Env.alphaS_retarget_m276A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String} {root : Value}
    {Q₀ : PathElems} {T : String} {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    {P : PathElems} (hget : Ω.bindings[i]? = some (.named x, root))
    (hrK : Read root Q₀ (.adt T n false hd τs vs ηs ζ φ)) (hk : k < vs.length)
    (hP : vs[k].StructAlong P) :
    BC.AlphaRetarget (Env.hctx Γ Ω)
      (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k].toBC
        (PathElems.toBCS P))
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hview : ∀ R₁ R₂ ℓ' α₀' α' τ_p_0' τ_p' w', P = R₁ ++ .deref :: R₂ →
      Read vs[k] R₁ (.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' w') →
      BC.LftLe (Env.hctx Γ Ω) α' (some α₀') :=
    fun R₁ _ ℓ' α₀' α' τ_p_0' τ_p' w' _ hr₁ => hwf.toWellFormed.view_le_init
      (EnvRead.base (π := ⟨i, Q₀ ++ .field k :: R₁⟩) hl
        (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hr₁)))
  have hle := Value.alphaS_le_alphaAt_foldPass
    (Α := Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) (Α' := Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀)
    P hP hview (fun β hβ => ⟨β, hβ, .refl⟩)
  exact fun β hβ => .inr (hle β hβ)

/-- **The field typing of a folded value, inverted along a structural path of its field `k`**
    (`BC.SubtypeTF.structPath_inv`, as in `Env.foldField_rebuild_struct`). -/
theorem Env.foldField_structInv_m276A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String} {root : Value}
    {Q₀ : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
    {P : PathElems} {N : Value} (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].StructAlong P) (hrN : Read vs[k] P N) :
    ∃ T_d, D.HasTypeDecl T T_d ∧ ∃ hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
      BC.SubtypeTF.StructPathInv D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀)
        vs[k].toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P)
        N.toBC := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  obtain ⟨T_d, hT, -, -, -, -, -, -, hlen, -, hty, hvs, -⟩ := hwfK
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hty
  have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := ((Values.WellFormed.get hvs k hk).weak hD).toBCWF
  exact ⟨T_d, hT, hk', BC.SubtypeTF.structPath_inv (Read.structAt_toBC hrN hP) hfwf
    ((hty trivial k hk hk').toTransFree hD hfwf)⟩

/-! ## The generic rewrite at a structural path of a folded field -/

/-- **A rewrite at a structural path of a folded field, re-checked by the inverted field
    typing**: given the congruent outcome of `BC.SubtypeTF.structPath_inv` at the field type's
    node `τQ` (its rebuild `hreb`), a node `u` with `N ≤ u` at `N`'s index, well formed and valid
    there, whose view is below `τQ` (trans-free, at the BC index), keeping `act_realized`, whose
    borrows and anchors are `N`'s, replaces `N`: an `Env.FoldFieldRewrite` with its `reorg`
    bundle. -/
theorem Env.foldFieldRewrite_struct_m276A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles) {i : Nat} {x : String} {root : Value}
    {Q₀ : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
    {P : PathElems} {N u : Value} {T_d : BC.TypeDecl} {τQ : BC.Ty}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].StructAlong P) (hrN : Read vs[k] P N)
    (hnest : ¬ root.FoldAboveAlong_m276A Q₀) (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hreb : ∀ w σ', BC.Ty.ReplaceAt vs[k].toBC (PathElems.toBCS P) N.toBC w σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω)
        (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k].toBC
          (PathElems.toBCS P)) w τQ →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hleaf : ∀ Λ, Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P) Λ N u)
    (hxwf : u.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P))
    (hxal : u.AllValidLifetimes (Env.hctx Γ Ω))
    (hu : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω)
      (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k].toBC
        (PathElems.toBCS P)) u.toBC τQ)
    (hact : N.ActRealized0_m257I → u.ActRealized0_m257I)
    (hxr : ∀ {R : PathElems} {y : Value}, Read u R y →
      ((∀ ℓ a₀ a p0 p w, y ≠ .mutBorrow ℓ a₀ a p0 p w) ∧
        (∀ ℓ a₀ t₀ a t, y ≠ .shrBorrow ℓ a₀ t₀ a t)) ∨ ∃ R', Read N R' y)
    (hanc : ∀ {Γa : BC.LftCtx},
      (N.AnchorsDead Γa → u.AnchorsDead Γa) ∧ (N.AnchorsContained Γa → u.AnchorsContained Γa)) :
    Env.ActRaiseDone_m276A D Δ Γ N u Ω i Q₀ (.field k :: P) := by
  obtain ⟨f', hwP⟩ := read_write_exists hrN u
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hFR : Env.FoldFieldRewrite D Δ Γ N u Ω (Ω.update i out) :=
    ⟨i, x, root, out, Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', hcur, hget, hQ₀, hrK, hwK,
      Value.StructAlong.loanSpine P hP, hrN, hwP, hleaf, hxwf, hxal,
      fun T_d' hT' _ => by
        cases hT.unique hT'
        exact (hreb _ _ (Write.toBC_replaceAt_struct P hP hrN hwP) hu).toSubtype,
      hact, rfl⟩
  obtain ⟨hr, hwf', hac', hcc', hbc, -, hh, ha⟩ := hFR.reorg hwf hhw hacyc hcc hxr hanc
  have hwAll : Write root (Q₀ ++ .field k :: P) u out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  refine ⟨_, hFR, hr, hwf', hac', hcc', hbc, hh, ha, x, out, ?_, hwAll.readback,
    Value.not_foldAboveAlong_write_m276A hwAll hnest⟩
  rw [Env.bindings_update Ω i out hget]
  simp [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1]

/-- The node read at a structural path of a folded field: well formed at its index, valid,
    hidden lifetimes live, anchors dead. -/
theorem Env.foldFieldNode_facts_m276A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {P : PathElems} {N : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].StructAlong P) (hrN : Read vs[k] P N) :
    N.WellFormed D Δ (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P) ∧
      N.AllValidLifetimes (Env.hctx Γ Ω) ∧ N.HiddenLive (Env.hctx Γ Ω) ∧
      N.AnchorsDead (Env.hctx Γ Ω) := by
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  have hPf := Value.StructAlong.foldedSpine P hP
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: P) := ⟨vs[k], List.getElem?_eq_getElem hk, hPf⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrN⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hnwf
  have hrAll : Read root (Q₀ ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hEN : EnvRead Ω ⟨i, Q₀ ++ .field k :: P⟩ N := .base hl hrAll
  have hbot : PathElem.bot ∉ Q₀ ++ .field k :: P := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ₀.var_bot_not_mem.2, hPf.var_bot_not_mem.2⟩
  exact ⟨hnwf, (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll,
    fun η hη => (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEN.hidden_subset η hη)),
    Read.anchorsDead_of_binding hhw hmem hrAll hbot⟩

/-! ## The three leaves -/

/-- **The `⊥`-wrap leaf** (Subtype-Bot at the node): the field type at the node is `⊥A`, `N`'s view
    forgettable at the BC index and compatible with `A`. The node becomes `⊥(some N) A`; its LLBCα
    forgettability comes from BC (`Forgettable.of_toBC`, at the node's index through
    `Env.alphaS_retarget_m276A`). -/
theorem Env.actRaise_bot_m276A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles) {i : Nat} {x : String} {root : Value}
    {Q₀ : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
    {P : PathElems} {N : Value} {T_d : BC.TypeDecl} {A : BC.Ty}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].StructAlong P) (hrN : Read vs[k] P N)
    (hnest : ¬ root.FoldAboveAlong_m276A Q₀) (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hreb : ∀ w σ', BC.Ty.ReplaceAt vs[k].toBC (PathElems.toBCS P) N.toBC w σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω)
        (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k].toBC
          (PathElems.toBCS P)) w (.bot A) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω)
      (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k].toBC
        (PathElems.toBCS P)) false N.toBC)
    (hcomp : BC.Compat D A N.toBC) (hA : A.WellFormed D Δ.toBC) :
    Env.ActRaiseDone_m276A D Δ Γ N (.bot (some N) A) Ω i Q₀ (.field k :: P) := by
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨hnwf, halN, hHLN, hancN⟩ :=
    Env.foldFieldNode_facts_m276A hwf hhw hget hQ₀ hrK hk hP hrN
  have hforg := Forgettable.of_toBC hD hnwf halN rfl
    (hfB.change_alpha (Env.alphaS_retarget_m276A hwf hget hrK hk hP)) hHLN hancN
  have hcompT : CompatType D N A := by
    unfold CompatType
    exact hcomp.symm
  have hxwf : (Value.bot (some N) A).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P) := by
    unfold Value.WellFormed
    exact ⟨hforg, hcompT, hnwf, hA⟩
  have hxal : (Value.bot (some N) A).AllValidLifetimes (Env.hctx Γ Ω) := by
    unfold Value.AllValidLifetimes
    exact halN
  exact Env.foldFieldRewrite_struct_m276A hwf hhw hacyc hcc hcur hget hQ₀ hrK hk hP hrN hnest hT
    hk' hreb (fun _ => .bot rfl rfl (.refl rfl) hforg hcompT) hxwf hxal
    (.refl (by simp [Value.toBC]))
    (Value.actRealized0_bot_m276A A) (fun hr => Value.read_botSome_m69D hr)
    fun {Γa} => ⟨fun _ => by simp [Value.AnchorsDead], fun h => by
      simpa [Value.AnchorsContained] using h⟩

/-- A read below an activated reserved loan whose content's borrows are those of `c` finds no
    borrow, or a node of the activated reserved loan over `c`. -/
theorem Value.read_arl_content_m276A {a a' β β' : Option Lifetime}
    {τ_p τ_c τ_f τ_p' τ_c' τ_f' : BC.Ty} {c c' : Value}
    (hxr : ∀ {R : PathElems} {y : Value}, Read c' R y →
      ((∀ ℓ a₀ a p0 p w, y ≠ .mutBorrow ℓ a₀ a p0 p w) ∧
        (∀ ℓ a₀ t₀ a t, y ≠ .shrBorrow ℓ a₀ t₀ a t)) ∨ ∃ R', Read c R' y)
    {R : PathElems} {y : Value} (hr : Read (.activatedResLoan a' τ_p' τ_c' β' τ_f' c') R y) :
    ((∀ ℓ a₀ a p0 p w, y ≠ .mutBorrow ℓ a₀ a p0 p w) ∧
      (∀ ℓ a₀ t₀ a t, y ≠ .shrBorrow ℓ a₀ t₀ a t)) ∨
      ∃ R', Read (.activatedResLoan a τ_p τ_c β τ_f c) R' y := by
  cases R with
  | nil =>
      cases Read.det hr (.base rfl rfl)
      exact .inl ⟨(fun _ _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ h => by cases h)⟩
  | cons e R =>
      obtain ⟨c₀, hc₀, hrc⟩ := Read.cons_iff.mp hr
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc₀
          subst hc₀
          rcases hxr hrc with h | ⟨R', hR'⟩
          · exact .inl h
          · exact .inr ⟨.loan :: R', Read.cons_iff.mpr ⟨c, by simp [Value.childAt], hR'⟩⟩
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc₀

/-- **The raise leaf** (Subtype-ReservedLoan / Refl / ReservedLoan-Right at the node): the field
    type at the node is `⌊α' res (P'|C') β' F⌋`, `N`'s view is below it (`hhdr`), `α' ≤ a`
    (`hle`), and the node's own re-check type is below the target's (`hpre`). The TARGET is the
    content type `mut_loan β' F` (below which `c`'s view lies, well formed and valid); for every
    content `c'` realized there the node becomes `ARL(a, P', C', β', F, c')` — keeping its dead
    reservation lifetime `a` — by LLBCα `Subtype.activatedResLoan` (`Subtype.actRaise_leaf_m264I`),
    an `Env.FoldFieldRewrite` with the `reorg` bundle. -/
theorem Env.actRaise_raise_m276A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles) {i : Nat} {x : String} {root : Value}
    {Q₀ : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
    {P : PathElems} {a β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty} {c : Value}
    {T_d : BC.TypeDecl} {α' β' : Option Lifetime} {P' C' F : BC.Ty}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].StructAlong P) (hrN : Read vs[k] P (.activatedResLoan a τ_p τ_c β τ_f c))
    (hnest : ¬ root.FoldAboveAlong_m276A Q₀) (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hreb : ∀ w σ', BC.Ty.ReplaceAt vs[k].toBC (PathElems.toBCS P)
        (Value.activatedResLoan a τ_p τ_c β τ_f c).toBC w σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω)
        (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k].toBC
          (PathElems.toBCS P)) w (.resLoan α' P' C' β' F) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hwfQ : (BC.Ty.resLoan α' P' C' β' F).WellFormed D Δ.toBC)
    (hvQ : BC.Ty.ValidLifetimes (Env.hctx Γ Ω) (.resLoan α' P' C' β' F))
    (hhdr : BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k].toBC
        (PathElems.toBCS P)) (.resLoan a τ_p τ_c β τ_f) (.resLoan α' P' C' β' F))
    (hle : BC.LftLe (Env.hctx Γ Ω) α' a)
    (hpre : BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k].toBC
        (PathElems.toBCS P)) (.mutLoan β τ_f) (.mutLoan β' F)) :
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P)
        c.toBC (.mutLoan β' F) ∧
      F.WellFormed D Δ.toBC ∧ F.ValidLifetimes (Env.hctx Γ Ω) ∧
      BC.LftValid (Env.hctx Γ Ω) β' ∧
      ∀ c', Value.ContentRealTo_m276A D Δ (Env.hctx Γ Ω)
          (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P)
          c c' β' F →
        Env.ActRaiseDone_m276A D Δ Γ (.activatedResLoan a τ_p τ_c β τ_f c)
          (.activatedResLoan a P' C' β' F c') Ω i Q₀ (.field k :: P) := by
  obtain ⟨hnwf, halN, -, -⟩ := Env.foldFieldNode_facts_m276A hwf hhw hget hQ₀ hrK hk hP hrN
  have hret := Env.alphaS_retarget_m276A hwf hget hrK hk hP
  obtain ⟨hda, hNty, -, hcty⟩ := hnwf
  obtain ⟨hva, -, -, -, -, -⟩ := halN
  obtain ⟨hcPC, hcPF, hwP', hwC', hwF, -, hclβ'⟩ := BC.Ty.WellFormed.resLoan_iff.mp hwfQ
  obtain ⟨-, hvβ', hvP', hvC', hvF⟩ := BC.Ty.ValidLifetimes_resLoan.mp hvQ
  have hclα := (BC.Ty.WellFormed.resLoan_iff.mp hNty).2.2.2.2.2.1
  rw [BC.LftVar.monadLift_eq_ofOpt, BC.LftValidV_ofOpt] at hvβ'
  refine ⟨.trans hcty (hpre.retarget_alpha hret), hwF, hvF, hvβ', fun c' hc' => ?_⟩
  obtain ⟨hcc', hex, hwc', hvc', hxr, hanc, hact⟩ := hc'
  have hhdr' : BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P)
      (.resLoan a τ_p τ_c β τ_f) (.resLoan a P' C' β' F) :=
    .trans (hhdr.retarget_alpha hret) (.resLoan rfl rfl (.deadLe hda) .refl .refl .refl .refl)
  have hre : BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P)
      c'.toBC (.mutLoan β' F) := by
    rw [hex]
    exact .refl
  have hxwf : (Value.activatedResLoan a P' C' β' F c').WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P) := by
    unfold Value.WellFormed
    exact ⟨hda, BC.Ty.WellFormed.resLoan_iff.mpr ⟨hcPC, hcPF, hwP', hwC', hwF, hclα, hclβ'⟩,
      hwc', hre⟩
  have hxal : (Value.activatedResLoan a P' C' β' F c').AllValidLifetimes (Env.hctx Γ Ω) := by
    unfold Value.AllValidLifetimes
    exact ⟨hva, hvβ', hvc', hvP', hvC', hvF⟩
  exact Env.foldFieldRewrite_struct_m276A hwf hhw hacyc hcc hcur hget hQ₀ hrK hk hP hrN hnest hT
    hk' hreb (Subtype.actRaise_leaf_m264I hhdr' hda hcc' hre) hxwf hxal
    (.resLoan (by simp [Value.toBC]) rfl hle .refl (.refl rfl) (.refl rfl) (.refl rfl) hwP')
    (fun hN => Value.actRealized0_raise_m276A hN hact hex)
    (fun hr => Value.read_arl_content_m276A hxr hr)
    fun {Γa} => ⟨fun h => by
      simp only [Value.AnchorsDead] at h ⊢
      exact hanc.1 h, fun h => by
      simp only [Value.AnchorsContained] at h ⊢
      exact hanc.2 h⟩

/-- **The elimination leaf** (the focused activation Subtype-ReservedLoan-Left at the node): the
    field typing relaxes the current `τ_c` to `e` (at the reservation's filter), forgets
    `&∅ mut (τ_p | e)`, and relates the node's own re-check type `mut_loan β τ_f` to the field
    type's node `τQ` (`hcont`, any `τQ`). The TARGET is the node's own `mut_loan β τ_f`; for every
    content `w` realized there (exact) the node becomes `w`: LLBCα `Subtype.activatedResLoan` to
    the empty reservation `ARL(∅, τ_p, e, β, τ_f, c)`, then `Subtype.activatedResLoanLeft`
    (`Subtype.actElim_leaf_m267C`'s rule), an `Env.FoldFieldRewrite` with the `reorg` bundle. -/
theorem Env.actRaise_elim_m276A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles) {i : Nat} {x : String} {root : Value}
    {Q₀ : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
    {P : PathElems} {a β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty} {c : Value}
    {T_d : BC.TypeDecl} {τQ e : BC.Ty}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].StructAlong P) (hrN : Read vs[k] P (.activatedResLoan a τ_p τ_c β τ_f c))
    (hnest : ¬ root.FoldAboveAlong_m276A Q₀) (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hreb : ∀ w σ', BC.Ty.ReplaceAt vs[k].toBC (PathElems.toBCS P)
        (Value.activatedResLoan a τ_p τ_c β τ_f c).toBC w σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω)
        (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k].toBC
          (PathElems.toBCS P)) w τQ →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hce : BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (BC.LftSet.filterLe (Env.hctx Γ Ω) a
        (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k].toBC
          (PathElems.toBCS P))) τ_c e)
    (hfg : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τ_p e))
    (hcont : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω)
      (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k].toBC
        (PathElems.toBCS P)) (.mutLoan β τ_f) τQ) :
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P)
        c.toBC (.mutLoan β τ_f) ∧
      τ_f.WellFormed D Δ.toBC ∧ τ_f.ValidLifetimes (Env.hctx Γ Ω) ∧
      BC.LftValid (Env.hctx Γ Ω) β ∧
      ∀ w, Value.ContentRealTo_m276A D Δ (Env.hctx Γ Ω)
          (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P)
          c w β τ_f →
        Env.ActRaiseDone_m276A D Δ Γ (.activatedResLoan a τ_p τ_c β τ_f c) w Ω i Q₀
          (.field k :: P) := by
  obtain ⟨hnwf, halN, -, -⟩ := Env.foldFieldNode_facts_m276A hwf hhw hget hQ₀ hrK hk hP hrN
  have hret := Env.alphaS_retarget_m276A hwf hget hrK hk hP
  obtain ⟨hda, hNty, -, hcty⟩ := hnwf
  obtain ⟨-, hvβ, -, -, -, hvτf⟩ := halN
  obtain ⟨-, -, -, -, hwτf, -, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hNty
  refine ⟨hcty, hwτf, hvτf, hvβ, fun w hw => ?_⟩
  obtain ⟨hcw, hwv, hwwf, hwal, hxr, hanc, hact⟩ := hw
  have hleaf : ∀ Λ, Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P) Λ
      (.activatedResLoan a τ_p τ_c β τ_f c) w := fun Λ =>
    .transRule
      (.activatedResLoan (α' := none) (τ'_c := e) rfl rfl
        (.resLoan rfl rfl (.deadLe (.emptyDead rfl)) .refl .refl
          (hce.retarget_alpha (BC.AlphaRetarget.filterLe hret)) .refl)
        (.emptyDead rfl) (.refl rfl) hcty)
      (.activatedResLoanLeft rfl hfg (.emptyDead rfl) (hcw _) hwv)
  have hu : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω)
      (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k].toBC
        (PathElems.toBCS P)) w.toBC τQ := by
    rw [hwv]
    exact hcont
  exact Env.foldFieldRewrite_struct_m276A hwf hhw hacyc hcc hcur hget hQ₀ hrK hk hP hrN hnest hT
    hk' hreb hleaf hwwf hwal hu (fun hN => Value.actRealized0_elim_m276A hN hact)
    (fun hr => (hxr hr).imp_right fun ⟨R', hR'⟩ => ⟨.loan :: R', Read.cons_iff.mpr
      ⟨c, by simp [Value.childAt], hR'⟩⟩)
    fun {Γa} => ⟨fun h => by
      simp only [Value.AnchorsDead] at h
      exact hanc.1 h, fun h => by
      simp only [Value.AnchorsContained] at h
      exact hanc.2 h⟩

/-- A Dead-Right crossing along a path is one along any extension of it. -/
theorem BC.SubtypeTF.DeadRightAlong.append_m276A {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {σ τ : BC.Ty} {Q : BC.PathElems}
    (h : BC.SubtypeTF.DeadRightAlong D Δ Γ Α σ τ Q) (R : BC.PathElems) :
    BC.SubtypeTF.DeadRightAlong D Δ Γ Α σ τ (Q ++ R) := by
  obtain ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, hQ, h₁, h₂, h₃⟩ := h
  exact ⟨Q₁, Q₂ ++ R, α, β, τ_p, τ_c, τ'_p, τ'_c, by rw [hQ]; simp, h₁, h₂, h₃⟩

/-- **The ⊥-above leaf** (m264's gap c, closed by m267C): the field type leaves the structural heads
    strictly above the node at a `⊥A` (at the BC prefix `Q₁` of the node's path). The value node
    `anc` at the matching prefix `P₁` of `P` is structural, its view is below `⊥A` and so
    (Subtype-Bot inverted at a structural head, `BC.SubtypeTF.bot_inv_shape`) forgettable:
    `anc ↦ ⊥(some anc) A` (`Env.actRaise_bot_m276A` at `anc`), which buries the activated node. Or
    a Dead-Right crossing on the prefix (residue `crossDR`). -/
theorem Env.actRaise_botAbove_m276A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles) {i : Nat} {x : String} {root : Value}
    {Q₀ : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
    {P : PathElems} {N : Value} {T_d : BC.TypeDecl}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].StructAlong P) (hrN : Read vs[k] P N)
    (hnest : ¬ root.FoldAboveAlong_m276A Q₀) (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    {Q₁ : BC.PathElems} {e : BC.PathElem} {Q₂ : BC.PathElems} {A : BC.Ty}
    (hQ : PathElems.toBCS P = Q₁ ++ e :: Q₂)
    (hst₁ : BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q₁ (.bot A)) :
    BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀)
        vs[k].toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P) ∨
      ∃ (P₁ P₂ : PathElems) (anc : Value), P = P₁ ++ P₂ ∧ P₂ ≠ [] ∧ Read vs[k] P₁ anc ∧
        Env.ActRaiseDone_m276A D Δ Γ anc (.bot (some anc) A) Ω i Q₀ (.field k :: P₁) := by
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨P₁, P₂, rfl, hP₁b, hP₂b⟩ := PathElems.toBCS_eq_append_arlLoan hQ
  have hP₂ne : P₂ ≠ [] := fun h => by
    subst h
    simp [PathElems.toBCS] at hP₂b
  obtain ⟨anc, hra, -⟩ := hrN.split
  have hP₁ := Value.StructAlong.prefix_fdr hP hra
  -- the view of `anc` has a structural head
  have hsN := Read.structAt_toBC hrN hP
  rw [PathElems.toBCS_append_fpn, hP₁b, hP₂b] at hsN
  obtain ⟨m, hm₁, hm₂⟩ := BC.Ty.StructAt.split_drr hsN
  have hsa := Read.structAt_toBC hra hP₁
  rw [hP₁b] at hsa
  have hmeq : anc.toBC = m := hsa.det hm₁
  have hshape : m.ForgetShape := by
    cases hm₂ with
    | box => trivial
    | tuple => trivial
    | cons => trivial
    | mutBorrow => trivial
  obtain ⟨T_d', hT', hk'', hinv⟩ := Env.foldField_structInv_m276A hwf hget hQ₀ hrK hk hP₁ hra
  cases hT.unique hT'
  rcases hinv with ⟨τQ, hst, hsub, hreb⟩ | ⟨Q₁', e', Q₂', τ₁', hQ', hst', hn'⟩ | hdr
  · rw [hP₁b] at hst
    cases hst.det hst₁
    obtain ⟨hnwf, -, -, -⟩ := Env.foldFieldNode_facts_m276A hwf hhw hget hQ₀ hrK hk hP₁ hra
    have hwm : m.WellFormed D Δ.toBC := hmeq ▸ (hnwf.weak hD).toBCWF
    rw [hmeq] at hsub
    obtain ⟨hτw, -⟩ := Env.fieldNode_wf_valid_m69D hwf hget hQ₀ hrK hT hk'
      (BC.Ty.StructAt.loanAtFP_m276A hst₁)
    rcases BC.SubtypeTF.bot_inv_shape hsub hshape with hfB | ⟨β, τ, hm | hm, -⟩
    · refine .inr ⟨P₁, P₂, anc, rfl, hP₂ne, hra, Env.actRaise_bot_m276A hwf hhw hacyc hcc hcur
        hget hQ₀ hrK hk hP₁ hra hnest hT hk' (fun w σ' hr hw => hreb w σ' hr hw)
        (hmeq ▸ hfB) (hmeq ▸ (BC.Compat.bot_right (hsub.toSubtype.toCompat hD hwm)).symm)
        (BC.Ty.WellFormed.bot_iff.mp hτw)⟩
    · subst hm
      cases hm₂
    · subst hm
      cases hm₂
  · rw [hP₁b] at hQ'
    rw [hQ'] at hst₁
    exact absurd (hst₁.prefix_structHead hst') hn'
  · rw [PathElems.toBCS_append_fpn]
    exact .inl (BC.SubtypeTF.DeadRightAlong.append_m276A hdr _)

/-! ## The producer -/

/-- **The dispatch at the node** (the congruent outcome of the field-typing inversion): on the
    trans-free judgement `⌊a res (τ_p|τ_c) β τ_f⌋ ≤ τQ` relating the activated node's view to the
    field type's node `τQ` (well formed, valid; `hreb` its rebuild): Refl / ReservedLoan /
    ReservedLoan-Right → raise; ReservedLoan-Left → eliminate; Bot → ⊥-wrap; MutableLoan-Right
    (a target-only mutable loan layer, same context and index) → the same dispatch below the layer
    (recursion on `τQ`); the remaining rules → the shape residue (a borrow type: Dead-Right /
    ReservedBorrow-Right at the node; a loan type: RightForget / SharedLoan-Right). -/
theorem Env.actRaise_nodeStep_m276A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles) {i : Nat} {x : String} {root : Value}
    {Q₀ : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
    {P : PathElems} {a β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty} {c : Value}
    {T_d : BC.TypeDecl}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].StructAlong P) (hrN : Read vs[k] P (.activatedResLoan a τ_p τ_c β τ_f c))
    (hnest : ¬ root.FoldAboveAlong_m276A Q₀) (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) {τQ : BC.Ty}
    (hτw : τQ.WellFormed D Δ.toBC) (hτv : BC.Ty.ValidLifetimes (Env.hctx Γ Ω) τQ)
    (hsub : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω)
      (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k].toBC
        (PathElems.toBCS P)) (.resLoan a τ_p τ_c β τ_f) τQ)
    (hreb : ∀ w σ', BC.Ty.ReplaceAt vs[k].toBC (PathElems.toBCS P)
        (Value.activatedResLoan a τ_p τ_c β τ_f c).toBC w σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω)
        (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k].toBC
          (PathElems.toBCS P)) w τQ →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hrec : ∀ (α : Option Lifetime) (τ' : BC.Ty), τQ = .mutLoan α τ' → τ'.WellFormed D Δ.toBC →
      BC.Ty.ValidLifetimes (Env.hctx Γ Ω) τ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω)
        (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k].toBC
          (PathElems.toBCS P)) (.resLoan a τ_p τ_c β τ_f) τ' →
      (∀ w σ', BC.Ty.ReplaceAt vs[k].toBC (PathElems.toBCS P)
          (Value.activatedResLoan a τ_p τ_c β τ_f c).toBC w σ' →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω)
          (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k].toBC
            (PathElems.toBCS P)) w τ' →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) →
      (((∃ α p c', τ' = .mutBorrow α p c') ∨ (∃ α t, τ' = .shrBorrow α t) ∨
          (∃ α p β f, τ' = .resBorrow α p β f)) ∨
        ((∃ α t, τ' = .mutLoan α t) ∨ (∃ α t, τ' = .shrLoan α t))) ∨
        Env.ActRaiseLeafOut_m276A D Δ Γ Ω i root Q₀ vs[k] k P a τ_p τ_c β τ_f c) :
      (((∃ α p c', τQ = .mutBorrow α p c') ∨ (∃ α t, τQ = .shrBorrow α t) ∨
          (∃ α p β f, τQ = .resBorrow α p β f)) ∨
        ((∃ α t, τQ = .mutLoan α t) ∨ (∃ α t, τQ = .shrLoan α t))) ∨
        Env.ActRaiseLeafOut_m276A D Δ Γ Ω i root Q₀ vs[k] k P a τ_p τ_c β τ_f c := by
  have htoBC : (Value.activatedResLoan a τ_p τ_c β τ_f c).toBC = .resLoan a τ_p τ_c β τ_f := by
    simp [Value.toBC]
  obtain ⟨hnwf, -, -, -⟩ := Env.foldFieldNode_facts_m276A hwf hhw hget hQ₀ hrK hk hP hrN
  obtain ⟨hda, hNty, -, -⟩ := hnwf
  obtain ⟨hpc, hpf, -, -, -, -, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hNty
  have hsubS := hsub.toSubtype
  cases hsub with
  | refl he =>
      subst he
      exact .inr (.inr (.inl ⟨τ_p, τ_c, β, τ_f, Env.actRaise_raise_m276A hwf hhw hacyc hcc
        hcur hget hQ₀ hrK hk hP hrN hnest hT hk' hreb hτw hτv hsubS .refl .refl⟩))
  | resLoan h0 h1 hge hle hp hc hf hwp =>
      simp only [BC.Ty.resLoan.injEq, BC.LftVar.monadLift_inj] at h0
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h0
      subst h1
      exact .inr (.inr (.inl ⟨_, _, _, _, Env.actRaise_raise_m276A hwf hhw hacyc hcc
        hcur hget hQ₀ hrK hk hP hrN hnest hT hk' hreb hτw hτv hsubS hge
        (.mutLoan rfl rfl hle hf.toSubtype)⟩))
  | resLoanLeft h0 hpc' hcf hce hce' hfg hcont hwp =>
      simp only [BC.Ty.resLoan.injEq, BC.LftVar.monadLift_inj] at h0
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h0
      exact .inr (.inr (.inr (Env.actRaise_elim_m276A hwf hhw hacyc hcc hcur hget hQ₀
        hrK hk hP hrN hnest hT hk' hreb hce hfg hcont)))
  | resLoanRight h1 hdead hpc' hcf hin hwp hwc =>
      subst h1
      exact .inr (.inr (.inl ⟨_, _, _, _, Env.actRaise_raise_m276A hwf hhw hacyc hcc
        hcur hget hQ₀ hrK hk hP hrN hnest hT hk' hreb hτw hτv hsubS (.deadLe hdead)
        (.trans (.resLoanDeadRight rfl rfl (by decide) hda hpc (hpc.symm.trans hpf))
          hin.toSubtype)⟩))
  | bot h0 h1 hfB hcomp hA =>
      subst h1
      exact .inr (.inl ⟨_, Env.actRaise_bot_m276A hwf hhw hacyc hcc hcur hget hQ₀ hrK hk hP
        hrN hnest hT hk' hreb (by rw [htoBC, h0]; exact hfB) (by rw [htoBC, h0]; exact hcomp)
        hA⟩)
  | mutLoanRight h0 h1 hin =>
      subst h0 h1
      rcases hrec _ _ rfl
          (BC.Ty.WellFormed.mutLoan_iff.mp hτw).1 (BC.Ty.ValidLifetimes_mutLoan.mp hτv).2 hin
          (fun w σ' hr hw => hreb w σ' hr (.mutLoanRight rfl rfl hw)) with - | hb | hr | he
      · exact .inl (.inr (.inl ⟨_, _, rfl⟩))
      · exact .inr (.inl hb)
      · exact .inr (.inr (.inl hr))
      · exact .inr (.inr (.inr he))
  | resBorrowRight h1 =>
      exact .inl (.inl (.inr (.inr ⟨_, _, _, _, h1⟩)))
  | mutBorrowDeadRight h1 =>
      exact .inl (.inl (.inl ⟨_, _, _, h1⟩))
  | shrBorrowDeadRight h1 =>
      exact .inl (.inl (.inr (.inl ⟨_, _, h1⟩)))
  | mutLoanRightForget h0 h1 =>
      exact .inl (.inr (.inl ⟨_, _, h1⟩))
  | shrLoanRight h0 h1 =>
      exact .inl (.inr (.inr ⟨_, _, h1⟩))
  | _ => contradiction


/-- The dispatch at the node, by induction on a bound of `τQ`'s size (for the MutableLoan-Right
    peel of `Env.actRaise_nodeStep_m276A`). -/
theorem Env.actRaise_nodeAux_m276A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles) {i : Nat} {x : String} {root : Value}
    {Q₀ : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
    {P : PathElems} {a β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty} {c : Value}
    {T_d : BC.TypeDecl}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].StructAlong P) (hrN : Read vs[k] P (.activatedResLoan a τ_p τ_c β τ_f c))
    (hnest : ¬ root.FoldAboveAlong_m276A Q₀) (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) :
    ∀ (m : Nat) (τQ : BC.Ty), τQ.size < m → τQ.WellFormed D Δ.toBC →
      BC.Ty.ValidLifetimes (Env.hctx Γ Ω) τQ →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω)
        (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k].toBC
          (PathElems.toBCS P)) (.resLoan a τ_p τ_c β τ_f) τQ →
      (∀ w σ', BC.Ty.ReplaceAt vs[k].toBC (PathElems.toBCS P)
          (Value.activatedResLoan a τ_p τ_c β τ_f c).toBC w σ' →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω)
          (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k].toBC
            (PathElems.toBCS P)) w τQ →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) →
      (((∃ α p c', τQ = .mutBorrow α p c') ∨ (∃ α t, τQ = .shrBorrow α t) ∨
          (∃ α p β f, τQ = .resBorrow α p β f)) ∨
        ((∃ α t, τQ = .mutLoan α t) ∨ (∃ α t, τQ = .shrLoan α t))) ∨
        Env.ActRaiseLeafOut_m276A D Δ Γ Ω i root Q₀ vs[k] k P a τ_p τ_c β τ_f c := by
  intro m
  induction m with
  | zero => exact fun _ hm => absurd hm (Nat.not_lt_zero _)
  | succ m ih =>
    intro τQ hm hτw hτv hsub hreb
    refine Env.actRaise_nodeStep_m276A hwf hhw hacyc hcc hcur hget hQ₀ hrK hk hP hrN hnest hT hk'
      hτw hτv hsub hreb fun α τ' he hw' hv' hsub' hreb' => ?_
    subst he
    exact ih τ' (by simp only [BC.Ty.size] at hm; omega) hw' hv' hsub' hreb'

/-- **The ActRAISE producer on structural field paths at `ζ = none`** (S2-1 of m264, corrected by
    m267C). An activated reserved loan `N = ARL(a, τ_p, τ_c, β, τ_f, c)` is read at the structural
    path `P` of the field `k` of the folded value `K` at the folded spine `Q₀` of the named binding
    `i` of the current frame. Named premises excluding the gaps: **e** — `K`'s anchor is `none`
    (`hrK`); **f** — `P` is structural (`hP`: no live reservation, hence no current, on the field
    path); **k** — no folded value strictly above `Q₀` (`hnest`; kept by every step). Then, with
    the field type `τ_k` of `K` (`T_d`), one of:
    * a named residue (`Env.ActRaiseResidue_m276A`: Dead-Right crossing on `P`, a non-structural
      field-type head above the node, Dead-Right / reserved borrow at the node, a target-only loan
      layer at the node);
    * **⊥-above** done: a structural ancestor `anc` of `N` at a strict prefix `P₁` of `P`, where the
      field type has a `⊥`, wrapped `anc ↦ ⊥(some anc) A` (`N` is buried);
    * a leaf at the node (`Env.ActRaiseLeafOut_m276A`): **⊥-wrap** done (`N ↦ ⊥(some N) A`, a `⊥`
      at the node); **raise**: a target `mut_loan β' F` and, for every content `c'` realized there,
      the step `N ↦ ARL(a, P', C', β', F, c')`; **eliminate**: the target `mut_loan β τ_f` and, for
      every content `w` realized there, the step `N ↦ w`.
    Every step is an `Env.FoldFieldRewrite` (an `Env.ActRaiseStep_m267C`) with the
    `Env.FoldFieldRewrite.reorg` bundle, its `act_realized` clause discharged. -/
theorem Env.actRaise_produce_m276A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles) {i : Nat} {x : String} {root : Value}
    {Q₀ : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
    {P : PathElems} {a β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty} {c : Value}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].StructAlong P) (hrN : Read vs[k] P (.activatedResLoan a τ_p τ_c β τ_f c))
    (hnest : ¬ root.FoldAboveAlong_m276A Q₀) :
    ∃ T_d, D.HasTypeDecl T T_d ∧ ∃ hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
      Env.ActRaiseResidue_m276A D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀)
          vs[k].toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P) ∨
        (∃ (P₁ P₂ : PathElems) (anc : Value) (A : BC.Ty), P = P₁ ++ P₂ ∧ P₂ ≠ [] ∧
          Read vs[k] P₁ anc ∧
          Env.ActRaiseDone_m276A D Δ Γ anc (.bot (some anc) A) Ω i Q₀ (.field k :: P₁)) ∨
        Env.ActRaiseLeafOut_m276A D Δ Γ Ω i root Q₀ vs[k] k P a τ_p τ_c β τ_f c := by
  obtain ⟨T_d, hT, hk', hinv⟩ := Env.foldField_structInv_m276A hwf hget hQ₀ hrK hk hP hrN
  refine ⟨T_d, hT, hk', ?_⟩
  rcases hinv with ⟨τQ, hst, hsub, hreb⟩ | habove | hdr
  · have htoBC : (Value.activatedResLoan a τ_p τ_c β τ_f c).toBC = .resLoan a τ_p τ_c β τ_f := by
      simp [Value.toBC]
    rw [htoBC] at hsub
    obtain ⟨hτw, hτv⟩ := Env.fieldNode_wf_valid_m69D hwf hget hQ₀ hrK hT hk'
      (BC.Ty.StructAt.loanAtFP_m276A hst)
    rcases Env.actRaise_nodeAux_m276A hwf hhw hacyc hcc hcur hget hQ₀ hrK hk hP hrN hnest hT hk'
        (τQ.size + 1) τQ (Nat.lt_succ_self _) hτw hτv hsub hreb with hres | hl
    · rcases hres with hdrn | htln
      · exact .inl (.inr (.inr (.inl ⟨τQ, hst, hdrn⟩)))
      · exact .inl (.inr (.inr (.inr ⟨τQ, hst, htln⟩)))
    · exact .inr (.inr hl)
  · obtain ⟨Q₁, e, Q₂, τ₁, hQ, hst₁, hns⟩ := habove
    by_cases hb : ∃ A, τ₁ = .bot A
    · obtain ⟨A, rfl⟩ := hb
      rcases Env.actRaise_botAbove_m276A hwf hhw hacyc hcc hcur hget hQ₀ hrK hk hP hrN hnest hT hk'
          hQ hst₁ with hdr | ⟨P₁, P₂, anc, hPe, hne, hra, hdone⟩
      · exact .inl (.inl hdr)
      · exact .inr (.inl ⟨P₁, P₂, anc, A, hPe, hne, hra, hdone⟩)
    · exact .inl (.inr (.inl ⟨Q₁, e, Q₂, τ₁, hQ, hst₁, hns, fun A h => hb ⟨A, h⟩⟩))
  · exact .inl (.inl hdr)

end BorrowCheck.LLBCA

end
