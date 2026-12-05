module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitOSV
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.DeadGoodPath256
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.RefinementViews
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterRevealedEnd
public import BorrowCheck.LLBCA.Proofs.Typing.HideSubsumed
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.CovWit441
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SlrStep453
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SlrStepA512

@[expose] public section

/-!
# The walk's cover along the End exit pass (round m437A)

`reports/bc3-wA-m437.md`, `reports/bc3-wA-m436.md` cp. 2–3, `reports/bc3-wI-m400.md` cp. 3. The row
`Env.ActOtherOpen.rnfBad` (m436A's form) is exactly "the walk's violator has no cover at the walk
state". This file states the cover in the form that every step of the End exit pass keeps
(`Env.CovAt_m437A`: `M` itself forgettable, or a dead-good node at a VISIBLE prefix of `M`'s path —
`Value.VisibleAlong` is "every node strictly above is transparent", so such a node is the first
opaque node of the path or above it), for the walk's subjects (`Env.CovSubj_m437A`: the violator's
facts at a current-frame root not named in `E`), as a state fact (`Env.WalkCov_m437A`), and proves it
kept by a rewrite of one node (`Env.WalkCov_m437A.rewrite`), the shape of every step of the pass:

* the node conditions (`Value.CovRw_m437A`): the new node's pin children are the old one's, its
  visible children along them too, it blocks pinning wherever the old one does, and it is no
  mutable borrow with a view;
* a write at a visible position keeps the node's BC view (the pass keeps every binding's BC view);
* a subject strictly above the written position, which sees it, either cannot exist ((CF) at the
  written position, `Env.CrossNonSubj_m230I.covF_m437A`) or sees a BC-lowering write (LOWER's
  `dead ↦ ∅`, ActHIDE), which keeps its forgettability (`BC.Forgettable.subtype`).
-/

namespace BorrowCheck.LLBCA

open BorrowCheck

/-! ### (b) Forgettability under kill, LLBCα-side twin of BC's private `Forgettable.killSet_mono` -/

/-- (m437A) **BC forgettability survives killing a set of lifetimes** (the LLBCα-side twin of BC's
    private `Forgettable.killSet_mono`, by `BC.Forgettable.mono` and `BC.Ctx.Le.killSet_self`). -/
theorem BC.Forgettable.killSet_mono_m437A {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {v : BC.Ty} (Alpha : Finset Lifetime)
    (h : BC.Forgettable D Δ Γ Α inside v) : BC.Forgettable D Δ (Γ.kill Alpha) Α inside v :=
  h.mono (BC.Ctx.Le.killSet_self Γ Alpha)

/-! ### The cover and its subjects -/

/-- Proof-only (round m454A, `reports/bc3-wA-m454.md`): **the path `P` of `root` passes an activated
    reserved loan whose content reaches the end of `P` along a loan spine crossing no activated node
    and no folded value** (`Value.LoanSpineAlong false`). It is the shape of the only reader of the
    walk's cover, the R-NF branch of `Env.exitLiveWalk_actOther_res` (`M` below
    `ARL(…, FML(γ, v))` along a structural path of `v`). No step of the post-phase walk but AWc
    writes strictly below an activated reserved loan (W, DRG and ARL-LIFT walk along
    `Value.LoanSpineAlong false` paths, RAISE-DR through activated reserved BORROWS only), so the
    walk's chain crossings (m451A's counter-shape) do not reach these subjects. -/
def Value.ArlSpine_m454A (root : Value) (P : PathElems) : Prop :=
  ∃ (Q S : PathElems) (a : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
    (c : Value), P = Q ++ .loan :: S ∧ Read root Q (.activatedResLoan a τ_p τ_c β τ_f c) ∧
    c.LoanSpineAlong false S

/-- Proof-only (round m456A, `reports/bc3-wA-m456.md`): **every step of the path is structural**
    (`deref` or a field). -/
def PathElems.StructSteps_m456A (S : PathElems) : Prop :=
  ∀ e ∈ S, e = .deref ∨ ∃ i, e = .field i

/-- Proof-only (round m456A, `reports/bc3-wA-m456.md`, item (b)): **the path `P` of `root` passes an
    activated reserved loan whose content is a fake mutable loan, and reaches the end of `P` along a
    structural loan spine of the fake loan's content** — exactly the shape of the cover's only
    reader (the R-NF branch of `Env.exitLiveWalk_actOther_res`: `M` below `ARL(…, FML(γ, v))`, `v`
    structural along `R`). It narrows m454A's `Value.ArlSpine_m454A`: an ARL the post-phase walk
    creates wraps a HOLDER of a live reservation (`Value.HoldsLiveResW`), whose fake loan's child is
    again a holder, never a structural path's start, so the walk never creates such a subject. -/
def Value.ArlFml_m456A (root : Value) (P : PathElems) : Prop :=
  ∃ (Q S : PathElems) (a : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
    (γ : Option Lifetime) (v : Value), P = Q ++ .loan :: .loan :: S ∧
    Read root Q (.activatedResLoan a τ_p τ_c β τ_f (.fakeMutLoan γ v)) ∧
    v.LoanSpineAlong false S ∧ PathElems.StructSteps_m456A S

/-- Proof-only (round m437A): **a subject of the walk's cover** — the facts of a walk violator
    (`Env.WalkViolator`) that are about the violator itself: a mutable borrow `M` with a hidden
    unprotected view at a pin path of a CURRENT-frame named binding whose name is not in `E`,
    pinnable for its hidden unprotected initial lifetime's chain, not visible. Round m454A
    (`reports/bc3-wA-m454.md`): and in the reader's class, below an activated reserved loan along
    a loan spine of its content (`Value.ArlSpine_m454A`; the last conjunct). Round m456A
    (`reports/bc3-wA-m456.md`, item (b)): the last conjunct is narrowed to the reader's exact shape,
    `Value.ArlFml_m456A` (the content is a fake mutable loan, `M` structural below it). -/
def Env.CovSubj_m437A (Γ : BC.LftCtx) (E : String → Prop) (Ω : Env) (π : Path) (x : String)
    (root : Value) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) : Prop :=
  ¬ Ω.OutsideCurFrame π ∧ ¬ E x ∧ Ω.bindings[π.pos]? = some (.named x, root) ∧
    Read root π.projs (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) ∧ root.PinAlong π.projs ∧
    root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π.projs ∧
    α₀ ∈ Ω.hidden ∧ α₀ ∉ Env.prot Γ Ω ∧ α ∈ Ω.hidden ∧ α ∉ Env.prot Γ Ω ∧
    ¬ root.VisibleAlong π.projs ∧ root.ArlFml_m456A π.projs

/-- Proof-only (round m437A): **the cover of a subject** `M = MB(…, some α, …, τ_p, w)` at the
    path `P` of `root`, in the context `G`: `M` is forgettable (F_M), or a node at a VISIBLE prefix
    of `P` is dead-good (G_vis). -/
def Env.CovAt_m437A (D : BC.DeclCtx) (Δ : TyVarCtx) (G : BC.LftCtx) (root : Value)
    (P : PathElems) (α : Lifetime) (τ_p : BC.Ty) (w : Value) : Prop :=
  (∃ (Α : BC.LftSet) (ins : Bool),
      BC.Forgettable D Δ.toBC G Α ins (.mutBorrow (some α) τ_p w.toBC)) ∨
    ∃ (Q₀ R₀ : PathElems) (n : Value), P = Q₀ ++ R₀ ∧ root.VisibleAlong Q₀ ∧ Read root Q₀ n ∧
      BC.Ty.DeadGood_m256A D Δ.toBC G n.toBC

/-- Proof-only (round m437A): **every subject of the walk's cover is covered** (in `Γ^Ω`). -/
def Env.WalkCov_m437A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (E : String → Prop)
    (Ω : Env) : Prop :=
  ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), Env.CovSubj_m437A Γ E Ω π x root ℓ α₀ α τ_p_0 τ_p w →
    Env.CovAt_m437A D Δ (Env.hctx Γ Ω) root π.projs α τ_p w

/-! ### Nodes written through -/

/-- A write through a node keeps which children it has, for pins and for `toBC`. -/
theorem Write.childAt_isSome_m437A {y nt y' : Value} {e : PathElem} {Z : PathElems}
    (hw : Write y (e :: Z) nt y') (e' : PathElem) :
    (y'.pinChildAt e').isSome = (y.pinChildAt e').isSome ∧
      (y'.visibleChildAt e').isSome = (y.visibleChildAt e').isSome := by
  cases hw with
  | base hp _ => cases hp
  | var hv _ hout _ | derefBox hv _ hout _ | derefMutBorrow hv _ hout _
  | cyclicMutBorrow hv _ hout _ | pinnedMutBorrow hv _ hout _ | virtualMutLoan hv _ hout _
  | fakeMutLoan hv _ hout _ | bot hv _ hout _ | deadMutBorrow hv _ hout _
  | deadShrBorrow hv _ hout _ | shrLoan hv _ hout _ | activatedResBorrow hv _ hout _
  | activatedResLoan hv _ hout _ | cyclicResLoan hv _ hout _ | ifThenElse hv _ hout _ =>
      subst hv hout
      cases e' with
      | var | deref | loan | cycle | bot | ifThenElse | field _ =>
          simp [Value.pinChildAt, Value.visibleChildAt]
  | @resLoan v v_n out v_c v'_c res vis ℓ α₀ β₀ α β τ_p τ_f τs projs Pi hv hp hout hinner =>
      subst hv hout
      cases res with
      | false =>
          cases e' with
          | var | deref | loan | cycle | bot | ifThenElse | field _ =>
              simp [Value.pinChildAt, Value.visibleChildAt]
      | true =>
          cases e' with
          | var | deref | loan | cycle | bot | ifThenElse | field _ =>
              simp [Value.pinChildAt, Value.visibleChildAt]
  | @fieldTuple v v_n out v_i v_i' vs i projs Pi hv hget hp hout hinner =>
      subst hv hout
      have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hget).1
      cases e' with
      | var | deref | loan | cycle | bot | ifThenElse =>
          simp [Value.pinChildAt, Value.visibleChildAt]
      | field j =>
          rcases eq_or_ne i j with rfl | hij
          · simp [Value.pinChildAt, Value.visibleChildAt, hi]
          · simp [Value.pinChildAt, Value.visibleChildAt, hij]
  | @fieldAdt v v_n out υ_f υ' T n cons αs τs υs ηs ζ φ f projs Pi hv hget hp hout hinner =>
      subst hv hout
      have hi : f < υs.length := (List.getElem?_eq_some_iff.mp hget).1
      cases cons with
      | false =>
          cases e' with
          | var | deref | loan | cycle | bot | ifThenElse =>
              simp [Value.pinChildAt, Value.visibleChildAt]
          | field j =>
              rcases eq_or_ne f j with rfl | hij
              · simp [Value.pinChildAt, Value.visibleChildAt, hi]
              · simp [Value.pinChildAt, Value.visibleChildAt, hij]
      | true =>
          cases e' with
          | var | deref | loan | cycle | bot | ifThenElse =>
              simp [Value.pinChildAt, Value.visibleChildAt]
          | field j =>
              rcases eq_or_ne f j with rfl | hij
              · simp [Value.pinChildAt, Value.visibleChildAt, hi]
              · simp [Value.pinChildAt, Value.visibleChildAt, hij]

/-- A write through a child the node does not convert keeps the node's BC view. -/
theorem Write.toBC_invisibleChild_m437A {y nt y' : Value} {e : PathElem} {Z : PathElems}
    (hw : Write y (e :: Z) nt y') (hv : y.visibleChildAt e = none) : y'.toBC = y.toBC := by
  cases hw with
  | base hp _ => cases hp
  | var hv' _ hout _ | cyclicMutBorrow hv' _ hout _ | pinnedMutBorrow hv' _ hout _
  | virtualMutLoan hv' _ hout _ | bot hv' _ hout _ | deadMutBorrow hv' _ hout _
  | deadShrBorrow hv' _ hout _ | activatedResBorrow hv' _ hout _
  | activatedResLoan hv' _ hout _ =>
      subst hv' hout
      simp only [Value.toBC]
  | derefBox hv' hp _ _ | derefMutBorrow hv' hp _ _ | fakeMutLoan hv' hp _ _
  | shrLoan hv' hp _ _ | ifThenElse hv' hp _ _ =>
      subst hv'
      injection hp with he
      subst he
      simp [Value.visibleChildAt] at hv
  | @resLoan v v_n out v_c v'_c res vis ℓ α₀ β₀ α β τ_p τ_f τs projs Pi hv' hp hout hinner =>
      subst hv' hout
      injection hp with he
      subst he
      cases res with
      | false =>
          cases vis with
          | false => simp only [Value.toBC]
          | true => simp only [Value.toBC]
      | true => simp [Value.visibleChildAt] at hv
  | @cyclicResLoan v v_n out v_c v'_c vis ℓ Α_c β₀ β τ_f τs projs Pi hv' hp hout hinner =>
      subst hv' hout
      cases vis with
      | false => simp only [Value.toBC]
      | true => simp only [Value.toBC]
  | @fieldTuple v v_n out v_i v_i' vs i projs Pi hv' hget hp hout hinner =>
      subst hv'
      injection hp with he
      subst he
      simp [Value.visibleChildAt, hget] at hv
  | @fieldAdt v v_n out υ_f υ' T n cons αs τs υs ηs ζ φ f projs Pi hv' hget hp hout hinner =>
      subst hv' hout
      injection hp with he
      subst he
      cases cons with
      | false =>
          cases αs with
          | none => simp only [Value.toBC]
          | some hdr =>
              obtain ⟨αs, θ₀⟩ := hdr
              simp only [Value.toBC]
      | true => simp [Value.visibleChildAt, hget] at hv

/-- **A write at a position the root does not see keeps the root's BC view** (V2): the first node
    of the path whose next child is not converted absorbs it. -/
theorem Write.toBC_invisible_m437A : ∀ {v nt out : Value} {W : PathElems},
    Write v W nt out → ¬ v.VisibleAlong W → out.toBC = v.toBC
  | _, _, _, [], _, hnv => absurd (Value.visibleAlong_nil _) hnv
  | v, nt, out, e :: W, hw, hnv => by
      obtain ⟨c, c', hrc, hwc, hwv⟩ := Write.split (π₀ := [e]) (π₁ := W) hw
      have hcc : v.childAt e = some c := by
        obtain ⟨d, hd, hdc⟩ := Read.cons_iff.mp hrc
        rw [← Read.det (.base rfl rfl) hdc]
        exact hd
      cases hvc : v.visibleChildAt e with
      | none => exact Write.toBC_invisibleChild_m437A hw hvc
      | some d =>
          have hd : d = c := by
            have := Value.visibleChildAt_childAt hvc
            rw [hcc] at this
            exact (Option.some.inj this).symm
          subst hd
          have hnc : ¬ d.VisibleAlong W := fun h =>
            hnv (Value.visibleAlong_cons.mpr ⟨d, hvc, h⟩)
          have hcb := Write.toBC_invisible_m437A hwc hnc
          exact Write.toBC_congr hwv hrc hcb

/-! ### Paths through a one-node rewrite -/

/-- A pin path, prefix by prefix. -/
theorem Value.pinAlong_of_prefixes_m437A : ∀ {v : Value} {P : PathElems},
    (∀ P₁ e P₂, P = P₁ ++ e :: P₂ → ∃ y c, Read v P₁ y ∧ y.pinChildAt e = some c) →
    v.PinAlong P
  | _, [], _ => trivial
  | v, e :: P, h => by
      obtain ⟨y, c, hy, hc⟩ := h [] e P rfl
      obtain rfl := Read.det hy (.base rfl rfl)
      refine Value.pinAlong_cons.mpr ⟨c, hc, Value.pinAlong_of_prefixes_m437A fun P₁ e' P₂ hP => ?_⟩
      obtain ⟨y', c', hy', hc'⟩ := h (e :: P₁) e' P₂ (by rw [hP]; rfl)
      exact ⟨y', c', hy'.after_child (Value.pinChildAt_childAt hc), hc'⟩

/-- A visible path, prefix by prefix. -/
theorem Value.visibleAlong_of_prefixes_m437A : ∀ {v : Value} {P : PathElems},
    (∀ P₁ e P₂, P = P₁ ++ e :: P₂ → ∃ y d, Read v P₁ y ∧ y.visibleChildAt e = some d) →
    v.VisibleAlong P
  | v, [], _ => Value.visibleAlong_nil v
  | v, e :: P, h => by
      obtain ⟨y, d, hy, hd⟩ := h [] e P rfl
      obtain rfl := Read.det hy (.base rfl rfl)
      refine Value.visibleAlong_cons.mpr ⟨d, hd, Value.visibleAlong_of_prefixes_m437A
        fun P₁ e' P₂ hP => ?_⟩
      obtain ⟨y', d', hy', hd'⟩ := h (e :: P₁) e' P₂ (by rw [hP]; rfl)
      exact ⟨y', d', hy'.after_child (Value.visibleChildAt_childAt hd), hd'⟩

/-- Proof-only (round m468A): **`Value.CovRw_m437A` without its `spine` clause** — what the
    path transport of a one-node rewrite reads (`Value.covRwB_readBack_m468A` … `…_covAt_m468A`);
    `spine` is read by the subject-class transport only (`Value.covRw_arlFml_m456A`). NUNFOLD's
    node is one (`Value.covRwB_unfold_m468A`) but no `CovRw_m437A` (its `spine` fails,
    `reports/bc3-wC-m467.md` cp. 5). -/
structure Value.CovRwB_m468A (old nt : Value) : Prop where
  pin : ∀ e c, nt.pinChildAt e = some c → old.pinChildAt e = some c
  vis : ∀ e c d, nt.pinChildAt e = some c → old.visibleChildAt e = some d →
    nt.visibleChildAt e = some d
  block : ∀ H, old.PinBlocks H → nt.PinBlocks H
  notMB : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w
  arl : ∀ a τ_p τ_c β τ_f c, nt = .activatedResLoan a τ_p τ_c β τ_f c →
    ∃ a' τ_p' τ_c' β' τ_f', old = .activatedResLoan a' τ_p' τ_c' β' τ_f' c
  fml : ∀ γ v, nt = .fakeMutLoan γ v → ∃ γ', old = .fakeMutLoan γ' v

theorem Value.CovRw_m437A.toB_m468A {old nt : Value} (h : Value.CovRw_m437A old nt) :
    Value.CovRwB_m468A old nt :=
  ⟨h.pin, h.vis, h.block, h.notMB, h.arl, h.fml⟩

/-- **Reads of the target of a one-node rewrite along a pin path, back to the source**: the same
    node, the rewritten node itself, or a node written strictly below. -/
theorem Value.covRwB_readBack_m468A {root out old nt : Value} {W P : PathElems}
    (hr : Read root W old) (hw : Write root W nt out) (hc : Value.CovRwB_m468A old nt)
    {m' : Value} (hm : Read out P m') (hpa : out.PinAlong P) :
    ∃ m, Read root P m ∧ (m = m' ∨ (P = W ∧ m = old ∧ m' = nt) ∨
      ∃ S, W = P ++ S ∧ S ≠ [] ∧ Read m S old ∧ Write m S nt m') := by
  rcases hw.read_cases hm with ⟨-, hs⟩ | ⟨S, rfl, hn⟩ | ⟨S, hS, hSne, y, hy, hwy⟩
  · exact ⟨m', hs, .inl rfl⟩
  · cases S with
    | nil =>
        obtain rfl := Read.det hn (.base rfl rfl)
        exact ⟨old, by simpa using hr, .inr (.inl ⟨by simp, rfl, rfl⟩)⟩
    | cons e Z =>
        have hpn : nt.PinAlong (e :: Z) := hpa.append_left hw.readback
        obtain ⟨c, hce, -⟩ := Value.pinAlong_cons.mp hpn
        have hrc : Read c Z m' := hn.after_child (Value.pinChildAt_childAt hce)
        exact ⟨m', hr.append (Read.cons_iff.mpr ⟨c, Value.pinChildAt_childAt (hc.pin e c hce),
          hrc⟩), .inl rfl⟩
  · refine ⟨y, hy, .inr (.inr ⟨S, hS, hSne, ?_, hwy⟩)⟩
    rw [hS] at hr
    obtain ⟨m, hm₁, hm₂⟩ := hr.split
    rw [Read.det hy hm₁]
    exact hm₂

/-- The node of the target at a prefix of a pin path, with its relation to the source's. -/
theorem Value.covRwB_prefix_m468A {root out old nt : Value} {W P : PathElems}
    (hr : Read root W old) (hw : Write root W nt out) (hc : Value.CovRwB_m468A old nt)
    {m' : Value} (hm : Read out P m') (hpa : out.PinAlong P) {P₁ P₂ : PathElems}
    (hP : P = P₁ ++ P₂) :
    ∃ y y', Read root P₁ y ∧ Read out P₁ y' ∧ (y = y' ∨ (P₁ = W ∧ y = old ∧ y' = nt) ∨
      ∃ S, W = P₁ ++ S ∧ S ≠ [] ∧ Read y S old ∧ Write y S nt y') := by
  subst hP
  obtain ⟨y', hy', -⟩ := hm.split
  obtain ⟨y, hy, hrel⟩ := Value.covRwB_readBack_m468A hr hw hc hy' (Value.PinAlong.prefix hpa)
  exact ⟨y, y', hy, hy', hrel⟩

/-- **A pin path of the target is one of the source** across a one-node rewrite. -/
theorem Value.covRwB_pinAlong_m468A {root out old nt : Value} {W P : PathElems}
    (hr : Read root W old) (hw : Write root W nt out) (hc : Value.CovRwB_m468A old nt)
    {m' : Value} (hm : Read out P m') (hpa : out.PinAlong P) : root.PinAlong P := by
  refine Value.pinAlong_of_prefixes_m437A fun P₁ e P₂ hP => ?_
  obtain ⟨y, y', hy, hy', hrel⟩ := Value.covRwB_prefix_m468A hr hw hc hm hpa hP
  have hpy : y'.PinAlong (e :: P₂) := by
    rw [hP] at hpa
    exact hpa.append_left hy'
  obtain ⟨c', hc', -⟩ := Value.pinAlong_cons.mp hpy
  rcases hrel with rfl | ⟨-, hy0, hy1⟩ | ⟨S, -, hSne, -, hwy⟩
  · exact ⟨y, c', hy, hc'⟩
  · rw [hy1] at hc'
    exact ⟨y, c', hy, hy0 ▸ hc.pin e c' hc'⟩
  · cases S with
    | nil => exact absurd rfl hSne
    | cons e₁ Z =>
        have hs := (Write.childAt_isSome_m437A hwy e).1
        rw [hc'] at hs
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs.symm
        exact ⟨y, c, hy, hc⟩

/-- **A pinnable path of the target is one of the source** across a one-node rewrite. -/
theorem Value.covRwB_pinnable_m468A {root out old nt : Value} {W P : PathElems}
    {H : Lifetime → Prop} (hr : Read root W old) (hw : Write root W nt out)
    (hc : Value.CovRwB_m468A old nt) {m' : Value} (hm : Read out P m') (hpa : out.PinAlong P)
    (hpin : out.PinnableAlong H P) : root.PinnableAlong H P := by
  intro P₁ e P₂ y₀ hP hy₀ hb
  obtain ⟨y, y', hy, hy', hrel⟩ := Value.covRwB_prefix_m468A hr hw hc hm hpa hP
  obtain rfl := Read.det hy₀ hy
  rcases hrel with rfl | ⟨-, hy0, hy1⟩ | ⟨S, -, hSne, -, hwy⟩
  · exact hpin P₁ e P₂ y₀ hP hy' hb
  · rw [hy0] at hb
    exact hpin P₁ e P₂ y' hP hy' (hy1 ▸ hc.block H hb)
  · cases S with
    | nil => exact absurd rfl hSne
    | cons e₁ Z => exact hpin P₁ e P₂ y' hP hy' (((Write.head_cons hwy).1 H).mpr hb)

/-- **A visible prefix of a pin path of the target, visible in the source, is visible in the
    target** across a one-node rewrite. -/
theorem Value.covRwB_visible_m468A {root out old nt : Value} {W P : PathElems}
    (hr : Read root W old) (hw : Write root W nt out) (hc : Value.CovRwB_m468A old nt)
    {m' : Value} (hm : Read out P m') (hpa : out.PinAlong P) (hv : root.VisibleAlong P) :
    out.VisibleAlong P := by
  refine Value.visibleAlong_of_prefixes_m437A fun P₁ e P₂ hP => ?_
  obtain ⟨y, y', hy, hy', hrel⟩ := Value.covRwB_prefix_m468A hr hw hc hm hpa hP
  have hvy : y.VisibleAlong (e :: P₂) := by
    rw [hP] at hv
    exact Value.visibleAlong_append_read hv hy
  obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hvy
  rcases hrel with rfl | ⟨-, hy0, hy1⟩ | ⟨S, -, hSne, -, hwy⟩
  · exact ⟨y, d, hy', hd⟩
  · have hpy : y'.PinAlong (e :: P₂) := by
      rw [hP] at hpa
      exact hpa.append_left hy'
    obtain ⟨c', hc', -⟩ := Value.pinAlong_cons.mp hpy
    rw [hy0] at hd
    rw [hy1] at hc' hy'
    exact ⟨nt, d, hy', hc.vis e c' d hc' hd⟩
  · cases S with
    | nil => exact absurd rfl hSne
    | cons e₁ Z =>
        have hs := (Write.childAt_isSome_m437A hwy e).2
        rw [hd] at hs
        obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.mp hs
        exact ⟨y', d', hy', hd'⟩

/-- **A visible path of the target is one of the source** (the converse direction) across a
    one-node rewrite, for a pin path of the target. -/
theorem Value.covRwB_visibleBack_m468A {root out old nt : Value} {W P : PathElems}
    (hr : Read root W old) (hw : Write root W nt out) (hc : Value.CovRwB_m468A old nt)
    {m' : Value} (hm : Read out P m') (hpa : out.PinAlong P) (hnv : ¬ out.VisibleAlong P) :
    ¬ root.VisibleAlong P :=
  fun hv => hnv (Value.covRwB_visible_m468A hr hw hc hm hpa hv)

/-- **Reads of the target of a one-node rewrite along a pin path, back to the source**: the same
    node, the rewritten node itself, or a node written strictly below. -/
theorem Value.covRw_readBack_m437A {root out old nt : Value} {W P : PathElems}
    (hr : Read root W old) (hw : Write root W nt out) (hc : Value.CovRw_m437A old nt)
    {m' : Value} (hm : Read out P m') (hpa : out.PinAlong P) :
    ∃ m, Read root P m ∧ (m = m' ∨ (P = W ∧ m = old ∧ m' = nt) ∨
      ∃ S, W = P ++ S ∧ S ≠ [] ∧ Read m S old ∧ Write m S nt m') :=
  Value.covRwB_readBack_m468A hr hw hc.toB_m468A hm hpa

/-- The node of the target at a prefix of a pin path, with its relation to the source's. -/
theorem Value.covRw_prefix_m437A {root out old nt : Value} {W P : PathElems}
    (hr : Read root W old) (hw : Write root W nt out) (hc : Value.CovRw_m437A old nt)
    {m' : Value} (hm : Read out P m') (hpa : out.PinAlong P) {P₁ P₂ : PathElems}
    (hP : P = P₁ ++ P₂) :
    ∃ y y', Read root P₁ y ∧ Read out P₁ y' ∧ (y = y' ∨ (P₁ = W ∧ y = old ∧ y' = nt) ∨
      ∃ S, W = P₁ ++ S ∧ S ≠ [] ∧ Read y S old ∧ Write y S nt y') :=
  Value.covRwB_prefix_m468A hr hw hc.toB_m468A hm hpa hP

/-- **A pin path of the target is one of the source** across a one-node rewrite. -/
theorem Value.covRw_pinAlong_m437A {root out old nt : Value} {W P : PathElems}
    (hr : Read root W old) (hw : Write root W nt out) (hc : Value.CovRw_m437A old nt)
    {m' : Value} (hm : Read out P m') (hpa : out.PinAlong P) : root.PinAlong P :=
  Value.covRwB_pinAlong_m468A hr hw hc.toB_m468A hm hpa

/-- **A pinnable path of the target is one of the source** across a one-node rewrite. -/
theorem Value.covRw_pinnable_m437A {root out old nt : Value} {W P : PathElems}
    {H : Lifetime → Prop} (hr : Read root W old) (hw : Write root W nt out)
    (hc : Value.CovRw_m437A old nt) {m' : Value} (hm : Read out P m') (hpa : out.PinAlong P)
    (hpin : out.PinnableAlong H P) : root.PinnableAlong H P :=
  Value.covRwB_pinnable_m468A hr hw hc.toB_m468A hm hpa hpin

/-- **A visible prefix of a pin path of the target, visible in the source, is visible in the
    target** across a one-node rewrite. -/
theorem Value.covRw_visible_m437A {root out old nt : Value} {W P : PathElems}
    (hr : Read root W old) (hw : Write root W nt out) (hc : Value.CovRw_m437A old nt)
    {m' : Value} (hm : Read out P m') (hpa : out.PinAlong P) (hv : root.VisibleAlong P) :
    out.VisibleAlong P :=
  Value.covRwB_visible_m468A hr hw hc.toB_m468A hm hpa hv

/-- **A visible path of the target is one of the source** (the converse direction) across a
    one-node rewrite, for a pin path of the target. -/
theorem Value.covRw_visibleBack_m437A {root out old nt : Value} {W P : PathElems}
    (hr : Read root W old) (hw : Write root W nt out) (hc : Value.CovRw_m437A old nt)
    {m' : Value} (hm : Read out P m') (hpa : out.PinAlong P) (hnv : ¬ out.VisibleAlong P) :
    ¬ root.VisibleAlong P :=
  Value.covRwB_visibleBack_m468A hr hw hc.toB_m468A hm hpa hnv

/-! ### The subject class across a one-node rewrite (round m454A) -/

/-- One step of a loan spine with another continuation below the same child (round m454A: a
    copy of `Value.LoanSpineAlong.cons_m116C`, whose file is not upstream of this one). -/
theorem Value.LoanSpineAlong.cons_m454A {act : Bool} {v c : Value} {e : PathElem}
    {Q Q' : PathElems} (h : v.LoanSpineAlong act (e :: Q)) (hc : v.childAt e = some c)
    (h' : c.LoanSpineAlong act Q') : v.LoanSpineAlong act (e :: Q') := by
  cases v with
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          exact ⟨c, hc, h'⟩
      | _ => exact h.elim
  | box w =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h'
      | _ => exact h.elim
  | mutBorrow _ _ _ _ _ w =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h'
      | _ => exact h.elim
  | adt T n cons hd τs vs ηs ζ φ =>
      cases cons with
      | true =>
          cases e with
          | field i =>
              simp only [Value.childAt] at hc
              exact ⟨c, hc, h'⟩
          | _ => exact h.elim
      | false => simp [Value.LoanSpineAlong] at h
  | fakeMutLoan _ w =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h'
      | _ => exact h.elim
  | shrLoan _ _ _ w =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h'
      | _ => exact h.elim
  | resLoan res _ _ _ _ w _ _ _ _ _ =>
      cases res with
      | true =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact h'
          | _ => exact h.elim
      | false => simp [Value.LoanSpineAlong] at h
  | ifThenElse _ _ w _ _ =>
      cases e with
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h'
      | _ => exact h.elim
  | activatedResBorrow _ _ _ _ w =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ⟨h.1, h'⟩
      | _ => exact h.elim
  | activatedResLoan _ _ _ _ _ w =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ⟨h.1, h'⟩
      | _ => exact h.elim
  | _ => simp [Value.LoanSpineAlong] at h

/-- **A loan spine, prefix by prefix** (round m454A): a pin path every node of which takes its
    loan-spine step is a loan spine. -/
theorem Value.loanSpine_of_prefixes_m454A :
    ∀ {S : PathElems} {v : Value}, v.PinAlong S →
      (∀ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (y : Value), S = P₁ ++ e :: P₂ →
        Read v P₁ y → y.LoanSpineAlong false [e]) →
      v.LoanSpineAlong false S
  | [], _, _, _ => trivial
  | e :: S, v, hpa, h => by
      obtain ⟨c, hc, hpc⟩ := Value.pinAlong_cons.mp hpa
      have hcv := Value.pinChildAt_childAt hc
      have h0 : v.LoanSpineAlong false [e] := h [] e S v rfl (.base rfl rfl)
      refine h0.cons_m454A hcv (Value.loanSpine_of_prefixes_m454A hpc ?_)
      intro P₁ e' P₂ y hS hy
      exact h (e :: P₁) e' P₂ y (by rw [hS]; rfl) (Read.cons_iff.mpr ⟨c, hcv, hy⟩)

/-- **A loan-spine step of a node written strictly below is one of the node before** (round
    m454A): a write through a node keeps its constructor and which children it has. -/
theorem Write.loanSpine1_back_m454A {y nt y' : Value} {e₁ : PathElem} {Z : PathElems}
    (hw : Write y (e₁ :: Z) nt y') (e : PathElem) (h : y'.LoanSpineAlong false [e]) :
    y.LoanSpineAlong false [e] := by
  cases hw with
  | base hp _ => cases hp
  | var hv _ hout _ | derefBox hv _ hout _ | derefMutBorrow hv _ hout _
  | cyclicMutBorrow hv _ hout _ | pinnedMutBorrow hv _ hout _ | virtualMutLoan hv _ hout _
  | fakeMutLoan hv _ hout _ | bot hv _ hout _ | deadMutBorrow hv _ hout _
  | deadShrBorrow hv _ hout _ | shrLoan hv _ hout _ | activatedResBorrow hv _ hout _
  | activatedResLoan hv _ hout _ | cyclicResLoan hv _ hout _ | ifThenElse hv _ hout _ =>
      subst hv hout
      cases e with
      | var | deref | loan | cycle | bot | ifThenElse | field _ =>
          simp [Value.LoanSpineAlong] at h ⊢
  | @resLoan v v_n out v_c v'_c res vis ℓ α₀ β₀ α β τ_p τ_f τs projs Pi hv hp hout hinner =>
      subst hv hout
      cases res with
      | false =>
          cases e with
          | var | deref | loan | cycle | bot | ifThenElse | field _ =>
              simp [Value.LoanSpineAlong] at h ⊢
      | true =>
          cases e with
          | var | deref | loan | cycle | bot | ifThenElse | field _ =>
              simp [Value.LoanSpineAlong] at h ⊢
  | @fieldTuple v v_n out v_i v_i' vs i projs Pi hv hget hp hout hinner =>
      subst hv hout
      have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hget).1
      cases e with
      | var | deref | loan | cycle | bot | ifThenElse =>
          simp [Value.LoanSpineAlong] at h
      | field j =>
          obtain ⟨u, hu, -⟩ := h
          have hj : j < vs.length := by
            have := (List.getElem?_eq_some_iff.mp hu).1
            simpa using this
          exact ⟨vs[j], List.getElem?_eq_getElem hj, trivial⟩
  | @fieldAdt v v_n out υ_f υ' T n cons αs τs υs ηs ζ φ f projs Pi hv hget hp hout hinner =>
      subst hv hout
      cases cons with
      | false =>
          cases e with
          | var | deref | loan | cycle | bot | ifThenElse | field _ =>
              simp [Value.LoanSpineAlong] at h
      | true =>
          cases e with
          | var | deref | loan | cycle | bot | ifThenElse =>
              simp [Value.LoanSpineAlong] at h
          | field j =>
              obtain ⟨u, hu, -⟩ := h
              have hj : j < υs.length := by
                have := (List.getElem?_eq_some_iff.mp hu).1
                simpa using this
              exact ⟨υs[j], List.getElem?_eq_getElem hj, trivial⟩

/-- **A loan spine of a pin path of the target is one of the source** across a one-node rewrite
    (round m454A; `Value.CovRw_m437A.spine`). -/
theorem Value.covRw_loanSpine_m454A {root out old nt : Value} {W P : PathElems}
    (hr : Read root W old) (hw : Write root W nt out) (hc : Value.CovRw_m437A old nt)
    {m' : Value} (hm : Read out P m') (hpa : out.PinAlong P) (h : out.LoanSpineAlong false P) :
    root.LoanSpineAlong false P := by
  refine Value.loanSpine_of_prefixes_m454A (Value.covRw_pinAlong_m437A hr hw hc hm hpa) ?_
  intro P₁ e P₂ y hP hy
  obtain ⟨y₀, y', hy₀, hy', hrel⟩ := Value.covRw_prefix_m437A hr hw hc hm hpa hP
  obtain rfl := Read.det hy hy₀
  have hs' : y'.LoanSpineAlong false [e] := by
    rw [hP] at h hpa
    have hsy := Value.LoanSpineAlong.read_suffix P₁ h hy'
    obtain ⟨d, hd, -⟩ := Value.pinAlong_cons.mp (hpa.append_left hy')
    exact hsy.cons_m454A (Value.pinChildAt_childAt hd) trivial
  rcases hrel with rfl | ⟨-, hy0, hy1⟩ | ⟨S, -, hSne, -, hwy⟩
  · exact hs'
  · rw [hy0]
    rw [hy1] at hs'
    exact hc.spine e hs'
  · cases S with
    | nil => exact absurd rfl hSne
    | cons e₁ Z => exact Write.loanSpine1_back_m454A hwy e hs'

/-- **The cover's subject class of the target is one of the source** across a one-node rewrite
    (round m454A): the activated reserved loan is the same node, the rewritten one
    (`Value.CovRw_m437A.arl`: same content), or written strictly below (same header, content
    written), and the content's loan spine is carried back (`Value.covRw_loanSpine_m454A`). -/
theorem Value.covRw_arlSpine_m454A {root out old nt : Value} {W P : PathElems}
    (hr : Read root W old) (hw : Write root W nt out) (hc : Value.CovRw_m437A old nt)
    {m' : Value} (hm : Read out P m') (hpa : out.PinAlong P) (h : out.ArlSpine_m454A P) :
    root.ArlSpine_m454A P := by
  obtain ⟨Q, S, a, τ_p, τ_c, β, τ_f, c, hP, hQ, hsp⟩ := h
  obtain ⟨y₀, y', hy₀, hy', hrel⟩ := Value.covRw_prefix_m437A hr hw hc hm hpa hP
  obtain rfl := Read.det hy' hQ
  have hpaQ : (Value.activatedResLoan a τ_p τ_c β τ_f c).PinAlong (.loan :: S) := by
    rw [hP] at hpa
    exact hpa.append_left hQ
  rcases hrel with rfl | ⟨hQW, hy0, hy1⟩ | ⟨Z, hWZ, hZne, hrZ, hwZ⟩
  · exact ⟨Q, S, a, τ_p, τ_c, β, τ_f, c, hP, hy₀, hsp⟩
  · obtain ⟨a', τ_p', τ_c', β', τ_f', rfl⟩ := hc.arl a τ_p τ_c β τ_f c hy1.symm
    exact ⟨Q, S, a', τ_p', τ_c', β', τ_f', c, hP, hy0 ▸ hy₀, hsp⟩
  · cases Z with
    | nil => exact absurd rfl hZne
    | cons e₁ Z' =>
        obtain ⟨c₀, rfl, hwc, rfl⟩ := Write.cons_inv_arl_m154D hwZ
        obtain ⟨c₁, hc₁, hrc⟩ := Read.cons_iff.mp hrZ
        simp only [Value.childAt, Option.some.injEq] at hc₁
        subst hc₁
        have hpc : c.PinAlong S := by
          obtain ⟨d, hd, hpd⟩ := Value.pinAlong_cons.mp hpaQ
          simp only [Value.pinChildAt, Option.some.injEq] at hd
          subst hd
          exact hpd
        obtain ⟨mS, hmS⟩ : ∃ mS, Read c S mS := by
          rw [hP] at hm
          obtain ⟨x, hx, hxr⟩ := hm.split
          obtain rfl := Read.det hx hQ
          obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hxr
          simp only [Value.childAt, Option.some.injEq] at hd
          subst hd
          exact ⟨_, hdr⟩
        exact ⟨Q, S, a, τ_p, τ_c, β, τ_f, c₀, hP, hy₀,
          Value.covRw_loanSpine_m454A hrc hwc hc hmS hpc hsp⟩

/-- A structural path has structural steps only (round m456A). -/
theorem Value.StructAlong.structSteps_m456A :
    ∀ {v : Value} {S : PathElems}, v.StructAlong S → PathElems.StructSteps_m456A S
  | _, [], _ => fun _ h => nomatch h
  | v, e :: S, h => by
      intro e' he'
      cases v with
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨c, -, hc⟩ := h
              rcases List.mem_cons.mp he' with rfl | hm
              · exact .inr ⟨i, rfl⟩
              · exact Value.StructAlong.structSteps_m456A hc e' hm
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.StructAlong] at h
      | box c =>
          cases e with
          | deref =>
              rcases List.mem_cons.mp he' with rfl | hm
              · exact .inl rfl
              · exact Value.StructAlong.structSteps_m456A (v := c) h e' hm
          | var | field _ | loan | cycle | bot | ifThenElse => simp [Value.StructAlong] at h
      | mutBorrow _ _ _ _ _ c =>
          cases e with
          | deref =>
              rcases List.mem_cons.mp he' with rfl | hm
              · exact .inl rfl
              · exact Value.StructAlong.structSteps_m456A (v := c) h e' hm
          | var | field _ | loan | cycle | bot | ifThenElse => simp [Value.StructAlong] at h
      | adt _ _ cons _ _ vs _ _ _ =>
          cases cons with
          | false =>
              cases e with
              | var | deref | field _ | loan | cycle | bot | ifThenElse => simp [Value.StructAlong] at h
          | true =>
              cases e with
              | field i =>
                  obtain ⟨c, -, hc⟩ := h
                  rcases List.mem_cons.mp he' with rfl | hm
                  · exact .inr ⟨i, rfl⟩
                  · exact Value.StructAlong.structSteps_m456A hc e' hm
              | var | deref | loan | cycle | bot | ifThenElse => simp [Value.StructAlong] at h
      | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
        | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
        | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | bot
        | fnPtr | ifThenElse => simp [Value.StructAlong] at h

/-- **A loan spine below a prefix of a pin path of the target is one of the source** (round
    m456A; the suffix form of `Value.covRw_loanSpine_m454A`). -/
theorem Value.covRw_loanSpineAt_m456A {root out old nt : Value} {W A S : PathElems}
    (hr : Read root W old) (hw : Write root W nt out) (hc : Value.CovRw_m437A old nt)
    {m' : Value} (hm : Read out (A ++ S) m') (hpa : out.PinAlong (A ++ S)) {v v₀ : Value}
    (hv : Read out A v) (hv₀ : Read root A v₀) (h : v.LoanSpineAlong false S) :
    v₀.LoanSpineAlong false S := by
  have hpa₀ : root.PinAlong (A ++ S) := Value.covRw_pinAlong_m437A hr hw hc hm hpa
  refine Value.loanSpine_of_prefixes_m454A (hpa₀.append_left hv₀) ?_
  intro P₁ e P₂ y hS hy
  obtain ⟨y₀, y', hy₀, hy', hrel⟩ := Value.covRw_prefix_m437A hr hw hc hm hpa
    (P₁ := A ++ P₁) (P₂ := e :: P₂) (by rw [hS, List.append_assoc])
  obtain rfl := Read.det (hv₀.append hy) hy₀
  have hvy : Read v P₁ y' := by
    obtain ⟨m, hm₁, hm₂⟩ := hy'.split
    obtain rfl := Read.det hm₁ hv
    exact hm₂
  have hs' : y'.LoanSpineAlong false [e] := by
    rw [hS] at h
    have hsy := Value.LoanSpineAlong.read_suffix P₁ h hvy
    have hpa' : out.PinAlong ((A ++ P₁) ++ e :: P₂) := by
      rw [List.append_assoc, ← hS]
      exact hpa
    obtain ⟨d, hd, -⟩ := Value.pinAlong_cons.mp (hpa'.append_left hy')
    exact hsy.cons_m454A (Value.pinChildAt_childAt hd) trivial
  rcases hrel with rfl | ⟨-, hy0, hy1⟩ | ⟨Z, -, hZne, -, hwy⟩
  · exact hs'
  · rw [hy0]
    rw [hy1] at hs'
    exact hc.spine e hs'
  · cases Z with
    | nil => exact absurd rfl hZne
    | cons e₁ Z' => exact Write.loanSpine1_back_m454A hwy e hs'

/-- **The cover's narrowed subject class of the target is one of the source** across a one-node
    rewrite (round m456A): the ARL at `Q` is the same node, the rewritten one (same content,
    `Value.CovRw_m437A.arl`), or written strictly below; in the last case the fake loan below it is
    the same node, the rewritten one (same child, `Value.CovRw_m437A.fml`), or written strictly
    below; the content's loan spine is carried back (`Value.covRw_loanSpineAt_m456A`). -/
theorem Value.covRw_arlFml_m456A {root out old nt : Value} {W P : PathElems}
    (hr : Read root W old) (hw : Write root W nt out) (hc : Value.CovRw_m437A old nt)
    {m' : Value} (hm : Read out P m') (hpa : out.PinAlong P) (h : out.ArlFml_m456A P) :
    root.ArlFml_m456A P := by
  obtain ⟨Q, S, a, τ_p, τ_c, β, τ_f, γ, v, hP, hQ, hsp, hst⟩ := h
  obtain ⟨y₀, y', hy₀, hy', hrel⟩ := Value.covRw_prefix_m437A hr hw hc hm hpa hP
  obtain rfl := Read.det hy' hQ
  have hm₂ : Read out ((Q ++ [.loan, .loan]) ++ S) m' := by
    rw [hP] at hm
    simpa using hm
  have hpa₂ : out.PinAlong ((Q ++ [.loan, .loan]) ++ S) := by
    rw [hP] at hpa
    simpa using hpa
  have hrv : Read out (Q ++ [.loan, .loan]) v :=
    hQ.append (Read.cons_iff.mpr ⟨_, rfl, Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩⟩)
  /- the content `v₀` of the source's fake loan at `Q ++ [loan, loan]` keeps the loan spine -/
  have hback : ∀ {v₀ : Value}, Read root (Q ++ [.loan, .loan]) v₀ → v₀.LoanSpineAlong false S :=
    fun hv₀ => Value.covRw_loanSpineAt_m456A hr hw hc hm₂ hpa₂ hrv hv₀ hsp
  have hread : ∀ {a' : Option Lifetime} {τ_p' τ_c' : BC.Ty} {β' : Option Lifetime} {τ_f' : BC.Ty}
      {γ' : Option Lifetime} {v₀ : Value},
      Read root Q (.activatedResLoan a' τ_p' τ_c' β' τ_f' (.fakeMutLoan γ' v₀)) →
      Read root (Q ++ [.loan, .loan]) v₀ := fun h =>
    h.append (Read.cons_iff.mpr ⟨_, rfl, Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩⟩)
  rcases hrel with rfl | ⟨hQW, hy0, hy1⟩ | ⟨Z, hWZ, hZne, hrZ, hwZ⟩
  · exact ⟨Q, S, a, τ_p, τ_c, β, τ_f, γ, v, hP, hy₀, hsp, hst⟩
  · obtain ⟨a', τ_p', τ_c', β', τ_f', rfl⟩ := hc.arl a τ_p τ_c β τ_f _ hy1.symm
    rw [hy0] at hy₀
    exact ⟨Q, S, a', τ_p', τ_c', β', τ_f', γ, v, hP, hy₀, hsp, hst⟩
  · cases Z with
    | nil => exact absurd rfl hZne
    | cons e₁ Z' =>
        obtain ⟨c₀, rfl, hwc, rfl⟩ := Write.cons_inv_arl_m154D hwZ
        obtain ⟨c₁, hc₁, hrc⟩ := Read.cons_iff.mp hrZ
        simp only [Value.childAt, Option.some.injEq] at hc₁
        subst hc₁
        cases Z' with
        | nil =>
            obtain rfl := Read.det hrc (.base rfl rfl)
            have hnt : nt = .fakeMutLoan γ v := Read.det hwc.readback (.base rfl rfl)
            obtain ⟨γ', rfl⟩ := hc.fml γ v hnt
            exact ⟨Q, S, a, τ_p, τ_c, β, τ_f, γ', v, hP, hy₀, hback (hread hy₀), hst⟩
        | cons e₂ Z'' =>
            obtain ⟨v₀, rfl, -, rfl⟩ := Write.cons_inv_fakeMutLoan_m154D hwc
            exact ⟨Q, S, a, τ_p, τ_c, β, τ_f, γ, v₀, hP, hy₀, hback (hread hy₀), hst⟩

/-! ### The cover across a one-node rewrite -/

/-- **The cover of a subject across a one-node rewrite** (value level). G_vis: a visible prefix of
    a pin path of the target stays visible (`Value.covRwB_visible_m468A`), and its node keeps its BC
    view: unchanged, the rewritten node at a visible position (`hvW`), or written strictly below —
    at a position it sees (then the root sees it, `hvW`, `Write.toBC_congr`) or not (V2,
    `Write.toBC_invisible_m437A`). F_M: `M` is unchanged, or written strictly below — at a position
    it sees (then `hF` gives the lowering and `Write.toBC_subtype`, `BC.Forgettable.subtype`) or not
    (V2); it is not the rewritten node (`Value.CovRwB_m468A.notMB`). -/
theorem Value.covRwB_covAt_m468A {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {root out old nt : Value} {W P : PathElems}
    (hr : Read root W old) (hw : Write root W nt out) (hc : Value.CovRwB_m468A old nt)
    (hvW : root.VisibleAlong W → nt.toBC = old.toBC) {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w w' : Value}
    (hm : Read out P (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w')) (hpa : out.PinAlong P)
    (hm₀ : Read root P (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w))
    (hF : ∀ S, W = P ++ .deref :: S → w.VisibleAlong S →
      ∀ Α, BC.Subtype D Δ.toBC G Α nt.toBC old.toBC)
    (h : Env.CovAt_m437A D Δ G root P α τ_p w) : Env.CovAt_m437A D Δ G out P α τ_p w' := by
  rcases h with ⟨Α, ins, hf⟩ | ⟨Q₀, R₀, n, hP, hvis, hrn, hdg⟩
  · refine .inl ⟨Α, ins, ?_⟩
    obtain ⟨m, hm₁, hrel⟩ := Value.covRwB_readBack_m468A hr hw hc hm hpa
    obtain rfl := Read.det hm₁ hm₀
    rcases hrel with he | ⟨-, -, he⟩ | ⟨S, hS, hSne, hro, hwo⟩
    · simp only [Value.mutBorrow.injEq] at he
      obtain ⟨-, -, -, -, -, rfl⟩ := he
      exact hf
    · exact absurd he.symm (hc.notMB _ _ _ _ _ _)
    · cases S with
      | nil => exact absurd rfl hSne
      | cons e S' =>
          obtain ⟨w₀, hw₀, hww, rfl⟩ := Write.cons_inv_mutBorrow hwo
          simp only [Value.mutBorrow.injEq] at hw₀
          obtain ⟨-, -, -, -, -, rfl⟩ := hw₀
          by_cases hvs : w.VisibleAlong S'
          · have hsub := Write.toBC_subtype (Δ := Δ.toBC) (Γ := G) hwo hro (hF S' hS hvs) Α
            simp only [Value.toBC] at hsub
            exact BC.Forgettable.subtype hsub hf
          · have heq := Write.toBC_invisible_m437A hww hvs
            simpa only [Value.toBC, heq] using hf
  · have hmQ := hm
    have hpaQ := hpa
    rw [hP] at hmQ hpaQ
    obtain ⟨n', hrn', -⟩ := hmQ.split
    have hpa₀ : out.PinAlong Q₀ := Value.PinAlong.prefix hpaQ
    have hvis' : out.VisibleAlong Q₀ := Value.covRwB_visible_m468A hr hw hc hrn' hpa₀ hvis
    obtain ⟨y, hy, hrel⟩ := Value.covRwB_readBack_m468A hr hw hc hrn' hpa₀
    obtain rfl := Read.det hrn hy
    have hnn : n'.toBC = n.toBC := by
      rcases hrel with he | ⟨hQW, hy0, hy1⟩ | ⟨S, hS, -, hro, hwo⟩
      · rw [he]
      · subst hQW
        rw [hy0, hy1]
        exact hvW hvis
      · by_cases hvs : n.VisibleAlong S
        · have hvW' : root.VisibleAlong W := by
            rw [hS]
            exact (Read.visibleAlong_append hrn S).mpr ⟨hvis, hvs⟩
          exact Write.toBC_congr hwo hro (hvW hvW')
        · exact Write.toBC_invisible_m437A hwo hvs
    exact .inr ⟨Q₀, R₀, n', hP, hvis', hrn', hnn ▸ hdg⟩

/-- **The cover of a subject across a one-node rewrite** (value level). G_vis: a visible prefix of
    a pin path of the target stays visible (`Value.covRw_visible_m437A`), and its node keeps its BC
    view: unchanged, the rewritten node at a visible position (`hvW`), or written strictly below —
    at a position it sees (then the root sees it, `hvW`, `Write.toBC_congr`) or not (V2,
    `Write.toBC_invisible_m437A`). F_M: `M` is unchanged, or written strictly below — at a position
    it sees (then `hF` gives the lowering and `Write.toBC_subtype`, `BC.Forgettable.subtype`) or not
    (V2); it is not the rewritten node (`Value.CovRw_m437A.notMB`). -/
theorem Value.covRw_covAt_m437A {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {root out old nt : Value} {W P : PathElems}
    (hr : Read root W old) (hw : Write root W nt out) (hc : Value.CovRw_m437A old nt)
    (hvW : root.VisibleAlong W → nt.toBC = old.toBC) {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w w' : Value}
    (hm : Read out P (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w')) (hpa : out.PinAlong P)
    (hm₀ : Read root P (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w))
    (hF : ∀ S, W = P ++ .deref :: S → w.VisibleAlong S →
      ∀ Α, BC.Subtype D Δ.toBC G Α nt.toBC old.toBC)
    (h : Env.CovAt_m437A D Δ G root P α τ_p w) : Env.CovAt_m437A D Δ G out P α τ_p w' :=
  Value.covRwB_covAt_m468A hr hw hc.toB_m468A hvW hm hpa hm₀ hF h

/-! ### The cover across a one-node rewrite of one binding -/

/-- A pinnable path lies inside no fold hiding the chain (the local twin of ExitLive's
    `Value.PinnableAlong.not_insideFoldedHidingChain`, which is downstream of this file). -/
theorem Value.PinnableAlong.not_ifhc_m437A {Ω : Env} {π : Path} {x : String}
    {root : Value} {α₀ : Lifetime} (hget : Ω.bindings[π.pos]? = some (.named x, root))
    (hal : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π.projs) :
    ¬ Ω.InsideFoldedHidingChain π α₀ := by
  rintro ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, hη⟩
  cases hr with
  | base hl hr =>
      rw [hpos] at hl
      simp only [Env.lookup, hget, Option.map_some, Option.some.injEq] at hl
      subst hl
      apply hal π_f.projs e S _ hprojs hr
      simp only [Value.PinBlocks, Value.ownHidden, Value.foldInfo]
      rcases hη with hη | ⟨η, hη, hc⟩
      · exact ⟨α₀, hη, .inl rfl⟩
      · exact ⟨η, hη, .inr hc⟩

/-- **(CF) at the written position excludes a subject strictly above it**: a mutable borrow with a
    hidden unprotected initial lifetime crossed above the position lies inside a fold hiding its
    chain, so its path is not pinnable for it. -/
theorem Env.CrossNonSubj_m230I.noSubj_m437A {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {x : String}
    {root : Value} {W : PathElems} (hcf : Env.CrossNonSubj_m230I Γ Ω ⟨i, W⟩)
    (hget : Ω.bindings[i]? = some (.named x, root)) {P S : PathElems} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} (hW : W = P ++ .deref :: S)
    (hm : Read root P (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w)) (hα₀ : α₀ ∈ Ω.hidden)
    (hα₀p : α₀ ∉ Env.prot Γ Ω)
    (hal : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) P) : False := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hi := hcf ⟨i, P⟩ (.deref :: S) ℓ α₀ (some α) τ_p_0 τ_p w (by rw [hW]; rfl) (by simp)
    (.base hl hm) hα₀ hα₀p
  exact Value.PinnableAlong.not_ifhc_m437A (π := ⟨i, P⟩) hget hal hi

/-- (round m468A: `Env.WalkCov_m437A.rewrite` with the node condition `Value.CovRwB_m468A` and the
    subject-class transport `harl` given) **The walk's cover across a one-node rewrite of one binding** keeping the hidden lifetimes and
    the anchor pairs: every subject of the target is one of the source with the same head
    (`Value.covRwB_readBack_m468A`, `…_pinAlong_…`, `…_pinnable_…`, `…_visibleBack_…`), and its cover
    is carried (`Value.covRwB_covAt_m468A`); `hF` is asked only at a current-frame subject strictly
    above the written position that sees it. -/
theorem Env.WalkCov_m437A.rewriteB_m468A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω : Env} {i : Nat} {x₀ : String} {root out old nt : Value}
    {W : PathElems} (h : Env.WalkCov_m437A D Δ Γ E Ω)
    (hget : Ω.bindings[i]? = some (.named x₀, root))
    (hr : Read root W old) (hw : Write root W nt out) (hc : Value.CovRwB_m468A old nt)
    (harl : ∀ {P : PathElems} {m' : Value}, Read out P m' → out.PinAlong P →
      out.ArlFml_m456A P → root.ArlFml_m456A P)
    (hvW : root.VisibleAlong W → nt.toBC = old.toBC)
    (hF : ∀ (P S : PathElems) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      W = P ++ .deref :: S → Read root P (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) →
      w.VisibleAlong S → i < Ω.curFrame.bindings.length → α₀ ∈ Ω.hidden →
      α₀ ∉ Env.prot Γ Ω → root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) P →
      ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α nt.toBC old.toBC)
    (hhid : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hanc : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.WalkCov_m437A D Δ Γ E (Ω.update i out) := by
  intro π x root' ℓ α₀ α τ_p_0 τ_p w' hs
  obtain ⟨hcur, hnE, hget', hrr, hpa, hal, hα₀, hα₀p, hα, hαp, hnv, hasp⟩ := hs
  have hP : Env.prot Γ (Ω.update i out) = Env.prot Γ Ω := Env.prot_congr_perm rfl hanc
  have hch : Env.chain (Ω.update i out) α₀ = Env.chain Ω α₀ :=
    Env.chain_congr_perm hhid hanc α₀
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω := Env.hctx_congr hhid hanc
  rw [hK]
  rw [hP] at hα₀p hαp
  rw [hhid α₀] at hα₀
  rw [hhid α] at hα
  rw [hch] at hal
  have hcur' : ¬ Ω.OutsideCurFrame π := by
    unfold Env.OutsideCurFrame at hcur ⊢
    rwa [Env.curFrame_bindings_length_update] at hcur
  rw [Env.bindings_update Ω i out hget] at hget'
  by_cases hπi : π.pos = i
  · rw [hπi, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hget'
    simp only [Option.some.injEq, Prod.mk.injEq, BC.Binder.named.injEq] at hget'
    obtain ⟨rfl, rfl⟩ := hget'
    obtain ⟨m, hm₀, hrel⟩ := Value.covRwB_readBack_m468A hr hw hc hrr hpa
    obtain ⟨w, rfl⟩ : ∃ w, m = .mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w := by
      rcases hrel with rfl | ⟨-, -, he⟩ | ⟨S, -, hSne, -, hwo⟩
      · exact ⟨w', rfl⟩
      · exact absurd he.symm (hc.notMB _ _ _ _ _ _)
      · cases S with
        | nil => exact absurd rfl hSne
        | cons e S' =>
            obtain ⟨w₀, hw₀, -, -⟩ := Write.cons_inv_mutBorrow hwo
            exact ⟨w₀, hw₀⟩
    have hpa₀ := Value.covRwB_pinAlong_m468A hr hw hc hrr hpa
    have hal₀ := Value.covRwB_pinnable_m468A hr hw hc hrr hpa hal
    have hnv₀ := Value.covRwB_visibleBack_m468A hr hw hc hrr hpa hnv
    have hasp₀ := harl hrr hpa hasp
    have hget₀ : Ω.bindings[π.pos]? = some (.named x₀, root) := hπi ▸ hget
    have hlt : i < Ω.curFrame.bindings.length := hπi ▸ Nat.lt_of_not_le hcur'
    have hcov := h π x₀ root ℓ α₀ α τ_p_0 τ_p w
      ⟨hcur', hnE, hget₀, hm₀, hpa₀, hal₀, hα₀, hα₀p, hα, hαp, hnv₀, hasp₀⟩
    exact Value.covRwB_covAt_m468A hr hw hc hvW hrr hpa hm₀
      (fun S hS hvs => hF π.projs S ℓ α₀ α τ_p_0 τ_p w hS hm₀ hvs hlt hα₀ hα₀p hal₀) hcov
  · rw [List.getElem?_set_ne (Ne.symm hπi)] at hget'
    exact h π x root' ℓ α₀ α τ_p_0 τ_p w'
      ⟨hcur', hnE, hget', hrr, hpa, hal, hα₀, hα₀p, hα, hαp, hnv, hasp⟩

/-- **The walk's cover across a one-node rewrite of one binding** keeping the hidden lifetimes and
    the anchor pairs: every subject of the target is one of the source with the same head
    (`Value.covRw_readBack_m437A`, `…_pinAlong_…`, `…_pinnable_…`, `…_visibleBack_…`), and its cover
    is carried (`Value.covRw_covAt_m437A`); `hF` is asked only at a current-frame subject strictly
    above the written position that sees it. -/
theorem Env.WalkCov_m437A.rewrite {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω : Env} {i : Nat} {x₀ : String} {root out old nt : Value}
    {W : PathElems} (h : Env.WalkCov_m437A D Δ Γ E Ω)
    (hget : Ω.bindings[i]? = some (.named x₀, root))
    (hr : Read root W old) (hw : Write root W nt out) (hc : Value.CovRw_m437A old nt)
    (hvW : root.VisibleAlong W → nt.toBC = old.toBC)
    (hF : ∀ (P S : PathElems) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      W = P ++ .deref :: S → Read root P (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) →
      w.VisibleAlong S → i < Ω.curFrame.bindings.length → α₀ ∈ Ω.hidden →
      α₀ ∉ Env.prot Γ Ω → root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) P →
      ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α nt.toBC old.toBC)
    (hhid : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hanc : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.WalkCov_m437A D Δ Γ E (Ω.update i out) :=
  h.rewriteB_m468A hget hr hw hc.toB_m468A
    (fun hm hpa hs => Value.covRw_arlFml_m456A hr hw hc hm hpa hs) hvW hF hhid hanc

/-! ### The node conditions of the pass's rewrites -/

/-- A mutable borrow's view rewrite (NORM, ActNORM). -/
theorem Value.covRw_mbView_m437A {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} :
    Value.CovRw_m437A (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) where
  pin e c h := by
    cases e with
    | deref => exact h
    | var | loan | cycle | bot | ifThenElse | field _ => simp [Value.pinChildAt] at h
  vis e c d _ h := by
    cases e with
    | deref => exact h
    | var | loan | cycle | bot | ifThenElse | field _ => simp [Value.visibleChildAt] at h
  block H h := by simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at h
  notMB _ _ _ _ _ _ he := by
    simp only [Value.mutBorrow.injEq] at he
    exact absurd he.2.2.1 (by simp)
  arl _ _ _ _ _ _ he := by cases he
  spine e h := by
    cases e with
    | deref => simp [Value.LoanSpineAlong]
    | var | loan | cycle | bot | ifThenElse | field _ => simp [Value.LoanSpineAlong] at h
  fml _ _ he := by cases he

/-- A folded value's header rewrite (LOWER, NRAISE): the fields and the hidden list are kept. -/
theorem Value.covRw_foldHeader_m437A {T : String} {n : Nat} {h h' : Option AdtHeader}
    {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} :
    Value.CovRw_m437A (.adt T n false h τs vs ηs ζ φ) (.adt T n false h' τs' vs ηs ζ φ) where
  pin e c hc := by
    cases e with
    | field j => exact hc
    | var | deref | loan | cycle | bot | ifThenElse => simp [Value.pinChildAt] at hc
  vis _ _ _ _ hd := by simp [Value.visibleChildAt] at hd
  block H hb := by simpa [Value.PinBlocks, Value.ownHidden, Value.foldInfo] using hb
  notMB _ _ _ _ _ _ he := by cases he
  arl _ _ _ _ _ _ he := by cases he
  spine e h := by
    cases e with
    | var | deref | loan | cycle | bot | ifThenElse | field _ => simp [Value.LoanSpineAlong] at h
  fml _ _ he := by cases he

/-- An activated reserved loan's future rewrite (ActLOWER, SYNC-A). -/
theorem Value.covRw_arlFuture_m437A {a β : Option Lifetime} {τ_p τ_c τ_f τ'_f : BC.Ty}
    {c : Value} :
    Value.CovRw_m437A (.activatedResLoan a τ_p τ_c β τ_f c)
      (.activatedResLoan a τ_p τ_c β τ'_f c) where
  pin e d hc := by
    cases e with
    | loan => exact hc
    | var | deref | cycle | bot | ifThenElse | field _ => simp [Value.pinChildAt] at hc
  vis _ _ _ _ hd := by simp [Value.visibleChildAt] at hd
  block H hb := by simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at hb
  notMB _ _ _ _ _ _ he := by cases he
  arl a' τ_p' τ_c' β' τ_f' c' he := by
    simp only [Value.activatedResLoan.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl, -, rfl⟩ := he
    exact ⟨_, _, _, _, _, rfl⟩
  spine e h := by
    cases e with
    | var | deref | loan | cycle | bot | ifThenElse | field _ => simp [Value.LoanSpineAlong] at h
  fml _ _ he := by cases he

/-- (round m512A) An activated reserved borrow's stored-type rewrite (ActLOWER-B). -/
theorem Value.covRw_arbStored_m512A {a β : Option Lifetime} {τ_p τ_f τ'_p τ'_f : BC.Ty}
    {c : Value} :
    Value.CovRw_m437A (.activatedResBorrow a τ_p β τ_f c)
      (.activatedResBorrow a τ'_p β τ'_f c) where
  pin e d hc := by
    cases e with
    | loan => exact hc
    | var | deref | cycle | bot | ifThenElse | field _ => simp [Value.pinChildAt] at hc
  vis _ _ _ _ hd := by simp [Value.visibleChildAt] at hd
  block H hb := by simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at hb
  notMB _ _ _ _ _ _ he := by cases he
  arl _ _ _ _ _ _ he := by cases he
  spine e h := by
    cases e with
    | var | deref | loan | cycle | bot | ifThenElse | field _ => simp [Value.LoanSpineAlong] at h
  fml _ _ he := by cases he

/-- A shared loan hidden (ActHIDE). -/
theorem Value.covRw_shrHide_m437A {ℓ : LoanId} {γ : Option Lifetime} {w : Value} :
    Value.CovRw_m437A (.shrLoan true ℓ γ w) (.shrLoan false ℓ γ w) where
  pin e c hc := by
    cases e with
    | loan => exact hc
    | var | deref | cycle | bot | ifThenElse | field _ => simp [Value.pinChildAt] at hc
  vis e c d _ hd := by
    cases e with
    | loan => exact hd
    | var | deref | cycle | bot | ifThenElse | field _ => simp [Value.visibleChildAt] at hd
  block H hb := by simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at hb
  notMB _ _ _ _ _ _ he := by cases he
  arl _ _ _ _ _ _ he := by cases he
  spine e h := by
    cases e with
    | loan => simp [Value.LoanSpineAlong]
    | var | deref | cycle | bot | ifThenElse | field _ => simp [Value.LoanSpineAlong] at h
  fml _ _ he := by cases he

/-- The de-reserved loan (P-DEMOTE, ActDEMOTE). -/
theorem Value.covRw_dres_m437A {old : Value} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p : BC.Ty} {v_c : Value} {vis : Bool} {τ_f : BC.Ty}
    {τs : List BC.Ty} :
    Value.CovRw_m437A old (.resLoan false ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) :=
  Value.covRw_block_m437A
    (fun e => by cases e with | var | deref | loan | cycle | bot | ifThenElse | field _ => rfl)
    (fun _ => by simp [Value.PinBlocks]) (fun _ _ _ _ _ _ he => by cases he)
    (fun _ _ _ _ _ _ he => by cases he)
    (fun e => by cases e with
      | var | deref | loan | cycle | bot | ifThenElse | field _ => simp [Value.LoanSpineAlong])

/-- The BC view of an unanchored folded value (the local twin of `Value.toBC_folded`, which is
    downstream of this file). -/
theorem Value.toBC_folded_m437A {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} :
    (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).toBC =
      BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs := by
  simp only [Value.toBC, BC.Ty.adt.injEq, true_and, and_true]
  induction αs with
  | nil => rfl
  | cons a l ih =>
      simp only [List.map_cons] at ih ⊢
      rw [← ih]
      simp

/-- A dead lifetime replaced by `∅` respects every variance BOTH ways (`BC.LftComp.of_deadToEmpty`
    gives the old-to-new direction; both lifetimes are dead). -/
theorem BC.LftComp.of_deadToEmpty_rev_m437A {Θ : BC.LftCtx} (p : BC.Variance)
    {a a' : Option Lifetime} (h : a' = a ∨ (BC.LftDead Θ a ∧ a' = none)) :
    BC.LftComp Θ p a' a := by
  rcases h with rfl | ⟨hd, rfl⟩
  · cases p with
    | covariant => exact .reflOld rfl
    | contravariant => exact .reflOld rfl
    | invariant => exact ⟨.reflOld rfl, .reflOld rfl⟩
  · cases p with
    | covariant => exact .deadLe hd
    | contravariant => exact .deadLe (.emptyDead rfl)
    | invariant => exact ⟨.deadLe (.emptyDead rfl), .deadLe hd⟩

/-! ### The written positions of the pass's rewrites -/

/-- (CF) for `hF`: in the current frame, no subject lies strictly above the written position. -/
theorem Env.CrossNonSubj_m230I.covHF_m437A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {x : String} {root : Value} {W : PathElems} {nt old : Value}
    (hcf : ¬ Ω.curFrame.bindings.length ≤ i → Env.CrossNonSubj_m230I Γ Ω ⟨i, W⟩)
    (hget : Ω.bindings[i]? = some (.named x, root)) :
    ∀ (P S : PathElems) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      W = P ++ .deref :: S → Read root P (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) →
      w.VisibleAlong S → i < Ω.curFrame.bindings.length → α₀ ∈ Ω.hidden →
      α₀ ∉ Env.prot Γ Ω → root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) P →
      ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α nt.toBC old.toBC :=
  fun _ _ _ _ _ _ _ _ hW hm _ hlt hα₀ hα₀p hal =>
    ((hcf (Nat.not_le_of_lt hlt)).noSubj_m437A hget hW hm hα₀ hα₀p hal).elim

/-- **The cover across a rewrite inside a folded value's field** (LOWER, NORM at depth, ActLOWER,
    P-DEMOTE, NRAISE). -/
theorem Env.WalkCov_m437A.foldRewrite {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω : Env} {i : Nat} {x₀ : String} {root out : Value} {Q : PathElems}
    {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} {P : PathElems}
    {old nt f' : Value} (hcov : Env.WalkCov_m437A D Δ Γ E Ω)
    (hget : Ω.bindings[i]? = some (.named x₀, root))
    (hrK : Read root Q (.adt T n false h τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false h τs (vs.set k f') ηs ζ φ) out) (hk : k < vs.length)
    (hrc : Read vs[k] P old) (hwP : Write vs[k] P nt f') (hc : Value.CovRw_m437A old nt)
    (hF : ∀ (P' S : PathElems) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      Q ++ .field k :: P = P' ++ .deref :: S →
      Read root P' (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) →
      w.VisibleAlong S → i < Ω.curFrame.bindings.length → α₀ ∈ Ω.hidden →
      α₀ ∉ Env.prot Γ Ω → root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) P' →
      ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α nt.toBC old.toBC)
    (hhid : (Ω.update i out).hidden = Ω.hidden) (hanc : (Ω.update i out).anchors = Ω.anchors) :
    Env.WalkCov_m437A D Δ Γ E (Ω.update i out) := by
  have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hr : Read root (Q ++ .field k :: P) old := hrK.append (.fieldAdt rfl hget' rfl hrc)
  have hw : Write root (Q ++ .field k :: P) nt out :=
    Write.append hrK (.fieldAdt rfl hget' rfl rfl hwP) hwK
  exact hcov.rewrite hget hr hw hc (fun hv => absurd hv (Value.notVisible_fold_m437A hrK _ _)) hF
    (fun a => by rw [hhid]) (fun p => by rw [hanc])

/-- **The cover across a rewrite inside an activated reserved node's content** (ActNORM,
    ActDEMOTE, ActHIDE, SYNC-A). -/
theorem Env.WalkCov_m437A.actRewrite {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω : Env} {i : Nat} {x₀ : String} {root out u c c' : Value}
    {Q : PathElems} {τ_s : BC.Ty} {P : PathElems} {old nt : Value}
    (hcov : Env.WalkCov_m437A D Δ Γ E Ω) (hget : Ω.bindings[i]? = some (.named x₀, root))
    (hrK : Read root Q u) (hwK : Write root Q (u.actSet c') out) (hs : u.actStored = some τ_s)
    (hcu : u.childAt .loan = some c) (hrc : Read c P old) (hwP : Write c P nt c')
    (hc : Value.CovRw_m437A old nt)
    (hF : ∀ (P' S : PathElems) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      Q ++ .loan :: P = P' ++ .deref :: S →
      Read root P' (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) →
      w.VisibleAlong S → i < Ω.curFrame.bindings.length → α₀ ∈ Ω.hidden →
      α₀ ∉ Env.prot Γ Ω → root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) P' →
      ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α nt.toBC old.toBC)
    (hhid : (Ω.update i out).hidden = Ω.hidden) (hanc : (Ω.update i out).anchors = Ω.anchors) :
    Env.WalkCov_m437A D Δ Γ E (Ω.update i out) := by
  obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hcu hrc hwP
  exact hcov.rewrite hget hr hw hc
    (fun hv => absurd hv (Value.notVisible_act_m437A hrK hs _ _)) hF
    (fun a => by rw [hhid]) (fun p => by rw [hanc])

/-- (round m453B) **A loan spine of a pin path of the target not extending the write position is
    one of the source** (the nodes at its prefixes are the source's, or written strictly below with
    the same head, `Write.loanSpine1_back_m454A`). -/
theorem Value.loanSpine_back_nonext_m453B {root out old nt : Value} {W P : PathElems}
    (hw : Write root W nt out) (hr : Read root W old) (hS : ∀ U, P ≠ W ++ U)
    (hpa : out.PinAlong P) (h : out.LoanSpineAlong false P) : root.LoanSpineAlong false P := by
  refine Value.loanSpine_of_prefixes_m454A (hw.pinAlong_back hpa hS) ?_
  intro P₁ e P₂ y hP hy
  have hQ₁ : ∀ U, P₁ ≠ W ++ U := fun U hU => hS (U ++ e :: P₂) (by rw [hP, hU]; simp)
  obtain ⟨y', hy', hrel⟩ := Write.read_fwd_nonext hw hr hQ₁ hy
  have hs' : y'.LoanSpineAlong false [e] := by
    rw [hP] at h hpa
    have hsy := Value.LoanSpineAlong.read_suffix P₁ h hy'
    obtain ⟨d, hd, -⟩ := Value.pinAlong_cons.mp (hpa.append_left hy')
    exact hsy.cons_m454A (Value.pinChildAt_childAt hd) trivial
  rcases hrel with rfl | ⟨T, hWT, hwT, -⟩
  · exact hs'
  · cases T with
    | nil => exact (hQ₁ [] (by simp [hWT])).elim
    | cons e₁ Z => exact Write.loanSpine1_back_m454A hwT e hs'

/-- (round m453B) **The cover's subject class (`Value.ArlSpine_m454A`) of a pin path of the target
    not extending the write position is one of the source**: the activated reserved loan is the
    source's, or written strictly below (same header, content written), and the content's loan
    spine is carried back (`Value.loanSpine_back_nonext_m453B`). -/
theorem Value.arlSpine_back_nonext_m453B {root out old nt : Value} {W P : PathElems}
    (hw : Write root W nt out) (hr : Read root W old) (hS : ∀ U, P ≠ W ++ U)
    (hpa : out.PinAlong P) (h : out.ArlSpine_m454A P) :
    root.ArlSpine_m454A P := by
  obtain ⟨Q, S, a, τ_p, τ_c, β, τ_f, c, hP, hQ, hsp⟩ := h
  have hQW : ∀ U, Q ≠ W ++ U := fun U hU => hS (U ++ .loan :: S) (by rw [hP, hU]; simp)
  obtain ⟨r, hr', hrel⟩ := Write.read_back_nonext hw hr hQW hQ
  rcases hrel with he | ⟨T, hWT, hwT, hrT⟩
  · exact ⟨Q, S, a, τ_p, τ_c, β, τ_f, c, hP, he ▸ hr', hsp⟩
  · cases T with
    | nil => exact (hQW [] (by simp [hWT])).elim
    | cons e₁ Z =>
        obtain ⟨c₀, rfl, hwc, rfl⟩ := Write.cons_inv_arl_m154D hwT
        obtain ⟨c₁, hc₁, hrc⟩ := Read.cons_iff.mp hrT
        simp only [Value.childAt, Option.some.injEq] at hc₁
        subst hc₁
        have hpaQ : (Value.activatedResLoan a τ_p τ_c β τ_f c).PinAlong (.loan :: S) := by
          rw [hP] at hpa
          exact hpa.append_left hQ
        have hpc : c.PinAlong S := by
          obtain ⟨d, hd, hpd⟩ := Value.pinAlong_cons.mp hpaQ
          simp only [Value.pinChildAt, Option.some.injEq] at hd
          subst hd
          exact hpd
        have hZS : ∀ U, S ≠ Z ++ U := fun U hU => hS (U) (by
          rw [hP, hWT, hU]
          simp)
        exact ⟨Q, S, a, τ_p, τ_c, β, τ_f, c₀, hP, hr',
          Value.loanSpine_back_nonext_m453B hwc hrc hZS hpc hsp⟩

/-- (round m456A; the `Value.ArlFml_m456A` twin of `Value.arlSpine_back_nonext_m453B`) **The
    cover's narrowed subject class of a pin path of the target not extending the write position is
    one of the source**: the activated reserved loan is the source's, or written strictly below
    (same header); then its fake mutable loan is the source's FML written strictly below (the write
    cannot be AT the fake loan: the path would extend it), and the loan spine of the fake loan's
    content is carried back (`Value.loanSpine_back_nonext_m453B`); `StructSteps_m456A` is a property
    of the path. -/
theorem Value.arlFml_back_nonext_m456A {root out old nt : Value} {W P : PathElems}
    (hw : Write root W nt out) (hr : Read root W old) (hS : ∀ U, P ≠ W ++ U)
    (hpa : out.PinAlong P) (h : out.ArlFml_m456A P) :
    root.ArlFml_m456A P := by
  obtain ⟨Q, S, a, τ_p, τ_c, β, τ_f, γ, v, hP, hQ, hsp, hst⟩ := h
  have hQW : ∀ U, Q ≠ W ++ U := fun U hU => hS (U ++ .loan :: .loan :: S) (by rw [hP, hU]; simp)
  obtain ⟨r, hr', hrel⟩ := Write.read_back_nonext hw hr hQW hQ
  rcases hrel with he | ⟨T, hWT, hwT, hrT⟩
  · exact ⟨Q, S, a, τ_p, τ_c, β, τ_f, γ, v, hP, he ▸ hr', hsp, hst⟩
  · cases T with
    | nil => exact (hQW [] (by simp [hWT])).elim
    | cons e₁ Z =>
        obtain ⟨c₀, rfl, hwc, rfl⟩ := Write.cons_inv_arl_m154D hwT
        obtain ⟨c₁, hc₁, hrc⟩ := Read.cons_iff.mp hrT
        simp only [Value.childAt, Option.some.injEq] at hc₁
        subst hc₁
        cases Z with
        | nil => exact (hS (.loan :: S) (by rw [hP, hWT]; simp)).elim
        | cons e₂ Z' =>
            obtain ⟨v₀, rfl, hwv, rfl⟩ := Write.cons_inv_fakeMutLoan_m154D hwc
            obtain ⟨c₂, hc₂, hrv⟩ := Read.cons_iff.mp hrc
            simp only [Value.childAt, Option.some.injEq] at hc₂
            subst hc₂
            have hpv : v.PinAlong S := by
              rw [hP] at hpa
              have hpaQ := hpa.append_left hQ
              obtain ⟨d, hd, hpd⟩ := Value.pinAlong_cons.mp hpaQ
              simp only [Value.pinChildAt, Option.some.injEq] at hd
              subst hd
              obtain ⟨d', hd', hpd'⟩ := Value.pinAlong_cons.mp hpd
              simp only [Value.pinChildAt, Option.some.injEq] at hd'
              subst hd'
              exact hpd'
            have hZS : ∀ U, S ≠ Z' ++ U := fun U hU => hS U (by rw [hP, hWT, hU]; simp)
            exact ⟨Q, S, a, τ_p, τ_c, β, τ_f, γ, v₀, hP, hr',
              Value.loanSpine_back_nonext_m453B hwv hrv hZS hpv hsp, hst⟩

/-! ### Round m468A: the cover across NUNFOLD (`Env.NestedUnfoldStep_m468A`) -/

/-- NUNFOLD's node (round m468A): the unfolded node has the folded one's pin children (which
    ignore whether the node is folded), no visible child where the folded one has none, blocks
    nothing (the folded one, with an empty hidden list, blocks nothing either). -/
theorem Value.covRwB_unfold_m468A {T : String} {n : Nat} {h : AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {φ : Bool} :
    Value.CovRwB_m468A (.adt T n false (some h) τs vs [] none φ)
      (.adt T n true none τs vs [] none false) where
  pin e c hc := by
    cases e with
    | deref | loan | bot | var | cycle | field | ifThenElse => exact hc
  vis e c d _ hd := by
    cases e with
    | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.visibleChildAt] at hd
  block H hb := by
    simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at hb
  notMB _ _ _ _ _ _ he := by cases he
  arl _ _ _ _ _ _ he := by cases he
  fml _ _ he := by cases he

/-- **NUNFOLD adds no subject of the cover** (round m468A; `reports/bc3-wC-m467.md` cp. 1): below a
    FOLD container the class `Value.ArlFml_m456A` is unchanged — a path of the target through the
    unfolded node `K'` (at the loan spine `P` of the field `k` of the folded `K₀` read at `Q`) has
    its activated reserved loan strictly below `K'` (where the source reads the same nodes): not at
    `K'` (an ADT value), not on `P` (a loan spine crosses no activated node), not at `K₀`, and not
    above `K₀` (the fake loan's content would cross the folded `K₀` along a loan spine). A path not
    extending the written position is `Value.arlFml_back_nonext_m456A`. -/
theorem Value.arlFml_back_unfold_m468A {root out : Value} {Q P : PathElems} {T : String} {n : Nat}
    {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length) {T₁ : String} {n₁ : Nat}
    {h₁ : AdtHeader} {τs₁ : List BC.Ty} {vs₁ : List Value} {φ₁ : Bool} {f' : Value}
    (hrK : Read root Q (.adt T n false hd τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false hd τs (vs.set k f') ηs ζ φ) out)
    (hP : vs[k].LoanSpineAlong false P)
    (hrc : Read vs[k] P (.adt T₁ n₁ false (some h₁) τs₁ vs₁ [] none φ₁))
    (hwP : Write vs[k] P (.adt T₁ n₁ true none τs₁ vs₁ [] none false) f')
    {P' : PathElems} (hpa : out.PinAlong P')
    (h : out.ArlFml_m456A P') : root.ArlFml_m456A P' := by
  have hget : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hr : Read root (Q ++ .field k :: P) (.adt T₁ n₁ false (some h₁) τs₁ vs₁ [] none φ₁) :=
    hrK.append (.fieldAdt rfl hget rfl hrc)
  have hw : Write root (Q ++ .field k :: P) (.adt T₁ n₁ true none τs₁ vs₁ [] none false) out :=
    Write.append hrK (.fieldAdt rfl hget rfl rfl hwP) hwK
  by_cases hS : ∀ U, P' ≠ (Q ++ .field k :: P) ++ U
  · exact Value.arlFml_back_nonext_m456A hw hr hS hpa h
  simp only [not_forall, not_not] at hS
  obtain ⟨U, rfl⟩ := hS
  obtain ⟨Q', S, a, τ_p, τ_c, β, τ_f, γ, v, hP', hQ', hsp, hst⟩ := h
  have hnARL : ∀ {R : PathElems} {x : Value}, Read out R x →
      Read out R (.activatedResLoan a τ_p τ_c β τ_f (.fakeMutLoan γ v)) →
      x = .activatedResLoan a τ_p τ_c β τ_f (.fakeMutLoan γ v) := fun h₁ h₂ => Read.det h₁ h₂
  rcases List.append_eq_append_iff.mp hP' with ⟨a', hQa, hUa⟩ | ⟨c', hWc, hSc⟩
  · cases a' with
    | nil =>
        simp only [List.append_nil] at hQa
        subst hQa
        cases hnARL hw.readback hQ'
    | cons e Z =>
        subst hQa
        obtain ⟨x, hx, hxr⟩ := hQ'.split
        obtain rfl := Read.det hx hw.readback
        have hx₀ : Read (.adt T₁ n₁ false (some h₁) τs₁ vs₁ [] none φ₁) (e :: Z)
            (.activatedResLoan a τ_p τ_c β τ_f (.fakeMutLoan γ v)) :=
          (Read.cons_of_childAt_m468A (fun e' => Value.childAt_adt_any_m468A e')).mp hxr
        exact ⟨_, S, a, τ_p, τ_c, β, τ_f, γ, v, hP', hr.append hx₀, hsp, hst⟩
  · exfalso
    rcases List.append_eq_append_iff.mp hWc with ⟨a'', hQa, hfa⟩ | ⟨c₂, hQc, hcc⟩
    · cases a'' with
      | nil =>
          simp only [List.append_nil] at hQa
          subst hQa
          cases hnARL hwK.readback hQ'
      | cons e₁ Y =>
          simp only [List.cons_append, List.cons.injEq] at hfa
          obtain ⟨rfl, hPY⟩ := hfa
          subst hQa
          cases c' with
          | nil =>
              simp only [List.append_nil] at hPY
              subst hPY
              cases hnARL hw.readback hQ'
          | cons e₂ c'' =>
              have hlt : ∀ T', Q ++ PathElem.field k :: Y ≠ (Q ++ .field k :: P) ++ T' := by
                intro T' he
                have hl := congrArg List.length he
                rw [hPY] at hl
                simp only [List.length_append, List.length_cons] at hl
                omega
              obtain ⟨r, hr', hrel⟩ := Write.read_back_nonext hw hr hlt hQ'
              have hrA : ∃ c₀, r = .activatedResLoan a τ_p τ_c β τ_f c₀ := by
                rcases hrel with he | ⟨T', hWT, hwT, -⟩
                · exact ⟨_, he.symm⟩
                · cases T' with
                  | nil => exact (hlt [] (by simpa using hWT.symm)).elim
                  | cons e₃ T'' =>
                      obtain ⟨c₀, rfl, -, -⟩ := Write.cons_inv_arl_m154D hwT
                      exact ⟨c₀, rfl⟩
              obtain ⟨c₀, rfl⟩ := hrA
              obtain ⟨y, hy, hyr⟩ := hr'.split
              obtain rfl := Read.det hy hrK
              obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hyr
              simp only [Value.childAt, hget, Option.some.injEq] at hd
              subst hd
              rw [hPY] at hP
              have hsuf := Value.LoanSpineAlong.read_suffix Y hP hdr
              cases e₂ with
              | deref | loan | bot | var | cycle | field | ifThenElse =>
                  simp [Value.LoanSpineAlong] at hsuf
    · cases c₂ with
      | nil =>
          simp only [List.append_nil] at hQc
          subst hQc
          cases hnARL hwK.readback hQ'
      | cons e₁ c₃ =>
          subst hQc
          simp only [List.cons_append] at hcc
          subst hcc
          simp only [List.cons_append, List.append_assoc, List.cons.injEq] at hSc
          obtain ⟨rfl, hSc⟩ := hSc
          cases c₃ with
          | nil => simp at hSc
          | cons e₂ Z₁ =>
              simp only [List.cons_append, List.cons.injEq] at hSc
              obtain ⟨rfl, rfl⟩ := hSc
              have hrK' := hwK.readback
              obtain ⟨x, hx, hxr⟩ := hrK'.split
              obtain rfl := Read.det hx hQ'
              obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hxr
              simp only [Value.childAt, Option.some.injEq] at hd
              subst hd
              obtain ⟨d', hd', hdr'⟩ := Read.cons_iff.mp hdr
              simp only [Value.childAt, Option.some.injEq] at hd'
              subst hd'
              have hsuf := Value.LoanSpineAlong.read_suffix Z₁ hsp hdr'
              simp [Value.LoanSpineAlong] at hsuf

/-- **The cover across NUNFOLD** (round m468A): `Env.WalkCov_m437A.rewriteB_m468A` with NUNFOLD's
    node (`Value.covRwB_unfold_m468A`) and its subject class (`Value.arlFml_back_unfold_m468A`);
    the written position is below a folded value (invisible) and (CF) holds there. -/
theorem Env.WalkCov_m437A.foldUnfold_m468A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω : Env} {i : Nat} {x₀ : String} {root out : Value} {Q P : PathElems}
    {T : String} {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    {T₁ : String} {n₁ : Nat} {h₁ : AdtHeader} {τs₁ : List BC.Ty} {vs₁ : List Value} {φ₁ : Bool}
    {f' : Value} (hcov : Env.WalkCov_m437A D Δ Γ E Ω)
    (hget : Ω.bindings[i]? = some (.named x₀, root))
    (hrK : Read root Q (.adt T n false hd τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false hd τs (vs.set k f') ηs ζ φ) out)
    (hP : vs[k].LoanSpineAlong false P)
    (hrc : Read vs[k] P (.adt T₁ n₁ false (some h₁) τs₁ vs₁ [] none φ₁))
    (hwP : Write vs[k] P (.adt T₁ n₁ true none τs₁ vs₁ [] none false) f')
    (hcf : Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .field k :: P⟩)
    (hhid : (Ω.update i out).hidden = Ω.hidden) (hanc : (Ω.update i out).anchors = Ω.anchors) :
    Env.WalkCov_m437A D Δ Γ E (Ω.update i out) := by
  have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hr : Read root (Q ++ .field k :: P) (.adt T₁ n₁ false (some h₁) τs₁ vs₁ [] none φ₁) :=
    hrK.append (.fieldAdt rfl hget' rfl hrc)
  have hw : Write root (Q ++ .field k :: P) (.adt T₁ n₁ true none τs₁ vs₁ [] none false) out :=
    Write.append hrK (.fieldAdt rfl hget' rfl rfl hwP) hwK
  exact hcov.rewriteB_m468A hget hr hw Value.covRwB_unfold_m468A
    (fun _ hpa hs => Value.arlFml_back_unfold_m468A hk hrK hwK hP hrc hwP hpa hs)
    (fun hv => absurd hv (Value.notVisible_fold_m437A hrK _ _))
    (Env.CrossNonSubj_m230I.covHF_m437A (fun _ => hcf) hget)
    (fun a => by rw [hhid]) (fun p => by rw [hanc])

/-! ### Round m477A: the cover across ActNUNFOLD (`Env.ActNestedUnfoldStep_m477A`) -/

/-- **ActNUNFOLD adds no subject of the cover** (round m477A; the activated twin of
    `Value.arlFml_back_unfold_m468A`): a path of the target through the unfolded node `K'` (at the
    loan spine `S` of the content of the activated node `u₀` read at `Q`) has its activated reserved
    loan strictly below `K'` (where the source reads the same nodes); not at `K'` (an ADT value),
    not on `S` (a loan spine crosses no activated node), not at `u₀` (an activated reserved loan
    holding a fake mutable loan is excluded by ActNUNFOLD), and not above `u₀` (the fake loan's
    content would cross `u₀` along a structural loan spine). -/
theorem Value.arlFml_back_actUnfold_m477A {root out u₀ c₀ c₀' : Value} {Q S : PathElems}
    {τ_s : BC.Ty} {T : String} {n : Nat} {hd : AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {φ : Bool} (hrK : Read root Q u₀) (hwK : Write root Q (u₀.actSet c₀') out)
    (hs : u₀.actStored = some τ_s) (hc : u₀.childAt .loan = some c₀)
    (hS : c₀.LoanSpineAlong false S)
    (hrc : Read c₀ S (.adt T n false (some hd) τs vs [] none φ))
    (hwP : Write c₀ S (.adt T n true none τs vs [] none false) c₀')
    (hnf : ∀ (a : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
      (γ : Option Lifetime) (v : Value), u₀ ≠ .activatedResLoan a τ_p τ_c β τ_f (.fakeMutLoan γ v))
    {P' : PathElems} (hpa : out.PinAlong P') (h : out.ArlFml_m456A P') :
    root.ArlFml_m456A P' := by
  obtain ⟨hr, hw, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  by_cases hS' : ∀ U, P' ≠ (Q ++ .loan :: S) ++ U
  · exact Value.arlFml_back_nonext_m456A hw hr hS' hpa h
  simp only [not_forall, not_not] at hS'
  obtain ⟨U, rfl⟩ := hS'
  obtain ⟨Q', S'', a, τ_p, τ_c, β, τ_f, γ, v, hP', hQ', hsp, hst⟩ := h
  have hnARL : ∀ {R : PathElems} {x : Value}, Read out R x →
      Read out R (.activatedResLoan a τ_p τ_c β τ_f (.fakeMutLoan γ v)) →
      x = .activatedResLoan a τ_p τ_c β τ_f (.fakeMutLoan γ v) := fun h₁ h₂ => Read.det h₁ h₂
  /- the activated node `u₀` (written) is not the fake-loan-holding ARL -/
  have hnu : u₀.actSet c₀' ≠ .activatedResLoan a τ_p τ_c β τ_f (.fakeMutLoan γ v) := fun he => by
    obtain ⟨v₀, rfl⟩ := Value.actSet_fml_back_m477A hs hc hwP (fun _ _ he' => by cases he') he
    exact hnf _ _ _ _ _ _ _ rfl
  have hcc : ∀ e', (Value.adt T n true none τs vs [] none false).childAt e' =
      (Value.adt T n false (some hd) τs vs [] none φ).childAt e' :=
    fun e' => Value.childAt_adt_any_m468A e'
  rcases List.append_eq_append_iff.mp hP' with ⟨a', hQa, -⟩ | ⟨c', hWc, hSc⟩
  · /- the ARL at or below the unfolded node -/
    cases a' with
    | nil =>
        simp only [List.append_nil] at hQa
        subst hQa
        cases hnARL hw.readback hQ'
    | cons e Z =>
        subst hQa
        obtain ⟨x, hx, hxr⟩ := hQ'.split
        obtain rfl := Read.det hx hw.readback
        exact ⟨_, S'', a, τ_p, τ_c, β, τ_f, γ, v, hP', hr.append ((Read.cons_of_childAt_m468A hcc).mp hxr),
          hsp, hst⟩
  · exfalso
    cases c' with
    | nil =>
        simp only [List.append_nil] at hWc
        subst hWc
        cases hnARL hw.readback hQ'
    | cons e₁ c'' =>
        simp only [List.cons_append, List.cons.injEq] at hSc
        obtain ⟨rfl, hSc⟩ := hSc
        rcases List.append_eq_append_iff.mp hWc with ⟨a'', hQa, hfa⟩ | ⟨c₂, hQc, hcc₂⟩
        · cases a'' with
          | nil =>
              simp only [List.append_nil] at hQa
              subst hQa
              exact hnu (hnARL hwK.readback hQ')
          | cons e₂ Y =>
              simp only [List.cons_append, List.cons.injEq] at hfa
              obtain ⟨rfl, hSY⟩ := hfa
              subst hQa
              /- the ARL strictly inside the loan spine `S` of `u₀`'s content -/
              have hlt : ∀ T', Q ++ PathElem.loan :: Y ≠ (Q ++ .loan :: S) ++ T' := by
                intro T' he
                have hl := congrArg List.length he
                rw [hSY] at hl
                simp only [List.length_append, List.length_cons] at hl
                omega
              obtain ⟨r, hr', hrel⟩ := Write.read_back_nonext hw hr hlt hQ'
              have hrA : ∃ c₃, r = .activatedResLoan a τ_p τ_c β τ_f c₃ := by
                rcases hrel with he | ⟨T', hWT, hwT, -⟩
                · exact ⟨_, he.symm⟩
                · cases T' with
                  | nil => exact (hlt [] (by simpa using hWT.symm)).elim
                  | cons e₃ T'' =>
                      obtain ⟨c₃, rfl, -, -⟩ := Write.cons_inv_arl_m154D hwT
                      exact ⟨c₃, rfl⟩
              obtain ⟨c₃, rfl⟩ := hrA
              obtain ⟨y, hy, hyr⟩ := hr'.split
              obtain rfl := Read.det hy hrK
              obtain ⟨d, hd', hdr⟩ := Read.cons_iff.mp hyr
              rw [hc] at hd'
              cases hd'
              rw [hSY] at hS
              have hsuf := Value.LoanSpineAlong.read_suffix Y hS hdr
              simp [Value.LoanSpineAlong] at hsuf
        · cases c₂ with
          | nil =>
              simp only [List.append_nil] at hQc
              subst hQc
              exact hnu (hnARL hwK.readback hQ')
          | cons e₂ c₃ =>
              subst hQc
              simp only [List.cons_append, List.cons.injEq] at hcc₂
              obtain ⟨rfl, rfl⟩ := hcc₂
              /- `u₀` strictly below the ARL: the fake loan's content would cross `u₀` -/
              have hrK' := hwK.readback
              obtain ⟨x, hx, hxr⟩ := hrK'.split
              obtain rfl := Read.det hx hQ'
              obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hxr
              simp only [Value.childAt, Option.some.injEq] at hd
              subst hd
              cases c₃ with
              | nil =>
                  exact Value.actSet_ne_fml_m477A hs γ v (Read.det hdr (.base rfl rfl))
              | cons e₄ c₄ =>
                  simp only [List.cons_append, List.cons.injEq] at hSc
                  obtain ⟨rfl, rfl⟩ := hSc
                  obtain ⟨d', hd', hdr'⟩ := Read.cons_iff.mp hdr
                  simp only [Value.childAt, Option.some.injEq] at hd'
                  subst hd'
                  rw [List.append_assoc] at hsp
                  have hsuf := Value.LoanSpineAlong.read_suffix c₄ hsp hdr'
                  cases u₀ with
                  | activatedResBorrow => simp [Value.actSet, Value.LoanSpineAlong] at hsuf
                  | activatedResLoan => simp [Value.actSet, Value.LoanSpineAlong] at hsuf
                  | _ => simp [Value.actStored] at hs

/-- **The cover across ActNUNFOLD** (round m477A): `Env.WalkCov_m437A.rewriteB_m468A` with NUNFOLD's
    node (`Value.covRwB_unfold_m468A`) and its subject class (`Value.arlFml_back_actUnfold_m477A`);
    the written position is below an activated node (invisible) and (CF) holds there. -/
theorem Env.WalkCov_m437A.actUnfold_m477A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω : Env} {i : Nat} {x₀ : String} {root out u₀ c₀ c₀' : Value}
    {Q S : PathElems} {τ_s : BC.Ty} {T : String} {n : Nat} {hd : AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {φ : Bool} (hcov : Env.WalkCov_m437A D Δ Γ E Ω)
    (hget : Ω.bindings[i]? = some (.named x₀, root))
    (hrK : Read root Q u₀) (hwK : Write root Q (u₀.actSet c₀') out)
    (hs : u₀.actStored = some τ_s) (hc : u₀.childAt .loan = some c₀)
    (hS : c₀.LoanSpineAlong false S)
    (hrc : Read c₀ S (.adt T n false (some hd) τs vs [] none φ))
    (hwP : Write c₀ S (.adt T n true none τs vs [] none false) c₀')
    (hnf : ∀ (a : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
      (γ : Option Lifetime) (v : Value), u₀ ≠ .activatedResLoan a τ_p τ_c β τ_f (.fakeMutLoan γ v))
    (hcf : Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .loan :: S⟩)
    (hhid : (Ω.update i out).hidden = Ω.hidden) (hanc : (Ω.update i out).anchors = Ω.anchors) :
    Env.WalkCov_m437A D Δ Γ E (Ω.update i out) := by
  obtain ⟨hr, hw, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  exact hcov.rewriteB_m468A hget hr hw Value.covRwB_unfold_m468A
    (fun _ hpa hs' => Value.arlFml_back_actUnfold_m477A hrK hwK hs hc hS hrc hwP hnf hpa hs')
    (fun hv => absurd hv (Value.notVisible_act_m437A hrK hs _ _))
    (Env.CrossNonSubj_m230I.covHF_m437A (fun _ => hcf) hget)
    (fun a => by rw [hhid]) (fun p => by rw [hanc])

/-! ### The steps of the live cascade -/

/-- A holder chain crosses no mutable borrow. -/
theorem Value.HoldChainTo_m334I.notMB_m437A : ∀ {c : Value} {P₁ : PathElems} {e : PathElem}
    {P₂ : PathElems} {y : Value}, c.HoldChainTo_m334I (P₁ ++ e :: P₂) → Read c P₁ y →
    ∀ ℓ α₀ α τ_p_0 τ_p w, y ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w
  | _, [], _, _, _, h, hy => by
      obtain rfl := Read.det hy (.base rfl rfl)
      obtain ⟨m, hm, -⟩ := h
      exact (Value.holdChildAt_m339A.facts hm).2.2.2.2.2.1
  | _, _ :: _, _, _, _, h, hy => by
      obtain ⟨m, hm, hmc⟩ := h
      exact Value.HoldChainTo_m334I.notMB_m437A hmc
        (hy.after_child (Value.holdChildAt_m339A.facts hm).1)

/-- **No subject sees an ActDEMOTE from strictly above**: inside the activated node the holder
    chain crosses no mutable borrow; above it, the activated node converts none of its children. -/
theorem Value.actDemote_noSubj_m437A {root u c : Value} {Q P : PathElems} {τ_s : BC.Ty}
    (hrK : Read root Q u) (hs : u.actStored = some τ_s) (hcu : u.childAt .loan = some c)
    (hch : c.HoldChainTo_m334I P) {P' S : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hW : Q ++ .loan :: P = P' ++ .deref :: S)
    (hm : Read root P' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hvs : w.VisibleAlong S) : False := by
  rcases List.append_eq_append_iff.mp hW with ⟨a', rfl, hrest⟩ | ⟨c', rfl, hrest⟩
  · cases a' with
    | nil => cases hrest
    | cons e₁ a'' =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj hrest
        obtain ⟨u', hu', hrm⟩ := hm.split
        obtain rfl := Read.det hu' hrK
        have hrc : Read c a'' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := hrm.after_child hcu
        exact Value.HoldChainTo_m334I.notMB_m437A hch hrc _ _ _ _ _ _ rfl
  · cases c' with
    | nil => cases hrest
    | cons e₁ c'' =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj hrest
        obtain ⟨m, hm₁, hmu⟩ := hrK.split
        obtain rfl := Read.det hm₁ hm
        have hwu : Read w c'' u := hmu.after_child rfl
        obtain ⟨-, hvu⟩ := (Read.visibleAlong_append hwu (.loan :: P)).mp hvs
        obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hvu
        rw [Value.actStored_visibleChildAt_m437A hs] at hd
        cases hd

/-- (round m475B) **`Env.WalkCov_m437A.rewriteNonext_m453B` for the subjects' class**: only the
    pin paths to a live mutable borrow in the subjects' class (`Value.ArlFml_m456A`) must not extend
    the written position (the proof of `rewriteNonext_m453B`, which reads `hnext` at subjects only). -/
theorem Env.WalkCov_m437A.rewriteNonextArl_m475B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω : Env} {i : Nat} {x₀ : String} {root out old nt : Value}
    {W : PathElems} (h : Env.WalkCov_m437A D Δ Γ E Ω)
    (hget : Ω.bindings[i]? = some (.named x₀, root))
    (hr : Read root W old) (hw : Write root W nt out)
    (hnext : ∀ (P : PathElems) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      out.PinAlong P → Read out P (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) → out.ArlFml_m456A P →
        ∀ U, P ≠ W ++ U)
    (hnmb : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hnvW : ¬ root.VisibleAlong W) (hcf : Env.CrossNonSubj_m230I Γ Ω ⟨i, W⟩)
    (hhid : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hanc : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.WalkCov_m437A D Δ Γ E (Ω.update i out) := by
  intro π x root' ℓ α₀ α τ_p_0 τ_p w' hs
  obtain ⟨hcur, hnE, hget', hrr, hpa, hal, hα₀, hα₀p, hα, hαp, hnv, harl⟩ := hs
  have hP : Env.prot Γ (Ω.update i out) = Env.prot Γ Ω := Env.prot_congr_perm rfl hanc
  have hch : Env.chain (Ω.update i out) α₀ = Env.chain Ω α₀ :=
    Env.chain_congr_perm hhid hanc α₀
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω := Env.hctx_congr hhid hanc
  rw [hK]
  rw [hP] at hα₀p hαp
  rw [hhid α₀] at hα₀
  rw [hhid α] at hα
  rw [hch] at hal
  have hcur' : ¬ Ω.OutsideCurFrame π := by
    unfold Env.OutsideCurFrame at hcur ⊢
    rwa [Env.curFrame_bindings_length_update] at hcur
  rw [Env.bindings_update Ω i out hget] at hget'
  by_cases hπi : π.pos = i
  · rw [hπi, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hget'
    simp only [Option.some.injEq, Prod.mk.injEq, BC.Binder.named.injEq] at hget'
    obtain ⟨rfl, rfl⟩ := hget'
    have hS : ∀ U, π.projs ≠ W ++ U := hnext _ ℓ α₀ α τ_p_0 τ_p w' hpa hrr harl
    have harl₀ : root.ArlFml_m456A π.projs := Value.arlFml_back_nonext_m456A hw hr hS hpa harl
    obtain ⟨m, hm₀, hrel⟩ := Write.read_back_nonext hw hr hS hrr
    obtain ⟨w, rfl, hwrel⟩ := Value.WrapRel.mutBorrow_back (nt := nt) (v_a := old)
      (hrel.imp_right fun ⟨T, _, hwT, hrT⟩ => ⟨T, hwT, hrT⟩) hnmb rfl
    have hget₀ : Ω.bindings[π.pos]? = some (.named x₀, root) := hπi ▸ hget
    have hpa₀ : root.PinAlong π.projs := hw.pinAlong_back hpa hS
    have hal₀ : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π.projs := by
      intro P₁ e P₂ y hP₁ hy hb
      have hQ₁ : ∀ U, P₁ ≠ W ++ U := fun U hU => hS (U ++ e :: P₂) (by rw [hP₁, hU]; simp)
      obtain ⟨y', hy', hrel'⟩ := Write.read_fwd_nonext hw hr hQ₁ hy
      refine hal P₁ e P₂ y' hP₁ hy' ?_
      rcases hrel' with rfl | ⟨T, hWT, hwT, -⟩
      · exact hb
      · cases T with
        | nil => exact (hQ₁ [] (by simp [hWT])).elim
        | cons e₁ T => exact ((Write.head_cons hwT).1 _).mpr hb
    have hnv₀ : ¬ root.VisibleAlong π.projs := fun hv => hnv ((hw.visibleAlong_nonext hS).mpr hv)
    have hlt : i < Ω.curFrame.bindings.length := hπi ▸ Nat.lt_of_not_le hcur'
    have hcov := h π x₀ root ℓ α₀ α τ_p_0 τ_p w
      ⟨hcur', hnE, hget₀, hm₀, hpa₀, hal₀, hα₀, hα₀p, hα, hαp, hnv₀, harl₀⟩
    have hww : w' = w := by
      rcases hrel with he | ⟨T, hWT, hwT, -⟩
      · simp only [Value.mutBorrow.injEq] at he
        exact he.2.2.2.2.2
      · cases T with
        | nil => exact (hS [] (by simp [hWT])).elim
        | cons e₁ T =>
            obtain ⟨w₀, -, -, rfl⟩ := Write.cons_inv_mutBorrow hwT
            exact (Env.CrossNonSubj_m230I.noSubj_m437A hcf hget hWT hm₀ hα₀ hα₀p hal₀).elim
    subst hww
    rcases hcov with hf | ⟨Q₀, R₀, n, hPQ, hvis, hrn, hdg⟩
    · exact .inl hf
    · have hQ₀ : ∀ U, Q₀ ≠ W ++ U := fun U hU => hS (U ++ R₀) (by rw [hPQ, hU]; simp)
      obtain ⟨n', hrn', hreln⟩ := Write.read_fwd_nonext hw hr hQ₀ hrn
      have hnn : n'.toBC = n.toBC := by
        rcases hreln with rfl | ⟨T, hWT, hwT, -⟩
        · rfl
        · by_cases hvs : n.VisibleAlong T
          · exact absurd (by rw [hWT]; exact (Read.visibleAlong_append hrn T).mpr ⟨hvis, hvs⟩)
              hnvW
          · exact Write.toBC_invisible_m437A hwT hvs
      exact .inr ⟨Q₀, R₀, n', hPQ, (hw.visibleAlong_nonext hQ₀).mpr hvis, hrn', hnn ▸ hdg⟩
  · rw [List.getElem?_set_ne (Ne.symm hπi)] at hget'
    exact h π x root' ℓ α₀ α τ_p_0 τ_p w'
      ⟨hcur', hnE, hget', hrr, hpa, hal, hα₀, hα₀p, hα, hαp, hnv, harl⟩

/-- (round m475B) **No pin path of the subjects' class extends an ActMAT's write**: the class
    asks an activated reserved loan holding a fake mutable loan above the borrow; the written node's
    activated loan now holds the materialized shared loan, no activated loan is above it on its
    visible path, and none is below it (`Value.MatInert_m475B`). -/
theorem Value.arlFml_not_mat_m475B {root out c : Value} {Q P U : PathElems} {a : Option Lifetime}
    {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {ℓ : LoanId} {ρ : Option Lifetime}
    (hvQ : root.VisibleAlong Q) (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c))
    (hwK : Write root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.shrLoan true ℓ ρ c)) out)
    (hin : c.MatInert_m475B) (harl : out.ArlFml_m456A P) (hU : P = (Q ++ [.loan]) ++ U) :
    False := by
  obtain ⟨Q', S, a', τ_p, τ_c, β', τ_f', γ, v, hP, hrQ', -, -⟩ := harl
  rw [hU] at hP
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hP
  have hro := hwK.readback
  rcases List.append_eq_append_iff.mp hP with ⟨a'', rfl, hrest⟩ | ⟨c', rfl, hrest⟩
  · cases a'' with
    | nil =>
        simp only [List.append_nil] at hrQ'
        cases Read.det hrQ' hro
    | cons e a₂ =>
        simp only [List.cons_append, List.cons.injEq] at hrest
        obtain ⟨rfl, -⟩ := hrest
        obtain ⟨m, hm, hma⟩ := Read.split hrQ'
        obtain rfl := Read.det hm hro
        obtain ⟨d, hd, hda⟩ := Read.cons_iff.mp hma
        simp only [Value.childAt, Option.some.injEq] at hd
        subst hd
        cases a₂ with
        | nil => cases Read.det hda (.base rfl rfl)
        | cons e₂ a₃ =>
            obtain ⟨d₂, hd₂, hd₂a⟩ := Read.cons_iff.mp hda
            cases e₂ with
            | loan =>
                simp only [Value.childAt, Option.some.injEq] at hd₂
                subst hd₂
                exact (hin a₃ _ hd₂a).1 a' τ_p τ_c β' τ_f' _ rfl
            | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd₂
  · cases c' with
    | nil =>
        simp only [List.append_nil] at hrQ' hvQ hrK hwK hro
        cases Read.det hrQ' hro
    | cons e c₂ =>
        obtain ⟨old, new, hold, hwo, hwnew⟩ := Write.split hwK
        obtain rfl := Read.det hwnew.readback hrQ'
        obtain ⟨u₀, rfl⟩ := Write.cons_inv_activatedResLoan hwo
        obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp ((Read.visibleAlong_append hold _).mp hvQ).2
        simp [Value.visibleChildAt] at hd

/-- **The walk's cover across a step of the live cascade** (round m437A, (d)): every step is a
    rewrite of one node inside a folded value's field or an activated node's content
    (`Env.WalkCov_m437A.foldRewrite`, `….actRewrite`); a subject strictly above the written
    position is excluded by (CF) (NORM at depth, ActNORM, ActLOWER, P-DEMOTE since round m437A's (a),
    NRAISE, SYNC-A) or by the holder chain (ActDEMOTE), or sees a BC-lowering write (LOWER: `dead ↦
    ∅` is BC-symmetric, `BC.LftComp.of_deadToEmpty_rev_m437A`; ActHIDE:
    `Value.toBC_hidden_subtype_visible`). -/
theorem Env.ExitCascadeStep.cov_m437A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω Ω' : Env} (hst : Env.ExitCascadeStep D Δ Γ Ω Ω')
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors)
    (h : Env.WalkCov_m437A D Δ Γ E Ω) : Env.WalkCov_m437A D Δ Γ E Ω' := by
  obtain ⟨i, hL | hN | hA | hAL | hDm | hNR | hAD | hAH | hSA | hNU | hAM | hAU | hAR | hAB⟩ := hst
  rotate_right 1
  · rcases hAB with hAB | hAB
    rotate_right 1
    · /- round m552A: ActLOWER-BA (ActLOWER-B's node, SYNC-A's container; (CF) at the write) -/
      obtain ⟨x, root, out, Q, u, c, c', τ_s, S, a, β, τ_p, τ_f, τ'_p, τ'_f, c₁, hget, -, hrK, hwK,
        hs, hc, -, -, hrc, hwP, -, -, -, -, -, -, -, hcf, rfl⟩ := hAB
      exact h.actRewrite hget hrK hwK hs hc hrc hwP Value.covRw_arbStored_m512A
        (Env.CrossNonSubj_m230I.covHF_m437A (fun _ => hcf) hget) hhid hanc
    /- round m512A: ActLOWER-B ((CF) at the write) -/
    obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, β, τ_p, τ_f, τ'_p, τ'_f,
        c, f', hget, -, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, hcf, rfl⟩ := hAB
    exact h.foldRewrite hget hrK hwK hk hrc hwP Value.covRw_arbStored_m512A
      (Env.CrossNonSubj_m230I.covHF_m437A (fun _ => hcf) hget) hhid hanc
  rotate_right 1
  · /- round m483A: ActNRAISE (NRAISE's node, SYNC-A's container; (CF) at the write) -/
    obtain ⟨x, root, out, Q, u, c, c', τ_s, S, T, n, αs, αs', θ, τs, τs', vs, ηs, φ, T_d, hget, -,
      hrK, hwK, hs, hc, -, -, hrc, hwP, -, -, -, -, -, -, hcf, rfl⟩ := hAR
    exact h.actRewrite hget hrK hwK hs hc hrc hwP Value.covRw_foldHeader_m437A
      (Env.CrossNonSubj_m230I.covHF_m437A (fun _ => hcf) hget) hhid hanc
  rotate_right 2
  · obtain ⟨x, root, out, Q, u, c, τ_s, ℓ, ρ, hget, -, hvQ, hrK, hwK, -, -,
      ⟨a, τ_p₁, τ_c₁, β, τ_f, rfl, -⟩, hin, hrAll, hwAll, hcf, rfl⟩ := hAM.pos_m475B
    refine h.rewriteNonextArl_m475B hget hrAll hwAll
      (fun P ℓ' α₀ α τ_p_0 τ_p w _ _ harl U hU => Value.arlFml_not_mat_m475B hvQ hrK hwK hin harl hU)
      (fun _ _ _ _ _ _ he => by cases he) (fun hv => ?_) hcf (fun a => by rw [hhid])
      (fun p => by rw [hanc])
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hv hrK)
    simp [Value.visibleChildAt] at hd
  rotate_right 1
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, h₁, τs₁, vs₁, φ₁,
      T_d₁, f', hget, -, hrK, hwK, -, hP, hrc, hwP, -, -, -, -, -, hcf, rfl⟩ := hNU
    exact h.foldUnfold_m468A hk hget hrK hwK hP hrc hwP hcf hhid hanc
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, S, T, n, hd, τs, vs, φ, T_d, hget, -, hrK, hwK, hs,
      hc, -, hS, hrc, hwP, -, -, -, hnf, -, hcf, rfl⟩ := hAU
    exact h.actUnfold_m477A hget hrK hwK hs hc hS hrc hwP (Value.notArlFml_of_noFml_m477A hc hnf)
      hcf hhid hanc
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
      vs₁, ηs₁, φ₁, T_d₁, hlen₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, hT₁, hcomp, -, -, -, -,
      rfl⟩ := hL
    refine h.foldRewrite hget hrK hwK hk hrc hwP Value.covRw_foldHeader_m437A ?_ hhid hanc
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Α
    exact BC.SubtypeM.adtOld Value.toBC_folded_m437A Value.toBC_folded_m437A hT₁ hlen₁.symm
      (fun j hj => BC.LftComp.of_deadToEmpty_rev_m437A _ (hcomp j (hlen₁ ▸ hj)))
      rfl fun _ _ => BC.SubtypeMV.refl_self
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
      f', act, hget, -, hrK, hwK, -, -, -, hrc, hwP, -, -, -, ⟨-, hcf⟩, rfl⟩ := hN
    exact h.foldRewrite hget hrK hwK hk hrc hwP Value.covRw_mbView_m437A
      (Env.CrossNonSubj_m230I.covHF_m437A hcf hget) hhid hanc
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, hget, -, hrK, hwK, hs,
      hc, -, -, hrc, hwP, -, -, -, ⟨-, hcf⟩, rfl⟩ := hA
    exact h.actRewrite hget hrK hwK hs hc hrc hwP Value.covRw_mbView_m437A
      (Env.CrossNonSubj_m230I.covHF_m437A hcf hget) hhid hanc
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, τ_p, τ_c, β, τ_f, τ'_f,
      c, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -, ⟨-, -, hcf⟩, rfl⟩ := hAL
    exact h.foldRewrite hget hrK hwK hk hrc hwP Value.covRw_arlFuture_m437A
      (Env.CrossNonSubj_m230I.covHF_m437A hcf hget) hhid hanc
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, β₀, α, β, τ_p, v_c,
      vis, τ_f, τs_f, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, hcf, rfl⟩ := hDm
    exact h.foldRewrite hget hrK hwK hk hrc hwP Value.covRw_dres_m437A
      (Env.CrossNonSubj_m230I.covHF_m437A hcf hget) hhid hanc
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
      τs'₁, vs₁, ηs₁, φ₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -, hcf,
      rfl⟩ := hNR
    exact h.foldRewrite hget hrK hwK hk hrc hwP Value.covRw_foldHeader_m437A
      (Env.CrossNonSubj_m230I.covHF_m437A (fun _ => hcf) hget) hhid hanc
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hget, -,
      hrK, hwK, hs, hc, -, hch, hrc, hwP, -, -, -, -, -, rfl⟩ := hAD
    refine h.actRewrite hget hrK hwK hs hc hrc hwP Value.covRw_dres_m437A ?_ hhid hanc
    intro _ _ _ _ _ _ _ _ hW hm hvs
    exact (Value.actDemote_noSubj_m437A hrK hs hc hch hW hm hvs).elim
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, S, ℓ, γ, w, hget, -, hrK, hwK, hs, hc, -, -, hrc, hwP,
      -, -, -, rfl⟩ := hAH
    refine h.actRewrite hget hrK hwK hs hc hrc hwP Value.covRw_shrHide_m437A ?_ hhid hanc
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Α
    exact Value.toBC_hidden_subtype_visible
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, S, a, τ_p, τ_c, β, τ_f, τ'_f, c₁, hget, -, hrK, hwK,
      hs, hc, -, -, hrc, hwP, -, -, -, -, -, -, -, hcf, rfl⟩ := hSA
    exact h.actRewrite hget hrK hwK hs hc hrc hwP Value.covRw_arlFuture_m437A
      (Env.CrossNonSubj_m230I.covHF_m437A (fun _ => hcf) hget) hhid hanc

/-- **The walk's cover along the live cascade** (with the FKS-free part of `sim_inv` and the pin
    premises its steps' facts read, `Env.ExitCascadeStep.facts`). -/
theorem Env.exitCascade_cov_m437A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω Ω₁ : Env}
    (hch : Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁)
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (h : Env.WalkCov_m437A D Δ Γ E Ω) : Env.WalkCov_m437A D Δ Γ E Ω₁ := by
  have key : Env.WalkCov_m437A D Δ Γ E Ω₁ ∧ Env.SimInvariantCore D Δ Γ Ω₁ ∧
      Env.EndPinPremises D Δ Γ Ω₁ := by
    induction hch with
    | refl => exact ⟨h, hinv, hpre⟩
    | tail _ hs ih =>
        obtain ⟨hcov, hcore, hpre'⟩ := ih
        obtain ⟨-, hcore', hpre'', -, -, hhid, hanc, -⟩ := Env.ExitCascadeStep.facts hcore hpre' hs
        exact ⟨hs.cov_m437A hhid hanc hcov, hcore', hpre''⟩
  exact key.1

/-! ### The terminal steps of a live step and the pins -/

/-- A pinned borrow (the pins). -/
theorem Value.covRw_pinned_m437A {old : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {β : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {v_c : Value} :
    Value.CovRw_m437A old (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c) :=
  Value.covRw_block_m437A
    (fun e => by cases e with | var | deref | loan | cycle | bot | ifThenElse | field _ => rfl)
    (fun _ => by simp [Value.PinBlocks]) (fun _ _ _ _ _ _ he => by cases he)
    (fun _ _ _ _ _ _ he => by cases he)
    (fun e => by cases e with
      | var | deref | loan | cycle | bot | ifThenElse | field _ => simp [Value.LoanSpineAlong])

/-- **No subject sees a write inside a container from strictly above** when no mutable borrow is
    crossed inside the container: above the container, it converts none of the children the path
    enters. -/
theorem Value.container_noSubj_m437A {root K c : Value} {Q P : PathElems} {e : PathElem}
    (hrK : Read root Q K) (hKv : K.visibleChildAt e = none) (hKc : K.childAt e = some c)
    (hKmb : ∀ ℓ α₀ α τ_p_0 τ_p w, K ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hno : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), P = P₁ ++ .deref :: P₂ →
      ¬ Read c P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    {P' S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hW : Q ++ e :: P = P' ++ .deref :: S)
    (hm : Read root P' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hvs : w.VisibleAlong S) : False := by
  rcases List.append_eq_append_iff.mp hW with ⟨a', rfl, hrest⟩ | ⟨c', rfl, hrest⟩
  · cases a' with
    | nil =>
        simp only [List.append_nil] at hm
        exact hKmb _ _ _ _ _ _ (Read.det hrK hm)
    | cons e₁ a'' =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj hrest
        obtain ⟨u', hu', hrm⟩ := hm.split
        obtain rfl := Read.det hu' hrK
        exact hno a'' S ℓ α₀ α τ_p_0 τ_p w rfl (hrm.after_child hKc)
  · cases c' with
    | nil =>
        simp only [List.append_nil] at hrK
        exact hKmb _ _ _ _ _ _ (Read.det hrK hm)
    | cons e₁ c'' =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj hrest
        obtain ⟨m, hm₁, hmu⟩ := hrK.split
        obtain rfl := Read.det hm₁ hm
        have hwu : Read w c'' K := hmu.after_child rfl
        obtain ⟨-, hvu⟩ := (Read.visibleAlong_append hwu (e :: P)).mp hvs
        obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hvu
        rw [hKv] at hd
        cases hd

/-- **The cover across the zero-crossing field arm of the terminal WRAP**: no mutable borrow is
    crossed in the field (`Value.container_noSubj_m437A`). -/
theorem Env.ExitWrapStepField.cov_m437A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω Ω' : Env} (hF : Env.ExitWrapStepField D Δ Γ Ω Ω')
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors)
    (h : Env.WalkCov_m437A D Δ Γ E Ω) : Env.WalkCov_m437A D Δ Γ E Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hget, -,
    hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -, -, hnc, rfl⟩ := hF
  refine h.foldRewrite hget hrK hwK hk hrc hwP Value.covRw_bot_m437A ?_ hhid hanc
  intro _ _ _ _ _ _ _ _ hW hm hvs _ _ _ _
  exact (Value.container_noSubj_m437A hrK (by simp [Value.visibleChildAt])
    (by simp [Value.childAt, hk]) (fun _ _ _ _ _ _ he => by cases he)
    (fun P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hP => hnc P₁ P₂ ℓ α₀ α τ_p_0 τ_p w hP) hW hm hvs).elim

/-- **The cover across the current-frame crossing field arm of the terminal WRAP** ((CF)). -/
theorem Env.ExitWrapStepFieldC_m230I.cov_m437A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω Ω' : Env} (hC : Env.ExitWrapStepFieldC_m230I D Δ Γ Ω Ω')
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors)
    (h : Env.WalkCov_m437A D Δ Γ E Ω) : Env.WalkCov_m437A D Δ Γ E Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, f', hget, -, -,
    hrK, hwK, -, ⟨-, hrc, hwP, -⟩, -, -, hcf, rfl⟩ := hC
  exact h.foldRewrite hget hrK hwK hk hrc hwP Value.covRw_bot_m437A
    (Env.CrossNonSubj_m230I.covHF_m437A (fun _ => hcf) hget) hhid hanc

/-- **The cover across WRAP-V's field arm** ((CF) in the current frame). -/
theorem Env.ExitWrapVStepFld_m350B.cov_m437A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω Ω' : Env} (hFld : Env.ExitWrapVStepFld_m350B D Δ Γ Ω Ω')
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors)
    (h : Env.WalkCov_m437A D Δ Γ E Ω) : Env.WalkCov_m437A D Δ Γ E Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, hd, τs, vs, ηs, ζ, φ, k, f, P, N, f', ρ, τ_N, hget, -, hrK,
    -, -, -, -, -, hrAll, hwAll, -, -, hfr, rfl⟩ := hFld.write
  refine h.rewrite hget hrAll hwAll Value.covRw_vml_m437A
    (fun hv => absurd hv (Value.notVisible_fold_m437A hrK _ _)) ?_ (fun a => by rw [hhid])
    (fun p => by rw [hanc])
  rcases hfr with ⟨-, hcf⟩ | ⟨hout, -⟩
  · exact Env.CrossNonSubj_m230I.covHF_m437A (fun _ => hcf) hget
  · intro _ _ _ _ _ _ _ _ _ _ _ hlt
    exact absurd hlt (Nat.not_lt.mpr hout)

/-- (round m453B) **The walk's cover across a one-node rewrite no subject path extends**: when no
    pin path of the target to a live mutable borrow extends the written position (the new node and
    what a pin path reaches below it are no live mutable borrow), every subject of the target is a
    subject of the source at the same path (`Write.read_back_nonext`), not crossed by the write
    ((CF), `Env.CrossNonSubj_m230I.noSubj_m437A`), with its cover: F_M unchanged, G_vis's visible
    node keeping its BC view (the written position is invisible, `Write.toBC_invisible_m437A`). -/
theorem Env.WalkCov_m437A.rewriteNonext_m453B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω : Env} {i : Nat} {x₀ : String} {root out old nt : Value}
    {W : PathElems} (h : Env.WalkCov_m437A D Δ Γ E Ω)
    (hget : Ω.bindings[i]? = some (.named x₀, root))
    (hr : Read root W old) (hw : Write root W nt out)
    (hnext : ∀ (P : PathElems) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      out.PinAlong P → Read out P (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) → ∀ U, P ≠ W ++ U)
    (hnmb : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hnvW : ¬ root.VisibleAlong W) (hcf : Env.CrossNonSubj_m230I Γ Ω ⟨i, W⟩)
    (hhid : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hanc : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.WalkCov_m437A D Δ Γ E (Ω.update i out) := by
  intro π x root' ℓ α₀ α τ_p_0 τ_p w' hs
  obtain ⟨hcur, hnE, hget', hrr, hpa, hal, hα₀, hα₀p, hα, hαp, hnv, harl⟩ := hs
  have hP : Env.prot Γ (Ω.update i out) = Env.prot Γ Ω := Env.prot_congr_perm rfl hanc
  have hch : Env.chain (Ω.update i out) α₀ = Env.chain Ω α₀ :=
    Env.chain_congr_perm hhid hanc α₀
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω := Env.hctx_congr hhid hanc
  rw [hK]
  rw [hP] at hα₀p hαp
  rw [hhid α₀] at hα₀
  rw [hhid α] at hα
  rw [hch] at hal
  have hcur' : ¬ Ω.OutsideCurFrame π := by
    unfold Env.OutsideCurFrame at hcur ⊢
    rwa [Env.curFrame_bindings_length_update] at hcur
  rw [Env.bindings_update Ω i out hget] at hget'
  by_cases hπi : π.pos = i
  · rw [hπi, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hget'
    simp only [Option.some.injEq, Prod.mk.injEq, BC.Binder.named.injEq] at hget'
    obtain ⟨rfl, rfl⟩ := hget'
    have hS : ∀ U, π.projs ≠ W ++ U := hnext _ ℓ α₀ α τ_p_0 τ_p w' hpa hrr
    have harl₀ : root.ArlFml_m456A π.projs := Value.arlFml_back_nonext_m456A hw hr hS hpa harl
    obtain ⟨m, hm₀, hrel⟩ := Write.read_back_nonext hw hr hS hrr
    obtain ⟨w, rfl, hwrel⟩ := Value.WrapRel.mutBorrow_back (nt := nt) (v_a := old)
      (hrel.imp_right fun ⟨T, _, hwT, hrT⟩ => ⟨T, hwT, hrT⟩) hnmb rfl
    have hget₀ : Ω.bindings[π.pos]? = some (.named x₀, root) := hπi ▸ hget
    have hpa₀ : root.PinAlong π.projs := hw.pinAlong_back hpa hS
    have hal₀ : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π.projs := by
      intro P₁ e P₂ y hP₁ hy hb
      have hQ₁ : ∀ U, P₁ ≠ W ++ U := fun U hU => hS (U ++ e :: P₂) (by rw [hP₁, hU]; simp)
      obtain ⟨y', hy', hrel'⟩ := Write.read_fwd_nonext hw hr hQ₁ hy
      refine hal P₁ e P₂ y' hP₁ hy' ?_
      rcases hrel' with rfl | ⟨T, hWT, hwT, -⟩
      · exact hb
      · cases T with
        | nil => exact (hQ₁ [] (by simp [hWT])).elim
        | cons e₁ T => exact ((Write.head_cons hwT).1 _).mpr hb
    have hnv₀ : ¬ root.VisibleAlong π.projs := fun hv => hnv ((hw.visibleAlong_nonext hS).mpr hv)
    have hlt : i < Ω.curFrame.bindings.length := hπi ▸ Nat.lt_of_not_le hcur'
    have hcov := h π x₀ root ℓ α₀ α τ_p_0 τ_p w
      ⟨hcur', hnE, hget₀, hm₀, hpa₀, hal₀, hα₀, hα₀p, hα, hαp, hnv₀, harl₀⟩
    have hww : w' = w := by
      rcases hrel with he | ⟨T, hWT, hwT, -⟩
      · simp only [Value.mutBorrow.injEq] at he
        exact he.2.2.2.2.2
      · cases T with
        | nil => exact (hS [] (by simp [hWT])).elim
        | cons e₁ T =>
            obtain ⟨w₀, -, -, rfl⟩ := Write.cons_inv_mutBorrow hwT
            exact (Env.CrossNonSubj_m230I.noSubj_m437A hcf hget hWT hm₀ hα₀ hα₀p hal₀).elim
    subst hww
    rcases hcov with hf | ⟨Q₀, R₀, n, hPQ, hvis, hrn, hdg⟩
    · exact .inl hf
    · have hQ₀ : ∀ U, Q₀ ≠ W ++ U := fun U hU => hS (U ++ R₀) (by rw [hPQ, hU]; simp)
      obtain ⟨n', hrn', hreln⟩ := Write.read_fwd_nonext hw hr hQ₀ hrn
      have hnn : n'.toBC = n.toBC := by
        rcases hreln with rfl | ⟨T, hWT, hwT, -⟩
        · rfl
        · by_cases hvs : n.VisibleAlong T
          · exact absurd (by rw [hWT]; exact (Read.visibleAlong_append hrn T).mpr ⟨hvis, hvs⟩)
              hnvW
          · exact Write.toBC_invisible_m437A hwT hvs
      exact .inr ⟨Q₀, R₀, n', hPQ, (hw.visibleAlong_nonext hQ₀).mpr hvis, hrn', hnn ▸ hdg⟩
  · rw [List.getElem?_set_ne (Ne.symm hπi)] at hget'
    exact h π x root' ℓ α₀ α τ_p_0 τ_p w'
      ⟨hcur', hnE, hget', hrr, hpa, hal, hα₀, hα₀p, hα, hαp, hnv, harl⟩

/-- (round m453B) **The cover across SLR-DEMOTE** ((CF) at the write position; a pin path entering
    the written node stops at the settled loan, `Value.slr_pin_m453B`). -/
theorem Env.ExitWrapVStepSlr_m453B.cov_m437A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω Ω' : Env} (hst : Env.ExitWrapVStepSlr_m453B D Δ Γ Ω Ω')
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors)
    (h : Env.WalkCov_m437A D Δ Γ E Ω) : Env.WalkCov_m437A D Δ Γ E Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, hd, τs, vs, ηs, ζ, φ, k, P, ℓn, ℓ, a₀, b₀, a, b, γ, τ_p, τ_f,
    τs_f, v_c, v'_c, vis, hget, -, -, hrK, -, hrAll, hwAll, -, -, hcf, rfl⟩ := hst.write
  refine h.rewriteNonext_m453B hget hrAll hwAll ?_ (fun _ _ _ _ _ _ he => by cases he)
    (Value.notVisible_fold_m437A hrK _ _) hcf (fun a => by rw [hhid]) (fun p => by rw [hanc])
  intro P' ℓ' α₀ α τ_p_0 τ_p' w hpa hrr U hU
  subst hU
  obtain ⟨m, hm, hmU⟩ := Read.split hrr
  obtain rfl := Read.det hm hwAll.readback
  cases U with
  | nil => cases Read.det hmU (.base rfl rfl)
  | cons e U =>
      exact Value.slr_pin_m453B e U (hpa.append_left hwAll.readback) _ hmU ℓ' α₀ α τ_p_0 τ_p' w rfl

/-- (round m512A) **The cover across SLR-DEMOTE, either container** (`Env.SlrWriteG_m512A`: (CF) at
    the write position; a pin path entering the written node stops at the settled loan,
    `Value.slr_pin_m453B`). -/
theorem Env.SlrWriteG_m512A.cov_m437A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω Ω' : Env} (hst : Env.SlrWriteG_m512A Γ Ω Ω')
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors)
    (h : Env.WalkCov_m437A D Δ Γ E Ω) : Env.WalkCov_m437A D Δ Γ E Ω' := by
  obtain ⟨i, x, root, out, W, ℓn, ℓ, a₀, b₀, a, b, γ, τ_p, τ_f, τs_f, v_c, v'_c, vis, hget, -,
    hrAll, hwAll, -, -, hcf, -, -, -, hnvW, rfl⟩ := hst
  refine h.rewriteNonext_m453B hget hrAll hwAll ?_ (fun _ _ _ _ _ _ he => by cases he)
    hnvW hcf (fun a => by rw [hhid]) (fun p => by rw [hanc])
  intro P' ℓ' α₀ α τ_p_0 τ_p' w hpa hrr U hU
  subst hU
  obtain ⟨m, hm, hmU⟩ := Read.split hrr
  obtain rfl := Read.det hm hwAll.readback
  cases U with
  | nil => cases Read.det hmU (.base rfl rfl)
  | cons e U =>
      exact Value.slr_pin_m453B e U (hpa.append_left hwAll.readback) _ hmU ℓ' α₀ α τ_p_0 τ_p' w rfl

/-- (round m561A) **The cover across SLR-W** (`Env.SlrWriteW_m561A`: (CF) at the write position; a
    pin path entering the written leaf stops at a wrap or the settled loan, `Value.slrW_pin_m561A`). -/
theorem Env.SlrWriteW_m561A.cov_m437A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω Ω' : Env} (hst : Env.SlrWriteW_m561A D Δ Γ Ω Ω')
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors)
    (h : Env.WalkCov_m437A D Δ Γ E Ω) : Env.WalkCov_m437A D Δ Γ E Ω' := by
  obtain ⟨i, x, root, out, W, L, ℓ, a₀, b₀, a, b, τ_p, τ_f, τs_f, v_c, v'_c, vis, hget, -,
    hrAll, hwAll, -, -, -, hcf, -, -, -, hnvW, rfl⟩ := hst
  refine h.rewriteNonext_m453B hget hrAll hwAll ?_ (Value.slrW_ne_mutBorrow_m561A (L := L))
    hnvW hcf (fun a => by rw [hhid]) (fun p => by rw [hanc])
  intro P' ℓ' α₀ α τ_p_0 τ_p' w hpa hrr U hU
  subst hU
  obtain ⟨m, hm, hmU⟩ := Read.split hrr
  obtain rfl := Read.det hm hwAll.readback
  cases U with
  | nil =>
      exact Value.slrW_ne_mutBorrow_m561A (L := L) ℓ' α₀ (some α) τ_p_0 τ_p' w
        (Read.det (.base rfl rfl) hmU)
  | cons e U =>
      exact Value.slrW_pin_m561A L e U (hpa.append_left hwAll.readback) _ hmU ℓ' α₀ α τ_p_0 τ_p'
        w rfl

/-- **The cover across W-DR's field arm** ((CF) in the current frame). -/
theorem Env.ExitWrapDRStepField.cov_m437A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω Ω' : Env} (hF : Env.ExitWrapDRStepField D Δ Γ Ω Ω')
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors)
    (h : Env.WalkCov_m437A D Δ Γ E Ω) : Env.WalkCov_m437A D Δ Γ E Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, f', M, d, hget, -, hrK, hwK,
    -, -, hrM, hdw, hwP, -, -, -, -, -, -, hcf, rfl⟩ := hF
  exact h.foldRewrite hget hrK hwK hk hrM hwP (Value.covRw_deadWrap_m437A hdw)
    (Env.CrossNonSubj_m230I.covHF_m437A hcf hget) hhid hanc

/-- **The cover is pin-stable** (the pins of policy P and the live step's PIN): the pinned borrow
    keeps the BC view and blocks pinning. -/
theorem Env.WalkCov_m437A.pinStable (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (E : String → Prop) : Env.PinStable Γ (Env.WalkCov_m437A D Δ Γ E) := by
  intro Ω Ω' π x root ℓ α₀ τ_p_0 τ_p v_c _ hget hm _ hw h
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := .base hl hm
  have hhid : Ω'.hidden = Ω.hidden := EnvWrite.hidden_eq hw hr (by simp only [Value.hidden])
  have hAn : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors :=
    hw.anchors_iff_of_folds hr (by simp [Value.folds])
  obtain ⟨hl', hwr, hΩ⟩ := hw
  rename_i root₀ out
  obtain rfl : root₀ = root := Option.some.inj (hl'.symm.trans hl)
  subst hΩ
  have heq : (Value.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c).toBC =
      (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c).toBC := by
    simp only [Value.toBC]
  refine h.rewrite hget hm hwr Value.covRw_pinned_m437A (fun _ => heq) ?_
    (fun a => by rw [hhid]) hAn
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Α
  rw [heq]
  exact .reflOld rfl

/-! ### Witnessed terminal steps (round m437A; round m441A: the walk's terminal outcomes) -/

/-- **The cover across a witnessed step** (`Env.WalkCov_m437A.rewrite`). -/
theorem Env.WalkCov_m437A.ofWit {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω Ω' : Env} (h : Env.WalkCov_m437A D Δ Γ E Ω)
    (hw : Env.CovWit_m437A Γ Ω Ω') (hhid : Ω'.hidden = Ω.hidden)
    (hanc : Ω'.anchors = Ω.anchors) : Env.WalkCov_m437A D Δ Γ E Ω' := by
  obtain ⟨i, x, root, out, old, nt, W, hget, hr, hwr, rfl, hc, hnv, hcf⟩ := hw
  exact h.rewrite hget hr hwr hc (fun hv => absurd hv hnv)
    (Env.CrossNonSubj_m230I.covHF_m437A hcf hget) (fun a => by rw [hhid]) (fun p => by rw [hanc])

/-- Proof-only (round m437A): **the walk's terminal WRAP, its activated arm witnessed**. -/
def Env.ExitWrapStepW_m437A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) :
    Prop :=
  (Env.ExitWrapStepAct D Δ Γ Ω Ω' ∧ Env.CovWit_m437A Γ Ω Ω') ∨
    Env.ExitWrapStepField D Δ Γ Ω Ω' ∨ Env.ExitWrapStepFieldC_m230I D Δ Γ Ω Ω'

theorem Env.ExitWrapStepW_m437A.toStep {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ExitWrapStepW_m437A D Δ Γ Ω Ω') : Env.ExitWrapStep D Δ Γ Ω Ω' :=
  h.imp (fun h => h.1) id

/-- (round m441A) **A WRAP with a witness is witnessed**, whichever arm it is. -/
theorem Env.ExitWrapStepW_m437A.of_wit {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ExitWrapStep D Δ Γ Ω Ω') (hw : Env.CovWit_m437A Γ Ω Ω') :
    Env.ExitWrapStepW_m437A D Δ Γ Ω Ω' :=
  h.imp (fun h => ⟨h, hw⟩) id

/-- **The cover across the walk's terminal WRAP** (no residue). -/
theorem Env.ExitWrapStepW_m437A.cov_m437A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω Ω' : Env} (hst : Env.ExitWrapStepW_m437A D Δ Γ Ω Ω')
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors)
    (h : Env.WalkCov_m437A D Δ Γ E Ω) : Env.WalkCov_m437A D Δ Γ E Ω' := by
  rcases hst with ⟨-, hw⟩ | hF | hC
  · exact h.ofWit hw hhid hanc
  · exact hF.cov_m437A hhid hanc h
  · exact hC.cov_m437A hhid hanc h

/-- Proof-only (round m437A): **the walk's WRAP-V, its activated arm witnessed**. -/
def Env.ExitWrapVStepW_m437A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) :
    Prop :=
  (Env.ExitWrapVStepAct D Δ Γ Ω Ω' ∧ Env.CovWit_m437A Γ Ω Ω') ∨
    Env.ExitWrapVStepFld_m350B D Δ Γ Ω Ω' ∨ Env.ExitWrapVStepSlrG_m512A D Δ Γ Ω Ω'

/-- Round m453B: the witnessed WRAP-V is a WRAP-V or an SLR-DEMOTE (its third arm, the sibling of
    the field arm, `Env.ExitWrapVStepSlr_m453B`; round m512A: or SLR-DEMOTE in activated content,
    `Env.ExitWrapVStepSlrA_m512A`, the arm being `Env.ExitWrapVStepSlrG_m512A`). -/
theorem Env.ExitWrapVStepW_m437A.toStep {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ExitWrapVStepW_m437A D Δ Γ Ω Ω') :
    Env.ExitWrapVStep D Δ Γ Ω Ω' ∨ Env.ExitWrapVStepSlrG_m512A D Δ Γ Ω Ω' := by
  rcases h with ⟨h, -⟩ | h | h
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · exact .inr h

/-- (round m441A) **A WRAP-V with a witness is witnessed**, whichever arm it is. -/
theorem Env.ExitWrapVStepW_m437A.of_wit {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ExitWrapVStep D Δ Γ Ω Ω') (hw : Env.CovWit_m437A Γ Ω Ω') :
    Env.ExitWrapVStepW_m437A D Δ Γ Ω Ω' := by
  rcases h with h | h
  · exact .inl ⟨h, hw⟩
  · exact .inr (.inl h)

/-- **The cover across the walk's WRAP-V** (no residue). -/
theorem Env.ExitWrapVStepW_m437A.cov_m437A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω Ω' : Env} (hst : Env.ExitWrapVStepW_m437A D Δ Γ Ω Ω')
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors)
    (h : Env.WalkCov_m437A D Δ Γ E Ω) : Env.WalkCov_m437A D Δ Γ E Ω' := by
  rcases hst with ⟨-, hw⟩ | hFld | hSlr
  · exact h.ofWit hw hhid hanc
  · exact hFld.cov_m437A hhid hanc h
  · rcases hSlr.writeG_m512A with hG | hW
    · exact hG.cov_m437A hhid hanc h
    · exact hW.cov_m437A hhid hanc h

/-- Proof-only (round m437A): **the walk's gated W-DR, its activated arm witnessed**. -/
def Env.ExitWrapDRStepGW_m437A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) :
    Prop :=
  Env.ExitWrapDRStepG D Δ Γ Ω Ω' ∧
    (Env.ExitWrapDRStepField D Δ Γ Ω Ω' ∨ Env.CovWit_m437A Γ Ω Ω')

/-- **The cover across the walk's W-DR** (no residue). -/
theorem Env.ExitWrapDRStepGW_m437A.cov_m437A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω Ω' : Env} (hst : Env.ExitWrapDRStepGW_m437A D Δ Γ Ω Ω')
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors)
    (h : Env.WalkCov_m437A D Δ Γ E Ω) : Env.WalkCov_m437A D Δ Γ E Ω' := by
  rcases hst.2 with hF | hw
  · exact hF.cov_m437A hhid hanc h
  · exact h.ofWit hw hhid hanc

/-- A gated W-DR step whose field arm is not taken is witnessed by its activated arm's write. -/
theorem Env.ExitWrapDRStepGW_m437A.ofAct {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hst : Env.ExitWrapDRStepG D Δ Γ Ω Ω') (hw : Env.CovWit_m437A Γ Ω Ω') :
    Env.ExitWrapDRStepGW_m437A D Δ Γ Ω Ω' :=
  ⟨hst, .inr hw⟩

/-! ### (e) The dispatcher's use of the cover -/

/-- **The cover refutes the R-NF bad-header residue** (the two last hypotheses of the former row
    `Env.ActOtherOpen.rnfBad`): F_M is a forgettable node at the violator's own position; G_vis's
    visible prefix is a prefix of the activated node's position `Q`, which is not visible. -/
theorem Env.CovAt_m437A.rnf_m437A {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {root : Value} {P Q P' : PathElems} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (h : Env.CovAt_m437A D Δ G root P α τ_p w) (hπ : P = Q ++ .loan :: P')
    (hnvis : ¬ root.VisibleAlong Q) (hrr : Read root P (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w)) :
    (∃ (Q₀ R₀ : PathElems) (n : Value) (Α₀ : BC.LftSet) (ins : Bool),
      P = Q₀ ++ R₀ ∧ Read root Q₀ n ∧ BC.Forgettable D Δ.toBC G Α₀ ins n.toBC) ∨
    ∃ (Q₀ Q₁ : PathElems) (n : Value), Q = Q₀ ++ Q₁ ∧ Read root Q₀ n ∧
      BC.Ty.DeadGood_m256A D Δ.toBC G n.toBC := by
  rcases h with ⟨Α, ins, hf⟩ | ⟨Q₀, R₀, n, hP, hvis, hrn, hdg⟩
  · exact .inl ⟨P, [], _, Α, ins, by simp, hrr, by simpa [Value.toBC, BC.LftVar.ofOpt] using hf⟩
  · rw [hπ] at hP
    rcases List.append_eq_append_iff.mp hP with ⟨a', hQ₀, -⟩ | ⟨c', hQ, -⟩
    · rw [hQ₀] at hvis
      exact absurd (Value.VisibleAlong.prefix hvis) hnvis
    · exact .inr ⟨Q₀, c', n, hQ, hrn, hdg⟩

/-! ### (c) Normalization of a forgettable node on the path to the robust cover -/

/-- **(c), the provable part of the push-down** (round m437A): a forgettable node `n` on a
    subject's path gives the cover when it is at a VISIBLE prefix (it is dead-good,
    `BC.Forgettable.deadGood_m256A`: G_vis) or when the rest of the path is a step chain of
    `Forgettable`'s recursion down to `M` (`BC.Ty.ForgetAt`; `M` is forgettable at every index,
    `BC.Forgettable.descend`: F_M). What is left of m400I's covers is
    a forgettable node strictly above a nested opaque node (an activated reserved node or a folded
    value that is not the first opaque node of the path): the push-down through it. -/
theorem Env.covAt_of_forgNode_m437A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwfL : Env.WellFormedAndLive D Δ Γ Ω) {p : Nat} {x : String} {root : Value}
    (hget : Ω.bindings[p]? = some (.named x, root)) {P : PathElems} (hpa : root.PinAlong P)
    {α : Lifetime} {τ_p : BC.Ty} {w : Value} {Q₀ R₀ : PathElems} {n : Value}
    (hP : P = Q₀ ++ R₀) (hrn : Read root Q₀ n) {Α : BC.LftSet} {ins : Bool}
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α ins n.toBC)
    (h : root.VisibleAlong Q₀ ∨ BC.Ty.ForgetAt n.toBC (.mutBorrow (some α) τ_p w.toBC)) :
    Env.CovAt_m437A D Δ (Env.hctx Γ Ω) root P α τ_p w := by
  have hD : D.WellFormed := hwfL.declsWf
  have hwfR := hwfL.bindingsWf _ (List.mem_of_getElem? hget)
  have hpa₀ : root.PinAlong Q₀ := by
    rw [hP] at hpa
    exact Value.PinAlong.prefix hpa
  have hwn := Value.WellFormed.read_at_spine hrn hwfR (Value.PinAlong.foldedSpine Q₀ hpa₀)
  have hwnB : n.toBC.WellFormed D Δ.toBC := (hwn.weak hD).toBCWF
  rcases h with hvis | hfa
  · exact .inr ⟨Q₀, R₀, n, hP, hvis, hrn, BC.Forgettable.deadGood_m256A hD hwnB hf⟩
  · obtain ⟨Α', ins', hfm⟩ := BC.Forgettable.descend hD hfa hwnB hf
    exact .inl ⟨Α', ins', hfm⟩

end BorrowCheck.LLBCA

end
