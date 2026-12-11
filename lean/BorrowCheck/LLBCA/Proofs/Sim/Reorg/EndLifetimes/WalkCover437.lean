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
(`Env.CovAt_m437A`: a dead-good node at a VISIBLE prefix of `M`'s path —
`Value.VisibleAlong` is "every node strictly above is transparent", so such a node is the first
opaque node of the path or above it), for the walk's subjects (`Env.CovSubj_m437A`: the violator's
facts at a current-frame root not named in `E`), as a state fact (`Env.WalkCov_m437A`), and proves it
kept by a rewrite of one node (`Env.WalkCov_m437A.rewrite`), the shape of every step of the pass:

* the node conditions (`Value.CovRw_m437A`): the new node's pin children are the old one's, its
  visible children along them too, it blocks pinning wherever the old one does, and it is no
  mutable borrow with a view;
* a write at a visible position keeps the node's BC view (the pass keeps every binding's BC view).

Round m628A (P5c-H, R-b of `reports/bc3-wI-m626.md`, m626I's kernel-checked scratch): the cover is
G_vis ONLY (the former disjunct F_M, "`M` itself forgettable", produced only at the walk's start, is
dropped) and the subject class is WIDENED (the former last conjunct `Value.ArlFml_m456A` is dropped:
every current-frame walk violator of a root not named in `E` is a subject). Every carry simplifies —
no class transport, no F_M obligation `hF`, no (CF) at the written position (a crossed subject keeps
its header); ActMAT and the walk's anchors are carried in `Cleanup/WalkCovCarry463.lean`.
-/

namespace BorrowCheck.LLBCA

open BorrowCheck

/-! ### The cover and its subjects -/

/-- Proof-only (round m437A): **a subject of the walk's cover** — the facts of a walk violator
    (`Env.WalkViolator`) that are about the violator itself: a mutable borrow `M` with a hidden
    unprotected view at a pin path of a CURRENT-frame named binding whose name is not in `E`,
    pinnable for its hidden unprotected initial lifetime's chain, not visible. Round m628A (P5c-H,
    `reports/bc3-wI-m626.md`, round R-b): the class is WIDENED — m454A / m456A's last conjunct (the
    reader's shape below an activated reserved loan, `Value.ArlFml_m456A`) is dropped, so every
    current-frame walk violator of a root not named in `E` is a subject. -/
def Env.CovSubj_m437A (Γ : BC.LftCtx) (E : String → Prop) (Ω : Env) (π : Path) (x : String)
    (root : Value) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) : Prop :=
  ¬ Ω.OutsideCurFrame π ∧ ¬ E x ∧ Ω.bindings[π.pos]? = some (.named x, root) ∧
    Read root π.projs (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) ∧ root.PinAlong π.projs ∧
    root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π.projs ∧
    α₀ ∈ Ω.hidden ∧ α₀ ∉ Env.prot Γ Ω ∧ α ∈ Ω.hidden ∧ α ∉ Env.prot Γ Ω ∧
    ¬ root.VisibleAlong π.projs

/-- Proof-only (round m437A): **the cover of a subject** at the path `P` of `root`, in the context
    `G`: a node at a VISIBLE prefix of `P` is dead-good (G_vis). Round m628A (P5c-H): the former
    first disjunct F_M (`M` itself forgettable) is dropped — it was produced only at the walk's
    start, where the trigger cover's start (`ReorgEnd.walkStartTrigAll_m620A`) gives G_vis. -/
def Env.CovAt_m437A (D : BC.DeclCtx) (Δ : TyVarCtx) (G : BC.LftCtx) (root : Value)
    (P : PathElems) : Prop :=
  ∃ (Q₀ R₀ : PathElems) (n : Value), P = Q₀ ++ R₀ ∧ root.VisibleAlong Q₀ ∧ Read root Q₀ n ∧
    BC.Ty.DeadGood_m256A D Δ.toBC G n.toBC

/-- Proof-only (round m437A): **every subject of the walk's cover is covered** (in `Γ^Ω`). -/
def Env.WalkCov_m437A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (E : String → Prop)
    (Ω : Env) : Prop :=
  ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), Env.CovSubj_m437A Γ E Ω π x root ℓ α₀ α τ_p_0 τ_p w →
    Env.CovAt_m437A D Δ (Env.hctx Γ Ω) root π.projs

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

  | @fieldVariants v v_n out υ_f υ' T n τs υs V f projs Pi hv hget hp hout hinner =>
      subst hv hout
      have hi : f < υs.length := (List.getElem?_eq_some_iff.mp hget).1
      cases e' with
      | var | deref | loan | cycle | bot | ifThenElse =>
          simp [Value.pinChildAt, Value.visibleChildAt]
      | field j =>
          rcases eq_or_ne f j with rfl | hij
          · by_cases hn : n < V.length
            · simp [Value.pinChildAt, Value.visibleChildAt, hi, hn]
            · simp [Value.pinChildAt, Value.visibleChildAt, hi, hn]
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

  | @fieldVariants v v_n out υ_f υ' T n τs υs V f projs Pi hv' hget hp hout hinner =>
      subst hv' hout
      injection hp with he
      subst he
      simp only [Value.visibleChildAt, hget] at hv
      split at hv
      · cases hv
      · rename_i hn
        simp only [Value.toBC, List.set_eq_of_length_le (Nat.le_of_not_lt hn)]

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
  | variants T n τs vs V =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          exact ⟨c, hc, h'⟩
      | _ => exact h.elim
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

/-! ### The cover across a one-node rewrite -/

/-- **The cover of a subject across a one-node rewrite** (value level; round m628A: G_vis only,
    m626I's `gvis_rewriteB`): a visible prefix of a pin path of the target stays visible
    (`Value.covRwB_visible_m468A`), and its node keeps its BC view: unchanged, the rewritten node at
    a visible position (`hvW`), or written strictly below — at a position it sees (then the root
    sees it, `hvW`, `Write.toBC_congr`) or not (V2, `Write.toBC_invisible_m437A`). -/
theorem Value.covRwB_covAt_m468A {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {root out old nt : Value} {W P : PathElems}
    (hr : Read root W old) (hw : Write root W nt out) (hc : Value.CovRwB_m468A old nt)
    (hvW : root.VisibleAlong W → nt.toBC = old.toBC) {m' : Value}
    (hm : Read out P m') (hpa : out.PinAlong P)
    (h : Env.CovAt_m437A D Δ G root P) : Env.CovAt_m437A D Δ G out P := by
  obtain ⟨Q₀, R₀, n, hP, hvis, hrn, hdg⟩ := h
  have hmQ := hm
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
  exact ⟨Q₀, R₀, n', hP, hvis', hrn', hnn ▸ hdg⟩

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

/-- (round m468A; round m628A: G_vis only, m626I's `WalkCovG.rewriteB` — no class transport, no
    F_M obligation) **The walk's cover across a one-node rewrite of one binding** keeping the hidden
    lifetimes and the anchor pairs: every subject of the target is one of the source with the same
    head (`Value.covRwB_readBack_m468A`, `…_pinAlong_…`, `…_pinnable_…`, `…_visibleBack_…`), and its
    cover is carried (`Value.covRwB_covAt_m468A`). -/
theorem Env.WalkCov_m437A.rewriteB_m468A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω : Env} {i : Nat} {x₀ : String} {root out old nt : Value}
    {W : PathElems} (h : Env.WalkCov_m437A D Δ Γ E Ω)
    (hget : Ω.bindings[i]? = some (.named x₀, root))
    (hr : Read root W old) (hw : Write root W nt out) (hc : Value.CovRwB_m468A old nt)
    (hvW : root.VisibleAlong W → nt.toBC = old.toBC)
    (hhid : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hanc : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.WalkCov_m437A D Δ Γ E (Ω.update i out) := by
  intro π x root' ℓ α₀ α τ_p_0 τ_p w' hs
  obtain ⟨hcur, hnE, hget', hrr, hpa, hal, hα₀, hα₀p, hα, hαp, hnv⟩ := hs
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
    have hget₀ : Ω.bindings[π.pos]? = some (.named x₀, root) := hπi ▸ hget
    exact Value.covRwB_covAt_m468A hr hw hc hvW hrr hpa (h π x₀ root ℓ α₀ α τ_p_0 τ_p w
      ⟨hcur', hnE, hget₀, hm₀, hpa₀, hal₀, hα₀, hα₀p, hα, hαp, hnv₀⟩)
  · rw [List.getElem?_set_ne (Ne.symm hπi)] at hget'
    exact h π x root' ℓ α₀ α τ_p_0 τ_p w'
      ⟨hcur', hnE, hget', hrr, hpa, hal, hα₀, hα₀p, hα, hαp, hnv⟩

/-- **The walk's cover across a one-node rewrite of one binding** keeping the hidden lifetimes and
    the anchor pairs (`Env.WalkCov_m437A.rewriteB_m468A` at a `Value.CovRw_m437A` node). -/
theorem Env.WalkCov_m437A.rewrite {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω : Env} {i : Nat} {x₀ : String} {root out old nt : Value}
    {W : PathElems} (h : Env.WalkCov_m437A D Δ Γ E Ω)
    (hget : Ω.bindings[i]? = some (.named x₀, root))
    (hr : Read root W old) (hw : Write root W nt out) (hc : Value.CovRw_m437A old nt)
    (hvW : root.VisibleAlong W → nt.toBC = old.toBC)
    (hhid : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hanc : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.WalkCov_m437A D Δ Γ E (Ω.update i out) :=
  h.rewriteB_m468A hget hr hw hc.toB_m468A hvW hhid hanc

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

/-! ### The written positions of the pass's rewrites -/

/-- **The cover across a rewrite inside a folded value's field** (LOWER, NORM at depth, ActLOWER,
    P-DEMOTE, NRAISE, NUNFOLD, ActLOWER-B; round m628A: any `Value.CovRwB_m468A` node, no `hF`). -/
theorem Env.WalkCov_m437A.foldRewrite {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω : Env} {i : Nat} {x₀ : String} {root out : Value} {Q : PathElems}
    {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} {P : PathElems}
    {old nt f' : Value} (hcov : Env.WalkCov_m437A D Δ Γ E Ω)
    (hget : Ω.bindings[i]? = some (.named x₀, root))
    (hrK : Read root Q (.adt T n false h τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false h τs (vs.set k f') ηs ζ φ) out) (hk : k < vs.length)
    (hrc : Read vs[k] P old) (hwP : Write vs[k] P nt f') (hc : Value.CovRwB_m468A old nt)
    (hhid : (Ω.update i out).hidden = Ω.hidden) (hanc : (Ω.update i out).anchors = Ω.anchors) :
    Env.WalkCov_m437A D Δ Γ E (Ω.update i out) := by
  have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hr : Read root (Q ++ .field k :: P) old := hrK.append (.fieldAdt rfl hget' rfl hrc)
  have hw : Write root (Q ++ .field k :: P) nt out :=
    Write.append hrK (.fieldAdt rfl hget' rfl rfl hwP) hwK
  exact hcov.rewriteB_m468A hget hr hw hc (fun hv => absurd hv (Value.notVisible_fold_m437A hrK _ _))
    (fun a => by rw [hhid]) (fun p => by rw [hanc])

/-- **The cover across a rewrite inside an activated reserved node's content** (ActNORM,
    ActDEMOTE, ActHIDE, SYNC-A, ActNRAISE, ActLOWER-BA, ActNUNFOLD; round m628A: no `hF`). -/
theorem Env.WalkCov_m437A.actRewrite {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω : Env} {i : Nat} {x₀ : String} {root out u c c' : Value}
    {Q : PathElems} {τ_s : BC.Ty} {P : PathElems} {old nt : Value}
    (hcov : Env.WalkCov_m437A D Δ Γ E Ω) (hget : Ω.bindings[i]? = some (.named x₀, root))
    (hrK : Read root Q u) (hwK : Write root Q (u.actSet c') out) (hs : u.actStored = some τ_s)
    (hcu : u.childAt .loan = some c) (hrc : Read c P old) (hwP : Write c P nt c')
    (hc : Value.CovRwB_m468A old nt)
    (hhid : (Ω.update i out).hidden = Ω.hidden) (hanc : (Ω.update i out).anchors = Ω.anchors) :
    Env.WalkCov_m437A D Δ Γ E (Ω.update i out) := by
  obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hcu hrc hwP
  exact hcov.rewriteB_m468A hget hr hw hc
    (fun hv => absurd hv (Value.notVisible_act_m437A hrK hs _ _))
    (fun a => by rw [hhid]) (fun p => by rw [hanc])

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

/-- **The cover across the zero-crossing field arm of the terminal WRAP** (round m628A: the
    generic rewrite carry, no crossing argument). -/
theorem Env.ExitWrapStepField.cov_m437A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω Ω' : Env} (hF : Env.ExitWrapStepField D Δ Γ Ω Ω')
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors)
    (h : Env.WalkCov_m437A D Δ Γ E Ω) : Env.WalkCov_m437A D Δ Γ E Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hget, -,
    hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -, -, -, rfl⟩ := hF
  exact h.foldRewrite hget hrK hwK hk hrc hwP Value.covRw_bot_m437A.toB_m468A hhid hanc

/-- **The cover across the current-frame crossing field arm of the terminal WRAP**. -/
theorem Env.ExitWrapStepFieldC_m230I.cov_m437A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω Ω' : Env} (hC : Env.ExitWrapStepFieldC_m230I D Δ Γ Ω Ω')
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors)
    (h : Env.WalkCov_m437A D Δ Γ E Ω) : Env.WalkCov_m437A D Δ Γ E Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, f', hget, -, -,
    hrK, hwK, -, ⟨-, hrc, hwP, -⟩, -, -, -, rfl⟩ := hC
  exact h.foldRewrite hget hrK hwK hk hrc hwP Value.covRw_bot_m437A.toB_m468A hhid hanc

/-- **The cover across WRAP-V's field arm**. -/
theorem Env.ExitWrapVStepFld_m350B.cov_m437A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω Ω' : Env} (hFld : Env.ExitWrapVStepFld_m350B D Δ Γ Ω Ω')
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors)
    (h : Env.WalkCov_m437A D Δ Γ E Ω) : Env.WalkCov_m437A D Δ Γ E Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, hd, τs, vs, ηs, ζ, φ, k, f, P, N, f', ρ, τ_N, hget, -, hrK,
    -, -, -, -, -, hrAll, hwAll, -, -, -, rfl⟩ := hFld.write
  exact h.rewrite hget hrAll hwAll Value.covRw_vml_m437A
    (fun hv => absurd hv (Value.notVisible_fold_m437A hrK _ _)) (fun a => by rw [hhid])
    (fun p => by rw [hanc])

/-- (round m453B; round m628A: G_vis only, m626I's `WalkCovG.rewriteNonext` — no (CF): a crossed
    subject keeps its header) **The walk's cover across a one-node rewrite no subject path
    extends**: when no pin path of the target to a live mutable borrow extends the written position,
    every subject of the target is a subject of the source at the same path
    (`Write.read_back_nonext`), its G_vis node keeping its BC view (the written position is
    invisible, `Write.toBC_invisible_m437A`). -/
theorem Env.WalkCov_m437A.rewriteNonext_m453B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω : Env} {i : Nat} {x₀ : String} {root out old nt : Value}
    {W : PathElems} (h : Env.WalkCov_m437A D Δ Γ E Ω)
    (hget : Ω.bindings[i]? = some (.named x₀, root))
    (hr : Read root W old) (hw : Write root W nt out)
    (hnext : ∀ (P : PathElems) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      out.PinAlong P → Read out P (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) → ∀ U, P ≠ W ++ U)
    (hnvW : ¬ root.VisibleAlong W)
    (hhid : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hanc : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.WalkCov_m437A D Δ Γ E (Ω.update i out) := by
  intro π x root' ℓ α₀ α τ_p_0 τ_p w' hs
  obtain ⟨hcur, hnE, hget', hrr, hpa, hal, hα₀, hα₀p, hα, hαp, hnv⟩ := hs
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
    obtain ⟨m, hm₀, hrel⟩ := Write.read_back_nonext hw hr hS hrr
    obtain ⟨w, hm₀'⟩ : ∃ w, Read root π.projs (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) := by
      rcases hrel with rfl | ⟨T, hWT, hwT, -⟩
      · exact ⟨w', hm₀⟩
      · cases T with
        | nil => exact (hS [] (by simp [hWT])).elim
        | cons e₁ T =>
            obtain ⟨w₀, rfl, -, -⟩ := Write.cons_inv_mutBorrow hwT
            exact ⟨w₀, hm₀⟩
    have hget₀ : Ω.bindings[π.pos]? = some (.named x₀, root) := hπi ▸ hget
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
    obtain ⟨Q₀, R₀, n, hPQ, hvis, hrn, hdg⟩ := h π x₀ root ℓ α₀ α τ_p_0 τ_p w
      ⟨hcur', hnE, hget₀, hm₀', hw.pinAlong_back hpa hS, hal₀, hα₀, hα₀p, hα, hαp,
        fun hv => hnv ((hw.visibleAlong_nonext hS).mpr hv)⟩
    have hQ₀ : ∀ U, Q₀ ≠ W ++ U := fun U hU => hS (U ++ R₀) (by rw [hPQ, hU]; simp)
    obtain ⟨n', hrn', hreln⟩ := Write.read_fwd_nonext hw hr hQ₀ hrn
    have hnn : n'.toBC = n.toBC := by
      rcases hreln with rfl | ⟨T, hWT, hwT, -⟩
      · rfl
      · by_cases hvs : n.VisibleAlong T
        · exact absurd (by rw [hWT]; exact (Read.visibleAlong_append hrn T).mpr ⟨hvis, hvs⟩)
            hnvW
        · exact Write.toBC_invisible_m437A hwT hvs
    exact ⟨Q₀, R₀, n', hPQ, (hw.visibleAlong_nonext hQ₀).mpr hvis, hrn', hnn ▸ hdg⟩
  · rw [List.getElem?_set_ne (Ne.symm hπi)] at hget'
    exact h π x root' ℓ α₀ α τ_p_0 τ_p w'
      ⟨hcur', hnE, hget', hrr, hpa, hal, hα₀, hα₀p, hα, hαp, hnv⟩

/-- (round m453B) **The cover across SLR-DEMOTE** ((CF) at the write position; a pin path entering
    the written node stops at the settled loan, `Value.slr_pin_m453B`). -/
theorem Env.ExitWrapVStepSlr_m453B.cov_m437A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω Ω' : Env} (hst : Env.ExitWrapVStepSlr_m453B D Δ Γ Ω Ω')
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors)
    (h : Env.WalkCov_m437A D Δ Γ E Ω) : Env.WalkCov_m437A D Δ Γ E Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, hd, τs, vs, ηs, ζ, φ, k, P, ℓn, ℓ, a₀, b₀, a, b, γ, τ_p, τ_f,
    τs_f, v_c, v'_c, vis, hget, -, -, hrK, -, hrAll, hwAll, -, -, -, rfl⟩ := hst.write
  refine h.rewriteNonext_m453B hget hrAll hwAll ?_ (Value.notVisible_fold_m437A hrK _ _)
    (fun a => by rw [hhid]) (fun p => by rw [hanc])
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
    hrAll, hwAll, -, -, -, -, -, -, hnvW, rfl⟩ := hst
  refine h.rewriteNonext_m453B hget hrAll hwAll ?_ hnvW (fun a => by rw [hhid])
    (fun p => by rw [hanc])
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
    hrAll, hwAll, -, -, -, -, -, -, -, hnvW, rfl⟩ := hst
  refine h.rewriteNonext_m453B hget hrAll hwAll ?_ hnvW (fun a => by rw [hhid])
    (fun p => by rw [hanc])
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

/-- **The cover across W-DR's field arm**. -/
theorem Env.ExitWrapDRStepField.cov_m437A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω Ω' : Env} (hF : Env.ExitWrapDRStepField D Δ Γ Ω Ω')
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors)
    (h : Env.WalkCov_m437A D Δ Γ E Ω) : Env.WalkCov_m437A D Δ Γ E Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, f', M, d, hget, -, hrK, hwK,
    -, -, hrM, hdw, hwP, -, -, -, -, -, -, -, rfl⟩ := hF
  exact h.foldRewrite hget hrK hwK hk hrM hwP (Value.covRw_deadWrap_m437A hdw).toB_m468A hhid hanc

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
  exact h.rewrite hget hm hwr Value.covRw_pinned_m437A (fun _ => heq) (fun a => by rw [hhid]) hAn

/-! ### Witnessed terminal steps (round m437A; round m441A: the walk's terminal outcomes) -/

/-- **The cover across a witnessed step** (`Env.WalkCov_m437A.rewrite`). -/
theorem Env.WalkCov_m437A.ofWit {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω Ω' : Env} (h : Env.WalkCov_m437A D Δ Γ E Ω)
    (hw : Env.CovWit_m437A Γ Ω Ω') (hhid : Ω'.hidden = Ω.hidden)
    (hanc : Ω'.anchors = Ω.anchors) : Env.WalkCov_m437A D Δ Γ E Ω' := by
  obtain ⟨i, x, root, out, old, nt, W, hget, hr, hwr, rfl, hc, hnv, -⟩ := hw
  exact h.rewrite hget hr hwr hc (fun hv => absurd hv hnv) (fun a => by rw [hhid])
    (fun p => by rw [hanc])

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

/-! ### (e) The dispatcher's use of the cover -/

/-- **The cover refutes the R-NF bad-header residue** (the two last hypotheses of the former row
    `Env.ActOtherOpen.rnfBad`; round m628A: G_vis only): G_vis's visible prefix is a prefix of the
    activated node's position `Q`, which is not visible. -/
theorem Env.CovAt_m437A.rnf_m437A {D : BC.DeclCtx} {Δ : TyVarCtx} {G : BC.LftCtx}
    {root : Value} {P Q P' : PathElems} (h : Env.CovAt_m437A D Δ G root P)
    (hπ : P = Q ++ .loan :: P') (hnvis : ¬ root.VisibleAlong Q) :
    ∃ (Q₀ Q₁ : PathElems) (n : Value), Q = Q₀ ++ Q₁ ∧ Read root Q₀ n ∧
      BC.Ty.DeadGood_m256A D Δ.toBC G n.toBC := by
  obtain ⟨Q₀, R₀, n, hP, hvis, hrn, hdg⟩ := h
  rw [hπ] at hP
  rcases List.append_eq_append_iff.mp hP with ⟨a', hQ₀, -⟩ | ⟨c', hQ, -⟩
  · rw [hQ₀] at hvis
    exact absurd (Value.VisibleAlong.prefix hvis) hnvis
  · exact ⟨Q₀, c', n, hQ, hrn, hdg⟩

end BorrowCheck.LLBCA

end
