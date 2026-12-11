module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterAnchPeel
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SpineFixed
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViews

@[expose] public section

/-!
# `outer_anchor` across a checked cyclic representation (round m170A)

The checked refinement `DirectRefine.cyclic` rewrites a binding root `v` (possibly of a frame
below the current one) into `v'` with `CyclicRepr v v'` and `Value.SpineFixed v v'`. The peeled
per-root form of `outer_anchor` is kept (`Value.AnchStoredP_m155I.cyclicRepr_m170A`):
* both relations descend to the peeled roots (`CyclicRepr.peelW_m170A`,
  `Value.SpineFixed.peelW_m170A`);
* every configuration path is a folded spine, along which `Value.SpineFixed` keeps every head
  (the cons flag of an ADT included: `CyclicRepr` alone may expose a folded ADT), so a visible
  anchor of `v'.peelW` and the structural paths of its given-back value are read back on
  `v.peelW` (`Value.SpineFixed.visRead_m170A`, `Value.SpineFixed.structAlong_back_m170A`);
* `CyclicRepr` keeps the kind and initial lifetime of every node, which gives back the mutable
  borrow at the end of a structural path and the kind of the anchor's direct child (a cyclic
  mutable loan in particular, which `Value.SpineFixed` does not see: it is spine-inert).
-/

namespace BorrowCheck.LLBCA

/-! ### Folded-spine steps -/

/-- A visible path leaves a node by a folded-spine step. -/
theorem Value.VisibleAlong.head_m170A : ∀ {v : Value} {e : PathElem} {P : PathElems},
    v.VisibleAlong (e :: P) → v.FoldedSpineAlong [e]
  | .tuple _, .field _, _, ⟨w, hw, _⟩ => ⟨w, hw, trivial⟩
  | .mutBorrow .., .deref, _, _ => trivial
  | .fakeMutLoan .., .loan, _, _ => trivial
  | .shrLoan .., .loan, _, _ => trivial
  | .resLoan true .., .loan, _, _ => trivial
  | .box _, .deref, _, _ => trivial
  | .adt _ _ true .., .field _, _, ⟨w, hw, _⟩ => ⟨w, hw, trivial⟩
  | .variants .., .field _, _, ⟨_, w, hw, _⟩ => ⟨w, hw, trivial⟩
  | .ifThenElse .., .ifThenElse, _, _ => trivial

/-- A structural path leaves a node by a folded-spine step. -/
theorem Value.StructAlong.head_m170A : ∀ {v : Value} {e : PathElem} {P : PathElems},
    v.StructAlong (e :: P) → v.FoldedSpineAlong [e]
  | .tuple _, .field _, _, ⟨w, hw, _⟩ => ⟨w, hw, trivial⟩
  | .mutBorrow .., .deref, _, _ => trivial
  | .box _, .deref, _, _ => trivial
  | .adt _ _ true .., .field _, _, ⟨w, hw, _⟩ => ⟨w, hw, trivial⟩

/-- **One folded-spine step of a spine-fixed pair**: both sides have a child, the children are
    related, and a visible (structural) path through the step on the right is one on the left. -/
theorem Value.SpineFixed.step_m170A {x x' : Value} (h : Value.SpineFixed x x') {e : PathElem}
    (hs : x'.FoldedSpineAlong [e]) :
    ∃ c c', x.childAt e = some c ∧ x'.childAt e = some c' ∧ Value.SpineFixed c c' ∧
      (∀ P, x'.VisibleAlong (e :: P) →
        c'.VisibleAlong P ∧ (c.VisibleAlong P → x.VisibleAlong (e :: P))) ∧
      (∀ P, x'.StructAlong (e :: P) →
        c'.StructAlong P ∧ (c.StructAlong P → x.StructAlong (e :: P))) := by
  cases h with
  | inert _ hx => exact (hx e hs).elim
  | @box c d hcd =>
      cases e with
      | deref => exact ⟨c, d, rfl, rfl, hcd, fun _ hv => ⟨hv, id⟩, fun _ hv => ⟨hv, id⟩⟩
      | var | loan | cycle | bot | field | ifThenElse => exact (show False from hs).elim
  | @mutBorrow _ _ _ _ _ c d hcd =>
      cases e with
      | deref => exact ⟨c, d, rfl, rfl, hcd, fun _ hv => ⟨hv, id⟩, fun _ hv => ⟨hv, id⟩⟩
      | var | loan | cycle | bot | field | ifThenElse => exact (show False from hs).elim
  | @fakeMutLoan _ c d hcd =>
      cases e with
      | loan =>
          exact ⟨c, d, rfl, rfl, hcd, fun _ hv => ⟨hv, id⟩,
            fun _ hv => (show False from hv).elim⟩
      | var | deref | cycle | bot | field | ifThenElse => exact (show False from hs).elim
  | @shrLoan _ _ _ c d hcd =>
      cases e with
      | loan =>
          exact ⟨c, d, rfl, rfl, hcd, fun _ hv => ⟨hv, id⟩,
            fun _ hv => (show False from hv).elim⟩
      | var | deref | cycle | bot | field | ifThenElse => exact (show False from hs).elim
  | @resLoan res _ _ _ _ _ _ _ _ _ c d hcd =>
      cases res with
      | true =>
          cases e with
          | loan =>
              exact ⟨c, d, rfl, rfl, hcd, fun _ hv => ⟨hv, id⟩,
                fun _ hv => (show False from hv).elim⟩
          | var | deref | cycle | bot | field | ifThenElse => exact (show False from hs).elim
      | false =>
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse =>
              exact (show False from hs).elim
  | @activatedResLoan _ _ _ _ _ c d hcd =>
      cases e with
      | loan =>
          exact ⟨c, d, rfl, rfl, hcd, fun _ hv => (show False from hv).elim,
            fun _ hv => (show False from hv).elim⟩
      | var | deref | cycle | bot | field | ifThenElse => exact (show False from hs).elim
  | @activatedResBorrow _ _ _ _ c d hcd =>
      cases e with
      | loan =>
          exact ⟨c, d, rfl, rfl, hcd, fun _ hv => (show False from hv).elim,
            fun _ hv => (show False from hv).elim⟩
      | var | deref | cycle | bot | field | ifThenElse => exact (show False from hs).elim
  | @ifThenElse _ _ _ _ c d hcd =>
      cases e with
      | ifThenElse =>
          exact ⟨c, d, rfl, rfl, hcd, fun _ hv => ⟨hv, id⟩,
            fun _ hv => (show False from hv).elim⟩
      | var | deref | loan | cycle | bot | field => exact (show False from hs).elim
  | @tuple cs ds hlen hall =>
      cases e with
      | field i =>
          obtain ⟨w, hw, -⟩ := hs
          have hi' : i < ds.length := (List.getElem?_eq_some_iff.mp hw).1
          have hi : i < cs.length := hlen ▸ hi'
          refine ⟨cs[i], ds[i], List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
            hall i hi hi', ?_, ?_⟩
          · rintro P ⟨w', hw', hv⟩
            rw [List.getElem?_eq_getElem hi', Option.some.injEq] at hw'
            subst hw'
            exact ⟨hv, fun hc => ⟨cs[i], List.getElem?_eq_getElem hi, hc⟩⟩
          · rintro P ⟨w', hw', hv⟩
            rw [List.getElem?_eq_getElem hi', Option.some.injEq] at hw'
            subst hw'
            exact ⟨hv, fun hc => ⟨cs[i], List.getElem?_eq_getElem hi, hc⟩⟩
      | var | deref | loan | cycle | bot | ifThenElse => exact (show False from hs).elim
  | @adt _ _ q _ _ _ _ _ cs ds hlen hall =>
      cases e with
      | field i =>
          obtain ⟨w, hw, -⟩ := hs
          have hi' : i < ds.length := (List.getElem?_eq_some_iff.mp hw).1
          have hi : i < cs.length := hlen ▸ hi'
          refine ⟨cs[i], ds[i], List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
            hall i hi hi', ?_, ?_⟩
          · cases q with
            | false => exact fun _ hv => (show False from hv).elim
            | true =>
                rintro P ⟨w', hw', hv⟩
                rw [List.getElem?_eq_getElem hi', Option.some.injEq] at hw'
                subst hw'
                exact ⟨hv, fun hc => ⟨cs[i], List.getElem?_eq_getElem hi, hc⟩⟩
          · cases q with
            | false => exact fun _ hv => (show False from hv).elim
            | true =>
                rintro P ⟨w', hw', hv⟩
                rw [List.getElem?_eq_getElem hi', Option.some.injEq] at hw'
                subst hw'
                exact ⟨hv, fun hc => ⟨cs[i], List.getElem?_eq_getElem hi, hc⟩⟩
      | var | deref | loan | cycle | bot | ifThenElse => exact (show False from hs).elim
  | @variants _ _ _ _ cs ds hlen hall =>
      cases e with
      | field i =>
          obtain ⟨w, hw, -⟩ := hs
          have hi' : i < ds.length := (List.getElem?_eq_some_iff.mp hw).1
          have hi : i < cs.length := hlen ▸ hi'
          refine ⟨cs[i], ds[i], List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
            hall i hi hi', ?_, fun _ hv => (show False from hv).elim⟩
          rintro P ⟨hn, w', hw', hv⟩
          rw [List.getElem?_eq_getElem hi', Option.some.injEq] at hw'
          subst hw'
          exact ⟨hv, fun hc => ⟨hn, cs[i], List.getElem?_eq_getElem hi, hc⟩⟩
      | var | deref | loan | cycle | bot | ifThenElse => exact (show False from hs).elim

/-- **Visible read-back**: a node at a visible path of the right side is related to the node at
    the same path of the left side, where the path is visible too. -/
theorem Value.SpineFixed.visRead_m170A : ∀ {Q : PathElems} {x x' y' : Value},
    Value.SpineFixed x x' → x'.VisibleAlong Q → Read x' Q y' →
    ∃ y, Read x Q y ∧ Value.SpineFixed y y' ∧ x.VisibleAlong Q
  | [], x, _, _, h, _, hr => by
      obtain rfl := Read.det hr (.base rfl rfl)
      exact ⟨x, .base rfl rfl, h, Value.visibleAlong_nil x⟩
  | e :: Q, _, _, _, h, hv, hr => by
      obtain ⟨c, c', hc, hc', hcc, hvis, -⟩ := h.step_m170A (Value.VisibleAlong.head_m170A hv)
      obtain ⟨hv', hback⟩ := hvis Q hv
      obtain ⟨c'', hc'', hr'⟩ := Read.cons_iff.mp hr
      rw [hc', Option.some.injEq] at hc''
      subst hc''
      obtain ⟨y, hy, hyy, hvc⟩ := Value.SpineFixed.visRead_m170A hcc hv' hr'
      exact ⟨y, Read.cons_iff.mpr ⟨c, hc, hy⟩, hyy, hback hvc⟩

/-- **Structural read-back**: a structural path of the right side is one of the left side. -/
theorem Value.SpineFixed.structAlong_back_m170A : ∀ {R : PathElems} {x x' : Value},
    Value.SpineFixed x x' → x'.StructAlong R → x.StructAlong R
  | [], _, _, _, _ => trivial
  | e :: R, _, _, h, hs => by
      obtain ⟨c, c', -, -, hcc, -, hst⟩ := h.step_m170A (Value.StructAlong.head_m170A hs)
      obtain ⟨hs', hback⟩ := hst R hs
      exact hback (Value.SpineFixed.structAlong_back_m170A hcc hs')

/-- A node related to an activated reserved loan is one, with the same annotations. -/
theorem Value.SpineFixed.arl_inv_m170A {y : Value} {a β : Option Lifetime} {p pc f : BC.Ty}
    {c' : Value} (h : Value.SpineFixed y (.activatedResLoan a p pc β f c')) :
    ∃ c, y = .activatedResLoan a p pc β f c ∧ Value.SpineFixed c c' := by
  cases h with
  | inert _ hx => exact (hx .loan trivial).elim
  | activatedResLoan hcc => exact ⟨_, rfl, hcc⟩

/-- A node related to a fake loan is one, with the same lifetime. -/
theorem Value.SpineFixed.fml_inv_m170A {y : Value} {γ : Option Lifetime} {u' : Value}
    (h : Value.SpineFixed y (.fakeMutLoan γ u')) :
    ∃ u, y = .fakeMutLoan γ u ∧ Value.SpineFixed u u' := by
  cases h with
  | inert _ hx => exact (hx .loan trivial).elim
  | fakeMutLoan huu => exact ⟨_, rfl, huu⟩

/-! ### The kind of a direct child -/

/-- A cyclic representation keeps the kind and the initial lifetime (C1′) reads of a node. -/
theorem CyclicRepr.anchChildOk_m170A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {S : Lifetime → Prop} {c c' : Value} (h : CyclicRepr D Δ Γ c c')
    (hc : c.AnchChildOk_m148I S) : c'.AnchChildOk_m148I S := by
  cases c' with
  | mutLoan =>
      obtain ⟨_, rfl, -⟩ := h.invert_back
      exact hc
  | virtualMutLoan =>
      obtain ⟨_, _, rfl, -⟩ := h.invert_back
      exact hc
  | resLoan =>
      obtain ⟨_, _, rfl, -⟩ := h.invert_back
      exact hc
  | cyclicResLoan =>
      obtain ⟨_, _, rfl, -⟩ := h.invert_back
      exact hc
  | cyclicMutLoan =>
      obtain ⟨_, _, rfl, -⟩ := h.invert_back
      exact hc
  | lit | var | tuple | mutBorrow | cyclicMutBorrow | pinnedMutBorrow | fakeMutLoan | shrLoan
  | shrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | activatedResLoan | box | adt
  | fnPtr | ifThenElse | bot | deadMutBorrow | deadShrBorrow | variants => trivial

/-! ### Both relations descend to the peels -/

mutual
/-- **`CyclicRepr` relates the peels**: it relates nodes of the same kind, the wrappers included. -/
theorem CyclicRepr.peelW_m170A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    ∀ {v w : Value}, CyclicRepr D Δ Γ v w → CyclicRepr D Δ Γ v.peelW_m155I w.peelW_m155I
  | .lit q l, w, h => by
      have hw : w = .lit q l := h.invert
      subst hw
      exact h
  | .fnPtr f τs τ_fn τ_fn_0, w, h => by
      have hw : w = .fnPtr f τs τ_fn τ_fn_0 := h.invert
      subst hw
      exact h
  | .mutLoan .., _, h => by
      obtain ⟨_, rfl, -⟩ := h.invert
      exact h
  | .shrBorrow .., _, h => by
      obtain ⟨_, rfl, -⟩ := h.invert
      exact h
  | .resBorrow .., _, h => by
      obtain ⟨_, rfl, -⟩ := h.invert
      exact h
  | .cyclicMutLoan .., _, h => by
      obtain ⟨_, _, rfl, -⟩ := h.invert
      exact h
  | .cyclicResBorrow .., _, h => by
      obtain ⟨_, _, rfl, -⟩ := h.invert
      exact h
  | .var _ c, _, h => by
      obtain ⟨d, rfl, hcd⟩ := h.invert
      exact ⟨rfl, CyclicRepr.peelW_m170A hcd⟩
  | .box c, _, h => by
      obtain ⟨d, rfl, hcd⟩ := h.invert
      show CyclicRepr D Δ Γ c.peelW_m155I d.peelW_m155I
      exact CyclicRepr.peelW_m170A hcd
  | .mutBorrow _ _ _ _ _ c, _, h => by
      obtain ⟨d, rfl, hcd⟩ := h.invert
      exact ⟨rfl, rfl, rfl, rfl, rfl, CyclicRepr.peelW_m170A hcd⟩
  | .pinnedMutBorrow _ _ _ _ _ _ c, _, h => by
      obtain ⟨d, rfl, hcd⟩ := h.invert
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, CyclicRepr.peelW_m170A hcd⟩
  | .cyclicMutBorrow _ _ _ _ _ _ _ c, _, h => by
      obtain ⟨d, rfl, hcd⟩ := h.invert
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, CyclicRepr.peelW_m170A hcd⟩
  | .virtualMutLoan _ _ c _ _, _, h => by
      obtain ⟨d, _, rfl, hx, hcd⟩ := h.invert
      exact ⟨rfl, rfl, rfl, hx, CyclicRepr.peelW_m170A hcd⟩
  | .fakeMutLoan _ c, _, h => by
      obtain ⟨d, rfl, hcd⟩ := h.invert
      exact ⟨rfl, CyclicRepr.peelW_m170A hcd⟩
  | .shrLoan _ _ _ c, _, h => by
      obtain ⟨_, d, rfl, -, hcd⟩ := h.invert
      show CyclicRepr D Δ Γ c.peelW_m155I d.peelW_m155I
      exact CyclicRepr.peelW_m170A hcd
  | .ifThenElse _ _ c _ _, _, h => by
      obtain ⟨d, _, rfl, -, hcd⟩ := h.invert
      show CyclicRepr D Δ Γ c.peelW_m155I d.peelW_m155I
      exact CyclicRepr.peelW_m170A hcd
  | .resLoan _ _ _ _ _ c _ _ _ _ _, _, h => by
      obtain ⟨d, _, rfl, hx, hcd⟩ := h.invert
      exact ⟨rfl, hx, CyclicRepr.peelW_m170A hcd⟩
  | .cyclicResLoan _ _ _ _ _ _ _ c, _, h => by
      obtain ⟨d, _, rfl, hx, hcd⟩ := h.invert
      exact ⟨rfl, hx, CyclicRepr.peelW_m170A hcd⟩
  | .activatedResLoan _ _ _ _ _ c, _, h => by
      obtain ⟨d, _, rfl, hf, hcd⟩ := h.invert
      exact ⟨rfl, hf, CyclicRepr.peelW_m170A hcd⟩
  | .activatedResBorrow _ _ _ _ c, _, h => by
      obtain ⟨d, _, rfl, hp, hcd⟩ := h.invert
      exact ⟨rfl, hp, CyclicRepr.peelW_m170A hcd⟩
  | .tuple cs, _, h => by
      obtain ⟨ds, rfl, hl⟩ := h.invert
      show CyclicReprList D Δ Γ (Values.peelW_m155I cs) (Values.peelW_m155I ds)
      exact CyclicReprList.peelW_m170A hl
  | .adt _ _ _ _ _ cs _ _ _, _, h => by
      obtain ⟨_, _, ds, _, _, rfl, hq, hl, hz⟩ := h.invert
      exact ⟨rfl, rfl, rfl, hq, CyclicReprList.peelW_m170A hl, rfl, hz⟩
  | .variants _ _ _ cs _, _, h => by
      rcases h.invert with ⟨ds, _, rfl, hF, hl⟩ | ⟨ds, rfl, hl⟩
      · exact ⟨rfl, rfl, rfl, hF, CyclicReprList.peelW_m170A hl⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl, CyclicReprList.peelW_m170A hl, rfl, rfl, rfl⟩
  | .bot none _, _, h => by
      obtain ⟨od, rfl, ho⟩ := h.invert
      cases od with
      | none => exact h
      | some _ => exact ho.elim
  | .bot (some c) _, _, h => by
      obtain ⟨od, rfl, ho⟩ := h.invert
      cases od with
      | none => exact ho.elim
      | some d => exact ⟨rfl, CyclicRepr.peelW_m170A (show CyclicRepr D Δ Γ c d from ho)⟩
  | .deadMutBorrow _ _ _ _ _ none, _, h => by
      obtain ⟨od, rfl, ho⟩ := h.invert
      cases od with
      | none => exact h
      | some _ => exact ho.elim
  | .deadMutBorrow _ _ _ _ _ (some c), _, h => by
      obtain ⟨od, rfl, ho⟩ := h.invert
      cases od with
      | none => exact ho.elim
      | some d =>
          exact ⟨rfl, rfl, rfl, rfl, rfl,
            CyclicRepr.peelW_m170A (show CyclicRepr D Δ Γ c d from ho)⟩
  | .deadShrBorrow _ _ _ none, _, h => by
      obtain ⟨od, rfl, ho⟩ := h.invert
      cases od with
      | none => exact h
      | some _ => exact ho.elim
  | .deadShrBorrow _ _ _ (some c), _, h => by
      obtain ⟨od, rfl, ho⟩ := h.invert
      cases od with
      | none => exact ho.elim
      | some d => exact ⟨rfl, rfl, rfl, CyclicRepr.peelW_m170A (show CyclicRepr D Δ Γ c d from ho)⟩
termination_by v => sizeOf v

/-- `CyclicReprList` relates the peels. -/
theorem CyclicReprList.peelW_m170A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    ∀ {vs ws : List Value}, CyclicReprList D Δ Γ vs ws →
      CyclicReprList D Δ Γ (Values.peelW_m155I vs) (Values.peelW_m155I ws)
  | [], [], _ => trivial
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | _ :: _, _ :: _, h => ⟨CyclicRepr.peelW_m170A h.1, CyclicReprList.peelW_m170A h.2⟩
termination_by vs => sizeOf vs
end

/-- An inert node peels to an inert node with the same mutable-loan and soft-subject heads (an
    inert node is no wrapper, and its peel keeps its head). -/
theorem Value.SpineInert.peelW_m170A {n : Value} (hn : n.SpineInert) :
    n.peelW_m155I.SpineInert ∧ (∀ α₀, n.peelW_m155I.LoanHeadSF α₀ ↔ n.LoanHeadSF α₀) ∧
      (∀ a, n.peelW_m155I.SoftHeadSF a ↔ n.SoftHeadSF a) ∧
      (∀ a, n.peelW_m155I.RbHeadSF_m402A a ↔ n.RbHeadSF_m402A a) := by
  cases n with
  | box | mutBorrow => exact (hn .deref trivial).elim
  | fakeMutLoan | shrLoan | activatedResLoan | activatedResBorrow => exact (hn .loan trivial).elim
  | ifThenElse => exact (hn .ifThenElse trivial).elim
  | tuple vs =>
      cases vs with
      | nil => exact ⟨hn, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
      | cons v vs => exact (hn (.field 0) ⟨v, rfl, trivial⟩).elim
  | adt _ _ _ _ _ vs _ _ _ =>
      cases vs with
      | nil => exact ⟨hn, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
      | cons v vs => exact (hn (.field 0) ⟨v, rfl, trivial⟩).elim
  | variants _ _ _ vs _ =>
      cases vs with
      | nil => exact ⟨hn, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
      | cons v vs => exact (hn (.field 0) ⟨v, rfl, trivial⟩).elim
  | resLoan rsv =>
      cases rsv with
      | true => exact (hn .loan trivial).elim
      | false =>
          refine ⟨fun e he => ?_, fun _ => by simp [Value.peelW_m155I, Value.LoanHeadSF],
            fun _ => Iff.rfl, fun _ => Iff.rfl⟩
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => exact he
  | lit | fnPtr | resBorrow | cyclicResBorrow | mutLoan | shrBorrow | cyclicMutLoan =>
      exact ⟨hn, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  | bot ov =>
      cases ov with
      | none => exact ⟨hn, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
      | some w =>
          refine ⟨fun e he => ?_, fun _ => by simp [Value.peelW_m155I, Value.LoanHeadSF],
            fun _ => Iff.rfl, fun _ => Iff.rfl⟩
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => exact he
  | deadMutBorrow _ _ _ _ _ ov =>
      cases ov with
      | none => exact ⟨hn, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
      | some w =>
          refine ⟨fun e he => ?_, fun _ => by simp [Value.peelW_m155I, Value.LoanHeadSF],
            fun _ => Iff.rfl, fun _ => Iff.rfl⟩
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => exact he
  | deadShrBorrow _ _ _ ov =>
      cases ov with
      | none => exact ⟨hn, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
      | some w =>
          refine ⟨fun e he => ?_, fun _ => by simp [Value.peelW_m155I, Value.LoanHeadSF],
            fun _ => Iff.rfl, fun _ => Iff.rfl⟩
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => exact he
  | var | pinnedMutBorrow | cyclicMutBorrow | cyclicResLoan | virtualMutLoan =>
      refine ⟨fun e he => ?_, fun _ => by simp [Value.peelW_m155I, Value.LoanHeadSF],
        fun _ => Iff.rfl, fun _ => Iff.rfl⟩
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => exact he

/-- **`Value.SpineFixed` relates the peels**: it has congruences for both wrappers. -/
theorem Value.SpineFixed.peelW_m170A {v v' : Value} (h : Value.SpineFixed v v') :
    Value.SpineFixed v.peelW_m155I v'.peelW_m155I := by
  induction h with
  | inert hn hx hl hs hrb =>
      obtain ⟨hn', hln, hsn, hrn⟩ := Value.SpineInert.peelW_m170A hn
      obtain ⟨hx', hlx, hsx, hrx⟩ := Value.SpineInert.peelW_m170A hx
      exact .inert hn' hx' (fun α₀ => (hln α₀).trans ((hl α₀).trans (hlx α₀).symm))
        (fun a => (hsn a).trans ((hs a).trans (hsx a).symm))
        (fun a => (hrn a).trans ((hrb a).trans (hrx a).symm))
  | box _ ih => exact .box ih
  | mutBorrow _ ih => exact .mutBorrow ih
  | fakeMutLoan _ ih => exact .fakeMutLoan ih
  | shrLoan _ ih => exact ih
  | resLoan _ ih => exact .resLoan ih
  | activatedResLoan _ ih => exact .activatedResLoan ih
  | activatedResBorrow _ ih => exact .activatedResBorrow ih
  | ifThenElse _ ih => exact ih
  | @tuple cs ds hlen _ ih =>
      refine .tuple (by rw [Values.peelW_length_m160A, Values.peelW_length_m160A, hlen])
        fun i h₁ h₂ => ?_
      have h₁' : i < cs.length := Values.peelW_length_m160A cs ▸ h₁
      have h₂' : i < ds.length := Values.peelW_length_m160A ds ▸ h₂
      have e₁ := Values.peelW_getElem?_m155I cs i
      have e₂ := Values.peelW_getElem?_m155I ds i
      rw [List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₁', Option.map_some,
        Option.some.injEq] at e₁
      rw [List.getElem?_eq_getElem h₂, List.getElem?_eq_getElem h₂', Option.map_some,
        Option.some.injEq] at e₂
      rw [e₁, e₂]
      exact ih i h₁' h₂'
  | @adt _ _ _ _ _ _ _ _ cs ds hlen _ ih =>
      refine .adt (by rw [Values.peelW_length_m160A, Values.peelW_length_m160A, hlen])
        fun i h₁ h₂ => ?_
      have h₁' : i < cs.length := Values.peelW_length_m160A cs ▸ h₁
      have h₂' : i < ds.length := Values.peelW_length_m160A ds ▸ h₂
      have e₁ := Values.peelW_getElem?_m155I cs i
      have e₂ := Values.peelW_getElem?_m155I ds i
      rw [List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₁', Option.map_some,
        Option.some.injEq] at e₁
      rw [List.getElem?_eq_getElem h₂, List.getElem?_eq_getElem h₂', Option.map_some,
        Option.some.injEq] at e₂
      rw [e₁, e₂]
      exact ih i h₁' h₂'
  | @variants _ _ _ _ cs ds hlen _ ih =>
      refine .variants (by rw [Values.peelW_length_m160A, Values.peelW_length_m160A, hlen])
        fun i h₁ h₂ => ?_
      have h₁' : i < cs.length := Values.peelW_length_m160A cs ▸ h₁
      have h₂' : i < ds.length := Values.peelW_length_m160A ds ▸ h₂
      have e₁ := Values.peelW_getElem?_m155I cs i
      have e₂ := Values.peelW_getElem?_m155I ds i
      rw [List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₁', Option.map_some,
        Option.some.injEq] at e₁
      rw [List.getElem?_eq_getElem h₂, List.getElem?_eq_getElem h₂', Option.map_some,
        Option.some.injEq] at e₂
      rw [e₁, e₂]
      exact ih i h₁' h₂'

/-! ### The per-root form -/

/-- **The per-root form is kept by a spine-fixed cyclic representation** (unpeeled values). -/
theorem Value.AnchStored_m151D.cyclicRepr_m170A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {G : Finset Lifetime} {x x' : Value}
    (hrel : CyclicRepr D Δ Γ x x') (hsf : Value.SpineFixed x x') (h : x.AnchStored_m151D G) :
    x'.AnchStored_m151D G := by
  refine ⟨?_, ?_⟩
  · intro Q a τ_p₁ τ_c₁ β τ_f c' hv hr
    obtain ⟨y, hy, hyy, hvx⟩ := hsf.visRead_m170A hv hr
    obtain ⟨c, rfl, -⟩ := Value.SpineFixed.arl_inv_m170A hyy
    obtain ⟨r, hr₀, hrr⟩ := hrel.read_back hr
    obtain rfl := Read.det hr₀ hy
    obtain ⟨-, -, hcc⟩ := hrr
    exact CyclicRepr.anchChildOk_m170A hcc (h.child Q a τ_p₁ τ_c₁ β τ_f c hvx hy)
  · intro Q a τ_p₁ τ_c₁ β τ_f γ u' R ℓ α₀ α τ_p_0 τ_p w' hv hr hR hm
    obtain ⟨y, hy, hyy, hvx⟩ := hsf.visRead_m170A hv hr
    obtain ⟨c, rfl, hcc⟩ := Value.SpineFixed.arl_inv_m170A hyy
    obtain ⟨u, rfl, huu⟩ := Value.SpineFixed.fml_inv_m170A hcc
    obtain ⟨r, hr₀, hrr⟩ := hrel.read_back hr
    obtain rfl := Read.det hr₀ hy
    obtain ⟨-, -, -, hu⟩ := hrr
    obtain ⟨m, hm₀, hmm⟩ := hu.read_back hm
    obtain ⟨w, rfl, -⟩ := hmm.invert_back
    exact h.mb Q a τ_p₁ τ_c₁ β τ_f γ u R ℓ α₀ α τ_p_0 τ_p w hvx hy
      (huu.structAlong_back_m170A hR) hm₀

/-- **The peeled per-root form is kept by a spine-fixed cyclic representation** (clause (b) of
    the former row `anchRewrite_m151D`, the checked refinement `DirectRefine.cyclic`). -/
theorem Value.AnchStoredP_m155I.cyclicRepr_m170A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {G : Finset Lifetime} {v v' : Value}
    (hrel : CyclicRepr D Δ Γ v v') (hsf : Value.SpineFixed v v') (h : v.AnchStoredP_m155I G) :
    v'.AnchStoredP_m155I G :=
  Value.AnchStored_m151D.cyclicRepr_m170A hrel.peelW_m170A hsf.peelW_m170A h

end BorrowCheck.LLBCA

end
