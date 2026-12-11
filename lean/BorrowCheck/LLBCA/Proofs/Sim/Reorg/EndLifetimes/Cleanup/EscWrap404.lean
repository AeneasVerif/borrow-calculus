module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.ArlDescent329
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldDeadRight
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.TrigCovKit471
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkBuried318

/-!
# ESC-WRAP: a forgetting stop of a field descent rewritten as DEAD-RIGHT-F (round m404B)

A descent of a fold field's typing (`arlDesc_m329A`) may stop at a node `N₁` of the path typed by a
FORGETTING rule — Subtype-Bot, Subtype-MutableBorrow-Dead-Right, Subtype-SharedBorrow-Dead-Right —
each of which asks only that `N₁`'s view be forgettable (`inside = false`) and compatible with the
rule's target. Such a rule re-types any rewrite of `N₁` that keeps both facts. Below `N₁`, along a
path crossing only boxes, tuples, constructed fields, fake and shared loans and conditionals
(`Value.FSpine_m404B`: no mutable-borrow current, no reservation content), the first mutable
borrow `Y = &β mut (τ_p | c)` can be rewritten into the dead borrow `DMB(∅, c, c, c, c, some Y)`:
its view `&∅ mut (c | c)` is forgettable at the index and flag at which `Y` is
(`BC.Forgettable.fspine_m404B` and `ForgetHead` of `Y`: `c` forgettable inside, `c ≤ c` by Refl),
and has `Y`'s shape (`Compat.fspine_m404B`). So the stop's own rule re-types the rewritten node and
the stop's rebuild re-checks the field: the rewrite is a DEAD-RIGHT-F step.

Proof-only; no rule, invariant or row changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only (round m404B): **a path crossing only forgettability-transparent heads**: boxes,
    tuple components, constructed ADT fields, fake mutable loans, shared loans (visible or hidden)
    and the live branch of a conditional value. Forgettability of a node along it is inverted by
    `ForgetHead` without any subtyping premise (no mutable-borrow current, no reservation
    content). -/
def Value.FSpine_m404B : Value → PathElems → Prop
  | _, [] => True
  | .tuple vs, .field i :: P => ∃ v, vs[i]? = some v ∧ v.FSpine_m404B P
  | .box v, .deref :: P => v.FSpine_m404B P
  | .adt _ _ true _ _ vs _ _ _, .field i :: P => ∃ v, vs[i]? = some v ∧ v.FSpine_m404B P
  | .variants _ _ _ vs _, .field i :: P => ∃ v, vs[i]? = some v ∧ v.FSpine_m404B P
  | .fakeMutLoan _ v, .loan :: P => v.FSpine_m404B P
  | .shrLoan _ _ _ v, .loan :: P => v.FSpine_m404B P
  | .ifThenElse _ _ v _ _, .ifThenElse :: P => v.FSpine_m404B P
  | _, _ :: _ => False

/-- Reading along a `Value.FSpine_m404B` path: the head of the path and its tail. -/
theorem Value.FSpine_m404B.cons_child {v : Value} {e : PathElem} {P : PathElems}
    (h : v.FSpine_m404B (e :: P)) :
    ∃ c, v.childAt e = some c ∧ c.FSpine_m404B P := by
  cases v with
  | tuple vs =>
      cases e with
      | field i => exact h
      | _ => exact h.elim
  | box w =>
      cases e with
      | deref => exact ⟨w, rfl, h⟩
      | _ => exact h.elim
  | adt T n cn hdr τs vs ηs ζ φ =>
      cases cn with
      | true =>
          cases e with
          | field i => exact h
          | _ => exact h.elim
      | false => cases e with
      | _ => exact h.elim
  | variants T n τs vs V =>
      cases e with
      | field i => exact h
      | _ => exact h.elim
  | fakeMutLoan a w =>
      cases e with
      | loan => exact ⟨w, rfl, h⟩
      | _ => exact h.elim
  | shrLoan vis ℓ a w =>
      cases e with
      | loan => exact ⟨w, rfl, h⟩
      | _ => exact h.elim
  | ifThenElse s b w τi τ =>
      cases e with
      | ifThenElse => exact ⟨w, rfl, h⟩
      | _ => exact h.elim
  | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow
  | resLoan | activatedResBorrow | activatedResLoan | cyclicResLoan | bot | fnPtr =>
      cases e with
      | _ => exact h.elim

section Forg

variable {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}

/-- **Forgettability along a `Value.FSpine_m404B` path, with replacement** (round m404B): the node
    read at the end is forgettable at some index and flag, and any replacement forgettable at that
    same index and flag keeps the whole forgettable. -/
theorem BC.Forgettable.fspine_m404B (hD : D.WellFormed) :
    ∀ (R : PathElems) (x Y : Value), x.FSpine_m404B R → Read x R Y → x.VariantsGuarded_m637 →
      x.toBC.WellFormed D Δ → ∀ (Α : BC.LftSet) (ins : Bool),
      BC.Forgettable D Δ Γ Α ins x.toBC →
      ∃ (Α' : BC.LftSet) (ins' : Bool), BC.Forgettable D Δ Γ Α' ins' Y.toBC ∧
        Y.toBC.WellFormed D Δ ∧
        ∀ (Y' x' : Value), BC.Forgettable D Δ Γ Α' ins' Y'.toBC → Write x R Y' x' →
          BC.Forgettable D Δ Γ Α ins x'.toBC
  | [], x, Y, _, hr, _, hw, Α, ins, hf => by
      cases Read.det hr (.base rfl rfl)
      refine ⟨Α, ins, hf, hw, fun Y' x' hf' hwr => ?_⟩
      rw [Write.det hwr (.base rfl rfl)]
      exact hf'
  | e :: R, x, Y, hs, hr, hg, hw, Α, ins, hf => by
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      have hgc : c.VariantsGuarded_m637 := hg.read_m638 (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
      have hh := hf.forgetHead hD hw
      cases x with
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨c', hc', hs'⟩ := hs
              simp only [Value.childAt] at hc
              rw [hc] at hc'
              cases hc'
              have hmem : c.toBC ∈ vs.map Value.toBC :=
                List.mem_map_of_mem (List.mem_of_getElem? hc)
              simp only [Value.toBC, BC.ForgetHead] at hh hw
              obtain ⟨Α', ins', hfY, hwY, hreb⟩ := BC.Forgettable.fspine_m404B hD R c Y hs' hcr hgc
                (BC.Ty.WellFormed.tuple_iff.mp hw _ hmem) Α ins (hh _ hmem)
              refine ⟨Α', ins', hfY, hwY, fun Y' x' hf' hwr => ?_⟩
              obtain ⟨c₀, c'', hc₀, hw', rfl⟩ := Write.cons_tuD hwr
              simp only [Value.childAt] at hc₀
              rw [hc] at hc₀
              cases hc₀
              have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hc).1
              simp only [Value.setChildTuD, Value.toBC]
              refine .tuple rfl fun j hj => ?_
              by_cases hji : j = i
              · subst hji
                simp only [List.getElem_map, List.getElem_set_self]
                exact hreb Y' c'' hf' hw'
              · simp only [List.getElem_map, List.getElem_set_ne (Ne.symm hji)]
                exact hh _ (List.mem_map_of_mem (List.getElem_mem _))
          | _ => exact hs.elim
      | box w =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              simp only [Value.toBC, BC.ForgetHead] at hh hw
              obtain ⟨Α', ins', hfY, hwY, hreb⟩ := BC.Forgettable.fspine_m404B hD R _ Y hs hcr hgc
                (BC.Ty.WellFormed.box_iff.mp hw) Α true hh
              refine ⟨Α', ins', hfY, hwY, fun Y' x' hf' hwr => ?_⟩
              obtain ⟨c₀, c'', hc₀, hw', rfl⟩ := Write.cons_tuD hwr
              simp only [Value.childAt, Option.some.injEq] at hc₀
              subst hc₀
              simp only [Value.setChildTuD, Value.toBC]
              exact .box rfl (hreb Y' c'' hf' hw')
          | _ => exact hs.elim
      | adt T n cn hdr τs vs ηs ζ φ =>
          cases cn with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨c', hc', hs'⟩ := hs
                  simp only [Value.childAt] at hc
                  rw [hc] at hc'
                  cases hc'
                  have hmem : c.toBC ∈ vs.map Value.toBC :=
                    List.mem_map_of_mem (List.mem_of_getElem? hc)
                  simp only [Value.toBC, BC.ForgetHead] at hh hw
                  obtain ⟨hwτ, ⟨T_d, hT, hlenτ, hn, hlenf, -⟩, hwυ⟩ := BC.Ty.WellFormed.cons_iff.mp hw
                  obtain ⟨Α', ins', hfY, hwY, hreb⟩ := BC.Forgettable.fspine_m404B hD R c Y hs'
                    hcr hgc (hwυ _ hmem) Α ins (hh _ hmem)
                  refine ⟨Α', ins', hfY, hwY, fun Y' x' hf' hwr => ?_⟩
                  obtain ⟨c₀, c'', hc₀, hw', rfl⟩ := Write.cons_tuD hwr
                  simp only [Value.childAt] at hc₀
                  rw [hc] at hc₀
                  cases hc₀
                  simp only [Value.setChildTuD, Value.toBC]
                  refine .cons rfl hT hlenτ hn ?_ fun j hj => ?_
                  · rw [BC.TypeDecl.length_fieldTypes] at hlenf
                    simpa using hlenf.symm
                  · by_cases hji : j = i
                    · subst hji
                      simp only [List.getElem_map, List.getElem_set_self]
                      exact hreb Y' c'' hf' hw'
                    · simp only [List.getElem_map, List.getElem_set_ne (Ne.symm hji)]
                      exact hh _ (List.mem_map_of_mem (List.getElem_mem _))
              | _ => exact hs.elim
          | false => cases e with
          | _ => exact hs.elim
      | variants T n τs vs V =>
          cases e with
          | field i =>
              obtain ⟨c', hc', hs'⟩ := hs
              simp only [Value.childAt] at hc
              rw [hc] at hc'
              cases hc'
              /- the guard: the actual constructor's fields are seen at position `n` -/
              have hnV : n < V.length := hg [] T n τs vs V (.base rfl rfl)
              have hlk : BC.Variants.lookup (V.set n (some (vs.map Value.toBC))) n =
                  some (vs.map Value.toBC) := BC.Variants.lookup_set_self hnV
              have hmemV : some (vs.map Value.toBC) ∈ V.set n (some (vs.map Value.toBC)) :=
                BC.Variants.lookup_mem hlk
              have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hc).1
              have hci : vs[i] = c := (List.getElem?_eq_some_iff.mp hc).2
              have hmem : c.toBC ∈ vs.map Value.toBC :=
                List.mem_map_of_mem (List.mem_of_getElem? hc)
              simp only [Value.toBC, BC.ForgetHead] at hh hw
              have hwc : c.toBC.WellFormed D Δ := by
                have h := (BC.Ty.WellFormed.variants_inv hw).2 n _ hlk i (by simpa using hi)
                simpa only [List.getElem_map, hci] using h
              obtain ⟨Α', ins', hfY, hwY, hreb⟩ := BC.Forgettable.fspine_m404B hD R c Y hs'
                hcr hgc hwc Α ins (hh _ hmemV _ hmem)
              refine ⟨Α', ins', hfY, hwY, fun Y' x' hf' hwr => ?_⟩
              obtain ⟨c₀, c'', hc₀, hw', rfl⟩ := Write.cons_tuD hwr
              simp only [Value.childAt] at hc₀
              rw [hc] at hc₀
              cases hc₀
              obtain ⟨-, ⟨T_d, hT, hlenτ, hV, hlenF, -⟩, -⟩ :=
                BC.Ty.WellFormedL.variants_iff.mp hw.toL
              simp only [Value.setChildTuD, Value.toBC]
              refine .variants rfl hT hlenτ (by simpa using hV.symm) (fun m υs hm => ?_)
                (fun m υs hm k hk => ?_)
              · by_cases hmn : m = n
                · subst hmn
                  rw [BC.Variants.lookup_set_self hnV, Option.some.injEq] at hm
                  subst hm
                  simpa using (hlenF m _ hlk).symm
                · rw [BC.Variants.lookup_set_ne hmn] at hm
                  exact (hlenF m υs (by rw [BC.Variants.lookup_set_ne hmn]; exact hm)).symm
              · by_cases hmn : m = n
                · subst hmn
                  rw [BC.Variants.lookup_set_self hnV, Option.some.injEq] at hm
                  subst hm
                  by_cases hki : k = i
                  · subst hki
                    simp only [List.getElem_map, List.getElem_set_self]
                    exact hreb Y' c'' hf' hw'
                  · simp only [List.getElem_map, List.getElem_set_ne (Ne.symm hki)]
                    exact hh _ hmemV _ (List.mem_map_of_mem (List.getElem_mem _))
                · rw [BC.Variants.lookup_set_ne hmn] at hm
                  exact hh υs (BC.Variants.lookup_mem
                    (by rw [BC.Variants.lookup_set_ne hmn]; exact hm)) _ (List.getElem_mem hk)
          | _ => exact hs.elim
      | fakeMutLoan a w =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              simp only [Value.toBC, BC.ForgetHead] at hh hw
              obtain ⟨hside, hfw, -⟩ := hh
              obtain ⟨Α', ins', hfY, hwY, hreb⟩ := BC.Forgettable.fspine_m404B hD R _ Y hs hcr hgc
                (BC.Ty.WellFormed.mutLoan_iff.mp hw).1 Α ins hfw
              refine ⟨Α', ins', hfY, hwY, fun Y' x' hf' hwr => ?_⟩
              obtain ⟨c₀, c'', hc₀, hw', rfl⟩ := Write.cons_tuD hwr
              simp only [Value.childAt, Option.some.injEq] at hc₀
              subst hc₀
              simp only [Value.setChildTuD, Value.toBC]
              exact .mutLoan rfl (hreb Y' c'' hf' hw') (by simpa using hside)
          | _ => exact hs.elim
      | shrLoan vis ℓ a w =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              cases vis with
              | true =>
                  simp only [Value.toBC, BC.ForgetHead] at hh hw
                  obtain ⟨hside, hfw, -⟩ := hh
                  obtain ⟨Α', ins', hfY, hwY, hreb⟩ := BC.Forgettable.fspine_m404B hD R _ Y hs hcr hgc
                    (BC.Ty.WellFormed.shrLoan_iff.mp hw).1 _ ins hfw
                  refine ⟨Α', ins', hfY, hwY, fun Y' x' hf' hwr => ?_⟩
                  obtain ⟨c₀, c'', hc₀, hw', rfl⟩ := Write.cons_tuD hwr
                  simp only [Value.childAt, Option.some.injEq] at hc₀
                  subst hc₀
                  simp only [Value.setChildTuD, Value.toBC]
                  refine .shrLoan rfl ?_ (by simpa using hside)
                  have h' := hreb Y' c'' hf' hw'
                  rw [Finset.insert_eq, Finset.union_comm] at h'
                  simpa only [BC.LftVar.toFree?_bind_free] using h'
              | false =>
                  simp only [Value.toBC] at hf hw
                  obtain ⟨Α', ins', hfY, hwY, hreb⟩ :=
                    BC.Forgettable.fspine_m404B hD R _ Y hs hcr hgc hw Α ins hf
                  refine ⟨Α', ins', hfY, hwY, fun Y' x' hf' hwr => ?_⟩
                  obtain ⟨c₀, c'', hc₀, hw', rfl⟩ := Write.cons_tuD hwr
                  simp only [Value.childAt, Option.some.injEq] at hc₀
                  subst hc₀
                  simp only [Value.setChildTuD, Value.toBC]
                  exact hreb Y' c'' hf' hw'
          | _ => exact hs.elim
      | ifThenElse s b w τi τ =>
          cases e with
          | ifThenElse =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              cases b with
              | true =>
                  simp only [Value.toBC, ↓reduceIte, BC.ForgetHead] at hh hw
                  obtain ⟨Α', ins', hfY, hwY, hreb⟩ := BC.Forgettable.fspine_m404B hD R _ Y hs hcr hgc
                    (BC.Ty.WellFormed.ifThenElse_iff.mp hw).2.1 Α ins hh.1
                  refine ⟨Α', ins', hfY, hwY, fun Y' x' hf' hwr => ?_⟩
                  obtain ⟨c₀, c'', hc₀, hw', rfl⟩ := Write.cons_tuD hwr
                  simp only [Value.childAt, Option.some.injEq] at hc₀
                  subst hc₀
                  simp only [Value.setChildTuD, Value.toBC, ↓reduceIte]
                  exact .ifThenElse rfl (hreb Y' c'' hf' hw') hh.2
              | false =>
                  simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.ForgetHead] at hh hw
                  obtain ⟨Α', ins', hfY, hwY, hreb⟩ := BC.Forgettable.fspine_m404B hD R _ Y hs hcr hgc
                    (BC.Ty.WellFormed.ifThenElse_iff.mp hw).2.2 Α ins hh.2
                  refine ⟨Α', ins', hfY, hwY, fun Y' x' hf' hwr => ?_⟩
                  obtain ⟨c₀, c'', hc₀, hw', rfl⟩ := Write.cons_tuD hwr
                  simp only [Value.childAt, Option.some.injEq] at hc₀
                  subst hc₀
                  simp only [Value.setChildTuD, Value.toBC, Bool.false_eq_true, ↓reduceIte]
                  exact .ifThenElse rfl hh.1 (hreb Y' c'' hf' hw')
          | _ => exact hs.elim
      | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
      | pinnedMutBorrow | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow
      | resLoan | activatedResBorrow | activatedResLoan | cyclicResLoan | bot | fnPtr =>
          cases e with
          | _ => exact hs.elim

end Forg

section Compat

variable {D : BC.DeclCtx} {Δ : BC.TyVarCtx}

/-- A copy of BC's private `Compat.cons_of_wellFormedL` (`BC/Proofs/SubstDecl.lean`): two
    constructor applications with compatible arguments and fields are compatible. -/
theorem BC.Compat.cons_of_wellFormedL_m404B {T : String} {n : Nat}
    {τs τs' υs υs' : List BC.Ty}
    (hw : (BC.Ty.cons T n τs υs).WellFormedL D Δ)
    (hlenτ : τs.length = τs'.length)
    (hargs : ∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j])
    (hlenυ : υs.length = υs'.length)
    (hfields : ∀ k (hk : k < υs.length), BC.Compat D υs[k] υs'[k]) :
    BC.Compat D (.cons T n τs υs) (.cons T n τs' υs') := by
  obtain ⟨-, ⟨T_d, hd, harity, hn, hlenf, hlayout⟩, -⟩ :=
    BC.Ty.WellFormedL.cons_iff.mp hw
  apply BC.Compat.trans (τ'' := .adt T
    ((List.replicate T_d.lifetimes.length (none : Option Lifetime)).map BC.LftVar.ofOpt) τs)
  · exact .consAdtOld rfl rfl hd (by simp) rfl (fun _ _ => .refl)
      hn rfl hlenf.symm (fun k hk => (hlayout k (by omega) hk).symm) harity.symm
  · apply BC.Compat.symm
    refine .consAdtOld rfl rfl hd (by simp) hlenτ.symm
      (fun j hj => (hargs j (by omega)).symm) hn rfl (by omega) ?_ harity.symm
    intro k hk
    exact (hfields k (by omega)).symm.trans (hlayout k (by omega) (by omega)).symm

/-- **Layout compatibility through a write along a `Value.FSpine_m404B` path** (round m404B):
    a node compatible with the old one keeps the BC layout of the whole. -/
theorem BC.Compat.fspine_m404B :
    ∀ (R : PathElems) (x Y : Value), x.FSpine_m404B R → Read x R Y →
      x.toBC.WellFormed D Δ → ∀ (Y' x' : Value), Write x R Y' x' →
      BC.Compat D Y'.toBC Y.toBC → BC.Compat D x'.toBC x.toBC
  | [], x, Y, _, hr, _, Y', x', hwr, hc => by
      cases Read.det hr (.base rfl rfl)
      rw [Write.det hwr (.base rfl rfl)]
      exact hc
  | e :: R, x, Y, hs, hr, hw, Y', x', hwr, hc => by
      obtain ⟨c, hcx, hcr⟩ := Read.cons_iff.mp hr
      obtain ⟨c₀, c'', hc₀, hw', rfl⟩ := Write.cons_tuD hwr
      rw [hcx] at hc₀
      cases hc₀
      cases x with
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨c', hc', hs'⟩ := hs
              simp only [Value.childAt] at hcx
              rw [hcx] at hc'
              cases hc'
              have hmem : c.toBC ∈ vs.map Value.toBC :=
                List.mem_map_of_mem (List.mem_of_getElem? hcx)
              simp only [Value.toBC] at hw
              have ih := BC.Compat.fspine_m404B R c Y hs' hcr
                (BC.Ty.WellFormed.tuple_iff.mp hw _ hmem) Y' c'' hw' hc
              have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hcx).1
              have hci : vs[i] = c := (List.getElem?_eq_some_iff.mp hcx).2
              simp only [Value.setChildTuD, Value.toBC]
              refine .tuple rfl rfl (by simp) fun j hj => ?_
              by_cases hji : j = i
              · subst hji
                simp only [List.getElem_map, List.getElem_set_self, hci]
                exact ih
              · simp only [List.getElem_map, List.getElem_set_ne (Ne.symm hji)]
                exact .refl
          | _ => exact hs.elim
      | box w =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hcx
              subst hcx
              simp only [Value.toBC] at hw
              simp only [Value.setChildTuD, Value.toBC]
              exact .box rfl rfl (BC.Compat.fspine_m404B R _ Y hs hcr
                (BC.Ty.WellFormed.box_iff.mp hw) Y' c'' hw' hc)
          | _ => exact hs.elim
      | adt T n cn hdr τs vs ηs ζ φ =>
          cases cn with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨c', hc', hs'⟩ := hs
                  simp only [Value.childAt] at hcx
                  rw [hcx] at hc'
                  cases hc'
                  have hmem : c.toBC ∈ vs.map Value.toBC :=
                    List.mem_map_of_mem (List.mem_of_getElem? hcx)
                  simp only [Value.toBC] at hw
                  have ih := BC.Compat.fspine_m404B R c Y hs' hcr
                    ((BC.Ty.WellFormed.cons_iff.mp hw).2.2 _ hmem) Y' c'' hw' hc
                  have hci : vs[i] = c := (List.getElem?_eq_some_iff.mp hcx).2
                  simp only [Value.setChildTuD, Value.toBC]
                  refine BC.Compat.symm (BC.Compat.cons_of_wellFormedL_m404B hw.toL rfl
                    (fun _ _ => .refl) (by simp) fun j hj => ?_)
                  by_cases hji : j = i
                  · subst hji
                    simp only [List.getElem_map, List.getElem_set_self, hci]
                    exact ih.symm
                  · simp only [List.getElem_map, List.getElem_set_ne (Ne.symm hji)]
                    exact .refl
              | _ => exact hs.elim
          | false => cases e with
          | _ => exact hs.elim
      | variants T n τs vs V =>
          cases e with
          | field i =>
              obtain ⟨c', hc', hs'⟩ := hs
              simp only [Value.childAt] at hcx
              rw [hcx] at hc'
              cases hc'
              simp only [Value.toBC] at hw
              simp only [Value.setChildTuD, Value.toBC]
              by_cases hnV : n < V.length
              · have hlk : BC.Variants.lookup (V.set n (some (vs.map Value.toBC))) n =
                    some (vs.map Value.toBC) := BC.Variants.lookup_set_self hnV
                have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hcx).1
                have hci : vs[i] = c := (List.getElem?_eq_some_iff.mp hcx).2
                have hwc : c.toBC.WellFormed D Δ := by
                  have h := (BC.Ty.WellFormed.variants_inv hw).2 n _ hlk i (by simpa using hi)
                  simpa only [List.getElem_map, hci] using h
                have ih := BC.Compat.fspine_m404B R c Y hs' hcr hwc Y' c'' hw' hc
                refine BC.Compat.variants_of_fields hw.toL (by simp) fun m υs hm => ?_
                by_cases hmn : m = n
                · subst hmn
                  rw [BC.Variants.lookup_set_self hnV, Option.some.injEq] at hm
                  subst hm
                  refine ⟨_, hlk, by simp, fun k hk hk' => ?_⟩
                  by_cases hki : k = i
                  · subst hki
                    simp only [List.getElem_map, List.getElem_set_self, hci]
                    exact ih
                  · simp only [List.getElem_map, List.getElem_set_ne (Ne.symm hki)]
                    exact .refl
                · rw [BC.Variants.lookup_set_ne hmn] at hm
                  exact ⟨υs, by rw [BC.Variants.lookup_set_ne hmn]; exact hm, rfl,
                    fun _ _ _ => .refl⟩
              · rw [List.set_eq_of_length_le (by omega), List.set_eq_of_length_le (by omega)]
                exact .refl
          | _ => exact hs.elim
      | fakeMutLoan a w =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hcx
              subst hcx
              simp only [Value.toBC] at hw
              have ih := BC.Compat.fspine_m404B R _ Y hs hcr
                (BC.Ty.WellFormed.mutLoan_iff.mp hw).1 Y' c'' hw' hc
              simp only [Value.setChildTuD, Value.toBC]
              exact .trans (.mutLoan rfl ih) (.symm (.mutLoan rfl .refl))
          | _ => exact hs.elim
      | shrLoan vis ℓ a w =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hcx
              subst hcx
              cases vis with
              | true =>
                  simp only [Value.toBC] at hw
                  have ih := BC.Compat.fspine_m404B R _ Y hs hcr
                    (BC.Ty.WellFormed.shrLoan_iff.mp hw).1 Y' c'' hw' hc
                  simp only [Value.setChildTuD, Value.toBC]
                  exact .trans (.shrLoan rfl ih) (.symm (.shrLoan rfl .refl))
              | false =>
                  simp only [Value.toBC] at hw
                  simp only [Value.setChildTuD, Value.toBC]
                  exact BC.Compat.fspine_m404B R _ Y hs hcr hw Y' c'' hw' hc
          | _ => exact hs.elim
      | ifThenElse s b w τi τ =>
          cases e with
          | ifThenElse =>
              simp only [Value.childAt, Option.some.injEq] at hcx
              subst hcx
              cases b with
              | true =>
                  simp only [Value.toBC, ↓reduceIte] at hw
                  obtain ⟨hcwτ, hw₀, -⟩ := BC.Ty.WellFormed.ifThenElse_iff.mp hw
                  have ih := BC.Compat.fspine_m404B R _ Y hs hcr hw₀ Y' c'' hw' hc
                  simp only [Value.setChildTuD, Value.toBC, ↓reduceIte]
                  have hw_ite : BC.Compat D w.toBC (.ifThenElse s w.toBC τ) :=
                    .symm (.ifThenElse rfl .refl hcwτ.symm)
                  exact .ifThenElse rfl (ih.trans hw_ite) (hcwτ.symm.trans hw_ite)
              | false =>
                  simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte] at hw
                  obtain ⟨hcτw, -, hw₁⟩ := BC.Ty.WellFormed.ifThenElse_iff.mp hw
                  have ih := BC.Compat.fspine_m404B R _ Y hs hcr hw₁ Y' c'' hw' hc
                  simp only [Value.setChildTuD, Value.toBC, Bool.false_eq_true, ↓reduceIte]
                  have hτ_ite : BC.Compat D τ (.ifThenElse s τ w.toBC) :=
                    .symm (.ifThenElse rfl .refl hcτw.symm)
                  exact .ifThenElse rfl hτ_ite (ih.trans (hcτw.symm.trans hτ_ite))
          | _ => exact hs.elim
      | lit | var | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
      | pinnedMutBorrow | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow
      | resLoan | activatedResBorrow | activatedResLoan | cyclicResLoan | bot | fnPtr =>
          cases e with
          | _ => exact hs.elim

end Compat

/-! ### The DEAD-RIGHT-F step at a forgetting stop -/

/-- **ESC-WRAP's DEAD-RIGHT-F with its written node** (round m549B, `reports/bc3-wB-m549.md`;
    `Env.FoldDeadRightAt.of_forgStop_m404B`'s construction, the conclusion exposing the decomposition of
    the write and the stop's rewritten node `N'` with its typing by the stop's rule, as CROSS-FREE-1
    (`Env.crossAbove_m549B`) reads them). -/
theorem Env.FoldDeadRightAt.of_forgStopN_m549B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    {P₁ R₁ : PathElems} {N : Value} {A₁ : BC.LftSet} {t₁ : BC.Ty}
    (hL : vs[k].LoanSpineAlong false (P₁ ++ R₁)) (hrN : Read vs[k] P₁ N)
    (hfN : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) A₁ false N.toBC)
    (hrule : ∀ N' : Value, BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) A₁ false N'.toBC →
      BC.Compat D N'.toBC N.toBC → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) A₁ N'.toBC t₁)
    (hreb : ∀ u v', BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) A₁ u.toBC t₁ → Write vs[k] P₁ u v' →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v'.toBC
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hfs : N.FSpine_m404B R₁) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hrY : Read N R₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hhard : ∀ P' S y, P₁ ++ R₁ = P' ++ S → Read vs[k] P' y → y.hardInitLfts = ∅) :
    ∃ out f' N', Env.FoldDeadRightAtL_m471B D Δ Γ i Ω (Ω.update i out) (Q ++ .field k :: (P₁ ++ R₁)) ∧
      Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out ∧
      Write vs[k] (P₁ ++ R₁) (.deadMutBorrow none w.toBC w.toBC w.toBC w.toBC
        (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))) f' ∧
      Write vs[k] P₁ N' f' ∧ BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) A₁ N'.toBC t₁ := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hrC : Read vs[k] (P₁ ++ R₁) (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := hrN.append hrY
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: (P₁ ++ R₁)) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine _ hL⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrC⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hnwf
  have hrAll : Read root (Q ++ .field k :: (P₁ ++ R₁)) (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrC)
  have hEN : EnvRead Ω ⟨i, Q ++ .field k :: (P₁ ++ R₁)⟩ (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := .base hl hrAll
  have halN : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hHLN : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEN.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q ++ .field k :: (P₁ ++ R₁) := by
    have h₂ := (Value.LoanSpineAlong.foldedSpine _ hL).var_bot_not_mem.2
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or] at h₂ ⊢
    exact ⟨hQ.var_bot_not_mem.2, h₂⟩
  have hancN : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).AnchorsDead Γh := Read.anchorsDead_of_binding hhw hmem hrAll hbot
  /- the node's view and its forgettability along `R₁` -/
  have hKspineN : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: P₁) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine _
      (Value.LoanSpineAlong.prefix_m322B hL)⟩
  have hNw := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrN⟩) hwfK hKspineN
  have hNkwf : N.toBC.WellFormed D Δ.toBC := (hNw.weak hD).toBCWF
  obtain ⟨Α', ins', hfY, hwY, hrebF⟩ :=
    BC.Forgettable.fspine_m404B hD R₁ N (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w) hfs hrY
      hNw.variantsGuarded_m638 hNkwf A₁ false hfN
  have hYto : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC = .mutBorrow α τ_p w.toBC := by
    simp only [Value.toBC]
  rw [hYto] at hfY hwY
  obtain ⟨hpc, hwp, hwc, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwY
  have hhY := hfY.forgetHead hD hwY
  simp only [BC.ForgetHead] at hhY
  obtain ⟨-, hfc⟩ := hhY
  /- the new node -/
  have hYal : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC.ValidLifetimes Γh := toBC_allLive (hnwf.weak hD) halN rfl
  rw [hYto] at hYal
  obtain ⟨-, -, hcv⟩ := BC.Ty.ValidLifetimes_mutBorrow.mp hYal
  have hfB' : BC.Forgettable D Δ.toBC Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q) vs[k] (P₁ ++ R₁)) false (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC :=
    hYto ▸ (let h := BC.Forgettable.mutBorrow_inv hD hwY hfY
      .mutBorrow rfl h.1 h.2.change_alpha_inside)
  have hforg := Forgettable.of_toBC hD hnwf halN rfl hfB' hHLN hancN
  have hcompT : CompatType D (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w) (.mutBorrow none w.toBC w.toBC) := by
    unfold CompatType
    rw [hYto]
    exact .mutBorrow (β := none) rfl (by rfl) hpc .refl
  have hxwf : (Value.deadMutBorrow none w.toBC w.toBC w.toBC w.toBC (some (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).WellFormed D Δ Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q) vs[k] (P₁ ++ R₁)) := by
    unfold Value.WellFormed
    exact ⟨.refl, .emptyDead rfl, hwc, hwc, .reflOld rfl, .refl, hwc, hforg, hcompT, hnwf⟩
  obtain ⟨f', hwP⟩ := read_write_exists hrC
    (.deadMutBorrow none w.toBC w.toBC w.toBC w.toBC (some (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w)))
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  /- the re-check: the stop's rule at the rewritten node, then its rebuild -/
  obtain ⟨N₀, N', hrN₀, hwN, hwP₁⟩ := Write.split hwP
  cases Read.det hrN₀ hrN
  have hfnew : BC.Forgettable D Δ.toBC Γh Α' ins'
      (Value.deadMutBorrow none w.toBC w.toBC w.toBC w.toBC
        (some (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).toBC := by
    simp only [Value.toBC]
    exact .mutBorrow rfl .refl hfc.change_alpha_inside
  have hcnew : BC.Compat D (Value.deadMutBorrow none w.toBC w.toBC w.toBC w.toBC (some (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).toBC
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC := by
    simp only [Value.toBC]
    exact .mutBorrow (α := none) (β := α) (by rfl) rfl hpc.symm .refl
  have hN' := hrule N' (hrebF _ N' hfnew hwN)
    (BC.Compat.fspine_m404B R₁ N (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w) hfs hrY hNkwf _ N' hwN hcnew)
  have hre : ∀ T_d', D.HasTypeDecl T T_d' →
      ∀ (hk'' : k < (T_d'.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC Γh (Value.alphaAt Γh ∅ root Q) f'.toBC
          (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] :=
    fun T_d' hT' hk'' => (hreb N' f' hN' hwP₁ T_d' hT' hk'').toSubtype
  exact ⟨out, f', N', ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P₁ ++ R₁, f', ℓ, α₀, α,
    τ_p_0, τ_p, w, none, w.toBC, w.toBC, hget, hQ, hrK, hwK, hL, hrC, hwP, hhard,
    fun _ => .mutBorrowDeadRight rfl (.emptyDead rfl) (.refl rfl) hforg .refl hcompT, hxwf,
    ⟨Or.inl rfl, hcv, hcv, hcv, hcv, halN⟩, hre, rfl, [], by simp⟩, hwK, hwP, hwP₁, hN'⟩

/-- **A forgetting stop below which a mutable borrow lies along a forgettability-transparent path
    is a DEAD-RIGHT-F step** (round m404B, ESC-WRAP): in the field `k` of a fold anchor
    (`ζ = none`) of a named binding, a node `N` read at `P₁` is forgettable outside an indirection
    at `A₁` (the stop's rule: Subtype-Bot or a Dead-Right rule, `hrule` re-types any rewrite of
    `N` kept forgettable and compatible) and the stop's rebuild (`hreb`) re-checks the field from
    the node's typing. A mutable borrow `Y = MB(ℓ, α₀, α, τ_p_0, τ_p, w)` read at `R₁` below `N`
    along a `Value.FSpine_m404B` path is rewritten into `DMB(∅, c, c, c, c, some Y)` (`c` the view
    of `w`): the result is an `Env.FoldDeadRightAt` when no node on the written path has a hard
    initial lifetime (`hhard`). Round m471B: with its location exposed (`Env.FoldDeadRightAtL_m471B`,
    written exactly at `Q ++ field k :: (P₁ ++ R₁)`). -/
theorem Env.FoldDeadRightAt.of_forgStop_m404B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    {P₁ R₁ : PathElems} {N : Value} {A₁ : BC.LftSet} {t₁ : BC.Ty}
    (hL : vs[k].LoanSpineAlong false (P₁ ++ R₁)) (hrN : Read vs[k] P₁ N)
    (hfN : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) A₁ false N.toBC)
    (hrule : ∀ N' : Value, BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) A₁ false N'.toBC →
      BC.Compat D N'.toBC N.toBC → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) A₁ N'.toBC t₁)
    (hreb : ∀ u v', BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) A₁ u.toBC t₁ → Write vs[k] P₁ u v' →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v'.toBC
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hfs : N.FSpine_m404B R₁) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hrY : Read N R₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hhard : ∀ P' S y, P₁ ++ R₁ = P' ++ S → Read vs[k] P' y → y.hardInitLfts = ∅) :
    ∃ out, Env.FoldDeadRightAtL_m471B D Δ Γ i Ω (Ω.update i out) (Q ++ .field k :: (P₁ ++ R₁)) := by
  obtain ⟨out, -, -, h, -⟩ := Env.FoldDeadRightAt.of_forgStopN_m549B hwf hhw hk hget hQ hrK hL hrN hfN
    hrule hreb hfs hrY hhard
  exact ⟨out, h⟩

/-! ### Splitting a stop: the first mutable borrow below the stop node -/

/-- Proof-only (round m404B): **the first mutable borrow along a loan spine**, reached through a
    `Value.FSpine_m404B` prefix. -/
def Value.FirstMB_m404B (N : Value) (P : PathElems) : Prop :=
  ∃ (R₁ R₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), P = R₁ ++ .deref :: R₂ ∧ N.FSpine_m404B R₁ ∧
    Read N R₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)

/-- **A loan spine meets a mutable borrow, enters a live reservation's content, or is a
    forgettability-transparent path** (round m404B). -/
theorem Value.LoanSpineAlong.firstMB_m404B :
    ∀ (P : PathElems) (N : Value), N.LoanSpineAlong false P →
      N.FirstMB_m404B P ∨
      (∃ (R₁ R₂ : PathElems) (u : Value), P = R₁ ++ .loan :: R₂ ∧ N.FSpine_m404B R₁ ∧
        Read N R₁ u ∧ u.IsLiveRes) ∨
      N.FSpine_m404B P
  | [], _, _ => .inr (.inr trivial)
  | e :: P, N, hP => by
      have lift : ∀ {c : Value}, N.childAt e = some c →
          (∀ {R : PathElems}, c.FSpine_m404B R → N.FSpine_m404B (e :: R)) →
          (c.FirstMB_m404B P ∨
            (∃ (R₁ R₂ : PathElems) (u : Value), P = R₁ ++ .loan :: R₂ ∧ c.FSpine_m404B R₁ ∧
              Read c R₁ u ∧ u.IsLiveRes) ∨ c.FSpine_m404B P) →
          N.FirstMB_m404B (e :: P) ∨
          (∃ (R₁ R₂ : PathElems) (u : Value), e :: P = R₁ ++ .loan :: R₂ ∧ N.FSpine_m404B R₁ ∧
            Read N R₁ u ∧ u.IsLiveRes) ∨ N.FSpine_m404B (e :: P) := by
        intro c hc hst h
        rcases h with ⟨R₁, R₂, ℓ, α₀, α, τ_p_0, τ_p, w, rfl, hs, hr⟩ |
            ⟨R₁, R₂, u, rfl, hs, hr, hu⟩ | hs
        · exact .inl ⟨e :: R₁, R₂, ℓ, α₀, α, τ_p_0, τ_p, w, rfl, hst hs,
            Read.cons_iff.mpr ⟨c, hc, hr⟩⟩
        · exact .inr (.inl ⟨e :: R₁, R₂, u, rfl, hst hs, Read.cons_iff.mpr ⟨c, hc, hr⟩, hu⟩)
        · exact .inr (.inr (hst hs))
      cases N with
      | box w =>
          cases e with
          | deref => exact lift rfl (fun h => h) (Value.LoanSpineAlong.firstMB_m404B P w hP)
          | _ => exact hP.elim
      | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
          cases e with
          | deref => exact .inl ⟨[], P, ℓ, α₀, α, τ_p_0, τ_p, w, rfl, trivial, .base rfl rfl⟩
          | _ => exact hP.elim
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨c, hc, hPc⟩ := hP
              exact lift hc (fun h => ⟨c, hc, h⟩) (Value.LoanSpineAlong.firstMB_m404B P c hPc)
          | _ => exact hP.elim
      | adt T n cn hdr τs vs ηs ζ φ =>
          cases cn with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨c, hc, hPc⟩ := hP
                  exact lift hc (fun h => ⟨c, hc, h⟩) (Value.LoanSpineAlong.firstMB_m404B P c hPc)
              | _ => exact hP.elim
          | false =>
              cases e with
              | _ => exact hP.elim
      | variants T n τs vs V =>
          cases e with
          | field i =>
              obtain ⟨c, hc, hPc⟩ := hP
              exact lift hc (fun h => ⟨c, hc, h⟩) (Value.LoanSpineAlong.firstMB_m404B P c hPc)
          | _ => exact hP.elim
      | fakeMutLoan a w =>
          cases e with
          | loan => exact lift rfl (fun h => h) (Value.LoanSpineAlong.firstMB_m404B P w hP)
          | _ => exact hP.elim
      | shrLoan vis ℓ a w =>
          cases e with
          | loan => exact lift rfl (fun h => h) (Value.LoanSpineAlong.firstMB_m404B P w hP)
          | _ => exact hP.elim
      | ifThenElse s b w τi τ =>
          cases e with
          | ifThenElse => exact lift rfl (fun h => h) (Value.LoanSpineAlong.firstMB_m404B P w hP)
          | _ => exact hP.elim
      | resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs_l =>
          cases res with
          | true =>
              cases e with
              | loan => exact .inr (.inl ⟨[], P, _, rfl, trivial, .base rfl rfl, trivial⟩)
              | _ => exact hP.elim
          | false =>
              cases e with
              | _ => exact hP.elim
      | activatedResBorrow | activatedResLoan =>
          cases e with
          | loan => exact absurd hP.1 Bool.false_ne_true
          | _ => exact hP.elim
      | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
      | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan
      | bot | fnPtr =>
          cases e with
          | _ => exact hP.elim

/-! ### The stops of the activation-site descent, split -/

/-- Proof-only (round m404B): no node at a prefix of `P` (the value itself included) has a hard
    initial lifetime (P37 of a DEAD-RIGHT-F write, `Env.FoldDeadRightAt`). -/
def Value.HardFreeAlong_m404B (v : Value) (P : PathElems) : Prop :=
  ∀ P' S y, P = P' ++ S → Read v P' y → y.hardInitLfts = ∅

/-- Proof-only (round m404B): **the residue of ESC-WRAP**, the stops of `arlDesc_m329A` at which
    no step is derived: the stop at the node `N` read at `P₁` (rest `P₂`), its typing and the
    rebuild of the field, and (i) Subtype-MutableLoan-RightForget at a live lifetime, at the
    reservation itself or strictly above it with no exact `StructAtD` image of the field type
    there (with the image, the node is a realizable RightForget site above the activation site,
    refuted by its outermost clause); (ii) at the
    reservation itself, a reserved-loan target; (iii) a forgetting rule (Subtype-Bot, a Dead-Right
    rule) at a node below which no mutable borrow is reached along a forgettability-transparent
    path (`Value.FirstMB_m404B`) whose written path crosses no node with a hard initial lifetime
    (the path from `N` meets a live reservation's content — the activation site's own, or a
    crossed one — first, or the stop lies below a crossed live reservation). -/
def ArlEscRes_m404B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (v : Value)
    (P : PathElems) (A : BC.LftSet) (t : BC.Ty) : Prop :=
  ∃ (P₁ P₂ : PathElems) (N : Value) (A₁ : BC.LftSet) (t₁ : BC.Ty),
    P = P₁ ++ P₂ ∧ Read v P₁ N ∧ BC.SubtypeTF D Δ Γ A₁ N.toBC t₁ ∧
    (∀ u v', BC.SubtypeTF D Δ Γ A₁ u.toBC t₁ → Write v P₁ u v' →
      BC.SubtypeTF D Δ Γ A v'.toBC t) ∧
    ((∃ (a : Option Lifetime) (τ' : BC.Ty), ¬ BC.LftDead Γ a ∧ t₁ = .mutLoan a τ' ∧
        BC.SubtypeTF D Δ (Γ.killOpt a) A₁ N.toBC τ' ∧ BC.Forgettable D Δ Γ A₁ true N.toBC ∧
        (P₂ = [] ∨ ¬ Value.StructAtD D true v t P₁ (.mutLoan a τ'))) ∨
      (P₂ = [] ∧ ∃ (a b : Option BC.LftVar) (p c f : BC.Ty), t₁ = .resLoan a p c b f) ∨
      (BC.Forgettable D Δ Γ A₁ false N.toBC ∧
        ¬ ∃ (R₁ R₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
          (τ_p_0 τ_p : BC.Ty) (w : Value), P₂ = R₁ ++ .deref :: R₂ ∧ N.FSpine_m404B R₁ ∧
          Read N R₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ v.HardFreeAlong_m404B (P₁ ++ R₁)))

/-- **ESC-WRAP's case split** (round m404B): a stop of the activation-site descent is either a
    forgetting stop with a mutable borrow below it along a forgettability-transparent path on a
    hard-free written path — the data of `Env.FoldDeadRightAt.of_forgStop_m404B` —, or the
    residue `ArlEscRes_m404B`. -/
theorem ArlEsc_m329A.split_m404B {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {v : Value}
    {P : PathElems} {A : BC.LftSet} {t : BC.Ty} (hP : v.LoanSpineAlong false P)
    (h : ArlEsc_m329A D Δ Γ v P A t)
    (hrfx : ∀ (P₁ P₂ : PathElems) (N : Value) (A₁ : BC.LftSet) (a : Option Lifetime) (τ' : BC.Ty),
      P = P₁ ++ P₂ → P₂ ≠ [] → Read v P₁ N → ¬ BC.LftDead Γ a →
      BC.SubtypeTF D Δ (Γ.killOpt a) A₁ N.toBC τ' → BC.Forgettable D Δ Γ A₁ true N.toBC →
      ¬ Value.StructAtD D true v t P₁ (.mutLoan a τ')) :
    (∃ (P₁ R₁ R₂ : PathElems) (N : Value) (A₁ : BC.LftSet) (t₁ : BC.Ty) (ℓ : LoanId)
        (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      P = P₁ ++ (R₁ ++ .deref :: R₂) ∧ Read v P₁ N ∧
      BC.Forgettable D Δ Γ A₁ false N.toBC ∧
      (∀ N' : Value, BC.Forgettable D Δ Γ A₁ false N'.toBC →
        BC.Compat D N'.toBC N.toBC → BC.SubtypeTF D Δ Γ A₁ N'.toBC t₁) ∧
      (∀ u v', BC.SubtypeTF D Δ Γ A₁ u.toBC t₁ → Write v P₁ u v' →
        BC.SubtypeTF D Δ Γ A v'.toBC t) ∧
      N.FSpine_m404B R₁ ∧ Read N R₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      v.HardFreeAlong_m404B (P₁ ++ R₁)) ∨
    ArlEscRes_m404B D Δ Γ v P A t := by
  obtain ⟨P₁, P₂, N, A₁, t₁, rfl, hrN, hsN, hreb, hrule⟩ := h
  /- the forgetting rules re-type a forgettable compatible rewrite -/
  have forg : ∀ (hf : BC.Forgettable D Δ Γ A₁ false N.toBC)
      (hre : ∀ N' : Value, BC.Forgettable D Δ Γ A₁ false N'.toBC →
        BC.Compat D N'.toBC N.toBC → BC.SubtypeTF D Δ Γ A₁ N'.toBC t₁),
      (∃ (P₁' R₁ R₂ : PathElems) (N₀ : Value) (A₀ : BC.LftSet) (t₀ : BC.Ty) (ℓ : LoanId)
          (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
        P₁ ++ P₂ = P₁' ++ (R₁ ++ .deref :: R₂) ∧ Read v P₁' N₀ ∧
        BC.Forgettable D Δ Γ A₀ false N₀.toBC ∧
        (∀ N' : Value, BC.Forgettable D Δ Γ A₀ false N'.toBC →
          BC.Compat D N'.toBC N₀.toBC → BC.SubtypeTF D Δ Γ A₀ N'.toBC t₀) ∧
        (∀ u v', BC.SubtypeTF D Δ Γ A₀ u.toBC t₀ → Write v P₁' u v' →
          BC.SubtypeTF D Δ Γ A v'.toBC t) ∧
        N₀.FSpine_m404B R₁ ∧ Read N₀ R₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        v.HardFreeAlong_m404B (P₁' ++ R₁)) ∨
      ArlEscRes_m404B D Δ Γ v (P₁ ++ P₂) A t := by
    intro hf hre
    by_cases hg : ∃ (R₁ R₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
        (τ_p_0 τ_p : BC.Ty) (w : Value), P₂ = R₁ ++ .deref :: R₂ ∧ N.FSpine_m404B R₁ ∧
        Read N R₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ v.HardFreeAlong_m404B (P₁ ++ R₁)
    · obtain ⟨R₁, R₂, ℓ, α₀, α, τ_p_0, τ_p, w, rfl, hs, hr, hh⟩ := hg
      exact .inl ⟨P₁, R₁, R₂, N, A₁, t₁, ℓ, α₀, α, τ_p_0, τ_p, w, rfl, hrN, hf, hre, hreb, hs,
        hr, hh⟩
    · exact .inr ⟨P₁, P₂, N, A₁, t₁, rfl, hrN, hsN, hreb, .inr (.inr ⟨hf, hg⟩)⟩
  rcases hrule with ⟨τ_b, rfl, hf, hcb, hwb⟩ | ⟨a, τ_p', τ_c', rfl, hd, hf, hpc, hcm⟩ |
      ⟨a, τ', rfl, hd, hf, hcm⟩ | hrf | hres
  · exact forg hf fun N' hf' hc' => .bot rfl rfl hf' (hcb.trans hc'.symm) hwb
  · exact forg hf fun N' hf' hc' => .mutBorrowDeadRight rfl hd hf' hpc (hc'.trans hcm)
  · exact forg hf fun N' hf' hc' => .shrBorrowDeadRight rfl hd hf' (hc'.trans hcm)
  · obtain ⟨a, τ', hd, rfl, hk, hf⟩ := hrf
    by_cases hP₂ : P₂ = []
    · exact .inr ⟨P₁, P₂, N, A₁, _, rfl, hrN, hsN, hreb, .inl ⟨a, τ', hd, rfl, hk, hf, .inl hP₂⟩⟩
    · exact .inr ⟨P₁, P₂, N, A₁, _, rfl, hrN, hsN, hreb, .inl ⟨a, τ', hd, rfl, hk, hf,
        .inr (hrfx P₁ P₂ N A₁ a τ' rfl hP₂ hrN hd hk hf)⟩⟩
  · obtain ⟨hP₂, a, b, p, c, f, ht₁, -⟩ := hres
    exact .inr ⟨P₁, P₂, N, A₁, t₁, rfl, hrN, hsN, hreb, .inr (.inl ⟨hP₂, a, b, p, c, f, ht₁⟩)⟩

/-- One step of a loan spine: the child it enters carries the rest. -/
theorem Value.LoanSpineAlong.child_m404B {act : Bool} {v c : Value} {e : PathElem}
    {P : PathElems} (h : v.LoanSpineAlong act (e :: P)) (hc : v.childAt e = some c) :
    c.LoanSpineAlong act P := by
  cases v with
  | tuple vs =>
      cases e with
      | field i =>
          obtain ⟨w, hw, hP⟩ := h
          simp only [Value.childAt] at hc
          rw [hc] at hw
          cases hw
          exact hP
      | _ => exact h.elim
  | box w =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          exact hc ▸ h
      | _ => exact h.elim
  | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          exact hc ▸ h
      | _ => exact h.elim
  | adt T n cn hd τs vs ηs ζ φ =>
      cases cn with
      | true =>
          cases e with
          | field i =>
              obtain ⟨w, hw, hP⟩ := h
              simp only [Value.childAt] at hc
              rw [hc] at hw
              cases hw
              exact hP
          | _ => exact h.elim
      | false =>
          cases e with
          | _ => exact h.elim
  | variants T n τs vs V =>
      cases e with
      | field i =>
          obtain ⟨w, hw, hP⟩ := h
          simp only [Value.childAt] at hc
          rw [hc] at hw
          cases hw
          exact hP
      | _ => exact h.elim
  | fakeMutLoan a w =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          exact hc ▸ h
      | _ => exact h.elim
  | shrLoan vis ℓ a w =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          exact hc ▸ h
      | _ => exact h.elim
  | resLoan res ℓ a₀ a τp w vis b₀ b τf τs =>
      cases res with
      | true =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              exact hc ▸ h
          | _ => exact h.elim
      | false =>
          cases e with
          | _ => exact h.elim
  | ifThenElse s b w τi τ =>
      cases e with
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at hc
          exact hc ▸ h
      | _ => exact h.elim
  | activatedResBorrow α τ_p β τ_f w =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          exact hc ▸ h.2
      | _ => exact h.elim
  | activatedResLoan α τ_p τ_c β τ_f w =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          exact hc ▸ h.2
      | _ => exact h.elim
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan
  | bot | fnPtr =>
      cases e with
      | _ => exact h.elim

/-- A loan spine through `R ++ P` continues through `P` from the node read at `R`. -/
theorem Value.LoanSpineAlong.suffix_m404B {act : Bool} :
    ∀ (R : PathElems) {v x : Value} {P : PathElems}, v.LoanSpineAlong act (R ++ P) →
      Read v R x → x.LoanSpineAlong act P
  | [], v, x, P, h, hr => by
      cases Read.det hr (.base rfl rfl)
      exact h
  | e :: R, v, x, P, h, hr => by
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      exact Value.LoanSpineAlong.suffix_m404B R (Value.LoanSpineAlong.child_m404B h hc) hcr

end BorrowCheck.LLBCA
