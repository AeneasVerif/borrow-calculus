module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesOrder97

@[expose] public section

/-! # V1-R2: the 7-component order of the realization pass, `openNodesA` LAST (round m375B)

Proof-only (`reports/bc3-wI-m363.md` cp. 2 / 4, gap B1; attacker `reports/bc3-wC-m365.md`: ADOPT
with `openNodesA` appended LAST; `reports/bc3-wI-m368.md`: header neutrality). Inside the content
of an activated reserved loan the `⊥` / WRAP-V rows of a node holding no open mutable borrow change
NONE of the six counts of round m92C's key (`Value.sig6_arl_botWrap_m363I`): `openNodesP_m79C` and
`openNodes_m72D` count `0` at and below an ARL, `openMbCount` ignores MB-free subtrees, and the
three other counts see through `⊥(some _)` / VML. So V1 needs a 7th component:

* `Value.openNodesA_m363I` (port): `openNodesP_m79C` with the ARL TRANSPARENT (VML and `⊥(some _)`
  still wrappers); its write lemmas `Write.openNodesA_add_m375B` (along a folded spine: the old
  node's count is replaced by the new one's) and `Write.openNodesA_eq_m375B` (any path: a node with
  the same count keeps the count); the environment count `Env.openNodesA_m375B`.
* the key `Env.keyA_m375B` = round m92C's key `Env.keyJ_m92C` followed by `Env.openNodesA_m375B`,
  the order `Env.realLtA_m375B` (lexicographic, well founded), the lift
  `Env.realLtJ_m92C.toA_m375B` (every strict step of round m92C stays strict: a decrease in the
  first six components is a decrease of the 7-tuple whatever the 7th does) and the 7th-component
  decrease `Env.realLtA_m375B.of_seventh`;
* order-neutral steps `Env.NeutralA_m375B` (all seven counts kept, e.g. a header retarget:
  `Value.sig7_hdr_m368I`), strict steps `Env.StepLtA_m375B` (with `Env.StepLtJ_m92C.toA_m375B`,
  `Env.StepLtA_m375B.afterNeutral`), and **the pass from a strict cover over the 7-key**,
  `Env.passStrictA_m375B` (round m349I's `Env.passStrict_m349I` re-proved by well-founded
  induction on `Env.realLtA_m375B`);
* the node-level interface for the rows: `Value.sig7_m368I` (the seven counts of a value),
  `Env.counts_update_m375B` (the seven environment counts across a binding update),
  `Env.keyA_update_m375B` (a binding update with the same seven counts keeps the key) and
  `Env.realLtA_update_seventh_m375B` (same first six counts, a lower 7th: strict);
* the value-level facts of the investigators: `Value.sig6_arl_botWrap_m363I` (the gap),
  `Value.openNodesP_arb_botWrap_m363I` (below an ARB the wrap was already strict),
  `Value.openNodesA_arl_botWrap_m363I` (the 7th count is lowered by the wrap),
  `Value.sig7_hdr_m368I` (an ARL header retarget keeps all seven counts; the ARB twin
  `Value.sig7_hdrB_m375B`). -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ## The 7th count: open nodes with activated reserved loans transparent -/

mutual
/-- Proof-only (m363I): **open nodes with activated reserved loans transparent** (VML and
    `⊥(some _)` stay wrappers): the 7th component of the pass key. -/
def Value.openNodesA_m363I : Value → Nat
  | .virtualMutLoan .. | .bot (some _) _ => 0
  | .activatedResLoan _ _ _ _ _ v
  | .resLoan _ _ _ _ _ v _ _ _ _ _ | .mutBorrow _ _ _ _ _ v | .ifThenElse _ _ v _ _ | .var _ v
  | .pinnedMutBorrow _ _ _ _ _ _ v | .cyclicMutBorrow _ _ _ _ _ _ _ v | .fakeMutLoan _ v
  | .shrLoan _ _ _ v | .activatedResBorrow _ _ _ _ v | .cyclicResLoan _ _ _ _ _ _ _ v | .box v
  | .deadMutBorrow _ _ _ _ _ (some v) | .deadShrBorrow _ _ _ (some v) =>
      v.openNodesA_m363I + 1
  | .tuple vs | .adt _ _ _ _ _ vs _ _ _ | .variants _ _ _ vs _ => Values.openNodesA_m363I vs + 1
  | .lit _ _ | .mutLoan .. | .deadMutBorrow _ _ _ _ _ none | .cyclicMutLoan .. | .shrBorrow ..
  | .deadShrBorrow _ _ _ none | .resBorrow .. | .cyclicResBorrow .. | .bot none _
  | .fnPtr .. => 1

/-- The count of a list of values. -/
def Values.openNodesA_m363I : List Value → Nat
  | [] => 0
  | v :: vs => v.openNodesA_m363I + Values.openNodesA_m363I vs
end

/-- Proof-only (round m375B): **a wrapper of the 7th count**: a virtual mutable loan or a `⊥`
    node retaining a value. -/
def Value.IsWrapA_m375B : Value → Prop
  | .virtualMutLoan .. | .bot (some _) _ => True
  | _ => False

theorem Values.openNodesA_set_m375B :
    ∀ {vs : List Value} {i : Nat} {x y : Value}, vs[i]? = some y →
      Values.openNodesA_m363I (vs.set i x) + y.openNodesA_m363I =
        Values.openNodesA_m363I vs + x.openNodesA_m363I
  | [], _, _, _, h => by simp at h
  | v :: vs, 0, x, y, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, Values.openNodesA_m363I]
      omega
  | v :: vs, i + 1, x, y, h => by
      simp only [List.getElem?_cons_succ] at h
      have ih := Values.openNodesA_set_m375B (x := x) h
      simp only [List.set_cons_succ, Values.openNodesA_m363I]
      omega

/-- A node that is not a wrapper counts at least `1`. -/
theorem Value.openNodesA_pos_m375B {v : Value} (h : ¬ v.IsWrapA_m375B) :
    0 < v.openNodesA_m363I := by
  cases v with
  | virtualMutLoan => exact absurd trivial h
  | lit | var | tuple | variants | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow
  | resLoan | activatedResLoan | cyclicResLoan | box | adt | fnPtr | ifThenElse =>
      simp [Value.openNodesA_m363I]
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none => simp [Value.openNodesA_m363I]
      | some w => simp [Value.openNodesA_m363I]
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none => simp [Value.openNodesA_m363I]
      | some w => simp [Value.openNodesA_m363I]
  | bot o _ =>
      cases o with
      | none => simp [Value.openNodesA_m363I]
      | some w => exact absurd trivial h

/-- **A write along a folded spine replaces the 7th count of the old node by the new one's**
    (a folded spine crosses no virtual loan and no `⊥`; it may cross activated nodes, which the
    count does not stop at). -/
theorem Write.openNodesA_add_m375B {w w' nv : Value} {P : PathElems} (hw : Write w P nv w') :
    ∀ {old : Value}, Read w P old → w.FoldedSpineAlong P →
      w'.openNodesA_m363I + old.openNodesA_m363I = w.openNodesA_m363I + nv.openNodesA_m363I := by
  induction hw with
  | base hP hout =>
      intro old hr _
      subst hP hout
      cases Read.det hr (.base rfl rfl)
      omega
  | var hv hP _ _ _ | cyclicMutBorrow hv hP _ _ _ | pinnedMutBorrow hv hP _ _ _
  | virtualMutLoan hv hP _ _ _ | bot hv hP _ _ _ | deadMutBorrow hv hP _ _ _
  | deadShrBorrow hv hP _ _ _ | cyclicResLoan hv hP _ _ _ =>
      intro _ _ hsp
      subst hv hP
      simp [Value.FoldedSpineAlong] at hsp
  | derefBox hv hP hout _ ih | derefMutBorrow hv hP hout _ ih | fakeMutLoan hv hP hout _ ih
  | shrLoan hv hP hout _ ih | activatedResBorrow hv hP hout _ ih
  | activatedResLoan hv hP hout _ ih | ifThenElse hv hP hout _ ih =>
      intro old hr hsp
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      simp only [Value.FoldedSpineAlong] at hsp
      have := ih hrc hsp
      simp only [Value.openNodesA_m363I]
      omega
  | @resLoan v₀ v_n out₀ v_c v'_c res vis ℓ α₀ β₀ α β τ_p τ_f τs projs Pi hv hP hout _ ih =>
      intro old hr hsp
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases res with
      | false => simp [Value.FoldedSpineAlong] at hsp
      | true =>
          simp only [Value.FoldedSpineAlong] at hsp
          have := ih hrc hsp
          simp only [Value.openNodesA_m363I]
          omega
  | @fieldTuple v₀ v_n out₀ v_i v_i' vs i projs Pi hv hi hP hout _ ih =>
      intro old hr hsp
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hi] at hc
      cases hc
      obtain ⟨c', hc', hsp'⟩ := hsp
      rw [hi] at hc'
      cases hc'
      have := ih hrc hsp'
      have hs := Values.openNodesA_set_m375B (x := v_i') hi
      simp only [Value.openNodesA_m363I]
      omega
  | @fieldAdt v₀ v_n out₀ υ_f υ' T n cons αs? τs υs ηs ζ φ f projs Pi hv hf hP hout _ ih =>
      intro old hr hsp
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hf] at hc
      cases hc
      obtain ⟨c', hc', hsp'⟩ := hsp
      rw [hf] at hc'
      cases hc'
      have := ih hrc hsp'
      have hs := Values.openNodesA_set_m375B (x := υ') hf
      simp only [Value.openNodesA_m363I]
      omega
  | @fieldVariants v₀ v_n out₀ υ_f υ' T n τs υs V f projs Pi hv hf hP hout _ ih =>
      intro old hr hsp
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hf] at hc
      cases hc
      obtain ⟨c', hc', hsp'⟩ := hsp
      rw [hf] at hc'
      cases hc'
      have := ih hrc hsp'
      have hs := Values.openNodesA_set_m375B (x := υ') hf
      simp only [Value.openNodesA_m363I]
      omega

/-- **A write of a node with the same 7th count keeps the count**, at any path (below a wrapper
    both sides count `0`). -/
theorem Write.openNodesA_eq_m375B {w w' nv : Value} {P : PathElems} (hw : Write w P nv w') :
    ∀ {old : Value}, Read w P old → nv.openNodesA_m363I = old.openNodesA_m363I →
      w'.openNodesA_m363I = w.openNodesA_m363I := by
  induction hw with
  | base hP hout =>
      intro old hr he
      subst hP hout
      cases Read.det hr (.base rfl rfl)
      exact he
  | virtualMutLoan hv _ hout _ _ =>
      intro _ _ _
      subst hv hout
      simp only [Value.openNodesA_m363I]
  | bot hv _ hout _ _ =>
      intro _ _ _
      subst hv hout
      simp only [Value.openNodesA_m363I]
  | deadMutBorrow hv hP hout _ ih | deadShrBorrow hv hP hout _ ih
  | var hv hP hout _ ih | derefBox hv hP hout _ ih | derefMutBorrow hv hP hout _ ih
  | cyclicMutBorrow hv hP hout _ ih | pinnedMutBorrow hv hP hout _ ih
  | fakeMutLoan hv hP hout _ ih | shrLoan hv hP hout _ ih | activatedResBorrow hv hP hout _ ih
  | activatedResLoan hv hP hout _ ih | resLoan hv hP hout _ ih | cyclicResLoan hv hP hout _ ih
  | ifThenElse hv hP hout _ ih =>
      intro old hr he
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hrc he
      simp only [Value.openNodesA_m363I]
      omega
  | @fieldTuple v₀ v_n out₀ v_i v_i' vs i projs Pi hv hi hP hout _ ih =>
      intro old hr he
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hi] at hc
      cases hc
      have := ih hrc he
      have hs := Values.openNodesA_set_m375B (x := v_i') hi
      simp only [Value.openNodesA_m363I]
      omega
  | @fieldAdt v₀ v_n out₀ υ_f υ' T n cons αs? τs υs ηs ζ φ f projs Pi hv hf hP hout _ ih =>
      intro old hr he
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hf] at hc
      cases hc
      have := ih hrc he
      have hs := Values.openNodesA_set_m375B (x := υ') hf
      simp only [Value.openNodesA_m363I]
      omega
  | @fieldVariants v₀ v_n out₀ υ_f υ' T n τs υs V f projs Pi hv hf hP hout _ ih =>
      intro old hr he
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hf] at hc
      cases hc
      have := ih hrc he
      have hs := Values.openNodesA_set_m375B (x := υ') hf
      simp only [Value.openNodesA_m363I]
      omega

/-- Proof-only (round m375B): the 7th count of an environment. -/
def Env.openNodesA_m375B (Ω : Env) : Nat :=
  (Ω.bindings.map fun q => q.2.openNodesA_m363I).sum

theorem Env.openNodesA_update_m375B {Ω : Env} {i : Nat} {b : BC.Binder} {root out : Value}
    (hget : Ω.bindings[i]? = some (b, root)) :
    Env.openNodesA_m375B (Ω.update i out) + root.openNodesA_m363I =
      Env.openNodesA_m375B Ω + out.openNodesA_m363I := by
  unfold Env.openNodesA_m375B
  rw [Env.bindings_update Ω i out hget]
  exact sum_map_set_m81D (f := fun q : BC.Binder × Value => q.2.openNodesA_m363I) hget

/-! ## The 7-component key and order -/

/-- Proof-only (round m375B): **the key of V1's order**: round m92C's six counts, then the 7th
    count `Env.openNodesA_m375B` (appended LAST, m365C). -/
def Env.keyA_m375B (μ₅ μ₆ : Env → Nat) (Ω : Env) : Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  (Ω.openMbCount, Ω.rlTrueCount, Env.openNodesP_m79C Ω, Env.openNodes_m72D Ω, μ₅ Ω, μ₆ Ω,
    Env.openNodesA_m375B Ω)

/-- Proof-only (round m375B): **the order of the realization pass under V1**: the 7-key,
    lexicographically. -/
def Env.realLtA_m375B (μ₅ μ₆ : Env → Nat) (Ω' Ω : Env) : Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·)
    (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))))))
    (Env.keyA_m375B μ₅ μ₆ Ω') (Env.keyA_m375B μ₅ μ₆ Ω)

/-- The order is well founded. -/
theorem Env.realLtA_m375B.wf (μ₅ μ₆ : Env → Nat) : WellFounded (Env.realLtA_m375B μ₅ μ₆) := by
  have hw : WellFounded (fun (p q : Nat × Nat × Nat × Nat × Nat × Nat × Nat) =>
      Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·)
        (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))))) p q) :=
    (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel
      (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel
        Nat.lt_wfRel)))))).wf
  exact InvImage.wf (Env.keyA_m375B μ₅ μ₆) hw

theorem Env.realLtA_m375B.iff {μ₅ μ₆ : Env → Nat} {Ω' Ω : Env} :
    Env.realLtA_m375B μ₅ μ₆ Ω' Ω ↔ Ω'.openMbCount < Ω.openMbCount ∨
      (Ω'.openMbCount = Ω.openMbCount ∧ (Ω'.rlTrueCount < Ω.rlTrueCount ∨
        (Ω'.rlTrueCount = Ω.rlTrueCount ∧
          (Env.openNodesP_m79C Ω' < Env.openNodesP_m79C Ω ∨
            (Env.openNodesP_m79C Ω' = Env.openNodesP_m79C Ω ∧
              (Env.openNodes_m72D Ω' < Env.openNodes_m72D Ω ∨
                (Env.openNodes_m72D Ω' = Env.openNodes_m72D Ω ∧
                  (μ₅ Ω' < μ₅ Ω ∨ (μ₅ Ω' = μ₅ Ω ∧
                    (μ₆ Ω' < μ₆ Ω ∨ (μ₆ Ω' = μ₆ Ω ∧
                      Env.openNodesA_m375B Ω' < Env.openNodesA_m375B Ω))))))))))) := by
  simp only [Env.realLtA_m375B, Env.keyA_m375B, Prod.lex_def]

/-- **Every decrease of round m92C's order is a decrease of V1's order** (the 7th count is
    appended last). -/
theorem Env.realLtJ_m92C.toA_m375B {μ₅ μ₆ : Env → Nat} {Ω' Ω : Env}
    (h : Env.realLtJ_m92C μ₅ μ₆ Ω' Ω) : Env.realLtA_m375B μ₅ μ₆ Ω' Ω := by
  rw [Env.realLtJ_m92C.iff] at h
  rw [Env.realLtA_m375B.iff]
  rcases h with h | ⟨h1, h | ⟨h2, h | ⟨h3, h | ⟨h4, h | ⟨h5, h⟩⟩⟩⟩⟩
  · exact .inl h
  · exact .inr ⟨h1, .inl h⟩
  · exact .inr ⟨h1, .inr ⟨h2, .inl h⟩⟩
  · exact .inr ⟨h1, .inr ⟨h2, .inr ⟨h3, .inl h⟩⟩⟩
  · exact .inr ⟨h1, .inr ⟨h2, .inr ⟨h3, .inr ⟨h4, .inl h⟩⟩⟩⟩
  · exact .inr ⟨h1, .inr ⟨h2, .inr ⟨h3, .inr ⟨h4, .inr ⟨h5, .inl h⟩⟩⟩⟩⟩

/-- **The 7th component** (the `⊥` / WRAP-V rows inside the content of an activated reserved
    loan, of a node holding no open mutable borrow: the six earlier counts are kept). -/
theorem Env.realLtA_m375B.of_seventh {μ₅ μ₆ : Env → Nat} {Ω' Ω : Env}
    (h1 : Ω'.openMbCount = Ω.openMbCount) (h2 : Ω'.rlTrueCount = Ω.rlTrueCount)
    (h3 : Env.openNodesP_m79C Ω' = Env.openNodesP_m79C Ω)
    (h4 : Env.openNodes_m72D Ω' = Env.openNodes_m72D Ω) (h5 : μ₅ Ω' = μ₅ Ω) (h6 : μ₆ Ω' = μ₆ Ω)
    (h : Env.openNodesA_m375B Ω' < Env.openNodesA_m375B Ω) : Env.realLtA_m375B μ₅ μ₆ Ω' Ω :=
  Env.realLtA_m375B.iff.mpr
    (.inr ⟨h1, .inr ⟨h2, .inr ⟨h3, .inr ⟨h4, .inr ⟨h5, .inr ⟨h6, h⟩⟩⟩⟩⟩⟩)

/-- The key, componentwise. -/
theorem Env.keyA_m375B.ext {μ₅ μ₆ : Env → Nat} {Ω' Ω : Env}
    (h1 : Ω'.openMbCount = Ω.openMbCount) (h2 : Ω'.rlTrueCount = Ω.rlTrueCount)
    (h3 : Env.openNodesP_m79C Ω' = Env.openNodesP_m79C Ω)
    (h4 : Env.openNodes_m72D Ω' = Env.openNodes_m72D Ω) (h5 : μ₅ Ω' = μ₅ Ω)
    (h6 : μ₆ Ω' = μ₆ Ω) (h7 : Env.openNodesA_m375B Ω' = Env.openNodesA_m375B Ω) :
    Env.keyA_m375B μ₅ μ₆ Ω' = Env.keyA_m375B μ₅ μ₆ Ω := by
  simp only [Env.keyA_m375B, h1, h2, h3, h4, h5, h6, h7]

/-- The 7-key determines round m92C's key. -/
theorem Env.keyA_m375B.toJ {μ₅ μ₆ : Env → Nat} {Ω' Ω : Env}
    (h : Env.keyA_m375B μ₅ μ₆ Ω' = Env.keyA_m375B μ₅ μ₆ Ω) :
    Env.keyJ_m92C μ₅ μ₆ Ω' = Env.keyJ_m92C μ₅ μ₆ Ω := by
  simp only [Env.keyA_m375B, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := h
  exact Env.keyJ_m92C.ext h1 h2 h3 h4 h5 h6

/-- The order only reads the key (left). -/
theorem Env.realLtA_m375B.of_key_left {μ₅ μ₆ : Env → Nat} {Ω' Ω₁ Ω : Env}
    (he : Env.keyA_m375B μ₅ μ₆ Ω' = Env.keyA_m375B μ₅ μ₆ Ω₁)
    (h : Env.realLtA_m375B μ₅ μ₆ Ω₁ Ω) : Env.realLtA_m375B μ₅ μ₆ Ω' Ω := by
  unfold Env.realLtA_m375B at h ⊢
  rw [he]
  exact h

/-- The order only reads the key (right): a decrease below a state with the same key. -/
theorem Env.realLtA_m375B.of_key_right {μ₅ μ₆ : Env → Nat} {Ω' Ω₁ Ω : Env}
    (he : Env.keyA_m375B μ₅ μ₆ Ω₁ = Env.keyA_m375B μ₅ μ₆ Ω)
    (h : Env.realLtA_m375B μ₅ μ₆ Ω' Ω₁) : Env.realLtA_m375B μ₅ μ₆ Ω' Ω := by
  unfold Env.realLtA_m375B at h ⊢
  rw [← he]
  exact h

/-! ## Order-neutral steps, strict steps, the pass -/

/-- Proof-only (round m375B): **an order-neutral step of V1's order**: a step of the restricted
    classes keeping the whole 7-key (a header retarget: `Value.sig7_hdr_m368I`). -/
def Env.NeutralA_m375B (μ₅ μ₆ : Env → Nat) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω Ω' : Env) : Prop :=
  Env.RealStepClass_m75D D Δ Γ Ω Ω' ∧ Env.keyA_m375B μ₅ μ₆ Ω' = Env.keyA_m375B μ₅ μ₆ Ω

/-- An order-neutral step of V1's order is order-neutral for round m92C's. -/
theorem Env.NeutralA_m375B.toJ {μ₅ μ₆ : Env → Nat} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.NeutralA_m375B μ₅ μ₆ D Δ Γ Ω Ω') : Env.NeutralJ_m92C μ₅ μ₆ D Δ Γ Ω Ω' :=
  ⟨h.1, Env.keyA_m375B.toJ h.2⟩

/-- A step of round m92C's neutral kind that also keeps the 7th count is neutral for V1's order. -/
theorem Env.NeutralJ_m92C.toA_m375B {μ₅ μ₆ : Env → Nat} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.NeutralJ_m92C μ₅ μ₆ D Δ Γ Ω Ω')
    (h7 : Env.openNodesA_m375B Ω' = Env.openNodesA_m375B Ω) :
    Env.NeutralA_m375B μ₅ μ₆ D Δ Γ Ω Ω' := by
  obtain ⟨hcl, hk⟩ := h
  simp only [Env.keyJ_m92C, Prod.mk.injEq] at hk
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hk
  exact ⟨hcl, Env.keyA_m375B.ext h1 h2 h3 h4 h5 h6 h7⟩

/-- **A chain of order-neutral steps of V1's order** keeps `Env.RealState_m68D`, the relation to
    the start and the 7-key, and is empty or a composite restricted step. -/
theorem Env.neutralChainA_m375B {μ₅ μ₆ : Env → Nat} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ : Env} (hs : Env.RealState_m68D D Δ Γ Ω)
    (h : Relation.ReflTransGen (Env.NeutralA_m375B μ₅ μ₆ D Δ Γ) Ω Ω₁) :
    Env.RealState_m68D D Δ Γ Ω₁ ∧ Env.RealRel_m68D Ω Ω₁ ∧
      (Ω₁ = Ω ∨ Relation.TransGen (Env.RealStepClass_m75D D Δ Γ) Ω Ω₁) ∧
      Env.keyA_m375B μ₅ μ₆ Ω₁ = Env.keyA_m375B μ₅ μ₆ Ω := by
  induction h with
  | refl => exact ⟨hs, Env.RealRel_m68D.refl Ω, .inl rfl, rfl⟩
  | tail _ hst ih =>
      obtain ⟨hs₁, hrel₁, hor, hk⟩ := ih
      obtain ⟨hcl, he⟩ := hst
      obtain ⟨-, hs₂, hrel₂⟩ := hcl.realStep hs₁
      refine ⟨hs₂, hrel₁.trans hrel₂, ?_, he.trans hk⟩
      rcases hor with rfl | htg
      · exact .inr (.single hcl)
      · exact .inr (.tail htg hcl)

/-- Proof-only (round m375B): **a strict step of V1's order**: a composite step of the restricted
    classes lowering the 7-key. -/
def Env.StepLtA_m375B (μ₅ μ₆ : Env → Nat) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω : Env) : Prop :=
  ∃ Ω', Relation.TransGen (Env.RealStepClass_m75D D Δ Γ) Ω Ω' ∧ Env.realLtA_m375B μ₅ μ₆ Ω' Ω

/-- **Every strict step of round m92C is a strict step of V1's order.** -/
theorem Env.StepLtJ_m92C.toA_m375B {μ₅ μ₆ : Env → Nat} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (h : Env.StepLtJ_m92C μ₅ μ₆ D Δ Γ Ω) : Env.StepLtA_m375B μ₅ μ₆ D Δ Γ Ω := by
  obtain ⟨Ω', hst, hlt⟩ := h
  exact ⟨Ω', hst, hlt.toA_m375B⟩

/-- **A strict step after a chain of order-neutral steps is a strict step** (G1b-INT: the
    neutral header retarget S1, then the in-content row S2, `reports/bc3-wI-m368.md`). -/
theorem Env.StepLtA_m375B.afterNeutral {μ₅ μ₆ : Env → Nat} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ : Env} (hs : Env.RealState_m68D D Δ Γ Ω)
    (hch : Relation.ReflTransGen (Env.NeutralA_m375B μ₅ μ₆ D Δ Γ) Ω Ω₁)
    (h : Env.StepLtA_m375B μ₅ μ₆ D Δ Γ Ω₁) : Env.StepLtA_m375B μ₅ μ₆ D Δ Γ Ω := by
  obtain ⟨-, -, hor, hk⟩ := Env.neutralChainA_m375B hs hch
  obtain ⟨Ω', hst, hlt⟩ := h
  refine ⟨Ω', ?_, hlt.of_key_right hk⟩
  rcases hor with rfl | htg
  · exact hst
  · exact htg.trans hst

/-- **The pass from a strict cover over V1's order, for ANY goal `G`** (round m349I's
    `Env.passStrict_m349I` re-proved by well-founded induction on `Env.realLtA_m375B`): each
    composite step keeps the EC `sim_inv`, the relation and the side invariant, and lowers the
    7-key. -/
theorem Env.passStrictA_m375B {μ₅ μ₆ : Env → Nat} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (G I : Env → Prop) (hkeep : Env.RealStepKeeps_m76D D Δ Γ)
    (hI : ∀ Ω Ω', Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω →
      Env.RealStepClass_m75D D Δ Γ Ω Ω' → I Ω')
    (hcov : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω → Env.RealRel_m68D Ω₀ Ω → ¬ G Ω →
      Env.StepLtA_m375B μ₅ μ₆ D Δ Γ Ω) :
    ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω → Env.RealRel_m68D Ω₀ Ω →
      ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧
        Env.RealRel_m68D Ω₀ Ω' ∧ G Ω' ∧ I Ω' := by
  intro Ω
  induction Ω using (Env.realLtA_m375B.wf μ₅ μ₆).induction with
  | _ Ω ih =>
      intro hinvΩ hi hrel
      by_cases hg : G Ω
      · exact ⟨Ω, .refl, hinvΩ, hrel, hg, hi⟩
      · obtain ⟨Ω₁, hst, hlt⟩ := hcov Ω hinvΩ hi hrel hg
        obtain ⟨hr, hinv₁, hrel₁, hi₁⟩ := hkeep.transGenI_m92C hI hst hinvΩ hi
        obtain ⟨Ω₂, hr₂, hinv₂, hrel₂, hg₂, hi₂⟩ := ih Ω₁ hlt hinv₁ hi₁ (hrel.trans hrel₁)
        exact ⟨Ω₂, hr.trans hr₂, hinv₂, hrel₂, hg₂, hi₂⟩

/-! ## The node-level interface: the seven counts of a value -/

/-- The six counts of a value, in the order of round m92C's key (at `μ₅ := foldedCnt`,
    `μ₆ := visShr`). -/
def Value.sig6_m363I (v : Value) : Nat × Nat × Nat × Nat × Nat × Nat :=
  (v.openMbCount, v.rlTrueCount, v.openNodesP_m79C, v.openNodes_m72D, v.foldedCnt_m81D,
    v.visShr_m81D)

/-- The seven counts of a value, in the order of V1's key (m363I / m365C: `openNodesA` LAST). -/
def Value.sig7_m368I (v : Value) : Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  (v.openMbCount, v.rlTrueCount, v.openNodesP_m79C, v.openNodes_m72D, v.foldedCnt_m81D,
    v.visShr_m81D, v.openNodesA_m363I)

/-- A binding update replaces a per-binding count of the old value by the new one's. -/
theorem Env.sum_update_m375B (f : Value → Nat) {Ω : Env} {i : Nat} {b : BC.Binder}
    {root out : Value} (hget : Ω.bindings[i]? = some (b, root)) :
    ((Ω.update i out).bindings.map fun q => f q.2).sum + f root =
      (Ω.bindings.map fun q => f q.2).sum + f out := by
  rw [Env.bindings_update Ω i out hget]
  exact sum_map_set_m81D (f := fun q : BC.Binder × Value => f q.2) hget

/-- The seven environment counts across a binding update. -/
theorem Env.counts_update_m375B {Ω : Env} {i : Nat} {b : BC.Binder} {root out : Value}
    (hget : Ω.bindings[i]? = some (b, root)) :
    (Ω.update i out).openMbCount + root.openMbCount = Ω.openMbCount + out.openMbCount ∧
      (Ω.update i out).rlTrueCount + root.rlTrueCount = Ω.rlTrueCount + out.rlTrueCount ∧
      Env.openNodesP_m79C (Ω.update i out) + root.openNodesP_m79C =
        Env.openNodesP_m79C Ω + out.openNodesP_m79C ∧
      Env.openNodes_m72D (Ω.update i out) + root.openNodes_m72D =
        Env.openNodes_m72D Ω + out.openNodes_m72D ∧
      Env.foldedCnt_m81D (Ω.update i out) + root.foldedCnt_m81D =
        Env.foldedCnt_m81D Ω + out.foldedCnt_m81D ∧
      Env.visShr_m81D (Ω.update i out) + root.visShr_m81D =
        Env.visShr_m81D Ω + out.visShr_m81D ∧
      Env.openNodesA_m375B (Ω.update i out) + root.openNodesA_m363I =
        Env.openNodesA_m375B Ω + out.openNodesA_m363I :=
  ⟨Env.sum_update_m375B Value.openMbCount hget, Env.sum_update_m375B Value.rlTrueCount hget,
    Env.openNodesP_update_m79C hget, Env.openNodes_update_m72D hget,
    Env.sum_update_m375B Value.foldedCnt_m81D hget, Env.sum_update_m375B Value.visShr_m81D hget,
    Env.openNodesA_update_m375B hget⟩

/-- **A binding update with the same seven counts keeps V1's key** (the Env level of a neutral
    step: e.g. a header retarget, `Value.sig7_hdr_m368I`, lifted by a count-preserving write). -/
theorem Env.keyA_update_m375B {Ω : Env} {i : Nat} {b : BC.Binder} {root out : Value}
    (hget : Ω.bindings[i]? = some (b, root)) (he : out.sig7_m368I = root.sig7_m368I) :
    Env.keyA_m375B Env.foldedCnt_m81D Env.visShr_m81D (Ω.update i out) =
      Env.keyA_m375B Env.foldedCnt_m81D Env.visShr_m81D Ω := by
  simp only [Value.sig7_m368I, Prod.mk.injEq] at he
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := he
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := Env.counts_update_m375B (out := out) hget
  exact Env.keyA_m375B.ext (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)

/-- **A binding update with the same first six counts and a lower 7th count is strict for V1's
    order** (the Env level of the in-content `⊥` / WRAP-V rows of an MB-free node). -/
theorem Env.realLtA_update_seventh_m375B {Ω : Env} {i : Nat} {b : BC.Binder} {root out : Value}
    (hget : Ω.bindings[i]? = some (b, root)) (he : out.sig6_m363I = root.sig6_m363I)
    (hlt : out.openNodesA_m363I < root.openNodesA_m363I) :
    Env.realLtA_m375B Env.foldedCnt_m81D Env.visShr_m81D (Ω.update i out) Ω := by
  simp only [Value.sig6_m363I, Prod.mk.injEq] at he
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := he
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := Env.counts_update_m375B (out := out) hget
  exact Env.realLtA_m375B.of_seventh (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)

/-! ## The value-level facts (m363I, m368I) -/

/-- **The gap (proved, m363I)**: wrapping the WHOLE content of an activated reserved loan into
    `⊥(some c, τ)` — the burial the `⊥` row performs — leaves all six counts of round m92C's key
    unchanged when the content holds no open mutable borrow. -/
theorem Value.sig6_arl_botWrap_m363I (α β : Option Lifetime) (τp τc τf τ : BC.Ty) (c : Value)
    (hmb : c.openMbCount = 0) :
    (Value.activatedResLoan α τp τc β τf (.bot (some c) τ)).sig6_m363I =
      (Value.activatedResLoan α τp τc β τf c).sig6_m363I := by
  simp [Value.sig6_m363I, Value.openMbCount, Value.rlTrueCount, Value.openNodesP_m79C,
    Value.openNodes_m72D, Value.foldedCnt_m81D, Value.visShr_m81D, hmb]

/-- The same wrap below an activated reserved BORROW lowers `openNodesP` (an ARB is no wrapper). -/
theorem Value.openNodesP_arb_botWrap_m363I (α β : Option Lifetime) (τp τf τ : BC.Ty) (c : Value)
    (hpos : 0 < c.openNodesP_m79C) :
    (Value.activatedResBorrow α τp β τf (.bot (some c) τ)).openNodesP_m79C <
      (Value.activatedResBorrow α τp β τf c).openNodesP_m79C := by
  simp only [Value.openNodesP_m79C]
  omega

/-- **The 7th component is lowered by the burial** (proved, m363I): the same wrap strictly lowers
    `openNodesA` whenever the content is not itself a wrapper. -/
theorem Value.openNodesA_arl_botWrap_m363I (α β : Option Lifetime) (τp τc τf τ : BC.Ty)
    (c : Value) (hpos : 0 < c.openNodesA_m363I) :
    (Value.activatedResLoan α τp τc β τf (.bot (some c) τ)).openNodesA_m363I <
      (Value.activatedResLoan α τp τc β τf c).openNodesA_m363I := by
  simp only [Value.openNodesA_m363I]
  omega

/-- **Header neutrality (proved, m368I)**: retargeting the header future of an activated reserved
    loan (G1b-INT's step S1) keeps all seven counts of the node, for any header and content (the
    counts never read a header). -/
theorem Value.sig7_hdr_m368I (α β : Option Lifetime) (τp τc τf τf'' : BC.Ty) (c : Value) :
    (Value.activatedResLoan α τp τc β τf'' c).sig7_m368I =
      (Value.activatedResLoan α τp τc β τf c).sig7_m368I := by
  simp [Value.sig7_m368I, Value.openMbCount, Value.rlTrueCount, Value.openNodesP_m79C,
    Value.openNodes_m72D, Value.foldedCnt_m81D, Value.visShr_m81D, Value.openNodesA_m363I]

/-- Header neutrality, the ARB twin (round m375B): an activated reserved borrow with another
    header keeps all seven counts. -/
theorem Value.sig7_hdrB_m375B (α α' β β' : Option Lifetime) (τp τp' τf τf' : BC.Ty) (c : Value) :
    (Value.activatedResBorrow α' τp' β' τf' c).sig7_m368I =
      (Value.activatedResBorrow α τp β τf c).sig7_m368I := by
  simp [Value.sig7_m368I, Value.openMbCount, Value.rlTrueCount, Value.openNodesP_m79C,
    Value.openNodes_m72D, Value.foldedCnt_m81D, Value.visShr_m81D, Value.openNodesA_m363I]

end BorrowCheck.LLBCA

end
