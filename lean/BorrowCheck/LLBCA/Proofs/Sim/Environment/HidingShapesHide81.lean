module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesFold76
public import BorrowCheck.LLBCA.Proofs.Typing.HideSubsumed
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesOrder97

@[expose] public section

/-! # "Hide, then unfold": the nested-fold first halves without an index premise (round m81D)

Proof-only (`reports/bc3-wD-m81.md`). Round m76D left the in-place unfold of a nested fold `N`
with the premise `hNt`: `N`'s own field typing **at the target-side index** of the descent
(`Env.descRTSFirst_m76D`). This file gives the producers of `hNt`.

* **From the empty index** (the common case): BC's Fold types the fields at `∅`, so a nested fold
  created by Reorg-Fold has its fields typed at `∅` (`Value.FoldedFieldsLocal`), hence at every
  index: `Value.FoldedFieldsLocal.hNt_m81D`, `Env.descRTSFirst_atEmpty_m81D`,
  `Env.descRTAFirst_atEmpty_m81D`. No hide is needed (crates O1P, O2P).
* **The hide step** (`Env.realHideShr_m81D`): a visible shared loan read at a loan spine of a
  current-frame folded field, whose lifetime is below a live member of the local index
  (`Value.alphaAt`), is hidden by a **neutral step** (`Env.NeutralStep_m76D`). The re-check of
  the field needs no inversion of the fold's typing: the BC view only goes down
  (`Write.hide_image`). The step keeps the three components of `Env.realLt3_m72D` and lowers the
  number of visible shared loans (`Env.visShr_m81D`), so no chain of hides is infinite.
* **The round trip through the unfold** (`Env.descRTAFirst_m81D`): the rule `adtStructAdt` at a
  nested fold is realized by the in-place unfold, the constructed node being related to the
  target by Subtype-Cons-Adt (not written in round m76D).
* **The order** (round m97D, the port U1/U2 of `reports/bc3-wC-m92.md`): the hide and the
  in-place unfold are steps of the pass over round m92C's order at round m81D's two counts
  (`Env.lt6_m97D`, `HidingShapesOrder97.lean`, where the counts now live): the in-place unfold
  lowers the number of folded nodes (`Env.descUnfoldFirstJ_m97D`), the hide the number of visible
  shared loans (`Env.realHideShr_ltJ_m97D`); neither needs a row after it. (Round m81D's measure
  `Env.realLt5_m81D` and its hidden phase are deleted: superseded by the order and by round
  m89A's hidden coverage `Env.hiddenCoverL_m89A`.)
* **The residual obligation** (`Env.HideNt_m81D`, a definition, not proved in general): at a
  folded structure, for every index, its fields are typed there or a step of the pass exists. It
  follows from its plain form `Env.NoCoveredTyped_m81D` (no covered visible shared loan in the
  fields ⇒ typed at every index; `Env.hideNt_of_noCoveredTyped_m81D`), which holds when the folds
  are typed at `∅` (`Env.noCoveredTyped_of_atEmpty_m81D`). The consumers
  `Env.foldStructStepJ_m97D` (Subtype-Adt-Struct) and `Env.foldStructAdtStepJ_m97D` (round trip,
  Subtype-Adt at a structure) turn it into a step of the pass at a descent node, with or without
  the `⊥` closure. Round m104D: the consumers, the unfold and the root read are generic in the
  kind `b` of the loan path (inside reserved content too; the unfold is
  `Env.realNestedUnfoldB_m104D`, an `Env.FoldFieldRewrite` along a loan spine). -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## The node-level hide -/

/-- **Hiding a covered shared loan is a value subtyping** (Subtype-SharedLoan with `vis' = false`,
    the content unchanged), for every loan set. -/
theorem Value.hideShr_subtype_m81D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {ℓ : LoanId} {α : Option Lifetime} {w : Value}
    (hα : BC.LftDead Γ α ∨ ∃ γ ∈ Α, BC.LftLe Γ α γ) :
    Subtype D Δ Γ Α Λ (.shrLoan true ℓ α w) (.shrLoan false ℓ α w) :=
  .shrLoan rfl rfl BC.LftLe.refl (fun _ => hα) (.refl rfl)

/-- The borrows read in the hidden loan are read in the visible one. -/
theorem Value.hideShr_reads_m81D {ℓ : LoanId} {α : Option Lifetime} {w : Value} {R : PathElems}
    {y : Value} (hr : Read (.shrLoan false ℓ α w) R y) :
    ((∀ ℓ' a₀ a p0 p w', y ≠ .mutBorrow ℓ' a₀ a p0 p w') ∧
      (∀ ℓ' a₀ t₀ a t, y ≠ .shrBorrow ℓ' a₀ t₀ a t)) ∨
      ∃ R', Read (.shrLoan true ℓ α w) R' y := by
  cases R with
  | nil =>
      cases Read.det hr (.base rfl rfl)
      exact .inl ⟨fun _ _ _ _ _ _ h => (nomatch h), fun _ _ _ _ _ h => (nomatch h)⟩
  | cons e R =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inr ⟨.loan :: R, Read.cons_iff.mpr ⟨_, by simp [Value.childAt], hrc⟩⟩
      | var | deref | field | cycle | bot | ifThenElse => simp [Value.childAt] at hc


/-! ## The hide as a neutral step -/

/-- **The node of a loan spine of a current-frame folded field is well formed and valid at its
    index** (`Env.nestedNode_wf_m75D` for a loan spine `Value.LoanSpineAlong`). -/
theorem Env.spineNode_wf_m81D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {Q : PathElems} {N : Value}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsQ : vs[k].LoanSpineAlong false Q) (hrN : Read vs[k] Q N) :
    N.WellFormed D Δ (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] Q) ∧
      N.AllValidLifetimes (Env.hctx Γ Ω) ∧ N.HiddenLive (Env.hctx Γ Ω) := by
  have hwf := hs.1
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: Q) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine Q hsQ⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrN⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hnwf
  have hrAll : Read root (Q₀ ++ .field k :: Q) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  exact ⟨hnwf,
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll,
    (EnvRead.base (π := ⟨i, Q₀ ++ .field k :: Q⟩) hl hrAll).hiddenLive_hctx Γ⟩

/-- **The hide of a covered visible shared loan of a current-frame folded field is a neutral
    step** (proved, round m81D). In the field `k` of the folded value `K` read at the folded spine
    `Q₀` of the current binding `i`, the visible shared loan read at the loan spine `P` has its
    lifetime below a live member of its local index (`Value.alphaAt`): replacing it by the hidden
    loan is an `Env.FoldFieldRewrite` meeting the side conditions of the class `rewriteK` and
    keeping the three counts of the measure. The field re-check is `K`'s own field typing after
    `Write.hide_image` (the BC view only goes down): **no inversion of `K`'s typing is needed**.
    Afterwards the hidden loan is read at the same path. Round m493B: under R10.3 the same
    argument at `∅` (R10.3's own field typing, `Env.foldTyping_ff_m490B`) gives the step's R10.3
    data. -/
theorem Env.realHideShr_m81D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {P : PathElems} {ℓ : LoanId}
    {α : Option Lifetime} {w : Value}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].LoanSpineAlong false P) (hrN : Read vs[k] P (.shrLoan true ℓ α w))
    (hcov : ∃ γ ∈ Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P,
      BC.LftLe (Env.hctx Γ Ω) α γ ∧ ¬ BC.LftDead (Env.hctx Γ Ω) γ) :
    ∃ Ω', Env.NeutralStep_m76D D Δ Γ Ω Ω' ∧
      Env.FoldFieldRewrite D Δ Γ (.shrLoan true ℓ α w) (.shrLoan false ℓ α w) Ω Ω' ∧
      ∃ (root' : Value), Ω'.bindings[i]? = some (.named x, root') ∧
        Read root' (Q₀ ++ .field k :: P) (.shrLoan false ℓ α w) := by
  have hwf := hs.1
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  obtain ⟨hNwf, hNal, hNhl⟩ := Env.spineNode_wf_m81D hs hget hQ₀ hrK hk hP hrN
  obtain ⟨γ, hγ, hle, hnd⟩ := hcov
  obtain ⟨f', hwP⟩ := read_write_exists hrN (.shrLoan false ℓ α w)
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  obtain ⟨T_d, hT, -, -, -, -, -, -, hlen, -, hty, hvs, -⟩ := hwfK
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen hty
  have hsw : vs[k].WeakWellFormed D Δ := (Values.WellFormed.get hvs k hk).weak hD
  have hwHL : w.HiddenLive (Env.hctx Γ Ω) := fun η hη => hNhl η (by
    simpa [Value.hidden] using hη)
  have hFR : Env.FoldFieldRewrite D Δ Γ (.shrLoan true ℓ α w) (.shrLoan false ℓ α w) Ω
      (Ω.update i out) :=
    ⟨i, x, root, out, Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', hcur, hget, hQ₀, hrK, hwK,
      hP, hrN, hwP, fun _ => Value.hideShr_subtype_m81D (.inr ⟨γ, hγ, hle⟩),
      hNwf.hideSubsumed (.inr ⟨γ, hγ, hle, hnd⟩) hwHL,
      by simpa [Value.AllValidLifetimes] using hNal,
      fun T_d' hT' hk' => by
        cases hT.unique hT'
        exact BC.SubtypeM.trans (Write.hide_image hrN hwP hsw _ _) (hty trivial k hk hk'), rfl⟩
  refine ⟨_, hFR.neutral_m76D (fun hr => Value.hideShr_reads_m81D hr)
    (fun {Γa} => ⟨fun h => by simpa [Value.AnchorsDead] using h,
      fun h => by simpa [Value.AnchorsContained] using h⟩)
    (fun r hr => by simpa [Value.resFalseLoans] using hr)
    Value.MbFoldBack_m119D.shrLoan_m119D
    (by simp [Value.openMbCount]) (by simp [Value.rlTrueCount]) (by simp [Value.openNodes_m72D])
    (fun hff => Env.stepFF_of_write_m493B hk hget hrK hP hrN
      (Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK) rfl
      (fun hN => by simpa only [Value.FFAR] using hN) fun f'' hwP'' T_d' hT' hk' =>
        BC.SubtypeM.trans (Write.hide_image hrN hwP'' hsw _ _)
          (Env.foldTyping_ff_m490B hff i x root Q₀ T n αs θ₀ τs vs ηs φ T_d' hget hQ₀ hrK hT' k
            hk hk')),
    hFR, out, ?_, ?_⟩
  · rw [Env.bindings_update Ω i out hget]
    simp [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1]
  · exact (Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP)
      hwK).readback

/-- **S2 (hide) — the hide of a covered visible shared loan is a step of the pass** (proved,
    round m97D; was `Env.realHideShr_lt5_m81D`): it keeps the first five components of the order
    (round m79C's count by `Env.FoldFieldRewrite.openNodesP_hide_m92C`) and lowers the number of
    visible shared loans. -/
theorem Env.realHideShr_ltJ_m97D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {P : PathElems} {ℓ : LoanId}
    {α : Option Lifetime} {w : Value}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hP : vs[k].LoanSpineAlong false P) (hrN : Read vs[k] P (.shrLoan true ℓ α w))
    (hcov : ∃ γ ∈ Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] P,
      BC.LftLe (Env.hctx Γ Ω) α γ ∧ ¬ BC.LftDead (Env.hctx Γ Ω) γ) :
    Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω := by
  obtain ⟨Ω', hst, hfr, -⟩ := Env.realHideShr_m81D hs hcur hget hQ₀ hrK hk hP hrN hcov
  have hv := Value.visShr_hide_m81D (ℓ := ℓ) (α := α) (w := w)
  exact hst.decSixth_m97D hfr
    (by rw [Value.openNodesP_shrLoan_m92C, Value.openNodesP_shrLoan_m92C])
    (by simp only [Value.foldedCnt_m81D]) (by omega)

/-! ## `hNt` from the empty index -/

/-- **A fold whose fields are typed at the empty index has them typed at every index**
    (`BC.AlphaRetarget.empty`): the premise `hNt` of `Env.descRTSFirst_m76D` for a fold created by
    Reorg-Fold (BC's Fold types the fields at `∅`). -/
theorem Value.FoldedFieldsLocal.hNt_m81D {Δ : TyVarCtx} {Γ : BC.LftCtx} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool}
    (h : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedFieldsLocal D Δ Γ)
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d) (Α : BC.LftSet) (k : Nat) (hk : k < vs.length)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) :
    BC.Subtype D Δ.toBC Γ Α vs[k].toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
  have h0 := h T n αs θ₀ τs vs ηs none φ T_d rfl hT k hk hk'
  rw [BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)] at h0
  exact HasType.retarget h0 BC.AlphaRetarget.empty

/-- **Subtype-Adt-Struct at a nested fold typed at the empty index: the first half with no index
    premise** (proved; `Env.descRTSFirst_m76D` with `hNt` discharged). `hN0` is `N`'s own field
    typing at `∅` (`Value.FoldedFieldsLocal`, through `Value.FoldedFieldsLocal.hNt_m81D`). -/
theorem Env.descRTSFirst_atEmpty_m81D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {Rrest : PathElems}
    {π : List HStep_m61D} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    {T₂ : String} {αs₂ : List (Option Lifetime)} {θ₂ : BC.Ty}
    {τs₂ τs' υs : List BC.Ty} {ws : List Value} {φ₂ : Bool}
    (hst : Env.DescState_m73D D Δ Γ Ω i F P a u R R'
      (.adt T₂ 0 false (some (αs₂, θ₂)) τs₂ ws [] none φ₂) Rrest π (.cons T₂ 0 τs' υs) Αn Γw)
    {T_d₂ : BC.TypeDecl} (hT₂ : D.HasTypeDecl T₂ T_d₂) (hex : T_d₂.ctorExists 0 = [])
    (hlenτ : τs₂.length = τs'.length)
    (hc : ∀ j (hj : j < τs₂.length), BC.Compat D τs₂[j] (τs'[j]'(hlenτ ▸ hj)))
    (hwT' : ∀ j (hj : j < τs'.length), BC.Ty.WellFormed D Δ.toBC τs'[j])
    (hlenυ : (T_d₂.fieldTypes 0 αs₂ τs₂).length = υs.length)
    (hfl : ∀ k (hk : k < (T_d₂.fieldTypes 0 αs₂ τs₂).length),
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (T_d₂.fieldTypes 0 αs₂ τs₂)[k] (υs[k]'(hlenυ ▸ hk)))
    (hlenw : ws.length = (T_d₂.fieldTypes 0 αs₂ τs₂).length)
    (hN0 : ∀ j (hj : j < ws.length),
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ ws[j].toBC
        ((T_d₂.fieldTypes 0 αs₂ τs₂)[j]'(hlenw ▸ hj)))
    (hcf : ∀ j (hj : j < ws.length)
      (hj' : j < (T_d₂.fieldTypes 0 (List.replicate T_d₂.lifetimes.length none) τs').length),
      BC.Compat D ws[j].toBC
        (T_d₂.fieldTypes 0 (List.replicate T_d₂.lifetimes.length none) τs')[j]) :
    ∃ Ω₁, Env.NeutralStep_m76D D Δ Γ Ω Ω₁ ∧ ∃ (root' : Value),
      Ω₁.bindings[i]? = some (.named F.x, root') ∧
      Read root' (F.Q₀ ++ .field F.k :: R) (.adt T₂ 0 true none τs' ws [] none false) :=
  Env.descRTSFirst_m76D hs F hst hT₂ hex hlenτ hc hwT' hlenυ hfl hlenw
    (fun j hj => BC.Subtype.retarget_alpha (hN0 j hj) BC.AlphaRetarget.empty) hcf

/-! ## The round trip through the unfold -/

/-- **The round trip `adtStructAdt` at a nested fold: the first half through the in-place unfold**
    (proved, round m81D; not written in round m76D). The relation at the node is `adtStructAdt` to
    `t = T₂⟨αs₂', τs₂'⟩` (its premises given); the unfold to the annotations `τs₂'` relates to `t`
    by Subtype-Cons-Adt, whose field premises are `N`'s own field typing at the target-side index
    (`hNt`) followed by the rule's field premises. The header retarget is not used: its premise
    `hfld` is false at crate O1 of round m76D. -/
theorem Env.descRTAFirst_m81D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {Rrest : PathElems}
    {π : List HStep_m61D} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    {T₂ : String} {αs₂ αs₂' : List (Option Lifetime)} {θ₂ : BC.Ty}
    {τs₂ τs₂' : List BC.Ty} {ws : List Value} {φ₂ : Bool}
    (hst : Env.DescState_m73D D Δ Γ Ω i F P a u R R'
      (.adt T₂ 0 false (some (αs₂, θ₂)) τs₂ ws [] none φ₂) Rrest π
      (.adt T₂ (αs₂'.map BC.LftVar.ofOpt) τs₂') Αn Γw)
    {T_d₂ : BC.TypeDecl} (hT₂ : D.HasTypeDecl T₂ T_d₂) (hex : T_d₂.ctorExists 0 = [])
    (hn : 0 < T_d₂.constructors.length)
    (hτ' : τs₂'.length = T_d₂.typeVars.length) (hα' : αs₂'.length = T_d₂.lifetimes.length)
    (hlenτ : τs₂.length = τs₂'.length)
    (hc : ∀ j (hj : j < τs₂.length), BC.Compat D τs₂[j] (τs₂'[j]'(hlenτ ▸ hj)))
    (hwT' : ∀ j (hj : j < τs₂'.length), BC.Ty.WellFormed D Δ.toBC τs₂'[j])
    (hlenf : (T_d₂.fieldTypes 0 αs₂ τs₂).length = (T_d₂.fieldTypes 0 αs₂' τs₂').length)
    (hfl : ∀ k (hk : k < (T_d₂.fieldTypes 0 αs₂ τs₂).length),
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (T_d₂.fieldTypes 0 αs₂ τs₂)[k]
        ((T_d₂.fieldTypes 0 αs₂' τs₂')[k]'(hlenf ▸ hk)))
    (hlenw : ws.length = (T_d₂.fieldTypes 0 αs₂ τs₂).length)
    (hNt : ∀ j (hj : j < ws.length),
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Αn ws[j].toBC
        ((T_d₂.fieldTypes 0 αs₂ τs₂)[j]'(hlenw ▸ hj)))
    (hcf : ∀ j (hj : j < ws.length)
      (hj' : j < (T_d₂.fieldTypes 0 (List.replicate T_d₂.lifetimes.length none) τs₂').length),
      BC.Compat D ws[j].toBC
        (T_d₂.fieldTypes 0 (List.replicate T_d₂.lifetimes.length none) τs₂')[j]) :
    ∃ Ω₁, Env.NeutralStep_m76D D Δ Γ Ω Ω₁ ∧ ∃ (root' : Value),
      Ω₁.bindings[i]? = some (.named F.x, root') ∧
      Read root' (F.Q₀ ++ .field F.k :: R) (.adt T₂ 0 true none τs₂' ws [] none false) := by
  have hD : D.WellFormed := hs.1.declsWf
  obtain ⟨hpath, hread, -⟩ := id hst
  obtain ⟨hnwf, -⟩ := Env.nestedNode_wf_m75D hs F.hget F.hQ F.hrK F.hk hpath hread
  have hvs : Values.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ F.root F.Q₀) F.fld R) ws
      false := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hvs, -⟩ := hnwf
    exact hvs
  refine Env.descUnfoldFirst_m76D hs F hst (fun T_d hT => by cases hT.unique hT₂; exact hex)
    hlenτ hc (fun τ hτm => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτm
      exact hwT' j hj)
    (fun T_d hT j hj hj' => by
      cases hT.unique hT₂
      exact hcf j hj hj') ?_
  refine .consAdt (τf := T_d₂.fieldTypes 0 αs₂' τs₂') hτ' rfl rfl hT₂ hα' rfl
    (fun _ _ => BC.Compat.reflOld rfl) hwT' hn hex rfl (by simp [hlenw, hlenf]) (fun k hk => ?_)
  have hkw : k < ws.length := by simpa using hk
  have hwk : (ws[k]'hkw).toBC.WellFormed D Δ.toBC :=
    ((Values.WellFormed.get hvs k hkw).weak hD).toBCWF
  have h1 := BC.SubtypeM.trans (hNt k hkw) (hfl k (hlenw ▸ hkw)).toSubtype
  simpa only [List.getElem_map] using BC.Subtype.toTransFree hD hwk h1

/-- **The round trip at a nested fold typed at the empty index** (proved): `Env.descRTAFirst_m81D`
    with `hNt` discharged from `N`'s field typing at `∅`. -/
theorem Env.descRTAFirst_atEmpty_m81D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {Rrest : PathElems}
    {π : List HStep_m61D} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    {T₂ : String} {αs₂ αs₂' : List (Option Lifetime)} {θ₂ : BC.Ty}
    {τs₂ τs₂' : List BC.Ty} {ws : List Value} {φ₂ : Bool}
    (hst : Env.DescState_m73D D Δ Γ Ω i F P a u R R'
      (.adt T₂ 0 false (some (αs₂, θ₂)) τs₂ ws [] none φ₂) Rrest π
      (.adt T₂ (αs₂'.map BC.LftVar.ofOpt) τs₂') Αn Γw)
    {T_d₂ : BC.TypeDecl} (hT₂ : D.HasTypeDecl T₂ T_d₂) (hex : T_d₂.ctorExists 0 = [])
    (hn : 0 < T_d₂.constructors.length)
    (hτ' : τs₂'.length = T_d₂.typeVars.length) (hα' : αs₂'.length = T_d₂.lifetimes.length)
    (hlenτ : τs₂.length = τs₂'.length)
    (hc : ∀ j (hj : j < τs₂.length), BC.Compat D τs₂[j] (τs₂'[j]'(hlenτ ▸ hj)))
    (hwT' : ∀ j (hj : j < τs₂'.length), BC.Ty.WellFormed D Δ.toBC τs₂'[j])
    (hlenf : (T_d₂.fieldTypes 0 αs₂ τs₂).length = (T_d₂.fieldTypes 0 αs₂' τs₂').length)
    (hfl : ∀ k (hk : k < (T_d₂.fieldTypes 0 αs₂ τs₂).length),
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (T_d₂.fieldTypes 0 αs₂ τs₂)[k]
        ((T_d₂.fieldTypes 0 αs₂' τs₂')[k]'(hlenf ▸ hk)))
    (hlenw : ws.length = (T_d₂.fieldTypes 0 αs₂ τs₂).length)
    (hN0 : ∀ j (hj : j < ws.length),
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ ws[j].toBC
        ((T_d₂.fieldTypes 0 αs₂ τs₂)[j]'(hlenw ▸ hj)))
    (hcf : ∀ j (hj : j < ws.length)
      (hj' : j < (T_d₂.fieldTypes 0 (List.replicate T_d₂.lifetimes.length none) τs₂').length),
      BC.Compat D ws[j].toBC
        (T_d₂.fieldTypes 0 (List.replicate T_d₂.lifetimes.length none) τs₂')[j]) :
    ∃ Ω₁, Env.NeutralStep_m76D D Δ Γ Ω Ω₁ ∧ ∃ (root' : Value),
      Ω₁.bindings[i]? = some (.named F.x, root') ∧
      Read root' (F.Q₀ ++ .field F.k :: R) (.adt T₂ 0 true none τs₂' ws [] none false) :=
  Env.descRTAFirst_m81D hs F hst hT₂ hex hn hτ' hα' hlenτ hc hwT' hlenf hfl hlenw
    (fun j hj => BC.Subtype.retarget_alpha (hN0 j hj) BC.AlphaRetarget.empty) hcf

/-! ## The unfold as a step of the pass over the order -/

/-- **S2 (unfold) — the in-place unfold of a nested fold at a descent node is a step of the pass**
    (proved, round m97D; was `Env.descUnfoldFirst5_m81D`): `Env.descUnfoldFirst_m76D`, the step
    keeping the first four components of the order (round m79C's count: the fields do not change,
    `Value.openNodesP_adt_m92C`) and lowering the number of folded nodes. The descent state may
    carry the `⊥` closure or not (`c`). -/
theorem Env.descUnfoldFirstJ_m97D {b c : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {Rrest : PathElems}
    {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    {T₂ : String} {n₂ : Nat} {αs₂ : List (Option Lifetime)} {θ₂ : BC.Ty}
    {τs₂ τs₂' : List BC.Ty} {ws : List Value} {φ₂ : Bool}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R'
      (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws [] none φ₂) Rrest π t Αn Γw)
    (hex : ∀ T_d, D.HasTypeDecl T₂ T_d → T_d.ctorExists n₂ = [])
    (hlen : τs₂.length = τs₂'.length)
    (hc : ∀ j (hj : j < τs₂.length), BC.Compat D τs₂[j] (τs₂'[j]'(hlen ▸ hj)))
    (hwτ : ∀ τ ∈ τs₂', τ.WellFormed D Δ.toBC)
    (hcf : ∀ T_d, D.HasTypeDecl T₂ T_d → ∀ j (hj : j < ws.length)
      (hj' : j < (T_d.fieldTypes n₂ (List.replicate T_d.lifetimes.length none) τs₂').length),
      BC.Compat D ws[j].toBC
        (T_d.fieldTypes n₂ (List.replicate T_d.lifetimes.length none) τs₂')[j])
    (hnew : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn
      (.cons T₂ n₂ τs₂' (ws.map Value.toBC)) t) :
    Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω := by
  obtain ⟨hpath, hread, -, -, -, hreb, -⟩ := hst
  obtain ⟨Ω₁, hfr, -, -, -, root', -, -, hw, hΩ₁⟩ := Env.realNestedUnfoldB_m104D hs F.hcur F.hget
    F.hQ F.hrK F.hk hpath hread hex hlen hc hwτ hcf
    (fun σ' hrep T_d hT hk' => by
      cases F.hT.unique hT
      exact (F.upTF_m490B (hreb _ σ' hrep (by simpa only [Value.toBC] using hnew))).toSubtype)
  have hne : Env.NeutralStep_m76D D Δ Γ Ω Ω₁ :=
    hfr.neutral_m76D (fun hr => Value.read_sameFields_m75D hr)
      (fun {Γa} => ⟨fun h => by simpa [Value.AnchorsDead] using h,
        fun h => by simpa [Value.AnchorsContained] using h⟩)
      (fun r hr => by simpa [Value.resFalseLoans] using hr)
      Value.MbFoldBack_m119D.unfold_m119D
      Value.openMbCount_unfold_m75D (by simp [Value.rlTrueCount])
      (by simp [Value.openNodes_m72D])
      (fun hff => F.stepFF_m493B hpath hread hw hΩ₁
        (fun hN => ⟨fun _ _ _ hc => (by cases hc), hN.2⟩)
        (fun σ' hrep => (hreb _ σ' hrep (by simpa only [Value.toBC] using hnew)).toSubtype) hff)
  exact hne.decFifth_m97D hfr (by rw [Value.openNodesP_adt_m92C, Value.openNodesP_adt_m92C])
    (by simp only [Value.foldedCnt_m81D, Bool.false_eq_true, if_false, if_true]; omega)

/-- **Subtype-Adt-Struct at a nested fold: the constructed node is related to the target** (the
    premise `hnew` of the unfold; the body of `Env.descRTSFirst_m76D`): Subtype-Cons, the field
    premises being `N`'s own field typing at the target-side index (`hNt`) followed by the rule's
    field premises. -/
theorem Env.descRTSNew_m81D {b c : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {Rrest : PathElems}
    {π : List HStep_m61D} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    {T₂ : String} {αs₂ : List (Option Lifetime)} {θ₂ : BC.Ty}
    {τs₂ τs' υs : List BC.Ty} {ws : List Value} {φ₂ : Bool} {t : BC.Ty}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R'
      (.adt T₂ 0 false (some (αs₂, θ₂)) τs₂ ws [] none φ₂) Rrest π t Αn Γw)
    {T_d₂ : BC.TypeDecl}
    (hwT' : ∀ j (hj : j < τs'.length), BC.Ty.WellFormed D Δ.toBC τs'[j])
    (hlenυ : (T_d₂.fieldTypes 0 αs₂ τs₂).length = υs.length)
    (hfl : ∀ k (hk : k < (T_d₂.fieldTypes 0 αs₂ τs₂).length),
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (T_d₂.fieldTypes 0 αs₂ τs₂)[k] (υs[k]'(hlenυ ▸ hk)))
    (hlenw : ws.length = (T_d₂.fieldTypes 0 αs₂ τs₂).length)
    (hNt : ∀ j (hj : j < ws.length),
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Αn ws[j].toBC
        ((T_d₂.fieldTypes 0 αs₂ τs₂)[j]'(hlenw ▸ hj))) :
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (.cons T₂ 0 τs' (ws.map Value.toBC))
      (.cons T₂ 0 τs' υs) := by
  have hD : D.WellFormed := hs.1.declsWf
  obtain ⟨hpath, hread, -⟩ := id hst
  obtain ⟨hnwf, -⟩ := Env.nestedNodeL_wf_m104D hs F.hget F.hQ F.hrK F.hk hpath.loanSpine hread
  have hvs : Values.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ F.root F.Q₀) F.fld R) ws
      false := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hvs, -⟩ := hnwf
    exact hvs
  refine .cons rfl rfl rfl (fun _ _ => BC.Compat.reflOld rfl) (by simp [hlenw, hlenυ])
    (fun k hk => ?_) hwT'
  have hkw : k < ws.length := by simpa using hk
  have hwk : (ws[k]'hkw).toBC.WellFormed D Δ.toBC :=
    ((Values.WellFormed.get hvs k hkw).weak hD).toBCWF
  have h1 := BC.SubtypeM.trans (hNt k hkw) (hfl k (hlenw ▸ hkw)).toSubtype
  simpa only [List.getElem_map] using BC.Subtype.toTransFree hD hwk h1

/-! ## The residual obligation and its consumer -/

/-- Proof-only (round m81D): **a covered visible shared loan in a field of the folded node read
    at `Q`**: a visible shared loan on a loan spine of a field whose lifetime is below a live
    member of its local index. `Env.realHideShr_m81D` hides it. -/
def Env.CoveredShrIn_m81D (Γ : BC.LftCtx) (Ω : Env) (root : Value) (Q : PathElems)
    (ws : List Value) : Prop :=
  ∃ (j : Nat) (hj : j < ws.length) (P : PathElems) (ℓ : LoanId) (α : Option Lifetime)
    (w : Value), ws[j].LoanSpineAlong false P ∧ Read ws[j] P (.shrLoan true ℓ α w) ∧
    ∃ γ ∈ Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ws[j] P,
      BC.LftLe (Env.hctx Γ Ω) α γ ∧ ¬ BC.LftDead (Env.hctx Γ Ω) γ

/-- Proof-only (round m81D): **the plain form of the residual obligation** (a definition; not
    proved). A folded structure of a binding none of whose fields holds a covered visible shared
    loan has its fields typed at **every** index.

    Verdict (`reports/bc3-wD-m81.md`): TRUE when the fields are typed at `∅`
    (`Env.noCoveredTyped_of_atEmpty_m81D`: every fold created by Reorg-Fold and not rewritten
    since); TRUE-argued when the only readers of the enclosing index in the fold's own typing are
    Subtype-SharedLoan-Subsumed and Forgettable-SharedLoan at visible shared loans of the field
    values (state S-ACT of design v17 R12.1; the visible content of a value is exactly what its
    loan spines reach); UNKNOWN in two corners: a shared-loan type inside a type stored in a
    value (the future of a loan, a promise) compared at the index, and a nested fold typed by a
    structure rule whose field premises read the index through a shared-loan type of its
    declared field types. -/
def Env.NoCoveredTyped_m81D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (Q : PathElems) (T₂ : String)
    (αs₂ : List (Option Lifetime)) (θ₂ : BC.Ty) (τs₂ : List BC.Ty) (ws : List Value) (φ₂ : Bool)
    (T_d₂ : BC.TypeDecl) (Α' : BC.LftSet),
    Ω.bindings[i]? = some (.named x, root) → root.FoldedSpineAlong Q →
    Read root Q (.adt T₂ 0 false (some (αs₂, θ₂)) τs₂ ws [] none φ₂) → D.HasTypeDecl T₂ T_d₂ →
    T_d₂.ctorExists 0 = [] → ¬ Env.CoveredShrIn_m81D Γ Ω root Q ws →
    ∀ j (hj : j < ws.length) (hj' : j < (T_d₂.fieldTypes 0 αs₂ τs₂).length),
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α' ws[j].toBC (T_d₂.fieldTypes 0 αs₂ τs₂)[j]

/-- Proof-only (round m81D): **the residual obligation of "hide, then unfold"** (a definition;
    not proved in general): at a folded structure read on a folded spine of a current-frame
    binding, for every index, either the structure's fields are typed at that index, or some
    composite restricted step lowers the order `Env.lt6_m97D` (round m97D; was round m81D's
    extended measure). This is all the consumers
    (`Env.foldStructStepJ_m97D`, `Env.foldStructAdtStepJ_m97D`) need; it follows from the plain
    form (`Env.hideNt_of_noCoveredTyped_m81D`: the step is the hide of a covered loan), and
    leaves room for other steps in the corners of the plain form (the unfold of a deeper nested
    structure also lowers the order). Verdict: TRUE-argued. -/
def Env.HideNt_m81D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (Q : PathElems) (T₂ : String)
    (αs₂ : List (Option Lifetime)) (θ₂ : BC.Ty) (τs₂ : List BC.Ty) (ws : List Value) (φ₂ : Bool)
    (T_d₂ : BC.TypeDecl) (Α' : BC.LftSet),
    i < Ω.curFrame.bindings.length →
    Ω.bindings[i]? = some (.named x, root) → root.FoldedSpineAlong Q →
    Read root Q (.adt T₂ 0 false (some (αs₂, θ₂)) τs₂ ws [] none φ₂) → D.HasTypeDecl T₂ T_d₂ →
    T_d₂.ctorExists 0 = [] →
    (∀ j (hj : j < ws.length) (hj' : j < (T_d₂.fieldTypes 0 αs₂ τs₂).length),
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α' ws[j].toBC (T_d₂.fieldTypes 0 αs₂ τs₂)[j]) ∨
    Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω

/-- **The residual obligation from its plain form** (proved): a covered visible shared loan of a
    field is hidden (`Env.realHideShr_ltJ_m97D`, the structure being the fold site); with none,
    the plain form types the fields. -/
theorem Env.hideNt_of_noCoveredTyped_m81D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) (h : Env.NoCoveredTyped_m81D D Δ Γ Ω) :
    Env.HideNt_m81D D Δ Γ Ω := by
  intro i x root Q T₂ αs₂ θ₂ τs₂ ws φ₂ T_d₂ Α' hcur hget hsp hrd hT₂ hex
  by_cases hcov : Env.CoveredShrIn_m81D Γ Ω root Q ws
  · obtain ⟨j, hj, P₁, ℓ, α, w, hP₁, hr₁, hγ⟩ := hcov
    exact .inr (Env.realHideShr_ltJ_m97D hs hcur hget hsp hrd hj hP₁ hr₁ hγ)
  · exact .inl (h i x root Q T₂ αs₂ θ₂ τs₂ ws φ₂ T_d₂ Α' hget hsp hrd hT₂ hex hcov)

/-- **The node of a descent state is read on a folded spine of the root** (round m97D: with or
    without the `⊥` closure). -/
theorem Env.DescStateC_m89A.rootRead_m81D {b c : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {F : Env.FoldSite_m73D D Ω i} {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems}
    {R' : BC.PathElems} {N : Value} {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty}
    {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw) :
    F.root.FoldedSpineAlong (F.Q₀ ++ .field F.k :: R) ∧
      Read F.root (F.Q₀ ++ .field F.k :: R) N ∧
      Value.alphaAt (Env.hctx Γ Ω) ∅ F.root (F.Q₀ ++ .field F.k :: R) =
        Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ F.root F.Q₀) F.fld R := by
  obtain ⟨hpath, hread, -⟩ := hst
  have hKspine : (Value.adt F.T F.n false (some (F.αs, F.θ₀)) F.τs F.vs F.ηs none
      F.φ).FoldedSpineAlong (.field F.k :: R) :=
    ⟨F.fld, List.getElem?_eq_getElem F.hk, Value.LoanSpineAlong.foldedSpine R hpath.loanSpine⟩
  refine ⟨(Value.FoldedSpineAlong.append_iff_tuD F.hrK).mpr ⟨F.hQ, hKspine⟩,
    F.hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem F.hk) rfl hread), ?_⟩
  rw [Value.alphaAt_append F.hrK]
  simp only [Value.alphaAt, List.getElem?_eq_getElem F.hk, Env.FoldSite_m73D.fld]

/-- Proof-only (round m113C, H2): **the residual obligation at the derivation's index** (a
    definition): at a descent state of either kind whose node is a nested folded structure,
    either its fields are typed at the state's index `Αn`, or some composite restricted step
    lowers the order. This is exactly what the consumers (`Env.foldStructStepJ_m97D`,
    `Env.foldStructAdtStepJ_m97D`) use; round m81D's `Env.HideNt_m81D` (every index) implies it
    (`Env.HideNt_m81D.toAt_m113C`). Its covering case is proved and its uncovered case is the
    hypothesis `Env.HideNtUncov_m113C` (`HidingShapesIdx113Nt.lean`). -/
def Env.HideNtAt_m113C (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (b c : Bool) (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime)
    (u : Value) (R : PathElems) (R' : BC.PathElems) (T₂ : String)
    (αs₂ : List (Option Lifetime)) (θ₂ : BC.Ty) (τs₂ : List BC.Ty) (ws : List Value) (φ₂ : Bool)
    (Rrest : PathElems) (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx)
    (T_d₂ : BC.TypeDecl),
    Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R'
      (.adt T₂ 0 false (some (αs₂, θ₂)) τs₂ ws [] none φ₂) Rrest π t Αn Γw →
    D.HasTypeDecl T₂ T_d₂ → T_d₂.ctorExists 0 = [] →
    (∀ j (hj : j < ws.length) (hj' : j < (T_d₂.fieldTypes 0 αs₂ τs₂).length),
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Αn ws[j].toBC (T_d₂.fieldTypes 0 αs₂ τs₂)[j]) ∨
    Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω

/-- Round m81D's obligation at every index gives it at the derivation's index (proved). -/
theorem Env.HideNt_m81D.toAt_m113C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.HideNt_m81D D Δ Γ Ω) : Env.HideNtAt_m113C D Δ Γ Ω := by
  intro b c i F P a u R R' T₂ αs₂ θ₂ τs₂ ws φ₂ Rrest π t Αn Γw T_d₂ hst hT₂ hex
  obtain ⟨hsp, hrd, -⟩ := hst.rootRead_m81D
  exact h i F.x F.root (F.Q₀ ++ .field F.k :: R) T₂ αs₂ θ₂ τs₂ ws φ₂ T_d₂ Αn F.hcur F.hget
    hsp hrd hT₂ hex

/-- **Subtype-Adt-Struct at a nested fold: a step of the pass, from the residual obligation**
    (proved, round m81D; round m97D: over the order, at a state with or without the `⊥`
    closure). At a descent state whose node is a nested folded
    structure related to a constructor application by Subtype-Adt-Struct (the rule's premises
    given): by `Env.HideNt_m81D`, either the node's fields are typed at the target-side index and
    the node is unfolded in place (`Env.descUnfoldFirstJ_m97D`), or a step lowering the order
    exists (the hide of a covered visible shared loan of its fields, the node being the fold
    site of the rewrite). Either way a step lowers `Env.lt6_m97D`; no row has to be exhibited
    after it. -/
theorem Env.foldStructStepJ_m97D {b c : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (hnt : Env.HideNtAt_m113C D Δ Γ Ω)
    (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {Rrest : PathElems}
    {π : List HStep_m61D} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    {T₂ : String} {αs₂ : List (Option Lifetime)} {θ₂ : BC.Ty}
    {τs₂ τs' υs : List BC.Ty} {ws : List Value} {φ₂ : Bool}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R'
      (.adt T₂ 0 false (some (αs₂, θ₂)) τs₂ ws [] none φ₂) Rrest π (.cons T₂ 0 τs' υs) Αn Γw)
    {T_d₂ : BC.TypeDecl} (hT₂ : D.HasTypeDecl T₂ T_d₂) (hex : T_d₂.ctorExists 0 = [])
    (hlenτ : τs₂.length = τs'.length)
    (hc : ∀ j (hj : j < τs₂.length), BC.Compat D τs₂[j] (τs'[j]'(hlenτ ▸ hj)))
    (hwT' : ∀ j (hj : j < τs'.length), BC.Ty.WellFormed D Δ.toBC τs'[j])
    (hlenυ : (T_d₂.fieldTypes 0 αs₂ τs₂).length = υs.length)
    (hfl : ∀ k (hk : k < (T_d₂.fieldTypes 0 αs₂ τs₂).length),
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (T_d₂.fieldTypes 0 αs₂ τs₂)[k] (υs[k]'(hlenυ ▸ hk)))
    (hlenw : ws.length = (T_d₂.fieldTypes 0 αs₂ τs₂).length)
    (hcf : ∀ j (hj : j < ws.length)
      (hj' : j < (T_d₂.fieldTypes 0 (List.replicate T_d₂.lifetimes.length none) τs').length),
      BC.Compat D ws[j].toBC
        (T_d₂.fieldTypes 0 (List.replicate T_d₂.lifetimes.length none) τs')[j]) :
    Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω := by
  rcases hnt b c i F P a u R R' T₂ αs₂ θ₂ τs₂ ws φ₂ Rrest π _ Αn Γw T_d₂ hst hT₂ hex
    with hNt | hstep
  · exact Env.descUnfoldFirstJ_m97D hs F hst (fun T_d hT => by cases hT.unique hT₂; exact hex)
      hlenτ hc (fun τ hτm => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτm
        exact hwT' j hj)
      (fun T_d hT j hj hj' => by
        cases hT.unique hT₂
        exact hcf j hj hj')
      (Env.descRTSNew_m81D hs F hst hwT' hlenυ hfl hlenw
        (fun j hj => hNt j hj (hlenw ▸ hj)))
  · exact hstep

/-- **The round trip (or Subtype-Adt) at a nested folded structure: the constructed node is
    related to the target** (the premise `hnew` of the unfold): Subtype-Cons-Adt, the field
    premises being `N`'s own field typing at the target-side index (`hNt`) followed by the
    field-type subtyping `hfl` (the rule's field premises for `adtStructAdt`; the index-free
    subtyping induced by the headers for Subtype-Adt). -/
theorem Env.descRTANew_m81D {b c : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {Rrest : PathElems}
    {π : List HStep_m61D} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    {T₂ : String} {αs₂ αs₂' : List (Option Lifetime)} {θ₂ : BC.Ty}
    {τs₂ τs₂' : List BC.Ty} {ws : List Value} {φ₂ : Bool} {t : BC.Ty}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R'
      (.adt T₂ 0 false (some (αs₂, θ₂)) τs₂ ws [] none φ₂) Rrest π t Αn Γw)
    {T_d₂ : BC.TypeDecl} (hT₂ : D.HasTypeDecl T₂ T_d₂) (hex : T_d₂.ctorExists 0 = [])
    (hn : 0 < T_d₂.constructors.length)
    (hτ' : τs₂'.length = T_d₂.typeVars.length) (hα' : αs₂'.length = T_d₂.lifetimes.length)
    (hwT' : ∀ j (hj : j < τs₂'.length), BC.Ty.WellFormed D Δ.toBC τs₂'[j])
    (hlenf : (T_d₂.fieldTypes 0 αs₂ τs₂).length = (T_d₂.fieldTypes 0 αs₂' τs₂').length)
    (hfl : ∀ k (hk : k < (T_d₂.fieldTypes 0 αs₂ τs₂).length),
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (T_d₂.fieldTypes 0 αs₂ τs₂)[k]
        ((T_d₂.fieldTypes 0 αs₂' τs₂')[k]'(hlenf ▸ hk)))
    (hlenw : ws.length = (T_d₂.fieldTypes 0 αs₂ τs₂).length)
    (hNt : ∀ j (hj : j < ws.length),
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Αn ws[j].toBC
        ((T_d₂.fieldTypes 0 αs₂ τs₂)[j]'(hlenw ▸ hj))) :
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (.cons T₂ 0 τs₂' (ws.map Value.toBC))
      (.adt T₂ (αs₂'.map BC.LftVar.ofOpt) τs₂') := by
  have hD : D.WellFormed := hs.1.declsWf
  obtain ⟨hpath, hread, -⟩ := id hst
  obtain ⟨hnwf, -⟩ := Env.nestedNodeL_wf_m104D hs F.hget F.hQ F.hrK F.hk hpath.loanSpine hread
  have hvs : Values.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ F.root F.Q₀) F.fld R) ws
      false := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hvs, -⟩ := hnwf
    exact hvs
  refine .consAdt (τf := T_d₂.fieldTypes 0 αs₂' τs₂') hτ' rfl rfl hT₂ hα' rfl
    (fun _ _ => BC.Compat.reflOld rfl) hwT' hn hex rfl (by simp [hlenw, hlenf]) (fun k hk => ?_)
  have hkw : k < ws.length := by simpa using hk
  have hwk : (ws[k]'hkw).toBC.WellFormed D Δ.toBC :=
    ((Values.WellFormed.get hvs k hkw).weak hD).toBCWF
  have h1 := BC.SubtypeM.trans (hNt k hkw) (hfl k (hlenw ▸ hkw)).toSubtype
  simpa only [List.getElem_map] using BC.Subtype.toTransFree hD hwk h1

/-- **The round trip `adtStructAdt` (or Subtype-Adt) at a nested folded structure: a step of the
    pass, from the residual obligation** (proved, round m81D; round m97D: over the order): unfold
    the node in place (Subtype-Cons-Adt against the target) when its fields are typed at the
    target-side index, otherwise take the step of `Env.HideNt_m81D`. For Subtype-Adt at a structure, `hfl` is the
    field-type subtyping induced by the headers (`BC.TypeDecl.fieldTypesExists_subtype`), so the
    header retarget is only needed at nested folds that are not structures. -/
theorem Env.foldStructAdtStepJ_m97D {b c : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (hnt : Env.HideNtAt_m113C D Δ Γ Ω)
    (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {Rrest : PathElems}
    {π : List HStep_m61D} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    {T₂ : String} {αs₂ αs₂' : List (Option Lifetime)} {θ₂ : BC.Ty}
    {τs₂ τs₂' : List BC.Ty} {ws : List Value} {φ₂ : Bool}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R'
      (.adt T₂ 0 false (some (αs₂, θ₂)) τs₂ ws [] none φ₂) Rrest π
      (.adt T₂ (αs₂'.map BC.LftVar.ofOpt) τs₂') Αn Γw)
    {T_d₂ : BC.TypeDecl} (hT₂ : D.HasTypeDecl T₂ T_d₂) (hex : T_d₂.ctorExists 0 = [])
    (hn : 0 < T_d₂.constructors.length)
    (hτ' : τs₂'.length = T_d₂.typeVars.length) (hα' : αs₂'.length = T_d₂.lifetimes.length)
    (hlenτ : τs₂.length = τs₂'.length)
    (hc : ∀ j (hj : j < τs₂.length), BC.Compat D τs₂[j] (τs₂'[j]'(hlenτ ▸ hj)))
    (hwT' : ∀ j (hj : j < τs₂'.length), BC.Ty.WellFormed D Δ.toBC τs₂'[j])
    (hlenf : (T_d₂.fieldTypes 0 αs₂ τs₂).length = (T_d₂.fieldTypes 0 αs₂' τs₂').length)
    (hfl : ∀ k (hk : k < (T_d₂.fieldTypes 0 αs₂ τs₂).length),
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (T_d₂.fieldTypes 0 αs₂ τs₂)[k]
        ((T_d₂.fieldTypes 0 αs₂' τs₂')[k]'(hlenf ▸ hk)))
    (hlenw : ws.length = (T_d₂.fieldTypes 0 αs₂ τs₂).length)
    (hcf : ∀ j (hj : j < ws.length)
      (hj' : j < (T_d₂.fieldTypes 0 (List.replicate T_d₂.lifetimes.length none) τs₂').length),
      BC.Compat D ws[j].toBC
        (T_d₂.fieldTypes 0 (List.replicate T_d₂.lifetimes.length none) τs₂')[j]) :
    Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω := by
  rcases hnt b c i F P a u R R' T₂ αs₂ θ₂ τs₂ ws φ₂ Rrest π _ Αn Γw T_d₂ hst hT₂ hex
    with hNt | hstep
  · exact Env.descUnfoldFirstJ_m97D hs F hst (fun T_d hT => by cases hT.unique hT₂; exact hex)
      hlenτ hc (fun τ hτm => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτm
        exact hwT' j hj)
      (fun T_d hT j hj hj' => by
        cases hT.unique hT₂
        exact hcf j hj hj')
      (Env.descRTANew_m81D hs F hst hT₂ hex hn hτ' hα' hwT' hlenf hfl hlenw
        (fun j hj => hNt j hj (hlenw ▸ hj)))
  · exact hstep

/-- **The plain form holds at a state whose folds are typed at the empty index** (proved): there
    the fields of every folded structure are typed at every index, covered loan or not. -/
theorem Env.noCoveredTyped_of_atEmpty_m81D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : ∀ (i : Nat) (x : String) (root : Value), Ω.bindings[i]? = some (.named x, root) →
      root.FoldedFieldsAtEmpty D Δ (Env.hctx Γ Ω)) :
    Env.NoCoveredTyped_m81D D Δ Γ Ω := by
  intro i x root Q T₂ αs₂ θ₂ τs₂ ws φ₂ T_d₂ Α' hget _ hrd hT₂ _ _ j hj hj'
  have he : T_d₂.fieldTypesExists 0 αs₂ τs₂ (([] : List Lifetime).map some) =
      T_d₂.fieldTypes 0 αs₂ τs₂ := by
    rw [List.map_nil, show ([] : List (Option Lifetime)) = List.replicate 0 none from rfl,
      BC.TypeDecl.fieldTypesExists_replicate_none]
  have hj'' : j < (T_d₂.fieldTypesExists 0 αs₂ τs₂ (([] : List Lifetime).map some)).length := by
    rw [he]
    exact hj'
  have h0 := ((h i x root hget).read hrd).root.hNt_m81D hT₂ Α' j hj hj''
  simpa only [he] using h0

end BorrowCheck.LLBCA

end
