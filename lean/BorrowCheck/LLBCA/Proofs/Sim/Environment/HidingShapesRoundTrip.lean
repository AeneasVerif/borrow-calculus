module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesIdx111At
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesRider119
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ToBCRewrite363
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FFStep490

@[expose] public section

/-! # The structure round trip at a nested fold (round m75D)

Proof-only (`reports/bc3-wD-m75.md`). The open case `fold` of the descent
(`Env.DropOpenR_m74D`) meets a nested folded ADT `N` on the subject's path whose view (its
header) is related to the target by one of the three trans-free ADT rules. For two of them no
producer existed:

* `adtStructAdt` (the structure round trip Adt-Struct, Cons, Cons-Adt; crate RTA of
  `Tests/WD75RTScratch.lean`): the target is another instance `T⟨αs', τs'⟩`; the realization
  starts by **retargeting `N`'s header** to the target's lifetime and type arguments, the fields
  kept (`Value.foldedRetargetL_m75D`; round m69D's `Value.foldedRetarget_m69D` changes the type
  arguments only);
* `adtStruct` (crate RTS): the target is a constructor application `T.C₀⟨τs'⟩ υs`; the
  realization starts by **unfolding `N` in place** (`Value.foldedUnfold_m75D`: the folded value
  becomes the constructed value with the same fields, by the value-level Subtype-Adt
  folded→constructed, which exists for constructors without existential lifetimes).

Both are rewrites of a node of a current-frame folded field (`Env.FoldFieldRewrite`, the class
`rewrite` of `Env.RealStepClass_m68D`), and both are REAL steps for the part of the EC `sim_inv`
in `Env.RealState_m68D`: `Env.realNestedRewrite_m75D` (the generic statement, with
`Env.FoldFieldRewrite.reorg`'s side conditions as hypotheses), `Env.realNestedRetargetL_m75D`,
`Env.realNestedUnfold_m75D`. They keep `openMbCount` (same fields), so they are the first half of
a composite row, like crate TA's retarget. No LLBCα rule is added or changed. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## Value level -/

/-- **The header retarget of a folded value, lifetime and type arguments, fields kept**
    (value-level Subtype-Adt folded→folded): given BC subtyping between the headers (at every
    index), as many new lifetime arguments, compatible well-formed new type arguments and the
    fields re-checked at the new header (in `Γ.kill ζ`), the retargeted value is well formed at
    the same index and is an LLBCα subtype of the old one for every loan set. -/
theorem Value.foldedRetargetL_m75D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    (hD : D.WellFormed) {T : String} {n : Nat} {αs αs' : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool}
    (hwf : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ Γ Α)
    (hαlen : αs'.length = αs.length)
    (hlen : τs.length = τs'.length)
    (hc : ∀ j (hj : j < τs.length), BC.Compat D τs[j] (τs'[j]'(hlen ▸ hj)))
    (hhdr : ∀ Α', BC.Subtype D Δ.toBC Γ Α' (.adt T (αs.map BC.LftVar.ofOpt) τs)
      (.adt T (αs'.map BC.LftVar.ofOpt) τs'))
    (hwτ : ∀ τ ∈ τs', τ.WellFormed D Δ.toBC)
    (hfld : ∀ T_d, D.HasTypeDecl T T_d → ∀ k (hk : k < vs.length)
      (hk' : k < (T_d.fieldTypesExists n αs' τs' (ηs.map some)).length),
      BC.Subtype D Δ.toBC (Γ.killOpt ζ) Α vs[k].toBC
        (T_d.fieldTypesExists n αs' τs' (ηs.map some))[k]) :
    (Value.adt T n false (some (αs', θ₀)) τs' vs ηs ζ φ).WellFormed D Δ Γ Α ∧
      ∀ Λ, Subtype D Δ Γ Α Λ (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)
        (Value.adt T n false (some (αs', θ₀)) τs' vs ηs ζ φ) := by
  obtain ⟨T_d, hT, hshape, hα, hτs, hnlt, hcons, hncons, hlenF, -, -, hvs, -⟩ := hwf
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some] at hlenF
  have hlenF' : vs.length = (T_d.fieldTypesExists n αs' τs' (ηs.map some)).length := by
    rw [BC.TypeDecl.length_fieldTypesExists]
    rw [BC.TypeDecl.length_fieldTypesExists] at hlenF
    exact hlenF
  obtain ⟨h1, h2, h3, h4⟩ := hα αs θ₀ rfl
  constructor
  · refine ⟨T_d, hT, by simp, fun as' θ' h => ?_, hlen ▸ hτs, hnlt, hcons, hncons, ?_, ?_, ?_,
      hvs, hwτ⟩
    · cases h
      exact ⟨hαlen.trans h1, h2, h3, BC.SharedSubtype.trans hD h3 h4 (hhdr ∅).toShared⟩
    · simpa only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some] using hlenF'
    · intro k hk hk'
      simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some] at hk' ⊢
      unfold CompatType
      exact (hfld T_d hT k hk hk').toCompat hD ((Values.WellFormed.get hvs k hk).weak hD).toBCWF
    · intro _ k hk hk'
      simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some] at hk' ⊢
      exact hfld T_d hT k hk hk'
  · intro Λ
    refine .adt rfl rfl hshape (by simp) hlen hc
      (fun as θ as' θ' h₀ h₁ => by
        cases h₀
        cases h₁
        refine ⟨rfl, ?_⟩
        rw [adtCoe_m69D, adtCoe_m69D]
        exact hhdr Α)
      (fun _ => ⟨rfl, rfl⟩) (by simp) (by simp) (fun h => absurd rfl h) rfl
      (fun k _ => .refl rfl) ?_
    intro _
    refine ⟨T_d, αs', θ₀, rfl, fun h => absurd h (by simp), hT, hαlen.trans h1, hnlt,
      (hncons rfl).1, ?_⟩
    intro σ he k hk hk'
    subst he
    simpa only [BC.TypeDecl.fieldTypesExists, BC.Constructor.types, List.getElem_map] using
      hfld T_d hT k hk (by
        simpa only [BC.TypeDecl.length_fieldTypesExists, BC.Constructor.types,
          List.length_map] using hk')

/-- **The in-place unfold of a folded structure value** (value-level Subtype-Adt
    folded→constructed): a folded value of a constructor without existential lifetimes (so it
    hides nothing, has no fold anchor) becomes the constructed value with the same fields and the
    compatible, well-formed layout annotations `τs'`. The constructed value is well formed at the
    same index and is an LLBCα subtype of the folded one for every loan set. The layout premise
    `hcf` (the fields are compatible with the field types at `τs'`) follows from the folded
    value's own layout and `BC.TypeDecl.fieldTypes_compat_of_args`. -/
theorem Value.foldedUnfold_m75D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs τs' : List BC.Ty} {vs : List Value} {φ : Bool}
    (hwf : (Value.adt T n false (some (αs, θ₀)) τs vs [] none φ).WellFormed D Δ Γ Α)
    (hex : ∀ T_d, D.HasTypeDecl T T_d → T_d.ctorExists n = [])
    (hlen : τs.length = τs'.length)
    (hc : ∀ j (hj : j < τs.length), BC.Compat D τs[j] (τs'[j]'(hlen ▸ hj)))
    (hwτ : ∀ τ ∈ τs', τ.WellFormed D Δ.toBC)
    (hcf : ∀ T_d, D.HasTypeDecl T T_d → ∀ k (hk : k < vs.length)
      (hk' : k < (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs').length),
      BC.Compat D vs[k].toBC
        (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs')[k]) :
    (Value.adt T n true none τs' vs [] none false).WellFormed D Δ Γ Α ∧
      ∀ Λ, Subtype D Δ Γ Α Λ (Value.adt T n false (some (αs, θ₀)) τs vs [] none φ)
        (Value.adt T n true none τs' vs [] none false) := by
  obtain ⟨T_d, hT, hshape, -, hτs, hnlt, -, -, hlenF, -, -, hvs, -⟩ := hwf
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some] at hlenF
  have hlenF' : vs.length =
      (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs').length := by
    rw [BC.TypeDecl.length_fieldTypes]
    rw [BC.TypeDecl.length_fieldTypesExists] at hlenF
    simpa only [BC.Constructor.types, List.length_map] using hlenF
  constructor
  · refine ⟨T_d, hT, by simp, fun as' θ' h => (by cases h), hlen ▸ hτs, hnlt,
      fun _ => ⟨rfl, rfl, rfl⟩, fun h => (by cases h), ?_, ?_, fun h => (by cases h), hvs, hwτ⟩
    · simpa only [↓reduceIte, BC.TypeDecl.fieldTypesExists_replicate_none] using hlenF'
    · intro k hk hk'
      simp only [↓reduceIte, BC.TypeDecl.fieldTypesExists_replicate_none] at hk' ⊢
      unfold CompatType
      exact hcf T_d hT k hk hk'
  · intro Λ
    exact .adt rfl rfl (by simp) (by simp) hlen hc
      (fun as θ as' θ' _ h₁ => by cases h₁)
      (fun h => absurd rfl h) (by simp) (by simp) (fun _ => ⟨T_d, hT, hex T_d hT⟩) rfl
      (fun k _ => .refl rfl) (fun h => by cases h)

/-- What a read of an ADT value with the fields of another finds: the value itself (no borrow)
    or a node of the other value (the fields are kept). -/
theorem Value.read_sameFields_m75D {T : String} {n : Nat} {c c' : Bool}
    {h h' : Option AdtHeader} {τs τs' : List BC.Ty} {vs : List Value} {ηs ηs' : List Lifetime}
    {ζ ζ' : Option Lifetime} {φ φ' : Bool} {y : Value} {R : PathElems}
    (hr : Read (.adt T n c' h' τs' vs ηs' ζ' φ') R y) :
    ((∀ ℓ a₀ a p0 p w, y ≠ .mutBorrow ℓ a₀ a p0 p w) ∧
      (∀ ℓ a₀ t₀ a t, y ≠ .shrBorrow ℓ a₀ t₀ a t)) ∨
      ∃ R', Read (.adt T n c h τs vs ηs ζ φ) R' y := by
  cases R with
  | nil =>
      cases Read.det hr (.base rfl rfl)
      exact .inl ⟨(fun _ _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ h => by cases h)⟩
  | cons e R =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      cases e with
      | field f =>
          simp only [Value.childAt] at hc
          exact .inr ⟨.field f :: R, Read.cons_iff.mpr ⟨c, by simpa [Value.childAt] using hc, hrc⟩⟩
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc

/-! ## Environment level -/

/-- **The node at a loan spine of a current-frame folded field is well formed and valid at its
    index** (round m104D: `Env.nestedNode_wf_m75D` for any `Value.LoanSpineAlong` path, which
    crosses live reservations; the paths of both kinds of the descent are such spines). -/
theorem Env.nestedNodeL_wf_m104D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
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
      N.AllValidLifetimes (Env.hctx Γ Ω) := by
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
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll⟩

/-- **The node of a current-frame folded field is well formed and valid at its index** (the
    index at which `Env.FoldFieldRewrite` asks the rewrite's premises). -/
theorem Env.nestedNode_wf_m75D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {Q : PathElems} {Q' : BC.PathElems} {N : Value}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsQ : vs[k].SLPathFP Q Q') (hrN : Read vs[k] Q N) :
    N.WellFormed D Δ (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] Q) ∧
      N.AllValidLifetimes (Env.hctx Γ Ω) :=
  Env.nestedNodeL_wf_m104D hs hget hQ₀ hrK hk hsQ.loanSpine hrN

/-- **A rewrite of a node of a current-frame folded field as a REAL step, at a loan path of
    either kind, with its write** (round m104D; round m75D's `Env.realNestedRewrite_m75D` and
    round m97D's `Env.realNestedRewriteW_m97D`, same proof, generic in the kind `b` of the loan
    path: `b = true` enters the content of live reservations, `Value.SLPathR_m82A`). The node `N`
    at the loan path `Q` of the field `k` of a folded value of the current binding `i` is
    replaced by `u`, with `N ≤ u` (LLBCα, at `N`'s index, for every loan set), `u` well formed
    and valid there, the enclosing field re-checked with `N`'s view replaced by `u`'s (`hre`),
    and `Env.FoldFieldRewrite.reorg`'s side conditions. The step is an `Env.FoldFieldRewrite`
    (its path is a `Value.LoanSpineAlong`, which crosses live reservations), a `Reorg` keeping
    `Env.RealState_m68D` and the relation; afterwards the binding's root is the write of `u` at
    the node's path (round m493B: and the step's target is that binding update). -/
theorem Env.realNestedRewriteWB_m104D {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {Q : PathElems} {Q' : BC.PathElems} {N u : Value}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsQ : vs[k].SLPathB_m82A b Q Q') (hrN : Read vs[k] Q N)
    (hleaf : ∀ Λ, Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] Q) Λ N u)
    (hxwf : u.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] Q))
    (hxal : u.AllValidLifetimes (Env.hctx Γ Ω))
    (hre : ∀ σ', BC.Ty.LoanReplaceB_m82A b vs[k].toBC Q' N.toBC u.toBC σ' →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hxr : ∀ {R : PathElems} {y : Value}, Read u R y →
      ((∀ ℓ a₀ a p0 p w, y ≠ .mutBorrow ℓ a₀ a p0 p w) ∧
        (∀ ℓ a₀ t₀ a t, y ≠ .shrBorrow ℓ a₀ t₀ a t)) ∨ ∃ R', Read N R' y)
    (hanc : ∀ {Γa : BC.LftCtx},
      (N.AnchorsDead Γa → u.AnchorsDead Γa) ∧ (N.AnchorsContained Γa → u.AnchorsContained Γa))
    (hkept : N.ResKept u) :
    ∃ Ω', Env.FoldFieldRewrite D Δ Γ N u Ω Ω' ∧
      Reorg D Δ Γ Ω Γ Ω' ∧ Env.RealState_m68D D Δ Γ Ω' ∧ Env.RealRel_m68D Ω Ω' ∧
      i < Ω'.curFrame.bindings.length ∧
      ∃ (root' : Value), Ω'.bindings[i]? = some (.named x, root') ∧
        Write root (Q₀ ++ .field k :: Q) u root' ∧ Ω' = Ω.update i root' := by
  have hwf := hs.1
  have hhw := hs.2.1
  obtain ⟨f', hwP⟩ := read_write_exists hrN u
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hrep := hsQ.write_toBC hrN hwP
  have hFR : Env.FoldFieldRewrite D Δ Γ N u Ω (Ω.update i out) :=
    ⟨i, x, root, out, Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, Q, f', hcur, hget, hQ₀, hrK, hwK,
      hsQ.loanSpine, hrN, hwP, hleaf, hxwf, hxal, hre _ hrep, rfl⟩
  have hre' := hFR.reorg hwf hhw hs.2.2.1 hs.2.2.2.1 hxr hanc
  obtain ⟨hr, hs', hrel⟩ := hFR.realStep_m68D hs hre' hkept
  refine ⟨_, hFR, hr, hs', hrel, ?_, out, ?_,
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK, rfl⟩
  · rw [Env.curFrame_bindings_length_update]
    exact hcur
  · rw [Env.bindings_update Ω i out hget]
    simp [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1]

/-- **A rewrite of a node of a current-frame folded field as a REAL step** (the generic form of
    `Env.realNestedRetarget_m69D`): the node `N` at the loan path `Q` of the field `k` of a folded
    value of the current binding `i` is replaced by `u`, with `N ≤ u` (LLBCα, at `N`'s index, for
    every loan set), `u` well formed and valid there, the enclosing field re-checked with `N`'s
    view replaced by `u`'s (`hre`), and `Env.FoldFieldRewrite.reorg`'s side conditions: `u`'s
    borrows are `N`'s (`hxr`), its fold anchors are `N`'s (`hanc`), its unreserved loans are kept
    (`hkept`). The step is an `Env.FoldFieldRewrite` (class `rewrite`), a `Reorg` keeping
    `Env.RealState_m68D` and the relation; afterwards `u` is read at the same path. Round m104D:
    the kind-`false` instance of `Env.realNestedRewriteWB_m104D`. -/
theorem Env.realNestedRewrite_m75D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {Q : PathElems} {Q' : BC.PathElems} {N u : Value}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsQ : vs[k].SLPathFP Q Q') (hrN : Read vs[k] Q N)
    (hleaf : ∀ Λ, Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] Q) Λ N u)
    (hxwf : u.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] Q))
    (hxal : u.AllValidLifetimes (Env.hctx Γ Ω))
    (hre : ∀ σ', BC.Ty.LoanReplaceFP vs[k].toBC Q' N.toBC u.toBC σ' →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hxr : ∀ {R : PathElems} {y : Value}, Read u R y →
      ((∀ ℓ a₀ a p0 p w, y ≠ .mutBorrow ℓ a₀ a p0 p w) ∧
        (∀ ℓ a₀ t₀ a t, y ≠ .shrBorrow ℓ a₀ t₀ a t)) ∨ ∃ R', Read N R' y)
    (hanc : ∀ {Γa : BC.LftCtx},
      (N.AnchorsDead Γa → u.AnchorsDead Γa) ∧ (N.AnchorsContained Γa → u.AnchorsContained Γa))
    (hkept : N.ResKept u) :
    ∃ Ω', Env.FoldFieldRewrite D Δ Γ N u Ω Ω' ∧
      Reorg D Δ Γ Ω Γ Ω' ∧ Env.RealState_m68D D Δ Γ Ω' ∧ Env.RealRel_m68D Ω Ω' ∧
      ∃ (root' : Value), Ω'.bindings[i]? = some (.named x, root') ∧
        Read root' (Q₀ ++ .field k :: Q) u := by
  obtain ⟨Ω', hFR, hr, hs', hrel, -, root', hget', hw, -⟩ :=
    Env.realNestedRewriteWB_m104D (b := false) hs hcur hget hQ₀ hrK hk hsQ hrN hleaf hxwf hxal hre
      hxr hanc hkept
  exact ⟨Ω', hFR, hr, hs', hrel, root', hget', hw.readback⟩

/-- **Round trip (`adtStructAdt`), first step: the header retarget of a nested fold, lifetime and
    type arguments, as a REAL step.** As `Env.realNestedRetarget_m69D`, with the lifetime
    arguments `αs₂'` of the target also installed. Crate RTA: `N = w`, `τs₂' = [&∅ mut (B | B)]`;
    afterwards `w`'s own field typing drops the subject (Dead-Right at the borrow: a row). -/
theorem Env.realNestedRetargetL_m75D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {Q : PathElems} {Q' : BC.PathElems}
    {T₂ : String} {n₂ : Nat} {αs₂ αs₂' : List (Option Lifetime)} {θ₂ : BC.Ty}
    {τs₂ τs₂' : List BC.Ty} {ws : List Value} {ηs₂ : List Lifetime} {ζ₂ : Option Lifetime}
    {φ₂ : Bool}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsQ : vs[k].SLPathFP Q Q')
    (hrN : Read vs[k] Q (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws ηs₂ ζ₂ φ₂))
    (hαlen : αs₂'.length = αs₂.length)
    (hlen : τs₂.length = τs₂'.length)
    (hc : ∀ j (hj : j < τs₂.length), BC.Compat D τs₂[j] (τs₂'[j]'(hlen ▸ hj)))
    (hhdr : ∀ Α', BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α'
      (.adt T₂ (αs₂.map BC.LftVar.ofOpt) τs₂) (.adt T₂ (αs₂'.map BC.LftVar.ofOpt) τs₂'))
    (hwτ : ∀ τ ∈ τs₂', τ.WellFormed D Δ.toBC)
    (hvα : ∀ α ∈ αs₂', BC.LftValid (Env.hctx Γ Ω) α)
    (hvτ : ∀ τ ∈ τs₂', τ.ValidLifetimes (Env.hctx Γ Ω))
    (hfld : ∀ T_d, D.HasTypeDecl T₂ T_d → ∀ j (hj : j < ws.length)
      (hj' : j < (T_d.fieldTypesExists n₂ αs₂' τs₂' (ηs₂.map some)).length),
      BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ₂)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) vs[k] Q)
        ws[j].toBC (T_d.fieldTypesExists n₂ αs₂' τs₂' (ηs₂.map some))[j])
    (hre : ∀ σ', BC.Ty.LoanReplaceFP vs[k].toBC Q'
        (Value.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws ηs₂ ζ₂ φ₂).toBC
        (Value.adt T₂ n₂ false (some (αs₂', θ₂)) τs₂' ws ηs₂ ζ₂ φ₂).toBC σ' →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    ∃ Ω', Env.FoldFieldRewrite D Δ Γ (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws ηs₂ ζ₂ φ₂)
        (.adt T₂ n₂ false (some (αs₂', θ₂)) τs₂' ws ηs₂ ζ₂ φ₂) Ω Ω' ∧
      Reorg D Δ Γ Ω Γ Ω' ∧ Env.RealState_m68D D Δ Γ Ω' ∧ Env.RealRel_m68D Ω Ω' ∧
      ∃ (root' : Value), Ω'.bindings[i]? = some (.named x, root') ∧
        Read root' (Q₀ ++ .field k :: Q)
          (.adt T₂ n₂ false (some (αs₂', θ₂)) τs₂' ws ηs₂ ζ₂ φ₂) := by
  have hD : D.WellFormed := hs.1.declsWf
  obtain ⟨hnwf, halN⟩ := Env.nestedNode_wf_m75D hs hget hQ₀ hrK hk hsQ hrN
  obtain ⟨hxwf, hleaf⟩ := Value.foldedRetargetL_m75D hD hnwf hαlen hlen hc hhdr hwτ hfld
  have hxal : (Value.adt T₂ n₂ false (some (αs₂', θ₂)) τs₂' ws ηs₂ ζ₂ φ₂).AllValidLifetimes
      (Env.hctx Γ Ω) := by
    obtain ⟨-, -, h3, h4, h5⟩ := halN
    exact ⟨hvα, hvτ, h3, h4, h5⟩
  exact Env.realNestedRewrite_m75D hs hcur hget hQ₀ hrK hk hsQ hrN hleaf hxwf hxal hre
    (fun hr => Value.read_sameFields_m75D hr)
    (fun {Γa} => ⟨fun h => by simpa [Value.AnchorsDead] using h,
      fun h => by simpa [Value.AnchorsContained] using h⟩)
    (fun r hr => by simpa [Value.resFalseLoans] using hr)

/-- **Adt-Struct at a nested fold, first step: the in-place unfold as a REAL step** (round
    m104D: at a loan path of either kind; `Env.realNestedUnfold_m75D` is the kind `false`). The
    folded structure value `N = T₂⟨αs₂, τs₂⟩{ws}` (constructor without existential lifetimes) at the loan
    path `Q` of the field `k` of a folded value of the current binding `i` becomes the constructed
    value `T₂.C{ws}` with the layout annotations `τs₂'` of the target, when the enclosing field
    re-checks with `N`'s header replaced by the constructor application of the fields' views
    (`hre`; from Subtype-Adt-Struct's field premises, `N`'s own field typing and Subtype-Cons).
    Crate RTS: `N = w` inside `v : V<W(A₀; &∅ mut (B | B))>`; afterwards the descent passes the
    constructed `w` by Subtype-Cons and finds the Dead-Right at the borrow (a row). Round m493B:
    also the located write and the step's target (the data `Env.stepFF_of_write_m493B` reads). -/
theorem Env.realNestedUnfoldB_m104D {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {Q : PathElems} {Q' : BC.PathElems}
    {T₂ : String} {n₂ : Nat} {αs₂ : List (Option Lifetime)} {θ₂ : BC.Ty}
    {τs₂ τs₂' : List BC.Ty} {ws : List Value} {φ₂ : Bool}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsQ : vs[k].SLPathB_m82A b Q Q')
    (hrN : Read vs[k] Q (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws [] none φ₂))
    (hex : ∀ T_d, D.HasTypeDecl T₂ T_d → T_d.ctorExists n₂ = [])
    (hlen : τs₂.length = τs₂'.length)
    (hc : ∀ j (hj : j < τs₂.length), BC.Compat D τs₂[j] (τs₂'[j]'(hlen ▸ hj)))
    (hwτ : ∀ τ ∈ τs₂', τ.WellFormed D Δ.toBC)
    (hcf : ∀ T_d, D.HasTypeDecl T₂ T_d → ∀ j (hj : j < ws.length)
      (hj' : j < (T_d.fieldTypes n₂ (List.replicate T_d.lifetimes.length none) τs₂').length),
      BC.Compat D ws[j].toBC
        (T_d.fieldTypes n₂ (List.replicate T_d.lifetimes.length none) τs₂')[j])
    (hre : ∀ σ', BC.Ty.LoanReplaceB_m82A b vs[k].toBC Q'
        (Value.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws [] none φ₂).toBC
        (Value.adt T₂ n₂ true none τs₂' ws [] none false).toBC σ' →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    ∃ Ω', Env.FoldFieldRewrite D Δ Γ (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws [] none φ₂)
        (.adt T₂ n₂ true none τs₂' ws [] none false) Ω Ω' ∧
      Reorg D Δ Γ Ω Γ Ω' ∧ Env.RealState_m68D D Δ Γ Ω' ∧ Env.RealRel_m68D Ω Ω' ∧
      ∃ (root' : Value), Ω'.bindings[i]? = some (.named x, root') ∧
        Read root' (Q₀ ++ .field k :: Q) (.adt T₂ n₂ true none τs₂' ws [] none false) ∧
        Write root (Q₀ ++ .field k :: Q) (.adt T₂ n₂ true none τs₂' ws [] none false) root' ∧
        Ω' = Ω.update i root' := by
  obtain ⟨hnwf, halN⟩ := Env.nestedNodeL_wf_m104D hs hget hQ₀ hrK hk hsQ.loanSpine hrN
  obtain ⟨hxwf, hleaf⟩ := Value.foldedUnfold_m75D hnwf hex hlen hc hwτ hcf
  have hxal : (Value.adt T₂ n₂ true none τs₂' ws [] none false).AllValidLifetimes
      (Env.hctx Γ Ω) := by
    obtain ⟨-, -, -, h4, h5⟩ := halN
    exact ⟨h4, h5⟩
  obtain ⟨Ω', hFR, hr, hs', hrel, -, root', hget', hw, hΩ'⟩ :=
    Env.realNestedRewriteWB_m104D hs hcur hget hQ₀ hrK hk hsQ hrN hleaf hxwf hxal hre
      (fun hr => Value.read_sameFields_m75D hr)
      (fun {Γa} => ⟨fun h => by simpa [Value.AnchorsDead] using h,
        fun h => by simpa [Value.AnchorsContained] using h⟩)
      (fun r hr => by simpa [Value.resFalseLoans] using hr)
  exact ⟨Ω', hFR, hr, hs', hrel, root', hget', hw.readback, hw, hΩ'⟩

/-- **Adt-Struct at a nested fold, first step: the in-place unfold as a REAL step.** The folded
    structure value `N = T₂⟨αs₂, τs₂⟩{ws}` (constructor without existential lifetimes) at the loan
    path `Q` of the field `k` of a folded value of the current binding `i` becomes the constructed
    value `T₂.C{ws}` with the layout annotations `τs₂'` of the target, when the enclosing field
    re-checks with `N`'s header replaced by the constructor application of the fields' views
    (`hre`; from Subtype-Adt-Struct's field premises, `N`'s own field typing and Subtype-Cons).
    Crate RTS: `N = w` inside `v : V<W(A₀; &∅ mut (B | B))>`; afterwards the descent passes the
    constructed `w` by Subtype-Cons and finds the Dead-Right at the borrow (a row). -/
theorem Env.realNestedUnfold_m75D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q₀ : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {Q : PathElems} {Q' : BC.PathElems}
    {T₂ : String} {n₂ : Nat} {αs₂ : List (Option Lifetime)} {θ₂ : BC.Ty}
    {τs₂ τs₂' : List BC.Ty} {ws : List Value} {φ₂ : Bool}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ₀ : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsQ : vs[k].SLPathFP Q Q')
    (hrN : Read vs[k] Q (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws [] none φ₂))
    (hex : ∀ T_d, D.HasTypeDecl T₂ T_d → T_d.ctorExists n₂ = [])
    (hlen : τs₂.length = τs₂'.length)
    (hc : ∀ j (hj : j < τs₂.length), BC.Compat D τs₂[j] (τs₂'[j]'(hlen ▸ hj)))
    (hwτ : ∀ τ ∈ τs₂', τ.WellFormed D Δ.toBC)
    (hcf : ∀ T_d, D.HasTypeDecl T₂ T_d → ∀ j (hj : j < ws.length)
      (hj' : j < (T_d.fieldTypes n₂ (List.replicate T_d.lifetimes.length none) τs₂').length),
      BC.Compat D ws[j].toBC
        (T_d.fieldTypes n₂ (List.replicate T_d.lifetimes.length none) τs₂')[j])
    (hre : ∀ σ', BC.Ty.LoanReplaceFP vs[k].toBC Q'
        (Value.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws [] none φ₂).toBC
        (Value.adt T₂ n₂ true none τs₂' ws [] none false).toBC σ' →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) σ'
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    ∃ Ω', Env.FoldFieldRewrite D Δ Γ (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws [] none φ₂)
        (.adt T₂ n₂ true none τs₂' ws [] none false) Ω Ω' ∧
      Reorg D Δ Γ Ω Γ Ω' ∧ Env.RealState_m68D D Δ Γ Ω' ∧ Env.RealRel_m68D Ω Ω' ∧
      ∃ (root' : Value), Ω'.bindings[i]? = some (.named x, root') ∧
        Read root' (Q₀ ++ .field k :: Q) (.adt T₂ n₂ true none τs₂' ws [] none false) ∧
        Write root (Q₀ ++ .field k :: Q) (.adt T₂ n₂ true none τs₂' ws [] none false) root' ∧
        Ω' = Ω.update i root' :=
  Env.realNestedUnfoldB_m104D (b := false) hs hcur hget hQ₀ hrK hk hsQ hrN hex hlen hc hwτ hcf hre

/-- The unfold keeps the count of open mutable borrows (the fields are kept). -/
theorem Value.openMbCount_unfold_m75D {T : String} {n : Nat} {h : Option AdtHeader}
    {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} :
    (Value.adt T n true none τs' vs [] none false).openMbCount =
      (Value.adt T n false h τs vs ηs ζ φ).openMbCount := by
  simp [Value.openMbCount]

/-! ## Live reservations related by a forgetting rule (Dead-Right, Bot) -/

/-- **A well-formed live reservation whose view is forgettable outside a borrow has dead
    lifetimes** (round m75D): forgettability at `inside = false` makes the future loan's lifetime
    `β` dead (Forgettable-ReservedLoan, Forgettable-MutableLoan), and well-formedness orders
    `α ≤ α₀ ≤ β₀ ≤ β`, so the reservation lifetime `α` is dead too. The borrow half of
    Forgettable-ReservedLoan then is the activation guard: the content's view is below the
    promise (in `Γ.kill α`) and forgettable inside (at `filterLe α Α'`). So Subtype-Bot and the
    Dead-Right rules at a live reservation are realized by the de-reservation D-RES, like
    Subtype-ReservedLoan-Activate. -/
theorem Value.liveRes_forget_dead_m75D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α Α' : BC.LftSet}
    (hD : D.WellFormed) {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty}
    {τs : List BC.Ty} {v_c : Value} {vis : Bool}
    (hwf : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).WellFormed D Δ Γ Α)
    (hf : BC.Forgettable D Δ.toBC Γ Α' false
      (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).toBC) :
    BC.LftDead Γ β ∧ BC.LftDead Γ α ∧
      BC.Subtype D Δ.toBC (Γ.killOpt α) ∅ v_c.toBC τ_p ∧
      BC.Forgettable D Δ.toBC Γ (BC.LftSet.filterLe Γ α Α') true v_c.toBC := by
  have hw := (hwf.weak hD).toBCWF
  have hh := hf.forgetHead hD hw
  simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hh
  obtain ⟨⟨hsub, hfc⟩, hβ, -, -⟩ := hh
  obtain ⟨h1, h2, h3, -⟩ := hwf
  have hβd : BC.LftDead Γ β := by simpa using hβ
  exact ⟨hβd, hβd.leDead (h1.trans (h3.trans h2)), hsub, hfc⟩

/-! ## The step classes with the rewrite's side conditions -/

/-- Proof-only (round m75D): **the REAL step classes, the generic rewrite restricted by the side
    conditions of `Env.FoldFieldRewrite.reorg`** (the new node's borrows and fold anchors are the
    old node's, its unreserved loans are kept). `Env.RealStepClass_m72D` takes every
    `Env.FoldFieldRewrite`, for which neither the `Reorg` nor any conjunct is provable in
    general; the producers in use (nested retarget, nested unfold) meet the side conditions. -/
inductive Env.RealStepClass_m75D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) :
    Env → Env → Prop
  | dr {Ω Ω' : Env} : Env.FoldDeadRightStep D Δ Γ Ω Ω' →
      (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω → Env.StepFF_m490B D Δ Γ Ω Ω') → Env.RealStepClass_m75D D Δ Γ Ω Ω'
  | dres {Ω Ω' : Env} : Env.FoldResFlipStep D Δ Γ Ω Ω' →
      (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω → Env.StepFF_m490B D Δ Γ Ω Ω') → Env.RealStepClass_m75D D Δ Γ Ω Ω'
  | arl {Ω Ω' : Env} : Env.FoldArlWrapStep D Δ Γ Ω Ω' →
      (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω → Env.StepFF_m490B D Δ Γ Ω Ω') → Env.RealStepClass_m75D D Δ Γ Ω Ω'
  | wrapV {Ω Ω' : Env} : Env.FoldWrapVStep₀ D Δ Γ Ω Ω' →
      (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω → Env.StepFF_m490B D Δ Γ Ω Ω') → Env.RealStepClass_m75D D Δ Γ Ω Ω'
  | wrapEC {Ω Ω' : Env} : Env.FoldWrapVStepEC_m72D (fun _ => True) D Δ Γ Ω Ω' →
      (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω → Env.StepFF_m490B D Δ Γ Ω Ω') → Env.RealStepClass_m75D D Δ Γ Ω Ω'
  | rewriteK {Ω Ω' : Env} {N u : Value} : Env.FoldFieldRewrite D Δ Γ N u Ω Ω' →
      (∀ {R : PathElems} {y : Value}, Read u R y →
        ((∀ ℓ a₀ a p0 p w, y ≠ .mutBorrow ℓ a₀ a p0 p w) ∧
          (∀ ℓ a₀ t₀ a t, y ≠ .shrBorrow ℓ a₀ t₀ a t)) ∨ ∃ R', Read N R' y) →
      (∀ {Γa : BC.LftCtx},
        (N.AnchorsDead Γa → u.AnchorsDead Γa) ∧
          (N.AnchorsContained Γa → u.AnchorsContained Γa)) →
      N.ResKept u →
      /- round m119D: the rider (F‴ₕ across the step; every producer meets it) -/
      Value.MbFoldBack_m119D N u →
      (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω → Env.StepFF_m490B D Δ Γ Ω Ω') → Env.RealStepClass_m75D D Δ Γ Ω Ω'
  /-- Round m111C (plan item A2a of `reports/bc3-wC-m109.md`): a rewrite whose LLBCα subtyping
      `N ≤ u` is asked at the actual loan set only (`Env.FoldFieldRewriteAt_m109C`), with the side
      conditions of `rewriteK` except the one on the borrows of `u` (dropped in round m121D: the
      borrow linkage follows from `Subtype.linked`, F‴ₕ from the rider), so a rewrite that RETYPES
      borrows (ACT-LIFT, `reports/bc3-wC-m117.md`) is in the class when it meets the rider. Its
      instance in use: the materialization of a shared loan by Subtype-SharedLoan-Right
      (`Env.realMaterializeShr_step_m111C`). -/
  | rewriteAt {Ω Ω' : Env} {N u : Value} : Env.FoldFieldRewriteAt_m109C D Δ Γ N u Ω Ω' →
      (∀ {Γa : BC.LftCtx},
        (N.AnchorsDead Γa → u.AnchorsDead Γa) ∧
          (N.AnchorsContained Γa → u.AnchorsContained Γa)) →
      N.ResKept u →
      /- round m119D: the rider (F‴ₕ across the step; every producer meets it); relaxed in round
         m121D to `Value.MbFoldBackLe_m121D` (content typings transported, not equal); restricted
         in round m126D to the contexts F‴ₕ reads (`Value.MbFoldBackLeK_m126D`) -/
      Value.MbFoldBackLeK_m126D D Δ (Env.hctx Γ Ω) N u →
      (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω → Env.StepFF_m490B D Δ Γ Ω Ω') → Env.RealStepClass_m75D D Δ Γ Ω Ω'
  /-- Round m375B (V1-R1, `reports/bc3-wI-m363.md`): a **toBC-preserving rewrite of a node at a
      current-frame folded-spine path** (`Env.ToBCRewriteAt_m363I`), with `rewriteAt`'s riders —
      the in-content rewrite of an ACTIVATED node (ARL / ARB, visible or in a fold field:
      `Env.actContentRewrite_m363I`, `Env.actContentRewriteB_m375B`), whose BC view is its stored
      header. -/
  | toBCRewrite {Ω Ω' : Env} {N u : Value} : Env.ToBCRewriteAt_m363I D Δ Γ N u Ω Ω' →
      (∀ {Γa : BC.LftCtx},
        (N.AnchorsDead Γa → u.AnchorsDead Γa) ∧
          (N.AnchorsContained Γa → u.AnchorsContained Γa)) →
      N.ResKept u →
      Value.MbFoldBackLeK_m126D D Δ (Env.hctx Γ Ω) N u →
      (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω → Env.StepFF_m490B D Δ Γ Ω Ω') → Env.RealStepClass_m75D D Δ Γ Ω Ω'

/-- **Every restricted step class is a `Reorg` keeping `Env.RealState_m68D` and the relation**
    (the proved part of `Env.RealStepKeeps_m72D`, for all classes at once). -/
theorem Env.RealStepClass_m75D.realStep {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) (h : Env.RealStepClass_m75D D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.RealState_m68D D Δ Γ Ω' ∧ Env.RealRel_m68D Ω Ω' := by
  cases h with
  | dr h =>
      obtain ⟨hr, hs', hrel, -⟩ := h.realStep_m68D hs
      exact ⟨hr, hs', hrel⟩
  | dres h => exact h.realStep_m68D hs
  | arl h => exact h.realStep_m68D hs
  | wrapV h => exact Env.FoldWrapVStepM.realStep_m71D hs h
  | wrapEC h => exact h.realStep_m72D hs
  | rewriteK h hxr hanc hkept _ =>
      exact h.realStep_m68D hs (h.reorg hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hxr hanc) hkept
  | rewriteAt h hanc hkept _ =>
      exact h.realStep hs (h.reorg hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hanc) hkept
  | toBCRewrite h hanc hkept _ =>
      exact h.realStep hs (h.reorg hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hanc) hkept

/-- **R10.3 across a restricted step** (round m490B, R10.3 round I): every class step carries,
    under R10.3, its R10.3 data (`Env.StepFF_m490B`: a fold-field rewrite re-checked at `∅`, or a
    rewrite keeping the BC view), and keeps the hidden lifetimes and the anchors, hence `Γ^Ω`. -/
theorem Env.RealStepClass_m75D.ff_m490B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) (h : Env.RealStepClass_m75D D Δ Γ Ω Ω')
    (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω' := by
  obtain ⟨-, -, hrel⟩ := h.realStep hs
  have hd : Env.StepFF_m490B D Δ Γ Ω Ω' := by
    cases h with
    | dr _ hF => exact hF hff
    | dres _ hF => exact hF hff
    | arl _ hF => exact hF hff
    | wrapV _ hF => exact hF hff
    | wrapEC _ hF => exact hF hff
    | rewriteK _ _ _ _ _ hF => exact hF hff
    | rewriteAt _ _ _ _ hF => exact hF hff
    | toBCRewrite _ _ _ _ hF => exact hF hff
  have hu : Ω'.upConstraints = Ω.upConstraints := by
    rcases hd with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
    · rfl
    · rfl
  have hW : Env.hctx Γ Ω' = Env.hctx Γ Ω :=
    Env.hctx_congr (fun a => by rw [hrel.2.1]) (fun q => by rw [hrel.2.2.1]) hu
  exact hd.ff hff hW

/-! ## The whole EC `sim_inv` across a restricted rewrite -/

/-- **A rewrite of a current-frame folded field with its `Reorg` bundle keeps the EC `sim_inv`,
    given `fks_view_all` of the target** (round m75D; the preservation obligation
    `Env.RealStepKeeps_m72D` for the classes `rewriteK`, `dres`, `arl`, up to one conjunct). The step is a retarget
    of one current-frame binding (`Env.RetargetFacts.updateCur`), so the conjuncts outside the
    landing and kill-step kits are kept by `Env.RetargetFacts.simInvariantKeptNoP3` (its
    kept-borrow and pass-row arguments are vacuous in the current frame); the two outer kill-step
    conjuncts by their `of_outerSame` transports; the EC landing conjuncts by
    `Env.FoldFieldRewrite.realStep_m68D`; the held twins are empty. `fks_view_all` (about the
    hidden-initial borrows of every frame) is the hypothesis `hfva`: the rewrite keeps the
    borrows (`hxr`), `Γ^Ω`, the hidden set and the anchors, but the transport along the changed
    paths is not written. -/
theorem Env.FoldFieldRewrite.keepsEC_of_reorg_m75D {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {N u : Value} {Ω Ω' : Env} (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω)
    (h : Env.FoldFieldRewrite D Δ Γ N u Ω Ω')
    (hre : Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors)
    (hkept : N.ResKept u)
    (hmb : ∀ (R : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w' : Value),
      Read u R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') →
      ∃ R' w, Read N R' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hfva : Env.FksViewHidUnprot_m112D D Δ Γ Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω' := by
  have hs := hI.realState_m68D
  obtain ⟨hr, hs', hrel⟩ := h.realStep_m68D hs hre hkept
  obtain ⟨-, -, -, -, -, hb, hhid, hancEq⟩ := hre
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', hcur, hget, hQ, hrK, hwK,
    -, hrN, hwP, -, -, -, -, rfl⟩ := h
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) u out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hres : root.ResKept out := Write.resKept_of_kept hwAll hrAll hkept
  have hf := Env.RetargetFacts.updateCur hs.2.1 hs.2.2.2.2.1 hget hcur hb hhid
    (hwK.toBC_congr hrK (Value.toBC_wrapFoldedField k _)) hres
  have hrest : ∀ j, j ≠ i → (Ω.update i out).bindings[j]? = Ω.bindings[j]? := fun j hj => by
    rw [Env.bindings_update Ω i out hget]
    exact List.getElem?_set_ne (Ne.symm hj)
  have hlen : (Ω.update i out).curFrame.bindings.length = Ω.curFrame.bindings.length :=
    Env.curFrame_bindings_length_update Ω i out
  have hc : ∀ E : Env, Env.consAnonList [] E = E := Env.consAnonList_nil
  have hno : Env.SimInvariantNoP3 D Δ Γ [] Ω :=
    ⟨hI.core, hI.closedCycles, hI.borrowDepAcyclic, hI.hiddenWf, hI.hiddenPinned, hI.pinnedLinks,
      hI.frozenKillSteps, hI.outerRevealedCovered, hI.anchorsContained, hI.varFrozen,
      hI.hiddenPinned2, hI.anchorsAcyclic, hI.frozenKillSteps2, hI.pmbAnchorsHidden,
      hI.phiFoldExists, hI.outerProtForms, hI.frozenKillStepsRef, hI.hiddenWfHeld,
      hI.upWf, hI.curHiddenPinned2V, hI.heldHiddenPinned2V⟩
  have hno' := hf.simInvariantKeptNoP3 hno hrest (fun _ => False)
    (fun π' ℓ α₀ α τ_p_0 τ_p w' hpos _ hout _ _ => by
      have h1 : (Ω.update i out).curFrame.bindings.length ≤ π'.pos := hout
      rw [hlen, hpos] at h1
      exact absurd h1 (by omega))
    (fun hle => absurd hcur (by omega))
    (fun _ => hf.curHiddenPinned2V_of_writeMb hno hget hrAll hwAll hmb)
  have hout : ∀ j, Ω.curFrame.bindings.length ≤ j →
      (Ω.update i out).bindings[j]? = Ω.bindings[j]? := fun j hj => hrest j (by omega)
  have hH : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hhid]
  have hA : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors := fun p => by rw [hancEq]
  have hk1 : Env.OuterProtKillForms D Δ Γ Ω := by simpa only [hc] using hI.outerProtKillForms
  have hk2 : Env.FksViewKillProt D Δ Γ Ω := by simpa only [hc] using hI.fksViewKillProt
  have hk3 : Env.OuterProtKillFormsH_m281I D Δ Γ Ω := by
    simpa only [hc] using hI.outerProtKillFormsH
  refine ⟨hr, ⟨hno'.core, hno'.closedCycles, hno'.borrowDepAcyclic, hno'.hiddenWf,
    hno'.hiddenPinned, hno'.pinnedLinks, hno'.frozenKillSteps, hno'.outerRevealedCovered,
    hno'.anchorsContained, hno'.varFrozen, hno'.hiddenPinned2, hno'.anchorsAcyclic,
    hno'.frozenKillSteps2, hno'.pmbAnchorsHidden, hno'.phiFoldExists, hno'.outerProtForms,
    hno'.frozenKillStepsRef, hno'.hiddenWfHeld, ?_, ?_, ?_, ?_, ?_,
    Env.HeldLoansLandedHS_m65D.nil D Γ _,
    (fun _ _ _ _ _ _ _ _ _ _ _ hk => by simp at hk), ?_, ?_, ?_, ?_, ?_,
    hno'.upWf, hno'.curHiddenPinned2V, Env.HeldHiddenPinned2V.nil Γ _⟩, hrel⟩
  · rw [hc]
    exact hs'.2.2.2.2.2.2.1
  · rw [hc]
    exact hs'.2.2.2.2.2.1
  · rw [hc]
    exact hk1.of_outerSame hlen hout hH hA
  · rw [hc]
    exact hk2.of_outerSame hlen hout hH hA
  · rw [hc]
    exact hk3.of_outerSame hlen hout hH hA
  · rw [hc]
    exact hfva
  · /- round m252B: `outer_unexposed` (a current-frame step: the outer bindings and the anchor
       pairs are kept) -/
    rw [hc]
    exact (show Env.MembersUnexposed_m210C D Γ Ω by simpa only [hc] using hI.outerUnexposed)
      |>.of_outerSub_m248B (fun j hj => ⟨hlen ▸ hj, hout j (hlen ▸ hj)⟩)
        (Env.memLfts_m210C_subset_m244B subset_rfl subset_rfl hA)
  · /- round m352A: `outer_nf_syn` (a current-frame step: the outer bindings, the hidden
       lifetimes and the anchor pairs are kept) -/
    rw [hc]
    exact (show Env.OuterNFSyn_m349I Γ Ω by simpa only [hc] using hI.outerNFSyn).of_outerSame
      hlen hout hH hA
  · /- round m364A: `outer_mb_syn` (a current-frame step: the outer bindings, the hidden
       lifetimes and the anchor pairs are kept) -/
    rw [hc]
    exact (show Env.OuterMbSyn_m353I Γ Ω by simpa only [hc] using hI.outerMbSyn).of_outerSame
      hlen hout hH hA
  · /- round m418B: `rb_hidden_eq` (the step is a retargeting, `RetargetedBindings.rbHiddenEq_m418B`) -/
    rw [hc]
    exact hb.rbHiddenEq_m418B (by simpa only [hc] using hI.rbHiddenEq)

/-- `Env.FoldFieldRewrite.keepsEC_of_reorg_m75D` under `Env.FoldFieldRewrite.reorg`'s side
    conditions (the class `rewriteK`: nested retarget, nested unfold). -/
theorem Env.FoldFieldRewrite.keepsEC_m75D {Δ : TyVarCtx} {Γ : BC.LftCtx} {N u : Value}
    {Ω Ω' : Env} (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω)
    (h : Env.FoldFieldRewrite D Δ Γ N u Ω Ω')
    (hxr : ∀ {R : PathElems} {y : Value}, Read u R y →
      ((∀ ℓ a₀ a p0 p w, y ≠ .mutBorrow ℓ a₀ a p0 p w) ∧
        (∀ ℓ a₀ t₀ a t, y ≠ .shrBorrow ℓ a₀ t₀ a t)) ∨ ∃ R', Read N R' y)
    (hanc : ∀ {Γa : BC.LftCtx},
      (N.AnchorsDead Γa → u.AnchorsDead Γa) ∧ (N.AnchorsContained Γa → u.AnchorsContained Γa))
    (hkept : N.ResKept u)
    (hfva : Env.FksViewHidUnprot_m112D D Δ Γ Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω' :=
  have hs := hI.realState_m68D
  h.keepsEC_of_reorg_m75D hI (h.reorg hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hxr hanc) hkept
    (fun _ ℓ α₀ a τ_p_0 τ_p w' hr =>
      (hxr hr).elim (fun h' => absurd rfl (h'.1 ℓ α₀ (some a) τ_p_0 τ_p w'))
        (fun ⟨R', hR'⟩ => ⟨R', w', hR'⟩))
    hfva

/-- **D-RES keeps the EC `sim_inv`, given `fks_view_all` of the target** (class `dres`). -/
theorem Env.FoldResFlipStep.keepsEC_m75D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω) (h : Env.FoldResFlipStep D Δ Γ Ω Ω')
    (hfva : Env.FksViewHidUnprot_m112D D Δ Γ Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω' := by
  have hs := hI.realState_m68D
  have hre := h.reorg hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
  obtain ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, h⟩ := h
  exact h.keepsEC_of_reorg_m75D hI hre (fun r hr => by simp_all [Value.resFalseLoans])
    (fun R ℓ' α₀' a τ_p_0 τ_p' w' hr => by
      obtain ⟨R', hR', -⟩ := Value.MbFoldBack_m119D.resFlip_m119D.1 R ℓ' α₀' a τ_p_0 τ_p' w' hr
      exact ⟨R', w', hR'⟩)
    hfva

/-- **ARL-WRAP keeps the EC `sim_inv`, given `fks_view_all` of the target** (class `arl`). -/
theorem Env.FoldArlWrapStep.keepsEC_m75D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hI : Env.SimInvariantEC_m68D D Δ Γ [] Ω) (h : Env.FoldArlWrapStep D Δ Γ Ω Ω')
    (hfva : Env.FksViewHidUnprot_m112D D Δ Γ Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧ Env.RealRel_m68D Ω Ω' := by
  have hs := hI.realState_m68D
  have hre := h.reorg hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1
  obtain ⟨N, α', τ_p', τ_c', β', X, h⟩ := h
  exact h.keepsEC_of_reorg_m75D hI hre (fun r hr => by simpa [Value.resFalseLoans] using hr)
    (fun R ℓ' α₀' a τ_p_0 τ_p' w' hr => by
      obtain ⟨R', hR', -⟩ := Value.MbFoldBack_m119D.arlWrap_m119D.1 R ℓ' α₀' a τ_p_0 τ_p' w' hr
      exact ⟨R', w', hR'⟩)
    hfva

end BorrowCheck.LLBCA

end
