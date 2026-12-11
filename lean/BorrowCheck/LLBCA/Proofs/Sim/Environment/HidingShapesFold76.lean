module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesRows76

@[expose] public section

/-! # The first halves of the nested-fold rows from the descent state (round m76D, F1)

Proof-only (`reports/bc3-wD-m76.md`). At a descent state (`Env.DescState_m73D`) whose node `N` is
a nested folded ADT, the open field `fold` of `Env.DropOpenR_m76D` is realized by a **neutral
step** (`Env.NeutralStep_m76D`) at `N`, then a row in the new state (round m75D's table):

* Subtype-Adt (crate TA) and the round trip `adtStructAdt` (crate RTA): the **header retarget**
  (`Env.descRetargetFirst_m76D`, from `Env.realNestedRetargetL_m75D`); for Subtype-Adt the
  retarget's premises are index-free (`Env.descTAFirst_m76D`);
* Subtype-Adt-Struct (crate RTS) and the round trip again: the **in-place unfold**
  (`Env.descUnfoldFirst_m76D`, from `Env.realNestedUnfold_m75D`; `Env.descRTSFirst_m76D`).

**Index alignment** (the round's decision point, `Tests/WD76IndexScratch.lean`): the rewrite is
checked at the node's *value-side* index, the descent's relation lives at the *target-side* index,
and the descent keeps neither direction of `BC.AlphaRetarget` between them (crates O1, O2,
kernel-checked). So the index-sensitive premise of each first half is explicit here:
* the header retarget needs `N`'s fields re-typed at the new header **at the value index**
  (`hfld`); for Subtype-Adt it follows from `N`'s own typing and an index-free field-type
  subtyping (`hfH`); for `adtStructAdt` it needs the rule's field premise at the value index (false
  at crate O1);
* the unfold needs the constructed node related to the target **at the target index** (`hnew`);
  for Adt-Struct it follows from `N`'s own field typing at the target index (`hNt`, false at crate
  O2 before the "hide" steps of the report's fix).

Also: `Write.openNodes_eq_m76D` and `Env.FoldFieldRewrite.neutral_m76D` (a restricted rewrite
whose new node has the old node's three counts is a neutral step). -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## Neutral steps from node-level counts -/

/-- **A write of a node with the same `openNodes_m72D` keeps the count of the whole value** (with
    no side condition: below a wrapper both sides count `0`). -/
theorem Write.openNodes_eq_m76D {w w' nv : Value} {P : PathElems} (hw : Write w P nv w') :
    ∀ {old : Value}, Read w P old → nv.openNodes_m72D = old.openNodes_m72D →
      w'.openNodes_m72D = w.openNodes_m72D := by
  induction hw with
  | base hP hout =>
      intro old hr heq
      subst hP hout
      cases Read.det hr (.base rfl rfl)
      exact heq
  | virtualMutLoan hv hP hout _ _ | activatedResLoan hv hP hout _ _ =>
      intro _ _ _
      subst hv hP hout
      simp [Value.openNodes_m72D]
  | var hv hP hout _ ih | derefBox hv hP hout _ ih | derefMutBorrow hv hP hout _ ih
  | cyclicMutBorrow hv hP hout _ ih | pinnedMutBorrow hv hP hout _ ih
  | fakeMutLoan hv hP hout _ ih | shrLoan hv hP hout _ ih | activatedResBorrow hv hP hout _ ih
  | resLoan hv hP hout _ ih | cyclicResLoan hv hP hout _ ih | ifThenElse hv hP hout _ ih
  | bot hv hP hout _ ih | deadMutBorrow hv hP hout _ ih | deadShrBorrow hv hP hout _ ih =>
      intro old hr heq
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hrc heq
      simp only [Value.openNodes_m72D]
      omega
  | @fieldTuple v₀ v_n out₀ v_i v_i' vs i projs Pi hv hi hP hout _ ih =>
      intro old hr heq
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hi] at hc
      cases hc
      have := ih hrc heq
      have hs := Values.openNodes_set_m72D (x := v_i') hi
      simp only [Value.openNodes_m72D]
      omega
  | @fieldAdt v₀ v_n out₀ υ_f υ' T n cons αs? τs υs ηs ζ φ f projs Pi hv hf hP hout _ ih =>
      intro old hr heq
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hf] at hc
      cases hc
      have := ih hrc heq
      have hs := Values.openNodes_set_m72D (x := υ') hf
      simp only [Value.openNodes_m72D]
      omega
  | @fieldVariants v₀ v_n out₀ υ_f υ' T n τs υs V f projs Pi hv hf hP hout _ ih =>
      intro old hr heq
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hf] at hc
      cases hc
      have := ih hrc heq
      have hs := Values.openNodes_set_m72D (x := υ') hf
      simp only [Value.openNodes_m72D]
      omega

/-- **A restricted rewrite whose new node has the old node's three counts is a neutral step**
    (proved; round m493B: with the step's R10.3 data under R10.3, `hF`). -/
theorem Env.FoldFieldRewrite.neutral_m76D {Δ : TyVarCtx} {Γ : BC.LftCtx} {N u : Value}
    {Ω Ω' : Env} (h : Env.FoldFieldRewrite D Δ Γ N u Ω Ω')
    (hxr : ∀ {R : PathElems} {y : Value}, Read u R y →
      ((∀ ℓ a₀ a p0 p w, y ≠ .mutBorrow ℓ a₀ a p0 p w) ∧
        (∀ ℓ a₀ t₀ a t, y ≠ .shrBorrow ℓ a₀ t₀ a t)) ∨ ∃ R', Read N R' y)
    (hanc : ∀ {Γa : BC.LftCtx},
      (N.AnchorsDead Γa → u.AnchorsDead Γa) ∧ (N.AnchorsContained Γa → u.AnchorsContained Γa))
    (hkept : N.ResKept u) (hmb : Value.MbFoldBack_m119D N u)
    (h1 : u.openMbCount = N.openMbCount)
    (h2 : u.rlTrueCount = N.rlTrueCount) (h3 : u.openNodes_m72D = N.openNodes_m72D)
    (hF : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω → Env.StepFF_m490B D Δ Γ Ω Ω') :
    Env.NeutralStep_m76D D Δ Γ Ω Ω' := by
  refine ⟨N, u, h, hxr, hanc, hkept, hmb, h.openMbCount_eq_m70D h1, ?_⟩
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', -, hget, -, hrK, hwK,
    -, hrN, hwP, -, -, -, -, rfl⟩ := h
  have hrAll : Read root (Q ++ .field k :: P) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hwAll : Write root (Q ++ .field k :: P) u out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have e2 : (Ω.update i out).rlTrueCount + N.rlTrueCount = Ω.rlTrueCount + u.rlTrueCount :=
    EnvWrite.rlTrueCount_add (π := ⟨i, Q ++ .field k :: P⟩) (.base hl hrAll) (.base hl hwAll rfl)
  have e3 := hwAll.openNodes_eq_m76D hrAll h3
  have e4 := Env.openNodes_update_m72D (out := out) hget
  exact ⟨by omega, by omega, hF⟩

/-! ## The header retarget at a descent node -/

/-- **The header retarget of a nested fold at a descent node as a neutral step** (proved, round
    m76D). At a descent state whose node is the folded `N = T₂⟨αs₂, τs₂⟩{ws}` and whose target is
    another instance `t = T₂⟨αs₂', τs₂'⟩`, given the BC subtyping of the headers at every index
    (`hhdr`), compatible well-formed new type arguments and `N`'s fields re-typed at the new header
    **at `N`'s value-side index** (`hfld`; the index-sensitive premise), the retarget is a neutral
    step and the new node is read at the same path. The re-check of the enclosing field is the
    descent's rebuild at the target itself; validity of the new arguments is the target's.
    Round m493B: outside R10.3 only (`hnff`; the pass uses `Env.descTAJA_m392B`). -/
theorem Env.descRetargetFirst_m76D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {Rrest : PathElems}
    {π : List HStep_m61D} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    {T₂ : String} {n₂ : Nat} {αs₂ αs₂' : List (Option Lifetime)} {θ₂ : BC.Ty}
    {τs₂ τs₂' : List BC.Ty} {ws : List Value} {ηs₂ : List Lifetime} {φ₂ : Bool}
    (hst : Env.DescState_m73D D Δ Γ Ω i F P a u R R'
      (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws ηs₂ none φ₂) Rrest π
      (.adt T₂ (αs₂'.map BC.LftVar.ofOpt) τs₂') Αn Γw)
    (hαlen : αs₂'.length = αs₂.length) (hlen : τs₂.length = τs₂'.length)
    (hc : ∀ j (hj : j < τs₂.length), BC.Compat D τs₂[j] (τs₂'[j]'(hlen ▸ hj)))
    (hhdr : ∀ Α', BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α'
      (.adt T₂ (αs₂.map BC.LftVar.ofOpt) τs₂) (.adt T₂ (αs₂'.map BC.LftVar.ofOpt) τs₂'))
    (hwτ : ∀ τ ∈ τs₂', τ.WellFormed D Δ.toBC)
    (hfld : ∀ T_d, D.HasTypeDecl T₂ T_d → ∀ j (hj : j < ws.length)
      (hj' : j < (T_d.fieldTypesExists n₂ αs₂' τs₂' (ηs₂.map some)).length),
      BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt none)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ F.root F.Q₀) F.fld R)
        ws[j].toBC (T_d.fieldTypesExists n₂ αs₂' τs₂' (ηs₂.map some))[j])
    (hnff : ¬ Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) :
    ∃ Ω₁, Env.NeutralStep_m76D D Δ Γ Ω Ω₁ ∧ ∃ (root' : Value),
      Ω₁.bindings[i]? = some (.named F.x, root') ∧
      Read root' (F.Q₀ ++ .field F.k :: R) (.adt T₂ n₂ false (some (αs₂', θ₂)) τs₂' ws ηs₂ none φ₂) := by
  obtain ⟨hpath, hread, -, -, -, hreb, -, htv, -⟩ := hst
  obtain ⟨hvα, hvτ⟩ := BC.Ty.ValidLifetimes_adt.mp htv
  have hnew : (Value.adt T₂ n₂ false (some (αs₂', θ₂)) τs₂' ws ηs₂ none φ₂).toBC =
      .adt T₂ (αs₂'.map BC.LftVar.ofOpt) τs₂' := by
    simp only [Value.toBC, adt_args_coe_m62D]
  obtain ⟨Ω₁, hfr, -, -, -, root', hget', hread'⟩ := Env.realNestedRetargetL_m75D hs F.hcur F.hget
    F.hQ F.hrK F.hk hpath hread hαlen hlen hc hhdr hwτ
    (fun α hα => BC.LftValidV_ofOpt.mp (hvα _ (List.mem_map_of_mem hα))) hvτ hfld
    (fun σ' hrep T_d hT hk' => by
      cases F.hT.unique hT
      exact (F.upTF_m490B (hreb _ σ' hrep (.refl hnew))).toSubtype)
  exact ⟨Ω₁, hfr.neutral_m76D (fun hr => Value.read_sameFields_m75D hr)
    (fun {Γa} => ⟨fun h => by simpa [Value.AnchorsDead] using h,
      fun h => by simpa [Value.AnchorsContained] using h⟩)
    (fun r hr => by simpa [Value.resFalseLoans] using hr)
    Value.MbFoldBack_m119D.retarget_m119D
    (by simp [Value.openMbCount]) (by simp [Value.rlTrueCount]) (by simp [Value.openNodes_m72D])
    (fun h => absurd h hnff), root', hget', hread'⟩

/-- **Subtype-Adt at a nested fold (crate TA): the first half from the descent state** (proved).
    The relation at the node is Subtype-Adt (its premises given: they do not read the index, so
    the headers are related at every index); the fields are re-typed at the new header by `N`'s
    own field typing (well-formedness, at the value-side index) followed by the field-type
    subtyping induced by the headers (`hfH`, at every index: `BC.TypeDecl.fieldTypesExists_subtype`
    gives it from the rule's premises; taken here as stated). No index alignment is needed.
    Round m493B: outside R10.3 only (`hnff`; the pass uses `Env.descTAJA_m392B`). -/
theorem Env.descTAFirst_m76D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {Rrest : PathElems}
    {π : List HStep_m61D} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    {T₂ : String} {n₂ : Nat} {αs₂ αs₂' : List (Option Lifetime)} {θ₂ : BC.Ty}
    {τs₂ τs₂' : List BC.Ty} {ws : List Value} {ηs₂ : List Lifetime} {φ₂ : Bool}
    (hst : Env.DescState_m73D D Δ Γ Ω i F P a u R R'
      (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ ws ηs₂ none φ₂) Rrest π
      (.adt T₂ (αs₂'.map BC.LftVar.ofOpt) τs₂') Αn Γw)
    {T_d₂ : BC.TypeDecl} (hT₂ : D.HasTypeDecl T₂ T_d₂)
    (hlenα : αs₂.length = αs₂'.length)
    (hα : ∀ j (hj : j < αs₂.length),
      BC.LftComp (Env.hctx Γ Ω) (T_d₂.lftVariance j) αs₂[j] (αs₂'[j]'(hlenα ▸ hj)))
    (hlenτ : τs₂.length = τs₂'.length)
    (hτ : ∀ j (hj : j < τs₂.length),
      BC.SubtypeVTF D Δ.toBC (Env.hctx Γ Ω) (T_d₂.tyVarVariance j) τs₂[j] (τs₂'[j]'(hlenτ ▸ hj)))
    (hcall : ∀ j (hj : j < τs₂.length), T_d₂.varIsCall j = true →
      BC.SubtypeMV D Δ.toBC (Env.hctx Γ Ω) .fnptr (T_d₂.tyVarVariance j) τs₂[j]
        (τs₂'[j]'(hlenτ ▸ hj)))
    (hwT' : ∀ j (hj : j < τs₂'.length), BC.Ty.WellFormed D Δ.toBC τs₂'[j])
    (hwT : ∀ j (hj : j < τs₂.length), BC.Ty.WellFormed D Δ.toBC τs₂[j])
    (hc : ∀ j (hj : j < τs₂.length), BC.Compat D τs₂[j] (τs₂'[j]'(hlenτ ▸ hj)))
    (hfH : ∀ Α', ∀ j (hj : j < (T_d₂.fieldTypesExists n₂ αs₂ τs₂ (ηs₂.map some)).length)
      (hj' : j < (T_d₂.fieldTypesExists n₂ αs₂' τs₂' (ηs₂.map some)).length),
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α' (T_d₂.fieldTypesExists n₂ αs₂ τs₂ (ηs₂.map some))[j]
        (T_d₂.fieldTypesExists n₂ αs₂' τs₂' (ηs₂.map some))[j])
    (hnff : ¬ Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) :
    ∃ Ω₁, Env.NeutralStep_m76D D Δ Γ Ω Ω₁ ∧ ∃ (root' : Value),
      Ω₁.bindings[i]? = some (.named F.x, root') ∧
      Read root' (F.Q₀ ++ .field F.k :: R) (.adt T₂ n₂ false (some (αs₂', θ₂)) τs₂' ws ηs₂ none φ₂) := by
  obtain ⟨hpath, hread, -⟩ := id hst
  obtain ⟨hnwf, -⟩ := Env.nestedNode_wf_m75D hs F.hget F.hQ F.hrK F.hk hpath hread
  obtain ⟨T_d, hT, -, -, -, -, -, -, hlenF, -, hty, -, -⟩ := hnwf
  cases hT.unique hT₂
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some,
    forall_const] at hlenF hty
  refine Env.descRetargetFirst_m76D hs F hst hlenα.symm hlenτ hc
    (fun Α' => (BC.SubtypeTF.adt rfl rfl hT₂ hlenα hα hlenτ hτ hcall hwT' hwT).toSubtype)
    (fun τ hτ' => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ'
      exact hwT' j hj) ?_ hnff
  intro T_d hT' j hj hj'
  cases hT'.unique hT₂
  have hjo : j < (T_d₂.fieldTypesExists n₂ αs₂ τs₂ (ηs₂.map some)).length := hlenF ▸ hj
  exact BC.SubtypeM.trans (hty j hj hjo) (hfH _ j hjo hj')

/-! ## The in-place unfold at a descent node -/

/-- **The in-place unfold of a nested fold at a descent node as a neutral step** (proved, round
    m76D). At a descent state whose node is the folded structure value
    `N = T₂⟨αs₂, τs₂⟩{ws}` (no existential lifetime), given the unfold's layout premises and the
    constructed node related to the target **at the target-side index** (`hnew`; the
    index-sensitive premise), the unfold is a neutral step and the constructed node is read at the
    same path. The re-check of the enclosing field is the descent's rebuild applied to `hnew`. -/
theorem Env.descUnfoldFirst_m76D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {Rrest : PathElems}
    {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    {T₂ : String} {n₂ : Nat} {αs₂ : List (Option Lifetime)} {θ₂ : BC.Ty}
    {τs₂ τs₂' : List BC.Ty} {ws : List Value} {φ₂ : Bool}
    (hst : Env.DescState_m73D D Δ Γ Ω i F P a u R R'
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
    ∃ Ω₁, Env.NeutralStep_m76D D Δ Γ Ω Ω₁ ∧ ∃ (root' : Value),
      Ω₁.bindings[i]? = some (.named F.x, root') ∧
      Read root' (F.Q₀ ++ .field F.k :: R) (.adt T₂ n₂ true none τs₂' ws [] none false) := by
  obtain ⟨hpath, hread, -, -, -, hreb, -⟩ := hst
  obtain ⟨Ω₁, hfr, -, -, -, root', hget', hread', hw, hΩ₁⟩ := Env.realNestedUnfold_m75D hs F.hcur
    F.hget F.hQ F.hrK F.hk hpath hread hex hlen hc hwτ hcf
    (fun σ' hrep T_d hT hk' => by
      cases F.hT.unique hT
      exact (F.upTF_m490B (hreb _ σ' hrep (by simpa only [Value.toBC] using hnew))).toSubtype)
  exact ⟨Ω₁, hfr.neutral_m76D (fun hr => Value.read_sameFields_m75D hr)
    (fun {Γa} => ⟨fun h => by simpa [Value.AnchorsDead] using h,
      fun h => by simpa [Value.AnchorsContained] using h⟩)
    (fun r hr => by simpa [Value.resFalseLoans] using hr)
    Value.MbFoldBack_m119D.unfold_m119D
    Value.openMbCount_unfold_m75D (by simp [Value.rlTrueCount])
    (by simp [Value.openNodes_m72D])
    (fun hff => F.stepFF_m493B (b := false) hpath hread hw hΩ₁
      (fun hN => ⟨fun _ _ _ hc => (by cases hc), hN.2⟩)
      (fun σ' hrep => (hreb _ σ' hrep (by simpa only [Value.toBC] using hnew)).toSubtype) hff),
    root', hget', hread'⟩

/-- **Subtype-Adt-Struct at a nested fold (crate RTS): the first half from the descent state**
    (proved). The relation at the node is Subtype-Adt-Struct to `t = T₂.C₀⟨τs'⟩ υs` (its premises
    given); the unfold to the annotations `τs'` relates to `t` by Subtype-Cons, whose field premises
    are `N`'s own field typing **at the target-side index** (`hNt`, the index-sensitive premise:
    false at crate O2 before the report's "hide" steps) followed by the rule's field premises. -/
theorem Env.descRTSFirst_m76D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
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
    (hNt : ∀ j (hj : j < ws.length),
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Αn ws[j].toBC
        ((T_d₂.fieldTypes 0 αs₂ τs₂)[j]'(hlenw ▸ hj)))
    (hcf : ∀ j (hj : j < ws.length)
      (hj' : j < (T_d₂.fieldTypes 0 (List.replicate T_d₂.lifetimes.length none) τs').length),
      BC.Compat D ws[j].toBC
        (T_d₂.fieldTypes 0 (List.replicate T_d₂.lifetimes.length none) τs')[j]) :
    ∃ Ω₁, Env.NeutralStep_m76D D Δ Γ Ω Ω₁ ∧ ∃ (root' : Value),
      Ω₁.bindings[i]? = some (.named F.x, root') ∧
      Read root' (F.Q₀ ++ .field F.k :: R) (.adt T₂ 0 true none τs' ws [] none false) := by
  have hD : D.WellFormed := hs.1.declsWf
  obtain ⟨hpath, hread, -⟩ := id hst
  obtain ⟨hnwf, -⟩ := Env.nestedNode_wf_m75D hs F.hget F.hQ F.hrK F.hk hpath hread
  have hvs : Values.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ F.root F.Q₀) F.fld R) ws
      false := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hvs, -⟩ := hnwf
    exact hvs
  refine Env.descUnfoldFirst_m76D hs F hst (fun T_d hT => by cases hT.unique hT₂; exact hex)
    hlenτ hc (fun τ hτ' => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ'
      exact hwT' j hj)
    (fun T_d hT j hj hj' => by
      cases hT.unique hT₂
      exact hcf j hj hj') ?_
  refine .cons rfl rfl rfl (fun _ _ => BC.Compat.reflOld rfl) (by simp [hlenw, hlenυ])
    (fun k hk => ?_) hwT'
  have hkw : k < ws.length := by simpa using hk
  have hwk : (ws[k]'hkw).toBC.WellFormed D Δ.toBC :=
    ((Values.WellFormed.get hvs k hkw).weak hD).toBCWF
  have h1 := BC.SubtypeM.trans (hNt k hkw) (hfl k (hlenw ▸ hkw)).toSubtype
  simpa only [List.getElem_map] using BC.Subtype.toTransFree hD hwk h1

end BorrowCheck.LLBCA

end
