module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitCascade
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FFEnv487
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitWrapDR
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.WrapV
public import BorrowCheck.LLBCA.Proofs.Typing.StructAlongDeadRight

/-!
# R10.3 across the exit cascade (round m487A)

`reports/bc3-wA-m487.md`. The exit cascade's steps (`Env.ExitCascadeStep`, 13 kinds) against R10.3
(`Env.FoldedFieldsAtEmpty`):

* the steps writing in an activated node's content (kinds 3 ActNORM, 7 ActDEMOTE, 8 ActHIDE,
  9 SYNC-A, 11 ActMAT, 12 ActNUNFOLD) keep the BC view of the activated node, so every folded
  ancestor keeps its field typing (`Env.FoldedFieldsAtEmpty.writeSameView_m487A`); the new content
  keeps R10.3 node by node. **Proved here, no hypothesis.**
* kind 13 ActNRAISE: likewise, the re-headed fold's node condition by the variance disjunct of its
  header data (`Value.FFRoot.reheadVariance`); the round-trip disjunct needs the new header's field
  typing at `∅` (C2), a hypothesis here.
* kind 10 NUNFOLD: the parent's re-check at `∅` follows from R10.3 itself (m482I's
  `unfold_toBC_sub_ff`: the unfolded view is below the folded one at every index); **proved here,
  no hypothesis**.
* the steps rewriting a fold's field (kinds 1 LOWER, 2 NORM, 4 SYNC, 5 DEMOTE, 6 NRAISE, the field
  WRAPs) keep R10.3 when the new field re-checks at `∅` (`Env.FoldedFieldsAtEmpty.foldField_m487A`,
  C3); their new field's own R10.3 is proved here node by node (`Value.FFAR.lowerNode_m487A`, …).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

section
variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-! ### The two environment-level write lemmas -/

/-- **R10.3 across a write keeping the written node's BC view** (G-a: a write in an activated
    node's content, the node rewritten with its BC view kept). -/
theorem Env.FoldedFieldsAtEmpty.writeSameView_m487A {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : Binder} {root out u u' : Value} {Q : PathElems} (h : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hr : Read root Q u) (hw : Write root Q u' out)
    (hto : u'.toBC = u.toBC) (hu' : u'.FFAR D Δ (Env.hctx Γ Ω))
    (hW : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω) :
    Env.FoldedFieldsAtEmpty D Δ Γ [] (Ω.update i out) :=
  h.update_same_m487A hget hW ((h.root_m487A hget).write_toBC hw hr hu' hto)

/-- **R10.3 across the rewrite of a fold's field re-checked at `∅`** (G-b, C3: the generic cascade
    / pass move inside a fold field). -/
theorem Env.FoldedFieldsAtEmpty.foldField_m487A {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : Binder} {root out f' : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    (h : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hk : k < vs.length) (hf' : f'.FFAR D Δ (Env.hctx Γ Ω))
    (hre0 : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) ∅ f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hW : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω) :
    Env.FoldedFieldsAtEmpty D Δ Γ [] (Ω.update i out) :=
  h.update_same_m487A hget hW
    ((h.root_m487A hget).writeField hrK hwK hk hf' fun T_d hT hk' => hre0 T_d hT hk')

/-! ### New nodes, node by node -/

/-- An activated node with its content replaced keeps R10.3 when the new content does. -/
theorem Value.FFAR.actSet_m487A {Γ : BC.LftCtx} {u c' : Value} {τ_s : BC.Ty}
    (hs : u.actStored = some τ_s) (hc' : c'.FFAR D Δ Γ) : (u.actSet c').FFAR D Δ Γ := by
  cases u with
  | activatedResBorrow => simpa only [Value.actSet, Value.FFAR] using hc'
  | activatedResLoan => simpa only [Value.actSet, Value.FFAR] using hc'
  | _ => simp [Value.actStored] at hs

/-- The content of an activated node keeps R10.3. -/
theorem Value.FFAR.actContent_m487A {Γ : BC.LftCtx} {u c : Value} (h : u.FFAR D Δ Γ)
    (hc : u.childAt .loan = some c) : c.FFAR D Δ Γ :=
  (Value.FFAR_iff_children.mp h).2 .loan c hc

/-- A node replaced by one with the same children and no folded header keeps R10.3. -/
theorem Value.FFAR.sameChildren_m487A {Γ : BC.LftCtx} {old new : Value} (h : old.FFAR D Δ Γ)
    (hroot : new.FFRoot D Δ Γ) (hc : ∀ e, new.childAt e = old.childAt e) : new.FFAR D Δ Γ :=
  Value.FFAR_iff_children.mpr ⟨hroot, fun e c hce =>
    (Value.FFAR_iff_children.mp h).2 e c ((hc e) ▸ hce)⟩

/-- **A node rewritten at a loan spine** by one with the same children (no folded header): the
    value keeps R10.3 (NORM's mutable borrow, DEMOTE's / ActDEMOTE's reserved loan, ActHIDE's shared
    loan, SYNC / SYNC-A's activated reserved loan). -/
theorem Value.FFAR.spineSameChildren_m487A {Γ : BC.LftCtx} {act : Bool} {c c' old new : Value}
    {P : PathElems} (h : c.FFAR D Δ Γ) (hP : c.LoanSpineAlong act P) (hr : Read c P old)
    (hw : Write c P new c') (hroot : new.FFRoot D Δ Γ)
    (hch : ∀ e, new.childAt e = old.childAt e) : c'.FFAR D Δ Γ :=
  h.write_spine hP hw ((h.read hr).sameChildren_m487A hroot hch)

/-- **The unfolded node of a NUNFOLD / ActNUNFOLD keeps R10.3**: the constructed value has the
    folded value's fields. -/
theorem Value.FFAR.unfoldNode_m487A {Γ : BC.LftCtx} {T : String} {n : Nat} {hd : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (h : (Value.adt T n false hd τs vs ηs ζ φ).FFAR D Δ Γ) :
    (Value.adt T n true none τs vs [] none false).FFAR D Δ Γ :=
  ⟨fun _ _ _ hc => (by cases hc), h.2⟩

/-- **A dead wrap of a node keeps R10.3** (WRAP-DR's / WRAP's `Value.DeadWrapOf`). -/
theorem Value.FFAR.deadWrap_m487A {Γ : BC.LftCtx} {d m : Value} (hd : d.DeadWrapOf m)
    (hm : m.FFAR D Δ Γ) : d.FFAR D Δ Γ := by
  rcases hd with ⟨β, τ'_p, τ'_c, rfl⟩ | ⟨β, τ', rfl⟩
  · simpa only [Value.FFAR] using hm
  · simpa only [Value.FFAR] using hm

/-- **LOWER's new field keeps R10.3** (`Value.FFAR.lower_field` with the step's dichotomy "kept, or
    dead and lowered to `∅`" as the variance premise, `BC.LftComp.of_deadToEmpty`). -/
theorem Value.FFAR.lowerNode_m487A {Γ : BC.LftCtx} {act : Bool} {f f' : Value} {P : PathElems}
    {T₁ : String} {n₁ : Nat} {αs₁ αs'₁ : List (Option Lifetime)} {θ₁ : BC.Ty} {τs₁ : List BC.Ty}
    {vs₁ : List Value} {ηs₁ : List Lifetime} {φ₁ : Bool} {T_d₁ : BC.TypeDecl}
    (hD : D.WellFormed) (h : f.FFAR D Δ Γ) (hP : f.LoanSpineAlong act P)
    (hr : Read f P (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁))
    (hw : Write f P (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) f')
    (hT₁ : D.HasTypeDecl T₁ T_d₁) (hlen₁ : αs₁.length = αs'₁.length)
    (hlow : ∀ j (hj : j < αs₁.length), αs'₁[j]'(hlen₁ ▸ hj) = αs₁[j] ∨
      (BC.LftDead Γ αs₁[j] ∧ αs'₁[j]'(hlen₁ ▸ hj) = none))
    (hτs : T_d₁.typeVars.length = τs₁.length)
    (hargs : ∀ v ∈ τs₁, v.WellFormed D Δ.toBC) : f'.FFAR D Δ Γ :=
  h.lower_field hD hP hr hw hT₁ hlen₁ (fun j hj => BC.LftComp.of_deadToEmpty _ (hlow j hj)) hτs
    hargs

/-- The children of a node rewritten in place by a node of the same kind (the leaf rewrites of
    the cascade: a view, a visibility, a reservation, a future changed) are the same: every
    `Value.childAt` of these pairs agrees, by `rfl` on each path element. -/
private theorem Value.sameChildrenAll_m487A {old new : Value}
    (h : ∀ e, new.childAt e = old.childAt e := by
      intro e
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl) :
    ∀ e, new.childAt e = old.childAt e := h

/-! ### The activated-content kinds (no hypothesis) -/

/-- The hidden-context equality of a step keeping the hidden lifetimes and the anchor pairs. -/
theorem Env.hctx_eq_of_hidden_anchors_m487A {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors)
    (hu : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.hctx Γ Ω' = Env.hctx Γ Ω :=
  Env.hctx_congr (fun a => by rw [hhid]) (fun q => by rw [hanc]) hu

/-- **The activated-content write of the cascade keeps R10.3**: the activated node `u` at `Q`
    gets its content `c` replaced by `c'`, R10.3 holding for `c'` given it for `c`. -/
theorem Env.FoldedFieldsAtEmpty.actContentWrite_m487A {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : Binder} {root out u c c' : Value} {Q : PathElems} {τ_s : BC.Ty}
    (h : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hrK : Read root Q u) (hwK : Write root Q (u.actSet c') out) (hs : u.actStored = some τ_s)
    (hc : u.childAt .loan = some c)
    (hc' : c.FFAR D Δ (Env.hctx Γ Ω) → c'.FFAR D Δ (Env.hctx Γ Ω))
    (hW : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω) :
    Env.FoldedFieldsAtEmpty D Δ Γ [] (Ω.update i out) := by
  have hu := h.read_m487A hget hrK
  exact h.writeSameView_m487A hget hrK hwK (Value.actStored_toBC hs c')
    (Value.FFAR.actSet_m487A hs (hc' (hu.actContent_m487A hc))) hW

/-- **Kind 3 ActNORM keeps R10.3.** -/
theorem Env.ActNormStep.ff_m487A {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env}
    (h : Env.ActNormStep D Δ Γ i Ω Ω') (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω)
    (hW : Env.hctx Γ Ω' = Env.hctx Γ Ω) : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω' := by
  obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, hget, -, hrK, hwK, hs, hc,
    -, hP, hrc, hwP, -, -, -, -, rfl⟩ := h
  exact hff.actContentWrite_m487A hget hrK hwK hs hc
    (fun hcf => hcf.spineSameChildren_m487A hP hrc hwP trivial Value.sameChildrenAll_m487A) hW

/-- **Kind 7 ActDEMOTE keeps R10.3.** -/
theorem Env.ActDemoteStep_m334I.ff_m487A {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env}
    (h : Env.ActDemoteStep_m334I D Δ Γ i Ω Ω') (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω)
    (hW : Env.hctx Γ Ω' = Env.hctx Γ Ω) : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω' := by
  obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hget, -,
    hrK, hwK, hs, hc, -, hP, hrc, hwP, -, -, -, -, -, rfl⟩ := h
  exact hff.actContentWrite_m487A hget hrK hwK hs hc
    (fun hcf => hcf.spineSameChildren_m487A (Value.HoldChainTo_m334I.loanSpine P hP) hrc hwP
      trivial Value.sameChildrenAll_m487A) hW

/-- **Kind 8 ActHIDE keeps R10.3.** -/
theorem Env.ActHideStep_m356B.ff_m487A {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env}
    (h : Env.ActHideStep_m356B D Δ Γ i Ω Ω') (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω)
    (hW : Env.hctx Γ Ω' = Env.hctx Γ Ω) : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω' := by
  obtain ⟨x, root, out, Q, u, c, c', τ_s, S, ℓ, γ, w, hget, -, hrK, hwK, hs, hc, -, hS, hrc, hwP,
    -, -, -, rfl⟩ := h
  exact hff.actContentWrite_m487A hget hrK hwK hs hc
    (fun hcf => hcf.spineSameChildren_m487A hS hrc hwP trivial Value.sameChildrenAll_m487A) hW

/-- **Kind 9 SYNC-A keeps R10.3.** -/
theorem Env.ActLowerAStep_m424A.ff_m487A {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env}
    (h : Env.ActLowerAStep_m424A D Δ Γ i Ω Ω') (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω)
    (hW : Env.hctx Γ Ω' = Env.hctx Γ Ω) : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω' := by
  obtain ⟨x, root, out, Q, u₀, c₀, c₀', τ_s, S, a, τ_p, τ_c, β, τ_f, τ'_f, c, hget, -, hrK, hwK,
    hs, hc, -, hS, hrc, hwP, -, -, -, -, -, -, -, -, -, rfl⟩ := h
  exact hff.actContentWrite_m487A hget hrK hwK hs hc
    (fun hcf => hcf.spineSameChildren_m487A hS hrc hwP trivial Value.sameChildrenAll_m487A) hW

/-- **Kind 11 ActMAT keeps R10.3.** -/
theorem Env.ActMatStep_m475B.ff_m487A {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env}
    (h : Env.ActMatStep_m475B D Δ Γ i Ω Ω') (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω)
    (hW : Env.hctx Γ Ω' = Env.hctx Γ Ω) : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω' := by
  obtain ⟨x, root, out, Q, u, c, τ_s, ℓ, ρ, hget, -, -, -, hrK, hwK, hs, hc, -, -, -, -, -, -, -,
    rfl⟩ := h
  exact hff.actContentWrite_m487A hget hrK hwK hs hc
    (fun hcf => by simpa only [Value.FFAR] using hcf) hW

/-- **Kind 12 ActNUNFOLD keeps R10.3.** -/
theorem Env.ActNestedUnfoldStep_m477A.ff_m487A {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env}
    (h : Env.ActNestedUnfoldStep_m477A D Δ Γ i Ω Ω') (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω)
    (hW : Env.hctx Γ Ω' = Env.hctx Γ Ω) : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω' := by
  obtain ⟨x, root, out, Q, u₀, c₀, c₀', τ_s, S, T, n, hd, τs, vs, φ, T_d, hget, -, hrK, hwK, hs,
    hc, -, hS, hrc, hwP, -, -, -, -, -, -, rfl⟩ := h
  exact hff.actContentWrite_m487A hget hrK hwK hs hc
    (fun hcf => hcf.write_spine hS hwP (hcf.read hrc).unfoldNode_m487A) hW

/-- **A header re-choice by `Env.RelaxHeaderData` at `∅` keeps the node condition** (C2: NRAISE,
    ActNRAISE, P-RELAX, pass ActNRAISE with their header data asked at `∅`): the variance disjunct
    by `Value.FFRoot.reheadVariance` (index-free), the round-trip disjunct by composing the old
    field typing at `∅` with the field-wise relation at `∅`. The fold's shape is read off its
    well-formedness at any index. -/
theorem Value.FFRoot.relaxHeader0_m487A {Γ : BC.LftCtx} {Α : BC.LftSet} {ad : Bool} {T : String}
    {n : Nat} {αs αs' : List (Option Lifetime)} {θ₀ θ₀' : BC.Ty} {τs τs' : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ φ' : Bool}
    {T_d : BC.TypeDecl} (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d)
    (hwf : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ Γ Α ad)
    (hdata : Env.RelaxHeaderData D Δ Γ ∅ T T_d n αs αs' τs τs' ηs)
    (h : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).FFRoot D Δ Γ) :
    (Value.adt T n false (some (αs', θ₀')) τs' vs ηs ζ φ').FFRoot D Δ Γ := by
  obtain ⟨T_d', hT', -, -, hτs, -, -, -, -, -, -, -, hτwf⟩ := hwf
  cases hT.unique hT'
  rcases hdata with ⟨hlen, hlenτ, hα, hτ, -, hτ'wf⟩ | ⟨hlen, hlenτ, -, hτ'wf, -, hfs⟩
  · have hshape : τs.map BC.Ty.shape = τs'.map BC.Ty.shape := by
      refine List.ext_getElem (by simpa using hlenτ) fun j hj _ => ?_
      simp only [List.getElem_map]
      exact (hτ j (by simpa using hj)).toShape
    have hok : BC.SubstWfOk D T_d Δ.toBC τs τs' :=
      ⟨hD, hτs.symm, hτs.symm.trans hlenτ, fun v hv => (hτwf v hv).toL,
        fun v hv => (hτ'wf v hv).toL, hshape, fun v hv => (hτwf v hv).closed,
        fun v hv => (hτ'wf v hv).closed⟩
    exact h.reheadVariance hT hok hlen hα hlenτ hτ hτwf hτ'wf
  · intro αs₁ θ₁ T_d₁ _ hhd hT₁ k hk hk'
    simp only [Option.some.injEq, Prod.mk.injEq] at hhd
    obtain ⟨rfl, rfl⟩ := hhd
    cases hT.unique hT₁
    have hk₀ : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := by
      simpa only [BC.TypeDecl.fieldTypesExists_eq_substDecl, List.length_map] using hk'
    exact BC.Subtype.trans (h αs θ₀ T_d rfl rfl hT k hk hk₀)
      ((hfs k hk₀).mono (BC.Ctx.Le.kill_self Γ ζ))

/-- **A header re-choice by the variance disjunct of `Env.RelaxHeaderData`** (at any index: the
    disjunct does not read it) keeps the node condition. -/
theorem Value.FFRoot.relaxHeaderVar_m487A {Γ : BC.LftCtx} {Α Α' : BC.LftSet} {ad : Bool}
    {T : String} {n : Nat} {αs αs' : List (Option Lifetime)} {θ₀ θ₀' : BC.Ty}
    {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ φ' : Bool} {T_d : BC.TypeDecl} (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d)
    (hwf : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ Γ Α ad)
    (hdata : Env.RelaxHeaderData D Δ Γ Α' T T_d n αs αs' τs τs' ηs)
    (hvar : ∃ (hlen : αs.length = αs'.length) (hlenτ : τs.length = τs'.length),
      (∀ j (hj : j < αs.length), BC.LftComp Γ (T_d.lftVariance j) αs[j] (αs'[j]'(hlen ▸ hj))) ∧
      (∀ j (hj : j < τs.length), BC.SubtypeMV D Δ.toBC Γ (T_d.adtMode j .regular)
        (T_d.tyVarVariance j) τs[j] (τs'[j]'(hlenτ ▸ hj))) ∧
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] (τs'[j]'(hlenτ ▸ hj))) ∧
      (∀ v ∈ τs', v.WellFormed D Δ.toBC))
    (h : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).FFRoot D Δ Γ) :
    (Value.adt T n false (some (αs', θ₀')) τs' vs ηs ζ φ').FFRoot D Δ Γ := by
  have _ := hdata
  exact h.relaxHeader0_m487A hD hT hwf (.inl hvar)


/-! ### The terminal WRAPs -/

/-- **The fold-field WRAP keeps R10.3, no hypothesis** (`Env.ExitWrapStepField`): the field's
    re-check at `∅` is re-derived from R10.3's own typing at `∅` exactly as the step derives it at
    the fold's index (`BC.Subtype.replace_botAt_or_deadRight`: the field type has a `⊥` at the
    structural path, the wrapped type is compatible with it; the Dead-Right outcome is excluded since
    no mutable borrow is crossed, `Value.StructAlong.noDeadRightAlong_drr`). -/
theorem Env.ExitWrapStepField.ff_m487A {Γ : BC.LftCtx} {Ω Ω' : Env} (hD : D.WellFormed)
    (h : Env.ExitWrapStepField D Δ Γ Ω Ω') (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω)
    (hW : Env.hctx Γ Ω' = Env.hctx Γ Ω) : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hget, -,
    hrK, hwK, hwfK, hP, hrc, hwP, hbot, hcA, -, -, -, -, -, -, hncr, rfl⟩ := h
  have hK := hff.read_m487A hget hrK
  have hvk : vs[k].FFAR D Δ (Env.hctx Γ Ω) := hK.2.get k hk
  have hf' : f'.FFAR D Δ (Env.hctx Γ Ω) := by
    refine hvk.write_spine (Value.StructAlong.loanSpine (act := false) P hP) hwP ?_
    simpa only [Value.FFAR] using hvk.read hrc
  refine hff.foldField_m487A hget hrK hwK hk hf' (fun T_d hT hk' => ?_) hW
  obtain ⟨hst, hwfτ⟩ := hbot T_d hT hk'
  have htf := (Value.FFAR_iff_children.mp hK).1 αs θ₀ T_d rfl rfl hT k hk hk'
  rcases BC.Subtype.replace_botAt_or_deadRight hD htf
      (((hwfK.foldedField hk).1.weak hD).toBCWF) hwfτ
      (by simpa only [Value.toBC] using Write.toBC_replaceAt_struct P hP hrc hwP) hst hcA with
    h | hdr
  · exact h
  · exact absurd hdr (Value.StructAlong.noDeadRightAlong_drr hP hncr)

/-- **The activated WRAP keeps R10.3, no hypothesis** (`Env.ExitWrapStepAct`): the wrapped node
    moves below a `⊥` in an activated node's content. -/
theorem Env.ExitWrapStepAct.ff_m487A {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitWrapStepAct D Δ Γ Ω Ω') (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω)
    (hW : Env.hctx Γ Ω' = Env.hctx Γ Ω) : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω' := by
  obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, -, hrK, hwK, hs, hc, -, hP, hrn,
    hwP, -, -, -, -, -, -, -, -, -, -, rfl⟩ := h
  exact hff.actContentWrite_m487A hget hrK hwK hs hc
    (fun hcf => hcf.write_spine hP hwP (by simpa only [Value.FFAR] using hcf.read hrn)) hW

/-- **The activated WRAP-V keeps R10.3, no hypothesis** (`Env.ExitWrapVStepAct`): the node moves
    below a virtual mutable loan in an activated node's content. -/
theorem Env.ExitWrapVStepAct.ff_m487A {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitWrapVStepAct D Δ Γ Ω Ω') (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω)
    (hW : Env.hctx Γ Ω' = Env.hctx Γ Ω) : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω' := by
  obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, ρ, τ_N, hget, -, hrK, hwK, hs, hc, -, hP, hrn,
    hwP, -, -, -, -, -, -, -, -, -, rfl⟩ := h
  exact hff.actContentWrite_m487A hget hrK hwK hs hc
    (fun hcf => hcf.write_spine hP hwP (by simpa only [Value.FFAR] using hcf.read hrn)) hW

/-- **The activated WRAP-DR keeps R10.3, no hypothesis** (`Env.ExitWrapDRStepAct`): the node is
    retained by a dead borrow in an activated node's content. -/
theorem Env.ExitWrapDRStepAct.ff_m487A {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.ExitWrapDRStepAct D Δ Γ Ω Ω') (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω)
    (hW : Env.hctx Γ Ω' = Env.hctx Γ Ω) : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω' := by
  obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, d, hget, -, hrK, hwK, hs, hc, -, hP, hrn, hd,
    hwP, -, -, -, -, -, -, -, rfl⟩ := h
  exact hff.actContentWrite_m487A hget hrK hwK hs hc
    (fun hcf => hcf.write_spine hP hwP (Value.FFAR.deadWrap_m487A hd (hcf.read hrn))) hW

end

end BorrowCheck.LLBCA

end
