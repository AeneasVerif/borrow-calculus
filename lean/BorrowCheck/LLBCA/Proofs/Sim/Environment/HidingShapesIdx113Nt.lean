module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesIdx111Pass

@[expose] public section

/-! # `HideNt` at the derivation's index (round m113C, H2)

Proof-only. `reports/bc3-wC-m113.md`, plan item H2 of `reports/bc3-wC-m109.md`.

Round m81D's residual obligation `Env.HideNt_m81D` asks, at a folded structure on a folded spine
of a current-frame binding, its fields typed at **every** index (or a step). Its consumers
(`Env.foldStructStepJ_m97D`, `Env.foldStructAdtStepJ_m97D`) only use it at a descent state, at
the derivation's index `Αn` of that state: round m113C restated them over
`Env.HideNtAt_m113C` (`HidingShapesHide81.lean`), the obligation at that index only.

* **The covering case is proved** (`Env.hideNtAt_cover_m113C`): the node's fields are typed at
  its value index (well-formedness, `HasType`); when the derivation's index covers that index
  (every member dead or below a member of `Αn`, `BC.AlphaRetarget`), the field typing moves to
  `Αn` by the retarget-monotonicity of BC subtyping (`BC.Subtype.retarget_alpha`). No step. This
  is the case of target-only loans (Subtype-SharedLoan-Right only enlarges `Αn`), lengthened
  loans (Subtype-SharedLoan at a longer lifetime), and loans the derivation drops by
  Subtype-SharedLoan-Subsumed (covered by `Αn` by the rule's premise) or Dead-Left.
* **A covered visible shared loan in a field** is hidden (`Env.realHideShr_ltJ_m97D`, a step).
* **The rest** (uncovered, no covered visible loan) stays a named hypothesis,
  `Env.HideNtUncov_m113C`, strictly weaker than `Env.HideNt_m81D`
  (`Env.HideNt_m81D.toUncov_m113C`). -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-- The value index at the node read at the loan path `R` of the field of a fold site. -/
noncomputable abbrev Env.FoldSite_m73D.valIdx_m113C {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (F : Env.FoldSite_m73D D Ω i) (R : PathElems) : BC.LftSet :=
  Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ F.root F.Q₀) F.fld R

/-- **The fields of a folded structure read on a loan path of a fold site's field are typed at
    the node's value index** (well-formedness, `HasType`), at the instantiated field types. -/
theorem Env.nestedStructFields_m113C {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {R : PathElems}
    {R' : BC.PathElems} {T₂ : String} {αs₂ : List (Option Lifetime)} {θ₂ : BC.Ty}
    {τs₂ : List BC.Ty} {ws : List Value} {φ₂ : Bool}
    (hpath : F.fld.SLPathB_m82A b R R')
    (hread : Read F.fld R (.adt T₂ 0 false (some (αs₂, θ₂)) τs₂ ws [] none φ₂))
    {T_d₂ : BC.TypeDecl} (hT₂ : D.HasTypeDecl T₂ T_d₂) :
    ∀ j (hj : j < ws.length) (hj' : j < (T_d₂.fieldTypes 0 αs₂ τs₂).length),
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (F.valIdx_m113C (Γ := Γ) R) ws[j].toBC
        (T_d₂.fieldTypes 0 αs₂ τs₂)[j] := by
  intro j hj hj'
  obtain ⟨hnwf, -⟩ := Env.nestedNodeL_wf_m104D hs F.hget F.hQ F.hrK F.hk hpath.loanSpine hread
  obtain ⟨T_d, hT, -, -, -, -, -, -, -, -, hty, -, -⟩ := hnwf
  cases hT.unique hT₂
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hty
  have he : T_d₂.fieldTypesExists 0 αs₂ τs₂ (([] : List Lifetime).map some) =
      T_d₂.fieldTypes 0 αs₂ τs₂ := by
    rw [List.map_nil, show ([] : List (Option Lifetime)) = List.replicate 0 none from rfl,
      BC.TypeDecl.fieldTypesExists_replicate_none]
  have hj'' : j < (T_d₂.fieldTypesExists 0 αs₂ τs₂ (([] : List Lifetime).map some)).length := by
    rw [he]
    exact hj'
  have h0 := hty trivial j hj hj''
  simp only [he] at h0
  exact h0

/-- **The covering case of `HideNt` at the derivation's index** (proved, round m113C, H2): at a
    descent state whose node is a nested folded structure, if the derivation's index `Αn`
    covers the node's value index, the fields are typed at `Αn` (`BC.Subtype.retarget_alpha`). -/
theorem Env.hideNtAt_cover_m113C {b c : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {Rrest : PathElems}
    {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    {T₂ : String} {αs₂ : List (Option Lifetime)} {θ₂ : BC.Ty} {τs₂ : List BC.Ty}
    {ws : List Value} {φ₂ : Bool}
    (hst : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R'
      (.adt T₂ 0 false (some (αs₂, θ₂)) τs₂ ws [] none φ₂) Rrest π t Αn Γw)
    {T_d₂ : BC.TypeDecl} (hT₂ : D.HasTypeDecl T₂ T_d₂)
    (hcov : BC.AlphaRetarget (Env.hctx Γ Ω) (F.valIdx_m113C (Γ := Γ) R) Αn) :
    ∀ j (hj : j < ws.length) (hj' : j < (T_d₂.fieldTypes 0 αs₂ τs₂).length),
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Αn ws[j].toBC (T_d₂.fieldTypes 0 αs₂ τs₂)[j] := by
  obtain ⟨hpath, hread, -⟩ := id hst
  intro j hj hj'
  exact BC.Subtype.retarget_alpha
    (Env.nestedStructFields_m113C hs F hpath hread hT₂ j hj hj') hcov

/-- Proof-only (round m113C, H2): **the uncovered case of `HideNt` at the derivation's index**
    (a definition; not proved): at a descent state of either kind whose node is a nested folded
    structure whose derivation index `Αn` does NOT cover the node's value index and none of
    whose fields holds a covered visible shared loan on a loan spine (that case is the hide,
    `Env.realHideShr_ltJ_m97D`, proved in `Env.HideNtUncov_m113C.toAt_m113C`), the fields are
    typed at `Αn` or some composite restricted step lowers the order `Env.lt6_m97D`.

    Verdict: TRUE-argued (`reports/bc3-wC-m109.md` cp. 5–6, plan item H2): the value index is
    larger than the derivation's only through a visible shared loan that the derivation does not
    see at that position (hidden when covered: excluded by the last premise), through a
    deeper folded structure whose loans the value index reaches (unfold it first relative to its
    immediate enclosing fold, which lowers `foldedCnt`), or through a shared-loan type stored in
    a loan, a reserved borrow, an activated wrapper or a conditional (the type-level hide, plan
    item H3); inside reserved content (kind `true`) also through the filter at the reservation's
    initial lifetime, larger than the current one. Each case is a step or one composite ending
    with the unfold. Not mechanized. -/
def Env.HideNtUncov_m113C (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (b c : Bool) (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime)
    (u : Value) (R : PathElems) (R' : BC.PathElems) (T₂ : String)
    (αs₂ : List (Option Lifetime)) (θ₂ : BC.Ty) (τs₂ : List BC.Ty) (ws : List Value) (φ₂ : Bool)
    (Rrest : PathElems) (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx)
    (T_d₂ : BC.TypeDecl),
    Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R'
      (.adt T₂ 0 false (some (αs₂, θ₂)) τs₂ ws [] none φ₂) Rrest π t Αn Γw →
    D.HasTypeDecl T₂ T_d₂ → T_d₂.ctorExists 0 = [] →
    ¬ BC.AlphaRetarget (Env.hctx Γ Ω) (F.valIdx_m113C (Γ := Γ) R) Αn →
    ¬ Env.CoveredShrIn_m81D Γ Ω F.root (F.Q₀ ++ .field F.k :: R) ws →
    (∀ j (hj : j < ws.length) (hj' : j < (T_d₂.fieldTypes 0 αs₂ τs₂).length),
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Αn ws[j].toBC (T_d₂.fieldTypes 0 αs₂ τs₂)[j]) ∨
    Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω

/-- **`HideNt` at the derivation's index from its uncovered case** (proved): the covering case is
    `Env.hideNtAt_cover_m113C`. -/
theorem Env.HideNtUncov_m113C.toAt_m113C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) (h : Env.HideNtUncov_m113C D Δ Γ Ω) :
    Env.HideNtAt_m113C D Δ Γ Ω := by
  intro b c i F P a u R R' T₂ αs₂ θ₂ τs₂ ws φ₂ Rrest π t Αn Γw T_d₂ hst hT₂ hex
  by_cases hcov : BC.AlphaRetarget (Env.hctx Γ Ω) (F.valIdx_m113C (Γ := Γ) R) Αn
  · exact .inl (Env.hideNtAt_cover_m113C hs F hst hT₂ hcov)
  · by_cases hcs : Env.CoveredShrIn_m81D Γ Ω F.root (F.Q₀ ++ .field F.k :: R) ws
    · obtain ⟨hsp, hrd, -⟩ := hst.rootRead_m81D
      obtain ⟨j, hj, P₁, ℓ, α, w, hP₁, hr₁, hγ⟩ := hcs
      exact .inr (Env.realHideShr_ltJ_m97D hs F.hcur F.hget hsp hrd hj hP₁ hr₁ hγ)
    · exact h b c i F P a u R R' T₂ αs₂ θ₂ τs₂ ws φ₂ Rrest π t Αn Γw T_d₂ hst hT₂ hex hcov hcs

/-- Round m81D's obligation (every index) gives the uncovered case (proved). -/
theorem Env.HideNt_m81D.toUncov_m113C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.HideNt_m81D D Δ Γ Ω) : Env.HideNtUncov_m113C D Δ Γ Ω :=
  fun b c i F P a u R R' T₂ αs₂ θ₂ τs₂ ws φ₂ Rrest π t Αn Γw T_d₂ hst hT₂ hex _ _ =>
    h.toAt_m113C b c i F P a u R R' T₂ αs₂ θ₂ τs₂ ws φ₂ Rrest π t Αn Γw T_d₂ hst hT₂ hex

end BorrowCheck.LLBCA

end
