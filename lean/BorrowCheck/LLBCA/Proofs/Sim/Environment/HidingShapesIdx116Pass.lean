module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesAct116

@[expose] public section

/-! # The realization pass with the reader-free cases proved (round m116C)

Proof-only. `reports/bc3-wC-m116.md`. Round m113C's pass `Env.callRealize_m113C` asks
`Env.FoldOpen_m113C` = `hideNt` (`Env.HideNtUncov_m113C`), `botStruct`
(`Env.BotStructUncov_m113C`), `act`. Their uncovered cases are proved here whenever the nested
structure's fields (resp. the reservation's content) have **no covered index reader in a stored
type or a nested fold** (`Value.UncHyp_m91D`, corners c2 / c3 of round m91D; the third clause of
that predicate — no covered visible shared loan on a loan spine — is the hide case, already split
off): the fields' typing at the value index then replays at every index
(`BC.SubtypeTF.replayAllWF_m91D`), under round m91D / m101C's two BC replay hypotheses
`BC.ForgetReplayStruct_m101C` and `BC.CoreReplayWF_m91D` (pure BC, independent of the state).

* `Env.nestedStructFieldsAll_m116C` (proved): the fields at every index in the reader-free case;
* `Env.HideNtUnc_m116C`, `Env.BotStructUnc_m116C` (open, narrowed): the uncovered cases with a
  covered reader in a stored type or a nested fold of a field; `.toUncov_m116C` (proved);
* `Env.FoldOpen_m116C` = those two and `Env.ActRes_m116C` (`HidingShapesAct116.lean`);
* **`Env.callRealize_m116C`**: the pass over these, plus the two BC replay hypotheses. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-- **The fields of a nested folded structure are typed at every index in the reader-free case**
    (proved, round m116C, from the two BC replay hypotheses): the fields' views are typed at the
    node's value index (`Env.nestedStructFields_m113C`), have no covered index reader there
    (`Value.unc_m91D` under `Value.UncHyp_m91D`), so the typing replays at any index
    (`BC.SubtypeTF.replayAllWF_m91D`). -/
theorem Env.nestedStructFieldsAll_m116C {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} (hs : Env.RealState_m68D D Δ Γ Ω) (hA : BC.ForgetReplayStruct_m101C D Δ.toBC)
    (hS : BC.CoreReplayWF_m91D D Δ.toBC) (F : Env.FoldSite_m73D D Ω i) {R : PathElems}
    {R' : BC.PathElems} {T₂ : String} {αs₂ : List (Option Lifetime)} {θ₂ : BC.Ty}
    {τs₂ : List BC.Ty} {ws : List Value} {φ₂ : Bool}
    (hpath : F.fld.SLPathB_m82A b R R')
    (hread : Read F.fld R (.adt T₂ 0 false (some (αs₂, θ₂)) τs₂ ws [] none φ₂))
    {T_d₂ : BC.TypeDecl} (hT₂ : D.HasTypeDecl T₂ T_d₂)
    (hU : ∀ j (hj : j < ws.length),
      Value.UncHyp_m91D D (Env.hctx Γ Ω) (F.valIdx_m113C (Γ := Γ) R) ws[j])
    (Α'' : BC.LftSet) :
    ∀ j (hj : j < ws.length) (hj' : j < (T_d₂.fieldTypes 0 αs₂ τs₂).length),
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α'' ws[j].toBC (T_d₂.fieldTypes 0 αs₂ τs₂)[j] := by
  intro j hj hj'
  have hD : D.WellFormed := hs.1.declsWf
  obtain ⟨hnwf, -⟩ := Env.nestedNodeL_wf_m104D hs F.hget F.hQ F.hrK F.hk hpath.loanSpine hread
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hvs, -⟩ := hnwf
  have hwj := Values.WellFormed.get hvs j hj
  have hUv : BC.Ty.Unc_m87D D (Env.hctx Γ Ω) (F.valIdx_m113C (Γ := Γ) R) ws[j].toBC :=
    Value.unc_m91D _ ws[j] rfl _ _ hwj (hU j hj) _ BC.LftSet.CovSub_m91D.refl
  have hwb : ws[j].toBC.WellFormed D Δ.toBC := (hwj.weak hD).toBCWF
  exact ((BC.Subtype.toTransFree hD hwb
    (Env.nestedStructFields_m113C hs F hpath hread hT₂ j hj hj')).replayAllWF_m91D hD
      (BC.forgetReplayWF_of_struct_m101C hD hA) hS hUv hwb Α'').toSubtype

/-! ## `hideNt` -/

/-- Proof-only (round m116C): **the uncovered case of `HideNt` with a covered reader in a stored
    type or a nested fold of a field** (a definition; not proved): round m113C's
    `Env.HideNtUncov_m113C` asked only when some field of the nested structure fails the
    hypotheses of the value induction (`Value.UncHyp_m91D` at the node's value index). Since no
    field holds a covered visible shared loan on a loan spine (premise kept from round m113C),
    this means: a covered index reader in a BC type stored in a node of a field's loan spine
    (corner c2: futures, promises, activated wrappers' stored types, the inactive branch of a
    conditional) or in the view of a deeper folded ADT (corner c3).

    Verdict: TRUE-argued (`reports/bc3-wC-m109.md` cp. 6: (3c) the type-level hide of the stored
    type — Subtype-MutableLoan / -VirtualMutableLoan / -ReservedBorrow / -ActivatedReserved* /
    -IfThenElse at the value index, an `Env.FoldFieldRewrite` keeping the children — and (3b) the
    innermost-first unfold of the deeper structure relative to its immediate parent fold, which
    puts its loans on the loan spine where the hide applies); not mechanized. Round m101C found
    the global forms of c2 / c3 FALSE as stated (crates O2S / round trip), which is why they are
    steps here, not facts. -/
def Env.HideNtUnc_m116C (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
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
    ¬ (∀ j (hj : j < ws.length),
      Value.UncHyp_m91D D (Env.hctx Γ Ω) (F.valIdx_m113C (Γ := Γ) R) ws[j]) →
    (∀ j (hj : j < ws.length) (hj' : j < (T_d₂.fieldTypes 0 αs₂ τs₂).length),
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Αn ws[j].toBC (T_d₂.fieldTypes 0 αs₂ τs₂)[j]) ∨
    Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω

/-- **Round m113C's uncovered case from the narrowed one** (proved, from the two BC replay
    hypotheses): in the reader-free case the fields are typed at every index
    (`Env.nestedStructFieldsAll_m116C`). -/
theorem Env.HideNtUnc_m116C.toUncov_m116C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) (hA : BC.ForgetReplayStruct_m101C D Δ.toBC)
    (hS : BC.CoreReplayWF_m91D D Δ.toBC) (h : Env.HideNtUnc_m116C D Δ Γ Ω) :
    Env.HideNtUncov_m113C D Δ Γ Ω := by
  intro b c i F P a u R R' T₂ αs₂ θ₂ τs₂ ws φ₂ Rrest π t Αn Γw T_d₂ hst hT₂ hex hcov hcs
  by_cases hU : ∀ j (hj : j < ws.length),
      Value.UncHyp_m91D D (Env.hctx Γ Ω) (F.valIdx_m113C (Γ := Γ) R) ws[j]
  · exact .inl (Env.nestedStructFieldsAll_m116C hs hA hS F hst.1 hst.2.1 hT₂ hU Αn)
  · exact h b c i F P a u R R' T₂ αs₂ θ₂ τs₂ ws φ₂ Rrest π t Αn Γw T_d₂ hst hT₂ hex hcov hcs hU

/-- Round m113C's uncovered case gives the narrowed one (proved): it asks less. -/
theorem Env.HideNtUncov_m113C.toUnc_m116C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.HideNtUncov_m113C D Δ Γ Ω) : Env.HideNtUnc_m116C D Δ Γ Ω :=
  fun b c i F P a u R R' T₂ αs₂ θ₂ τs₂ ws φ₂ Rrest π t Αn Γw T_d₂ hst hT₂ hex hcov hcs _ =>
    h b c i F P a u R R' T₂ αs₂ θ₂ τs₂ ws φ₂ Rrest π t Αn Γw T_d₂ hst hT₂ hex hcov hcs

/-! ## `botStruct` -/

/-- Proof-only (round m116C): **the `⊥` mode at a folded structure, uncovered case with a covered
    reader in a stored type or a nested fold of a field** (a definition; not proved): round
    m113C's `Env.BotStructUncov_m113C` asked only when some field fails `Value.UncHyp_m91D` at the
    structure's value index. Verdict: TRUE-argued, as `Env.HideNtUnc_m116C` (type-level hide,
    innermost-first unfold, then the in-place unfold `Env.botStructAt_m116C`); not mechanized. -/
def Env.BotStructUnc_m116C (b : Bool) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω : Env) (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (u : Value) : Prop :=
  ∀ (V : Value) (R : PathElems) (R' : BC.PathElems) (Α' : BC.LftSet) (Rrest : PathElems)
    (π : List HStep_m61D) (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty)
    (vs : List Value) (ηs : List Lifetime) (φ : Bool) (T_d : BC.TypeDecl),
    Env.BotModeB_m111C b D Δ Γ Ω i F V R R' Α' → P = F.Q₀ ++ .field F.k :: (R ++ Rrest) →
    SpineTo_m62D V Rrest π u → V = .adt T n false hd τs vs ηs none φ →
    D.HasTypeDecl T T_d → T_d.IsStruct_m87D →
    ¬ BC.AlphaRetarget (Env.hctx Γ Ω) (F.valIdx_m113C (Γ := Γ) R) Α' →
    ¬ Env.CoveredShrIn_m81D Γ Ω F.root (F.Q₀ ++ .field F.k :: R) vs →
    ¬ (∀ j (hj : j < vs.length),
      Value.UncHyp_m91D D (Env.hctx Γ Ω) (F.valIdx_m113C (Γ := Γ) R) vs[j]) →
    Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω

/-- **Round m113C's uncovered `⊥`-mode case from the narrowed one** (proved, from the two BC
    replay hypotheses): in the reader-free case the fields are typed at the mode's index
    (`Env.nestedStructFieldsAll_m116C`) and the in-place unfold applies
    (`Env.botStructAt_m116C`). -/
theorem Env.BotStructUnc_m116C.toUncov_m116C {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} (hs : Env.RealState_m68D D Δ Γ Ω)
    (hA : BC.ForgetReplayStruct_m101C D Δ.toBC) (hS : BC.CoreReplayWF_m91D D Δ.toBC)
    {F : Env.FoldSite_m73D D Ω i} {P : PathElems} {u : Value}
    (h : Env.BotStructUnc_m116C b D Δ Γ Ω i F P u) :
    Env.BotStructUncov_m113C b D Δ Γ Ω i F P u := by
  intro V R R' Α' Rrest π T n hd τs vs ηs φ T_d hm hP hsp hV hT hstr hcov hcs
  by_cases hU : ∀ j (hj : j < vs.length),
      Value.UncHyp_m91D D (Env.hctx Γ Ω) (F.valIdx_m113C (Γ := Γ) R) vs[j]
  · refine Env.botStructAt_m116C hs F hm hV hT hstr fun αs θ hhd hn hη j hj hj' => ?_
    obtain ⟨hpath, hread, -⟩ := hm
    subst hV
    subst hhd
    subst hn
    subst hη
    exact Env.nestedStructFieldsAll_m116C hs hA hS F hpath hread hT hU Α' j hj hj'
  · exact h V R R' Α' Rrest π T n hd τs vs ηs φ T_d hm hP hsp hV hT hstr hcov hcs hU

/-- Round m113C's uncovered `⊥`-mode case gives the narrowed one (proved): it asks less. -/
theorem Env.BotStructUncov_m113C.toUnc_m116C {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {F : Env.FoldSite_m73D D Ω i} {P : PathElems} {u : Value}
    (h : Env.BotStructUncov_m113C b D Δ Γ Ω i F P u) :
    Env.BotStructUnc_m116C b D Δ Γ Ω i F P u :=
  fun V R R' Α' Rrest π T n hd τs vs ηs φ T_d hm hP hsp hV hT hstr hcov hcs _ =>
    h V R R' Α' Rrest π T n hd τs vs ηs φ T_d hm hP hsp hV hT hstr hcov hcs

/-! ## The pass -/

/-- Proof-only (round m116C): **the open parts of the realization pass at a state** (round
    m113C's `Env.FoldOpen_m113C` with each part narrowed to the cases left after the reader-free
    replay). Each is an explicit hypothesis of `Env.callRealize_m116C`:
    * `hideNt` — `Env.HideNtUnc_m116C`: a nested structure on a descent state, uncovered, no
      covered visible loan in a field, and a covered reader in a stored type or a nested fold of
      a field. Verdict: TRUE-argued (type-level hide H3, innermost-first unfold);
    * `botStruct` — `Env.BotStructUnc_m116C` at kind `b`: the same at a `⊥`-mode state.
      Verdict: TRUE-argued (same);
    * `act` — `Env.ActRes_m116C` at kind `b`: Activate at a non-empty filtered index, guard not
      at `∅`, no covered visible loan in the content, and either misaligned (a target-only or
      lengthened loan above the reservation) or a covered reader in a stored type / nested fold
      of the content. Verdict: TRUE-argued (A1 / A2b composites, H3, innermost-first unfold;
      crates O1ACT, R-ACT). -/
structure Env.FoldOpen_m116C (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) :
    Prop where
  hideNt : Env.HideNtUnc_m116C D Δ Γ Ω
  botStruct : ∀ (b : Bool) (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems)
    (a : Lifetime) (u : Value), a ∈ Ω.hidden → F.root.FoldedSpineAlong P →
    ¬ F.root.InArlArbContent P → u.LandNode_m62D a →
    Env.BotStructUnc_m116C b D Δ Γ Ω i F P u
  act : ∀ (b : Bool) (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime)
    (u : Value), a ∈ Ω.hidden → F.root.FoldedSpineAlong P → ¬ F.root.InArlArbContent P →
    u.LandNode_m62D a → Env.ActRes_m116C b D Δ Γ Ω i F P a u

/-- **Round m113C's open parts from round m116C's** (proved, from the two BC replay
    hypotheses). -/
theorem Env.FoldOpen_m116C.toM113C_m116C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) (hA : BC.ForgetReplayStruct_m101C D Δ.toBC)
    (hS : BC.CoreReplayWF_m91D D Δ.toBC) (h : Env.FoldOpen_m116C D Δ Γ Ω) :
    Env.FoldOpen_m113C D Δ Γ Ω :=
  ⟨h.hideNt.toUncov_m116C hs hA hS,
    fun b i F P a u ha hspP harl hun =>
      (h.botStruct b i F P a u ha hspP harl hun).toUncov_m116C hs hA hS,
    fun b i F P a u ha hspP harl hun =>
      (h.act b i F P a u ha hspP harl hun).toAct_m116C hs hA hS⟩

/-- **Round m113C's open parts give round m116C's** (proved): the new hypotheses are weaker. -/
theorem Env.FoldOpen_m113C.toM116C_m116C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.FoldOpen_m113C D Δ Γ Ω) : Env.FoldOpen_m116C D Δ Γ Ω :=
  ⟨h.hideNt.toUnc_m116C,
    fun b i F P a u ha hspP harl hun =>
      (h.botStruct b i F P a u ha hspP harl hun).toUnc_m116C,
    fun b i F P a u ha hspP harl hun =>
      (h.act b i F P a u ha hspP harl hun).toRes_m116C⟩

/-- **The realization pass before a call, with the reader-free cases proved** (proved, round
    m116C, from the named open parts below; `Env.callRealize_m113C` over
    `Env.FoldOpen_m116C.toM113C_m116C`).

    Hypotheses, asked only at the EC states of the run related to the start and satisfying `I`:
    * `hkeep` — `Env.RealStepKeeps_m76D` (round m119D: a theorem, `Env.realStepKeeps_m76D_m119D`;
      superseded by `Env.callRealize_m119D`, which no longer asks it);
    * `hI`, `h₀` — the side invariant (trivial at `I := fun _ => True`);
    * `hA` — `BC.ForgetReplayStruct_m101C` (pure BC: forgettability of a folded structure type
      replays to another index when no reader of the index is covered). Verdict: TRUE-argued
      (round m101C cp. 2; the enum instances are proved, `BC.forgetReplayAdt_enum_m101C`);
    * `hS` — `BC.CoreReplayWF_m91D` (pure BC: the core relaxation premise of ReservedLoan-Left
      replays likewise). Verdict: TRUE-argued (rounds m87D / m91D);
    * `hO` — `Env.FoldOpen_m116C` (verdicts in its docstring): `hideNt`, `botStruct` with a covered
      reader in a stored type or a nested fold; `act` misaligned or with such a reader.
    No longer asked (beyond round m113C): `hideNt` / `botStruct` when the structure's fields are
    reader-free; `act` when the guard holds at `∅`, when the content holds a covered visible loan,
    or when the content is aligned and reader-free. -/
theorem Env.callRealize_m116C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env} (I : Env → Prop)
    (hkeep : Env.RealStepKeeps_m76D D Δ Γ)
    (hI : ∀ Ω Ω', Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω →
      Env.RealStepClass_m75D D Δ Γ Ω Ω' → I Ω') (h₀ : I Ω₀)
    (hA : BC.ForgetReplayStruct_m101C D Δ.toBC) (hS : BC.CoreReplayWF_m91D D Δ.toBC)
    (hO : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → I Ω → Env.RealRel_m68D Ω₀ Ω →
      Env.FoldOpen_m116C D Δ Γ Ω) :
    Env.CallRealizeEC_m68D D Δ Γ Ω₀ :=
  Env.callRealize_m113C I hkeep hI h₀
    (fun Ω hinv hi hrel => (hO Ω hinv hi hrel).toM113C_m116C hinv.realState_m68D hA hS)

end BorrowCheck.LLBCA

end
