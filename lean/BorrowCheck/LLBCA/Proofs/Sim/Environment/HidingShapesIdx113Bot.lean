module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesIdx113Nt

@[expose] public section

/-! # The `⊥` mode at a folded structure (round m113C, route 3b)

Proof-only. `reports/bc3-wC-m113.md`; round m111C's open case `Env.BotStructOpen_m111C` (the `⊥`
mode of `HidingShapesIdx111Bot.lean` meets a nested folded structure `V` on the subject's path).
Route (3b) of `reports/bc3-wC-m109.md`: **unfold `V` in place relative to its immediate enclosing
fold** (the fold site of the mode: the mode crosses no folded value). The in-place unfold is a
step of the pass lowering the number of folded nodes (5th component of `Env.lt6_m97D`), so no
row is needed after it.

The unfold's field re-check is the mode's own rebuild at the constructed view
`T.C{views of V's fields}`: it has the shape of `V`'s view, it is well formed, and it is
forgettable at `false` at the mode's index `Α'` when each field's view is — which holds when
`Α'` covers `V`'s value index: the field's view is typed against the instantiated field type at
the value index (`HasType`), moved to `Α'` by `BC.Subtype.retarget_alpha`, and the field type is
forgettable at `Α'` (`BC.ForgetHead` of `V`'s view, Forgettable-Subtype).

* `Env.botStructAt_m116C` (proved, round m116C): the unfold whenever the fields are typed at the
  mode's index (from any source: `Env.nestedStructFieldsAll_m116C` gives it in the reader-free
  case);
* `Env.botStructCover_m113C` (proved): the covering case;
* `Env.botStructHide_m113C` (proved): a covered visible shared loan in a field (the hide);
* `Env.BotStructUncov_m113C` (open): the uncovered case; `Env.BotStructUncov_m113C.toOpen_m113C`
  gives round m111C's `Env.BotStructOpen_m111C` at the order `Env.lt6_m97D`. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-- **The `⊥` mode at a folded structure whose fields are typed at the mode's index** (proved;
    round m113C's proof of `Env.botStructCover_m113C`, generalized in round m116C over the source
    of the field typing `hfa`): at a `⊥`-mode state of kind `b` at a nested folded structure `V`
    whose fields' views are typed against the instantiated field types at the mode's index `Α'`,
    the in-place unfold of `V` relative to the fold site is a step of the pass lowering
    `Env.lt6_m97D`. -/
theorem Env.botStructAt_m116C {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {V : Value}
    {R : PathElems} {R' : BC.PathElems} {Α' : BC.LftSet} {T : String} {n : Nat}
    {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool}
    {T_d : BC.TypeDecl}
    (h : Env.BotModeB_m111C b D Δ Γ Ω i F V R R' Α') (hV : V = .adt T n false hd τs vs ηs none φ)
    (hT : D.HasTypeDecl T T_d) (hstr : T_d.IsStruct_m87D)
    (hfa : ∀ (αs : List (Option Lifetime)) (θ : BC.Ty), hd = some (αs, θ) → n = 0 → ηs = [] →
      ∀ j (hj : j < vs.length) (hj' : j < (T_d.fieldTypes 0 αs τs).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Α' vs[j].toBC (T_d.fieldTypes 0 αs τs)[j]) :
    Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  have hVwf := h.wf hs
  obtain ⟨hpath, hread, hf, hreb⟩ := h
  subst hV
  obtain ⟨hone, hex⟩ := hstr
  obtain ⟨hnwf, -⟩ := Env.nestedNodeL_wf_m104D hs F.hget F.hQ F.hrK F.hk hpath.loanSpine hread
  have hnwf₀ := hnwf
  obtain ⟨T_d', hT', hcons, -, hτs, hn, -, hc2, hlen, -, -, hvs, hτwf⟩ := hnwf
  cases hT'.unique hT
  obtain ⟨αs, θ, rfl⟩ : ∃ αs θ, hd = some (αs, θ) := by
    rcases hd with _ | ⟨αs, θ⟩
    · exact absurd (hcons.mpr rfl) (by simp)
    · exact ⟨αs, θ, rfl⟩
  obtain rfl : n = 0 := by omega
  obtain ⟨hηl, -⟩ := hc2 rfl
  rw [hex] at hηl
  obtain rfl : ηs = [] := List.eq_nil_of_length_eq_zero (by simpa using hηl)
  have hfa' := hfa αs θ rfl rfl rfl
  have he : T_d.fieldTypesExists 0 αs τs (([] : List Lifetime).map some) =
      T_d.fieldTypes 0 αs τs := by
    rw [List.map_nil, show ([] : List (Option Lifetime)) = List.replicate 0 none from rfl,
      BC.TypeDecl.fieldTypesExists_replicate_none]
  simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen
  rw [he] at hlen
  /- the fields' views at the value index, then at the mode's index -/
  have hfv := Env.nestedStructFields_m113C hs F hpath hread hT
  have hcw : ∀ j (hj : j < vs.length) (hj' : j < (T_d.fieldTypes 0 αs τs).length),
      BC.Compat D vs[j].toBC (T_d.fieldTypes 0 αs τs)[j] := fun j hj hj' =>
    (hfv j hj hj').toCompat hD ((Values.WellFormed.get hvs j hj).weak hD).toBCWF
  have hcf := Env.unfoldLayout_m87D (αs' := List.replicate T_d.lifetimes.length none) hD hT hτs
    rfl hτwf (fun j _ => hτwf _ (List.getElem_mem _)) (fun _ _ => BC.Compat.reflOld rfl) hlen hcw
  have hex' : ∀ T_d₀, D.HasTypeDecl T T_d₀ → T_d₀.ctorExists 0 = [] := fun T_d₀ hT₀ => by
    cases hT₀.unique hT
    exact hex
  obtain ⟨hxwf, -⟩ := Value.foldedUnfold_m75D (τs' := τs) hnwf₀ hex' rfl
    (fun _ _ => BC.Compat.reflOld rfl) hτwf (fun T_d₀ hT₀ => by
      cases hT₀.unique hT
      exact hcf)
  /- the field types are forgettable at the mode's index -/
  rw [Value.toBC_adtF_m87D] at hf hVwf
  have hhd := hf.forgetHead hD hVwf
  simp only [BC.ForgetHead] at hhd
  have hτf : ∀ j (hj : j < (T_d.fieldTypes 0 αs τs).length),
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false (T_d.fieldTypes 0 αs τs)[j] := by
    intro j hj
    have hmem := hhd T_d hT 0 [] (T_d.fieldTypes 0 αs τs)[j]
    rw [List.map_map, show (BC.LftVar.toFree? ∘ BC.LftVar.ofOpt) = id from
      funext BC.LftVar.toFree?_ofOpt, List.map_id] at hmem
    have he' : T_d.fieldTypesExists 0 αs τs [] = T_d.fieldTypes 0 αs τs := by
      simpa using he
    rw [he'] at hmem
    exact hmem (List.getElem_mem _)
  /- the constructed view is forgettable, well formed and of the same shape -/
  have hforg : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false
      (Value.adt T 0 true none τs vs [] none false).toBC := by
    simp only [Value.toBC]
    refine .cons rfl hT hτs.symm (by omega) (by simp [hlen, BC.TypeDecl.length_fieldTypes])
      (fun k hk => ?_)
    have hkv : k < vs.length := by simpa using hk
    have hkf : k < (T_d.fieldTypes 0 αs τs).length := hlen ▸ hkv
    simp only [List.getElem_map]
    exact .subtype (hfa' k hkv hkf) (hτf k hkf)
  have hwfT : (Value.adt T 0 true none τs vs [] none false).toBC.WellFormed D Δ.toBC :=
    (hxwf.weak hD).toBCWF
  have hshape : (Value.adt T 0 true none τs vs [] none false).toBC.shape =
      (Value.adt T 0 false (some (αs, θ)) τs vs [] none φ).toBC.shape := by
    rw [Value.toBC_adtF_m87D]
    simp only [Value.toBC, BC.Ty.shape]
  /- the in-place unfold -/
  obtain ⟨Ω₁, hfr, -, -, -, root', -, -, hw, hΩ₁⟩ := Env.realNestedUnfoldB_m104D hs F.hcur F.hget
    F.hQ F.hrK F.hk hpath hread hex' rfl (fun _ _ => BC.Compat.reflOld rfl) hτwf
    (fun T_d₀ hT₀ => by
      cases hT₀.unique hT
      exact hcf)
    (fun σ' hrep T_d₀ hT₀ _ => by
      cases F.hT.unique hT₀
      exact (F.upTF_m490B (hreb _ σ' hrep hforg hwfT hshape)).toSubtype)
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
        (fun σ' hrep => (hreb _ σ' hrep hforg hwfT hshape).toSubtype) hff)
  exact hne.decFifth_m97D hfr (by rw [Value.openNodesP_adt_m92C, Value.openNodesP_adt_m92C])
    (by simp only [Value.foldedCnt_m81D, Bool.false_eq_true, if_false, if_true]; omega)

/-- **The `⊥` mode at a folded structure, covering case** (proved, round m113C): at a `⊥`-mode
    state of kind `b` at a nested folded structure `V` whose mode index `Α'` covers `V`'s value
    index, the in-place unfold of `V` relative to the fold site is a step of the pass lowering
    `Env.lt6_m97D` (round m116C: `Env.botStructAt_m116C` with the field typing moved to `Α'` by
    `BC.Subtype.retarget_alpha`). -/
theorem Env.botStructCover_m113C {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {V : Value}
    {R : PathElems} {R' : BC.PathElems} {Α' : BC.LftSet} {T : String} {n : Nat}
    {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool}
    {T_d : BC.TypeDecl}
    (h : Env.BotModeB_m111C b D Δ Γ Ω i F V R R' Α') (hV : V = .adt T n false hd τs vs ηs none φ)
    (hT : D.HasTypeDecl T T_d) (hstr : T_d.IsStruct_m87D)
    (hcov : BC.AlphaRetarget (Env.hctx Γ Ω) (F.valIdx_m113C (Γ := Γ) R) Α') :
    Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω := by
  refine Env.botStructAt_m116C hs F h hV hT hstr fun αs θ hhd hn hη j hj hj' => ?_
  obtain ⟨hpath, hread, -⟩ := h
  subst hV
  subst hhd
  subst hn
  subst hη
  exact BC.Subtype.retarget_alpha (Env.nestedStructFields_m113C hs F hpath hread hT j hj hj') hcov

/-- **The `⊥` mode at a folded structure with a covered visible shared loan in a field**
    (proved, round m113C): the hide of that loan, the structure being the fold site of the
    rewrite (`Env.realHideShr_ltJ_m97D`), lowers `Env.lt6_m97D`. -/
theorem Env.botStructHide_m113C {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {V : Value}
    {R : PathElems} {R' : BC.PathElems} {Α' : BC.LftSet} {T : String} {n : Nat}
    {hd : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool}
    (h : Env.BotModeB_m111C b D Δ Γ Ω i F V R R' Α') (hV : V = .adt T n false hd τs vs ηs none φ)
    (hcs : Env.CoveredShrIn_m81D Γ Ω F.root (F.Q₀ ++ .field F.k :: R) vs) :
    Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω := by
  obtain ⟨hpath, hread, -, -⟩ := h
  subst hV
  obtain ⟨hnwf, -⟩ := Env.nestedNodeL_wf_m104D hs F.hget F.hQ F.hrK F.hk hpath.loanSpine hread
  obtain ⟨T_d', -, hcons, -⟩ := hnwf
  obtain ⟨αs, θ, rfl⟩ : ∃ αs θ, hd = some (αs, θ) := by
    rcases hd with _ | ⟨αs, θ⟩
    · exact absurd (hcons.mpr rfl) (by simp)
    · exact ⟨αs, θ, rfl⟩
  have hKspine : (Value.adt F.T F.n false (some (F.αs, F.θ₀)) F.τs F.vs F.ηs none
      F.φ).FoldedSpineAlong (.field F.k :: R) :=
    ⟨F.fld, List.getElem?_eq_getElem F.hk, Value.LoanSpineAlong.foldedSpine R hpath.loanSpine⟩
  have hsp : F.root.FoldedSpineAlong (F.Q₀ ++ .field F.k :: R) :=
    (Value.FoldedSpineAlong.append_iff_tuD F.hrK).mpr ⟨F.hQ, hKspine⟩
  have hrd : Read F.root (F.Q₀ ++ .field F.k :: R)
      (.adt T n false (some (αs, θ)) τs vs ηs none φ) :=
    F.hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem F.hk) rfl hread)
  obtain ⟨j, hj, P₁, ℓ, α, w, hP₁, hr₁, hγ⟩ := hcs
  exact Env.realHideShr_ltJ_m97D hs F.hcur F.hget hsp hrd hj hP₁ hr₁ hγ

/-- Proof-only (round m113C): **the `⊥` mode at a folded structure, uncovered case** (a
    definition; not proved): round m111C's `Env.BotStructOpen_m111C` at the order `Env.lt6_m97D`
    restricted to the states whose mode index `Α'` does NOT cover the structure's value index
    and none of whose fields holds a covered visible shared loan on a loan spine (that case is
    the hide, `Env.botStructHide_m113C`).

    Verdict: TRUE-argued, as `Env.HideNtUncov_m113C` (same index gap): the value index is larger
    than the mode's only through loans the mode's derivation does not see at that position —
    hide them first (`Env.realHideShr_m81D`, lowers `visShr`), or unfold a deeper structure
    first, or erase a stored shared-loan type (H3); then the covering case applies. Not
    mechanized. -/
def Env.BotStructUncov_m113C (b : Bool) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω : Env) (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (u : Value) : Prop :=
  ∀ (V : Value) (R : PathElems) (R' : BC.PathElems) (Α' : BC.LftSet) (Rrest : PathElems)
    (π : List HStep_m61D) (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty)
    (vs : List Value) (ηs : List Lifetime) (φ : Bool) (T_d : BC.TypeDecl),
    Env.BotModeB_m111C b D Δ Γ Ω i F V R R' Α' → P = F.Q₀ ++ .field F.k :: (R ++ Rrest) →
    SpineTo_m62D V Rrest π u → V = .adt T n false hd τs vs ηs none φ →
    D.HasTypeDecl T T_d → T_d.IsStruct_m87D →
    ¬ BC.AlphaRetarget (Env.hctx Γ Ω) (F.valIdx_m113C (Γ := Γ) R) Α' →
    ¬ Env.CoveredShrIn_m81D Γ Ω F.root (F.Q₀ ++ .field F.k :: R) vs →
    Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω

/-- **Round m111C's open case from its uncovered part** (proved): the covering case is
    `Env.botStructCover_m113C`. -/
theorem Env.BotStructUncov_m113C.toOpen_m113C {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} (hs : Env.RealState_m68D D Δ Γ Ω) {F : Env.FoldSite_m73D D Ω i}
    {P : PathElems} {u : Value} (h : Env.BotStructUncov_m113C b D Δ Γ Ω i F P u) :
    Env.BotStructOpen_m111C b Env.lt6_m97D D Δ Γ Ω i F P u := by
  intro V R R' Α' Rrest π T n hd τs vs ηs φ T_d hm hP hsp hV hT hstr
  by_cases hcov : BC.AlphaRetarget (Env.hctx Γ Ω) (F.valIdx_m113C (Γ := Γ) R) Α'
  · exact Env.botStructCover_m113C hs F hm hV hT hstr hcov
  · by_cases hcs : Env.CoveredShrIn_m81D Γ Ω F.root (F.Q₀ ++ .field F.k :: R) vs
    · exact Env.botStructHide_m113C hs F hm hV hcs
    · exact h V R R' Α' Rrest π T n hd τs vs ηs φ T_d hm hP hsp hV hT hstr hcov hcs

/-- Round m111C's open case gives the uncovered case (proved). -/
theorem Env.BotStructOpen_m111C.toUncov_m113C {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {F : Env.FoldSite_m73D D Ω i} {P : PathElems} {u : Value}
    (h : Env.BotStructOpen_m111C b Env.lt6_m97D D Δ Γ Ω i F P u) :
    Env.BotStructUncov_m113C b D Δ Γ Ω i F P u :=
  fun V R R' Α' Rrest π T n hd τs vs ηs φ T_d hm hP hsp hV hT hstr _ _ =>
    h V R R' Α' Rrest π T n hd τs vs ηs φ T_d hm hP hsp hV hT hstr

end BorrowCheck.LLBCA

end
