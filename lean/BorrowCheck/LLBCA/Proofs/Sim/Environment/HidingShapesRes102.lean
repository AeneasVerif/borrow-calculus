module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesRes

@[expose] public section

/-! # The reservation mode of either kind, without the `⊥` closure (round m102D, task 1)

`reports/bc3-wD-m102.md`. Round m78A's reservation mode (`HidingShapesRes.lean`) is stated for the
state of kind `false` (loan paths `Value.SLPathFP`) and assumes the subject unlanded
(`¬ LandedAt`). The promise descent of round m89A (kind `(false, false)`) and the descent inside
reserved content of round m82A (kind `(true, false)`) need it **without** that hypothesis and,
for the content, **at kind `true`** (loan paths entering live reservations,
`Value.SLPathR_m82A`). This file is the twin of round m78A's mode generic in the kind `b`:

* the state `Env.ResStateB_m102D b` is `Env.DescStateC_m89A b c` without its last conjunct (the
  `⊥` closure, or `True`); at `b = false` it is round m78A's `Env.ResState_m78A` by definition;
* the subject's path is only asked to lie on the root's folded spine, out of activated content
  (`hspP`, `harl`; round m89A's replacement of `¬ LandedAt`);
* the rows are those of kind `b` (`Env.GoalB_m82A b`: D-RES, `Env.dresB_m102D`; the EC wrap,
  `Env.descRowWrapB_m82A`); the goal is any `G` with `Env.GoalB_m82A b → G`;
* the open cases are the fields of `Env.ResOpenB_m102D b`: `congIn` (Subtype-ReservedLoan
  congruence with the subject inside the content; the subject at the reservation itself is a
  contradiction, `Env.resCongSelfB_m102D`) and `act` (Subtype-ReservedLoan-Activate at a non-empty
  filtered index — the index question). `congIn` is closed in `HidingShapesRes102b.lean`. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## The state -/

/-- Proof-only (round m102D): **the state of the reservation mode of kind `b`** — round m89A's
    `Env.DescStateC_m89A b c` without its last conjunct (no `⊥` closure). At `b = false` it is
    round m78A's `Env.ResState_m78A` (`Env.ResState_m78A.toB_m102D`). -/
def Env.ResStateB_m102D (b : Bool) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value)
    (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems) (π : List HStep_m61D)
    (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx) : Prop :=
  F.fld.SLPathB_m82A b R R' ∧ Read F.fld R N ∧ P = F.Q₀ ++ .field F.k :: (R ++ Rrest) ∧
  SpineTo_m62D N Rrest π u ∧
  BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn N.toBC t ∧
  (∀ w σ', BC.Ty.LoanReplaceB_m82A b F.fld.toBC R' N.toBC w σ' →
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w t →
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (F.ΑD Δ Γ) σ' F.τk) ∧
  t.WellFormed D Δ.toBC ∧ t.ValidLifetimes (Env.hctx Γ Ω) ∧
  BC.Ctx.Le (Env.hctx Γ Ω) Γw ∧ Sees_m61D D Γw N.toBC π (some a) ∧
  ¬ Sees_m61D D Γw t π (some a)

section StateB

variable {b c : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
  {F : Env.FoldSite_m73D D Ω i} {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems}
  {R' : BC.PathElems} {N : Value} {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty}
  {Αn : BC.LftSet} {Γw : BC.LftCtx}

/-- A descent state of any kind is a reservation-mode state of the same `b`. -/
theorem Env.DescStateC_m89A.toResB_m102D
    (h : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw) :
    Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- A reservation-mode state is a descent state of kind `(b, false)`. -/
theorem Env.ResStateB_m102D.toDescC
    (h : Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw) :
    Env.DescStateC_m89A b false D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, trivial⟩

/-- Round m78A's state is the state of kind `false`. -/
theorem Env.ResState_m78A.toB_m102D
    (h : Env.ResState_m78A D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw) :
    Env.ResStateB_m102D false D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw := h

/-- The state of kind `false` is round m78A's state. -/
theorem Env.ResStateB_m102D.toM78A
    (h : Env.ResStateB_m102D false D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw) :
    Env.ResState_m78A D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw := h

end StateB

namespace Env.ResStateB_m102D

variable {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
  {F : Env.FoldSite_m73D D Ω i} {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems}
  {R' : BC.PathElems} {N : Value} {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty}
  {Αn : BC.LftSet} {Γw : BC.LftCtx}

/-- **The state moves to a child** (as `Env.DescStateC_m89A.child`, without the `⊥` step). -/
theorem child (hst : Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    {e : PathElem} {S' : BC.PathElems} {N' : Value} {Rrest' : PathElems} {π' : List HStep_m61D}
    {sN tc : BC.Ty} {Αc : BC.LftSet} {Γw' : BC.LftCtx}
    (hc : N.childAt e = some N') (hpe : N.SLPathFP [e] S') (hRr : Rrest = e :: Rrest')
    (hsp' : SpineTo_m62D N' Rrest' π' u) (hN : N.toBC = sN)
    (hsub' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αc N'.toBC tc)
    (hstep : ∀ w s', BC.Ty.LoanReplaceFP sN S' N'.toBC w s' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αc w tc →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn s' t)
    (htw : tc.WellFormed D Δ.toBC) (htv : tc.ValidLifetimes (Env.hctx Γ Ω))
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) Γw') (hse : Sees_m61D D Γw' N'.toBC π' (some a))
    (hns : ¬ Sees_m61D D Γw' tc π' (some a)) :
    Env.ResStateB_m102D b D Δ Γ Ω i F P a u (R ++ [e]) (R' ++ S') N' Rrest' π' tc Αc Γw' := by
  obtain ⟨hpath, hread, hP, -, -, hreb, -⟩ := hst
  subst hN
  subst hRr
  exact ⟨hpath.append_m73D hread hpe, hread.append (Read.cons_iff.mpr ⟨N', hc, .base rfl rfl⟩),
    by rw [hP]; simp, hsp', hsub', reb_childB_m82A (hpath.read_toBC hread)
      (hpe.read_toBC (Read.cons_iff.mpr ⟨N', hc, .base rfl rfl⟩)) hreb hstep, htw, htv,
    hle, hse, hns⟩

/-- **The state peels the target** at the same node. -/
theorem peel (hst : Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    {t' : BC.Ty} {Αn' : BC.LftSet} {Γw' : BC.LftCtx}
    (hsub' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn' N.toBC t')
    (hw : ∀ w, BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn' w t' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w t)
    (htw : t'.WellFormed D Δ.toBC) (htv : t'.ValidLifetimes (Env.hctx Γ Ω))
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) Γw') (hse : Sees_m61D D Γw' N.toBC π (some a))
    (hns : ¬ Sees_m61D D Γw' t' π (some a)) :
    Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R' N Rrest π t' Αn' Γw' := by
  obtain ⟨hpath, hread, hP, hsp, -, hreb, -⟩ := hst
  exact ⟨hpath, hread, hP, hsp, hsub', fun w σ' hr h => hreb w σ' hr (hw w h), htw, htv, hle,
    hse, hns⟩

/-- **Subtype-Refl is impossible** (the target would reflect the subject). -/
theorem refl_false (hst : Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (he : N.toBC = t) : False := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hse, hns⟩ := hst
  exact hns (he ▸ hse)

/-- The node's value is well formed at some index (the field is, and the loan path is a folded
    spine of the field, crossing live reservations at kind `true`). -/
theorem nodeWf (hs : Env.RealState_m68D D Δ Γ Ω)
    (hst : Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw) :
    ∃ Α : BC.LftSet, N.WellFormed D Δ (Env.hctx Γ Ω) Α := by
  obtain ⟨hpath, hread, -⟩ := hst
  obtain ⟨hfw, -⟩ := Env.nestedNode_wf_m75D (Δ := Δ) (Γ := Γ) hs F.hget F.hQ F.hrK F.hk
    (Q := []) .nil (.base rfl rfl)
  exact ⟨_, Value.WellFormed.read_at_spine hread hfw
    (Value.LoanSpineAlong.foldedSpine R hpath.loanSpine)⟩

/-- The node's view is well formed. -/
theorem viewWf (hs : Env.RealState_m68D D Δ Γ Ω)
    (hst : Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw) :
    N.toBC.WellFormed D Δ.toBC :=
  (hst.1.read_toBC hst.2.1).wellFormed (Env.field_toBC_wf_m69D hs.1 F.hget F.hQ F.hrK F.hk)

end Env.ResStateB_m102D

/-! ## D-RES of either kind -/

/-- **D-RES at a loan path of kind `b`** (round m102D): round m70D's
    `Env.FoldResFlipStep.of_loanPath_m70D` at `b = false`, round m82A's `Env.descRowDResR_m82A` at
    `b = true`. -/
theorem Env.dresB_m102D {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {R : PathElems}
    {R' : BC.PathElems} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f e : BC.Ty} {τs_l : List BC.Ty} {v_c : Value} {vis : Bool}
    (hpath : F.fld.SLPathB_m82A b R R')
    (hread : Read F.fld R (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))
    (hsC : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v_c.toBC e)
    (hwm : BC.Ty.WellFormedL D Δ.toBC (.mutBorrow none τ_p e))
    (hcl : (BC.Ty.mutBorrow none τ_p e).Closed)
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τ_p e))
    (hre : ∀ σ', BC.Ty.LoanReplaceB_m82A b F.fld.toBC R'
        (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).toBC
        (Value.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l).toBC σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (F.ΑD Δ Γ) σ' F.τk) :
    Env.GoalB_m82A b D Δ Γ Ω := by
  cases b with
  | false =>
      obtain ⟨out, hstep, hw⟩ := Env.FoldResFlipStep.of_activationRebuildW_m493B hs.1 hs.2.1
        F.hcur F.hget F.hQ F.hrK F.hk hpath.loanSpine hread hsC hwm hcl hf
        (fun T_d' hT' hk'' f' hwP => by
          cases F.hT.unique hT'
          exact (F.upTF_m490B (hre _ (hpath.write_toBC hread hwP))).toSubtype)
      exact ⟨i, F.hcur, .inl (.inr (.inr (.inr (.inl ⟨_, hstep, hstep.realLt_m70D, fun hff =>
        F.stepFF_m493B hpath hread hw rfl (fun hN => by simpa only [Value.FFAR] using hN)
          (fun σ' hrep => (hre σ' hrep).toSubtype) hff⟩))))⟩
  | true => exact .inr (Env.descRowDResR_m82A hs F hpath hread hsC hwm hcl hf hre)

/-- **D-RES from a reservation-mode state of kind `b`** (as `Env.resRowDRes_m78A`). -/
theorem Env.resRowDResB_m102D {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (hr : Env.ResLeftReady_m74D D Δ Γ Ω N t Αn) : Env.GoalB_m82A b D Δ Γ Ω := by
  obtain ⟨hpath, hread, -, -, -, hreb, -⟩ := hst
  obtain ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, e, rfl, hsC, hwm, hcl, hf, hX⟩ := hr
  exact Env.dresB_m102D hs F hpath hread hsC hwm hcl hf fun σ' hrep => hreb _ σ' hrep hX

/-! ## The forgetting mode of either kind -/

/-- Proof-only (round m102D): **the forgetting mode of kind `b`** (round m78A's
    `Env.FgMode_m78A` with the loan path and the rebuild of kind `b`). -/
def Env.FgModeB_m102D (b : Bool) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (i : Nat) (F : Env.FoldSite_m73D D Ω i) (V : Value) (R : PathElems) (R' : BC.PathElems)
    (Α' : BC.LftSet) : Prop :=
  F.fld.SLPathB_m82A b R R' ∧ Read F.fld R V ∧ V.HoldsLiveRes ∧
  BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false V.toBC ∧
  ∀ T σ', BC.Ty.LoanReplaceB_m82A b F.fld.toBC R' V.toBC T σ' →
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false T → T.WellFormed D Δ.toBC →
    T.shape = V.toBC.shape →
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (F.ΑD Δ Γ) σ' F.τk

namespace Env.FgModeB_m102D

variable {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
  {F : Env.FoldSite_m73D D Ω i} {V : Value} {R : PathElems} {R' : BC.PathElems} {Α' : BC.LftSet}

/-- The node's view is well formed. -/
theorem wf (hs : Env.RealState_m68D D Δ Γ Ω) (h : Env.FgModeB_m102D b D Δ Γ Ω i F V R R' Α') :
    V.toBC.WellFormed D Δ.toBC :=
  (h.1.read_toBC h.2.1).wellFormed (Env.field_toBC_wf_m69D hs.1 F.hget F.hQ F.hrK F.hk)

/-- **The forgetting mode moves to a child** holding the live reservation. -/
theorem child (h : Env.FgModeB_m102D b D Δ Γ Ω i F V R R' Α') {e : PathElem}
    {S' : BC.PathElems} {V' : Value} {sV : BC.Ty} {Α'' : BC.LftSet}
    (hc : V.childAt e = some V') (hpe : V.SLPathFP [e] S') (hh : V'.HoldsLiveRes)
    (hN : V.toBC = sV) (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' false V'.toBC)
    (hstep : ∀ T s', BC.Ty.LoanReplaceFP sV S' V'.toBC T s' →
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' false T → T.WellFormed D Δ.toBC →
      T.shape = V'.toBC.shape →
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false s' ∧ s'.WellFormed D Δ.toBC ∧
        s'.shape = sV.shape) :
    Env.FgModeB_m102D b D Δ Γ Ω i F V' (R ++ [e]) (R' ++ S') Α'' := by
  obtain ⟨hpath, hread, -, -, hreb⟩ := h
  subst hN
  refine ⟨hpath.append_m73D hread hpe, hread.append (Read.cons_iff.mpr ⟨V', hc, .base rfl rfl⟩),
    hh, hf, fun T σ' hr hT hTw hTs => ?_⟩
  obtain ⟨s₁, hr₁, hr₂⟩ := BC.Ty.LoanReplaceB_m82A.split_m69D (hpath.read_toBC hread)
    (hpe.read_toBC (Read.cons_iff.mpr ⟨V', hc, .base rfl rfl⟩)) hr
  obtain ⟨h₁, h₂, h₃⟩ := hstep T s₁ hr₁ hT hTw hTs
  exact hreb s₁ σ' hr₂ h₁ h₂ h₃

end Env.FgModeB_m102D

/-- **The leaf of the forgetting mode of kind `b`: D-RES at the live reservation** (round
    m78A's `Env.fgModeLeaf_m78A`, at either kind). -/
theorem Env.fgModeLeafB_m102D {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {R : PathElems}
    {R' : BC.PathElems} {Α' : BC.LftSet} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_l : List BC.Ty} {v_c : Value} {vis : Bool}
    (h : Env.FgModeB_m102D b D Δ Γ Ω i F (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) R R'
      Α') :
    Env.GoalB_m82A b D Δ Γ Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  obtain ⟨hpath, hread, -, hf, hreb⟩ := h
  obtain ⟨hfw, -⟩ := Env.nestedNode_wf_m75D (Δ := Δ) (Γ := Γ) hs F.hget F.hQ F.hrK F.hk
    (Q := []) .nil (.base rfl rfl)
  have hwfN := Value.WellFormed.read_at_spine hread hfw
    (Value.LoanSpineAlong.foldedSpine R hpath.loanSpine)
  obtain ⟨hβ, hα, hsub, hfc⟩ := Value.liveRes_forget_dead_m75D hD hwfN hf
  have hw := (hwfN.weak hD).toBCWF
  have hh := hf.forgetHead hD hw
  simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hh hw
  obtain ⟨-, -, hfF, -⟩ := hh
  obtain ⟨hpc, hpf, hwp, hwc, hwf, -, hβc⟩ := BC.Ty.WellFormed.resLoan_iff.mp hw
  have hcf : (v_c.toBC).shape = (latestFuture τ_f τs_l).shape :=
    (BC.Compat.trans (BC.Compat.symm hpc) hpf).toShape
  have hM0 : (BC.Ty.mutBorrow none τ_p v_c.toBC).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hpc, hwp, hwc, by simp [BC.LftVar.ClosedIn]⟩
  have hsub' : BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt none) ∅ v_c.toBC τ_p := by
    rw [BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)]
    rw [BC.LftCtx.kill_eq_of_dead hα] at hsub
    exact hsub
  have hfc' : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω)
      (BC.LftSet.filterLe (Env.hctx Γ Ω) none ∅) true v_c.toBC := by
    rw [filterLe_eq_empty_of_dead_m78A hα] at hfc
    exact hfc
  have hfg : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τ_p v_c.toBC) :=
    .mutBorrow rfl hsub' hfc'
  have hnew : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false
        (Value.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l).toBC ∧
      (Value.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l).toBC.WellFormed D Δ.toBC ∧
      (Value.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l).toBC.shape =
        (BC.Ty.resLoan α τ_p v_c.toBC β (latestFuture τ_f τs_l)).shape := by
    cases vis with
    | true =>
        simp only [Value.toBC, BC.Ty.shape]
        exact ⟨.mutLoan rfl hfF (.inr hβ), BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hwf, hβc⟩,
          hcf.symm⟩
    | false =>
        simp only [Value.toBC, BC.Ty.shape]
        exact ⟨hfF, hwf, hcf.symm⟩
  obtain ⟨hnf, hnw, hns⟩ := hnew
  exact Env.dresB_m102D hs F hpath hread ((BC.SubtypeTF.refl rfl).toSubtype) hM0.toL hM0.closed
    hfg (fun σ' hrep => hreb _ σ' hrep hnf hnw (by simpa only [Value.toBC] using hns))

/-- **The forgetting mode of kind `b` has a row** (round m78A's `Env.fgMode_m78A`), by induction on the spine path from the node
    to the landing node `u`: the path follows the nodes holding the live reservation (fake loans,
    shared loans, conditionals; forgettability at `false` makes fake loans dead and visible shared
    loans dead or subsumed, and gives both branches of a conditional) down to the reservation,
    where D-RES is a row (`Env.fgModeLeafB_m102D`). -/
theorem Env.fgModeB_m102D {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {a : Lifetime} {u : Value} :
    ∀ {V : Value} {Rrest : PathElems} {π : List HStep_m61D}, SpineTo_m62D V Rrest π u →
      u.LandNode_m62D a → ∀ {R : PathElems} {R' : BC.PathElems} {Α' : BC.LftSet},
      Env.FgModeB_m102D b D Δ Γ Ω i F V R R' Α' → Env.GoalB_m82A b D Δ Γ Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  intro V Rrest π hsp
  induction hsp with
  | nil =>
      intro hun R R' Α' h
      obtain ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, rfl⟩ :=
        (h.2.2.1.landNode_m78A hun).eq_m78A
      exact Env.fgModeLeafB_m102D hs F h
  | resLoan _ _ =>
      intro hun R R' Α' h
      exact Env.fgModeLeafB_m102D hs F h
  | box _ _ =>
      intro hun R R' Α' h
      exact (by simp [Value.HoldsLiveRes, Env.FgModeB_m102D] at h : False).elim
  | mutBorrow _ _ =>
      intro hun R R' Α' h
      exact (by simp [Value.HoldsLiveRes, Env.FgModeB_m102D] at h : False).elim
  | tuple _ _ _ =>
      intro hun R R' Α' h
      exact (by simp [Value.HoldsLiveRes, Env.FgModeB_m102D] at h : False).elim
  | adt _ _ _ =>
      intro hun R R' Α' h
      exact (by simp [Value.HoldsLiveRes, Env.FgModeB_m102D] at h : False).elim
  | variants _ _ _ =>
      intro hun R R' Α' h
      exact (by simp [Value.HoldsLiveRes, Env.FgModeB_m102D] at h : False).elim
  | @fakeMutLoan a₁ w _ R₁ π₁ _ ih =>
      intro hun R R' Α' h
      have hVwf := h.wf hs
      obtain ⟨-, -, hh, hf, -⟩ := id h
      simp only [Value.toBC] at hf hVwf
      have hh' : w.HoldsLiveRes := by simpa [Value.HoldsLiveRes] using hh
      have hhd := hf.forgetHead hD hVwf
      simp only [BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hhd
      obtain ⟨hda | hda, hfw, -⟩ := hhd
      · cases hda
      · obtain ⟨-, hcl⟩ := BC.Ty.WellFormed.mutLoan_iff.mp hVwf
        refine ih hun (h.child (sV := .mutLoan a₁ w.toBC) rfl (.fakeMutLoan .nil) hh'
          (by simp only [Value.toBC]) hfw (fun T s' hr hT hTw hTs => ?_))
        cases hr with
        | mutLoan hr' =>
            rw [hr'.nil_inv_m73D]
            exact ⟨.mutLoan rfl hT (.inr hda), BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hTw, hcl⟩,
              by simpa only [BC.Ty.shape] using hTs⟩
  | @shrLoan vis ℓ a₁ w _ R₁ π₁ _ ih =>
      intro hun R R' Α' h
      have hVwf := h.wf hs
      obtain ⟨-, -, hh, hf, -⟩ := id h
      have hh' : w.HoldsLiveRes := by simpa [Value.HoldsLiveRes] using hh
      cases vis with
      | true =>
          simp only [Value.toBC] at hf hVwf
          have hhd := hf.forgetHead hD hVwf
          simp only [BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hhd
          obtain ⟨hside, hfw, -⟩ := hhd
          obtain ⟨-, hcl⟩ := BC.Ty.WellFormed.shrLoan_iff.mp hVwf
          refine ih hun (h.child (sV := .shrLoan a₁ w.toBC) rfl (.shrLoanVis .nil) hh'
            (by simp only [Value.toBC]) hfw (fun T s' hr hT hTw hTs => ?_))
          cases hr with
          | shrLoan hr' =>
              rw [hr'.nil_inv_m73D]
              refine ⟨.shrLoan rfl ?_ hside, BC.Ty.WellFormed.shrLoan_iff.mpr ⟨hTw, hcl⟩,
                by simpa only [BC.Ty.shape] using hTs⟩
              rw [Finset.union_comm, ← Finset.insert_eq]
              exact hT
      | false =>
          simp only [Value.toBC] at hf
          refine ih hun (h.child (sV := w.toBC) (S' := []) rfl (.shrLoanHid .nil) hh'
            (by simp only [Value.toBC]) hf (fun T s' hr hT hTw hTs => ?_))
          rw [hr.nil_inv_m73D]
          exact ⟨hT, hTw, hTs⟩
  | @ite s bb w τ₀ τ _ R₁ π₁ _ ih =>
      intro hun R R' Α' h
      have hVwf := h.wf hs
      obtain ⟨-, -, hh, hf, -⟩ := id h
      have hh' : w.HoldsLiveRes := by simpa [Value.HoldsLiveRes] using hh
      cases bb with
      | true =>
          simp only [Value.toBC, ↓reduceIte] at hf hVwf
          have hhd := hf.forgetHead hD hVwf
          simp only [BC.ForgetHead] at hhd
          obtain ⟨hf0, hf1⟩ := hhd
          obtain ⟨hc01, -, hw1⟩ := BC.Ty.WellFormed.ifThenElse_iff.mp hVwf
          refine ih hun (h.child (sV := .ifThenElse s w.toBC τ) rfl (.iteT .nil) hh'
            (by simp only [Value.toBC, ↓reduceIte]) hf0 (fun T s' hr hT hTw hTs => ?_))
          cases hr with
          | ite0 hr' =>
              rw [hr'.nil_inv_m73D]
              exact ⟨.ifThenElse rfl hT hf1, BC.Ty.WellFormed.ifThenElse_iff.mpr
                ⟨BC.Compat.ofShape hTw hw1 (hTs.trans hc01.toShape), hTw, hw1⟩,
                by simpa only [BC.Ty.shape] using hTs⟩
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte] at hf hVwf
          have hhd := hf.forgetHead hD hVwf
          simp only [BC.ForgetHead] at hhd
          obtain ⟨hf0, hf1⟩ := hhd
          obtain ⟨hc01, hw0, -⟩ := BC.Ty.WellFormed.ifThenElse_iff.mp hVwf
          refine ih hun (h.child (sV := .ifThenElse s τ w.toBC) rfl (.iteF .nil) hh'
            (by simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]) hf1
            (fun T s' hr hT hTw hTs => ?_))
          cases hr with
          | ite1 hr' =>
              rw [hr'.nil_inv_m73D]
              exact ⟨.ifThenElse rfl hf0 hT, BC.Ty.WellFormed.ifThenElse_iff.mpr
                ⟨BC.Compat.ofShape hw0 hTw (hc01.toShape.trans hTs.symm), hw0, hTw⟩,
                by simp only [BC.Ty.shape]⟩



/-! ## The reservation-mode descent of kind `b` -/

/-- Proof-only (round m102D): **the induction hypothesis of the reservation mode of kind `b`** at
    the rest `Rrest` and the target `t` (round m78A's `Env.ResIH_m78A` at kind `b`). -/
def Env.ResIHB_m102D (b : Bool) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value) (G : Prop)
    (Rrest : PathElems) (t : BC.Ty) : Prop :=
  ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (π : List HStep_m61D) (Αn : BC.LftSet)
    (Γw : BC.LftCtx), Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw →
    N.HoldsLiveRes → G

/-- Proof-only (round m102D): **the open cases of the reservation mode of kind `b`** (round
    m78A's `Env.ResOpenIn_m78A` at kind `b`, for the goal `G`), both at a live reservation
    `RL(true) = resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l` of a state of kind `b`:
    * `congIn` — Subtype-ReservedLoan (congruence) with the subject inside the content
      (`Rrest = loan :: R₁`), asked only when `R₁` is shorter than the bound `B` (the callers
      answer it by their own induction on the rest of the path). Closed in
      `HidingShapesRes102b.lean` (content entry, then the descent of kind `(true, false)` inside
      the content);
    * `act` — Subtype-ReservedLoan-Activate at a **non-empty** filtered index `filterLe α Αn`
      (the empty case is D-RES). Verdict: TRUE-argued at crate R3 (round m82A: the hides exist
      there), UNKNOWN in general (the index alignment of round m76D's O1 shape: below a visible
      shared loan typed at a longer lifetime the derivation's index holds the longer lifetime and
      the value's the shorter one). Left to the investigator on the index hypotheses. -/
structure Env.ResOpenB_m102D (b : Bool) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω : Env) (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value)
    (B : Nat) (G : Prop) : Prop where
  congIn : ∀ (R : PathElems) (R' : BC.PathElems) (R₁ : PathElems) (π₁ : List HStep_m61D)
    (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p : BC.Ty) (v_c : Value) (vis : Bool) (β₀ : Lifetime)
    (β : Option Lifetime) (τ_f : BC.Ty) (τs_l : List BC.Ty) (α' β' : Option Lifetime)
    (τ'_p τ'_c τ'_f : BC.Ty),
    Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R'
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) (.loan :: R₁) (.res β :: π₁) t Αn Γw →
    R₁.length < B → SpineTo_m62D v_c R₁ π₁ u →
    t = .resLoan α' τ'_p τ'_c β' τ'_f →
    BC.LftGe (Env.hctx Γ Ω) α α' → BC.LftLe (Env.hctx Γ Ω) β β' →
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ τ'_p τ_p →
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn) v_c.toBC
      τ'_c →
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (latestFuture τ_f τs_l) τ'_f →
    τ'_p.WellFormed D Δ.toBC → G
  act : ∀ (R : PathElems) (R' : BC.PathElems) (Rrest : PathElems) (π : List HStep_m61D)
    (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p : BC.Ty) (v_c : Value) (vis : Bool) (β₀ : Lifetime)
    (β : Option Lifetime) (τ_f : BC.Ty) (τs_l : List BC.Ty) (e : BC.Ty),
    Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R'
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) Rrest π t Αn Γw →
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn) v_c.toBC e →
    BC.Compat D v_c.toBC e →
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τ_p e) →
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (.mutLoan β (latestFuture τ_f τs_l)) t →
    BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn ≠ ∅ → G

/-- **Congruence at the reservation itself is impossible** (round m78A's
    `Env.resCongSelf_m78A`, at kind `b`). -/
theorem Env.resCongSelfB_m102D {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) {F : Env.FoldSite_m73D D Ω i} {P : PathElems}
    {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {π : List HStep_m61D}
    {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_l : List BC.Ty} {v_c : Value} {vis : Bool}
    (hst : Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R'
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) [] π t Αn Γw)
    (hun : u.LandNode_m62D a) {α' β' : Option Lifetime} {τ'_p τ'_c τ'_f : BC.Ty}
    (ht : t = .resLoan α' τ'_p τ'_c β' τ'_f) (hle' : BC.LftLe (Env.hctx Γ Ω) β β') : False := by
  obtain ⟨Α, hwfN⟩ := hst.nodeWf hs
  obtain ⟨-, h2, h3, -⟩ := hwfN
  obtain ⟨-, -, -, hsp, -, -, -, -, hle, -, hns⟩ := id hst
  cases hsp
  have hab : BC.LftLe (Env.hctx Γ Ω) (some a) β' := by
    rcases hun with rfl | rfl
    · exact BC.LftLe.trans (BC.LftLe.trans h3 h2) hle'
    · exact BC.LftLe.trans h2 hle'
  subst ht
  exact hns ⟨_, _, .resLoanF (BC.LftVar.monadLift_eq_ofOpt β') .nil,
    BC.LftDead.of_le_kill (BC.LftLe.kill_mono β' (hle.lftLe hab))⟩

section ResMode

variable {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {F : Env.FoldSite_m73D D Ω i}
  {P : PathElems} {a : Lifetime} {u : Value} {G : Prop} {R : PathElems} {R' : BC.PathElems}
  {N : Value} {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet}
  {Γw : BC.LftCtx}

/-! ### Subtype-Bot and the Dead-Right rules: the forgetting mode -/

/-- **A forgetting rule at a node holding a live reservation is a row** (round m78A): the node's
    view is forgettable at `false`, and every forgettable, well-formed replacement of the same
    shape is again related to the target. -/
theorem Env.resForgetB_m102D (hs : Env.RealState_m68D D Δ Γ Ω)
    (hst : Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (hun : u.LandNode_m62D a) (hh : N.HoldsLiveRes)
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC)
    (hT : ∀ T, BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false T → T.WellFormed D Δ.toBC →
      T.shape = N.toBC.shape → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn T t) :
    Env.GoalB_m82A b D Δ Γ Ω :=
  Env.fgModeB_m102D hs F hst.2.2.2.1 hun
    ⟨hst.1, hst.2.1, hh, hf, fun T σ' hr h1 h2 h3 => hst.2.2.2.2.2.1 T σ' hr (hT T h1 h2 h3)⟩

/-- **Subtype-Bot** at a node holding a live reservation. -/
theorem Env.resBotB_m102D (hs : Env.RealState_m68D D Δ Γ Ω)
    (hst : Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (hun : u.LandNode_m62D a) (hh : N.HoldsLiveRes) {τ_b : BC.Ty} (ht : t = .bot τ_b)
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC)
    (hc : BC.Compat D τ_b N.toBC) (hwb : τ_b.WellFormed D Δ.toBC) : Env.GoalB_m82A b D Δ Γ Ω := by
  subst ht
  have hNwf := hst.viewWf hs
  exact Env.resForgetB_m102D hs hst hun hh hf (fun T hT hTw hTs =>
    .bot rfl rfl hT (BC.Compat.trans hc (BC.Compat.ofShape hNwf hTw hTs.symm)) hwb)

/-- **Subtype-MutableBorrow-Dead-Right** at a node holding a live reservation. -/
theorem Env.resMutDRB_m102D (hs : Env.RealState_m68D D Δ Γ Ω)
    (hst : Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (hun : u.LandNode_m62D a) (hh : N.HoldsLiveRes) {β : Option Lifetime} {τ_p τ_c : BC.Ty}
    (ht : t = .mutBorrow β τ_p τ_c) (hd : BC.LftDead (Env.hctx Γ Ω) β)
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC)
    (hpc : BC.Compat D τ_p τ_c) (hc : BC.Compat D N.toBC (.mutBorrow β τ_p τ_c)) :
    Env.GoalB_m82A b D Δ Γ Ω := by
  have htw := hst.2.2.2.2.2.2.1
  subst ht
  exact Env.resForgetB_m102D hs hst hun hh hf (fun T hT hTw hTs =>
    .mutBorrowDeadRight rfl hd hT hpc (BC.Compat.ofShape hTw htw (hTs.trans hc.toShape)))

/-- **Subtype-SharedBorrow-Dead-Right** at a node holding a live reservation. -/
theorem Env.resShrDRB_m102D (hs : Env.RealState_m68D D Δ Γ Ω)
    (hst : Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (hun : u.LandNode_m62D a) (hh : N.HoldsLiveRes) {β : Option Lifetime} {τ : BC.Ty}
    (ht : t = .shrBorrow β τ) (hd : BC.LftDead (Env.hctx Γ Ω) β)
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC)
    (hc : BC.Compat D N.toBC (.shrBorrow β τ)) : Env.GoalB_m82A b D Δ Γ Ω := by
  have htw := hst.2.2.2.2.2.2.1
  subst ht
  exact Env.resForgetB_m102D hs hst hun hh hf (fun T hT hTw hTs =>
    .shrBorrowDeadRight rfl hd hT (BC.Compat.ofShape hTw htw (hTs.trans hc.toShape)))

/-! ### Peels of the target -/

/-- **MutableLoan-Right** (and RightForget at `∅`) in the reservation mode. -/
theorem Env.resPeelMutB_m102D (hst : Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (hh : N.HoldsLiveRes)
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.ResIHB_m102D b D Δ Γ Ω i F P a u G Rrest t')
    {α : Option Lifetime} {τ' : BC.Ty} (ht : t = .mutLoan α τ')
    (hsub' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn N.toBC τ') : G := by
  subst ht
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns⟩ := id hst
  exact ihT τ' (by simp only [BC.Ty.mutLoan.sizeOf_spec]; omega) R R' N π Αn (Γw.killOpt α)
    (hst.peel hsub' (fun w hw => .mutLoanRight rfl rfl hw) (BC.Ty.WellFormed.mutLoan_iff.mp htw).1
      (BC.Ty.ValidLifetimes_mutLoan.mp htv).2 (hle.trans (BC.Ctx.Le.kill_self Γw α))
      (hse.mono (BC.Ctx.Le.kill_self Γw α))
      (fun ⟨Γe, τe, hw, hd⟩ => hns ⟨Γe, τe, .mutLoanL (BC.LftVar.monadLift_eq_ofOpt α) hw, hd⟩))
    hh

/-- **SharedLoan-Right** in the reservation mode. -/
theorem Env.resPeelShrB_m102D (hst : Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (hh : N.HoldsLiveRes)
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.ResIHB_m102D b D Δ Γ Ω i F P a u G Rrest t')
    {α : Option Lifetime} {τ' : BC.Ty} (ht : t = .shrLoan α τ')
    (hsub' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (insert α Αn) N.toBC τ') : G := by
  subst ht
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns⟩ := id hst
  exact ihT τ' (by simp only [BC.Ty.shrLoan.sizeOf_spec]; omega) R R' N π (insert α Αn) Γw
    (hst.peel hsub' (fun w hw => .shrLoanRight rfl rfl hw) (BC.Ty.WellFormed.shrLoan_iff.mp htw).1
      (BC.Ty.ValidLifetimes_shrLoan.mp htv).2 hle hse
      (fun ⟨Γe, τe, hw, hd⟩ => hns ⟨Γe, τe, .shrLoanL hw, hd⟩)) hh

/-- **ReservedBorrow-Right** in the reservation mode. -/
theorem Env.resPeelResBorrowB_m102D
    (hst : Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (hh : N.HoldsLiveRes)
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.ResIHB_m102D b D Δ Γ Ω i F P a u G Rrest t')
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} (ht : t = .resBorrow α τ_p β τ_f)
    (hsub' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn N.toBC (.mutBorrow β τ_f τ_p))
    (hwf : τ_f.WellFormed D Δ.toBC) : G := by
  subst ht
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns⟩ := id hst
  obtain ⟨hpf, hwp, hwf', -, hβc⟩ := BC.Ty.WellFormed.resBorrow_iff.mp htw
  obtain ⟨-, hβv, hpv, hfv⟩ := BC.Ty.ValidLifetimes_resBorrow.mp htv
  have hα := sizeOf_opt_pos_m73D (α >>= fun x => pure (BC.LftVar.free x))
  refine ihT _ (by simp only [BC.Ty.mutBorrow.sizeOf_spec, BC.Ty.resBorrow.sizeOf_spec]; omega)
    R R' N π Αn Γw (hst.peel hsub' (fun w hw => .resBorrowRight rfl hw hwf)
      (BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨BC.Compat.symm hpf, hwf', hwp, hβc⟩)
      (BC.Ty.ValidLifetimes_mutBorrow.mpr ⟨hβv, hfv, hpv⟩) hle hse (fun hs' => ?_)) hh
  obtain ⟨Γe, τe, hw, hd⟩ := hs'
  cases hw with
  | nil => exact hns ⟨_, _, .nil, hd⟩
  | mutBorrow hk => exact hns ⟨Γe, τe, .resBorrow hk, hd⟩

/-- **ReservedLoan-Right** in the reservation mode (no `⊥` transport is needed, so no condition on
    live reservations, unlike `Env.descPeelResLoan_m73D`). -/
theorem Env.resPeelResLoanB_m102D
    (hst : Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (hh : N.HoldsLiveRes)
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.ResIHB_m102D b D Δ Γ Ω i F P a u G Rrest t')
    {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty} (ht : t = .resLoan α τ_p τ_c β τ_f)
    (hd : BC.LftDead (Env.hctx Γ Ω) α) (hpc : BC.Compat D τ_p τ_c) (hcf : BC.Compat D τ_c τ_f)
    (hsub' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn N.toBC (.mutLoan β τ_f))
    (hwp : τ_p.WellFormed D Δ.toBC) (hwc : τ_c.WellFormed D Δ.toBC) : G := by
  subst ht
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns⟩ := id hst
  obtain ⟨-, -, -, -, hwf', -, hβc⟩ := BC.Ty.WellFormed.resLoan_iff.mp htw
  obtain ⟨-, hβv, -, -, hfv⟩ := BC.Ty.ValidLifetimes_resLoan.mp htv
  have hα := sizeOf_opt_pos_m73D (α >>= fun x => pure (BC.LftVar.free x))
  refine ihT _ (by simp only [BC.Ty.mutLoan.sizeOf_spec, BC.Ty.resLoan.sizeOf_spec]; omega)
    R R' N π Αn Γw (hst.peel hsub' (fun w hw => .resLoanRight rfl hd hpc hcf hw hwp hwc)
      (BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hwf', hβc⟩)
      (BC.Ty.ValidLifetimes_mutLoan.mpr ⟨hβv, hfv⟩) hle hse (fun hs' => ?_)) hh
  obtain ⟨Γe, τe, hw, hd'⟩ := hs'
  cases hw with
  | nil => exact hns ⟨_, _, .nil, hd'⟩
  | mutLoanL he hk => exact hns ⟨Γe, τe, .resLoanF he hk, hd'⟩

/-- **RightForget** in the reservation mode of kind `b` (round m78A's case (iv)): at `∅` a peel,
    at a live `ρ` the EC wrap of the node (`Env.descRowWrapB_m82A`) at an open site (the path
    lies on the root's folded spine, out of activated content; a node holding a live
    reservation is no wrapper). -/
theorem Env.resRightForgetB_m102D (hs : Env.RealState_m68D D Δ Γ Ω)
    (hst : Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (hh : N.HoldsLiveRes) (hG : Env.GoalB_m82A b D Δ Γ Ω → G)
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.ResIHB_m102D b D Δ Γ Ω i F P a u G Rrest t')
    (hspP : F.root.FoldedSpineAlong P) (harl : ¬ F.root.InArlArbContent P)
    {α : Option Lifetime} {τ' : BC.Ty} (ht : t = .mutLoan α τ')
    (hkill : BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt α) Αn N.toBC τ')
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn true N.toBC) : G := by
  cases α with
  | none => exact Env.resPeelMutB_m102D hst hh ihT ht hkill
  | some ρ =>
      subst ht
      obtain ⟨hpath, hread, hP, -, -, hreb, -, htv, -, -, -⟩ := id hst
      have hρ : BC.LftLive (Env.hctx Γ Ω) ρ := by
        have hv := (BC.Ty.ValidLifetimes_mutLoan.mp htv).1
        rw [BC.LftVar.monadLift_eq_ofOpt, BC.LftValidV_ofOpt] at hv
        rcases hv with hv | hv
        · cases hv
        · exact hv
      have hreb' : ∀ w' σ', BC.Ty.LoanReplaceB_m82A b F.fld.toBC R' N.toBC w' σ' →
          BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w' (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ') →
          BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (F.ΑD Δ Γ) σ' F.τk := by
        intro w' σ' hr hw
        refine hreb w' σ' hr ?_
        rw [BC.LftVar.monadLift_eq_ofOpt]
        exact hw
      have hreadAll : Read F.root (F.Q₀ ++ .field F.k :: R) N :=
        F.hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem F.hk) rfl hread)
      by_cases hRr : Rrest = []
      · subst hRr
        have hsp' : F.root.FoldedSpineAlong (F.Q₀ ++ .field F.k :: R) := by
          rw [hP] at hspP
          simpa using hspP
        have harl' : ¬ F.root.InArlArbContent (F.Q₀ ++ .field F.k :: R) := by
          rw [hP] at harl
          simpa using harl
        exact hG (Env.descRowWrapB_m82A hs F hpath hread hρ hkill hf hreb' ⟨F.x, F.root, F.hget,
          Value.wrapSiteOpen_of_spine_m89A (π := F.Q₀) (e := .field F.k) (R := R) hsp' harl',
          fun N' hr' => by
            rw [Read.det hr' hreadAll]
            exact hh.not_wrap_m78A⟩)
      · obtain ⟨e, rest, rfl⟩ := List.exists_cons_of_ne_nil hRr
        have hsp' : F.root.FoldedSpineAlong ((F.Q₀ ++ .field F.k :: R) ++ e :: rest) := by
          rw [hP] at hspP
          simpa using hspP
        have harl' : ¬ F.root.InArlArbContent ((F.Q₀ ++ .field F.k :: R) ++ e :: rest) := by
          rw [hP] at harl
          simpa using harl
        exact hG (Env.descRowWrapB_m82A hs F hpath hread hρ hkill hf hreb'
          (Env.wrapSiteOpen_of_spine_m89A F.hget hsp' harl'))

/-- **RightForget in the reservation mode, guarded** (round m392B): `Env.resRightForgetB_m102D`
    with the subject's path out of activated content only under the guard `κ`; when `κ` fails the
    EC wrap is answered by `hGA` (the wrapped node holds a live reservation: no wrapper). -/
theorem Env.resRightForgetBK_m392B {κ : Prop} (hs : Env.RealState_m68D D Δ Γ Ω)
    (hst : Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (hh : N.HoldsLiveRes) (hG : Env.GoalB_m82A b D Δ Γ Ω → G)
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.ResIHB_m102D b D Δ Γ Ω i F P a u G Rrest t')
    (hspP : F.root.FoldedSpineAlong P) (harl : κ → ¬ F.root.InArlArbContent P)
    (hGA : Env.WrapGoalA_m392B κ D Δ Γ Ω G) (hun : u.LandNode_m62D a)
    {α : Option Lifetime} {τ' : BC.Ty} (ht : t = .mutLoan α τ')
    (hkill : BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt α) Αn N.toBC τ')
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn true N.toBC) : G := by
  by_cases hκ : κ
  · exact Env.resRightForgetB_m102D hs hst hh hG ihT hspP (harl hκ) ht hkill hf
  cases α with
  | none => exact Env.resPeelMutB_m102D hst hh ihT ht hkill
  | some ρ =>
      subst ht
      obtain ⟨hpath, hread, -, hsp, -, hreb, -, htv, -, -, -⟩ := id hst
      have hρ : BC.LftLive (Env.hctx Γ Ω) ρ := by
        have hv := (BC.Ty.ValidLifetimes_mutLoan.mp htv).1
        rw [BC.LftVar.monadLift_eq_ofOpt, BC.LftValidV_ofOpt] at hv
        rcases hv with hv | hv
        · cases hv
        · exact hv
      have hreb' : ∀ w' σ', BC.Ty.LoanReplaceB_m82A b F.fld.toBC R' N.toBC w' σ' →
          BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w' (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ') →
          BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (F.ΑD Δ Γ) σ' F.τk := by
        intro w' σ' hr hw
        refine hreb w' σ' hr ?_
        rw [BC.LftVar.monadLift_eq_ofOpt]
        exact hw
      have hreadAll : Read F.root (F.Q₀ ++ .field F.k :: R) N :=
        F.hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem F.hk) rfl hread)
      obtain ⟨Ω', hat, hFF⟩ := Env.descWrapAtB_m392B hs F hpath hread hρ hkill hf hreb'
      exact hGA hκ Ω' i _ hat hFF (Env.wrapSiteA_of_read_m392B F.hget hreadAll
        (hsp.notWrapA_m392B hun fun _ => hh.not_wrap_m78A))

end ResMode




section ResNodes

variable {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {F : Env.FoldSite_m73D D Ω i}
  {P : PathElems} {a : Lifetime} {u : Value} {G : Prop} {R : PathElems} {R' : BC.PathElems}
  {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}

/-! ### Nodes holding a live reservation deeper (`resHold`) -/

/-- Round m392B: `Env.resFakeB_m102D` with the guard `κ` (see `Env.WrapGoalA_m392B`). -/
theorem Env.resFakeBK_m392B {κ : Prop} (hs : Env.RealState_m68D D Δ Γ Ω) (hG : Env.GoalB_m82A b D Δ Γ Ω → G)
    (hspP : F.root.FoldedSpineAlong P)
    (harl : κ → ¬ F.root.InArlArbContent P)
    (hGA : Env.WrapGoalA_m392B κ D Δ Γ Ω G) (hun : u.LandNode_m62D a) {a₁ : Option Lifetime}
    {w : Value}
    (hst : Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R' (.fakeMutLoan a₁ w) Rrest π t Αn Γw)
    (hh : w.HoldsLiveRes)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t',
      Env.ResIHB_m102D b D Δ Γ Ω i F P a u G Rrest' t')
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.ResIHB_m102D b D Δ Γ Ω i F P a u G Rrest t') : G := by
  have hh0 : (Value.fakeMutLoan a₁ w).HoldsLiveRes := hh
  obtain ⟨-, -, -, hsp, hsub, -, htw, htv, hle, hse, hns⟩ := id hst
  cases hsp with
  | nil => exact (by simp [Value.LandNode_m62D] at hun : False).elim
  | @fakeMutLoan _ _ _ R₁ _ hsp' =>
  have hse₀ : Sees_m61D D Γw (.mutLoan a₁ w.toBC) π (some a) := by
    simpa only [Value.toBC] using hse
  cases hsub with
  | refl he => exact (hst.refl_false he).elim
  | @mutLoan _ _ _ _ α β τ τ' h0 h1 hle' hsub' =>
      simp only [Value.toBC, BC.Ty.mutLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.ofOpt_inj] at h0
      obtain ⟨rfl, rfl⟩ := h0
      subst h1
      have hse' : Sees_m61D D (Γw.killOpt β) w.toBC π (some a) := by
        obtain ⟨Γe, τe, hw, hd⟩ := hse₀
        cases hw with
        | nil => exact absurd ⟨_, _, .nil, hd⟩ hns
        | mutLoanL he hk =>
            cases ofOpt_eq_m61D he
            exact Sees_m61D.mono ⟨Γe, τe, hk, hd⟩ (BC.Ctx.Le.kill_le (hle.lftLe hle'))
      exact ihR R₁ (by simp) τ' (R ++ [.loan]) (R' ++ [.loan]) w π Αn (Γw.killOpt β)
        (hst.child (sN := .mutLoan a₁ w.toBC) rfl (.fakeMutLoan .nil) rfl hsp'
          (by simp only [Value.toBC]) hsub'
          (fun w' s' hr hw => by
            cases hr with
            | mutLoan hr' =>
                rw [hr'.nil_inv_m73D]
                exact .mutLoan rfl rfl hle' hw)
          (BC.Ty.WellFormed.mutLoan_iff.mp htw).1 (BC.Ty.ValidLifetimes_mutLoan.mp htv).2
          (hle.trans (BC.Ctx.Le.kill_self Γw β)) hse'
          (fun ⟨Γe, τe, hw, hd⟩ =>
            hns ⟨Γe, τe, .mutLoanL (BC.LftVar.monadLift_eq_ofOpt β) hw, hd⟩)) hh
  | @mutLoanDeadLeft _ _ _ _ α τ τ' h0 h1 hd hsub' =>
      simp only [Value.toBC, BC.Ty.mutLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.ofOpt_inj] at h0
      obtain ⟨rfl, rfl⟩ := h0
      rw [← h1] at hsub'
      have hse' : Sees_m61D D Γw w.toBC π (some a) := by
        obtain ⟨Γe, τe, hw, hd'⟩ := hse₀
        cases hw with
        | nil => exact absurd ⟨_, _, .nil, hd'⟩ hns
        | mutLoanL he hk =>
            cases ofOpt_eq_m61D he
            rw [BC.LftCtx.kill_eq_of_dead (hle.lftDead hd)] at hk
            exact ⟨Γe, τe, hk, hd'⟩
      exact ihR R₁ (by simp) t (R ++ [.loan]) (R' ++ [.loan]) w π Αn Γw
        (hst.child (sN := .mutLoan a₁ w.toBC) rfl (.fakeMutLoan .nil) rfl hsp'
          (by simp only [Value.toBC]) hsub'
          (fun w' s' hr hw => by
            cases hr with
            | mutLoan hr' =>
                rw [hr'.nil_inv_m73D]
                exact .mutLoanDeadLeft rfl rfl hd hw)
          htw htv hle hse' hns) hh
  | bot h0 h1 hf hc hwb =>
      subst h0
      exact hG (Env.resBotB_m102D hs hst hun hh0 h1 hf hc hwb)
  | mutBorrowDeadRight h1 hd hf hpc hc => exact hG (Env.resMutDRB_m102D hs hst hun hh0 h1 hd hf hpc hc)
  | shrBorrowDeadRight h1 hd hf hc => exact hG (Env.resShrDRB_m102D hs hst hun hh0 h1 hd hf hc)
  | mutLoanRightForget h0 h1 hsub' hf =>
      subst h0
      exact Env.resRightForgetBK_m392B hs hst hh0 hG ihT hspP harl hGA hun h1 hsub' hf
  | mutLoanRight h0 h1 hsub' =>
      subst h0
      exact Env.resPeelMutB_m102D hst hh0 ihT h1 hsub'
  | shrLoanRight h0 h1 hsub' =>
      subst h0
      exact Env.resPeelShrB_m102D hst hh0 ihT h1 hsub'
  | resLoanRight h1 hd hpc hcf hsub' hwp hwc =>
      exact Env.resPeelResLoanB_m102D hst hh0 ihT h1 hd hpc hcf hsub' hwp hwc
  | resBorrowRight h1 hsub' hwf => exact Env.resPeelResBorrowB_m102D hst hh0 ihT h1 hsub' hwf
  | literalValue h0 | symbolicElim h0 | symbolicSubtype h0 | ifThenElse h0 | symbolicLeft h0
  | mutBorrow h0 | shrBorrow h0 | shrLoan h0 | resLoan h0 | resBorrow h0 | resLoanLeft h0
  | resBorrowLeft h0 | shrLoanSubsumed h0 | box h0 | tuple h0 | shrLoanDeadLeft h0 | adt h0
  | cons h0 | consAdt _ h0 | adtStruct _ h0 | adtStructAdt _ h0 | fnPtr h0 | variants h0
  | consVariants h0 | variantsAdt h0 | adtVariants h0 | variantsStruct h0 | variantsCons h0 =>
      simp [Value.toBC] at h0

/-- **A fake mutable loan holding a live reservation** (round m78A): Subtype-MutableLoan and
    -Dead-Left move to the content (the walk context killing the target's lifetime for the
    former); the forgetting rules are rows; the one-sided target rules peel; every other rule has
    another source head. -/
theorem Env.resFakeB_m102D (hs : Env.RealState_m68D D Δ Γ Ω) (hG : Env.GoalB_m82A b D Δ Γ Ω → G)
    (hspP : F.root.FoldedSpineAlong P)
    (harl : ¬ F.root.InArlArbContent P) (hun : u.LandNode_m62D a) {a₁ : Option Lifetime}
    {w : Value}
    (hst : Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R' (.fakeMutLoan a₁ w) Rrest π t Αn Γw)
    (hh : w.HoldsLiveRes)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t',
      Env.ResIHB_m102D b D Δ Γ Ω i F P a u G Rrest' t')
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.ResIHB_m102D b D Δ Γ Ω i F P a u G Rrest t') : G :=
  Env.resFakeBK_m392B hs hG hspP (fun _ => harl) Env.WrapGoalA_m392B.ofTrue hun hst hh ihR ihT

/-- **A visible shared loan passed one-sidedly** in the reservation mode (Dead-Left, Subsumed). -/
theorem Env.resShrDownB_m102D {ℓ : LoanId} {a₁ : Option Lifetime} {w : Value} {R₁ : PathElems}
    (hst : Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R' (.shrLoan true ℓ a₁ w) (.loan :: R₁) π t Αn
      Γw)
    (hh : w.HoldsLiveRes) (hsp' : SpineTo_m62D w R₁ π u)
    (ihR : ∀ Rrest', Rrest'.length < (PathElem.loan :: R₁).length → ∀ t',
      Env.ResIHB_m102D b D Δ Γ Ω i F P a u G Rrest' t')
    (hsubc : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w.toBC t)
    (hre : ∀ w', BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w' t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (.shrLoan a₁ w') t) : G := by
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns⟩ := id hst
  have hse' : Sees_m61D D Γw w.toBC π (some a) := by
    have hse₀ : Sees_m61D D Γw (.shrLoan a₁ w.toBC) π (some a) := by
      simpa only [Value.toBC] using hse
    obtain ⟨Γe, τe, hw, hd⟩ := hse₀
    cases hw with
    | nil => exact absurd ⟨_, _, .nil, hd⟩ hns
    | shrLoanL hk => exact ⟨Γe, τe, hk, hd⟩
  exact ihR R₁ (by simp) t (R ++ [.loan]) (R' ++ [.loan]) w π Αn Γw
    (hst.child (sN := .shrLoan a₁ w.toBC) rfl (.shrLoanVis .nil) rfl hsp'
      (by simp only [Value.toBC]) hsubc
      (fun w' s' hr hw => by
        cases hr with
        | shrLoan hr' =>
            rw [hr'.nil_inv_m73D]
            exact hre w' hw)
      htw htv hle hse' hns) hh

/-- Round m392B: `Env.resShrVisB_m102D` with the guard `κ` (see `Env.WrapGoalA_m392B`). -/
theorem Env.resShrVisBK_m392B {κ : Prop} (hs : Env.RealState_m68D D Δ Γ Ω) (hG : Env.GoalB_m82A b D Δ Γ Ω → G)
    (hspP : F.root.FoldedSpineAlong P)
    (harl : κ → ¬ F.root.InArlArbContent P)
    (hGA : Env.WrapGoalA_m392B κ D Δ Γ Ω G) (hun : u.LandNode_m62D a) {ℓ : LoanId}
    {a₁ : Option Lifetime} {w : Value}
    (hst : Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R' (.shrLoan true ℓ a₁ w) Rrest π t Αn Γw)
    (hh : w.HoldsLiveRes)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t',
      Env.ResIHB_m102D b D Δ Γ Ω i F P a u G Rrest' t')
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.ResIHB_m102D b D Δ Γ Ω i F P a u G Rrest t') : G := by
  have hh0 : (Value.shrLoan true ℓ a₁ w).HoldsLiveRes := hh
  obtain ⟨-, -, -, hsp, hsub, -, htw, htv, hle, hse, hns⟩ := id hst
  cases hsp with
  | nil => exact (by simp [Value.LandNode_m62D] at hun : False).elim
  | @shrLoan _ _ _ _ _ R₁ _ hsp' =>
  cases hsub with
  | refl he => exact (hst.refl_false he).elim
  | @shrLoan _ _ _ _ α β τ τ' h0 h1 hle' hsub' =>
      simp only [Value.toBC, BC.Ty.shrLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.ofOpt_inj] at h0
      obtain ⟨rfl, rfl⟩ := h0
      subst h1
      have hse' : Sees_m61D D Γw w.toBC π (some a) := by
        have hse₀ : Sees_m61D D Γw (.shrLoan a₁ w.toBC) π (some a) := by
          simpa only [Value.toBC] using hse
        obtain ⟨Γe, τe, hw, hd⟩ := hse₀
        cases hw with
        | nil => exact absurd ⟨_, _, .nil, hd⟩ hns
        | shrLoanL hk => exact ⟨Γe, τe, hk, hd⟩
      exact ihR R₁ (by simp) τ' (R ++ [.loan]) (R' ++ [.loan]) w π _ Γw
        (hst.child (sN := .shrLoan a₁ w.toBC) rfl (.shrLoanVis .nil) rfl hsp'
          (by simp only [Value.toBC]) hsub'
          (fun w' s' hr hw => by
            cases hr with
            | shrLoan hr' =>
                rw [hr'.nil_inv_m73D]
                exact .shrLoan rfl rfl hle' hw)
          (BC.Ty.WellFormed.shrLoan_iff.mp htw).1 (BC.Ty.ValidLifetimes_shrLoan.mp htv).2 hle hse'
          (fun ⟨Γe, τe, hw, hd⟩ => hns ⟨Γe, τe, .shrLoanL hw, hd⟩)) hh
  | @shrLoanDeadLeft _ _ _ _ α τ τ' h0 h1 hd hsub' =>
      simp only [Value.toBC, BC.Ty.shrLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.ofOpt_inj] at h0
      obtain ⟨rfl, rfl⟩ := h0
      rw [← h1] at hsub'
      exact Env.resShrDownB_m102D hst hh hsp' ihR hsub' (fun w' hw => .shrLoanDeadLeft rfl rfl hd hw)
  | @shrLoanSubsumed _ _ _ _ α β τ τ' h0 h1 hmem hle' hsub' =>
      simp only [Value.toBC, BC.Ty.shrLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.ofOpt_inj] at h0
      obtain ⟨rfl, rfl⟩ := h0
      rw [← h1] at hsub'
      exact Env.resShrDownB_m102D hst hh hsp' ihR hsub'
        (fun w' hw => .shrLoanSubsumed rfl rfl hmem hle' hw)
  | bot h0 h1 hf hc hwb =>
      subst h0
      exact hG (Env.resBotB_m102D hs hst hun hh0 h1 hf hc hwb)
  | mutBorrowDeadRight h1 hd hf hpc hc => exact hG (Env.resMutDRB_m102D hs hst hun hh0 h1 hd hf hpc hc)
  | shrBorrowDeadRight h1 hd hf hc => exact hG (Env.resShrDRB_m102D hs hst hun hh0 h1 hd hf hc)
  | mutLoanRightForget h0 h1 hsub' hf =>
      subst h0
      exact Env.resRightForgetBK_m392B hs hst hh0 hG ihT hspP harl hGA hun h1 hsub' hf
  | mutLoanRight h0 h1 hsub' =>
      subst h0
      exact Env.resPeelMutB_m102D hst hh0 ihT h1 hsub'
  | shrLoanRight h0 h1 hsub' =>
      subst h0
      exact Env.resPeelShrB_m102D hst hh0 ihT h1 hsub'
  | resLoanRight h1 hd hpc hcf hsub' hwp hwc =>
      exact Env.resPeelResLoanB_m102D hst hh0 ihT h1 hd hpc hcf hsub' hwp hwc
  | resBorrowRight h1 hsub' hwf => exact Env.resPeelResBorrowB_m102D hst hh0 ihT h1 hsub' hwf
  | literalValue h0 | symbolicElim h0 | symbolicSubtype h0 | ifThenElse h0 | symbolicLeft h0
  | mutBorrow h0 | shrBorrow h0 | mutLoan h0 | resLoan h0 | resBorrow h0 | resLoanLeft h0
  | resBorrowLeft h0 | box h0 | tuple h0 | mutLoanDeadLeft h0 | adt h0
  | cons h0 | consAdt _ h0 | adtStruct _ h0 | adtStructAdt _ h0 | fnPtr h0 | variants h0
  | consVariants h0 | variantsAdt h0 | adtVariants h0 | variantsStruct h0 | variantsCons h0 =>
      simp [Value.toBC] at h0

/-- **A visible shared loan holding a live reservation** (round m78A). -/
theorem Env.resShrVisB_m102D (hs : Env.RealState_m68D D Δ Γ Ω) (hG : Env.GoalB_m82A b D Δ Γ Ω → G)
    (hspP : F.root.FoldedSpineAlong P)
    (harl : ¬ F.root.InArlArbContent P) (hun : u.LandNode_m62D a) {ℓ : LoanId}
    {a₁ : Option Lifetime} {w : Value}
    (hst : Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R' (.shrLoan true ℓ a₁ w) Rrest π t Αn Γw)
    (hh : w.HoldsLiveRes)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t',
      Env.ResIHB_m102D b D Δ Γ Ω i F P a u G Rrest' t')
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.ResIHB_m102D b D Δ Γ Ω i F P a u G Rrest t') : G :=
  Env.resShrVisBK_m392B hs hG hspP (fun _ => harl) Env.WrapGoalA_m392B.ofTrue hun hst hh ihR ihT

/-- **A hidden shared loan holding a live reservation** (transparent: its view is its content's). -/
theorem Env.resShrHidB_m102D (hun : u.LandNode_m62D a) {ℓ : LoanId} {a₁ : Option Lifetime}
    {w : Value}
    (hst : Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R' (.shrLoan false ℓ a₁ w) Rrest π t Αn Γw)
    (hh : w.HoldsLiveRes)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t',
      Env.ResIHB_m102D b D Δ Γ Ω i F P a u G Rrest' t') : G := by
  obtain ⟨-, -, -, hsp, hsub, -, htw, htv, hle, hse, hns⟩ := id hst
  cases hsp with
  | nil => exact (by simp [Value.LandNode_m62D] at hun : False).elim
  | @shrLoan _ _ _ _ _ R₁ _ hsp' =>
      exact ihR R₁ (by simp) t (R ++ [.loan]) (R' ++ []) w π Αn Γw
        (hst.child (sN := w.toBC) rfl (.shrLoanHid .nil) rfl hsp' (by simp only [Value.toBC])
          (by simpa only [Value.toBC] using hsub)
          (fun w' s' hr hw => by
            rw [hr.nil_inv_m73D]
            exact hw)
          htw htv hle (by simpa only [Value.toBC] using hse) hns) hh

/-- Round m392B: `Env.resIteB_m102D` with the guard `κ` (see `Env.WrapGoalA_m392B`). -/
theorem Env.resIteBK_m392B {κ : Prop} (hs : Env.RealState_m68D D Δ Γ Ω) (hG : Env.GoalB_m82A b D Δ Γ Ω → G)
    (hspP : F.root.FoldedSpineAlong P)
    (harl : κ → ¬ F.root.InArlArbContent P)
    (hGA : Env.WrapGoalA_m392B κ D Δ Γ Ω G) (hun : u.LandNode_m62D a) {s : SymbolicId} {bb : Bool}
    {w : Value} {τ₀ τ : BC.Ty}
    (hst : Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R' (.ifThenElse s bb w τ₀ τ) Rrest π t Αn Γw)
    (hh : w.HoldsLiveRes)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t',
      Env.ResIHB_m102D b D Δ Γ Ω i F P a u G Rrest' t')
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.ResIHB_m102D b D Δ Γ Ω i F P a u G Rrest t') : G := by
  have hh0 : (Value.ifThenElse s bb w τ₀ τ).HoldsLiveRes := hh
  obtain ⟨-, -, -, hsp, hsub, -, htw, htv, hle, hse, hns⟩ := id hst
  cases hsp with
  | nil => exact (by simp [Value.LandNode_m62D] at hun : False).elim
  | @ite _ _ _ _ _ _ R₁ π₁ hsp' =>
  cases hsub with
  | refl he => exact (hst.refl_false he).elim
  | @ifThenElse _ _ _ _ σ₀ σ₁ τ'₀ τ'₁ s' h0 h1 h₀ h₁ =>
      subst h1
      cases bb with
      | true =>
          simp only [Value.toBC, ↓reduceIte, BC.Ty.ifThenElse.injEq] at h0
          obtain ⟨rfl, rfl, rfl⟩ := h0
          have hse' : Sees_m61D D Γw w.toBC π₁ (some a) := by
            have hse₀ : Sees_m61D D Γw (.ifThenElse s w.toBC τ) (.branch true :: π₁)
                (some a) := by
              simpa only [Value.toBC, ↓reduceIte] using hse
            obtain ⟨Γe, τe, hw, hd⟩ := hse₀
            cases hw with
            | ite hk => exact ⟨Γe, τe, by simpa using hk, hd⟩
          exact ihR R₁ (by simp) τ'₀ (R ++ [.ifThenElse]) (R' ++ [.field 0]) w π₁ Αn Γw
            (hst.child (sN := .ifThenElse s w.toBC τ) rfl (.iteT .nil) rfl hsp'
              (by simp only [Value.toBC, ↓reduceIte]) h₀
              (fun w' s'' hr hw => by
                cases hr with
                | ite0 hr' =>
                    rw [hr'.nil_inv_m73D]
                    exact .ifThenElse rfl rfl hw h₁)
              (BC.Ty.WellFormed.ifThenElse_iff.mp htw).2.1
              (BC.Ty.ValidLifetimes_ifThenElse.mp htv).1 hle hse'
              (fun ⟨Γe, τe, hw, hd⟩ => hns ⟨Γe, τe, .ite (by simpa using hw), hd⟩)) hh
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Ty.ifThenElse.injEq] at h0
          obtain ⟨rfl, rfl, rfl⟩ := h0
          have hse' : Sees_m61D D Γw w.toBC π₁ (some a) := by
            have hse₀ : Sees_m61D D Γw (.ifThenElse s τ w.toBC) (.branch false :: π₁)
                (some a) := by
              simpa only [Value.toBC, Bool.false_eq_true, ↓reduceIte] using hse
            obtain ⟨Γe, τe, hw, hd⟩ := hse₀
            cases hw with
            | ite hk => exact ⟨Γe, τe, by simpa using hk, hd⟩
          exact ihR R₁ (by simp) τ'₁ (R ++ [.ifThenElse]) (R' ++ [.field 1]) w π₁ Αn Γw
            (hst.child (sN := .ifThenElse s τ w.toBC) rfl (.iteF .nil) rfl hsp'
              (by simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]) h₁
              (fun w' s'' hr hw => by
                cases hr with
                | ite1 hr' =>
                    rw [hr'.nil_inv_m73D]
                    exact .ifThenElse rfl rfl h₀ hw)
              (BC.Ty.WellFormed.ifThenElse_iff.mp htw).2.2
              (BC.Ty.ValidLifetimes_ifThenElse.mp htv).2 hle hse'
              (fun ⟨Γe, τe, hw, hd⟩ => hns ⟨Γe, τe, .ite (by simpa using hw), hd⟩)) hh
  | bot h0 h1 hf hc hwb =>
      subst h0
      exact hG (Env.resBotB_m102D hs hst hun hh0 h1 hf hc hwb)
  | mutBorrowDeadRight h1 hd hf hpc hc => exact hG (Env.resMutDRB_m102D hs hst hun hh0 h1 hd hf hpc hc)
  | shrBorrowDeadRight h1 hd hf hc => exact hG (Env.resShrDRB_m102D hs hst hun hh0 h1 hd hf hc)
  | mutLoanRightForget h0 h1 hsub' hf =>
      subst h0
      exact Env.resRightForgetBK_m392B hs hst hh0 hG ihT hspP harl hGA hun h1 hsub' hf
  | mutLoanRight h0 h1 hsub' =>
      subst h0
      exact Env.resPeelMutB_m102D hst hh0 ihT h1 hsub'
  | shrLoanRight h0 h1 hsub' =>
      subst h0
      exact Env.resPeelShrB_m102D hst hh0 ihT h1 hsub'
  | resLoanRight h1 hd hpc hcf hsub' hwp hwc =>
      exact Env.resPeelResLoanB_m102D hst hh0 ihT h1 hd hpc hcf hsub' hwp hwc
  | resBorrowRight h1 hsub' hwf => exact Env.resPeelResBorrowB_m102D hst hh0 ihT h1 hsub' hwf
  | literalValue h0 | symbolicElim h0 | symbolicSubtype h0 | symbolicLeft h0
  | mutBorrow h0 | shrBorrow h0 | mutLoan h0 | shrLoan h0 | resLoan h0 | resBorrow h0
  | resLoanLeft h0 | resBorrowLeft h0 | shrLoanSubsumed h0 | box h0 | tuple h0
  | mutLoanDeadLeft h0 | shrLoanDeadLeft h0 | adt h0
  | cons h0 | consAdt _ h0 | adtStruct _ h0 | adtStructAdt _ h0 | fnPtr h0 | variants h0
  | consVariants h0 | variantsAdt h0 | adtVariants h0 | variantsStruct h0 | variantsCons h0 =>
      simp [Value.toBC, ite_eq_iff] at h0

/-- **A conditional holding a live reservation** (round m78A): Subtype-IfThenElse moves to the
    branch the value holds. -/
theorem Env.resIteB_m102D (hs : Env.RealState_m68D D Δ Γ Ω) (hG : Env.GoalB_m82A b D Δ Γ Ω → G)
    (hspP : F.root.FoldedSpineAlong P)
    (harl : ¬ F.root.InArlArbContent P) (hun : u.LandNode_m62D a) {s : SymbolicId} {bb : Bool}
    {w : Value} {τ₀ τ : BC.Ty}
    (hst : Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R' (.ifThenElse s bb w τ₀ τ) Rrest π t Αn Γw)
    (hh : w.HoldsLiveRes)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t',
      Env.ResIHB_m102D b D Δ Γ Ω i F P a u G Rrest' t')
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.ResIHB_m102D b D Δ Γ Ω i F P a u G Rrest t') : G :=
  Env.resIteBK_m392B hs hG hspP (fun _ => harl) Env.WrapGoalA_m392B.ofTrue hun hst hh ihR ihT

/-! ### The live reservation itself (`resNode`) -/

/-- Round m392B: `Env.resLiveB_m102D` with the guard `κ` (see `Env.WrapGoalA_m392B`). -/
theorem Env.resLiveBK_m392B {κ : Prop} {B : Nat} (hs : Env.RealState_m68D D Δ Γ Ω)
    (hG : Env.GoalB_m82A b D Δ Γ Ω → G) (hopen : Env.ResOpenB_m102D b D Δ Γ Ω i F P a u B G)
    (hspP : F.root.FoldedSpineAlong P) (harl : κ → ¬ F.root.InArlArbContent P)
    (hGA : Env.WrapGoalA_m392B κ D Δ Γ Ω G)
    (hun : u.LandNode_m62D a) {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_l : List BC.Ty} {v_c : Value} {vis : Bool}
    (hst : Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R'
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) Rrest π t Αn Γw)
    (hB : Rrest.length ≤ B)
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.ResIHB_m102D b D Δ Γ Ω i F P a u G Rrest t') : G := by
  have hh0 : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).HoldsLiveRes := trivial
  have hsub := hst.2.2.2.2.1
  cases hsub with
  | refl he => exact (hst.refl_false he).elim
  | @resLoan _ _ _ _ α₁ α' β₁ β' τ_p₁ τ'_p τ_c₁ τ'_c τ_f₁ τ'_f h0 h1 hge hle' hp hc hf hwp =>
      simp only [Value.toBC, BC.Ty.resLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.ofOpt_inj] at h0
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h0
      have hsp := hst.2.2.2.1
      cases hsp with
      | nil => exact (Env.resCongSelfB_m102D hs hst hun h1 hle').elim
      | @resLoan _ _ _ _ _ _ _ _ _ _ _ R₁ π₁ hsp' =>
          exact hopen.congIn R R' R₁ π₁ t Αn Γw ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l α' β' τ'_p τ'_c
            τ'_f hst (by simp only [List.length_cons] at hB; omega) hsp' h1 hge hle' hp hc hf hwp
  | @resLoanLeft _ _ _ _ α₁ β₁ τ_p₁ τ_c₁ τ_f₁ e h0 hpc hcf hrel hce hfg hcont hwp =>
      simp only [Value.toBC, BC.Ty.resLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.ofOpt_inj] at h0
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h0
      by_cases hfil : BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn = ∅
      · have hVwf := hst.viewWf hs
        simp only [Value.toBC] at hVwf
        obtain ⟨Α, hwfN⟩ := hst.nodeWf hs
        simp only [Value.WellFormed] at hwfN
        obtain ⟨-, -, -, -, -, -, -, -, hvis, -⟩ := hwfN
        exact hG (Env.resRowDResB_m102D hs F hst (Env.resLeftReady_of_chain_m74D hs.1.declsWf hVwf
          hvis (.left hrel hce hfg hcont hfil)))
      · exact hopen.act R R' Rrest π t Αn Γw ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l e hst hrel hce hfg
          hcont hfil
  | bot h0 h1 hf hc hwb =>
      subst h0
      exact hG (Env.resBotB_m102D hs hst hun hh0 h1 hf hc hwb)
  | mutBorrowDeadRight h1 hd hf hpc hc => exact hG (Env.resMutDRB_m102D hs hst hun hh0 h1 hd hf hpc hc)
  | shrBorrowDeadRight h1 hd hf hc => exact hG (Env.resShrDRB_m102D hs hst hun hh0 h1 hd hf hc)
  | mutLoanRightForget h0 h1 hsub' hf =>
      subst h0
      exact Env.resRightForgetBK_m392B hs hst hh0 hG ihT hspP harl hGA hun h1 hsub' hf
  | mutLoanRight h0 h1 hsub' =>
      subst h0
      exact Env.resPeelMutB_m102D hst hh0 ihT h1 hsub'
  | shrLoanRight h0 h1 hsub' =>
      subst h0
      exact Env.resPeelShrB_m102D hst hh0 ihT h1 hsub'
  | resLoanRight h1 hd hpc hcf hsub' hwp hwc =>
      exact Env.resPeelResLoanB_m102D hst hh0 ihT h1 hd hpc hcf hsub' hwp hwc
  | resBorrowRight h1 hsub' hwf => exact Env.resPeelResBorrowB_m102D hst hh0 ihT h1 hsub' hwf
  | literalValue h0 | symbolicElim h0 | symbolicSubtype h0 | ifThenElse h0 | symbolicLeft h0
  | mutBorrow h0 | shrBorrow h0 | mutLoan h0 | shrLoan h0 | resBorrow h0
  | resBorrowLeft h0 | shrLoanSubsumed h0 | box h0 | tuple h0 | mutLoanDeadLeft h0
  | shrLoanDeadLeft h0 | adt h0
  | cons h0 | consAdt _ h0 | adtStruct _ h0 | adtStructAdt _ h0 | fnPtr h0 | variants h0
  | consVariants h0 | variantsAdt h0 | adtVariants h0 | variantsStruct h0 | variantsCons h0 =>
      simp [Value.toBC] at h0

/-- **A live reservation in the reservation mode** (round m78A): Subtype-Refl is impossible; the
    forgetting rules (Subtype-Bot, Dead-Right: case (iii)) are D-RES; the one-sided target rules
    peel (RightForget at a live lifetime is the EC wrap: case (iv)); Activate at an empty filtered
    index is D-RES (`Env.resLeftReady_of_chain_m74D`); Activate at a non-empty filtered index
    (case (i)) and the congruence (case (ii)) are the open fields of `Env.ResOpenB_m102D`
    (round m102D: the congruence only below the bound `B`). -/
theorem Env.resLiveB_m102D {B : Nat} (hs : Env.RealState_m68D D Δ Γ Ω)
    (hG : Env.GoalB_m82A b D Δ Γ Ω → G) (hopen : Env.ResOpenB_m102D b D Δ Γ Ω i F P a u B G)
    (hspP : F.root.FoldedSpineAlong P) (harl : ¬ F.root.InArlArbContent P)
    (hun : u.LandNode_m62D a) {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_l : List BC.Ty} {v_c : Value} {vis : Bool}
    (hst : Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R'
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) Rrest π t Αn Γw)
    (hB : Rrest.length ≤ B)
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.ResIHB_m102D b D Δ Γ Ω i F P a u G Rrest t') : G :=
  Env.resLiveBK_m392B hs hG hopen hspP (fun _ => harl) Env.WrapGoalA_m392B.ofTrue hun hst hB ihT

end ResNodes


/-! ## The descent of the reservation mode of kind `b` -/

/-- Round m392B: `Env.resDescendB_m102D` with the guard `κ` (see `Env.WrapGoalA_m392B`). -/
theorem Env.resDescendBK_m392B {κ : Prop} {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} {G : Prop} (hG : Env.GoalB_m82A b D Δ Γ Ω → G)
    {B : Nat} (hopen : Env.ResOpenB_m102D b D Δ Γ Ω i F P a u B G)
    (hspP : F.root.FoldedSpineAlong P) (harl : κ → ¬ F.root.InArlArbContent P)
    (hGA : Env.WrapGoalA_m392B κ D Δ Γ Ω G)
    (hun : u.LandNode_m62D a) :
    ∀ (m : Nat) (Rrest : PathElems), Rrest.length = m → m ≤ B → ∀ (sz : Nat) (t : BC.Ty),
      sizeOf t = sz → Env.ResIHB_m102D b D Δ Γ Ω i F P a u G Rrest t := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro Rrest hm hmB sz
  induction sz using Nat.strong_induction_on with
  | _ sz ihsz =>
  intro t hsz R R' N π Αn Γw hst hh
  have ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t',
      Env.ResIHB_m102D b D Δ Γ Ω i F P a u G Rrest' t' :=
    fun Rrest' hlt t' => ihm Rrest'.length (hm ▸ hlt) Rrest' rfl (by omega) (sizeOf t') t' rfl
  have ihT : ∀ t', sizeOf t' < sizeOf t → Env.ResIHB_m102D b D Δ Γ Ω i F P a u G Rrest t' :=
    fun t' hlt => ihsz (sizeOf t') (hsz ▸ hlt) t' rfl
  cases N with
  | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l =>
      cases res with
      | true => exact Env.resLiveBK_m392B hs hG hopen hspP harl hGA hun hst (hm ▸ hmB) ihT
      | false => exact (by simp [Value.HoldsLiveRes] at hh : False).elim
  | fakeMutLoan a₁ w =>
      exact Env.resFakeBK_m392B hs hG hspP harl hGA hun hst (by simpa [Value.HoldsLiveRes] using hh) ihR ihT
  | shrLoan vis ℓ a₁ w =>
      cases vis with
      | true =>
          exact Env.resShrVisBK_m392B hs hG hspP harl hGA hun hst (by simpa [Value.HoldsLiveRes] using hh) ihR
            ihT
      | false =>
          exact Env.resShrHidB_m102D hun hst (by simpa [Value.HoldsLiveRes] using hh) ihR
  | ifThenElse s bb w τ₀ τ =>
      exact Env.resIteBK_m392B hs hG hspP harl hGA hun hst (by simpa [Value.HoldsLiveRes] using hh) ihR ihT
  | _ => exact (by simp [Value.HoldsLiveRes] at hh : False).elim

/-- **The reservation-mode descent of kind `b`** (round m78A's `Env.resDescend_m78A` at either
    kind and without `¬ LandedAt`): by strong induction on the rest of the path, then on the size
    of the target, every state of kind `b` at a node holding a live reservation reaches the goal
    `G`, given the open cases `congIn` and `act` (`Env.ResOpenB_m102D`). -/
theorem Env.resDescendB_m102D {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} {G : Prop} (hG : Env.GoalB_m82A b D Δ Γ Ω → G)
    {B : Nat} (hopen : Env.ResOpenB_m102D b D Δ Γ Ω i F P a u B G)
    (hspP : F.root.FoldedSpineAlong P) (harl : ¬ F.root.InArlArbContent P)
    (hun : u.LandNode_m62D a) :
    ∀ (m : Nat) (Rrest : PathElems), Rrest.length = m → m ≤ B → ∀ (sz : Nat) (t : BC.Ty),
      sizeOf t = sz → Env.ResIHB_m102D b D Δ Γ Ω i F P a u G Rrest t :=
  Env.resDescendBK_m392B hs F hG hopen hspP (fun _ => harl) Env.WrapGoalA_m392B.ofTrue hun

end BorrowCheck.LLBCA

end
