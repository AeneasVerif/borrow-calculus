module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesRoundTrip

@[expose] public section

/-! # The reservation mode of the descent (round m78A, plan rounds R1/R2 of m75D)

`reports/bc3-wA-m78.md`. Round m74D left two open fields about live reservations in
`Env.DropOpenR_m74D`: `resHold` (a fake loan, shared loan or conditional holding a live
reservation deeper on the subject's path) and `resNode` (a live reservation without the D-RES
data). Round m75D argued both (`reports/bc3-wD-m75.md`, cp. 2): the descent's `⊥` closure cannot
be carried across a node holding a live reservation (the landing walk reads a reserved-loan type
at its current component there), but it is not needed: between such a node and the reservation
there are only fake loans, shared loans and conditionals, and the rules that read the closure
(Subtype-Bot, the Dead-Right rules) carry forgettability at `inside = false`, which descends to
the reservation, where it makes both lifetimes dead (`Value.liveRes_forget_dead_m75D`), so that
the de-reservation D-RES is a row.

This file is the **reservation mode** of the descent: the state `Env.ResState_m78A` is
`Env.DescState_m73D` without the `⊥` closure; at a node holding a live reservation each rule of
the relation gives a row, a contradiction, a peel of the target or a child state, except
* (i) Subtype-ReservedLoan-Activate at the reservation with a **non-empty** filtered index, and
* (ii) Subtype-ReservedLoan congruence at the reservation (the drop is inside the content),
which are the fields of `Env.ResOpen_m78A` (round R2). The goal of the descent is a parameter
`G` with `Env.RowAt_m73D → G`, so the same descent gives the m74 fields (`G` a row) and the
composite form needed by (i) (`G` "neutral rewrites, then a row", `Env.RowAtC_m78A`). -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## Generic facts -/

/-- The filter of an index below a dead lifetime is empty. -/
theorem filterLe_eq_empty_of_dead_m78A {Γ : BC.LftCtx} {α : Option Lifetime} {Α : BC.LftSet}
    (hd : BC.LftDead Γ α) : BC.LftSet.filterLe Γ α Α = ∅ := by
  cases α with
  | none => rfl
  | some a =>
      rw [Finset.eq_empty_iff_forall_notMem]
      intro γ hγ
      have hdγ : BC.LftDead Γ γ := hd.leDead (BC.LftSet.le_of_mem_filterLe hγ)
      simp only [BC.LftSet.filterLe, Finset.mem_image, Finset.mem_filter] at hγ
      obtain ⟨g, ⟨hg, -⟩, rfl⟩ := hγ
      cases hdγ with
      | dead he hl =>
          cases he
          exact hl hg
      | emptyDead he => cases he

/-- A node holding a live reservation is no wrapper. -/
theorem Value.HoldsLiveRes.not_wrap_m78A {v : Value} (h : v.HoldsLiveRes) : ¬ v.IsWrap_m72D := by
  cases v with
  | virtualMutLoan => exact fun _ => by simp [Value.HoldsLiveRes] at h
  | activatedResLoan => exact fun _ => by simp [Value.HoldsLiveRes] at h
  | _ => exact fun hw => by simp [Value.IsWrap_m72D] at hw

/-- A node holding a live reservation that is a landing node is a live reservation. -/
theorem Value.HoldsLiveRes.landNode_m78A {v : Value} {a : Lifetime} (h : v.HoldsLiveRes)
    (hn : v.LandNode_m62D a) : v.IsLiveRes := by
  cases v with
  | resLoan res =>
      cases res with
      | true => trivial
      | false => simp [Value.HoldsLiveRes] at h
  | _ => simp [Value.HoldsLiveRes, Value.LandNode_m62D] at h hn

/-! ## The state of the reservation mode -/

/-- Proof-only (round m78A): **the state of the reservation mode** — `Env.DescState_m73D` without
    the `⊥` closure (its last conjunct). -/
def Env.ResState_m78A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat)
    (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value) (R : PathElems)
    (R' : BC.PathElems) (N : Value) (Rrest : PathElems) (π : List HStep_m61D) (t : BC.Ty)
    (Αn : BC.LftSet) (Γw : BC.LftCtx) : Prop :=
  F.fld.SLPathFP R R' ∧ Read F.fld R N ∧ P = F.Q₀ ++ .field F.k :: (R ++ Rrest) ∧
  SpineTo_m62D N Rrest π u ∧
  BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn N.toBC t ∧
  (∀ w σ', BC.Ty.LoanReplaceFP F.fld.toBC R' N.toBC w σ' →
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w t →
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (F.ΑD Δ Γ) σ' F.τk) ∧
  t.WellFormed D Δ.toBC ∧ t.ValidLifetimes (Env.hctx Γ Ω) ∧
  BC.Ctx.Le (Env.hctx Γ Ω) Γw ∧ Sees_m61D D Γw N.toBC π (some a) ∧
  ¬ Sees_m61D D Γw t π (some a)

/-- A descent state is a reservation-mode state. -/
theorem Env.DescState_m73D.toRes_m78A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {F : Env.FoldSite_m73D D Ω i} {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems}
    {R' : BC.PathElems} {N : Value} {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty}
    {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (h : Env.DescState_m73D D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw) :
    Env.ResState_m78A D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

namespace Env.ResState_m78A

variable {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
  {F : Env.FoldSite_m73D D Ω i} {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems}
  {R' : BC.PathElems} {N : Value} {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty}
  {Αn : BC.LftSet} {Γw : BC.LftCtx}

/-- **The state moves to a child** (as `Env.DescState_m73D.child`, without the `⊥` step). -/
theorem child (hst : Env.ResState_m78A D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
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
    Env.ResState_m78A D Δ Γ Ω i F P a u (R ++ [e]) (R' ++ S') N' Rrest' π' tc Αc Γw' := by
  obtain ⟨hpath, hread, hP, -, -, hreb, -⟩ := hst
  subst hN
  subst hRr
  exact ⟨hpath.append_m73D hread hpe, hread.append (Read.cons_iff.mpr ⟨N', hc, .base rfl rfl⟩),
    by rw [hP]; simp, hsp', hsub', reb_child_m73D (hpath.read_toBC hread) hreb hstep, htw, htv,
    hle, hse, hns⟩

/-- **The state peels the target** at the same node (as `Env.DescState_m73D.peel`, without the
    `⊥` step). -/
theorem peel (hst : Env.ResState_m78A D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    {t' : BC.Ty} {Αn' : BC.LftSet} {Γw' : BC.LftCtx}
    (hsub' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn' N.toBC t')
    (hw : ∀ w, BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn' w t' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w t)
    (htw : t'.WellFormed D Δ.toBC) (htv : t'.ValidLifetimes (Env.hctx Γ Ω))
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) Γw') (hse : Sees_m61D D Γw' N.toBC π (some a))
    (hns : ¬ Sees_m61D D Γw' t' π (some a)) :
    Env.ResState_m78A D Δ Γ Ω i F P a u R R' N Rrest π t' Αn' Γw' := by
  obtain ⟨hpath, hread, hP, hsp, -, hreb, -⟩ := hst
  exact ⟨hpath, hread, hP, hsp, hsub', fun w σ' hr h => hreb w σ' hr (hw w h), htw, htv, hle,
    hse, hns⟩

/-- **Subtype-Refl is impossible** (the target would reflect the subject). -/
theorem refl_false (hst : Env.ResState_m78A D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (he : N.toBC = t) : False := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hse, hns⟩ := hst
  exact hns (he ▸ hse)

/-- The node's value is well formed (at its index) and valid. -/
theorem nodeWf (hs : Env.RealState_m68D D Δ Γ Ω)
    (hst : Env.ResState_m78A D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw) :
    N.WellFormed D Δ (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ F.root F.Q₀) F.fld R) ∧
      N.AllValidLifetimes (Env.hctx Γ Ω) :=
  Env.nestedNode_wf_m75D hs F.hget F.hQ F.hrK F.hk hst.1 hst.2.1

/-- The node's view is well formed. -/
theorem viewWf (hs : Env.RealState_m68D D Δ Γ Ω)
    (hst : Env.ResState_m78A D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw) :
    N.toBC.WellFormed D Δ.toBC :=
  (hst.1.read_toBC hst.2.1).wellFormed (Env.field_toBC_wf_m69D hs.1 F.hget F.hQ F.hrK F.hk)

end Env.ResState_m78A

/-! ## Rows from a reservation-mode state -/

/-- **D-RES from a reservation-mode state** (as `Env.descRowDRes_m74D`). -/
theorem Env.resRowDRes_m78A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.ResState_m78A D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (hr : Env.ResLeftReady_m74D D Δ Γ Ω N t Αn) : Env.RowAt_m73D D Δ Γ Ω := by
  obtain ⟨hpath, hread, -, -, -, hreb, -⟩ := hst
  obtain ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, e, rfl, hsC, hwm, hcl, hf, hX⟩ := hr
  obtain ⟨out, hstep, hw⟩ := Env.FoldResFlipStep.of_activationRebuildW_m493B hs.1 hs.2.1 F.hcur
    F.hget F.hQ F.hrK F.hk hpath.loanSpine hread hsC hwm hcl hf (fun T_d' hT' hk'' f' hwP => by
      cases F.hT.unique hT'
      exact (F.upTF_m490B (hreb _ _ (hpath.write_toBC hread hwP) hX)).toSubtype)
  exact ⟨i, F.hcur, .inl (.inr (.inr (.inr (.inl ⟨_, hstep, hstep.realLt_m70D, fun hff =>
    F.stepFF_m493B (b := false) hpath hread hw rfl (fun hN => by simpa only [Value.FFAR] using hN)
      (fun σ' hrep => (hreb _ σ' hrep hX).toSubtype) hff⟩))))⟩

/-! ## The forgetting rules: Subtype-Bot and the Dead-Right rules below a live reservation -/

/-- Proof-only (round m78A): **the forgetting mode** at the node `V` of the field of the fold site
    `F` (loan path `R`, BC path `R'`): `V` holds a live reservation, its view is forgettable at
    `inside = false` (index `Α'`), and the field typing is rebuilt for every replacement of `V`'s
    view that is forgettable at `false`, well formed and of the same shape (the twin of
    `Env.DRMode_m74D`, which excludes live reservations). -/
def Env.FgMode_m78A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat)
    (F : Env.FoldSite_m73D D Ω i) (V : Value) (R : PathElems) (R' : BC.PathElems)
    (Α' : BC.LftSet) : Prop :=
  F.fld.SLPathFP R R' ∧ Read F.fld R V ∧ V.HoldsLiveRes ∧
  BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false V.toBC ∧
  ∀ T σ', BC.Ty.LoanReplaceFP F.fld.toBC R' V.toBC T σ' →
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false T → T.WellFormed D Δ.toBC →
    T.shape = V.toBC.shape →
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (F.ΑD Δ Γ) σ' F.τk

namespace Env.FgMode_m78A

variable {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {F : Env.FoldSite_m73D D Ω i}
  {V : Value} {R : PathElems} {R' : BC.PathElems} {Α' : BC.LftSet}

/-- The node's view is well formed. -/
theorem wf (hs : Env.RealState_m68D D Δ Γ Ω) (h : Env.FgMode_m78A D Δ Γ Ω i F V R R' Α') :
    V.toBC.WellFormed D Δ.toBC :=
  (h.1.read_toBC h.2.1).wellFormed (Env.field_toBC_wf_m69D hs.1 F.hget F.hQ F.hrK F.hk)

/-- **The forgetting mode moves to a child** holding the live reservation (as
    `Env.DRMode_m74D.child`). -/
theorem child (h : Env.FgMode_m78A D Δ Γ Ω i F V R R' Α') {e : PathElem}
    {S' : BC.PathElems} {V' : Value} {sV : BC.Ty} {Α'' : BC.LftSet}
    (hc : V.childAt e = some V') (hpe : V.SLPathFP [e] S') (hh : V'.HoldsLiveRes)
    (hN : V.toBC = sV) (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' false V'.toBC)
    (hstep : ∀ T s', BC.Ty.LoanReplaceFP sV S' V'.toBC T s' →
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' false T → T.WellFormed D Δ.toBC →
      T.shape = V'.toBC.shape →
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false s' ∧ s'.WellFormed D Δ.toBC ∧
        s'.shape = sV.shape) :
    Env.FgMode_m78A D Δ Γ Ω i F V' (R ++ [e]) (R' ++ S') Α'' := by
  obtain ⟨hpath, hread, -, -, hreb⟩ := h
  subst hN
  refine ⟨hpath.append_m73D hread hpe, hread.append (Read.cons_iff.mpr ⟨V', hc, .base rfl rfl⟩),
    hh, hf, fun T σ' hr hT hTw hTs => ?_⟩
  obtain ⟨s₁, hr₁, hr₂⟩ := BC.Ty.LoanReplaceFP.split_m69D (hpath.read_toBC hread) hr
  obtain ⟨h₁, h₂, h₃⟩ := hstep T s₁ hr₁ hT hTw hTs
  exact hreb s₁ σ' hr₂ h₁ h₂ h₃

end Env.FgMode_m78A

/-- **The leaf of the forgetting mode: D-RES at the live reservation** (round m78A, case (iii) of
    m75D cp. 2). The reservation's view is forgettable at `false`, so both its lifetimes are dead
    and the activation guard holds at `∅` with `e := toBC v_c`
    (`Value.liveRes_forget_dead_m75D`); the deactivated view (`mut_loan β F` with `β` dead, or
    `F`) is forgettable at `false`, well formed and of the same shape, so the field re-checks
    through the mode's rebuild. -/
theorem Env.fgModeLeaf_m78A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {R : PathElems}
    {R' : BC.PathElems} {Α' : BC.LftSet} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_l : List BC.Ty} {v_c : Value} {vis : Bool}
    (h : Env.FgMode_m78A D Δ Γ Ω i F (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) R R' Α') :
    Env.RowAt_m73D D Δ Γ Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  obtain ⟨hpath, hread, -, hf, hreb⟩ := h
  obtain ⟨hwfN, -⟩ := Env.nestedNode_wf_m75D hs F.hget F.hQ F.hrK F.hk hpath hread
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
  obtain ⟨out, hstep, hw⟩ := Env.FoldResFlipStep.of_activationRebuildW_m493B hs.1 hs.2.1 F.hcur
    F.hget F.hQ F.hrK F.hk hpath.loanSpine hread ((BC.SubtypeTF.refl rfl).toSubtype) hM0.toL
    hM0.closed hfg (fun T_d' hT' hk'' f' hwP => by
      cases F.hT.unique hT'
      exact (F.upTF_m490B (hreb _ _ (hpath.write_toBC hread hwP) hnf hnw
        (by simpa only [Value.toBC] using hns))).toSubtype)
  exact ⟨i, F.hcur, .inl (.inr (.inr (.inr (.inl ⟨_, hstep, hstep.realLt_m70D, fun hff =>
    F.stepFF_m493B (b := false) hpath hread hw rfl (fun hN => by simpa only [Value.FFAR] using hN)
      (fun σ' hrep => (hreb _ σ' hrep hnf hnw (by simpa only [Value.toBC] using hns)).toSubtype)
      hff⟩))))⟩

/-- A live reservation is a reserved loan of flag `true`. -/
theorem Value.IsLiveRes.eq_m78A {v : Value} (h : v.IsLiveRes) :
    ∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty) (v_c : Value)
      (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty) (τs_l : List BC.Ty),
      v = .resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l := by
  cases v with
  | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l =>
      cases res with
      | true => exact ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, rfl⟩
      | false => exact h.elim
  | _ => exact h.elim

/-- **The forgetting mode has a row** (round m78A), by induction on the spine path from the node
    to the landing node `u`: the path follows the nodes holding the live reservation (fake loans,
    shared loans, conditionals; forgettability at `false` makes fake loans dead and visible shared
    loans dead or subsumed, and gives both branches of a conditional) down to the reservation,
    where D-RES is a row (`Env.fgModeLeaf_m78A`). -/
theorem Env.fgMode_m78A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {a : Lifetime} {u : Value} :
    ∀ {V : Value} {Rrest : PathElems} {π : List HStep_m61D}, SpineTo_m62D V Rrest π u →
      u.LandNode_m62D a → ∀ {R : PathElems} {R' : BC.PathElems} {Α' : BC.LftSet},
      Env.FgMode_m78A D Δ Γ Ω i F V R R' Α' → Env.RowAt_m73D D Δ Γ Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  intro V Rrest π hsp
  induction hsp with
  | nil =>
      intro hun R R' Α' h
      obtain ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, rfl⟩ :=
        (h.2.2.1.landNode_m78A hun).eq_m78A
      exact Env.fgModeLeaf_m78A hs F h
  | resLoan _ _ =>
      intro hun R R' Α' h
      exact Env.fgModeLeaf_m78A hs F h
  | box _ _ =>
      intro hun R R' Α' h
      exact (by simp [Value.HoldsLiveRes, Env.FgMode_m78A] at h : False).elim
  | mutBorrow _ _ =>
      intro hun R R' Α' h
      exact (by simp [Value.HoldsLiveRes, Env.FgMode_m78A] at h : False).elim
  | tuple _ _ _ =>
      intro hun R R' Α' h
      exact (by simp [Value.HoldsLiveRes, Env.FgMode_m78A] at h : False).elim
  | adt _ _ _ =>
      intro hun R R' Α' h
      exact (by simp [Value.HoldsLiveRes, Env.FgMode_m78A] at h : False).elim
  | variants _ _ _ =>
      intro hun R R' Α' h
      exact (by simp [Value.HoldsLiveRes, Env.FgMode_m78A] at h : False).elim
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
  | @ite s b w τ₀ τ _ R₁ π₁ _ ih =>
      intro hun R R' Α' h
      have hVwf := h.wf hs
      obtain ⟨-, -, hh, hf, -⟩ := id h
      have hh' : w.HoldsLiveRes := by simpa [Value.HoldsLiveRes] using hh
      cases b with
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


/-! ## The reservation-mode descent -/

/-- Proof-only (round m78A): **the induction hypothesis of the reservation mode** at the rest
    `Rrest` of the path and the target `t`: every reservation-mode state there at a node holding a
    live reservation reaches the goal `G`. -/
def Env.ResIH_m78A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat)
    (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value) (G : Prop)
    (Rrest : PathElems) (t : BC.Ty) : Prop :=
  ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (π : List HStep_m61D) (Αn : BC.LftSet)
    (Γw : BC.LftCtx), Env.ResState_m78A D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw →
    N.HoldsLiveRes → G

/-- Proof-only (round m78A): **the open cases of the reservation mode** (plan round R2 of m75D;
    verdicts in `reports/bc3-wA-m78.md`), both at a live reservation
    `RL(true) = resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l` of a reservation-mode state:
    * `cong` — case (ii): the relation is Subtype-ReservedLoan (congruence; the drop is inside the
      content, related at `filterLe α Αn`, or in the future);
    * `act` — case (i): the relation is Subtype-ReservedLoan-Activate with a **non-empty** filtered
      index `filterLe α Αn` (the empty case is D-RES, `Env.resLeftReady_of_chain_m74D`; crate R3 of
      m75D is an instance of the non-empty case). -/
structure Env.ResOpen_m78A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat)
    (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value) (G : Prop) :
    Prop where
  cong : ∀ (R : PathElems) (R' : BC.PathElems) (Rrest : PathElems) (π : List HStep_m61D)
    (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p : BC.Ty) (v_c : Value) (vis : Bool) (β₀ : Lifetime)
    (β : Option Lifetime) (τ_f : BC.Ty) (τs_l : List BC.Ty) (α' β' : Option Lifetime)
    (τ'_p τ'_c τ'_f : BC.Ty),
    Env.ResState_m78A D Δ Γ Ω i F P a u R R' (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)
      Rrest π t Αn Γw →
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
    Env.ResState_m78A D Δ Γ Ω i F P a u R R' (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)
      Rrest π t Αn Γw →
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn) v_c.toBC e →
    BC.Compat D v_c.toBC e →
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τ_p e) →
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (.mutLoan β (latestFuture τ_f τs_l)) t →
    BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn ≠ ∅ → G

section ResMode

variable {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {F : Env.FoldSite_m73D D Ω i}
  {P : PathElems} {a : Lifetime} {u : Value} {G : Prop} {R : PathElems} {R' : BC.PathElems}
  {N : Value} {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet}
  {Γw : BC.LftCtx}

/-! ### Subtype-Bot and the Dead-Right rules: the forgetting mode -/

/-- **A forgetting rule at a node holding a live reservation is a row** (round m78A): the node's
    view is forgettable at `false`, and every forgettable, well-formed replacement of the same
    shape is again related to the target. -/
theorem Env.resForget_m78A (hs : Env.RealState_m68D D Δ Γ Ω)
    (hst : Env.ResState_m78A D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (hun : u.LandNode_m62D a) (hh : N.HoldsLiveRes)
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC)
    (hT : ∀ T, BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false T → T.WellFormed D Δ.toBC →
      T.shape = N.toBC.shape → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn T t) :
    Env.RowAt_m73D D Δ Γ Ω :=
  Env.fgMode_m78A hs F hst.2.2.2.1 hun
    ⟨hst.1, hst.2.1, hh, hf, fun T σ' hr h1 h2 h3 => hst.2.2.2.2.2.1 T σ' hr (hT T h1 h2 h3)⟩

/-- **Subtype-Bot** at a node holding a live reservation. -/
theorem Env.resBot_m78A (hs : Env.RealState_m68D D Δ Γ Ω)
    (hst : Env.ResState_m78A D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (hun : u.LandNode_m62D a) (hh : N.HoldsLiveRes) {τ_b : BC.Ty} (ht : t = .bot τ_b)
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC)
    (hc : BC.Compat D τ_b N.toBC) (hwb : τ_b.WellFormed D Δ.toBC) : Env.RowAt_m73D D Δ Γ Ω := by
  subst ht
  have hNwf := hst.viewWf hs
  exact Env.resForget_m78A hs hst hun hh hf (fun T hT hTw hTs =>
    .bot rfl rfl hT (BC.Compat.trans hc (BC.Compat.ofShape hNwf hTw hTs.symm)) hwb)

/-- **Subtype-MutableBorrow-Dead-Right** at a node holding a live reservation. -/
theorem Env.resMutDR_m78A (hs : Env.RealState_m68D D Δ Γ Ω)
    (hst : Env.ResState_m78A D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (hun : u.LandNode_m62D a) (hh : N.HoldsLiveRes) {β : Option Lifetime} {τ_p τ_c : BC.Ty}
    (ht : t = .mutBorrow β τ_p τ_c) (hd : BC.LftDead (Env.hctx Γ Ω) β)
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC)
    (hpc : BC.Compat D τ_p τ_c) (hc : BC.Compat D N.toBC (.mutBorrow β τ_p τ_c)) :
    Env.RowAt_m73D D Δ Γ Ω := by
  have htw := hst.2.2.2.2.2.2.1
  subst ht
  exact Env.resForget_m78A hs hst hun hh hf (fun T hT hTw hTs =>
    .mutBorrowDeadRight rfl hd hT hpc (BC.Compat.ofShape hTw htw (hTs.trans hc.toShape)))

/-- **Subtype-SharedBorrow-Dead-Right** at a node holding a live reservation. -/
theorem Env.resShrDR_m78A (hs : Env.RealState_m68D D Δ Γ Ω)
    (hst : Env.ResState_m78A D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (hun : u.LandNode_m62D a) (hh : N.HoldsLiveRes) {β : Option Lifetime} {τ : BC.Ty}
    (ht : t = .shrBorrow β τ) (hd : BC.LftDead (Env.hctx Γ Ω) β)
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC)
    (hc : BC.Compat D N.toBC (.shrBorrow β τ)) : Env.RowAt_m73D D Δ Γ Ω := by
  have htw := hst.2.2.2.2.2.2.1
  subst ht
  exact Env.resForget_m78A hs hst hun hh hf (fun T hT hTw hTs =>
    .shrBorrowDeadRight rfl hd hT (BC.Compat.ofShape hTw htw (hTs.trans hc.toShape)))

/-! ### Peels of the target -/

/-- **MutableLoan-Right** (and RightForget at `∅`) in the reservation mode. -/
theorem Env.resPeelMut_m78A (hst : Env.ResState_m78A D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (hh : N.HoldsLiveRes)
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.ResIH_m78A D Δ Γ Ω i F P a u G Rrest t')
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
theorem Env.resPeelShr_m78A (hst : Env.ResState_m78A D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (hh : N.HoldsLiveRes)
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.ResIH_m78A D Δ Γ Ω i F P a u G Rrest t')
    {α : Option Lifetime} {τ' : BC.Ty} (ht : t = .shrLoan α τ')
    (hsub' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (insert α Αn) N.toBC τ') : G := by
  subst ht
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns⟩ := id hst
  exact ihT τ' (by simp only [BC.Ty.shrLoan.sizeOf_spec]; omega) R R' N π (insert α Αn) Γw
    (hst.peel hsub' (fun w hw => .shrLoanRight rfl rfl hw) (BC.Ty.WellFormed.shrLoan_iff.mp htw).1
      (BC.Ty.ValidLifetimes_shrLoan.mp htv).2 hle hse
      (fun ⟨Γe, τe, hw, hd⟩ => hns ⟨Γe, τe, .shrLoanL hw, hd⟩)) hh

/-- **ReservedBorrow-Right** in the reservation mode. -/
theorem Env.resPeelResBorrow_m78A
    (hst : Env.ResState_m78A D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (hh : N.HoldsLiveRes)
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.ResIH_m78A D Δ Γ Ω i F P a u G Rrest t')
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
theorem Env.resPeelResLoan_m78A
    (hst : Env.ResState_m78A D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (hh : N.HoldsLiveRes)
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.ResIH_m78A D Δ Γ Ω i F P a u G Rrest t')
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

/-- **RightForget** in the reservation mode (case (iv) of m75D cp. 2): at `∅` a peel, at a live
    `ρ` the EC wrap of the node (`Env.descRowWrap_m73D`, which asks nothing about reservations),
    at an open site (a node holding a live reservation is no wrapper). -/
theorem Env.resRightForget_m78A (hs : Env.RealState_m68D D Δ Γ Ω)
    (hst : Env.ResState_m78A D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (hh : N.HoldsLiveRes) (hG : Env.RowAt_m73D D Δ Γ Ω → G)
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.ResIH_m78A D Δ Γ Ω i F P a u G Rrest t')
    (hla : ¬ F.root.LandedAt D Ω P a)
    {α : Option Lifetime} {τ' : BC.Ty} (ht : t = .mutLoan α τ')
    (hkill : BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt α) Αn N.toBC τ')
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn true N.toBC) : G := by
  cases α with
  | none => exact Env.resPeelMut_m78A hst hh ihT ht hkill
  | some ρ =>
      subst ht
      obtain ⟨hpath, hread, hP, -, -, hreb, -, htv, -, -, -⟩ := id hst
      have hρ : BC.LftLive (Env.hctx Γ Ω) ρ := by
        have hv := (BC.Ty.ValidLifetimes_mutLoan.mp htv).1
        rw [BC.LftVar.monadLift_eq_ofOpt, BC.LftValidV_ofOpt] at hv
        rcases hv with hv | hv
        · cases hv
        · exact hv
      have hreb' : ∀ w' σ', BC.Ty.LoanReplaceFP F.fld.toBC R' N.toBC w' σ' →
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
        have hla' : ¬ F.root.LandedAt D Ω (F.Q₀ ++ .field F.k :: R) a := by
          rw [hP] at hla
          simpa using hla
        exact hG (Env.descRowWrap_m73D hs F hpath hread hρ hkill hf hreb' ⟨F.x, F.root, F.hget,
          Value.wrapSiteOpen_of_unlanded_m72D (π := F.Q₀) (e := .field F.k) (R := R) hla',
          fun N' hr' => by
            rw [Read.det hr' hreadAll]
            exact hh.not_wrap_m78A⟩)
      · obtain ⟨e, rest, rfl⟩ := List.exists_cons_of_ne_nil hRr
        have hla' : ¬ F.root.LandedAt D Ω ((F.Q₀ ++ .field F.k :: R) ++ e :: rest) a := by
          rw [hP] at hla
          simpa using hla
        exact hG (Env.descRowWrap_m73D hs F hpath hread hρ hkill hf hreb'
          (Env.wrapSiteOpen_of_unlanded_m72D F.hget hla'))

end ResMode


section ResNodes

variable {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {F : Env.FoldSite_m73D D Ω i}
  {P : PathElems} {a : Lifetime} {u : Value} {G : Prop} {R : PathElems} {R' : BC.PathElems}
  {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}

/-! ### Nodes holding a live reservation deeper (`resHold`) -/

/-- **A fake mutable loan holding a live reservation** (round m78A): Subtype-MutableLoan and
    -Dead-Left move to the content (the walk context killing the target's lifetime for the
    former); the forgetting rules are rows; the one-sided target rules peel; every other rule has
    another source head. -/
theorem Env.resFake_m78A (hs : Env.RealState_m68D D Δ Γ Ω) (hG : Env.RowAt_m73D D Δ Γ Ω → G)
    (hla : ¬ F.root.LandedAt D Ω P a) (hun : u.LandNode_m62D a) {a₁ : Option Lifetime}
    {w : Value}
    (hst : Env.ResState_m78A D Δ Γ Ω i F P a u R R' (.fakeMutLoan a₁ w) Rrest π t Αn Γw)
    (hh : w.HoldsLiveRes)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t',
      Env.ResIH_m78A D Δ Γ Ω i F P a u G Rrest' t')
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.ResIH_m78A D Δ Γ Ω i F P a u G Rrest t') : G := by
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
      exact hG (Env.resBot_m78A hs hst hun hh0 h1 hf hc hwb)
  | mutBorrowDeadRight h1 hd hf hpc hc => exact hG (Env.resMutDR_m78A hs hst hun hh0 h1 hd hf hpc hc)
  | shrBorrowDeadRight h1 hd hf hc => exact hG (Env.resShrDR_m78A hs hst hun hh0 h1 hd hf hc)
  | mutLoanRightForget h0 h1 hsub' hf =>
      subst h0
      exact Env.resRightForget_m78A hs hst hh0 hG ihT hla h1 hsub' hf
  | mutLoanRight h0 h1 hsub' =>
      subst h0
      exact Env.resPeelMut_m78A hst hh0 ihT h1 hsub'
  | shrLoanRight h0 h1 hsub' =>
      subst h0
      exact Env.resPeelShr_m78A hst hh0 ihT h1 hsub'
  | resLoanRight h1 hd hpc hcf hsub' hwp hwc =>
      exact Env.resPeelResLoan_m78A hst hh0 ihT h1 hd hpc hcf hsub' hwp hwc
  | resBorrowRight h1 hsub' hwf => exact Env.resPeelResBorrow_m78A hst hh0 ihT h1 hsub' hwf
  | literalValue h0 | symbolicElim h0 | symbolicSubtype h0 | ifThenElse h0 | symbolicLeft h0
  | mutBorrow h0 | shrBorrow h0 | shrLoan h0 | resLoan h0 | resBorrow h0 | resLoanLeft h0
  | resBorrowLeft h0 | shrLoanSubsumed h0 | box h0 | tuple h0 | shrLoanDeadLeft h0 | adt h0
  | cons h0 | consAdt _ h0 | adtStruct _ h0 | adtStructAdt _ h0 | fnPtr h0 | variants h0
  | consVariants h0 | variantsAdt h0 | adtVariants h0 | variantsStruct h0 | variantsCons h0 =>
      simp [Value.toBC] at h0

/-- **A visible shared loan passed one-sidedly** in the reservation mode (Dead-Left, Subsumed). -/
theorem Env.resShrDown_m78A {ℓ : LoanId} {a₁ : Option Lifetime} {w : Value} {R₁ : PathElems}
    (hst : Env.ResState_m78A D Δ Γ Ω i F P a u R R' (.shrLoan true ℓ a₁ w) (.loan :: R₁) π t Αn
      Γw)
    (hh : w.HoldsLiveRes) (hsp' : SpineTo_m62D w R₁ π u)
    (ihR : ∀ Rrest', Rrest'.length < (PathElem.loan :: R₁).length → ∀ t',
      Env.ResIH_m78A D Δ Γ Ω i F P a u G Rrest' t')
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

/-- **A visible shared loan holding a live reservation** (round m78A). -/
theorem Env.resShrVis_m78A (hs : Env.RealState_m68D D Δ Γ Ω) (hG : Env.RowAt_m73D D Δ Γ Ω → G)
    (hla : ¬ F.root.LandedAt D Ω P a) (hun : u.LandNode_m62D a) {ℓ : LoanId}
    {a₁ : Option Lifetime} {w : Value}
    (hst : Env.ResState_m78A D Δ Γ Ω i F P a u R R' (.shrLoan true ℓ a₁ w) Rrest π t Αn Γw)
    (hh : w.HoldsLiveRes)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t',
      Env.ResIH_m78A D Δ Γ Ω i F P a u G Rrest' t')
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.ResIH_m78A D Δ Γ Ω i F P a u G Rrest t') : G := by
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
      exact Env.resShrDown_m78A hst hh hsp' ihR hsub' (fun w' hw => .shrLoanDeadLeft rfl rfl hd hw)
  | @shrLoanSubsumed _ _ _ _ α β τ τ' h0 h1 hmem hle' hsub' =>
      simp only [Value.toBC, BC.Ty.shrLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.ofOpt_inj] at h0
      obtain ⟨rfl, rfl⟩ := h0
      rw [← h1] at hsub'
      exact Env.resShrDown_m78A hst hh hsp' ihR hsub'
        (fun w' hw => .shrLoanSubsumed rfl rfl hmem hle' hw)
  | bot h0 h1 hf hc hwb =>
      subst h0
      exact hG (Env.resBot_m78A hs hst hun hh0 h1 hf hc hwb)
  | mutBorrowDeadRight h1 hd hf hpc hc => exact hG (Env.resMutDR_m78A hs hst hun hh0 h1 hd hf hpc hc)
  | shrBorrowDeadRight h1 hd hf hc => exact hG (Env.resShrDR_m78A hs hst hun hh0 h1 hd hf hc)
  | mutLoanRightForget h0 h1 hsub' hf =>
      subst h0
      exact Env.resRightForget_m78A hs hst hh0 hG ihT hla h1 hsub' hf
  | mutLoanRight h0 h1 hsub' =>
      subst h0
      exact Env.resPeelMut_m78A hst hh0 ihT h1 hsub'
  | shrLoanRight h0 h1 hsub' =>
      subst h0
      exact Env.resPeelShr_m78A hst hh0 ihT h1 hsub'
  | resLoanRight h1 hd hpc hcf hsub' hwp hwc =>
      exact Env.resPeelResLoan_m78A hst hh0 ihT h1 hd hpc hcf hsub' hwp hwc
  | resBorrowRight h1 hsub' hwf => exact Env.resPeelResBorrow_m78A hst hh0 ihT h1 hsub' hwf
  | literalValue h0 | symbolicElim h0 | symbolicSubtype h0 | ifThenElse h0 | symbolicLeft h0
  | mutBorrow h0 | shrBorrow h0 | mutLoan h0 | resLoan h0 | resBorrow h0 | resLoanLeft h0
  | resBorrowLeft h0 | box h0 | tuple h0 | mutLoanDeadLeft h0 | adt h0
  | cons h0 | consAdt _ h0 | adtStruct _ h0 | adtStructAdt _ h0 | fnPtr h0 | variants h0
  | consVariants h0 | variantsAdt h0 | adtVariants h0 | variantsStruct h0 | variantsCons h0 =>
      simp [Value.toBC] at h0

/-- **A hidden shared loan holding a live reservation** (transparent: its view is its content's). -/
theorem Env.resShrHid_m78A (hun : u.LandNode_m62D a) {ℓ : LoanId} {a₁ : Option Lifetime}
    {w : Value}
    (hst : Env.ResState_m78A D Δ Γ Ω i F P a u R R' (.shrLoan false ℓ a₁ w) Rrest π t Αn Γw)
    (hh : w.HoldsLiveRes)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t',
      Env.ResIH_m78A D Δ Γ Ω i F P a u G Rrest' t') : G := by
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

/-- **A conditional holding a live reservation** (round m78A): Subtype-IfThenElse moves to the
    branch the value holds. -/
theorem Env.resIte_m78A (hs : Env.RealState_m68D D Δ Γ Ω) (hG : Env.RowAt_m73D D Δ Γ Ω → G)
    (hla : ¬ F.root.LandedAt D Ω P a) (hun : u.LandNode_m62D a) {s : SymbolicId} {b : Bool}
    {w : Value} {τ₀ τ : BC.Ty}
    (hst : Env.ResState_m78A D Δ Γ Ω i F P a u R R' (.ifThenElse s b w τ₀ τ) Rrest π t Αn Γw)
    (hh : w.HoldsLiveRes)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t',
      Env.ResIH_m78A D Δ Γ Ω i F P a u G Rrest' t')
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.ResIH_m78A D Δ Γ Ω i F P a u G Rrest t') : G := by
  have hh0 : (Value.ifThenElse s b w τ₀ τ).HoldsLiveRes := hh
  obtain ⟨-, -, -, hsp, hsub, -, htw, htv, hle, hse, hns⟩ := id hst
  cases hsp with
  | nil => exact (by simp [Value.LandNode_m62D] at hun : False).elim
  | @ite _ _ _ _ _ _ R₁ π₁ hsp' =>
  cases hsub with
  | refl he => exact (hst.refl_false he).elim
  | @ifThenElse _ _ _ _ σ₀ σ₁ τ'₀ τ'₁ s' h0 h1 h₀ h₁ =>
      subst h1
      cases b with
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
      exact hG (Env.resBot_m78A hs hst hun hh0 h1 hf hc hwb)
  | mutBorrowDeadRight h1 hd hf hpc hc => exact hG (Env.resMutDR_m78A hs hst hun hh0 h1 hd hf hpc hc)
  | shrBorrowDeadRight h1 hd hf hc => exact hG (Env.resShrDR_m78A hs hst hun hh0 h1 hd hf hc)
  | mutLoanRightForget h0 h1 hsub' hf =>
      subst h0
      exact Env.resRightForget_m78A hs hst hh0 hG ihT hla h1 hsub' hf
  | mutLoanRight h0 h1 hsub' =>
      subst h0
      exact Env.resPeelMut_m78A hst hh0 ihT h1 hsub'
  | shrLoanRight h0 h1 hsub' =>
      subst h0
      exact Env.resPeelShr_m78A hst hh0 ihT h1 hsub'
  | resLoanRight h1 hd hpc hcf hsub' hwp hwc =>
      exact Env.resPeelResLoan_m78A hst hh0 ihT h1 hd hpc hcf hsub' hwp hwc
  | resBorrowRight h1 hsub' hwf => exact Env.resPeelResBorrow_m78A hst hh0 ihT h1 hsub' hwf
  | literalValue h0 | symbolicElim h0 | symbolicSubtype h0 | symbolicLeft h0
  | mutBorrow h0 | shrBorrow h0 | mutLoan h0 | shrLoan h0 | resLoan h0 | resBorrow h0
  | resLoanLeft h0 | resBorrowLeft h0 | shrLoanSubsumed h0 | box h0 | tuple h0
  | mutLoanDeadLeft h0 | shrLoanDeadLeft h0 | adt h0
  | cons h0 | consAdt _ h0 | adtStruct _ h0 | adtStructAdt _ h0 | fnPtr h0 | variants h0
  | consVariants h0 | variantsAdt h0 | adtVariants h0 | variantsStruct h0 | variantsCons h0 =>
      simp [Value.toBC, ite_eq_iff] at h0

/-! ### The live reservation itself (`resNode`) -/

/-- **A live reservation in the reservation mode** (round m78A): Subtype-Refl is impossible; the
    forgetting rules (Subtype-Bot, Dead-Right: case (iii)) are D-RES; the one-sided target rules
    peel (RightForget at a live lifetime is the EC wrap: case (iv)); Activate at an empty filtered
    index is D-RES (`Env.resLeftReady_of_chain_m74D`); Activate at a non-empty filtered index
    (case (i)) and the congruence (case (ii)) are the open fields of `Env.ResOpen_m78A`. -/
theorem Env.resLive_m78A (hs : Env.RealState_m68D D Δ Γ Ω) (hG : Env.RowAt_m73D D Δ Γ Ω → G)
    (hopen : Env.ResOpen_m78A D Δ Γ Ω i F P a u G)
    (hla : ¬ F.root.LandedAt D Ω P a) (hun : u.LandNode_m62D a) {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_l : List BC.Ty} {v_c : Value} {vis : Bool}
    (hst : Env.ResState_m78A D Δ Γ Ω i F P a u R R'
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) Rrest π t Αn Γw)
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.ResIH_m78A D Δ Γ Ω i F P a u G Rrest t') : G := by
  have hh0 : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).HoldsLiveRes := trivial
  have hsub := hst.2.2.2.2.1
  cases hsub with
  | refl he => exact (hst.refl_false he).elim
  | @resLoan _ _ _ _ α₁ α' β₁ β' τ_p₁ τ'_p τ_c₁ τ'_c τ_f₁ τ'_f h0 h1 hge hle' hp hc hf hwp =>
      simp only [Value.toBC, BC.Ty.resLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.ofOpt_inj] at h0
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h0
      exact hopen.cong R R' Rrest π t Αn Γw ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l α' β' τ'_p τ'_c τ'_f
        hst h1 hge hle' hp hc hf hwp
  | @resLoanLeft _ _ _ _ α₁ β₁ τ_p₁ τ_c₁ τ_f₁ e h0 hpc hcf hrel hce hfg hcont hwp =>
      simp only [Value.toBC, BC.Ty.resLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.ofOpt_inj] at h0
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h0
      by_cases hfil : BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn = ∅
      · have hVwf := hst.viewWf hs
        simp only [Value.toBC] at hVwf
        obtain ⟨hwfN, -⟩ := hst.nodeWf hs
        simp only [Value.WellFormed] at hwfN
        obtain ⟨-, -, -, -, -, -, -, -, hvis, -⟩ := hwfN
        exact hG (Env.resRowDRes_m78A hs F hst (Env.resLeftReady_of_chain_m74D hs.1.declsWf hVwf
          hvis (.left hrel hce hfg hcont hfil)))
      · exact hopen.act R R' Rrest π t Αn Γw ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l e hst hrel hce hfg
          hcont hfil
  | bot h0 h1 hf hc hwb =>
      subst h0
      exact hG (Env.resBot_m78A hs hst hun hh0 h1 hf hc hwb)
  | mutBorrowDeadRight h1 hd hf hpc hc => exact hG (Env.resMutDR_m78A hs hst hun hh0 h1 hd hf hpc hc)
  | shrBorrowDeadRight h1 hd hf hc => exact hG (Env.resShrDR_m78A hs hst hun hh0 h1 hd hf hc)
  | mutLoanRightForget h0 h1 hsub' hf =>
      subst h0
      exact Env.resRightForget_m78A hs hst hh0 hG ihT hla h1 hsub' hf
  | mutLoanRight h0 h1 hsub' =>
      subst h0
      exact Env.resPeelMut_m78A hst hh0 ihT h1 hsub'
  | shrLoanRight h0 h1 hsub' =>
      subst h0
      exact Env.resPeelShr_m78A hst hh0 ihT h1 hsub'
  | resLoanRight h1 hd hpc hcf hsub' hwp hwc =>
      exact Env.resPeelResLoan_m78A hst hh0 ihT h1 hd hpc hcf hsub' hwp hwc
  | resBorrowRight h1 hsub' hwf => exact Env.resPeelResBorrow_m78A hst hh0 ihT h1 hsub' hwf
  | literalValue h0 | symbolicElim h0 | symbolicSubtype h0 | ifThenElse h0 | symbolicLeft h0
  | mutBorrow h0 | shrBorrow h0 | mutLoan h0 | shrLoan h0 | resBorrow h0
  | resBorrowLeft h0 | shrLoanSubsumed h0 | box h0 | tuple h0 | mutLoanDeadLeft h0
  | shrLoanDeadLeft h0 | adt h0
  | cons h0 | consAdt _ h0 | adtStruct _ h0 | adtStructAdt _ h0 | fnPtr h0 | variants h0
  | consVariants h0 | variantsAdt h0 | adtVariants h0 | variantsStruct h0 | variantsCons h0 =>
      simp [Value.toBC] at h0


end ResNodes


/-! ## The descent of the reservation mode and the two m74 fields -/

/-- **The reservation-mode descent** (round m78A): by strong induction on the rest of the path,
    then on the size of the target, every reservation-mode state at a node holding a live
    reservation reaches the goal `G`, given the open cases (i), (ii) (`Env.ResOpen_m78A`). -/
theorem Env.resDescend_m78A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} {G : Prop} (hG : Env.RowAt_m73D D Δ Γ Ω → G)
    (hopen : Env.ResOpen_m78A D Δ Γ Ω i F P a u G) (hla : ¬ F.root.LandedAt D Ω P a)
    (hun : u.LandNode_m62D a) :
    ∀ (m : Nat) (Rrest : PathElems), Rrest.length = m → ∀ (sz : Nat) (t : BC.Ty),
      sizeOf t = sz → Env.ResIH_m78A D Δ Γ Ω i F P a u G Rrest t := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro Rrest hm sz
  induction sz using Nat.strong_induction_on with
  | _ sz ihsz =>
  intro t hsz R R' N π Αn Γw hst hh
  have ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t',
      Env.ResIH_m78A D Δ Γ Ω i F P a u G Rrest' t' :=
    fun Rrest' hlt t' => ihm Rrest'.length (hm ▸ hlt) Rrest' rfl (sizeOf t') t' rfl
  have ihT : ∀ t', sizeOf t' < sizeOf t → Env.ResIH_m78A D Δ Γ Ω i F P a u G Rrest t' :=
    fun t' hlt => ihsz (sizeOf t') (hsz ▸ hlt) t' rfl
  cases N with
  | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l =>
      cases res with
      | true => exact Env.resLive_m78A hs hG hopen hla hun hst ihT
      | false => exact (by simp [Value.HoldsLiveRes] at hh : False).elim
  | fakeMutLoan a₁ w =>
      exact Env.resFake_m78A hs hG hla hun hst (by simpa [Value.HoldsLiveRes] using hh) ihR ihT
  | shrLoan vis ℓ a₁ w =>
      cases vis with
      | true =>
          exact Env.resShrVis_m78A hs hG hla hun hst (by simpa [Value.HoldsLiveRes] using hh) ihR
            ihT
      | false =>
          exact Env.resShrHid_m78A hun hst (by simpa [Value.HoldsLiveRes] using hh) ihR
  | ifThenElse s b w τ₀ τ =>
      exact Env.resIte_m78A hs hG hla hun hst (by simpa [Value.HoldsLiveRes] using hh) ihR ihT
  | _ => exact (by simp [Value.HoldsLiveRes] at hh : False).elim

/-- **A descent state at a node holding a live reservation reaches the goal** (round m78A). -/
theorem Env.resOfDesc_m78A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} {G : Prop} (hG : Env.RowAt_m73D D Δ Γ Ω → G)
    (hopen : Env.ResOpen_m78A D Δ Γ Ω i F P a u G) (hla : ¬ F.root.LandedAt D Ω P a)
    (hun : u.LandNode_m62D a) (R : PathElems) (R' : BC.PathElems) (N : Value)
    (Rrest : PathElems) (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx)
    (hst : Env.DescState_m73D D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (hh : N.HoldsLiveRes) : G :=
  Env.resDescend_m78A hs F hG hopen hla hun _ Rrest rfl _ t rfl R R' N π Αn Γw hst.toRes_m78A hh

/-- Proof-only (round m78A): the open cases of the reservation mode at every fold site and
    hidden, unlanded subject, for the goal `G` at the state. -/
def Env.ResOpenAll_m78A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (G : Prop) : Prop :=
  ∀ (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value),
    a ∈ Ω.hidden → ¬ F.root.LandedAt D Ω P a → u.LandNode_m62D a →
    Env.ResOpen_m78A D Δ Γ Ω i F P a u G

/-- **The fields `resHold` and `resNode` of `Env.DropOpenR_m74D` from the reservation mode**
    (round m78A): given the fold field and the open cases (i), (ii) with a row as goal, round
    m74D's remaining open cases hold. -/
theorem Env.dropOpenAllR_of_res_m78A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    (hfold : ∀ (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime)
      (u : Value), a ∈ Ω.hidden → ¬ F.root.LandedAt D Ω P a → u.LandNode_m62D a →
      ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
        (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
        Env.DescState_m73D D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw →
        (∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
          (ηs : List Lifetime) (φ : Bool), N = .adt T n false hd τs vs ηs none φ) →
        Env.RowAt_m73D D Δ Γ Ω)
    (hres : Env.ResOpenAll_m78A D Δ Γ Ω (Env.RowAt_m73D D Δ Γ Ω)) :
    Env.DropOpenAllR_m74D D Δ Γ Ω := fun i F P a u ha hla hun =>
  ⟨hfold i F P a u ha hla hun,
    fun R R' N Rrest π t Αn Γw hst hh _ =>
      Env.resOfDesc_m78A hs F id (hres i F P a u ha hla hun) hla hun R R' N Rrest π t Αn Γw hst hh,
    fun R R' N Rrest π t Αn Γw hst hl _ =>
      Env.resOfDesc_m78A hs F id (hres i F P a u ha hla hun) hla hun R R' N Rrest π t Αn Γw hst
        hl.holds⟩


/-! ## Round R2: what is proved of the two open cases -/

/-- **Case (ii) at the reservation itself is impossible** (round m78A): if the subject is the
    live reservation's own lifetime (`a = α₀` or `a = β₀`; the rest of the path is empty), the
    congruence's target `&α' res (…) β' …` with `β ≤ β'` reflects it: well-formedness orders
    `α₀ ≤ β₀ ≤ β`, and the walk through the target's future kills `β'`. -/
theorem Env.resCongSelf_m78A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) {F : Env.FoldSite_m73D D Ω i} {P : PathElems}
    {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {π : List HStep_m61D}
    {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_l : List BC.Ty} {v_c : Value} {vis : Bool}
    (hst : Env.ResState_m78A D Δ Γ Ω i F P a u R R'
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) [] π t Αn Γw)
    (hun : u.LandNode_m62D a) {α' β' : Option Lifetime} {τ'_p τ'_c τ'_f : BC.Ty}
    (ht : t = .resLoan α' τ'_p τ'_c β' τ'_f) (hle' : BC.LftLe (Env.hctx Γ Ω) β β') : False := by
  obtain ⟨hwfN, -⟩ := hst.nodeWf hs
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

/-- Proof-only (round m78A): **the open cases of the reservation mode after R2** — as
    `Env.ResOpen_m78A`, with the congruence restricted to a subject strictly inside the
    reservation (the rest of the path enters the content: `Rrest = loan :: R₁`); the case at the
    reservation itself is `Env.resCongSelf_m78A`. -/
structure Env.ResOpenIn_m78A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat)
    (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value) (G : Prop) :
    Prop where
  congIn : ∀ (R : PathElems) (R' : BC.PathElems) (R₁ : PathElems) (π₁ : List HStep_m61D)
    (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p : BC.Ty) (v_c : Value) (vis : Bool) (β₀ : Lifetime)
    (β : Option Lifetime) (τ_f : BC.Ty) (τs_l : List BC.Ty) (α' β' : Option Lifetime)
    (τ'_p τ'_c τ'_f : BC.Ty),
    Env.ResState_m78A D Δ Γ Ω i F P a u R R' (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)
      (.loan :: R₁) (.res β :: π₁) t Αn Γw →
    SpineTo_m62D v_c R₁ π₁ u →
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
    Env.ResState_m78A D Δ Γ Ω i F P a u R R' (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)
      Rrest π t Αn Γw →
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn) v_c.toBC e →
    BC.Compat D v_c.toBC e →
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τ_p e) →
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (.mutLoan β (latestFuture τ_f τs_l)) t →
    BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn ≠ ∅ → G

/-- **The narrowed open cases give the open cases of the reservation mode** (round m78A). -/
theorem Env.ResOpenIn_m78A.toResOpen {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) {F : Env.FoldSite_m73D D Ω i} {P : PathElems}
    {a : Lifetime} {u : Value} {G : Prop} (hun : u.LandNode_m62D a)
    (h : Env.ResOpenIn_m78A D Δ Γ Ω i F P a u G) : Env.ResOpen_m78A D Δ Γ Ω i F P a u G := by
  refine ⟨fun R R' Rrest π t Αn Γw ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l α' β' τ'_p τ'_c τ'_f hst h1
    hge hle' hp hc hf hwp => ?_, h.act⟩
  have hsp := hst.2.2.2.1
  cases hsp with
  | nil => exact (Env.resCongSelf_m78A hs hst hun h1 hle').elim
  | @resLoan _ _ _ _ _ _ _ _ _ _ _ R₁ π₁ hsp' =>
      exact h.congIn R R' R₁ π₁ t Αn Γw ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l α' β' τ'_p τ'_c τ'_f hst
        hsp' h1 hge hle' hp hc hf hwp

/-- Proof-only (round m78A): the narrowed open cases at every fold site and hidden, unlanded
    subject. -/
def Env.ResOpenInAll_m78A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (G : Prop) : Prop :=
  ∀ (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value),
    a ∈ Ω.hidden → ¬ F.root.LandedAt D Ω P a → u.LandNode_m62D a →
    Env.ResOpenIn_m78A D Δ Γ Ω i F P a u G

/-- **Round m74D's remaining open cases from the fold field and the narrowed reservation cases**
    (round m78A). -/
theorem Env.dropOpenAllR_of_resIn_m78A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    (hfold : ∀ (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime)
      (u : Value), a ∈ Ω.hidden → ¬ F.root.LandedAt D Ω P a → u.LandNode_m62D a →
      ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
        (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
        Env.DescState_m73D D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw →
        (∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
          (ηs : List Lifetime) (φ : Bool), N = .adt T n false hd τs vs ηs none φ) →
        Env.RowAt_m73D D Δ Γ Ω)
    (hres : Env.ResOpenInAll_m78A D Δ Γ Ω (Env.RowAt_m73D D Δ Γ Ω)) :
    Env.DropOpenAllR_m74D D Δ Γ Ω :=
  Env.dropOpenAllR_of_res_m78A hs hfold
    (fun i F P a u ha hla hun => (hres i F P a u ha hla hun).toResOpen hs hun)

/-! ## A building block of case (i): a subsumed shared-loan layer is transparent on the left -/

/-- **A shared-loan layer is transparent on the left** (round m78A; the BC re-check of the
    neutral "hide a subsumed shared loan" rewrite of case (i)): if `shr_loan β X ≤ t`
    (trans-free), then `X ≤ t`. By strong induction on `t`: SharedLoan congruence is re-checked by
    SharedLoan-Right, Dead-Left and Subsumed already relate `X`, the one-sided target rules are
    re-applied, and the forgetting rules read `X`'s forgettability off the loan's (its own side
    condition retargets the index, `BC.Forgettable.retargetOr`). -/
theorem shrLoanPeel_m78A {Δ : BC.TyVarCtx} {β : Option Lifetime} {X : BC.Ty}
    (hD : D.WellFormed) (hw : (BC.Ty.shrLoan β X).WellFormed D Δ) :
    ∀ (n : Nat) (t : BC.Ty), sizeOf t = n → ∀ (Γs : BC.LftCtx) (Αs : BC.LftSet),
      BC.SubtypeTF D Δ Γs Αs (.shrLoan β X) t → BC.SubtypeTF D Δ Γs Αs X t := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro t hsz Γs Αs h
  have ih' : ∀ t', sizeOf t' < sizeOf t → ∀ (Γs : BC.LftCtx) (Αs : BC.LftSet),
      BC.SubtypeTF D Δ Γs Αs (.shrLoan β X) t' → BC.SubtypeTF D Δ Γs Αs X t' :=
    fun t' hlt => ih (sizeOf t') (hsz ▸ hlt) t' rfl
  cases h with
  | refl he =>
      subst he
      exact .shrLoanRight rfl rfl (.refl rfl)
  | @shrLoan _ _ _ _ α β' τ₀ τ₁ h0 h1 _ hsub =>
      simp only [BC.Ty.shrLoan.injEq] at h0
      obtain ⟨-, rfl⟩ := h0
      exact .shrLoanRight rfl h1 hsub
  | @shrLoanDeadLeft _ _ _ _ α τ₀ τ₁ h0 h1 _ hsub =>
      simp only [BC.Ty.shrLoan.injEq] at h0
      obtain ⟨-, rfl⟩ := h0
      subst h1
      exact hsub
  | @shrLoanSubsumed _ _ _ _ α β' τ₀ τ₁ h0 h1 _ _ hsub =>
      simp only [BC.Ty.shrLoan.injEq] at h0
      obtain ⟨-, rfl⟩ := h0
      subst h1
      exact hsub
  | mutBorrowDeadRight h1 hdb hf hpc hc =>
      have hh := hf.forgetHead hD hw
      simp only [BC.ForgetHead] at hh
      obtain ⟨hside, hfX, -⟩ := hh
      have hside' : BC.LftDead Γs (BC.LftVar.toFree? β) ∨
          ∃ γ ∈ Αs, BC.LftLe Γs (BC.LftVar.toFree? β) γ := by
        rcases hside with hs' | hs' | hs'
        · cases hs'
        · exact .inl hs'
        · exact .inr hs'
      exact .mutBorrowDeadRight h1 hdb
        (hfX.retargetOr (.inr (BC.LftSet.retarget_insert_side hside' (Finset.Subset.refl _))))
        hpc (compat_shrLoan_left_m73D hc)
  | shrBorrowDeadRight h1 hdb hf hc =>
      have hh := hf.forgetHead hD hw
      simp only [BC.ForgetHead] at hh
      obtain ⟨hside, hfX, -⟩ := hh
      have hside' : BC.LftDead Γs (BC.LftVar.toFree? β) ∨
          ∃ γ ∈ Αs, BC.LftLe Γs (BC.LftVar.toFree? β) γ := by
        rcases hside with hs' | hs' | hs'
        · cases hs'
        · exact .inl hs'
        · exact .inr hs'
      exact .shrBorrowDeadRight h1 hdb
        (hfX.retargetOr (.inr (BC.LftSet.retarget_insert_side hside' (Finset.Subset.refl _))))
        (compat_shrLoan_left_m73D hc)
  | bot h0 h1 hf hc hwb =>
      subst h0
      have hh := hf.forgetHead hD hw
      simp only [BC.ForgetHead] at hh
      obtain ⟨hside, hfX, -⟩ := hh
      have hside' : BC.LftDead Γs (BC.LftVar.toFree? β) ∨
          ∃ γ ∈ Αs, BC.LftLe Γs (BC.LftVar.toFree? β) γ := by
        rcases hside with hs' | hs' | hs'
        · cases hs'
        · exact .inl hs'
        · exact .inr hs'
      exact .bot rfl h1
        (hfX.retargetOr (.inr (BC.LftSet.retarget_insert_side hside' (Finset.Subset.refl _))))
        (BC.Compat.trans hc (BC.Compat.shrLoan rfl (BC.Compat.reflOld rfl))) hwb
  | @mutLoanRight _ _ _ _ α τ₀ τ₁ h0 h1 hsub =>
      subst h0
      subst h1
      exact .mutLoanRight rfl rfl
        (ih' τ₁ (by simp only [BC.Ty.mutLoan.sizeOf_spec]; omega) Γs Αs hsub)
  | @mutLoanRightForget _ _ _ _ α τ₀ τ₁ h0 h1 hsub hf =>
      subst h0
      subst h1
      have hh := hf.forgetHead hD hw
      simp only [BC.ForgetHead] at hh
      exact .mutLoanRightForget rfl rfl
        (ih' τ₁ (by simp only [BC.Ty.mutLoan.sizeOf_spec]; omega) (Γs.killOpt α) Αs hsub)
        (hh.2.1.retargetOr (.inl rfl))
  | @shrLoanRight _ _ _ _ α τ₀ τ₁ h0 h1 hsub =>
      subst h0
      subst h1
      exact .shrLoanRight rfl rfl
        (ih' τ₁ (by simp only [BC.Ty.shrLoan.sizeOf_spec]; omega) Γs _ hsub)
  | @resLoanRight _ _ _ _ α β' τ_p τ_c τ_f h1 hda hpc hcf hsub hwp hwc =>
      subst h1
      have hα := sizeOf_opt_pos_m73D (α >>= fun x => pure (BC.LftVar.free x))
      exact .resLoanRight rfl hda hpc hcf
        (ih' _ (by simp only [BC.Ty.mutLoan.sizeOf_spec, BC.Ty.resLoan.sizeOf_spec]; omega)
          Γs Αs hsub) hwp hwc
  | @resBorrowRight _ _ _ _ α β' τ_p τ_f h1 hsub hwf =>
      subst h1
      have hα := sizeOf_opt_pos_m73D (α >>= fun x => pure (BC.LftVar.free x))
      exact .resBorrowRight rfl
        (ih' _ (by simp only [BC.Ty.mutBorrow.sizeOf_spec, BC.Ty.resBorrow.sizeOf_spec]; omega)
          Γs Αs hsub) hwf
  | literalValue h0 | symbolicElim h0 | symbolicSubtype h0 | ifThenElse h0 | symbolicLeft h0
  | mutBorrow h0 | shrBorrow h0 | mutLoan h0 | resLoan h0 | resBorrow h0 | resLoanLeft h0
  | resBorrowLeft h0 | box h0 | tuple h0 | mutLoanDeadLeft h0 | adt h0
  | cons h0 | consAdt _ h0 | adtStruct _ h0 | adtStructAdt _ h0 | fnPtr h0 | variants h0
  | consVariants h0 | variantsAdt h0 | adtVariants h0 | variantsStruct h0 | variantsCons h0 =>
      cases h0

/-! ## The local composite: measure-neutral rewrites, then a row -/

/-- Proof-only (round m78A): **a measure-neutral rewrite step** — a restricted rewrite
    (`Env.RealStepClass_m75D.rewriteK`'s data) keeping the three components of
    `Env.realLt3_m72D`. Local stand-in for the official composite of round m76D (adapter at the
    merge). -/
def Env.NeutralStep_m78A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  ∃ (N u : Value), Env.FoldFieldRewrite D Δ Γ N u Ω Ω' ∧
    (∀ {R : PathElems} {y : Value}, Read u R y →
      ((∀ ℓ a₀ a p0 p w, y ≠ .mutBorrow ℓ a₀ a p0 p w) ∧
        (∀ ℓ a₀ t₀ a t, y ≠ .shrBorrow ℓ a₀ t₀ a t)) ∨ ∃ R', Read N R' y) ∧
    (∀ {Γa : BC.LftCtx},
      (N.AnchorsDead Γa → u.AnchorsDead Γa) ∧ (N.AnchorsContained Γa → u.AnchorsContained Γa)) ∧
    N.ResKept u ∧ Value.MbFoldBack_m119D N u ∧ Ω'.openMbCount = Ω.openMbCount ∧
    Ω'.rlTrueCount = Ω.rlTrueCount ∧ Env.openNodes_m72D Ω' = Env.openNodes_m72D Ω ∧
    (Env.FoldedFieldsAtEmpty D Δ Γ [] Ω → Env.StepFF_m490B D Δ Γ Ω Ω')

/-- A measure-neutral step is a restricted REAL step. -/
theorem Env.NeutralStep_m78A.toClass {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.NeutralStep_m78A D Δ Γ Ω Ω') : Env.RealStepClass_m75D D Δ Γ Ω Ω' := by
  obtain ⟨N, u, hfr, hxr, hanc, hkept, hmb, -, -, -, hF⟩ := h
  exact .rewriteK hfr hxr hanc hkept hmb hF

/-- Proof-only (round m78A): **a row after measure-neutral rewrites** (the goal of case (i)). -/
def Env.RowAtC_m78A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∃ Ω₁, Relation.ReflTransGen (Env.NeutralStep_m78A D Δ Γ) Ω Ω₁ ∧ Env.RowAt_m73D D Δ Γ Ω₁

/-- A row is a composite row. -/
theorem Env.RowAt_m73D.toC_m78A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.RowAt_m73D D Δ Γ Ω) : Env.RowAtC_m78A D Δ Γ Ω :=
  ⟨Ω, .refl, h⟩

/-- **The reservation fields with composite rows** (round m78A): `resHold` and `resNode` in the
    composite form, from the narrowed open cases with composite goals. -/
theorem Env.resFieldsC_m78A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    (hres : Env.ResOpenInAll_m78A D Δ Γ Ω (Env.RowAtC_m78A D Δ Γ Ω))
    (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value)
    (ha : a ∈ Ω.hidden) (hla : ¬ F.root.LandedAt D Ω P a) (hun : u.LandNode_m62D a)
    (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems) (π : List HStep_m61D)
    (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx)
    (hst : Env.DescState_m73D D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (hh : N.HoldsLiveRes) : Env.RowAtC_m78A D Δ Γ Ω :=
  Env.resOfDesc_m78A hs F Env.RowAt_m73D.toC_m78A
    ((hres i F P a u ha hla hun).toResOpen hs hun) hla hun R R' N Rrest π t Αn Γw hst hh


end BorrowCheck.LLBCA

end
