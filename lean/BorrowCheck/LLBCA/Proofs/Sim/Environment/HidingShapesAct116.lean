module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesIdx113Pass

@[expose] public section

/-! # `act`: the hide inside the content, the guard at `∅`, the reader-free case (round m116C)

Proof-only. `reports/bc3-wC-m116.md`, rounds A1 / A2b of `reports/bc3-wC-m109.md`.

The field `act` of the realization pass (`Env.ActOpen_m102D`) is asked at a reservation-mode state
whose node is a live reservation `RL(true, ℓ, α₀, α, τ_p, v_c, …)` related to the target by
Subtype-ReservedLoan-Activate at the non-empty filtered index `Α' = filterLe α Αn`
(`v_c.toBC ≤ e` there). D-RES needs the same relation at `∅` (its re-check is already the state's
rebuild). This file splits `act`:

* **a covered visible shared loan inside the content** (on a loan spine of `v_c`, covered by the
  content's value index): its hide is a step lowering the order (`Env.actHide_m116C`;
  `Value.LoanSpineAlong false` enters live reserved content, so `Env.realHideShr_ltJ_m97D`
  applies at the fold site of the state);
* **the guard already holds at `∅`**: D-RES (`Env.actDRes_m116C`);
* **the derivation's filtered index covers no more than the content's value index, and the content
  has no covered index reader in a stored type or a nested fold** (`Value.UncHyp_m91D`, corners c2
  and c3 of round m91D): its view has no covered index reader at `Α'` (`Value.unc_m91D`,
  `BC.Ty.Unc_m87D.mono_m91D`), so the guard replays at `∅` (`BC.SubtypeTF.replayAllWF_m91D`,
  under the two BC replay hypotheses `BC.ForgetReplayStruct_m101C`, `BC.CoreReplayWF_m91D`), and
  D-RES applies (`Env.actUnc_m116C`);
* the rest is the narrowed hypothesis `Env.ActRes_m116C` (`Env.ActRes_m116C.toAct_m116C`).

This answers the question of round m109C on round A1 ("what does the composite owe after the hides:
`v_c'.toBC ≤ e` at `∅`"): after the hides it is owed only when the content's index is not aligned
with the derivation's (a lengthened or a target-only loan above the reservation: rounds A1 / A2b)
or when a covered index reader sits in a stored type or a nested fold of the content (type-level
hide H3, innermost-first unfold). -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## Loan spines compose -/

/-- One step of a loan spine with another continuation below the same child. -/
theorem Value.LoanSpineAlong.cons_m116C {act : Bool} {v c : Value} {e : PathElem}
    {Q Q' : PathElems} (h : v.LoanSpineAlong act (e :: Q)) (hc : v.childAt e = some c)
    (h' : c.LoanSpineAlong act Q') : v.LoanSpineAlong act (e :: Q') := by
  cases v with
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          exact ⟨c, hc, h'⟩
      | _ => exact h.elim
  | box w =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h'
      | _ => exact h.elim
  | mutBorrow _ _ _ _ _ w =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h'
      | _ => exact h.elim
  | adt T n cons hd τs vs ηs ζ φ =>
      cases cons with
      | true =>
          cases e with
          | field i =>
              simp only [Value.childAt] at hc
              exact ⟨c, hc, h'⟩
          | _ => exact h.elim
      | false => simp [Value.LoanSpineAlong] at h
  | variants T n τs vs V =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          exact ⟨c, hc, h'⟩
      | _ => exact h.elim
  | fakeMutLoan _ w =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h'
      | _ => exact h.elim
  | shrLoan _ _ _ w =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h'
      | _ => exact h.elim
  | resLoan res _ _ _ _ w _ _ _ _ _ =>
      cases res with
      | true =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact h'
          | _ => exact h.elim
      | false => simp [Value.LoanSpineAlong] at h
  | ifThenElse _ _ w _ _ =>
      cases e with
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact h'
      | _ => exact h.elim
  | activatedResBorrow _ _ _ _ w =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ⟨h.1, h'⟩
      | _ => exact h.elim
  | activatedResLoan _ _ _ _ _ w =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ⟨h.1, h'⟩
      | _ => exact h.elim
  | _ => simp [Value.LoanSpineAlong] at h

/-- **A loan spine to a node, then a loan spine below it, is a loan spine.** -/
theorem Value.LoanSpineAlong.append_m116C {act : Bool} :
    ∀ (R : PathElems) {v x : Value} {P : PathElems}, v.LoanSpineAlong act R → Read v R x →
      x.LoanSpineAlong act P → v.LoanSpineAlong act (R ++ P)
  | [], v, x, P, _, hr, hx => by
      cases Read.det hr (.base rfl rfl)
      exact hx
  | e :: R, _, _, _, h, hr, hx => by
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      exact h.cons_m116C hc (Value.LoanSpineAlong.append_m116C R (h.child hc).1 hcr hx)

/-! ## The content's index -/

/-- The content's value index of a reservation read on a loan path of a fold site's field is the
    node's value index filtered at the initial lifetime. -/
theorem Env.FoldSite_m73D.valIdx_resContent_m116C {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (F : Env.FoldSite_m73D D Ω i) {R : PathElems} {res : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_l : List BC.Ty} {v_c : Value} {vis : Bool}
    (hread : Read F.fld R (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)) :
    F.valIdx_m113C (Γ := Γ) (R ++ [.loan]) =
      BC.LftSet.filterLe (Env.hctx Γ Ω) (some α₀) (F.valIdx_m113C (Γ := Γ) R) := by
  simp only [Env.FoldSite_m73D.valIdx_m113C]
  rw [Value.alphaAt_append hread]
  rfl

/-- The value index below the content of the reservation, along a path of the content. -/
theorem Env.FoldSite_m73D.valIdx_resBelow_m116C {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (F : Env.FoldSite_m73D D Ω i) {R : PathElems} {res : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_l : List BC.Ty} {v_c : Value} {vis : Bool}
    (hread : Read F.fld R (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)) (P₁ : PathElems) :
    Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ F.root F.Q₀) F.fld
        (R ++ .loan :: P₁) =
      Value.alphaAt (Env.hctx Γ Ω) (F.valIdx_m113C (Γ := Γ) (R ++ [.loan])) v_c P₁ := by
  have hrc : Read F.fld (R ++ [.loan]) v_c :=
    hread.append (Read.cons_iff.mpr ⟨v_c, rfl, .base rfl rfl⟩)
  rw [show R ++ .loan :: P₁ = (R ++ [.loan]) ++ P₁ by simp, Value.alphaAt_append hrc]

/-- The content of a live reservation read on a loan path of a fold site's field is well formed
    at the content's value index. -/
theorem Env.resContentWf_m116C {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {R : PathElems}
    {R' : BC.PathElems} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f : BC.Ty} {τs_l : List BC.Ty} {v_c : Value} {vis : Bool}
    (hpath : F.fld.SLPathB_m82A b R R')
    (hread : Read F.fld R (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)) :
    v_c.WellFormed D Δ (Env.hctx Γ Ω) (F.valIdx_m113C (Γ := Γ) (R ++ [.loan])) := by
  obtain ⟨hnwf, -⟩ := Env.nestedNodeL_wf_m104D hs F.hget F.hQ F.hrK F.hk hpath.loanSpine hread
  rw [F.valIdx_resContent_m116C hread]
  unfold Value.WellFormed at hnwf
  exact hnwf.2.2.2.1

/-! ## The three proved cases -/

/-- Proof-only (round m116C): **a covered visible shared loan inside the content** of a
    reservation: on a loan spine `P` of the content `v_c`, a visible shared loan whose lifetime is
    below a live member of the content's value index there. -/
def Env.CoveredShrRes_m116C (Γh : BC.LftCtx) (A : BC.LftSet) (v_c : Value) : Prop :=
  ∃ (P : PathElems) (ℓ : LoanId) (α : Option Lifetime) (w : Value),
    v_c.LoanSpineAlong false P ∧ Read v_c P (.shrLoan true ℓ α w) ∧
    ∃ γ ∈ Value.alphaAt Γh A v_c P, BC.LftLe Γh α γ ∧ ¬ BC.LftDead Γh γ

/-- **The hide inside reserved content** (proved, round m116C): a covered visible shared loan
    inside the content of a live reservation read on a loan path of a fold site's field is hidden
    by a step lowering `Env.lt6_m97D` (`Env.realHideShr_ltJ_m97D` at the fold site). -/
theorem Env.actHide_m116C {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {R : PathElems}
    {R' : BC.PathElems} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f : BC.Ty} {τs_l : List BC.Ty} {v_c : Value} {vis : Bool}
    (hpath : F.fld.SLPathB_m82A b R R')
    (hread : Read F.fld R (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))
    (hcs : Env.CoveredShrRes_m116C (Env.hctx Γ Ω) (F.valIdx_m113C (Γ := Γ) (R ++ [.loan])) v_c) :
    Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω := by
  obtain ⟨P₁, ℓ', α', w, hP₁, hr₁, hγ⟩ := hcs
  have hrd : Read F.fld (R ++ .loan :: P₁) (.shrLoan true ℓ' α' w) :=
    hread.append (Read.cons_iff.mpr ⟨v_c, rfl, hr₁⟩)
  have hres : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).LoanSpineAlong false
      (.loan :: P₁) := hP₁
  have hsp : F.fld.LoanSpineAlong false (R ++ .loan :: P₁) :=
    Value.LoanSpineAlong.append_m116C R hpath.loanSpine hread hres
  rw [← F.valIdx_resBelow_m116C hread P₁] at hγ
  exact Env.realHideShr_ltJ_m97D hs F.hcur F.hget F.hQ F.hrK F.hk hsp hrd hγ

/-- **The D-RES data from the guard at `∅`** (proved; round m74D's
    `Env.resLeftReady_of_chain_m74D` with the guard given at `∅` instead of through a chain). -/
theorem Env.resLeftReady_of_guard_m116C {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hD : D.WellFormed) {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty}
    {τs_l : List BC.Ty} {v_c : Value} {vis : Bool}
    (hVwf : (BC.Ty.resLoan α τ_p v_c.toBC β (latestFuture τ_f τs_l)).WellFormed D Δ.toBC)
    (hvis : vis = false → BC.LftDead (Env.hctx Γ Ω) β) {Αn : BC.LftSet} {t e : BC.Ty}
    (hrel : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v_c.toBC e) (hce : BC.Compat D v_c.toBC e)
    (hfg : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τ_p e))
    (hcont : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (.mutLoan β (latestFuture τ_f τs_l)) t) :
    Env.ResLeftReady_m74D D Δ Γ Ω (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) t Αn := by
  obtain ⟨hpc, -, hwp, hwc, hwf, -, hβc⟩ := BC.Ty.WellFormed.resLoan_iff.mp hVwf
  have hX : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn
      (Value.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l).toBC t := by
    cases vis with
    | true =>
        rw [Value.resLoan_flip_toBC_frf]
        exact hcont
    | false =>
        simp only [Value.toBC]
        exact deadLoanPeel_m74D hD (BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hwf, hβc⟩) _ _ rfl _ _
          (hvis rfl) hcont
  have hM0 : (BC.Ty.mutBorrow none τ_p v_c.toBC).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hpc, hwp, hwc, by simp [BC.LftVar.ClosedIn]⟩
  have hcomp : BC.Compat D (.mutBorrow none τ_p v_c.toBC) (.mutBorrow none τ_p e) :=
    .mutBorrow (α := none) (β := none) rfl rfl (BC.Compat.reflOld rfl) hce
  exact ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, e, rfl, hrel,
    (BC.Compat.wellFormedL_iff hD hcomp hM0.closed).mp hM0.toL,
    (BC.Compat.closed_iff hD hcomp).mp hM0.closed, hfg, hX⟩

/-- **Activate with the guard at `∅`** (proved, round m116C): at a reservation-mode state of
    either kind whose node is a live reservation with `mut_loan β F ≤ t` at `Αn`, the guard
    `v_c.toBC ≤ e` at `∅` (with `Compat` and the forgettability of `&∅ mut (τ_p | e)`) gives
    D-RES, a decrease of `Env.lt6_m97D`. -/
theorem Env.actDRes_m116C {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {Rrest : PathElems}
    {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f e : BC.Ty} {τs_l : List BC.Ty}
    {v_c : Value} {vis : Bool}
    (hst : Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R'
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) Rrest π t Αn Γw)
    (hrel : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v_c.toBC e) (hce : BC.Compat D v_c.toBC e)
    (hfg : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τ_p e))
    (hcont : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (.mutLoan β (latestFuture τ_f τs_l)) t) :
    Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω := by
  have hVwf := hst.viewWf hs
  simp only [Value.toBC] at hVwf
  obtain ⟨Α, hwfN⟩ := hst.nodeWf hs
  simp only [Value.WellFormed] at hwfN
  obtain ⟨-, -, -, -, -, -, -, -, hvis, -⟩ := hwfN
  exact (Env.resRowDResB_m102D hs F hst (Env.resLeftReady_of_guard_m116C hs.1.declsWf hVwf hvis
    hrel hce hfg hcont)).decL_m104D Env.lt6_m97D.rowLt hs

/-- **The guard replays at `∅` when the content has no covered index reader** (proved, round
    m116C, from the two BC replay hypotheses): `v_c.toBC ≤ e` at `Α'` and no covered reader of the
    index at `Α'` on `v_c.toBC` give `v_c.toBC ≤ e` at `∅` (`BC.SubtypeTF.replayAllWF_m91D`). -/
theorem Env.actGuardReplay_m116C {Δ : TyVarCtx} {Γh : BC.LftCtx} (hD : D.WellFormed)
    (hA : BC.ForgetReplayStruct_m101C D Δ.toBC) (hS : BC.CoreReplayWF_m91D D Δ.toBC)
    {Α' : BC.LftSet} {c e : BC.Ty} (hw : c.WellFormed D Δ.toBC)
    (hrel : BC.Subtype D Δ.toBC Γh Α' c e) (hU : BC.Ty.Unc_m87D D Γh Α' c) :
    BC.Subtype D Δ.toBC Γh ∅ c e :=
  ((BC.Subtype.toTransFree hD hw hrel).replayAllWF_m91D hD
    (BC.forgetReplayWF_of_struct_m101C hD hA) hS hU hw ∅).toSubtype

/-- **Activate in the reader-free case** (proved, round m116C, from the two BC replay
    hypotheses): if the derivation's filtered index `Α'` covers no more than the content's value
    index (`BC.LftSet.CovSub_m91D`) and the content satisfies the hypotheses of the value
    induction (`Value.UncHyp_m91D`: no covered visible shared loan on its loan spines, no covered
    reader in a stored type or a nested fold), the guard holds at `∅` and D-RES applies. -/
theorem Env.actUnc_m116C {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (hA : BC.ForgetReplayStruct_m101C D Δ.toBC)
    (hS : BC.CoreReplayWF_m91D D Δ.toBC) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {Rrest : PathElems}
    {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f e : BC.Ty} {τs_l : List BC.Ty}
    {v_c : Value} {vis : Bool}
    (hst : Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R'
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) Rrest π t Αn Γw)
    (hrel : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn)
      v_c.toBC e)
    (hce : BC.Compat D v_c.toBC e)
    (hfg : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τ_p e))
    (hcont : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (.mutLoan β (latestFuture τ_f τs_l)) t)
    (hcov : BC.LftSet.CovSub_m91D (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn)
      (F.valIdx_m113C (Γ := Γ) (R ++ [.loan])))
    (hU : Value.UncHyp_m91D D (Env.hctx Γ Ω) (F.valIdx_m113C (Γ := Γ) (R ++ [.loan])) v_c) :
    Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω := by
  have hD : D.WellFormed := hs.1.declsWf
  have hVwf := hst.viewWf hs
  simp only [Value.toBC] at hVwf
  obtain ⟨-, -, -, hwc, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hVwf
  have hwfc := Env.resContentWf_m116C hs F hst.1 hst.2.1
  have hUv : BC.Ty.Unc_m87D D (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn) v_c.toBC :=
    Value.unc_m91D _ v_c rfl _ false hwfc hU _ hcov
  exact Env.actDRes_m116C hs F hst (Env.actGuardReplay_m116C hD hA hS hwc hrel hUv) hce hfg hcont

/-! ## The narrowed hypothesis -/

/-- Proof-only (round m116C): **`act` where none of the proved cases applies** (a definition; not
    proved): round m102D's `Env.ActOpen_m102D` at the order `Env.lt6_m97D`, asked only when
    * the guard does NOT already hold at `∅` (else D-RES, `Env.actDRes_m116C`);
    * the content has NO covered visible shared loan on its loan spines (else the hide,
      `Env.actHide_m116C`);
    * NOT both: the derivation's filtered index `filterLe α Αn` covers no more than the content's
      value index, and the content has no covered reader in a stored type or a nested fold
      (`Value.UncHyp_m91D`; else the guard replays at `∅`, `Env.actUnc_m116C`).

    So one of two gaps is present: (i) **alignment** — a member of `filterLe α Αn` covers a live
    lifetime that the content's value index does not: the derivation sees a shared loan above the
    reservation that the value does not have (target-only, crate R-ACT: materialize, round A2b,
    `Env.realMaterializeShr_step_m111C`) or has at a shorter lifetime (crate O1ACT: lengthen,
    round A1, `Env.realLengthenShr_m101C`); after the composite the hides of this file apply;
    (ii) **a covered reader in a stored type or a nested fold of the content** (corners c2 / c3 of
    round m91D): the type-level hide (plan item H3) or the innermost-first unfold.

    Verdict: TRUE-argued (crates O1ACT / R-ACT of rounds m101C / m109C for (i); m109C cp. 6 (3b),
    (3c) for (ii)); not mechanized: (i) needs the alignment descent from the fold site to the
    reservation (the state does not record which loans above the node the derivation typed
    longer or target-only), (ii) the type-level hide. -/
def Env.ActRes_m116C (b : Bool) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value) : Prop :=
  ∀ (R : PathElems) (R' : BC.PathElems) (Rrest : PathElems) (π : List HStep_m61D)
    (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p : BC.Ty) (v_c : Value) (vis : Bool) (β₀ : Lifetime)
    (β : Option Lifetime) (τ_f : BC.Ty) (τs_l : List BC.Ty) (e : BC.Ty),
    Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R'
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) Rrest π t Αn Γw →
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn) v_c.toBC e →
    BC.Compat D v_c.toBC e →
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τ_p e) →
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (.mutLoan β (latestFuture τ_f τs_l)) t →
    BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn ≠ ∅ →
    ¬ BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v_c.toBC e →
    ¬ Env.CoveredShrRes_m116C (Env.hctx Γ Ω) (F.valIdx_m113C (Γ := Γ) (R ++ [.loan])) v_c →
    ¬ (BC.LftSet.CovSub_m91D (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn)
        (F.valIdx_m113C (Γ := Γ) (R ++ [.loan])) ∧
      Value.UncHyp_m91D D (Env.hctx Γ Ω) (F.valIdx_m113C (Γ := Γ) (R ++ [.loan])) v_c) →
    Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω

/-- **`act` from its narrowed part** (proved, round m116C, from the two BC replay hypotheses):
    the guard at `∅` (D-RES), a covered visible loan in the content (the hide), the reader-free
    aligned case (the replay, then D-RES); otherwise `Env.ActRes_m116C`. -/
theorem Env.ActRes_m116C.toAct_m116C {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} (hs : Env.RealState_m68D D Δ Γ Ω) (hA : BC.ForgetReplayStruct_m101C D Δ.toBC)
    (hS : BC.CoreReplayWF_m91D D Δ.toBC) {F : Env.FoldSite_m73D D Ω i} {P : PathElems}
    {a : Lifetime} {u : Value} (h : Env.ActRes_m116C b D Δ Γ Ω i F P a u) :
    Env.ActOpen_m102D b (Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω) D Δ Γ Ω i F P a u := by
  intro R R' Rrest π t Αn Γw ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l e hst hrel hce hfg hcont hne
  by_cases h0 : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v_c.toBC e
  · exact Env.actDRes_m116C hs F hst h0 hce hfg hcont
  · by_cases hcs : Env.CoveredShrRes_m116C (Env.hctx Γ Ω)
        (F.valIdx_m113C (Γ := Γ) (R ++ [.loan])) v_c
    · exact Env.actHide_m116C hs F hst.1 hst.2.1 hcs
    · by_cases hal : BC.LftSet.CovSub_m91D (Env.hctx Γ Ω)
          (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn) (F.valIdx_m113C (Γ := Γ) (R ++ [.loan])) ∧
        Value.UncHyp_m91D D (Env.hctx Γ Ω) (F.valIdx_m113C (Γ := Γ) (R ++ [.loan])) v_c
      · exact Env.actUnc_m116C hs hA hS F hst hrel hce hfg hcont hal.1 hal.2
      · exact h R R' Rrest π t Αn Γw ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l e hst hrel hce hfg hcont
          hne h0 hcs hal

/-- Round m111C's `act` (the old field) gives the narrowed one (proved): it asks less. -/
theorem Env.ActOpen_m102D.toRes_m116C {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {F : Env.FoldSite_m73D D Ω i} {P : PathElems} {a : Lifetime} {u : Value}
    (h : Env.ActOpen_m102D b (Env.RealDecL_m89A D Δ Γ Env.lt6_m97D Ω) D Δ Γ Ω i F P a u) :
    Env.ActRes_m116C b D Δ Γ Ω i F P a u :=
  fun R R' Rrest π t Αn Γw ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l e hst hrel hce hfg hcont hne _ _ _ =>
    h R R' Rrest π t Αn Γw ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l e hst hrel hce hfg hcont hne

end BorrowCheck.LLBCA

end
