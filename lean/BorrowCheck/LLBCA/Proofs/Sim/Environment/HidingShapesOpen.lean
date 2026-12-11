module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesDescent

@[expose] public section

/-! # The open cases of the descent (round m74D)

`reports/bc3-wD-m74.md`. Round m73D reduced the selection obligation `Env.DropSelect_m72D` to four
open cases (`Env.DropOpen_m73D`: `fold`, `res`, `vmlSelf`, `drOther`). This file closes
`drOther` — Subtype-MutableBorrow-Dead-Right / -SharedBorrow-Dead-Right relating a conditional
value whose view has a borrow shape to a dead borrow type — and shows `vmlSelf` vacuous
(`loanReflect_m74D`: every non-`⊥` supertype of the subject's own loan view reflects its
lifetime), proves the part of `res` where the live reservation's relation is a chain of
one-sided target rules ending in ReservedLoan-Activate at an empty filtered index (D-RES; crates
R1, R2: `ResChain_m74D`, `Env.descResChain_m74D`), and states the hidden phase of REAL from what
remains (`Env.DropOpenR_m74D`: `fold`, `resHold`, `resNode`; `Env.hiddenPhase_of_openR_m74D`).

**`drOther`.** Below a Dead-Right conditional, the subject's spine passes conditionals, fake
loans and shared loans (all forgettable at `inside = false`, so fake loans are dead and visible
shared loans dead or subsumed; no live reservation, since `HoldsLiveRes` is transparent through
them) until it reaches either a mutable borrow or the landing node. At a mutable borrow, the
DEAD-RIGHT-F step with the target `&β mut (⊥τ'_p | ⊥τ'_p)` (`β`, `τ'_p` from the conditional's dead
target) is a row: the target is forgettable at `false`, so the conditional with the borrow
replaced is again forgettable and of the same shape, hence a subtype of the dead target by
Dead-Right, and the field re-checks (`Env.DRMode_m74D`: the field typing is rebuilt for every
forgettable, well-formed replacement of the same shape). At the landing node, the loan is
forgettable at `false`, hence dead, so the hidden subject's lifetime would be dead in `Γ^Ω`,
where hidden lifetimes are live: a contradiction. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## Generic facts -/

/-- A hidden lifetime is live in `Γ^Ω`. -/
theorem not_dead_hidden_m74D {Γ : BC.LftCtx} {Ω : Env} {a : Lifetime} (ha : a ∈ Ω.hidden)
    (hd : BC.LftDead (Env.hctx Γ Ω) (some a)) : False := by
  cases hd with
  | dead he hl =>
      cases he
      apply hl
      simp only [Env.hctx]
      exact Finset.mem_union_right _ (List.mem_toFinset.mpr ha)
  | emptyDead he => cases he

/-- **DEAD-RIGHT-F at a descent node with a re-check at its own target** (round m74D): as
    `Env.descRowDR_m73D`, but the field only needs to re-check with the borrow's view replaced by
    the target itself (which is all a DEAD-RIGHT-F instance asks). -/
theorem Env.descRowDR0_m74D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (F : Env.FoldSite_m73D D Ω i) {R : PathElems} {R' : BC.PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {β : Option Lifetime} {τ'_p τ'_c : BC.Ty} {Αn : BC.LftSet}
    (hpath : F.fld.SLPathFP R R') (hread : Read F.fld R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hβ : BC.LftDead (Env.hctx Γ Ω) β)
    (hτw : (BC.Ty.mutBorrow β τ'_p τ'_c).WellFormed D Δ.toBC)
    (hτv : BC.Ty.ValidLifetimes (Env.hctx Γ Ω) (.mutBorrow β τ'_p τ'_c))
    (hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false (.mutBorrow α τ_p w.toBC))
    (hcomp : BC.Compat D (.mutBorrow α τ_p w.toBC) (.mutBorrow β τ'_p τ'_c))
    (hreb : ∀ σ', BC.Ty.LoanReplaceFP F.fld.toBC R' (.mutBorrow α τ_p w.toBC)
      (.mutBorrow β τ'_p τ'_c) σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (F.ΑD Δ Γ) σ' F.τk) :
    Env.RowAt_m73D D Δ Γ Ω := by
  refine ⟨i, F.hcur, .inl (.inl ⟨_, F.x, F.root, F.Q₀, F.T, F.n, F.αs, F.θ₀, F.τs, F.vs, F.ηs,
    F.φ, F.k, F.hk, R, R', ℓ, α₀, α, τ_p_0, τ_p, w, β, τ'_p, τ'_c, Αn, rfl, F.hget, F.hQ, F.hrK,
    hpath, hread, hβ, hτw, hτv, hfB, hcomp, fun σ' hrep T_d' hT' hk'' => ?_⟩)⟩
  cases F.hT.unique hT'
  exact (hreb σ' hrep).toSubtype

/-- **DEAD-RIGHT-F at a descent node of either kind, re-checked at its own target** (round
    m82A): `Env.descRowDR0_m74D` for kind `false`, the restricted rewrite inside reserved content
    (`Env.descRowDRR_m82A`) for kind `true`. -/
theorem Env.descRowDR0B_m82A {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω)
    (F : Env.FoldSite_m73D D Ω i) {R : PathElems} {R' : BC.PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {β : Option Lifetime} {τ'_p τ'_c : BC.Ty} {Αn : BC.LftSet}
    (hpath : F.fld.SLPathB_m82A b R R') (hread : Read F.fld R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hβ : BC.LftDead (Env.hctx Γ Ω) β)
    (hτw : (BC.Ty.mutBorrow β τ'_p τ'_c).WellFormed D Δ.toBC)
    (hτv : BC.Ty.ValidLifetimes (Env.hctx Γ Ω) (.mutBorrow β τ'_p τ'_c))
    (hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false (.mutBorrow α τ_p w.toBC))
    (hcomp : BC.Compat D (.mutBorrow α τ_p w.toBC) (.mutBorrow β τ'_p τ'_c))
    (hreb : ∀ σ', BC.Ty.LoanReplaceB_m82A b F.fld.toBC R' (.mutBorrow α τ_p w.toBC)
      (.mutBorrow β τ'_p τ'_c) σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (F.ΑD Δ Γ) σ' F.τk) :
    Env.GoalB_m82A b D Δ Γ Ω := by
  cases b with
  | false => exact Env.descRowDR0_m74D F hpath hread hβ hτw hτv hfB hcomp hreb
  | true => exact .inr (Env.descRowDRR_m82A hs F hpath hread hβ hτw hτv hfB hcomp hreb)

/-! ## The Dead-Right mode of the descent -/

/-- Proof-only (round m74D; round m82A: of kind `b`): **the Dead-Right mode** at the node `V` of the field of the fold site
    `F` (loan path `R`, BC path `R'`), below a node related to the dead borrow type `t` by
    Dead-Right: `V` holds no live reservation, its view is forgettable at `inside = false` (index
    `Α'`) and has `t`'s shape, and the field typing is rebuilt for every replacement of `V`'s view
    that is forgettable at `false`, well formed and of the same shape. -/
def Env.DRModeB_m82A (b : Bool) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat)
    (F : Env.FoldSite_m73D D Ω i) (t : BC.Ty) (V : Value) (R : PathElems) (R' : BC.PathElems)
    (Α' : BC.LftSet) : Prop :=
  F.fld.SLPathB_m82A b R R' ∧ Read F.fld R V ∧ ¬ V.HoldsLiveRes ∧
  BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false V.toBC ∧ V.toBC.shape = t.shape ∧
  ∀ T σ', BC.Ty.LoanReplaceB_m82A b F.fld.toBC R' V.toBC T σ' →
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false T → T.WellFormed D Δ.toBC →
    T.shape = V.toBC.shape →
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (F.ΑD Δ Γ) σ' F.τk

namespace Env.DRModeB_m82A

variable {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
  {F : Env.FoldSite_m73D D Ω i} {t : BC.Ty} {V : Value} {R : PathElems} {R' : BC.PathElems} {Α' : BC.LftSet}

/-- The node's view is well formed. -/
theorem wf (hs : Env.RealState_m68D D Δ Γ Ω) (h : Env.DRModeB_m82A b D Δ Γ Ω i F t V R R' Α') :
    V.toBC.WellFormed D Δ.toBC :=
  (h.1.read_toBC h.2.1).wellFormed (Env.field_toBC_wf_m69D hs.1 F.hget F.hQ F.hrK F.hk)

/-- **The Dead-Right mode moves to a child** `V'` (path element `e`, BC path `S'` of `V`'s view
    `sV`): the child holds no live reservation, is forgettable at `false` (index `Α''`), has `V`'s
    shape, and every forgettable, well-formed, same-shape replacement of the child gives a
    forgettable, well-formed, same-shape replacement of `V`. -/
theorem child (h : Env.DRModeB_m82A b D Δ Γ Ω i F t V R R' Α') {e : PathElem}
    {S' : BC.PathElems} {V' : Value} {sV : BC.Ty} {Α'' : BC.LftSet}
    (hc : V.childAt e = some V') (hpe : V.SLPathFP [e] S') (hnr : ¬ V'.HoldsLiveRes)
    (hN : V.toBC = sV) (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' false V'.toBC)
    (hsh : V'.toBC.shape = sV.shape)
    (hstep : ∀ T s', BC.Ty.LoanReplaceFP sV S' V'.toBC T s' →
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' false T → T.WellFormed D Δ.toBC →
      T.shape = V'.toBC.shape →
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false s' ∧ s'.WellFormed D Δ.toBC ∧
        s'.shape = sV.shape) :
    Env.DRModeB_m82A b D Δ Γ Ω i F t V' (R ++ [e]) (R' ++ S') Α'' := by
  obtain ⟨hpath, hread, -, -, hsV, hreb⟩ := h
  subst hN
  refine ⟨hpath.append_m73D hread hpe, hread.append (Read.cons_iff.mpr ⟨V', hc, .base rfl rfl⟩),
    hnr, hf, hsh.trans hsV, fun T σ' hr hT hTw hTs => ?_⟩
  obtain ⟨s₁, hr₁, hr₂⟩ := BC.Ty.LoanReplaceB_m82A.split_m69D (hpath.read_toBC hread)
    (hpe.read_toBC (Read.cons_iff.mpr ⟨V', hc, .base rfl rfl⟩)) hr
  obtain ⟨h₁, h₂, h₃⟩ := hstep T s₁ hr₁ hT hTw hTs
  exact hreb s₁ σ' hr₂ h₁ h₂ h₃

end Env.DRModeB_m82A

/-- The two dead-borrow targets of the Dead-Right rules have a borrow shape. -/
theorem shape_contra_m74D {t : BC.Ty} {sh : BC.Shape}
    (ht : (∃ (β : Option Lifetime) (τ_p τ_c : BC.Ty), t = .mutBorrow β τ_p τ_c) ∨
      ∃ (β : Option Lifetime) (τ : BC.Ty), t = .shrBorrow β τ)
    (hsh : sh = t.shape) (hm : ∀ p c, sh ≠ .mutBorrow p c) (hs : ∀ s, sh ≠ .shrBorrow s) :
    False := by
  rcases ht with ⟨β, τ_p, τ_c, rfl⟩ | ⟨β, τ, rfl⟩
  · simp only [BC.Ty.shape] at hsh
    exact hm _ _ hsh
  · simp only [BC.Ty.shape] at hsh
    exact hs _ hsh

/-- **The Dead-Right mode has a row** (round m74D; round m82A: of kind `b`; round m89A: for any goal
    reached by the DEAD-RIGHT-F hook `hdr`), by induction on the spine path from the node
    to the landing node `u` of a hidden subject: a mutable borrow is a DEAD-RIGHT-F row (target
    `&β mut (⊥τ'_p | ⊥τ'_p)`); conditionals, fake loans and shared loans pass to the child; boxes,
    tuples and ADTs have the wrong shape; live reservations are excluded; the landing node is a
    contradiction (its loan, forgettable at `false`, is dead). -/
theorem Env.drModeC_m89A {b : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i)
    (hdr : Env.DRHook_m89A b G D Δ Γ Ω i F) {a : Lifetime} {u : Value}
    (ha : a ∈ Ω.hidden)
    (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    {t : BC.Ty} (htw : t.WellFormed D Δ.toBC) (htv : t.ValidLifetimes (Env.hctx Γ Ω))
    (ht : (∃ (β : Option Lifetime) (τ_p τ_c : BC.Ty), t = .mutBorrow β τ_p τ_c ∧
        BC.LftDead (Env.hctx Γ Ω) β) ∨
      ∃ (β : Option Lifetime) (τ : BC.Ty), t = .shrBorrow β τ) :
    ∀ {V : Value} {Rrest : PathElems} {π : List HStep_m61D}, SpineTo_m62D V Rrest π u →
      ∀ {R : PathElems} {R' : BC.PathElems} {Α' : BC.LftSet},
      Env.DRModeB_m82A b D Δ Γ Ω i F t V R R' Α' → G := by
  have hD : D.WellFormed := hs.1.declsWf
  have ht' : (∃ (β : Option Lifetime) (τ_p τ_c : BC.Ty), t = .mutBorrow β τ_p τ_c) ∨
      ∃ (β : Option Lifetime) (τ : BC.Ty), t = .shrBorrow β τ :=
    ht.imp (fun ⟨β, τ_p, τ_c, h, _⟩ => ⟨β, τ_p, τ_c, h⟩) id
  intro V Rrest π hsp
  induction hsp with
  | nil =>
      intro R R' Α' h
      have hVwf := h.wf hs
      obtain ⟨-, -, hnr, hf, -, -⟩ := h
      rcases hend (fun h' => hnr h'.holds) with hd | ⟨b, X, hu, hab⟩
      · exact (not_dead_hidden_m74D ha hd).elim
      · rw [hu] at hf hVwf
        have hh := hf.forgetHead hD hVwf
        simp only [BC.ForgetHead, BC.LftVar.toFree?_ofOpt] at hh
        obtain ⟨hdb | hdb, -⟩ := hh
        · cases hdb
        · exact (not_dead_hidden_m74D ha (BC.LftDead.leDead hdb hab)).elim
  | box _ _ =>
      intro R R' Α' h
      exact (shape_contra_m74D ht' h.2.2.2.2.1 (by simp [Value.toBC, BC.Ty.shape])
        (by simp [Value.toBC, BC.Ty.shape])).elim
  | tuple _ _ _ =>
      intro R R' Α' h
      exact (shape_contra_m74D ht' h.2.2.2.2.1 (by simp [Value.toBC, BC.Ty.shape])
        (by simp [Value.toBC, BC.Ty.shape])).elim
  | variants _ _ _ =>
      intro R R' Α' h
      exact (shape_contra_m74D ht' h.2.2.2.2.1 (by simp [Value.toBC, BC.Ty.shape])
        (by simp [Value.toBC, BC.Ty.shape])).elim
  | @adt T n c hd τs vs ηs φ k w _ R₁ π₁ _ _ _ =>
      intro R R' Α' h
      have hsV := h.2.2.2.2.1
      cases c with
      | true =>
          exact (shape_contra_m74D ht' hsV (by simp [Value.toBC, BC.Ty.shape])
            (by simp [Value.toBC, BC.Ty.shape])).elim
      | false =>
          cases hd with
          | none =>
              exact (shape_contra_m74D ht' hsV (by simp [Value.toBC, BC.Ty.shape])
                (by simp [Value.toBC, BC.Ty.shape])).elim
          | some p =>
              obtain ⟨αs, θ⟩ := p
              exact (shape_contra_m74D ht' hsV (by simp [Value.toBC, BC.Ty.shape])
                (by simp [Value.toBC, BC.Ty.shape])).elim
  | resLoan _ _ =>
      intro R R' Α' h
      exact (h.2.2.1 (by simp [Value.HoldsLiveRes])).elim
  | @mutBorrow ℓ α₀ α τp0 τp w _ R₁ π₁ _ _ =>
      intro R R' Α' h
      have hVwf := h.wf hs
      obtain ⟨hpath, hread, -, hf, hsV, hreb⟩ := h
      simp only [Value.toBC] at hf hsV hreb hVwf
      rcases ht with ⟨β, τ_p', τ_c', rfl, hd⟩ | ⟨β, τ, rfl⟩
      · obtain ⟨hpc, hwp, -, hβc⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp htw
        obtain ⟨hβv, -, -⟩ := BC.Ty.ValidLifetimes_mutBorrow.mp htv
        have hTw : (BC.Ty.mutBorrow β (.bot τ_p') (.bot τ_p')).WellFormed D Δ.toBC :=
          BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨BC.Compat.reflOld rfl,
            BC.Ty.WellFormed.bot_iff.mpr hwp, BC.Ty.WellFormed.bot_iff.mpr hwp, hβc⟩
        have hTv : BC.Ty.ValidLifetimes (Env.hctx Γ Ω) (.mutBorrow β (.bot τ_p') (.bot τ_p')) :=
          BC.Ty.ValidLifetimes_mutBorrow.mpr ⟨hβv, by simp, by simp⟩
        have hTf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false
            (.mutBorrow β (.bot τ_p') (.bot τ_p')) :=
          .mutBorrow rfl .refl (.bot rfl)
        have hTs : (BC.Ty.mutBorrow β (.bot τ_p') (.bot τ_p')).shape =
            (BC.Ty.mutBorrow β τ_p' τ_c').shape := by
          simp only [BC.Ty.shape, hpc.toShape]
        exact hdr _ _ _ _ _ _ _ _ _ _ _ _ hpath hread hd hTw hTv hf
          (BC.Compat.ofShape hVwf hTw (hsV.trans hTs.symm))
          (fun σ' hr => hreb _ σ' hr hTf hTw (hTs.trans hsV.symm))
      · simp [BC.Ty.shape] at hsV
  | @fakeMutLoan a₁ w _ R₁ π₁ _ ih =>
      intro R R' Α' h
      have hVwf := h.wf hs
      obtain ⟨-, -, hnr, hf, -, -⟩ := id h
      simp only [Value.toBC] at hf hVwf
      have hh := hf.forgetHead hD hVwf
      simp only [BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hh
      obtain ⟨hda | hda, hfw, -⟩ := hh
      · cases hda
      · obtain ⟨-, hcl⟩ := BC.Ty.WellFormed.mutLoan_iff.mp hVwf
        refine ih hend (h.child (sV := .mutLoan a₁ w.toBC) rfl (.fakeMutLoan .nil)
          (by simpa [Value.HoldsLiveRes] using hnr) (by simp only [Value.toBC]) hfw
          (by simp [BC.Ty.shape]) (fun T s' hr hT hTw hTs => ?_))
        cases hr with
        | mutLoan hr' =>
            rw [hr'.nil_inv_m73D]
            exact ⟨.mutLoan rfl hT (.inr hda), BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hTw, hcl⟩,
              by simpa only [BC.Ty.shape] using hTs⟩
  | @shrLoan vis ℓ a₁ w _ R₁ π₁ _ ih =>
      intro R R' Α' h
      have hVwf := h.wf hs
      obtain ⟨-, -, hnr, hf, -, -⟩ := id h
      have hnr' : ¬ w.HoldsLiveRes := by simpa [Value.HoldsLiveRes] using hnr
      cases vis with
      | true =>
          simp only [Value.toBC] at hf hVwf
          have hh := hf.forgetHead hD hVwf
          simp only [BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hh
          obtain ⟨hside, hfw, -⟩ := hh
          obtain ⟨-, hcl⟩ := BC.Ty.WellFormed.shrLoan_iff.mp hVwf
          refine ih hend (h.child (sV := .shrLoan a₁ w.toBC) rfl (.shrLoanVis .nil) hnr'
            (by simp only [Value.toBC]) hfw (by simp [BC.Ty.shape])
            (fun T s' hr hT hTw hTs => ?_))
          cases hr with
          | shrLoan hr' =>
              rw [hr'.nil_inv_m73D]
              refine ⟨.shrLoan rfl ?_ hside, BC.Ty.WellFormed.shrLoan_iff.mpr ⟨hTw, hcl⟩,
                by simpa only [BC.Ty.shape] using hTs⟩
              rw [Finset.union_comm, ← Finset.insert_eq]
              exact hT
      | false =>
          simp only [Value.toBC] at hf
          refine ih hend (h.child (sV := w.toBC) (S' := []) rfl (.shrLoanHid .nil) hnr'
            (by simp only [Value.toBC]) hf rfl (fun T s' hr hT hTw hTs => ?_))
          rw [hr.nil_inv_m73D]
          exact ⟨hT, hTw, hTs⟩
  | @ite s b w τ₀ τ _ R₁ π₁ _ ih =>
      intro R R' Α' h
      have hVwf := h.wf hs
      obtain ⟨-, -, hnr, hf, -, -⟩ := id h
      have hnr' : ¬ w.HoldsLiveRes := by simpa [Value.HoldsLiveRes] using hnr
      cases b with
      | true =>
          simp only [Value.toBC, ↓reduceIte] at hf hVwf
          have hh := hf.forgetHead hD hVwf
          simp only [BC.ForgetHead] at hh
          obtain ⟨hf0, hf1⟩ := hh
          obtain ⟨hc01, -, hw1⟩ := BC.Ty.WellFormed.ifThenElse_iff.mp hVwf
          refine ih hend (h.child (sV := .ifThenElse s w.toBC τ) rfl (.iteT .nil) hnr'
            (by simp only [Value.toBC, ↓reduceIte]) hf0 (by simp [BC.Ty.shape])
            (fun T s' hr hT hTw hTs => ?_))
          cases hr with
          | ite0 hr' =>
              rw [hr'.nil_inv_m73D]
              exact ⟨.ifThenElse rfl hT hf1, BC.Ty.WellFormed.ifThenElse_iff.mpr
                ⟨BC.Compat.ofShape hTw hw1 (hTs.trans hc01.toShape), hTw, hw1⟩,
                by simpa only [BC.Ty.shape] using hTs⟩
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte] at hf hVwf
          have hh := hf.forgetHead hD hVwf
          simp only [BC.ForgetHead] at hh
          obtain ⟨hf0, hf1⟩ := hh
          obtain ⟨hc01, hw0, -⟩ := BC.Ty.WellFormed.ifThenElse_iff.mp hVwf
          refine ih hend (h.child (sV := .ifThenElse s τ w.toBC) rfl (.iteF .nil) hnr'
            (by simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]) hf1
            (by simpa only [BC.Ty.shape] using hc01.toShape.symm)
            (fun T s' hr hT hTw hTs => ?_))
          cases hr with
          | ite1 hr' =>
              rw [hr'.nil_inv_m73D]
              exact ⟨.ifThenElse rfl hf0 hT, BC.Ty.WellFormed.ifThenElse_iff.mpr
                ⟨BC.Compat.ofShape hw0 hTw (hc01.toShape.trans hTs.symm), hw0, hTw⟩,
                by simp only [BC.Ty.shape]⟩

/-- **The Dead-Right mode has a row** (round m82A; round m89A: `Env.drModeC_m89A` with round m82A's
    DEAD-RIGHT-F rows as the hook). -/
theorem Env.drModeB_m82A {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {a : Lifetime} {u : Value}
    (ha : a ∈ Ω.hidden)
    (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    {t : BC.Ty} (htw : t.WellFormed D Δ.toBC) (htv : t.ValidLifetimes (Env.hctx Γ Ω))
    (ht : (∃ (β : Option Lifetime) (τ_p τ_c : BC.Ty), t = .mutBorrow β τ_p τ_c ∧
        BC.LftDead (Env.hctx Γ Ω) β) ∨
      ∃ (β : Option Lifetime) (τ : BC.Ty), t = .shrBorrow β τ) :
    ∀ {V : Value} {Rrest : PathElems} {π : List HStep_m61D}, SpineTo_m62D V Rrest π u →
      ∀ {R : PathElems} {R' : BC.PathElems} {Α' : BC.LftSet},
      Env.DRModeB_m82A b D Δ Γ Ω i F t V R R' Α' → Env.GoalB_m82A b D Δ Γ Ω :=
  Env.drModeC_m89A hs F (fun _ _ _ _ _ _ _ _ _ _ _ _ hpath hread hβ hτw hτv hfB hcomp hreb =>
    Env.descRowDR0B_m82A hs F hpath hread hβ hτw hτv hfB hcomp hreb) ha hend htw htv ht

/-- **The open case `drOther` holds** (round m74D; round m82A: at a state of kind `b`; round m89A: of
    kind `(b, c)`, for any goal reached by the DEAD-RIGHT-F hook, the path on the root's folded spine; the field `drOther` of `Env.DropOpen_m73D`
    for a hidden, unlanded subject): a conditional related to a dead borrow type by Dead-Right
    starts the Dead-Right mode (its view is forgettable and of the target's shape; any
    forgettable, well-formed, same-shape replacement is again related by Dead-Right and the
    field re-checks through the descent's abstract rebuild). -/
theorem Env.drOtherC_m89A {b c : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i)
    (hdr : Env.DRHook_m89A b G D Δ Γ Ω i F) {P : PathElems}
    {a : Lifetime} {u : Value} (ha : a ∈ Ω.hidden) (hspP : F.root.FoldedSpineAlong P)
    (hun : u.LandNode_m62D a) :
    ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
      (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
      Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw →
      (∃ (s : SymbolicId) (b : Bool) (w : Value) (τ₀ τ : BC.Ty), N = .ifThenElse s b w τ₀ τ) →
      ¬ N.HoldsLiveRes → BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC →
      BC.Compat D N.toBC t →
      ((∃ (β : Option Lifetime) (τ_p τ_c : BC.Ty), t = .mutBorrow β τ_p τ_c ∧
          BC.LftDead (Env.hctx Γ Ω) β) ∨
        ∃ (β : Option Lifetime) (τ : BC.Ty), t = .shrBorrow β τ ∧
          BC.LftDead (Env.hctx Γ Ω) β) →
      G := by
  intro R R' N Rrest π t Αn Γw hst _ hnr hf hc ht
  obtain ⟨hpath, hread, hP, hsp, -, hreb, htw, htv, -, -, -, -⟩ := hst
  have hmem : (BC.Binder.named F.x, F.root) ∈ Ω.bindings := List.mem_of_getElem? F.hget
  have hrd : Read F.root P u := by
    rw [hP]
    exact F.hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem F.hk) rfl
      (hread.append hsp.read_m73D))
  have hwfu := Value.WellFormed.read_at_spine hrd (hs.1.bindingsWf _ hmem) hspP
  have hNwf : N.toBC.WellFormed D Δ.toBC :=
    (hpath.read_toBC hread).wellFormed (Env.field_toBC_wf_m69D hs.1 F.hget F.hQ F.hrK F.hk)
  refine Env.drModeC_m89A hs F hdr ha (fun hnl => Value.endNode_m73D hwfu hun hnl) htw htv
    (ht.imp id (fun ⟨β, τ, h, _⟩ => ⟨β, τ, h⟩)) hsp
    ⟨hpath, hread, hnr, hf, hc.toShape, fun T σ' hr hT hTw hTs => hreb T σ' hr ?_⟩
  have hcT : BC.Compat D T t := BC.Compat.ofShape hTw htw (hTs.trans hc.toShape)
  rcases ht with ⟨β, τ_p, τ_c, rfl, hd⟩ | ⟨β, τ, rfl, hd⟩
  · exact .mutBorrowDeadRight rfl hd hT (BC.Ty.WellFormed.mutBorrow_iff.mp htw).1 hcT
  · exact .shrBorrowDeadRight rfl hd hT hcT

/-- **The open case `drOther` holds at a state of kind `b`** (round m82A; round m89A: the instance
    `(b, !b)` of `Env.drOtherC_m89A` with round m82A's DEAD-RIGHT-F rows). -/
theorem Env.drOtherB_m82A {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} (ha : a ∈ Ω.hidden) (hla : ¬ F.root.LandedAt D Ω P a)
    (hun : u.LandNode_m62D a) :
    ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
      (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
      Env.DescStateB_m82A b D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw →
      (∃ (s : SymbolicId) (b : Bool) (w : Value) (τ₀ τ : BC.Ty), N = .ifThenElse s b w τ₀ τ) →
      ¬ N.HoldsLiveRes → BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC →
      BC.Compat D N.toBC t →
      ((∃ (β : Option Lifetime) (τ_p τ_c : BC.Ty), t = .mutBorrow β τ_p τ_c ∧
          BC.LftDead (Env.hctx Γ Ω) β) ∨
        ∃ (β : Option Lifetime) (τ : BC.Ty), t = .shrBorrow β τ ∧
          BC.LftDead (Env.hctx Γ Ω) β) →
      Env.GoalB_m82A b D Δ Γ Ω :=
  Env.drOtherC_m89A hs F (fun _ _ _ _ _ _ _ _ _ _ _ _ hpath hread hβ hτw hτv hfB hcomp hreb =>
    Env.descRowDR0B_m82A hs F hpath hread hβ hτw hτv hfB hcomp hreb) ha
    (Value.spine_of_unlanded_m89A hla).1 hun

/-- **The open case `drOther` holds** (round m74D; the kind `false` of `Env.drOtherB_m82A`). -/
theorem Env.drOther_m74D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} (ha : a ∈ Ω.hidden) (hla : ¬ F.root.LandedAt D Ω P a)
    (hun : u.LandNode_m62D a) :
    ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
      (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
      Env.DescState_m73D D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw →
      (∃ (s : SymbolicId) (b : Bool) (w : Value) (τ₀ τ : BC.Ty), N = .ifThenElse s b w τ₀ τ) →
      ¬ N.HoldsLiveRes → BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC →
      BC.Compat D N.toBC t →
      ((∃ (β : Option Lifetime) (τ_p τ_c : BC.Ty), t = .mutBorrow β τ_p τ_c ∧
          BC.LftDead (Env.hctx Γ Ω) β) ∨
        ∃ (β : Option Lifetime) (τ : BC.Ty), t = .shrBorrow β τ ∧
          BC.LftDead (Env.hctx Γ Ω) β) →
      Env.RowAt_m73D D Δ Γ Ω :=
  fun R R' N Rrest π t Αn Γw hst =>
    Env.drOtherB_m82A (b := false) hs F ha hla hun R R' N Rrest π t Αn Γw hst

/-! ## `vmlSelf`: the subject's own loan view is reflected by every non-`⊥` supertype -/

/-- **A type-level mutable loan of the subject's lifetime is reflected by all its supertypes**
    (round m74D): if `mut_loan b X` with `a ≤ b` (in `Γs`) is a trans-free subtype of `τ` in
    `Γs`, then `τ` reflects `a` along the empty path in every walk context `Γws ≥ Γs`, unless a
    landing walk from the node `u` (whose view is that loan) at `τ` reaches a `⊥` at once. By
    strong induction on `τ`: Subtype-Refl and Subtype-MutableLoan keep a loan of a lifetime
    `≥ a`; MutableLoan-Dead-Left and the Dead-Right rules make `b` (hence `a`) dead; the
    one-sided target rules (MutableLoan-Right, RightForget, SharedLoan-Right, ReservedLoan-Right,
    ReservedBorrow-Right) peel a layer of the target that the walk passes (killing the same
    lifetime in the walk context as RightForget kills in the subtyping context); Subtype-Bot is
    excluded by the `⊥` premise; every other rule has another source head. -/
theorem loanReflect_m74D {Δ : TyVarCtx} {b : Option Lifetime} {X : BC.Ty}
    {a : Lifetime} (hD : D.WellFormed)
    (hXwf : (BC.Ty.mutLoan (BC.LftVar.ofOpt b) X).WellFormed D Δ.toBC) :
    ∀ (n : Nat) (τ : BC.Ty), sizeOf τ = n → ∀ (Γs Γws : BC.LftCtx) (Αs : BC.LftSet),
      BC.SubtypeTF D Δ.toBC Γs Αs (.mutLoan (BC.LftVar.ofOpt b) X) τ →
      BC.LftLe Γs (some a) b → BC.Ctx.Le Γs Γws → ¬ Sees_m61D D Γws τ [] (some a) → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro τ hsz Γs Γws Αs h hab hle hns
  have ih' : ∀ τ', sizeOf τ' < sizeOf τ → ∀ (Γs Γws : BC.LftCtx) (Αs : BC.LftSet),
      BC.SubtypeTF D Δ.toBC Γs Αs (.mutLoan (BC.LftVar.ofOpt b) X) τ' →
      BC.LftLe Γs (some a) b → BC.Ctx.Le Γs Γws → ¬ Sees_m61D D Γws τ' [] (some a) → False :=
    fun τ' hlt => ih (sizeOf τ') (hsz ▸ hlt) τ' rfl
  have hdeadSrc : BC.LftDead Γs b → False := fun hd =>
    hns ⟨Γws, τ, .nil, hle.lftDead (BC.LftDead.leDead hd hab)⟩
  cases h with
  | refl he =>
      subst he
      exact hns ⟨Γws.killOpt b, X, .mutLoanL rfl .nil,
        BC.LftDead.of_le_kill (BC.LftLe.kill_mono _ (hle.lftLe hab))⟩
  | @mutLoan _ _ _ _ α β τ₀ τ₁ h0 h1 hle' _ =>
      subst h1
      simp only [BC.Ty.mutLoan.injEq, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_inj] at h0
      obtain ⟨rfl, rfl⟩ := h0
      exact hns ⟨Γws.killOpt β, τ₁, .mutLoanL (BC.LftVar.monadLift_eq_ofOpt β) .nil,
        BC.LftDead.of_le_kill (BC.LftLe.kill_mono _ (hle.lftLe (hab.trans hle')))⟩
  | @mutLoanDeadLeft _ _ _ _ α τ₀ τ₁ h0 _ hd _ =>
      simp only [BC.Ty.mutLoan.injEq, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_inj] at h0
      obtain ⟨rfl, rfl⟩ := h0
      exact hdeadSrc hd
  | mutBorrowDeadRight _ _ hf _ _ =>
      have hh := hf.forgetHead hD hXwf
      simp only [BC.ForgetHead, BC.LftVar.toFree?_ofOpt] at hh
      obtain ⟨hdb | hdb, -⟩ := hh
      · cases hdb
      · exact hdeadSrc hdb
  | shrBorrowDeadRight _ _ hf _ =>
      have hh := hf.forgetHead hD hXwf
      simp only [BC.ForgetHead, BC.LftVar.toFree?_ofOpt] at hh
      obtain ⟨hdb | hdb, -⟩ := hh
      · cases hdb
      · exact hdeadSrc hdb
  | bot h0 _ hf _ _ =>
      subst h0
      have hh := hf.forgetHead hD hXwf
      simp only [BC.ForgetHead, BC.LftVar.toFree?_ofOpt] at hh
      obtain ⟨hdb | hdb, -⟩ := hh
      · cases hdb
      · exact hdeadSrc hdb
  | @mutLoanRight _ _ _ _ α τ₀ τ₁ h0 h1 hsub =>
      subst h0
      subst h1
      exact ih' τ₁ (by simp only [BC.Ty.mutLoan.sizeOf_spec]; omega) Γs (Γws.killOpt α) _ hsub
        hab (hle.trans (BC.Ctx.Le.kill_self Γws α))
        (fun ⟨Γe, τe, hw, hd⟩ =>
          hns ⟨Γe, τe, .mutLoanL (BC.LftVar.monadLift_eq_ofOpt α) hw, hd⟩)
  | @mutLoanRightForget _ _ _ _ α τ₀ τ₁ h0 h1 hsub _ =>
      subst h0
      subst h1
      exact ih' τ₁ (by simp only [BC.Ty.mutLoan.sizeOf_spec]; omega) (Γs.killOpt α)
        (Γws.killOpt α) _ hsub (BC.LftLe.kill_mono α hab) (hle.kill α)
        (fun ⟨Γe, τe, hw, hd⟩ =>
          hns ⟨Γe, τe, .mutLoanL (BC.LftVar.monadLift_eq_ofOpt α) hw, hd⟩)
  | @shrLoanRight _ _ _ _ α τ₀ τ₁ h0 h1 hsub =>
      subst h0
      subst h1
      exact ih' τ₁ (by simp only [BC.Ty.shrLoan.sizeOf_spec]; omega) Γs Γws _ hsub hab hle
        (fun ⟨Γe, τe, hw, hd⟩ => hns ⟨Γe, τe, .shrLoanL hw, hd⟩)
  | @resLoanRight _ _ _ _ α β τ_p τ_c τ_f h1 _ _ _ hsub _ _ =>
      subst h1
      have hα := sizeOf_opt_pos_m73D (α >>= fun x => pure (BC.LftVar.free x))
      exact ih' _ (by simp only [BC.Ty.mutLoan.sizeOf_spec, BC.Ty.resLoan.sizeOf_spec]; omega)
        Γs Γws _ hsub hab hle
        (fun ⟨Γe, τe, hw, hd⟩ => by
          cases hw with
          | nil => exact hns ⟨_, _, .nil, hd⟩
          | mutLoanL he hk => exact hns ⟨Γe, τe, .resLoanF he hk, hd⟩)
  | @resBorrowRight _ _ _ _ α β τ_p τ_f h1 hsub _ =>
      subst h1
      have hα := sizeOf_opt_pos_m73D (α >>= fun x => pure (BC.LftVar.free x))
      exact ih' _ (by simp only [BC.Ty.mutBorrow.sizeOf_spec, BC.Ty.resBorrow.sizeOf_spec]; omega)
        Γs Γws _ hsub hab hle
        (fun ⟨Γe, τe, hw, hd⟩ => by
          cases hw with
          | nil => exact hns ⟨_, _, .nil, hd⟩)
  | literalValue h0 | symbolicElim h0 | symbolicSubtype h0 | ifThenElse h0 | symbolicLeft h0
  | mutBorrow h0 | shrBorrow h0 | shrLoan h0 | resLoan h0 | resBorrow h0 | resLoanLeft h0
  | resBorrowLeft h0 | shrLoanSubsumed h0 | box h0 | tuple h0 | shrLoanDeadLeft h0 | adt h0
  | cons h0 | consAdt _ h0 | adtStruct _ h0 | adtStructAdt _ h0 | fnPtr h0 | variants h0
  | consVariants h0 | variantsAdt h0 | adtVariants h0 | variantsStruct h0 | variantsCons h0 =>
      cases h0

/-- **The open case `vmlSelf` is vacuous** (round m74D; round m82A: at a state of kind `b`, no
    `⊥` closure needed; round m89A: of kind `(b, c)`, any goal, the path on the root's folded spine; the field `vmlSelf` of
    `Env.DropOpen_m73D` for an unlanded subject): at the landing node itself, the descent's
    target does not reflect the subject's lifetime along the empty path, while the node's own
    view is a type-level loan of a lifetime `≥ a` (or `a` is dead), which every supertype reflects
    unless it starts with `⊥` (`loanReflect_m74D`), and the `⊥` closure of the state excludes
    that. So no wrap of a virtual loan that is itself the subject is ever needed. -/
theorem Env.vmlSelfC_m89A {b c : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} (hspP : F.root.FoldedSpineAlong P) (hun : u.LandNode_m62D a) :
    ∀ (R : PathElems) (R' : BC.PathElems) (π : List HStep_m61D) (Αn : BC.LftSet)
      (Γw : BC.LftCtx) (ρ : Lifetime) (τ' : BC.Ty),
      Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' u [] π (.mutLoan (some ρ) τ') Αn Γw →
      (∃ (α₀ α : Lifetime) (v : Value) (τ_f : BC.Ty) (τs : List BC.Ty),
        u = .virtualMutLoan α₀ α v τ_f τs) →
      BC.LftLive (Env.hctx Γ Ω) ρ →
      BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ)) Αn u.toBC τ' →
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn true u.toBC → G := by
  intro R R' π Αn Γw ρ τ' hst hv _ _ _
  exfalso
  obtain ⟨hpath, hread, hP, hsp, hsub, -, -, -, hle, -, hns, -⟩ := hst
  obtain ⟨α₀, α, v, τ_f, τs, rfl⟩ := hv
  have hnr : ¬ (Value.virtualMutLoan α₀ α v τ_f τs).HoldsLiveRes := by
    simp [Value.HoldsLiveRes]
  have hmem : (BC.Binder.named F.x, F.root) ∈ Ω.bindings := List.mem_of_getElem? F.hget
  have hrd : Read F.root P (.virtualMutLoan α₀ α v τ_f τs) := by
    rw [hP]
    exact F.hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem F.hk) rfl
      (hread.append hsp.read_m73D))
  have hπ : π = [] := by
    cases hsp
    rfl
  subst hπ
  have hwfu := Value.WellFormed.read_at_spine hrd (hs.1.bindingsWf _ hmem) hspP
  have hNwf : (Value.virtualMutLoan α₀ α v τ_f τs).toBC.WellFormed D Δ.toBC :=
    (hpath.read_toBC hread).wellFormed (Env.field_toBC_wf_m69D hs.1 F.hget F.hQ F.hrK F.hk)
  rcases Value.endNode_m73D hwfu hun (fun h => hnr h.holds) with hd | ⟨b, X, hu, hab⟩
  · exact hns ⟨Γw, _, .nil, hle.lftDead hd⟩
  · rw [hu] at hsub hNwf
    exact loanReflect_m74D hs.1.declsWf hNwf _ _ rfl _ Γw Αn hsub hab hle hns

/-- **The open case `vmlSelf` is vacuous at a state of kind `b`** (round m82A; round m89A: the
    instance `(b, !b)` of `Env.vmlSelfC_m89A`). -/
theorem Env.vmlSelfB_m82A {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} (hla : ¬ F.root.LandedAt D Ω P a) (hun : u.LandNode_m62D a) :
    ∀ (R : PathElems) (R' : BC.PathElems) (π : List HStep_m61D) (Αn : BC.LftSet)
      (Γw : BC.LftCtx) (ρ : Lifetime) (τ' : BC.Ty),
      Env.DescStateB_m82A b D Δ Γ Ω i F P a u R R' u [] π (.mutLoan (some ρ) τ') Αn Γw →
      (∃ (α₀ α : Lifetime) (v : Value) (τ_f : BC.Ty) (τs : List BC.Ty),
        u = .virtualMutLoan α₀ α v τ_f τs) →
      BC.LftLive (Env.hctx Γ Ω) ρ →
      BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ)) Αn u.toBC τ' →
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn true u.toBC →
      Env.GoalB_m82A b D Δ Γ Ω :=
  Env.vmlSelfC_m89A hs F (Value.spine_of_unlanded_m89A hla).1 hun

/-- **The open case `vmlSelf` is vacuous** (round m74D; the kind `false` of
    `Env.vmlSelfB_m82A`). -/
theorem Env.vmlSelf_m74D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} (hla : ¬ F.root.LandedAt D Ω P a) (hun : u.LandNode_m62D a) :
    ∀ (R : PathElems) (R' : BC.PathElems) (π : List HStep_m61D) (Αn : BC.LftSet)
      (Γw : BC.LftCtx) (ρ : Lifetime) (τ' : BC.Ty),
      Env.DescState_m73D D Δ Γ Ω i F P a u R R' u [] π (.mutLoan (some ρ) τ') Αn Γw →
      (∃ (α₀ α : Lifetime) (v : Value) (τ_f : BC.Ty) (τs : List BC.Ty),
        u = .virtualMutLoan α₀ α v τ_f τs) →
      BC.LftLive (Env.hctx Γ Ω) ρ →
      BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ)) Αn u.toBC τ' →
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn true u.toBC →
      Env.RowAt_m73D D Δ Γ Ω :=
  fun R R' π Αn Γw ρ τ' hst => Env.vmlSelfB_m82A (b := false) hs F hla hun R R' π Αn Γw ρ τ' hst

/-! ## The two remaining open cases and the hidden phase -/

/-- Proof-only (round m74D): **the open cases of the descent left after `drOther` and `vmlSelf`**
    (fields as in `Env.DropOpen_m73D`): `fold` (nested folded ADT on the path) and `res` (live
    reservation on the path or as the subject). Verdicts: `reports/bc3-wD-m74.md`. -/
structure Env.DropOpen2_m74D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value) :
    Prop where
  fold : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescState_m73D D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw →
    (∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
      (ηs : List Lifetime) (φ : Bool), N = .adt T n false hd τs vs ηs none φ) →
    Env.RowAt_m73D D Δ Γ Ω
  res : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescState_m73D D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw → N.HoldsLiveRes →
    Env.RowAt_m73D D Δ Γ Ω

/-- Proof-only (round m74D): the two open cases at every fold site and hidden, unlanded
    subject. -/
def Env.DropOpenAll2_m74D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value),
    a ∈ Ω.hidden → ¬ F.root.LandedAt D Ω P a → u.LandNode_m62D a →
    Env.DropOpen2_m74D D Δ Γ Ω i F P a u

/-- **Round m73D's open cases from the two remaining ones** (proved: `drOther` is
    `Env.drOther_m74D`, `vmlSelf` is vacuous, `Env.vmlSelf_m74D`). -/
theorem Env.dropOpenAll_of_two_m74D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) (h : Env.DropOpenAll2_m74D D Δ Γ Ω) :
    Env.DropOpenAll_m73D D Δ Γ Ω := fun i F P a u ha hla hun =>
  ⟨(h i F P a u ha hla hun).fold, (h i F P a u ha hla hun).res,
    Env.vmlSelf_m74D hs F hla hun, Env.drOther_m74D hs F ha hla hun⟩

/-- **The hidden phase of REAL from the two remaining open cases** (proved; the open parts are
    `Env.DropOpenAll2_m74D` at every unrealized EC state of the run and
    `Env.RealStepKeeps_m72D`). -/
theorem Env.hiddenPhase_of_open_m74D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (hopen : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealRel_m68D Ω₀ Ω →
      ¬ Env.HiddenRealized_m65D D Ω → Env.DropOpenAll2_m74D D Δ Γ Ω)
    (hkeep : Env.RealStepKeeps_m72D D Δ Γ) (h₀ : Env.SimInvariantEC_m68D D Δ Γ [] Ω₀) :
    ∃ Ω', Reorg D Δ Γ Ω₀ Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧
      Env.RealRel_m68D Ω₀ Ω' ∧ Env.HiddenRealized_m65D D Ω' :=
  Env.hiddenPhase_of_open_m73D
    (fun Ω hI hrel hn => Env.dropOpenAll_of_two_m74D hI.realState_m68D (hopen Ω hI hrel hn))
    hkeep h₀

/-! ## `res`: D-RES at a live reservation reached by ReservedLoan-Activate -/

/-- **A dead type-level mutable loan layer is transparent on the left** (round m74D): if
    `mut_loan β F ≤ t` with `β` dead, then `F ≤ t` (by strong induction on `t`: the loan rules
    either already relate `F`, or are one-sided target rules re-applied to `F`; the Dead-Right rules
    and Subtype-Bot read `F`'s forgettability off the loan's). -/
theorem deadLoanPeel_m74D {Δ : BC.TyVarCtx} {β : Option Lifetime} {Fu : BC.Ty}
    (hD : D.WellFormed) (hw : (BC.Ty.mutLoan β Fu).WellFormed D Δ) :
    ∀ (n : Nat) (t : BC.Ty), sizeOf t = n → ∀ (Γs : BC.LftCtx) (Αs : BC.LftSet),
      BC.LftDead Γs β → BC.SubtypeTF D Δ Γs Αs (.mutLoan β Fu) t →
      BC.SubtypeTF D Δ Γs Αs Fu t := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro t hsz Γs Αs hd h
  have ih' : ∀ t', sizeOf t' < sizeOf t → ∀ (Γs : BC.LftCtx) (Αs : BC.LftSet),
      BC.LftDead Γs β → BC.SubtypeTF D Δ Γs Αs (.mutLoan β Fu) t' →
      BC.SubtypeTF D Δ Γs Αs Fu t' :=
    fun t' hlt => ih (sizeOf t') (hsz ▸ hlt) t' rfl
  cases h with
  | refl he =>
      subst he
      exact .mutLoanRight rfl rfl (.refl rfl)
  | @mutLoan _ _ _ _ α β' τ₀ τ₁ h0 h1 _ hsub =>
      simp only [BC.Ty.mutLoan.injEq] at h0
      obtain ⟨-, rfl⟩ := h0
      exact .mutLoanRight rfl h1 hsub
  | @mutLoanDeadLeft _ _ _ _ α τ₀ τ₁ h0 h1 _ hsub =>
      simp only [BC.Ty.mutLoan.injEq] at h0
      obtain ⟨-, rfl⟩ := h0
      subst h1
      exact hsub
  | mutBorrowDeadRight h1 hdb hf hpc hc =>
      have hh := hf.forgetHead hD hw
      simp only [BC.ForgetHead] at hh
      exact .mutBorrowDeadRight h1 hdb hh.2.1 hpc (BC.Compat.mutLoan_left hc)
  | shrBorrowDeadRight h1 hdb hf hc =>
      have hh := hf.forgetHead hD hw
      simp only [BC.ForgetHead] at hh
      exact .shrBorrowDeadRight h1 hdb hh.2.1 (BC.Compat.mutLoan_left hc)
  | bot h0 h1 hf hc hwb =>
      subst h0
      have hh := hf.forgetHead hD hw
      simp only [BC.ForgetHead] at hh
      exact .bot rfl h1 hh.2.1
        (BC.Compat.trans hc (BC.Compat.mutLoan rfl (BC.Compat.reflOld rfl))) hwb
  | @mutLoanRight _ _ _ _ α τ₀ τ₁ h0 h1 hsub =>
      subst h0
      subst h1
      exact .mutLoanRight rfl rfl
        (ih' τ₁ (by simp only [BC.Ty.mutLoan.sizeOf_spec]; omega) Γs Αs hd hsub)
  | @mutLoanRightForget _ _ _ _ α τ₀ τ₁ h0 h1 hsub hf =>
      subst h0
      subst h1
      have hh := hf.forgetHead hD hw
      simp only [BC.ForgetHead] at hh
      exact .mutLoanRightForget rfl rfl
        (ih' τ₁ (by simp only [BC.Ty.mutLoan.sizeOf_spec]; omega) (Γs.killOpt α) Αs
          (hd.kill_mono α) hsub) hh.2.1
  | @shrLoanRight _ _ _ _ α τ₀ τ₁ h0 h1 hsub =>
      subst h0
      subst h1
      exact .shrLoanRight rfl rfl
        (ih' τ₁ (by simp only [BC.Ty.shrLoan.sizeOf_spec]; omega) Γs _ hd hsub)
  | @resLoanRight _ _ _ _ α β' τ_p τ_c τ_f h1 hda hpc hcf hsub hwp hwc =>
      subst h1
      have hα := sizeOf_opt_pos_m73D (α >>= fun x => pure (BC.LftVar.free x))
      exact .resLoanRight rfl hda hpc hcf
        (ih' _ (by simp only [BC.Ty.mutLoan.sizeOf_spec, BC.Ty.resLoan.sizeOf_spec]; omega)
          Γs Αs hd hsub) hwp hwc
  | @resBorrowRight _ _ _ _ α β' τ_p τ_f h1 hsub hwf =>
      subst h1
      have hα := sizeOf_opt_pos_m73D (α >>= fun x => pure (BC.LftVar.free x))
      exact .resBorrowRight rfl
        (ih' _ (by simp only [BC.Ty.mutBorrow.sizeOf_spec, BC.Ty.resBorrow.sizeOf_spec]; omega)
          Γs Αs hd hsub) hwf
  | literalValue h0 | symbolicElim h0 | symbolicSubtype h0 | ifThenElse h0 | symbolicLeft h0
  | mutBorrow h0 | shrBorrow h0 | shrLoan h0 | resLoan h0 | resBorrow h0 | resLoanLeft h0
  | resBorrowLeft h0 | shrLoanSubsumed h0 | box h0 | tuple h0 | shrLoanDeadLeft h0 | adt h0
  | cons h0 | consAdt _ h0 | adtStruct _ h0 | adtStructAdt _ h0 | fnPtr h0 | variants h0
  | consVariants h0 | variantsAdt h0 | adtVariants h0 | variantsStruct h0 | variantsCons h0 =>
      cases h0

/-- Proof-only (round m74D): **a chain of one-sided target rules ending in
    ReservedLoan-Activate with an empty filtered index**, for the live reservation view
    `&α res (τ_p, C, β) F` (context `Γh`): `left` is Subtype-ReservedLoan-Activate (the relax
    `C ≤ e` at `filterLe α Αn`, which is `∅`); the other constructors are MutableLoan-Right,
    SharedLoan-Right, ReservedLoan-Right and ReservedBorrow-Right on the target. Crates R1 (`left`,
    `α = ∅`) and R2 (`resR` then `left`, `α = ∅`) are instances. -/
inductive ResChain_m74D (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γh : BC.LftCtx)
    (α : Option Lifetime) (τ_p C : BC.Ty) (β : Option Lifetime) (Fu : BC.Ty) :
    BC.LftSet → BC.Ty → Prop
  | left {Αn : BC.LftSet} {t e : BC.Ty} :
      BC.Subtype D Δ Γh (BC.LftSet.filterLe Γh α Αn) C e → BC.Compat D C e →
      BC.Forgettable D Δ Γh ∅ false (.mutBorrow none τ_p e) →
      BC.SubtypeTF D Δ Γh Αn (.mutLoan β Fu) t → BC.LftSet.filterLe Γh α Αn = ∅ →
      ResChain_m74D D Δ Γh α τ_p C β Fu Αn t
  | mutR {Αn : BC.LftSet} {t : BC.Ty} {γ : Option Lifetime} :
      ResChain_m74D D Δ Γh α τ_p C β Fu Αn t →
      ResChain_m74D D Δ Γh α τ_p C β Fu Αn (.mutLoan γ t)
  | shrR {Αn : BC.LftSet} {t : BC.Ty} {γ : Option Lifetime} :
      ResChain_m74D D Δ Γh α τ_p C β Fu (insert γ Αn) t →
      ResChain_m74D D Δ Γh α τ_p C β Fu Αn (.shrLoan γ t)
  | resR {Αn : BC.LftSet} {α' β' : Option Lifetime} {τ_p' τ_c' τ_f' : BC.Ty} :
      BC.LftDead Γh α' → BC.Compat D τ_p' τ_c' → BC.Compat D τ_c' τ_f' →
      BC.Ty.WellFormed D Δ τ_p' → BC.Ty.WellFormed D Δ τ_c' →
      ResChain_m74D D Δ Γh α τ_p C β Fu Αn (.mutLoan β' τ_f') →
      ResChain_m74D D Δ Γh α τ_p C β Fu Αn (.resLoan α' τ_p' τ_c' β' τ_f')
  | resBR {Αn : BC.LftSet} {α' β' : Option Lifetime} {τ_p' τ_f' : BC.Ty} :
      BC.Ty.WellFormed D Δ τ_f' →
      ResChain_m74D D Δ Γh α τ_p C β Fu Αn (.mutBorrow β' τ_f' τ_p') →
      ResChain_m74D D Δ Γh α τ_p C β Fu Αn (.resBorrow α' τ_p' β' τ_f')

/-- **A chain gives the activation guard at `∅` and the re-check of any view `X` that the leaf's
    `mut_loan β F` re-checks** (round m74D). -/
theorem ResChain_m74D.guard {Δ : BC.TyVarCtx} {Γh : BC.LftCtx} {α β : Option Lifetime}
    {τ_p C Fu X : BC.Ty}
    (hleaf : ∀ (Αn : BC.LftSet) (t : BC.Ty), BC.SubtypeTF D Δ Γh Αn (.mutLoan β Fu) t →
      BC.SubtypeTF D Δ Γh Αn X t) :
    ∀ {Αn : BC.LftSet} {t : BC.Ty}, ResChain_m74D D Δ Γh α τ_p C β Fu Αn t →
      ∃ e, (BC.Subtype D Δ Γh ∅ C e ∧ BC.Compat D C e ∧
        BC.Forgettable D Δ Γh ∅ false (.mutBorrow none τ_p e)) ∧
        BC.SubtypeTF D Δ Γh Αn X t := by
  intro Αn t h
  induction h with
  | left hrel hce hfg hcont hfil =>
      rw [hfil] at hrel
      exact ⟨_, ⟨hrel, hce, hfg⟩, hleaf _ _ hcont⟩
  | mutR _ ih =>
      obtain ⟨e, hg, hX⟩ := ih
      exact ⟨e, hg, .mutLoanRight rfl rfl hX⟩
  | shrR _ ih =>
      obtain ⟨e, hg, hX⟩ := ih
      exact ⟨e, hg, .shrLoanRight rfl rfl hX⟩
  | resR hda hpc hcf hwp hwc _ ih =>
      obtain ⟨e, hg, hX⟩ := ih
      exact ⟨e, hg, .resLoanRight rfl hda hpc hcf hX hwp hwc⟩
  | resBR hwf _ ih =>
      obtain ⟨e, hg, hX⟩ := ih
      exact ⟨e, hg, .resBorrowRight rfl hX hwf⟩

/-- Proof-only (round m74D): **the D-RES data at a descent node**: the node is a live
    reservation, the activation guard holds at `∅` (the premises of
    `Env.FoldResFlipStep.of_loanPath_m70D`), and the deactivated reservation's view is a subtype of
    the target (so the field re-checks through the descent's abstract rebuild). -/
def Env.ResLeftReady_m74D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (N : Value) (t : BC.Ty) (Αn : BC.LftSet) : Prop :=
  ∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty) (v_c : Value) (vis : Bool)
    (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty) (τs_l : List BC.Ty) (e : BC.Ty),
    N = .resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v_c.toBC e ∧
    BC.Ty.WellFormedL D Δ.toBC (.mutBorrow none τ_p e) ∧ (BC.Ty.mutBorrow none τ_p e).Closed ∧
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τ_p e) ∧
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn
      (Value.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l).toBC t

/-- **A chain at a live reservation gives the D-RES data** (round m74D): the deactivated view is
    `mut_loan β F` (visible) or `F` (invisible, `β` dead: `deadLoanPeel_m74D`); the guard's
    `&∅ mut (τ_p | e)` is layout-well-formed and closed because it is compatible with the
    well-formed `&∅ mut (τ_p | C)`. -/
theorem Env.resLeftReady_of_chain_m74D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hD : D.WellFormed) {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty}
    {τs_l : List BC.Ty} {v_c : Value} {vis : Bool}
    (hVwf : (BC.Ty.resLoan α τ_p v_c.toBC β (latestFuture τ_f τs_l)).WellFormed D Δ.toBC)
    (hvis : vis = false → BC.LftDead (Env.hctx Γ Ω) β) {Αn : BC.LftSet} {t : BC.Ty}
    (hch : ResChain_m74D D Δ.toBC (Env.hctx Γ Ω) α τ_p v_c.toBC β (latestFuture τ_f τs_l) Αn t) :
    Env.ResLeftReady_m74D D Δ Γ Ω (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) t Αn := by
  obtain ⟨hpc, hpf, hwp, hwc, hwf, -, hβc⟩ := BC.Ty.WellFormed.resLoan_iff.mp hVwf
  have hleaf : ∀ (Αn : BC.LftSet) (t : BC.Ty),
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (.mutLoan β (latestFuture τ_f τs_l)) t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn
        (Value.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l).toBC t := by
    intro Αn t h
    cases vis with
    | true =>
        rw [Value.resLoan_flip_toBC_frf]
        exact h
    | false =>
        simp only [Value.toBC]
        exact deadLoanPeel_m74D hD (BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hwf, hβc⟩) _ _ rfl _ _
          (hvis rfl) h
  obtain ⟨e, ⟨hrel, hce, hfg⟩, hX⟩ := hch.guard hleaf
  have hM0 : (BC.Ty.mutBorrow none τ_p v_c.toBC).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hpc, hwp, hwc, by simp [BC.LftVar.ClosedIn]⟩
  have hcomp : BC.Compat D (.mutBorrow none τ_p v_c.toBC) (.mutBorrow none τ_p e) :=
    .mutBorrow (α := none) (β := none) rfl rfl (BC.Compat.reflOld rfl) hce
  exact ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, e, rfl, hrel,
    (BC.Compat.wellFormedL_iff hD hcomp hM0.closed).mp hM0.toL,
    (BC.Compat.closed_iff hD hcomp).mp hM0.closed, hfg, hX⟩

/-- **D-RES at a descent node is a row** (round m74D): with the D-RES data, the step
    `Env.FoldResFlipStep.of_loanPath_m70D` exists (the new field re-checks through the descent's
    abstract rebuild) and lowers the measure (`Env.FoldResFlipStep.realLt_m70D`: row `dres`). -/
theorem Env.descRowDRes_m74D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescState_m73D D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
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

/-- **A live reservation whose relation is a chain ending in Activate at an empty filtered index
    has a row** (round m74D; crates R1, R2). -/
theorem Env.descResChain_m74D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {Rrest : PathElems}
    {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_l : List BC.Ty}
    {v_c : Value} {vis : Bool}
    (hst : Env.DescState_m73D D Δ Γ Ω i F P a u R R'
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) Rrest π t Αn Γw)
    (hvis : vis = false → BC.LftDead (Env.hctx Γ Ω) β)
    (hch : ResChain_m74D D Δ.toBC (Env.hctx Γ Ω) α τ_p v_c.toBC β (latestFuture τ_f τs_l) Αn t) :
    Env.RowAt_m73D D Δ Γ Ω := by
  have hVwf : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).toBC.WellFormed D Δ.toBC :=
    (hst.1.read_toBC hst.2.1).wellFormed (Env.field_toBC_wf_m69D hs.1 F.hget F.hQ F.hrK F.hk)
  simp only [Value.toBC] at hVwf
  exact Env.descRowDRes_m74D hs F hst (Env.resLeftReady_of_chain_m74D hs.1.declsWf hVwf hvis hch)

/-! ## The remaining open cases (after `drOther`, `vmlSelf` and the D-RES chains) -/

/-- Proof-only (round m74D): **the open cases of the descent that remain** (verdicts in
    `reports/bc3-wD-m74.md`):
    * `fold` — as in `Env.DropOpen_m73D` (a nested folded ADT on the path);
    * `resHold` — the node holds a live reservation below a fake loan, a shared loan or a
      conditional (it is not itself one);
    * `resNode` — the node is a live reservation without the D-RES data
      (`Env.ResLeftReady_m74D`): its relation is not a chain of one-sided target rules ending in
      Activate at an empty filtered index (`Env.resLeftReady_of_chain_m74D`); what is left is
      ReservedLoan congruence (descent into the content, which `LoanReplaceFP` does not enter),
      Activate at a non-empty filtered index (D-RES's guard is at `∅`), Dead-Right, `⊥`, and
      RightForget inside the chain. -/
structure Env.DropOpenR_m74D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value) :
    Prop where
  fold : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescState_m73D D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw →
    (∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
      (ηs : List Lifetime) (φ : Bool), N = .adt T n false hd τs vs ηs none φ) →
    Env.RowAt_m73D D Δ Γ Ω
  resHold : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescState_m73D D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw → N.HoldsLiveRes →
    ¬ N.IsLiveRes → Env.RowAt_m73D D Δ Γ Ω
  resNode : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescState_m73D D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw → N.IsLiveRes →
    ¬ Env.ResLeftReady_m74D D Δ Γ Ω N t Αn → Env.RowAt_m73D D Δ Γ Ω

/-- Proof-only (round m74D): the remaining open cases at every fold site and hidden, unlanded
    subject. -/
def Env.DropOpenAllR_m74D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value),
    a ∈ Ω.hidden → ¬ F.root.LandedAt D Ω P a → u.LandNode_m62D a →
    Env.DropOpenR_m74D D Δ Γ Ω i F P a u

/-- **The two open cases from the remaining ones** (proved: a live reservation with the D-RES
    data is `Env.descRowDRes_m74D`). -/
theorem Env.dropOpenAll2_of_R_m74D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hs : Env.RealState_m68D D Δ Γ Ω) (h : Env.DropOpenAllR_m74D D Δ Γ Ω) :
    Env.DropOpenAll2_m74D D Δ Γ Ω := by
  intro i F P a u ha hla hun
  have hR := h i F P a u ha hla hun
  refine ⟨hR.fold, fun R R' N Rrest π t Αn Γw hst hh => ?_⟩
  by_cases hl : N.IsLiveRes
  · by_cases hr : Env.ResLeftReady_m74D D Δ Γ Ω N t Αn
    · exact Env.descRowDRes_m74D hs F hst hr
    · exact hR.resNode R R' N Rrest π t Αn Γw hst hl hr
  · exact hR.resHold R R' N Rrest π t Αn Γw hst hh hl

/-- **The hidden phase of REAL from the remaining open cases** (proved; the open parts are
    `Env.DropOpenAllR_m74D` at every unrealized EC state of the run and
    `Env.RealStepKeeps_m72D`). -/
theorem Env.hiddenPhase_of_openR_m74D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω₀ : Env}
    (hopen : ∀ Ω, Env.SimInvariantEC_m68D D Δ Γ [] Ω → Env.RealRel_m68D Ω₀ Ω →
      ¬ Env.HiddenRealized_m65D D Ω → Env.DropOpenAllR_m74D D Δ Γ Ω)
    (hkeep : Env.RealStepKeeps_m72D D Δ Γ) (h₀ : Env.SimInvariantEC_m68D D Δ Γ [] Ω₀) :
    ∃ Ω', Reorg D Δ Γ Ω₀ Γ Ω' ∧ Env.SimInvariantEC_m68D D Δ Γ [] Ω' ∧
      Env.RealRel_m68D Ω₀ Ω' ∧ Env.HiddenRealized_m65D D Ω' :=
  Env.hiddenPhase_of_open_m74D
    (fun Ω hI hrel hn => Env.dropOpenAll2_of_R_m74D hI.realState_m68D (hopen Ω hI hrel hn))
    hkeep h₀

end BorrowCheck.LLBCA

end
