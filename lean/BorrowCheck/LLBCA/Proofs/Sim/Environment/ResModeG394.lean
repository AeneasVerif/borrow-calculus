module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.DescentG379
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesRes102

@[expose] public section

/-! # The reservation mode at a generic descent site (round m394B)

Proof-only. Round m102D's reservation mode (`HidingShapesRes102.lean`, `Env.resDescendB_m102D`)
runs at a FOLD site (`Env.FoldSite_m73D`) over `SpineTo` rests. Its case analysis never reads the
site but through the field value, its target and index, the rebuild, and three rows. This file is
the port to the generic sites of round m379B (`Env.DSite_m379B`: a fold field or the content of an
activated node) with `SpineToA` rests (activated nodes allowed below the reservation):

* `Env.DescStateG_m379B.childF_m394B`: the descent state of kind `(b, false)` moves to a child
  (no `⊥` closure to transport);
* `Env.ResRowsG_m394B`: the site-specific inputs — the field well formed (`fldWf`), D-RES at a
  live reservation of the field (`dres`), the EC wrap (`wrap`, the hook `wrap` of
  `Env.DescHooksG_m379B`), and the two open cases of round m102D: `congIn` (Subtype-ReservedLoan
  congruence with the subject inside the content) and `act` (Subtype-ReservedLoan-Activate at a
  non-empty filtered index);
* the forgetting mode `Env.fgModeG_m394B` (Subtype-Bot and Dead-Right at a node holding a live
  reservation: D-RES at the reservation below), the peels, RightForget, the nodes holding a live
  reservation deeper (fake loans, shared loans, conditionals), and the live reservation itself;
* **`Env.resDescendG_m394B`**: the reservation-mode descent at a generic site. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## Moving the state of kind `(b, false)` -/

namespace Env.DescStateG_m379B

variable {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
  {S : Env.DSite_m379B D Δ Ω i} {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems}
  {R' : BC.PathElems} {N : Value} {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty}
  {Αn : BC.LftSet} {Γw : BC.LftCtx}

/-- **The state of kind `(b, false)` moves to a child** (as `Env.DescStateG_m379B.child`, no `⊥`
    step: the closure is trivial at `c = false`). -/
theorem childF_m394B (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    {e : PathElem} {S' : BC.PathElems} {N' : Value} {Rrest' : PathElems} {π' : List HStep_m61D}
    {sN tc : BC.Ty} {Αc : BC.LftSet} {Γw' : BC.LftCtx}
    (hc : N.childAt e = some N') (hpe : N.SLPathFP [e] S') (hRr : Rrest = e :: Rrest')
    (hsp' : SpineToA_m363I N' Rrest' π' u) (hN : N.toBC = sN)
    (hsub' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αc N'.toBC tc)
    (hstep : ∀ w s', BC.Ty.LoanReplaceFP sN S' N'.toBC w s' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αc w tc →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn s' t)
    (htw : tc.WellFormed D Δ.toBC) (htv : tc.ValidLifetimes (Env.hctx Γ Ω))
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) Γw') (hse : Sees_m61D D Γw' N'.toBC π' (some a))
    (hns : ¬ Sees_m61D D Γw' tc π' (some a)) :
    Env.DescStateG_m379B b false D Δ Γ Ω i S P a u (R ++ [e]) (R' ++ S') N' Rrest' π' tc Αc
      Γw' := by
  obtain ⟨hpath, hread, hP, -, -, hreb, -, -, -, -, -, -⟩ := hst
  subst hN
  subst hRr
  exact ⟨hpath.append_m73D hread hpe, hread.append (Read.cons_iff.mpr ⟨N', hc, .base rfl rfl⟩),
    by rw [hP]; simp, hsp', hsub', reb_childB_m82A (hpath.read_toBC hread)
      (hpe.read_toBC (Read.cons_iff.mpr ⟨N', hc, .base rfl rfl⟩)) hreb hstep, htw, htv,
    hle, hse, hns, trivial⟩

/-- **The state of kind `(b, false)` peels the target** at the same node. -/
theorem peelF_m394B (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    {t' : BC.Ty} {Αn' : BC.LftSet} {Γw' : BC.LftCtx}
    (hsub' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn' N.toBC t')
    (hw : ∀ w, BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn' w t' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w t)
    (htw : t'.WellFormed D Δ.toBC) (htv : t'.ValidLifetimes (Env.hctx Γ Ω))
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) Γw') (hse : Sees_m61D D Γw' N.toBC π (some a))
    (hns : ¬ Sees_m61D D Γw' t' π (some a)) :
    Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t' Αn' Γw' := by
  obtain ⟨hpath, hread, hP, hsp, -, hreb, -⟩ := hst
  exact ⟨hpath, hread, hP, hsp, hsub', fun w σ' hr h => hreb w σ' hr (hw w h), htw, htv, hle,
    hse, hns, trivial⟩

/-- **Subtype-Refl is impossible** (the target would reflect the subject). -/
theorem refl_false_m394B {c : Bool}
    (hst : Env.DescStateG_m379B b c D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    (he : N.toBC = t) : False := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hse, hns, -⟩ := hst
  exact hns (he ▸ hse)

/-- The node's view is well formed. -/
theorem viewWf_m394B {c : Bool}
    (hst : Env.DescStateG_m379B b c D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw) :
    N.toBC.WellFormed D Δ.toBC :=
  (hst.1.read_toBC hst.2.1).wellFormed S.hfwf

end Env.DescStateG_m379B

/-! ## The site-specific inputs -/

/-- Proof-only (round m394B): **the induction hypothesis of the reservation mode at a generic
    site** (round m102D's `Env.ResIHB_m102D` at `Env.DSite_m379B`, `SpineToA` rests). -/
def Env.ResIHG_m394B (b : Bool) (G : Prop) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω : Env) (i : Nat) (S : Env.DSite_m379B D Δ Ω i) (P : PathElems) (a : Lifetime) (u : Value)
    (Rrest : PathElems) (t : BC.Ty) : Prop :=
  ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (π : List HStep_m61D) (Αn : BC.LftSet)
    (Γw : BC.LftCtx), Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw →
    N.HoldsLiveRes → G

/-- Proof-only (round m394B): **the D-RES row at a generic site**: a live reservation of the
    field at a loan path of kind `b`, its activation guard at `∅`, and the field re-checked for
    every replacement of the reservation's view by its de-reserved view: the goal. -/
def Env.DResRowG_m394B (b : Bool) (G : Prop) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω : Env) (i : Nat) (S : Env.DSite_m379B D Δ Ω i) : Prop :=
  ∀ (R : PathElems) (R' : BC.PathElems) (ℓ : LoanId) (α₀ β₀ : Lifetime) (α β : Option Lifetime)
    (τ_p τ_f e : BC.Ty) (τs_l : List BC.Ty) (v_c : Value) (vis : Bool),
    S.fld.SLPathB_m82A b R R' → Read S.fld R (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) →
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v_c.toBC e →
    BC.Ty.WellFormedL D Δ.toBC (.mutBorrow none τ_p e) → (BC.Ty.mutBorrow none τ_p e).Closed →
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τ_p e) →
    (∀ σ', BC.Ty.LoanReplaceB_m82A b S.fld.toBC R'
        (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).toBC
        (Value.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l).toBC σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) S.ΑK σ' S.τk) → G

/-- Proof-only (round m394B): **the EC wrap at a generic site** (the field `wrap` of
    `Env.DescHooksG_m379B`). -/
def Env.WrapRowG_m394B (b : Bool) (G : Prop) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω : Env) (i : Nat) (S : Env.DSite_m379B D Δ Ω i) (P : PathElems) (u : Value) : Prop :=
  ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (ρ : Lifetime) (τ' : BC.Ty) (Αn : BC.LftSet),
    S.fld.SLPathB_m82A b R R' → Read S.fld R N → (∀ (o : Option Value) (A : BC.Ty), N ≠ .bot o A) →
    P = S.Q ++ (R ++ Rrest) → SpineToA_m363I N Rrest π u → (Rrest = [] → ¬ N.IsWrap_m72D) →
    BC.LftLive (Env.hctx Γ Ω) ρ →
    BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ)) Αn N.toBC τ' →
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn true N.toBC →
    (∀ w' σ', BC.Ty.LoanReplaceB_m82A b S.fld.toBC R' N.toBC w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w' (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ') →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) S.ΑK σ' S.τk) → G

/-- The hook `wrap` of a generic descent is the wrap row. -/
theorem Env.DescHooksG_m379B.wrapRow_m394B {b c : Bool} {G : Prop} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {S : Env.DSite_m379B D Δ Ω i} {P : PathElems}
    {a : Lifetime} {u : Value} (hk : Env.DescHooksG_m379B b c G D Δ Γ Ω i S P a u) :
    Env.WrapRowG_m394B b G D Δ Γ Ω i S P u :=
  hk.wrap

/-- Proof-only (round m394B): **the congruence case of the reservation mode at a generic site**
    (round m102D's `congIn`, `SpineToA` content rest, asked below the bound `B`). -/
def Env.ResCongInG_m394B (b : Bool) (G : Prop) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω : Env) (i : Nat) (S : Env.DSite_m379B D Δ Ω i) (P : PathElems) (a : Lifetime) (u : Value)
    (B : Nat) : Prop :=
  ∀ (R : PathElems) (R' : BC.PathElems) (R₁ : PathElems) (π₁ : List HStep_m61D)
    (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p : BC.Ty) (v_c : Value) (vis : Bool) (β₀ : Lifetime)
    (β : Option Lifetime) (τ_f : BC.Ty) (τs_l : List BC.Ty) (α' β' : Option Lifetime)
    (τ'_p τ'_c τ'_f : BC.Ty),
    Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R'
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) (.loan :: R₁) (.res β :: π₁) t Αn Γw →
    R₁.length < B → SpineToA_m363I v_c R₁ π₁ u →
    t = .resLoan α' τ'_p τ'_c β' τ'_f →
    BC.LftGe (Env.hctx Γ Ω) α α' → BC.LftLe (Env.hctx Γ Ω) β β' →
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ τ'_p τ_p →
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn) v_c.toBC
      τ'_c →
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (latestFuture τ_f τs_l) τ'_f →
    τ'_p.WellFormed D Δ.toBC → G

/-- Proof-only (round m394B): **the activation case of the reservation mode at a generic site**
    (round m102D's `act`: Subtype-ReservedLoan-Activate at a non-empty filtered index). -/
def Env.ResActG_m394B (b : Bool) (G : Prop) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω : Env) (i : Nat) (S : Env.DSite_m379B D Δ Ω i) (P : PathElems) (a : Lifetime) (u : Value) :
    Prop :=
  ∀ (R : PathElems) (R' : BC.PathElems) (Rrest : PathElems) (π : List HStep_m61D)
    (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p : BC.Ty) (v_c : Value) (vis : Bool) (β₀ : Lifetime)
    (β : Option Lifetime) (τ_f : BC.Ty) (τs_l : List BC.Ty) (e : BC.Ty),
    Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R'
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) Rrest π t Αn Γw →
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn) v_c.toBC e →
    BC.Compat D v_c.toBC e →
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τ_p e) →
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (.mutLoan β (latestFuture τ_f τs_l)) t →
    BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn ≠ ∅ → G

/-- Proof-only (round m394B): **the site-specific inputs of the reservation mode at a generic
    site**, for the goal `G` and the bound `B` of `congIn`. -/
structure Env.ResRowsG_m394B (b : Bool) (G : Prop) (D : BC.DeclCtx) (Δ : TyVarCtx)
    (Γ : BC.LftCtx) (Ω : Env) (i : Nat) (S : Env.DSite_m379B D Δ Ω i) (P : PathElems)
    (a : Lifetime) (u : Value) (B : Nat) : Prop where
  fldWf : ∃ Α : BC.LftSet, S.fld.WellFormed D Δ (Env.hctx Γ Ω) Α
  dres : Env.DResRowG_m394B b G D Δ Γ Ω i S
  wrap : Env.WrapRowG_m394B b G D Δ Γ Ω i S P u
  congIn : Env.ResCongInG_m394B b G D Δ Γ Ω i S P a u B
  act : Env.ResActG_m394B b G D Δ Γ Ω i S P a u

section ResMode

variable {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
  {S : Env.DSite_m379B D Δ Ω i} {P : PathElems} {a : Lifetime} {u : Value} {G : Prop}
  {R : PathElems} {R' : BC.PathElems} {N : Value} {Rrest : PathElems} {π : List HStep_m61D}
  {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx} {B : Nat}

/-- A node of the field read at a loan path is well formed at some index. -/
theorem Env.ResRowsG_m394B.nodeWf
    (hr : Env.ResRowsG_m394B b G D Δ Γ Ω i S P a u B) {R : PathElems} {R' : BC.PathElems}
    {N : Value} (hpath : S.fld.SLPathB_m82A b R R') (hread : Read S.fld R N) :
    ∃ Α : BC.LftSet, N.WellFormed D Δ (Env.hctx Γ Ω) Α := by
  obtain ⟨Α, hfw⟩ := hr.fldWf
  exact ⟨_, Value.WellFormed.read_at_spine hread hfw
    (Value.LoanSpineAlong.foldedSpine R hpath.loanSpine)⟩

/-! ### The forgetting mode -/

/-- Proof-only (round m394B): **the forgetting mode at a generic site** (round m102D's
    `Env.FgModeB_m102D` at `Env.DSite_m379B`). -/
def Env.FgModeG_m394B (b : Bool) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (i : Nat) (S : Env.DSite_m379B D Δ Ω i) (V : Value) (R : PathElems) (R' : BC.PathElems)
    (Α' : BC.LftSet) : Prop :=
  S.fld.SLPathB_m82A b R R' ∧ Read S.fld R V ∧ V.HoldsLiveRes ∧
  BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false V.toBC ∧
  ∀ T σ', BC.Ty.LoanReplaceB_m82A b S.fld.toBC R' V.toBC T σ' →
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false T → T.WellFormed D Δ.toBC →
    T.shape = V.toBC.shape →
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) S.ΑK σ' S.τk

/-- The node's view of the forgetting mode is well formed. -/
theorem Env.FgModeG_m394B.wf {V : Value} {Α' : BC.LftSet}
    (h : Env.FgModeG_m394B b D Δ Γ Ω i S V R R' Α') : V.toBC.WellFormed D Δ.toBC :=
  (h.1.read_toBC h.2.1).wellFormed S.hfwf

/-- **The forgetting mode moves to a child** holding the live reservation. -/
theorem Env.FgModeG_m394B.child {V : Value} {Α' : BC.LftSet}
    (h : Env.FgModeG_m394B b D Δ Γ Ω i S V R R' Α') {e : PathElem}
    {S' : BC.PathElems} {V' : Value} {sV : BC.Ty} {Α'' : BC.LftSet}
    (hc : V.childAt e = some V') (hpe : V.SLPathFP [e] S') (hh : V'.HoldsLiveRes)
    (hN : V.toBC = sV) (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' false V'.toBC)
    (hstep : ∀ T s', BC.Ty.LoanReplaceFP sV S' V'.toBC T s' →
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' false T → T.WellFormed D Δ.toBC →
      T.shape = V'.toBC.shape →
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false s' ∧ s'.WellFormed D Δ.toBC ∧
        s'.shape = sV.shape) :
    Env.FgModeG_m394B b D Δ Γ Ω i S V' (R ++ [e]) (R' ++ S') Α'' := by
  obtain ⟨hpath, hread, -, -, hreb⟩ := h
  subst hN
  refine ⟨hpath.append_m73D hread hpe, hread.append (Read.cons_iff.mpr ⟨V', hc, .base rfl rfl⟩),
    hh, hf, fun T σ' hr hT hTw hTs => ?_⟩
  obtain ⟨s₁, hr₁, hr₂⟩ := BC.Ty.LoanReplaceB_m82A.split_m69D (hpath.read_toBC hread)
    (hpe.read_toBC (Read.cons_iff.mpr ⟨V', hc, .base rfl rfl⟩)) hr
  obtain ⟨h₁, h₂, h₃⟩ := hstep T s₁ hr₁ hT hTw hTs
  exact hreb s₁ σ' hr₂ h₁ h₂ h₃

/-- **The leaf of the forgetting mode: D-RES at the live reservation** (round m102D's
    `Env.fgModeLeafB_m102D` at a generic site). -/
theorem Env.fgModeLeafG_m394B (hs : Env.RealState_m68D D Δ Γ Ω)
    (hr : Env.ResRowsG_m394B b G D Δ Γ Ω i S P a u B) {Α' : BC.LftSet} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_l : List BC.Ty}
    {v_c : Value} {vis : Bool}
    (h : Env.FgModeG_m394B b D Δ Γ Ω i S (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) R R'
      Α') : G := by
  have hD : D.WellFormed := hs.1.declsWf
  obtain ⟨hpath, hread, -, hf, hreb⟩ := h
  obtain ⟨Α, hwfN⟩ := hr.nodeWf hpath hread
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
  exact hr.dres R R' ℓ α₀ β₀ α β τ_p τ_f v_c.toBC τs_l v_c vis hpath hread
    ((BC.SubtypeTF.refl rfl).toSubtype) hM0.toL hM0.closed hfg
    (fun σ' hrep => hreb _ σ' hrep hnf hnw (by simpa only [Value.toBC] using hns))

/-- **The forgetting mode has a row** (round m102D's `Env.fgModeB_m102D` at a generic site, over a
    `SpineToA` path: the activated nodes hold no live reservation). -/
theorem Env.fgModeG_m394B (hs : Env.RealState_m68D D Δ Γ Ω)
    (hr : Env.ResRowsG_m394B b G D Δ Γ Ω i S P a u B) :
    ∀ {V : Value} {Rrest : PathElems} {π : List HStep_m61D}, SpineToA_m363I V Rrest π u →
      u.LandNode_m62D a → ∀ {R : PathElems} {R' : BC.PathElems} {Α' : BC.LftSet},
      Env.FgModeG_m394B b D Δ Γ Ω i S V R R' Α' → G := by
  have hD : D.WellFormed := hs.1.declsWf
  intro V Rrest π hsp
  induction hsp with
  | nil =>
      intro hun R R' Α' h
      obtain ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, rfl⟩ :=
        (h.2.2.1.landNode_m78A hun).eq_m78A
      exact Env.fgModeLeafG_m394B hs hr h
  | resLoan _ _ =>
      intro hun R R' Α' h
      exact Env.fgModeLeafG_m394B hs hr h
  | box _ _ =>
      intro hun R R' Α' h
      exact (by simp [Value.HoldsLiveRes, Env.FgModeG_m394B] at h : False).elim
  | mutBorrow _ _ =>
      intro hun R R' Α' h
      exact (by simp [Value.HoldsLiveRes, Env.FgModeG_m394B] at h : False).elim
  | tuple _ _ _ =>
      intro hun R R' Α' h
      exact (by simp [Value.HoldsLiveRes, Env.FgModeG_m394B] at h : False).elim
  | adt _ _ _ =>
      intro hun R R' Α' h
      exact (by simp [Value.HoldsLiveRes, Env.FgModeG_m394B] at h : False).elim
  | variants _ _ _ =>
      intro hun R R' Α' h
      exact (by simp [Value.HoldsLiveRes, Env.FgModeG_m394B] at h : False).elim
  | arl _ _ =>
      intro hun R R' Α' h
      exact (by simp [Value.HoldsLiveRes, Env.FgModeG_m394B] at h : False).elim
  | arb _ _ =>
      intro hun R R' Α' h
      exact (by simp [Value.HoldsLiveRes, Env.FgModeG_m394B] at h : False).elim
  | @fakeMutLoan a₁ w _ R₁ π₁ _ ih =>
      intro hun R R' Α' h
      have hVwf := h.wf
      obtain ⟨-, -, hh, hf, -⟩ := id h
      simp only [Value.toBC] at hf hVwf
      have hh' : w.HoldsLiveRes := by simpa [Value.HoldsLiveRes] using hh
      have hhd := hf.forgetHead hD hVwf
      simp only [BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hhd
      obtain ⟨hda | hda, hfw, -⟩ := hhd
      · cases hda
      · obtain ⟨-, hcl⟩ := BC.Ty.WellFormed.mutLoan_iff.mp hVwf
        refine ih hr hun (h.child (sV := .mutLoan a₁ w.toBC) rfl (.fakeMutLoan .nil) hh'
          (by simp only [Value.toBC]) hfw (fun T s' hr' hT hTw hTs => ?_))
        cases hr' with
        | mutLoan hr'' =>
            rw [hr''.nil_inv_m73D]
            exact ⟨.mutLoan rfl hT (.inr hda), BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hTw, hcl⟩,
              by simpa only [BC.Ty.shape] using hTs⟩
  | @shrLoan vis ℓ a₁ w _ R₁ π₁ _ ih =>
      intro hun R R' Α' h
      have hVwf := h.wf
      obtain ⟨-, -, hh, hf, -⟩ := id h
      have hh' : w.HoldsLiveRes := by simpa [Value.HoldsLiveRes] using hh
      cases vis with
      | true =>
          simp only [Value.toBC] at hf hVwf
          have hhd := hf.forgetHead hD hVwf
          simp only [BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hhd
          obtain ⟨hside, hfw, -⟩ := hhd
          obtain ⟨-, hcl⟩ := BC.Ty.WellFormed.shrLoan_iff.mp hVwf
          refine ih hr hun (h.child (sV := .shrLoan a₁ w.toBC) rfl (.shrLoanVis .nil) hh'
            (by simp only [Value.toBC]) hfw (fun T s' hr' hT hTw hTs => ?_))
          cases hr' with
          | shrLoan hr'' =>
              rw [hr''.nil_inv_m73D]
              refine ⟨.shrLoan rfl ?_ hside, BC.Ty.WellFormed.shrLoan_iff.mpr ⟨hTw, hcl⟩,
                by simpa only [BC.Ty.shape] using hTs⟩
              rw [Finset.union_comm, ← Finset.insert_eq]
              exact hT
      | false =>
          simp only [Value.toBC] at hf
          refine ih hr hun (h.child (sV := w.toBC) (S' := []) rfl (.shrLoanHid .nil) hh'
            (by simp only [Value.toBC]) hf (fun T s' hr' hT hTw hTs => ?_))
          rw [hr'.nil_inv_m73D]
          exact ⟨hT, hTw, hTs⟩
  | @ite s bb w τ₀ τ _ R₁ π₁ _ ih =>
      intro hun R R' Α' h
      have hVwf := h.wf
      obtain ⟨-, -, hh, hf, -⟩ := id h
      have hh' : w.HoldsLiveRes := by simpa [Value.HoldsLiveRes] using hh
      cases bb with
      | true =>
          simp only [Value.toBC, ↓reduceIte] at hf hVwf
          have hhd := hf.forgetHead hD hVwf
          simp only [BC.ForgetHead] at hhd
          obtain ⟨hf0, hf1⟩ := hhd
          obtain ⟨hc01, -, hw1⟩ := BC.Ty.WellFormed.ifThenElse_iff.mp hVwf
          refine ih hr hun (h.child (sV := .ifThenElse s w.toBC τ) rfl (.iteT .nil) hh'
            (by simp only [Value.toBC, ↓reduceIte]) hf0 (fun T s' hr' hT hTw hTs => ?_))
          cases hr' with
          | ite0 hr'' =>
              rw [hr''.nil_inv_m73D]
              exact ⟨.ifThenElse rfl hT hf1, BC.Ty.WellFormed.ifThenElse_iff.mpr
                ⟨BC.Compat.ofShape hTw hw1 (hTs.trans hc01.toShape), hTw, hw1⟩,
                by simpa only [BC.Ty.shape] using hTs⟩
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte] at hf hVwf
          have hhd := hf.forgetHead hD hVwf
          simp only [BC.ForgetHead] at hhd
          obtain ⟨hf0, hf1⟩ := hhd
          obtain ⟨hc01, hw0, -⟩ := BC.Ty.WellFormed.ifThenElse_iff.mp hVwf
          refine ih hr hun (h.child (sV := .ifThenElse s τ w.toBC) rfl (.iteF .nil) hh'
            (by simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]) hf1
            (fun T s' hr' hT hTw hTs => ?_))
          cases hr' with
          | ite1 hr'' =>
              rw [hr''.nil_inv_m73D]
              exact ⟨.ifThenElse rfl hf0 hT, BC.Ty.WellFormed.ifThenElse_iff.mpr
                ⟨BC.Compat.ofShape hw0 hTw (hc01.toShape.trans hTs.symm), hw0, hTw⟩,
                by simp only [BC.Ty.shape]⟩

/-- **A forgetting rule at a node holding a live reservation reaches the goal** (round m102D's
    `Env.resForgetB_m102D` at a generic site). -/
theorem Env.resForgetG_m394B (hs : Env.RealState_m68D D Δ Γ Ω)
    (hr : Env.ResRowsG_m394B b G D Δ Γ Ω i S P a u B)
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    (hun : u.LandNode_m62D a) (hh : N.HoldsLiveRes)
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC)
    (hT : ∀ T, BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false T → T.WellFormed D Δ.toBC →
      T.shape = N.toBC.shape → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn T t) : G :=
  Env.fgModeG_m394B hs hr hst.2.2.2.1 hun
    ⟨hst.1, hst.2.1, hh, hf, fun T σ' hr' h1 h2 h3 => hst.2.2.2.2.2.1 T σ' hr' (hT T h1 h2 h3)⟩

/-- **Subtype-Bot** at a node holding a live reservation (generic site). -/
theorem Env.resBotG_m394B (hs : Env.RealState_m68D D Δ Γ Ω)
    (hr : Env.ResRowsG_m394B b G D Δ Γ Ω i S P a u B)
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    (hun : u.LandNode_m62D a) (hh : N.HoldsLiveRes) {τ_b : BC.Ty} (ht : t = .bot τ_b)
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC)
    (hc : BC.Compat D τ_b N.toBC) (hwb : τ_b.WellFormed D Δ.toBC) : G := by
  subst ht
  have hNwf := hst.viewWf_m394B
  exact Env.resForgetG_m394B hs hr hst hun hh hf (fun T hT hTw hTs =>
    .bot rfl rfl hT (BC.Compat.trans hc (BC.Compat.ofShape hNwf hTw hTs.symm)) hwb)

/-- **Subtype-MutableBorrow-Dead-Right** at a node holding a live reservation (generic site). -/
theorem Env.resMutDRG_m394B (hs : Env.RealState_m68D D Δ Γ Ω)
    (hr : Env.ResRowsG_m394B b G D Δ Γ Ω i S P a u B)
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    (hun : u.LandNode_m62D a) (hh : N.HoldsLiveRes) {β : Option Lifetime} {τ_p τ_c : BC.Ty}
    (ht : t = .mutBorrow β τ_p τ_c) (hd : BC.LftDead (Env.hctx Γ Ω) β)
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC)
    (hpc : BC.Compat D τ_p τ_c) (hc : BC.Compat D N.toBC (.mutBorrow β τ_p τ_c)) : G := by
  have htw := hst.2.2.2.2.2.2.1
  subst ht
  exact Env.resForgetG_m394B hs hr hst hun hh hf (fun T hT hTw hTs =>
    .mutBorrowDeadRight rfl hd hT hpc (BC.Compat.ofShape hTw htw (hTs.trans hc.toShape)))

/-- **Subtype-SharedBorrow-Dead-Right** at a node holding a live reservation (generic site). -/
theorem Env.resShrDRG_m394B (hs : Env.RealState_m68D D Δ Γ Ω)
    (hr : Env.ResRowsG_m394B b G D Δ Γ Ω i S P a u B)
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    (hun : u.LandNode_m62D a) (hh : N.HoldsLiveRes) {β : Option Lifetime} {τ : BC.Ty}
    (ht : t = .shrBorrow β τ) (hd : BC.LftDead (Env.hctx Γ Ω) β)
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC)
    (hc : BC.Compat D N.toBC (.shrBorrow β τ)) : G := by
  have htw := hst.2.2.2.2.2.2.1
  subst ht
  exact Env.resForgetG_m394B hs hr hst hun hh hf (fun T hT hTw hTs =>
    .shrBorrowDeadRight rfl hd hT (BC.Compat.ofShape hTw htw (hTs.trans hc.toShape)))

/-! ### Peels of the target -/

/-- **MutableLoan-Right** (and RightForget at `∅`) in the reservation mode (generic site). -/
theorem Env.resPeelMutG_m394B
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    (hh : N.HoldsLiveRes)
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.ResIHG_m394B b G D Δ Γ Ω i S P a u Rrest t')
    {α : Option Lifetime} {τ' : BC.Ty} (ht : t = .mutLoan α τ')
    (hsub' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn N.toBC τ') : G := by
  subst ht
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns, -⟩ := id hst
  exact ihT τ' (by simp only [BC.Ty.mutLoan.sizeOf_spec]; omega) R R' N π Αn (Γw.killOpt α)
    (hst.peelF_m394B hsub' (fun w hw => .mutLoanRight rfl rfl hw)
      (BC.Ty.WellFormed.mutLoan_iff.mp htw).1
      (BC.Ty.ValidLifetimes_mutLoan.mp htv).2 (hle.trans (BC.Ctx.Le.kill_self Γw α))
      (hse.mono (BC.Ctx.Le.kill_self Γw α))
      (fun ⟨Γe, τe, hw, hd⟩ => hns ⟨Γe, τe, .mutLoanL (BC.LftVar.monadLift_eq_ofOpt α) hw, hd⟩))
    hh

/-- **SharedLoan-Right** in the reservation mode (generic site). -/
theorem Env.resPeelShrG_m394B
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    (hh : N.HoldsLiveRes)
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.ResIHG_m394B b G D Δ Γ Ω i S P a u Rrest t')
    {α : Option Lifetime} {τ' : BC.Ty} (ht : t = .shrLoan α τ')
    (hsub' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (insert α Αn) N.toBC τ') : G := by
  subst ht
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns, -⟩ := id hst
  exact ihT τ' (by simp only [BC.Ty.shrLoan.sizeOf_spec]; omega) R R' N π (insert α Αn) Γw
    (hst.peelF_m394B hsub' (fun w hw => .shrLoanRight rfl rfl hw)
      (BC.Ty.WellFormed.shrLoan_iff.mp htw).1
      (BC.Ty.ValidLifetimes_shrLoan.mp htv).2 hle hse
      (fun ⟨Γe, τe, hw, hd⟩ => hns ⟨Γe, τe, .shrLoanL hw, hd⟩)) hh

/-- **ReservedBorrow-Right** in the reservation mode (generic site). -/
theorem Env.resPeelResBorrowG_m394B
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    (hh : N.HoldsLiveRes)
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.ResIHG_m394B b G D Δ Γ Ω i S P a u Rrest t')
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} (ht : t = .resBorrow α τ_p β τ_f)
    (hsub' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn N.toBC (.mutBorrow β τ_f τ_p))
    (hwf : τ_f.WellFormed D Δ.toBC) : G := by
  subst ht
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns, -⟩ := id hst
  obtain ⟨hpf, hwp, hwf', -, hβc⟩ := BC.Ty.WellFormed.resBorrow_iff.mp htw
  obtain ⟨-, hβv, hpv, hfv⟩ := BC.Ty.ValidLifetimes_resBorrow.mp htv
  have hα := sizeOf_opt_pos_m73D (α >>= fun x => pure (BC.LftVar.free x))
  refine ihT _ (by simp only [BC.Ty.mutBorrow.sizeOf_spec, BC.Ty.resBorrow.sizeOf_spec]; omega)
    R R' N π Αn Γw (hst.peelF_m394B hsub' (fun w hw => .resBorrowRight rfl hw hwf)
      (BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨BC.Compat.symm hpf, hwf', hwp, hβc⟩)
      (BC.Ty.ValidLifetimes_mutBorrow.mpr ⟨hβv, hfv, hpv⟩) hle hse (fun hs' => ?_)) hh
  obtain ⟨Γe, τe, hw, hd⟩ := hs'
  cases hw with
  | nil => exact hns ⟨_, _, .nil, hd⟩
  | mutBorrow hk => exact hns ⟨Γe, τe, .resBorrow hk, hd⟩

/-- **ReservedLoan-Right** in the reservation mode (generic site). -/
theorem Env.resPeelResLoanG_m394B
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    (hh : N.HoldsLiveRes)
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.ResIHG_m394B b G D Δ Γ Ω i S P a u Rrest t')
    {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty} (ht : t = .resLoan α τ_p τ_c β τ_f)
    (hd : BC.LftDead (Env.hctx Γ Ω) α) (hpc : BC.Compat D τ_p τ_c) (hcf : BC.Compat D τ_c τ_f)
    (hsub' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn N.toBC (.mutLoan β τ_f))
    (hwp : τ_p.WellFormed D Δ.toBC) (hwc : τ_c.WellFormed D Δ.toBC) : G := by
  subst ht
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns, -⟩ := id hst
  obtain ⟨-, -, -, -, hwf', -, hβc⟩ := BC.Ty.WellFormed.resLoan_iff.mp htw
  obtain ⟨-, hβv, -, -, hfv⟩ := BC.Ty.ValidLifetimes_resLoan.mp htv
  have hα := sizeOf_opt_pos_m73D (α >>= fun x => pure (BC.LftVar.free x))
  refine ihT _ (by simp only [BC.Ty.mutLoan.sizeOf_spec, BC.Ty.resLoan.sizeOf_spec]; omega)
    R R' N π Αn Γw (hst.peelF_m394B hsub' (fun w hw => .resLoanRight rfl hd hpc hcf hw hwp hwc)
      (BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hwf', hβc⟩)
      (BC.Ty.ValidLifetimes_mutLoan.mpr ⟨hβv, hfv⟩) hle hse (fun hs' => ?_)) hh
  obtain ⟨Γe, τe, hw, hd'⟩ := hs'
  cases hw with
  | nil => exact hns ⟨_, _, .nil, hd'⟩
  | mutLoanL he hk => exact hns ⟨Γe, τe, .resLoanF he hk, hd'⟩

/-- **RightForget** in the reservation mode (generic site): at `∅` a peel, at a live `ρ` the wrap
    row (a node holding a live reservation is no `⊥` node and no wrapper). -/
theorem Env.resRightForgetG_m394B
    (hr : Env.ResRowsG_m394B b G D Δ Γ Ω i S P a u B)
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    (hh : N.HoldsLiveRes)
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.ResIHG_m394B b G D Δ Γ Ω i S P a u Rrest t')
    {α : Option Lifetime} {τ' : BC.Ty} (ht : t = .mutLoan α τ')
    (hkill : BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt α) Αn N.toBC τ')
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn true N.toBC) : G := by
  cases α with
  | none => exact Env.resPeelMutG_m394B hst hh ihT ht hkill
  | some ρ =>
      subst ht
      obtain ⟨hpath, hread, hP, hsp, -, hreb, -, htv, -, -, -, -⟩ := id hst
      have hρ : BC.LftLive (Env.hctx Γ Ω) ρ := by
        have hv := (BC.Ty.ValidLifetimes_mutLoan.mp htv).1
        rw [BC.LftVar.monadLift_eq_ofOpt, BC.LftValidV_ofOpt] at hv
        rcases hv with hv | hv
        · cases hv
        · exact hv
      refine hr.wrap R R' N Rrest π ρ τ' Αn hpath hread (fun o A he => ?_) hP hsp
        (fun _ => hh.not_wrap_m78A) hρ hkill hf (fun w' σ' hr' hw => hreb w' σ' hr' ?_)
      · subst he
        simp [Value.HoldsLiveRes] at hh
      · rw [BC.LftVar.monadLift_eq_ofOpt]
        exact hw

end ResMode

section ResNodes

variable {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
  {S : Env.DSite_m379B D Δ Ω i} {P : PathElems} {a : Lifetime} {u : Value} {G : Prop}
  {R : PathElems} {R' : BC.PathElems} {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty}
  {Αn : BC.LftSet} {Γw : BC.LftCtx} {B : Nat}

/-- **A fake mutable loan holding a live reservation** (round m102D's `Env.resFakeB_m102D` at a
    generic site). -/
theorem Env.resFakeG_m394B (hs : Env.RealState_m68D D Δ Γ Ω)
    (hr : Env.ResRowsG_m394B b G D Δ Γ Ω i S P a u B) (hun : u.LandNode_m62D a)
    {a₁ : Option Lifetime} {w : Value}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' (.fakeMutLoan a₁ w) Rrest π t Αn
      Γw)
    (hh : w.HoldsLiveRes)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t',
      Env.ResIHG_m394B b G D Δ Γ Ω i S P a u Rrest' t')
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.ResIHG_m394B b G D Δ Γ Ω i S P a u Rrest t') : G := by
  have hh0 : (Value.fakeMutLoan a₁ w).HoldsLiveRes := hh
  obtain ⟨-, -, -, hsp, hsub, -, htw, htv, hle, hse, hns, -⟩ := id hst
  cases hsp with
  | nil => exact (by simp [Value.LandNode_m62D] at hun : False).elim
  | @fakeMutLoan _ _ _ R₁ _ hsp' =>
  have hse₀ : Sees_m61D D Γw (.mutLoan a₁ w.toBC) π (some a) := by
    simpa only [Value.toBC] using hse
  cases hsub with
  | refl he => exact (hst.refl_false_m394B he).elim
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
        (hst.childF_m394B (sN := .mutLoan a₁ w.toBC) rfl (.fakeMutLoan .nil) rfl hsp'
          (by simp only [Value.toBC]) hsub'
          (fun w' s' hr' hw => by
            cases hr' with
            | mutLoan hr'' =>
                rw [hr''.nil_inv_m73D]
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
        (hst.childF_m394B (sN := .mutLoan a₁ w.toBC) rfl (.fakeMutLoan .nil) rfl hsp'
          (by simp only [Value.toBC]) hsub'
          (fun w' s' hr' hw => by
            cases hr' with
            | mutLoan hr'' =>
                rw [hr''.nil_inv_m73D]
                exact .mutLoanDeadLeft rfl rfl hd hw)
          htw htv hle hse' hns) hh
  | bot h0 h1 hf hc hwb =>
      subst h0
      exact Env.resBotG_m394B hs hr hst hun hh0 h1 hf hc hwb
  | mutBorrowDeadRight h1 hd hf hpc hc => exact Env.resMutDRG_m394B hs hr hst hun hh0 h1 hd hf hpc hc
  | shrBorrowDeadRight h1 hd hf hc => exact Env.resShrDRG_m394B hs hr hst hun hh0 h1 hd hf hc
  | mutLoanRightForget h0 h1 hsub' hf =>
      subst h0
      exact Env.resRightForgetG_m394B hr hst hh0 ihT h1 hsub' hf
  | mutLoanRight h0 h1 hsub' =>
      subst h0
      exact Env.resPeelMutG_m394B hst hh0 ihT h1 hsub'
  | shrLoanRight h0 h1 hsub' =>
      subst h0
      exact Env.resPeelShrG_m394B hst hh0 ihT h1 hsub'
  | resLoanRight h1 hd hpc hcf hsub' hwp hwc =>
      exact Env.resPeelResLoanG_m394B hst hh0 ihT h1 hd hpc hcf hsub' hwp hwc
  | resBorrowRight h1 hsub' hwf => exact Env.resPeelResBorrowG_m394B hst hh0 ihT h1 hsub' hwf
  | literalValue h0 | symbolicElim h0 | symbolicSubtype h0 | ifThenElse h0 | symbolicLeft h0
  | mutBorrow h0 | shrBorrow h0 | shrLoan h0 | resLoan h0 | resBorrow h0 | resLoanLeft h0
  | resBorrowLeft h0 | shrLoanSubsumed h0 | box h0 | tuple h0 | shrLoanDeadLeft h0 | adt h0
  | cons h0 | consAdt _ h0 | adtStruct _ h0 | adtStructAdt _ h0 | fnPtr h0 | variants h0
  | consVariants h0 | variantsAdt h0 | adtVariants h0 | variantsStruct h0 | variantsCons h0 =>
      simp [Value.toBC] at h0

/-- **A visible shared loan passed one-sidedly** in the reservation mode (generic site). -/
theorem Env.resShrDownG_m394B {ℓ : LoanId} {a₁ : Option Lifetime} {w : Value} {R₁ : PathElems}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' (.shrLoan true ℓ a₁ w)
      (.loan :: R₁) π t Αn Γw)
    (hh : w.HoldsLiveRes) (hsp' : SpineToA_m363I w R₁ π u)
    (ihR : ∀ Rrest', Rrest'.length < (PathElem.loan :: R₁).length → ∀ t',
      Env.ResIHG_m394B b G D Δ Γ Ω i S P a u Rrest' t')
    (hsubc : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w.toBC t)
    (hre : ∀ w', BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w' t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (.shrLoan a₁ w') t) : G := by
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns, -⟩ := id hst
  have hse' : Sees_m61D D Γw w.toBC π (some a) := by
    have hse₀ : Sees_m61D D Γw (.shrLoan a₁ w.toBC) π (some a) := by
      simpa only [Value.toBC] using hse
    obtain ⟨Γe, τe, hw, hd⟩ := hse₀
    cases hw with
    | nil => exact absurd ⟨_, _, .nil, hd⟩ hns
    | shrLoanL hk => exact ⟨Γe, τe, hk, hd⟩
  exact ihR R₁ (by simp) t (R ++ [.loan]) (R' ++ [.loan]) w π Αn Γw
    (hst.childF_m394B (sN := .shrLoan a₁ w.toBC) rfl (.shrLoanVis .nil) rfl hsp'
      (by simp only [Value.toBC]) hsubc
      (fun w' s' hr' hw => by
        cases hr' with
        | shrLoan hr'' =>
            rw [hr''.nil_inv_m73D]
            exact hre w' hw)
      htw htv hle hse' hns) hh

/-- **A visible shared loan holding a live reservation** (round m102D's `Env.resShrVisB_m102D`
    at a generic site). -/
theorem Env.resShrVisG_m394B (hs : Env.RealState_m68D D Δ Γ Ω)
    (hr : Env.ResRowsG_m394B b G D Δ Γ Ω i S P a u B) (hun : u.LandNode_m62D a) {ℓ : LoanId}
    {a₁ : Option Lifetime} {w : Value}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' (.shrLoan true ℓ a₁ w) Rrest π t Αn
      Γw)
    (hh : w.HoldsLiveRes)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t',
      Env.ResIHG_m394B b G D Δ Γ Ω i S P a u Rrest' t')
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.ResIHG_m394B b G D Δ Γ Ω i S P a u Rrest t') : G := by
  have hh0 : (Value.shrLoan true ℓ a₁ w).HoldsLiveRes := hh
  obtain ⟨-, -, -, hsp, hsub, -, htw, htv, hle, hse, hns, -⟩ := id hst
  cases hsp with
  | nil => exact (by simp [Value.LandNode_m62D] at hun : False).elim
  | @shrLoan _ _ _ _ _ R₁ _ hsp' =>
  cases hsub with
  | refl he => exact (hst.refl_false_m394B he).elim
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
        (hst.childF_m394B (sN := .shrLoan a₁ w.toBC) rfl (.shrLoanVis .nil) rfl hsp'
          (by simp only [Value.toBC]) hsub'
          (fun w' s' hr' hw => by
            cases hr' with
            | shrLoan hr'' =>
                rw [hr''.nil_inv_m73D]
                exact .shrLoan rfl rfl hle' hw)
          (BC.Ty.WellFormed.shrLoan_iff.mp htw).1 (BC.Ty.ValidLifetimes_shrLoan.mp htv).2 hle hse'
          (fun ⟨Γe, τe, hw, hd⟩ => hns ⟨Γe, τe, .shrLoanL hw, hd⟩)) hh
  | @shrLoanDeadLeft _ _ _ _ α τ τ' h0 h1 hd hsub' =>
      simp only [Value.toBC, BC.Ty.shrLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.ofOpt_inj] at h0
      obtain ⟨rfl, rfl⟩ := h0
      rw [← h1] at hsub'
      exact Env.resShrDownG_m394B hst hh hsp' ihR hsub'
        (fun w' hw => .shrLoanDeadLeft rfl rfl hd hw)
  | @shrLoanSubsumed _ _ _ _ α β τ τ' h0 h1 hmem hle' hsub' =>
      simp only [Value.toBC, BC.Ty.shrLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.ofOpt_inj] at h0
      obtain ⟨rfl, rfl⟩ := h0
      rw [← h1] at hsub'
      exact Env.resShrDownG_m394B hst hh hsp' ihR hsub'
        (fun w' hw => .shrLoanSubsumed rfl rfl hmem hle' hw)
  | bot h0 h1 hf hc hwb =>
      subst h0
      exact Env.resBotG_m394B hs hr hst hun hh0 h1 hf hc hwb
  | mutBorrowDeadRight h1 hd hf hpc hc => exact Env.resMutDRG_m394B hs hr hst hun hh0 h1 hd hf hpc hc
  | shrBorrowDeadRight h1 hd hf hc => exact Env.resShrDRG_m394B hs hr hst hun hh0 h1 hd hf hc
  | mutLoanRightForget h0 h1 hsub' hf =>
      subst h0
      exact Env.resRightForgetG_m394B hr hst hh0 ihT h1 hsub' hf
  | mutLoanRight h0 h1 hsub' =>
      subst h0
      exact Env.resPeelMutG_m394B hst hh0 ihT h1 hsub'
  | shrLoanRight h0 h1 hsub' =>
      subst h0
      exact Env.resPeelShrG_m394B hst hh0 ihT h1 hsub'
  | resLoanRight h1 hd hpc hcf hsub' hwp hwc =>
      exact Env.resPeelResLoanG_m394B hst hh0 ihT h1 hd hpc hcf hsub' hwp hwc
  | resBorrowRight h1 hsub' hwf => exact Env.resPeelResBorrowG_m394B hst hh0 ihT h1 hsub' hwf
  | literalValue h0 | symbolicElim h0 | symbolicSubtype h0 | ifThenElse h0 | symbolicLeft h0
  | mutBorrow h0 | shrBorrow h0 | mutLoan h0 | resLoan h0 | resBorrow h0 | resLoanLeft h0
  | resBorrowLeft h0 | box h0 | tuple h0 | mutLoanDeadLeft h0 | adt h0
  | cons h0 | consAdt _ h0 | adtStruct _ h0 | adtStructAdt _ h0 | fnPtr h0 | variants h0
  | consVariants h0 | variantsAdt h0 | adtVariants h0 | variantsStruct h0 | variantsCons h0 =>
      simp [Value.toBC] at h0

/-- **A hidden shared loan holding a live reservation** (transparent; generic site). -/
theorem Env.resShrHidG_m394B (hun : u.LandNode_m62D a) {ℓ : LoanId} {a₁ : Option Lifetime}
    {w : Value}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' (.shrLoan false ℓ a₁ w) Rrest π t
      Αn Γw)
    (hh : w.HoldsLiveRes)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t',
      Env.ResIHG_m394B b G D Δ Γ Ω i S P a u Rrest' t') : G := by
  obtain ⟨-, -, -, hsp, hsub, -, htw, htv, hle, hse, hns, -⟩ := id hst
  cases hsp with
  | nil => exact (by simp [Value.LandNode_m62D] at hun : False).elim
  | @shrLoan _ _ _ _ _ R₁ _ hsp' =>
      exact ihR R₁ (by simp) t (R ++ [.loan]) (R' ++ []) w π Αn Γw
        (hst.childF_m394B (sN := w.toBC) rfl (.shrLoanHid .nil) rfl hsp'
          (by simp only [Value.toBC])
          (by simpa only [Value.toBC] using hsub)
          (fun w' s' hr' hw => by
            rw [hr'.nil_inv_m73D]
            exact hw)
          htw htv hle (by simpa only [Value.toBC] using hse) hns) hh

/-- **A conditional holding a live reservation** (round m102D's `Env.resIteB_m102D` at a generic
    site). -/
theorem Env.resIteG_m394B (hs : Env.RealState_m68D D Δ Γ Ω)
    (hr : Env.ResRowsG_m394B b G D Δ Γ Ω i S P a u B) (hun : u.LandNode_m62D a)
    {s : SymbolicId} {bb : Bool} {w : Value} {τ₀ τ : BC.Ty}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' (.ifThenElse s bb w τ₀ τ) Rrest π t
      Αn Γw)
    (hh : w.HoldsLiveRes)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t',
      Env.ResIHG_m394B b G D Δ Γ Ω i S P a u Rrest' t')
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.ResIHG_m394B b G D Δ Γ Ω i S P a u Rrest t') : G := by
  have hh0 : (Value.ifThenElse s bb w τ₀ τ).HoldsLiveRes := hh
  obtain ⟨-, -, -, hsp, hsub, -, htw, htv, hle, hse, hns, -⟩ := id hst
  cases hsp with
  | nil => exact (by simp [Value.LandNode_m62D] at hun : False).elim
  | @ite _ _ _ _ _ _ R₁ π₁ hsp' =>
  cases hsub with
  | refl he => exact (hst.refl_false_m394B he).elim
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
            (hst.childF_m394B (sN := .ifThenElse s w.toBC τ) rfl (.iteT .nil) rfl hsp'
              (by simp only [Value.toBC, ↓reduceIte]) h₀
              (fun w' s'' hr' hw => by
                cases hr' with
                | ite0 hr'' =>
                    rw [hr''.nil_inv_m73D]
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
            (hst.childF_m394B (sN := .ifThenElse s τ w.toBC) rfl (.iteF .nil) rfl hsp'
              (by simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]) h₁
              (fun w' s'' hr' hw => by
                cases hr' with
                | ite1 hr'' =>
                    rw [hr''.nil_inv_m73D]
                    exact .ifThenElse rfl rfl h₀ hw)
              (BC.Ty.WellFormed.ifThenElse_iff.mp htw).2.2
              (BC.Ty.ValidLifetimes_ifThenElse.mp htv).2 hle hse'
              (fun ⟨Γe, τe, hw, hd⟩ => hns ⟨Γe, τe, .ite (by simpa using hw), hd⟩)) hh
  | bot h0 h1 hf hc hwb =>
      subst h0
      exact Env.resBotG_m394B hs hr hst hun hh0 h1 hf hc hwb
  | mutBorrowDeadRight h1 hd hf hpc hc => exact Env.resMutDRG_m394B hs hr hst hun hh0 h1 hd hf hpc hc
  | shrBorrowDeadRight h1 hd hf hc => exact Env.resShrDRG_m394B hs hr hst hun hh0 h1 hd hf hc
  | mutLoanRightForget h0 h1 hsub' hf =>
      subst h0
      exact Env.resRightForgetG_m394B hr hst hh0 ihT h1 hsub' hf
  | mutLoanRight h0 h1 hsub' =>
      subst h0
      exact Env.resPeelMutG_m394B hst hh0 ihT h1 hsub'
  | shrLoanRight h0 h1 hsub' =>
      subst h0
      exact Env.resPeelShrG_m394B hst hh0 ihT h1 hsub'
  | resLoanRight h1 hd hpc hcf hsub' hwp hwc =>
      exact Env.resPeelResLoanG_m394B hst hh0 ihT h1 hd hpc hcf hsub' hwp hwc
  | resBorrowRight h1 hsub' hwf => exact Env.resPeelResBorrowG_m394B hst hh0 ihT h1 hsub' hwf
  | literalValue h0 | symbolicElim h0 | symbolicSubtype h0 | symbolicLeft h0
  | mutBorrow h0 | shrBorrow h0 | mutLoan h0 | shrLoan h0 | resLoan h0 | resBorrow h0
  | resLoanLeft h0 | resBorrowLeft h0 | shrLoanSubsumed h0 | box h0 | tuple h0
  | mutLoanDeadLeft h0 | shrLoanDeadLeft h0 | adt h0
  | cons h0 | consAdt _ h0 | adtStruct _ h0 | adtStructAdt _ h0 | fnPtr h0 | variants h0
  | consVariants h0 | variantsAdt h0 | adtVariants h0 | variantsStruct h0 | variantsCons h0 =>
      simp [Value.toBC, ite_eq_iff] at h0

/-- **Congruence at the reservation itself is impossible** (round m102D's
    `Env.resCongSelfB_m102D` at a generic site). -/
theorem Env.resCongSelfG_m394B
    (hr : Env.ResRowsG_m394B b G D Δ Γ Ω i S P a u B) {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_l : List BC.Ty} {v_c : Value} {vis : Bool}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R'
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) [] π t Αn Γw)
    (hun : u.LandNode_m62D a) {α' β' : Option Lifetime} {τ'_p τ'_c τ'_f : BC.Ty}
    (ht : t = .resLoan α' τ'_p τ'_c β' τ'_f) (hle' : BC.LftLe (Env.hctx Γ Ω) β β') : False := by
  obtain ⟨Α, hwfN⟩ := hr.nodeWf hst.1 hst.2.1
  obtain ⟨-, h2, h3, -⟩ := hwfN
  obtain ⟨-, -, -, hsp, -, -, -, -, hle, -, hns, -⟩ := id hst
  cases hsp
  have hab : BC.LftLe (Env.hctx Γ Ω) (some a) β' := by
    rcases hun with rfl | rfl
    · exact BC.LftLe.trans (BC.LftLe.trans h3 h2) hle'
    · exact BC.LftLe.trans h2 hle'
  subst ht
  exact hns ⟨_, _, .resLoanF (BC.LftVar.monadLift_eq_ofOpt β') .nil,
    BC.LftDead.of_le_kill (BC.LftLe.kill_mono β' (hle.lftLe hab))⟩

/-- **A live reservation in the reservation mode** (round m102D's `Env.resLiveB_m102D` at a
    generic site): Refl impossible; the forgetting rules and Activate at an empty filtered index
    are D-RES; the one-sided target rules peel; RightForget at a live lifetime is the wrap row;
    the congruence (subject inside the content, below the bound) and Activate at a non-empty
    filtered index are the fields `congIn` / `act`. -/
theorem Env.resLiveG_m394B (hs : Env.RealState_m68D D Δ Γ Ω)
    (hr : Env.ResRowsG_m394B b G D Δ Γ Ω i S P a u B) (hun : u.LandNode_m62D a) {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_l : List BC.Ty} {v_c : Value}
    {vis : Bool}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R'
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) Rrest π t Αn Γw)
    (hB : Rrest.length ≤ B)
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.ResIHG_m394B b G D Δ Γ Ω i S P a u Rrest t') : G := by
  have hD : D.WellFormed := hs.1.declsWf
  have hh0 : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).HoldsLiveRes := trivial
  have hsub := hst.2.2.2.2.1
  cases hsub with
  | refl he => exact (hst.refl_false_m394B he).elim
  | @resLoan _ _ _ _ α₁ α' β₁ β' τ_p₁ τ'_p τ_c₁ τ'_c τ_f₁ τ'_f h0 h1 hge hle' hp hc hf hwp =>
      simp only [Value.toBC, BC.Ty.resLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.ofOpt_inj] at h0
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h0
      have hsp := hst.2.2.2.1
      cases hsp with
      | nil => exact (Env.resCongSelfG_m394B hr hst hun h1 hle').elim
      | @resLoan _ _ _ _ _ _ _ _ _ _ _ R₁ π₁ hsp' =>
          exact hr.congIn R R' R₁ π₁ t Αn Γw ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l α' β' τ'_p τ'_c
            τ'_f hst (by simp only [List.length_cons] at hB; omega) hsp' h1 hge hle' hp hc hf hwp
  | @resLoanLeft _ _ _ _ α₁ β₁ τ_p₁ τ_c₁ τ_f₁ e h0 hpc hcf hrel hce hfg hcont hwp =>
      simp only [Value.toBC, BC.Ty.resLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.ofOpt_inj] at h0
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h0
      by_cases hfil : BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn = ∅
      · have hVwf := hst.viewWf_m394B
        simp only [Value.toBC] at hVwf
        obtain ⟨Α, hwfN⟩ := hr.nodeWf hst.1 hst.2.1
        simp only [Value.WellFormed] at hwfN
        obtain ⟨-, -, -, -, -, -, -, -, hvis, -⟩ := hwfN
        obtain ⟨ℓ', α₀', α', τ_p', v_c', vis', β₀', β', τ_f', τs_l', e', heq, hsC, hwm, hcl, hfg',
          hX⟩ := Env.resLeftReady_of_chain_m74D (Δ := Δ) (Γ := Γ) (Ω := Ω) (ℓ := ℓ) (α₀ := α₀)
            (β₀ := β₀) (vis := vis) hD hVwf hvis (.left hrel hce hfg hcont hfil)
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
        obtain ⟨hpath, hread, -, -, -, hreb, -⟩ := hst
        exact hr.dres R R' ℓ α₀ β₀ α β τ_p τ_f e' τs_l v_c vis hpath hread hsC hwm hcl hfg'
          fun σ' hrep => hreb _ σ' hrep hX
      · exact hr.act R R' Rrest π t Αn Γw ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l e hst hrel hce hfg
          hcont hfil
  | bot h0 h1 hf hc hwb =>
      subst h0
      exact Env.resBotG_m394B hs hr hst hun hh0 h1 hf hc hwb
  | mutBorrowDeadRight h1 hd hf hpc hc => exact Env.resMutDRG_m394B hs hr hst hun hh0 h1 hd hf hpc hc
  | shrBorrowDeadRight h1 hd hf hc => exact Env.resShrDRG_m394B hs hr hst hun hh0 h1 hd hf hc
  | mutLoanRightForget h0 h1 hsub' hf =>
      subst h0
      exact Env.resRightForgetG_m394B hr hst hh0 ihT h1 hsub' hf
  | mutLoanRight h0 h1 hsub' =>
      subst h0
      exact Env.resPeelMutG_m394B hst hh0 ihT h1 hsub'
  | shrLoanRight h0 h1 hsub' =>
      subst h0
      exact Env.resPeelShrG_m394B hst hh0 ihT h1 hsub'
  | resLoanRight h1 hd hpc hcf hsub' hwp hwc =>
      exact Env.resPeelResLoanG_m394B hst hh0 ihT h1 hd hpc hcf hsub' hwp hwc
  | resBorrowRight h1 hsub' hwf => exact Env.resPeelResBorrowG_m394B hst hh0 ihT h1 hsub' hwf
  | literalValue h0 | symbolicElim h0 | symbolicSubtype h0 | ifThenElse h0 | symbolicLeft h0
  | mutBorrow h0 | shrBorrow h0 | mutLoan h0 | shrLoan h0 | resBorrow h0
  | resBorrowLeft h0 | shrLoanSubsumed h0 | box h0 | tuple h0 | mutLoanDeadLeft h0
  | shrLoanDeadLeft h0 | adt h0
  | cons h0 | consAdt _ h0 | adtStruct _ h0 | adtStructAdt _ h0 | fnPtr h0 | variants h0
  | consVariants h0 | variantsAdt h0 | adtVariants h0 | variantsStruct h0 | variantsCons h0 =>
      simp [Value.toBC] at h0

end ResNodes

/-! ## The descent of the reservation mode at a generic site -/

/-- **The reservation-mode descent at a generic site** (round m102D's `Env.resDescendB_m102D` at
    `Env.DSite_m379B`, `SpineToA` rests): by strong induction on the rest of the path, then on the
    size of the target, every state of kind `(b, false)` at a node holding a live reservation
    reaches the goal, from the site's inputs `Env.ResRowsG_m394B` (the rests bounded by `B`). -/
theorem Env.resDescendG_m394B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) {S : Env.DSite_m379B D Δ Ω i} {P : PathElems}
    {a : Lifetime} {u : Value} {G : Prop} {B : Nat}
    (hr : Env.ResRowsG_m394B b G D Δ Γ Ω i S P a u B) (hun : u.LandNode_m62D a) :
    ∀ (m : Nat) (Rrest : PathElems), Rrest.length = m → m ≤ B → ∀ (sz : Nat) (t : BC.Ty),
      sizeOf t = sz → Env.ResIHG_m394B b G D Δ Γ Ω i S P a u Rrest t := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro Rrest hm hmB sz
  induction sz using Nat.strong_induction_on with
  | _ sz ihsz =>
  intro t hsz R R' N π Αn Γw hst hh
  have ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t',
      Env.ResIHG_m394B b G D Δ Γ Ω i S P a u Rrest' t' :=
    fun Rrest' hlt t' => ihm Rrest'.length (hm ▸ hlt) Rrest' rfl (by omega) (sizeOf t') t' rfl
  have ihT : ∀ t', sizeOf t' < sizeOf t → Env.ResIHG_m394B b G D Δ Γ Ω i S P a u Rrest t' :=
    fun t' hlt => ihsz (sizeOf t') (hsz ▸ hlt) t' rfl
  cases N with
  | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l =>
      cases res with
      | true => exact Env.resLiveG_m394B hs hr hun hst (hm ▸ hmB) ihT
      | false => exact (by simp [Value.HoldsLiveRes] at hh : False).elim
  | fakeMutLoan a₁ w =>
      exact Env.resFakeG_m394B hs hr hun hst (by simpa [Value.HoldsLiveRes] using hh) ihR ihT
  | shrLoan vis ℓ a₁ w =>
      cases vis with
      | true =>
          exact Env.resShrVisG_m394B hs hr hun hst (by simpa [Value.HoldsLiveRes] using hh) ihR ihT
      | false =>
          exact Env.resShrHidG_m394B hun hst (by simpa [Value.HoldsLiveRes] using hh) ihR
  | ifThenElse s bb w τ₀ τ =>
      exact Env.resIteG_m394B hs hr hun hst (by simpa [Value.HoldsLiveRes] using hh) ihR ihT
  | _ => exact (by simp [Value.HoldsLiveRes] at hh : False).elim

end BorrowCheck.LLBCA

end
