module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidDropA363

@[expose] public section

/-! # V1-R4: the descent over a SUM of sites (round m379B)

Proof-only. Round m73D's descent (`HidingShapesDescent.lean`, `Env.descendCI_m102D`) runs from a
FOLD site (`Env.FoldSite_m73D`: the field `k` of a folded ADT, its declared field type, the fold's
index). Investigator m363I (`reports/bc3-wI-m363.md` cp. 2) observed that the descent is
site-generic: the site enters only through the field value, the declared type, the index and the
rebuild, and its only `¬ InArlArbContent` use is the order of the EC wrap. This file is the port:

* `Env.DSite_m379B`: a descent site of a current-frame named binding — a folded-spine path `Q`
  from the root to the site's value `fld`, the site's target `τk` and index `ΑK`, `fld.toBC` well
  formed. Instances: a fold field (`Env.FoldSite_m73D.toDSite_m379B`, `Q = Q₀ ++ [.field k]`) and
  the content of an activated reserved loan / borrow (`Q = Q₀ ++ [.loan]`, target
  `mut_loan β τ_f` / `&β mut (τ_f | τ_p)`, index the node's own; `HidDropAct379.lean`);
* `Env.DescStateG_m379B`: round m89A's state with the site abstracted and the subject's path below
  the node a `SpineToA_m363I` path (activated nodes on the path allowed: G1);
* `SpineStepA_m379B`, `SpineToA_m363I.classify_m379B`: the first step of such a path — an analysed
  step, a hidden shared loan, a folded ADT, a live reservation, or an ACTIVATED node
  (`Value.IsActNode_m379B`, dispatched to the hook `hact`: G1b);
* `Env.DescHooksG_m379B`: round m102D's hooks with the site abstracted; the EC wrap hook `wrap`
  receives the node's position (`P = Q ++ (R ++ Rrest)`, the spine rest, "not the subject's own
  virtual loan") instead of round m72D's `Env.WrapSiteOpen_m72D` — the site instance decides the
  order (fold site: `WrapSiteOpen` from `¬ InArlArbContent`; activated site: V1's 7-key);
* the node dispatch `Env.descNodeG_m379B` and its rule lemmas, ported from round m73D's verbatim
  (site fields renamed; `Env.descRightForgetG_m379B` passes the position to `wrap`);
* **`Env.descendGI_m379B`**: the descent, by strong induction on the rest of the path and the size
  of the target, from the hooks and the four cases dispatched before the node's rule (`hfold`,
  `hres`, `hact`, which may use the descent's own induction hypothesis). -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## The site -/

/-- Proof-only (round m379B): **a descent site** of the current-frame named binding `i`: the
    site's value `fld` read at the folded-spine path `Q` of the root, the site's target `τk` and
    index `ΑK` (fold field: the declared field type at the fold's index; activated content: the
    node's re-check target at the node's own index), `fld.toBC` well formed. Round m490B: `ΑK` is
    the DERIVATION index (seed, rebuild codomain), `ΑV` the value-index base (the node index of
    `fld` is `alphaAt ΑV fld P`); a fold site has `ΑK = F.ΑD` (`∅` under R10.3), `ΑV = F.ΑK`; an
    activated site has `ΑK = ΑV`. -/
structure Env.DSite_m379B (D : BC.DeclCtx) (Δ : TyVarCtx) (Ω : Env) (i : Nat) where
  x : String
  root : Value
  Q : PathElems
  fld : Value
  τk : BC.Ty
  ΑK : BC.LftSet
  /-- Round m490B: the value-index base (`ΑK` is the derivation index: the seed and the rebuild
      codomain; a fold site's `ΑK` is `∅` when R10.3 holds, its `ΑV` the fold's value index). -/
  ΑV : BC.LftSet
  hcur : i < Ω.curFrame.bindings.length
  hget : Ω.bindings[i]? = some (.named x, root)
  hQ : root.FoldedSpineAlong Q
  hrd : Read root Q fld
  hfwf : fld.toBC.WellFormed D Δ.toBC

/-- Proof-only (round m379B): **an activated node** (an activated reserved loan or borrow). -/
def Value.IsActNode_m379B : Value → Prop
  | .activatedResLoan .. => True
  | .activatedResBorrow .. => True
  | _ => False

/-! ## Spine paths through activated nodes: the first step -/

/-- Proof-only (round m379B): `SpineStep_m73D` with `SpineToA_m363I` children. -/
inductive SpineStepA_m379B : Value → PathElems → List HStep_m61D → Value → Prop
  | nil {u : Value} : SpineStepA_m379B u [] [] u
  | box {w u : Value} {R : PathElems} {π : List HStep_m61D} :
      SpineToA_m363I w R π u → SpineStepA_m379B (.box w) (.deref :: R) (.deref :: π) u
  | mutBorrow {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τp0 τp : BC.Ty} {w u : Value}
      {R : PathElems} {π : List HStep_m61D} :
      SpineToA_m363I w R π u →
      SpineStepA_m379B (.mutBorrow ℓ α₀ α τp0 τp w) (.deref :: R) (.deref :: π) u
  | tuple {ws : List Value} {i : Nat} {w u : Value} {R : PathElems} {π : List HStep_m61D} :
      ws[i]? = some w → SpineToA_m363I w R π u →
      SpineStepA_m379B (.tuple ws) (.field i :: R) (.field 0 [] i :: π) u
  | cons {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
      {ηs : List Lifetime} {φ : Bool} {k : Nat} {w u : Value} {R : PathElems}
      {π : List HStep_m61D} :
      vs[k]? = some w → SpineToA_m363I w R π u →
      SpineStepA_m379B (.adt T n true h τs vs ηs none φ) (.field k :: R) (.field n [] k :: π) u
  /-- Merge m639A: a field of a set of variants (`SpineStep_m73D.variants`). -/
  | variants {T : String} {n : Nat} {τs : List BC.Ty} {vs : List Value}
      {V : List (Option (List BC.Ty))} {k : Nat} {w u : Value} {R : PathElems}
      {π : List HStep_m61D} :
      vs[k]? = some w → SpineToA_m363I w R π u →
      SpineStepA_m379B (.variants T n τs vs V) (.field k :: R) (.field n [] k :: π) u
  | fakeMutLoan {a : Option Lifetime} {w u : Value} {R : PathElems} {π : List HStep_m61D} :
      SpineToA_m363I w R π u → SpineStepA_m379B (.fakeMutLoan a w) (.loan :: R) π u
  | shrLoanVis {ℓ : LoanId} {a : Option Lifetime} {w u : Value} {R : PathElems}
      {π : List HStep_m61D} :
      SpineToA_m363I w R π u → SpineStepA_m379B (.shrLoan true ℓ a w) (.loan :: R) π u
  | ite {s : SymbolicId} {b : Bool} {w : Value} {τ₀ τ : BC.Ty} {u : Value} {R : PathElems}
      {π : List HStep_m61D} :
      SpineToA_m363I w R π u →
      SpineStepA_m379B (.ifThenElse s b w τ₀ τ) (.ifThenElse :: R) (.branch b :: π) u

/-- **Classifying the first step** of a `SpineToA` path (round m73D's `classify_m73D` with one
    more outcome): an analysed step, a hidden shared loan, a folded ADT, a live reservation, or an
    activated node. -/
theorem SpineToA_m363I.classify_m379B {N u : Value} {Rrest : PathElems} {π : List HStep_m61D}
    (h : SpineToA_m363I N Rrest π u) :
    SpineStepA_m379B N Rrest π u ∨
    (∃ (ℓ : LoanId) (α : Option Lifetime) (w : Value) (R₁ : PathElems),
      N = .shrLoan false ℓ α w ∧ Rrest = .loan :: R₁ ∧ SpineToA_m363I w R₁ π u) ∨
    (∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
      (ηs : List Lifetime) (φ : Bool), N = .adt T n false hd τs vs ηs none φ) ∨
    N.IsLiveRes ∨ N.IsActNode_m379B := by
  cases h with
  | nil => exact .inl .nil
  | box h => exact .inl (.box h)
  | mutBorrow h => exact .inl (.mutBorrow h)
  | tuple hget h => exact .inl (.tuple hget h)
  | @adt T n c hd τs vs ηs φ k w u R π hget h =>
      cases c with
      | true => exact .inl (.cons hget h)
      | false => exact .inr (.inr (.inl ⟨T, n, hd, τs, vs, ηs, φ, rfl⟩))
  | variants hget h => exact .inl (.variants hget h)
  | fakeMutLoan h => exact .inl (.fakeMutLoan h)
  | @shrLoan vis ℓ a w u R π h =>
      cases vis with
      | true => exact .inl (.shrLoanVis h)
      | false => exact .inr (.inl ⟨ℓ, a, w, R, rfl, rfl, h⟩)
  | resLoan h => exact .inr (.inr (.inr (.inl trivial)))
  | ite h => exact .inl (.ite h)
  | arl h => exact .inr (.inr (.inr (.inr trivial)))
  | arb h => exact .inr (.inr (.inr (.inr trivial)))

/-- A `SpineToA` node above a landing node is not a `⊥` node. -/
theorem SpineToA_m363I.ne_bot_m379B {N u : Value} {Rrest : PathElems} {π : List HStep_m61D}
    {a : Lifetime} (h : SpineToA_m363I N Rrest π u) (hun : u.LandNode_m62D a) :
    ∀ (o : Option Value) (A : BC.Ty), N ≠ .bot o A := by
  intro o A he
  subst he
  cases h with
  | nil => exact hun.elim

/-- A `SpineToA` path is a read. -/
theorem SpineToA_m363I.read_m379B {v u : Value} {R : PathElems} {π : List HStep_m61D}
    (h : SpineToA_m363I v R π u) : Read v R u := by
  induction h with
  | nil => exact .base rfl rfl
  | box _ ih => exact Read.cons_iff.mpr ⟨_, rfl, ih⟩
  | mutBorrow _ ih => exact Read.cons_iff.mpr ⟨_, rfl, ih⟩
  | tuple hget _ ih => exact Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hget], ih⟩
  | adt hget _ ih => exact Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hget], ih⟩
  | variants hget _ ih => exact Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hget], ih⟩
  | fakeMutLoan _ ih => exact Read.cons_iff.mpr ⟨_, rfl, ih⟩
  | shrLoan _ ih => exact Read.cons_iff.mpr ⟨_, rfl, ih⟩
  | resLoan _ ih => exact Read.cons_iff.mpr ⟨_, rfl, ih⟩
  | ite _ ih => exact Read.cons_iff.mpr ⟨_, rfl, ih⟩
  | arl _ ih => exact Read.cons_iff.mpr ⟨_, rfl, ih⟩
  | arb _ ih => exact Read.cons_iff.mpr ⟨_, rfl, ih⟩

/-! ## The state, its induction hypothesis and its hooks -/

/-- Proof-only (round m379B): **the state of the descent of kind `(b, c)` at a site** (round
    m89A's `Env.DescStateC_m89A` with the fold site abstracted and a `SpineToA` rest). -/
def Env.DescStateG_m379B (b c : Bool) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (i : Nat) (S : Env.DSite_m379B D Δ Ω i) (P : PathElems) (a : Lifetime) (u : Value)
    (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems) (π : List HStep_m61D)
    (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx) : Prop :=
  S.fld.SLPathB_m82A b R R' ∧ Read S.fld R N ∧ P = S.Q ++ (R ++ Rrest) ∧
  SpineToA_m363I N Rrest π u ∧
  BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn N.toBC t ∧
  (∀ w σ', BC.Ty.LoanReplaceB_m82A b S.fld.toBC R' N.toBC w σ' →
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w t →
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) S.ΑK σ' S.τk) ∧
  t.WellFormed D Δ.toBC ∧ t.ValidLifetimes (Env.hctx Γ Ω) ∧
  BC.Ctx.Le (Env.hctx Γ Ω) Γw ∧ Sees_m61D D Γw N.toBC π (some a) ∧
  ¬ Sees_m61D D Γw t π (some a) ∧ Env.NoBotC_m89A c D N t Rrest

/-- Proof-only (round m379B): the descent's induction hypothesis at a site. -/
def Env.DescIHG_m379B (b c : Bool) (G : Prop) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω : Env) (i : Nat) (S : Env.DSite_m379B D Δ Ω i) (P : PathElems) (a : Lifetime) (u : Value)
    (Rrest : PathElems) (t : BC.Ty) : Prop :=
  ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (π : List HStep_m61D) (Αn : BC.LftSet)
    (Γw : BC.LftCtx), Env.DescStateG_m379B b c D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw → G

/-- Proof-only (round m379B): **the DEAD-RIGHT-F hook at a site** (round m89A's
    `Env.DRHook_m89A` with the site abstracted). -/
def Env.DRHookG_m379B (b : Bool) (G : Prop) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω : Env) (i : Nat) (S : Env.DSite_m379B D Δ Ω i) : Prop :=
  ∀ (R : PathElems) (R' : BC.PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value) (β : Option Lifetime) (τ'_p τ'_c : BC.Ty) (Αn : BC.LftSet),
    S.fld.SLPathB_m82A b R R' → Read S.fld R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    BC.LftDead (Env.hctx Γ Ω) β →
    (BC.Ty.mutBorrow β τ'_p τ'_c).WellFormed D Δ.toBC →
    BC.Ty.ValidLifetimes (Env.hctx Γ Ω) (.mutBorrow β τ'_p τ'_c) →
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false (.mutBorrow α τ_p w.toBC) →
    BC.Compat D (.mutBorrow α τ_p w.toBC) (.mutBorrow β τ'_p τ'_c) →
    (∀ σ', BC.Ty.LoanReplaceB_m82A b S.fld.toBC R' (.mutBorrow α τ_p w.toBC)
      (.mutBorrow β τ'_p τ'_c) σ' → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) S.ΑK σ' S.τk) → G

/-- Proof-only (round m379B): **the hooks of the descent at a site** (round m102D's
    `Env.DescHooks_m102D` with the site abstracted). `wrap` receives the node's position — the
    subject's path `P = Q ++ (R ++ Rrest)`, the spine rest below the node, and that the node is
    no wrapper when it is the subject itself — in place of round m72D's `Env.WrapSiteOpen_m72D`:
    the site instance decides the order. -/
structure Env.DescHooksG_m379B (b c : Bool) (G : Prop) (D : BC.DeclCtx) (Δ : TyVarCtx)
    (Γ : BC.LftCtx) (Ω : Env) (i : Nat) (S : Env.DSite_m379B D Δ Ω i) (P : PathElems)
    (a : Lifetime) (u : Value) : Prop where
  dr : Env.DRHookG_m379B b G D Δ Γ Ω i S
  wrap : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (ρ : Lifetime) (τ' : BC.Ty) (Αn : BC.LftSet),
    S.fld.SLPathB_m82A b R R' → Read S.fld R N → (∀ (o : Option Value) (A : BC.Ty), N ≠ .bot o A) →
    P = S.Q ++ (R ++ Rrest) → SpineToA_m363I N Rrest π u → (Rrest = [] → ¬ N.IsWrap_m72D) →
    BC.LftLive (Env.hctx Γ Ω) ρ →
    BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ)) Αn N.toBC τ' →
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn true N.toBC →
    (∀ w' σ', BC.Ty.LoanReplaceB_m82A b S.fld.toBC R' N.toBC w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w' (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ') →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) S.ΑK σ' S.τk) → G
  vmlSelf : ∀ (R : PathElems) (R' : BC.PathElems) (π : List HStep_m61D) (Αn : BC.LftSet)
    (Γw : BC.LftCtx) (ρ : Lifetime) (τ' : BC.Ty),
    Env.DescStateG_m379B b c D Δ Γ Ω i S P a u R R' u [] π (.mutLoan (some ρ) τ') Αn Γw →
    (∃ (α₀ α : Lifetime) (v : Value) (τ_f : BC.Ty) (τs : List BC.Ty),
      u = .virtualMutLoan α₀ α v τ_f τs) →
    BC.LftLive (Env.hctx Γ Ω) ρ →
    BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ)) Αn u.toBC τ' →
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn true u.toBC → G
  drOther : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescStateG_m379B b c D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw →
    (∃ (s : SymbolicId) (b : Bool) (w : Value) (τ₀ τ : BC.Ty), N = .ifThenElse s b w τ₀ τ) →
    ¬ N.HoldsLiveRes → BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC →
    BC.Compat D N.toBC t →
    ((∃ (β : Option Lifetime) (τ_p τ_c : BC.Ty), t = .mutBorrow β τ_p τ_c ∧
        BC.LftDead (Env.hctx Γ Ω) β) ∨
      ∃ (β : Option Lifetime) (τ : BC.Ty), t = .shrBorrow β τ ∧ BC.LftDead (Env.hctx Γ Ω) β) → G
  bot : c = false → ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (τ_b : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescStateG_m379B b c D Δ Γ Ω i S P a u R R' N Rrest π (.bot τ_b) Αn Γw →
    ¬ N.HoldsLiveRes → BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC →
    BC.Compat D τ_b N.toBC → τ_b.WellFormed D Δ.toBC → G

/-! ## Moving the state; the node dispatch (ported from `HidingShapesDescent.lean`) -/

/-- **The state moves to a child** `N'` of `N` (path element `e`, BC path `S'` of `N`'s view): the
    child's relation `toBC N' ≤ tc` at `Αc`, a re-check of `N`'s view against `t` for any
    replacement of the child typed at `tc` (`hstep`), the child target's well-formedness and
    validity, the new walk context with the two reflection facts, and the `⊥` step. -/
theorem Env.DescStateG_m379B.child {b c : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {S : Env.DSite_m379B D Δ Ω i} {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems}
    {R' : BC.PathElems} {N : Value} {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty}
    {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b c D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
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
    (hns : ¬ Sees_m61D D Γw' tc π' (some a))
    (hb : ∀ (A : BC.Ty) (S : PathElems), Value.StructAtD D true N' tc S (.bot A) →
      Value.StructAtD D true N t (e :: S) (.bot A)) :
    Env.DescStateG_m379B b c D Δ Γ Ω i S P a u (R ++ [e]) (R' ++ S') N' Rrest' π' tc Αc Γw' := by
  obtain ⟨hpath, hread, hP, -, -, hreb, -, -, -, -, -, hnb⟩ := hst
  subst hN
  subst hRr
  refine ⟨hpath.append_m73D hread hpe, hread.append (Read.cons_iff.mpr ⟨N', hc, .base rfl rfl⟩),
    by rw [hP]; simp, hsp', hsub', reb_childB_m82A (hpath.read_toBC hread)
      (hpe.read_toBC (Read.cons_iff.mpr ⟨N', hc, .base rfl rfl⟩)) hreb hstep, htw, htv,
    hle, hse, hns, ?_⟩
  cases c with
  | true =>
      simp only [Env.NoBotC_m89A] at hnb ⊢
      exact fun A S h hpre => hnb A (e :: S) (hb A S h) ((List.prefix_cons_inj e).mpr hpre)
  | false => trivial

/-- **The state peels the target** at the same node: a new target `t'` (index `Αn'`, walk context
    `Γw'`) such that every subtype of `t'` at `Αn'` is a subtype of `t` at `Αn` (`hw`), with the
    reflection facts and the `⊥` step. -/
theorem Env.DescStateG_m379B.peel {b c : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {S : Env.DSite_m379B D Δ Ω i} {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems}
    {R' : BC.PathElems} {N : Value} {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty}
    {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b c D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    {t' : BC.Ty} {Αn' : BC.LftSet} {Γw' : BC.LftCtx}
    (hsub' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn' N.toBC t')
    (hw : ∀ w, BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn' w t' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w t)
    (htw : t'.WellFormed D Δ.toBC) (htv : t'.ValidLifetimes (Env.hctx Γ Ω))
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) Γw') (hse : Sees_m61D D Γw' N.toBC π (some a))
    (hns : ¬ Sees_m61D D Γw' t' π (some a))
    (hb : c = true → ∀ (A : BC.Ty) (S : PathElems), Value.StructAtD D true N t' S (.bot A) → S <+: Rrest →
      Value.StructAtD D true N t S (.bot A)) :
    Env.DescStateG_m379B b c D Δ Γ Ω i S P a u R R' N Rrest π t' Αn' Γw' := by
  obtain ⟨hpath, hread, hP, hsp, -, hreb, -, -, -, -, -, hnb⟩ := hst
  refine ⟨hpath, hread, hP, hsp, hsub', fun w σ' hr h => hreb w σ' hr (hw w h), htw, htv, hle,
    hse, hns, ?_⟩
  cases c with
  | true =>
      simp only [Env.NoBotC_m89A] at hnb ⊢
      exact fun A S h hpre => hnb A S (hb rfl A S h hpre) hpre
  | false => trivial

/-- **Subtype-Refl at a descent node is impossible**: the target would reflect the subject. -/
theorem Env.descReflG_m379B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    (he : N.toBC = t) : False := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hse, hns, -⟩ := hst
  exact hns (he ▸ hse)

/-- **Subtype-Bot at a descent node**: impossible when the `⊥` closure is carried (`c = true`:
    the subject would be below `⊥`); otherwise the field `bot` (round m89A: for the promise
    descent, the `⊥` row). -/
theorem Env.descBotG_m379B {b : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {S : Env.DSite_m379B D Δ Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    (hopen : Env.DescHooksG_m379B b false G D Δ Γ Ω i S P a u) (hnr : ¬ N.HoldsLiveRes)
    {τ_b : BC.Ty} (ht : t = .bot τ_b)
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC)
    (hc : BC.Compat D τ_b N.toBC) (hwb : τ_b.WellFormed D Δ.toBC) : G := by
  subst ht
  exact hopen.bot rfl _ _ _ _ _ _ _ _ hst hnr hf hc hwb

/-- **A source outside the analysed heads is impossible** at an analysed step. -/
theorem Env.descNoHeadG_m379B {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    (hstep : SpineStepA_m379B N Rrest π u) (hnr : ¬ N.HoldsLiveRes)
    (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    {τ : BC.Ty} (hN : N.toBC = τ) (hτ : ¬ τ.DescHead_m73D)
    (hτ' : ∀ b X, τ ≠ .mutLoan (BC.LftVar.ofOpt b) X) : False := by
  obtain ⟨-, -, -, -, -, -, -, -, hle, -, hns, -⟩ := hst
  cases hstep with
  | nil => exact descEndNe_m73D hle hns (hend (fun h => hnr h.holds)) hN hτ'
  | ite =>
      rw [← hN] at hτ
      simp only [Value.toBC] at hτ
      split at hτ
      · exact hτ trivial
      · exact hτ trivial
  | _ =>
      rw [← hN] at hτ
      simp [Value.toBC, BC.Ty.DescHead_m73D] at hτ

/-- **MutableLoan-Right (and RightForget at `∅`)**: peel the target's loan layer; the walk
    context passes the layer (`kill α`), the subtyping context does not change. -/
theorem Env.descPeelMutG_m379B {b : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.DescIHG_m379B b false G D Δ Γ Ω i S P a u Rrest t')
    {α : Option Lifetime} {τ' : BC.Ty} (ht : t = .mutLoan α τ')
    (hsub' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn N.toBC τ') : G := by
  subst ht
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns, -⟩ := id hst
  exact ihT τ' (by simp only [BC.Ty.mutLoan.sizeOf_spec]; omega) R R' N π Αn (Γw.killOpt α)
    (hst.peel hsub' (fun w hw => .mutLoanRight rfl rfl hw) (BC.Ty.WellFormed.mutLoan_iff.mp htw).1
      (BC.Ty.ValidLifetimes_mutLoan.mp htv).2 (hle.trans (BC.Ctx.Le.kill_self Γw α))
      (hse.mono (BC.Ctx.Le.kill_self Γw α))
      (fun ⟨Γe, τe, hw, hd⟩ => hns ⟨Γe, τe, .mutLoanL (BC.LftVar.monadLift_eq_ofOpt α) hw, hd⟩)
      (fun _ _ _ h _ => .tyMutLoan rfl h))

/-- **SharedLoan-Right**: peel the target's shared-loan layer (index grown by its lifetime). -/
theorem Env.descPeelShrG_m379B {b : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.DescIHG_m379B b false G D Δ Γ Ω i S P a u Rrest t')
    {α : Option Lifetime} {τ' : BC.Ty} (ht : t = .shrLoan α τ')
    (hsub' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (insert α Αn) N.toBC τ') :
    G := by
  subst ht
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns, -⟩ := id hst
  exact ihT τ' (by simp only [BC.Ty.shrLoan.sizeOf_spec]; omega) R R' N π (insert α Αn) Γw
    (hst.peel hsub' (fun w hw => .shrLoanRight rfl rfl hw) (BC.Ty.WellFormed.shrLoan_iff.mp htw).1
      (BC.Ty.ValidLifetimes_shrLoan.mp htv).2 hle hse
      (fun ⟨Γe, τe, hw, hd⟩ => hns ⟨Γe, τe, .shrLoanL hw, hd⟩)
      (fun _ _ _ h _ => .tyShrLoan rfl h))

/-- **ReservedBorrow-Right**: the target `&α res τ_p β τ_f` is read as `&β mut (τ_f | τ_p)`. -/
theorem Env.descPeelResBorrowG_m379B {b : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.DescIHG_m379B b false G D Δ Γ Ω i S P a u Rrest t')
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} (ht : t = .resBorrow α τ_p β τ_f)
    (hsub' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn N.toBC (.mutBorrow β τ_f τ_p))
    (hwf : τ_f.WellFormed D Δ.toBC) : G := by
  subst ht
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns, -⟩ := id hst
  obtain ⟨hpf, hwp, hwf', -, hβc⟩ := BC.Ty.WellFormed.resBorrow_iff.mp htw
  obtain ⟨-, hβv, hpv, hfv⟩ := BC.Ty.ValidLifetimes_resBorrow.mp htv
  have hα := sizeOf_opt_pos_m73D (α >>= fun x => pure (BC.LftVar.free x))
  refine ihT _ (by simp only [BC.Ty.mutBorrow.sizeOf_spec, BC.Ty.resBorrow.sizeOf_spec]; omega)
    R R' N π Αn Γw (hst.peel hsub' (fun w hw => .resBorrowRight rfl hw hwf)
      (BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨BC.Compat.symm hpf, hwf', hwp, hβc⟩)
      (BC.Ty.ValidLifetimes_mutBorrow.mpr ⟨hβv, hfv, hpv⟩) hle hse (fun hs' => ?_)
      (fun _ A S h _ => ?_))
  · obtain ⟨Γe, τe, hw, hd⟩ := hs'
    cases hw with
    | nil => exact hns ⟨_, _, .nil, hd⟩
    | mutBorrow hk => exact hns ⟨Γe, τe, .resBorrow hk, hd⟩
  · rcases Value.StructAtD.resBorrow_of_mutBorrow h rfl with h' | ⟨hu, -⟩
    · exact h'
    · cases hu


/-- **ReservedLoan-Right** (focused: a reserved-loan target of dead reservation lifetime, read
    as `mut_loan β τ_f`): a peel, at a node holding no live reservation. -/
theorem Env.descPeelResLoanG_m379B {b : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.DescIHG_m379B b false G D Δ Γ Ω i S P a u Rrest t')
    {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty} (ht : t = .resLoan α τ_p τ_c β τ_f)
    (hd : BC.LftDead (Env.hctx Γ Ω) α) (hpc : BC.Compat D τ_p τ_c) (hcf : BC.Compat D τ_c τ_f)
    (hsub' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn N.toBC (.mutLoan β τ_f))
    (hwp : τ_p.WellFormed D Δ.toBC) (hwc : τ_c.WellFormed D Δ.toBC) :
    G := by
  subst ht
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns, -⟩ := id hst
  obtain ⟨-, -, -, -, hwf', -, hβc⟩ := BC.Ty.WellFormed.resLoan_iff.mp htw
  obtain ⟨-, hβv, -, -, hfv⟩ := BC.Ty.ValidLifetimes_resLoan.mp htv
  have hα := sizeOf_opt_pos_m73D (α >>= fun x => pure (BC.LftVar.free x))
  refine ihT _ (by simp only [BC.Ty.mutLoan.sizeOf_spec, BC.Ty.resLoan.sizeOf_spec]; omega)
    R R' N π Αn Γw (hst.peel hsub' (fun w hw => .resLoanRight rfl hd hpc hcf hw hwp hwc)
      (BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hwf', hβc⟩)
      (BC.Ty.ValidLifetimes_mutLoan.mpr ⟨hβv, hfv⟩) hle hse (fun hs' => ?_)
      (fun hc => absurd hc (by decide)))
  obtain ⟨Γe, τe, hw, hd'⟩ := hs'
  cases hw with
  | nil => exact hns ⟨_, _, .nil, hd'⟩
  | mutLoanL he hk => exact hns ⟨Γe, τe, .resLoanF he hk, hd'⟩

/-- **RightForget**: at `∅` a peel (the relation `toBC N ≤ τ'` is in `kill ∅ = Γ^Ω`, re-checked by
    MutableLoan-Right); at a live `ρ` the hook `wrap` (the EC wrap of `N`; the site decides the order)
    (strictly above the subject; at the subject itself unless it is a virtual loan: open case
    `vmlSelf`). -/
theorem Env.descRightForgetG_m379B {b : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.DescIHG_m379B b false G D Δ Γ Ω i S P a u Rrest t')
    (hopen : Env.DescHooksG_m379B b false G D Δ Γ Ω i S P a u) (hun : u.LandNode_m62D a)
    {α : Option Lifetime} {τ' : BC.Ty} (ht : t = .mutLoan α τ')
    (hkill : BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt α) Αn N.toBC τ')
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn true N.toBC) : G := by
  cases α with
  | none => exact Env.descPeelMutG_m379B hst ihT ht hkill
  | some ρ =>
      subst ht
      obtain ⟨hpath, hread, hP, hsp, -, hreb, -, htv, -, -, -, -⟩ := id hst
      have hρ : BC.LftLive (Env.hctx Γ Ω) ρ := by
        have hv := (BC.Ty.ValidLifetimes_mutLoan.mp htv).1
        rw [BC.LftVar.monadLift_eq_ofOpt, BC.LftValidV_ofOpt] at hv
        rcases hv with hv | hv
        · cases hv
        · exact hv
      have hreb' : ∀ w' σ', BC.Ty.LoanReplaceB_m82A b S.fld.toBC R' N.toBC w' σ' →
          BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w' (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ') →
          BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (S.ΑK) σ' S.τk := by
        intro w' σ' hr hw
        refine hreb w' σ' hr ?_
        rw [BC.LftVar.monadLift_eq_ofOpt]
        exact hw
      by_cases hRr : Rrest = []
      · subst hRr
        obtain ⟨rfl, rfl⟩ : N = u ∧ π = [] := by
          cases hsp
          exact ⟨rfl, rfl⟩
        by_cases hv : ∃ (α₀ α : Lifetime) (v : Value) (τ_f : BC.Ty) (τs : List BC.Ty),
            N = .virtualMutLoan α₀ α v τ_f τs
        · exact hopen.vmlSelf R R' [] Αn Γw ρ τ' hst hv hρ hkill hf
        · exact hopen.wrap R R' N [] [] ρ τ' Αn hpath hread (SpineToA_m363I.ne_bot_m379B .nil hun)
            hP .nil (fun _ hw => hv (Value.isWrap_landNode_m73D hun hw)) hρ hkill hf hreb'
      · exact hopen.wrap R R' N Rrest π ρ τ' Αn hpath hread (SpineToA_m363I.ne_bot_m379B hsp hun)
          hP hsp (fun h => absurd h hRr) hρ hkill hf hreb'

/-- **A fake mutable loan of dead lifetime** (Subtype-MutableLoan-Dead-Left, or Dead-Right at a
    fake loan, whose forgettability makes the loan dead): the state moves to the loan's content
    with the same target; the walk context is unchanged (killing a dead lifetime). -/
theorem Env.descFakeDeadG_m379B {b : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHG_m379B b false G D Δ Γ Ω i S P a u Rrest' t')
    {a₁ : Option Lifetime} {w : Value} {Rrest' : PathElems} (hN : N = .fakeMutLoan a₁ w)
    (hRr : Rrest = .loan :: Rrest') (hsp' : SpineToA_m363I w Rrest' π u)
    (had : BC.LftDead (Env.hctx Γ Ω) a₁)
    (hsubc : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w.toBC t) : G := by
  subst hN
  subst hRr
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns, -⟩ := id hst
  have hse' : Sees_m61D D Γw w.toBC π (some a) := by
    have hse₀ : Sees_m61D D Γw (.mutLoan a₁ w.toBC) π (some a) := by
      simpa only [Value.toBC] using hse
    obtain ⟨Γe, τe, hw, hd⟩ := hse₀
    cases hw with
    | nil => exact absurd ⟨_, _, .nil, hd⟩ hns
    | mutLoanL he hk =>
        cases ofOpt_eq_m61D he
        rw [BC.LftCtx.kill_eq_of_dead (hle.lftDead had)] at hk
        exact ⟨Γe, τe, hk, hd⟩
  exact ihR Rrest' (by simp) t (R ++ [.loan]) (R' ++ [.loan]) w π Αn Γw
    (hst.child (sN := .mutLoan a₁ w.toBC) rfl (.fakeMutLoan .nil) rfl hsp'
      (by simp only [Value.toBC]) hsubc
      (fun w' s' hr hw => by
        cases hr with
        | mutLoan hr' =>
            rw [hr'.nil_inv_m73D]
            exact .mutLoanDeadLeft rfl rfl had hw)
      htw htv hle hse' hns (fun _ _ h => .vLoan rfl (fun h' => by cases h') id h))

/-- **A visible shared loan passed one-sidedly** (Subtype-SharedLoan-Dead-Left or
    -Subsumed: `hre` re-checks the loan from its content at the same target and index): the state
    moves to the content; shared-loan layers do not touch the walk context. -/
theorem Env.descShrDownG_m379B {b : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHG_m379B b false G D Δ Γ Ω i S P a u Rrest' t')
    {ℓ : LoanId} {a₁ : Option Lifetime} {w : Value} {Rrest' : PathElems}
    (hN : N = .shrLoan true ℓ a₁ w) (hRr : Rrest = .loan :: Rrest')
    (hsp' : SpineToA_m363I w Rrest' π u)
    (hsubc : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w.toBC t)
    (hre : ∀ w', BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w' t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (.shrLoan a₁ w') t) :
    G := by
  subst hN
  subst hRr
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns, -⟩ := id hst
  have hse' : Sees_m61D D Γw w.toBC π (some a) := by
    have hse₀ : Sees_m61D D Γw (.shrLoan a₁ w.toBC) π (some a) := by
      simpa only [Value.toBC] using hse
    obtain ⟨Γe, τe, hw, hd⟩ := hse₀
    cases hw with
    | nil => exact absurd ⟨_, _, .nil, hd⟩ hns
    | shrLoanL hk => exact ⟨Γe, τe, hk, hd⟩
  exact ihR Rrest' (by simp) t (R ++ [.loan]) (R' ++ [.loan]) w π Αn Γw
    (hst.child (sN := .shrLoan a₁ w.toBC) rfl (.shrLoanVis .nil) rfl hsp'
      (by simp only [Value.toBC]) hsubc
      (fun w' s' hr hw => by
        cases hr with
        | shrLoan hr' =>
            rw [hr'.nil_inv_m73D]
            exact hre w' hw)
      htw htv hle hse' hns (fun _ _ h => .vLoan rfl (fun h' => by cases h') id h))

/-- **Subtype-MutableBorrow-Dead-Right at a descent node**: at a mutable borrow, DEAD-RIGHT-F
    (the hook `dr`); at a fake loan, its forgettability makes the loan dead and the relation
    moves to the content (Dead-Left above, Dead-Right below); at the landing node the
    forgettability would kill the subject's lifetime; boxes, tuples and constructed ADTs have the
    wrong shape; at a visible shared loan, its forgettability makes it dead or subsumed and the
    relation moves to the content (the content's forgettability retargeted to the index,
    `Forgettable.retargetOr`); conditionals are the open case `drOther`. -/
theorem Env.descDeadRightG_m379B {b : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    (hs : Env.RealState_m68D D Δ Γ Ω) (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHG_m379B b false G D Δ Γ Ω i S P a u Rrest' t')
    (hopen : Env.DescHooksG_m379B b false G D Δ Γ Ω i S P a u)
    (hstep : SpineStepA_m379B N Rrest π u) (hnr : ¬ N.HoldsLiveRes) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    {β : Option Lifetime} {τ_p τ_c : BC.Ty} (ht : t = .mutBorrow β τ_p τ_c)
    (hd : BC.LftDead (Env.hctx Γ Ω) β)
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC)
    (hpc : BC.Compat D τ_p τ_c) (hc : BC.Compat D N.toBC (.mutBorrow β τ_p τ_c)) :
    G := by
  subst ht
  obtain ⟨hpath, hread, -, -, -, hreb, htw, htv, hle, -, hns, -⟩ := id hst
  have hD : D.WellFormed := hs.1.declsWf
  have hNwf : N.toBC.WellFormed D Δ.toBC :=
    (hpath.read_toBC hread).wellFormed (S.hfwf)
  cases hstep with
  | nil =>
      rcases hend (fun h => hnr h.holds) with hdead | ⟨b, X, hu, hab⟩
      · exact (hns ⟨Γw, _, .nil, hle.lftDead hdead⟩).elim
      · rw [hu] at hf hNwf
        have hh := hf.forgetHead hD hNwf
        simp only [BC.ForgetHead, BC.LftVar.toFree?_ofOpt] at hh
        obtain ⟨hdb | hdb, -⟩ := hh
        · cases hdb
        · exact (hns ⟨Γw, _, .nil, hle.lftDead (BC.LftDead.leDead hdb hab)⟩).elim
  | mutBorrow hsp' =>
      simp only [Value.toBC] at hf hc hreb
      exact hopen.dr R R' _ _ _ _ _ _ _ _ _ Αn hpath hread hd htw htv hf hc
        (fun σ' hr => hreb _ σ' hr (.refl rfl))
  | fakeMutLoan hsp' =>
      simp only [Value.toBC] at hc
      have hh := hf.forgetHead hD hNwf
      simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hh
      obtain ⟨hda | hda, hfw, -⟩ := hh
      · cases hda
      · exact Env.descFakeDeadG_m379B hst ihR rfl rfl hsp' hda
          (.mutBorrowDeadRight rfl hd hfw hpc (BC.Compat.mutLoan_left hc))
  | @shrLoanVis ℓ a₁ w _ R₁ _ hsp' =>
      simp only [Value.toBC] at hc
      have hh := hf.forgetHead hD hNwf
      simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hh
      obtain ⟨hside, hfw, -⟩ := hh
      have hside' : BC.LftDead (Env.hctx Γ Ω) a₁ ∨ ∃ γ ∈ Αn, BC.LftLe (Env.hctx Γ Ω) a₁ γ := by
        rcases hside with h | h | h
        · cases h
        · exact .inl h
        · exact .inr h
      have hfw' := hfw.retargetOr
        (.inr (BC.LftSet.retarget_insert_side hside' (Finset.Subset.refl _)))
      exact Env.descShrDownG_m379B hst ihR rfl rfl hsp'
        (.mutBorrowDeadRight rfl hd hfw' hpc (compat_shrLoan_left_m73D hc))
        (fun w' hw => by
          rcases hside' with hdd | ⟨γ, hγ, hle'⟩
          · exact .shrLoanDeadLeft rfl rfl hdd hw
          · exact .shrLoanSubsumed rfl rfl hγ hle' hw)
  | ite hsp' =>
      exact hopen.drOther _ _ _ _ _ _ _ _ hst ⟨_, _, _, _, _, rfl⟩ hnr hf hc
        (.inl ⟨β, τ_p, τ_c, rfl, hd⟩)
  | box _ | tuple _ _ | cons _ _ | variants _ _ =>
      have hsh := hc.toShape
      simp [Value.toBC, BC.Ty.shape] at hsh

/-- **Subtype-SharedBorrow-Dead-Right at a descent node**: as `Env.descDeadRightG_m379B`; no
    mutable borrow has a shared-borrow shape. -/
theorem Env.descShrDeadRightG_m379B {b : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    (hs : Env.RealState_m68D D Δ Γ Ω) (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHG_m379B b false G D Δ Γ Ω i S P a u Rrest' t')
    (hopen : Env.DescHooksG_m379B b false G D Δ Γ Ω i S P a u)
    (hstep : SpineStepA_m379B N Rrest π u) (hnr : ¬ N.HoldsLiveRes) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    {β : Option Lifetime} {τ : BC.Ty} (ht : t = .shrBorrow β τ)
    (hd : BC.LftDead (Env.hctx Γ Ω) β)
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC)
    (hc : BC.Compat D N.toBC (.shrBorrow β τ)) : G := by
  subst ht
  obtain ⟨hpath, hread, -, -, -, -, -, -, hle, -, hns, -⟩ := id hst
  have hD : D.WellFormed := hs.1.declsWf
  have hNwf : N.toBC.WellFormed D Δ.toBC :=
    (hpath.read_toBC hread).wellFormed (S.hfwf)
  cases hstep with
  | nil =>
      rcases hend (fun h => hnr h.holds) with hdead | ⟨b, X, hu, hab⟩
      · exact (hns ⟨Γw, _, .nil, hle.lftDead hdead⟩).elim
      · rw [hu] at hf hNwf
        have hh := hf.forgetHead hD hNwf
        simp only [BC.ForgetHead, BC.LftVar.toFree?_ofOpt] at hh
        obtain ⟨hdb | hdb, -⟩ := hh
        · cases hdb
        · exact (hns ⟨Γw, _, .nil, hle.lftDead (BC.LftDead.leDead hdb hab)⟩).elim
  | fakeMutLoan hsp' =>
      simp only [Value.toBC] at hc
      have hh := hf.forgetHead hD hNwf
      simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hh
      obtain ⟨hda | hda, hfw, -⟩ := hh
      · cases hda
      · exact Env.descFakeDeadG_m379B hst ihR rfl rfl hsp' hda
          (.shrBorrowDeadRight rfl hd hfw (BC.Compat.mutLoan_left hc))
  | @shrLoanVis ℓ a₁ w _ R₁ _ hsp' =>
      simp only [Value.toBC] at hc
      have hh := hf.forgetHead hD hNwf
      simp only [Value.toBC, BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hh
      obtain ⟨hside, hfw, -⟩ := hh
      have hside' : BC.LftDead (Env.hctx Γ Ω) a₁ ∨ ∃ γ ∈ Αn, BC.LftLe (Env.hctx Γ Ω) a₁ γ := by
        rcases hside with h | h | h
        · cases h
        · exact .inl h
        · exact .inr h
      have hfw' := hfw.retargetOr
        (.inr (BC.LftSet.retarget_insert_side hside' (Finset.Subset.refl _)))
      exact Env.descShrDownG_m379B hst ihR rfl rfl hsp'
        (.shrBorrowDeadRight rfl hd hfw' (compat_shrLoan_left_m73D hc))
        (fun w' hw => by
          rcases hside' with hdd | ⟨γ, hγ, hle'⟩
          · exact .shrLoanDeadLeft rfl rfl hdd hw
          · exact .shrLoanSubsumed rfl rfl hγ hle' hw)
  | ite hsp' =>
      exact hopen.drOther _ _ _ _ _ _ _ _ hst ⟨_, _, _, _, _, rfl⟩ hnr hf hc
        (.inr ⟨β, τ, rfl, hd⟩)
  | box _ | mutBorrow _ | tuple _ _ | cons _ _ | variants _ _ =>
      have hsh := hc.toShape
      simp [Value.toBC, BC.Ty.shape] at hsh

/-- **Subtype-Box.** -/
theorem Env.descBoxG_m379B {b : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHG_m379B b false G D Δ Γ Ω i S P a u Rrest' t')
    (hstep : SpineStepA_m379B N Rrest π u) (hnr : ¬ N.HoldsLiveRes) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    {τ τ' : BC.Ty} (hN : N.toBC = .box τ) (ht : t = .box τ')
    (hsub' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn τ τ') : G := by
  subst ht
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns, -⟩ := id hst
  cases hstep with
  | nil =>
      exact (descEndNe_m73D hle hns (hend (fun h => hnr h.holds)) hN (fun b X h => by cases h)).elim
  | @box w _ R₁ π₁ hsp' =>
      simp only [Value.toBC, BC.Ty.box.injEq] at hN
      subst hN
      have hse' : Sees_m61D D Γw w.toBC π₁ (some a) := by
        have hse₀ : Sees_m61D D Γw (.box w.toBC) (.deref :: π₁) (some a) := by
          simpa only [Value.toBC] using hse
        obtain ⟨Γe, τe, hw, hd⟩ := hse₀
        cases hw with
        | box hk => exact ⟨Γe, τe, hk, hd⟩
      exact ihR R₁ (by simp) τ' (R ++ [.deref]) (R' ++ [.deref]) w π₁ Αn Γw
        (hst.child (sN := .box w.toBC) rfl (.box .nil) rfl hsp' (by simp only [Value.toBC]) hsub'
          (fun w' s' hr hw => by
            cases hr with
            | box hr' =>
                rw [hr'.nil_inv_m73D]
                exact .box rfl rfl hw)
          (BC.Ty.WellFormed.box_iff.mp htw) (BC.Ty.ValidLifetimes_box.mp htv) hle hse'
          (fun ⟨Γe, τe, hw, hd⟩ => hns ⟨Γe, τe, .box hw, hd⟩) (fun _ _ h => .box h))
  | _ => simp [Value.toBC, ite_eq_iff] at hN

/-- **Subtype-MutableBorrow** (the content at the filtered index). -/
theorem Env.descMutBorrowG_m379B {b : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHG_m379B b false G D Δ Γ Ω i S P a u Rrest' t')
    (hstep : SpineStepA_m379B N Rrest π u) (hnr : ¬ N.HoldsLiveRes) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    {α β : Option Lifetime} {τ_p τ'_p τ_c τ'_c : BC.Ty} (hN : N.toBC = .mutBorrow α τ_p τ_c)
    (ht : t = .mutBorrow β τ'_p τ'_c) (hge : BC.LftGe (Env.hctx Γ Ω) α β)
    (hp : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ τ'_p τ_p)
    (hc : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn) τ_c τ'_c)
    (hwf : τ'_p.WellFormed D Δ.toBC) : G := by
  subst ht
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns, -⟩ := id hst
  cases hstep with
  | nil =>
      exact (descEndNe_m73D hle hns (hend (fun h => hnr h.holds)) hN (fun b X h => by cases h)).elim
  | @mutBorrow ℓ α₀ α' τp0 τp' w _ R₁ π₁ hsp' =>
      simp only [Value.toBC, BC.Ty.mutBorrow.injEq, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.ofOpt_inj] at hN
      obtain ⟨rfl, rfl, rfl⟩ := hN
      have hse' : Sees_m61D D Γw w.toBC π₁ (some a) := by
        have hse₀ : Sees_m61D D Γw (.mutBorrow α' τp' w.toBC) (.deref :: π₁) (some a) := by
          simpa only [Value.toBC] using hse
        obtain ⟨Γe, τe, hw, hd⟩ := hse₀
        cases hw with
        | mutBorrow hk => exact ⟨Γe, τe, hk, hd⟩
      exact ihR R₁ (by simp) τ'_c (R ++ [.deref]) (R' ++ [.deref]) w π₁ _ Γw
        (hst.child (sN := .mutBorrow α' τp' w.toBC) rfl (.mutBorrow .nil) rfl hsp'
          (by simp only [Value.toBC]) hc
          (fun w' s' hr hw => by
            cases hr with
            | mutBorrow hr' =>
                rw [hr'.nil_inv_m73D]
                exact .mutBorrow rfl rfl hge hp hw hwf)
          (BC.Ty.WellFormed.mutBorrow_iff.mp htw).2.2.1 (BC.Ty.ValidLifetimes_mutBorrow.mp htv).2.2
          hle hse' (fun ⟨Γe, τe, hw, hd⟩ => hns ⟨Γe, τe, .mutBorrow hw, hd⟩)
          (fun _ _ h => .mutBorrow h))
  | _ => simp [Value.toBC, ite_eq_iff] at hN

/-- **Subtype-Tuple.** -/
theorem Env.descTupleG_m379B {b : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHG_m379B b false G D Δ Γ Ω i S P a u Rrest' t')
    (hstep : SpineStepA_m379B N Rrest π u) (hnr : ¬ N.HoldsLiveRes) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    {τs τs' : List BC.Ty} (hN : N.toBC = .tuple τs) (ht : t = .tuple τs')
    (hlen : τs.length = τs'.length)
    (hall : ∀ j (hj : j < τs.length), BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn τs[j] τs'[j]) :
    G := by
  subst ht
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns, -⟩ := id hst
  cases hstep with
  | nil =>
      exact (descEndNe_m73D hle hns (hend (fun h => hnr h.holds)) hN (fun b X h => by cases h)).elim
  | @tuple ws j w _ R₁ π₁ hget hsp' =>
      simp only [Value.toBC, BC.Ty.tuple.injEq] at hN
      subst hN
      obtain ⟨hj, hwj⟩ := List.getElem?_eq_some_iff.mp hget
      have hjm : j < (ws.map Value.toBC).length := by simpa using hj
      have hj' : j < τs'.length := hlen ▸ hjm
      have hg' : (ws.map Value.toBC)[j]? = some w.toBC := by simp [hget]
      have hsubj : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w.toBC τs'[j] := by
        have h := hall j hjm
        simp only [List.getElem_map, hwj] at h
        exact h
      have hse' : Sees_m61D D Γw w.toBC π₁ (some a) := by
        have hse₀ : Sees_m61D D Γw (.tuple (ws.map Value.toBC)) (.field 0 [] j :: π₁) (some a) := by
          simpa only [Value.toBC] using hse
        obtain ⟨Γe, τe, hw, hd⟩ := hse₀
        cases hw with
        | tuple hk hk' =>
            rw [hg'] at hk
            cases hk
            exact ⟨Γe, τe, hk', hd⟩
      exact ihR R₁ (by simp) τs'[j] (R ++ [.field j]) (R' ++ [.field j]) w π₁ Αn Γw
        (hst.child (sN := .tuple (ws.map Value.toBC)) (by simp [Value.childAt, hget])
          (.tuple hget .nil) rfl hsp' (by simp only [Value.toBC]) hsubj
          (fun w' s' hr hw => by
            cases hr with
            | @tuple _ _ σ₁ σ₁' _ _ _ hg hr' =>
                rw [hg'] at hg
                cases hg
                rw [hr'.nil_inv_m73D]
                refine .tuple rfl rfl (by simpa using hlen) fun k hk => ?_
                have hk' : k < (ws.map Value.toBC).length := by simpa using hk
                by_cases hkj : k = j
                · subst hkj
                  simp only [List.getElem_set_self]
                  exact hw
                · simp only [List.getElem_set_ne (Ne.symm hkj)]
                  exact hall k hk')
          (BC.Ty.WellFormed.tuple_iff.mp htw _ (List.getElem_mem hj'))
          (BC.Ty.ValidLifetimes_tuple.mp htv _ (List.getElem_mem hj')) hle hse'
          (fun ⟨Γe, τe, hw, hd⟩ => hns ⟨Γe, τe, .tuple (List.getElem?_eq_getElem hj') hw, hd⟩)
          (fun _ _ h => .tuple hget (List.getElem?_eq_getElem hj') h))
  | _ => simp [Value.toBC, ite_eq_iff] at hN

/-- **Subtype-Cons** (a constructed ADT, field-wise). -/
theorem Env.descConsG_m379B {b : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHG_m379B b false G D Δ Γ Ω i S P a u Rrest' t')
    (hstep : SpineStepA_m379B N Rrest π u) (hnr : ¬ N.HoldsLiveRes) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    {T : String} {n : Nat} {τs τs' υs υs' : List BC.Ty} (hN : N.toBC = .cons T n τs υs)
    (ht : t = .cons T n τs' υs') (hlenτ : τs.length = τs'.length)
    (hcomp : ∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j])
    (hlenυ : υs.length = υs'.length)
    (hall : ∀ k (hk : k < υs.length), BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn υs[k] υs'[k])
    (hwf : ∀ j (hj : j < τs'.length), BC.Ty.WellFormed D Δ.toBC τs'[j]) :
    G := by
  subst ht
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns, -⟩ := id hst
  cases hstep with
  | nil =>
      exact (descEndNe_m73D hle hns (hend (fun h => hnr h.holds)) hN (fun b X h => by cases h)).elim
  | @cons T₁ n₁ h₁ τs₁ vs₁ ηs₁ φ₁ k w _ R₁ π₁ hget hsp' =>
      simp only [Value.toBC, BC.Ty.cons.injEq] at hN
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hN
      obtain ⟨hk, hwk⟩ := List.getElem?_eq_some_iff.mp hget
      have hkm : k < (vs₁.map Value.toBC).length := by simpa using hk
      have hk' : k < υs'.length := hlenυ ▸ hkm
      have hg' : (vs₁.map Value.toBC)[k]? = some w.toBC := by simp [hget]
      have hsubk : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w.toBC υs'[k] := by
        have h := hall k hkm
        simp only [List.getElem_map, hwk] at h
        exact h
      have hse' : Sees_m61D D Γw w.toBC π₁ (some a) := by
        have hse₀ : Sees_m61D D Γw (.cons T₁ n₁ τs₁ (vs₁.map Value.toBC)) (.field n₁ [] k :: π₁)
            (some a) := by
          simpa only [Value.toBC] using hse
        obtain ⟨Γe, τe, hw, hd⟩ := hse₀
        cases hw with
        | cons hk₁ hk₂ =>
            rw [hg'] at hk₁
            cases hk₁
            exact ⟨Γe, τe, hk₂, hd⟩
      exact ihR R₁ (by simp) υs'[k] (R ++ [.field k]) (R' ++ [.field k]) w π₁ Αn Γw
        (hst.child (sN := .cons T₁ n₁ τs₁ (vs₁.map Value.toBC)) (by simp [Value.childAt, hget])
          (.adt hget .nil) rfl hsp' (by simp only [Value.toBC]) hsubk
          (fun w' s' hr hw => by
            cases hr with
            | @cons _ _ _ _ _ σ₁ σ₁' _ _ _ hg hr' =>
                rw [hg'] at hg
                cases hg
                rw [hr'.nil_inv_m73D]
                refine .cons rfl rfl hlenτ hcomp (by simpa using hlenυ) (fun j hj => ?_) hwf
                have hj' : j < (vs₁.map Value.toBC).length := by simpa using hj
                by_cases hjk : j = k
                · subst hjk
                  simp only [List.getElem_set_self]
                  exact hw
                · simp only [List.getElem_set_ne (Ne.symm hjk)]
                  exact hall j hj')
          ((BC.Ty.WellFormed.cons_iff.mp htw).2.2 _ (List.getElem_mem hk'))
          (BC.Ty.ValidLifetimes_cons.mp htv _ (List.getElem_mem hk')) hle hse'
          (fun ⟨Γe, τe, hw, hd⟩ => hns ⟨Γe, τe, .cons (List.getElem?_eq_getElem hk') hw, hd⟩)
          (fun _ _ h => .cons hget (List.getElem?_eq_getElem hk') h))
  | _ => simp [Value.toBC, ite_eq_iff] at hN

/-- **Subtype-MutableLoan** (at a fake loan: the content, the walk context killing the target's
    lifetime; at the landing node the target reflects the subject: impossible). -/
theorem Env.descMutLoanG_m379B {b : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHG_m379B b false G D Δ Γ Ω i S P a u Rrest' t')
    (hstep : SpineStepA_m379B N Rrest π u) (hnr : ¬ N.HoldsLiveRes) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    {α β : Option Lifetime} {τ τ' : BC.Ty} (hN : N.toBC = .mutLoan α τ)
    (ht : t = .mutLoan β τ') (hle' : BC.LftLe (Env.hctx Γ Ω) α β)
    (hsub' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn τ τ') : G := by
  subst ht
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns, -⟩ := id hst
  cases hstep with
  | nil =>
      rcases hend (fun h => hnr h.holds) with hdead | ⟨b, X, hu, hab⟩
      · exact (hns ⟨Γw, _, .nil, hle.lftDead hdead⟩).elim
      · rw [hu] at hN
        simp only [BC.Ty.mutLoan.injEq, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_inj] at hN
        obtain ⟨rfl, -⟩ := hN
        exact (hns ⟨_, _, .mutLoanL (BC.LftVar.monadLift_eq_ofOpt β) .nil,
          BC.LftDead.of_le_kill (BC.LftLe.kill_mono β (hle.lftLe (BC.LftLe.trans hab hle')))⟩).elim
  | @fakeMutLoan a₁ w _ R₁ π hsp' =>
      simp only [Value.toBC, BC.Ty.mutLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.ofOpt_inj] at hN
      obtain ⟨rfl, rfl⟩ := hN
      have hse' : Sees_m61D D (Γw.killOpt β) w.toBC π (some a) := by
        have hse₀ : Sees_m61D D Γw (.mutLoan a₁ w.toBC) π (some a) := by
          simpa only [Value.toBC] using hse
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
            hns ⟨Γe, τe, .mutLoanL (BC.LftVar.monadLift_eq_ofOpt β) hw, hd⟩)
          (fun _ _ h => .tyMutLoan rfl (.vLoan rfl (fun h' => by cases h') id h)))
  | _ => simp [Value.toBC, ite_eq_iff] at hN

/-- **Subtype-MutableLoan-Dead-Left** (at a fake loan: the content; at the landing node the
    subject's lifetime would be dead: impossible). -/
theorem Env.descMutLoanDeadLeftG_m379B {b : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHG_m379B b false G D Δ Γ Ω i S P a u Rrest' t')
    (hstep : SpineStepA_m379B N Rrest π u) (hnr : ¬ N.HoldsLiveRes) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    {α : Option Lifetime} {τ : BC.Ty} (hN : N.toBC = .mutLoan α τ)
    (hd : BC.LftDead (Env.hctx Γ Ω) α)
    (hsub' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn τ t) : G := by
  obtain ⟨-, -, -, -, -, -, -, -, hle, -, hns, -⟩ := id hst
  cases hstep with
  | nil =>
      rcases hend (fun h => hnr h.holds) with hdead | ⟨b, X, hu, hab⟩
      · exact (hns ⟨Γw, _, .nil, hle.lftDead hdead⟩).elim
      · rw [hu] at hN
        simp only [BC.Ty.mutLoan.injEq, BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_inj] at hN
        obtain ⟨rfl, -⟩ := hN
        exact (hns ⟨Γw, _, .nil, hle.lftDead (BC.LftDead.leDead hd hab)⟩).elim
  | @fakeMutLoan a₁ w _ R₁ π₁ hsp' =>
      simp only [Value.toBC, BC.Ty.mutLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.ofOpt_inj] at hN
      obtain ⟨rfl, rfl⟩ := hN
      exact Env.descFakeDeadG_m379B hst ihR rfl rfl hsp' hd hsub'
  | _ => simp [Value.toBC, ite_eq_iff] at hN

/-- **Subtype-SharedLoan** (at a visible shared loan: the content at the grown index). -/
theorem Env.descShrLoanG_m379B {b : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHG_m379B b false G D Δ Γ Ω i S P a u Rrest' t')
    (hstep : SpineStepA_m379B N Rrest π u) (hnr : ¬ N.HoldsLiveRes) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    {α β : Option Lifetime} {τ τ' : BC.Ty} (hN : N.toBC = .shrLoan α τ)
    (ht : t = .shrLoan β τ') (hle' : BC.LftLe (Env.hctx Γ Ω) α β)
    (hsub' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (insert β Αn) τ τ') :
    G := by
  subst ht
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns, -⟩ := id hst
  cases hstep with
  | nil =>
      exact (descEndNe_m73D hle hns (hend (fun h => hnr h.holds)) hN (fun b X h => by cases h)).elim
  | @shrLoanVis ℓ a₁ w _ R₁ π hsp' =>
      simp only [Value.toBC, BC.Ty.shrLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.ofOpt_inj] at hN
      obtain ⟨rfl, rfl⟩ := hN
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
          (fun ⟨Γe, τe, hw, hd⟩ => hns ⟨Γe, τe, .shrLoanL hw, hd⟩)
          (fun _ _ h => .tyShrLoan rfl (.vLoan rfl (fun h' => by cases h') id h)))
  | _ => simp [Value.toBC, ite_eq_iff] at hN

/-- **Subtype-SharedLoan-Dead-Left** (at a visible shared loan: the content). -/
theorem Env.descShrLoanDeadLeftG_m379B {b : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHG_m379B b false G D Δ Γ Ω i S P a u Rrest' t')
    (hstep : SpineStepA_m379B N Rrest π u) (hnr : ¬ N.HoldsLiveRes) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    {α : Option Lifetime} {τ : BC.Ty} (hN : N.toBC = .shrLoan α τ)
    (hd : BC.LftDead (Env.hctx Γ Ω) α)
    (hsub' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn τ t) : G := by
  obtain ⟨-, -, -, -, -, -, -, -, hle, -, hns, -⟩ := id hst
  cases hstep with
  | nil =>
      exact (descEndNe_m73D hle hns (hend (fun h => hnr h.holds)) hN (fun b X h => by cases h)).elim
  | @shrLoanVis ℓ a₁ w _ R₁ π₁ hsp' =>
      simp only [Value.toBC, BC.Ty.shrLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.ofOpt_inj] at hN
      obtain ⟨rfl, rfl⟩ := hN
      exact Env.descShrDownG_m379B hst ihR rfl rfl hsp' hsub'
        (fun w' hw => .shrLoanDeadLeft rfl rfl hd hw)
  | _ => simp [Value.toBC, ite_eq_iff] at hN

/-- **Subtype-SharedLoan-Subsumed** (at a visible shared loan: the content). -/
theorem Env.descShrLoanSubsumedG_m379B {b : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHG_m379B b false G D Δ Γ Ω i S P a u Rrest' t')
    (hstep : SpineStepA_m379B N Rrest π u) (hnr : ¬ N.HoldsLiveRes) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    {α β : Option Lifetime} {τ : BC.Ty} (hN : N.toBC = .shrLoan α τ) (hmem : β ∈ Αn)
    (hle' : BC.LftLe (Env.hctx Γ Ω) α β)
    (hsub' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn τ t) : G := by
  obtain ⟨-, -, -, -, -, -, -, -, hle, -, hns, -⟩ := id hst
  cases hstep with
  | nil =>
      exact (descEndNe_m73D hle hns (hend (fun h => hnr h.holds)) hN (fun b X h => by cases h)).elim
  | @shrLoanVis ℓ a₁ w _ R₁ π₁ hsp' =>
      simp only [Value.toBC, BC.Ty.shrLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
        BC.LftVar.ofOpt_inj] at hN
      obtain ⟨rfl, rfl⟩ := hN
      exact Env.descShrDownG_m379B hst ihR rfl rfl hsp' hsub'
        (fun w' hw => .shrLoanSubsumed rfl rfl hmem hle' hw)
  | _ => simp [Value.toBC, ite_eq_iff] at hN

/-- **Subtype-IfThenElse** (the branch the value holds). -/
theorem Env.descIteG_m379B {b : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHG_m379B b false G D Δ Γ Ω i S P a u Rrest' t')
    (hstep : SpineStepA_m379B N Rrest π u) (hnr : ¬ N.HoldsLiveRes) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    {s : SymbolicId} {τ₀ τ₁ τ'₀ τ'₁ : BC.Ty} (hN : N.toBC = .ifThenElse s τ₀ τ₁)
    (ht : t = .ifThenElse s τ'₀ τ'₁)
    (h₀ : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn τ₀ τ'₀)
    (h₁ : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn τ₁ τ'₁) : G := by
  subst ht
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns, -⟩ := id hst
  cases hstep with
  | nil =>
      exact (descEndNe_m73D hle hns (hend (fun h => hnr h.holds)) hN (fun b X h => by cases h)).elim
  | @ite s' b w τi τo _ R₁ π₁ hsp' =>
      cases b with
      | true =>
          simp only [Value.toBC, ↓reduceIte, BC.Ty.ifThenElse.injEq] at hN
          obtain ⟨rfl, rfl, rfl⟩ := hN
          have hse' : Sees_m61D D Γw w.toBC π₁ (some a) := by
            have hse₀ : Sees_m61D D Γw (.ifThenElse s' w.toBC τo) (.branch true :: π₁)
                (some a) := by
              simpa only [Value.toBC, ↓reduceIte] using hse
            obtain ⟨Γe, τe, hw, hd⟩ := hse₀
            cases hw with
            | ite hk => exact ⟨Γe, τe, by simpa using hk, hd⟩
          exact ihR R₁ (by simp) τ'₀ (R ++ [.ifThenElse]) (R' ++ [.field 0]) w π₁ Αn Γw
            (hst.child (sN := .ifThenElse s' w.toBC τo) rfl (.iteT .nil) rfl hsp'
              (by simp only [Value.toBC, ↓reduceIte]) h₀
              (fun w' s'' hr hw => by
                cases hr with
                | ite0 hr' =>
                    rw [hr'.nil_inv_m73D]
                    exact .ifThenElse rfl rfl hw h₁)
              (BC.Ty.WellFormed.ifThenElse_iff.mp htw).2.1
              (BC.Ty.ValidLifetimes_ifThenElse.mp htv).1 hle hse'
              (fun ⟨Γe, τe, hw, hd⟩ => hns ⟨Γe, τe, .ite (by simpa using hw), hd⟩)
              (fun _ _ h => .ite (by simpa using h)))
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Ty.ifThenElse.injEq] at hN
          obtain ⟨rfl, rfl, rfl⟩ := hN
          have hse' : Sees_m61D D Γw w.toBC π₁ (some a) := by
            have hse₀ : Sees_m61D D Γw (.ifThenElse s' τo w.toBC) (.branch false :: π₁)
                (some a) := by
              simpa only [Value.toBC, Bool.false_eq_true, ↓reduceIte] using hse
            obtain ⟨Γe, τe, hw, hd⟩ := hse₀
            cases hw with
            | ite hk => exact ⟨Γe, τe, by simpa using hk, hd⟩
          exact ihR R₁ (by simp) τ'₁ (R ++ [.ifThenElse]) (R' ++ [.field 1]) w π₁ Αn Γw
            (hst.child (sN := .ifThenElse s' τo w.toBC) rfl (.iteF .nil) rfl hsp'
              (by simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]) h₁
              (fun w' s'' hr hw => by
                cases hr with
                | ite1 hr' =>
                    rw [hr'.nil_inv_m73D]
                    exact .ifThenElse rfl rfl h₀ hw)
              (BC.Ty.WellFormed.ifThenElse_iff.mp htw).2.2
              (BC.Ty.ValidLifetimes_ifThenElse.mp htv).2 hle hse'
              (fun ⟨Γe, τe, hw, hd⟩ => hns ⟨Γe, τe, .ite (by simpa using hw), hd⟩)
              (fun _ _ h => .ite (by simpa using h)))
  | _ => simp [Value.toBC] at hN


/-- **Subtype-Cons-Adt** (a constructed value of a declaration without existential lifetimes
    against the folded type: field-wise at the instantiated field types; the walk's `adt` step
    reads the same field types, `TypeDecl.fieldTypes_of_ctorExists_nil`). -/
theorem Env.descConsAdtG_m379B {b : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    (hs : Env.RealState_m68D D Δ Γ Ω) (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHG_m379B b false G D Δ Γ Ω i S P a u Rrest' t')
    (hstep : SpineStepA_m379B N Rrest π u) (hnr : ¬ N.HoldsLiveRes) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    {T : String} {T_d : BC.TypeDecl} {n : Nat} {αs' : List (Option Lifetime)}
    {τs τs' υs τf : List BC.Ty} (hlen : τs'.length = T_d.typeVars.length)
    (hN : N.toBC = .cons T n τs υs) (ht : t = .adt T (αs'.map BC.LftVar.ofOpt) τs')
    (hT : D.HasTypeDecl T T_d) (hαlen : αs'.length = T_d.lifetimes.length)
    (hlenτ : τs.length = τs'.length)
    (hcomp : ∀ j (hj : j < τs.length), BC.Compat D τs[j] τs'[j])
    (hwf : ∀ j (hj : j < τs'.length), BC.Ty.WellFormed D Δ.toBC τs'[j])
    (hn : n < T_d.constructors.length) (hex : T_d.ctorExists n = [])
    (hf : T_d.fieldTypes n αs' τs' = τf) (hlenυ : υs.length = τf.length)
    (hall : ∀ k (hk : k < υs.length), BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn υs[k] τf[k]) :
    G := by
  subst ht
  obtain ⟨-, -, -, -, -, -, htw, htv, hle, hse, hns, -⟩ := id hst
  have hD : D.WellFormed := hs.1.declsWf
  cases hstep with
  | nil =>
      exact (descEndNe_m73D hle hns (hend (fun h => hnr h.holds)) hN (fun b X h => by cases h)).elim
  | @cons T₁ n₁ h₁ τs₁ vs₁ ηs₁ φ₁ k w _ R₁ π₁ hget hsp' =>
      simp only [Value.toBC, BC.Ty.cons.injEq] at hN
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hN
      obtain ⟨hk, hwk⟩ := List.getElem?_eq_some_iff.mp hget
      have hkm : k < (vs₁.map Value.toBC).length := by simpa using hk
      have hk' : k < τf.length := hlenυ ▸ hkm
      have hg' : (vs₁.map Value.toBC)[k]? = some w.toBC := by simp [hget]
      have hsubk : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w.toBC τf[k] := by
        have h := hall k hkm
        simp only [List.getElem_map, hwk] at h
        exact h
      have hfe : (T_d.fieldTypesExists n₁ αs' τs' [])[k]? = some τf[k] := by
        rw [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex, hf]
        exact List.getElem?_eq_getElem hk'
      have hse' : Sees_m61D D Γw w.toBC π₁ (some a) := by
        have hse₀ : Sees_m61D D Γw (.cons T₁ n₁ τs₁ (vs₁.map Value.toBC)) (.field n₁ [] k :: π₁)
            (some a) := by
          simpa only [Value.toBC] using hse
        obtain ⟨Γe, τe, hw, hd⟩ := hse₀
        cases hw with
        | cons hk₁ hk₂ =>
            rw [hg'] at hk₁
            cases hk₁
            exact ⟨Γe, τe, hk₂, hd⟩
      obtain ⟨hαv, hτv⟩ := BC.Ty.ValidLifetimes_adt.mp htv
      have htcv : BC.Ty.ValidLifetimes (Env.hctx Γ Ω) τf[k] := by
        refine BC.TypeDecl.fieldTypesExists_allLive (T_d := T_d) (αs := αs') (τs := τs')
          (γs := []) (fun α hα => ?_) hτv n₁ (fun γ hγ => by simp at hγ) ?_
        · have h := hαv _ (List.mem_map.mpr ⟨α, hα, rfl⟩)
          exact BC.LftValidV_ofOpt.mp h
        · rw [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex, hf]
          exact List.getElem_mem hk'
      exact ihR R₁ (by simp) τf[k] (R ++ [.field k]) (R' ++ [.field k]) w π₁ Αn Γw
        (hst.child (sN := .cons T₁ n₁ τs₁ (vs₁.map Value.toBC)) (by simp [Value.childAt, hget])
          (.adt hget .nil) rfl hsp' (by simp only [Value.toBC]) hsubk
          (fun w' s' hr hw => by
            cases hr with
            | @cons _ _ _ _ _ σ₁ σ₁' _ _ _ hg hr' =>
                rw [hg'] at hg
                cases hg
                rw [hr'.nil_inv_m73D]
                refine .consAdt hlen rfl rfl hT hαlen hlenτ hcomp hwf hn hex hf
                  (by simpa using hlenυ) (fun j hj => ?_)
                have hj' : j < (vs₁.map Value.toBC).length := by simpa using hj
                by_cases hjk : j = k
                · subst hjk
                  simp only [List.getElem_set_self]
                  exact hw
                · simp only [List.getElem_set_ne (Ne.symm hjk)]
                  exact hall j hj')
          (fieldTypesExists_wf_m67D hD hT htw hfe) htcv hle hse'
          (fun ⟨Γe, τe, hw, hd⟩ => hns ⟨Γe, τe, .adt rfl hT hfe hw, hd⟩)
          (fun _ _ h => .adt hT hget (by simpa using hfe) h))
  | _ => simp [Value.toBC, ite_eq_iff] at hN

/-- **Subtype-Variants, -Variants-Adt, -Variants-Struct, -Variants-Cons at a site** (merge m639A;
    `Env.descVariants_m639` with the site abstracted): a set of variants below a structural
    target; the subject's path enters the field `k` of the actual variant `n`, whose target node
    is the target's field `τ₀` (`BC.SubtypeTF.variants_fieldStep_m638`). -/
theorem Env.descVariantsG_m639 {b : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    (hs : Env.RealState_m68D D Δ Γ Ω) (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHG_m379B b false G D Δ Γ Ω i S P a u Rrest' t')
    (hstep : SpineStepA_m379B N Rrest π u) (hnr : ¬ N.HoldsLiveRes) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    {T : String} {τs : List BC.Ty} {V : List (Option (List BC.Ty))}
    (hN : N.toBC = .variants T τs V)
    (hstr : (∃ T' τs' V', t = .variants T' τs' V') ∨ (∃ T' αs' τs', t = .adt T' αs' τs') ∨
      ∃ T' n' τs' υs', t = .cons T' n' τs' υs') : G := by
  obtain ⟨hpath, hread, -, -, hsub, -, htw, htv, hle, hse, hns, -⟩ := id hst
  have hD : D.WellFormed := hs.1.declsWf
  have hNwf : N.toBC.WellFormed D Δ.toBC :=
    (hpath.read_toBC hread).wellFormed (S.hfwf)
  cases hstep with
  | nil =>
      exact (descEndNe_m73D hle hns (hend (fun h => hnr h.holds)) hN (fun b X h => by cases h)).elim
  | @variants T₁ n₁ τs₁ vs₁ V₁ k w _ R₁ π₁ hget hsp' =>
      simp only [Value.toBC, BC.Ty.variants.injEq] at hN
      obtain ⟨rfl, rfl, rfl⟩ := hN
      have hg' : (vs₁.map Value.toBC)[k]? = some w.toBC := by simp [hget]
      have hse₀ : Sees_m61D D Γw (.variants T₁ τs₁ (V₁.set n₁ (some (vs₁.map Value.toBC))))
          (.field n₁ [] k :: π₁) (some a) := by
        simpa only [Value.toBC] using hse
      obtain ⟨Γe, τe, hw, hd⟩ := hse₀
      cases hw with
      | variants hl hk hw' =>
          have hnV : n₁ < V₁.length := by
            simpa using BC.Variants.lt_length_of_lookup hl
          have hl₀ : BC.Variants.lookup (V₁.set n₁ (some (vs₁.map Value.toBC))) n₁ =
              some (vs₁.map Value.toBC) := BC.Variants.lookup_set_self hnV
          rw [hl₀] at hl
          cases hl
          rw [hg'] at hk
          cases hk
          have hsubN : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn
              (.variants T₁ τs₁ (V₁.set n₁ (some (vs₁.map Value.toBC)))) t := by
            simpa only [Value.toBC] using hsub
          have hwfN : (BC.Ty.variants T₁ τs₁ (V₁.set n₁ (some (vs₁.map Value.toBC)))).WellFormed
              D Δ.toBC := by
            simpa only [Value.toBC] using hNwf
          obtain ⟨τ₀, hsub₀, hdt, hfs, hreb₀⟩ :=
            BC.SubtypeTF.variants_fieldStep_m638 hD hwfN hsubN hstr hl₀ hg'
          exact ihR R₁ (by simp) τ₀ (R ++ [.field k]) (R' ++ [.field n₁, .field k]) w π₁ Αn Γw
            (hst.child (sN := .variants T₁ τs₁ (V₁.set n₁ (some (vs₁.map Value.toBC))))
              (by simp [Value.childAt, hget]) (.variants hnV hget .nil) rfl hsp'
              (by simp only [Value.toBC]) hsub₀
              (fun w' s' hr hw => by
                cases hr with
                | variants hl' hk' hr' =>
                    rw [hl₀] at hl'
                    cases hl'
                    rw [hg'] at hk'
                    cases hk'
                    rw [hr'.nil_inv_m73D]
                    exact hreb₀ w' hw)
              (hdt.1 hD htw) (hdt.2 _ htv) hle ⟨Γe, τe, hw', hd⟩
              (fun ⟨Γe', τe', hw₁, hd₁⟩ => hns ⟨Γe', τe', walk_variantsFieldStep_m639 hfs hw₁, hd₁⟩)
              (fun _ _ h => .vField rfl hget (BC.Ty.VariantsFieldStep_m638.vFieldTy_m639 hfs) h))
  | _ => simp [Value.toBC, ite_eq_iff] at hN

/-- **Subtype-Cons-Variants at a site** (merge m639A; `Env.descConsVariants_m639` with the site
    abstracted): a constructed ADT below a set of variants containing its constructor `n`,
    field-wise against the fields of the variant `n`. -/
theorem Env.descConsVariantsG_m639 {b : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    (hs : Env.RealState_m68D D Δ Γ Ω) (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHG_m379B b false G D Δ Γ Ω i S P a u Rrest' t')
    (hstep : SpineStepA_m379B N Rrest π u) (hnr : ¬ N.HoldsLiveRes) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    {T : String} {n : Nat} {τs τs' υs υs' : List BC.Ty} {V' : List (Option (List BC.Ty))}
    (hN : N.toBC = .cons T n τs υs) (ht : t = .variants T τs' V')
    (hcore : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) Αn N.toBC t)
    (hlk : BC.Variants.lookup V' n = some υs') (hlenυ : υs.length = υs'.length)
    (hall : ∀ k (hk : k < υs.length), BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn υs[k] υs'[k]) :
    G := by
  subst ht
  obtain ⟨hpath, hread, -, -, -, -, htw, htv, hle, hse, hns, -⟩ := id hst
  have hD : D.WellFormed := hs.1.declsWf
  have hNwf : N.toBC.WellFormed D Δ.toBC :=
    (hpath.read_toBC hread).wellFormed (S.hfwf)
  rw [hN] at hcore hNwf
  cases hstep with
  | nil =>
      exact (descEndNe_m73D hle hns (hend (fun h => hnr h.holds)) hN (fun b X h => by cases h)).elim
  | @cons T₁ n₁ h₁ τs₁ vs₁ ηs₁ φ₁ k w _ R₁ π₁ hget hsp' =>
      simp only [Value.toBC, BC.Ty.cons.injEq] at hN
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hN
      obtain ⟨hk, hwk⟩ := List.getElem?_eq_some_iff.mp hget
      have hkm : k < (vs₁.map Value.toBC).length := by simpa using hk
      have hk' : k < υs'.length := hlenυ ▸ hkm
      have hg' : (vs₁.map Value.toBC)[k]? = some w.toBC := by simp [hget]
      have hsubk : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn w.toBC υs'[k] := by
        have h := hall k hkm
        simp only [List.getElem_map, hwk] at h
        exact h
      have hse' : Sees_m61D D Γw w.toBC π₁ (some a) := by
        have hse₀ : Sees_m61D D Γw (.cons T₁ n₁ τs₁ (vs₁.map Value.toBC)) (.field n₁ [] k :: π₁)
            (some a) := by
          simpa only [Value.toBC] using hse
        obtain ⟨Γe, τe, hw, hd⟩ := hse₀
        cases hw with
        | cons hk₁ hk₂ =>
            rw [hg'] at hk₁
            cases hk₁
            exact ⟨Γe, τe, hk₂, hd⟩
      exact ihR R₁ (by simp) υs'[k] (R ++ [.field k]) (R' ++ [.field k]) w π₁ Αn Γw
        (hst.child (sN := .cons T₁ n₁ τs₁ (vs₁.map Value.toBC)) (by simp [Value.childAt, hget])
          (.adt hget .nil) rfl hsp' (by simp only [Value.toBC]) hsubk
          (fun w' s' hr hw => by
            cases hr with
            | @cons _ _ _ _ _ σ₁ σ₁' _ _ _ hg hr' =>
                rw [hg'] at hg
                cases hg
                rw [hr'.nil_inv_m73D]
                have hfld : ∀ j (hj : j < ((vs₁.map Value.toBC).set k w').length)
                    (hj' : j < υs'.length),
                    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn ((vs₁.map Value.toBC).set k w')[j]
                      υs'[j] := by
                  intro j hj hj'
                  have hj₀ : j < (vs₁.map Value.toBC).length := by simpa using hj
                  by_cases hjk : j = k
                  · subst hjk
                    simp only [List.getElem_set_self]
                    exact hw
                  · simp only [List.getElem_set_ne (Ne.symm hjk)]
                    exact hall j hj₀
                have hlen' : ((vs₁.map Value.toBC).set k w').length = υs'.length := by
                  simpa using hlenυ
                exact .consVariants rfl rfl
                  (BC.Subtype.cons_variants_fields hD hcore hNwf hlk hlen'
                    fun j hj hj' => (hfld j hj hj').toSubtype)
                  hlk hlen' fun j hj => hfld j hj (hlen' ▸ hj))
          ((BC.Ty.WellFormed.variants_inv htw).2 n₁ υs' hlk k hk')
          (BC.Ty.ValidLifetimes_variants.mp htv υs' (BC.Variants.lookup_mem hlk) _
            (List.getElem_mem hk')) hle hse'
          (fun ⟨Γe, τe, hw, hd⟩ =>
            hns ⟨Γe, τe, .variants hlk (List.getElem?_eq_getElem hk') hw, hd⟩)
          (fun _ _ h => .variants rfl hlk hget (List.getElem?_eq_getElem hk') h))
  | _ => simp [Value.toBC, ite_eq_iff] at hN

/-- **One step of the descent** (round m73D): at an analysed node, the rule relating its view to
    the target gives a row, a contradiction, a peel (`ihT`), a child state (`ihR`), or an open
    case. -/
theorem Env.descNodeG_m379B {b : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {S : Env.DSite_m379B D Δ Ω i}
    {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw)
    (hs : Env.RealState_m68D D Δ Γ Ω) (ihR : ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHG_m379B b false G D Δ Γ Ω i S P a u Rrest' t')
    (ihT : ∀ t', sizeOf t' < sizeOf t → Env.DescIHG_m379B b false G D Δ Γ Ω i S P a u Rrest t')
    (hopen : Env.DescHooksG_m379B b false G D Δ Γ Ω i S P a u) (hun : u.LandNode_m62D a) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    (hstep : SpineStepA_m379B N Rrest π u) (hnr : ¬ N.HoldsLiveRes) : G := by
  have hsub := hst.2.2.2.2.1
  cases hsub with
  | refl he => exact (Env.descReflG_m379B hst he).elim
  | literalValue h0 =>
      exact (Env.descNoHeadG_m379B hst hstep hnr hend h0 (by simp [BC.Ty.DescHead_m73D])
        (fun b X h => by cases h)).elim
  | symbolicElim h0 =>
      exact (Env.descNoHeadG_m379B hst hstep hnr hend h0 (by simp [BC.Ty.DescHead_m73D])
        (fun b X h => by cases h)).elim
  | symbolicSubtype h0 =>
      exact (Env.descNoHeadG_m379B hst hstep hnr hend h0 (by simp [BC.Ty.DescHead_m73D])
        (fun b X h => by cases h)).elim
  | ifThenElse h0 h1 h₀ h₁ => exact Env.descIteG_m379B hst ihR hstep hnr hend h0 h1 h₀ h₁
  | symbolicLeft h0 =>
      exact (Env.descNoHeadG_m379B hst hstep hnr hend h0 (by simp [BC.Ty.DescHead_m73D])
        (fun b X h => by cases h)).elim
  | mutBorrow h0 h1 hge hp hc hwf =>
      exact Env.descMutBorrowG_m379B hst ihR hstep hnr hend h0 h1 hge hp hc hwf
  | shrBorrow h0 =>
      exact (Env.descNoHeadG_m379B hst hstep hnr hend h0 (by simp [BC.Ty.DescHead_m73D])
        (fun b X h => by cases h)).elim
  | mutLoan h0 h1 hle hsub' => exact Env.descMutLoanG_m379B hst ihR hstep hnr hend h0 h1 hle hsub'
  | shrLoan h0 h1 hle hsub' => exact Env.descShrLoanG_m379B hst ihR hstep hnr hend h0 h1 hle hsub'
  | resLoan h0 =>
      exact (Env.descNoHeadG_m379B hst hstep hnr hend h0 (by simp [BC.Ty.DescHead_m73D])
        (fun b X h => by cases h)).elim
  | resBorrow h0 =>
      exact (Env.descNoHeadG_m379B hst hstep hnr hend h0 (by simp [BC.Ty.DescHead_m73D])
        (fun b X h => by cases h)).elim
  | resLoanLeft h0 =>
      exact (Env.descNoHeadG_m379B hst hstep hnr hend h0 (by simp [BC.Ty.DescHead_m73D])
        (fun b X h => by cases h)).elim
  | resBorrowLeft h0 =>
      exact (Env.descNoHeadG_m379B hst hstep hnr hend h0 (by simp [BC.Ty.DescHead_m73D])
        (fun b X h => by cases h)).elim
  | resLoanRight h1 hd hpc hcf hsub' hwp hwc =>
      exact Env.descPeelResLoanG_m379B hst ihT h1 hd hpc hcf hsub' hwp hwc
  | resBorrowRight h1 hsub' hwf => exact Env.descPeelResBorrowG_m379B hst ihT h1 hsub' hwf
  | shrLoanSubsumed h0 h1 hmem hle hsub' =>
      subst h1
      exact Env.descShrLoanSubsumedG_m379B hst ihR hstep hnr hend h0 hmem hle hsub'
  | box h0 h1 hc => exact Env.descBoxG_m379B hst ihR hstep hnr hend h0 h1 hc
  | tuple h0 h1 hlen hall => exact Env.descTupleG_m379B hst ihR hstep hnr hend h0 h1 hlen hall
  | bot h0 h1 hf hc hwb =>
      subst h0
      exact Env.descBotG_m379B hst hopen hnr h1 hf hc hwb
  | mutBorrowDeadRight h1 hd hf hpc hc =>
      exact Env.descDeadRightG_m379B hst hs ihR hopen hstep hnr hend h1 hd hf hpc hc
  | shrBorrowDeadRight h1 hd hf hc =>
      exact Env.descShrDeadRightG_m379B hst hs ihR hopen hstep hnr hend h1 hd hf hc
  | mutLoanDeadLeft h0 h1 hd hsub' =>
      subst h1
      exact Env.descMutLoanDeadLeftG_m379B hst ihR hstep hnr hend h0 hd hsub'
  | shrLoanDeadLeft h0 h1 hd hsub' =>
      subst h1
      exact Env.descShrLoanDeadLeftG_m379B hst ihR hstep hnr hend h0 hd hsub'
  | mutLoanRightForget h0 h1 hsub' hf =>
      subst h0
      exact Env.descRightForgetG_m379B hst ihT hopen hun h1 hsub' hf
  | mutLoanRight h0 h1 hsub' =>
      subst h0
      exact Env.descPeelMutG_m379B hst ihT h1 hsub'
  | shrLoanRight h0 h1 hsub' =>
      subst h0
      exact Env.descPeelShrG_m379B hst ihT h1 hsub'
  | adt h0 =>
      exact (Env.descNoHeadG_m379B hst hstep hnr hend h0 (by simp [BC.Ty.DescHead_m73D])
        (fun b X h => by cases h)).elim
  | adtVariants h0 =>
      exact (Env.descNoHeadG_m379B hst hstep hnr hend h0 (by simp [BC.Ty.DescHead_m73D])
        (fun b X h => by cases h)).elim
  | variants h0 h1 =>
      exact Env.descVariantsG_m639 hst hs ihR hstep hnr hend h0 (.inl ⟨_, _, _, h1⟩)
  | variantsAdt h0 h1 =>
      exact Env.descVariantsG_m639 hst hs ihR hstep hnr hend h0 (.inr (.inl ⟨_, _, _, h1⟩))
  | variantsStruct h0 h1 =>
      exact Env.descVariantsG_m639 hst hs ihR hstep hnr hend h0 (.inr (.inr ⟨_, _, _, _, h1⟩))
  | variantsCons h0 h1 =>
      exact Env.descVariantsG_m639 hst hs ihR hstep hnr hend h0 (.inr (.inr ⟨_, _, _, _, h1⟩))
  | consVariants h0 h1 hcore hlk hlenυ hall =>
      exact Env.descConsVariantsG_m639 hst hs ihR hstep hnr hend h0 h1 hcore hlk hlenυ hall
  | cons h0 h1 hlenτ hcomp hlenυ hall hwf =>
      exact Env.descConsG_m379B hst ihR hstep hnr hend h0 h1 hlenτ hcomp hlenυ hall hwf
  | consAdt hlen h0 h1 hT hαlen hlenτ hcomp hwf hn hex hf hlenυ hall =>
      exact Env.descConsAdtG_m379B hst hs ihR hstep hnr hend hlen h0 h1 hT hαlen hlenτ hcomp hwf hn
        hex hf hlenυ hall
  | adtStruct _ h0 =>
      exact (Env.descNoHeadG_m379B hst hstep hnr hend h0 (by simp [BC.Ty.DescHead_m73D])
        (fun b X h => by cases h)).elim
  | adtStructAdt _ h0 =>
      exact (Env.descNoHeadG_m379B hst hstep hnr hend h0 (by simp [BC.Ty.DescHead_m73D])
        (fun b X h => by cases h)).elim
  | fnPtr h0 =>
      exact (Env.descNoHeadG_m379B hst hstep hnr hend h0 (by simp [BC.Ty.DescHead_m73D])
        (fun b X h => by cases h)).elim

/-- Proof-only (round m102D): the descent's induction hypothesis for the rests strictly shorter
    than `Rrest` (what the `fold` / `res` cases of `Env.descendGI_m379B` receive). -/
def Env.DescIHLtG_m379B (b c : Bool) (G : Prop) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω : Env) (i : Nat) (S : Env.DSite_m379B D Δ Ω i) (P : PathElems) (a : Lifetime) (u : Value)
    (Rrest : PathElems) : Prop :=
  ∀ Rrest', Rrest'.length < Rrest.length → ∀ t', Env.DescIHG_m379B b c G D Δ Γ Ω i S P a u Rrest' t'

/-- **The descent with an induction-aware `fold` / `res`** (round m102D): as
    `Env.descendC_m89A`, from the hooks (`Env.DescHooksG_m379B`) and the cases dispatched before
    the node's rule (round m379B: also an activated node on the path, `hact`, which further gets
    the induction hypothesis at the same rest for smaller targets) — a nested folded ADT (`hfold`) and a node holding a live reservation
    (`hres`) — which may use the descent's own induction hypothesis at strictly shorter rests of
    the path (the reservation mode enters the reserved content, whose content descent is such a
    state). The rests are bounded by `B` (the callers' own inductions need it: a case met at a
    rest `Rrest` is answered for `Rrest.length ≤ B` only). -/
theorem Env.descendGI_m379B {b : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} (hs : Env.RealState_m68D D Δ Γ Ω) (S : Env.DSite_m379B D Δ Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} (hk : Env.DescHooksG_m379B b false G D Δ Γ Ω i S P a u) (B : Nat)
    (hfold : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
      (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx), Rrest.length ≤ B →
      Env.DescIHLtG_m379B b false G D Δ Γ Ω i S P a u Rrest →
      Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw →
      (∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (φ : Bool), N = .adt T n false hd τs vs ηs none φ) → G)
    (hres : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
      (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx), Rrest.length ≤ B →
      Env.DescIHLtG_m379B b false G D Δ Γ Ω i S P a u Rrest →
      Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw → N.HoldsLiveRes → G)
    (hact : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
      (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx), Rrest.length ≤ B →
      Env.DescIHLtG_m379B b false G D Δ Γ Ω i S P a u Rrest →
      (∀ t', sizeOf t' < sizeOf t → Env.DescIHG_m379B b false G D Δ Γ Ω i S P a u Rrest t') →
      Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw → N.IsActNode_m379B → G)
    (hun : u.LandNode_m62D a) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b) :
    ∀ (m : Nat) (Rrest : PathElems), Rrest.length = m → m ≤ B → ∀ (sz : Nat) (t : BC.Ty),
      sizeOf t = sz → Env.DescIHG_m379B b false G D Δ Γ Ω i S P a u Rrest t := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro Rrest hm hmB sz
  induction sz using Nat.strong_induction_on with
  | _ sz ihsz =>
  intro t hsz R R' N π Αn Γw hst
  have ihR : Env.DescIHLtG_m379B b false G D Δ Γ Ω i S P a u Rrest :=
    fun Rrest' hlt t' => ihm Rrest'.length (hm ▸ hlt) Rrest' rfl (by omega) (sizeOf t') t' rfl
  have ihT : ∀ t', sizeOf t' < sizeOf t → Env.DescIHG_m379B b false G D Δ Γ Ω i S P a u Rrest t' :=
    fun t' hlt => ihsz (sizeOf t') (hsz ▸ hlt) t' rfl
  by_cases hnr : N.HoldsLiveRes
  · exact hres R R' N Rrest π t Αn Γw (hm ▸ hmB) ihR hst hnr
  rcases SpineToA_m363I.classify_m379B hst.2.2.2.1 with hstep | ⟨ℓ, α, w, R₁, rfl, rfl, hsp'⟩ |
      hfold' | hres' | hact'
  · exact Env.descNodeG_m379B hst hs ihR ihT hk hun hend hstep hnr
  · obtain ⟨-, -, -, -, hsub, -, htw, htv, hle, hse, hns, -⟩ := id hst
    exact ihR R₁ (by simp) t (R ++ [.loan]) (R' ++ []) w π Αn Γw
      (hst.child (sN := w.toBC) rfl (.shrLoanHid .nil) rfl hsp' (by simp only [Value.toBC])
        (by simpa only [Value.toBC] using hsub)
        (fun w' s' hr hw => by
          rw [hr.nil_inv_m73D]
          exact hw)
        htw htv hle (by simpa only [Value.toBC] using hse) hns
        (fun _ _ h => .vLoan rfl (fun h' => by cases h') id h))
  · exact hfold R R' N Rrest π t Αn Γw (hm ▸ hmB) ihR hst hfold'
  · exact (hnr hres'.holds).elim
  · exact hact R R' N Rrest π t Αn Γw (hm ▸ hmB) ihR ihT hst hact'

/-! ## The Dead-Right mode, `drOther` and `vmlSelf` at a site (ported from `HidingShapesOpen.lean`;
the Dead-Right mode meeting an activated node is the hook `hdrAct`, given the node's spine path to
the subject — round m382B) -/

/-- Proof-only (round m74D; round m82A: of kind `b`): **the Dead-Right mode** at the node `V` of the field of the fold site
    `F` (loan path `R`, BC path `R'`), below a node related to the dead borrow type `t` by
    Dead-Right: `V` holds no live reservation, its view is forgettable at `inside = false` (index
    `Α'`) and has `t`'s shape, and the field typing is rebuilt for every replacement of `V`'s view
    that is forgettable at `false`, well formed and of the same shape. -/
def Env.DRModeG_m379B (b : Bool) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat)
    (S : Env.DSite_m379B D Δ Ω i) (t : BC.Ty) (V : Value) (R : PathElems) (R' : BC.PathElems)
    (Α' : BC.LftSet) : Prop :=
  S.fld.SLPathB_m82A b R R' ∧ Read S.fld R V ∧ ¬ V.HoldsLiveRes ∧
  BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false V.toBC ∧ V.toBC.shape = t.shape ∧
  ∀ T σ', BC.Ty.LoanReplaceB_m82A b S.fld.toBC R' V.toBC T σ' →
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false T → T.WellFormed D Δ.toBC →
    T.shape = V.toBC.shape →
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (S.ΑK) σ' S.τk

namespace Env.DRModeG_m379B

variable {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
  {S : Env.DSite_m379B D Δ Ω i} {t : BC.Ty} {V : Value} {R : PathElems} {R' : BC.PathElems} {Α' : BC.LftSet}

/-- The node's view is well formed. -/
theorem wf (h : Env.DRModeG_m379B b D Δ Γ Ω i S t V R R' Α') :
    V.toBC.WellFormed D Δ.toBC :=
  (h.1.read_toBC h.2.1).wellFormed S.hfwf

/-- **The Dead-Right mode moves to a child** `V'` (path element `e`, BC path `S'` of `V`'s view
    `sV`): the child holds no live reservation, is forgettable at `false` (index `Α''`), has `V`'s
    shape, and every forgettable, well-formed, same-shape replacement of the child gives a
    forgettable, well-formed, same-shape replacement of `V`. -/
theorem child (h : Env.DRModeG_m379B b D Δ Γ Ω i S t V R R' Α') {e : PathElem}
    {S' : BC.PathElems} {V' : Value} {sV : BC.Ty} {Α'' : BC.LftSet}
    (hc : V.childAt e = some V') (hpe : V.SLPathFP [e] S') (hnr : ¬ V'.HoldsLiveRes)
    (hN : V.toBC = sV) (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' false V'.toBC)
    (hsh : V'.toBC.shape = sV.shape)
    (hstep : ∀ T s', BC.Ty.LoanReplaceFP sV S' V'.toBC T s' →
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' false T → T.WellFormed D Δ.toBC →
      T.shape = V'.toBC.shape →
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false s' ∧ s'.WellFormed D Δ.toBC ∧
        s'.shape = sV.shape) :
    Env.DRModeG_m379B b D Δ Γ Ω i S t V' (R ++ [e]) (R' ++ S') Α'' := by
  obtain ⟨hpath, hread, -, -, hsV, hreb⟩ := h
  subst hN
  refine ⟨hpath.append_m73D hread hpe, hread.append (Read.cons_iff.mpr ⟨V', hc, .base rfl rfl⟩),
    hnr, hf, hsh.trans hsV, fun T σ' hr hT hTw hTs => ?_⟩
  obtain ⟨s₁, hr₁, hr₂⟩ := BC.Ty.LoanReplaceB_m82A.split_m69D (hpath.read_toBC hread)
    (hpe.read_toBC (Read.cons_iff.mpr ⟨V', hc, .base rfl rfl⟩)) hr
  obtain ⟨h₁, h₂, h₃⟩ := hstep T s₁ hr₁ hT hTw hTs
  exact hreb s₁ σ' hr₂ h₁ h₂ h₃

end Env.DRModeG_m379B

/-- **The Dead-Right mode has a row** (round m74D; round m82A: of kind `b`; round m89A: for any goal
    reached by the DEAD-RIGHT-F hook `hdr`), by induction on the spine path from the node
    to the landing node `u` of a hidden subject: a mutable borrow is a DEAD-RIGHT-F row (target
    `&β mut (⊥τ'_p | ⊥τ'_p)`); conditionals, fake loans and shared loans pass to the child; boxes,
    tuples and ADTs have the wrong shape; live reservations are excluded; the landing node is a
    contradiction (its loan, forgettable at `false`, is dead). -/
theorem Env.drModeG_m379B {b : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} (hs : Env.RealState_m68D D Δ Γ Ω) (S : Env.DSite_m379B D Δ Ω i)
    (hdr : Env.DRHookG_m379B b G D Δ Γ Ω i S) {a : Lifetime} {u : Value}
    (ha : a ∈ Ω.hidden)
    (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    {t : BC.Ty} (htw : t.WellFormed D Δ.toBC) (htv : t.ValidLifetimes (Env.hctx Γ Ω))
    (ht : (∃ (β : Option Lifetime) (τ_p τ_c : BC.Ty), t = .mutBorrow β τ_p τ_c ∧
        BC.LftDead (Env.hctx Γ Ω) β) ∨
      ∃ (β : Option Lifetime) (τ : BC.Ty), t = .shrBorrow β τ)
    {P : PathElems}
    (hdrAct : ∀ (V : Value) (R : PathElems) (R' : BC.PathElems) (Α' : BC.LftSet)
      (Rrest : PathElems) (π : List HStep_m61D), V.IsActNode_m379B →
      SpineToA_m363I V Rrest π u → P = S.Q ++ (R ++ Rrest) →
      Env.DRModeG_m379B b D Δ Γ Ω i S t V R R' Α' → G) :
    ∀ {V : Value} {Rrest : PathElems} {π : List HStep_m61D}, SpineToA_m363I V Rrest π u →
      ∀ {R : PathElems} {R' : BC.PathElems} {Α' : BC.LftSet}, P = S.Q ++ (R ++ Rrest) →
      Env.DRModeG_m379B b D Δ Γ Ω i S t V R R' Α' → G := by
  have hD : D.WellFormed := hs.1.declsWf
  have ht' : (∃ (β : Option Lifetime) (τ_p τ_c : BC.Ty), t = .mutBorrow β τ_p τ_c) ∨
      ∃ (β : Option Lifetime) (τ : BC.Ty), t = .shrBorrow β τ :=
    ht.imp (fun ⟨β, τ_p, τ_c, h, _⟩ => ⟨β, τ_p, τ_c, h⟩) id
  intro V Rrest π hsp
  induction hsp with
  | nil =>
      intro R R' Α' hP h
      have hVwf := h.wf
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
      intro R R' Α' hP h
      exact (shape_contra_m74D ht' h.2.2.2.2.1 (by simp [Value.toBC, BC.Ty.shape])
        (by simp [Value.toBC, BC.Ty.shape])).elim
  | tuple _ _ _ =>
      intro R R' Α' hP h
      exact (shape_contra_m74D ht' h.2.2.2.2.1 (by simp [Value.toBC, BC.Ty.shape])
        (by simp [Value.toBC, BC.Ty.shape])).elim
  | variants _ _ _ =>
      intro R R' Α' hP h
      exact (shape_contra_m74D ht' h.2.2.2.2.1 (by simp [Value.toBC, BC.Ty.shape])
        (by simp [Value.toBC, BC.Ty.shape])).elim
  | @adt T n c hd τs vs ηs φ k w _ R₁ π₁ _ _ _ =>
      intro R R' Α' hP h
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
      intro R R' Α' hP h
      exact (h.2.2.1 (by simp [Value.HoldsLiveRes])).elim
  | arl hsub _ =>
      intro R R' Α' hP h
      refine hdrAct _ R R' Α' _ _ ?_ (.arl hsub) hP h
      trivial
  | arb hsub _ =>
      intro R R' Α' hP h
      refine hdrAct _ R R' Α' _ _ ?_ (.arb hsub) hP h
      trivial
  | @mutBorrow ℓ α₀ α τp0 τp w _ R₁ π₁ _ _ =>
      intro R R' Α' hP h
      have hVwf := h.wf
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
      intro R R' Α' hP h
      have hVwf := h.wf
      obtain ⟨-, -, hnr, hf, -, -⟩ := id h
      simp only [Value.toBC] at hf hVwf
      have hh := hf.forgetHead hD hVwf
      simp only [BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hh
      obtain ⟨hda | hda, hfw, -⟩ := hh
      · cases hda
      · obtain ⟨-, hcl⟩ := BC.Ty.WellFormed.mutLoan_iff.mp hVwf
        refine ih hend hdrAct (by rw [hP]; simp) (h.child (sV := .mutLoan a₁ w.toBC) rfl (.fakeMutLoan .nil)
          (by simpa [Value.HoldsLiveRes] using hnr) (by simp only [Value.toBC]) hfw
          (by simp [BC.Ty.shape]) (fun T s' hr hT hTw hTs => ?_))
        cases hr with
        | mutLoan hr' =>
            rw [hr'.nil_inv_m73D]
            exact ⟨.mutLoan rfl hT (.inr hda), BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hTw, hcl⟩,
              by simpa only [BC.Ty.shape] using hTs⟩
  | @shrLoan vis ℓ a₁ w _ R₁ π₁ _ ih =>
      intro R R' Α' hP h
      have hVwf := h.wf
      obtain ⟨-, -, hnr, hf, -, -⟩ := id h
      have hnr' : ¬ w.HoldsLiveRes := by simpa [Value.HoldsLiveRes] using hnr
      cases vis with
      | true =>
          simp only [Value.toBC] at hf hVwf
          have hh := hf.forgetHead hD hVwf
          simp only [BC.ForgetHead, BC.LftVar.toFree?_bind_free] at hh
          obtain ⟨hside, hfw, -⟩ := hh
          obtain ⟨-, hcl⟩ := BC.Ty.WellFormed.shrLoan_iff.mp hVwf
          refine ih hend hdrAct (by rw [hP]; simp) (h.child (sV := .shrLoan a₁ w.toBC) rfl (.shrLoanVis .nil) hnr'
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
          refine ih hend hdrAct (by rw [hP]; simp) (h.child (sV := w.toBC) (S' := []) rfl (.shrLoanHid .nil) hnr'
            (by simp only [Value.toBC]) hf rfl (fun T s' hr hT hTw hTs => ?_))
          rw [hr.nil_inv_m73D]
          exact ⟨hT, hTw, hTs⟩
  | @ite s b w τ₀ τ _ R₁ π₁ _ ih =>
      intro R R' Α' hP h
      have hVwf := h.wf
      obtain ⟨-, -, hnr, hf, -, -⟩ := id h
      have hnr' : ¬ w.HoldsLiveRes := by simpa [Value.HoldsLiveRes] using hnr
      cases b with
      | true =>
          simp only [Value.toBC, ↓reduceIte] at hf hVwf
          have hh := hf.forgetHead hD hVwf
          simp only [BC.ForgetHead] at hh
          obtain ⟨hf0, hf1⟩ := hh
          obtain ⟨hc01, -, hw1⟩ := BC.Ty.WellFormed.ifThenElse_iff.mp hVwf
          refine ih hend hdrAct (by rw [hP]; simp) (h.child (sV := .ifThenElse s w.toBC τ) rfl (.iteT .nil) hnr'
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
          refine ih hend hdrAct (by rw [hP]; simp) (h.child (sV := .ifThenElse s τ w.toBC) rfl (.iteF .nil) hnr'
            (by simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]) hf1
            (by simpa only [BC.Ty.shape] using hc01.toShape.symm)
            (fun T s' hr hT hTw hTs => ?_))
          cases hr with
          | ite1 hr' =>
              rw [hr'.nil_inv_m73D]
              exact ⟨.ifThenElse rfl hf0 hT, BC.Ty.WellFormed.ifThenElse_iff.mpr
                ⟨BC.Compat.ofShape hw0 hTw (hc01.toShape.trans hTs.symm), hw0, hTw⟩,
                by simp only [BC.Ty.shape]⟩

/-- **The open case `drOther` holds** (round m74D; round m82A: at a state of kind `b`; round m89A: of
    kind `(b, c)`, for any goal reached by the DEAD-RIGHT-F hook, the path on the root's folded spine; the field `drOther` of `Env.DropOpen_m73D`
    for a hidden, unlanded subject): a conditional related to a dead borrow type by Dead-Right
    starts the Dead-Right mode (its view is forgettable and of the target's shape; any
    forgettable, well-formed, same-shape replacement is again related by Dead-Right and the
    field re-checks through the descent's abstract rebuild). -/
theorem Env.drOtherG_m379B {b : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} (hs : Env.RealState_m68D D Δ Γ Ω) (S : Env.DSite_m379B D Δ Ω i)
    (hdr : Env.DRHookG_m379B b G D Δ Γ Ω i S)
    {P : PathElems} {a : Lifetime} {u : Value} (ha : a ∈ Ω.hidden)
    (hspP : S.root.FoldedSpineAlong P) (hun : u.LandNode_m62D a)
    (hdrAct : ∀ (t : BC.Ty) (V : Value) (R : PathElems) (R' : BC.PathElems) (Α' : BC.LftSet)
      (Rrest : PathElems) (π : List HStep_m61D), V.IsActNode_m379B →
      SpineToA_m363I V Rrest π u → P = S.Q ++ (R ++ Rrest) →
      Env.DRModeG_m379B b D Δ Γ Ω i S t V R R' Α' → G) :
    ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
      (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
      Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' N Rrest π t Αn Γw →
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
  have hmem : (BC.Binder.named S.x, S.root) ∈ Ω.bindings := List.mem_of_getElem? S.hget
  have hrd : Read S.root P u := by
    rw [hP]
    exact S.hrd.append (hread.append hsp.read_m379B)
  have hwfu := Value.WellFormed.read_at_spine hrd (hs.1.bindingsWf _ hmem) hspP
  have hNwf : N.toBC.WellFormed D Δ.toBC :=
    (hpath.read_toBC hread).wellFormed S.hfwf
  refine Env.drModeG_m379B hs S hdr ha (fun hnl => Value.endNode_m73D hwfu hun hnl) htw htv
    (ht.imp id (fun ⟨β, τ, h, _⟩ => ⟨β, τ, h⟩)) (hdrAct t) hsp hP
    ⟨hpath, hread, hnr, hf, hc.toShape, fun T σ' hr hT hTw hTs => hreb T σ' hr ?_⟩
  have hcT : BC.Compat D T t := BC.Compat.ofShape hTw htw (hTs.trans hc.toShape)
  rcases ht with ⟨β, τ_p, τ_c, rfl, hd⟩ | ⟨β, τ, rfl, hd⟩
  · exact .mutBorrowDeadRight rfl hd hT (BC.Ty.WellFormed.mutBorrow_iff.mp htw).1 hcT
  · exact .shrBorrowDeadRight rfl hd hT hcT
/-- **The open case `vmlSelf` is vacuous** (round m74D; round m82A: at a state of kind `b`, no
    `⊥` closure needed; round m89A: of kind `(b, c)`, any goal, the path on the root's folded spine; the field `vmlSelf` of
    `Env.DropOpen_m73D` for an unlanded subject): at the landing node itself, the descent's
    target does not reflect the subject's lifetime along the empty path, while the node's own
    view is a type-level loan of a lifetime `≥ a` (or `a` is dead), which every supertype reflects
    unless it starts with `⊥` (`loanReflect_m74D`), and the `⊥` closure of the state excludes
    that. So no wrap of a virtual loan that is itself the subject is ever needed. -/
theorem Env.vmlSelfG_m379B {b : Bool} {G : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} (hs : Env.RealState_m68D D Δ Γ Ω) (S : Env.DSite_m379B D Δ Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} (hspP : S.root.FoldedSpineAlong P) (hun : u.LandNode_m62D a) :
    ∀ (R : PathElems) (R' : BC.PathElems) (π : List HStep_m61D) (Αn : BC.LftSet)
      (Γw : BC.LftCtx) (ρ : Lifetime) (τ' : BC.Ty),
      Env.DescStateG_m379B b false D Δ Γ Ω i S P a u R R' u [] π (.mutLoan (some ρ) τ') Αn Γw →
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
  have hmem : (BC.Binder.named S.x, S.root) ∈ Ω.bindings := List.mem_of_getElem? S.hget
  have hrd : Read S.root P (.virtualMutLoan α₀ α v τ_f τs) := by
    rw [hP]
    exact S.hrd.append (hread.append hsp.read_m379B)
  have hπ : π = [] := by
    cases hsp
    rfl
  subst hπ
  have hwfu := Value.WellFormed.read_at_spine hrd (hs.1.bindingsWf _ hmem) hspP
  have hNwf : (Value.virtualMutLoan α₀ α v τ_f τs).toBC.WellFormed D Δ.toBC :=
    (hpath.read_toBC hread).wellFormed S.hfwf
  rcases Value.endNode_m73D hwfu hun (fun h => hnr h.holds) with hd | ⟨b, X, hu, hab⟩
  · exact hns ⟨Γw, _, .nil, hle.lftDead hd⟩
  · rw [hu] at hsub hNwf
    exact loanReflect_m74D hs.1.declsWf hNwf _ _ rfl _ Γw Αn hsub hab hle hns


/-! ## The fold site is a site -/

/-- **A fold site is a descent site** (`Q = Q₀ ++ [.field k]`, the declared field type at the
    fold's index). -/
noncomputable def Env.FoldSite_m73D.toDSite_m379B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) :
    Env.DSite_m379B D Δ Ω i where
  x := F.x
  root := F.root
  Q := F.Q₀ ++ [.field F.k]
  fld := F.fld
  τk := F.τk
  ΑK := F.ΑD Δ Γ
  ΑV := F.ΑK Γ
  hcur := F.hcur
  hget := F.hget
  hQ := by
    have h : (Value.adt F.T F.n false (some (F.αs, F.θ₀)) F.τs F.vs F.ηs none F.φ).FoldedSpineAlong
        [.field F.k] :=
      show ∃ v, F.vs[F.k]? = some v ∧ v.FoldedSpineAlong [] from
        ⟨F.fld, List.getElem?_eq_getElem F.hk, trivial⟩
    exact (Value.FoldedSpineAlong.append_iff_tuD F.hrK).mpr ⟨F.hQ, h⟩
  hrd := F.hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem F.hk) rfl (.base rfl rfl))
  hfwf := Env.field_toBC_wf_m69D hs.1 F.hget F.hQ F.hrK F.hk

/-- **Round m89A's state at a fold site is the site state** of `Env.FoldSite_m73D.toDSite_m379B`
    (the rest is a `SpineToA` path: `SpineTo_m62D.toA_m363I`). -/
theorem Env.DescStateC_m89A.toG_m379B {b c : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} (hs : Env.RealState_m68D D Δ Γ Ω) {F : Env.FoldSite_m73D D Ω i} {P : PathElems}
    {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {N : Value}
    {Rrest : PathElems} {π : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (h : Env.DescStateC_m89A b c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw) :
    Env.DescStateG_m379B b c D Δ Γ Ω i (F.toDSite_m379B hs) P a u R R' N Rrest π t Αn Γw := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨h1, h2, by rw [h3]; simp [Env.FoldSite_m73D.toDSite_m379B], h4.toA_m363I, h5, h6, h7, h8,
    h9, h10, h11, h12⟩

end BorrowCheck.LLBCA

end
