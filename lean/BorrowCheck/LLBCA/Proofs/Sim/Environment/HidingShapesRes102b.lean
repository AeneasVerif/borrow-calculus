module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesRes102
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesResInCong

@[expose] public section

/-! # `congIn` of either kind: the descent inside reserved content, closed (round m102D, task 1)

`reports/bc3-wD-m102.md`. The open case `congIn` of the reservation mode
(`Env.ResOpenB_m102D`, `HidingShapesRes102.lean`) — Subtype-ReservedLoan congruence at a live
reservation with the subject inside the content — is closed here for both kinds, for any goal `G`
reached by the rows of both kinds:

* **content entry / content state of kind `b`** (`Env.contentEntryB_m102D`,
  `Env.contentStateB_m102D`): round m82A's `Env.contentEntry_m82A` / `Env.contentState_m82A` (kind
  `false`) at either kind — the content's view reflects the subject (then the content is a descent
  state of kind `(true, false)`), or there is an innermost fold drop strictly inside the content;
* **the content descent** (`Env.contentDescent_m102D`): every state of kind `(true, false)` gives
  `G`, by round m102D's `Env.descendCI_m102D`; a node holding a live reservation is the reservation
  mode of kind `true` (`Env.resDescendB_m102D`), whose `congIn` re-enters the content descent at a
  strictly shorter rest (the induction hypothesis) or is a deeper drop (`hdeep`). The open parts
  left are the fields of `Env.ContentOpenL_m102D` (`fold`, `bot` at kind `true`; `act` of kind
  `true`) and `hdeep`, asked only below a bound on the rest of the path (the callers answer it by
  their own induction);
* **the reservation mode of kind `false` with `congIn` closed** (`Env.resFalse_m102D`): the open
  case `res` of the promise descent (`Env.PromOpen_m89A.res`, `Env.FoldOpen_m97D.res`) and of the
  hidden descent, up to the content's open parts, `act` of kind `false` and `hdeep`. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## Content entry and content state of either kind -/

/-- **Content entry of kind `b`** (round m82A's `Env.contentEntry_m82A` at either kind). -/
theorem Env.contentEntryB_m102D {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) {F : Env.FoldSite_m73D D Ω i} {P : PathElems}
    {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_l : List BC.Ty} {v_c : Value} {vis : Bool}
    {R₁ : PathElems} {π₁ : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R'
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) (.loan :: R₁) (.res β :: π₁) t Αn Γw)
    (hsp : SpineTo_m62D v_c R₁ π₁ u) (hun : u.LandNode_m62D a) :
    (Sees_m61D D Γw v_c.toBC π₁ (some a) ∧ Value.NoDropBelow_m76D D Γw v_c R₁ u a) ∨
      Value.FoldDropIn_m76D D Δ (Env.hctx Γ Ω) Γw v_c R₁ u a := by
  have hD : D.WellFormed := hs.1.declsWf
  obtain ⟨Α, hwfN⟩ := hst.nodeWf hs
  obtain ⟨-, -, -, hwfc, -⟩ := hwfN
  obtain ⟨hpath, hread, -, -, -, -, -, -, hle, -⟩ := hst
  have hmem : (BC.Binder.named F.x, F.root) ∈ Ω.bindings := List.mem_of_getElem? F.hget
  have hah : F.root.AnchorsHidden := hs.2.1.2.2.2 _ F.root hmem
  have hrd : Read F.root (F.Q₀ ++ .field F.k :: (R ++ [.loan])) v_c :=
    F.hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem F.hk) rfl
      (hread.append (Read.cons_iff.mpr ⟨v_c, rfl, .base rfl rfl⟩)))
  have hbR : PathElem.bot ∉ R :=
    (Value.LoanSpineAlong.foldedSpine R hpath.loanSpine).var_bot_not_mem.2
  have hb : PathElem.bot ∉ F.Q₀ ++ .field F.k :: (R ++ [.loan]) := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨F.hQ.var_bot_not_mem.2, hbR, List.not_mem_nil⟩
  exact hsp.seesOrDropIn_m76D hD hun hwfc (hah.read_m82A hb hrd) hle

/-- **The content is a descent state of kind `(true, false)`** (round m82A's
    `Env.contentState_m82A` from a state of either kind). -/
theorem Env.contentStateB_m102D {b : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {F : Env.FoldSite_m73D D Ω i} {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems}
    {R' : BC.PathElems} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f : BC.Ty} {τs_l : List BC.Ty} {v_c : Value} {vis : Bool} {R₁ : PathElems}
    {π₁ : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    {α' β' : Option Lifetime} {τ'_p τ'_c τ'_f : BC.Ty}
    (hst : Env.ResStateB_m102D b D Δ Γ Ω i F P a u R R'
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) (.loan :: R₁) (.res β :: π₁) t Αn Γw)
    (hsp : SpineTo_m62D v_c R₁ π₁ u) (ht : t = .resLoan α' τ'_p τ'_c β' τ'_f)
    (hge : BC.LftGe (Env.hctx Γ Ω) α α') (hle' : BC.LftLe (Env.hctx Γ Ω) β β')
    (hp : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ τ'_p τ_p)
    (hc : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn)
      v_c.toBC τ'_c)
    (hf : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (latestFuture τ_f τs_l) τ'_f)
    (hwp : τ'_p.WellFormed D Δ.toBC) (hse : Sees_m61D D Γw v_c.toBC π₁ (some a)) :
    Env.DescStateC_m89A true false D Δ Γ Ω i F P a u (R ++ [.loan]) (R' ++ [.loan]) v_c R₁ π₁
      τ'_c (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn) Γw := by
  obtain ⟨hpath, hread, hP, -, -, hreb, htw, htv, hle, -, hns⟩ := hst
  subst ht
  obtain ⟨-, -, -, hwc, -, -, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp htw
  obtain ⟨-, -, -, hcv, -⟩ := BC.Ty.ValidLifetimes_resLoan.mp htv
  refine ⟨Value.SLPathR_m82A.append hpath.toR hread (.resLoan .nil),
    hread.append (Read.cons_iff.mpr ⟨v_c, rfl, .base rfl rfl⟩), by rw [hP]; simp, hsp, hc,
    fun w σ' hr hw => ?_, hwc, hcv, hle, hse,
    fun ⟨Γe, τe, hwk, hd⟩ => hns ⟨Γe, τe,
      .resCur (BC.LftVar.monadLift_eq_ofOpt β') (hle.lftLe hle') hwk, hd⟩, trivial⟩
  obtain ⟨σ₁, hr₁, hr₂⟩ := BC.Ty.LoanReplaceR_m82A.split
    (Value.SLPathR_m82A.read_toBC hpath.toR hread) hr
  have hr₂' : BC.Ty.LoanReplaceB_m82A b F.fld.toBC R'
      (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).toBC σ₁ σ' := by
    cases b with
    | false => exact BC.Ty.LoanReplaceR_m82A.toFP (hpath.read_toBC hread) hr₂
    | true => exact hr₂
  simp only [Value.toBC] at hr₁
  cases hr₁ with
  | resCur hr₁' =>
      rw [hr₁'.nil_inv] at hr₂'
      exact hreb _ σ' hr₂' (.resLoan rfl rfl hge hle' hp hw hf hwp)

/-! ## The open parts of the content descent -/

/-- Proof-only (round m102D): **the field `act` of the reservation mode of kind `b`** as a
    proposition (Subtype-ReservedLoan-Activate at a non-empty filtered index; the field `act` of
    `Env.ResOpenB_m102D`). -/
def Env.ActOpen_m102D (b : Bool) (G : Prop) (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω : Env) (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value) :
    Prop :=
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
    BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn ≠ ∅ → G

/-- Proof-only (round m102D): **the open parts of the content descent** (kind `(true, false)`)
    for the goal `G` — what is left of round m82A's `Env.ContentOpen_m82A` once its `res` is the
    reservation mode of kind `true` (closed here):
    * `fold` — a nested folded ADT inside reserved content (closed in round m104D by the joint
      induction `Env.foldResAll_m104D`, which asks it in the bounded form
      `Env.ContentOpenLB_m104D`);
    * `bot` — Subtype-Bot at a content node (the `⊥` row inside reserved content: needs a
      reserved-content twin of `Env.botWrapAt_m79C` and the index fact of round m89A);
    * `act` — the field `act` of the reservation mode of kind `true` (index question). -/
structure Env.ContentOpenL_m102D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value)
    (G : Prop) : Prop where
  fold : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescStateC_m89A true false D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw →
    (∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
      (ηs : List Lifetime) (φ : Bool), N = .adt T n false hd τs vs ηs none φ) → G
  bot : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (τ_b : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescStateC_m89A true false D Δ Γ Ω i F P a u R R' N Rrest π (.bot τ_b) Αn Γw →
    ¬ N.HoldsLiveRes → BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC →
    BC.Compat D τ_b N.toBC → τ_b.WellFormed D Δ.toBC → G
  act : Env.ActOpen_m102D true G D Δ Γ Ω i F P a u

/-- Proof-only (round m104D): **the open parts of the content descent with a bounded `fold`**:
    `Env.ContentOpenL_m102D` whose field `fold` is only asked at content states whose rest of
    the path is at most `B` (what an induction on the rest of the path can answer; round
    m104D's joint induction `Env.foldResAll_m104D` answers it below its own bound). -/
structure Env.ContentOpenLB_m104D (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (i : Nat) (F : Env.FoldSite_m73D D Ω i) (P : PathElems) (a : Lifetime) (u : Value)
    (G : Prop) (B : Nat) : Prop where
  fold : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx), Rrest.length ≤ B →
    Env.DescStateC_m89A true false D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw →
    (∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
      (ηs : List Lifetime) (φ : Bool), N = .adt T n false hd τs vs ηs none φ) → G
  bot : ∀ (R : PathElems) (R' : BC.PathElems) (N : Value) (Rrest : PathElems)
    (π : List HStep_m61D) (τ_b : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx),
    Env.DescStateC_m89A true false D Δ Γ Ω i F P a u R R' N Rrest π (.bot τ_b) Αn Γw →
    ¬ N.HoldsLiveRes → BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Αn false N.toBC →
    BC.Compat D τ_b N.toBC → τ_b.WellFormed D Δ.toBC → G
  act : Env.ActOpen_m102D true G D Δ Γ Ω i F P a u

/-- The unbounded open parts give the bounded ones at every bound. -/
theorem Env.ContentOpenL_m102D.toLB_m104D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {F : Env.FoldSite_m73D D Ω i} {P : PathElems} {a : Lifetime} {u : Value} {G : Prop}
    (h : Env.ContentOpenL_m102D D Δ Γ Ω i F P a u G) (B : Nat) :
    Env.ContentOpenLB_m104D D Δ Γ Ω i F P a u G B :=
  ⟨fun R R' N Rrest π t Αn Γw _ hst hN => h.fold R R' N Rrest π t Αn Γw hst hN, h.bot, h.act⟩

/-- **The hooks of the content descent** for a goal reached by the rows of kind `true`: `dr` and
    `wrap` are round m82A's twin rows, `vmlSelf` / `drOther` round m89A's generic proofs, `bot`
    the open field. -/
theorem Env.contentHooks_m102D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {G : Prop}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} (hG : Env.GoalB_m82A true D Δ Γ Ω → G) (ha : a ∈ Ω.hidden)
    (hspP : F.root.FoldedSpineAlong P) (hun : u.LandNode_m62D a)
    {B : Nat} (hO : Env.ContentOpenLB_m104D D Δ Γ Ω i F P a u G B) :
    Env.DescHooks_m102D true false G D Δ Γ Ω i F P a u := by
  have hdr : Env.DRHook_m89A true G D Δ Γ Ω i F :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ hpath hread hβ hτw hτv hfB hcomp hreb =>
      hG (Env.descRowDR0C_m89A (b := true) hs F hpath hread hβ hτw hτv hfB hcomp hreb)
  exact ⟨hdr,
    fun _ _ _ _ _ _ hpath hread _ hρ hkill hfN hreb hop =>
      hG (Env.descRowWrapB_m82A hs F hpath hread hρ hkill hfN hreb hop),
    Env.vmlSelfC_m89A hs F hspP hun, Env.drOtherC_m89A hs F hdr ha hspP hun, fun _ => hO.bot⟩

/-! ## The content descent -/

/-- Round m392B: `Env.contentDescentB_m104D` with the guard `κ` (see `Env.WrapGoalA_m392B`). -/
theorem Env.contentDescentBK_m392B {κ : Prop} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {G : Prop}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} (hG : Env.GoalB_m82A true D Δ Γ Ω → G) (ha : a ∈ Ω.hidden)
    (hspP : F.root.FoldedSpineAlong P) (harl : κ → ¬ F.root.InArlArbContent P)
    (hGA : Env.WrapGoalA_m392B κ D Δ Γ Ω G)
    (hun : u.LandNode_m62D a) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    (B : Nat) (hO : Env.ContentOpenLB_m104D D Δ Γ Ω i F P a u G B)
    (hdeep : ∀ (Γw : BC.LftCtx) (Rc R₁ : PathElems) (v_c : Value), R₁.length < B →
      Read F.fld Rc v_c → P = F.Q₀ ++ .field F.k :: (Rc ++ R₁) →
      Value.FoldDropIn_m76D D Δ (Env.hctx Γ Ω) Γw v_c R₁ u a → G) :
    ∀ (m : Nat) (Rrest : PathElems), Rrest.length = m → m ≤ B → ∀ (sz : Nat) (t : BC.Ty),
      sizeOf t = sz → Env.DescIHC_m89A true false G D Δ Γ Ω i F P a u Rrest t :=
  Env.descendCIK_m392B hs F (Env.contentHooks_m102D hs F hG ha hspP hun hO) B
    (fun R R' N Rrest π t Αn Γw hB _ hst hN => hO.fold R R' N Rrest π t Αn Γw hB hst hN)
    (fun R R' N Rrest π t Αn Γw hB ih hst hh =>
      Env.resDescendBK_m392B (b := true) (B := Rrest.length) hs F hG
        ⟨fun R₂ R₂' R₁ π₁ t₂ Αn₂ Γw₂ ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l α' β' τ'_p τ'_c τ'_f hst₂
            hlt hsp ht hge hle' hp hc hf hwp => by
            have hread : Read F.fld (R₂ ++ [.loan]) v_c :=
              hst₂.2.1.append (Read.cons_iff.mpr ⟨v_c, rfl, .base rfl rfl⟩)
            have hP : P = F.Q₀ ++ .field F.k :: ((R₂ ++ [.loan]) ++ R₁) := by
              rw [hst₂.2.2.1]
              simp
            rcases Env.contentEntryB_m102D hs hst₂ hsp hun with ⟨hse, -⟩ | hdrop
            · exact ih R₁ hlt τ'_c (R₂ ++ [.loan]) (R₂' ++ [.loan]) v_c π₁ _ Γw₂
                (Env.contentStateB_m102D hst₂ hsp ht hge hle' hp hc hf hwp hse)
            · exact hdeep Γw₂ (R₂ ++ [.loan]) R₁ v_c (by omega) hread hP hdrop,
          hO.act⟩
        hspP harl hGA hun _ Rrest rfl le_rfl _ t rfl R R' N π Αn Γw hst.toResB_m102D hh)
    hspP harl hGA hun hend

/-- **The content descent** (round m102D; round m104D: with the bounded open parts): every descent
    state of kind `(true, false)` (a node of reserved content on the subject's path) whose rest is
    at most `B` gives the goal `G`, from the open parts `Env.ContentOpenLB_m104D` at `B` and the deeper-drop case `hdeep` (an innermost fold drop
    strictly inside the field, with rest shorter than `B`). Round m102D's
    `Env.descendCI_m102D`; a node holding a live reservation is the reservation mode of kind
    `true` (`Env.resDescendB_m102D`), whose `congIn` is content entry (`Env.contentEntryB_m102D`)
    then this descent at a strictly shorter rest (induction hypothesis), or a deeper drop. -/
theorem Env.contentDescentB_m104D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {G : Prop}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} (hG : Env.GoalB_m82A true D Δ Γ Ω → G) (ha : a ∈ Ω.hidden)
    (hspP : F.root.FoldedSpineAlong P) (harl : ¬ F.root.InArlArbContent P)
    (hun : u.LandNode_m62D a) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    (B : Nat) (hO : Env.ContentOpenLB_m104D D Δ Γ Ω i F P a u G B)
    (hdeep : ∀ (Γw : BC.LftCtx) (Rc R₁ : PathElems) (v_c : Value), R₁.length < B →
      Read F.fld Rc v_c → P = F.Q₀ ++ .field F.k :: (Rc ++ R₁) →
      Value.FoldDropIn_m76D D Δ (Env.hctx Γ Ω) Γw v_c R₁ u a → G) :
    ∀ (m : Nat) (Rrest : PathElems), Rrest.length = m → m ≤ B → ∀ (sz : Nat) (t : BC.Ty),
      sizeOf t = sz → Env.DescIHC_m89A true false G D Δ Γ Ω i F P a u Rrest t :=
  Env.contentDescentBK_m392B hs F hG ha hspP (fun _ => harl) Env.WrapGoalA_m392B.ofTrue hun hend B
    hO hdeep

/-- **The content descent** (round m102D; the unbounded instance of
    `Env.contentDescentB_m104D`): every descent state of kind `(true, false)` (a node of
    reserved content on the subject's path) whose rest is at most `B` gives the goal `G`, from the
    open parts `Env.ContentOpenL_m102D` and the deeper-drop case `hdeep` (an innermost fold drop
    strictly inside the field, with rest shorter than `B`). Round m102D's
    `Env.descendCI_m102D`; a node holding a live reservation is the reservation mode of kind
    `true` (`Env.resDescendB_m102D`), whose `congIn` is content entry (`Env.contentEntryB_m102D`)
    then this descent at a strictly shorter rest (induction hypothesis), or a deeper drop. -/
theorem Env.contentDescent_m102D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {G : Prop}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} (hG : Env.GoalB_m82A true D Δ Γ Ω → G) (ha : a ∈ Ω.hidden)
    (hspP : F.root.FoldedSpineAlong P) (harl : ¬ F.root.InArlArbContent P)
    (hun : u.LandNode_m62D a) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    (hO : Env.ContentOpenL_m102D D Δ Γ Ω i F P a u G) (B : Nat)
    (hdeep : ∀ (Γw : BC.LftCtx) (Rc R₁ : PathElems) (v_c : Value), R₁.length < B →
      Read F.fld Rc v_c → P = F.Q₀ ++ .field F.k :: (Rc ++ R₁) →
      Value.FoldDropIn_m76D D Δ (Env.hctx Γ Ω) Γw v_c R₁ u a → G) :
    ∀ (m : Nat) (Rrest : PathElems), Rrest.length = m → m ≤ B → ∀ (sz : Nat) (t : BC.Ty),
      sizeOf t = sz → Env.DescIHC_m89A true false G D Δ Γ Ω i F P a u Rrest t :=
  Env.contentDescentB_m104D hs F hG ha hspP harl hun hend B (hO.toLB_m104D B) hdeep

/-! ## The reservation mode of kind `false` with `congIn` closed -/

/-- Round m392B: `Env.resFalseB_m104D` with the guard `κ` (see `Env.WrapGoalA_m392B`). -/
theorem Env.resFalseBK_m392B {κ : Prop} {c : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {G : Prop} (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} (hG : Env.RowAt_m73D D Δ Γ Ω → G)
    (hGR : Env.RowAtR_m82A D Δ Γ Ω → G) (ha : a ∈ Ω.hidden)
    (hspP : F.root.FoldedSpineAlong P) (harl : κ → ¬ F.root.InArlArbContent P)
    (hGA : Env.WrapGoalA_m392B κ D Δ Γ Ω G)
    (hun : u.LandNode_m62D a) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    (hact : Env.ActOpen_m102D false G D Δ Γ Ω i F P a u)
    {R : PathElems} {R' : BC.PathElems} {N : Value} {Rrest : PathElems} {π : List HStep_m61D}
    {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateC_m89A false c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (hh : N.HoldsLiveRes)
    (hO : ∀ B, B < Rrest.length → Env.ContentOpenLB_m104D D Δ Γ Ω i F P a u G B)
    (hdeep : ∀ (Γw : BC.LftCtx) (Rc R₁ : PathElems) (v_c : Value), R₁.length < Rrest.length →
      Read F.fld Rc v_c → P = F.Q₀ ++ .field F.k :: (Rc ++ R₁) →
      Value.FoldDropIn_m76D D Δ (Env.hctx Γ Ω) Γw v_c R₁ u a → G) : G :=
  Env.resDescendBK_m392B (b := false) (B := Rrest.length) hs F hG
    ⟨fun R₂ R₂' R₁ π₁ t₂ Αn₂ Γw₂ ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l α' β' τ'_p τ'_c τ'_f hst₂
        hlt hsp ht hge hle' hp hc hf hwp => by
        have hread : Read F.fld (R₂ ++ [.loan]) v_c :=
          hst₂.2.1.append (Read.cons_iff.mpr ⟨v_c, rfl, .base rfl rfl⟩)
        have hP : P = F.Q₀ ++ .field F.k :: ((R₂ ++ [.loan]) ++ R₁) := by
          rw [hst₂.2.2.1]
          simp
        rcases Env.contentEntryB_m102D hs hst₂ hsp hun with ⟨hse, -⟩ | hdrop
        · exact Env.contentDescentBK_m392B hs F (fun h => h.elim hG hGR) ha hspP harl hGA hun hend
            R₁.length (hO R₁.length hlt) (fun Γw' Rc R₁' v' hlt' => hdeep Γw' Rc R₁' v' (by omega))
            _ R₁ rfl le_rfl
            _ τ'_c rfl (R₂ ++ [.loan]) (R₂' ++ [.loan]) v_c π₁ _ Γw₂
            (Env.contentStateB_m102D hst₂ hsp ht hge hle' hp hc hf hwp hse)
        · exact hdeep Γw₂ (R₂ ++ [.loan]) R₁ v_c hlt hread hP hdrop,
      hact⟩
    hspP harl hGA hun _ Rrest rfl le_rfl _ t rfl R R' N π Αn Γw hst.toResB_m102D hh

/-- **A node holding a live reservation on the path of a descent state of kind `(false, c)`
    reaches the goal** (round m102D; round m104D: the content's open parts bounded below the
    rest of the state, `Env.ContentOpenLB_m104D`): the reservation mode of kind `false`
    (`Env.resDescendB_m102D`) with `congIn` = content entry, then the content descent
    (`Env.contentDescent_m102D`) or a deeper drop. Open parts: the content's
    (`Env.ContentOpenL_m102D`), the field `act` of kind `false`, and the deeper-drop case below the
    rest of the state. This is the field `res` of `Env.DescOpen_m89A` at kind `false` (promise
    descent: `Env.PromOpen_m89A.res`, `Env.FoldOpen_m97D.res`; hidden descent:
    `Env.DropOpen_m73D.res`) for any goal reached by the rows of both kinds. -/
theorem Env.resFalseB_m104D {c : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {G : Prop} (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} (hG : Env.RowAt_m73D D Δ Γ Ω → G)
    (hGR : Env.RowAtR_m82A D Δ Γ Ω → G) (ha : a ∈ Ω.hidden)
    (hspP : F.root.FoldedSpineAlong P) (harl : ¬ F.root.InArlArbContent P)
    (hun : u.LandNode_m62D a) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    (hact : Env.ActOpen_m102D false G D Δ Γ Ω i F P a u)
    {R : PathElems} {R' : BC.PathElems} {N : Value} {Rrest : PathElems} {π : List HStep_m61D}
    {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateC_m89A false c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (hh : N.HoldsLiveRes)
    (hO : ∀ B, B < Rrest.length → Env.ContentOpenLB_m104D D Δ Γ Ω i F P a u G B)
    (hdeep : ∀ (Γw : BC.LftCtx) (Rc R₁ : PathElems) (v_c : Value), R₁.length < Rrest.length →
      Read F.fld Rc v_c → P = F.Q₀ ++ .field F.k :: (Rc ++ R₁) →
      Value.FoldDropIn_m76D D Δ (Env.hctx Γ Ω) Γw v_c R₁ u a → G) : G :=
  Env.resFalseBK_m392B hs F hG hGR ha hspP (fun _ => harl) Env.WrapGoalA_m392B.ofTrue hun hend hact
    hst hh hO hdeep

/-- **A node holding a live reservation on the path of a descent state of kind `(false, c)`
    reaches the goal** (round m102D; the unbounded instance of `Env.resFalseB_m104D`): the reservation mode of kind `false`
    (`Env.resDescendB_m102D`) with `congIn` = content entry, then the content descent
    (`Env.contentDescent_m102D`) or a deeper drop. Open parts: the content's
    (`Env.ContentOpenL_m102D`), the field `act` of kind `false`, and the deeper-drop case below the
    rest of the state. This is the field `res` of `Env.DescOpen_m89A` at kind `false` (promise
    descent: `Env.PromOpen_m89A.res`, `Env.FoldOpen_m97D.res`; hidden descent:
    `Env.DropOpen_m73D.res`) for any goal reached by the rows of both kinds. -/
theorem Env.resFalse_m102D {c : Bool} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {G : Prop} (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} (hG : Env.RowAt_m73D D Δ Γ Ω → G)
    (hGR : Env.RowAtR_m82A D Δ Γ Ω → G) (ha : a ∈ Ω.hidden)
    (hspP : F.root.FoldedSpineAlong P) (harl : ¬ F.root.InArlArbContent P)
    (hun : u.LandNode_m62D a) (hend : ¬ u.IsLiveRes → BC.LftDead (Env.hctx Γ Ω) (some a) ∨
      ∃ (b : Option Lifetime) (X : BC.Ty), u.toBC = .mutLoan (BC.LftVar.ofOpt b) X ∧
        BC.LftLe (Env.hctx Γ Ω) (some a) b)
    (hO : Env.ContentOpenL_m102D D Δ Γ Ω i F P a u G)
    (hact : Env.ActOpen_m102D false G D Δ Γ Ω i F P a u)
    {R : PathElems} {R' : BC.PathElems} {N : Value} {Rrest : PathElems} {π : List HStep_m61D}
    {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.DescStateC_m89A false c D Δ Γ Ω i F P a u R R' N Rrest π t Αn Γw)
    (hh : N.HoldsLiveRes)
    (hdeep : ∀ (Γw : BC.LftCtx) (Rc R₁ : PathElems) (v_c : Value), R₁.length < Rrest.length →
      Read F.fld Rc v_c → P = F.Q₀ ++ .field F.k :: (Rc ++ R₁) →
      Value.FoldDropIn_m76D D Δ (Env.hctx Γ Ω) Γw v_c R₁ u a → G) : G :=
  Env.resFalseB_m104D hs F hG hGR ha hspP harl hun hend hact hst hh
    (fun B _ => hO.toLB_m104D B) hdeep

end BorrowCheck.LLBCA

end
