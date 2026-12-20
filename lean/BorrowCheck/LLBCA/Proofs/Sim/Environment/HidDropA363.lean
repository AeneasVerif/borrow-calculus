module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidDrop349
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OpenRowDefs352

@[expose] public section

/-! # V1-R3: the coverage of V1 — every hidden subject on a folded spine, activated content
INCLUDED, not chain-landed, has an innermost-site drop (round m375B)

Proof-only. Port of `Tests/M363ICoverScratch.lean` (investigator m363I, `reports/bc3-wI-m363.md`
cp. 1 / 4, kernel-checked there; reproduced by attacker m365C, `reports/bc3-wC-m365.md`: ADOPT),
unchanged up to the module header.

* `SpineToA_m363I`: `SpineTo_m62D` with activated nodes TRANSPARENT (the content of an ARL / ARB is
  entered by `.loan` and contributes no type step: the node's BC view is its stored header);
  `SpineToA_m363I.of_spine` (every folded-spine path of a value with hidden fold anchors is one —
  `HiddenWf`'s `AnchorsHidden` closes m365C's A1), `SpineTo_m62D.toA_m363I`.
* the two drops: `Value.FoldDropA_m363I` (a fold drop with a `SpineToA` path below: G1),
  `Value.ActSite_m363I`, `Value.ActDropA_m363I` (an ACTIVATED drop: at `Q₀` an ARL / ARB whose
  content's view sees the subject while the re-check target `mut_loan β τ_f` /
  `&β mut (τ_f | τ_p)` does not and passes a hiding shape), `Value.FoldDrop_m70D.toA_m363I`.
* the extended (V) `SpineToA_m363I.seesOrDropA`, `SpineToA_m363I.exFold`,
  `Env.seesHiddenLandedA_m363I`, and **the coverage lemma** `Env.coverA_m363I`
  (+ `Env.coverA_inContent_m363I`): a hidden landing subject of any named binding on the folded
  spine, activated content included, not chain-landed, lies below a `FoldDropA` or an `ActDropA`.
* V1's pass target `Env.NoHidDropCurA_m363I` (no site drop of a hidden current-frame subject),
  `.toV2` (it implies C2-FD's `Env.NoHidDropCur_m349I`), `.syn` (every hidden current-frame
  subject is off spine or chain-landed — no activated-content disjunct), `.entry` (the call-entry
  projection); V1's stored loan clause `Env.OuterNFSynA_m363I` (`outer_nf_syn` without the
  activated-content exemption) and `.toV2` (it implies the stored `Env.OuterNFSyn_m349I`).

Nothing here is read by the pass yet (V1-R5 retargets the pass's goal; V1-R6 stores the clause). -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## 1. Spine paths through activated nodes -/

/-- `SpineTo_m62D` with two more constructors: the content of an activated reserved loan / borrow
    is entered by `.loan` and contributes no type step (the node's view is its header). -/
inductive SpineToA_m363I : Value → PathElems → List HStep_m61D → Value → Prop
  | nil {v : Value} : SpineToA_m363I v [] [] v
  | box {w u : Value} {R : PathElems} {π : List HStep_m61D} :
      SpineToA_m363I w R π u → SpineToA_m363I (.box w) (.deref :: R) (.deref :: π) u
  | mutBorrow {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τp0 τp : BC.Ty} {w u : Value}
      {R : PathElems} {π : List HStep_m61D} :
      SpineToA_m363I w R π u →
      SpineToA_m363I (.mutBorrow ℓ α₀ α τp0 τp w) (.deref :: R) (.deref :: π) u
  | tuple {ws : List Value} {i : Nat} {w u : Value} {R : PathElems} {π : List HStep_m61D} :
      ws[i]? = some w → SpineToA_m363I w R π u →
      SpineToA_m363I (.tuple ws) (.field i :: R) (.field 0 [] i :: π) u
  | adt {T : String} {n : Nat} {c : Bool} {h : Option AdtHeader} {τs : List BC.Ty}
      {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat} {w u : Value} {R : PathElems}
      {π : List HStep_m61D} :
      vs[k]? = some w → SpineToA_m363I w R π u →
      SpineToA_m363I (.adt T n c h τs vs ηs none φ) (.field k :: R)
        (.field n (if c then [] else ηs.map some) k :: π) u
  /-- Merge m639: a field of a set of variants (`SpineTo_m62D.variants`). -/
  | variants {T : String} {n : Nat} {τs : List BC.Ty} {vs : List Value}
      {V : List (Option (List BC.Ty))} {k : Nat} {w u : Value} {R : PathElems}
      {π : List HStep_m61D} :
      vs[k]? = some w → SpineToA_m363I w R π u →
      SpineToA_m363I (.variants T n τs vs V) (.field k :: R) (.field n [] k :: π) u
  | fakeMutLoan {a : Option Lifetime} {w u : Value} {R : PathElems} {π : List HStep_m61D} :
      SpineToA_m363I w R π u → SpineToA_m363I (.fakeMutLoan a w) (.loan :: R) π u
  | shrLoan {vis : Bool} {ℓ : LoanId} {a : Option Lifetime} {w u : Value} {R : PathElems}
      {π : List HStep_m61D} :
      SpineToA_m363I w R π u → SpineToA_m363I (.shrLoan vis ℓ a w) (.loan :: R) π u
  | resLoan {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τp : BC.Ty} {w : Value}
      {vis : Bool} {β₀ : Lifetime} {β : Option Lifetime} {τf : BC.Ty} {τs : List BC.Ty}
      {u : Value} {R : PathElems} {π : List HStep_m61D} :
      SpineToA_m363I w R π u →
      SpineToA_m363I (.resLoan true ℓ α₀ α τp w vis β₀ β τf τs) (.loan :: R) (.res β :: π) u
  | ite {s : SymbolicId} {b : Bool} {w : Value} {τ₀ τ : BC.Ty} {u : Value} {R : PathElems}
      {π : List HStep_m61D} :
      SpineToA_m363I w R π u →
      SpineToA_m363I (.ifThenElse s b w τ₀ τ) (.ifThenElse :: R) (.branch b :: π) u
  | arl {α : Option Lifetime} {τp τc : BC.Ty} {β : Option Lifetime} {τf : BC.Ty} {w u : Value}
      {R : PathElems} {π : List HStep_m61D} :
      SpineToA_m363I w R π u →
      SpineToA_m363I (.activatedResLoan α τp τc β τf w) (.loan :: R) π u
  | arb {α : Option Lifetime} {τp : BC.Ty} {β : Option Lifetime} {τf : BC.Ty} {w u : Value}
      {R : PathElems} {π : List HStep_m61D} :
      SpineToA_m363I w R π u →
      SpineToA_m363I (.activatedResBorrow α τp β τf w) (.loan :: R) π u

/-- **A folded-spine path of a value with hidden fold anchors is a `SpineToA` path** (activated
    content allowed; `SpineTo_m62D.of_spine` without its `¬ InArlArbContent` premise). -/
theorem SpineToA_m363I.of_spine {R : PathElems} {v u : Value} (hr : Read v R u)
    (hsp : v.FoldedSpineAlong R) (hah : v.AnchorsHidden) :
    ∃ π, SpineToA_m363I v R π u := by
  induction R generalizing v with
  | nil =>
      cases hr.det (.base rfl rfl)
      exact ⟨[], .nil⟩
  | cons e R ih =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      unfold Value.FoldedSpineAlong at hsp
      split at hsp
      next heq => exact absurd heq (by simp)
      next w P heq =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simp only [Value.AnchorsHidden] at hah
          obtain ⟨π, hπ⟩ := ih hrc hsp hah
          exact ⟨_, .box hπ⟩
      next ℓ α₀ α τp0 τp w P heq =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simp only [Value.AnchorsHidden] at hah
          obtain ⟨π, hπ⟩ := ih hrc hsp hah
          exact ⟨_, .mutBorrow hπ⟩
      next ws i P heq =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          simp only [Value.childAt] at hc
          simp only [Value.AnchorsHidden] at hah
          obtain ⟨hi, hw⟩ := List.getElem?_eq_some_iff.mp hc
          have hahc : c.AnchorsHidden := hw ▸ Values.AnchorsHidden.get hah i hi
          obtain ⟨π, hπ⟩ := ih hrc
            (by obtain ⟨w, hw', hs⟩ := hsp; rw [hc] at hw'; cases hw'; exact hs) hahc
          exact ⟨_, .tuple hc hπ⟩
      next T n cb hd τs vs ηs ζ φ i P heq =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          simp only [Value.childAt] at hc
          simp only [Value.AnchorsHidden] at hah
          obtain ⟨rfl, hahs⟩ := hah
          obtain ⟨hi, hw⟩ := List.getElem?_eq_some_iff.mp hc
          have hahc : c.AnchorsHidden := hw ▸ Values.AnchorsHidden.get hahs i hi
          obtain ⟨π, hπ⟩ := ih hrc
            (by obtain ⟨w, hw', hs⟩ := hsp; rw [hc] at hw'; cases hw'; exact hs) hahc
          exact ⟨_, .adt hc hπ⟩
      next T n τs vs V i P heq =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          simp only [Value.childAt] at hc
          simp only [Value.AnchorsHidden] at hah
          obtain ⟨hi, hw⟩ := List.getElem?_eq_some_iff.mp hc
          have hahc : c.AnchorsHidden := hw ▸ Values.AnchorsHidden.get hah i hi
          obtain ⟨π, hπ⟩ := ih hrc
            (by obtain ⟨w, hw', hs⟩ := hsp; rw [hc] at hw'; cases hw'; exact hs) hahc
          exact ⟨_, .variants hc hπ⟩
      next α w P heq =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simp only [Value.AnchorsHidden] at hah
          obtain ⟨π, hπ⟩ := ih hrc hsp hah
          exact ⟨_, .fakeMutLoan hπ⟩
      next vis ℓ α w P heq =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simp only [Value.AnchorsHidden] at hah
          obtain ⟨π, hπ⟩ := ih hrc hsp hah
          exact ⟨_, .shrLoan hπ⟩
      next ℓ α₀ α τp w vis β₀ β τf τs P heq =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simp only [Value.AnchorsHidden] at hah
          obtain ⟨π, hπ⟩ := ih hrc hsp hah
          exact ⟨_, .resLoan hπ⟩
      next α τp τc β τf w P heq =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simp only [Value.AnchorsHidden] at hah
          obtain ⟨π, hπ⟩ := ih hrc hsp hah
          exact ⟨_, .arl hπ⟩
      next α τp β τf w P heq =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simp only [Value.AnchorsHidden] at hah
          obtain ⟨π, hπ⟩ := ih hrc hsp hah
          exact ⟨_, .arb hπ⟩
      next s b w τ₀ τ P heq =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simp only [Value.AnchorsHidden] at hah
          obtain ⟨π, hπ⟩ := ih hrc hsp hah
          exact ⟨_, .ite hπ⟩
      next => exact hsp.elim

/-! ## 2. The two drops -/

/-- `Value.FoldDrop_m70D` with a `SpineToA` path below the fold (the subject may lie in
    activated content inside the field: G1). -/
def Value.FoldDropA_m363I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γw : BC.LftCtx) (v : Value)
    (R : PathElems) (u : Value) (a : Lifetime) : Prop :=
  ∃ (Q₀ : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (k : Nat)
    (hk : k < vs.length) (R' : PathElems) (π' : List HStep_m61D) (T_d : BC.TypeDecl)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) (Γk : BC.LftCtx)
    (Α' : BC.LftSet),
    R = Q₀ ++ .field k :: R' ∧
    Read v Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    SpineToA_m363I vs[k] R' π' u ∧ D.HasTypeDecl T T_d ∧
    BC.Ctx.Le Γ Γk ∧ BC.Ctx.Le Γw Γk ∧
    BC.Subtype D Δ.toBC Γ Α' vs[k].toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
    Sees_m61D D Γk vs[k].toBC π' (some a) ∧
    ¬ Sees_m61D D Γk (T_d.fieldTypesExists n αs τs (ηs.map some))[k] π' (some a) ∧
    HidAt_m61D D Γk (T_d.fieldTypesExists n αs τs (ηs.map some))[k] π'

/-- **An activated site**: `N` is an activated reserved loan (resp. borrow) with content `c`;
    `τt` is the re-check target of its content (`Value.WellFormed`: `HasType c (mut_loan β τ_f)`,
    resp. `HasType c (&β mut (τ_f | τ_p))`). -/
def Value.ActSite_m363I (N c : Value) (τt : BC.Ty) : Prop :=
  (∃ (α : Option Lifetime) (τp τc : BC.Ty) (β : Option Lifetime) (τf : BC.Ty),
    N = .activatedResLoan α τp τc β τf c ∧ τt = .mutLoan (BC.LftVar.ofOpt β) τf) ∨
  (∃ (α : Option Lifetime) (τp : BC.Ty) (β : Option Lifetime) (τf : BC.Ty),
    N = .activatedResBorrow α τp β τf c ∧ τt = .mutBorrow (BC.LftVar.ofOpt β) τf τp)

/-- **An activated drop**: the spine path `R` enters, at `Q₀`, the content `c` of an activated
    node whose re-check target `τt` does NOT reflect the subject along the rest `π'` while the
    content's own view does, and `τt` passes a hiding shape there (the activated twin of
    `Value.FoldDrop_m70D`). -/
def Value.ActDropA_m363I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γw : BC.LftCtx) (v : Value)
    (R : PathElems) (u : Value) (a : Lifetime) : Prop :=
  ∃ (Q₀ R' : PathElems) (N c : Value) (τt : BC.Ty) (π' : List HStep_m61D) (Γk : BC.LftCtx)
    (Α' : BC.LftSet),
    R = Q₀ ++ .loan :: R' ∧ Read v Q₀ N ∧ Value.ActSite_m363I N c τt ∧
    SpineToA_m363I c R' π' u ∧ BC.Ctx.Le Γ Γk ∧ BC.Ctx.Le Γw Γk ∧
    BC.Subtype D Δ.toBC Γ Α' c.toBC τt ∧
    Sees_m61D D Γk c.toBC π' (some a) ∧ ¬ Sees_m61D D Γk τt π' (some a) ∧ HidAt_m61D D Γk τt π'

theorem Value.FoldDropA_m363I.cons {Δ : TyVarCtx} {Γ Γw : BC.LftCtx} {v w u : Value}
    {e : PathElem} {R : PathElems} {a : Lifetime} (hc : v.childAt e = some w)
    (h : Value.FoldDropA_m363I D Δ Γ Γw w R u a) :
    Value.FoldDropA_m363I D Δ Γ Γw v (e :: R) u a := by
  obtain ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R', π', T_d, hk', Γk, Α', hR, hr, hsp, hT,
    hΓ, hΓw, hty, hs, hns, hh⟩ := h
  exact ⟨e :: Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R', π', T_d, hk', Γk, Α', by simp [hR],
    Read.cons_iff.mpr ⟨w, hc, hr⟩, hsp, hT, hΓ, hΓw, hty, hs, hns, hh⟩

theorem Value.FoldDropA_m363I.weak {Δ : TyVarCtx} {Γ Γw Γw' : BC.LftCtx} {v u : Value}
    {R : PathElems} {a : Lifetime} (hle : BC.Ctx.Le Γw Γw')
    (h : Value.FoldDropA_m363I D Δ Γ Γw' v R u a) : Value.FoldDropA_m363I D Δ Γ Γw v R u a := by
  obtain ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R', π', T_d, hk', Γk, Α', hR, hr, hsp, hT,
    hΓ, hΓw, hty, hs, hns, hh⟩ := h
  exact ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R', π', T_d, hk', Γk, Α', hR, hr, hsp, hT,
    hΓ, hle.trans hΓw, hty, hs, hns, hh⟩

theorem Value.ActDropA_m363I.cons {Δ : TyVarCtx} {Γ Γw : BC.LftCtx} {v w u : Value}
    {e : PathElem} {R : PathElems} {a : Lifetime} (hc : v.childAt e = some w)
    (h : Value.ActDropA_m363I D Δ Γ Γw w R u a) :
    Value.ActDropA_m363I D Δ Γ Γw v (e :: R) u a := by
  obtain ⟨Q₀, R', N, c, τt, π', Γk, Α', hR, hr, hN, hsp, hΓ, hΓw, hty, hs, hns, hh⟩ := h
  exact ⟨e :: Q₀, R', N, c, τt, π', Γk, Α', by simp [hR], Read.cons_iff.mpr ⟨w, hc, hr⟩, hN,
    hsp, hΓ, hΓw, hty, hs, hns, hh⟩

theorem Value.ActDropA_m363I.weak {Δ : TyVarCtx} {Γ Γw Γw' : BC.LftCtx} {v u : Value}
    {R : PathElems} {a : Lifetime} (hle : BC.Ctx.Le Γw Γw')
    (h : Value.ActDropA_m363I D Δ Γ Γw' v R u a) : Value.ActDropA_m363I D Δ Γ Γw v R u a := by
  obtain ⟨Q₀, R', N, c, τt, π', Γk, Α', hR, hr, hN, hsp, hΓ, hΓw, hty, hs, hns, hh⟩ := h
  exact ⟨Q₀, R', N, c, τt, π', Γk, Α', hR, hr, hN, hsp, hΓ, hle.trans hΓw, hty, hs, hns, hh⟩

/-! ## 3. The extended (V) -/

/-- **(V) through activated content** (proved): along a `SpineToA` path of a well-formed value
    with hidden fold anchors to a landing node of `a`, the value's view sees `a`, or a fold drops
    it, or an activated node's re-check target drops it. Same induction as
    `SpineTo_m62D.seesOrDrop_m70D`; at an activated node whose content sees `a`, the target sees
    it (then so does the node's header view: `resLoanF` / `resBorrow` walk exactly as
    `mutLoanL` / `mutBorrow`) or not (an activated drop, the hiding shape from
    `reflects_subtype_m61D` on the node's own well-formedness re-check). -/
theorem SpineToA_m363I.seesOrDropA {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hD : D.WellFormed) {v u : Value} {R : PathElems} {π : List HStep_m61D}
    (h : SpineToA_m363I v R π u) {a : Lifetime} (hn : u.LandNode_m62D a) :
    ∀ {Α : BC.LftSet} {ad : Bool} {Γw : BC.LftCtx}, v.WellFormed D Δ Γ Α ad → v.AnchorsHidden →
      BC.Ctx.Le Γ Γw →
        Sees_m61D D Γw v.toBC π (some a) ∨ Value.FoldDropA_m363I D Δ Γ Γw v R u a ∨
          Value.ActDropA_m363I D Δ Γ Γw v R u a := by
  induction h with
  | nil =>
      rintro Α ad Γw hwf - hΓ
      exact .inl (Value.sees_landNode_m62D hwf hn hΓ)
  | @box w u R π _ ih =>
      intro Α ad Γw hwf hah hΓ
      simp only [Value.WellFormed] at hwf
      simp only [Value.AnchorsHidden] at hah
      rcases ih hn hwf hah hΓ with ⟨Γe, τe, hw, hd⟩ | hdrop | hact
      · simp only [Value.toBC]
        exact .inl ⟨Γe, τe, .box hw, hd⟩
      · exact .inr (.inl (Value.FoldDropA_m363I.cons (by simp [Value.childAt]) hdrop))
      · exact .inr (.inr (Value.ActDropA_m363I.cons (by simp [Value.childAt]) hact))
  | @mutBorrow ℓ α₀ α τp0 τp w u R π _ ih =>
      intro Α ad Γw hwf hah hΓ
      simp only [Value.WellFormed] at hwf
      simp only [Value.AnchorsHidden] at hah
      obtain ⟨-, -, -, hwc, -⟩ := hwf
      rcases ih hn hwc hah hΓ with ⟨Γe, τe, hw, hd⟩ | hdrop | hact
      · simp only [Value.toBC]
        exact .inl ⟨Γe, τe, .mutBorrow hw, hd⟩
      · exact .inr (.inl (Value.FoldDropA_m363I.cons (by simp [Value.childAt]) hdrop))
      · exact .inr (.inr (Value.ActDropA_m363I.cons (by simp [Value.childAt]) hact))
  | @tuple ws i w u R π hget _ ih =>
      intro Α ad Γw hwf hah hΓ
      simp only [Value.WellFormed] at hwf
      simp only [Value.AnchorsHidden] at hah
      obtain ⟨hi, hw⟩ := List.getElem?_eq_some_iff.mp hget
      have hwfw : w.WellFormed D Δ Γ Α ad := hw ▸ Values.WellFormed.get hwf i hi
      have hahw : w.AnchorsHidden := hw ▸ Values.AnchorsHidden.get hah i hi
      have hk : (ws.map Value.toBC)[i]? = some w.toBC := by simp [hget]
      rcases ih hn hwfw hahw hΓ with ⟨Γe, τe, hwk, hd⟩ | hdrop | hact
      · simp only [Value.toBC]
        exact .inl ⟨Γe, τe, .tuple hk hwk, hd⟩
      · exact .inr (.inl (Value.FoldDropA_m363I.cons (by simp [Value.childAt, hget]) hdrop))
      · exact .inr (.inr (Value.ActDropA_m363I.cons (by simp [Value.childAt, hget]) hact))
  | @variants T n τs vs V k w u R π hget _ ih =>
      intro Α ad Γw hwf hah hΓ
      have hnV : n < V.length := hwf.variants_lt_length_ksb
      simp only [Value.AnchorsHidden] at hah
      obtain ⟨hk, hw⟩ := List.getElem?_eq_some_iff.mp hget
      simp only [Value.WellFormed] at hwf
      obtain ⟨-, -, hvs⟩ := hwf
      have hwfw : w.WellFormed D Δ Γ Α ad := hw ▸ Values.WellFormed.get hvs k hk
      have hahw : w.AnchorsHidden := hw ▸ Values.AnchorsHidden.get hah k hk
      have hc : (Value.variants T n τs vs V).childAt (.field k) = some w := by
        simp [Value.childAt, hget]
      rcases ih hn hwfw hahw hΓ with ⟨Γe, τe, hwk, hd⟩ | hdrop | hact
      · simp only [Value.toBC]
        have hk' : (vs.map Value.toBC)[k]? = some w.toBC := by simp [hget]
        exact .inl ⟨Γe, τe, .variants (BC.Variants.lookup_set_self hnV) hk' hwk, hd⟩
      · exact .inr (.inl (Value.FoldDropA_m363I.cons hc hdrop))
      · exact .inr (.inr (Value.ActDropA_m363I.cons hc hact))
  | @adt T n c hd τs vs ηs φ k w u R π hget hsp ih =>
      intro Α ad Γw hwf hah hΓ
      simp only [Value.AnchorsHidden] at hah
      obtain ⟨-, hahs⟩ := hah
      obtain ⟨hk, hw⟩ := List.getElem?_eq_some_iff.mp hget
      simp only [Value.WellFormed] at hwf
      obtain ⟨T_d, hT, hch, -, -, -, -, -, hlen, -, hty, hvs, -⟩ := hwf
      have hwfw : w.WellFormed D Δ Γ Α ad := hw ▸ Values.WellFormed.get hvs k hk
      have hahw : w.AnchorsHidden := hw ▸ Values.AnchorsHidden.get hahs k hk
      have hc : (Value.adt T n c hd τs vs ηs none φ).childAt (.field k) = some w := by
        simp [Value.childAt, hget]
      rcases ih hn hwfw hahw hΓ with hs | hdrop | hact
      · cases c with
        | true =>
            obtain ⟨Γe, τe, hwk, hdd⟩ := hs
            simp only [Value.toBC]
            have hk' : (vs.map Value.toBC)[k]? = some w.toBC := by simp [hget]
            exact .inl ⟨Γe, τe, .cons hk' hwk, hdd⟩
        | false =>
            cases hd with
            | none => exact absurd (hch.mpr rfl) (by simp)
            | some p =>
                obtain ⟨αs, θ₀⟩ := p
                simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some,
                  forall_const] at hlen hty
                have hkf : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
                have hsub : BC.Subtype D Δ.toBC Γ Α w.toBC
                    (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
                  have h1 := hty k hk hkf
                  simp only [hw] at h1
                  exact h1
                have hfk : (T_d.fieldTypesExists n αs τs
                    (if false = true then [] else ηs.map some))[k]? =
                    some (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
                  simp only [Bool.false_eq_true, if_false]
                  exact List.getElem?_eq_getElem hkf
                have hbc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).toBC =
                    .adt T (αs.map BC.LftVar.ofOpt) τs := by
                  simp only [Value.toBC, adt_args_coe_m62D]
                have hwbc : w.toBC.WellFormed D Δ.toBC := hwfw.toBC.toWF hwfw.toBC_closed
                by_cases hst : Sees_m61D D Γw (T_d.fieldTypesExists n αs τs (ηs.map some))[k] π
                    (some a)
                · obtain ⟨Γe, τe, hwk, hdd⟩ := hst
                  rw [hbc]
                  exact .inl ⟨Γe, τe, .adt rfl hT hfk hwk, hdd⟩
                · have hhid : HidAt_m61D D Γw (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
                      π := by
                    rcases reflects_subtype_m61D hD π Γ Α _ _ hsub hwbc Γw (some a) hΓ hs with
                      hs' | hh
                    · exact absurd hs' hst
                    · exact hh
                  have hvk : vs[k] = w := hw
                  refine .inr (.inl ⟨[], T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R, π, T_d, hkf, Γw,
                    Α, rfl, .base rfl rfl, hvk ▸ hsp, hT, hΓ, BC.Ctx.Le.refl _, hvk ▸ hsub,
                    hvk ▸ hs, hst, hhid⟩)
      · exact .inr (.inl (Value.FoldDropA_m363I.cons hc hdrop))
      · exact .inr (.inr (Value.ActDropA_m363I.cons hc hact))
  | @fakeMutLoan α w u R π _ ih =>
      intro Α ad Γw hwf hah hΓ
      simp only [Value.WellFormed] at hwf
      simp only [Value.AnchorsHidden] at hah
      have hk : BC.Ctx.Le Γ (Γw.killOpt α) := hΓ.trans (BC.Ctx.Le.kill_self Γw α)
      rcases ih hn hwf hah hk with ⟨Γe, τe, hwk, hd⟩ | hdrop | hact
      · simp only [Value.toBC]
        exact .inl ⟨Γe, τe, .mutLoanL (BC.LftVar.monadLift_eq_ofOpt α) hwk, hd⟩
      · exact .inr (.inl (Value.FoldDropA_m363I.cons (by simp [Value.childAt])
          (hdrop.weak (BC.Ctx.Le.kill_self Γw α))))
      · exact .inr (.inr (Value.ActDropA_m363I.cons (by simp [Value.childAt])
          (hact.weak (BC.Ctx.Le.kill_self Γw α))))
  | @shrLoan vis ℓ α w u R π _ ih =>
      intro Α ad Γw hwf hah hΓ
      simp only [Value.WellFormed] at hwf
      simp only [Value.AnchorsHidden] at hah
      obtain ⟨-, hwc⟩ := hwf
      rcases ih hn hwc hah hΓ with ⟨Γe, τe, hwk, hd⟩ | hdrop | hact
      · cases vis with
        | true =>
            simp only [Value.toBC]
            exact .inl ⟨Γe, τe, .shrLoanL hwk, hd⟩
        | false =>
            simp only [Value.toBC]
            exact .inl ⟨Γe, τe, hwk, hd⟩
      · exact .inr (.inl (Value.FoldDropA_m363I.cons (by simp [Value.childAt]) hdrop))
      · exact .inr (.inr (Value.ActDropA_m363I.cons (by simp [Value.childAt]) hact))
  | @resLoan ℓ α₀ α τp w vis β₀ β τf τs u R π _ ih =>
      intro Α ad Γw hwf hah hΓ
      simp only [Value.WellFormed] at hwf
      simp only [Value.AnchorsHidden] at hah
      obtain ⟨-, -, -, hwc, -⟩ := hwf
      rcases ih hn hwc hah hΓ with ⟨Γe, τe, hwk, hd⟩ | hdrop | hact
      · simp only [Value.toBC]
        exact .inl ⟨Γe, τe, .resCur (BC.LftVar.monadLift_eq_ofOpt β) .refl hwk, hd⟩
      · exact .inr (.inl (Value.FoldDropA_m363I.cons (by simp [Value.childAt]) hdrop))
      · exact .inr (.inr (Value.ActDropA_m363I.cons (by simp [Value.childAt]) hact))
  | @ite s b w τ₀ τ u R π _ ih =>
      intro Α ad Γw hwf hah hΓ
      simp only [Value.WellFormed] at hwf
      simp only [Value.AnchorsHidden] at hah
      obtain ⟨hwc, -⟩ := hwf
      rcases ih hn hwc hah hΓ with ⟨Γe, τe, hwk, hd⟩ | hdrop | hact
      · simp only [Value.toBC]
        cases b with
        | true => exact .inl ⟨Γe, τe, .ite hwk, hd⟩
        | false => exact .inl ⟨Γe, τe, .ite hwk, hd⟩
      · exact .inr (.inl (Value.FoldDropA_m363I.cons (by simp [Value.childAt]) hdrop))
      · exact .inr (.inr (Value.ActDropA_m363I.cons (by simp [Value.childAt]) hact))
  | @arl α τp τc β τf w u R π hsp ih =>
      intro Α ad Γw hwf hah hΓ
      simp only [Value.WellFormed] at hwf
      simp only [Value.AnchorsHidden] at hah
      obtain ⟨-, -, hwc, hty⟩ := hwf
      have hc : (Value.activatedResLoan α τp τc β τf w).childAt .loan = some w := by
        simp [Value.childAt]
      rcases ih hn hwc hah hΓ with hs | hdrop | hact
      · have hty' : BC.Subtype D Δ.toBC Γ Α w.toBC (.mutLoan (BC.LftVar.ofOpt β) τf) := by
          have h1 : BC.Subtype D Δ.toBC Γ Α w.toBC (.mutLoan β τf) := hty
          rwa [BC.LftVar.monadLift_eq_ofOpt] at h1
        by_cases hst : Sees_m61D D Γw (.mutLoan (BC.LftVar.ofOpt β) τf) π (some a)
        · obtain ⟨Γe, τe, hwk, hdd⟩ := hst
          simp only [Value.toBC]
          cases hwk with
          | nil => exact .inl ⟨_, _, .nil, hdd⟩
          | mutLoanL he hk =>
              exact .inl ⟨Γe, τe, .resLoanF (by rw [BC.LftVar.monadLift_eq_ofOpt]; exact he) hk,
                hdd⟩
        · have hwbc : w.toBC.WellFormed D Δ.toBC := hwc.toBC.toWF hwc.toBC_closed
          have hhid : HidAt_m61D D Γw (.mutLoan (BC.LftVar.ofOpt β) τf) π := by
            rcases reflects_subtype_m61D hD π Γ Α _ _ hty' hwbc Γw (some a) hΓ hs with hs' | hh
            · exact absurd hs' hst
            · exact hh
          exact .inr (.inr ⟨[], R, _, w, _, π, Γw, Α, rfl, .base rfl rfl,
            .inl ⟨α, τp, τc, β, τf, rfl, rfl⟩, hsp, hΓ, BC.Ctx.Le.refl _, hty', hs, hst, hhid⟩)
      · exact .inr (.inl (Value.FoldDropA_m363I.cons hc hdrop))
      · exact .inr (.inr (Value.ActDropA_m363I.cons hc hact))
  | @arb α τp β τf w u R π hsp ih =>
      intro Α ad Γw hwf hah hΓ
      simp only [Value.WellFormed] at hwf
      simp only [Value.AnchorsHidden] at hah
      obtain ⟨-, hwc, hty⟩ := hwf
      have hc : (Value.activatedResBorrow α τp β τf w).childAt .loan = some w := by
        simp [Value.childAt]
      rcases ih hn hwc hah hΓ with hs | hdrop | hact
      · have hty' : BC.Subtype D Δ.toBC Γ Α w.toBC (.mutBorrow (BC.LftVar.ofOpt β) τf τp) := by
          have h1 : BC.Subtype D Δ.toBC Γ Α w.toBC (.mutBorrow β τf τp) := hty
          rwa [BC.LftVar.monadLift_eq_ofOpt] at h1
        by_cases hst : Sees_m61D D Γw (.mutBorrow (BC.LftVar.ofOpt β) τf τp) π (some a)
        · obtain ⟨Γe, τe, hwk, hdd⟩ := hst
          simp only [Value.toBC]
          cases hwk with
          | nil => exact .inl ⟨_, _, .nil, hdd⟩
          | mutBorrow hk => exact .inl ⟨Γe, τe, .resBorrow hk, hdd⟩
        · have hwbc : w.toBC.WellFormed D Δ.toBC := hwc.toBC.toWF hwc.toBC_closed
          have hhid : HidAt_m61D D Γw (.mutBorrow (BC.LftVar.ofOpt β) τf τp) π := by
            rcases reflects_subtype_m61D hD π Γ Α _ _ hty' hwbc Γw (some a) hΓ hs with hs' | hh
            · exact absurd hs' hst
            · exact hh
          exact .inr (.inr ⟨[], R, _, w, _, π, Γw, Α, rfl, .base rfl rfl,
            .inr ⟨α, τp, β, τf, rfl, rfl⟩, hsp, hΓ, BC.Ctx.Le.refl _, hty', hs, hst, hhid⟩)
      · exact .inr (.inl (Value.FoldDropA_m363I.cons hc hdrop))
      · exact .inr (.inr (Value.ActDropA_m363I.cons hc hact))


/-! ## 4. The root's view sees a hidden subject only through a fold on the path hiding it -/

/-- `SpineTo_m62D.exFold_m67D` for `SpineToA`: activated nodes add no existential instantiation. -/
theorem SpineToA_m363I.exFold {v u : Value} {R : PathElems} {π : List HStep_m61D}
    (h : SpineToA_m363I v R π u) {ℓ : Lifetime} (hℓ : some ℓ ∈ pathEx_m67D π) :
    ∃ (Q : PathElems) (e : PathElem) (S : PathElems) (T : String) (n : Nat)
      (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime)
      (φ : Bool), R = Q ++ e :: S ∧ Read v Q (.adt T n false hd τs vs ηs none φ) ∧ ℓ ∈ ηs ∧
      (ηs, none) ∈ v.folds := by
  induction h with
  | nil => simp at hℓ
  | @box w u R π _ ih =>
      obtain ⟨Q, e, S, T, n, hd, τs, vs, ηs, φ, hR, hr, hm, hf⟩ :=
        ih (by simpa [hstepEx_m67D] using hℓ)
      exact ⟨.deref :: Q, e, S, T, n, hd, τs, vs, ηs, φ, by simp [hR],
        Read.cons_iff.mpr ⟨w, by simp [Value.childAt], hr⟩, hm, by simpa [Value.folds] using hf⟩
  | @mutBorrow ℓb α₀ α τp0 τp w u R π _ ih =>
      obtain ⟨Q, e, S, T, n, hd, τs, vs, ηs, φ, hR, hr, hm, hf⟩ :=
        ih (by simpa [hstepEx_m67D] using hℓ)
      exact ⟨.deref :: Q, e, S, T, n, hd, τs, vs, ηs, φ, by simp [hR],
        Read.cons_iff.mpr ⟨w, by simp [Value.childAt], hr⟩, hm, by simpa [Value.folds] using hf⟩
  | @tuple ws i w u R π hget _ ih =>
      obtain ⟨Q, e, S, T, n, hd, τs, vs, ηs, φ, hR, hr, hm, hf⟩ :=
        ih (by simpa [hstepEx_m67D] using hℓ)
      exact ⟨.field i :: Q, e, S, T, n, hd, τs, vs, ηs, φ, by simp [hR],
        Read.cons_iff.mpr ⟨w, by simp [Value.childAt, hget], hr⟩, hm,
        by simpa [Value.folds] using Values.mem_folds_of_get_m67D hget hf⟩
  | @variants T₀ n₀ τs₀ ws V k w u R π hget _ ih =>
      obtain ⟨Q, e, S, T, n, hd, τs, vs, ηs, φ, hR, hr, hm, hf⟩ :=
        ih (by simpa [hstepEx_m67D] using hℓ)
      exact ⟨.field k :: Q, e, S, T, n, hd, τs, vs, ηs, φ, by simp [hR],
        Read.cons_iff.mpr ⟨w, by simp [Value.childAt, hget], hr⟩, hm,
        by simpa [Value.folds] using Or.inr (Values.mem_folds_of_get_m67D hget hf)⟩
  | @adt T n c hd τs vs ηs φ k w u R π hget _ ih =>
      simp only [pathEx_m67D_cons, hstepEx_m67D, List.mem_append] at hℓ
      rcases hℓ with hh | ht
      · cases c with
        | true => simp at hh
        | false =>
            simp only [Bool.false_eq_true, if_false, List.mem_map, Option.some.injEq] at hh
            obtain ⟨ℓ', hℓ', rfl⟩ := hh
            exact ⟨[], .field k, R, T, n, hd, τs, vs, ηs, φ, rfl, .base rfl rfl, hℓ',
              by simp [Value.folds]⟩
      · obtain ⟨Q, e, S, T', n', hd', τs', vs', ηs', φ', hR, hr, hm, hf⟩ := ih ht
        exact ⟨.field k :: Q, e, S, T', n', hd', τs', vs', ηs', φ', by simp [hR],
          Read.cons_iff.mpr ⟨w, by simp [Value.childAt, hget], hr⟩, hm,
          by simpa [Value.folds] using Or.inr (Values.mem_folds_of_get_m67D hget hf)⟩
  | @fakeMutLoan a w u R π _ ih =>
      obtain ⟨Q, e, S, T, n, hd, τs, vs, ηs, φ, hR, hr, hm, hf⟩ := ih hℓ
      exact ⟨.loan :: Q, e, S, T, n, hd, τs, vs, ηs, φ, by simp [hR],
        Read.cons_iff.mpr ⟨w, by simp [Value.childAt], hr⟩, hm, by simpa [Value.folds] using hf⟩
  | @shrLoan vis ℓs a w u R π _ ih =>
      obtain ⟨Q, e, S, T, n, hd, τs, vs, ηs, φ, hR, hr, hm, hf⟩ := ih hℓ
      exact ⟨.loan :: Q, e, S, T, n, hd, τs, vs, ηs, φ, by simp [hR],
        Read.cons_iff.mpr ⟨w, by simp [Value.childAt], hr⟩, hm, by simpa [Value.folds] using hf⟩
  | @resLoan ℓr α₀ α τp w vis β₀ β τf τs₀ u R π _ ih =>
      obtain ⟨Q, e, S, T, n, hd, τs, vs, ηs, φ, hR, hr, hm, hf⟩ :=
        ih (by simpa [hstepEx_m67D] using hℓ)
      exact ⟨.loan :: Q, e, S, T, n, hd, τs, vs, ηs, φ, by simp [hR],
        Read.cons_iff.mpr ⟨w, by simp [Value.childAt], hr⟩, hm, by simpa [Value.folds] using hf⟩
  | @ite s b w τ₀ τ u R π _ ih =>
      obtain ⟨Q, e, S, T, n, hd, τs, vs, ηs, φ, hR, hr, hm, hf⟩ :=
        ih (by simpa [hstepEx_m67D] using hℓ)
      exact ⟨.ifThenElse :: Q, e, S, T, n, hd, τs, vs, ηs, φ, by simp [hR],
        Read.cons_iff.mpr ⟨w, by simp [Value.childAt], hr⟩, hm, by simpa [Value.folds] using hf⟩
  | @arl α τp τc β τf w u R π _ ih =>
      obtain ⟨Q, e, S, T, n, hd, τs, vs, ηs, φ, hR, hr, hm, hf⟩ := ih hℓ
      exact ⟨.loan :: Q, e, S, T, n, hd, τs, vs, ηs, φ, by simp [hR],
        Read.cons_iff.mpr ⟨w, by simp [Value.childAt], hr⟩, hm, by simpa [Value.folds] using hf⟩
  | @arb α τp β τf w u R π _ ih =>
      obtain ⟨Q, e, S, T, n, hd, τs, vs, ηs, φ, hR, hr, hm, hf⟩ := ih hℓ
      exact ⟨.loan :: Q, e, S, T, n, hd, τs, vs, ηs, φ, by simp [hR],
        Read.cons_iff.mpr ⟨w, by simp [Value.childAt], hr⟩, hm, by simpa [Value.folds] using hf⟩

/-- `Env.seesHiddenLanded_m67D` along a `SpineToA` path (same proof: activated nodes add no
    existential instantiation, and every fold inside activated content is a fold of the binding,
    `Value.folds`). -/
theorem Env.seesHiddenLandedA_m363I {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    (hup : Env.UpWf Γ Ω)
    {i : Nat} {x : String} {root u : Value} {P : PathElems} {π : List HStep_m61D} {a : Lifetime}
    (hb : Ω.bindings[i]? = some (.named x, root)) (hsp : SpineToA_m363I root P π u)
    (ha : a ∈ Ω.hidden) (hs : Sees_m61D D (Env.hctx Γ Ω) root.toBC π (some a)) :
    root.InsideFoldedHidingChainAlong Ω P a := by
  obtain ⟨Γe, τe, hwk, hd⟩ := hs
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  rcases walkTo_dead_m67D hwk hd with hd₀ | ⟨ℓ, hle, hm⟩
  · exfalso
    cases hd₀ with
    | dead he hn =>
        cases he
        exact hn (by simp only [Env.hctx, Finset.mem_union]; exact .inr (List.mem_toFinset.mpr ha))
    | emptyDead he => cases he
  · rcases hctx_le_hidden_m67D hhw hup hle a rfl ha with ⟨b, hbe, hbh, hba⟩ | ⟨c, hcu, b, hbe, hcb⟩
    · cases hbe
      rcases hm with hm | hm
      · exfalso
        have hi : ℓ ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hbh, hm⟩
        rw [hhw.2.2.1 x root hmem] at hi
        simp at hi
      · obtain ⟨Q, e, S, T, n, hdr, τs, vs, ηs, φ, hR, hr, hℓ, hf⟩ := hsp.exFold hm
        rcases hba with rfl | ⟨ζ, hζ⟩
        · exact ⟨Q, e, S, T, n, hdr, τs, vs, ηs, none, φ, hR, hr, .inl hℓ⟩
        · exfalso
          obtain ⟨ηs', hG, hℓ'⟩ := Env.mem_anchors.mp hζ
          have hF : (ηs, (none : Option Lifetime)) ∈ Ω.folds :=
            List.mem_flatMap.mpr ⟨_, hmem, hf⟩
          have hnd : (Ω.folds.flatMap (·.1)).Nodup := Env.hidden_eq_folds Ω ▸ hhw.1
          exact folds_disjoint_m67D hnd hF hG (by simp) hℓ hℓ'
    · cases hbe
      exfalso
      rcases hm with hm | hm
      · exact hup.2.1 c hcu ℓ hcb x root hmem hm
      · obtain ⟨Q, e, S, T, n, hdr, τs, vs, ηs, φ, hR, hr, hℓ, hf⟩ := hsp.exFold hm
        have hℓ_hid : ℓ ∈ Ω.hidden := by
          rw [Env.hidden_eq_folds]
          exact List.mem_flatMap.mpr ⟨(ηs, none), List.mem_flatMap.mpr ⟨_, hmem, hf⟩, hℓ⟩
        exact hhw.not_live ℓ hℓ_hid (hcb.live (hup.1 c hcu).2)

/-! ## 5. THE COVERAGE LEMMA of V1 -/

/-- **V1's coverage (proved)**: in a well-formed environment with `hidden_wf`, a HIDDEN landing
    subject of ANY named binding (any frame), on the binding's folded spine — activated content
    INCLUDED — and not chain-landed, lies below a fold drop (possibly inside activated content:
    G1) or an ACTIVATED drop of the binding's value, in the walk context `Γ^Ω`. So V1's target
    "no hidden subject on a spine, not chain-landed" fails only where one of the two site drops
    exists: the trigger of the extended pass (the activated twin of
    `Env.noHidDropCur_trigger_m349I` / `Env.unrealized_foldDrop_m70D`). -/
theorem Env.coverA_m363I {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {ad : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω ad) (hhw : Env.HiddenWf Γ Ω) (hup : Env.UpWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {P : PathElems} {a : Lifetime}
    (hb : Ω.bindings[i]? = some (.named x, root)) (hsub : root.LandSubjectAt P a)
    (ha : a ∈ Ω.hidden) (hsp : root.FoldedSpineAlong P)
    (hnc : ¬ root.InsideFoldedHidingChainAlong Ω P a) :
    ∃ u, u.LandNode_m62D a ∧
      (Value.FoldDropA_m363I D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a ∨
        Value.ActDropA_m363I D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a) := by
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hah : root.AnchorsHidden := hhw.2.2.2 _ root hmem
  obtain ⟨u, hr, hn⟩ := hsub.node_m62D
  obtain ⟨π, hπ⟩ := SpineToA_m363I.of_spine hr hsp hah
  refine ⟨u, hn, ?_⟩
  rcases hπ.seesOrDropA hwf.declsWf hn (hwf.bindingsWf _ hmem) hah (BC.Ctx.Le.refl _) with
    hs | hdrop | hact
  · exact absurd (Env.seesHiddenLandedA_m363I (D := D) hhw hup hb hπ ha hs) hnc
  · exact .inl hdrop
  · exact .inr hact

/-- The drop found by the coverage lemma for a subject IN activated content and not below any
    fold drop is an activated drop: the dichotomy restated (no new content; for the report). -/
theorem Env.coverA_inContent_m363I {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {ad : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω ad) (hhw : Env.HiddenWf Γ Ω) (hup : Env.UpWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {P : PathElems} {a : Lifetime}
    (hb : Ω.bindings[i]? = some (.named x, root)) (hsub : root.LandSubjectAt P a)
    (ha : a ∈ Ω.hidden) (hsp : root.FoldedSpineAlong P)
    (hnc : ¬ root.InsideFoldedHidingChainAlong Ω P a)
    (hnf : ∀ u, ¬ Value.FoldDropA_m363I D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a) :
    ∃ u, u.LandNode_m62D a ∧ Value.ActDropA_m363I D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a := by
  obtain ⟨u, hn, hd | hd⟩ := Env.coverA_m363I hwf hhw hup hb hsub ha hsp hnc
  · exact absurd hd (hnf u)
  · exact ⟨u, hn, hd⟩

/-! ## 6. V1's pass target, its syntactic form, and the stored loan clause without the exemption -/

/-- `SpineTo_m62D` paths are `SpineToA` paths. -/
theorem SpineTo_m62D.toA_m363I {v u : Value} {R : PathElems} {π : List HStep_m61D}
    (h : SpineTo_m62D v R π u) : SpineToA_m363I v R π u := by
  induction h with
  | nil => exact .nil
  | box _ ih => exact .box ih
  | mutBorrow _ ih => exact .mutBorrow ih
  | tuple hget _ ih => exact .tuple hget ih
  | adt hget _ ih => exact .adt hget ih
  | fakeMutLoan _ ih => exact .fakeMutLoan ih
  | shrLoan _ ih => exact .shrLoan ih
  | resLoan _ ih => exact .resLoan ih
  | ite _ ih => exact .ite ih
  | variants hget _ ih => exact .variants hget ih

/-- A fold drop is a fold drop along `SpineToA`. -/
theorem Value.FoldDrop_m70D.toA_m363I {Δ : TyVarCtx} {Γ Γw : BC.LftCtx} {v u : Value}
    {R : PathElems} {a : Lifetime} (h : Value.FoldDrop_m70D D Δ Γ Γw v R u a) :
    Value.FoldDropA_m363I D Δ Γ Γw v R u a := by
  obtain ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R', π', T_d, hk', Γk, Α', hR, hr, hsp, hT,
    hΓ, hΓw, hty, hs, hns, hh⟩ := h
  exact ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, R', π', T_d, hk', Γk, Α', hR, hr, hsp.toA_m363I,
    hT, hΓ, hΓw, hty, hs, hns, hh⟩

/-- **V1's pass target**: no site drop (fold or activated) of a hidden subject on a current-frame
    folded spine — activated content INCLUDED. -/
def Env.NoHidDropCurA_m363I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime) (u : Value),
    i < Ω.curFrame.bindings.length → Ω.bindings[i]? = some (.named x, root) →
    a ∈ Ω.hidden → root.FoldedSpineAlong P → u.LandNode_m62D a →
    ¬ Value.FoldDropA_m363I D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a ∧
      ¬ Value.ActDropA_m363I D Δ (Env.hctx Γ Ω) (Env.hctx Γ Ω) root P u a

/-- V1's target implies C2-FD's (`Env.NoHidDropCur_m349I`). -/
theorem Env.NoHidDropCurA_m363I.toV2 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.NoHidDropCurA_m363I D Δ Γ Ω) : Env.NoHidDropCur_m349I D Δ Γ Ω :=
  fun i x root P a u hi hb ha hsp _ hun hd => (h i x root P a u hi hb ha hsp hun).1 hd.toA_m363I

/-- **Under V1's target every hidden current-frame subject is off spine or chain-landed**
    (proved, from the coverage lemma) — no activated-content disjunct. -/
theorem Env.NoHidDropCurA_m363I.syn {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {ad : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω ad) (hhw : Env.HiddenWf Γ Ω) (hup : Env.UpWf Γ Ω)
    (h : Env.NoHidDropCurA_m363I D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {P : PathElems}
    {a : Lifetime} (hi : i < Ω.curFrame.bindings.length)
    (hb : Ω.bindings[i]? = some (.named x, root)) (hsub : root.LandSubjectAt P a)
    (ha : a ∈ Ω.hidden) :
    ¬ root.FoldedSpineAlong P ∨ root.InsideFoldedHidingChainAlong Ω P a := by
  by_cases hsp : root.FoldedSpineAlong P
  · by_cases hnc : root.InsideFoldedHidingChainAlong Ω P a
    · exact .inr hnc
    · exfalso
      obtain ⟨u, hn, hd | hd⟩ := Env.coverA_m363I hwf hhw hup hb hsub ha hsp hnc
      · exact (h i x root P a u hi hb ha hsp hn).1 hd
      · exact (h i x root P a u hi hb ha hsp hn).2 hd
  · exact .inl hsp

/-- **The call-entry projection under V1** (caller side): a caller current-frame landing subject
    of a lifetime not frozen in the callee's context is off spine or chain-landed — the
    current-frame half of `Env.OuterNFSynA_m363I` at the callee's entry. -/
theorem Env.NoHidDropCurA_m363I.entry {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {ad : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω ad) (hhw : Env.HiddenWf Γ Ω) (hup : Env.UpWf Γ Ω)
    (h : Env.NoHidDropCurA_m363I D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {P : PathElems}
    {a : Lifetime} (hi : i < Ω.curFrame.bindings.length)
    (hb : Ω.bindings[i]? = some (.named x, root)) (hsub : root.LandSubjectAt P a)
    (hlive : a ∈ Γ.live ∨ a ∈ Ω.hidden) (hnf : a ∉ Γ.freeze.frozen) :
    ¬ root.FoldedSpineAlong P ∨ root.InsideFoldedHidingChainAlong Ω P a := by
  have ha : a ∈ Ω.hidden := by
    rcases hlive with hl | hh
    · exact absurd (Finset.mem_union_left _ hl) (by simpa [BC.LftCtx.freeze] using hnf)
    · exact hh
  exact h.syn hwf hhw hup hi hb hsub ha

/-- **`outer_nf_syn` without the activated-content exemption (V1's stored loan clause)**. -/
def Env.OuterNFSynA_m363I (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (a : Lifetime),
    Ω.curFrame.bindings.length ≤ i → Ω.bindings[i]? = some (.named x, root) →
    root.LandSubjectAt P a → a ∉ Γ.frozen →
    ¬ root.FoldedSpineAlong P ∨ root.InsideFoldedHidingChainAlong Ω P a

/-- The stored clause (`Env.OuterNFSyn_m349I`, V1's form since round m402A: its subjects
    `Value.SubjA_m402A` also count the reserved borrows of another initial lifetime) restricts to the
    loan clause. -/
theorem Env.OuterNFSyn_m349I.toA_m402A {Γ : BC.LftCtx} {Ω : Env} (h : Env.OuterNFSyn_m349I Γ Ω) :
    Env.OuterNFSynA_m363I Γ Ω :=
  fun i x root P a hi hb hs hf => h i x root P a hi hb (.inl ⟨hs, hf⟩)

end BorrowCheck.LLBCA

end
