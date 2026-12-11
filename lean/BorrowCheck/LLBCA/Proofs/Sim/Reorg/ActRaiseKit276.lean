module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldFieldRewrite
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPass
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.MembersUnexposedDef
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ArlLoanPath
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableCore

/-!
# Stage 2 kit: activated nodes inside fold fields (round m276A, S2-K)

`reports/bc3-wA-m276.md` task 1. Port into the build of the CORRECTED Stage-2 definitions and
step lemmas of investigator m264I (`reports/bc3-wI-m264.md`, scratch `M264IFoldActScratch.lean`)
and attacker m267C (`reports/bc3-wC-m267.md`, scratch `M267CCorrScratch.lean`, whose corrections
supersede m264). Names keep the scratch's round tags. NOT ported (rejected by m267C):
`Env.ActRaiseStep_m264I` and the unrestricted `Env.ContentOffSpineLF_m264I` /
`Env.ContentOffSpineMF_m264I`.

* §1 the landing walk passes an activated reserved loan at the future of its IMAGE
  (`Value.StructAtD.arlFut_m264I`, `.arlFutLoan_m264I`), so an in-fold activated content forgotten
  by the fold header is deep below `⊥` through the fold-field anchor
  (`Value.belowBotD_foldField_m264I`);
* §2 why m264's type-path premise was wrong (`not_arlPathAt_actImage_m267C`, …: the Activate image,
  and `toBCS` against `ArlPathAt` at a loan node);
* §3 the three ActRAISE leaves, all existing LLBCα rules: the raise `Subtype.actRaise_leaf_m264I`
  (`Subtype.activatedResLoan`), the elimination `Subtype.actElim_leaf_m267C`
  (`Subtype.activatedResLoanLeft`), and the forgettability of an activated node from BC for the
  `⊥`-wrap (`Forgettable.arl_of_toBC_m267C`, gap c of m264);
* §4 the corrected step `Env.ActRaiseStep_m267C` := an `Env.FoldFieldRewrite` at an activated
  reserved loan, and its keep lemma `.reorg`;
* §5 the conservative stored clauses, fold-agnostic only ABOVE the activated node
  (`Value.ArlContentFoldFree_m267C`, `Env.ContentOffSpineMC_m267C` + `.not_pin`, and the L clause
  restated the same way, `Env.ContentOffSpineLC_m276A`, new this round).

Additive: no existing statement changes.
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck

/-! ## §1 The landing walk passes an activated reserved loan at its image's future -/

/-- **The landing walk enters an activated reserved loan's content at the FUTURE of its image**
    (`tyResLoan`: an ARL holds no live reservation; then `vLoan` twice, through the ARL and its
    fake-loan child): a slot inside the content of an activated node that sits in a fold field is
    read at the field type's image of the node — the HEADER's — not at the node's own `τ_f`
    (m264I §1). -/
theorem Value.StructAtD.arlFut_m264I {D : BC.DeclCtx} {a : Option Lifetime}
    {τ_p τ_c : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {γ : Option Lifetime} {v : Value}
    {α' β' : Option BC.LftVar} {P' C' F u : BC.Ty} {S : PathElems}
    (h : Value.StructAtD D true v F S u) :
    Value.StructAtD D true (.activatedResLoan a τ_p τ_c β τ_f (.fakeMutLoan γ v))
      (.resLoan α' P' C' β' F) (.loan :: .loan :: S) u := by
  refine .tyResLoan rfl (fun h' => by simp [Value.HoldsLiveRes] at h') ?_
  refine .vLoan (w := .fakeMutLoan γ v) (by simp [Value.childAt]) (fun h' => absurd h' (by simp))
    (fun h' => by simp [Value.IsLiveRes] at h') ?_
  exact .vLoan (by simp [Value.childAt]) (fun h' => absurd h' (by simp))
    (fun h' => by simp [Value.IsLiveRes] at h') h

/-- The same at an image reached by Subtype-ReservedLoan-Activate (`mut_loan β' F`). -/
theorem Value.StructAtD.arlFutLoan_m264I {D : BC.DeclCtx} {a : Option Lifetime}
    {τ_p τ_c : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {γ : Option Lifetime} {v : Value}
    {β' : Option BC.LftVar} {F u : BC.Ty} {S : PathElems}
    (h : Value.StructAtD D true v F S u) :
    Value.StructAtD D true (.activatedResLoan a τ_p τ_c β τ_f (.fakeMutLoan γ v))
      (.mutLoan β' F) (.loan :: .loan :: S) u := by
  refine .tyMutLoan rfl ?_
  refine .vLoan (w := .fakeMutLoan γ v) (by simp [Value.childAt]) (fun h' => absurd h' (by simp))
    (fun h' => by simp [Value.IsLiveRes] at h') ?_
  exact .vLoan (by simp [Value.childAt]) (fun h' => absurd h' (by simp))
    (fun h' => by simp [Value.IsLiveRes] at h') h

/-- **An in-fold activated content forgotten by the fold's header is deep below `⊥`** through the
    fold-field anchor: the definition of `Value.BelowBotD` with the fold-field `TypeAnchor`, the
    walk of the field going through the node by `Value.StructAtD.arlFut_m264I`. -/
theorem Value.belowBotD_foldField_m264I {D : BC.DeclCtx} {root : Value} {Q₀ : PathElems}
    {k : Nat} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {T_d : BC.TypeDecl} {f : Value} {τ : BC.Ty} {S₁ S₂ : PathElems} {A : BC.Ty}
    (hsp : root.FoldedSpineAlong Q₀)
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)) (hk : vs[k]? = some f)
    (hT : D.HasTypeDecl T T_d) (hτ : (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some τ)
    (hw : Value.StructAtD D true f τ S₁ (.bot A)) :
    root.BelowBotD D (Q₀ ++ .field k :: S₁ ++ S₂) := by
  refine ⟨Q₀ ++ [.field k], f, τ, S₁, S₂, A, by simp, ⟨Q₀, hsp, ?_, .inl ⟨k, T, n, αs, θ₀, τs,
    vs, ηs, ζ, φ, T_d, rfl, hrK, hT, hτ⟩⟩, hw⟩
  exact hrK.append (Read.cons_iff.mpr ⟨f, by simp [Value.childAt, hk], .base rfl rfl⟩)

/-! ## §2 m264's type-path premise (negative results, m267C) -/

/-- **KW-AF-L's field type has no reserved-loan type at the node's position** (schematic: the
    field `&a mut (Pk | Box<mut_loan ∅ (&∅ mut (P | C))>)`, the node at `[deref, deref]`), so the
    premise `BC.Ty.ArlPathAt D τ_k (toBCS P) (.resLoan …)` of m264's relation fails there. -/
theorem not_arlPathAt_actImage_m267C {D : BC.DeclCtx} (a : Option BC.LftVar) (Pk P C : BC.Ty)
    (α β : Option BC.LftVar) (τp τc τf : BC.Ty) :
    ¬ BC.Ty.ArlPathAt D (.mutBorrow a Pk (.box (.mutLoan none (.mutBorrow none P C))))
      [.deref, .deref] (.resLoan α τp τc β τf) := by
  intro h
  cases h with
  | mutBorrow h =>
      cases h with
      | box h =>
          cases h with
          | mutLoan h => cases h

/-- …while the image itself (a mutable-loan type) is reached. -/
theorem arlPathAt_actImage_m267C {D : BC.DeclCtx} (a : Option BC.LftVar) (Pk P C : BC.Ty) :
    BC.Ty.ArlPathAt D (.mutBorrow a Pk (.box (.mutLoan none (.mutBorrow none P C))))
      [.deref, .deref] (.mutLoan none (.mutBorrow none P C)) :=
  .mutBorrow (.box .nil)

/-- **An activated node below a fake loan of the field is never reached by m264's type path**:
    the value path `[loan]` becomes `[deref]` under `PathElems.toBCS`, and the field type
    `mut_loan g ⌊a res (p|c) b u32⌋` has no `ArlPathAt` along `[deref]` to any type. -/
theorem not_arlPathAt_loanPath_m267C {D : BC.DeclCtx} (g a b : Option BC.LftVar) (p c t : BC.Ty) :
    ¬ BC.Ty.ArlPathAt D (.mutLoan g (.resLoan a p c b (.lit (.int .u32))))
      (PathElems.toBCS [.loan]) t := by
  intro h
  simp only [PathElems.toBCS] at h
  cases h with
  | mutLoan h =>
      cases h with
      | resLoan h =>
          cases h with
          | mutLoan h => cases h

/-- The same node IS reached when the loan element is dropped (`PathElems.toBCI`). -/
theorem arlPathAt_loanPath_toBCI_m267C {D : BC.DeclCtx} (g a b : Option BC.LftVar) (p c : BC.Ty) :
    BC.Ty.ArlPathAt D (.mutLoan g (.resLoan a p c b (.lit (.int .u32))))
      (PathElems.toBCI [.loan]) (.resLoan a p c b (.lit (.int .u32))) := by
  simp only [PathElems.toBCI]
  exact .mutLoan .nil

/-! ## §3 The three ActRAISE leaves -/

/-- **The ActRAISE raise leaf is an existing LLBCα rule** (`Subtype.activatedResLoan`): the header
    raise to the field image, the content step `c ≤ c'` (the realization) and the re-check of the
    new content against the new future (m264I §3). -/
theorem Subtype.actRaise_leaf_m264I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {a a' β β' : Option Lifetime} {τ_p τ_c τ_f τ_p' τ_c' τ_f' : BC.Ty}
    {c c' : Value}
    (hhdr : BC.Subtype D Δ.toBC Γ Α (.resLoan a τ_p τ_c β τ_f) (.resLoan a' τ_p' τ_c' β' τ_f'))
    (hdead : BC.LftDead Γ a') (hc : ∀ Λ, Subtype D Δ Γ Α Λ c c')
    (hre : BC.Subtype D Δ.toBC Γ Α c'.toBC (.mutLoan β' τ_f')) :
    ∀ Λ, Subtype D Δ Γ Α Λ (.activatedResLoan a τ_p τ_c β τ_f c)
      (.activatedResLoan a' τ_p' τ_c' β' τ_f' c') :=
  fun Λ => .activatedResLoan rfl rfl hhdr hdead (hc Λ) hre

/-- **ActRAISE at an Activate image eliminates the node** (`Subtype.activatedResLoanLeft`, then
    the content's own realization `w ≤ u`): an existing LLBCα rule, no rule change (m267C §3). -/
theorem Subtype.actElim_leaf_m267C {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {α β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty} {v_l w u : Value}
    (hf : BC.Forgettable D Δ.toBC Γ ∅ false (.mutBorrow α τ_p τ_c)) (hd : BC.LftDead Γ α)
    (hw : ∀ Λ, Subtype D Δ Γ Α Λ v_l w) (hwv : w.toBC = .mutLoan β τ_f)
    (hu : ∀ Λ, Subtype D Δ Γ Α Λ w u) :
    ∀ Λ, Subtype D Δ Γ Α Λ (.activatedResLoan α τ_p τ_c β τ_f v_l) u :=
  fun Λ => .transRule (.activatedResLoanLeft rfl hf hd (hw Λ) hwv) (hu _)

/-- **Gap c is closed by an existing theorem**: an activated reserved loan is LLBCα forgettable
    at `inside` when its BC view is BC-forgettable at `inside`, given its well-formedness,
    validity, hidden lifetimes live and anchors dead (`Forgettable.of_toBC`). Instance at an ARL
    (m267C §5). -/
theorem Forgettable.arl_of_toBC_m267C {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside allowDead : Bool} {a β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty}
    {c : Value} (hD : D.WellFormed)
    (hwf : (Value.activatedResLoan a τ_p τ_c β τ_f c).WellFormed D Δ Γ Α allowDead)
    {Γv : BC.LftCtx} (hval : (Value.activatedResLoan a τ_p τ_c β τ_f c).AllValidLifetimes Γv)
    (hforget : BC.Forgettable D Δ.toBC Γ Α inside
      (Value.activatedResLoan a τ_p τ_c β τ_f c).toBC)
    (hHL : (Value.activatedResLoan a τ_p τ_c β τ_f c).HiddenLive Γ)
    (hanc : (Value.activatedResLoan a τ_p τ_c β τ_f c).AnchorsDead Γ) :
    Forgettable D Δ Γ Α inside (.activatedResLoan a τ_p τ_c β τ_f c) :=
  Forgettable.of_toBC hD hwf hval rfl hforget hHL hanc

/-! ## §4 The corrected step -/

/-- Proof-only: **ActRAISE (corrected, m267C)**: a rewrite of an ACTIVATED RESERVED LOAN of a
    folded field, i.e. an `Env.FoldFieldRewrite` whose old node is an ARL. Inherits from
    `Env.FoldFieldRewrite`: current frame, `ζ = none`, a `LoanSpineAlong false` path ending at the
    node, `∀ Λ, N ≤ u` at the node's index, `u` well formed and valid, the FIELD RE-CHECK and (round
    m269A) the `act_realized` clause. The new node is chosen by the PRODUCER from the field type at
    the node (`Sim/Reorg/ActRaiseProducer276.lean`): an ARL (reserved-loan image,
    `Subtype.actRaise_leaf_m264I`), the realized content (Activate image,
    `Subtype.actElim_leaf_m267C`), or `⊥(some N)` (a `⊥` image). -/
def Env.ActRaiseStep_m267C (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) :
    Prop :=
  ∃ (a : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty) (c u : Value),
    Env.FoldFieldRewrite D Δ Γ (.activatedResLoan a τ_p τ_c β τ_f c) u Ω Ω'

/-- The corrected step keeps everything `Env.FoldFieldRewrite.reorg` keeps (with its two side
    conditions on `u`'s borrows and anchors). -/
theorem Env.ActRaiseStep_m267C.reorg {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles)
    {a : Option Lifetime} {τ_p τ_c : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {c u : Value}
    (h : Env.FoldFieldRewrite D Δ Γ (.activatedResLoan a τ_p τ_c β τ_f c) u Ω Ω')
    (hxr : ∀ {R : PathElems} {y : Value}, Read u R y →
      ((∀ ℓ a₀ a p0 p w, y ≠ .mutBorrow ℓ a₀ a p0 p w) ∧
        (∀ ℓ a₀ t₀ a t, y ≠ .shrBorrow ℓ a₀ t₀ a t)) ∨
        ∃ R', Read (.activatedResLoan a τ_p τ_c β τ_f c) R' y)
    (hanc : ∀ {Γa : BC.LftCtx},
      ((Value.activatedResLoan a τ_p τ_c β τ_f c).AnchorsDead Γa → u.AnchorsDead Γa) ∧
      ((Value.activatedResLoan a τ_p τ_c β τ_f c).AnchorsContained Γa → u.AnchorsContained Γa)) :
    Env.ActRaiseStep_m267C D Δ Γ Ω Ω' ∧ Reorg D Δ Γ Ω Γ Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨hr, -, -, -, hbc, -, hh, ha⟩ := h.reorg hwf hhw hacyc hcc hxr hanc
  exact ⟨⟨a, τ_p, τ_c, β, τ_f, c, u, h⟩, hr, hbc, hh, ha⟩

/-! ## §5 The conservative stored clauses: fold-agnostic ABOVE the activated node only -/

/-- Proof-only: `P` passes an activated node at `Q₀` (`P = Q₀ ++ loan :: R`) and NO folded value
    lies strictly between that node and the end of `P` (folds ABOVE the node are allowed: Stage 2
    proper). The reverse nesting (a fold inside activated content) keeps m257's exemption (m267C
    cp. 5). -/
def Value.ArlContentFoldFree_m267C (root : Value) (P : PathElems) : Prop :=
  ∃ (Q₀ R : PathElems) (u : Value), P = Q₀ ++ .loan :: R ∧ Read root Q₀ u ∧
    ((∃ (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty) (c : Value),
        u = .activatedResBorrow α τ_p β τ_f c) ∨
     (∃ (α : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty) (c : Value),
        u = .activatedResLoan α τ_p τ_c β τ_f c)) ∧
    ∀ (S : PathElems) (e : PathElem) (S' : PathElems) (T : String) (n : Nat)
      (h : Option AdtHeader) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime)
      (ζ : Option Lifetime) (φ : Bool),
      R = S ++ e :: S' → ¬ Read root (Q₀ ++ .loan :: S) (.adt T n false h τs vs ηs ζ φ)

/-- Proof-only: the content of a live reservation that is the DIRECT child of an activated
    reserved loan (m257's class (R-c′)); m264I's `Value.InArlResChild_m264I`, copied. -/
def Value.InArlResChild_m267C (root : Value) (P : PathElems) : Prop :=
  ∃ (Q₀ R : PathElems) (a : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime)
    (τ_f : BC.Ty) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τp : BC.Ty) (w : Value)
    (vis : Bool) (β₀ : Lifetime) (βr : Option Lifetime) (τf : BC.Ty) (τs : List BC.Ty),
    P = Q₀ ++ .loan :: .loan :: R ∧
    Read root Q₀ (.activatedResLoan a τ_p τ_c β τ_f (.resLoan true ℓ α₀ α τp w vis β₀ βr τf τs))

/-- Proof-only: **the conservative M clause** (m267C): m264I's `Env.ContentOffSpineMF_m264I` with
    `InArlArbContent` strengthened to `Value.ArlContentFoldFree_m267C`: an outer member borrow in
    activated content with no fold between the node and it, not in (R-c′), is off the folded
    spine (folds above the node allowed). -/
def Env.ContentOffSpineMC_m267C (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value),
    Ω.OutsideCurFrame π → Ω.bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    (α₀ ∈ Env.memLfts_m210C Γ Ω ∨ ∃ a, α = some a ∧ a ∈ Env.memLfts_m210C Γ Ω) →
    root.ArlContentFoldFree_m267C π.projs → ¬ root.InArlResChild_m267C π.projs →
    ¬ root.FoldedSpineAlong π.projs

/-- Its consumer: such a borrow is on no pin path (so no walk violator, no pass subject), whatever
    folds lie above the activated node. -/
theorem Env.ContentOffSpineMC_m267C.not_pin {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.ContentOffSpineMC_m267C Γ Ω) {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hout : Ω.OutsideCurFrame π) (hget : Ω.bindings[π.pos]? = some (.named x, root))
    (hr : Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hm : α₀ ∈ Env.memLfts_m210C Γ Ω ∨ ∃ a, α = some a ∧ a ∈ Env.memLfts_m210C Γ Ω)
    (hc : root.ArlContentFoldFree_m267C π.projs) (hnr : ¬ root.InArlResChild_m267C π.projs) :
    ¬ root.PinAlong π.projs :=
  fun hp => h π x root ℓ α₀ α τ_p_0 τ_p w hout hget hr hm hc hnr
    (Value.PinAlong.foldedSpine π.projs hp)

/-- The conservative clause's content predicate implies m264I's (`InArlArbContent`). -/
theorem Value.ArlContentFoldFree_m267C.inArlArbContent {root : Value} {P : PathElems}
    (h : root.ArlContentFoldFree_m267C P) : root.InArlArbContent P := by
  obtain ⟨Q₀, R, u, hP, hr, hu, -⟩ := h
  exact ⟨Q₀, R, u, hP, hr, hu⟩

/-- Proof-only (new, round m276A): **the conservative L clause**, restated as m267C says (cp. 5):
    m264I's `Env.ContentOffSpineLF_m264I` with `InArlArbContent` strengthened to
    `Value.ArlContentFoldFree_m267C`: a landing subject of an outer binding, of a hidden or
    non-frozen lifetime, in activated content with no fold between the activated node and it, not
    inside a folded value hiding its chain, not in (R-c′), is off the folded spine. -/
def Env.ContentOffSpineLC_m276A (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (α₀ : Lifetime),
    Ω.bindings[i]? = some (.named x, root) → root.LandSubjectAt P α₀ →
    Ω.curFrame.bindings.length ≤ i → (α₀ ∈ Ω.hidden ∨ α₀ ∉ Γ.frozen) →
    root.ArlContentFoldFree_m267C P → ¬ root.InsideFoldedHidingChainAlong Ω P α₀ →
    ¬ root.InArlResChild_m267C P → ¬ root.FoldedSpineAlong P

/-- Its consumer: such a landing subject is on no pin path. -/
theorem Env.ContentOffSpineLC_m276A.not_pin {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.ContentOffSpineLC_m276A Γ Ω) {i : Nat} {x : String} {root : Value} {P : PathElems}
    {α₀ : Lifetime} (hget : Ω.bindings[i]? = some (.named x, root))
    (hs : root.LandSubjectAt P α₀) (hout : Ω.curFrame.bindings.length ≤ i)
    (hα : α₀ ∈ Ω.hidden ∨ α₀ ∉ Γ.frozen) (hc : root.ArlContentFoldFree_m267C P)
    (hnh : ¬ root.InsideFoldedHidingChainAlong Ω P α₀) (hnr : ¬ root.InArlResChild_m267C P) :
    ¬ root.PinAlong P :=
  fun hp => h i x root P α₀ hget hs hout hα hc hnh hnr (Value.PinAlong.foldedSpine P hp)

end BorrowCheck.LLBCA

end
