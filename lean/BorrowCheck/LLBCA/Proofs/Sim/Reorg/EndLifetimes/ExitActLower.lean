module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLower

/-!
# ActLOWER: re-choosing the future type of a BC-invisible activated reserved loan

`reports/bc3-inv-exitlive-outer.md` §5.1 (crate EO1; KI-d): inside the field `k` of a folded value
`K` read at `Q` along a folded spine, an activated reserved loan `u = ARL(a, τ_p, τ_c, β, τ_f, c)`
at a loan spine `P` gets the future type `τ'_f` (LLBCα Subtype-ActivatedReservedLoan: header
`res_loan … τ_f ≤ res_loan … τ'_f`, content kept, re-check `toBC(c) ≤ mut_loan β τ'_f`). BC sees only
`K`'s header, so the step keeps the BC view; the new field is re-checked against `K`'s field type
(the premise, as for LOWER, `Env.LowerStepAtDepthF`). The exit cascade then NORMs a borrow below
`u` through it (`Env.ActNormStep`) and PINs it. Proof-side.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A node with the same children keeps the mutable-borrow links, when it is not itself a
    mutable borrow. -/
theorem Value.mutBorrowLinked_sameChildren {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {v v' : Value} (hch : ∀ e, v'.childAt e = v.childAt e)
    (hnm : ∀ ℓ α₀ α τ_p_0 τ_p w, v' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hl : v.MutBorrowLinked D Δ Γ Ω) : v'.MutBorrowLinked D Δ Γ Ω := by
  intro Q ℓ' α_b₀ α_b τ_p_0' τ_p' v_c hr
  cases Q with
  | nil => exact absurd (hr.det (.base rfl rfl)).symm (hnm _ _ _ _ _ _)
  | cons e Q =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      exact hl (Read.cons_iff.mpr ⟨c, (hch e) ▸ hc, hrc⟩)

/-- A node with the same children keeps the shared-borrow links, when it is not itself a
    shared borrow. -/
theorem Value.sharedBorrowLinked_sameChildren {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {v v' : Value} (hch : ∀ e, v'.childAt e = v.childAt e)
    (hns : ∀ ℓ β₀ τ₀ β τ, v' ≠ .shrBorrow ℓ β₀ τ₀ β τ)
    (hl : v.SharedBorrowLinked D Δ Γ Ω) : v'.SharedBorrowLinked D Δ Γ Ω := by
  intro Q ℓ' β₀ τ₀ β τ hr
  cases Q with
  | nil => exact absurd (hr.det (.base rfl rfl)).symm (hns _ _ _ _ _)
  | cons e Q =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      exact hl (Read.cons_iff.mpr ⟨c, (hch e) ▸ hc, hrc⟩)

/-- The walk of a node replaced by one with the same children and the same walk shape: the node
    is crossed, its children are kept. -/
theorem Value.walkTree_sameChildren {v v' : Value} (hs : v.WalkShape v')
    (hch : ∀ e, v'.childAt e = v.childAt e) (hhard : v.hardInitLfts = ∅) :
    Nonempty {t : Value.WalkTree v v' // t.WrapGood []} := by
  refine ⟨⟨.node hs (fun e c c' _ hc hc' =>
      have hcc : c = c' := Option.some.inj (hc.symm.trans ((hch e).symm.trans hc'))
      hcc ▸ .same c), fun P' x hcr hx => ?_⟩⟩
  cases hcr with
  | node =>
      cases Read.det hx (.base rfl rfl)
      exact .inl hhard
  | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
      obtain ⟨d, hd, hdx⟩ := Read.cons_iff.mp hx
      have hdc : c₁ = d := Option.some.inj (hc₁.symm.trans hd)
      subst hdc
      have e3 : c₁ = c₁' := Option.some.inj (hc₁.symm.trans ((hch e₁).symm.trans hc₁'))
      subst e3
      exact .inl ((Value.WalkTree.wrapGood_same (P := P₁ ++ [.bot]) P₁ x hcr₁ hdx).resolve_right
        (by simp))

/-- An activated reserved loan whose future type changes keeps its walk shape. -/
theorem Value.walkShape_arlFuture (α : Option Lifetime) (τ_p τ_c : BC.Ty)
    (β : Option Lifetime) (τ_f τ'_f : BC.Ty) (w : Value) :
    (Value.activatedResLoan α τ_p τ_c β τ_f w).WalkShape
      (.activatedResLoan α τ_p τ_c β τ'_f w) where
  child e := by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt]
  source e := by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.forgetSourceAt]
  keep e _ h := by cases e with | _ => simp [Value.forgetSourceAt] at h
  hard := by simp [Value.hardInitLfts]
  ctor := rfl
  fold := rfl
  init := by simp [Value.ownInitLfts]

/-- Proof-only (round m110A, `reports/bc3-wA-m110.md`): **the forgettability of the strict
    ancestors of a rewritten node is kept**: every node of `c` strictly above `P` whose BC view is
    forgettable in `G` (at some index and position) keeps it so when `nv` is written at the rest of
    `P` below it. The covers clause of the same-fold cascade steps whose rewrite is no lowering
    (P-DEMOTE, ActLOWER), read by `Call.Env.KillCarry.of_sameFold_m110A`. -/
def Value.ForgetKeptAbove_m110A (D : BC.DeclCtx) (Δ : TyVarCtx) (G : BC.LftCtx) (c : Value)
    (P : PathElems) (nv : Value) : Prop :=
  ∀ (P₁ P₂ : PathElems) (y y' : Value) (Α : BC.LftSet) (inside : Bool), P = P₁ ++ P₂ → P₂ ≠ [] →
    Read c P₁ y → Write y P₂ nv y' → BC.Forgettable D Δ.toBC G Α inside y.toBC →
    BC.Forgettable D Δ.toBC G Α inside y'.toBC

/-- **ActLOWER below a folded value** (`reports/bc3-inv-exitlive-outer.md` §5.1, crate EO1): in
    the named binding `i`, the folded value `K` is read at `Q` along a folded spine; inside its
    field `k`, the activated reserved loan `ARL(a, τ_p, τ_c, β, τ_f, c)` at the loan spine `P`
    gets the future type `τ'_f`, through the congruence Subtype-ActivatedReservedLoan: the BC
    header `res_loan(a, τ_p, τ_c, β, τ_f) ≤ res_loan(a, τ_p, τ_c, β, τ'_f)`, the content kept,
    and the re-check `toBC(c) ≤ mut_loan β τ'_f`, all at the index of the position. The new
    header is well formed with valid lifetimes. In an OUTER frame the nodes on `P` with a hard
    initial lifetime have it frozen or hidden (round m525B, H0 of `reports/bc3-wI-m523.md`: its one
    reader is `Env.OuterRevealedCovered`, kept by a current-frame write without it; a live
    reservation crossed above the node no longer blocks a current-frame SYNC). The field re-check of the new field against `K`'s field type is the
    premise (as for `Env.LowerStepAtDepthF`). Round 41 (fix of `reports/bc3-inv-actlower.md`
    [K], adopted): the new future type equals the old one up to lifetimes
    (`τ'_f.eraseLifetimes = τ_f.eraseLifetimes`); no producer of the step exists yet. Round m105A
    (`reports/bc3-wA-m105.md`, task 2; `reports/bc3-wA-m100.md` found the step false-leaning for
    the caller kill-steps: the new header *raises* the activated loan's BC view inside the crossed
    borrows' contents): in an outer frame the step records DEMOTE's crossing fact, every mutable
    borrow crossed on `P` keeping its content typed, in every context, across the re-choice.
    Round m110A (`reports/bc3-wA-m110.md`, task 2): in an outer frame the step also records that
    the re-choice keeps the forgettability of the activated loan and of its strict ancestors on
    `P` (`Value.ForgetKeptAbove_m110A`), in the thawed hidden extension: the covers of the tracked
    nodes at or below the loan, which a raise of `τ_f` does not keep by itself. Round m233A (round
    C5 of `reports/bc3-wI-m230.md`): in the current frame the step records (CF) at the written
    position (`Env.CrossNonSubj_m230I`), read by the End kit for F‴ₕ (no producer yet). Round
    m269A (`reports/bc3-wC-m261.md`, correction 1): the new future type keeps the kills of the
    old one (`TyRef0_m257I τ_f τ'_f`), so the step keeps `act_realized` (a raise of a loan lifetime
    of `τ_f`, which BC's re-check admits, would break it); the intended EO1 move (a borrow region
    of `τ_f` set to `∅`) meets it. Round m335A (`reports/bc3-wI-m330.md` cp. 4.2 / 4.5,
    `reports/bc3-wC-m331.md` cp. 3 / 7): the `TyRef0_m257I` clause is DROPPED (`act_realized` is
    stored nowhere and the clause had no reader outside its own kit): the current-frame SYNC (the
    future re-chosen as the field image, `Env.actLower_sync_m335A`) raises a loan layer of `τ_f`,
    which `TyRef0` excludes (`sync_not_tyRef0_m331C`). The `eraseLifetimes` clause of round 41 is
    KEPT: it has readers (the skeleton equality of the P3 / member / TrackedFree exit carries,
    `Call/Frame/ExitP3X.lean`, `MembersExitPass252.lean`, `TrackedFreeExit315.lean`). -/
def Env.ActLowerStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (a : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime)
    (τ_f τ'_f : BC.Ty) (c f' : Value),
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    vs[k].LoanSpineAlong false P ∧
    Read vs[k] P (.activatedResLoan a τ_p τ_c β τ_f c) ∧
    Write vs[k] P (.activatedResLoan a τ_p τ_c β τ'_f c) f' ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P)
      (.resLoan a τ_p τ_c β τ_f) (.resLoan a τ_p τ_c β τ'_f) ∧
    BC.Ty.WellFormed D Δ.toBC (.resLoan a τ_p τ_c β τ'_f) ∧
    τ'_f.ValidLifetimes (Env.hctx Γ Ω) ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P)
      c.toBC (.mutLoan β τ'_f) ∧
    (Ω.curFrame.bindings.length ≤ i → ∀ P' S x, P = P' ++ S → Read vs[k] P' x →
      vs[k].ForgetFreeAlong P' → ∀ a ∈ x.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) ∧
    (Value.activatedResLoan a τ_p τ_c β τ_f c).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    (τ'_f.eraseLifetimes = τ_f.eraseLifetimes ∧
      (Ω.curFrame.bindings.length ≤ i →
        (∀ (P₁ P₂ : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime)
          (τ_p_0' τ_p' : BC.Ty) (w' w'' : Value), P = P₁ ++ .deref :: P₂ →
          Read vs[k] P₁ (.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' w') →
          Write w' P₂ (.activatedResLoan a τ_p τ_c β τ'_f c) w'' →
          ∀ Θ, HasType D Δ Θ ∅ w' τ_p' → HasType D Δ Θ ∅ w'' τ_p') ∧
        (∀ (Α : BC.LftSet) (inside : Bool),
          BC.Forgettable D Δ.toBC (Env.hctx Γ.thaw Ω) Α inside (.resLoan a τ_p τ_c β τ_f) →
          BC.Forgettable D Δ.toBC (Env.hctx Γ.thaw Ω) Α inside (.resLoan a τ_p τ_c β τ'_f)) ∧
        Value.ForgetKeptAbove_m110A D Δ (Env.hctx Γ.thaw Ω) vs[k] P
          (.activatedResLoan a τ_p τ_c β τ'_f c)) ∧
      (¬ Ω.curFrame.bindings.length ≤ i →
        Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .field k :: P⟩)) ∧
    Ω' = Ω.update i out

private theorem actLower_vav_getElem {Γ : BC.LftCtx} :
    ∀ {vs : List Value}, Values.AllValidLifetimes Γ vs →
      ∀ k (hk : k < vs.length), vs[k].AllValidLifetimes Γ
  | [], _, k, hk => by simp at hk
  | _ :: _, h, 0, _ => h.1
  | _ :: _, h, k + 1, hk => actLower_vav_getElem h.2 k (by simpa using hk)

private theorem actLower_vav_set {Γ : BC.LftCtx} {w : Value} (hw : w.AllValidLifetimes Γ) :
    ∀ {vs : List Value}, Values.AllValidLifetimes Γ vs → ∀ k,
      Values.AllValidLifetimes Γ (vs.set k w)
  | [], _, _ => by simp [Values.AllValidLifetimes]
  | _ :: _, h, 0 => ⟨hw, h.2⟩
  | _ :: _, h, k + 1 => ⟨h.1, actLower_vav_set hw h.2 k⟩

/-- **One ActLOWER is a `Reorg-Subtype`** keeping the structural invariants and the BC view (as
    `Env.LowerStepAtDepthF.reorg`, with the leaf Subtype-ActivatedReservedLoan). -/
theorem Env.ActLowerStep.reorg {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hcc : Ω.ClosedCycles) (h : Env.ActLowerStep D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, τ_p, τ_c, β, τ_f, τ'_f,
    c, f', hget, hQ, hrK, hwK, hwfK, hP, hrc, hwP, hhdr, hwhdr, hvalf, hre, -, hcwf, hfre, -,
    rfl⟩ := h
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hwfRoot := hwf.bindingsWf _ hmem
  have halRoot : root.AllValidLifetimes Γh := hwf.allLive_read_hctx hrootRead
  have hHL : root.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
  have hrf : EnvRead Ω ⟨i, Q ++ [.field k]⟩ vs[k] :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
      (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  have hHLf : vs[k].HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  obtain ⟨hwff, hfield⟩ := hwfK.foldedField hk
  -- the leaf: Subtype-ActivatedReservedLoan, content kept
  obtain ⟨hdead, -, hwfc, -⟩ := hcwf
  have hleafSub : ∀ Λ'', Subtype D Δ Γh (Value.alphaAt Γh ΑK vs[k] P) Λ''
      (.activatedResLoan a τ_p τ_c β τ_f c) (.activatedResLoan a τ_p τ_c β τ'_f c) :=
    fun _ => .activatedResLoan rfl rfl hhdr hdead (.refl rfl) hre
  have hleafWf : (Value.activatedResLoan a τ_p τ_c β τ'_f c).WellFormed D Δ Γh
      (Value.alphaAt Γh ΑK vs[k] P) := ⟨hdead, hwhdr, hwfc, hre⟩
  -- the field: LLBCα subtyping and well-formedness
  have hsubf : ∀ Λ', Ω.loanSet ⊆ Λ' → Subtype D Δ Γh ΑK Λ' vs[k] f' := fun Λ' hΛ' =>
    Subtype.write_spine hD P hP (fun h _ => by cases h) hwff hrc hwP
      (hrf.loanSet_subset.trans hΛ') fun Λ'' _ => hleafSub Λ''
  have hwff' : f'.WellFormed D Δ Γh ΑK :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD (hsubf _ subset_rfl)) hleafWf
  have hfty : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Compat D f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
        BC.Subtype D Δ.toBC (Γh.killOpt ζ) ΑK f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
    intro T_d hT hk'
    obtain ⟨hcf, -⟩ := hfield T_d hT hk'
    exact ⟨.trans (BC.Compat.symm
      (Subtype.weak_compat (hsubf _ subset_rfl) hD (hwff.weak hD)).2) hcf, hfre T_d hT hk'⟩
  obtain ⟨hwfK', -⟩ := Value.WellFormed.replaceFoldedField (Λ := Ω.loanSet) hwfK hk hfty
    hwff' hsubf
  -- the root
  have hto : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).toBC =
      (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).toBC := Value.toBC_wrapFoldedField k _
  have hs : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq hD Q hQ hrK hwK hto hwfRoot.to_allowDead (fun Λ' hΛ' =>
      (Value.WellFormed.replaceFoldedField (Λ := Λ') hwfK hk hfty hwff'
        fun Λ'' h => hsubf Λ'' (hΛ'.trans h)).2) _ subset_rfl
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs) hwfK'
  have halK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).AllValidLifetimes Γh :=
    halRoot.read hrK
  obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₅⟩ := halK
  have half : vs[k].AllValidLifetimes Γh := actLower_vav_getElem ha₅ k hk
  have half' : f'.AllValidLifetimes Γh := half.write hwP (by
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := half.read hrc
    exact ⟨h1, h2, h3, h4, h5, hvalf⟩)
  have halOut := halRoot.write hwK
    (show (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).AllValidLifetimes Γh from
      ⟨ha₁, ha₂, ha₃, ha₄, actLower_vav_set half' ha₅ k⟩)
  -- linkage
  have hmbK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).MutBorrowLinked D Δ Γh Ω :=
    hwf.mutBorrowLinked_hctx_of_envRead (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
  have hsbK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).SharedBorrowLinked D Δ Γh Ω :=
    hwf.sharedBorrowLinked_hctx_of_envRead (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
  have hmbf : vs[k].MutBorrowLinked D Δ Γh Ω := hwf.mutBorrowLinked_hctx_of_envRead hrf
  have hsbf : vs[k].SharedBorrowLinked D Δ Γh Ω := hwf.sharedBorrowLinked_hctx_of_envRead hrf
  have hrcE : EnvRead Ω ⟨i, (Q ++ [.field k]) ++ P⟩ (.activatedResLoan a τ_p τ_c β τ_f c) :=
    EnvRead.append hrf hrc
  have hch : ∀ e, (Value.activatedResLoan a τ_p τ_c β τ'_f c).childAt e =
      (Value.activatedResLoan a τ_p τ_c β τ_f c).childAt e := fun e => by
    cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl
  have hmbf' : f'.MutBorrowLinked D Δ Γh Ω := hwP.mutBorrowLinked hmbf
    (Value.mutBorrowLinked_sameChildren hch (fun _ _ _ _ _ _ h => by cases h)
      (hwf.mutBorrowLinked_hctx_of_envRead hrcE))
  have hsbf' : f'.SharedBorrowLinked D Δ Γh Ω := hwP.sharedBorrowLinked hsbf
    (Value.sharedBorrowLinked_sameChildren hch (fun _ _ _ _ _ h => by cases h)
      (hwf.sharedBorrowLinked_hctx_of_envRead hrcE))
  have hmbK' : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).MutBorrowLinked
      D Δ Γh Ω := fun hr => by
    rcases Read.of_replaceFoldedField hk hr (fun _ _ _ _ _ _ _ _ _ h => by cases h) with
      ⟨Q', hQ'⟩ | ⟨R, hR⟩
    · exact hmbK hQ'
    · exact hmbf' hR
  have hsbK' : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).SharedBorrowLinked
      D Δ Γh Ω := fun hr => by
    rcases Read.of_replaceFoldedField hk hr (fun _ _ _ _ _ _ _ _ _ h => by cases h) with
      ⟨Q', hQ'⟩ | ⟨R, hR⟩
    · exact hsbK hQ'
    · exact hsbf' hR
  have hmbOut : out.MutBorrowLinked D Δ Γh Ω :=
    hwK.mutBorrowLinked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead) hmbK'
  have hsbOut : out.SharedBorrowLinked D Δ Γh Ω :=
    hwK.sharedBorrowLinked (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead) hsbK'
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs halOut hwfOut hmbOut hsbOut
    (Value.ACKept.of_anchors (hwK.anchors_of_anchors hrK
      (Value.anchors_setField hk (hwP.anchors_of_anchors hrc ⟨id, id⟩))))
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  have hvv := Env.VariantsValid.update_of_hiddenWf_m637 hwf'.allLive hhw hget hb.hidden_eq
    (hwK.toBC_congr hrK hto)
  exact ⟨Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive hvv),
    hwf', hb.borrowDepAcyclic hD hwf.toWellFormed hwf'.toWellFormed hacyc,
    hcc.update_subtype hl hs, Env.toBC_update_of_toBC hl (hwK.toBC_congr hrK hto),
    hb, hb.hidden_eq, hb.anchors_eq⟩

/-- An ActLOWER inside the field `k` of a folded value read at `Q` keeps the unreserved loans. -/
theorem Write.resKept_actLowerAtDepth {root out f' c : Value} {Q P : PathElems} {T : String}
    {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    {a β : Option Lifetime} {τ_p τ_c τ_f τ'_f : BC.Ty} (hk : k < vs.length)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hrc : Read vs[k] P (.activatedResLoan a τ_p τ_c β τ_f c))
    (hwP : Write vs[k] P (.activatedResLoan a τ_p τ_c β τ'_f c) f') : root.ResKept out := by
  have hget : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hwK' : Write (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P)
      (.activatedResLoan a τ_p τ_c β τ'_f c)
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) :=
    .fieldAdt rfl hget rfl rfl hwP
  have hrK' : Read (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P)
      (.activatedResLoan a τ_p τ_c β τ_f c) := .fieldAdt rfl hget rfl hrc
  exact hwK.resKept_of fun r hr => by
    obtain rfl := hr.det hrK
    exact hwK'.resKept_of fun r' hr' x hx => by
      obtain rfl := hr'.det hrK'
      simpa [Value.resFalseLoans] using hx

/-- **ActLOWER in any frame, retarget data** (as `Env.RetargetFacts.lowerStepAtDepthF`): the walk
    crosses the loan spine and the activated reserved loan, which has no hard initial lifetime;
    in an outer frame the spine nodes with one have it frozen or hidden (the step's premise); in
    the current frame `Env.OuterRevealedCovered` is kept by any write (round m525B). -/
theorem Env.RetargetFacts.actLowerStep {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.ActLowerStep D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.RetargetFacts D Δ Γ Ω Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.anchors = Ω.anchors := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨hr, -, -, -, hto, hb, hh, ha⟩ :=
    h.reorg hwf hinv.hiddenWf hinv.borrowDepAcyclic hinv.closedCycles
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, τ_p, τ_c, β, τ_f, τ'_f,
    c, f', hget, -, hrK, hwK, -, hP, hrc, hwP, -, -, -, -, hP37, -, -, -, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hctK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).IsContentContainer := by
    simp [Value.IsContentContainer]
  have hKc : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).childAt (.field k) =
      some vs[k] := by simp [Value.childAt, hk]
  have hwe : Write root (Q ++ [.field k]) f' out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)) hwK
  have hto' : out.toBC = root.toBC := Write.toBC_through hwe hrK hctK
  have hin' : out.initLfts = root.initLfts :=
    Write.initLfts_congr hwK hrK (by rw [Value.IsContentContainer.initLfts_eq hctK,
      Value.IsContentContainer.initLfts_eq (by simp [Value.IsContentContainer])])
  obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spine
    (let ⟨⟨t₀, ht₀⟩⟩ := Value.walkTree_sameChildren
      (Value.walkShape_arlFuture a τ_p τ_c β τ_f τ'_f c) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (by simp [Value.hardInitLfts]); ⟨⟨t₀, ht₀.spineGood⟩⟩)
    P hP hrc hwP
  have horc : Env.OuterRevealedCovered D Δ Γ (Ω.update i out) := by
    by_cases hcur : i < Ω.curFrame.bindings.length
    · exact hinv.outerRevealedCovered.of_outFrames_hctx
        (fun p hp => by rwa [Env.outFrames_bindings_update_of_lt Ω i out hcur] at hp)
        (fun a => by rw [hh]) hb.hctx_eq
    refine Env.OuterRevealedCovered.walk hinv.outerRevealedCovered hwf hinv.hiddenWf hl hrK
      hctK hKc hwe t (fun P' y hcr hy hff a' ha' => ?_) (fun a => by rw [hh]) hb.hctx_eq
    rcases ht P' y hcr hy with h0 | ⟨S, hS⟩
    · rw [h0] at ha'
      exact absurd ha' (Finset.notMem_empty a')
    · exact hP37 (Nat.le_of_not_lt hcur) P' S y hS hy hff a' ha'
  exact ⟨hr, Env.RetargetFacts.updateAny hinv.hiddenWf hget hb hh hto' hin'
    (Write.resKept_actLowerAtDepth hk hrK hwK hrc hwP) horc
    (fun _ => Value.AnchStep_m155I.fold_m158I hrK hwK), hto, ha⟩

/-- **ActLOWER keeps the FKS-free part of `sim_inv` in any frame** (as
    `Env.LowerStepAtDepthF.simInvariantCore_outer`). -/
theorem Env.ActLowerStep.simInvariantCore_outer {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.ActLowerStep D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantCore D Δ Γ Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨hr, hf, hto, ha⟩ := Env.RetargetFacts.actLowerStep hinv h
  exact ⟨hr, hf.simInvariantCore hinv, hto, hf.hidden, ha⟩

end BorrowCheck.LLBCA

end
