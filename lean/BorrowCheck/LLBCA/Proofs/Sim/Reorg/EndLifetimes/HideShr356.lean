module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActDemote339

/-!
# ActHIDE: hiding a subsumed shared loan below an activated reserved node (round m356B)

`reports/bc3-wI-m336.md` (R8a′–R8a⁗, class A+ of (R-c′); crate KOA): the live-reservation child
of an activated reserved node `u` re-checks only by ACTIVATION at a non-empty filter, because its
current holds a visible shared loan `SL(true, ℓ₂, γ, w)` subsumed (through the filter) by a live
lifetime of the reservation's index. ActDEMOTE (`Env.ActDemoteStep_m334I`, content kept) needs the
current below the promise at `∅`, which the visible loan prevents. **ActDEMOTE-H** = hide the
subsumed loan, then ActDEMOTE: the hiding is the existing LLBCα rule Subtype-SharedLoan with
`vis' = false` (`Value.hideShr_subtype_m81D`), its well-formedness the existing
`Write.hideSubsumed_wellFormed` (a live cover at the loan's index), its BC view only goes DOWN
(`Write.hide_image`, at every context and index: no crossing typing is lost). It is its own cascade
kind, **ActHIDE** (`Env.ActHideStep_m356B`): one shared loan's visibility flag, read at a loan
spine of `u`'s content, is cleared (round m416A, ActHIDE-X of `reports/bc3-wI-m406.md` R4 as
corrected by `reports/bc3-wC-m408.md`: the spine may cross mutable borrows — the former clause
`Value.NoMbAbove_m356B` is deleted; a crossed borrow keeps every typing of its content,
`Write.hideCross_m408C`); `u`'s header is kept (its BC view is
the header), the new content re-checks against `u`'s stored type. The written node has the
children of the overwritten one (`Value.SameFold.hide_m356B`): every cascade consumer treats it as
a header change (`Value.HeaderChange`'s fifth alternative). In an outer frame the nodes strictly
above the loan on its path have their hard initial lifetimes frozen or hidden (for the covers).
Proof-side; no rule or invariant changes.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **ActHIDE** (round m356B; ActHIDE-X since round m416A: the loan spine may cross mutable
    borrows): in the named binding `i`, in any frame, the activated reserved
    node `u` read at `Q` along a folded spine holds, at a loan spine `S` of its content `c`,
    a visible shared loan `SL(true, ℓ, γ, w)` whose lifetime is
    covered by a live member of the index at its position; the loan is hidden (Subtype-SharedLoan,
    `vis' = false`), and the new content re-checks against `u`'s stored type. In an outer frame,
    the nodes on `S` have their hard initial lifetimes frozen or hidden. -/
def Env.ActHideStep_m356B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (u c c' : Value) (τ_s : BC.Ty)
    (S : PathElems) (ℓ : LoanId) (γ : Option Lifetime) (w : Value),
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q u ∧ Write root Q (u.actSet c') out ∧
    u.actStored = some τ_s ∧ u.childAt .loan = some c ∧
    u.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    c.LoanSpineAlong false S ∧
    Read c S (.shrLoan true ℓ γ w) ∧ Write c S (.shrLoan false ℓ γ w) c' ∧
    (∃ γ' ∈ Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c S,
      BC.LftLe (Env.hctx Γ Ω) γ γ' ∧ ¬ BC.LftDead (Env.hctx Γ Ω) γ') ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC τ_s ∧
    (Ω.curFrame.bindings.length ≤ i →
      ∀ (S₁ S₂ : PathElems) (y : Value), S = S₁ ++ S₂ → Read c S₁ y →
        ∀ a ∈ y.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) ∧
    Ω' = Ω.update i out

/-- Proof-only (round m356B): **a sequence of ActHIDE data** from the content `c` of an activated
    node to `c'` — each step hides, at a loan spine `S` (a pin path; since round m416A it may cross
    mutable borrows) of
    the current content, a visible shared loan covered by a LIVE member of the index at its
    position (`Value.alphaAt Γh ΑK`, `ΑK` the node's index), the hard initial lifetimes on `S`
    satisfying `G` (in an outer frame: frozen or hidden). The data of m336I's hiding set `S`
    (`reports/bc3-wI-m336.md` cp. 1), realized one loan at a time. -/
inductive Value.HideSeq_m356B (Γh : BC.LftCtx) (ΑK : BC.LftSet) (G : Lifetime → Prop) :
    Value → Value → Prop
  | refl (c : Value) : Value.HideSeq_m356B Γh ΑK G c c
  | step {c c₁ c₂ : Value} {S : PathElems} {ℓ : LoanId} {γ : Option Lifetime} {w : Value} :
      Value.HideSeq_m356B Γh ΑK G c c₁ →
      c₁.LoanSpineAlong false S → c₁.PinAlong S →
      Read c₁ S (.shrLoan true ℓ γ w) → Write c₁ S (.shrLoan false ℓ γ w) c₂ →
      (∃ γ' ∈ Value.alphaAt Γh ΑK c₁ S, BC.LftLe Γh γ γ' ∧ ¬ BC.LftDead Γh γ') →
      (∀ (S₁ S₂ : PathElems) (y : Value), S = S₁ ++ S₂ → Read c₁ S₁ y →
        ∀ a ∈ y.hardInitLfts, G a) →
      Value.HideSeq_m356B Γh ΑK G c c₂

/-- Re-setting the content of an activated node twice is setting it once. -/
theorem Value.actSet_actSet_m356B {u : Value} {τ : BC.Ty} (h : u.actStored = some τ)
    (c₁ c₂ : Value) : (u.actSet c₁).actSet c₂ = u.actSet c₂ := by
  cases u with
  | activatedResBorrow => rfl
  | activatedResLoan => rfl
  | _ => simp [Value.actStored] at h

/-- Setting the content an activated node has is the identity. -/
theorem Value.actSet_self_m356B {u c : Value} {τ : BC.Ty} (h : u.actStored = some τ)
    (hc : u.childAt .loan = some c) : u.actSet c = u := by
  cases u with
  | activatedResBorrow =>
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      rfl
  | activatedResLoan =>
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      rfl
  | _ => simp [Value.actStored] at h

/-- The content and the stored type of an activated node whose content is re-set. -/
theorem Value.actSet_facts_m356B {u : Value} {τ : BC.Ty} (h : u.actStored = some τ) (c : Value) :
    (u.actSet c).childAt .loan = some c ∧ (u.actSet c).actStored = some τ := by
  cases u with
  | activatedResBorrow => exact ⟨rfl, h⟩
  | activatedResLoan => exact ⟨rfl, h⟩
  | _ => simp [Value.actStored] at h

/-- The hidden loan has the children of the visible one. -/
theorem Value.childAt_shrHide_m356B {ℓ : LoanId} {γ : Option Lifetime} {w : Value}
    (e : PathElem) :
    (Value.shrLoan false ℓ γ w).childAt e = (Value.shrLoan true ℓ γ w).childAt e := by
  cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl

/-- Hiding keeps the walk shape. -/
theorem Value.walkShape_shrHide_m356B (ℓ : LoanId) (γ : Option Lifetime) (w : Value) :
    (Value.shrLoan true ℓ γ w).WalkShape (.shrLoan false ℓ γ w) where
  child e := by
    cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt]
  source e := by
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt]
  keep e _ h := by
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.forgetSourceAt] at h
  hard := subset_rfl
  ctor := rfl
  fold := rfl
  init := rfl

/-- The walk of ActHIDE's node: the node is crossed, its child kept. -/
theorem Value.walkTree_shrHide_m356B (ℓ : LoanId) (γ : Option Lifetime) (w : Value) :
    Nonempty {t : Value.WalkTree (.shrLoan true ℓ γ w) (.shrLoan false ℓ γ w) //
      t.SpineGood []} := by
  refine ⟨⟨.node (Value.walkShape_shrHide_m356B ℓ γ w)
    (fun e c c' _ hc hc' =>
      have h : c = c' :=
        Option.some.inj (hc.symm.trans ((Value.childAt_shrHide_m356B e).symm.trans hc'))
      h ▸ .same c), fun P' x hcr hx => ?_⟩⟩
  cases hcr with
  | node => exact .inr ⟨[], rfl⟩
  | @child _ _ _ _ e₁ c₁ c₁' _ hc₁ hc₁' P₁ hcr₁ =>
      have e3 : c₁ = c₁' :=
        Option.some.inj (hc₁.symm.trans ((Value.childAt_shrHide_m356B e₁).symm.trans hc₁'))
      subst e3
      cases hcr₁

/-- **ActHIDE's write keeps the peeled per-root form's step** (the peel removes shared loans). -/
theorem Value.AnchStep_m155I.shrHide_m356B {root out : Value} {W : PathElems} {ℓ : LoanId}
    {γ : Option Lifetime} {w : Value} (hr : Read root W (.shrLoan true ℓ γ w))
    (hw : Write root W (.shrLoan false ℓ γ w) out) : root.AnchStep_m155I out := by
  rintro G - h
  obtain ⟨W', hw', hr', -⟩ := hw.peelW_m158I
  unfold Value.AnchStoredP_m155I at h ⊢
  exact h.of_skel_m166A (Write.skel_eq_m166A hw' (hr' _ hr)
    (by simp only [Value.peelW_m155I]))

/-- The read and the write of an ActHIDE at its position. -/
theorem Env.ActHideStep_m356B.pos {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env} (h : Env.ActHideStep_m356B D Δ Γ i Ω Ω') :
    ∃ (x : String) (root out : Value) (Q S : PathElems) (u c c' : Value) (τ_s : BC.Ty)
      (ℓ : LoanId) (γ : Option Lifetime) (w : Value),
      Ω.bindings[i]? = some (.named x, root) ∧ Read root Q u ∧ Write root Q (u.actSet c') out ∧
      u.actStored = some τ_s ∧ u.childAt .loan = some c ∧ c.LoanSpineAlong false S ∧
      Read c S (.shrLoan true ℓ γ w) ∧ Write c S (.shrLoan false ℓ γ w) c' ∧
      Read root (Q ++ .loan :: S) (.shrLoan true ℓ γ w) ∧
      Write root (Q ++ .loan :: S) (.shrLoan false ℓ γ w) out ∧
      Write u (.loan :: S) (.shrLoan false ℓ γ w) (u.actSet c') ∧ Ω' = Ω.update i out := by
  obtain ⟨x, root, out, Q, u, c, c', τ_s, S, ℓ, γ, w, hget, -, hrK, hwK, hs, hc, -, hS,
    hrc, hwP, -, -, -, rfl⟩ := h
  obtain ⟨hrAll, hwAll, -, hwu, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  exact ⟨x, root, out, Q, S, u, c, c', τ_s, ℓ, γ, w, hget, hrK, hwK, hs, hc, hS, hrc, hwP,
    hrAll, hwAll, hwu, rfl⟩

/-- **One ActHIDE is a `Reorg-Subtype`** keeping the structural invariants and the BC view (as
    `Env.ActNormStep.reorg`, with the leaf Subtype-SharedLoan at `vis' = false`). -/
theorem Env.ActHideStep_m356B.reorg {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hcc : Ω.ClosedCycles)
    (h : Env.ActHideStep_m356B D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨x, root, out, Q, u, c, c', τ_s, S, ℓ, γ, w, hget, hQ, hrK, hwK, hs, hc, hwfK, hS,
    hrc, hwP, hcov, hre, -, rfl⟩ := h
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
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
  have hrf : EnvRead Ω ⟨i, Q ++ [.loan]⟩ c :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK) (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)
  have hHLf : c.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  have hwff : c.WellFormed D Δ Γh ΑK := Value.actStored_wellFormed hs hc hwfK
  -- the content: LLBCα subtyping and well-formedness
  have hcov' : BC.LftDead Γh γ ∨ ∃ γ' ∈ Value.alphaAt Γh ΑK c S, BC.LftLe Γh γ γ' := by
    obtain ⟨γ', hγ', hle, -⟩ := hcov
    exact .inr ⟨γ', hγ', hle⟩
  have hsubf : ∀ Λ', Ω.loanSet ⊆ Λ' → Subtype D Δ Γh ΑK Λ' c c' := fun Λ' hΛ' =>
    Subtype.write_spine hD S hS (fun h => by cases h) hwff hrc hwP
      (hrf.loanSet_subset.trans hΛ') fun _ _ =>
        .shrLoan rfl rfl BC.LftLe.refl (fun _ => hcov') (.refl rfl)
  have hwff' : c'.WellFormed D Δ Γh ΑK :=
    Write.hideSubsumed_wellFormed hD hrc hwP hwff hcov hHLf
  have hwfK' : (u.actSet c').WellFormed D Δ Γh ΑK := Value.WellFormed.actSet hs hwfK hwff' hre
  -- the root
  have hto : (u.actSet c').toBC = u.toBC := Value.actStored_toBC hs c'
  have hs' : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq hD Q hQ hrK hwK hto hwfRoot.to_allowDead (fun Λ' hΛ' =>
      Subtype.actSet hs hc hwfK (hsubf Λ' hΛ') hre) _ subset_rfl
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs') hwfK'
  have halOut := halRoot.write hwAll (by
    have h := halRoot.read hrAll
    simpa only [Value.AllValidLifetimes] using h)
  -- linkage
  have hrcE : EnvRead Ω ⟨i, Q ++ .loan :: S⟩ (.shrLoan true ℓ γ w) := .base hl hrAll
  have hmbOut : out.MutBorrowLinked D Δ Γh Ω :=
    hwAll.mutBorrowLinked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead)
      (Value.mutBorrowLinked_sameChildren Value.childAt_shrHide_m356B
        (fun _ _ _ _ _ _ h => by cases h) (hwf.mutBorrowLinked_hctx_of_envRead hrcE))
  have hsbOut : out.SharedBorrowLinked D Δ Γh Ω :=
    hwAll.sharedBorrowLinked (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead)
      (Value.sharedBorrowLinked_sameChildren Value.childAt_shrHide_m356B
        (fun _ _ _ _ _ h => by cases h) (hwf.sharedBorrowLinked_hctx_of_envRead hrcE))
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs' halOut hwfOut hmbOut hsbOut
    (Value.ACKept.of_anchors (hwAll.anchors_of_anchors hrAll ⟨id, id⟩))
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  have hvv := Env.VariantsValid.update_of_hiddenWf_m637 hwf'.allLive hhw hget hb.hidden_eq
    (hwK.toBC_congr hrK hto)
  exact ⟨Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive hvv),
    hwf', hb.borrowDepAcyclic hD hwf.toWellFormed hwf'.toWellFormed hacyc,
    hcc.update_subtype hl hs', Env.toBC_update_of_toBC hl (hwK.toBC_congr hrK hto),
    hb, hb.hidden_eq, hb.anchors_eq⟩

/-- **ActHIDE, retarget data**: in the current frame `Env.RetargetFacts.updateCur`; in an outer
    frame `Env.RetargetFacts.updateAny`, the covers by the walk of the write (the nodes on the
    loan's path have their hard initial lifetimes frozen or hidden, the step's outer clause) and
    the anchor step `Value.AnchStep_m155I.shrHide_m356B`. -/
theorem Env.RetargetFacts.actHideStep_m356B {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.ActHideStep_m356B D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.RetargetFacts D Δ Γ Ω Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.anchors = Ω.anchors := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨hr, -, -, -, hto, hb, hh, ha⟩ :=
    h.reorg hwf hinv.hiddenWf hinv.borrowDepAcyclic hinv.closedCycles
  obtain ⟨x, root, out, Q, u, c, c', τ_s, S, ℓ, γ, w, hget, -, hrK, hwK, hs, hc, -, hS,
    hrc, hwP, -, -, hout, rfl⟩ := h
  obtain ⟨hrAll, hwAll, hru, hwu, hwe⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  obtain ⟨hctK, hctK'⟩ := Value.actStored_contentContainer hs c'
  have hto' : out.toBC = root.toBC := Write.toBC_through hwe hrK hctK
  have hres : root.ResKept out := hwK.resKept_of fun r hr' => by
    obtain rfl := hr'.det hrK
    exact hwu.resKept_of fun r' hr'' x hx => by
      obtain rfl := hr''.det hru
      simpa [Value.resFalseLoans] using hx
  by_cases hfr : Ω.curFrame.bindings.length ≤ i
  · have hcl := hout hfr
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    have hin' : out.initLfts = root.initLfts :=
      Write.initLfts_congr hwK hrK (by rw [Value.IsContentContainer.initLfts_eq hctK,
        Value.IsContentContainer.initLfts_eq hctK'])
    obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spine (Value.walkTree_shrHide_m356B ℓ γ w)
      S hS hrc hwP
    have horc : Env.OuterRevealedCovered D Δ Γ (Ω.update i out) := by
      refine Env.OuterRevealedCovered.walk hinv.outerRevealedCovered hwf hinv.hiddenWf hl hrK
        hctK hc hwe t (fun P' y hcr hy _ a' ha' => ?_) (fun a => by rw [hh]) hb.hctx_eq
      rcases ht P' y hcr hy with h0 | ⟨S', hS'⟩
      · rw [h0] at ha'
        exact absurd ha' (Finset.notMem_empty a')
      · exact hcl P' S' y hS' hy a' ha'
    exact ⟨hr, Env.RetargetFacts.updateAny hinv.hiddenWf hget hb hh hto' hin' hres horc
      (fun _ => Value.AnchStep_m155I.shrHide_m356B hrAll hwAll), hto, ha⟩
  · exact ⟨hr, Env.RetargetFacts.updateCur hinv.hiddenWf hinv.outerRevealedCovered hget
      (Nat.lt_of_not_le hfr) hb hh hto' hres, hto, ha⟩

/-- **The crossed-borrow arm of ActHIDE-X, from `Write.hide_image`** (round m416A; m408C's
    `Tests/M408CStepsScratch.lean`): a mutable borrow crossed above the hidden loan keeps every
    typing of its content, in every context (the content's BC view only goes down). -/
theorem Write.hideCross_m408C {D : BC.DeclCtx} {Δ : TyVarCtx} {c w₀ w v : Value}
    {P₁ P₂ : PathElems} {ℓ : LoanId} {γ : Option Lifetime} {ℓ' : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    (hrc : Read c (P₁ ++ .deref :: P₂) (.shrLoan true ℓ γ v))
    (hr₁ : Read c P₁ (.mutBorrow ℓ' α₀ α τ_p_0 τ_p w₀))
    (hw : Write w₀ P₂ (.shrLoan false ℓ γ v) w) (hwc : c.WeakWellFormed D Δ)
    (G : BC.LftCtx) (ht : HasType D Δ G ∅ w₀ τ_p) : HasType D Δ G ∅ w τ_p := by
  obtain ⟨m, hm, hmP⟩ := Read.split hrc
  obtain rfl := Read.det hm hr₁
  obtain ⟨d, hd, hdn⟩ := Read.cons_iff.mp hmP
  simp only [Value.childAt, Option.some.injEq] at hd
  subst hd
  have hrw : Read c (P₁ ++ [.deref]) w₀ := hr₁.append (Read.cons_iff.mpr ⟨w₀, rfl, .base rfl rfl⟩)
  have hsub := Write.hide_image hdn hw (hwc.read hrw) G ∅
  unfold HasType at ht ⊢
  exact BC.Subtype.trans hsub ht

/-- **ActHIDE keeps the FKS-free part of `sim_inv`** (as `Env.ActDemoteStep_m334I.simInvariantCore`). -/
theorem Env.ActHideStep_m356B.simInvariantCore {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.ActHideStep_m356B D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantCore D Δ Γ Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨hr, hf, hto, ha⟩ := Env.RetargetFacts.actHideStep_m356B hinv h
  exact ⟨hr, hf.simInvariantCore hinv, hto, hf.hidden, ha⟩

end BorrowCheck.LLBCA

end
