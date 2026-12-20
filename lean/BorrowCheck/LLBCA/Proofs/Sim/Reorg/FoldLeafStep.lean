module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitDemote
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPass

/-!
# A generic leaf step below a folded value (P-RELAX, P-DEMOTE in the fold pass)

KI-d part 2, round 2 (`reports/bc3-inv-rlrec.md` §6.1, R27.14, R27.11.1). The steps LOWER,
P-DEMOTE and P-RELAX all rewrite one node `u ↦ u'` at a loan spine `P` inside the field `k` of a
folded value `K` read at `Q` along a folded spine, by a leaf LLBCα `Reorg-Subtype` that keeps the
children of the node; BC sees only `K`'s header, so the BC view is kept, and the new field is
re-checked against `K`'s field type (a premise). `Env.LeafStepAtDepthF` states the step once, with
the walk-tree premise P37 (b) **guarded to outer frames** (`reports/bc3-inv-fp1326-residues.md`
item 2 (d2): P37 is consumed only by `outer_revealed_covered`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem leaf_vav_getElem {Γ : BC.LftCtx} :
    ∀ {vs : List Value}, Values.AllValidLifetimes Γ vs →
      ∀ k (hk : k < vs.length), vs[k].AllValidLifetimes Γ
  | [], _, k, hk => by simp at hk
  | _ :: _, h, 0, _ => h.1
  | _ :: _, h, k + 1, hk => leaf_vav_getElem h.2 k (by simpa using hk)

private theorem leaf_vav_set {Γ : BC.LftCtx} {w : Value} (hw : w.AllValidLifetimes Γ) :
    ∀ {vs : List Value}, Values.AllValidLifetimes Γ vs → ∀ k,
      Values.AllValidLifetimes Γ (vs.set k w)
  | [], _, _ => by simp [Values.AllValidLifetimes]
  | _ :: _, h, 0 => ⟨hw, h.2⟩
  | _ :: _, h, k + 1 => ⟨h.1, leaf_vav_set hw h.2 k⟩

/-- The spine of a write below folded values enters no `⊥` and no variable payload. -/
theorem Value.FoldedSpineAlong.var_bot_not_mem : ∀ {v : Value} {P : PathElems},
    v.FoldedSpineAlong P → PathElem.var ∉ P ∧ PathElem.bot ∉ P
  | _, [], _ => by simp
  | .box _, .deref :: _, h | .mutBorrow _ _ _ _ _ _, .deref :: _, h
  | .fakeMutLoan _ _, .loan :: _, h | .shrLoan _ _ _ _, .loan :: _, h
  | .resLoan true _ _ _ _ _ _ _ _ _ _, .loan :: _, h
  | .activatedResLoan _ _ _ _ _ _, .loan :: _, h
  | .activatedResBorrow _ _ _ _ _, .loan :: _, h
  | .ifThenElse _ _ _ _ _, .ifThenElse :: _, h => by
      simp only [List.mem_cons, reduceCtorEq, false_or]
      exact Value.FoldedSpineAlong.var_bot_not_mem (v := _) h
  | .tuple _, .field _ :: _, h | .adt _ _ _ _ _ _ _ _ _, .field _ :: _, h
  | .variants _ _ _ _ _, .field _ :: _, h => by
      obtain ⟨w, -, hw⟩ := h
      simp only [List.mem_cons, reduceCtorEq, false_or]
      exact Value.FoldedSpineAlong.var_bot_not_mem hw

/-- Proof-only: **a leaf rewrite at depth below a folded value**: in the named binding `i`, inside
    the field `k` of the folded value `K` read at `Q`, the node `u` at the loan spine `P` (no
    activated node crossed) becomes `u'` by a leaf `Reorg-Subtype` at the index of its position;
    `u'` keeps `u`'s children, is no (shared) borrow nor variable payload, keeps the open mutable
    borrows, the valid lifetimes, the anchors and the
    unreserved loans, and has a walk tree; in an outer frame the crossed nodes with a hard initial
    lifetime have it frozen or hidden; the new field re-checks against `K`'s field type. (Round
    m144A: the leaf-landing conjunct `Value.LeafLandM14` of round m15 is deleted with the row
    `relaxLanding`: its only reader transported the stored outer landing clause, and every leaf
    step the pass takes is of the current frame.) Round m468A: the walk tree is asked in an outer
    frame only (its one reader, `outer_revealed_covered` of an outer-frame write); NUNFOLD
    (`Env.NestedUnfoldStep_m468A.toLeaf_m468A`), a current-frame leaf, has none (it changes
    `Value.foldInfo`, which `Value.WalkShape` keeps). -/
def Env.LeafStepAtDepthF (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (u u' f' : Value),
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    vs[k].LoanSpineAlong false P ∧ Read vs[k] P u ∧ Write vs[k] P u' f' ∧
    (∀ Λ, Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) Λ u u') ∧
    u'.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    (u.AllValidLifetimes (Env.hctx Γ Ω) → u'.AllValidLifetimes (Env.hctx Γ Ω)) ∧
    (∀ e, u'.childAt e = u.childAt e) ∧
    (∀ ℓ α₀ α τ_p_0 τ_p w, u' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
    (∀ ℓ β₀ τ₀ β τ, u' ≠ .shrBorrow ℓ β₀ τ₀ β τ) ∧ (∀ name w, u' ≠ .var name w) ∧
    u'.openMbCount = u.openMbCount ∧
    (∀ {Γa : BC.LftCtx}, (u.AnchorsDead Γa → u'.AnchorsDead Γa) ∧
      (u.AnchorsContained Γa → u'.AnchorsContained Γa)) ∧
    u.ResKept u' ∧
    (Ω.curFrame.bindings.length ≤ i → Nonempty {t : Value.WalkTree u u' // t.SpineGood []}) ∧
    (Ω.curFrame.bindings.length ≤ i → ∀ P' S x, P = P' ++ S → Read vs[k] P' x →
      vs[k].ForgetFreeAlong P' → ∀ a ∈ x.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    /- round m203A: a folded leaf hiding lifetimes stays folded with the same hidden list (the
       rider of `Value.MbFoldBack_m119D.same`, for F‴ₕ) -/
    (∀ T' n' h τs' vs' ηs' ζ' φ', u = .adt T' n' false h τs' vs' ηs' ζ' φ' →
      ηs' = [] ∨ ∃ T'' n'' h' τs'' vs'' ζ'' φ'', u' = .adt T'' n'' false h' τs'' vs'' ηs' ζ'' φ'') ∧
    Ω' = Ω.update i out

/-- **A leaf rewrite at depth is a `Reorg-Subtype`** keeping the structural invariants and the
    BC view (the common proof of `Env.LowerStepAtDepthF.reorg` and
    `Env.DemoteStepAtDepthF.reorg`). -/
theorem Env.LeafStepAtDepthF.reorg {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {i : Nat}
    {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hcc : Ω.ClosedCycles)
    (h : Env.LeafStepAtDepthF D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, u, u', f', hget, hQ, hrK, hwK,
    hwfK, hP, hrc, hwP, hleafSub, hleafWf, hleafVal, hch, hnmb, hnsb, -, -, hak, -, -, -, hfre,
    -, rfl⟩ := h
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
  have half : vs[k].AllValidLifetimes Γh := leaf_vav_getElem ha₅ k hk
  have half' : f'.AllValidLifetimes Γh := half.write hwP (hleafVal (half.read hrc))
  have halOut := halRoot.write hwK
    (show (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).AllValidLifetimes Γh from
      ⟨ha₁, ha₂, ha₃, ha₄, leaf_vav_set half' ha₅ k⟩)
  have hmbK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).MutBorrowLinked D Δ Γh Ω :=
    hwf.mutBorrowLinked_hctx_of_envRead (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
  have hsbK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).SharedBorrowLinked D Δ Γh Ω :=
    hwf.sharedBorrowLinked_hctx_of_envRead (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
  have hmbf : vs[k].MutBorrowLinked D Δ Γh Ω := hwf.mutBorrowLinked_hctx_of_envRead hrf
  have hsbf : vs[k].SharedBorrowLinked D Δ Γh Ω := hwf.sharedBorrowLinked_hctx_of_envRead hrf
  have hrcE : EnvRead Ω ⟨i, (Q ++ [.field k]) ++ P⟩ u := EnvRead.append hrf hrc
  have hmbf' : f'.MutBorrowLinked D Δ Γh Ω := hwP.mutBorrowLinked hmbf
    (Value.mutBorrowLinked_sameChildren hch hnmb (hwf.mutBorrowLinked_hctx_of_envRead hrcE))
  have hsbf' : f'.SharedBorrowLinked D Δ Γh Ω := hwP.sharedBorrowLinked hsbf
    (Value.sharedBorrowLinked_sameChildren hch hnsb (hwf.sharedBorrowLinked_hctx_of_envRead hrcE))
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
      (Value.anchors_setField hk (hwP.anchors_of_anchors hrc hak))))
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  have hvv := Env.VariantsValid.update_of_hiddenWf_m637 hwf'.allLive hhw hget hb.hidden_eq
    (hwK.toBC_congr hrK hto)
  exact ⟨Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive hvv),
    hwf', hb.borrowDepAcyclic hD hwf.toWellFormed hwf'.toWellFormed hacyc,
    hcc.update_subtype hl hs, Env.toBC_update_of_toBC hl (hwK.toBC_congr hrK hto),
    hb, hb.hidden_eq, hb.anchors_eq⟩

/-- **A leaf rewrite at depth, retarget data, in any frame**: in the current frame the outer
    frames are untouched (`Env.OuterRevealedCovered.of_outFrames_hctx`); in an outer frame the
    walk crosses the loan spine and the leaf, whose crossed hard initial lifetimes are frozen or
    hidden (the guarded P37). -/
theorem Env.RetargetFacts.leafStepAtDepthF {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.LeafStepAtDepthF D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.RetargetFacts D Δ Γ Ω Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.anchors = Ω.anchors := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨hr, -, -, -, hto, hb, hh, ha⟩ :=
    h.reorg hwf hinv.hiddenWf hinv.borrowDepAcyclic hinv.closedCycles
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, u, u', f', hget, -, hrK, hwK,
    -, hP, hrc, hwP, -, -, -, -, -, -, -, -, -, hres, hleaf, hP37, -, -, rfl⟩ := h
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
  have hrK' : Read root (Q ++ .field k :: P) u :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrc)
  have hwK' : Write root (Q ++ .field k :: P) u' out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have horc : Env.OuterRevealedCovered D Δ Γ (Ω.update i out) := by
    by_cases hcur : i < Ω.curFrame.bindings.length
    · exact hinv.outerRevealedCovered.of_outFrames_hctx
        (fun p hp => by rwa [Env.outFrames_update_of_lt Ω i out hcur] at hp)
        (fun a => by rw [hh]) hb.hctx_eq
    obtain ⟨⟨t, ht⟩⟩ := Value.walkTree_writeAt_spine (hleaf (Nat.le_of_not_lt hcur)) P hP hrc hwP
    refine Env.OuterRevealedCovered.walk hinv.outerRevealedCovered hwf hinv.hiddenWf hl hrK
      hctK hKc hwe t (fun P' y hcr hy hff a' ha' => ?_) (fun a => by rw [hh]) hb.hctx_eq
    rcases ht P' y hcr hy with h0 | ⟨S, hS⟩
    · rw [h0] at ha'
      exact absurd ha' (Finset.notMem_empty a')
    · exact hP37 (Nat.le_of_not_lt hcur) P' S y hS hy hff a' ha'
  exact ⟨hr, Env.RetargetFacts.updateAny hinv.hiddenWf hget hb hh hto' hin'
    (Write.resKept_of_kept hwK' hrK' hres) horc
    (fun _ => Value.AnchStep_m155I.fold_m158I hrK hwK), hto, ha⟩

/-- **A leaf rewrite at depth of the current frame keeps `sim_inv`** (round m144A, from
    `Tests/M142DCScratch.lean`, `leafStep_simInvariant_cur_m142DC`): the outer frames are
    unchanged (`Env.RetargetFacts.simInvariantCur_m144A`). Before (`simInvariant_outer`, any frame) it read the
    leaf-landing conjunct (row `relaxLanding`) and the row `passCrossed` with `below = true`; all
    four callers are of the current frame. -/
theorem Env.LeafStepAtDepthF.simInvariant_cur {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (h : Env.LeafStepAtDepthF D Δ Γ i Ω Ω') (hcur : i < Ω.curFrame.bindings.length) :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨hr, hf, hto, ha⟩ := Env.RetargetFacts.leafStepAtDepthF hinv.toCore h
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, u, u', f', hget, hQ, hrK,
    hwK, -, hP, hrc, hwP, -, -, -, hch, hnmb, -, hnvar, -, -, -, -, -, -, hfold, rfl⟩ := h
  /- round m203A (plan K3): F‴ₕ across the leaf rewrite (same children, no borrow, folds kept),
     no row `Env.SimKitOpen.fksVA` -/
  exact ⟨hr, hf.simInvariantCur_m144A hinv (Env.update_rest hget out) hcur
      (hfvf := fun _ => hinv.fksField_m203A hk hget hQ hrK hwK
        (Value.LoanSpineAlong.foldedSpine P hP) hrc hwP hf.hidden ha
        ((Value.MbFoldBack_m119D.same hch hnmb hfold hnvar).toK_m126D _)
        (fun hle => absurd hcur (Nat.not_lt.mpr hle)))
      (hpin2V := by
        have hp2V₀ : Env.CurHiddenPinned2V Γ Ω := by
          simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V
        have hwal : Env.WellFormedAndLive D Δ Γ Ω := by
          simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
        refine hp2V₀.transport ?_ (fun a ha' => by rwa [hf.hidden] at ha')
          (Env.prot_congr rfl hf.hidden.symm ha.symm).subset
        rintro ⟨j, P'⟩ ℓ' α₀' a' τ0' τ' w' hr' hcur' ⟨x', r', hb', hal'⟩ -
        have hrd' : Read r' P' (.mutBorrow ℓ' α₀' (some a') τ0' τ' w') := by
          cases hr' with
          | base hl' hrd =>
              have hlk : (Ω.update i out).lookup j = some r' := by simp [Env.lookup, hb']
              rw [Option.some.inj (hl'.symm.trans hlk)] at hrd
              exact hrd
        have hcur₀ : ¬ Ω.OutsideCurFrame ⟨j, P'⟩ := fun ho => hcur' (by
          unfold Env.OutsideCurFrame at ho ⊢; rwa [Env.curFrame_bindings_length_update])
        by_cases hji : j = i
        · rcases hji with rfl
          have hlt : j < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
          rw [Env.bindings_update Ω j out hget, List.getElem?_set_self hlt] at hb'
          obtain ⟨hx', rfl⟩ := Prod.mk.inj (Option.some.inj hb')
          cases hx'
          have hrAll : Read root (Q ++ .field k :: P) u :=
            hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrc)
          have hwAll : Write root (Q ++ .field k :: P) u' out :=
            Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
          have hwr := Write.reverse_tuD hwAll hrAll
          obtain ⟨m', hrm', hk'⟩ := Write.read_same_tuD hwr hwAll.readback (fun e => (hch e).symm) hrd'
          have hm₁ : ∃ w₁, Read root P' (.mutBorrow ℓ' α₀' (some a') τ0' τ' w₁) := by
            rcases hk' with ⟨-, hmx, -⟩ | hmm | ⟨Z, -, hZ, hwZ⟩
            · exact absurd hmx.symm (hnmb ℓ' α₀' (some a') τ0' τ' w')
            · rw [hmm] at hrm'; exact ⟨w', hrm'⟩
            · obtain ⟨w₁, hw₁⟩ := Write.mutBorrow_fwd_tuD hwZ hZ
              rw [hw₁] at hrm'; exact ⟨w₁, hrm'⟩
          obtain ⟨w₁, hm₁⟩ := hm₁
          have hget' : (Ω.update j out).bindings[j]? = some (.named x, out) := by
            rw [Env.bindings_update Ω j out hget, List.getElem?_set_self hlt]
          obtain ⟨-, -, hsub, -, -, -, -, -, -⟩ :=
            List.Forall₂.rel_of_getElem? hf.bindings.forall₂ hget hget'
          have hvl : root.VmlLive (Env.hctx Γ Ω) :=
            VmlLive.of_allValidLifetimes (hwal.allLive _ (List.mem_of_getElem? hget))
          have hc : Ω.chain a' = (Ω.update j out).chain a' :=
            Env.chain_congr hf.hidden.symm ha.symm a'
          obtain ⟨P₂, α₁, τ₁, w₂, hrP₂, hpP₂, hrl⟩ :=
            (hsub.pinOriginW (fun η => η = a' ∨ η ∈ (Ω.update j out).chain a') hvl).2
              P' ℓ' α₀' (some a') τ0' τ' w' hrd'
              (fun Q₁ e Q₂ w_q hP_q hu_q hb_q => hal' Q₁ e Q₂ w_q hP_q hu_q hb_q.1)
          have hkeep := hf.bindings.keep_of_resKept hinv.toNoP3 hf.res j _ root out hget hget'
          have hpin₂ : Ω.PinnablePath a' ⟨j, P₂⟩ := by
            refine ⟨x, root, hget, fun Q₁ e Q₂ w_q hP_q hu_q hblk => ?_⟩
            rw [hc] at hblk
            by_cases hid : w_q.resLoanId = none
            · exact hpP₂ Q₁ e Q₂ w_q hP_q hu_q ⟨hblk, hid⟩
            · obtain ⟨r_id, hr_id⟩ := Option.ne_none_iff_exists'.mp hid
              obtain ⟨R₁, e', R₂, u_q', hR_q, hu_q', hr_q'⟩ :=
                hrl r_id ⟨Q₁, e, Q₂, w_q, hP_q, hu_q, hr_id⟩
              exact hkeep r_id Q₁ R₁ w_q u_q' hu_q (Value.resLoanFlag_of_pinBlocks hr_id hblk)
                hu_q' (Value.resLoanFlag_of_not_pinBlocks hr_q' (hal' R₁ e' R₂ u_q' hR_q hu_q'))
          have hr₁ : EnvRead Ω ⟨j, P'⟩ (.mutBorrow ℓ' α₀' (some a') τ0' τ' w₁) :=
            .base (by simp [Env.lookup, hget]) hm₁
          have hr₂ : EnvRead Ω ⟨j, P₂⟩ (.mutBorrow ℓ' α₀' α₁ τ0' τ₁ w₂) :=
            .base (by simp [Env.lookup, hget]) hrP₂
          have hPeq : P' = P₂ :=
            (congrArg Path.projs (hwal.toWellFormed.borrowUnique hr₁ hr₂ rfl rfl)).symm
          subst hPeq
          exact ⟨⟨j, P'⟩, ℓ', α₀', τ0', τ', w₁, hr₁, hcur₀, hpin₂⟩
        · rw [Env.bindings_update Ω i out hget, List.getElem?_set_ne (Ne.symm hji)] at hb'
          rw [Env.chain_congr hf.hidden ha] at hal'
          exact ⟨⟨j, P'⟩, ℓ', α₀', τ0', τ', w', .base (by simp [Env.lookup, hb']) hrd', hcur₀,
            x', r', hb', hal'⟩),
    hto, hf.hidden, ha⟩

/-- **A leaf rewrite at depth of the current frame is a step of the fold's pass** keeping the
    measure: the BC view, the visible dead pins (the write is below a folded value), the hidden
    lifetimes and anchors, and the caller-frame facts; the carry and P3 are free (the outer frames
    are kept). Every leaf step the pass takes (P-RELAX, P-DEMOTE, P-RETYPE's raise) is of the
    current frame (round 27: the outer-frame branch, given by a hypothesis no caller used, is
    dropped, so the pass's outer moves are PIN, WRAP and NORM only, `Env.FoldPassMove`). -/
theorem fold_pass_leaf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {A : Lifetime → Prop}
    {Ω Ω' : Env} {i : Nat} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) (h : Env.LeafStepAtDepthF D Δ Γ₀ i Ω Ω')
    (hcur : i < Ω.curFrame.bindings.length) :
    Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.openMbCount = Ω.openMbCount := by
  obtain ⟨hreorg, hinv', hto, hhid, hanc⟩ := h.simInvariant_cur hinv hcur
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, u, u', f', hget, hQ, hrK, hwK,
    -, hP, hrc, hwP, -, -, -, hch, -, -, hnvar, hcnt, -, -, -, -, -, -, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hew : EnvWrite Ω ⟨i, Q⟩
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) (Ω.update i out) :=
    .base hl hwK rfl
  have hdvp' := hdvp.write_noVisibleBelow hew
    (fun e S h => by
      cases e with
      | _ => exact h.elim)
    (fun _ _ _ _ _ h => by cases h)
  have hrAll : Read root (Q ++ .field k :: P) u :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrc)
  have hwAll : Write root (Q ++ .field k :: P) u' out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  have hKs : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).FoldedSpineAlong (.field k :: P) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine P hP⟩
  have hnm : PathElem.var ∉ Q ++ .field k :: P ∧ PathElem.bot ∉ Q ++ .field k :: P := by
    obtain ⟨hv₁, hb₁⟩ := hQ.var_bot_not_mem
    obtain ⟨hv₂, hb₂⟩ := hKs.var_bot_not_mem
    exact ⟨fun h => (List.mem_append.mp h).elim hv₁ hv₂,
      fun h => (List.mem_append.mp h).elim hb₁ hb₂⟩
  have hfr : Call.Env.FoldPassFramed Ω (Ω.update i out) :=
    Call.Env.FoldPassFramed.of_write hget hrAll hwAll
      (fun _ hv => Call.Env.not_visiblePath_field (.base hl hrK) k P ⟨x, root, hget, hv⟩)
      hnm.1 (fun Q' name w hr' => by
        cases Q' with
        | nil => exact absurd (Read.det hr' (.base rfl rfl)).symm (hnvar name w)
        | cons e Q' =>
            obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr'
            exact ⟨e :: Q', Read.cons_iff.mpr ⟨c, (hch e) ▸ hc, hcr⟩⟩)
  have hlt : out.openMbCount = root.openMbCount := by
    have h1 := hwAll.openMbCount_add hrAll hnm.2
      ((Value.FoldedSpineAlong.noVml hQ).append hrK (Value.FoldedSpineAlong.noVml hKs))
    omega
  have hout := Env.outFrames_update_of_lt Ω _ out hcur
  exact ⟨⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hanc], hfr,
    fun _ _ _ hL _ _ _ => (Env.FoldPassCarry.of_outFrames_eq hout hhid (fun q => by rw [hanc])).toX hL,
    .single_move ⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hanc], hfr⟩ (.cur hout), Env.ffOrBS_m533B hinv'⟩,
    Env.openMbCount_update_eq hget hlt⟩

end BorrowCheck.LLBCA

end
