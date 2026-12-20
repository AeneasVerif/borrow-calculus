module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RbHiddenEqInv418
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.VarFrozen
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SimKitBase
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnchorsContained
public import BorrowCheck.LLBCA.Proofs.Sim.Core.NamespaceBridges
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnvLemmas
public import BorrowCheck.LLBCA.Proofs.Sim.Move.MoveReloc
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.ZeroBorrowGraph
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Access
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FksV2Transport
public import BorrowCheck.LLBCA.Proofs.WfCtxP2
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Stage7Env
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedFormSteps
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FormTransfer
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.E2OtherBinding
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SimKitRelocate
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FksCorr208

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

private theorem Read.symbolicIds_subset {v w : Value} {P : PathElems}
    (h : Read v P w) : w.symbolicIds ⊆ v.symbolicIds := by
  induction h with
  | base hp hv => subst hv; exact Finset.Subset.refl _
  | var hv hp hi ih | derefBox hv hp hi ih | fakeMutLoan hv hp hi ih
  | shrLoan hv hp hi ih | bot hv hp hi ih =>
      subst hv
      simp only [Value.symbolicIds]
      exact ih
  | deadMutBorrow hv hp hi ih | deadShrBorrow hv hp hi ih =>
      subst hv
      simp only [Value.symbolicIds]
      exact ih.trans Finset.subset_union_right
  | derefMutBorrow hv hp hi ih =>
      subst hv
      simp only [Value.symbolicIds]
      exact ih.trans Finset.subset_union_right
  | pinnedMutBorrow hv hp hi ih =>
      subst hv
      simp only [Value.symbolicIds]
      exact ih.trans Finset.subset_union_right
  | cyclicMutBorrow hv hp hi ih =>
      subst hv
      simp only [Value.symbolicIds]
      exact ih.trans Finset.subset_union_right
  | virtualMutLoan hv hp hi ih =>
      subst hv
      simp only [Value.symbolicIds]
      exact ih.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  | resLoan hv hp hi ih =>
      subst hv
      simp only [Value.symbolicIds]
      exact ih.trans (Finset.subset_union_right.trans
        (Finset.subset_union_left.trans Finset.subset_union_left))
  | activatedResLoan hv hp hi ih | activatedResBorrow hv hp hi ih
  | cyclicResLoan hv hp hi ih =>
      subst hv
      simp only [Value.symbolicIds]
      exact ih.trans Finset.subset_union_right
  | ifThenElse hv hp hi ih =>
      subst hv
      simp only [Value.symbolicIds]
      exact ih.trans (Finset.subset_union_right.trans
        (Finset.subset_union_left.trans Finset.subset_union_left))
  | fieldTuple hv hget hp hi ih =>
      subst hv
      simp only [Value.symbolicIds]
      intro s hs
      exact (mem_foldl_union Value.symbolicIds _ ∅ s).mpr
        (Or.inr ⟨_, List.mem_of_getElem? hget, ih hs⟩)
  | fieldAdt hv hget hp hi ih =>
      subst hv
      simp only [Value.symbolicIds]
      intro s hs
      exact Finset.mem_union_right _
        ((mem_foldl_union Value.symbolicIds _ ∅ s).mpr
          (Or.inr ⟨_, List.mem_of_getElem? hget, ih hs⟩))
  | fieldVariants hv hget hp hi ih =>
      subst hv
      simp only [Value.symbolicIds]
      intro s hs
      exact Finset.mem_union_right _
        ((mem_foldl_union Value.symbolicIds _ ∅ s).mpr
          (Or.inr ⟨_, List.mem_of_getElem? hget, ih hs⟩))

private theorem EnvRead.symbolicIds_subset {Ω : Env} {π : Path} {v : Value}
    (h : EnvRead Ω π v) : v.symbolicIds ⊆ Ω.symbolicIds := by
  cases h with
  | base hl hr =>
      obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
      intro s hs
      exact (mem_foldl_union (fun p : Binder × Value => p.2.symbolicIds)
        Ω.bindings ∅ s).mpr (Or.inr ⟨_, hb, hr.symbolicIds_subset hs⟩)

private theorem read_leaf {v w : Value} {P : PathElems}
    (hleaf : ∀ e, v.childAt e = none) (h : Read v P w) :
    P = [] ∧ w = v := by
  cases P with
  | nil => exact ⟨rfl, h.det (.base rfl rfl)⟩
  | cons e P =>
      obtain ⟨c, hc, hi⟩ := Read.cons_iff.mp h
      rw [hleaf] at hc
      cases hc

private theorem head_read_cases {x : String} {v w : Value} {Ω : Env} {π : Path}
    (hleaf : ∀ e, v.childAt e = none)
    (h : EnvRead ⟨.binding (.named x) v :: Ω.elems, Ω.upConstraints⟩ π w) :
    (π = ⟨0, []⟩ ∧ w = v) ∨
      ∃ i, π = ⟨i + 1, π.projs⟩ ∧ EnvRead Ω ⟨i, π.projs⟩ w := by
  obtain ⟨i, P⟩ := π
  cases i with
  | zero =>
      cases h with
      | base hl hr =>
          have he : v = _ := Option.some.inj hl
          subst he
          obtain ⟨rfl, rfl⟩ := read_leaf hleaf hr
          exact Or.inl ⟨rfl, rfl⟩
  | succ i =>
      cases h with
      | base hl hr => exact Or.inr ⟨i, rfl, .base hl hr⟩

private theorem head_read_transfer {x : String} {v v' w : Value}
    {Ω : Env} {π : Path} (hleaf : ∀ e, v.childAt e = none)
    (hne : w ≠ v)
    (h : EnvRead ⟨.binding (.named x) v :: Ω.elems, Ω.upConstraints⟩ π w) :
    EnvRead ⟨.binding (.named x) v' :: Ω.elems, Ω.upConstraints⟩ π w := by
  rcases head_read_cases hleaf h with ⟨hp, hw⟩ | ⟨i, hp, hr⟩
  · exact (hne hw).elim
  · cases hr with
    | base hl hi =>
        rw [hp]
        exact .base hl hi

private theorem head_symbol_origin {x : String} {lv lv' : Literal}
    {s t : SymbolicId} {vis : Bool} {Ω : Env} {π : Path}
    (h : EnvRead ⟨.binding (.named x) (.lit (some (t, true)) lv) :: Ω.elems, Ω.upConstraints⟩ π
      (.lit (some (s, vis)) lv')) :
    (s = t ∧ lv' = lv) ∨
      EnvRead ⟨.binding (.named x) (.lit none lv) :: Ω.elems, Ω.upConstraints⟩ π
        (.lit (some (s, vis)) lv') := by
  rcases head_read_cases (fun e => by simp [Value.childAt]) h with
    ⟨hp, he⟩ | ⟨i, hp, hr⟩
  · have h := Value.lit.inj he
    exact Or.inl ⟨congrArg Prod.fst (Option.some.inj h.1), h.2⟩
  · right
    rw [hp]
    cases hr with
    | base hl hi => exact .base hl hi

private theorem freshSymbolic_head_wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {x : String} {lv : Literal} {Ω : Env} {t : SymbolicId}
    (hwf : Env.WellFormedAndLive D Δ Γ
      ⟨.binding (.named x) (.lit none lv) :: Ω.elems, Ω.upConstraints⟩)
    (ht : t ∉ (Env.mk (.binding (.named x) (.lit none lv) :: Ω.elems) Ω.upConstraints).symbolicIds) :
    Env.WellFormedAndLive D Δ Γ
      ⟨.binding (.named x) (.lit (some (t, true)) lv) :: Ω.elems, Ω.upConstraints⟩ := by
  have back {π : Path} {v : Value} (hne : v ≠ .lit (some (t, true)) lv)
      (hr : EnvRead ⟨.binding (.named x) (.lit (some (t, true)) lv) :: Ω.elems, Ω.upConstraints⟩ π v) :
      EnvRead ⟨.binding (.named x) (.lit none lv) :: Ω.elems, Ω.upConstraints⟩ π v :=
    head_read_transfer (fun e => by simp [Value.childAt]) hne hr
  have forward {π : Path} {v : Value} (hne : v ≠ .lit none lv)
      (hr : EnvRead ⟨.binding (.named x) (.lit none lv) :: Ω.elems, Ω.upConstraints⟩ π v) :
      EnvRead ⟨.binding (.named x) (.lit (some (t, true)) lv) :: Ω.elems, Ω.upConstraints⟩ π v :=
    head_read_transfer (fun e => by simp [Value.childAt]) hne hr
  have noSymbol {π : Path} {lv' : Literal} {vis : Bool}
      (hr : EnvRead ⟨.binding (.named x) (.lit none lv) :: Ω.elems, Ω.upConstraints⟩ π
        (.lit (some (t, vis)) lv')) : False :=
    ht (hr.symbolicIds_subset (by simp [Value.symbolicIds]))
  have hhid := (show (Env.mk (.binding (.named x) (.lit (some (t, true)) lv) :: Ω.elems) Ω.upConstraints).hidden = (Env.mk (.binding (.named x) (.lit none lv) :: Ω.elems) Ω.upConstraints).hidden from by simp [Env.hidden, Env.bindings, Value.hidden])
  have hW : Env.hctx Γ (Env.mk (.binding (.named x) (.lit (some (t, true)) lv) :: Ω.elems) Ω.upConstraints) =
      Env.hctx Γ (Env.mk (.binding (.named x) (.lit none lv) :: Ω.elems) Ω.upConstraints) :=
    id (Env.hctx_eq_of_folds (by simp [Env.folds, Env.bindings, Value.folds]))
  refine {
    declsWf := hwf.declsWf
    tyVarsWf := hwf.tyVarsWf
    bindingsWf := ?_
    mlToMbH := ?_
    mbToMlH := ?_
    cmlToCmbH := ?_
    cmbToCmlH := ?_
    rlToRbH := ?_
    rbToRlH := ?_
    crlToCrbH := ?_
    crbToCrlH := ?_
    loanUnique := ?_
    borrowUnique := ?_
    sbToSlH := ?_
    symbolicAgreement := ?_
    symbolicConditionalAgreement := ?_
    conditionalAgreement := ?_
    allLive := ?_ }
  · rw [hW]
    intro p hp
    rcases List.mem_cons.mp hp with he | hm
    · subst p
      trivial
    · exact hwf.bindingsWf p (List.mem_cons_of_mem _ hm)
  · rw [hW]
    intro π vis ℓ α₀ α f fs hr
    obtain ⟨π', β₀, β, p₀, p, v, hr', hrel⟩ := hwf.mlToMbH (back (by simp) hr)
    exact ⟨π', β₀, β, p₀, p, v, hr'.imp (forward (by simp))
      (Exists.imp fun _ h => forward (by simp) h), hrel⟩
  · rw [hW]
    intro π ℓ α₀ α p₀ p v hr
    obtain ⟨π', vis, β₀, β, f, fs, hr', hrel⟩ := hwf.mbToMlH (back (by simp) hr)
    exact ⟨π', vis, β₀, β, f, fs, forward (by simp) hr', hrel⟩
  · rw [hW]
    intro π vis ℓ Α_c α f fs hr
    obtain ⟨π', β, p₀, p, c₀, c, v, hr', hty⟩ := hwf.cmlToCmbH (back (by simp) hr)
    exact ⟨π', β, p₀, p, c₀, c, v, forward (by simp) hr', hty⟩
  · rw [hW]
    intro π ℓ Α_c β p₀ p c₀ c v hr
    obtain ⟨π', vis, α, f, fs, hr', hty⟩ := hwf.cmbToCmlH (back (by simp) hr)
    exact ⟨π', vis, α, f, fs, forward (by simp) hr', hty⟩
  · rw [hW]
    intro π res vis ℓ α₀ β₀ β α p f fs v hr
    obtain ⟨π', res', α', β', p', f₀', f', fs', hr', hp, hf⟩ :=
      hwf.rlToRbH (back (by simp) hr)
    exact ⟨π', res', α', β', p', f₀', f', fs', forward (by simp) hr', hp, hf⟩
  · rw [hW]
    intro π res ℓ α₀ α β₀ β p f₀ f fs hr
    obtain ⟨π', res', vis, α', β', p', f', fs', v, hr', hp, hf⟩ :=
      hwf.rbToRlH (back (by simp) hr)
    exact ⟨π', res', vis, α', β', p', f', fs', v, forward (by simp) hr', hp, hf⟩
  · rw [hW]
    intro π vis ℓ Α_c β₀ β f fs v hr
    obtain ⟨π', β', f₀', f', p, fs', hr', hty, hf⟩ :=
      hwf.crlToCrbH (back (by simp) hr)
    exact ⟨π', β', f₀', f', p, fs', forward (by simp) hr', hty, hf⟩
  · rw [hW]
    intro π ℓ Α_c β₀ β f₀ f p fs hr
    obtain ⟨π', vis, β', f', fs', v, hr', hty, hf⟩ :=
      hwf.crbToCrlH (back (by simp) hr)
    exact ⟨π', vis, β', f', fs', v, forward (by simp) hr', hty, hf⟩
  · intro π π' ℓ v v' hr hr' hi hi'
    have hn : v ≠ .lit (some (t, true)) lv := by intro he; subst v; cases hi
    have hn' : v' ≠ .lit (some (t, true)) lv := by intro he; subst v'; cases hi'
    exact hwf.loanUnique (back hn hr) (back hn' hr') hi hi'
  · intro π π' ℓ v v' hr hr' hi hi'
    have hn : v ≠ .lit (some (t, true)) lv := by intro he; subst v; cases hi
    have hn' : v' ≠ .lit (some (t, true)) lv := by intro he; subst v'; cases hi'
    exact hwf.borrowUnique (back hn hr) (back hn' hr') hi hi'
  · rw [hW]
    intro π ℓ α₀ τ₀ α τ hr
    obtain ⟨π_l, vis, β, v_l, hr', hle, hsub⟩ :=
      hwf.sbToSlH (back (by simp) hr)
    exact ⟨π_l, vis, β, v_l, forward (by simp) hr', hle, hsub⟩
  · intro π π' s lit lit' vis vis' hr hr'
    rcases head_symbol_origin hr with ⟨rfl, rfl⟩ | ho
    · rcases head_symbol_origin hr' with ⟨he, he'⟩ | ho'
      · rw [he']
      · exact (noSymbol ho').elim
    · rcases head_symbol_origin hr' with ⟨rfl, rfl⟩ | ho'
      · exact (noSymbol ho).elim
      · exact hwf.symbolicAgreement ho ho'
  · intro π π' s lit vis b v τ_i_0 τ hr hr'
    have ho' := back (by simp) hr'
    rcases head_symbol_origin hr with ⟨rfl, rfl⟩ | ho
    · exact (ht (ho'.symbolicIds_subset (by simp [Value.symbolicIds]))).elim
    · exact hwf.symbolicConditionalAgreement ho ho'
  · intro π π' s b b' v v' τ_i_0 τ τ'_i_0 τ' hr hr'
    exact hwf.conditionalAgreement (back (by simp) hr) (back (by simp) hr')
  · unfold Env.AllValidLifetimes
    simp only [Value.AllValidLifetimes.hctx_iff]
    rw [hhid]
    intro p hp
    rcases List.mem_cons.mp hp with he | hm
    · subst p
      trivial
    · exact Value.AllValidLifetimes.hctx_iff.mp <| hwf.allLive p (List.mem_cons_of_mem _ hm)

/-- Retagging a literal with a fresh physical symbol preserves the self-referential
    invariants `hidden_pinned`, `pinned_links` and `frozen_kill_steps`. -/
private theorem Env.selfrefFields_retag {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {π : Path} {tag : Option (SymbolicId × Bool)} {lv : Literal} {t : SymbolicId}
    (hr : EnvRead Ω π (.lit tag lv)) (hw : EnvWrite Ω π (.lit (some (t, true)) lv) Ω')
    (hvis : Ω.VisiblePath π) {h : Nat}
    (hsel : Ω.HiddenPinned Γ ∧ Env.PinnedLinks D Δ Γ Ω ∧ Env.FrozenKillStepsHeld D Δ Γ h Ω) :
    Ω'.HiddenPinned Γ ∧ Env.PinnedLinks D Δ Γ Ω' ∧ Env.FrozenKillStepsHeld D Δ Γ h Ω' :=
  Env.selfrefFields_replaceLeaf hr hw hvis (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
    (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun he => by cases he) (fun he => by cases he)
    (fun he => by cases he) rfl (by simp [Value.initLfts]) hsel

/-- Introducing a globally fresh physical symbol at a leading named literal
    preserves every field of the frozen simulation invariant. -/
theorem Env.SimInvariant.freshSymbolic_head {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {x : String} {lv : Literal} {Ω : Env} {t : SymbolicId}
    (hinv : Env.SimInvariant D Δ Γ []
      ⟨.binding (.named x) (.lit none lv) :: Ω.elems, Ω.upConstraints⟩)
    (ht : t ∉ (Env.mk (.binding (.named x) (.lit none lv) :: Ω.elems) Ω.upConstraints).symbolicIds) :
    Env.SimInvariant D Δ Γ []
      ⟨.binding (.named x) (.lit (some (t, true)) lv) :: Ω.elems, Ω.upConstraints⟩ := by
  have hr : EnvRead ⟨.binding (.named x) (.lit none lv) :: Ω.elems, Ω.upConstraints⟩
      ⟨0, []⟩ (.lit none lv) := .base rfl (.base rfl rfl)
  have hw : EnvWrite ⟨.binding (.named x) (.lit none lv) :: Ω.elems, Ω.upConstraints⟩
      ⟨0, []⟩ (.lit (some (t, true)) lv)
      ⟨.binding (.named x) (.lit (some (t, true)) lv) :: Ω.elems, Ω.upConstraints⟩ :=
    .base rfl (.base rfl rfl) rfl
  have hsel := Env.selfrefFields_retag hr hw ⟨x, .lit none lv, rfl, Value.visibleAlong_nil _⟩
    ⟨hinv.hiddenPinned, hinv.pinnedLinks, hinv.frozenKillSteps⟩
  have hvf : Env.VarPayloadsFrozen Γ (Env.consAnonList []
      ⟨.binding (.named x) (.lit (some (t, true)) lv) :: Ω.elems, Ω.upConstraints⟩) := by
    have hvf₀ : Env.VarPayloadsFrozen Γ ⟨.binding (.named x) (.lit none lv) :: Ω.elems, Ω.upConstraints⟩ := by
      simpa [Env.consAnonList] using hinv.varFrozen
    simpa [Env.consAnonList] using hvf₀.write hw (by simp) (by simp [Call.varPayloads])
  have hwf' := freshSymbolic_head_wellFormed hinv.core.wellFormedAndLive ht
  have hL72 : Env.HiddenPinned2 Γ ⟨.binding (.named x) (.lit (some (t, true)) lv) :: Ω.elems, Ω.upConstraints⟩ :=
    hinv.hiddenPinned2.real.write hw
      (Read.no_mutBorrow_of_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ h => by cases h))
      (fun a => by rw [hw.hidden_eq hr (by simp only [Value.hidden])]; exact Iff.rfl)
      (hw.anchors_mem_iff hr (by simp [Value.anchorList, Value.folds]))
  have hP2V : Env.CurHiddenPinned2V Γ ⟨.binding (.named x) (.lit (some (t, true)) lv) :: Ω.elems, Ω.upConstraints⟩ :=
    (by simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V :
        Env.CurHiddenPinned2V Γ ⟨.binding (.named x) (.lit none lv) :: Ω.elems, Ω.upConstraints⟩).write hw
      (Read.no_mutBorrow_of_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ h => by cases h))
      (fun a => by rw [hw.hidden_eq hr (by simp only [Value.hidden])])
      (hw.anchors_mem_iff hr (by simp [Value.anchorList, Value.folds]))
  have hob : Env.OtherBindingStep Γ ⟨.binding (.named x) (.lit none lv) :: Ω.elems, Ω.upConstraints⟩
      ⟨.binding (.named x) (.lit (some (t, true)) lv) :: Ω.elems, Ω.upConstraints⟩ 0 :=
    ⟨fun j hj => by
        cases j with
        | zero => exact absurd rfl hj
        | succ j => simp [Env.bindings],
      fun a => by rw [hw.hidden_eq hr (by simp only [Value.hidden])],
      hw.anchors_mem_iff hr (by simp [Value.anchorList, Value.folds]),
      EnvWrite.hctx_eq hw hr (by simp [Value.folds]),
      by simp [Env.curFrame]⟩
  have hi0 : ∀ (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      ¬ EnvRead ⟨.binding (.named x) (.lit (some (t, true)) lv) :: Ω.elems, Ω.upConstraints⟩ ⟨0, P⟩
        (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) := by
    intro P ℓ α₀ τ_p_0 τ_p w hr'
    obtain ⟨b, u, hb, hrd⟩ := EnvRead.iff_bindings.mp hr'
    simp [Env.bindings] at hb
    obtain ⟨-, rfl⟩ := hb
    exact absurd (Read.leaf_eq (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) hrd) (by simp)
  -- TU and the kill-step kit: a retag in the current frame, keeping `hidden` and the anchors
  have hoF := EnvWrite.outFrames_of_lt_kst hw (by simp [Env.curFrame, Env.bindings])
  have hks : Env.SimKitKS D Δ Γ [] ⟨.binding (.named x) (.lit (some (t, true)) lv) :: Ω.elems, Ω.upConstraints⟩ :=
    Env.SimKitKS.of_outFramesB hinv (congrArg Env.bindings hoF)
      (fun a => by
        rw [Env.consAnonList_nil, Env.consAnonList_nil,
          hw.hidden_eq hr (by simp only [Value.hidden])])
      (hw.anchors_mem_iff hr (by simp [Value.anchorList, Value.folds]))
  have hkits := hinv.outerCut_m98I hr hw Value.lit_cut_m16.1 Value.lit_cut_m16.2.1
    Value.lit_cut_m16.2.2 (fun _ _ _ _ _ _ he => by cases he)
    (fun a => by rw [hw.hidden_eq hr (by simp only [Value.hidden])])
    (hw.anchors_mem_iff hr (by simp [Value.anchorList, Value.folds]))
  have hup' : Env.UpWf Γ (Env.consAnonList []
      ⟨.binding (.named x) (.lit (some (t, true)) lv) :: Ω.elems, Ω.upConstraints⟩) := by
    rw [Env.consAnonList_nil]
    refine (by simpa only [Env.consAnonList_nil] using hinv.upWf :
        Env.UpWf Γ ⟨.binding (.named x) (.lit none lv) :: Ω.elems, Ω.upConstraints⟩).congr subset_rfl
      (fun a ha => by rwa [hw.hidden_eq hr (by simp only [Value.hidden])])
      (fun p hp => (hw.anchors_mem_iff hr (by simp [Value.anchorList, Value.folds]) p).mp hp)
      (fun y v₂ hv₂ β hβ => ?_)
    rcases List.mem_cons.mp hv₂ with he | hm
    · cases he
      simp [Value.toBC, BC.Ty.lifetimes] at hβ
    · exact ⟨y, v₂, List.mem_cons_of_mem _ hm, hβ⟩
  refine Env.SimInvariant.PreFlip.toSimOO_m98I (hvf := hvf)
    (hks := hks) (hlo := hkits.1) (hplo := hkits.2)
    /- round m268B: `outer_unexposed` (the retag writes in the current frame; formerly the
       builder default) -/
    (hou := hinv.outerUnexposed.of_outFrames_anchors_m244B hoF subset_rfl subset_rfl
      (hw.anchors_mem_iff hr (by simp [Value.anchorList, Value.folds])))
    /- round m354A: `outer_nf_syn` (outer frames, hidden lifetimes and anchor pairs kept) -/
    (hnf := hinv.outerNFSyn_outFramesB_m354A (congrArg Env.bindings hoF) (fun a => by
        rw [Env.consAnonList_nil, Env.consAnonList_nil,
          hw.hidden_eq hr (by simp only [Value.hidden])]) (hw.anchors_mem_iff hr (by simp [Value.anchorList, Value.folds])))
    /- round m418B: `rb_hidden_eq` (a literal leaf retag) -/
    (hrb := by
      rw [Env.consAnonList_nil]
      exact hinv.rbNil_m418B.envWrite hw .lit fun a ha => by
        rwa [hw.hidden_eq hr (by simp only [Value.hidden])] at ha)
    (hmb := hinv.outerMbSyn_outFramesB_m367B (congrArg Env.bindings hoF) (fun a => by
        rw [Env.consAnonList_nil, Env.consAnonList_nil,
          hw.hidden_eq hr (by simp only [Value.hidden])]) (hw.anchors_mem_iff hr (by simp [Value.anchorList, Value.folds])))
    /- round m272B: F‴ₕ (the retagged leaf holds no borrow, `Env.fksCorr_envWritePlace_m208A`,
       as the sibling retag below; formerly the builder default, row `Env.SimKitOpen.fksVA`) -/
    (hfva := by
      rw [Env.consAnonList_nil]
      have hH : ∀ a, a ∈ (Env.mk (.binding (.named x) (.lit (some (t, true)) lv) :: Ω.elems) Ω.upConstraints).hidden ↔
          a ∈ (Env.mk (.binding (.named x) (.lit none lv) :: Ω.elems) Ω.upConstraints).hidden := fun a => by
        rw [hw.hidden_eq hr (by simp only [Value.hidden])]
      have hA := hw.anchors_mem_iff hr (by simp [Value.anchorList, Value.folds])
      exact (show Env.FksViewHidUnprot_m112D D Δ Γ ⟨.binding (.named x) (.lit none lv) :: Ω.elems, Ω.upConstraints⟩ by
          simpa only [Env.consAnonList_nil] using hinv.fksViewHidUnprot).of_corr_m208A
        (by simpa only [Env.consAnonList_nil] using hinv.hiddenPinned)
        (by simpa only [Env.consAnonList_nil] using hinv.hiddenWf) hH hA
        (Env.fksCorr_envWritePlace_m208A hw ⟨x, .lit none lv, rfl, Value.visibleAlong_nil _⟩
          (.inr fun S ℓ α₀ a τ_p_0 τ_p w h => absurd h
            (Read.no_mutBorrow_of_leaf (nt := .lit (some (t, true)) lv)
              (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
              (fun _ _ _ _ _ _ h => by cases h) S ℓ α₀ (some a) τ_p_0 τ_p w))
          (Env.chain_congr_perm hH hA)))
    (hpin2V := by simpa only [Env.consAnonList_nil] using hP2V)
    (hdo := .of_deadFormsOuter (hinv.deadFormsOuter.of_otherBinding hob hi0))
    (hk := hinv.kitB.leafWrite hw hr ⟨x, .lit none lv, rfl, Value.visibleAlong_nil _⟩
      (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (by simp [Value.folds]) (fun he => by cases he)
      (Value.PhiFoldExists.of_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun he => by cases he)))
    ⟨⟨hwf', ?_,
    (hinv.core.outerFrozen.stored.envWrite hr hw
      (fun _ => by simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes])).toOuterFrozen
      (Env.hctx_frozen_le_of_eq (EnvWrite.hctx_eq hw hr (by simp [Value.folds]))),
    (hinv.core.outerAnch.stored.of_outFrames (fun q hq => by
      rwa [Env.outFrames_consAnonList_m151D,
        EnvWrite.outFrames_of_lt_kst hw (by simp [Env.curFrame, Env.bindings])] at hq)).toStored
      (Env.hctx_frozen_le_of_eq (EnvWrite.hctx_eq hw hr (by simp [Value.folds])))⟩, ?_, ?_, ?_, hsel.1, hsel.2.1, hsel.2.2,
    hinv.outerRevealedCovered.envWrite_of_lt_hctx hw (by simp [Env.curFrame, Env.bindings])
      (fun a => by
        rw [Env.consAnonList_nil, Env.consAnonList_nil, hw.hidden_eq hr (by simp only [Value.hidden])])
      (by simpa only [Env.consAnonList_nil] using
        id (EnvWrite.hctx_eq hw hr (by simp [Value.folds]))),
    Env.AnchorsContained.envWrite hinv.anchorsContained hw hr
      (fun a => by
        rw [Env.consAnonList_nil, Env.consAnonList_nil, hw.hidden_eq hr (by simp only [Value.hidden])])
      (by simp [Value.anchorList, Value.folds])
      trivial
      (fun _ _ => trivial),
    Env.HiddenPinned2W.ofReal hL72,
    Env.AnchorsAcyclicW.ofReal (hinv.anchorsAcyclic.real.of_subset fun q hq =>
      (hw.anchors_mem_iff hr (by simp [Value.anchorList, Value.folds]) q).mp hq),
    Env.FrozenKillSteps2W.ofReal (hinv.fks2.replaceLeaf hr hw
      ⟨x, .lit none lv, rfl, Value.visibleAlong_nil _⟩ (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun he => by cases he) rfl),
    hup'⟩
  · intro b v hm hb
    rcases List.mem_cons.mp hm with he | hm
    · cases he
      cases hb
    · rw [Env.consAnonList_nil, Env.hctx_eq_of_folds
        (Ω₁ := ⟨.binding (.named x) (.lit (some (t, true)) lv) :: Ω.elems, Ω.upConstraints⟩)
        (Ω₂ := ⟨.binding (.named x) (.lit none lv) :: Ω.elems, Ω.upConstraints⟩)
        (by simp [Env.folds, Env.bindings, Value.folds])]
      exact hinv.core.anonDroppable (List.mem_cons_of_mem _ hm) hb
  · apply hinv.closedCycles.envWrite hw Value.ClosedCycles.lit
    intro root hroot
    trivial
  · apply Env.BorrowBound.acyclic_of_origin
      (Env.BorrowBound.write (Env.borrowBound_self _) hw hr
        (fun _ _ => by simp [Value.ZeroBound, Value.zeroLoans])
        (by trivial))
    exact hinv.borrowDepAcyclic
  · obtain ⟨hnd, hdisj, hnamed, hanc⟩ := hinv.hiddenWf
    refine ⟨hnd, hdisj, fun y v hm => ?_, fun b v hm => ?_⟩
    · rcases List.mem_cons.mp hm with he | hm
      · cases he
        simp [Value.toBC, BC.Ty.lifetimes]
      · exact hnamed y v (List.mem_cons_of_mem _ hm)
    · rcases List.mem_cons.mp hm with he | hm
      · cases he
        trivial
      · exact hanc b v (List.mem_cons_of_mem _ hm)

/-- A genuine FreshSymbolic reorganization, exact in the requested namespace,
    with the full result invariant and an arbitrary hidden tail. -/
theorem freshSymbolic_head_simWithSymbolicIds {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {x : String} {lv : Literal} {Ω : Env}
    {σ : SymbolicId → SymbolicId} {s : SymbolicId}
    (hinv : Env.SimInvariant D Δ Γ []
      ⟨.binding (.named x) (.lit none lv) :: Ω.elems, Ω.upConstraints⟩)
    (hinj : Function.Injective σ)
    (hs : s ∉
      ((Env.mk (.binding (.named x) (.lit none lv) :: Ω.elems) Ω.upConstraints).toBCWithSymbolicIds σ).symbolicIds) :
    ReorgSimWithSymbolicIds D Δ Γ
      ⟨.binding (.named x) (.lit none lv) :: Ω.elems, Ω.upConstraints⟩ Γ
      (((Env.mk (.binding (.named x) (.lit none lv) :: Ω.elems) Ω.upConstraints).toBCWithSymbolicIds σ).update
        0 (.symbolic s lv.toBC)) := by
  obtain ⟨t, σ', ht, hi, he, hsource, hstep, htarget⟩ :=
    DirectReorg.freshSymbolic_headWithSymbolicIds D Δ Γ x lv Ω hinj hs
  exact ⟨_, .single hstep, hinv.freshSymbolic_head ht, σ', hi, htarget⟩

private theorem MutRead.replace {v old new : Value} {P : PathElems}
    (hr : MutRead v P old) :
    ∃ out, Write v P new out ∧ MutRead out P new ∧ Write out P old v := by
  induction hr with
  | base hp hv =>
      subst hp; subst hv
      exact ⟨new, .base rfl rfl, .base rfl rfl, .base rfl rfl⟩
  | derefBox hv hp hi ih =>
      obtain ⟨out, hw, hr, hb⟩ := ih
      subst hv; subst hp
      exact ⟨_, .derefBox rfl rfl rfl hw, .derefBox rfl rfl hr,
        .derefBox rfl rfl rfl hb⟩
  | derefMutBorrow hv hp hi ih =>
      obtain ⟨out, hw, hr, hb⟩ := ih
      subst hv; subst hp
      exact ⟨_, .derefMutBorrow rfl rfl rfl hw, .derefMutBorrow rfl rfl hr,
        .derefMutBorrow rfl rfl rfl hb⟩
  | fakeMutLoan hv hp hi ih =>
      obtain ⟨out, hw, hr, hb⟩ := ih
      subst hv; subst hp
      exact ⟨_, .fakeMutLoan rfl rfl rfl hw, .fakeMutLoan rfl rfl hr,
        .fakeMutLoan rfl rfl rfl hb⟩
  | resLoan hv hp hi ih =>
      obtain ⟨out, hw, hr, hb⟩ := ih
      subst hv; subst hp
      exact ⟨_, .resLoan rfl rfl rfl hw, .resLoan rfl rfl hr,
        .resLoan rfl rfl rfl hb⟩
  | virtualBottom hv hp hi ih =>
      obtain ⟨out, hw, hr, hb⟩ := ih
      subst hv; subst hp
      exact ⟨_, .bot rfl rfl rfl hw, .virtualBottom rfl rfl hr,
        .bot rfl rfl rfl hb⟩
  | fieldTuple hv hg hp hi ih =>
      obtain ⟨out, hw, hr, hb⟩ := ih
      subst hv; subst hp
      obtain ⟨hidx, he⟩ := List.getElem?_eq_some_iff.mp hg
      have hget := List.getElem?_set_self hidx (a := out)
      refine ⟨_, .fieldTuple rfl hg rfl rfl hw,
        .fieldTuple rfl hget rfl hr, .fieldTuple rfl hget rfl ?_ hb⟩
      rw [List.set_set, ← he, List.set_getElem_self]
  | fieldAdt hv hg hp hi ih =>
      obtain ⟨out, hw, hr, hb⟩ := ih
      subst hv; subst hp
      obtain ⟨hidx, he⟩ := List.getElem?_eq_some_iff.mp hg
      have hget := List.getElem?_set_self hidx (a := out)
      refine ⟨_, .fieldAdt rfl hg rfl rfl hw,
        .fieldAdt rfl hget rfl hr, .fieldAdt rfl hget rfl ?_ hb⟩
      rw [List.set_set, ← he, List.set_getElem_self]

private theorem Write.leaf_read_origin {v out old new r : Value} {P Q : PathElems}
    (hw : Write v P new out) (hr : Read v P old)
    (hleaf : ∀ e, new.childAt e = none) (hread : Read out Q r) :
    (Q = P ∧ r = new) ∨
      ∃ before, Read v Q before ∧
        (before = r ∨ ∃ S, S ≠ [] ∧ P = Q ++ S ∧ Write before S new r) := by
  by_cases hpq : P <+: Q
  · obtain ⟨S, rfl⟩ := hpq
    obtain ⟨mid, hpre, htail⟩ := hread.split
    have he := hpre.det hw.readback
    subst mid
    obtain ⟨rfl, rfl⟩ := read_leaf hleaf htail
    exact Or.inl ⟨by simp, rfl⟩
  · by_cases hqp : Q <+: P
    · obtain ⟨S, hS⟩ := hqp
      have hne : S ≠ [] := by
        intro he
        subst S
        simp only [List.append_nil] at hS
        subst P
        exact hpq ⟨[], by simp⟩
      rw [← hS] at hw
      obtain ⟨before, after, hbefore, hinner, houter⟩ := hw.split
      have he := houter.readback.det hread
      subst after
      exact Or.inr ⟨before, hbefore, Or.inr ⟨S, hne, hS.symm, hinner⟩⟩
    · exact Or.inr ⟨r, (hw.read_disjoint_value ⟨hpq, hqp⟩).mp hread, Or.inl rfl⟩

private theorem Write.mut_leaf_read_back {v out old new r : Value} {P Q : PathElems}
    (hw : Write v P new out) (hr : MutRead v P old)
    (hleaf : ∀ e, new.childAt e = none)
    (hread : Read out Q r) (hne : r ≠ new)
    (hsimple :
      (∀ x, r ≠ .box x) ∧
      (∀ ℓ α₀ α p₀ p c, r ≠ .mutBorrow ℓ α₀ α p₀ p c) ∧
      (∀ x τ, r ≠ .bot (some x) τ) ∧
      (∀ vs, r ≠ .tuple vs) ∧
      (∀ T n c αs ts vs {ηs ζ φ}, r ≠ .adt T n c αs ts vs ηs ζ φ) ∧
      (∀ α x, r ≠ .fakeMutLoan α x) ∧
      (∀ ℓ a₀ a p c vis b₀ b f ts, r ≠ .resLoan true ℓ a₀ a p c vis b₀ b f ts)) :
    Read v Q r := by
  rcases hw.leaf_read_origin hr.toRead hleaf hread with ⟨he, hv⟩ |
    ⟨before, hb, he | ⟨S, hS, hP, hi⟩⟩
  · exact (hne hv).elim
  · subst before
    exact hb
  · have hqp : Q <+: P := ⟨S, hP.symm⟩
    have hne' : Q ≠ P := by
      intro he
      subst Q
      have hlen := congrArg List.length hP
      have hz : S.length = 0 := by simpa using hlen.symm
      exact hS (by simpa using hz)
    have hdesc := ancestor_descendable hr hb hqp hne'
    rcases write_out_descendable hi hS hdesc with
      ⟨x, he⟩ | ⟨ℓ, a₀, a, p₀, p, c, he⟩ | ⟨x, τ, he⟩ |
      ⟨vs, he⟩ | ⟨T, n, c, αs, ts, vs, _, _, _, he⟩ | ⟨a, x, he⟩ |
      ⟨ℓ, a₀, a, p, c, vis, b₀, b, f, ts, he⟩
    · exact (hsimple.1 _ he).elim
    · exact (hsimple.2.1 _ _ _ _ _ _ he).elim
    · exact (hsimple.2.2.1 _ _ he).elim
    · exact (hsimple.2.2.2.1 _ he).elim
    · exact (hsimple.2.2.2.2.1 _ _ _ _ _ _ he).elim
    · exact (hsimple.2.2.2.2.2.1 _ _ he).elim
    · exact (hsimple.2.2.2.2.2.2 _ _ _ _ _ _ _ _ _ _ he).elim

private theorem Write.leaf_mutBorrow_back {v out old new : Value} {P Q : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {p₀ p : BC.Ty} {c : Value}
    (hw : Write v P new out) (hr : Read v P old)
    (hleaf : ∀ e, new.childAt e = none)
    (hne : ∀ c, Value.mutBorrow ℓ α₀ α p₀ p c ≠ new)
    (hread : Read out Q (.mutBorrow ℓ α₀ α p₀ p c)) :
    ∃ c₀, Read v Q (.mutBorrow ℓ α₀ α p₀ p c₀) := by
  rcases hw.leaf_read_origin hr hleaf hread with ⟨he, hv⟩ |
    ⟨before, hb, he | ⟨S, hS, hP, hi⟩⟩
  · exact (hne c hv).elim
  · subst before
    exact ⟨c, hb⟩
  · cases hi with
    | derefMutBorrow hs hp ho hi =>
        cases ho
        subst before
        exact ⟨_, hb⟩
    | base hp ho => exact (hS hp).elim
    | var hs hp ho | derefBox hs hp ho | pinnedMutBorrow hs hp ho
    | cyclicMutBorrow hs hp ho | virtualMutLoan hs hp ho
    | fakeMutLoan hs hp ho | shrLoan hs hp ho | bot hs hp ho
    | deadMutBorrow hs hp ho | deadShrBorrow hs hp ho
    | resLoan hs hp ho | activatedResLoan hs hp ho | activatedResBorrow hs hp ho
    | cyclicResLoan hs hp ho | fieldTuple hs hg hp ho | fieldAdt hs hg hp ho
    | fieldVariants hs hg hp ho | ifThenElse hs hp ho => cases ho

private theorem Write.leaf_pinnedMutBorrow_back {v out old new : Value} {P Q : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime} {p₀ p τ_c : BC.Ty} {c : Value}
    (hw : Write v P new out) (hr : Read v P old)
    (hleaf : ∀ e, new.childAt e = none)
    (hne : ∀ c, Value.pinnedMutBorrow ℓ α₀ β_c p₀ p τ_c c ≠ new)
    (hread : Read out Q (.pinnedMutBorrow ℓ α₀ β_c p₀ p τ_c c)) :
    ∃ c₀, Read v Q (.pinnedMutBorrow ℓ α₀ β_c p₀ p τ_c c₀) := by
  rcases hw.leaf_read_origin hr hleaf hread with ⟨he, hv⟩ |
    ⟨before, hb, he | ⟨S, hS, hP, hi⟩⟩
  · exact (hne c hv).elim
  · subst before
    exact ⟨c, hb⟩
  · cases hi with
    | pinnedMutBorrow hs hp ho hi =>
        cases ho
        subst before
        exact ⟨_, hb⟩
    | base hp ho => exact (hS hp).elim
    | var hs hp ho | derefBox hs hp ho | derefMutBorrow hs hp ho
    | cyclicMutBorrow hs hp ho | virtualMutLoan hs hp ho
    | fakeMutLoan hs hp ho | shrLoan hs hp ho | bot hs hp ho | deadMutBorrow hs hp ho | deadShrBorrow hs hp ho
    | resLoan hs hp ho | activatedResLoan hs hp ho | activatedResBorrow hs hp ho
    | cyclicResLoan hs hp ho | fieldTuple hs hg hp ho | fieldAdt hs hg hp ho
        | fieldVariants hs hg hp ho
    | ifThenElse hs hp ho => cases ho

private theorem Write.leaf_resLoan_back {v out old new : Value} {P Q : PathElems}
    {res vis : Bool} {ℓ : LoanId} {a₀ b₀ : Lifetime} {a b : Option Lifetime}
    {p f : BC.Ty} {ts : List BC.Ty} {c : Value}
    (hw : Write v P new out) (hr : Read v P old)
    (hleaf : ∀ e, new.childAt e = none)
    (hne : ∀ c, Value.resLoan res ℓ a₀ a p c vis b₀ b f ts ≠ new)
    (hread : Read out Q (.resLoan res ℓ a₀ a p c vis b₀ b f ts)) :
    ∃ c₀, Read v Q (.resLoan res ℓ a₀ a p c₀ vis b₀ b f ts) := by
  rcases hw.leaf_read_origin hr hleaf hread with ⟨he, hv⟩ |
    ⟨before, hb, he | ⟨S, hS, hP, hi⟩⟩
  · exact (hne c hv).elim
  · subst before
    exact ⟨c, hb⟩
  · cases hi with
    | resLoan hs hp ho hi =>
        cases ho
        subst before
        exact ⟨_, hb⟩
    | base hp ho => exact (hS hp).elim
    | var hs hp ho | derefBox hs hp ho | derefMutBorrow hs hp ho | pinnedMutBorrow hs hp ho
    | cyclicMutBorrow hs hp ho
    | virtualMutLoan hs hp ho | fakeMutLoan hs hp ho | shrLoan hs hp ho | bot hs hp ho | deadMutBorrow hs hp ho | deadShrBorrow hs hp ho
    | activatedResLoan hs hp ho | activatedResBorrow hs hp ho | cyclicResLoan hs hp ho
    | fieldTuple hs hg hp ho | fieldAdt hs hg hp ho | fieldVariants hs hg hp ho
        | ifThenElse hs hp ho => cases ho

private theorem update_read_family {Ω : Env} {i : Nat} {v out : Value}
    {α : Type} {F : α → Value}
    (hl : Ω.lookup i = some v)
    (hvalue : ∀ {Q a}, Read out Q (F a) → ∃ b, Read v Q (F b))
    {π : Path} {a : α} (hr : EnvRead (Ω.update i out) π (F a)) :
    ∃ b, EnvRead Ω π (F b) := by
  cases hr with
  | base hlook hread =>
      by_cases hi : i = π.pos
      · rw [← hi, Env.lookup_update_self hl] at hlook
        cases hlook
        obtain ⟨b, hb⟩ := hvalue hread
        exact ⟨b, .base (hi ▸ hl) hb⟩
      · rw [Env.lookup_update_ne hi] at hlook
        exact ⟨a, .base hlook hread⟩

private theorem update_read_family_forward {Ω : Env} {i : Nat} {v out : Value}
    {α : Type} {F : α → Value}
    (hl : Ω.lookup i = some v)
    (hvalue : ∀ {Q a}, Read v Q (F a) → ∃ b, Read out Q (F b))
    {π : Path} {a : α} (hr : EnvRead Ω π (F a)) :
    ∃ b, EnvRead (Ω.update i out) π (F b) := by
  cases hr with
  | base hlook hread =>
      by_cases hi : i = π.pos
      · rw [← hi, hl] at hlook
        cases hlook
        obtain ⟨b, hb⟩ := hvalue hread
        exact ⟨b, .base (hi ▸ Env.lookup_update_self hl) hb⟩
      · exact ⟨a, .base ((Env.lookup_update_ne hi).trans hlook) hread⟩

private theorem freshSymbolic_write_wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {i : Nat} {P : PathElems}
    {root out : Value} {lv : Literal} {t : SymbolicId} {tag : Option (SymbolicId × Bool)}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hl : Ω.lookup i = some root) (hm : MutRead root P (.lit tag lv))
    (hw : Write root P (.lit (some (t, true)) lv) out)
    (hm' : MutRead out P (.lit (some (t, true)) lv)) (hb : Write out P (.lit tag lv) root)
    (htag : tag = none ∨ ∃ s₀, tag = some (s₀, false))
    (hu : root.UnfoldedPath P) (hn : PathElem.bot ∉ P)
    (ht : t ∉ Ω.symbolicIds) :
    Env.WellFormedAndLive D Δ Γ (Ω.update i out) := by
  have back {π : Path} {r : Value} (hne : r ≠ .lit (some (t, true)) lv)
      (hsimple :
        (∀ x, r ≠ .box x) ∧
        (∀ ℓ α₀ α p₀ p c, r ≠ .mutBorrow ℓ α₀ α p₀ p c) ∧
        (∀ x τ, r ≠ .bot (some x) τ) ∧
        (∀ vs, r ≠ .tuple vs) ∧
        (∀ T n c αs ts vs {ηs ζ φ}, r ≠ .adt T n c αs ts vs ηs ζ φ) ∧
        (∀ α x, r ≠ .fakeMutLoan α x) ∧
        (∀ ℓ a₀ a p c vis b₀ b f ts, r ≠ .resLoan true ℓ a₀ a p c vis b₀ b f ts))
      (hr : EnvRead (Ω.update i out) π r) : EnvRead Ω π r := by
    obtain ⟨u, hu⟩ := update_read_family (F := fun () => r) hl
      (fun h => ⟨(), hw.mut_leaf_read_back hm (by intro e; simp [Value.childAt])
        h hne hsimple⟩) (a := ()) hr
    exact hu
  have forward {π : Path} {r : Value} (hne : r ≠ .lit tag lv)
      (hsimple :
        (∀ x, r ≠ .box x) ∧
        (∀ ℓ α₀ α p₀ p c, r ≠ .mutBorrow ℓ α₀ α p₀ p c) ∧
        (∀ x τ, r ≠ .bot (some x) τ) ∧
        (∀ vs, r ≠ .tuple vs) ∧
        (∀ T n c αs ts vs {ηs ζ φ}, r ≠ .adt T n c αs ts vs ηs ζ φ) ∧
        (∀ α x, r ≠ .fakeMutLoan α x) ∧
        (∀ ℓ a₀ a p c vis b₀ b f ts, r ≠ .resLoan true ℓ a₀ a p c vis b₀ b f ts))
      (hr : EnvRead Ω π r) : EnvRead (Ω.update i out) π r := by
    obtain ⟨u, hu⟩ := update_read_family_forward (F := fun () => r) hl
      (fun h => ⟨(), hb.mut_leaf_read_back hm' (by intro e; simp [Value.childAt])
        h hne hsimple⟩) (a := ()) hr
    exact hu
  have backMb {π : Path} {ℓ : LoanId} {a₀ : Lifetime} {a : Option Lifetime}
      {p₀ p : BC.Ty} {c : Value} (hr : EnvRead (Ω.update i out) π (.mutBorrow ℓ a₀ a p₀ p c)) :
      ∃ c₀, EnvRead Ω π (.mutBorrow ℓ a₀ a p₀ p c₀) :=
    update_read_family (F := Value.mutBorrow ℓ a₀ a p₀ p) hl
      (fun h => hw.leaf_mutBorrow_back hm.toRead
        (by intro e; simp [Value.childAt]) (by intro c; simp) h) hr
  have forwardMb {π : Path} {ℓ : LoanId} {a₀ : Lifetime} {a : Option Lifetime}
      {p₀ p : BC.Ty} {c : Value} (hr : EnvRead Ω π (.mutBorrow ℓ a₀ a p₀ p c)) :
      ∃ c', EnvRead (Ω.update i out) π (.mutBorrow ℓ a₀ a p₀ p c') :=
    update_read_family_forward (F := Value.mutBorrow ℓ a₀ a p₀ p) hl
      (fun h => hb.leaf_mutBorrow_back hm'.toRead
        (by intro e; simp [Value.childAt]) (by intro c; simp) h) hr
  have backPmb {π : Path} {ℓ : LoanId} {a₀ : Lifetime} {β_c : Option Lifetime}
      {p₀ p τ_c : BC.Ty} {c : Value}
      (hr : EnvRead (Ω.update i out) π (.pinnedMutBorrow ℓ a₀ β_c p₀ p τ_c c)) :
      ∃ c₀, EnvRead Ω π (.pinnedMutBorrow ℓ a₀ β_c p₀ p τ_c c₀) :=
    update_read_family (F := Value.pinnedMutBorrow ℓ a₀ β_c p₀ p τ_c) hl
      (fun h => hw.leaf_pinnedMutBorrow_back hm.toRead
        (by intro e; simp [Value.childAt]) (by intro c; simp) h) hr
  have forwardPmb {π : Path} {ℓ : LoanId} {a₀ : Lifetime} {β_c : Option Lifetime}
      {p₀ p τ_c : BC.Ty} {c : Value}
      (hr : EnvRead Ω π (.pinnedMutBorrow ℓ a₀ β_c p₀ p τ_c c)) :
      ∃ c', EnvRead (Ω.update i out) π (.pinnedMutBorrow ℓ a₀ β_c p₀ p τ_c c') :=
    update_read_family_forward (F := Value.pinnedMutBorrow ℓ a₀ β_c p₀ p τ_c) hl
      (fun h => hb.leaf_pinnedMutBorrow_back hm'.toRead
        (by intro e; simp [Value.childAt]) (by intro c; simp) h) hr
  have backRl {π : Path} {res vis : Bool} {ℓ : LoanId} {a₀ b₀ : Lifetime}
      {a b : Option Lifetime} {p f : BC.Ty} {ts : List BC.Ty} {c : Value}
      (hr : EnvRead (Ω.update i out) π (.resLoan res ℓ a₀ a p c vis b₀ b f ts)) :
      ∃ c₀, EnvRead Ω π (.resLoan res ℓ a₀ a p c₀ vis b₀ b f ts) :=
    update_read_family (F := fun c => Value.resLoan res ℓ a₀ a p c vis b₀ b f ts) hl
      (fun h => hw.leaf_resLoan_back hm.toRead
        (by intro e; simp [Value.childAt]) (by intro c; simp) h) hr
  have forwardRl {π : Path} {res vis : Bool} {ℓ : LoanId} {a₀ b₀ : Lifetime}
      {a b : Option Lifetime} {p f : BC.Ty} {ts : List BC.Ty} {c : Value}
      (hr : EnvRead Ω π (.resLoan res ℓ a₀ a p c vis b₀ b f ts)) :
      ∃ c', EnvRead (Ω.update i out) π (.resLoan res ℓ a₀ a p c' vis b₀ b f ts) :=
    update_read_family_forward (F := fun c => Value.resLoan res ℓ a₀ a p c vis b₀ b f ts) hl
      (fun h => hb.leaf_resLoan_back hm'.toRead
        (by intro e; simp [Value.childAt]) (by intro c; simp) h) hr
  have backLoan {π : Path} {r : Value} {ℓ : LoanId}
      (hr : EnvRead (Ω.update i out) π r) (hid : r.loanId = some ℓ) :
      ∃ r₀, EnvRead Ω π r₀ ∧ r₀.loanId = some ℓ := by
    rcases Value.loanId_eq_some_iff.mp hid with ⟨vis, a₀, a, f, fs, rfl⟩ |
      ⟨vis, A, a, f, fs, rfl⟩ | ⟨vis, a, c, rfl⟩ |
      ⟨res, a₀, a, p, c, vis, b₀, b, f, fs, rfl⟩ | ⟨vis, A, b₀, b, f, fs, c, rfl⟩
    · exact ⟨_, back (by simp) (by simp) hr, rfl⟩
    · exact ⟨_, back (by simp) (by simp) hr, rfl⟩
    · exact ⟨_, back (by simp) (by simp) hr, rfl⟩
    · obtain ⟨c₀, hr₀⟩ := backRl hr
      exact ⟨_, hr₀, rfl⟩
    · exact ⟨_, back (by simp) (by simp) hr, rfl⟩
  have backBorrow {π : Path} {r : Value} {ℓ : LoanId}
      (hr : EnvRead (Ω.update i out) π r) (hid : r.mutBorrowId = some ℓ) :
      ∃ r₀, EnvRead Ω π r₀ ∧ r₀.mutBorrowId = some ℓ := by
    rcases Value.mutBorrowId_eq_some_iff.mp hid with ⟨a₀, a, p₀, p, c, rfl⟩ |
      ⟨A, b, p₀, p, c₀, c, v, rfl⟩ | ⟨res, a₀, a, p, ts, b₀, b, f₀, f, rfl⟩ |
      ⟨A, b₀, b, f₀, f, p, ts, rfl⟩ | ⟨a₀, _, p₀, p, τ_c, c, rfl⟩
    · obtain ⟨c₀, hr₀⟩ := backMb hr
      exact ⟨_, hr₀, rfl⟩
    · exact ⟨_, back (by simp) (by simp) hr, rfl⟩
    · exact ⟨_, back (by simp) (by simp) hr, rfl⟩
    · exact ⟨_, back (by simp) (by simp) hr, rfl⟩
    · obtain ⟨c₀, hr₀⟩ := backPmb hr
      exact ⟨_, hr₀, rfl⟩
  have symbolOrigin {π : Path} {s : SymbolicId} {lit : Literal} {vis : Bool}
      (hr : EnvRead (Ω.update i out) π (.lit (some (s, vis)) lit)) :
      (s = t ∧ lit = lv) ∨ EnvRead Ω π (.lit (some (s, vis)) lit) := by
    by_cases he : Value.lit (some (s, vis)) lit = .lit (some (t, true)) lv
    · have h := Value.lit.inj he
      exact Or.inl ⟨congrArg Prod.fst (Option.some.inj h.1), h.2⟩
    · exact Or.inr (back he (by simp) hr)
  have noSymbol {π : Path} {lit : Literal} {vis : Bool}
      (hr : EnvRead Ω π (.lit (some (t, vis)) lit)) : False :=
    ht (hr.symbolicIds_subset (by simp [Value.symbolicIds]))
  obtain ⟨q, hq, hroot⟩ := Option.map_eq_some_iff.mp hl
  obtain ⟨binder, root'⟩ := q
  change root' = root at hroot
  subst root'
  have hrootWf := hwf.bindingsWf (binder, root) (List.mem_of_getElem? hq)
  have hshape : (Value.lit (some (t, true)) lv).toBC.shape =
      (Value.lit tag lv).toBC.shape := by
    rcases htag with rfl | ⟨s₀, rfl⟩
    · simp only [Value.toBC, BC.Ty.shape]
    · simp only [Value.toBC, BC.Ty.shape]
  have hhid : (Ω.update i out).hidden ⊆ Ω.hidden ∧ Ω.hidden ⊆ (Ω.update i out).hidden := by
    have hro : ∀ a ∈ root.hidden, a ∈ out.hidden := fun a ha =>
      ((hb.hidden_subset a ha).resolve_right (by simp [Value.hidden]))
    have hor : ∀ a ∈ out.hidden, a ∈ root.hidden := fun a ha =>
      ((hw.hidden_subset a ha).resolve_right (by simp [Value.hidden]))
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rcases Env.mem_hidden_update a ha with ha | ha
      · exact ha
      · exact Env.mem_hidden_of_lookup hl a (hor a ha)
    · rcases Env.mem_hidden_update_rev hl a ha with ha | ha
      · exact ha
      · exact Env.mem_hidden_of_lookup (Env.lookup_update_self hl) a (hro a ha)
  have hΓ : Γ.extend (Ω.update i out).hidden [] = Γ.extend Ω.hidden [] :=
    BC.LftCtx.extend_nil_congr Γ (fun a => ⟨fun h => hhid.1 h, fun h => hhid.2 h⟩)
  have hW : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω :=
    id (EnvWrite.hctx_eq (π := ⟨i, P⟩) (.base hl hw rfl) (.base hl hm.toRead)
      (by simp [Value.folds]))
  have houtWf := hrootWf.write_pres hw hm (by trivial) hshape hn hu
  refine {
    declsWf := hwf.declsWf
    tyVarsWf := hwf.tyVarsWf
    bindingsWf := by
      rw [hW]
      exact update_forall (P := fun v => Value.WellFormed D Δ (Env.hctx Γ Ω) ∅ v)
        hq hwf.bindingsWf (houtWf hwf.declsWf)
    mlToMbH := ?_
    mbToMlH := ?_
    cmlToCmbH := ?_
    cmbToCmlH := ?_
    rlToRbH := ?_
    rbToRlH := ?_
    crlToCrbH := ?_
    crbToCrlH := ?_
    loanUnique := ?_
    borrowUnique := ?_
    sbToSlH := ?_
    symbolicAgreement := ?_
    symbolicConditionalAgreement := ?_
    conditionalAgreement := ?_
    allLive := ?_ }
  · rw [hW]
    intro π vis ℓ a₀ a f fs hr
    obtain ⟨π', b₀, b, p₀, p, c, hr', hrel⟩ := hwf.mlToMbH (back (by simp) (by simp) hr)
    rcases hr' with hr' | ⟨τ_c, hr'⟩
    · obtain ⟨c', hr''⟩ := forwardMb hr'
      exact ⟨π', b₀, b, p₀, p, c', .inl hr'', hrel⟩
    · obtain ⟨c', hr''⟩ := forwardPmb hr'
      exact ⟨π', b₀, b, p₀, p, c', .inr ⟨τ_c, hr''⟩, hrel⟩
  · rw [hW]
    intro π ℓ a₀ a p₀ p c hr
    obtain ⟨c₀, hr₀⟩ := backMb hr
    obtain ⟨π', vis, b₀, b, f, fs, hr', hrel⟩ := hwf.mbToMlH hr₀
    exact ⟨π', vis, b₀, b, f, fs, forward (by simp) (by simp) hr', hrel⟩
  · rw [hW]
    intro π vis ℓ Α_c a f fs hr
    obtain ⟨π', b, p₀, p, c₀, c, v, hr', hty⟩ := hwf.cmlToCmbH (back (by simp) (by simp) hr)
    exact ⟨π', b, p₀, p, c₀, c, v, forward (by simp) (by simp) hr', hty⟩
  · rw [hW]
    intro π ℓ Α_c b p₀ p c₀ c v hr
    obtain ⟨π', vis, a, f, fs, hr', hty⟩ := hwf.cmbToCmlH (back (by simp) (by simp) hr)
    exact ⟨π', vis, a, f, fs, forward (by simp) (by simp) hr', hty⟩
  · rw [hW]
    intro π res vis ℓ a₀ b₀ b a p f fs c hr
    obtain ⟨c₀, hr₀⟩ := backRl hr
    obtain ⟨π', res', a', b', p', f₀', f', fs', hr', hp, hf⟩ := hwf.rlToRbH hr₀
    exact ⟨π', res', a', b', p', f₀', f', fs', forward (by simp) (by simp) hr', hp, hf⟩
  · rw [hW]
    intro π res ℓ a₀ a b₀ b p f₀ f fs hr
    obtain ⟨π', res', vis, a', b', p', f', fs', c, hr', hp, hf⟩ :=
      hwf.rbToRlH (back (by simp) (by simp) hr)
    obtain ⟨c', hr''⟩ := forwardRl hr'
    exact ⟨π', res', vis, a', b', p', f', fs', c', hr'', hp, hf⟩
  · rw [hW]
    intro π vis ℓ Α_c b₀ b f fs c hr
    obtain ⟨π', b', f₀', f', p, fs', hr', hty, hf⟩ :=
      hwf.crlToCrbH (back (by simp) (by simp) hr)
    exact ⟨π', b', f₀', f', p, fs', forward (by simp) (by simp) hr', hty, hf⟩
  · rw [hW]
    intro π ℓ Α_c b₀ b f₀ f p fs hr
    obtain ⟨π', vis, b', f', fs', c, hr', hty, hf⟩ :=
      hwf.crbToCrlH (back (by simp) (by simp) hr)
    exact ⟨π', vis, b', f', fs', c, forward (by simp) (by simp) hr', hty, hf⟩
  · intro π π' ℓ v v' hr hr' hi hi'
    obtain ⟨v₀, hr₀, hi₀⟩ := backLoan hr hi
    obtain ⟨v₁, hr₁, hi₁⟩ := backLoan hr' hi'
    exact hwf.loanUnique hr₀ hr₁ hi₀ hi₁
  · intro π π' ℓ v v' hr hr' hi hi'
    obtain ⟨v₀, hr₀, hi₀⟩ := backBorrow hr hi
    obtain ⟨v₁, hr₁, hi₁⟩ := backBorrow hr' hi'
    exact hwf.borrowUnique hr₀ hr₁ hi₀ hi₁
  · rw [hW]
    intro π ℓ α₀ τ₀ α τ hr
    obtain ⟨π_l, vis, β, v_l, hr', hle, hsub⟩ :=
      hwf.sbToSlH (back (by simp) (by simp) hr)
    exact ⟨π_l, vis, β, v_l, forward (by simp) (by simp) hr', hle, hsub⟩
  · intro π π' s lit lit' vis vis' hr hr'
    rcases symbolOrigin hr with ⟨rfl, rfl⟩ | ho
    · rcases symbolOrigin hr' with ⟨he, he'⟩ | ho'
      · rw [he']
      · exact (noSymbol ho').elim
    · rcases symbolOrigin hr' with ⟨rfl, rfl⟩ | ho'
      · exact (noSymbol ho).elim
      · exact hwf.symbolicAgreement ho ho'
  · intro π π' s lit vis b v τ_i_0 τ hr hr'
    have ho' := back (by simp) (by simp) hr'
    rcases symbolOrigin hr with ⟨rfl, rfl⟩ | ho
    · exact (ht (ho'.symbolicIds_subset (by simp [Value.symbolicIds]))).elim
    · exact hwf.symbolicConditionalAgreement ho ho'
  · intro π π' s b b' v v' τ_i_0 τ τ'_i_0 τ' hr hr'
    exact hwf.conditionalAgreement (back (by simp) (by simp) hr)
      (back (by simp) (by simp) hr')
  · unfold Env.AllValidLifetimes
    simp only [Value.AllValidLifetimes.hctx_iff]
    rw [hΓ]
    exact update_forall (P := Value.AllValidLifetimes (Γ.extend Ω.hidden [])) hq
      (fun r hr => Value.AllValidLifetimes.hctx_iff.mp (hwf.allLive r hr))
      (Value.AllValidLifetimes.hctx_iff.mp <| (hwf.allLive (binder, root) (List.mem_of_getElem? hq)).write hw (by trivial))

private theorem lifetimes_foldl_set {vs : List Value} {i : Nat} {old new : Value}
    (hget : vs[i]? = some old) (heq : new.toBC.lifetimes = old.toBC.lifetimes) :
    ((vs.set i new).map Value.toBC).foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ =
      (vs.map Value.toBC).foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ := by
  have hmap : (vs.set i new).map (fun v => v.toBC.lifetimes) =
      vs.map (fun v => v.toBC.lifetimes) := by
    apply List.ext_getElem (by simp)
    intro j hj hj'
    by_cases hji : j = i
    · subst j
      simp only [List.getElem_map, List.getElem_set_self,
        (List.getElem?_eq_some_iff.mp hget).2, heq]
    · simp [Ne.symm hji]
  have key : ∀ l : List Value, (l.map Value.toBC).foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ =
      (l.map (fun v => v.toBC.lifetimes)).foldl (fun acc s => acc ∪ s) ∅ := by
    intro l
    rw [List.foldl_map, List.foldl_map]
  rw [key, key, hmap]

/-- Folding over a list with one entry replaced by another the fold step cannot tell apart. -/
private theorem foldl_set_congr {α β : Type} (f : β → α → β) {a b : α}
    (hab : ∀ x, f x a = f x b) :
    ∀ (l : List α) (n : Nat) (init : β), (l.set n a).foldl f init = (l.set n b).foldl f init
  | [], _, _ => rfl
  | _ :: _, 0, _ => by simp [hab]
  | c :: l, n + 1, init => by simpa using foldl_set_congr f hab l n (f init c)

/-- Replacing a subvalue by one whose BC view has the same lifetimes keeps the lifetimes of
    the BC view (the lifetime counterpart of `Write.toBC_congr`). -/
private theorem Write.toBC_lifetimes_congr {source target old new : Value} {P : PathElems}
    (hwrite : Write source P new target) (hread : Read source P old)
    (heq : new.toBC.lifetimes = old.toBC.lifetimes) :
    target.toBC.lifetimes = source.toBC.lifetimes := by
  induction hwrite generalizing old with
  | base hP hout =>
      subst_vars
      have hsource := hread.det (.base rfl rfl)
      subst old
      exact heq
  | var hv hP hout hinner ih
  | cyclicMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih
  | activatedResLoan hv hP hout hinner ih
  | activatedResBorrow hv hP hout hinner ih
  | bot hv hP hout hinner ih
  | deadMutBorrow hv hP hout hinner ih
  | deadShrBorrow hv hP hout hinner ih =>
      subst_vars
      simp only [Value.toBC]
  | derefBox hv hP hout hinner ih
  | derefMutBorrow hv hP hout hinner ih | pinnedMutBorrow hv hP hout hinner ih
  | fakeMutLoan hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) heq
      simp only [Value.toBC, BC.Ty.lifetimes, hb]
  | @ifThenElse source new target v v' s b τ_i_0 τ P Q hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) heq
      cases b with
      | false => simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Ty.lifetimes, hb]
      | true => simp only [Value.toBC, ↓reduceIte, BC.Ty.lifetimes, hb]
  | @shrLoan source new target inner inner' vis ℓ α P Q hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) heq
      cases vis with
      | false => simpa only [Value.toBC] using hb
      | true => simp only [Value.toBC, BC.Ty.lifetimes, hb]
  | @resLoan source new target inner inner' res vis ℓ α₀ β₀ α β p f ts P Q hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) heq
      cases res with
      | false =>
          cases vis with
          | false => simp only [Value.toBC]
          | true => simp only [Value.toBC]
      | true => simp only [Value.toBC, BC.Ty.lifetimes, hb]
  | @cyclicResLoan source new target inner inner' vis ℓ β₀ β f ts P Q hv hP hout hinner ih =>
      subst_vars
      cases vis with
      | false => simp only [Value.toBC]
      | true => simp only [Value.toBC]
  | fieldTuple hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget)) heq
      simp only [Value.toBC, BC.Ty.lifetimes]
      exact lifetimes_foldl_set hget hb
  | @fieldAdt source new target inner inner' T n cons αs τs vs _ _ _ i P Q
      hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget)) heq
      cases cons with
      | false =>
          cases αs with
          | none => simp only [Value.toBC]
          | some hdr =>
              obtain ⟨αs, θ₀⟩ := hdr
              simp only [Value.toBC]
      | true =>
          simp only [Value.toBC, BC.Ty.lifetimes]
          exact lifetimes_foldl_set hget hb
  | fieldVariants hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget)) heq
      have hset := lifetimes_foldl_set hget hb
      simp only [Value.toBC, BC.Ty.lifetimes]
      exact foldl_set_congr _ (fun x => by simp only [hset]) _ _ _

/-- Turning a literal into a symbolic literal keeps `hidden_wf`: the hidden list and the fold
    anchors are unchanged, and so are the lifetimes of the BC views. -/
private theorem freshSymbolic_hiddenWf {Γ : LftCtx} {Ω : Env} {i : Nat} {P : PathElems}
    {root out : Value} {lv : Literal} {t : SymbolicId} {tag : Option (SymbolicId × Bool)}
    (hw0 : Env.HiddenWf Γ (Env.consAnonList [] Ω))
    (hl : Ω.lookup i = some root) (hm : MutRead root P (.lit tag lv))
    (hw : Write root P (.lit (some (t, true)) lv) out) :
    Env.HiddenWf Γ (Env.consAnonList [] (Ω.update i out)) := by
  simp only [Env.consAnonList_nil] at hw0 ⊢
  have hread : Read root P (.lit tag lv) := hm.toRead
  have hhid : (Ω.update i out).hidden = Ω.hidden :=
    EnvWrite.hidden_eq (π := ⟨i, P⟩) (.base hl hw rfl) (.base hl hread)
      (by simp only [Value.hidden])
  have hlifts : out.toBC.lifetimes = root.toBC.lifetimes :=
    hw.toBC_lifetimes_congr hread (by
      rcases tag with _ | ⟨s, _ | _⟩
      · simp [Value.toBC, BC.Ty.lifetimes]
      · simp [Value.toBC, BC.Ty.lifetimes]
      · simp [Value.toBC, BC.Ty.lifetimes])
  obtain ⟨q, hq, hqv⟩ := Option.map_eq_some_iff.mp hl
  obtain ⟨b, w⟩ := q
  change w = root at hqv
  subst hqv
  have hget : Ω.bindings[i]? = some (b, w) := by simpa using hq
  have hmem : ∀ b' v', (b', v') ∈ (Ω.update i out).bindings →
      (b', v') ∈ Ω.bindings ∨ (b' = b ∧ v' = out) := by
    intro b' v' hm'
    rw [Env.bindings_update Ω i out hget] at hm'
    rcases List.mem_or_eq_of_mem_set hm' with h | h
    · exact Or.inl h
    · cases h
      exact Or.inr ⟨rfl, rfl⟩
  refine ⟨hhid ▸ hw0.1, hhid ▸ hw0.2.1, ?_, ?_⟩
  · intro x v hv
    rw [hhid]
    rcases hmem _ _ hv with h | ⟨hb, rfl⟩
    · exact hw0.2.2.1 x v h
    · rw [hlifts]
      exact hw0.2.2.1 x w (hb ▸ List.mem_of_getElem? hget)
  · intro b' v hv
    rcases hmem _ _ hv with h | ⟨-, rfl⟩
    · exact hw0.2.2.2 b' v h
    · exact hw.anchorsHidden trivial (hw0.2.2.2 b w (List.mem_of_getElem? hget))

private theorem freshSymbolic_place_invariant {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {p : BC.Place} {π : Path}
    {lv : Literal} {t : SymbolicId} {tag : Option (SymbolicId × Bool)}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hp : Place Γ Ω p .mut (.lit tag lv) π)
    (htag : tag = none ∨ ∃ s₀, tag = some (s₀, false))
    (hu : Ω.UnfoldedPath π) (hm : Ω.MutablePath π (.lit tag lv))
    (hn : PathElem.bot ∉ π.projs) (ht : t ∉ Ω.symbolicIds) :
    ∃ Ω', EnvWrite Ω π (.lit (some (t, true)) lv) Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' := by
  have hfind := hp.findVarPos_of_closed hinv.closedCycles
  have hr : EnvRead Ω π (.lit tag lv) := by
    cases hp with
    | base hf hl hi => exact placeEval_mut_envRead (.base hl (.base rfl rfl)) hi rfl
  cases hr with
  | @base root hl hread =>
      obtain ⟨out, hw, hm', hb⟩ := (hm root hl).replace (new := .lit (some (t, true)) lv)
      have hew : EnvWrite Ω π (.lit (some (t, true)) lv) (Ω.update π.pos out) :=
        .base hl hw rfl
      have hsel := Env.selfrefFields_retag (.base hl hread) hew
        (Env.visiblePath_of_mutable hfind hm hu hn)
        ⟨hinv.hiddenPinned, hinv.pinnedLinks, hinv.frozenKillSteps⟩
      have hwf' := freshSymbolic_write_wellFormed hinv.core.wellFormedAndLive hl
        (hm root hl) hw hm' hb htag (hu root hl) hn ht
      have hL72 : Env.HiddenPinned2 Γ (Ω.update π.pos out) :=
        hinv.hiddenPinned2.real.write hew
          (Read.no_mutBorrow_of_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
            (fun _ _ _ _ _ _ h => by cases h))
          (fun a => by
            rw [hew.hidden_eq (.base hl hread) (by simp only [Value.hidden])]; exact Iff.rfl)
          (hew.anchors_mem_iff (.base hl hread) (by simp [Value.anchorList, Value.folds]))
      have hP2V : Env.CurHiddenPinned2V Γ (Ω.update π.pos out) :=
        (by simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V :
            Env.CurHiddenPinned2V Γ Ω).write hew
          (Read.no_mutBorrow_of_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
            (fun _ _ _ _ _ _ h => by cases h))
          (fun a => by rw [hew.hidden_eq (.base hl hread) (by simp only [Value.hidden])])
          (hew.anchors_mem_iff (.base hl hread) (by simp [Value.anchorList, Value.folds]))
      /- The stored E2 conjuncts: the retagged leaf holds no mutable borrow, so every subject is
         the source's (`Env.e2Corr_writeLeaf_w2`). -/
      have hkB : Env.SimKitB D Δ Γ (Env.consAnonList [] (Ω.update π.pos out)) :=
        hinv.kitB.leafWrite hew (.base hl hread)
          (Env.visiblePath_of_mutable hfind hm hu hn) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
          (by simp [Value.folds]) (fun he => by cases he)
          (Value.PhiFoldExists.of_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
            (fun he => by cases he))
      have hHw : ∀ a, a ∈ (Ω.update π.pos out).hidden ↔ a ∈ Ω.hidden := fun a => by
        rw [hew.hidden_eq (.base hl hread) (by simp only [Value.hidden])]
      have hAw := hew.anchors_mem_iff (.base hl hread) (by simp [Value.anchorList, Value.folds])
      have hkh : Env.SimKitH D Δ Γ [] (Ω.update π.pos out) := by
        obtain ⟨xr, rr, hgetr, hvr⟩ := Env.visiblePath_of_mutable hfind hm hu hn
        have hrr : rr = root := by
          have h₁ : Ω.lookup π.pos = some rr := by simp [Env.lookup, hgetr]
          exact Option.some.inj (h₁.symm.trans hl)
        subst hrr
        exact Env.SimKitH.of_relocate (held := []) (held' := []) hinv.deadFormsOuter hkB hHw hAw
          (Env.e2Corr_writeLeaf_w2 hgetr (Env.lt_curFrame_length_of_findVarPos hfind) hw hvr
            (fun S ℓ α₀ τ_p_0 τ_p w => Read.no_mutBorrow_of_leaf (nt := .lit (some (t, true)) lv)
              (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl) (fun _ _ _ _ _ _ h => by cases h)
              S ℓ α₀ none τ_p_0 τ_p w)
            (Env.chain_congr_perm hHw hAw))
      /- F‴ₕ (round m208A): the retagged leaf holds no borrow (`Env.fksCorr_envWritePlace_m208A`). -/
      have hfvaR : Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList [] (Ω.update π.pos out)) := by
        rw [Env.consAnonList_nil]
        exact (show Env.FksViewHidUnprot_m112D D Δ Γ Ω by
            simpa only [Env.consAnonList_nil] using hinv.fksViewHidUnprot).of_corr_m208A
          (by simpa only [Env.consAnonList_nil] using hinv.hiddenPinned)
          (by simpa only [Env.consAnonList_nil] using hinv.hiddenWf) hHw hAw
          (Env.fksCorr_envWritePlace_m208A hew (Env.visiblePath_of_mutable hfind hm hu hn)
            (.inr fun S ℓ α₀ a τ_p_0 τ_p w h => absurd h
              (Read.no_mutBorrow_of_leaf (nt := .lit (some (t, true)) lv)
                (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
                (fun _ _ _ _ _ _ h => by cases h) S ℓ α₀ (some a) τ_p_0 τ_p w))
            (Env.chain_congr_perm hHw hAw))
      have hoF := EnvWrite.outFrames_of_lt_kst hew (Env.lt_curFrame_length_of_findVarPos hfind)
      have hup' : Env.UpWf Γ (Env.consAnonList [] (Ω.update π.pos out)) := by
        rw [Env.consAnonList_nil]
        refine (by simpa only [Env.consAnonList_nil] using hinv.upWf : Env.UpWf Γ Ω).congr
          (by rw [Env.upConstraints_update]) (fun a ha => (hHw a).mpr ha)
          (fun q hq => (hAw q).mp hq) (fun y v₂ hv₂ β hβ => ?_)
        obtain ⟨q, hq, hqv⟩ := Option.map_eq_some_iff.mp hl
        obtain ⟨b, w⟩ := q
        change w = root at hqv
        subst hqv
        have hget : Ω.bindings[π.pos]? = some (b, w) := by simpa using hq
        rw [Env.bindings_update Ω π.pos out hget] at hv₂
        rcases List.mem_or_eq_of_mem_set hv₂ with h | h
        · exact ⟨y, v₂, h, hβ⟩
        · obtain ⟨hb_eq, rfl⟩ := Prod.mk.inj h
          rw [← hb_eq] at hget
          have hlifts : v₂.toBC.lifetimes = w.toBC.lifetimes :=
            hw.toBC_lifetimes_congr hread (by
              rcases tag with _ | ⟨s, _ | _⟩
              · simp [Value.toBC, BC.Ty.lifetimes]
              · simp [Value.toBC, BC.Ty.lifetimes]
              · simp [Value.toBC, BC.Ty.lifetimes])
          exact ⟨y, w, List.mem_of_getElem? hget, hlifts ▸ hβ⟩
      refine ⟨Ω.update π.pos out, hew,
        Env.SimInvariant.PreFlip.toSimBO_m90I (hkh := hkh) (hhh := Env.HeldHiddenWf.nil _)
          (hfva := hfvaR)
          (hpin2V := by simpa only [Env.consAnonList_nil] using hP2V)
          (hlo := (hinv.outerCut_m98I (.base hl hread) hew Value.lit_cut_m16.1
            Value.lit_cut_m16.2.1 Value.lit_cut_m16.2.2 (fun _ _ _ _ _ _ he => by cases he)
            hHw hAw).1)
          (hplo := (hinv.outerCut_m98I (.base hl hread) hew Value.lit_cut_m16.1
            Value.lit_cut_m16.2.1 Value.lit_cut_m16.2.2 (fun _ _ _ _ _ _ he => by cases he)
            hHw hAw).2)
          (hks := Env.SimKitKS.of_outFramesB hinv (congrArg Env.bindings hoF) hHw hAw)
          /- round m248B: `outer_unexposed` (the retag writes in the current frame) -/
          (hou := hinv.outerUnexposed.of_outFrames_anchors_m244B hoF subset_rfl subset_rfl hAw)
          /- round m354A: `outer_nf_syn` (outer frames, hidden lifetimes and anchor pairs kept) -/
          (hnf := hinv.outerNFSyn_outFramesB_m354A (congrArg Env.bindings hoF) hHw hAw)
          (hmb := hinv.outerMbSyn_outFramesB_m367B (congrArg Env.bindings hoF) hHw hAw)
          /- round m418B: `rb_hidden_eq` (a literal leaf retag) -/
          (hrb := by
            rw [Env.consAnonList_nil]
            exact hinv.rbNil_m418B.envWrite hew .lit fun a ha => (hHw a).mp ha)
          (hvf := by
          have hvf₀ : Env.VarPayloadsFrozen Γ Ω := by simpa [Env.consAnonList] using hinv.varFrozen
          simpa [Env.consAnonList] using hvf₀.write hew (hm root hl).var_not_mem
            (by simp [Call.varPayloads]))
          (hk := hinv.kitB.leafWrite hew (.base hl hread)
            (Env.visiblePath_of_mutable hfind hm hu hn) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
            (by simp [Value.folds]) (fun he => by cases he)
            (Value.PhiFoldExists.of_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
              (fun he => by cases he))) ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, hsel.1, hsel.2.1, hsel.2.2,
          hinv.outerRevealedCovered.envWrite_of_lt_hctx hew
            (Env.lt_curFrame_length_of_findVarPos hfind)
            (fun a => by
              rw [Env.consAnonList_nil, Env.consAnonList_nil,
                hew.hidden_eq (.base hl hread) (by simp only [Value.hidden])])
            (by simpa only [Env.consAnonList_nil] using
              id (EnvWrite.hctx_eq hew (.base hl hread)
                (by simp [Value.folds]))),
          Env.AnchorsContained.envWrite hinv.anchorsContained hew (.base hl hread)
            (fun a => by
              rw [Env.consAnonList_nil, Env.consAnonList_nil,
                hew.hidden_eq (.base hl hread) (by simp only [Value.hidden])])
            (by simp [Value.anchorList, Value.folds])
            trivial (fun _ _ => trivial),
          Env.HiddenPinned2W.ofReal hL72,
          Env.AnchorsAcyclicW.ofReal (hinv.anchorsAcyclic.real.of_subset fun q hq =>
            (hew.anchors_mem_iff (.base hl hread) (by simp [Value.anchorList, Value.folds]) q).mp
              hq),
          Env.FrozenKillSteps2W.ofReal (hinv.fks2.replaceLeaf (.base hl hread) hew
            (Env.visiblePath_of_mutable hfind hm hu hn) (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
            (fun he => by cases he) rfl),
          hup'⟩⟩
      rotate_left 6
      · exact freshSymbolic_hiddenWf hinv.hiddenWf hl (hm root hl) hw
      · exact hwf'
      · rw [Env.consAnonList_nil,
          (EnvWrite.hctx_eq hew (.base hl hread) (by simp [Value.folds]))]
        intro b v hmem hbanon
        obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.mp hl
        obtain ⟨binder, root'⟩ := q
        change root' = root at he
        subst root'
        have hnamed := Env.binder_of_findVarPos hfind hq
        rw [Env.bindings_update _ _ _ hq] at hmem
        rcases List.mem_or_eq_of_mem_set hmem with hmem | he
        · exact hinv.core.anonDroppable hmem hbanon
        · cases he
          rw [hnamed] at hbanon
          cases hbanon
      · exact (hinv.core.outerFrozen.stored.envWrite (.base hl hread) hew
          (fun _ => by simp [Value.toBC, Value.initLfts, BC.Ty.lifetimes])).toOuterFrozen
          (Env.hctx_frozen_le_of_eq (EnvWrite.hctx_eq hew (.base hl hread) (by simp [Value.folds])))
      · exact (hinv.core.outerAnch.stored.of_outFrames (fun q hq => by
          rwa [Env.outFrames_consAnonList_m151D, hoF] at hq)).toStored
          (Env.hctx_frozen_le_of_eq (EnvWrite.hctx_eq hew (.base hl hread) (by simp [Value.folds])))
      · exact hinv.closedCycles.envWrite hew Value.ClosedCycles.lit
          (hp.cycleFreePath hinv.closedCycles)
      · exact Env.BorrowBound.acyclic_of_origin
          (Env.BorrowBound.write (Env.borrowBound_self _) hew (.base hl hread)
            (fun _ _ => by simp [Value.ZeroBound, Value.zeroLoans]) (by trivial))
          hinv.borrowDepAcyclic

private theorem MutRead.write_toBCWithSymbolicIds {v old new out : Value}
    {P : PathElems} {Pi : BC.PathElems} {σ : SymbolicId → SymbolicId} {τ : BC.Ty}
    (hm : MutRead v P old) (hw : Write v P new out)
    (hu : v.UnfoldedPath P) (he : P = BC.PathElems.toLLBCA Pi)
    (hbc : BC.Ty.Write (v.toBCWithSymbolicIds σ) Pi (new.toBCWithSymbolicIds σ) τ) :
    out.toBCWithSymbolicIds σ = τ := by
  induction hm generalizing out Pi τ with
  | base hp hv =>
      subst hp
      have hPi : Pi = [] := (BC.PathElems.toLLBCA_eq_nil_iff).mp he.symm
      subst Pi
      have hout := hw.readback.det (.base rfl rfl)
      subst out
      cases hbc with
      | empty hp ho => exact ho.symm
      | derefBox hv hp | mutBorrow hv hp | shrBorrow hv hp
      | mutLoan hv hp | shrLoan hv hp | resLoan hv hp
      | fieldTuple hv hg hp | fieldCons hv hg hp => cases hp
  | derefBox hv hp hi ih =>
      subst hv; subst hp
      cases Pi with
      | nil => cases he
      | cons e Pi =>
          cases e with
          | loan | field i => cases he
          | deref =>
              injection he with hhead hP
              cases hw with
              | derefBox hv hp ho hw =>
                  cases hv; cases hp; subst out
                  simp only [Value.toBCWithSymbolicIds, Value.toBC, BC.Ty.substSymbolicIds] at hbc ⊢
                  cases hbc with
                  | derefBox hv hp ho hb =>
                      cases hv
                      cases hp; subst τ
                      exact congrArg BC.Ty.box (ih hw (hu.tail rfl) hP hb)
                  | empty hp ho => cases hp
                  | mutBorrow hv | shrBorrow hv | mutLoan hv
                  | shrLoan hv | resLoan hv | fieldTuple hv | fieldCons hv => cases hv
              | base hp => cases hp
              | var hv | derefMutBorrow hv | pinnedMutBorrow hv
              | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv
              | bot hv | deadMutBorrow hv | deadShrBorrow hv | resLoan hv | activatedResLoan hv | activatedResBorrow hv
              | cyclicResLoan hv | fieldTuple hv | fieldAdt hv | fieldVariants hv
                  | ifThenElse hv => cases hv
  | derefMutBorrow hv hp hi ih =>
      subst hv; subst hp
      cases Pi with
      | nil => cases he
      | cons e Pi =>
          cases e with
          | loan | field i => cases he
          | deref =>
              injection he with hhead hP
              cases hw with
              | derefMutBorrow hv hp ho hw =>
                  cases hv; cases hp; subst out
                  simp only [Value.toBCWithSymbolicIds, Value.toBC, BC.Ty.substSymbolicIds] at hbc ⊢
                  cases hbc with
                  | mutBorrow hv hp ho hb =>
                      injection hv with hα hτp hτc
                      rw [BC.LftVar.monadLift_inj] at hα
                      subst hα hτp hτc
                      cases hp; subst τ
                      exact congrArg (BC.Ty.mutBorrow _ _) (ih hw (hu.tail rfl) hP hb)
                  | empty hp ho => cases hp
                  | derefBox hv | shrBorrow hv | mutLoan hv | shrLoan hv
                  | resLoan hv | fieldTuple hv | fieldCons hv => cases hv
              | base hp => cases hp
              | var hv | derefBox hv | pinnedMutBorrow hv
              | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv
              | bot hv | deadMutBorrow hv | deadShrBorrow hv | resLoan hv | activatedResLoan hv | activatedResBorrow hv
              | cyclicResLoan hv | fieldTuple hv | fieldAdt hv | fieldVariants hv
                  | ifThenElse hv => cases hv
  | fakeMutLoan hv hp hi ih =>
      subst hv; subst hp
      cases Pi with
      | nil => cases he
      | cons e Pi =>
          cases e with
          | deref | field i => cases he
          | loan =>
              injection he with hhead hP
              cases hw with
              | fakeMutLoan hv hp ho hw =>
                  cases hv; cases hp; subst out
                  simp only [Value.toBCWithSymbolicIds, Value.toBC, BC.Ty.substSymbolicIds] at hbc ⊢
                  cases hbc with
                  | mutLoan hv hp ho hb =>
                      injection hv with hα hτ
                      rw [BC.LftVar.monadLift_inj] at hα
                      subst hα hτ
                      cases hp; subst τ
                      exact congrArg (BC.Ty.mutLoan _) (ih hw (hu.tail rfl) hP hb)
                  | empty hp ho => cases hp
                  | derefBox hv | mutBorrow hv | shrBorrow hv | shrLoan hv
                  | resLoan hv | fieldTuple hv | fieldCons hv => cases hv
              | base hp => cases hp
              | var hv | derefBox hv | derefMutBorrow hv | pinnedMutBorrow hv
              | cyclicMutBorrow hv | virtualMutLoan hv | shrLoan hv | bot hv | resLoan hv
              | deadMutBorrow hv | deadShrBorrow hv
              | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
              | fieldTuple hv | fieldAdt hv | fieldVariants hv | ifThenElse hv => cases hv
  | resLoan hv hp hi ih =>
      subst hv; subst hp
      cases Pi with
      | nil => cases he
      | cons e Pi =>
          cases e with
          | deref | field i => cases he
          | loan =>
              injection he with hhead hP
              cases hw with
              | resLoan hv hp ho hw =>
                  cases hv; cases hp; subst out
                  simp only [Value.toBCWithSymbolicIds, Value.toBC, BC.Ty.substSymbolicIds] at hbc ⊢
                  cases hbc with
                  | resLoan hv hp ho hb =>
                      injection hv with hα hτp hτc hβ hτf
                      rw [BC.LftVar.monadLift_inj] at hα hβ
                      subst hα hτp hτc hβ hτf
                      cases hp; subst τ
                      exact congrArg (fun c => BC.Ty.resLoan _ _ c _ _)
                        (ih hw (hu.tail rfl) hP hb)
                  | empty hp ho => cases hp
                  | derefBox hv | mutBorrow hv | shrBorrow hv | mutLoan hv
                  | shrLoan hv | fieldTuple hv | fieldCons hv => cases hv
              | base hp => cases hp
              | var hv | derefBox hv | derefMutBorrow hv | pinnedMutBorrow hv
              | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv
              | bot hv | deadMutBorrow hv | deadShrBorrow hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
              | fieldTuple hv | fieldAdt hv | fieldVariants hv | ifThenElse hv => cases hv
  | virtualBottom hv hp hi ih =>
      subst hp
      exact (BC.PathElems.bot_not_mem_toLLBCA Pi (he ▸ List.mem_cons_self)).elim
  | fieldTuple hv hg hp hi ih =>
      subst hv; subst hp
      cases Pi with
      | nil => cases he
      | cons e Pi =>
          cases e with
          | deref | loan => cases he
          | field j =>
              injection he with hij hP
              injection hij with hij
              subst j
              cases hw with
              | fieldTuple hv hg' hp ho hw =>
                  cases hv; cases hp; subst out
                  have hc := Option.some.inj (hg.symm.trans hg')
                  subst hc
                  simp only [Value.toBCWithSymbolicIds, Value.toBC, BC.Ty.substSymbolicIds] at hbc ⊢
                  cases hbc with
                  | fieldTuple hv hg' hp ho hb =>
                      cases hv
                      cases hp; subst τ
                      simp only [List.getElem?_map, hg, Option.map_some,
                        Option.some.injEq] at hg'
                      subst hg'
                      have hout := ih hw (hu.tail (by simpa [Value.childAt] using hg)) hP hb
                      simp only [List.map_set]
                      change BC.Ty.tuple _ = BC.Ty.tuple _
                      rw [← hout]
                      rfl
                  | empty hp ho => cases hp
                  | derefBox hv | mutBorrow hv | shrBorrow hv | mutLoan hv
                  | shrLoan hv | resLoan hv | fieldCons hv => cases hv
              | base hp => cases hp
              | var hv | derefBox hv | derefMutBorrow hv | pinnedMutBorrow hv
              | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | bot hv
              | deadMutBorrow hv | deadShrBorrow hv
              | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
              | fieldAdt hv | fieldVariants hv | ifThenElse hv => cases hv
  | fieldAdt hv hg hp hi ih =>
      subst hv; subst hp
      have hcons := hu.adt_cons
      subst hcons
      cases Pi with
      | nil => cases he
      | cons e Pi =>
          cases e with
          | deref | loan => cases he
          | field j =>
              injection he with hij hP
              injection hij with hij
              subst j
              cases hw with
              | fieldAdt hv hg' hp ho hw =>
                  cases hv; cases hp; subst out
                  have hc := Option.some.inj (hg.symm.trans hg')
                  subst hc
                  simp only [Value.toBCWithSymbolicIds, Value.toBC, BC.Ty.substSymbolicIds] at hbc ⊢
                  cases hbc with
                  | fieldCons hv hg' hp ho hb =>
                      cases hv
                      cases hp; subst τ
                      simp only [List.getElem?_map, hg, Option.map_some,
                        Option.some.injEq] at hg'
                      subst hg'
                      have hout := ih hw (hu.tail (by simpa [Value.childAt] using hg)) hP hb
                      simp only [List.map_set]
                      rw [← hout]
                      rfl
                  | empty hp ho => cases hp
                  | derefBox hv | mutBorrow hv | shrBorrow hv | mutLoan hv
                  | shrLoan hv | resLoan hv | fieldTuple hv => cases hv
              | base hp => cases hp
              | var hv | derefBox hv | derefMutBorrow hv | pinnedMutBorrow hv
              | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | bot hv
              | deadMutBorrow hv | deadShrBorrow hv
              | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
              | fieldTuple hv | fieldVariants hv | ifThenElse hv => cases hv

private theorem envWrite_toBCWithSymbolicIds {Ω Ω' : Env} {Ω_r' : BC.Env}
    {Γ : LftCtx} {p : BC.Place} {σ : SymbolicId → SymbolicId}
    {i_l i_r : Nat} {Pi : BC.PathElems} {v nv : Value} {τ : BC.Ty}
    (hfind : Ω.findVarPos p.var = some i_l)
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds σ) p .mut τ ⟨i_r, Pi⟩)
    (hwl : EnvWrite Ω ⟨i_l, Pi.toLLBCA⟩ nv Ω')
    (hwr : BC.Env.Write (Ω.toBCWithSymbolicIds σ) ⟨i_r, Pi⟩ (nv.toBCWithSymbolicIds σ) Ω_r')
    (hm : Ω.MutablePath ⟨i_l, Pi.toLLBCA⟩ v)
    (hu : Ω.UnfoldedPath ⟨i_l, Pi.toLLBCA⟩) :
    Ω'.toBCWithSymbolicIds σ = Ω_r' := by
  cases hacc with
  | base hf hl ha hpath =>
      cases hpath
      have hf₀ : Ω.toBC.pos p.var = some i_r := by
        simpa only [Env.toBCWithSymbolicIds, BC.Env.findVarPos_substSymbolicIds] using hf
      have hl₀ := hl
      simp only [Env.toBCWithSymbolicIds, BC.Env.lookup_substSymbolicIds] at hl₀
      obtain ⟨τ₀, hlook₀, he₀⟩ := Option.map_eq_some_iff.mp hl₀
      obtain ⟨i, root, hfind₀, hlook, hto⟩ := Ω.toBC_resolve hf₀ hlook₀
      have hi := Option.some.inj (hfind.symm.trans hfind₀)
      subst i
      cases hwl with
      | @base root' out hlook' hw hΩ =>
          have he := Option.some.inj (hlook.symm.trans hlook')
          subst root'; subst Ω'
          cases hwr with
          | base hlookr hwriter hΩr =>
              have he := Option.some.inj (hl.symm.trans hlookr)
              subst he; subst Ω_r'
              have heRoot := he₀
              rw [← hto] at heRoot
              rw [← heRoot] at hwriter
              have hout := (hm root hlook).write_toBCWithSymbolicIds hw (hu root hlook) rfl hwriter
              obtain ⟨q, hget, he⟩ := Option.map_eq_some_iff.mp hlook
              obtain ⟨binder, root'⟩ := q
              change root' = root at he
              subst root'
              obtain ⟨q_r, hgetr, he⟩ := Option.map_eq_some_iff.mp hlook₀
              obtain ⟨name, raw⟩ := q_r
              change raw = τ₀ at he
              subst raw
              have hname : name = p.var := by
                have hh := hf₀
                rw [BC.Env.pos, List.findIdx?_eq_some_iff_getElem] at hh
                obtain ⟨hlt, hn, hprev⟩ := hh
                have he := Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hgetr)
                rw [he] at hn
                simpa using hn
              subst name
              have hgetc : Ω.curFrame.bindings[i_l]? = some (binder, root) := by
                rw [Env.curFrame_bindings_getElem?_of_findVarPos hfind]
                exact hget
              have hraw := bindingsToBC_update (new_l := out) rfl hfind hgetc hf₀ hgetr
              unfold Env.toBCWithSymbolicIds Env.toBC BC.Env.substSymbolicIds BC.Env.update
              rw [Env.curFrame_bindings_update Ω i_l out hgetc, hraw]
              simp only [List.map_set]
              change (bindingsToBC Ω.curFrame.bindings)[i_r]? = some (p.var, τ₀) at hgetr
              have hgetr' :
                  (List.map (fun p : String × BC.Ty => (p.1, p.2.substSymbolicIds σ))
                    (bindingsToBC Ω.curFrame.bindings))[i_r]? =
                    some (p.var, τ₀.substSymbolicIds σ) := by
                simp only [List.getElem?_map, hgetr, Option.map_some]
              simp only [hgetr']
              rw [← hout]
              rfl

private theorem literal_of_mutable_image {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {π : Path} {v : Value} {τ : BC.Literal.Ty}
    (hwf : v.WellFormed D Δ Γ ∅) (hal : v.AllValidLifetimes Γ)
    (hc : Ω.ClosedCycles) (hnc : PathElem.cycle ∉ π.projs)
    (hr : EnvRead Ω π v) (hto : v.toBC = .lit τ) :
    ∃ tag lv, v = .lit tag lv ∧
      (tag = none ∨ ∃ s₀, tag = some (s₀, false)) ∧ lv.toBC = τ := by
  apply Value.toBC_cases hto
  case fnPtr =>
    intro f τs τ_fn τ_fn_0 hv he
    subst hv
    exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he, fnPtrForeignHead])).elim
  case litUntagged =>
    intro lv he ht
    exact ⟨none, lv, he, Or.inl rfl, (BC.Ty.lit.inj ht).symm⟩
  case litHidden =>
    intro s lv he ht
    exact ⟨some (s, false), lv, he, Or.inr ⟨s, rfl⟩, (BC.Ty.lit.inj ht).symm⟩
  case mutLoanHidden =>
    intro ℓ a₀ a f fs he ht
    exact (hidden_absurd_empty hc hnc hr hwf hal
      (Or.inl ⟨ℓ, a₀, a, f, fs, he, ht.symm⟩)).elim
  case cyclicMutLoanHidden =>
    intro ℓ A a f fs he ht
    exact (hidden_absurd_empty hc hnc hr hwf hal
      (Or.inr (Or.inl ⟨ℓ, A, a, f, fs, he, ht.symm⟩))).elim
  case shrLoanHidden =>
    intro ℓ a inner τ_inner he hinner ht
    subst ht
    exact (hidden_absurd_empty hc hnc hr hwf hal
      (Or.inr (Or.inr ⟨ℓ, a, inner, he, hinner⟩))).elim
  case resLoanHidden =>
    intro ℓ a₀ a p inner b₀ b f fs he ht
    subst he
    have hres : (Value.resLoan false ℓ a₀ a p inner false b₀ b f fs).ReservedImage (.lit τ) :=
      ⟨by simpa only [Value.toBC] using ht.symm, trivial⟩
    exact (hres.not_plain hwf hal trivial).elim
  case cyclicResLoanHidden =>
    intro ℓ Α_c b₀ b f fs inner he ht
    subst he
    have hres : (Value.cyclicResLoan false ℓ Α_c b₀ b f fs inner).ReservedImage (.lit τ) :=
      ⟨by simpa only [Value.toBC] using ht.symm, trivial⟩
    exact (hres.not_plain hwf hal trivial).elim
  case var | tuple | mutLoanVisible | mutBorrow | deadMutBorrow | cyclicMutLoanVisible
    | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow
    | deadShrBorrow | resLoanReserved | resLoanVisible | resBorrowReserved
    | resBorrowMutable | activatedResLoan | activatedResBorrow | cyclicResLoanVisible
    | cyclicResBorrow | box | adt | variants | cons | bot | litVisible | ifThenElseTrue
    | ifThenElseFalse =>
      intros
      simp only [reduceCtorEq] at *

private theorem access_of_namespace {Γ : LftCtx} {Ω : Env} {σ : SymbolicId → SymbolicId}
    {p : BC.Place} {τ : BC.Literal.Ty} {π : BC.Path}
    (hinj : Function.Injective σ)
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds σ) p .mut (.lit τ) π) :
    BC.Env.PlaceProj Γ Ω.toBC p .mut (.lit τ) π := by
  classical
  obtain ⟨ρ, hρ⟩ := hinj.hasLeftInverse
  have hid : ρ ∘ σ = id := funext hρ
  have hacc' := hacc.substSymbolicIds ρ
  simpa only [Env.toBCWithSymbolicIds, BC.Env.substSymbolicIds_comp, hid,
    BC.Env.substSymbolicIds_id, BC.Ty.substSymbolicIds] using hacc'

/-- The approved FreshSymbolic step at any actual mutable BC place is realized
    by a real LLBCα reorganization, with the full frozen result invariant.
    Only the correspondence map changes; hidden internal names need not be
    fresh in the requested external namespace, and the source map need not
    be surjective. -/
theorem freshSymbolic_simWithSymbolicIds {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {σ : SymbolicId → SymbolicId}
    {p : BC.Place} {τ : BC.Literal.Ty} {π : BC.Path}
    {s : SymbolicId} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hinj : Function.Injective σ)
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds σ) p .mut (.lit τ) π)
    (hs : s ∉ (Ω.toBCWithSymbolicIds σ).symbolicIds)
    (hwrite : BC.Env.Write (Ω.toBCWithSymbolicIds σ) π (.symbolic s τ) Ω_r') :
    ReorgSimWithSymbolicIds D Δ Γ Ω Γ Ω_r' := by
  obtain ⟨i_r, Pi⟩ := π
  have hacc₀ := access_of_namespace hinj hacc
  obtain ⟨v, i_l, hp, hto, -, hu, hm⟩ :=
    access_toBC_mut_supported (Ω := Ω) hinv.core.wellFormedAndLive hinv.hiddenWf
      hinv.closedCycles hacc₀
  have hr : EnvRead Ω ⟨i_l, Pi.toLLBCA⟩ v := by
    cases hp with
    | base hf hl hi => exact placeEval_mut_envRead (.base hl (.base rfl rfl)) hi rfl
  obtain ⟨tag, lv, rfl, htag, hτ⟩ :=
    literal_of_mutable_image (hm.wellFormed hinv.core.wellFormedAndLive.bindingsWf hr)
      (hinv.core.wellFormedAndLive.allLive_read_hctx hr) hinv.closedCycles
      (BC.PathElems.cycle_not_mem_toLLBCA Pi) hr hto
  obtain ⟨t, σ', ht, hi, he, hfix, hsource⟩ :=
    Ω.fresh_toBCWithSymbolicIds hinj (Finset.Subset.refl _) hs
  obtain ⟨Ω', hw, hinv'⟩ :=
    freshSymbolic_place_invariant hinv hp htag hu hm
      (BC.PathElems.bot_not_mem_toLLBCA Pi) ht
  have hnew : (Value.lit (some (t, true)) lv).toBCWithSymbolicIds σ' = .symbolic s τ := by
    simp only [Value.toBCWithSymbolicIds, Value.toBC, BC.Ty.substSymbolicIds, he, hτ]
  have hacc' : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds σ') p .mut (.lit τ) ⟨i_r, Pi⟩ := by
    rw [hsource]
    exact hacc
  have hwrite' :
      BC.Env.Write (Ω.toBCWithSymbolicIds σ') ⟨i_r, Pi⟩
        ((Value.lit (some (t, true)) lv).toBCWithSymbolicIds σ') Ω_r' := by
    rw [hsource, hnew]
    exact hwrite
  exact ⟨Ω', .single (.freshSymbolic ht hp htag hw rfl), hinv', σ', hi,
    envWrite_toBCWithSymbolicIds (hp.findVarPos_of_closed hinv.closedCycles)
      hacc' hw hwrite' hm hu⟩

/-- Same as `freshSymbolic_simWithSymbolicIds`, also exposing that `upConstraints`, `hidden`,
    and `anchors` are unchanged. -/
theorem freshSymbolic_simWithSymbolicIds_up {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {σ : SymbolicId → SymbolicId}
    {p : BC.Place} {τ : BC.Literal.Ty} {π : BC.Path}
    {s : SymbolicId} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hinj : Function.Injective σ)
    (hacc : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds σ) p .mut (.lit τ) π)
    (hs : s ∉ (Ω.toBCWithSymbolicIds σ).symbolicIds)
    (hwrite : BC.Env.Write (Ω.toBCWithSymbolicIds σ) π (.symbolic s τ) Ω_r') :
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
      Ω'.upConstraints = Ω.upConstraints ∧
      (∀ x ∈ Ω'.hidden, x ∈ Ω.hidden) ∧ (∀ q ∈ Ω'.anchors, q ∈ Ω.anchors) ∧
      ∃ σ', Function.Injective σ' ∧ Ω'.toBCWithSymbolicIds σ' = Ω_r' := by
  obtain ⟨i_r, Pi⟩ := π
  have hacc₀ := access_of_namespace hinj hacc
  obtain ⟨v, i_l, hp, hto, -, hu, hm⟩ :=
    access_toBC_mut_supported (Ω := Ω) hinv.core.wellFormedAndLive hinv.hiddenWf
      hinv.closedCycles hacc₀
  have hr : EnvRead Ω ⟨i_l, Pi.toLLBCA⟩ v := by
    cases hp with
    | base hf hl hi => exact placeEval_mut_envRead (.base hl (.base rfl rfl)) hi rfl
  obtain ⟨tag, lv, rfl, htag, hτ⟩ :=
    literal_of_mutable_image (hm.wellFormed hinv.core.wellFormedAndLive.bindingsWf hr)
      (hinv.core.wellFormedAndLive.allLive_read_hctx hr) hinv.closedCycles
      (BC.PathElems.cycle_not_mem_toLLBCA Pi) hr hto
  obtain ⟨t, σ', ht, hi, he, -, hsource⟩ :=
    Ω.fresh_toBCWithSymbolicIds hinj (Finset.Subset.refl _) hs
  obtain ⟨Ω', hw, hinv'⟩ :=
    freshSymbolic_place_invariant hinv hp htag hu hm
      (BC.PathElems.bot_not_mem_toLLBCA Pi) ht
  have hnew : (Value.lit (some (t, true)) lv).toBCWithSymbolicIds σ' = .symbolic s τ := by
    simp only [Value.toBCWithSymbolicIds, Value.toBC, BC.Ty.substSymbolicIds, he, hτ]
  have hacc' : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds σ') p .mut (.lit τ) ⟨i_r, Pi⟩ := by
    rw [hsource]; exact hacc
  have hwrite' :
      BC.Env.Write (Ω.toBCWithSymbolicIds σ') ⟨i_r, Pi⟩
        ((Value.lit (some (t, true)) lv).toBCWithSymbolicIds σ') Ω_r' := by
    rw [hsource, hnew]; exact hwrite
  have hupEq : Ω'.upConstraints = Ω.upConstraints := by
    cases hw with | base _ _ h => subst h; exact Env.upConstraints_update ..
  have hhid : ∀ x ∈ Ω'.hidden, x ∈ Ω.hidden := fun x hx => by
    rwa [hw.hidden_eq hr (by simp only [Value.hidden])] at hx
  have hanc : ∀ q ∈ Ω'.anchors, q ∈ Ω.anchors := fun q hq =>
    (hw.anchors_mem_iff hr (by simp [Value.anchorList, Value.folds]) q).mp hq
  exact ⟨Ω', .single (.freshSymbolic ht hp htag hw rfl), hinv', hupEq, hhid, hanc, σ', hi,
    envWrite_toBCWithSymbolicIds (hp.findVarPos_of_closed hinv.closedCycles)
      hacc' hw hwrite' hm hu⟩

/-- Exact identity-namespace realization when the chosen BC name is also
fresh in full runtime support. Visible-only freshness needs preparation. -/
theorem freshSymbolic_sim_of_runtime_fresh {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {p : BC.Place} {τ : BC.Literal.Ty} {π : BC.Path}
    {s : SymbolicId} {Ω_r' : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hacc : BC.Env.PlaceProj Γ Ω.toBC p .mut (.lit τ) π)
    (hs : s ∉ Ω.symbolicIds)
    (hwrite : BC.Env.Write Ω.toBC π (.symbolic s τ) Ω_r') :
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧
      Ω'.toBC = Ω_r' := by
  obtain ⟨i_r, Pi⟩ := π
  obtain ⟨v, i_l, hp, hto, -, hu, hm⟩ :=
    access_toBC_mut_supported (Ω := Ω) hinv.core.wellFormedAndLive hinv.hiddenWf
      hinv.closedCycles hacc
  have hr : EnvRead Ω ⟨i_l, Pi.toLLBCA⟩ v := by
    cases hp with
    | base hf hl hi => exact placeEval_mut_envRead (.base hl (.base rfl rfl)) hi rfl
  obtain ⟨tag, lv, rfl, htag, hτ⟩ :=
    literal_of_mutable_image (hm.wellFormed hinv.core.wellFormedAndLive.bindingsWf hr)
      (hinv.core.wellFormedAndLive.allLive_read_hctx hr) hinv.closedCycles
      (BC.PathElems.cycle_not_mem_toLLBCA Pi) hr hto
  obtain ⟨Ω', hw, hinv'⟩ :=
    freshSymbolic_place_invariant hinv hp htag hu hm
      (BC.PathElems.bot_not_mem_toLLBCA Pi) hs
  have hnew : (Value.lit (some (s, true)) lv).toBCWithSymbolicIds id = .symbolic s τ := by
    simp only [Value.toBCWithSymbolicIds, Value.toBC, BC.Ty.substSymbolicIds, id_eq, hτ]
  have hacc' : BC.Env.PlaceProj Γ (Ω.toBCWithSymbolicIds id) p .mut (.lit τ) ⟨i_r, Pi⟩ := by
    simpa only [Env.toBCWithSymbolicIds_id] using hacc
  have hwrite' : BC.Env.Write (Ω.toBCWithSymbolicIds id) ⟨i_r, Pi⟩
      ((Value.lit (some (s, true)) lv).toBCWithSymbolicIds id) Ω_r' := by
    rw [Env.toBCWithSymbolicIds_id, hnew]
    exact hwrite
  refine ⟨Ω', .single (.freshSymbolic hs hp htag hw rfl), hinv', ?_⟩
  simpa only [Env.toBCWithSymbolicIds_id] using
    envWrite_toBCWithSymbolicIds (hp.findVarPos_of_closed hinv.closedCycles)
      hacc' hw hwrite' hm hu

private def namespaceRegressionEnv : Env := ⟨[
  .binding (.named "x") (.box (.lit none ⟨true, .bool true⟩)),
  .binding (.named "visible") (.lit (some (⟨1⟩, true)) ⟨false, .bool true⟩),
  .frame,
  .binding .anon (.lit (some (⟨0⟩, true)) ⟨false, .bool true⟩)], ∅⟩

private theorem namespaceRegression_read {π : Path} {v : Value}
    (hr : EnvRead namespaceRegressionEnv π v) :
    v = .box (.lit none ⟨true, .bool true⟩) ∨ v = .lit none ⟨true, .bool true⟩ ∨
      v = .lit (some (⟨1⟩, true)) ⟨false, .bool true⟩ ∨
      v = .lit (some (⟨0⟩, true)) ⟨false, .bool true⟩ := by
  cases hr with
  | base hl hr =>
      obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
      simp only [namespaceRegressionEnv, Env.bindings, List.filterMap_cons,
        List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hb
      rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases hP : π.projs with
        | nil =>
            rw [hP] at hr
            exact Or.inl (hr.det (.base rfl rfl))
        | cons e P =>
            rw [hP] at hr
            obtain ⟨c, hc, hi⟩ := Read.cons_iff.mp hr
            cases e with
            | deref =>
                simp only [Value.childAt, Option.some.injEq] at hc
                subst c
                exact Or.inr (Or.inl (read_leaf (by intro e; simp [Value.childAt]) hi).2)
            | loan | bot | cycle | var | field i | ifThenElse =>
                simp [Value.childAt] at hc
      · exact Or.inr (Or.inr (Or.inl (read_leaf (by intro e; simp [Value.childAt]) hr).2))
      · exact Or.inr (Or.inr (Or.inr (read_leaf (by intro e; simp [Value.childAt]) hr).2))

/-- The invariant kit of the fixture: it reads no mutable borrow, pinned mutable borrow nor
    `φ`-fold. -/
private theorem namespaceRegression_kit :
    Env.SimKitH BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty [] namespaceRegressionEnv := by
  refine Env.SimKitH.of_noReads (fun hr => ?_) (fun hr => ?_) (fun hr => ?_)
  · rcases namespaceRegression_read hr with h | h | h | h
    · cases h
    · cases h
    · cases h
    · cases h
  · rcases namespaceRegression_read hr with h | h | h | h
    · cases h
    · cases h
    · cases h
    · cases h
  · rcases namespaceRegression_read hr with h | h | h | h
    · cases h
    · cases h
    · cases h
    · cases h

private theorem namespaceRegression_invariant :
    Env.SimInvariant BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty []
      namespaceRegressionEnv := by
  have noLoans {π : Path} {v : Value} (hr : EnvRead namespaceRegressionEnv π v) :
      v.loans = [] := by
    rcases namespaceRegression_read hr with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · rfl
  have noSymbolicConflict {π : Path} {s : SymbolicId} {lv : Literal} {vis : Bool}
      (hr : EnvRead namespaceRegressionEnv π (.lit (some (s, vis)) lv)) :
      lv = ⟨false, .bool true⟩ := by
    rcases namespaceRegression_read hr with he | he | he | he
    · cases he
    · cases he
    · exact (Value.lit.inj he).2
    · exact (Value.lit.inj he).2
  have noConditional {π : Path} {s : SymbolicId} {b : Bool} {v : Value} {τ_i_0 τ : BC.Ty}
      (hr : EnvRead namespaceRegressionEnv π (.ifThenElse s b v τ_i_0 τ)) : False := by
    rcases namespaceRegression_read hr with he | he | he | he
    · cases he
    · cases he
    · cases he
    · cases he
  have hbindings : ∀ q ∈ namespaceRegressionEnv.bindings,
      q.2.WellFormed BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty ∅ := by
    simp [namespaceRegressionEnv, Env.bindings, Value.WellFormed]
  have hfull : Env.WellFormedAndLive BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty
      namespaceRegressionEnv := by
    refine {
      declsWf := ?_
      tyVarsWf := TyVarCtx.WellFormed.empty _ _
      bindingsWf := by
        rw [Env.hctx_of_hidden_nil (by simp [namespaceRegressionEnv, Env.hidden, Env.bindings,
          Value.hidden])]
        exact hbindings
      mlToMbH := ?_
      mbToMlH := ?_
      cmlToCmbH := ?_
      cmbToCmlH := ?_
      rlToRbH := ?_
      rbToRlH := ?_
      crlToCrbH := ?_
      crbToCrlH := ?_
      loanUnique := ?_
      borrowUnique := ?_
      sbToSlH := ?_
      symbolicAgreement := ?_
      symbolicConditionalAgreement := ?_
      conditionalAgreement := ?_
      allLive := ?_ }
    · simp [BC.DeclCtx.WellFormed, BC.DeclCtx.empty]
    · intro π vis ℓ a₀ a f fs hr
      simpa [Value.loans] using noLoans hr
    · intro π ℓ a₀ a p₀ p c hr
      simpa [Value.loans] using noLoans hr
    · intro π vis ℓ Α_c a f fs hr
      simpa [Value.loans] using noLoans hr
    · intro π ℓ Α_c b p₀ p c₀ c v hr
      simpa [Value.loans] using noLoans hr
    · intro π res vis ℓ a₀ b₀ b a p f fs c hr
      simpa [Value.loans] using noLoans hr
    · intro π res ℓ a₀ a b₀ b p f₀ f fs hr
      simpa [Value.loans] using noLoans hr
    · intro π vis ℓ Α_c b₀ b f fs c hr
      simpa [Value.loans] using noLoans hr
    · intro π ℓ Α_c b₀ b f₀ f p fs hr
      simpa [Value.loans] using noLoans hr
    · intro π π' ℓ v v' hr hr' hi hi'
      rcases namespaceRegression_read hr with rfl | rfl | rfl | rfl
      · cases hi
      · cases hi
      · cases hi
      · cases hi
    · intro π π' ℓ v v' hr hr' hi hi'
      rcases namespaceRegression_read hr with rfl | rfl | rfl | rfl
      · cases hi
      · cases hi
      · cases hi
      · cases hi
    · intro π ℓ a₀ τ₀ a τ hr
      simpa [Value.loans] using noLoans hr
    · intro π π' s lv lv' vis vis' hr hr'
      rw [noSymbolicConflict hr, noSymbolicConflict hr']
    · intro π π' s lv vis b v τ_i_0 τ hr hr'
      exact (noConditional hr').elim
    · intro π π' s b b' v v' τ_i_0 τ τ'_i_0 τ' hr hr'
      exact (noConditional hr).elim
    · simp [namespaceRegressionEnv, Env.bindings, Env.AllValidLifetimes,
        Value.AllValidLifetimes]
  have hpin : Env.HiddenPinned .empty (Env.consAnonList [] namespaceRegressionEnv) := by
    intro x v hm
    simp [namespaceRegressionEnv, Env.consAnonList, Env.hidden, Env.bindings, Value.hidden]
  have hlinks : Env.PinnedLinks .empty .empty .empty
      (Env.consAnonList [] namespaceRegressionEnv) := by
    intro π_b ℓ α₀ β_c τ_p_0 τ_p τ_c v_c hr
    rcases namespaceRegression_read hr with h | h | h | h
    · cases h
    · cases h
    · cases h
    · cases h
  have hfks : Env.FrozenKillStepsV1 .empty .empty .empty
      (Env.consAnonList [] namespaceRegressionEnv) := by
    rintro π_b ℓ α₀ α τ_p_0 τ_p w ⟨hr, -⟩
    rcases namespaceRegression_read hr with h | h | h | h
    · cases h
    · cases h
    · cases h
    · cases h
  -- the fixture has no mutable borrow and no mutable loan: TU, `loans_landed`, F-OUT2, P2-K
  have hnmb : ∀ π ℓ α₀ α τ_p_0 τ_p w,
      ¬ EnvRead namespaceRegressionEnv π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    intro π ℓ α₀ α τ_p_0 τ_p w hr
    rcases namespaceRegression_read hr with h | h | h | h
    · cases h
    · cases h
    · cases h
    · cases h
  have hnml : ∀ π vis ℓ α₀ α τ_f τs,
      ¬ EnvRead namespaceRegressionEnv π (.mutLoan vis ℓ α₀ α τ_f τs) := by
    intro π vis ℓ α₀ α τ_f τs hr
    rcases namespaceRegression_read hr with h | h | h | h
    · cases h
    · cases h
    · cases h
    · cases h
  have hnvml : ∀ π α₀ α v τ_f τs,
      ¬ EnvRead namespaceRegressionEnv π (.virtualMutLoan α₀ α v τ_f τs) := by
    intro π α₀ α v τ_f τs hr
    rcases namespaceRegression_read hr with h | h | h | h
    · cases h
    · cases h
    · cases h
    · cases h
  have hnrl : ∀ π res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs,
      ¬ EnvRead namespaceRegressionEnv π (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) := by
    intro π res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs hr
    rcases namespaceRegression_read hr with h | h | h | h
    · cases h
    · cases h
    · cases h
    · cases h
  have hncrl : ∀ π vis ℓ Α_c β₀ β τ_f τs v_c,
      ¬ EnvRead namespaceRegressionEnv π (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c) := by
    intro π vis ℓ Α_c β₀ β τ_f τs v_c hr
    rcases namespaceRegression_read hr with h | h | h | h
    · cases h
    · cases h
    · cases h
    · cases h
  have hnrb : ∀ π res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f,
      ¬ EnvRead namespaceRegressionEnv π (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f) := by
    intro π res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f hr
    rcases namespaceRegression_read hr with h | h | h | h
    · cases h
    · cases h
    · cases h
    · cases h
  refine Env.SimInvariant.PreFlip.toSimH (hvf := Env.VarPayloadsFrozen.of_read fun hr => by
      rcases namespaceRegression_read hr with h | h | h | h
      · cases h
      · cases h
      · cases h
      · cases h)
    (hkh := namespaceRegression_kit)
    (hlo := (Env.SimKitP3.of_noMutBorrowLoan hnml hnvml hnrl hncrl).loansLanded.toOuter)
    (hplo := (Env.SimKitPL.of_noMutBorrow hnmb).promiseLanded.toOuter)
    (hks := Env.SimKitKS.of_noMutBorrow hnmb)
    (hfva := Env.FksViewHidUnprot_m112D.of_noMutBorrow_m114D hnmb)
    /- round m268B: `outer_unexposed` (the empty context has no member lifetime; formerly the
       builder default) -/
    (hou := Env.MembersUnexposed_m210C.of_live_frozen_m238I (by simp [BC.LftCtx.empty]))
    /- round m354A: `outer_nf_syn` (the fixture reads no loan, so it has no landing subject) -/
    (hnf := Env.OuterNFSyn_m349I.of_noLoans_m354A hnml hnvml hnrl hncrl hnrb)
    /- round m367B: `outer_mb_syn` (the fixture reads no mutable borrow) -/
    (hmb := Env.OuterMbSyn_m353I.of_noMB_m367B hnmb)
    /- round m418B: `rb_hidden_eq` (the fixture reads no reserved borrow) -/
    (hrb := by
      rw [Env.consAnonList_nil]
      exact fun π res ℓ a₀ α τ_p τs b₀ β g f hr _ => absurd hr (hnrb π res ℓ a₀ α τ_p τs b₀ β g f))
    (hpin2V := fun _ _ _ _ _ _ _ hr _ _ _ => absurd hr (hnmb _ _ _ _ _ _ _))
    ⟨⟨hfull, ?_, ?_, ?_⟩, ?_, ?_, ?_, hpin, hlinks, Env.frozenKillStepsHeld_zero.mpr hfks, ?_,
    ?_,
    Env.HiddenPinned2W.ofReal (fun _ _ _ _ _ _ _ hr _ _ => by
      rcases namespaceRegression_read hr with h | h | h | h
      · cases h
      · cases h
      · cases h
      · cases h),
    Env.AnchorsAcyclicW.ofReal (Env.AnchorsAcyclic.of_hidden_nil (by
      simp [namespaceRegressionEnv, Env.consAnonList, Env.hidden, Env.bindings, Value.hidden])),
    Env.FrozenKillSteps2W.ofReal (Env.FrozenKillStepsHeld2.of_noMutBorrow fun hr => by
      rcases namespaceRegression_read hr with h | h | h | h
      · cases h
      · cases h
      · cases h
      · cases h),
    Env.UpWf.empty rfl⟩
  · intro b v hm he
    subst b
    simp only [namespaceRegressionEnv, Env.bindings, List.filterMap_cons,
      List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq, reduceCtorEq, false_and, false_or, true_and] at hm
    subst v
    exact .lit rfl
  · simp [Env.OuterFrozen, namespaceRegressionEnv, Env.outFrames, Env.bindings]
  · simp [Env.OuterAnchStoredP_m155I, namespaceRegressionEnv, Env.outFrames, Env.bindings]
  · apply Env.ClosedCycles.of_roots
    intro i v hl
    obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
    change (b, v) ∈ namespaceRegressionEnv.bindings at hb
    simp only [namespaceRegressionEnv, Env.bindings, List.filterMap_cons,
      List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .box .lit
    · exact .lit
    · exact .lit
  · apply Env.BorrowBound.acyclic (R := fun _ _ => False)
    · intro i v hl
      obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
      change (b, v) ∈ namespaceRegressionEnv.bindings at hb
      simp only [namespaceRegressionEnv, Env.bindings, List.filterMap_cons,
        List.filterMap_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
      rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · trivial
      · trivial
      · trivial
    · intro a b c h
      exact h.elim
    · intro ℓ h
      exact h
  · refine ⟨by simp [namespaceRegressionEnv, Env.hidden, Env.bindings, Value.hidden],
      by simp [namespaceRegressionEnv, Env.hidden, Env.bindings, Value.hidden],
      fun x v hm => ?_, fun b v hm => ?_⟩
    · simp [namespaceRegressionEnv, Env.hidden, Env.bindings, Value.hidden]
    · have hm' : (b, v) ∈ [(BC.Binder.named "x", Value.box (.lit none ⟨true, .bool true⟩)),
          (BC.Binder.named "visible", Value.lit (some (⟨1⟩, true)) ⟨false, .bool true⟩),
          (BC.Binder.anon, Value.lit (some (⟨0⟩, true)) ⟨false, .bool true⟩)] := hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm'
      rcases hm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact trivial
      · exact trivial
      · exact trivial
  · intro x root Q₀ e R y c u hmem
    simp [namespaceRegressionEnv, Env.outFrames, Env.bindings] at hmem
  · intro b v hm
    have hm' : (b, v) ∈ [(BC.Binder.named "x", Value.box (.lit none ⟨true, .bool true⟩)),
        (BC.Binder.named "visible", Value.lit (some (⟨1⟩, true)) ⟨false, .bool true⟩),
        (BC.Binder.anon, Value.lit (some (⟨0⟩, true)) ⟨false, .bool true⟩)] := hm
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm'
    rcases hm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · trivial
    · trivial
    · trivial

/-- A nested mutable-place regression with visible support `{2}`, a hidden
    physical ID `0` whose source image is the requested fresh BC ID `1`, and
    the nonsurjective source map `n ↦ n + 1`. Both source and result retain the
    full invariant; the target is an actual BC FreshSymbolic step. -/
theorem freshSymbolic_namespace_regression :
    let Ω : Env := ⟨[
      .binding (.named "x") (.box (.lit none ⟨true, .bool true⟩)),
      .binding (.named "visible") (.lit (some (⟨1⟩, true)) ⟨false, .bool true⟩),
      .frame,
      .binding .anon (.lit (some (⟨0⟩, true)) ⟨false, .bool true⟩)], ∅⟩
    let σ : SymbolicId → SymbolicId := fun s => ⟨s.id + 1⟩
    let target : BC.Env := ⟨[
      ("x", .box (.symbolic ⟨1⟩ (.val (.bool true)))),
      ("visible", .symbolic ⟨2⟩ .bool)]⟩
    Env.SimInvariant BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty [] Ω ∧
      Function.Injective σ ∧ ¬ Function.Surjective σ ∧
      (⟨0⟩ : SymbolicId) ∈ Ω.symbolicIds ∧ σ ⟨0⟩ = ⟨1⟩ ∧
      (Ω.toBCWithSymbolicIds σ).symbolicIds = {⟨2⟩} ∧
      BC.DirectReorg BC.DeclCtx.empty TyVarCtx.empty.toBC BC.LftCtx.empty
        (Ω.toBCWithSymbolicIds σ) BC.LftCtx.empty target ∧
      ReorgSimWithSymbolicIds BC.DeclCtx.empty TyVarCtx.empty BC.LftCtx.empty
        Ω BC.LftCtx.empty target := by
  dsimp only
  let σ : SymbolicId → SymbolicId := fun s => ⟨s.id + 1⟩
  have hi : Function.Injective σ := by
    intro a b he
    have he' := congrArg BC.SymbolicId.id he
    have hid : a.id = b.id := Nat.add_right_cancel he'
    cases a
    cases b
    cases hid
    rfl
  have hns : ¬ Function.Surjective σ := by
    intro h
    obtain ⟨s, hs⟩ := h ⟨0⟩
    have he := congrArg BC.SymbolicId.id hs
    simp [σ] at he
  have hview : namespaceRegressionEnv.toBCWithSymbolicIds σ =
      ⟨[("x", .box (.lit (.val (.bool true)))),
        ("visible", .symbolic ⟨2⟩ .bool)]⟩ := by
    simp [namespaceRegressionEnv, Env.toBCWithSymbolicIds, Env.toBC, bindingsToBC,
      Env.curFrame, Env.bindings, Value.toBC, Literal.toBC,
      BC.Env.substSymbolicIds, BC.Ty.substSymbolicIds, BC.Literal.Val.ty, σ]
  have hs : (⟨1⟩ : SymbolicId) ∉ (namespaceRegressionEnv.toBCWithSymbolicIds σ).symbolicIds := by
    rw [hview]
    simp [BC.Env.symbolicIds, BC.Ty.symbolicIds]
  have ha : BC.Env.PlaceProj BC.LftCtx.empty (namespaceRegressionEnv.toBCWithSymbolicIds σ)
      ⟨"x", [.deref]⟩ .mut (.lit (.val (.bool true))) ⟨0, [.deref]⟩ := by
    rw [hview]
    exact .base rfl rfl rfl rfl (.derefBox rfl rfl rfl (.base rfl rfl))
  have hw : BC.Env.Write (namespaceRegressionEnv.toBCWithSymbolicIds σ) ⟨0, [.deref]⟩
      (.symbolic ⟨1⟩ (.val (.bool true)))
      ⟨[("x", .box (.symbolic ⟨1⟩ (.val (.bool true)))),
        ("visible", .symbolic ⟨2⟩ .bool)]⟩ := by
    rw [hview]
    exact .base rfl rfl rfl (.derefBox rfl rfl rfl (.empty rfl))
  refine ⟨namespaceRegression_invariant, hi, hns, ?_, rfl, ?_,
    .freshSymbolic hs ha hw rfl,
    freshSymbolic_simWithSymbolicIds namespaceRegression_invariant hi ha hs hw⟩
  · simp [Env.symbolicIds, Env.bindings, Value.symbolicIds]
  · change (namespaceRegressionEnv.toBCWithSymbolicIds σ).symbolicIds = {⟨2⟩}
    rw [hview]
    simp [BC.Env.symbolicIds, BC.Ty.symbolicIds]

end BorrowCheck.LLBCA

end
