module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnchorsContained
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.Cleanup
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyEvaluation
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.Operand
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.Stage7Fields
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.SimInvariantRes

@[expose] public section

namespace BorrowCheck.LLBCA.Call

theorem substEnv_lookupVar (σ : BC.Subst) (Ω : BC.Env) (x : String) :
    (substEnv σ Ω).lookupVar x = (Ω.lookupVar x).map (BC.Value.subst σ) := by
  cases Ω with
  | mk bs =>
      induction bs with
      | nil => simp [substEnv, BC.Env.lookupVar]
      | cons p bs ih =>
          obtain ⟨y, τ⟩ := p
          by_cases hxy : x = y
          · simp [substEnv, BC.Env.lookupVar, hxy]
          · simpa [substEnv, BC.Env.lookupVar, hxy] using ih

theorem lookupVar_cons (b : Binder) (v : Value) (Ω : Env) (x : String) :
    (Env.mk (.binding b v :: Ω.elems)).lookupVar x =
      if b = .named x then some v else Ω.lookupVar x := by
  change (((b, v) :: Ω.curFrame.bindings).findIdx? (fun p => p.1 == .named x)).bind
      (fun i => (((b, v) :: Ω.bindings)[i]?).map Prod.snd) =
    if b = .named x then some v else
      (Ω.curFrame.bindings.findIdx? (fun p => p.1 == .named x)).bind
        (fun i => (Ω.bindings[i]?).map Prod.snd)
  rw [List.findIdx?_cons]
  by_cases hb : b = .named x
  · simp [hb]
  · cases hf : Ω.curFrame.bindings.findIdx? (fun p => p.1 == .named x) with
    | none => simp [hb]
    | some i => simp [hb]

theorem lookupVar_toBC (Ω : Env) (x : String) :
    Ω.toBC.lookupVar x = (Ω.lookupVar x).map Value.toBC := by
  cases Ω with
  | mk es =>
      induction es with
      | nil =>
          simp [Env.toBC, Env.curFrame, Env.bindings, bindingsToBC,
            BC.Env.lookupVar, Env.lookupVar, Env.findVarPos]
      | cons e es ih =>
          cases e with
          | frame =>
              simp [Env.toBC, Env.curFrame, Env.bindings, bindingsToBC,
                BC.Env.lookupVar, Env.lookupVar, Env.findVarPos]
          | binding b v =>
              rw [lookupVar_cons]
              cases b with
              | anon =>
                  simpa [Env.toBC, Env.curFrame, Env.bindings, bindingsToBC,
                    BC.Env.lookupVar] using ih
              | named y =>
                  by_cases hxy : x = y
                  · simp [Env.toBC, Env.curFrame, Env.bindings, bindingsToBC,
                      BC.Env.lookupVar, hxy]
                  · simpa [Env.toBC, Env.curFrame, Env.bindings, bindingsToBC,
                      BC.Env.lookupVar, hxy, Ne.symm hxy] using ih

theorem named_root_of_toBC_lookup {Ω : Env} {x : String} {τ : BC.Value}
    (h : Ω.toBC.lookupVar x = some τ) :
    ∃ i v, Ω.findVarPos x = some i ∧ Ω.bindings[i]? = some (.named x, v) ∧
      Ω.lookup i = some v ∧ v.toBC = τ ∧ i < Ω.curFrame.bindings.length := by
  rw [lookupVar_toBC] at h
  obtain ⟨v, hv, ht⟩ := Option.map_eq_some_iff.mp h
  cases hf : Ω.findVarPos x with
  | none => simp only [Env.lookupVar, hf, Option.bind_none, reduceCtorEq] at hv
  | some i =>
      have hl : Ω.lookup i = some v := by simpa only [Env.lookupVar, hf, Option.bind_some] using hv
      obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp hl
      have hn := Env.binder_of_findVarPos hf hp
      have hi : i < Ω.curFrame.bindings.length :=
        (List.findIdx?_eq_some_iff_getElem.mp hf).1
      obtain ⟨b, w⟩ := p
      simp only at he hn
      subst b; subst w
      exact ⟨i, v, rfl, hp, hl, ht, hi⟩

theorem bc_lookupVar_resolve {Ω : BC.Env} {x : String} {τ : BC.Value}
    (h : Ω.lookupVar x = some τ) :
    ∃ i, Ω.findVarPos x = some i ∧ Ω.bindings[i]? = some (x, τ) := by
  cases Ω with
  | mk bs =>
      induction bs with
      | nil => simp [BC.Env.lookupVar] at h
      | cons p bs ih =>
          obtain ⟨y, υ⟩ := p
          by_cases hxy : x = y
          · subst y
            have hv : υ = τ := by simpa [BC.Env.lookupVar] using h
            subst υ
            exact ⟨0, by simp [BC.Env.findVarPos, List.findIdx?_cons], rfl⟩
          · have ht : (BC.Env.mk bs).lookupVar x = some τ := by
              simpa [BC.Env.lookupVar, hxy] using h
            obtain ⟨i, hf, hi⟩ := ih ht
            refine ⟨i + 1, ?_, by simpa using hi⟩
            simp only [BC.Env.findVarPos] at hf
            simp [BC.Env.findVarPos, List.findIdx?_cons, Ne.symm hxy, hf]

theorem findVarPos_cons (b : Binder) (v : Value) (Ω : Env) (x : String) :
    (Env.mk (.binding b v :: Ω.elems)).findVarPos x =
      if b == .named x then some 0 else (Ω.findVarPos x).map (· + 1) := by
  change ((b, v) :: Ω.curFrame.bindings).findIdx? _ = _
  rw [List.findIdx?_cons]
  rfl

theorem findVarPos_update (Ω : Env) (i : Nat) (v : Value) (x : String) :
    (Ω.update i v).findVarPos x = Ω.findVarPos x := by
  cases Ω with
  | mk es =>
      induction es generalizing i with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b w =>
              cases i with
              | zero => rfl
              | succ i =>
                  change (Env.mk (.binding b w :: ((Env.mk es).update i v).elems)).findVarPos x =
                    (Env.mk (.binding b w :: es)).findVarPos x
                  rw [findVarPos_cons, findVarPos_cons, ih]

/-- Expose the actual resolution facts of the named-root retargeting
construction, so its subsequent move can use exactly the written value. -/
theorem widen_named_root_resolved {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {x : String} {τ τ' : BC.Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hlookup : Ω.toBC.lookupVar x = some τ)
    (hsub : BC.Subtype D Δ.toBC Γ ∅ τ τ') (hvalid : τ'.AllValidLifetimes Γ) :
    ∃ (i j : Nat) (old out : Value) (Ω' : Env),
      Ω.toBC.bindings[j]? = some (x, τ) ∧
      Ω.findVarPos x = some i ∧ Ω.lookup i = some old ∧
      Ω.toBC.findVarPos x = some j ∧
      Place Γ Ω ⟨x, []⟩ .mut old ⟨i, []⟩ ∧
      old.toBC = τ ∧ Subtype D Δ (Env.hctx Γ Ω) ∅ Ω.loanSet old out ∧ out.toBC = τ' ∧
      EnvWrite Ω ⟨i, []⟩ out Ω' ∧ Ω'.toBC = Ω.toBC.update j τ' ∧
      Env.SimInvariant D Δ Γ [] Ω' := by
  obtain ⟨i, old, hfind, hget, hlook, htoEq, hi⟩ := named_root_of_toBC_lookup hlookup
  obtain ⟨j, hfindBC, hgetBC⟩ := bc_lookupVar_resolve hlookup
  have hlookBC : Ω.toBC.lookup j = some τ := by simp [BC.Env.lookup, hgetBC]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hread : EnvRead Ω ⟨i, []⟩ old := .base hlook (.base rfl rfl)
  have hwt := hwf.bindingsWf (.named x, old) (List.mem_of_getElem? hget)
  have hhw : Env.HiddenWf Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.hiddenWf
  /- BC types valid in `Γ` and the BC view of a named binding avoid the hidden lifetimes, so the
     BC step holds in `Γ ∪ {hidden(Ω), ∅}`. -/
  have hc₀ : old.toBC.Closed := hwt.toBC_closed
  have hsubH : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ old.toBC τ' :=
    BC.Subtype.hctx_of_not_mem hwf.declsWf
      (fun a ha ht => hhw.not_mem_named (List.mem_of_getElem? hget) a ht ha)
      (fun a ha ht => hhw.not_live a ha (BC.Value.lifetimes_allLive hvalid a ht))
      hwt.toBC hc₀ ((BorrowCheck.BC.Subtype.closed_iff hwf.declsWf (htoEq ▸ hsub)).mp hc₀)
      (htoEq ▸ hsub)
  obtain ⟨out, hs, ht, hal, hwtOut, hml, hmb, hsb, hresk, hac, hff⟩ :=
    BorrowCheck.LLBCA.BC.Subtype.retargetValueResFfk hsubH (Ω := Ω) rfl
      (Value.AllValidLifetimes.hctx_iff.mpr (hwf.allLive_of_envRead hread)) hwt
      (hwf.mutBorrowLinked_hctx_of_envRead hread)
      (hwf.sharedBorrowLinked_hctx_of_envRead hread) hread.loanSet_subset
      (BC.Value.AllValidLifetimes.monoLive (fun _ h => BC.LftLive.hctx h) hvalid)
      hwf.declsWf (hread.hiddenLive_hctx _)
      (hhw.2.2.2 _ _ (List.mem_of_getElem? hget)).anchorsDead
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs hal hwtOut hmb hsb hac
  have hclosed : Ω.ClosedCycles := by
    have hc : Env.ClosedCycles (Env.consAnonList [] Ω) := hinv.closedCycles
    rwa [Env.consAnonList_nil] at hc
  obtain ⟨hhid', hval, hhw'⟩ := RetargetedBindings.hiddenWf_selfref hhw hb
  have hhw' := hhw' (Env.update_namedView hhw hget fun a ha hh =>
    hhw.not_live a hh (BC.Value.lifetimes_allLive hvalid a (ht ▸ ha)))
  obtain ⟨hrest, hder⟩ := Env.update_residualOn hget hff hresk
  have hinv' := hb.simInvariant_of_sim_resOn hwf.declsWf hinv hhid' hval hhw'
    (fun x v' hp => ⟨v', by rwa [Env.outFrames_bindings_update_of_lt Ω _ _ hi] at hp, subset_rfl⟩)
    (Env.curFrame_bindings_length_update Ω i out)
    (Env.OuterRevealedCovered.envWrite_of_lt_hctx (Ω := Ω) (π := ⟨i, []⟩) hinv.outerRevealedCovered
      (.base hlook (.base rfl rfl) rfl) hi (fun a => by
        simp only [hb.hidden_eq]) hb.hctx_eq) (BindingsResKept.update hget hresk) {i} hrest hder
    (.of_curFrame (Env.curFrame_bindings_length_update Ω i out)
      fun j hj => (Finset.mem_singleton.mp hj) ▸ hi)
  have hplace : Place Γ Ω ⟨x, []⟩ .mut old ⟨i, []⟩ :=
    .base hfind hlook (.base rfl rfl)
  have haccess : BC.EnvAccess Γ Ω.toBC ⟨x, []⟩ .mut τ ⟨j, []⟩ :=
    .base hfindBC hlookBC (.base rfl rfl rfl) rfl
  have hwrite : EnvWrite Ω ⟨i, []⟩ out (Ω.update i out) := .base hlook (.base rfl rfl) rfl
  have hwriteBC : BC.EnvWrite Ω.toBC ⟨j, []⟩ τ' (Ω.toBC.update j τ') :=
    .base hlookBC (.base rfl rfl) rfl
  have himage := envWrite_toBC hplace haccess hwrite hwriteBC ht hclosed
    (.nil_of_lookup hlook) (fun _ _ => .nil rfl)
  exact ⟨i, j, old, out, Ω.update i out, hgetBC, hfind, hlook, hfindBC, hplace, htoEq, hs, ht, hwrite,
    himage, hinv'⟩

/-- Widen the actual named root with a fresh-linked value and an exact BC
update, preserving the strict invariant and counted acyclicity. No backwards
subtype premise for arbitrary nested view updates is needed at a root. -/
theorem widen_named_root {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {x : String} {τ τ' : BC.Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hlookup : Ω.toBC.lookupVar x = some τ)
    (hsub : BC.Subtype D Δ.toBC Γ ∅ τ τ') (hvalid : τ'.AllValidLifetimes Γ) :
    ∃ (i j : Nat) (old out : Value) (Ω' : Env),
      Ω.toBC.bindings[j]? = some (x, τ) ∧
      Place Γ Ω ⟨x, []⟩ .mut old ⟨i, []⟩ ∧
      old.toBC = τ ∧ Subtype D Δ (Env.hctx Γ Ω) ∅ Ω.loanSet old out ∧ out.toBC = τ' ∧
      EnvWrite Ω ⟨i, []⟩ out Ω' ∧ Ω'.toBC = Ω.toBC.update j τ' ∧
      Env.SimInvariant D Δ Γ [] Ω' := by
  obtain ⟨i, j, old, out, Ω', hg, _, _, _, hp, ht, hs, ht', hw, he, hi⟩ :=
    widen_named_root_resolved hinv hlookup hsub hvalid
  exact ⟨i, j, old, out, Ω', hg, hp, ht, hs, ht', hw, he, hi⟩

/-- Move this exact named root, retaining it in the held prefix until the
caller's destination write. The runtime and BC positions need not coincide. -/
theorem move_named_root {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {x : String} {i j : Nat} {out : Value} {τ : BC.Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hfind : Ω.findVarPos x = some i) (hlook : Ω.lookup i = some out)
    (hfindBC : Ω.toBC.findVarPos x = some j) (hlookBC : Ω.toBC.lookup j = some τ)
    (hto : out.toBC = τ) (hmv : τ.isMoveable D Δ.toBC) :
    EvalOp D Δ Γ Ω (.move ⟨x, []⟩) out (Ω.update i (.bot none τ)) ∧
    Env.SimInvariant D Δ Γ [out] (Ω.update i (.bot none τ)) ∧
    (Ω.update i (.bot none τ)).toBC = Ω.toBC.update j (.bot τ) ∧
    Env.HeldPinned Γ [out] (Ω.update i (.bot none τ)) ∧
    Env.HeldPinned2 Γ [out] (Ω.update i (.bot none τ)) := by
  have hw : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hclosed : Ω.ClosedCycles := by
    have hc : Env.ClosedCycles (Env.consAnonList [] Ω) := hinv.closedCycles
    rwa [Env.consAnonList_nil] at hc
  have hpl : Place Γ Ω ⟨x, []⟩ .mut out ⟨i, []⟩ :=
    .base hfind hlook (.base rfl rfl)
  have hr : EnvRead Ω ⟨i, []⟩ out := .base hlook (.base rfl rfl)
  have hanc : out.AnchorsHidden := by
    obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook
    have hh : Env.HiddenWf Γ Ω := by simpa only [Env.consAnonList_nil] using hinv.hiddenWf
    exact hh.2.2.2 b out hmem
  have hmoveable := toBC_moveable hw hw.tyVarsWf.move hclosed
    (place_outsideCycleContent hclosed hpl) hr
    (place_wellFormed_hctx hw.bindingsWf hclosed hpl hw.declsWf)
    (Value.AllValidLifetimes.hctx_iff.mpr (hw.allLive_of_envRead hr)) hanc
    hto hmv
    (fun η hη => (Env.hctx_live_mem_iff _ _ η).2 (Or.inr (hr.hidden_subset η hη)))
  have hwr : EnvWrite Ω ⟨i, []⟩ (.bot none τ) (Ω.update i (.bot none τ)) :=
    .base hlook (.base rfl rfl) rfl
  have hu : Ω.UnfoldedPath ⟨i, []⟩ := fun _ _ => .nil rfl
  have hmut : Ω.MutablePath ⟨i, []⟩ out := by
    intro root hl
    have he := Option.some.inj (hl.symm.trans hlook)
    subst root
    exact .base rfl rfl
  have hacc : BC.EnvAccess Γ Ω.toBC ⟨x, []⟩ .mut τ ⟨j, []⟩ :=
    .base hfindBC hlookBC (.base rfl rfl rfl) rfl
  have hwrBC : BC.EnvWrite Ω.toBC ⟨j, []⟩ (.bot τ) (Ω.toBC.update j (.bot τ)) :=
    .base hlookBC (.base rfl rfl) rfl
  have hcompat : CompatType D out τ := by
    simp only [CompatType, hto]
    exact .refl rfl
  have hwτ : τ.WellFormed D Δ.toBC := by
    rw [← hto]
    exact ((place_wellFormed_hctx hw.bindingsWf hclosed hpl hw.declsWf).weak hw.declsWf).toBCWF
  have hvis := Env.visiblePath_of_mutable (π := ⟨i, []⟩) hfind hmut hu (by simp)
  have hsel := Env.selfrefFields_move hr hwr hvis
    ⟨hinv.hiddenPinned, hinv.pinnedLinks, hinv.frozenKillSteps⟩
  have hheld : Env.HeldPinned Γ [out] (Ω.update i (.bot none τ)) :=
    Env.heldPinned_moveOut hr hwr hvis rfl hinv.hiddenPinned
  have hheld2 : Env.HeldPinned2 Γ [out] (Ω.update i (.bot none τ)) := by
    intro u hu
    simp only [List.mem_singleton] at hu
    subst hu
    have hh : ∀ a, a ∈ (Env.consAnon u (Ω.update i (.bot none τ))).hidden ↔ a ∈ Ω.hidden :=
      fun a => Env.mem_hidden_move hlook (.base rfl rfl) (.base rfl rfl)
        (by simp only [Value.hidden]) a
    exact Env.pinned2In_moveOut
      (by simpa only [Env.consAnonList_nil] using hinv.hiddenPinned2.real) hr hvis
      (fun _ _ hb => UnfoldedClean.of_wellFormed hw.declsWf
        (hw.bindingsWf _ (List.mem_of_getElem? hb))) hh
      (Env.anchors_movePlace hr hwr rfl)
  refine ⟨.move rfl hpl hmoveable hcompat hwr, ?_, ?_, hheld, hheld2⟩
  · have hhw : Env.HiddenWf Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.hiddenWf
    have hvf₀ : Env.VarPayloadsFrozen Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.varFrozen
    have hvf : Env.VarPayloadsFrozen Γ (Env.consAnonList [out] (Ω.update i (.bot none τ))) :=
      (hvf₀.update hlook (by simp [Call.varPayloads])).consAnon (hvf₀.read hr)
    refine Env.SimInvariant.PreFlip.toSimV (hvf := hvf) ?_
    refine ⟨⟨wf_move_relocate hw hto (.refl rfl) hwτ hwr hu hmut (by simp),
      by
        rw [show Env.consAnonList [out] (Ω.update i (Value.bot none τ)) =
          Env.consAnon out (Ω.update i (Value.bot none τ)) from rfl,
          id (Env.hctx_movePlace Γ hr hwr rfl)]
        exact Env.AnonDroppable.write_place hinv.core.anonDroppable hpl hclosed hwr,
      (Env.OuterFramesFrozen.movePlace (Ω := Ω) hinv.core.outerFrozen.stored hpl hclosed
        hwr).toOuterFrozen (Env.hctx_frozen_le_of_eq (Env.hctx_movePlace Γ hr hwr rfl))⟩,
      ?_,
      Env.BorrowDepAcyclic.move_relocate hinv.borrowDepAcyclic hmut hwr,
      by simpa only [Env.consAnonList] using
        hhw.writePlace_selfref hr (hpl.cycleFreePath hclosed) (by simp) hwr
          (by simp only [Value.hidden, List.nil_append, List.Perm.refl])
          (fun h => ⟨trivial, h⟩) (by simp [Value.toBC, BC.Value.lifetimes]),
      hsel.1, hsel.2.1, hsel.2.2,
      (show Env.OuterRevealedCovered D Δ Γ Ω by
          simpa only [Env.consAnonList_nil] using hinv.outerRevealedCovered).of_outFrames_hctx
        (Ω' := Env.consAnonList [out] (Ω.update i (Value.bot none τ)))
        (fun q hq => by
          rw [Env.outFrames_consAnonList] at hq
          rwa [Env.outFrames_bindings_update_of_lt _ _ _
            (Env.lt_curFrame_length_of_findVarPos hfind)] at hq)
        (Env.mem_hidden_movePlace hr hwr rfl rfl)
        (id (Env.hctx_movePlace Γ hr hwr rfl)),
      Env.AnchorsContained.moveOut (show Env.AnchorsContained Γ Ω from hinv.anchorsContained)
        hr hwr trivial (fun _ => trivial) (Env.mem_hidden_movePlace hr hwr rfl rfl),
      (show Env.HiddenPinned2W Γ Ω by simpa only [Env.consAnonList_nil] using
        hinv.hiddenPinned2).of_named
        (fun x root hm => by
          simp only [Env.consAnonList, Env.bindings_consAnon, List.mem_cons, Prod.mk.injEq,
            reduceCtorEq, false_and, false_or] at hm
          exact Env.named_of_update (fun _ _ _ _ _ _ _ => Value.not_read_mutBorrow_bot) hm)
        (fun a ha => (Env.mem_hidden_movePlace hr hwr rfl rfl a).mp ha)
        (fun a ha => (Env.mem_hidden_movePlace hr hwr rfl rfl a).mpr ha)
        (fun p hp => (Env.anchors_movePlace hr hwr rfl p).mpr hp) subset_rfl,
      (show Env.AnchorsAcyclicW Ω by simpa only [Env.consAnonList_nil] using
        hinv.anchorsAcyclic).of_anchors fun p hp => (Env.anchors_movePlace hr hwr rfl p).mp hp,
      Env.FrozenKillSteps2W.ofReal (by
        simpa only [Env.consAnonList, List.length_singleton, Nat.zero_add] using
          (show Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω by
            simpa only [Env.consAnonList_nil, List.length_nil] using hinv.fks2).move hr hwr hvis
            (by simpa only [Env.consAnonList_nil] using hinv.hiddenPinned))⟩
    exact Env.ClosedCycles.movePlace hclosed hpl hwr
      (Value.ClosedCycles.bot (by simp))
  · exact envWrite_toBC hpl hacc hwr hwrBC (by simp only [Value.toBC]) hclosed hmut hu

theorem widen_move_named_root {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {x : String} {τ τ' : BC.Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hlookup : Ω.toBC.lookupVar x = some τ)
    (hsub : BC.Subtype D Δ.toBC Γ ∅ τ τ')
    (hvalid : τ'.AllValidLifetimes Γ) (hmv : τ'.isMoveable D Δ.toBC) :
    ∃ (i j : Nat) (old out : Value) (Ω_w Ω_r : Env),
      Ω.toBC.bindings[j]? = some (x, τ) ∧
      Place Γ Ω ⟨x, []⟩ .mut old ⟨i, []⟩ ∧
      Subtype D Δ (Env.hctx Γ Ω) ∅ Ω.loanSet old out ∧ out.toBC = τ' ∧
      EnvWrite Ω ⟨i, []⟩ out Ω_w ∧
      EvalOp D Δ Γ Ω_w (.move ⟨x, []⟩) out Ω_r ∧
      Env.SimInvariant D Δ Γ [out] Ω_r ∧
      Ω_r.toBC = Ω.toBC.update j (.bot τ') := by
  obtain ⟨i, j, old, out, Ω_w, hgetBC, hfind, hlook, hfindBC, hplace,
    hto, hs, ht, hwrite, himage, hinv_w⟩ :=
    widen_named_root_resolved hinv hlookup hsub hvalid
  have he : Ω_w = Ω.update i out :=
    EnvWrite.det hwrite (.base hlook (.base rfl rfl) rfl)
  subst Ω_w
  have hf := (findVarPos_update Ω i out x).trans hfind
  have hl := Env.lookup_update_self (t' := out) hlook
  have hlookup' : (Ω.update i out).toBC.lookupVar x = some τ' := by
    rw [lookupVar_toBC, Env.lookupVar, hf, Option.bind_some, hl, Option.map_some, ht]
  obtain ⟨k, hfBC, hgBC⟩ := bc_lookupVar_resolve hlookup'
  have hlBC : (Ω.update i out).toBC.lookup k = some τ' := by
    simp [BC.Env.lookup, hgBC]
  obtain ⟨hm, hi, _⟩ := move_named_root hinv_w hf hl hfBC hlBC ht hmv
  rw [Env.update_override] at hm hi
  have hlookBC : Ω.toBC.lookup j = some τ := by simp [BC.Env.lookup, hgetBC]
  have hacc : BC.EnvAccess Γ Ω.toBC ⟨x, []⟩ .mut τ ⟨j, []⟩ :=
    .base hfindBC hlookBC (.base rfl rfl rfl) rfl
  have hfinal : EnvWrite Ω ⟨i, []⟩ (.bot none τ') (Ω.update i (.bot none τ')) :=
    .base hlook (.base rfl rfl) rfl
  have hfinalBC : BC.EnvWrite Ω.toBC ⟨j, []⟩ (.bot τ') (Ω.toBC.update j (.bot τ')) :=
    .base hlookBC (.base rfl rfl) rfl
  have hfinalImage := envWrite_toBC hplace hacc hfinal hfinalBC (by simp only [Value.toBC])
    hinv.closedCycles (.nil_of_lookup hlook) (fun _ _ => .nil rfl)
  exact ⟨i, j, old, out, Ω.update i out, Ω.update i (.bot none τ'),
    hgetBC, hplace, hs, ht, hwrite, hm, hi, hfinalImage⟩

end BorrowCheck.LLBCA.Call

end
