module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.Cleanup
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Statements.BodyEvaluation
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedReloc
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.Operand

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
theorem widen_named_root_resolved {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {x : String} {τ τ' : BC.Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hlookup : Ω.toBC.lookupVar x = some τ)
    (hsub : BC.Subtype D Δ.toBC Γ ∅ τ τ') (hvalid : τ'.AllValidLifetimes Γ)
    (hnh : ∀ y ∈ τ'.lifetimes, y ∉ Γ.hidden) :
    ∃ (i j : Nat) (old out : Value) (Ω' : Env),
      Ω.toBC.bindings[j]? = some (x, τ) ∧
      Ω.findVarPos x = some i ∧ Ω.lookup i = some old ∧
      Ω.toBC.findVarPos x = some j ∧
      Place Γ Ω ⟨x, []⟩ .mut old ⟨i, []⟩ ∧
      old.toBC = τ ∧ Subtype D Δ (.ext Γ) ∅ Ω.loanSet old out ∧ out.toBC = τ' ∧
      EnvWrite Ω ⟨i, []⟩ out Ω' ∧ Ω'.toBC = Ω.toBC.update j τ' ∧
      Env.SimInvariant D Δ Γ [] Ω' := by
  obtain ⟨i, old, hfind, hget, hlook, htoEq, hi⟩ := named_root_of_toBC_lookup hlookup
  obtain ⟨j, hfindBC, hgetBC⟩ := bc_lookupVar_resolve hlookup
  have hlookBC : Ω.toBC.lookup j = some τ := by simp [BC.Env.lookup, hgetBC]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hread : EnvRead Ω ⟨i, []⟩ old := .base hlook (.base rfl rfl)
  have hwt := hwf.bindingsWf (.named x, old) (List.mem_of_getElem? hget)
  have hfacts := hinv.named_hidden (List.mem_of_getElem? hget) hread
  obtain ⟨out, hs, ht, hal, hwtOut, hml, hmb, hsb, hkeep, hret⟩ :=
    BorrowCheck.LLBCA.BC.Subtype.retargetValue hsub hwf htoEq
      (hwf.allLive_of_envRead hread) hwt (hwf.mutBorrowLinked_of_envRead hread)
      (hwf.sharedBorrowLinked_of_envRead hread) hread.loanSet_subset hvalid hwf.declsWf
      (disjoint_hiddenAdt_of_not_hidden (htoEq ▸ hfacts.1) hfacts.2.1)
      (disjoint_hiddenAdt_of_not_hidden hnh hfacts.2.1) hfacts.2.2.1 hfacts.2.2.2
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs hal hwtOut hmb hsb hkeep
  have hclosed : Ω.ClosedCycles := by
    have hc : Env.ClosedCycles (Env.consAnonList [] Ω) := hinv.closedCycles
    rwa [Env.consAnonList_nil] at hc
  have hwfH : HiddenWf D Γ Ω := by simpa only [Env.consAnonList_nil] using hinv.hiddenWf
  have hinv' := hb.simInvariant_of_permissive_hidden hwf.declsWf hwf.mono_allowDead
    hinv.core.anonDroppable hclosed hinv.borrowDepAcyclic
    (hinv.core.outerFrozen.update_of_lt hi)
    (by simpa only [Env.consAnonList_nil] using hinv.shcClosed)
    (by simpa only [Env.consAnonList_nil] using hinv.hiddenConstraintsValid)
    hwfH.hiddenListsDistinct
    (BindingsHiddenKept.update hwfH hget (hs.hiddenOf_hidden_of_retained hret hfacts.2.2.2)
      (fun _ _ => by
        rw [ht]
        exact Finset.eq_empty_iff_forall_notMem.mpr fun z hz =>
          hnh z (Finset.mem_inter.mp hz).1 (Finset.mem_inter.mp hz).2))
  have hplace : Place Γ Ω ⟨x, []⟩ .mut old ⟨i, []⟩ :=
    .base hfind hlook (.base rfl rfl)
  have haccess : BC.EnvAccess Γ Ω.toBC ⟨x, []⟩ .mut τ ⟨j, []⟩ :=
    .base hfindBC hlookBC (.base rfl rfl rfl) rfl
  have hwrite : EnvWrite Ω ⟨i, []⟩ out (Ω.update i out) := .base hlook (.base rfl rfl) rfl
  have hwriteBC : BC.EnvWrite Ω.toBC ⟨j, []⟩ τ' (Ω.toBC.update j τ') :=
    .base hlookBC (.base rfl rfl) rfl
  have himage := envWrite_toBC hplace haccess hwrite hwriteBC ht hclosed
    (.nil_of_lookup hlook) (fun _ _ => .nil rfl) (fun _ _ => .nil rfl rfl)
  exact ⟨i, j, old, out, Ω.update i out, hgetBC, hfind, hlook, hfindBC, hplace, htoEq, hs, ht, hwrite,
    himage, hinv'⟩

/-- Widen the actual named root with a fresh-linked value and an exact BC
update, preserving the strict invariant and counted acyclicity. No backwards
subtype premise for arbitrary nested view updates is needed at a root. -/
theorem widen_named_root {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {x : String} {τ τ' : BC.Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hlookup : Ω.toBC.lookupVar x = some τ)
    (hsub : BC.Subtype D Δ.toBC Γ ∅ τ τ') (hvalid : τ'.AllValidLifetimes Γ)
    (hnh : ∀ y ∈ τ'.lifetimes, y ∉ Γ.hidden) :
    ∃ (i j : Nat) (old out : Value) (Ω' : Env),
      Ω.toBC.bindings[j]? = some (x, τ) ∧
      Place Γ Ω ⟨x, []⟩ .mut old ⟨i, []⟩ ∧
      old.toBC = τ ∧ Subtype D Δ (.ext Γ) ∅ Ω.loanSet old out ∧ out.toBC = τ' ∧
      EnvWrite Ω ⟨i, []⟩ out Ω' ∧ Ω'.toBC = Ω.toBC.update j τ' ∧
      Env.SimInvariant D Δ Γ [] Ω' := by
  obtain ⟨i, j, old, out, Ω', hg, _, _, _, hp, ht, hs, ht', hw, he, hi⟩ :=
    widen_named_root_resolved hinv hlookup hsub hvalid hnh
  exact ⟨i, j, old, out, Ω', hg, hp, ht, hs, ht', hw, he, hi⟩

/-- Move this exact named root, retaining it in the held prefix until the
caller's destination write. The runtime and BC positions need not coincide. -/
theorem move_named_root {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {x : String} {i j : Nat} {out : Value} {τ : BC.Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hfind : Ω.findVarPos x = some i) (hlook : Ω.lookup i = some out)
    (hfindBC : Ω.toBC.findVarPos x = some j) (hlookBC : Ω.toBC.lookup j = some τ)
    (hto : out.toBC = τ) (hmv : τ.isMoveable D Δ.toBC) :
    EvalOp D Δ Γ Ω (.move ⟨x, []⟩) out.unghost (Ω.update i (.bot none τ)) ∧
    Env.SimInvariant D Δ Γ [out] (Ω.update i (.bot none τ)) ∧
    (Ω.update i (.bot none τ)).toBC = Ω.toBC.update j (.bot τ) := by
  have hw : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hclosed : Ω.ClosedCycles := by
    have hc : Env.ClosedCycles (Env.consAnonList [] Ω) := hinv.closedCycles
    rwa [Env.consAnonList_nil] at hc
  have hpl : Place Γ Ω ⟨x, []⟩ .mut out ⟨i, []⟩ :=
    .base hfind hlook (.base rfl rfl)
  have hr : EnvRead Ω ⟨i, []⟩ out := .base hlook (.base rfl rfl)
  have hmoveable := toBC_moveable hw hw.tyVarsWf.move hclosed
    (place_outsideCycleContent hclosed hpl) hr
    (place_wellFormed hw.bindingsWf hclosed hpl hw.declsWf) (hw.allLive_of_envRead hr) hto hmv
    ((show HiddenWf D Γ Ω by simpa only [Env.consAnonList_nil] using hinv.hiddenWf).hiddenOf_hidden hr)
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
  have hD := hw.declsWf
  have hcompat : CompatType D out τ := by
    simp only [CompatType, hto]
    exact .refl rfl
  have hwτ : τ.WellFormed D Δ.toBC := by
    rw [← hto]
    exact ((place_wellFormed hw.bindingsWf hclosed hpl hw.declsWf).weak hw.declsWf).toBCWF
  have hfwd : ∀ {π : Path} {w : Value}, EnvRead Ω π w →
      EnvRead (Env.consAnon out (Ω.update i (.bot none τ)))
        (if π.pos = i then (⟨0, π.projs⟩ : Path) else ⟨π.pos + 1, π.projs⟩) w := by
    intro π w hr
    obtain ⟨pos, P⟩ := π
    cases hr with
    | base hl hrd =>
        by_cases h : pos = i
        · subst h
          rw [if_pos rfl]
          rw [hlook] at hl
          cases hl
          exact consAnon_envRead_zero.mpr hrd
        · rw [if_neg h]
          exact consAnon_envRead_succ.mpr
            (.base (by rw [Env.lookup_update_ne (Ne.symm h)]; exact hl) hrd)
  refine ⟨.move rfl hpl hmoveable hcompat hwr rfl, ?_, ?_⟩
  · refine ⟨⟨wf_move_relocate hw hto (.refl rfl) hwτ hwr hu hmut (by simp),
      Env.AnonDroppable.write_place hinv.core.anonDroppable hpl hclosed hwr,
      Env.OuterFramesFrozen.write_place hinv.core.outerFrozen hpl hclosed hwr⟩, ?_,
      Env.BorrowDepAcyclic.move_relocate hinv.borrowDepAcyclic hmut hwr, ?_, ?_, ?_, ?_⟩
    · exact Env.ClosedCycles.movePlace hclosed hpl hwr
        (Value.ClosedCycles.bot (by simp))
    · have hh : HiddenWf D Γ Ω := by simpa only [Env.consAnonList_nil] using hinv.hiddenWf
      simpa [Env.consAnonList] using HiddenWf.moveOut hr (.base rfl rfl) hwr hh
    · intro c hc
      obtain ⟨v_l, w, hadt, hroot, hlog⟩ := hinv.hiddenConstraintsValid c hc
      refine ⟨v_l, w, hadt, ?_, hlog.of_jumpsIn ⟨fun hb => ⟨_, hfwd hb⟩, fun hb => ⟨_, hfwd hb⟩⟩⟩
      cases hroot with
      | sharedLoan hr hle => exact .sharedLoan (hfwd hr) hle
      | bot hr => exact .bot (hfwd hr)
      | anon hm =>
          rw [Env.consAnonList_nil] at hm
          refine .anon ?_
          show _ ∈ (Env.consAnon out _).bindings
          rw [Env.bindings_consAnon]
          rcases Env.mem_bindings_update_of_mem (v := .bot none τ) hlook hm with hm' | ⟨rfl, -⟩
          · exact List.mem_cons_of_mem _ hm'
          · exact List.mem_cons_self ..
    · have hcsc : CyclicSetsCovered Γ Ω := by
        simpa only [Env.consAnonList_nil] using hinv.cyclicSetsCovered
      have hcsc' : CyclicSetsCovered Γ (Env.consAnon out (Ω.update i (.bot none τ))) := by
        refine hcsc.relocate
          (fun π => if π.pos = i then (⟨0, π.projs⟩ : Path) else ⟨π.pos + 1, π.projs⟩)
          ?_ ?_ ?_
        · intro π Q
          by_cases h : π.pos = i
          · rw [if_pos (show (π ++ Q).pos = i from h), if_pos h]
            rfl
          · rw [if_neg (show ¬ (π ++ Q).pos = i from h), if_neg h]
            rfl
        · exact fun hr => hfwd hr
        · intro π w hw hr
          obtain ⟨pos, P⟩ := π
          cases pos with
          | zero =>
              exact ⟨⟨i, P⟩, .base hlook (consAnon_envRead_zero.mp hr), by rw [if_pos rfl]⟩
          | succ k =>
              have hr' := consAnon_envRead_succ.mp hr
              by_cases hk : k = i
              · subst hk
                cases hr' with
                | base hl hrd =>
                    rw [Env.lookup_update_self hlook] at hl
                    cases hl
                    cases hrd with
                    | base _ he =>
                        subst he
                        exact hw.elim
                    | var he0 _ _ => simp at he0
                    | derefBox he0 _ _ => simp at he0
                    | derefMutBorrow he0 _ _ => simp at he0
                    | cyclicMutBorrow he0 _ _ => simp at he0
                    | virtualMutLoan he0 _ _ => simp at he0
                    | fakeMutLoan he0 _ _ => simp at he0
                    | bot he0 _ _ => simp at he0
                    | shrLoan he0 _ _ => simp at he0
                    | fieldTuple he0 _ _ _ => simp at he0
                    | fieldAdt he0 _ _ _ => simp at he0
                    | resLoan he0 | activatedResLoan he0 | activatedResBorrow he0
                    | cyclicResLoan he0 | ghost he0 => cases he0
                    | ifThenElse he0 => cases he0
              · refine ⟨⟨k, P⟩, ?_, by rw [if_neg hk]⟩
                cases hr' with
                | base hl hrd =>
                    exact .base (by rw [Env.lookup_update_ne (Ne.symm hk)] at hl; exact hl) hrd
      simpa [Env.consAnonList] using hcsc'
    · have hshc : ShcClosed Γ Ω := by
        simpa only [Env.consAnonList_nil] using hinv.shcClosed
      have hback : ∀ {π : Path} {w : Value},
          EnvRead (Env.consAnon out (Ω.update i (.bot none τ))) π w → w ≠ .bot none τ →
            ∃ π', EnvRead Ω π' w := by
        intro π w hr hne
        obtain ⟨pos, P⟩ := π
        cases pos with
        | zero => exact ⟨⟨i, P⟩, .base hlook (consAnon_envRead_zero.mp hr)⟩
        | succ k =>
            have hr' := consAnon_envRead_succ.mp hr
            by_cases hk : k = i
            · subst hk
              cases hr' with
              | base hl hrd =>
                  rw [Env.lookup_update_self hlook] at hl
                  cases hl
                  exact absurd (Read.leaf_eq (fun _ => rfl) hrd) hne
            · cases hr' with
              | base hl hrd =>
                  exact ⟨⟨k, P⟩,
                    .base (by rw [Env.lookup_update_ne (Ne.symm hk)] at hl; exact hl) hrd⟩
      simpa [Env.consAnonList] using hshc.of_shared_read_imp
        (fun hr => hback hr (fun he => by cases he))
        (fun hr => hback hr (fun he => by cases he))
  · exact envWrite_toBC hpl hacc hwr hwrBC (by simp only [Value.toBC]) hclosed hmut hu
      (fun _ _ => .nil rfl rfl)

theorem widen_move_named_root {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {x : String} {τ τ' : BC.Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hlookup : Ω.toBC.lookupVar x = some τ)
    (hsub : BC.Subtype D Δ.toBC Γ ∅ τ τ')
    (hvalid : τ'.AllValidLifetimes Γ) (hnh : ∀ y ∈ τ'.lifetimes, y ∉ Γ.hidden)
    (hmv : τ'.isMoveable D Δ.toBC) :
    ∃ (i j : Nat) (old out : Value) (Ω_w Ω_r : Env),
      Ω.toBC.bindings[j]? = some (x, τ) ∧
      Place Γ Ω ⟨x, []⟩ .mut old ⟨i, []⟩ ∧
      Subtype D Δ (.ext Γ) ∅ Ω.loanSet old out ∧ out.toBC = τ' ∧
      EnvWrite Ω ⟨i, []⟩ out Ω_w ∧
      EvalOp D Δ Γ Ω_w (.move ⟨x, []⟩) out.unghost Ω_r ∧
      Env.SimInvariant D Δ Γ [out.unghost] Ω_r ∧
      Ω_r.toBC = Ω.toBC.update j (.bot τ') := by
  obtain ⟨i, j, old, out, Ω_w, hgetBC, hfind, hlook, hfindBC, hplace,
    hto, hs, ht, hwrite, himage, hinv_w⟩ :=
    widen_named_root_resolved hinv hlookup hsub hvalid hnh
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
    hinv.closedCycles (.nil_of_lookup hlook) (fun _ _ => .nil rfl) (fun _ _ => .nil rfl rfl)
  exact ⟨i, j, old, out, Ω.update i out, Ω.update i (.bot none τ'),
    hgetBC, hplace, hs, ht, hwrite, hm, hi.unghost_head, hfinalImage⟩

end BorrowCheck.LLBCA.Call

end
