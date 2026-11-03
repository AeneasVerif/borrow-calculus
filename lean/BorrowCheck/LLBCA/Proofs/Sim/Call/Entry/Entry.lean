module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.EntryRoots
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.Frame
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EntryFacts
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Context.BodyContext

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem input_values (inputs : List (String × BC.Value)) (values : Nat → Value) :
    inputs.zipIdx.map (fun q => values q.2) = (List.range inputs.length).map values := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp

theorem callee_entry_values (f_d : BC.FunDecl) (σ : BC.Subst)
    (values : Nat → Value) (Ω : Env) :
    ((FunDecl.envCall f_d σ values).pushCallFrame Ω).bindings.map Prod.snd =
      (f_d.locals.map (fun p => Value.bot none (p.2.subst σ))).reverse ++
      (((List.range f_d.inputs.length).map values).reverse ++
        Value.bot none (f_d.output.subst σ) :: Ω.bindings.map Prod.snd) := by
  simp [FunDecl.envCall, Env.pushCallFrame, Env.bindings, List.filterMap_map,
    List.map_reverse, List.map_map, Function.comp_def, input_values]

private theorem entry_forall {P : Value → Prop} {locals args rest : List Value} {out : Value}
    (hs : ∀ v ∈ args ++ rest, P v) (hl : ∀ v ∈ locals, P v) (ho : P out) :
    ∀ v ∈ locals ++ (args ++ out :: rest), P v := by
  intro v hv
  simp only [List.mem_append, List.mem_cons] at hv
  rcases hv with hlv | hav | rfl | hrv
  · exact hl v hlv
  · exact hs v (List.mem_append_left _ hav)
  · exact ho
  · exact hs v (List.mem_append_right _ hrv)

private theorem entry_lookup_cases {source target : Env} {locals args rest : List Value}
    {out : Value} (hsource : source.bindings.map Prod.snd = args ++ rest)
    (htarget : target.bindings.map Prod.snd = locals ++ (args ++ out :: rest))
    {i : Nat} {v : Value} (hv : target.lookup i = some v) :
    v ∈ locals ∨ v = out ∨
      ∃ j, source.lookup j = some v ∧ entryRoot locals.length args.length j = i := by
  have hl : ∀ (Ω : Env) (k : Nat), Ω.lookup k = (Ω.bindings.map Prod.snd)[k]? := by
    intro Ω k
    simp [Env.lookup]
  rw [hl, htarget] at hv
  by_cases h1 : i < locals.length
  · rw [List.getElem?_append_left h1] at hv
    exact Or.inl (List.mem_of_getElem? hv)
  · rw [List.getElem?_append_right (by omega)] at hv
    by_cases h2 : i - locals.length < args.length
    · rw [List.getElem?_append_left h2] at hv
      refine Or.inr (Or.inr ⟨i - locals.length, ?_, ?_⟩)
      · rw [hl, hsource, List.getElem?_append_left h2]
        exact hv
      · simp only [entryRoot, if_pos h2]
        omega
    · rw [List.getElem?_append_right (by omega)] at hv
      by_cases h3 : i - locals.length - args.length = 0
      · rw [h3] at hv
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
        exact Or.inr (Or.inl hv.symm)
      · obtain ⟨k, hk⟩ : ∃ k, i - locals.length - args.length = k + 1 :=
          ⟨_, (Nat.succ_pred_eq_of_ne_zero h3).symm⟩
        rw [hk, List.getElem?_cons_succ] at hv
        refine Or.inr (Or.inr ⟨args.length + k, ?_, ?_⟩)
        · rw [hl, hsource, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
          exact hv
        · simp only [entryRoot, if_neg (by omega : ¬ args.length + k < args.length)]
          omega

private theorem entryRoot_injective {L A j j' : Nat} (h : entryRoot L A j = entryRoot L A j') :
    j = j' := by
  unfold entryRoot at h
  split at h
  · split at h
    · omega
    · omega
  · split at h
    · omega
    · omega

private theorem bot_hiddenLists (τ : BC.Value) : (Value.bot none τ).hiddenLists = ∅ :=
  Value.hiddenLists_leaf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr ⟨τ, rfl⟩)))))))))

private theorem bot_listsWf (τ : BC.Value) : (Value.bot none τ).ListsWf := by
  have hnone : ∀ e, (Value.bot none τ).childAt e = none := by
    intro e
    cases e with
    | field j => simp [Value.childAt]
    | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt]
  refine Value.ListsWf.of_node (by simp [Value.ownList]) (fun e c h => ?_)
    (fun e _ c _ _ h => ?_)
  · rw [hnone e] at h
    cases h
  · rw [hnone e] at h
    cases h

/-- The lists of the callee environment are lists of the caller's environment with its
    held arguments. -/
theorem callee_entry_hiddenLists_subset (f_d : BC.FunDecl) (σ : BC.Subst)
    (values : Nat → Value) (Ω : Env) :
    ((FunDecl.envCall f_d σ values).pushCallFrame Ω).hiddenLists ⊆
      (Env.consAnonList ((List.range f_d.inputs.length).map values).reverse Ω).hiddenLists := by
  let args := ((List.range f_d.inputs.length).map values).reverse
  let source := Env.consAnonList args Ω
  let target := (FunDecl.envCall f_d σ values).pushCallFrame Ω
  have hsrc : ∀ {p : BC.Binder × Value}, p ∈ Ω.bindings → p ∈ source.bindings := by
    intro p hp
    rw [Env.bindings_consAnonList]
    exact List.mem_append_right _ hp
  intro z hz
  obtain ⟨p, hp, hzp⟩ := Env.mem_hiddenLists.mp hz
  have hpv : p.2 ∈ target.bindings.map Prod.snd := List.mem_map.mpr ⟨p, hp, rfl⟩
  rw [callee_entry_values f_d σ values Ω] at hpv
  rcases List.mem_append.mp hpv with hloc | hrest
  · obtain ⟨q, -, hq⟩ := List.mem_map.mp (List.mem_reverse.mp hloc)
    rw [← hq, bot_hiddenLists] at hzp
    exact absurd hzp (Finset.notMem_empty z)
  · rcases List.mem_append.mp hrest with harg | hrest
    · have hsource : source.bindings.map Prod.snd = args ++ Ω.bindings.map Prod.snd := by
        simp [source, Env.bindings_consAnonList, List.map_map]
      have hm : p.2 ∈ source.bindings.map Prod.snd := by
        rw [hsource]
        exact List.mem_append_left _ harg
      obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hm
      exact Env.mem_hiddenLists.mpr ⟨q, hq, hqe ▸ hzp⟩
    · rcases List.mem_cons.mp hrest with hout' | hΩ
      · rw [hout', bot_hiddenLists] at hzp
        exact absurd hzp (Finset.notMem_empty z)
      · obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hΩ
        exact Env.mem_hiddenLists.mpr ⟨q, hsrc hq, hqe ▸ hzp⟩

/-- The framing rule after a call entry: the outer frames of the callee are the caller's
    environment, checked in `freeze(Γ)`. `hdet` is the
    detachment fact of Reorg-DetachDeadBorrow: a borrow which BC sees as dead, on the
    `inits_frozen` spine of a named binding, has an initial lifetime which is visible or
    listed by no value of the caller (held arguments included). -/
theorem callee_entry_outerFramesView {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {values : Nat → Value} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ
      ((List.range f_d.inputs.length).map values).reverse Ω)
    (hdet : ∀ (x : String) (v : Value), (.named x, v) ∈ Ω.bindings →
      ∀ (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Value) (v_c : Value),
        Value.InitsPath v P (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) → α₀ ∈ Γ.hidden →
          α₀ ∉ (Env.consAnonList ((List.range f_d.inputs.length).map values).reverse
            Ω).hiddenLists) :
    Env.OuterFramesViewFrozen Γ.freeze ((FunDecl.envCall f_d σ values).pushCallFrame Ω) := by
  let args := ((List.range f_d.inputs.length).map values).reverse
  let source := Env.consAnonList args Ω
  let target := (FunDecl.envCall f_d σ values).pushCallFrame Ω
  have hw : Γ.HiddenCtxWf := hinv.hiddenCtxWf
  have hsourceWF : Env.WellFormedAndLive D Δ Γ.freeze source :=
    hinv.core.wellFormedAndLive.freeze hinv.core.hiddenWf
  have hout : target.outFrames = Ω :=
    Env.outFrames_pushCallFrame _ Ω (FunDecl.envCall_noFrame f_d σ values)
  have hsrc : ∀ {p : BC.Binder × Value}, p ∈ Ω.bindings → p ∈ source.bindings := by
    intro p hp
    rw [Env.bindings_consAnonList]
    exact List.mem_append_right _ hp
  have hlists : target.hiddenLists ⊆ source.hiddenLists :=
    callee_entry_hiddenLists_subset f_d σ values Ω
  have hF : ∀ x ∈ Γ.freeze.live, x ∉ Γ.freeze.hidden → x ∈ Γ.freeze.frozen := by
    intro x hx hh
    exact Finset.mem_union_left _ (hw.toBC_live_iff.mpr ⟨hx, hh⟩)
  refine Env.OuterFramesViewFrozen.of_entry (D := D) (Δ := Δ) (Α := ∅) hw.freeze hF ?_ ?_ ?_ ?_
  · intro p hp
    rw [hout] at hp
    exact hsourceWF.bindingsWf p (hsrc hp)
  · intro p hp
    rw [hout] at hp
    exact hsourceWF.allLive p (hsrc hp)
  · intro x v hm
    rw [hout] at hm
    exact hinv.core.hiddenWf.2.2 x v (hsrc hm)
  · intro x v hm P ℓ α₀ τ_p_0 τ_p v_c hp hα hl
    rw [hout] at hm
    exact hdet x v hm P ℓ α₀ τ_p_0 τ_p v_c hp hα (hlists hl)

/-- The third conjunct of the framing rule after a call entry, checked in `freeze(Γ)`: the
    outer frames of the callee are the caller's environment. `hkept` is the explicit premise
    of the call simulation (`doc/Proofs/llbca.typ`, after Reorg-DetachDeadBorrow): every
    named binding of the caller satisfies `inits_kept(freeze(Γ), hidden(Γ) ∖ lists(Ω), v)`,
    `Ω` with
    the held arguments (for the outer frames this is the invariant; for the current frame,
    the detach steps plus the residual premise). -/
theorem callee_entry_outerFramesInitsKept {Γ : LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {values : Nat → Value} {Ω : Env}
    (hkept : ∀ (x : String) (v : Value), (.named x, v) ∈ Ω.bindings →
      v.InitsKept Γ.freeze.toLftCtx (Γ.hidden \
        (Env.consAnonList ((List.range f_d.inputs.length).map values).reverse
          Ω).hiddenLists)) :
    Env.OuterFramesInitsKept Γ.freeze ((FunDecl.envCall f_d σ values).pushCallFrame Ω) := by
  have hout : ((FunDecl.envCall f_d σ values).pushCallFrame Ω).outFrames = Ω :=
    Env.outFrames_pushCallFrame _ Ω (FunDecl.envCall_noFrame f_d σ values)
  intro x v hm
  rw [hout] at hm
  exact (hkept x v hm).mono (subset_refl _)
    (Finset.sdiff_subset_sdiff (subset_refl _) (callee_entry_hiddenLists_subset f_d σ values Ω))

/-- Direct callee framing from the full held-argument invariant. Every
    supplied argument enters once, all caller values remain, and the new
    local/output bottoms keep their actual substituted types. No ending
    prefix or Endable premise is needed. -/
theorem callee_entry {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {values : Nat → Value} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ
      ((List.range f_d.inputs.length).map values).reverse Ω)
    (htypes : ∀ τ ∈ (f_d.inputs ++ f_d.locals).map Prod.snd ++ [f_d.output],
      (τ.subst σ).WellFormed D Δ.toBC)
    (hargsAvoid : ∀ k < f_d.inputs.length, (values k).toBC.lifetimes ∩ Γ.hidden = ∅)
    (hres : Env.CallResidual Γ ((List.range f_d.inputs.length).map values).reverse Ω) :
    Env.SimInvariant D Δ Γ.freeze []
      ((FunDecl.envCall f_d σ values).pushCallFrame Ω) := by
  let args := ((List.range f_d.inputs.length).map values).reverse
  let locals := (f_d.locals.map (fun p => Value.bot none (p.2.subst σ))).reverse
  let out := Value.bot none (f_d.output.subst σ)
  let source := Env.consAnonList args Ω
  let target := (FunDecl.envCall f_d σ values).pushCallFrame Ω
  have hsource : source.bindings.map Prod.snd = args ++ Ω.bindings.map Prod.snd := by
    simp [source, Env.bindings_consAnonList, List.map_map]
  have htarget : target.bindings.map Prod.snd =
      locals ++ (args ++ out :: Ω.bindings.map Prod.snd) :=
    callee_entry_values f_d σ values Ω
  have hlocalWF : ∀ v ∈ locals, v.WellFormed D Δ Γ.freeze ∅ := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv)
    simp only [Value.WellFormed]
    exact (htypes p.2 (List.mem_append_left _ (List.mem_map.mpr
      ⟨p, List.mem_append_right _ hp, rfl⟩)))
  have houtWF : out.WellFormed D Δ Γ.freeze ∅ := by
    simp only [out, Value.WellFormed]
    exact (htypes f_d.output (List.mem_append_right _ (List.mem_singleton_self _)))
  have hlocalLive : ∀ v ∈ locals, v.AllValidLifetimes Γ.freeze := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv)
    simp [Value.AllValidLifetimes]
  have hlocalLoans : ∀ v ∈ locals, v.loans = [] := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv)
    simp [Value.loans]
  have houtLive : out.AllValidLifetimes Γ.freeze := by simp [out, Value.AllValidLifetimes]
  have houtLoans : out.loans = [] := by simp [out, Value.loans]
  have hsourceWF : Env.WellFormedAndLive D Δ Γ.freeze source :=
    hinv.core.wellFormedAndLive.freeze hinv.core.hiddenWf
  have hsWF : ∀ v ∈ args ++ Ω.bindings.map Prod.snd, v.WellFormed D Δ Γ.freeze ∅ := by
    rw [← hsource]
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    exact hsourceWF.bindingsWf p hp
  have hsLive : ∀ v ∈ args ++ Ω.bindings.map Prod.snd, v.AllValidLifetimes Γ.freeze := by
    rw [← hsource]
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    exact hsourceWF.allLive p hp
  have htWF : ∀ p ∈ target.bindings, p.2.WellFormed D Δ Γ.freeze ∅ := by
    intro p hp
    apply entry_forall hsWF hlocalWF houtWF p.2
    rw [← htarget]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  have htLive : Env.AllValidLifetimes Γ.freeze target := by
    intro p hp
    apply entry_forall hsLive hlocalLive houtLive p.2
    rw [← htarget]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  obtain ⟨hfwd, hback⟩ := entry_reads hsource htarget hlocalLoans houtLoans
  have hlocalBottom : ∀ w ∈ locals, ∃ τ, w = .bot none τ := by
    intro w hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hw)
    exact ⟨p.2.subst σ, rfl⟩
  have horigin : ∀ {π v}, (∀ τ, v ≠ .bot none τ) → EnvRead target π v →
      ∃ π₀, EnvRead source π₀ v :=
    entry_nonbottom_read_origin hsource htarget hlocalBottom ⟨_, rfl⟩
  have hsymbol : ∀ {π s vis lit}, EnvRead target π (.lit (some (s, vis)) lit) →
      ∃ π₀, EnvRead source π₀ (.lit (some (s, vis)) lit) := by
    intro π s vis lit hr
    exact horigin (fun τ he => by cases he) hr
  have hconditional : ∀ {π s b v τ_i_0 τ}, EnvRead target π (.ifThenElse s b v τ_i_0 τ) →
      ∃ π₀ v₀ τ₀_i_0 τ₀, EnvRead source π₀ (.ifThenElse s b v₀ τ₀_i_0 τ₀) := by
    intro π s b v τ_i_0 τ hr
    obtain ⟨π₀, hr₀⟩ := horigin (fun τ he => by cases he) hr
    exact ⟨π₀, v, τ_i_0, τ, hr₀⟩
  have hwf := wellFormed_relocate _ hsourceWF htWF htLive hfwd hback hsymbol hconditional
  have hclosed : target.ClosedCycles := closedCycles_relocate _ hinv.closedCycles hfwd hback
  have hacyc' : target.BorrowDepAcyclic := acyclic_relocate _ hinv.borrowDepAcyclic hback
  have hΓ : BC.Ctx.Le Γ Γ.freeze :=
    ⟨fun _ hc => .assum hc, fun _ hn => .mem hn⟩
  have hdrop : Env.AnonDroppable D Δ Γ.freeze Ω :=
    Env.AnonDroppable.mono hΓ
      (fun hm => Or.inr (hinv.core.hiddenWf.listsUnconstrained_of_mem
        (by rw [Env.bindings_consAnonList]; exact List.mem_append_right _ hm)))
      hinv.core.anonDroppable
  have hsrc := hinv.core.hiddenWf
  have hfreeze : Γ.freeze.hidden ⊆ Γ.freeze.live ∧ Γ.freeze.hidden ∩ Γ.freeze.frozen = ∅ ∧
      ∀ α β, (⟨α, β⟩ : BC.LftConstraint) ∈ Γ.freeze.constraints →
        α ∉ Γ.freeze.hidden ∧ β ∉ Γ.freeze.hidden := by
    refine ⟨hsrc.1.1, ?_, hsrc.1.2.2⟩
    rw [← Finset.subset_empty]
    intro x hx
    obtain ⟨hxh, hxf⟩ := Finset.mem_inter.mp hx
    change x ∈ Γ.toBC.live ∪ Γ.frozen at hxf
    change x ∈ Γ.hidden at hxh
    rcases Finset.mem_union.mp hxf with hxf | hxf
    · simp only [LftCtx.toBC, bcLftCtxRecord] at hxf
      split at hxf
      · exact absurd hxh (Finset.mem_sdiff.mp hxf).2
      · rename_i hrec
        exact absurd ⟨fun y hy => Finset.mem_sdiff.mpr ⟨Γ.frozenLive hy, fun hyh => by
            have hm : y ∈ Γ.hidden ∩ Γ.frozen := Finset.mem_inter.mpr ⟨hyh, hy⟩
            rw [hsrc.1.2.1] at hm
            exact Finset.notMem_empty y hm⟩,
          fun c hc => ⟨Finset.mem_sdiff.mpr ⟨(Γ.liveValid c hc).1, (hsrc.1.2.2 _ _ hc).1⟩,
            Finset.mem_sdiff.mpr ⟨(Γ.liveValid c hc).2, (hsrc.1.2.2 _ _ hc).2⟩⟩⟩ hrec
    · have hm : x ∈ Γ.hidden ∩ Γ.frozen := Finset.mem_inter.mpr ⟨hxh, hxf⟩
      rw [hsrc.1.2.1] at hm
      exact hm
  have hkept := hres.kept hinv.core.outerKept
  have hdet := Env.det_of_kept hfreeze.2.1 hkept
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, hacyc'⟩
  · rw [Env.consAnonList_nil]
    exact hwf
  · intro b v hm hb
    subst b
    have hno : (.anon, v) ∉ (FunDecl.envCall f_d σ values).bindings := by
      simp [FunDecl.envCall, Env.bindings, List.filterMap_map]
    have hm' : (.anon, v) ∈ (FunDecl.envCall f_d σ values).bindings ∨
        (.anon, v) ∈ Ω.bindings := by
      simpa [target, Env.pushCallFrame, Env.bindings] using hm
    exact hdrop (hm'.resolve_left hno) rfl
  · rw [Env.consAnonList_nil]
    exact callee_entry_outerFramesView hinv hdet
  · rw [Env.consAnonList_nil]
    exact callee_entry_outerFramesInitsKept hkept
  · have hlistsSrc : Env.ListsIn Γ.hidden source := hsrc.listsWf.2
    rw [Env.consAnonList_nil]
    refine Env.HiddenListsWf.hiddenWf ⟨hfreeze, ?_⟩ ?_
    · apply Env.ListsIn.of_roots
      · intro i v hv
        rcases entry_lookup_cases hsource htarget hv with hloc | rfl | ⟨j, hj, -⟩
        · obtain ⟨τ, rfl⟩ := hlocalBottom v hloc
          exact ⟨bot_listsWf τ, by rw [bot_hiddenLists]; exact Finset.empty_subset _⟩
        · exact ⟨bot_listsWf _, by rw [bot_hiddenLists]; exact Finset.empty_subset _⟩
        · exact hlistsSrc.read (π := ⟨j, []⟩) (.base hj (.base rfl rfl))
      · intro i i' v w hv hw hne z hz hz'
        have hnot : ∀ {u : Value}, (u ∈ locals ∨ u = out) → z ∉ u.hiddenLists := by
          intro u hu hzu
          rcases hu with hu | rfl
          · obtain ⟨τ, rfl⟩ := hlocalBottom u hu
            rw [bot_hiddenLists] at hzu
            exact Finset.notMem_empty z hzu
          · rw [bot_hiddenLists] at hzu
            exact Finset.notMem_empty z hzu
        rcases entry_lookup_cases hsource htarget hv with hloc | hout | ⟨j, hj, hji⟩
        · exact hnot (Or.inl hloc) hz
        · exact hnot (Or.inr hout) hz
        rcases entry_lookup_cases hsource htarget hw with hloc | hout | ⟨j', hj', hji'⟩
        · exact hnot (Or.inl hloc) hz'
        · exact hnot (Or.inr hout) hz'
        have hjj : j' ≠ j := fun h => hne (by rw [← hji, ← hji', h])
        obtain ⟨S, T, n, c, a, t, u, ηs, p, hS, hm⟩ := Value.mem_hiddenLists.mp hz
        obtain ⟨S', T', n', c', a', t', u', ηs', p', hS', hm'⟩ := Value.mem_hiddenLists.mp hz'
        have hdis := (hlistsSrc ⟨j, S⟩ _ _ _ _ _ _ _ _ (.base hj hS)).2.2 ⟨j', S'⟩
          _ _ _ _ _ _ _ _ (.base hj' hS') (fun he => hjj (congrArg Path.pos he))
        exact Lifetimes.not_mem_of_inter_empty hdis (List.mem_toFinset.mpr hm)
          (List.mem_toFinset.mpr hm')
    · intro x v hm
      have hm' : (.named x, v) ∈ (FunDecl.envCall f_d σ values).bindings ∨
          (.named x, v) ∈ Ω.bindings := by
        simpa [target, Env.pushCallFrame, Env.bindings] using hm
      rcases hm' with hm' | hm'
      · simp [FunDecl.envCall, Env.bindings, List.filterMap_map] at hm'
        have hbot : ∀ τ : BC.Value, (Value.bot none τ).toBC.lifetimes ∩ Γ.freeze.hidden = ∅ := by
          intro τ
          simp [Value.toBC, BC.Value.lifetimes]
        rcases hm' with ⟨b, -, rfl⟩ | ⟨b, k, hk, rfl⟩ | ⟨-, rfl⟩
        · exact hbot _
        · have hlt : k < f_d.inputs.length := by
            have h := List.mem_zipIdx hk
            omega
          exact hargsAvoid k hlt
        · exact hbot _
      · exact hsrc.2.2 x v (by rw [Env.bindings_consAnonList]; exact List.mem_append_right _ hm')
  · rw [Env.consAnonList_nil]
    exact hclosed

end BorrowCheck.LLBCA.Call

end
