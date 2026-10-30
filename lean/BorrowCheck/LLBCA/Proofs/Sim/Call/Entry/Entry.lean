module

public import BorrowCheck.LLBCA.Proofs.Endable
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.EntryRoots
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.Frame
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution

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

private theorem mem_foldl_hiddenOf :
    ∀ (bs : List (Binder × Value)) (a : Multiset Lifetime) (x : Lifetime),
      x ∈ bs.foldl (fun acc bv => acc + bv.2.hiddenOf) a ↔
        x ∈ a ∨ ∃ bv ∈ bs, x ∈ bv.2.hiddenOf
  | [], a, x => by simp
  | bv :: bs, a, x => by
    rw [List.foldl_cons, mem_foldl_hiddenOf bs (a + bv.2.hiddenOf) x, Multiset.mem_add]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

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
    (hargsFree : ∀ i < f_d.inputs.length, ∀ x ∈ (values i).toBC.lifetimes, x ∉ Γ.hidden) :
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
    hinv.core.wellFormedAndLive.freeze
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
  have hΓback : BC.Ctx.Le Γ.freeze Γ :=
    ⟨fun _ hc => .assum hc, fun _ hn => .mem hn⟩
  have hdrop : Env.AnonDroppable D Δ Γ.freeze Ω :=
    Env.AnonDroppable.mono hΓ hΓback
      hinv.core.anonDroppable
  have hcyc : CyclicSetsCovered Γ.freeze target := by
    have hsrc : CyclicSetsCovered Γ source := hinv.cyclicSetsCovered
    refine (hsrc.mono hΓ rfl ?_ (fun _ hα => hα)).relocate _ (fun _ _ => rfl) hfwd
      (fun hc hr => hback hc.loans_ne hr)
    intro α hd
    cases hd with
    | mem hn => exact .mem hn
    | empty => exact .empty
  have hshc : ShcClosed Γ.freeze target := by
    have hsrc : ShcClosed Γ source := hinv.shcClosed
    refine (hsrc.congr (fun _ _ => ⟨hΓ.lftLe, hΓback.lftLe⟩) rfl).of_shared_read_imp ?_ ?_
    · intro π ℓ α₀ τ₀ α τ hr
      obtain ⟨π₀, h₀, -⟩ := hback (by simp [Value.loans]) hr
      exact ⟨π₀, h₀⟩
    · intro π vis ℓ ρ v_l hr
      obtain ⟨π₀, h₀, -⟩ := hback (by simp [Value.loans]) hr
      exact ⟨π₀, h₀⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, hacyc', ?_, ?_, by rw [Env.consAnonList_nil]; exact hcyc,
    by rw [Env.consAnonList_nil]; exact hshc⟩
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
  · intro p hp
    refine Value.AllValidLifetimes.monoLive (Γ := Γ.freeze) (Γ' := Γ.freeze.frozenOrHidden)
      (fun x ha => ?_)
      (htLive p (Env.mem_bindings_of_mem_outFrames hp)).eraseHidden.eraseCyclicSets
    by_cases hx : x ∈ Γ.hidden
    · exact Finset.mem_union_right _ hx
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, hx⟩))
  · rw [Env.consAnonList_nil]
    exact hclosed
  · rw [Env.consAnonList_nil]
    have hsrc : HiddenWf D Γ.freeze source :=
      HiddenWf.mono rfl hinv.hiddenWf
    obtain ⟨hdecl, ⟨hnodup, hdisj, hsub⟩, hnamed⟩ := hsrc
    have horig : ∀ {π v}, (∀ τ, v ≠ .bot none τ) → EnvRead target π v →
        ∃ π₀, EnvRead source π₀ v ∧
          rootPath (entryRoot locals.length args.length) π₀ = π :=
      fun hv hr => entry_nonbottom_read_origin_path hsource htarget hlocalBottom ⟨_, rfl⟩ hv hr
    refine ⟨fun π T n cons αs? τs vs ηs hr => ?_, ⟨fun π T n cons αs? τs vs ηs hr => ?_,
      fun π π' T T' n n' cons cons' αs? αs'? τs τs' vs vs' ηs ηs' hr hr' hne => ?_, ?_⟩, ?_⟩
    · obtain ⟨π₀, hr₀, -⟩ := horig (fun _ he => by cases he) hr
      exact hdecl _ T n cons αs? τs vs ηs hr₀
    · obtain ⟨π₀, hr₀, -⟩ := horig (fun _ he => by cases he) hr
      exact hnodup _ T n cons αs? τs vs ηs hr₀
    · obtain ⟨π₀, hr₀, rfl⟩ := horig (fun _ he => by cases he) hr
      obtain ⟨π₀', hr₀', rfl⟩ := horig (fun _ he => by cases he) hr'
      exact hdisj _ _ T T' n n' cons cons' αs? αs'? τs τs' vs vs' ηs ηs' hr₀ hr₀'
        (fun he => hne (he ▸ rfl))
    · intro x hx
      apply hsub
      rw [Multiset.mem_toFinset] at hx ⊢
      obtain h0 | ⟨bv, hbv, hxbv⟩ := (mem_foldl_hiddenOf target.bindings 0 x).mp hx
      · exact absurd h0 (Multiset.notMem_zero x)
      have hmem : bv.2 ∈ locals ++ (args ++ out :: Ω.bindings.map Prod.snd) := by
        rw [← htarget]
        exact List.mem_map_of_mem hbv
      have hsrcMem : bv.2 ∈ args ++ Ω.bindings.map Prod.snd := by
        simp only [List.mem_append, List.mem_cons] at hmem
        rcases hmem with hl | ha | ho | hr
        · obtain ⟨τ, hτ⟩ := hlocalBottom bv.2 hl
          rw [hτ] at hxbv
          simp [Value.hiddenOf, Value.hiddenAdt, Value.retained] at hxbv
        · exact List.mem_append_left _ ha
        · rw [ho] at hxbv
          simp [out, Value.hiddenOf, Value.hiddenAdt, Value.retained] at hxbv
        · exact List.mem_append_right _ hr
      rw [← hsource] at hsrcMem
      obtain ⟨bv', hbv', heq⟩ := List.mem_map.mp hsrcMem
      exact (mem_foldl_hiddenOf source.bindings 0 x).mpr (.inr ⟨bv', hbv', heq ▸ hxbv⟩)
    · intro x w hm
      have hm' : (.named x, w) ∈ (FunDecl.envCall f_d σ values).bindings ∨
          (.named x, w) ∈ Ω.bindings := by
        simpa [target, Env.pushCallFrame, Env.bindings] using hm
      rcases hm' with hcall | hΩ
      · simp [FunDecl.envCall, Env.bindings, List.filterMap_map] at hcall
        rcases hcall with ⟨b, -, rfl⟩ | ⟨b, i, hq, rfl⟩ | ⟨-, rfl⟩
        · simp [Value.toBC, BC.Value.lifetimes]
        · have hi : i < f_d.inputs.length := by
            have := List.mem_zipIdx hq
            omega
          rw [Finset.eq_empty_iff_forall_notMem]
          intro y hy
          rw [Finset.mem_inter] at hy
          exact hargsFree i hi y hy.1 hy.2
        · simp [Value.toBC, BC.Value.lifetimes]
      · exact hnamed x w (by
          simp only [source, Env.bindings_consAnonList, List.mem_append]
          exact Or.inr hΩ)
  · rw [Env.consAnonList_nil]
    intro c hc
    obtain ⟨v_l, w, hadt, hroot, hlog⟩ := hinv.hiddenConstraintsValid c hc
    refine ⟨v_l, w, hadt, ?_,
      (hlog.mono hΓ).of_jumpsIn ⟨fun hb => ⟨_, hfwd hb⟩, fun hb => ⟨_, hfwd hb⟩⟩⟩
    cases hroot with
    | sharedLoan hr hle => exact .sharedLoan (hfwd hr) (hΓ.lftLe hle)
    | bot hr => exact .bot (hfwd hr)
    | anon hm =>
        have hm' : ((.anon : BC.Binder), v_l) ∈ args.map (fun v => ((.anon : BC.Binder), v)) ∨
            ((.anon : BC.Binder), v_l) ∈ Ω.bindings := by
          simpa only [source, Env.bindings_consAnonList, List.mem_append] using hm
        rcases hm' with harg | hΩ
        swap
        · refine .anon ?_
          simp [target, Env.pushCallFrame, Env.bindings]
          right
          simpa [Env.bindings] using hΩ
        -- TODO(exadt-w3): a forgotten root (7e3b11d9) at an argument temporary: Eval-Call
        -- turns it into a named input binding, so no root is left; the invariant must
        -- exclude a constraint whose only root is a temporary.
        exact sorry

end BorrowCheck.LLBCA.Call

end
