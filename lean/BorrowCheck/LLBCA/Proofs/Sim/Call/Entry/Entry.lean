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

/-- Direct callee framing from the full held-argument invariant. Every
    supplied argument enters once, all caller values remain, and the new
    local/output bottoms keep their actual substituted types. No ending
    prefix or Endable premise is needed. -/
theorem callee_entry {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {values : Nat → Value} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ
      ((List.range f_d.inputs.length).map values).reverse Ω)
    (htypes : ∀ τ ∈ (f_d.inputs ++ f_d.locals).map Prod.snd ++ [f_d.output],
      (τ.subst σ).WellFormed D Δ.toBC)
    (hargsBC : ∀ k < f_d.inputs.length, (values k).toBC.AllValidLifetimes Γ) :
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
  have hhidden : ∀ Ω' : Env, Ω'.hidden = (Ω'.bindings.map Prod.snd).flatMap Value.hidden := by
    intro Ω'
    simp only [Env.hidden, List.flatMap_map]
  have hhidT : target.hidden = source.hidden := by
    rw [hhidden target, hhidden source, htarget, hsource]
    have hloc : locals.flatMap Value.hidden = [] := by
      simp only [List.flatMap_eq_nil_iff]
      intro v hv
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv)
      rfl
    simp only [List.flatMap_append, List.flatMap_cons, hloc, List.nil_append]
    rfl
  have hhidS : Env.HiddenWf Γ source := hinv.hiddenWf
  let Γs := Γ.freeze.extend source.hidden []
  have hlocalWF : ∀ v ∈ locals, v.WellFormed D Δ Γs ∅ := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv)
    simp only [Value.WellFormed]
    exact (htypes p.2 (List.mem_append_left _ (List.mem_map.mpr
      ⟨p, List.mem_append_right _ hp, rfl⟩)))
  have houtWF : out.WellFormed D Δ Γs ∅ := by
    simp only [out, Value.WellFormed]
    exact (htypes f_d.output (List.mem_append_right _ (List.mem_singleton_self _)))
  have hlocalLive : ∀ v ∈ locals, v.AllValidLifetimes Γs := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv)
    simp [Value.AllValidLifetimes]
  have hlocalLoans : ∀ v ∈ locals, v.loans = [] := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hv)
    simp [Value.loans]
  have houtLive : out.AllValidLifetimes Γs := by simp [out, Value.AllValidLifetimes]
  have houtLoans : out.loans = [] := by simp [out, Value.loans]
  have hsourceWF : Env.WellFormedAndLive D Δ Γ.freeze source :=
    hinv.core.wellFormedAndLive.freeze hhidS.not_live
  have hsWF : ∀ v ∈ args ++ Ω.bindings.map Prod.snd, v.WellFormed D Δ Γs ∅ := by
    rw [← hsource]
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    exact hsourceWF.bindingsWf p hp
  have hsLive : ∀ v ∈ args ++ Ω.bindings.map Prod.snd, v.AllValidLifetimes Γs := by
    rw [← hsource]
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    exact hsourceWF.allLive p hp
  have htWF : ∀ p ∈ target.bindings, p.2.WellFormed D Δ (Γ.freeze.extend target.hidden []) ∅ := by
    intro p hp
    rw [hhidT]
    apply entry_forall hsWF hlocalWF houtWF p.2
    rw [← htarget]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  have htLive : Env.AllValidLifetimes Γ.freeze target := by
    intro p hp
    rw [hhidT]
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
  have hwf := wellFormed_relocate _ hsourceWF (fun a => by rw [hhidT]) htWF htLive hfwd hback
    hsymbol hconditional
  have hclosed : target.ClosedCycles := closedCycles_relocate _ hinv.closedCycles hfwd hback
  have hacyc' : target.BorrowDepAcyclic := acyclic_relocate _ hinv.borrowDepAcyclic hback
  have hΓ : BC.Ctx.Le Γ Γ.freeze :=
    ⟨fun _ hc => .assum hc, fun _ hn => .mem hn⟩
  have hdrop : Env.AnonDroppable D Δ (Γ.freeze.extend source.hidden []) Ω :=
    Env.AnonDroppable.mono (BC.Ctx.Le.extend_nil_mono hΓ hhidS.not_live hhidS.not_live)
      hinv.core.anonDroppable
  have hsel :
      Env.OuterFramesFrozen Γ.freeze (Env.consAnonList [] target) ∧
      (Env.consAnonList [] target).HiddenPinned ∧
      Env.PinnedLinks D Δ Γ.freeze (Env.consAnonList [] target) ∧
      Env.FrozenKillSteps D Δ Γ.freeze (Env.consAnonList [] target) := by
    -- TODO(selfref): Q5/Q6. Call entry turns every caller binding into an outer binding:
    -- the positive `outer_frozen` needs `τ.lifetimes ∪ init_lfts` of each named caller binding
    -- live in `Γ` (from `htLive`, with `hidden_wf`/`hidden_pinned` excluding the hidden
    -- lifetimes); `hidden_pinned`, `pinned_links` and `frozen_kill_steps` must be transported
    -- along the relocation `entry_reads` (paths shift by the new frame, the arguments become
    -- named and visible).
    sorry
  refine ⟨⟨?_, ?_, hsel.1⟩, ?_, hacyc', ?_, hsel.2.1, hsel.2.2.1, hsel.2.2.2⟩
  · rw [Env.consAnonList_nil]
    exact hwf
  · rw [Env.consAnonList_nil, hhidT]
    intro b v hm hb
    subst b
    have hno : (.anon, v) ∉ (FunDecl.envCall f_d σ values).bindings := by
      simp [FunDecl.envCall, Env.bindings, List.filterMap_map]
    have hm' : (.anon, v) ∈ (FunDecl.envCall f_d σ values).bindings ∨
        (.anon, v) ∈ Ω.bindings := by
      simpa [target, Env.pushCallFrame, Env.bindings] using hm
    exact hdrop (hm'.resolve_left hno) rfl
  · rw [Env.consAnonList_nil]
    exact hclosed
  · rw [Env.consAnonList_nil]
    obtain ⟨hnd, hdisj, _, hanchors⟩ := hhidS
    have hlft : Γ.freeze.lifetimes = Γ.lifetimes := by
      simp only [BC.LftCtx.lifetimes, BC.LftCtx.freeze, ← Finset.union_assoc, Finset.union_idempotent]
    refine ⟨hhidT ▸ hnd, by rw [hhidT, hlft]; exact hdisj, ?_, ?_⟩
    · /- The arguments, anonymous in the caller, become named parameters of the callee:
         their BC views are BC's argument values, valid in `Γ`, hence avoid `hidden(Ω)`. -/
      rename_i hnamed
      intro x v hm
      rw [hhidT]
      have hm' : (.named x, v) ∈ (FunDecl.envCall f_d σ values).bindings ∨
          (.named x, v) ∈ Ω.bindings := by
        simpa [target, Env.pushCallFrame, Env.bindings] using hm
      rcases hm' with hc | hΩ
      · have hv : v ∈ (FunDecl.envCall f_d σ values).bindings.map Prod.snd :=
          List.mem_map.mpr ⟨_, hc, rfl⟩
        simp [FunDecl.envCall, Env.bindings, List.filterMap_map] at hv
        rcases hv with ⟨_, _, _, rfl⟩ | ⟨_, _, k, hk, rfl⟩ | rfl
        · simp [Value.toBC, BC.Value.lifetimes]
        · have hlt : k < f_d.inputs.length := by
            have := List.mem_zipIdx hk
            omega
          refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
          obtain ⟨hh, hl⟩ := Finset.mem_inter.mp ha
          have hlive := BC.Value.lifetimes_allLive (hargsBC k hlt) a hl
          have hmem : a ∈ source.hidden.toFinset ∩ Γ.lifetimes :=
            Finset.mem_inter.mpr ⟨hh, by
              simp only [BC.LftCtx.lifetimes, Finset.mem_union]
              exact Or.inl (Or.inl hlive)⟩
          rw [hdisj] at hmem
          exact Finset.notMem_empty a hmem
        · simp [Value.toBC, BC.Value.lifetimes]
      · exact hnamed x v (by
          rw [Env.bindings_consAnonList]
          exact List.mem_append_right _ hΩ)
    · intro b v hm
      have hmem : v ∈ target.bindings.map Prod.snd := List.mem_map.mpr ⟨(b, v), hm, rfl⟩
      rw [htarget] at hmem
      rcases List.mem_append.mp hmem with hl | hrest
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hl)
        trivial
      · have hsrc : v ∈ source.bindings.map Prod.snd ∨ v = out := by
          rw [hsource]
          rcases List.mem_append.mp hrest with ha | hr
          · exact Or.inl (List.mem_append_left _ ha)
          · rcases List.mem_cons.mp hr with he | hr
            · exact Or.inr he
            · exact Or.inl (List.mem_append_right _ hr)
        rcases hsrc with hsrc | rfl
        · obtain ⟨⟨b₀, v₀⟩, hm₀, rfl⟩ := List.mem_map.mp hsrc
          exact hanchors b₀ _ hm₀
        · trivial

end BorrowCheck.LLBCA.Call

end
