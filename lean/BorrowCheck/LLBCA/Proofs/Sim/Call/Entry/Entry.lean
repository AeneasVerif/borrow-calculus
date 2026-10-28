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
theorem callee_entry {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {f_d : BC.FunDecl} {σ : BC.Subst} {values : Nat → Value} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ
      ((List.range f_d.inputs.length).map values).reverse Ω)
    (htypes : ∀ τ ∈ (f_d.inputs ++ f_d.locals).map Prod.snd ++ [f_d.output],
      (τ.subst σ).WellFormed D Δ.toBC) :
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
  · -- TODO(exadt-w3): `hidden_wf` of the callee entry environment: its ADT values are
    -- those of the caller (`horigin`), its new named bindings are the held argument values
    -- and bottoms; needed: the held arguments mention no hidden lifetime (they become named
    -- bindings) — from the BC argument types checked in `toBC(Γ)` — and the hidden lists
    -- stay pairwise disjoint (moves only).
    exact sorry
  · rw [Env.consAnonList_nil]
    intro c hc
    obtain ⟨π_l, vis, ℓ, ρ, v_l, P, w, hr, hle, hread, hadt, hmb, hrl⟩ :=
      hinv.hiddenConstraintsValid c hc
    exact ⟨_, vis, ℓ, ρ, v_l, P, w, hfwd hr, hΓ.lftLe hle, hread, hadt,
      fun P₁ P₂ ℓ' α₀ α τ_p_0 τ_p v_c hP hb => hΓ.lftLe (hmb P₁ P₂ ℓ' α₀ α τ_p_0 τ_p v_c hP hb),
      fun P₁ P₂ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs hP hb =>
        hΓ.lftLe (hrl P₁ P₂ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs hP hb)⟩

end BorrowCheck.LLBCA.Call

end
