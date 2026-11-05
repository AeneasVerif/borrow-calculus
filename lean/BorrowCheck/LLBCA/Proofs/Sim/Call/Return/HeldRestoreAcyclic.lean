module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.Output
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Entry.EntryReloc
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.Acyclic

@[expose] public section

namespace BorrowCheck.LLBCA.Call

private theorem read_lookup_eq {Ω Ω' : Env}
    (he : ∀ i, Ω.lookup i = Ω'.lookup i) {π : Path} {v : Value}
    (hr : EnvRead Ω π v) : EnvRead Ω' π v := by
  cases hr with
  | base hl hv => exact .base ((he _).symm.trans hl) hv

theorem borrowDepAcyclic_read_origin {Ω Ω' : Env}
    (ha : Ω.BorrowDepAcyclic)
    (hr : ∀ {π v}, EnvRead Ω' π v → ∃ π₀, EnvRead Ω π₀ v) :
    Ω'.BorrowDepAcyclic := by
  apply ha.of_direct_origin
  intro ℓ ℓ' n hd
  cases hd with
  | borrow hread hb hi ht hn =>
      obtain ⟨π, hread'⟩ := hr hread
      exact .single (.borrow hread' hb hi ht hn)
  | loan hread hb hi ht hn =>
      obtain ⟨π, hread'⟩ := hr hread
      exact .single (.loan hread' hb hi ht hn)

/-- Naming the anonymous result of a call preserves the self-referential invariants. -/
private theorem selfrefFields_nameHead {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {v : Value} (x : String)
    (h : (Env.consAnonList [v] Ω).HiddenPinned ∧
      Env.PinnedLinks D Δ Γ (Env.consAnonList [v] Ω) ∧
      Env.FrozenKillSteps D Δ Γ (Env.consAnonList [v] Ω)) :
    Env.HiddenPinned ⟨.binding (.named x) v :: Ω.elems⟩ ∧
      Env.PinnedLinks D Δ Γ ⟨.binding (.named x) v :: Ω.elems⟩ ∧
      Env.FrozenKillSteps D Δ Γ ⟨.binding (.named x) v :: Ω.elems⟩ := by
  -- TODO(selfref): Q5. The bindings keep their positions and values, so `pinned_links`
  -- transports by lookup equality; `hidden_pinned` newly constrains the named result
  -- (`hidden(Ω) ∩ init_lfts(v) = ∅`, which needs Eval-Call's output to carry no hidden initial
  -- lifetime), and `frozen_kill_steps` needs visibility of the paths of the named result.
  sorry

private theorem named_result_source {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {v : Value} (x : String)
    (hi : Env.SimInvariant D Δ Γ [v] Ω) (hval : ∀ a ∈ v.toBC.lifetimes, a ∈ Γ.lifetimes) :
    Env.SimInvariant D Δ Γ [] ⟨.binding (.named x) v :: Ω.elems⟩ := by
  let target : Env := ⟨.binding (.named x) v :: Ω.elems⟩
  have he : ∀ i, (Env.consAnon v Ω).lookup i = target.lookup i := by
    intro i
    cases i with
    | zero => rfl
    | succ i => rfl
  have hfwd : ∀ {π w}, EnvRead (Env.consAnon v Ω) π w →
      EnvRead target (rootPath id π) w :=
    fun hr => read_lookup_eq he hr
  have hback : ∀ {π w}, w.loans ≠ [] → EnvRead target π w →
      ∃ π₀, EnvRead (Env.consAnon v Ω) π₀ w ∧ rootPath id π₀ = π :=
    fun _ hr => ⟨_, read_lookup_eq (fun i => (he i).symm) hr, rfl⟩
  have hvalues : target.bindings.map Prod.snd = (Env.consAnon v Ω).bindings.map Prod.snd := rfl
  have hsource : ∀ p ∈ target.bindings,
      ∃ q ∈ (Env.consAnon v Ω).bindings, p.2 = q.2 := by
    intro p hp
    have hm : p.2 ∈ (Env.consAnon v Ω).bindings.map Prod.snd := by
      rw [← hvalues]
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
    obtain ⟨q, hq, heq⟩ := List.mem_map.mp hm
    exact ⟨q, hq, heq.symm⟩
  have hhid : target.hidden = (Env.consAnonList [v] Ω).hidden := rfl
  have hw : ∀ p ∈ target.bindings, p.2.WellFormed D Δ (Γ.extend target.hidden []) ∅ := by
    intro p hp
    obtain ⟨q, hq, heq⟩ := hsource p hp
    rw [heq, hhid]
    exact hi.core.wellFormedAndLive.bindingsWf q hq
  have hl : Env.AllValidLifetimes Γ target := by
    intro p hp
    obtain ⟨q, hq, heq⟩ := hsource p hp
    rw [heq]
    exact hi.core.wellFormedAndLive.allLive q hq
  have hsymbol : ∀ {π s visible lit}, EnvRead target π (.lit (some (s, visible)) lit) →
      ∃ π₀, EnvRead (Env.consAnon v Ω) π₀ (.lit (some (s, visible)) lit) :=
    fun hr => ⟨_, read_lookup_eq (fun i => (he i).symm) hr⟩
  have hconditional : ∀ {π s b w τ_i_0 τ}, EnvRead target π (.ifThenElse s b w τ_i_0 τ) →
      ∃ π₀ w₀ τ₀_i_0 τ₀, EnvRead (Env.consAnon v Ω) π₀ (.ifThenElse s b w₀ τ₀_i_0 τ₀) :=
    fun hr => ⟨_, _, _, _, read_lookup_eq (fun i => (he i).symm) hr⟩
  have hsel := selfrefFields_nameHead (D := D) (Δ := Δ) (Γ := Γ) x
    ⟨hi.hiddenPinned, hi.pinnedLinks, hi.frozenKillSteps⟩
  refine ⟨⟨wellFormed_relocate id hi.core.wellFormedAndLive (fun _ => Iff.rfl) hw hl hfwd
      hback hsymbol hconditional,
    ?_, hi.core.outerFrozen⟩, closedCycles_relocate id hi.closedCycles hfwd hback,
    acyclic_relocate id hi.borrowDepAcyclic hback, ?_, hsel.1, hsel.2.1, hsel.2.2⟩
  · intro b w hm hb
    change (b, w) ∈ (.named x, v) :: Ω.bindings at hm
    rcases List.mem_cons.mp hm with heq | hm
    · cases heq
      cases hb
    · exact hi.core.anonDroppable hm hb
  · obtain ⟨hnd, hdisj, hnamed, hanchors⟩ := hi.hiddenWf
    refine ⟨hnd, hdisj, ?_, ?_⟩
    · intro y w hm
      change (BC.Binder.named y, w) ∈ (.named x, v) :: Ω.bindings at hm
      rcases List.mem_cons.mp hm with heq | hm
      · cases heq
        exact hi.hiddenWf.held_toBC_of_valid hval
      · exact hnamed y w (List.mem_cons_of_mem _ hm)
    · intro b w hm
      change (b, w) ∈ (.named x, v) :: Ω.bindings at hm
      rcases List.mem_cons.mp hm with heq | hm
      · cases heq
        exact hanchors .anon v List.mem_cons_self
      · exact hanchors b w (List.mem_cons_of_mem _ hm)

private theorem read_binding_shift {Ω : Env} {b : Binder} {v : Value}
    {π : Path} {w : Value} (hr : EnvRead Ω π w) :
    EnvRead ⟨.binding b v :: Ω.elems⟩ ⟨π.pos + 1, π.projs⟩ w := by
  cases hr with
  | base hl hw => exact .base hl hw

private theorem place_named_shift {Γ : BC.LftCtx} {Ω : Env} {x : String}
    {v old : Value} {p : BC.Place} {π : Path}
    (hx : x ≠ p.var) (hp : Place Γ Ω p .mut old π) :
    Place Γ ⟨.binding (.named x) v :: Ω.elems⟩ p .mut old ⟨π.pos + 1, π.projs⟩ := by
  cases hp with
  | base hf hl he =>
      rename_i i root
      have hl' : (Env.mk (.binding (.named x) v :: Ω.elems)).lookup (i + 1) = some root := hl
      refine .base ?_ hl' ?_
      · rw [findVarPos_cons]
        simp [hx, hf]
      · exact (he.mapEnv (fun π => ⟨π.pos + 1, π.projs⟩) (fun _ _ => rfl)
          (fun hr => read_binding_shift hr) (fun hr => read_binding_shift hr)
          (fun hr => read_binding_shift hr)).changeCtx_of_ne_deref (fun _ h => by cases h)

private theorem write_binding_shift {Ω Ω' : Env} {b : Binder} {v new : Value}
    {π : Path} (hw : EnvWrite Ω π new Ω') :
    EnvWrite ⟨.binding b v :: Ω.elems⟩ ⟨π.pos + 1, π.projs⟩ new
      ⟨.binding b v :: Ω'.elems⟩ := by
  cases hw with
  | base hl hw he =>
      subst Ω'
      exact .base hl hw rfl

private theorem drop_middle_acyclic {Ω : Env} {b : Binder} {v old : Value}
    (ha : (Env.mk (.binding .anon old :: .binding b v :: Ω.elems)).BorrowDepAcyclic) :
    (Ω.pushAnon old).BorrowDepAcyclic := by
  apply borrowDepAcyclic_read_origin ha
  intro π w hr
  obtain ⟨i, P⟩ := π
  cases hr with
  | base hl hw =>
      cases i with
      | zero => exact ⟨⟨0, P⟩, .base hl hw⟩
      | succ i => exact ⟨⟨i + 2, P⟩, .base hl hw⟩

/-- Reduce counted restoration of an already-held moveable result to the
assignment-restoration theorem. The auxiliary named-root move is
only a proof instance; the actual CALL trace still writes directly after pop.
Every auxiliary binding is removed by proved graph read-origin transport. -/
theorem held_moveable_write_acyclic
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {v old : Value} {τ : BC.Value} {p : BC.Place} {π : Path}
    (hi : Env.SimInvariant D Δ Γ [v] Ω) (hval : ∀ a ∈ v.toBC.lifetimes, a ∈ Γ.lifetimes)
    (ht : v.toBC = τ) (hm : τ.isMoveable D Δ.toBC)
    (hp : Place Γ Ω p .mut old π)
    (hw : EnvWrite Ω π v Ω') :
    (Ω'.pushAnon old).BorrowDepAcyclic := by
  let x := p.var ++ "!"
  have hx : x ≠ p.var := by
    intro he
    have hl := congrArg String.length he
    simp [x] at hl
  have hi₀ := named_result_source x hi hval
  let E : Env := ⟨.binding (.named x) v :: Ω.elems⟩
  have hf : E.findVarPos x = some 0 := by
    rw [findVarPos_cons]
    simp
  have hl : E.lookup 0 = some v := rfl
  have hfBC : E.toBC.findVarPos x = some 0 := by
    simp [E, Env.toBC, Env.curFrame, Env.bindings, bindingsToBC, BC.Env.findVarPos,
      List.findIdx?_cons]
  have hlBC : E.toBC.lookup 0 = some τ := by
    simpa [E, Env.toBC, Env.curFrame, Env.bindings, bindingsToBC, BC.Env.lookup] using
      congrArg some ht
  obtain ⟨he, hi₁, hb₁⟩ := move_named_root hi₀ hf hl hfBC hlBC ht hm
  have hr : EvalRv D Δ Γ E (.op (.move ⟨x, []⟩)) v
      ⟨.binding (.named x) (.bot none τ) :: Ω.elems⟩ :=
    .op rfl he
  have hp₁ := place_named_shift (v := .bot none τ) hx hp
  have hw₁ := write_binding_shift (b := .named x) (v := .bot none τ) hw
  have ha₂ : (Env.mk (.binding .anon old ::
      .binding (.named x) (.bot none τ) :: Ω'.elems)).BorrowDepAcyclic :=
    Env.BorrowDepAcyclic.assign_restore hr hi₁ hp₁ hw₁
  exact fun {_} {_} hd => drop_middle_acyclic ha₂ hd

end BorrowCheck.LLBCA.Call
