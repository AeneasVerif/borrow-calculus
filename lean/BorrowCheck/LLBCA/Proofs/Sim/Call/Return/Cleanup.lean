module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.Scope
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Return.Pop
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.Held

@[expose] public section

namespace BorrowCheck.LLBCA.Call

def scopeNames : List (Option String) → List String
  | [] => []
  | none :: _ => []
  | some x :: xs => x :: scopeNames xs

theorem names_scope (Ω : Env) :
    Ω.toBC.bindings.map Prod.fst = scopeNames (envScope Ω) := by
  cases Ω with
  | mk es =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b v =>
              cases b with
              | anon => exact ih
              | named x => exact congrArg (x :: ·) ih

theorem names_of_scope (h : envScope Ω' = envScope Ω) :
    Ω'.toBC.bindings.map Prod.fst = Ω.toBC.bindings.map Prod.fst := by
  rw [names_scope, names_scope, h]

theorem envCall_names (f_d : BC.FunDecl) (σ : BC.Subst)
    (values : Nat → Value) (Ω : Env) :
    ((FunDecl.envCall f_d σ values).pushCallFrame Ω).toBC.bindings.map Prod.fst =
      ((f_d.inputs ++ f_d.locals).map Prod.fst).reverse ++ [BC.outVar] := by
  rw [FunDecl.envCall_pushCallFrame_toBC, FunDecl.envCall_toBC]
  simp [List.map_append, List.map_reverse, List.map_map, List.reverse_append,
    Function.comp_def]
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp

theorem callee_names_nodup {f_d : BC.FunDecl} (h : f_d.WellFormed D) :
    (((f_d.inputs ++ f_d.locals).map Prod.fst).reverse ++ [BC.outVar]).Nodup := by
  rw [List.nodup_append]
  refine ⟨List.nodup_reverse.mpr h.2.2.1, by simp, ?_⟩
  intro x hx y hy hxy
  simp only [List.mem_singleton] at hy
  obtain ⟨p, hp, he⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
  exact h.2.2.2.1 p hp (he.trans (hxy.trans hy))

theorem body_names
    (hentry : EnvSubtype D Δ Γ
      ((FunDecl.envCall f_d σ values).pushCallFrame Ω) Ω_e)
    (hbody : EvalBlock D Δ Γ Ω_e n (BC.Block.subst σ f_d.body)
      (.state r Γ' Ω')) :
    Ω'.toBC.bindings.map Prod.fst =
      ((f_d.inputs ++ f_d.locals).map Prod.fst).reverse ++ [BC.outVar] := by
  rw [names_of_scope ((scope_block hbody rfl).trans (scope_subtype hentry))]
  exact envCall_names f_d σ values Ω

theorem lookupVar_of_mem {env : BC.Env}
    (hn : (env.bindings.map Prod.fst).Nodup) (hm : (x, τ) ∈ env.bindings) :
    env.lookupVar x = some τ := by
  cases env with
  | mk bs =>
      induction bs with
      | nil => simp at hm
      | cons p bs ih =>
          obtain ⟨y, τ_y⟩ := p
          obtain ⟨hy, hn⟩ := List.nodup_cons.mp hn
          rcases List.mem_cons.mp hm with he | hm
          · cases he
            simp [BC.Env.lookupVar]
          · have hxy : x ≠ y := by
              intro he
              apply hy
              exact he ▸ List.mem_map.mpr ⟨(x, τ), hm, rfl⟩
            simpa [BC.Env.lookupVar, hxy] using ih hn hm

theorem lookupVar_update_other {env : BC.Env}
    (hi : env.bindings[i]? = some (y, τ_y)) (hne : x ≠ y) :
    (env.update i τ').lookupVar x = env.lookupVar x := by
  cases env with
  | mk bs =>
      induction bs generalizing i with
      | nil => simp at hi
      | cons p bs ih =>
          obtain ⟨z, τ_z⟩ := p
          cases i with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
              obtain ⟨rfl, rfl⟩ := hi
              simp [BC.Env.update, BC.Env.lookupVar, hne]
          | succ i =>
              simp only [List.getElem?_cons_succ] at hi
              have ht := ih hi
              by_cases hxz : x = z
              · simp [BC.Env.update, BC.Env.lookupVar, hi, hxz]
              · simpa [BC.Env.update, BC.Env.lookupVar, hi, hxz] using ht

theorem lookupVar_update_self {env : BC.Env}
    (hn : (env.bindings.map Prod.fst).Nodup)
    (hi : env.bindings[i]? = some (x, τ)) :
    (env.update i τ').lookupVar x = some τ' := by
  cases env with
  | mk bs =>
      induction bs generalizing i with
      | nil => simp at hi
      | cons p bs ih =>
          obtain ⟨y, τ_y⟩ := p
          cases i with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
              obtain ⟨rfl, rfl⟩ := hi
              simp [BC.Env.update, BC.Env.lookupVar]
          | succ i =>
              simp only [List.getElem?_cons_succ] at hi
              obtain ⟨hy, hn⟩ := List.nodup_cons.mp hn
              have hxy : x ≠ y := by
                intro he
                apply hy
                exact he ▸ List.mem_map.mpr ⟨(x, τ), List.mem_of_getElem? hi, rfl⟩
              simpa [BC.Env.update, BC.Env.lookupVar, hi, hxy] using ih hn hi

theorem named_bottoms_of_binding_lookups {Ω : Env}
    (hn : (Ω.toBC.bindings.map Prod.fst).Nodup)
    (hl : ∀ x ∈ Ω.toBC.bindings.map Prod.fst,
      ∃ τ, Ω.toBC.lookupVar x = some (.bot τ)) :
    ∀ x v, (.named x, v) ∈ Ω.curFrame.bindings → ∃ τ, v.toBC = .bot τ := by
  intro x v hm
  have hi : (x, v.toBC) ∈ Ω.toBC.bindings :=
    List.mem_filterMap.mpr ⟨(.named x, v), hm, rfl⟩
  have hx : x ∈ Ω.toBC.bindings.map Prod.fst := List.mem_map.mpr ⟨_, hi, rfl⟩
  obtain ⟨τ, ht⟩ := hl x hx
  have hv := Option.some.inj ((lookupVar_of_mem hn hi).symm.trans ht)
  exact ⟨τ, hv⟩

theorem named_bottoms_of_lookups {Ω : Env}
    (hn : (Ω.toBC.bindings.map Prod.fst).Nodup)
    (hl : ∀ x ∈ Ω.toBC.bindings.map Prod.fst,
      ∃ τ, Ω.toBC.lookupVar x = some (.bot τ)) :
    ∀ x v, (.named x, v) ∈ Ω.curFrame.bindings → ∃ τ, v.toBC = .bot τ :=
  named_bottoms_of_binding_lookups hn hl

/-- Actual body evaluation fixes the named domain. Its input/local bottom
lookups survive the output-only write/move image, so every exiting value is
droppable. The invariant is still at the body's final context, not the caller's. -/
theorem return_frame_cleanup_held {f_d : BC.FunDecl} {held : List Value}
    (hf : f_d.WellFormed D)
    (hentry : EnvSubtype D Δ Γ
      ((FunDecl.envCall f_d σ values).pushCallFrame Ω) Ω_e)
    (hbody : EvalBlock D Δ Γ Ω_e n (BC.Block.subst σ f_d.body)
      (.state .return Γ_b Ω_b))
    (hwrite : EnvWrite Ω_b π_o v_out Ω_w)
    (hmove : EvalOp D Δ Γ_b Ω_w (.move BC.outPlace) v_out Ω_r)
    (hinv : Env.SimInvariant D Δ Γ_b held Ω_r)
    (hbottoms : ∀ x τ, (x, τ) ∈ f_d.inputs ++ f_d.locals →
      ∃ τ', Ω_b.toBC.lookupVar x = some (.bot τ'))
    (hindex : Ω_b.toBC.bindings[i]? = some (BC.outVar, τ_old))
    (himage : Ω_r.toBC = Ω_b.toBC.update i (.bot τ_bot)) :
    (∀ p ∈ Ω_r.curFrame.bindings,
      Forgettable D Δ (Env.wfCtx Γ_b (Env.consAnonList held Ω_r)) ∅ false p.2) ∧
    Env.SimInvariant D Δ Γ_b held Ω_r.popFrame ∧
    Ω_r.popFrame.toBC = Ω_r.outFrames.toBC ∧
    Ω_r.popFrame.bindings.map Prod.snd = Ω_r.bindings.map Prod.snd ∧
    envScope Ω_r.popFrame = envScope Ω := by
  have hbodyNames := body_names hentry hbody
  have hpostNames := names_of_scope ((scope_op hmove).trans (scope_write hwrite))
  have hnd : (Ω_b.toBC.bindings.map Prod.fst).Nodup := by
    rw [hbodyNames]
    exact callee_names_nodup hf
  have hnd' : (Ω_r.toBC.bindings.map Prod.fst).Nodup := by
    rw [hpostNames]
    exact hnd
  have hw : ∀ p ∈ Ω_r.bindings,
      p.2.WellFormed D Δ (Env.wfCtx Γ_b (Env.consAnonList held Ω_r)) ∅ := by
    intro p hp
    exact hinv.core.wellFormedAndLive.bindingsWf p (mem_consAnonList_of_mem hp)
  have hl : ∀ x ∈ Ω_r.toBC.bindings.map Prod.fst,
      ∃ τ, Ω_r.toBC.lookupVar x = some (.bot τ) := by
    intro x hx
    rw [hpostNames, hbodyNames] at hx
    rcases List.mem_append.mp hx with hp | ho
    · obtain ⟨p, hp, hpx⟩ := List.mem_map.mp (List.mem_reverse.mp hp)
      obtain ⟨τ, ht⟩ := hbottoms p.1 p.2 hp
      have hne : x ≠ BC.outVar := fun he => hf.2.2.2.1 p hp (hpx.trans he)
      refine ⟨τ, ?_⟩
      rw [himage, lookupVar_update_other hindex hne, ← hpx]
      exact ht
    · have hxout : x = BC.outVar := List.mem_singleton.mp ho
      rw [hxout]
      exact ⟨τ_bot, himage ▸ lookupVar_update_self hnd hindex⟩
  have hval : ∀ p ∈ Ω_r.bindings,
      p.2.AllValidLifetimes (Γ_b.extend (Env.consAnonList held Ω_r).hidden []) :=
    fun p hp => Value.AllValidLifetimes.hctx_iff.mp <|
      hinv.core.wellFormedAndLive.allLive p (mem_consAnonList_of_mem hp)
  have hd : ∀ p ∈ Ω_r.curFrame.bindings,
      Forgettable D Δ (Env.wfCtx Γ_b (Env.consAnonList held Ω_r)) ∅ false p.2 :=
    current_droppable_of_binding_bottoms (Ω := Ω_r) hinv.core.wellFormedAndLive.declsWf hw
      hval hinv.core.anonDroppable (named_bottoms_of_binding_lookups hnd' hl)
      (fun p hp η hη => (Env.wfCtx_live_iff _ _ η).2
        (Or.inr (List.mem_flatMap.mpr ⟨p, mem_consAnonList_of_mem hp, hη⟩)))
      (fun p hp => (hinv.hiddenWf.2.2.2 p.1 p.2 (mem_consAnonList_of_mem hp)).anchorsDead)
  have hinv' := popFrame_invariant_held hinv hd
  refine ⟨hd, hinv', popFrame_image Ω_r, popFrame_values Ω_r, ?_⟩
  apply scope_pop_of_entry
  exact (scope_op hmove).trans
    ((scope_write hwrite).trans ((scope_block hbody rfl).trans (scope_subtype hentry)))

theorem return_frame_cleanup {f_d : BC.FunDecl}
    (hf : f_d.WellFormed D)
    (hentry : EnvSubtype D Δ Γ
      ((FunDecl.envCall f_d σ values).pushCallFrame Ω) Ω_e)
    (hbody : EvalBlock D Δ Γ Ω_e n (BC.Block.subst σ f_d.body)
      (.state .return Γ_b Ω_b))
    (hwrite : EnvWrite Ω_b π_o v_out Ω_w)
    (hmove : EvalOp D Δ Γ_b Ω_w (.move BC.outPlace) v_out Ω_r)
    (hinv : Env.SimInvariant D Δ Γ_b [] Ω_r)
    (hbottoms : ∀ x τ, (x, τ) ∈ f_d.inputs ++ f_d.locals →
      ∃ τ', Ω_b.toBC.lookupVar x = some (.bot τ'))
    (hindex : Ω_b.toBC.bindings[i]? = some (BC.outVar, τ_old))
    (himage : Ω_r.toBC = Ω_b.toBC.update i (.bot τ_bot)) :
    (∀ p ∈ Ω_r.curFrame.bindings, Forgettable D Δ (Env.wfCtx Γ_b Ω_r) ∅ false p.2) ∧
    Env.SimInvariant D Δ Γ_b [] Ω_r.popFrame ∧
    Ω_r.popFrame.toBC = Ω_r.outFrames.toBC ∧
    Ω_r.popFrame.bindings.map Prod.snd = Ω_r.bindings.map Prod.snd ∧
    envScope Ω_r.popFrame = envScope Ω := by
  simpa only [Env.consAnonList_nil] using
    return_frame_cleanup_held hf hentry hbody hwrite hmove hinv hbottoms hindex himage

end BorrowCheck.LLBCA.Call

end
