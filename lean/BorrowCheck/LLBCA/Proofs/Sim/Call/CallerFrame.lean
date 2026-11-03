/-
  BorrowCheck.LLBCA.Proofs.Sim.Call.CallerFrame — proof-only transport of the
  named bindings of the caller's current frame across a call.

  `Eval-CallPtr-Body-Return` ends a fresh lifetime `γ` after the call. The
  ending needs every named binding of the caller's current frame to have no
  hard head whose lifetime dies, except below an unkept child
  (`Env.EndableOrNoHard`, `Value.HardCovered`). The bindings that the call does
  not overwrite keep every bound on the head lifetimes met along their kept
  paths (`KeptHeadsTransport`): those heads were live at the call, hence are not
  `γ`. Below an unkept child a give-back of the callee may have written anything
  valid after the call. The destination root additionally receives the written
  output.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.FrameRelations
public import BorrowCheck.LLBCA.Proofs.Typing.TransportLiveSubtypeBackward
public import BorrowCheck.LLBCA.Proofs.Sim.Move.MoveReloc
public import BorrowCheck.LLBCA.EvalStatement

@[expose] public section

namespace BorrowCheck.LLBCA.Call

/-- Proof-only: every bound on the head lifetimes met along the kept paths of `u` holds for
    `u'`. -/
def KeptHeadsTransport (u u' : Value) : Prop :=
  ∀ S : Set Lifetime, u.KeptHeadsIn S → u'.KeptHeadsIn S

private theorem KeptHeadsTransport.refl (u : Value) : KeptHeadsTransport u u :=
  fun _ h => h

private theorem KeptHeadsTransport.trans {u u' u'' : Value}
    (h : KeptHeadsTransport u u') (h' : KeptHeadsTransport u' u'') :
    KeptHeadsTransport u u'' :=
  fun S hv => h' S (h S hv)

/-- Proof-only: every named binding of the current frame of `Ω'` comes from a
    named binding of the same name in the current frame of `Ω`, by
    `KeptHeadsTransport`. -/
def CallerTransport (Ω Ω' : Env) : Prop :=
  ∀ {x : String} {u' : Value}, (.named x, u') ∈ Ω'.curFrame.bindings →
    ∃ u, (.named x, u) ∈ Ω.curFrame.bindings ∧ KeptHeadsTransport u u'

private theorem CallerTransport.refl (Ω : Env) : CallerTransport Ω Ω :=
  fun hmem => ⟨_, hmem, KeptHeadsTransport.refl _⟩

private theorem CallerTransport.trans {Ω Ω₁ Ω₂ : Env}
    (h : CallerTransport Ω Ω₁) (h' : CallerTransport Ω₁ Ω₂) :
    CallerTransport Ω Ω₂ := by
  intro x u' hmem
  obtain ⟨u₁, hm₁, ht₁⟩ := h' hmem
  obtain ⟨u, hm, ht⟩ := h hm₁
  exact ⟨u, hm, ht.trans ht₁⟩

/-- Proof-only result of a call on the caller's current frame: every named
    binding after the call comes from a named binding before it, by
    `KeptHeadsTransport`, possibly followed by the write of a value satisfying
    `Pv` (the call's output, written at the destination). -/
def OutcomeCallerFrame (Pv : Value → Prop) (Ω : Env) (out : Outcome) : Prop :=
  match out with
  | .outOfFuel | .abort => True
  | .state _ _ Ω' => ∀ {x : String} {u' : Value}, (.named x, u') ∈ Ω'.curFrame.bindings →
      ∃ u, (.named x, u) ∈ Ω.curFrame.bindings ∧
        (KeptHeadsTransport u u' ∨
          ∃ u_mid P v, KeptHeadsTransport u u_mid ∧ Pv v ∧ Write u_mid P v u')

/-- Proof-only: a value that the call `f[αs, τs]` may write at its
    destination — well formed and valid in the context in which the caller resumes
    (which may hold hidden lifetimes of the callee), with the instantiated output type
    of `f` as BC view under the symbol map `ν`. -/
def CallOutputValue (D : BC.DeclCtx) (Δ : TyVarCtx)
    (ν : SymbolId → SymbolId) (f : String) (αs : List Lifetime) (τs : List BC.Value)
    (v : Value) : Prop :=
  (∃ Γ : LftCtx, v.WellFormed D Δ Γ ∅ ∧ v.AllValidLifetimes Γ) ∧
    ∀ f_d, D.HasFunDecl f f_d →
      v.toBCWithSymbols ν =
        BC.Value.substFunDecl f_d αs (τs.map (BC.Value.substSymbols ν)) f_d.output

private theorem forall₂_mem_right {A B : Type} {R : A → B → Prop} {xs : List A} {ys : List B}
    (h : List.Forall₂ R xs ys) {y : B} (hy : y ∈ ys) : ∃ x ∈ xs, R x y := by
  induction h with
  | nil => simp at hy
  | @cons x y' xs ys hxy _ ih =>
      rcases List.mem_cons.mp hy with he | ht
      · subst he
        exact ⟨x, List.mem_cons_self .., hxy⟩
      · obtain ⟨z, hz, hr⟩ := ih ht
        exact ⟨z, List.mem_cons_of_mem _ hz, hr⟩

/-- Related environments with the same frame shape have related current frames. -/
private theorem related_curFrame {R : (Binder × Value) → (Binder × Value) → Prop}
    {Ω Ω' : Env} (hf : Ω.frames = Ω'.frames)
    (hr : List.Forall₂ R Ω.bindings Ω'.bindings) :
    List.Forall₂ R Ω.curFrame.bindings Ω'.curFrame.bindings := by
  cases Ω with
  | mk es =>
      induction es generalizing Ω' with
      | nil =>
          cases Ω' with
          | mk es' =>
              cases es' with
              | nil => exact .nil
              | cons e es => simp [Env.frames] at hf
      | cons e es ih =>
          cases Ω' with
          | mk es' =>
              cases es' with
              | nil => simp [Env.frames] at hf
              | cons e' es' =>
                  cases e with
                  | frame =>
                      cases e' with
                      | frame => exact .nil
                      | binding b' v' => simp [Env.frames] at hf
                  | binding b v =>
                      cases e' with
                      | frame => simp [Env.frames] at hf
                      | binding b' v' =>
                          cases hr with
                          | cons hhead htail =>
                              exact .cons hhead
                                (ih (Ω' := ⟨es'⟩) (by simpa [Env.frames] using hf) htail)

private theorem FrameTransport.callerTransport {Ω Ω' : Env} (h : FrameTransport Ω Ω') :
    CallerTransport Ω Ω' := by
  intro x u' hmem
  obtain ⟨⟨b, u⟩, hm, hb, hn⟩ :=
    forall₂_mem_right (related_curFrame h.frames h.bindings) hmem
  change b = .named x at hb
  subst hb
  exact ⟨u, hm, (hn x rfl).2.heads⟩

private theorem popFrameElems_named : ∀ (es : List EnvElem) {x : String} {u : Value},
    (.named x, u) ∈ (Env.mk (Env.popFrameElems es)).curFrame.bindings →
      (.named x, u) ∈ (Env.mk es).outFrames.curFrame.bindings
  | [], _, _, h => by simp [Env.popFrameElems, Env.curFrame, Env.bindings] at h
  | .frame :: es, x, u, h => by
      simpa [Env.popFrameElems, Env.outFrames] using h
  | .binding b v :: es, x, u, h => by
      simp only [Env.popFrameElems, Env.curFrame_cons_binding, Env.bindings_cons_binding,
        List.mem_cons, Prod.mk.injEq, reduceCtorEq, false_and, false_or] at h
      have := popFrameElems_named es h
      simpa [Env.outFrames] using this

/-- `popFrame` turns the callee's bindings into anonymous ones: the named
    bindings of the resulting current frame are those of the caller's frame. -/
private theorem Env.popFrame_named_mem {Ω : Env} {x : String} {u : Value}
    (h : (.named x, u) ∈ Ω.popFrame.curFrame.bindings) :
    (.named x, u) ∈ Ω.outFrames.curFrame.bindings :=
  popFrameElems_named Ω.elems h

private theorem Env.consAnonList_named_mem {held : List Value} {Ω : Env} {x : String} {u : Value} :
    (.named x, u) ∈ (Env.consAnonList held Ω).curFrame.bindings ↔
      (.named x, u) ∈ Ω.curFrame.bindings := by
  induction held with
  | nil => rfl
  | cons v vs ih =>
      simp only [Env.consAnonList, Env.curFrame_consAnon]
      simp only [Env.consAnon, Env.bindings_cons_binding, List.mem_cons, Prod.mk.injEq,
        reduceCtorEq, false_and, false_or]
      exact ih

private theorem Env.pushAnon_named_mem {Ω : Env} {v : Value} {x : String} {u : Value} :
    (.named x, u) ∈ (Ω.pushAnon v).curFrame.bindings ↔
      (.named x, u) ∈ Ω.curFrame.bindings :=
  Env.consAnonList_named_mem (held := [v])

private theorem CallerTransport.consAnonList {held held' : List Value} {Ω Ω' : Env}
    (h : CallerTransport (Env.consAnonList held Ω) (Env.consAnonList held' Ω')) :
    CallerTransport Ω Ω' := by
  intro x u' hmem
  obtain ⟨u, hm, ht⟩ := h (Env.consAnonList_named_mem.mpr hmem)
  exact ⟨u, Env.consAnonList_named_mem.mp hm, ht⟩

/-- A write at a path changes at most one binding, by a `Write` of the new value. -/
private theorem EnvWrite.named_mem {Ω Ω' : Env} {π : Path} {new : Value}
    (hw : EnvWrite Ω π new Ω') {x : String} {u' : Value}
    (hmem : (.named x, u') ∈ Ω'.curFrame.bindings) :
    ∃ u, (.named x, u) ∈ Ω.curFrame.bindings ∧ (u' = u ∨ ∃ P, Write u P new u') := by
  cases hw with
  | @base root root' hl hwr hΩ =>
      subst hΩ
      obtain ⟨⟨b, w₀⟩, hg, heq⟩ := Option.map_eq_some_iff.mp hl
      change w₀ = root at heq
      subst w₀
      have hrel : List.Forall₂
          (fun p q : Binder × Value => p.1 = q.1 ∧ (q.2 = p.2 ∨ ∃ P, Write p.2 P new q.2))
          Ω.bindings (Ω.update π.pos root').bindings := by
        rw [Env.bindings_update _ _ _ hg]
        apply List.forall₂_iff_get.mpr
        refine ⟨by simp, ?_⟩
        intro i hi hi'
        simp only [List.get_eq_getElem]
        by_cases hpos : i = π.pos
        · subst i
          simp only [List.getElem_set_self]
          rw [(List.getElem?_eq_some_iff.mp hg).2]
          exact ⟨rfl, Or.inr ⟨π.projs, hwr⟩⟩
        · rw [List.getElem_set_ne (Ne.symm hpos)]
          exact ⟨rfl, Or.inl rfl⟩
      obtain ⟨⟨b', u⟩, hm, hb, hu⟩ :=
        forall₂_mem_right (related_curFrame (Env.frames_update _ _ _).symm hrel) hmem
      change b' = .named x at hb
      subst hb
      exact ⟨u, hm, hu⟩

/-- Writing a moved-out bottom keeps the head lifetimes along the kept paths. -/
private theorem KeptHeadsTransport.write_bot {u u' : Value} {P : PathElems} {τ : BC.Value}
    (hw : Write u P (.bot none τ) u') : KeptHeadsTransport u u' := by
  intro S h
  obtain ⟨ov, -, hr, -, -⟩ := Write.split (π₀ := P) (π₁ := []) (by rw [List.append_nil]; exact hw)
  refine h.write hr hw fun _ => Value.KeptHeadsIn.of_leaf (fun e => ?_) (fun x hx => ?_)
  · cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  · simp [Value.headLifetimes] at hx

private theorem callerTransport_chain {Ωs : List Env} {n : Nat}
    (hn : n < Ωs.length)
    (h : ∀ i (hi : i + 1 < Ωs.length), CallerTransport Ωs[i] Ωs[i + 1]) :
    CallerTransport Ωs[0] Ωs[n] := by
  induction n with
  | zero => exact CallerTransport.refl _
  | succ k ih => exact CallerTransport.trans (ih (by omega) h) (h k hn)

/-- Evaluating an operand only moves values out (writing `⊥`): the named
    bindings of the current frame keep the head lifetimes along their kept paths. -/
theorem EvalOp.callerTransport {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {op : BC.Operand} {v : Value}
    (h : EvalOp D Δ Γ Ω op v Ω') : CallerTransport Ω Ω' := by
  induction h with
  | move _ _ _ _ hw =>
      intro x u' hmem
      obtain ⟨u, hm, hu⟩ := EnvWrite.named_mem hw hmem
      rcases hu with rfl | ⟨P, hwr⟩
      · exact ⟨u', hm, KeptHeadsTransport.refl _⟩
      · exact ⟨u, hm, KeptHeadsTransport.write_bot hwr⟩
  | copy _ _ _ hΩ =>
      subst hΩ
      exact CallerTransport.refl _
  | lit _ _ hΩ =>
      subst hΩ
      exact CallerTransport.refl _
  | literalValue _ _ hΩ =>
      subst hΩ
      exact CallerTransport.refl _
  | tuple _ _ henvs h0 hlast _ _ ih =>
      subst h0 hlast
      exact callerTransport_chain (by omega)
        (fun i hi => CallerTransport.consAnonList (ih i (by omega)))
  | cons _ _ _ _ _ _ henvs h0 hlast _ _ _ _ _ ih =>
      subst h0 hlast
      exact callerTransport_chain (by omega)
        (fun i hi => CallerTransport.consAnonList (ih i (by omega)))

/-- Chaining the operand evaluations of a call's arguments, each run with the
    previously evaluated arguments held in anonymous bindings. -/
theorem CallerTransport.of_chain {Ωs : Nat → Env} {held : Nat → List Value} :
    ∀ {m : Nat},
      (∀ k < m, CallerTransport (Env.consAnonList (held k) (Ωs k))
        (Env.consAnonList (held k) (Ωs (k + 1)))) →
      CallerTransport (Ωs 0) (Ωs m)
  | 0, _ => CallerTransport.refl _
  | m + 1, h =>
      CallerTransport.trans (CallerTransport.of_chain (fun k hk => h k (by omega)))
        (CallerTransport.consAnonList (h m (by omega)))

/-- The caller-frame result of a call returning through a popped frame: the
    caller's frame was transported to the arguments' environment, then by the
    callee to the frame below the callee's, and the output was written at the
    destination; the overwritten value is pushed as an anonymous binding. -/
theorem OutcomeCallerFrame.of_return_mem {Pv : Value → Prop} {Ω Ω_m Ω_r Ω_dest : Env}
    {π : Path} {v v_dest : Value}
    (hargs : CallerTransport Ω Ω_m) (hcallee : FrameTransport Ω_m Ω_r.outFrames)
    (hw : EnvWrite Ω_r.popFrame π v Ω_dest) (hv : Pv v) {x : String} {u' : Value}
    (hmem : (.named x, u') ∈ (Ω_dest.pushAnon v_dest).curFrame.bindings) :
    ∃ u, (.named x, u) ∈ Ω.curFrame.bindings ∧
      (KeptHeadsTransport u u' ∨
        ∃ u_mid P v, KeptHeadsTransport u u_mid ∧ Pv v ∧ Write u_mid P v u') := by
  obtain ⟨u_mid, hmid, hu⟩ := EnvWrite.named_mem hw (Env.pushAnon_named_mem.mp hmem)
  have htr : CallerTransport Ω Ω_r.popFrame := by
    intro y w hw'
    exact CallerTransport.trans hargs (FrameTransport.callerTransport hcallee)
      (Env.popFrame_named_mem hw')
  obtain ⟨u, hm, ht⟩ := htr hmid
  refine ⟨u, hm, ?_⟩
  rcases hu with rfl | ⟨P, hwr⟩
  · exact Or.inl ht
  · exact Or.inr ⟨u_mid, P, v, ht, hv, hwr⟩

end BorrowCheck.LLBCA.Call

end
