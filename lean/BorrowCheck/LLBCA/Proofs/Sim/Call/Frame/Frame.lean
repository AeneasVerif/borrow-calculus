module

public import BorrowCheck.LLBCA.EvalStatement
public import BorrowCheck.LLBCA.Proofs.Env

@[expose] public section

namespace BorrowCheck.LLBCA

theorem Env.curFrame_eq_self_of_noFrame (Ω : Env) :
    EnvElem.frame ∉ Ω.elems → Ω.curFrame = Ω.withUp ∅ := by
  cases Ω with
  | mk es U =>
      induction es with
      | nil => intro _; rfl
      | cons e es ih =>
          intro h
          cases e with
          | frame => exact (h (List.mem_cons_self ..)).elim
          | binding b v =>
              have ht : EnvElem.frame ∉ es := fun hm => h (List.mem_cons_of_mem _ hm)
              change Env.mk (.binding b v :: (Env.mk es U).curFrame.elems) ∅ =
                Env.mk (.binding b v :: es) ∅
              rw [ih ht]
              rfl

theorem Env.curFrame_pushCallFrame (Ω_c Ω : Env) :
    EnvElem.frame ∉ Ω_c.elems → (Ω_c.pushCallFrame Ω).curFrame = Ω_c.withUp ∅ := by
  cases Ω_c with
  | mk es U =>
      induction es with
      | nil => intro _; rfl
      | cons e es ih =>
          intro h
          cases e with
          | frame => exact (h (List.mem_cons_self ..)).elim
          | binding b v =>
              have ht : EnvElem.frame ∉ es := fun hm => h (List.mem_cons_of_mem _ hm)
              change Env.mk (.binding b v :: ((Env.mk es U).pushCallFrame Ω).curFrame.elems) ∅ =
                Env.mk (.binding b v :: es) ∅
              rw [ih ht]
              rfl

theorem Env.outFrames_pushCallFrame (Ω_c Ω : Env) :
    EnvElem.frame ∉ Ω_c.elems → (Ω_c.pushCallFrame Ω).outFrames = Ω.withUp ∅ := by
  cases Ω_c with
  | mk es U =>
      induction es with
      | nil => intro _; rfl
      | cons e es ih =>
          intro h
          cases e with
          | frame => exact (h (List.mem_cons_self ..)).elim
          | binding b v =>
              exact ih (fun hm => h (List.mem_cons_of_mem _ hm))

theorem Env.toBC_pushCallFrame (Ω_c Ω : Env) (h : EnvElem.frame ∉ Ω_c.elems) :
    (Ω_c.pushCallFrame Ω).toBC = Ω_c.toBC := by
  simp only [Env.toBC, Env.curFrame_pushCallFrame Ω_c Ω h,
    Env.curFrame_eq_self_of_noFrame Ω_c h]

theorem Env.mem_outFrames_pushCallFrame (Ω_c Ω : Env) (p : Binder × Value)
    (hp : p ∈ Ω.bindings) :
    p ∈ (Ω_c.pushCallFrame Ω).outFrames.bindings := by
  cases Ω_c with
  | mk es U =>
      induction es with
      | nil => exact hp
      | cons e es ih =>
          cases e with
          | binding b v => exact ih
          | frame =>
              simp only [Env.pushCallFrame, Env.outFrames, List.cons_append,
                List.dropWhile_cons, Bool.false_eq_true, ↓reduceIte, List.drop_succ_cons,
                List.drop_zero, Env.bindings, List.filterMap_append,
                List.filterMap_cons, List.mem_append]
              exact Or.inr hp

/-- Popping retains callee values and their embedded annotations as anonymous bindings,
    rather than discarding loans needed by the caller. -/
theorem Env.popFrame_pushCallFrame_bindings (bs : List (Binder × Value)) (Ω : Env) :
    ((Env.mk (bs.map (fun p => .binding p.1 p.2)) ∅).pushCallFrame Ω).popFrame =
      Env.mk (bs.map (fun p => .binding .anon p.2) ++ Ω.elems) Ω.upConstraints := by
  induction bs with
  | nil =>
      cases Ω with
      | mk es U => simp [Env.pushCallFrame, Env.popFrame, Env.popFrameElems]
  | cons p bs ih =>
      obtain ⟨b, v⟩ := p
      have h' : ((Env.mk (bs.map (fun p => .binding p.1 p.2)) ∅).pushCallFrame Ω).popFrame.elems =
          bs.map (fun p => .binding .anon p.2) ++ Ω.elems := congrArg Env.elems ih
      simp only [List.map_cons, List.cons_append, Env.pushCallFrame, Env.popFrame,
        Env.popFrameElems, Finset.empty_union, Env.mk.injEq] at h' ⊢
      exact ⟨congrArg (EnvElem.binding .anon v :: ·) h', trivial⟩

theorem FunDecl.envCall_noFrame (f_d : BC.FunDecl) (σ : BC.Subst) (υs : Nat → Value) :
    EnvElem.frame ∉ (FunDecl.envCall f_d σ υs).elems := by
  simp [FunDecl.envCall]

/-- The exact initial BC image keeps the supplied arguments and all local
    bottom annotations; it does not erase unbound local layout lifetimes. -/
theorem FunDecl.envCall_toBC (f_d : BC.FunDecl) (σ : BC.Subst) (υs : Nat → Value) :
    (FunDecl.envCall f_d σ υs).toBC =
      ⟨(f_d.locals.map (fun p => (p.1, BC.Ty.bot (p.2.subst σ)))).reverse ++
        (f_d.inputs.zipIdx.map (fun q => (q.1.1, (υs q.2).toBC))).reverse ++
        [(BC.outVar, BC.Ty.bot (f_d.output.subst σ))]⟩ := by
  rw [Env.toBC, Env.curFrame_eq_self_of_noFrame _ (FunDecl.envCall_noFrame f_d σ υs)]
  simp [FunDecl.envCall, Env.bindings, bindingsToBC, Value.toBC,
    List.filterMap_map]

theorem FunDecl.envCall_pushCallFrame_toBC (f_d : BC.FunDecl) (σ : BC.Subst)
    (υs : Nat → Value) (Ω : Env) :
    ((FunDecl.envCall f_d σ υs).pushCallFrame Ω).toBC =
      (FunDecl.envCall f_d σ υs).toBC :=
  Env.toBC_pushCallFrame _ Ω (FunDecl.envCall_noFrame f_d σ υs)

end BorrowCheck.LLBCA

end
