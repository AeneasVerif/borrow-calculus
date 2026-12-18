module

public import BorrowCheck.BL.Typing.InvFormed

/-! BC's judgements keep the shape of every variable of the environment (`Env.SameShapes`). -/

@[expose] public section

namespace BorrowCheck.BL.Inv

open BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- Every variable of `Ω'` has, in `Ω`, a type of the same shape. -/
def _root_.BorrowCheck.BC.Env.SameShapes (Ω Ω' : Env) : Prop :=
  ∀ x τ', (x, τ') ∈ Ω'.bindings → ∃ τ, (x, τ) ∈ Ω.bindings ∧ τ'.shape = τ.shape

theorem sameShapes_refl (Ω : Env) : Ω.SameShapes Ω := fun _ τ hm => ⟨τ, hm, rfl⟩

theorem sameShapes_trans {Ω₁ Ω₂ Ω₃ : Env} (h₁ : Ω₁.SameShapes Ω₂) (h₂ : Ω₂.SameShapes Ω₃) :
    Ω₁.SameShapes Ω₃ := fun x τ hm =>
  let ⟨τ₂, hm₂, e₂⟩ := h₂ x τ hm
  let ⟨τ₁, hm₁, e₁⟩ := h₁ x τ₂ hm₂
  ⟨τ₁, hm₁, e₂.trans e₁⟩

theorem envWrite_shapes {Ω Ω' : Env} {π : Path} {τ τo : Ty} (hr : Env.Read Ω π τo) (hs : τ.shape = τo.shape)
    (h : Env.Write Ω π τ Ω') : Ω.SameShapes Ω' := by
  obtain @⟨i, Pi, τ₀, τ', e, rfl, hl, hw⟩ := h
  obtain @⟨i', Pi', τ₁, e', hl', hr⟩ := hr
  rw [e] at e'; cases e'
  rw [hl] at hl'; cases hl'
  intro y υ hm
  cases hz : Ω.bindings[i]? with
  | none => simp only [Env.update, hz] at hm; exact ⟨υ, hm, rfl⟩
  | some q =>
    obtain ⟨z, τz⟩ := q
    simp only [Env.update, hz] at hm
    rcases List.mem_or_eq_of_mem_set hm with hm | hm
    · exact ⟨υ, hm, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
      simp only [Env.lookup, hz, Option.map_some, Option.some_inj] at hl
      subst hl
      exact ⟨_, List.mem_of_getElem? hz, tyWrite_shape hw hr hs⟩

theorem evalOp_shapes {Γ : LftCtx} {Ω Ω' : Env} {op : Operand} {τ : Ty} (h : EvalOp D Δ Γ Ω op τ Ω') :
    Ω.SameShapes Ω' := by
  induction h using EvalOp.rec with
  | move _ hp _ hw => exact envWrite_shapes hp.toRead (by simp [Ty.shape]) hw
  | copy => exact sameShapes_refl _
  | literal => exact sameShapes_refl _
  | literalValue => exact sameShapes_refl _
  | tuple _ e hops hτs hΩs h0 hn _ ih =>
    subst e hn
    refine chain (I := fun Ω' => Env.SameShapes _ Ω') hΩs ?_ (fun i hi hvi => sameShapes_trans hvi (ih i hi)) _ le_rfl
    rw [h0]; exact sameShapes_refl _
  | cons _ e _ _ _ _ _ _ _ hΩs h0 hm _ _ _ ih =>
    subst e hm
    refine chain (I := fun Ω' => Env.SameShapes _ Ω') hΩs ?_ (fun i hi hvi => sameShapes_trans hvi (ih i hi)) _ le_rfl
    rw [h0]; exact sameShapes_refl _

theorem evalRv_shapes {Γ : LftCtx} {Ω Ω' : Env} {rv : Rvalue} {τ : Ty} (h : EvalRv D Δ Γ Ω rv τ Ω') :
    Ω.SameShapes Ω' := by
  cases h with
  | op _ hop => exact evalOp_shapes hop
  | mutBorrow _ hp hc _ _ _ hw e => exact envWrite_shapes hp.toRead (by simpa [Ty.shape] using hc.toShape) hw
  | shrBorrowFresh _ hp _ _ _ hw e => exact envWrite_shapes hp.toRead (by simp [Ty.shape]) hw
  | shrBorrowBorrow => exact sameShapes_refl _
  | shrBorrowLoan => exact sameShapes_refl _
  | resBorrow _ hp _ _ hc₁ hc₂ _ _ hw e => exact envWrite_shapes hp.toRead (by simp [Ty.shape]) hw
  | fnPtr => exact sameShapes_refl _
  | new _ hop _ => exact evalOp_shapes hop
  | boolNot _ hop _ | intNot _ hop _ | intNeg _ hop _ _ | intCast _ hop _ | boolCast _ hop _ =>
    exact evalOp_shapes hop
  | binOpArith _ h₁ h₂ _ | binOpCmp _ h₁ h₂ _ | binOpBoolCmp _ h₁ h₂ _ | binOpBit _ h₁ h₂ _
  | binOpBoolBit _ h₁ h₂ _ | binOpShift _ h₁ h₂ _ =>
    exact sameShapes_trans (evalOp_shapes h₁) (evalOp_shapes h₂)

theorem write_shapes {Γ : LftCtx} {Ω Ω' : Env} {p : Place} {k : Capa} {π : Path} {τ τ_d : Ty}
    (hp : Env.PlaceProj Γ Ω p k τ_d π) (hs : τ.shape = τ_d.shape) (hw : Env.Write Ω π τ Ω') : Ω.SameShapes Ω' :=
  envWrite_shapes hp.toRead hs hw

theorem matchConsExists_shapes {Γ : LftCtx} {Ω Ω' : Env} {p : Place} {c : Capa} {π : Path}
    {T : String} {T_d : TypeDecl} {k : Nat} {αs : List (Option Lifetime)} {τs : List Ty}
    {γs : List (Option Lifetime)}
    (hp : Env.PlaceProj Γ Ω p c (.adt T (αs.map LftVar.ofOpt) τs) π)
    (hw : Env.Write Ω π (.cons T k τs ((T_d.ctor k).types.map (Ty.subst (T_d.substParamsExists k αs τs γs)))) Ω') :
    Ω.SameShapes Ω' :=
  write_shapes hp (by simp [Ty.shape]) hw

theorem expand_shapes {s : SymbolicId} {b : Bool} {Ω Ω' : Env} (h : Env.Expand s b Ω Ω')
    (hΩ : Env.Formed D Ω) : Ω.SameShapes Ω' := fun x τ' hm => by
  obtain ⟨⟨y, τ⟩, hy, e, he⟩ := forall₂_mem h hm
  cases e
  exact ⟨τ, hy, (Ty.Expand.formed he (hΩ _ _ hy)).2⟩

end BorrowCheck.BL.Inv
