module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterMbSynExit367B
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RbHiddenEqInv418

@[expose] public section

/-! # `rb_hidden_eq` across the End exit's pass (round m418B)

Proof-only (`reports/bc3-wB-m418.md`). Every step of the End exit's pass rewrites one node of a
named binding at a full path (a header, a view, a reservation flag, a visibility bit: the node keeps
its children) or wraps it (`⊥`, a virtual mutable loan, a dead borrow retaining it: the old node is
the new node's child); no written node is a reserved borrow, so the stored conjunct `rb_hidden_eq`
holds after the step for the source's hidden lifetimes (`Env.RbHiddenEq.updateG_m418B`). The pass
keeps the hidden lifetimes (its step contract). -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only (round m418B): **every binding has the value-level form for a fixed list `H`**
    (along the End's phases the hidden lifetimes are kept, so `H` is the entry's). -/
def Env.RbOn_m418B (H : List Lifetime) (Ω : Env) : Prop :=
  ∀ p ∈ Ω.bindings, p.2.RbEqOn H

theorem Env.RbHiddenEq.toOn_m418B {Ω : Env} (h : Env.RbHiddenEq Ω) :
    Env.RbOn_m418B Ω.hidden Ω :=
  fun _ hp => h.value hp

theorem Env.RbOn_m418B.toRb {H : List Lifetime} {Ω : Env} (h : Env.RbOn_m418B H Ω)
    (hH : ∀ a ∈ Ω.hidden, a ∈ H) : Env.RbHiddenEq Ω :=
  Env.RbHiddenEq.of_values H h hH

/-- **A rewrite of one node of a binding** whose children are the old node itself or the old node's
    children, and which is no reserved borrow. -/
theorem Env.RbOn_m418B.updateG {H : List Lifetime} {Ω : Env} {i : Nat} {b : BC.Binder}
    {root out old new : Value} {W : PathElems} (h : Env.RbOn_m418B H Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hr : Read root W old) (hw : Write root W new out)
    (hn : ∀ res ℓ a₀ α τ_p τs b₀ β g f, new ≠ .resBorrow res ℓ a₀ α τ_p τs b₀ β g f)
    (hc : ∀ e c, new.childAt e = some c → c = old ∨ old.childAt e = some c) :
    Env.RbOn_m418B H (Ω.update i out) := by
  have hroot : root.RbEqOn H := h (b, root) (List.mem_of_getElem? hget)
  have hold := hroot.read hr
  have hnew : new.RbEqOn H := Value.RbEqOn.of_childAt (.of_ne hn) fun e c he => by
    rcases hc e c he with rfl | h'
    · exact hold
    · exact hold.read (Read.cons_iff.mpr ⟨c, h', .base rfl rfl⟩)
  intro p hp
  rcases Env.mem_bindings_update_m418B hp with h' | h'
  · exact h p h'
  · exact h' ▸ hroot.write hnew hw

/-- A node rewrite keeping the children. -/
theorem Env.RbOn_m418B.updateSame {H : List Lifetime} {Ω : Env} {i : Nat} {b : BC.Binder}
    {root out old new : Value} {W : PathElems} (h : Env.RbOn_m418B H Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hr : Read root W old) (hw : Write root W new out)
    (hn : ∀ res ℓ a₀ α τ_p τs b₀ β g f, new ≠ .resBorrow res ℓ a₀ α τ_p τs b₀ β g f)
    (hc : ∀ e, new.childAt e = old.childAt e) : Env.RbOn_m418B H (Ω.update i out) :=
  h.updateG hget hr hw hn fun e c he => .inr (show old.childAt e = some c from (hc e).symm.trans he)

/-- A wrap of the old node (the new node's children are the old node). -/
theorem Env.RbOn_m418B.updateWrap {H : List Lifetime} {Ω : Env} {i : Nat} {b : BC.Binder}
    {root out old new : Value} {W : PathElems} (h : Env.RbOn_m418B H Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hr : Read root W old) (hw : Write root W new out)
    (hn : ∀ res ℓ a₀ α τ_p τs b₀ β g f, new ≠ .resBorrow res ℓ a₀ α τ_p τs b₀ β g f)
    (hc : ∀ e c, new.childAt e = some c → c = old) : Env.RbOn_m418B H (Ω.update i out) :=
  h.updateG hget hr hw hn fun e c he => .inl (hc e c he)

/-! ### The live cascade -/

/-- **The form across a step of the End exit's live cascade.** -/
theorem Env.exitCascadeStep_rb_m418B {Δ : TyVarCtx} {Γ : BC.LftCtx} {H : List Lifetime}
    {Ω Ω' : Env} (h : Env.ExitCascadeStep D Δ Γ Ω Ω') (hrb : Env.RbOn_m418B H Ω) :
    Env.RbOn_m418B H Ω' := by
  obtain ⟨i, hL | hN | hA | hAL | hDm | hNR | hAD | hAH | hSA | hNU | hAM | hAU | hAR | hAB⟩ := h
  rotate_right 1
  · rcases hAB with hAB | hAB
    rotate_right 1
    · /- round m552A: ActLOWER-BA (same children, no reserved borrow written) -/
      obtain ⟨x, root, out, Q, S, u, c, c', τ_s, a, β, τ_p, τ_f, τ'_p, τ'_f, c₁, hget, -, -, -, -, -,
        -, -, hrAll, hwAll, -, -, -, rfl⟩ := hAB.pos
      exact hrb.updateSame hget hrAll hwAll (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
    /- round m512A: ActLOWER-B (same children, no reserved borrow written) -/
    obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, β, τ_p, τ_f, τ'_p, τ'_f,
        c, f', hget, -, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, rfl⟩ := hAB
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    exact hrb.updateSame hget hr hw (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
      (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
  rotate_right 1
  · /- round m483A: ActNRAISE (same children, no reserved borrow written) -/
    obtain ⟨x, root, out, Q, S, u, c, c', τ_s, T, n, αs, αs', θ, τs, τs', vs, ηs, φ, hget, -, -,
      -, -, -, -, -, hrAll, hwAll, -, -, -, rfl⟩ := hAR.pos
    exact hrb.updateSame hget hrAll hwAll (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
      (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
  rotate_right 2
  · obtain ⟨x, root, out, Q, u, c, τ_s, ℓ, ρ, hget, -, -, -, -, -, -, -, -, hrAll, hwAll, -,
      rfl⟩ := hAM.pos_m475B
    exact hrb.updateWrap hget hrAll hwAll (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
      (fun e c' he => by
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at he
            exact he.symm
        | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at he)
  rotate_right 1
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, h₁, τs₁, vs₁, φ₁,
      T_d₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, rfl⟩ := hNU
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    exact hrb.updateSame hget hr hw (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
      (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
  · obtain ⟨x, root, out, Q, S, u, c, c', τ_s, T, n, hd, τs, vs, φ, hget, hrK, -, hs, -, -, -, -,
      hrAll, hwAll, -, -, -, -, -, rfl⟩ := hAU.pos
    exact hrb.updateSame hget hrAll hwAll (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
      (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁,
      τs₁, vs₁, ηs₁, φ₁, T_d₁, hlen₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -,
      rfl⟩ := hL
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    exact hrb.updateSame hget hr hw (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
      (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
      f', act, hget, -, hrK, hwK, -, -, -, hrc, hwP, -, -, -, rfl⟩ := hN.toF
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    exact hrb.updateSame hget hr hw (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
      (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, hget, -, hrK, hwK, hs,
      hc, -, -, hrc, hwP, -, -, -, -, rfl⟩ := hA
    obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    exact hrb.updateSame hget hr hw (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
      (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, τ_p, τ_c, β, τ_f, τ'_f,
      c, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -, -, rfl⟩ := hAL
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    exact hrb.updateSame hget hr hw (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
      (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, β₀, α, β, τ_p, v_c,
      vis, τ_f, τs_f, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, rfl⟩ := hDm.toF
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    exact hrb.updateSame hget hr hw (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
      (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
      τs'₁, vs₁, ηs₁, φ₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -, -,
      rfl⟩ := hNR
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    exact hrb.updateSame hget hr hw (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
      (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
  · obtain ⟨x, root, out, Q, P, u, c, c', τ_s, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hget, hrK,
      -, hs, -, -, -, -, hrAll, hwAll, -, -, rfl⟩ := hAD.pos_m339A
    exact hrb.updateSame hget hrAll hwAll (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
      (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
  · obtain ⟨x, root, out, Q, S, u, c, c', τ_s, ℓ, γ, w, hget, hrK, -, hs, -, -, -, -, hrAll,
      hwAll, -, rfl⟩ := hAH.pos
    exact hrb.updateSame hget hrAll hwAll (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
      (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
  · obtain ⟨x, root, out, Q, S, u, c, c', τ_s, a, τ_p, τ_c, β, τ_f, τ'_f, c₁, hget, hrK, -, hs, -, -,
      -, -, hrAll, hwAll, -, -, -, rfl⟩ := hSA.pos
    exact hrb.updateSame hget hrAll hwAll (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
      (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)

/-- **The form along the End exit's live cascade.** -/
theorem Env.exitCascade_rb_m418B {Δ : TyVarCtx} {Γ : BC.LftCtx} {H : List Lifetime} {Ω Ω₁ : Env}
    (h : Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁) (hrb : Env.RbOn_m418B H Ω) :
    Env.RbOn_m418B H Ω₁ := by
  induction h with
  | refl => exact hrb
  | tail _ hs ih => exact Env.exitCascadeStep_rb_m418B hs ih

/-! ### The terminal steps and the pins -/

/-- **The form across the End exit's terminal WRAP** (the wrapped node becomes `⊥(some old)`). -/
theorem Env.ExitWrapStep.rb_m418B {Δ : TyVarCtx} {Γ : BC.LftCtx} {H : List Lifetime} {Ω Ω' : Env}
    (h : Env.ExitWrapStep D Δ Γ Ω Ω') (hrb : Env.RbOn_m418B H Ω) : Env.RbOn_m418B H Ω' := by
  rcases h with hA | hF | hC
  · obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, -, hrK, hwK, hs, hc, -, -, hrc,
      hwP, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hA
    obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    exact hrb.updateWrap hget hr hw (fun _ _ _ _ _ _ _ _ _ _ he => by cases he) fun e c he => by
      cases e with
      | bot => simpa [Value.childAt, eq_comm] using he
      | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at he
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hget, -,
      hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, -, -, -, rfl⟩ := hF
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    exact hrb.updateWrap hget hr hw (fun _ _ _ _ _ _ _ _ _ _ he => by cases he) fun e c he => by
      cases e with
      | bot => simpa [Value.childAt, eq_comm] using he
      | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at he
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, f', hget, -, -,
      hrK, hwK, -, ⟨-, hrc, hwP, -⟩, -, -, -, rfl⟩ := hC
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrc hwP
    exact hrb.updateWrap hget hr hw (fun _ _ _ _ _ _ _ _ _ _ he => by cases he) fun e c he => by
      cases e with
      | bot => simpa [Value.childAt, eq_comm] using he
      | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at he

/-- **The form across WRAP-V** (a virtual mutable loan holding the wrapped node). -/
theorem Env.ExitWrapVStep.rb_m418B {Δ : TyVarCtx} {Γ : BC.LftCtx} {H : List Lifetime} {Ω Ω' : Env}
    (h : Env.ExitWrapVStep D Δ Γ Ω Ω') (hrb : Env.RbOn_m418B H Ω) : Env.RbOn_m418B H Ω' := by
  rcases h with ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, ρ, τ_N, hget, -, hrK, hwK, hs, hc, -, -,
    hrc, hwP, -, -, -, -, -, -, -, -, -, -, rfl⟩ | h
  · obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    exact hrb.updateWrap hget hr hw (fun _ _ _ _ _ _ _ _ _ _ he => by cases he) fun e c he => by
      cases e with
      | loan => simpa [Value.childAt, eq_comm] using he
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at he
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, f', ρ, τ_N, hget, -,
      hrK, hwK, -, -, hrN, hwP, -, -, -, -, -, -, -, -, -, rfl⟩ := h
    obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrN hwP
    exact hrb.updateWrap hget hr hw (fun _ _ _ _ _ _ _ _ _ _ he => by cases he) fun e c he => by
      cases e with
      | loan => simpa [Value.childAt, eq_comm] using he
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at he

/-- A dead borrow retaining `n` has `n` as its only child. -/
theorem Value.DeadWrapOf.child_m418B {d n : Value} (hd : d.DeadWrapOf n) :
    ∀ e c, d.childAt e = some c → c = n := by
  intro e c he
  rcases hd with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · cases e with
    | bot => simpa [Value.childAt, eq_comm] using he
    | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at he
  · cases e with
    | bot => simpa [Value.childAt, eq_comm] using he
    | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at he

theorem Value.DeadWrapOf.notRb_m418B {d n : Value} (hd : d.DeadWrapOf n) :
    ∀ res ℓ a₀ α τ_p τs b₀ β g f, d ≠ .resBorrow res ℓ a₀ α τ_p τs b₀ β g f := by
  intro _ _ _ _ _ _ _ _ _ _ he
  rcases hd with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · cases he
  · cases he

/-- **The form across WRAP-DR** (both arms: a dead borrow retaining the node). -/
theorem Env.ExitWrapDRStep.rb_m418B {Δ : TyVarCtx} {Γ : BC.LftCtx} {H : List Lifetime}
    {Ω Ω' : Env} (h : Env.ExitWrapDRStep D Δ Γ Ω Ω') (hrb : Env.RbOn_m418B H Ω) :
    Env.RbOn_m418B H Ω' := by
  rcases h with ⟨i, x, root, out, Q, u, c, c', τ_s, P, M, d, hget, -, hrK, hwK, hs, hc, -, -, hrM,
      hdw, hwP, -, -, -, -, -, -, -, -, rfl⟩ |
    ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, f', M, d, hget, -, hrK, hwK, -,
      -, hrM, hdw, hwP, -, -, -, -, -, -, -, rfl⟩
  · obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrM hwP
    exact hrb.updateWrap hget hr hw hdw.notRb_m418B hdw.child_m418B
  · obtain ⟨hr, hw⟩ := Env.fieldWrite_full_m252B hk hrK hwK hrM hwP
    exact hrb.updateWrap hget hr hw hdw.notRb_m418B hdw.child_m418B

/-- **The form across the pins of policy P** (a dead borrow becomes a pinned one: same child). -/
theorem Env.RbOn_m418B.pinStable (Γ : BC.LftCtx) (H : List Lifetime) :
    Env.PinStable Γ (Env.RbOn_m418B H) := by
  intro Ω Ω' π x root ℓ α₀ τ_p_0 τ_p v_c _ hget hrr _ hw hk
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  cases hw with
  | base hl' hwr hΩ =>
      rw [hl] at hl'
      cases hl'
      subst hΩ
      exact hk.updateSame hget hrr hwr (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl

end BorrowCheck.LLBCA

end
