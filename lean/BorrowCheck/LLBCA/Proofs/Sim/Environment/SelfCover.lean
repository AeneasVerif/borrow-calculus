/-
  BorrowCheck.LLBCA.Proofs.Sim.Environment.SelfCover — facts about the `self_cover`
  conjunct of the simulation invariant (`Env.SelfCover`, `LLBCA/Hidden.lean`;
  `doc/Proofs/llbca.typ`, § Lifetime contexts, *Definition (self_cover)*). Design and
  preservation plan: `reports/p19-restate.md`.
-/
module

public import BorrowCheck.LLBCA.Hidden
public import BorrowCheck.LLBCA.Proofs.ExtSubtyping.Cut
public import BorrowCheck.BC.Proofs.Subtyping

@[expose] public section

namespace BorrowCheck.LLBCA

@[simp] theorem SelfCover.strip_mutLoan (α : Option Lifetime) (τ : BC.Value) :
    SelfCover.strip (.mutLoan α τ) = SelfCover.strip τ := by
  cases α with
  | none => rfl
  | some _ => rfl

@[simp] theorem SelfCover.strip_shrLoan (α : Option Lifetime) (τ : BC.Value) :
    SelfCover.strip (.shrLoan α τ) = SelfCover.strip τ := by
  cases α with
  | none => rfl
  | some _ => rfl

@[simp] theorem SelfCover.strip_resLoan (α : Option Lifetime) (τ_p τ_c : BC.Value)
    (β : Option Lifetime) (τ_f : BC.Value) :
    SelfCover.strip (.resLoan α τ_p τ_c β τ_f) = SelfCover.strip τ_f := by
  cases α with
  | none =>
    cases β with
    | none => rfl
    | some _ => rfl
  | some _ =>
    cases β with
    | none => rfl
    | some _ => rfl

@[simp] theorem SelfCover.strip_mutLoan_ofOpt (α : Option Lifetime) (τ : BC.Value) :
    SelfCover.strip (.mutLoan (BC.LftVar.ofOpt α) τ) = SelfCover.strip τ := by
  cases α with
  | none => rfl
  | some _ => rfl

@[simp] theorem SelfCover.strip_shrLoan_ofOpt (α : Option Lifetime) (τ : BC.Value) :
    SelfCover.strip (.shrLoan (BC.LftVar.ofOpt α) τ) = SelfCover.strip τ := by
  cases α with
  | none => rfl
  | some _ => rfl

@[simp] theorem SelfCover.strip_resLoan_ofOpt (α : Option Lifetime) (τ_p τ_c : BC.Value)
    (β : Option Lifetime) (τ_f : BC.Value) :
    SelfCover.strip (.resLoan (BC.LftVar.ofOpt α) τ_p τ_c (BC.LftVar.ofOpt β) τ_f) =
      SelfCover.strip τ_f := by
  cases α with
  | none =>
    cases β with
    | none => rfl
    | some _ => rfl
  | some _ =>
    cases β with
    | none => rfl
    | some _ => rfl

@[simp] theorem SelfCover.strip_mutLoan_none (τ : BC.Value) :
    SelfCover.strip (.mutLoan none τ) = SelfCover.strip τ := rfl

@[simp] theorem SelfCover.strip_shrLoan_none (τ : BC.Value) :
    SelfCover.strip (.shrLoan none τ) = SelfCover.strip τ := rfl

/-- A value that is not a loan at free optional lifetimes is its own `strip`. -/
theorem SelfCover.strip_eq_self (τ : BC.Value)
    (h₁ : ∀ (α : Option Lifetime) (σ : BC.Value), τ ≠ .mutLoan α σ)
    (h₂ : ∀ (α : Option Lifetime) (σ : BC.Value), τ ≠ .shrLoan α σ)
    (h₃ : ∀ (α : Option Lifetime) (τ_p τ_c : BC.Value) (β : Option Lifetime)
      (τ_f : BC.Value), τ ≠ .resLoan α τ_p τ_c β τ_f) :
    SelfCover.strip τ = τ := by
  rw [SelfCover.strip.eq_def]
  split
  · exact absurd rfl (h₁ none _)
  · exact absurd rfl (h₁ (some _) _)
  · exact absurd rfl (h₂ none _)
  · exact absurd rfl (h₂ (some _) _)
  · exact absurd rfl (h₃ none _ _ none _)
  · exact absurd rfl (h₃ none _ _ (some _) _)
  · exact absurd rfl (h₃ (some _) _ _ none _)
  · exact absurd rfl (h₃ (some _) _ _ (some _) _)
  · rfl

/-- Induction along `strip`, with the loan lifetimes as free optional lifetimes. -/
theorem SelfCover.strip_induct {motive : BC.Value → Prop}
    (case1 : ∀ (α : Option Lifetime) (τ : BC.Value), motive τ → motive (.mutLoan α τ))
    (case2 : ∀ (α : Option Lifetime) (τ : BC.Value), motive τ → motive (.shrLoan α τ))
    (case3 : ∀ (α : Option Lifetime) (τ_p τ_c : BC.Value) (β : Option Lifetime)
      (τ_f : BC.Value), motive τ_f → motive (.resLoan α τ_p τ_c β τ_f))
    (case4 : ∀ τ : BC.Value,
      (∀ (α : Option Lifetime) (σ : BC.Value), τ ≠ .mutLoan α σ) →
      (∀ (α : Option Lifetime) (σ : BC.Value), τ ≠ .shrLoan α σ) →
      (∀ (α : Option Lifetime) (τ_p τ_c : BC.Value) (β : Option Lifetime) (τ_f : BC.Value),
        τ ≠ .resLoan α τ_p τ_c β τ_f) →
      motive τ)
    (τ : BC.Value) : motive τ := by
  induction τ using SelfCover.strip.induct with
  | case1 τ ih => exact case1 none τ ih
  | case2 a τ ih => exact case1 (some a) τ ih
  | case3 τ ih => exact case2 none τ ih
  | case4 a τ ih => exact case2 (some a) τ ih
  | case5 p c f ih => exact case3 none p c none f ih
  | case6 p c b f ih => exact case3 none p c (some b) f ih
  | case7 a p c f ih => exact case3 (some a) p c none f ih
  | case8 a p c b f ih => exact case3 (some a) p c (some b) f ih
  | case9 τ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ =>
    refine case4 τ ?_ ?_ ?_
    · intro α σ he
      cases α with
      | none => exact h₁ σ he
      | some a => exact h₂ a σ he
    · intro α σ he
      cases α with
      | none => exact h₃ σ he
      | some a => exact h₄ a σ he
    · intro α p c β f he
      cases α with
      | none =>
        cases β with
        | none => exact h₅ p c f he
        | some b => exact h₆ p c b f he
      | some a =>
        cases β with
        | none => exact h₇ a p c f he
        | some b => exact h₈ a p c b f he

/-- The instantiations of the projections of `Π` are live in `Ξ`. -/
def SelfCover.InstLive (Ξ : BC.LftCtx) (Pi : List SelfCover.UProj) : Prop :=
  ∀ {n k : Nat} {ηs : List Lifetime}, .ctorField n k ηs ∈ Pi → ∀ η ∈ ηs, η ∈ Ξ.live

theorem SelfCover.InstLive.tail {Ξ : BC.LftCtx} {Pi Pi' : List SelfCover.UProj}
    {e : SelfCover.UProj} (h : SelfCover.InstLive Ξ Pi) (hPi : Pi = e :: Pi') :
    SelfCover.InstLive Ξ Pi' :=
  fun hm => h (hPi ▸ List.mem_cons_of_mem _ hm)

theorem SelfCover.InstLive.head {Ξ : BC.LftCtx} {Pi Pi' : List SelfCover.UProj} {n k : Nat}
    {ηs : List Lifetime} (h : SelfCover.InstLive Ξ Pi) (hPi : Pi = .ctorField n k ηs :: Pi') :
    ∀ η ∈ ηs, η ∈ Ξ.live :=
  h (hPi ▸ List.mem_cons_self)

/-- `fallback` is monotone in the lifetime context. -/
theorem SelfCover.Fallback.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {τ : BC.Value}
    (hle : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx) (h : SelfCover.Fallback D Δ Γ τ) :
    SelfCover.Fallback D Δ Γ' τ := by
  obtain ⟨τ', Α, Α', hs, hf⟩ := h
  exact ⟨τ', Α, Α', hs.mono hle, hf.mono hle⟩

/-- `covers` is monotone in the lifetime context, when the hidden lifetimes are kept. -/
theorem SelfCover.Covers.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {τ_f τ_c : BC.Value} (hle : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx) (hH : Γ.hidden ⊆ Γ'.hidden)
    (h : SelfCover.Covers D Δ Γ τ_f τ_c) : SelfCover.Covers D Δ Γ' τ_f τ_c := by
  rcases h with hfb | ⟨Pi, k₀, hne, hinst, hk⟩
  · exact .inl (hfb.mono hle)
  · exact .inr ⟨Pi, k₀, hne, fun hmem => (hinst hmem).trans hH, fun k hk' =>
      ⟨(hk k hk').1, fun τ hτ => by
        obtain ⟨Α, hs⟩ := (hk k hk').2 τ hτ
        exact ⟨Α, hs.mono hle⟩⟩⟩

/-- **Kill monotonicity of `self_cover`** (O-kill): `self_cover` survives a weakening of the
    lifetime context that keeps the hidden lifetimes, such as `kill(Γ, Α)` with `Α` disjoint
    from the hidden lifetimes. Plain subtyping and forgettability are monotone
    (`BC.Subtype.mono`, `BC.Forgettable.mono`, Subtype-FnPtr included). -/
theorem Env.SelfCover.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω : Env}
    (hle : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx) (hH : Γ.hidden ⊆ Γ'.hidden)
    (h : Env.SelfCover D Δ Γ Ω) : Env.SelfCover D Δ Γ' Ω := by
  intro i Pi_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c hr hvar i_l Pi_l vis α τ_f τ_s hl hv
  exact (h hr hvar hl hv).mono hle hH

end BorrowCheck.LLBCA

end
