module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ForgetReach

/-!
# Forgettability routes through pinned and cyclic contents (round m21, origin (c2))

`Env.ForgetRoute` follows the forgettability steps of `Value.forgetChildAt`. LLBCα
Forgettable-PinnedMutableBorrow and Forgettable-CyclicMutableBorrow also descend into the
content of a pinned or cyclic mutable borrow, so a mutable borrow reached through such contents
from a forgettability source (or an anonymous binding) still has its kill-form
(`Env.ForgetRouteM21.mutBorrow_kill`). This narrows origin (c2) of the moving rest
(`Env.FormedAtM21`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- One forgettability step, also through the content of a pinned or cyclic mutable borrow. -/
def Value.ForgetStepM21 (v : Value) (e : PathElem) (c : Value) : Prop :=
  v.forgetChildAt e = some c ∨
    (e = .deref ∧ ∃ ℓ α₀ β τ_p_0 τ_p τ_c, v = .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c c) ∨
    (e = .cycle ∧ ∃ ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c,
      v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c)

/-- `v.ForgetAlongM21 Π`: every step of `Π` is a `Value.ForgetStepM21`. -/
def Value.ForgetAlongM21 : Value → PathElems → Prop
  | _, [] => True
  | v, e :: P => ∃ c, v.ForgetStepM21 e c ∧ c.ForgetAlongM21 P

theorem Value.ForgetAlong.toM21 : ∀ {P : PathElems} {v : Value}, v.ForgetAlong P →
    v.ForgetAlongM21 P
  | [], _, _ => trivial
  | _ :: _, _, ⟨c, hc, hP⟩ => ⟨c, .inl hc, Value.ForgetAlong.toM21 hP⟩

theorem Value.ForgetStepM21.childAt {v c : Value} {e : PathElem} (h : v.ForgetStepM21 e c) :
    v.childAt e = some c := by
  rcases h with h | ⟨rfl, ℓ, α₀, β, τ_p_0, τ_p, τ_c, rfl⟩ | ⟨rfl, ℓ, Α_c, α, τ_p_0, τ_p, τ_c_0, τ_c, rfl⟩
  · exact Value.childAt_of_forgetChildAt h
  · rfl
  · rfl

/-- Forgettability descends along one `Value.ForgetStepM21`. -/
theorem Forgettable.forgetStepM21 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α Α' : BC.LftSet} {inside a : Bool} {v c : Value} {e : PathElem}
    (hf : Forgettable D Δ Γ Α inside v) (hc : v.ForgetStepM21 e c)
    (hwf : v.WellFormed D Δ Γ Α' a) (hlive : ∀ η ∈ v.hidden, η ∈ Γ.live) :
    ∃ Α'' inside', Forgettable D Δ Γ Α'' inside' c := by
  rcases hc with hc | ⟨-, ℓ, α₀, β, τ_p_0, τ_p, τ_c, rfl⟩ | ⟨-, ℓ, Α_c, α, τ_p_0, τ_p, τ_c_0, τ_c, rfl⟩
  · exact hf.forgetChild hc hwf hlive
  · cases hf with
    | pinnedMutBorrow hv _ hi =>
        cases hv
        exact ⟨_, _, hi⟩
    | _ => simp_all
  · cases hf with
    | cyclicMutBorrow hv _ hi =>
        cases hv
        exact ⟨_, _, hi⟩
    | _ => simp_all

/-- `Forgettable.forgetAlong_mutBorrow` along `Value.ForgetAlongM21`. -/
theorem Forgettable.forgetAlongM21_mutBorrow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hD : D.WellFormed) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} :
    ∀ {P : PathElems} {v : Value} {Α Α' : BC.LftSet} {inside a : Bool},
    Forgettable D Δ Γ Α inside v → v.WellFormed D Δ Γ Α' a →
    (∀ η ∈ v.hidden, η ∈ Γ.live) → v.ForgetAlongM21 P →
    Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    BC.Subtype D Δ.toBC (Γ.killOpt α) ∅ w.toBC τ_p
  | [], _, _, _, _, _, hf, hwf, hlive, _, hr =>
      Forgettable.forgetAlong_mutBorrow (P := []) hD hf hwf hlive trivial hr
  | e :: P, v, Α, Α', inside, a, hf, hwf, hlive, hP, hr => by
      obtain ⟨c, hc, hcP⟩ := hP
      have hch := hc.childAt
      obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr
      rw [hch] at hd
      cases hd
      have hr1 : Read v [e] c := Read.cons_iff.mpr ⟨c, hch, .base rfl rfl⟩
      obtain ⟨Α'', inside', hfc⟩ := hf.forgetStepM21 hc hwf hlive
      exact Forgettable.forgetAlongM21_mutBorrow hD hfc (hwf.read_at hr1)
        (fun η hη => hlive η (hr1.hidden_subset η hη)) hcP hrd

/-- `Env.ForgetRoute` along `Value.ForgetAlongM21`: from an anonymous binding, or from a
    forgettability source, through forgettability steps and pinned or cyclic contents. -/
def Env.ForgetRouteM21 (Ω : Env) (π : Path) : Prop :=
  ∃ b root, Ω.bindings[π.pos]? = some (b, root) ∧
    ((b = .anon ∧ root.ForgetAlongM21 π.projs) ∨
      ∃ P₁ e P₂ y c, π.projs = P₁ ++ e :: P₂ ∧ Read root P₁ y ∧ y.forgetSourceAt e = some c ∧
        c.ForgetAlongM21 P₂)

theorem Env.ForgetRoute.toM21 {Ω : Env} {π : Path} (h : Ω.ForgetRoute π) : Ω.ForgetRouteM21 π := by
  obtain ⟨b, root, hget, h⟩ := h
  rcases h with ⟨hb, hP⟩ | ⟨P₁, e, P₂, y, c, hP, hy, hc, hcP⟩
  · exact ⟨b, root, hget, .inl ⟨hb, hP.toM21⟩⟩
  · exact ⟨b, root, hget, .inr ⟨P₁, e, P₂, y, c, hP, hy, hc, hcP.toM21⟩⟩

/-- **A mutable borrow reached by `Env.ForgetRouteM21` keeps its kill-step** in `Env.hctx Γ Ω`
    (`Env.ForgetRoute.mutBorrow_kill` through pinned and cyclic contents). -/
theorem Env.ForgetRouteM21.mutBorrow_kill {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {allowDead : Bool} {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hwf : Ω.WellFormed D Δ Γ allowDead)
    (hanon : Env.AnonDroppable D Δ (Env.hctx Γ Ω) Ω)
    (hroute : Ω.ForgetRouteM21 π) (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt α) ∅ w.toBC τ_p := by
  have hD := hwf.declsWf
  obtain ⟨b, root, hget, hroute⟩ := hroute
  have hl : Ω.lookup π.pos = some root := by
    simp [Env.lookup, hget]
  have hrd : Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    cases hr with
    | base hl' hrd =>
        rw [hl] at hl'
        cases hl'
        exact hrd
  have hlive : ∀ {P : PathElems} {x : Value}, Read root P x →
      ∀ η ∈ x.hidden, η ∈ (Env.hctx Γ Ω).live := fun {P} {x} hx η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr
      (Or.inr (EnvRead.hidden_subset (π := ⟨π.pos, P⟩) (.base hl hx) η hη))
  rcases hroute with ⟨rfl, hP⟩ | ⟨P₁, e, P₂, y, c, hP, hy, hc, hcP⟩
  · obtain ⟨Α, hwr⟩ := hwf.wellFormed_read_hctx (π := ⟨π.pos, []⟩) (.base hl (.base rfl rfl))
    exact Forgettable.forgetAlongM21_mutBorrow hD (hanon (List.mem_of_getElem? hget) rfl) hwr
      (hlive (.base rfl rfl)) hP hrd
  · rw [hP] at hrd
    obtain ⟨y', hy', hrest⟩ := Read.split hrd
    obtain rfl := Read.det hy' hy
    obtain ⟨d, hd, hrd'⟩ := Read.cons_iff.mp hrest
    rw [Value.childAt_of_forgetSourceAt hc] at hd
    cases hd
    obtain ⟨Α, hwy⟩ := hwf.wellFormed_read_hctx (π := ⟨π.pos, P₁⟩) (.base hl hy)
    obtain ⟨Α', inside, hfc⟩ := hwy.forgetSource hc
    have hrc : Read root (P₁ ++ [e]) c :=
      Read.append hy (Read.cons_iff.mpr ⟨c, Value.childAt_of_forgetSourceAt hc, .base rfl rfl⟩)
    obtain ⟨Α'', hwc⟩ := hwf.wellFormed_read_hctx (π := ⟨π.pos, P₁ ++ [e]⟩) (.base hl hrc)
    exact Forgettable.forgetAlongM21_mutBorrow hD hfc hwc (hlive hrc) hcP hrd'

end BorrowCheck.LLBCA

end
