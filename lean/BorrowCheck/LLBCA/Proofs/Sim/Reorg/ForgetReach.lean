module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport
public import BorrowCheck.BC.Proofs.HR.Open
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.WfCtxP2

/-!
# Forgettable-reachable mutable borrows

The decomposition of LLBCα forgettability (`Forgettable`) along the positions it reaches in a
well-formed value, down to the kill-step of Forgettable-MutableBorrow
(the rows of `frozen_kill_steps` below a bottom and in anonymous bindings). The steps are those along which `Forgettable`
recurses, together with the contents that local well-formedness declares forgettable on its
own (bottom contents, cyclic reserved loan contents). Folded values are crossed only when they
have no fold anchor and their hidden lifetimes are live: their fields are then forgettable in
the same context.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The child of a value at a path element that forgettability reaches. -/
def Value.forgetChildAt : Value → PathElem → Option Value
  | .tuple vs, .field i => vs[i]?
  | .box v, .deref => some v
  | .mutBorrow _ _ _ _ _ v, .deref => some v
  | .virtualMutLoan _ _ v _ _, .loan => some v
  | .fakeMutLoan _ v, .loan => some v
  | .shrLoan _ _ _ v, .loan => some v
  | .resLoan _ _ _ _ _ v _ _ _ _ _, .loan => some v
  | .activatedResLoan _ _ _ _ _ v, .loan => some v
  | .activatedResBorrow _ _ _ _ v, .loan => some v
  | .cyclicResLoan _ _ _ _ _ _ _ v, .loan => some v
  | .adt _ _ _ _ _ vs _ none _, .field i => vs[i]?
  | .bot (some v) _, .bot => some v
  | .deadMutBorrow _ _ _ _ _ (some v), .bot => some v
  | .deadShrBorrow _ _ _ (some v), .bot => some v
  | .ifThenElse _ _ v _ _, .ifThenElse => some v
  | _, _ => none

/-- `v.ForgetAlong Π`: every step of `Π` is one that forgettability reaches. -/
def Value.ForgetAlong : Value → PathElems → Prop
  | _, [] => True
  | v, e :: Pi => ∃ c, v.forgetChildAt e = some c ∧ c.ForgetAlong Pi

theorem Value.childAt_of_forgetChildAt {v c : Value} {e : PathElem}
    (h : v.forgetChildAt e = some c) : v.childAt e = some c := by
  cases v with
  | tuple vs =>
      cases e with
      | field i => simpa [Value.forgetChildAt, Value.childAt] using h
      | _ => simp [Value.forgetChildAt] at h
  | box =>
      cases e with
      | deref => simpa [Value.forgetChildAt, Value.childAt] using h
      | _ => simp [Value.forgetChildAt] at h
  | mutBorrow =>
      cases e with
      | deref => simpa [Value.forgetChildAt, Value.childAt] using h
      | _ => simp [Value.forgetChildAt] at h
  | virtualMutLoan =>
      cases e with
      | loan => simpa [Value.forgetChildAt, Value.childAt] using h
      | _ => simp [Value.forgetChildAt] at h
  | fakeMutLoan =>
      cases e with
      | loan => simpa [Value.forgetChildAt, Value.childAt] using h
      | _ => simp [Value.forgetChildAt] at h
  | shrLoan =>
      cases e with
      | loan => simpa [Value.forgetChildAt, Value.childAt] using h
      | _ => simp [Value.forgetChildAt] at h
  | resLoan =>
      cases e with
      | loan => simpa [Value.forgetChildAt, Value.childAt] using h
      | _ => simp [Value.forgetChildAt] at h
  | activatedResLoan =>
      cases e with
      | loan => simpa [Value.forgetChildAt, Value.childAt] using h
      | _ => simp [Value.forgetChildAt] at h
  | activatedResBorrow =>
      cases e with
      | loan => simpa [Value.forgetChildAt, Value.childAt] using h
      | _ => simp [Value.forgetChildAt] at h
  | cyclicResLoan =>
      cases e with
      | loan => simpa [Value.forgetChildAt, Value.childAt] using h
      | _ => simp [Value.forgetChildAt] at h
  | adt T n cons αs τs vs ηs ζ φ =>
      cases ζ with
      | none =>
          cases e with
          | field i => simpa [Value.forgetChildAt, Value.childAt] using h
          | _ => simp [Value.forgetChildAt] at h
      | some => simp [Value.forgetChildAt] at h
  | bot u τ =>
      cases u with
      | some =>
          cases e with
          | bot => simpa [Value.forgetChildAt, Value.childAt] using h
          | _ => simp [Value.forgetChildAt] at h
      | none => simp [Value.forgetChildAt] at h
  | deadMutBorrow _ _ _ _ _ u =>
      cases u with
      | some =>
          cases e with
          | bot => simpa [Value.forgetChildAt, Value.childAt] using h
          | _ => simp [Value.forgetChildAt] at h
      | none => simp [Value.forgetChildAt] at h
  | deadShrBorrow _ _ _ u =>
      cases u with
      | some =>
          cases e with
          | bot => simpa [Value.forgetChildAt, Value.childAt] using h
          | _ => simp [Value.forgetChildAt] at h
      | none => simp [Value.forgetChildAt] at h
  | ifThenElse =>
      cases e with
      | ifThenElse => simpa [Value.forgetChildAt, Value.childAt] using h
      | _ => simp [Value.forgetChildAt] at h
  | _ => simp [Value.forgetChildAt] at h

/-- One forgettability step: the child reached is forgettable in the same context. -/
theorem Forgettable.forgetChild {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α Α' : BC.LftSet} {inside a : Bool} {v c : Value} {e : PathElem}
    (hf : Forgettable D Δ Γ Α inside v) (hc : v.forgetChildAt e = some c)
    (hwf : v.WellFormed D Δ Γ Α' a) (hlive : ∀ η ∈ v.hidden, η ∈ Γ.live) :
    ∃ Α'' inside', Forgettable D Δ Γ Α'' inside' c := by
  cases v with
  | tuple vs =>
      cases e with
      | field k =>
          simp only [Value.forgetChildAt] at hc
          obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          cases hf with
          | tuple hv hall =>
              cases hv
              exact ⟨_, _, hall k hk⟩
          | _ => simp_all
      | _ => simp [Value.forgetChildAt] at hc
  | box d =>
      cases e with
      | deref =>
          simp only [Value.forgetChildAt, Option.some.injEq] at hc
          subst hc
          cases hf with
          | box hv hi =>
              cases hv
              exact ⟨_, _, hi⟩
          | _ => simp_all
      | _ => simp [Value.forgetChildAt] at hc
  | mutBorrow ℓ α₀ α τ_p_0 τ_p d =>
      cases e with
      | deref =>
          simp only [Value.forgetChildAt, Option.some.injEq] at hc
          subst hc
          cases hf with
          | mutBorrow hv hsub hi =>
              cases hv
              exact ⟨_, _, hi⟩
          | _ => simp_all
      | _ => simp [Value.forgetChildAt] at hc
  | virtualMutLoan α₀ α d τ_f τs =>
      cases e with
      | loan =>
          simp only [Value.forgetChildAt, Option.some.injEq] at hc
          subst hc
          cases hf with
          | virtualMutLoan hv hbc hi =>
              cases hv
              exact ⟨_, _, hi⟩
          | _ => simp_all
      | _ => simp [Value.forgetChildAt] at hc
  | fakeMutLoan α d =>
      cases e with
      | loan =>
          simp only [Value.forgetChildAt, Option.some.injEq] at hc
          subst hc
          cases hf with
          | fakeMutLoan hv hallow hi =>
              cases hv
              exact ⟨_, _, hi⟩
          | _ => simp_all
      | _ => simp [Value.forgetChildAt] at hc
  | shrLoan vis ℓ α d =>
      cases e with
      | loan =>
          simp only [Value.forgetChildAt, Option.some.injEq] at hc
          subst hc
          cases hf with
          | shrLoan hv hallow hi =>
              cases hv
              exact ⟨_, _, hi⟩
          | _ => simp_all
      | _ => simp [Value.forgetChildAt] at hc
  | resLoan res ℓ α₀ α τ_p d vis β₀ β τ_f τs =>
      cases e with
      | loan =>
          simp only [Value.forgetChildAt, Option.some.injEq] at hc
          subst hc
          cases hf with
          | resLoan hv hsub hi hbc =>
              cases hv
              exact ⟨_, _, hi⟩
          | _ => simp_all
      | _ => simp [Value.forgetChildAt] at hc
  | activatedResLoan α τ_p τ_c β τ_f d =>
      cases e with
      | loan =>
          simp only [Value.forgetChildAt, Option.some.injEq] at hc
          subst hc
          cases hf with
          | activatedResLoan hv hbc hi =>
              cases hv
              exact ⟨_, _, hi⟩
          | _ => simp_all
      | _ => simp [Value.forgetChildAt] at hc
  | activatedResBorrow α τ_p β τ_f d =>
      cases e with
      | loan =>
          simp only [Value.forgetChildAt, Option.some.injEq] at hc
          subst hc
          cases hf with
          | activatedResBorrow hv hbc hi =>
              cases hv
              exact ⟨_, _, hi⟩
          | _ => simp_all
      | _ => simp [Value.forgetChildAt] at hc
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs d =>
      cases e with
      | loan =>
          simp only [Value.forgetChildAt, Option.some.injEq] at hc
          subst hc
          obtain ⟨-, -, -, -, hfd, -⟩ := hwf
          exact ⟨_, _, hfd⟩
      | _ => simp [Value.forgetChildAt] at hc
  | adt T n cons αs τs vs ηs ζ φ =>
      cases ζ with
      | none =>
          cases e with
          | field k =>
              simp only [Value.forgetChildAt] at hc
              obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hc
              cases hf with
              | adt hv hd hc' hlenτ hn hlenvs hclause hΓh hfields =>
                  cases hv
                  subst hΓh
                  have hΓ : Γ.extend ηs [] = Γ := BC.LftCtx.extend_nil_of_live
                    (fun x hx => hlive x (by simp [Value.hidden, hx]))
                  have h := hfields k hk
                  simp only [Option.toList_none, List.flatMap_nil, hΓ] at h
                  exact ⟨_, _, h⟩
              | _ => simp_all
          | _ => simp [Value.forgetChildAt] at hc
      | some => simp [Value.forgetChildAt] at hc
  | bot u τ =>
      cases u with
      | some d =>
          cases e with
          | bot =>
              simp only [Value.forgetChildAt, Option.some.injEq] at hc
              subst hc
              exact ⟨_, _, hwf.1⟩
          | _ => simp [Value.forgetChildAt] at hc
      | none => simp [Value.forgetChildAt] at hc
  | deadMutBorrow _ _ _ _ _ u =>
      cases u with
      | some d =>
          cases e with
          | bot =>
              simp only [Value.forgetChildAt, Option.some.injEq] at hc
              subst hc
              obtain ⟨-, -, -, -, -, -, -, hfd, -⟩ := hwf
              exact ⟨_, _, hfd⟩
          | _ => simp [Value.forgetChildAt] at hc
      | none => simp [Value.forgetChildAt] at hc
  | deadShrBorrow _ _ _ u =>
      cases u with
      | some d =>
          cases e with
          | bot =>
              simp only [Value.forgetChildAt, Option.some.injEq] at hc
              subst hc
              obtain ⟨-, -, -, -, hfd, -⟩ := hwf
              exact ⟨_, _, hfd⟩
          | _ => simp [Value.forgetChildAt] at hc
      | none => simp [Value.forgetChildAt] at hc
  | ifThenElse sym b d τ_i_0 τ =>
      cases e with
      | ifThenElse =>
          simp only [Value.forgetChildAt, Option.some.injEq] at hc
          subst hc
          cases hf with
          | ifThenElse hv hi hbc =>
              cases hv
              exact ⟨_, _, hi⟩
          | _ => simp_all
      | _ => simp [Value.forgetChildAt] at hc
  | _ => simp [Value.forgetChildAt] at hc

/-- **Forgettability decomposition.** A mutable borrow reached from a forgettable well-formed
    value along forgettability steps has its content typed at its promise once its current
    lifetime is killed (Forgettable-MutableBorrow). -/
theorem Forgettable.forgetAlong_mutBorrow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hD : D.WellFormed) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} :
    ∀ {P : PathElems} {v : Value} {Α Α' : BC.LftSet} {inside a : Bool},
    Forgettable D Δ Γ Α inside v → v.WellFormed D Δ Γ Α' a →
    (∀ η ∈ v.hidden, η ∈ Γ.live) → v.ForgetAlong P →
    Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    BC.Subtype D Δ.toBC (Γ.killOpt α) ∅ w.toBC τ_p
  | [], v, Α, Α', inside, a, hf, _, _, _, hr => by
      have hv := Read.det hr (.base rfl rfl)
      subst hv
      cases hf with
      | mutBorrow hv hsub hi =>
          cases hv
          exact hsub
      | _ => simp_all
  | e :: P, v, Α, Α', inside, a, hf, hwf, hlive, hP, hr => by
      obtain ⟨c, hc, hcP⟩ := hP
      have hch := Value.childAt_of_forgetChildAt hc
      obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr
      rw [hch] at hd
      cases hd
      have hr1 : Read v [e] c := Read.cons_iff.mpr ⟨c, hch, .base rfl rfl⟩
      obtain ⟨Α'', inside', hfc⟩ := hf.forgetChild hc hwf hlive
      exact Forgettable.forgetAlong_mutBorrow hD hfc (hwf.read_at hr1)
        (fun η hη => hlive η (hr1.hidden_subset η hη)) hcP hrd

theorem Value.childAt_of_forgetSourceAt {v c : Value} {e : PathElem}
    (h : v.forgetSourceAt e = some c) : v.childAt e = some c := by
  cases v with
  | bot u τ =>
      cases u with
      | some =>
          cases e with
          | bot => simpa [Value.forgetSourceAt, Value.childAt] using h
          | _ => simp [Value.forgetSourceAt] at h
      | none => simp [Value.forgetSourceAt] at h
  | deadMutBorrow _ _ _ _ _ u =>
      cases u with
      | some =>
          cases e with
          | bot => simpa [Value.forgetSourceAt, Value.childAt] using h
          | _ => simp [Value.forgetSourceAt] at h
      | none => simp [Value.forgetSourceAt] at h
  | deadShrBorrow _ _ _ u =>
      cases u with
      | some =>
          cases e with
          | bot => simpa [Value.forgetSourceAt, Value.childAt] using h
          | _ => simp [Value.forgetSourceAt] at h
      | none => simp [Value.forgetSourceAt] at h
  | cyclicResLoan =>
      cases e with
      | loan => simpa [Value.forgetSourceAt, Value.childAt] using h
      | _ => simp [Value.forgetSourceAt] at h
  | virtualMutLoan =>
      cases e with
      | loan => simpa [Value.forgetSourceAt, Value.childAt] using h
      | _ => simp [Value.forgetSourceAt] at h
  | resLoan res =>
      cases res with
      | false =>
          cases e with
          | loan => simpa [Value.forgetSourceAt, Value.childAt] using h
          | _ => simp [Value.forgetSourceAt] at h
      | true => simp [Value.forgetSourceAt] at h
  | _ => simp [Value.forgetSourceAt] at h

/-- The content at a forgettability source is forgettable (local well-formedness). -/
theorem Value.WellFormed.forgetSource {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {a : Bool} {v c : Value} {e : PathElem}
    (hwf : v.WellFormed D Δ Γ Α a) (hc : v.forgetSourceAt e = some c) :
    ∃ Α' inside, Forgettable D Δ Γ Α' inside c := by
  cases v with
  | bot u τ =>
      cases u with
      | some d =>
          cases e with
          | bot =>
              simp only [Value.forgetSourceAt, Option.some.injEq] at hc
              subst hc
              exact ⟨_, _, hwf.1⟩
          | _ => simp [Value.forgetSourceAt] at hc
      | none => simp [Value.forgetSourceAt] at hc
  | deadMutBorrow _ _ _ _ _ u =>
      cases u with
      | some d =>
          cases e with
          | bot =>
              simp only [Value.forgetSourceAt, Option.some.injEq] at hc
              subst hc
              obtain ⟨-, -, -, -, -, -, -, hfd, -⟩ := hwf
              exact ⟨_, _, hfd⟩
          | _ => simp [Value.forgetSourceAt] at hc
      | none => simp [Value.forgetSourceAt] at hc
  | deadShrBorrow _ _ _ u =>
      cases u with
      | some d =>
          cases e with
          | bot =>
              simp only [Value.forgetSourceAt, Option.some.injEq] at hc
              subst hc
              obtain ⟨-, -, -, -, hfd, -⟩ := hwf
              exact ⟨_, _, hfd⟩
          | _ => simp [Value.forgetSourceAt] at hc
      | none => simp [Value.forgetSourceAt] at hc
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs d =>
      cases e with
      | loan =>
          simp only [Value.forgetSourceAt, Option.some.injEq] at hc
          subst hc
          obtain ⟨-, -, -, -, hfd, -⟩ := hwf
          exact ⟨_, _, hfd⟩
      | _ => simp [Value.forgetSourceAt] at hc
  | virtualMutLoan α₀ α d τ_f τs =>
      cases e with
      | loan =>
          simp only [Value.forgetSourceAt, Option.some.injEq] at hc
          subst hc
          obtain ⟨-, -, -, -, hfd, -⟩ := hwf
          exact ⟨_, _, hfd⟩
      | _ => simp [Value.forgetSourceAt] at hc
  | resLoan res ℓ α₀ α τ_p d vis β₀ β τ_f τs =>
      cases res with
      | false =>
          cases e with
          | loan =>
              simp only [Value.forgetSourceAt, Option.some.injEq] at hc
              subst hc
              obtain ⟨-, -, -, -, -, -, -, hres, -⟩ := hwf
              exact ⟨_, _, (hres rfl).2.2⟩
          | _ => simp [Value.forgetSourceAt] at hc
      | true => simp [Value.forgetSourceAt] at hc
  | _ => simp [Value.forgetSourceAt] at hc

/-- `π` is reached by forgettability: from an anonymous binding, or from a forgettability
    source, along forgettability steps. -/
def Env.ForgetRoute (Ω : Env) (π : Path) : Prop :=
  ∃ b root, Ω.bindings[π.pos]? = some (b, root) ∧
    ((b = .anon ∧ root.ForgetAlong π.projs) ∨
      ∃ P₁ e P₂ y c, π.projs = P₁ ++ e :: P₂ ∧ Read root P₁ y ∧ y.forgetSourceAt e = some c ∧
        c.ForgetAlong P₂)

/-- **Rows below a bottom, in forgettable contents and in anonymous bindings.** A mutable
    borrow reached by forgettability keeps its kill-step in `Env.hctx Γ Ω`. -/
theorem Env.ForgetRoute.mutBorrow_kill {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {allowDead : Bool} {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hwf : Ω.WellFormed D Δ Γ allowDead)
    (hanon : Env.AnonDroppable D Δ (Env.hctx Γ Ω) Ω)
    (hroute : Ω.ForgetRoute π) (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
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
    exact Forgettable.forgetAlong_mutBorrow hD (hanon (List.mem_of_getElem? hget) rfl) hwr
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
    exact Forgettable.forgetAlong_mutBorrow hD hfc hwc (hlive hrc) hcP hrd'

theorem Value.upToFoldedChildAt_of_forgetSourceAt {v c : Value} {e : PathElem}
    (h : v.forgetSourceAt e = some c) : v.upToFoldedChildAt e = none := by
  cases v with
  | bot u τ =>
      cases u with
      | some =>
          cases e with
          | bot => rfl
          | _ => simp [Value.forgetSourceAt] at h
      | none => simp [Value.forgetSourceAt] at h
  | deadMutBorrow _ _ _ _ _ u =>
      cases u with
      | some =>
          cases e with
          | bot => rfl
          | _ => simp [Value.forgetSourceAt] at h
      | none => simp [Value.forgetSourceAt] at h
  | deadShrBorrow _ _ _ u =>
      cases u with
      | some =>
          cases e with
          | bot => rfl
          | _ => simp [Value.forgetSourceAt] at h
      | none => simp [Value.forgetSourceAt] at h
  | cyclicResLoan =>
      cases e with
      | loan => rfl
      | _ => simp [Value.forgetSourceAt] at h
  | virtualMutLoan =>
      cases e with
      | loan => rfl
      | _ => simp [Value.forgetSourceAt] at h
  | resLoan res =>
      cases res with
      | false =>
          cases e with
          | loan => rfl
          | _ => simp [Value.forgetSourceAt] at h
      | true => simp [Value.forgetSourceAt] at h
  | _ => simp [Value.forgetSourceAt] at h

/-- A path reached by forgettability is not visible up to folded values. -/
theorem Env.ForgetRoute.not_visiblePathUpToFolded {Ω : Env} {π : Path}
    (hroute : Ω.ForgetRoute π) : ¬ Ω.VisiblePathUpToFolded π := by
  rintro ⟨x, v, hget', hvis⟩
  obtain ⟨b, root, hget, hroute⟩ := hroute
  rw [hget] at hget'
  simp only [Option.some.injEq, Prod.mk.injEq] at hget'
  obtain ⟨rfl, rfl⟩ := hget'
  rcases hroute with ⟨hb, -⟩ | ⟨P₁, e, P₂, y, c, hP, hy, hc, -⟩
  · cases hb
  · rw [hP] at hvis
    obtain ⟨-, hvy⟩ := (hy.visibleAlongUpToFolded_append (e :: P₂)).mp hvis
    obtain ⟨c', hc', -⟩ := Value.visibleAlongUpToFolded_cons.mp hvy
    rw [Value.upToFoldedChildAt_of_forgetSourceAt hc] at hc'
    cases hc'

/-- A path inside a folded value not hiding `α₀` is visible up to folded values. -/
theorem Env.InsideFoldedNotHiding.visiblePathUpToFolded {Ω : Env} {π : Path} {α₀ : Lifetime}
    (h : Ω.InsideFoldedNotHiding π α₀) : Ω.VisiblePathUpToFolded π := by
  obtain ⟨π_f, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hprojs, hvf, hrf, -, hk, hS⟩ := h
  have hπ : π = π_f ++ (.field k :: S) := by
    obtain ⟨p, P⟩ := π
    obtain ⟨p_f, P_f⟩ := π_f
    simp only at hpos hprojs
    subst hpos hprojs
    rfl
  rw [hπ]
  refine (hrf.visiblePathUpToFolded_append _).mpr ⟨hvf, ?_⟩
  exact Value.visibleAlongUpToFolded_cons.mpr ⟨υ, by simpa [Value.upToFoldedChildAt] using hk,
    hS.upToFolded⟩

/-! ### Covering by forgettability (`Value.HardCovered.forgettable`) -/

/-- A forgettable value is covered by endable sources, through the forgettability of its BC
    view. -/
theorem Forgettable.hardCovered {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh Γwf : BC.LftCtx}
    {Α Αwf : BC.LftSet} {inside allowDead : Bool} {v : Value}
    (hf : Forgettable D Δ Γh Α inside v) (hwf : v.WellFormed D Δ Γwf Αwf allowDead) :
    v.HardCovered D Δ Γh :=
  .forgettable (hf.toBC hwf)

/-- The content of a forgettability source (a `⊥`, a cyclic reserved loan, a virtual mutable
    loan, a reserved loan no longer reserved) is covered by endable sources. -/
theorem Value.WellFormed.forgetSource_hardCovered {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γh : BC.LftCtx} {Α : BC.LftSet} {a : Bool} {v c : Value} {e : PathElem}
    (hD : D.WellFormed) (hwf : v.WellFormed D Δ Γh Α a) (hc : v.forgetSourceAt e = some c) :
    c.HardCovered D Δ Γh := by
  obtain ⟨Α', inside, hfc⟩ := hwf.forgetSource hc
  obtain ⟨Αc, hwc⟩ := hwf.read (Read.cons_iff.mpr
    ⟨c, Value.childAt_of_forgetSourceAt hc, .base rfl rfl⟩) hD
  exact hfc.hardCovered hwc

/-- A node whose children are each covered, or the content of a forgettability source, is
    covered when its head is live. -/
theorem Value.HardCovered.node_forgetSource {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γh : BC.LftCtx} {Α : BC.LftSet} {a : Bool} {v : Value}
    (hD : D.WellFormed) (hwf : v.WellFormed D Δ Γh Α a) (hh : v.HardHeadLive Γh)
    (hch : ∀ e c, v.childAt e = some c → v.forgetSourceAt e = none → c.HardCovered D Δ Γh) :
    v.HardCovered D Δ Γh := by
  refine .node hh fun e c hc => ?_
  cases hs : v.forgetSourceAt e with
  | none => exact hch e c hc hs
  | some c' =>
      have := Value.childAt_of_forgetSourceAt hs
      rw [hc] at this
      cases this
      exact hwf.forgetSource_hardCovered hD hs

end BorrowCheck.LLBCA
