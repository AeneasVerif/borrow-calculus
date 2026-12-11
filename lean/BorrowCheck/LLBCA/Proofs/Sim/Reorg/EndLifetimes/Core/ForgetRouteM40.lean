module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.ForgetRouteM21
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Stage7Env

/-!
# Forgettability routes through every fold (round m40, labels L2′/L3′)

`Env.ForgetRouteM38` follows the fields of a fold only when its anchor is not live. Forgettable-Adt
types the fields of a fold with anchor `ζ` and hidden list `η⃗` in `Γ ∪ {η⃗, ζ ≤ η⃗}`. In the
hidden extension `Γ^Ω` the `η⃗` are live, and every anchor pair `ζ ≤ η` of `Ω` whose anchor is live
or hidden is a constraint (`Env.hctxAnchors`, which collects the folds of `Ω` also below bottoms
and dead borrows). So that context is `Γ^Ω` itself, whether the anchor is live or not
(`BC.LftCtx.extend_anchor_m40`), and forgettability descends into the fields of every fold. Of the
children of a value, only a `var` payload is left off the route. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- `Γ ∪ {η⃗, ζ ≤ η⃗}` is `Γ` when the `η⃗` are live in `Γ` and, if `ζ` is live, the pairs
    `ζ ≤ η` are constraints of `Γ`. -/
theorem BC.LftCtx.extend_anchor_m40 {Γ : BC.LftCtx} {ηs : List Lifetime} {z : Lifetime}
    (hη : ∀ x ∈ ηs, x ∈ Γ.live)
    (hc : z ∈ Γ.live → ∀ η ∈ ηs, (⟨z, η⟩ : BC.LftConstraint) ∈ Γ.constraints) :
    Γ.extend ηs (ηs.map fun η => (⟨some z, some η⟩ : BC.LftOptConstraint)) = Γ := by
  by_cases hz : z ∈ Γ.live
  · have hsub := hc hz
    obtain ⟨live, frozen, constraints, fl, lv⟩ := Γ
    simp only at hη hz hsub
    have hlive : live ∪ ηs.toFinset = live :=
      Finset.union_eq_left.mpr fun x hx => hη x (List.mem_toFinset.mp hx)
    have hadd : ((ηs.map (BC.LftConstraint.mk z)).toFinset.filter
        fun x => x.shorter ∈ live ∧ x.longer ∈ live) ⊆ constraints := by
      intro c hc
      simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map] at hc
      obtain ⟨⟨η, hηm, rfl⟩, -⟩ := hc
      exact hsub η hηm
    simp only [BC.LftCtx.extend, BC.LftCtx.kill]
    simp [hlive, hz, BC.LftLive, Finset.union_eq_left.mpr hadd]
    refine ⟨fun _ _ y hy hn => absurd (hη y hy) hn, fun _ _ y hy hn => absurd (hη y hy) hn,
      fun _ _ y hy hn => absurd (hη y hy) hn⟩
  · exact BC.LftCtx.extend_anchorDead_m38 hη hz

/-- One forgettability step: a `Value.ForgetStepM21`, or a field of any fold. -/
def Value.ForgetStepM40 (v : Value) (e : PathElem) (c : Value) : Prop :=
  v.ForgetStepM21 e c ∨
    ∃ (T : String) (n : Nat) (cons : Bool) (αs : Option AdtHeader) (τs : List BC.Ty)
      (vs : List Value) (ηs : List Lifetime) (z : Lifetime) (φ : Bool) (i : Nat),
      v = .adt T n cons αs τs vs ηs (some z) φ ∧ e = .field i ∧ vs[i]? = some c

/-- `v.ForgetAlongM40 Π`: every step of `Π` is a `Value.ForgetStepM40`. -/
def Value.ForgetAlongM40 : Value → PathElems → Prop
  | _, [] => True
  | v, e :: P => ∃ c, v.ForgetStepM40 e c ∧ c.ForgetAlongM40 P

theorem Value.ForgetAlongM21.toM40 : ∀ {P : PathElems} {v : Value},
    v.ForgetAlongM21 P → v.ForgetAlongM40 P
  | [], _, _ => trivial
  | _ :: _, _, ⟨c, hc, hP⟩ => ⟨c, .inl hc, Value.ForgetAlongM21.toM40 hP⟩

theorem Value.ForgetStepM40.childAt {v c : Value} {e : PathElem}
    (h : v.ForgetStepM40 e c) : v.childAt e = some c := by
  rcases h with h | ⟨T, n, cons, αs, τs, vs, ηs, z, φ, i, rfl, rfl, hi⟩
  · exact h.childAt
  · simpa [Value.childAt] using hi

/-- The anchor pairs of the folds of `v` with a live anchor are constraints of `Γ`. -/
def Value.AnchorsInM40 (Γ : BC.LftCtx) (v : Value) : Prop :=
  ∀ ηs z, (ηs, some z) ∈ v.folds → z ∈ Γ.live → ∀ η ∈ ηs,
    (⟨z, η⟩ : BC.LftConstraint) ∈ Γ.constraints

theorem Value.AnchorsInM40.read {Γ : BC.LftCtx} {v r : Value} {P : PathElems}
    (h : v.AnchorsInM40 Γ) (hr : Read v P r) : r.AnchorsInM40 Γ :=
  fun ηs z hf => h ηs z (Read.folds_subset hr _ hf)

/-- Forgettability descends along one `Value.ForgetStepM40`. -/
theorem Forgettable.forgetStepM40 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α Α' : BC.LftSet} {inside a : Bool} {v c : Value} {e : PathElem}
    (hf : Forgettable D Δ Γ Α inside v) (hc : v.ForgetStepM40 e c)
    (hwf : v.WellFormed D Δ Γ Α' a) (hlive : ∀ η ∈ v.hidden, η ∈ Γ.live)
    (hanc : v.AnchorsInM40 Γ) :
    ∃ Α'' inside', Forgettable D Δ Γ Α'' inside' c := by
  rcases hc with hc | ⟨T, n, cons, αs, τs, vs, ηs, z, φ, i, rfl, rfl, hi⟩
  · exact hf.forgetStepM21 hc hwf hlive
  · obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hi
    cases hf with
    | adt hv hd hc' hlenτ hn hlenvs hclause hΓh hfields =>
        cases hv
        subst hΓh
        have hΓ := BC.LftCtx.extend_anchor_m40 (Γ := Γ) (ηs := ηs) (z := z)
          (fun x hx => hlive x (by simp [Value.hidden, hx]))
          (hanc ηs z (by simp [Value.folds]))
        have h := hfields i hk
        simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          hΓ] at h
        exact ⟨_, _, h⟩
    | _ => simp_all

/-- `Forgettable.forgetAlongM21_mutBorrow` along `Value.ForgetAlongM40`. -/
theorem Forgettable.forgetAlongM40_mutBorrow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (hD : D.WellFormed) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} :
    ∀ {P : PathElems} {v : Value} {Α Α' : BC.LftSet} {inside a : Bool},
    Forgettable D Δ Γ Α inside v → v.WellFormed D Δ Γ Α' a →
    (∀ η ∈ v.hidden, η ∈ Γ.live) → v.AnchorsInM40 Γ → v.ForgetAlongM40 P →
    Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    BC.Subtype D Δ.toBC (Γ.killOpt α) ∅ w.toBC τ_p
  | [], _, _, _, _, _, hf, hwf, hlive, _, _, hr =>
      Forgettable.forgetAlong_mutBorrow (P := []) hD hf hwf hlive trivial hr
  | e :: P, v, Α, Α', inside, a, hf, hwf, hlive, hanc, hP, hr => by
      obtain ⟨c, hc, hcP⟩ := hP
      have hch := hc.childAt
      obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr
      rw [hch] at hd
      cases hd
      have hr1 : Read v [e] c := Read.cons_iff.mpr ⟨c, hch, .base rfl rfl⟩
      obtain ⟨Α'', inside', hfc⟩ := hf.forgetStepM40 hc hwf hlive hanc
      exact Forgettable.forgetAlongM40_mutBorrow hD hfc (hwf.read_at hr1)
        (fun η hη => hlive η (hr1.hidden_subset η hη)) (hanc.read hr1) hcP hrd

/-- Proof-only (m40): **forgettability routes through every fold**: from an anonymous binding, or
    from a forgettability source, along `Value.ForgetAlongM40` (every child step but a `var`
    payload). ⊇ `Env.ForgetRouteM21`. -/
def Env.ForgetRouteM40 (Ω : Env) (π : Path) : Prop :=
  ∃ b root, Ω.bindings[π.pos]? = some (b, root) ∧
    ((b = .anon ∧ root.ForgetAlongM40 π.projs) ∨
      ∃ P₁ e P₂ y c, π.projs = P₁ ++ e :: P₂ ∧ Read root P₁ y ∧ y.forgetSourceAt e = some c ∧
        c.ForgetAlongM40 P₂)

theorem Env.ForgetRouteM21.toM40 {Ω : Env} {π : Path} (h : Ω.ForgetRouteM21 π) :
    Ω.ForgetRouteM40 π := by
  obtain ⟨b, root, hget, h⟩ := h
  rcases h with ⟨hb, hP⟩ | ⟨P₁, e, P₂, y, c, hP, hy, hc, hcP⟩
  · exact ⟨b, root, hget, .inl ⟨hb, hP.toM40⟩⟩
  · exact ⟨b, root, hget, .inr ⟨P₁, e, P₂, y, c, hP, hy, hc, hcP.toM40⟩⟩

/-- The folds of a binding have their live-anchored pairs in `Γ^Ω`. -/
theorem Env.anchorsIn_hctx_m40 {Γ : BC.LftCtx} {Ω : Env} {b : BC.Binder} {v : Value}
    (hm : (b, v) ∈ Ω.bindings) : v.AnchorsInM40 (Env.hctx Γ Ω) := by
  intro ηs z hf hz η hη
  have hfΩ : (ηs, some z) ∈ Ω.folds := List.mem_flatMap.mpr ⟨(b, v), hm, hf⟩
  have ha : (z, η) ∈ Ω.anchors := Env.mem_anchors.mpr ⟨ηs, hfΩ, hη⟩
  have hηh : η ∈ Ω.hidden := Env.mem_hidden_of_mem_anchors ha
  have hz' := (Env.hctx_live_mem_iff Γ Ω z).mp hz
  show (⟨z, η⟩ : BC.LftConstraint) ∈ Γ.constraints ∪ Env.hctxAnchors Γ Ω
  refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, hz'⟩)
  refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨(z, η), ?_, rfl⟩)
  exact List.mem_filter.mpr ⟨ha, decide_eq_true hηh⟩

/-- **A mutable borrow reached by `Env.ForgetRouteM40` keeps its kill-step** in `Env.hctx Γ Ω`. -/
theorem Env.ForgetRouteM40.mutBorrow_kill {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {allowDead : Bool} {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hwf : Ω.WellFormed D Δ Γ allowDead)
    (hanon : Env.AnonDroppable D Δ (Env.hctx Γ Ω) Ω)
    (hroute : Ω.ForgetRouteM40 π) (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt α) ∅ w.toBC τ_p := by
  have hD := hwf.declsWf
  obtain ⟨b, root, hget, hroute⟩ := hroute
  have hmem : (b, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hanc : root.AnchorsInM40 (Env.hctx Γ Ω) := Env.anchorsIn_hctx_m40 hmem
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
    exact Forgettable.forgetAlongM40_mutBorrow hD (hanon hmem rfl) hwr
      (hlive (.base rfl rfl)) hanc hP hrd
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
    exact Forgettable.forgetAlongM40_mutBorrow hD hfc hwc (hlive hrc) (hanc.read hrc) hcP hrd'

end BorrowCheck.LLBCA

end
