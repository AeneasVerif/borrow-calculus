module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MembersUnexposed
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.P3DResidue
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ContainerCover
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.ForgetRouteM40
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.ViewFact107Pre

/-!
# The kill-step of an unexposed outer borrow (rounds m270I, m273A)

Bridge B of `reports/bc3-wI-m270.md` (`Env.UnexposedKillForm_m270I`): an outer, named, not visible,
not exposed mutable borrow outside activated content, whose initial lifetime or view is not frozen,
has its kill-step at its view. Round m273A (`reports/bc3-wA-m273.md`) re-checked it against the
definitions:

* `¬ ExposedMB ∧ ¬ InArlArbContent` is "off the folded spine, or deep below a `⊥` of a fold-field
  anchor"; off the spine the first exit is a `var` payload, a forgettability source
  (`Value.forgetSourceAt`), or the content of a pinned or cyclic mutable borrow.
* **Below a forgettability source** anywhere on the path the kill-step holds at any view
  (`Env.killForm_belowSource_m273A`): the descent of `Env.ForgetRouteM40.mutBorrow_kill`, extended
  through `var` payloads (Forgettable-Var with the var payload's well-formedness,
  `Forgettable.forgetAll_mutBorrow_m273A`).
* **Below a `var` payload** without a source, `α₀` and the view are frozen (`var_frozen`), against
  B's premise.
* **What is left** (`Env.UnexposedKillRes_m273A`): source-free, var-free positions — the content
  of a pinned or cyclic mutable borrow on the spine (R-PC), and deep below `⊥` (R-BB). R-PC is not
  implied by the value-level facts (well-formedness types a pinned/cyclic content only at its
  stored current view, and BC's Subtype-MutableBorrow asks no kill-step); at `sim_inv` states its
  non-hidden part is the stored second conjunct of `frozen_kill_steps`.

B follows from well-formedness, `var_frozen` and that residue (`Env.UnexposedKillForm_m270I.of_res_m273A`),
at `sim_inv` from the hidden part of the residue only (`.of_sim_m273A`); the anonymous case
`Env.AnonOuterKillForm_m270I` is proved outright (`.of_wf_m273A`). The consequences of round m270I
(kernel-checked there in scratch) are ported below, with B's activated twin A kept a hypothesis.
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-! ### Statements of round m270I -/

/-- **Bridge B** (round m270I): an outer, non-visible mutable borrow whose initial lifetime or view
    is not frozen, NOT exposed and not in activated content, has its kill-step at its view. -/
def Env.UnexposedKillForm_m270I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) :
    Prop :=
  ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    Ω.OutsideCurFrame π → Ω.bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π →
    (α₀ ∉ Γ.frozen ∨ a ∉ Γ.frozen) → ¬ root.ExposedMB D π.projs →
    ¬ root.InArlArbContent π.projs →
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p

/-- **B's activated-content twin** (round m270I; open: the act_realized / content_buried design). -/
def Env.ActContentKillForm_m270I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) :
    Prop :=
  ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    Ω.OutsideCurFrame π → Ω.bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π →
    α₀ ∈ Ω.hidden.toFinset → α₀ ∈ Env.prot Γ Ω → root.InArlArbContent π.projs →
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p

/-- B's activated-content twin at the member subjects (round m270I). -/
def Env.ActContentKillFormM_m270I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) :
    Prop :=
  ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    Ω.OutsideCurFrame π → Ω.bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π →
    (α₀ ∈ Env.memLfts_m210C Γ Ω ∨ a ∈ Env.memLfts_m210C Γ Ω) → root.InArlArbContent π.projs →
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p

/-- The anonymous outer bindings (round m270I): their borrows have the kill-step at any view. -/
def Env.AnonOuterKillForm_m270I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) :
    Prop :=
  ∀ (π : Path) (root : Value) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    Ω.OutsideCurFrame π → Ω.bindings[π.pos]? = some (.anon, root) →
    Read root π.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p

/-! ### The forgettability descent through every child, `var` payloads included -/

/-- Every child step but a `var` payload is a forgettability step of round m40. -/
theorem Value.forgetStepM40_of_childAt_m273A {v c : Value} {e : PathElem}
    (hc : v.childAt e = some c) (hv : ¬ ∃ name, v = .var name c)
    (hvl : ∀ T n τs vs V, v = .variants T n τs vs V → n < V.length) : v.ForgetStepM40 e c := by
  cases v with
  | var name u =>
      cases e with
      | var =>
          simp only [Value.childAt, Option.some.injEq] at hc
          exact absurd ⟨name, by rw [hc]⟩ hv
      | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inl (.inr (.inl ⟨rfl, ℓ, α₀, β, τ_p_0, τ_p, τ_c, rfl⟩))
      | var | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c u =>
      cases e with
      | cycle =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inl (.inr (.inr ⟨rfl, ℓ, Α_c, α, τ_p_0, τ_p, τ_c_0, τ_c, rfl⟩))
      | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at hc
  | adt T n cons αs τs vs ηs ζ φ =>
      cases e with
      | field i =>
          cases ζ with
          | none => exact .inl (.inl (by simpa [Value.forgetChildAt, Value.childAt] using hc))
          | some z =>
              exact .inr ⟨T, n, cons, αs, τs, vs, ηs, z, φ, i, rfl, rfl,
                by simpa [Value.childAt] using hc⟩
      | var | deref | loan | bot | cycle | ifThenElse => simp [Value.childAt] at hc
  | tuple vs =>
      cases e with
      | field i => exact .inl (.inl (by simpa [Value.forgetChildAt, Value.childAt] using hc))
      | var | deref | loan | bot | cycle | ifThenElse => simp [Value.childAt] at hc
  | variants T n τs vs V =>
      cases e with
      | field i =>
          exact .inl (.inl (by
            simpa [Value.forgetChildAt, Value.childAt, hvl T n τs vs V rfl] using hc))
      | var | deref | loan | bot | cycle | ifThenElse => simp [Value.childAt] at hc
  | box u | mutBorrow _ _ _ _ _ u =>
      cases e with
      | deref => exact .inl (.inl (by simpa [Value.forgetChildAt, Value.childAt] using hc))
      | var | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | virtualMutLoan _ _ u _ _ | fakeMutLoan _ u | shrLoan _ _ _ u | resLoan _ _ _ _ _ u _ _ _ _ _
    | activatedResLoan _ _ _ _ _ u | activatedResBorrow _ _ _ _ u
    | cyclicResLoan _ _ _ _ _ _ _ u =>
      cases e with
      | loan => exact .inl (.inl (by simpa [Value.forgetChildAt, Value.childAt] using hc))
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | ifThenElse _ _ u _ _ =>
      cases e with
      | ifThenElse => exact .inl (.inl (by simpa [Value.forgetChildAt, Value.childAt] using hc))
      | var | deref | loan | bot | cycle | field => simp [Value.childAt] at hc
  | bot o _ | deadMutBorrow _ _ _ _ _ o | deadShrBorrow _ _ _ o =>
      cases o with
      | none =>
          cases e with
          | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
      | some u =>
          cases e with
          | bot => exact .inl (.inl (by simpa [Value.forgetChildAt, Value.childAt] using hc))
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow | fnPtr =>
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc

/-- **Forgettability gives the kill-step of every mutable borrow below it, at its view**, along
    any path: the steps of `Forgettable.forgetAlongM40_mutBorrow`, and also `var` payloads
    (Forgettable-Var asks `TyVarForget`, under which the payload's well-formedness makes it
    forgettable). -/
theorem Forgettable.forgetAll_mutBorrow_m273A {Γ : BC.LftCtx} (hD : D.WellFormed) {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} :
    ∀ {P : PathElems} {v : Value} {Α Α' : BC.LftSet} {inside a : Bool},
    Forgettable D Δ Γ Α inside v → v.WellFormed D Δ Γ Α' a →
    (∀ η ∈ v.hidden, η ∈ Γ.live) → v.AnchorsInM40 Γ →
    Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    BC.Subtype D Δ.toBC (Γ.killOpt α) ∅ w.toBC τ_p
  | [], _, _, _, _, _, hf, hwf, hlive, _, hr =>
      Forgettable.forgetAlong_mutBorrow (P := []) hD hf hwf hlive trivial hr
  | e :: P, v, Α, Α', inside, a, hf, hwf, hlive, hanc, hr => by
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have hr1 : Read v [e] c := Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩
      have hlc : ∀ η ∈ c.hidden, η ∈ Γ.live := fun η hη => hlive η (hr1.hidden_subset η hη)
      by_cases hvar : ∃ name, v = .var name c
      · obtain ⟨name, rfl⟩ := hvar
        cases hf with
        | var hv hfv =>
            cases hv
            obtain ⟨τ, -, hwc, -, -, -, hfc, -⟩ := hwf
            exact Forgettable.forgetAll_mutBorrow_m273A hD (hfc hfv) hwc hlc (hanc.read hr1) hrc
        | _ => simp_all
      · obtain ⟨Α'', inside', hfc⟩ :=
          hf.forgetStepM40 (Value.forgetStepM40_of_childAt_m273A hc hvar fun _ _ _ _ _ he => by
            subst he
            exact hwf.variants_lt_length_ksb) hwf hlive hanc
        exact Forgettable.forgetAll_mutBorrow_m273A hD hfc (hwf.read_at hr1) hlc (hanc.read hr1)
          hrc

/-- **A mutable borrow below a forgettability source of a binding keeps its kill-step at its view**
    in `Γ^Ω` (the second branch of `Env.ForgetRouteM40.mutBorrow_kill`, through `var` payloads
    too). -/
theorem Env.killForm_belowSource_m273A {Γ : BC.LftCtx} {Ω : Env} {allowDead : Bool}
    (hwf : Ω.WellFormed D Δ Γ allowDead) {i : Nat} {b : BC.Binder} {root : Value}
    (hget : Ω.bindings[i]? = some (b, root)) {P₁ P₂ : PathElems} {e : PathElem} {y c : Value}
    (hy : Read root P₁ y) (hc : y.forgetSourceAt e = some c) {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : Read c P₂ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    HasType D Δ ((Env.hctx Γ Ω).killOpt α) ∅ w τ_p := by
  have hD := hwf.declsWf
  have hmem : (b, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrc : Read root (P₁ ++ [e]) c :=
    Read.append hy (Read.cons_iff.mpr ⟨c, Value.childAt_of_forgetSourceAt hc, .base rfl rfl⟩)
  obtain ⟨Α, hwy⟩ := hwf.wellFormed_read_hctx (π := ⟨i, P₁⟩) (.base hl hy)
  obtain ⟨Α', inside, hfc⟩ := hwy.forgetSource hc
  obtain ⟨Α'', hwc⟩ := hwf.wellFormed_read_hctx (π := ⟨i, P₁ ++ [e]⟩) (.base hl hrc)
  exact Forgettable.forgetAll_mutBorrow_m273A hD hfc hwc
    (fun η hη => (Env.hctx_live_mem_iff Γ Ω η).mpr
      (Or.inr (EnvRead.hidden_subset (π := ⟨i, P₁ ++ [e]⟩) (.base hl hrc) η hη)))
    ((Env.anchorsIn_hctx_m40 hmem).read hrc) hr

/-- **The anonymous case** (`Env.AnonOuterKillForm_m270I`): an anonymous binding is droppable, so
    every mutable borrow in it has its kill-step at its view. -/
theorem Env.AnonOuterKillForm_m270I.of_wf_m273A {Γ : BC.LftCtx} {Ω : Env} {allowDead : Bool}
    (hwf : Ω.WellFormed D Δ Γ allowDead) (hanon : Env.AnonDroppable D Δ (Env.hctx Γ Ω) Ω) :
    Env.AnonOuterKillForm_m270I D Δ Γ Ω := by
  intro π root ℓ α₀ a τ_p_0 τ_p w _ hget hr
  have hD := hwf.declsWf
  have hmem : (BC.Binder.anon, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  obtain ⟨Α, hwr⟩ := hwf.wellFormed_read_hctx (π := ⟨π.pos, []⟩) (.base hl (.base rfl rfl))
  exact Forgettable.forgetAll_mutBorrow_m273A hD (hanon hmem rfl) hwr
    (fun η hη => (Env.hctx_live_mem_iff Γ Ω η).mpr
      (Or.inr (EnvRead.hidden_subset (π := ⟨π.pos, []⟩) (.base hl (.base rfl rfl)) η hη)))
    (Env.anchorsIn_hctx_m40 hmem) hr

/-! ### B from well-formedness, `var_frozen` and the residue -/

/-- A forgettability source lies on the path `P` of `root`. -/
def Value.SourceOnPath_m273A (root : Value) (P : PathElems) : Prop :=
  ∃ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (y c : Value),
    P = P₁ ++ e :: P₂ ∧ Read root P₁ y ∧ y.forgetSourceAt e = some c

/-- Proof-only (round m273A): **the residue of B**, B at the positions whose path crosses no
    forgettability source and no `var` payload: the content of a pinned or cyclic mutable borrow
    reached from the folded spine (R-PC), and deep below a `⊥` of a fold-field anchor (R-BB).
    R-PC is not implied by value-level facts (`reports/bc3-wA-m273.md` checkpoint 2); verdict at
    reachable states UNKNOWN. -/
def Env.UnexposedKillRes_m273A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) :
    Prop :=
  ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    Ω.OutsideCurFrame π → Ω.bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π →
    (α₀ ∉ Γ.frozen ∨ a ∉ Γ.frozen) → ¬ root.ExposedMB D π.projs →
    ¬ root.InArlArbContent π.projs → ¬ root.SourceOnPath_m273A π.projs →
    PathElem.var ∉ π.projs →
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p

/-- The residue of B at a `sim_inv` state: a hidden initial lifetime, at a subject of neither
    F‴ₕ (`fks_view_hid`: `α₀` unprotected, view `≠ α₀`, off the folds hiding its chain) nor P2-K
    (`fks_view_kill_prot`, P2-K-W since round m278B: view neither hidden nor frozen; m274I cp. 5:
    the residue shrinks to a hidden view outside F‴ₕ or a frozen view). -/
def Env.UnexposedKillResH_m273A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) :
    Prop :=
  ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    Ω.OutsideCurFrame π → Ω.bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π →
    (α₀ ∉ Γ.frozen ∨ a ∉ Γ.frozen) → ¬ root.ExposedMB D π.projs →
    ¬ root.InArlArbContent π.projs → ¬ root.SourceOnPath_m273A π.projs →
    PathElem.var ∉ π.projs → (α₀ ∈ Ω.hidden.toFinset ∨ a ∈ Ω.hidden.toFinset) →
    ¬ (α₀ ∈ Ω.hidden.toFinset ∧ α₀ ∉ Env.prot Γ Ω ∧ a ≠ α₀ ∧ ¬ Ω.InsideFoldedHidingChain π α₀) →
    ¬ (α₀ ∈ Ω.hidden.toFinset ∧ a ∉ Ω.hidden.toFinset ∧ a ∉ Γ.frozen) →
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p

theorem Env.UnexposedKillRes_m273A.toH {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.UnexposedKillRes_m273A D Δ Γ Ω) : Env.UnexposedKillResH_m273A D Δ Γ Ω :=
  fun π x root ℓ α₀ a τ_p_0 τ_p w hout hb hr hnv hfz hnx harl hns hnvar _ _ _ =>
    h π x root ℓ α₀ a τ_p_0 τ_p w hout hb hr hnv hfz hnx harl hns hnvar

/-- B at a position with a forgettability source on its path, or a `var` payload on it (excluded
    by `var_frozen` and B's frozen premise), for any state; the rest is asked of `hres`. -/
theorem Env.unexposedKill_split_m273A {Γ : BC.LftCtx} {Ω : Env} {allowDead : Bool}
    (hwf : Ω.WellFormed D Δ Γ allowDead) (hvf : Env.VarPayloadsFrozen Γ Ω)
    {π : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hb : Ω.bindings[π.pos]? = some (.named x, root))
    (hr : Read root π.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hfz : α₀ ∉ Γ.frozen ∨ a ∉ Γ.frozen)
    (hres : ¬ root.SourceOnPath_m273A π.projs → PathElem.var ∉ π.projs →
      HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p) :
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p := by
  by_cases hs : root.SourceOnPath_m273A π.projs
  · obtain ⟨P₁, e, P₂, y, c, hP, hy, hc⟩ := hs
    rw [hP] at hr
    obtain ⟨y', hy', hrest⟩ := Read.split hr
    obtain rfl := Read.det hy' hy
    obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hrest
    rw [Value.childAt_of_forgetSourceAt hc] at hd
    cases hd
    exact Env.killForm_belowSource_m273A hwf hb hy hc hrd
  · by_cases hv : PathElem.var ∈ π.projs
    · exfalso
      have hm : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
      obtain ⟨h₀, h₁⟩ :=
        (Call.Env.VarFrozenAt.of_const (Γ₀ := Γ) hvf).mutBorrow_frozen 0 hm hr hv
      rcases hfz with h | h
      · exact h h₀
      · exact h (h₁ a rfl)
    · exact hres hs hv

/-- **B from well-formedness, `var_frozen` and its residue** (any state). -/
theorem Env.UnexposedKillForm_m270I.of_res_m273A {Γ : BC.LftCtx} {Ω : Env} {allowDead : Bool}
    (hwf : Ω.WellFormed D Δ Γ allowDead) (hvf : Env.VarPayloadsFrozen Γ Ω)
    (hres : Env.UnexposedKillRes_m273A D Δ Γ Ω) : Env.UnexposedKillForm_m270I D Δ Γ Ω :=
  fun π x root ℓ α₀ a τ_p_0 τ_p w hout hb hr hnv hfz hnx harl =>
    Env.unexposedKill_split_m273A hwf hvf hb hr hfz
      (hres π x root ℓ α₀ a τ_p_0 τ_p w hout hb hr hnv hfz hnx harl)

/-- **B at a `sim_inv` state from the hidden part of its residue**: a non-hidden initial lifetime
    is the stored second conjunct of `frozen_kill_steps`; a subject of F‴ₕ or P2-K is the stored
    conjunct. -/
theorem Env.UnexposedKillForm_m270I.of_sim_m273A {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hres : Env.UnexposedKillResH_m273A D Δ Γ Ω) :
    Env.UnexposedKillForm_m270I D Δ Γ Ω := by
  have hwfl : Env.WellFormedAndLive D Δ Γ Ω false := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hvf : Env.VarPayloadsFrozen Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.varFrozen
  have hfks : Env.FrozenKillSteps D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.frozenKillStepsRef.1
  have hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.fksViewHidUnprot
  have hp2k : Env.FksViewKillProt D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.fksViewKillProt
  intro π x root ℓ α₀ a τ_p_0 τ_p w hout hb hr hnv hfz hnx harl
  have hre : EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) :=
    EnvRead.iff_bindings.mpr ⟨_, _, hb, hr⟩
  by_cases hh : α₀ ∈ Ω.hidden.toFinset ∨ a ∈ Ω.hidden.toFinset
  · by_cases h3 : α₀ ∈ Ω.hidden.toFinset ∧ α₀ ∉ Env.prot Γ Ω ∧ a ≠ α₀ ∧
        ¬ Ω.InsideFoldedHidingChain π α₀
    · exact hfv π ℓ α₀ a τ_p_0 τ_p w hre hnv h3.2.2.1 (.inl ⟨h3.1, h3.2.1, h3.2.2.2⟩)
    · by_cases h2 : α₀ ∈ Ω.hidden.toFinset ∧ a ∉ Ω.hidden.toFinset ∧ a ∉ Γ.frozen
      · exact hp2k π ℓ α₀ a τ_p_0 τ_p w hre hnv hout h2.1 h2.2.1 h2.2.2
      · exact Env.unexposedKill_split_m273A hwfl.toWellFormed hvf hb hr hfz
          fun hns hnvar => hres π x root ℓ α₀ a τ_p_0 τ_p w hout hb hr hnv hfz hnx harl hns hnvar
            hh h3 h2
  · rw [not_or] at hh
    exact hfks.2 π ℓ α₀ a τ_p_0 τ_p w ⟨hre, hnv, hout, hh.1, hh.2, hfz.symm⟩

/-! ### The consequences of round m270I (ported from `Tests/M270IBridgeScratch.lean`,
`M270IPromiseScratch.lean`, `M270ICallBodyScratch.lean`) -/

/-- F′'s outer half at the subjects its consumers read: `α₀ ∉ frz` (KSClassA, `hRKA`) or a view
    that is not hidden (M5's MB-Keep subjects). -/
def Env.FksViewOuterN_m270I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
    α₀ ∈ Ω.hidden.toFinset → a ≠ α₀ → ¬ Ω.InsideFoldedHidingChain π_b α₀ →
    Ω.OutsideCurFrame π_b → a ∉ Γ.frozen →
    (a ∉ Ω.hidden.toFinset ∨ α₀ ∉ Env.frz Γ Ω) →
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p

/-- (m221I, m270I) A subject of the gap is a member, unless `α₀ ∈ frz` and the view hidden. -/
theorem Env.gapUnexposed_m270I {Γ : BC.LftCtx} {Ω : Env} {ad : Bool}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω ad) (hhw : Env.HiddenWf Γ Ω)
    (hmem : Env.MembersUnexposed_m210C D Γ Ω)
    {π : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hb : Ω.bindings[π.pos]? = some (.named x, root))
    (hr : Read root π.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hh : α₀ ∈ Ω.hidden.toFinset) (hout : Ω.OutsideCurFrame π) (hnf : a ∉ Γ.frozen)
    (hp : α₀ ∈ Env.prot Γ Ω)
    (hcase : a ∉ Ω.hidden.toFinset ∨ α₀ ∉ Env.frz Γ Ω) :
    ¬ root.ExposedMB D π.projs := by
  refine Env.membersUnexposed_iff_m210C.mp hmem π x root ℓ α₀ (some a) τ_p_0 τ_p w hout hb hr ?_
  have hα₀f : α₀ ∉ Γ.frozen := fun hf => by
    have hm : α₀ ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
      Finset.mem_inter.mpr ⟨hh, BC.LftCtx.live_sub_lifetimes _ α₀ (Γ.frozenLive hf)⟩
    rw [hhw.right.left] at hm
    exact Finset.notMem_empty α₀ hm
  by_cases hfz : α₀ ∈ Env.frz Γ Ω
  · have hah : a ∉ Ω.hidden.toFinset := hcase.resolve_right (not_not.mpr hfz)
    refine .inr ⟨a, rfl, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ ?_, ?_⟩⟩
    · rcases hwf.view_live_m210C π ℓ α₀ a τ_p_0 τ_p w
          (EnvRead.iff_bindings.mpr ⟨_, _, hb, hr⟩) with hl | hhid
      · exact hl
      · exact absurd (List.mem_toFinset.mpr hhid) hah
    · intro hm
      rcases Finset.mem_union.mp hm with hf | hf
      · exact hnf hf
      · exact hah (Env.frz_subset_hidden Γ Ω hf)
  · exact .inl (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hp, fun hm =>
      (Finset.mem_union.mp hm).elim hα₀f hfz⟩)

/-- **F′'s outer half at its consumers' subjects, from the invariant, B, B's activated twin and the
    anonymous case** (round m270I). -/
theorem Env.FksViewOuterN_m270I.of_bridge {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hB : Env.UnexposedKillForm_m270I D Δ Γ Ω)
    (hA : Env.ActContentKillForm_m270I D Δ Γ Ω) (hAnon : Env.AnonOuterKillForm_m270I D Δ Γ Ω) :
    Env.FksViewOuterN_m270I D Δ Γ Ω := by
  intro π ℓ α₀ a τ_p_0 τ_p w hr hnv hh hne hex hout hnf hcase
  have hfv : Env.FksViewHidUnprot_m112D D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.fksViewHidUnprot
  have hp2k : Env.FksViewKillProt D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.fksViewKillProt
  by_cases hp : α₀ ∈ Env.prot Γ Ω
  · by_cases hg : a ∈ Ω.hidden.toFinset
    · -- the gap: a member, so unexposed
      have hwf : Env.WellFormedAndLive D Δ Γ Ω false := by
        simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
      have hhw : Env.HiddenWf Γ Ω := by simpa only [Env.consAnonList_nil] using hinv.hiddenWf
      have hmem : Env.MembersUnexposed_m210C D Γ Ω := by
        simpa only [Env.consAnonList_nil] using hinv.outerUnexposed
      obtain ⟨b, root, hb, hrd⟩ := EnvRead.iff_bindings.mp hr
      cases b with
      | anon =>
          exact hAnon π root ℓ α₀ a τ_p_0 τ_p w hout hb hrd
      | named x =>
          have hα₀f : α₀ ∉ Γ.frozen := fun hf => by
            have hm : α₀ ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
              Finset.mem_inter.mpr ⟨hh, BC.LftCtx.live_sub_lifetimes _ α₀ (Γ.frozenLive hf)⟩
            rw [hhw.right.left] at hm
            exact Finset.notMem_empty α₀ hm
          have hnx := Env.gapUnexposed_m270I hwf hhw hmem hb hrd hh hout hnf hp hcase
          by_cases harl : root.InArlArbContent π.projs
          · exact hA π x root ℓ α₀ a τ_p_0 τ_p w hout hb hrd hnv hh hp harl
          · exact hB π x root ℓ α₀ a τ_p_0 τ_p w hout hb hrd hnv (.inl hα₀f) hnx harl
    · exact hp2k π ℓ α₀ a τ_p_0 τ_p w hr hnv hout hh hg hnf
  · exact hfv π ℓ α₀ a τ_p_0 τ_p w hr hnv hne (.inl ⟨hh, hp, hex⟩)

/-- **`Env.FksViewOuterN_m270I.of_bridge` with B and the anonymous case discharged** (round m273A):
    only B's hidden residue and its activated twin A are asked. -/
theorem Env.FksViewOuterN_m270I.of_res_m273A {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hres : Env.UnexposedKillResH_m273A D Δ Γ Ω)
    (hA : Env.ActContentKillForm_m270I D Δ Γ Ω) : Env.FksViewOuterN_m270I D Δ Γ Ω := by
  have hwfl : Env.WellFormedAndLive D Δ Γ Ω false := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hanon : Env.AnonDroppable D Δ (Env.hctx Γ Ω) Ω := fun hm hb => by
    simpa only [Env.consAnonList_nil] using hinv.core.anonDroppable hm hb
  exact Env.FksViewOuterN_m270I.of_bridge hinv (Env.UnexposedKillForm_m270I.of_sim_m273A hinv hres)
    hA (Env.AnonOuterKillForm_m270I.of_wf_m273A hwfl.toWellFormed hanon)

/-- The initial lifetime of a borrow of a well-formed, all-valid environment is live or hidden. -/
theorem Env.WellFormedAndLive.init_live_m270I {Γ : BC.LftCtx} {Ω : Env} {ad : Bool}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω ad) {q : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) : α₀ ∈ Γ.live ∨ α₀ ∈ Ω.hidden := by
  have hv := hwf.allLive_read_hctx hr
  simp only [Value.AllValidLifetimes] at hv
  have ha : α₀ ∈ (Env.hctx Γ Ω).live := by
    have h1 := hv.left
    simpa [BC.LftLive] using h1
  exact (Env.hctx_live_mem_iff Γ Ω α₀).mp ha

/-- **`fksOuterView_m138D` off its corner** (round m270I, item 3): at any state with the member fact,
    (O) at a hidden view holds for every outer borrow whose initial lifetime is not frozen, or whose
    hidden view is a member, from B, its member twin and the anonymous case. Corner left:
    `α₀ ∈ Γ.frozen` and the view in `frz ∪ (hidden \ prot)`. -/
theorem Env.FksV2OHid_m247A.of_bridge_m270I {Γ : BC.LftCtx} {Ω : Env} {ad : Bool}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω ad) (hmem : Env.MembersUnexposed_m210C D Γ Ω)
    (hB : Env.UnexposedKillForm_m270I D Δ Γ Ω) (hA : Env.ActContentKillFormM_m270I D Δ Γ Ω)
    (hAnon : Env.AnonOuterKillForm_m270I D Δ Γ Ω)
    {π_b : Path} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (h : EnvRead Ω π_b (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) ∧ ¬ Ω.VisiblePath π_b ∧
      Ω.OutsideCurFrame π_b ∧ α₀ ∉ Ω.hidden.toFinset ∧ α ∈ Ω.hidden.toFinset ∧
      (α ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen))
    (hcorner : α₀ ∉ Γ.frozen ∨ α ∈ Env.memLfts_m210C Γ Ω) :
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some α)) ∅ w τ_p := by
  obtain ⟨hr, hnv, hout, hα₀h, -, hfz⟩ := h
  obtain ⟨b, root, hb, hrd⟩ := EnvRead.iff_bindings.mp hr
  cases b with
  | anon => exact hAnon π_b root ℓ α₀ α τ_p_0 τ_p w hout hb hrd
  | named x =>
      have hm : α₀ ∈ Env.memLfts_m210C Γ Ω ∨ α ∈ Env.memLfts_m210C Γ Ω := by
        rcases hcorner with hf | hm
        · refine .inl (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ ?_, fun hm => ?_⟩)
          · rcases hwf.init_live_m270I hr with hl | hh
            · exact hl
            · exact absurd (List.mem_toFinset.mpr hh) hα₀h
          · rcases Finset.mem_union.mp hm with h | h
            · exact hf h
            · exact hα₀h (Env.frz_subset_hidden Γ Ω h)
        · exact .inr hm
      by_cases harl : root.InArlArbContent π_b.projs
      · exact hA π_b x root ℓ α₀ α τ_p_0 τ_p w hout hb hrd hnv hm harl
      · have hnx : ¬ root.ExposedMB D π_b.projs :=
          Env.membersUnexposed_iff_m210C.mp hmem π_b x root ℓ α₀ (some α) τ_p_0 τ_p w hout hb hrd
            (hm.imp id fun h => ⟨α, rfl, h⟩)
        exact hB π_b x root ℓ α₀ α τ_p_0 τ_p w hout hb hrd hnv hfz.symm hnx harl

/-- The kill-step at a member borrow's view, from B, its activated twin and Anon (any state with
    the member fact; round m270I). -/
theorem Env.memberKill_m270I {Γ : BC.LftCtx} {Ω : Env}
    (hmem : Env.MembersUnexposed_m210C D Γ Ω)
    (hB : Env.UnexposedKillForm_m270I D Δ Γ Ω) (hA : Env.ActContentKillFormM_m270I D Δ Γ Ω)
    (hAnon : Env.AnonOuterKillForm_m270I D Δ Γ Ω)
    {π : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hnv : ¬ Ω.VisiblePath π)
    (hout : Ω.OutsideCurFrame π) (hfz : α₀ ∉ Γ.frozen ∨ a ∉ Γ.frozen)
    (hm : α₀ ∈ Env.memLfts_m210C Γ Ω ∨ a ∈ Env.memLfts_m210C Γ Ω) :
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ_p := by
  obtain ⟨b, root, hb, hrd⟩ := EnvRead.iff_bindings.mp hr
  cases b with
  | anon => exact hAnon π root ℓ α₀ a τ_p_0 τ_p w hout hb hrd
  | named x =>
      by_cases harl : root.InArlArbContent π.projs
      · exact hA π x root ℓ α₀ a τ_p_0 τ_p w hout hb hrd hnv hm harl
      · have hnx : ¬ root.ExposedMB D π.projs :=
          Env.membersUnexposed_iff_m210C.mp hmem π x root ℓ α₀ (some a) τ_p_0 τ_p w hout hb hrd
            (hm.imp id fun h => ⟨a, rfl, h⟩)
        exact hB π x root ℓ α₀ a τ_p_0 τ_p w hout hb hrd hnv hfz hnx harl

/-- **The kill-step half of row `SimKitOpen.bridge` (`Env.SimKitKS`) at any state with the member
    fact** (round m270I), from B, its activated twin and Anon: every subject of
    `outer_prot_kill_forms` (`α₀ ∈ prot \ (frozen ∪ frz)`), of P2-K-H (the same, round m287A) and of
    P2-K (view not hidden, not frozen) is a member. -/
theorem Env.SimKitKS.of_bridge_m270I {Γ : BC.LftCtx} {Ω : Env} {ad : Bool}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω ad) (hhw : Ω.hidden.toFinset ∩ Γ.lifetimes = ∅)
    (hmem : Env.MembersUnexposed_m210C D Γ Ω)
    (hB : Env.UnexposedKillForm_m270I D Δ Γ Ω) (hA : Env.ActContentKillFormM_m270I D Δ Γ Ω)
    (hAnon : Env.AnonOuterKillForm_m270I D Δ Γ Ω) :
    Env.SimKitKS D Δ Γ [] Ω := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Env.consAnonList_nil]
    intro π ℓ α₀ a τ_p_0 τ_p w hr _ hout hnv _ hp hfz
    have hα₀f : α₀ ∉ Γ.frozen := fun h => hfz (Finset.mem_union_left _ h)
    have hm : α₀ ∈ Env.memLfts_m210C Γ Ω :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hp, hfz⟩
    have hk := Env.memberKill_m270I hmem hB hA hAnon hr hnv hout (.inl hα₀f) (.inl hm)
    exact (Env.estPair_of_killStep_m107B (hwf.toWellFormed.viewLe_m107B hr) hk).right
      (by simp)
  · simp only [Env.consAnonList_nil]
    intro π ℓ α₀ a τ_p_0 τ_p w hr hnv hout _ hah haf
    have hm : a ∈ Env.memLfts_m210C Γ Ω := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ ?_, fun h => ?_⟩
      · rcases hwf.view_live_m210C π ℓ α₀ a τ_p_0 τ_p w hr with hl | hh
        · exact hl
        · exact absurd (List.mem_toFinset.mpr hh) hah
      · rcases Finset.mem_union.mp h with h | h
        · exact haf h
        · exact hah (Env.frz_subset_hidden Γ Ω h)
    exact Env.memberKill_m270I hmem hB hA hAnon hr hnv hout (.inr haf) (.inr hm)
  · simp only [Env.consAnonList_nil]
    intro π ℓ α₀ a τ_p_0 τ_p w hr hout hnv hah hp hfz _
    have haf : a ∉ Γ.frozen := fun h => by
      have hx : a ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
        Finset.mem_inter.mpr ⟨hah, BC.LftCtx.live_sub_lifetimes _ a (Γ.frozenLive h)⟩
      rw [hhw] at hx
      exact Finset.notMem_empty a hx
    have hm : a ∈ Env.memLfts_m210C Γ Ω :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hp, fun h =>
        (Finset.mem_union.mp h).elim haf hfz⟩
    exact Env.memberKill_m270I hmem hB hA hAnon hr hnv hout (.inr haf) (.inr hm)

/-- **`Env.SimKitKS.of_bridge_m270I` with B and the anonymous case discharged** (round m273A):
    from well-formedness, the member fact, `var_frozen`, anonymous droppability, B's residue and
    the activated twin A. -/
theorem Env.SimKitKS.of_res_m273A {Γ : BC.LftCtx} {Ω : Env} {ad : Bool}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω ad) (hhw : Ω.hidden.toFinset ∩ Γ.lifetimes = ∅)
    (hmem : Env.MembersUnexposed_m210C D Γ Ω)
    (hvf : Env.VarPayloadsFrozen Γ Ω) (hanon : Env.AnonDroppable D Δ (Env.hctx Γ Ω) Ω)
    (hres : Env.UnexposedKillRes_m273A D Δ Γ Ω) (hA : Env.ActContentKillFormM_m270I D Δ Γ Ω) :
    Env.SimKitKS D Δ Γ [] Ω :=
  Env.SimKitKS.of_bridge_m270I hwf hhw hmem
    (Env.UnexposedKillForm_m270I.of_res_m273A hwf.toWellFormed hvf hres) hA
    (Env.AnonOuterKillForm_m270I.of_wf_m273A hwf.toWellFormed hanon)

/-- `promise_landed` at the borrows with no member lifetime (round m270I). -/
def Env.PromiseLandedOuterNM_m270I (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) (X : PathElems) (a : Lifetime),
    Ω.bindings[i]? = some (.named x, root) → Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    Ω.curFrame.bindings.length ≤ i →
    (α₀ ∈ Ω.hidden ∨ ∃ b, α = some b ∧ b ∈ Ω.hidden) →
    α₀ ∉ Env.memLfts_m210C Γ Ω → (∀ b, α = some b → b ∉ Env.memLfts_m210C Γ Ω) →
    root.ExposedMB D S → w.LandSubjectAt X a → (a ∈ Ω.hidden ∨ a ∉ Γ.frozen) →
    Value.PromiseLanded D Ω root S w τ_p X a

/-- **`promise_landed` from its no-member part and the member fact** (round m270I). -/
theorem Env.PromiseLandedOuter.of_members_m270I {Γ : BC.LftCtx} {Ω : Env}
    (hmem : Env.MembersUnexposed_m210C D Γ Ω)
    (hlh : ∀ c ∈ Γ.live, c ∉ Ω.hidden)
    (h : Env.PromiseLandedOuterNM_m270I D Γ Ω) : Env.PromiseLandedOuter D Γ Ω := by
  intro i x root S ℓ α₀ α τ_p_0 τ_p w X a hb hr hi hps hexp hs ha
  /- a member lifetime makes the borrow unexposed (depth 0 of the member fact) -/
  have hnm : ¬ (α₀ ∈ Env.memLfts_m210C Γ Ω ∨ ∃ b, α = some b ∧ b ∈ Env.memLfts_m210C Γ Ω) :=
    fun hm => Env.membersUnexposed_iff_m210C.mp hmem ⟨i, S⟩ x root ℓ α₀ α τ_p_0 τ_p w
      (by simpa [Env.OutsideCurFrame] using hi) (by simpa using hb) hr hm hexp
  have hlive : ∀ c, c ∈ Γ.live → c ∉ Γ.frozen → c ∈ Env.memLfts_m210C Γ Ω := fun c hl hf =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hl, fun hm =>
      (Finset.mem_union.mp hm).elim hf fun hz =>
        hlh c hl (List.mem_toFinset.mp (Env.frz_subset_hidden Γ Ω hz))⟩
  rcases hps with hhid | ⟨-, hl⟩
  · refine h i x root S ℓ α₀ α τ_p_0 τ_p w X a hb hr hi hhid (fun hm => hnm (.inl hm))
      (fun b hb' hm => hnm (.inr ⟨b, hb', hm⟩)) hexp hs ha
  · exfalso
    rcases hl with ⟨hl, hf⟩ | ⟨b, rfl, hl, hf⟩
    · exact hnm (.inl (hlive α₀ hl hf))
    · exact hnm (.inr ⟨b, rfl, hlive b hl hf⟩)


end BorrowCheck.LLBCA

end
