module

public import BorrowCheck.LLBCA.Proofs.GhostStep
public import BorrowCheck.LLBCA.Proofs.Expand
public import BorrowCheck.LLBCA.Proofs.HiddenLists
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Initial.InitialViews
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubstCompat
public import BorrowCheck.LLBCA.WeakWellFormed
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.CyclicViewsOrdinary
public import BorrowCheck.LLBCA.Proofs.Typing.LatestFuture
public import BorrowCheck.BC.Proofs.SnapErase

@[expose] public section

/-!
# Moves of a kill-step

The kill-step of Forgettable-MutableBorrow / -ReservedLoan (`KillStep`, design G) is
transported along a fixed list of moves of its context and content (`KillStepMove`). Each
move may require a re-choice of the fresh set `V`; the content binders `H ∖ V` follow the
move.
-/

namespace BorrowCheck.LLBCA

open scoped Classical

mutual
/-- Erase every hidden shared loan of the empty lifetime, structurally.

    The recursion deliberately stops at the five BC-invisible payloads. -/
noncomputable def Value.dropDeadHidden : Value → Value
  | .lit q lv => .lit q lv
  | .fnPtr f τs τ_fn τ_fn_0 => .fnPtr f τs τ_fn τ_fn_0
  | .resLoan res ℓ a₀ α p c vis b₀ β f ts => .resLoan res ℓ a₀ α p c.dropDeadHidden vis b₀ β f ts
  | .resBorrow res_b ℓ a₀ α p ts b₀ β f₀ f => .resBorrow res_b ℓ a₀ α p ts b₀ β f₀ f
  | .activatedResLoan α p c β f v => .activatedResLoan α p c β f v.dropDeadHidden
  | .activatedResBorrow α p β f v => .activatedResBorrow α p β f v.dropDeadHidden
  | .cyclicResLoan vis ℓ Α_c b₀ β f ts c => .cyclicResLoan vis ℓ Α_c b₀ β f ts c
  | .cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts => .cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts
  | .var name v => .var name v
  | .tuple vs => .tuple (Values.dropDeadHidden vs)
  | .mutLoan vis ℓ α₀ α τ_f τs => .mutLoan vis ℓ α₀ α τ_f τs
  | .mutBorrow ℓ α₀ α τ_p_0 τ_p c => .mutBorrow ℓ α₀ α τ_p_0 τ_p c.dropDeadHidden
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c => .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c
  | .cyclicMutLoan vis ℓ Α_c α τ_f τs => .cyclicMutLoan vis ℓ Α_c α τ_f τs
  | .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c => .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c
  | .virtualMutLoan α₀ α v τ_f τs =>
      .virtualMutLoan α₀ α v.dropDeadHidden τ_f τs
  | .fakeMutLoan α v => .fakeMutLoan α v.dropDeadHidden
  | .shrLoan false _ none v => v.dropDeadHidden
  | .shrLoan false ℓ (some a) v => .shrLoan false ℓ (some a) v.dropDeadHidden
  | .shrLoan true ℓ α v => .shrLoan true ℓ α v.dropDeadHidden
  | .shrBorrow ℓ α₀ τ₀ α τ => .shrBorrow ℓ α₀ τ₀ α τ
  | .deadShrBorrow α τ₀ τ => .deadShrBorrow α τ₀ τ
  | .box v => .box v.dropDeadHidden
  | .adt T n? cons αs τs vs ηs τ_h_0? => .adt T n? cons αs τs (Values.dropDeadHidden vs) ηs τ_h_0?
  | .bot none τ => .bot none τ
  | .bot (some v) τ => .bot (some v.dropDeadHidden) τ
  | .ifThenElse s b v τ_i_0 τ => .ifThenElse s b v.dropDeadHidden τ_i_0 τ

noncomputable def Values.dropDeadHidden : List Value → List Value
  | [] => []
  | v :: vs => v.dropDeadHidden :: Values.dropDeadHidden vs
end

section

open BorrowCheck.BC (LftCtx)

/-- An annotation is replaced by one of its erasures. -/
def AnnotStep (D : BC.DeclCtx) (Γ : LftCtx) (x x' : BC.Value) : Prop :=
  ∃ F, BC.SnapErasure D Γ F x x'

/-- A view sequence is kept, or extended by one erasure of its latest view. -/
def SuffixStep (D : BC.DeclCtx) (Γ : LftCtx) (b : BC.Value) (τs τs' : List BC.Value) :
    Prop :=
  τs' = τs ∨ ∃ e, τs' = τs ++ [e] ∧ AnnotStep D Γ (latestFuture b τs) e

/-- One realization of a guided erasure: the value keeps its skeleton, its
    identifiers and its payloads; it may append one erased view to the suffix of
    each (cyclic, virtual) mutable loan, (cyclic) reserved loan and (cyclic)
    reserved borrow, replace the future of an activated reserved loan, the promise
    of an activated reserved borrow and the alternative of a conditional by an
    erasure, and hide visible shared loans. Payloads invisible to BC are kept. -/
inductive Value.Realized (D : BC.DeclCtx) (Γ : LftCtx) : Value → Value → Prop where
  | refl : ∀ {v w : Value}, w = v → Value.Realized D Γ v w
  | tuple : ∀ {v w : Value} {vs ws : List Value},
      v = .tuple vs → w = .tuple ws →
      (hlen : vs.length = ws.length) →
      (∀ i (hi : i < vs.length), Value.Realized D Γ vs[i] (ws[i]'(hlen ▸ hi))) →
      Value.Realized D Γ v w
  | box : ∀ {v w c c' : Value},
      v = .box c → w = .box c' → Value.Realized D Γ c c' → Value.Realized D Γ v w
  | fakeMutLoan : ∀ {v w c c' : Value} {α : Option Lifetime},
      v = .fakeMutLoan α c → w = .fakeMutLoan α c' → Value.Realized D Γ c c' →
      Value.Realized D Γ v w
  | mutBorrow : ∀ {v w c c' : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Value},
      v = .mutBorrow ℓ α₀ α τ_p_0 τ_p c → w = .mutBorrow ℓ α₀ α τ_p_0 τ_p c' →
      Value.Realized D Γ c c' → Value.Realized D Γ v w
  | shrLoan : ∀ {v w c c' : Value} {vis vis' : Bool} {ℓ : LoanId} {α : Option Lifetime},
      v = .shrLoan vis ℓ α c → w = .shrLoan vis' ℓ α c' →
      (vis' = vis ∨ vis' = false) → Value.Realized D Γ c c' → Value.Realized D Γ v w
  | adt : ∀ {v w : Value} {T : String} {n : Nat} {cons : Bool}
      {αs : Option (List (Option Lifetime))} {τs : List BC.Value} {vs ws : List Value}
      {ηs : List Lifetime} {τ_h_0? : Option BC.Value},
      v = .adt T n cons αs τs vs ηs τ_h_0? → w = .adt T n cons αs τs ws ηs τ_h_0? →
      (hlen : vs.length = ws.length) →
      (∀ i (hi : i < vs.length), Value.Realized D Γ vs[i] (ws[i]'(hlen ▸ hi))) →
      Value.Realized D Γ v w
  | ifThenElse : ∀ {v w c c' : Value} {s : SymbolId} {b : Bool} {τ_i_0 τ τ' : BC.Value},
      v = .ifThenElse s b c τ_i_0 τ → w = .ifThenElse s b c' τ_i_0 τ' →
      Value.Realized D Γ c c' → AnnotStep D Γ τ τ' → Value.Realized D Γ v w
  | mutLoan : ∀ {v w : Value} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
      {τ_f : BC.Value} {τs τs' : List BC.Value},
      v = .mutLoan vis ℓ α₀ α τ_f τs → w = .mutLoan vis ℓ α₀ α τ_f τs' →
      SuffixStep D Γ τ_f τs τs' → Value.Realized D Γ v w
  | virtualMutLoan : ∀ {v w c : Value} {α₀ α : Lifetime}
      {τ_f : BC.Value} {τs τs' : List BC.Value},
      v = .virtualMutLoan α₀ α c τ_f τs → w = .virtualMutLoan α₀ α c τ_f τs' →
      SuffixStep D Γ τ_f τs τs' → Value.Realized D Γ v w
  | cyclicMutLoan : ∀ {v w : Value} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {α : Option Lifetime} {τ_f : BC.Value} {τs τs' : List BC.Value},
      v = .cyclicMutLoan vis ℓ Α_c α τ_f τs → w = .cyclicMutLoan vis ℓ Α_c α τ_f τs' →
      SuffixStep D Γ τ_f τs τs' → Value.Realized D Γ v w
  | resLoan : ∀ {v w c c' : Value} {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
      {α β : Option Lifetime} {p f : BC.Value} {ts ts' : List BC.Value},
      v = .resLoan res ℓ α₀ α p c vis β₀ β f ts →
      w = .resLoan res ℓ α₀ α p c' vis β₀ β f ts' →
      Value.Realized D Γ c c' → SuffixStep D Γ f ts ts' → Value.Realized D Γ v w
  | cyclicResLoan : ∀ {v w c : Value} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
      {β₀ β : Lifetime} {f : BC.Value} {ts ts' : List BC.Value},
      v = .cyclicResLoan vis ℓ Α_c β₀ β f ts c → w = .cyclicResLoan vis ℓ Α_c β₀ β f ts' c →
      SuffixStep D Γ f ts ts' → Value.Realized D Γ v w
  | resBorrow : ∀ {v w : Value} {res : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
      {β : Option Lifetime} {p f₀ f : BC.Value} {ts ts' : List BC.Value},
      v = .resBorrow res ℓ α₀ α p ts β₀ β f₀ f → w = .resBorrow res ℓ α₀ α p ts' β₀ β f₀ f →
      SuffixStep D Γ p ts ts' → Value.Realized D Γ v w
  | cyclicResBorrow : ∀ {v w : Value} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
      {β : Option Lifetime} {f₀ f p : BC.Value} {ts ts' : List BC.Value},
      v = .cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts → w = .cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts' →
      SuffixStep D Γ p ts ts' → Value.Realized D Γ v w
  | activatedResLoan : ∀ {v w u : Value} {α β : Option Lifetime} {p c f f' : BC.Value},
      v = .activatedResLoan α p c β f u → w = .activatedResLoan α p c β f' u →
      AnnotStep D Γ f f' → Value.Realized D Γ v w
  | activatedResBorrow : ∀ {v w u : Value} {α β : Option Lifetime} {p p' f : BC.Value},
      v = .activatedResBorrow α p β f u → w = .activatedResBorrow α p' β f u →
      AnnotStep D Γ p p' → Value.Realized D Γ v w

end

/-- The moves along which the kill-step of Forgettable-MutableBorrow / -ReservedLoan is
    transported: from context `Γ`, killed lifetime `β^?`, content `v` and promise `τ_p`
    to `Γ'`, `β'^?`, `w` and `τ'_p`; `g` maps the content binders `H ∖ V`. Proof-only. -/
inductive KillStepMove (D : BC.DeclCtx) (Δ : TyVarCtx) (g : Finset Lifetime → Finset Lifetime)
    (Γ : LftCtx) (β : Option Lifetime) (v : Value) (τ_p : BC.Value)
    (Γ' : LftCtx) (β' : Option Lifetime) (w : Value) (τ'_p : BC.Value) : Prop where
  /-- Adding a fresh live lifetime `α` to the context (`Reorg-AddLifetime`). -/
  | addLive {α : Lifetime} {Γw : LftCtx} {Α_w : BC.LftSet} {allowDead : Bool} :
      D.WellFormed → Γ.fresh α → Γw.fresh α → v.ListsUnconstrained Γ.toLftCtx →
      Value.NotInHiddenLists β v → β ≠ some α →
      Value.WellFormed D Δ Γw Α_w v allowDead → Value.AllValidLifetimes Γw v →
      τ_p.WellFormedV D Δ.toBC → α ∉ τ_p.lifetimes →
      Γ' = Γ.addLive α → β' = β → w = v → τ'_p = τ_p → g = id →
      KillStepMove D Δ g Γ β v τ_p Γ' β' w τ'_p
  /-- A lifetime substitution `σ` compatible with `Γ`, injective on the hidden lists of the
      content, whose lifetimes are unconstrained in `Γ`. -/
  | substLifetimes {σ : Lifetime → Lifetime} (hc : LftSubstCompat σ Γ.toLftCtx) :
      (∀ x ∈ v.hiddenLists, ∀ y, σ y = σ x → y = x) → v.ListsUnconstrained Γ.toLftCtx →
      Value.NotInHiddenLists β v →
      Γ'.toLftCtx = @BC.LftCtx.substLifetimesTight σ Γ.toLftCtx hc → β' = β.map σ →
      w = v.substLifetimes σ → τ'_p = τ_p.substLifetimes σ → g = Finset.image σ →
      KillStepMove D Δ g Γ β v τ_p Γ' β' w τ'_p
  /-- The simplification `expandFn s c` of the content and of the promise. -/
  | expandFn {s : SymbolId} {c : Bool} :
      v.WeakWellFormed D Δ → v.GuardsAgree s c →
      Γ' = Γ → β' = β → w = v.expandFn s c → τ'_p = τ_p.expandFn s c → g = id →
      KillStepMove D Δ g Γ β v τ_p Γ' β' w τ'_p
  /-- A change of the stored cyclic sets of the content. -/
  | eraseCyclicSets :
      w.eraseCyclicSets = v.eraseCyclicSets →
      Γ' = Γ → β' = β → τ'_p = τ_p → g = id →
      KillStepMove D Δ g Γ β v τ_p Γ' β' w τ'_p
  /-- Hiding a visible shared loan of the content. -/
  | hide {P : PathElems} {ℓ : LoanId} {α : Option Lifetime} {u : Value} :
      Read v P (.shrLoan true ℓ α u) → Write v P (.shrLoan false ℓ α u) w →
      v.WeakWellFormed D Δ →
      Γ' = Γ → β' = β → τ'_p = τ_p → g = id →
      KillStepMove D Δ g Γ β v τ_p Γ' β' w τ'_p
  /-- A realization of a guided erasure in the content (`Value.Realized`). -/
  | realized {Γ_r : LftCtx} :
      Value.Realized D Γ_r v w → v.WeakWellFormed D Δ →
      Γ' = Γ → β' = β → τ'_p = τ_p → g = id →
      KillStepMove D Δ g Γ β v τ_p Γ' β' w τ'_p
  /-- A cyclic representation of the content with ordinary bases (`CyclicRepr`). -/
  | cyclicRepr {Γ_r : LftCtx} :
      CyclicRepr D Δ Γ_r v w → CyclicRepr.OrdinaryBases D Δ Γ_r v w → v.WeakWellFormed D Δ →
      Γ' = Γ → β' = β → τ'_p = τ_p → g = id →
      KillStepMove D Δ g Γ β v τ_p Γ' β' w τ'_p
  /-- Rebasing a cyclic reserved borrow of the content on a smaller promise. -/
  | rebaseCyclicBase {P : PathElems} {ℓ : LoanId} {Α_c : BC.LftSet} {b₀ : Lifetime}
      {γ : Option Lifetime} {future₀ future old new : BC.Value} {suffix : List BC.Value} :
      Read v P (.cyclicResBorrow ℓ Α_c b₀ γ future₀ future old suffix) →
      Write v P (.cyclicResBorrow ℓ Α_c b₀ γ future₀ future new suffix) w →
      BC.Subtype D Δ.toBC Γ.toLftCtx ∅ new old → v.WeakWellFormed D Δ →
      Γ' = Γ → β' = β → τ'_p = τ_p → g = id →
      KillStepMove D Δ g Γ β v τ_p Γ' β' w τ'_p
  /-- The initial-only preparation of the content (`InitialViews`). -/
  | initialViews {Γ_s : BC.LftCtx} :
      InitialViews D Δ Γ_s v w →
      Γ' = Γ → β' = β → τ'_p = τ_p → g = id →
      KillStepMove D Δ g Γ β v τ_p Γ' β' w τ'_p

/-- The kill-step of Forgettable-MutableBorrow / -ReservedLoan carries over, with the same
    hide set and fresh set, to a content with the same hidden lists, no new lifetime in the
    fresh set, every ghost view of the old content and the `local_vis` of the old content. -/
theorem KillStep.of_sameLists {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {β : Option Lifetime}
    {v w : Value} {τ_p : BC.Value} {H V S : Finset Lifetime}
    (hl : w.hiddenLists = v.hiddenLists) (ha : w.allLifetimes ⊆ v.allLifetimes ∪ S)
    (hS : ∀ x ∈ S, x ∉ V)
    (hg : ∀ κ, GhostView D v κ → GhostView D w κ)
    (hloc : Value.LocalVis H v → Value.LocalVis H w)
    (hk : KillStep D Δ Γ β v τ_p H V) : KillStep D Δ Γ β w τ_p H V := by
  obtain ⟨hV, hHl, hlv, κ_c, τ_c, hgv, hpre, hsub⟩ := hk
  refine ⟨Finset.subset_empty.mp fun x hx => ?_, hl ▸ hHl, hloc hlv, κ_c, τ_c, hg κ_c hgv,
    hl ▸ hpre, hl ▸ hsub⟩
  rw [← hV]
  obtain ⟨hxV, hx⟩ := Finset.mem_inter.mp hx
  refine Finset.mem_inter.mpr ⟨hxV, ?_⟩
  simp only [Finset.mem_union] at hx ⊢
  rcases hx with ((hx | hx) | hx) | hx
  · exact Or.inl (Or.inl (Or.inl hx))
  · rcases Finset.mem_union.mp (ha hx) with hx | hx
    · exact Or.inl (Or.inl (Or.inr hx))
    · exact absurd hxV (hS x hx)
  · exact Or.inl (Or.inr hx)
  · exact Or.inr hx

/-- The kill-step of Forgettable-MutableBorrow / -ReservedLoan along a `KillStepMove`, after a
    re-choice of the fresh set `V`. -/
theorem KillStep.move {D : BC.DeclCtx} {Δ : TyVarCtx} {g : Finset Lifetime → Finset Lifetime}
    {Γ Γ' : LftCtx} {β β' : Option Lifetime} {v w : Value} {τ_p τ'_p : BC.Value}
    {H V : Finset Lifetime}
    (hm : KillStepMove D Δ g Γ β v τ_p Γ' β' w τ'_p) (hk : KillStep D Δ Γ β v τ_p H V) :
    ∃ V' H', H' \ V' = g (H \ V) ∧ KillStep D Δ Γ' β' w τ'_p H' V' := by
  -- TODO(selfref): design G transport of the kill-step along the remaining moves (the drop of dead hidden loans and the hidden wrap are proved separately: `KillStep.dropDeadHidden`, `KillStep.hiddenWrap`, by `KillStep.of_sameLists` / `KillStep.of_write`): re-choice of the fresh set `V` away from the new lifetimes (`KillStep.rechoose`, which needs the lists of `v` live in `Γ` and `β^? ∉ lists(v)`: available in `addLive` and `substLifetimes`, to be threaded from `hidden_wf` for `eraseCyclicSets`), then the ghost-view algebra (P3a: `ghost_view(v, κ) ⇒ ∃ κ'. ghost_view(w, κ') ∧ κ' ≤ κ`) and `local_vis` preservation (P3d) per move; for `addLive` the A1 context commutes with `Γ ∪ {α}` (then `BC.ExtSubtype.addLive_killStep` on a well-formed ghost view free of `α`), for `substLifetimes` with the tight image (`BC.ExtSubtype.substLifetimesTight`), for `expandFn` the plain step by `BC.Subtype.expandRec` and the extended step by O7 (`BC.ExtSubtype` preserved by `expandFn`); `hide`, `realized`, `cyclicRepr`, `rebaseCyclicBase` and `initialViews` change the BC image, so the plain step must be re-derived from the new view.
  sorry

end BorrowCheck.LLBCA

end
