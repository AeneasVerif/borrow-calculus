module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.E2Core
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnonForms
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.UnderVar
public import BorrowCheck.LLBCA.HiddenCtx

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # Sources of the dead forms of `frozen_kill_steps` (E2, R0)

`reports/bc3-hcs-design-v17.md` R27.23 §1.2 and §5 (w2 items 4–6). Proof-only; stated over
existing definitions with explicit `HasType`/`Forgettable` conclusions.

* `Env.CoreSimInvariant.anonDeadForm`, `Env.SimInvariant.anonDeadForm`: a dead plain mutable
  borrow read in a persistent anonymous binding has its form in `Γ^Ω`, from `anon_droppable`
  and `var_frozen` (the explicit-conclusion form of `R22Scratch2.deadFormsAnon_of_simInv`);
  `Env.CoreSimInvariant.deadFormsAnon` packages it as the conjunct `dead_forms_anon` (all three
  in `AnonForms.lean`, with `Env.SimInvariant.deadFormsAnon`; R27.26 §3).
* `Env.wfForgettableDeadForm`: a dead plain mutable borrow read inside the content of a
  `⊥(some …)`, a VML, a non-reserved RL or a CRL has its form in `Γ^Ω`, from the content's
  `Forgettable` tie of `Value.WellFormed` and `Forgettable.anonDescend`.
* `Env.notPinnable_cases`: a non-pinnable, non-IFHC named path enters the content of one of
  ⊥/PMB/CMB/CRL/VML/RL(false). `Env.namedHiddenDeadSource` combines it with the previous item.

**§1 check (R27.22 §1, discharged).**
- The context of `anon_droppable` (`Env.CoreSimInvariant.anonDroppable`) is exactly
  `Env.hctx Γ (Env.consAnonList held Ω)`: no lift is needed.
- No dead plain borrow sits under a type-variable payload: `var_frozen` makes every payload
  frozen, and a plain dead borrow (view `∅`) is not frozen (`Read.frozen_var_ancestor`). -/

/-! ### Children of the content containers -/

/-- The only child of a pinned mutable borrow is its content. -/
theorem Value.childAt_pinnedMutBorrow_eq {ℓ : LoanId} {α₀ : Lifetime} {β : Option Lifetime}
    {τ_p_0 τ_p τ_c : BC.Ty} {v c : Value} {e : PathElem}
    (hc : (Value.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v).childAt e = some c) : c = v := by
  match e, hc with
  | .deref, hc => exact (Option.some.inj hc).symm
  | .bot, hc | .loan, hc | .var, hc | .cycle, hc | .field _, hc | .ifThenElse, hc => nomatch hc

/-- The only child of a cyclic mutable borrow is its content. -/
theorem Value.childAt_cyclicMutBorrow_eq {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v c : Value} {e : PathElem}
    (hc : (Value.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v).childAt e = some c) : c = v := by
  match e, hc with
  | .cycle, hc => exact (Option.some.inj hc).symm
  | .bot, hc | .loan, hc | .var, hc | .deref, hc | .field _, hc | .ifThenElse, hc => nomatch hc

/-! ### Item 5: contents with a `Forgettable` tie -/

/-! ### Item 6: non-pinnable named paths -/

/-- A value whose own hidden list is nonempty is an ADT value with that hidden list. -/
theorem Value.ownHidden_mem {v : Value} {η : Lifetime} (h : η ∈ v.ownHidden) :
    ∃ T n cons αs τs vs ηs ζ φ, v = .adt T n cons αs τs vs ηs ζ φ ∧ η ∈ ηs := by
  match v, h with
  | .adt T n cons αs τs vs ηs ζ φ, h => exact ⟨T, n, cons, αs, τs, vs, ηs, ζ, φ, rfl, h⟩
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .deadMutBorrow .., h | .cyclicMutLoan .., h | .cyclicMutBorrow .., h
  | .pinnedMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h | .shrLoan .., h
  | .shrBorrow .., h | .deadShrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h
  | .cyclicResBorrow .., h | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h
  | .box .., h | .bot .., h | .fnPtr .., h | .ifThenElse .., h =>
      simp [Value.ownHidden, Value.foldInfo] at h

/-- Inversion of `Value.PinBlocks`: a blocking value is a bottom, a PMB, a CMB, a CRL, a VML, a
    non-reserved RL, a dead borrow, or has an own hidden lifetime in `H`. -/
theorem Value.PinBlocks.shape_cases {H : Lifetime → Prop} {u : Value} (h : u.PinBlocks H) :
    (∃ o τ, u = .bot o τ) ∨
      (∃ ℓ α₀ β τ_p_0 τ_p τ_c v, u = .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v) ∨
      (∃ ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v, u = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v) ∨
      (∃ vis ℓ Α_c β₀ β τ_f τs v, u = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v) ∨
      (∃ α₀ α v τ_f τs, u = .virtualMutLoan α₀ α v τ_f τs) ∨
      (∃ ℓ α₀ α τ_p v vis β₀ β τ_f τs, u = .resLoan false ℓ α₀ α τ_p v vis β₀ β τ_f τs) ∨
      (∃ α τ_p_0 τ_p τ_c_0 τ_c v?, u = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v?) ∨
      (∃ α τ₀ τ v?, u = .deadShrBorrow α τ₀ τ v?) ∨
      (∃ η ∈ u.ownHidden, H η) := by
  match u, h with
  | .bot o τ, _ => exact .inl ⟨o, τ, rfl⟩
  | .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v, _ =>
      exact .inr (.inl ⟨ℓ, α₀, β, τ_p_0, τ_p, τ_c, v, rfl⟩)
  | .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v, _ =>
      exact .inr (.inr (.inl ⟨ℓ, Α_c, α, τ_p_0, τ_p, τ_c_0, τ_c, v, rfl⟩))
  | .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v, _ =>
      exact .inr (.inr (.inr (.inl ⟨vis, ℓ, Α_c, β₀, β, τ_f, τs, v, rfl⟩)))
  | .virtualMutLoan α₀ α v τ_f τs, _ =>
      exact .inr (.inr (.inr (.inr (.inl ⟨α₀, α, v, τ_f, τs, rfl⟩))))
  | .resLoan false ℓ α₀ α τ_p v vis β₀ β τ_f τs, _ =>
      exact .inr (.inr (.inr (.inr (.inr (.inl ⟨ℓ, α₀, α, τ_p, v, vis, β₀, β, τ_f, τs, rfl⟩)))))
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v?, _ =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨α, τ_p_0, τ_p, τ_c_0, τ_c, v?, rfl⟩))))))
  | .deadShrBorrow α τ₀ τ v?, _ =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨α, τ₀, τ, v?, rfl⟩)))))))
  | .resLoan true .., h | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h
  | .mutBorrow .., h | .cyclicMutLoan .., h | .fakeMutLoan .., h
  | .shrLoan .., h | .shrBorrow .., h | .resBorrow .., h
  | .activatedResBorrow .., h | .cyclicResBorrow .., h | .activatedResLoan .., h | .box .., h
  | .adt .., h | .fnPtr .., h | .ifThenElse .., h =>
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))))

/-- **`Env.notPinnable_cases`** (R27.23 §5 item 6): a path `π` of a named binding that reads a
    value, is not pinnable for `α₀` and does not lie inside a folded value hiding `α₀` or a
    lifetime of its chain enters the content `c` of a `⊥(some …)`, PMB, CMB, CRL, VML or
    non-reserved RL `u`: `π.projs = P₁ ++ e :: P₂` with `u` read at `P₁` and `c = u.e`. -/
theorem Env.notPinnable_cases {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {ad : Bool} (hwf : Env.WellFormed D Δ Γ Ω ad) {π : Path} {x : String} {root t : Value}
    {α₀ : Lifetime} (hb : Ω.bindings[π.pos]? = some (BC.Binder.named x, root))
    (hr : Read root π.projs t) (hnp : ¬ Ω.PinnablePath α₀ π)
    (hnifhc : ¬ Ω.InsideFoldedHidingChain π α₀) :
    ∃ P₁ e P₂ u c, π.projs = P₁ ++ e :: P₂ ∧ Read root P₁ u ∧ u.childAt e = some c ∧
      Read c P₂ t ∧
      ((∃ τ, u = .bot (some c) τ) ∨
        (∃ ℓ α₀ β τ_p_0 τ_p τ_c, u = .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c c) ∨
        (∃ ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c, u = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c) ∨
        (∃ vis ℓ Α_c β₀ β τ_f τs, u = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c) ∨
        (∃ α₀ α τ_f τs, u = .virtualMutLoan α₀ α c τ_f τs) ∨
        (∃ ℓ α₀ α τ_p vis β₀ β τ_f τs, u = .resLoan false ℓ α₀ α τ_p c vis β₀ β τ_f τs) ∨
        (∃ α τ_p_0 τ_p τ_c_0 τ_c, u = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some c)) ∨
        (∃ α τ₀ τ, u = .deadShrBorrow α τ₀ τ (some c))) := by
  have hblk : ∃ P₁ e P₂ u, π.projs = P₁ ++ e :: P₂ ∧ Read root P₁ u ∧
      u.PinBlocks (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) := by
    by_contra hn
    refine hnp ⟨x, root, hb, fun P₁ e P₂ u hπ hu hbl => hn ⟨P₁, e, P₂, u, hπ, hu, hbl⟩⟩
  obtain ⟨P₁, e, P₂, u, hπ, hu, hbl⟩ := hblk
  have hrd := hr
  rw [hπ] at hrd
  obtain ⟨u', hu', hrest⟩ := Read.split hrd
  obtain rfl := Read.det hu hu'
  obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hrest
  refine ⟨P₁, e, P₂, u, c, hπ, hu, hc, hrc, ?_⟩
  rcases hbl.shape_cases with ⟨o, τ, rfl⟩ | ⟨ℓ, α₀', β, τ_p_0, τ_p, τ_c, v, rfl⟩ |
      ⟨ℓ, Α_c, α, τ_p_0, τ_p, τ_c_0, τ_c, v, rfl⟩ | ⟨vis, ℓ, Α_c, β₀, β, τ_f, τs, v, rfl⟩ |
      ⟨α₀', α, v, τ_f, τs, rfl⟩ | ⟨ℓ, α₀', α, τ_p, v, vis, β₀, β, τ_f, τs, rfl⟩ |
      ⟨α, τ_p_0, τ_p, τ_c_0, τ_c, v?, rfl⟩ | ⟨α, τ₀, τ, v?, rfl⟩ | ⟨η, hη, hH⟩
  · cases o with
    | none => exact (Value.childAt_botNone hc).elim
    | some v =>
        obtain rfl := Value.childAt_botSome_eq hc
        exact .inl ⟨τ, rfl⟩
  · obtain rfl := Value.childAt_pinnedMutBorrow_eq hc
    exact .inr (.inl ⟨ℓ, α₀', β, τ_p_0, τ_p, τ_c, rfl⟩)
  · obtain rfl := Value.childAt_cyclicMutBorrow_eq hc
    exact .inr (.inr (.inl ⟨ℓ, Α_c, α, τ_p_0, τ_p, τ_c_0, τ_c, rfl⟩))
  · obtain rfl := Value.childAt_cyclicResLoan_eq hc
    exact .inr (.inr (.inr (.inl ⟨vis, ℓ, Α_c, β₀, β, τ_f, τs, rfl⟩)))
  · obtain rfl := Value.childAt_virtualMutLoan_eq hc
    exact .inr (.inr (.inr (.inr (.inl ⟨α₀', α, τ_f, τs, rfl⟩))))
  · obtain rfl := Value.childAt_resLoan_eq hc
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨ℓ, α₀', α, τ_p, vis, β₀, β, τ_f, τs, rfl⟩)))))
  · cases v? with
    | none => cases e with | _ => simp [Value.childAt] at hc
    | some w =>
        cases e with
        | bot =>
            obtain rfl := Option.some.inj hc
            exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨α, τ_p_0, τ_p, τ_c_0, τ_c, rfl⟩))))))
        | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  · cases v? with
    | none => cases e with | _ => simp [Value.childAt] at hc
    | some w =>
        cases e with
        | bot =>
            obtain rfl := Option.some.inj hc
            exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨α, τ₀, τ, rfl⟩))))))
        | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  · exfalso
    obtain ⟨T, n, cons, αs, τs, vs, ηs, ζ, φ, rfl, hηs⟩ := Value.ownHidden_mem hη
    cases cons with
    | false =>
        refine hnifhc ⟨⟨π.pos, P₁⟩, e, P₂, T, n, αs, τs, vs, ηs, ζ, φ, rfl, hπ,
          EnvRead.iff_bindings.mpr ⟨_, root, hb, hu⟩, ?_⟩
        rcases hH with rfl | hch
        · exact .inl hηs
        · exact .inr ⟨η, hηs, hch⟩
    | true =>
        have hw := (hwf.bindingsWf _ (List.mem_of_getElem? hb)).read_at hu hwf.declsWf
        obtain ⟨T_d, -, -, -, -, -, hcons, -⟩ := hw
        rw [(hcons rfl).1] at hηs
        exact absurd hηs List.not_mem_nil

/-- **Sources of a named, non-pinnable, non-IFHC dead subject** (R27.23 §1.2, current-frame
    named row): its form holds in `Γ^Ω` (it enters a `⊥(some …)`, VML, RL(false) or CRL
    content), or it enters the content of a PMB or a CMB (the `pinned_dead_forms` rows). -/
theorem Env.namedHiddenDeadSource {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_v : LftCtx} {Ω : Env}
    {ad : Bool} (hwf : Env.WellFormed D Δ Γ Ω ad) (hvf : Env.VarPayloadsFrozen Γ_v Ω)
    {π : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hb : Ω.bindings[π.pos]? = some (BC.Binder.named x, root))
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) (hnp : ¬ Ω.PinnablePath α₀ π)
    (hnifhc : ¬ Ω.InsideFoldedHidingChain π α₀) :
    HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p ∨
      ∃ P₁ e P₂ u, π.projs = P₁ ++ e :: P₂ ∧ Read root P₁ u ∧
        ((∃ ℓ' α₀' β τ_p_0' τ_p' τ_c v, u = .pinnedMutBorrow ℓ' α₀' β τ_p_0' τ_p' τ_c v) ∨
          (∃ ℓ' Α_c α τ_p_0' τ_p' τ_c_0 τ_c v,
            u = .cyclicMutBorrow ℓ' Α_c α τ_p_0' τ_p' τ_c_0 τ_c v)) := by
  obtain ⟨b, root', hb', hrd⟩ := EnvRead.iff_bindings.mp hr
  rw [hb] at hb'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  obtain ⟨P₁, e, P₂, u, c, hπ, hu, -, -, hshape⟩ := Env.notPinnable_cases hwf hb hrd hnp hnifhc
  have hu' : EnvRead Ω ⟨π.pos, P₁⟩ u := EnvRead.iff_bindings.mpr ⟨_, root, hb, hu⟩
  rcases hshape with ⟨τ, rfl⟩ | ⟨ℓ', α₀', β, τ_p_0', τ_p', τ_c, rfl⟩ |
      ⟨ℓ', Α_c, α, τ_p_0', τ_p', τ_c_0, τ_c, rfl⟩ | ⟨vis, ℓ', Α_c, β₀, β, τ_f, τs, rfl⟩ |
      ⟨α₀', α, τ_f, τs, rfl⟩ | ⟨ℓ', α₀', α, τ_p', vis, β₀, β, τ_f, τs, rfl⟩ |
      ⟨α, τ_p_0', τ_p', τ_c_0, τ_c, rfl⟩ | ⟨α, τ₀, τ, rfl⟩
  · exact .inl (Env.wfForgettableDeadForm_varFrozen hwf hvf hπ hu' (.inl ⟨c, τ, rfl⟩) hr)
  · exact .inr ⟨P₁, e, P₂, _, hπ, hu, .inl ⟨ℓ', α₀', β, τ_p_0', τ_p', τ_c, c, rfl⟩⟩
  · exact .inr ⟨P₁, e, P₂, _, hπ, hu, .inr ⟨ℓ', Α_c, α, τ_p_0', τ_p', τ_c_0, τ_c, c, rfl⟩⟩
  · exact .inl (Env.wfForgettableDeadForm_varFrozen hwf hvf hπ hu'
      (.inr (.inr (.inr (.inl ⟨vis, ℓ', Α_c, β₀, β, τ_f, τs, c, rfl⟩)))) hr)
  · exact .inl (Env.wfForgettableDeadForm_varFrozen hwf hvf hπ hu'
      (.inr (.inl ⟨α₀', α, c, τ_f, τs, rfl⟩)) hr)
  · exact .inl (Env.wfForgettableDeadForm_varFrozen hwf hvf hπ hu'
      (.inr (.inr (.inl ⟨ℓ', α₀', α, τ_p', c, vis, β₀, β, τ_f, τs, rfl⟩))) hr)
  · exact .inl (Env.wfForgettableDeadForm_varFrozen hwf hvf hπ hu'
      (.inr (.inr (.inr (.inr (.inl ⟨α, τ_p_0', τ_p', τ_c_0, τ_c, c, rfl⟩))))) hr)
  · exact .inl (Env.wfForgettableDeadForm_varFrozen hwf hvf hπ hu'
      (.inr (.inr (.inr (.inr (.inr ⟨α, τ₀, τ, c, rfl⟩))))) hr)

/-! ### `unfit_frozen` is derived (R27.27 §1a) -/

/-- **`unfit_frozen` from its sources** (R27.27 §1a). In a well-formed environment satisfying L7.2
    (`Env.HiddenPinned2`), `var_frozen`, `dead_forms_outer` and `pinned_dead_forms`, a dead plain
    mutable borrow of a named binding that lacks its form and is not IFHC is in the class
    `Env.BadHeaderClass`:
    * outside the current frame, by the contrapositive of `dead_forms_outer`;
    * otherwise, if `α₀` were hidden and unprotected, L7.2 makes its path non-pinnable, so it enters
      a `⊥(some …)`/VML/`RL(false)`/CRL content (form from the WF `Forgettable`,
      `Env.namedHiddenDeadSource`) or a PMB/CMB content (form from `pinned_dead_forms`): both
      contradict the missing form. -/
theorem Env.unfitFrozen_of {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ_v : LftCtx} {Ω : Env}
    {ad : Bool} (hwf : Env.WellFormed D Δ Γ Ω ad) (h72 : Env.HiddenPinned2 Γ Ω)
    (hvf : Env.VarPayloadsFrozen Γ_v Ω) (hdfo : Env.DeadFormsOuter D Δ Γ Ω)
    (hpdf : Env.PinnedDeadForms D Δ Γ Ω) : Env.UnfitFrozen D Δ Γ Ω := by
  intro π_b ℓ α₀ τ_p_0 τ_p w hr hnty hnifhc hnamed
  obtain ⟨x, root, hb⟩ := hnamed
  refine ⟨fun ho => ?_, fun _ => ?_⟩
  · rcases hdfo π_b ℓ α₀ τ_p_0 τ_p w hr hnifhc ho with h | hf
    · exact absurd h hnty
    · exact hf
  · by_contra hn
    have hh : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω := by
      rw [not_or, not_not] at hn
      exact Finset.mem_sdiff.mpr hn
    have hnp : ¬ Ω.PinnablePath α₀ π_b := fun hpin =>
      (Finset.mem_sdiff.mp hh).2
        (h72 π_b ℓ α₀ none τ_p_0 τ_p w hr hpin (List.mem_toFinset.mp (Finset.mem_sdiff.mp hh).1))
    rcases Env.namedHiddenDeadSource hwf hvf hb hr hnp hnifhc with h | ⟨P₁, e, P₂, u, hπ, hu, hpc⟩
    · exact hnty h
    · exact hnty (hpdf π_b ℓ α₀ τ_p_0 τ_p w hr ⟨.named x, root, P₁, e, P₂, u, hb, hπ, hu, hpc⟩
        hh hnifhc)

/-- **`Env.SimInvariant.unfitFrozen`** (R27.27 §1a): `unfit_frozen` follows from the other
    conjuncts of the simulation invariant (well-formedness, L7.2, `var_frozen`, `dead_forms_outer`,
    `pinned_dead_forms`); it is derived, not a field (`doc/Proofs/llbca.typ`, § Self-referential
    values). -/
theorem Env.SimInvariant.unfitFrozen {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held : List Value} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ held Ω) :
    Env.UnfitFrozen D Δ Γ (Env.consAnonList held Ω) :=
  Env.unfitFrozen_of hinv.core.wellFormedAndLive.toWellFormed hinv.hiddenPinned2 hinv.varFrozen
    hinv.deadFormsOuter hinv.pinnedDeadForms

end BorrowCheck.LLBCA

end
