module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.ProtWP2
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.Held

/-!
# The stage-7 conjuncts at the call-side producers

Transport lemmas for `hidden_pinned` conjunct 2 (L7.2, `Env.HiddenPinned2`) and
`anchors_acyclic` (L10, `Env.AnchorsAcyclic`), stated twice:
- against the real bodies (proved);
- against the stage-7 aliases `Env.HiddenPinned2W` and `Env.AnchorsAcyclicW`.

The aliases are reducible to the real bodies, and `….ofReal` / `….real` are the identity, so the
alias lemmas are the real lemmas. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- L10 for an environment whose anchor pairs are anchor pairs of an acyclic one. -/
theorem Env.AnchorsAcyclic.of_anchors {Ω Ω' : Env} (h : Env.AnchorsAcyclic Ω)
    (hsub : ∀ p ∈ Ω'.anchors, p ∈ Ω.anchors) : Env.AnchorsAcyclic Ω' :=
  fun ζ hζ => h ζ (Relation.TransGen.mono (fun a b (hp : (a, b) ∈ Ω'.anchors) => hsub _ hp) ζ ζ hζ)

/-- `Env.AnchorsAcyclic.of_anchors` at the alias. -/
theorem Env.AnchorsAcyclicW.of_anchors {Ω Ω' : Env} (h : Env.AnchorsAcyclicW Ω)
    (hsub : ∀ p ∈ Ω'.anchors, p ∈ Ω.anchors) : Env.AnchorsAcyclicW Ω' :=
  .ofReal (Env.AnchorsAcyclic.of_anchors h.real hsub)

/-- Blocking pinning is monotone in the pinning lifetimes. -/
theorem Value.PinBlocks.mono {H H' : Lifetime → Prop} {w : Value} (hb : w.PinBlocks H)
    (hH : ∀ η, H η → H' η) : w.PinBlocks H' := by
  have hmono : ∀ {s : List Lifetime}, (∃ η ∈ s, H η) → ∃ η ∈ s, H' η :=
    fun ⟨η, hη, hη'⟩ => ⟨η, hη, hH η hη'⟩
  cases w with
  | resLoan res =>
      cases res with
      | false => simp only [Value.PinBlocks]
      | true =>
          simp only [Value.PinBlocks] at hb ⊢
          exact hmono hb
  | bot | pinnedMutBorrow | cyclicMutBorrow | cyclicResLoan | virtualMutLoan | deadMutBorrow
  | deadShrBorrow =>
      simp only [Value.PinBlocks]
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | fakeMutLoan
  | shrLoan | shrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow
  | activatedResLoan | box | adt | variants | fnPtr | ifThenElse =>
      simp only [Value.PinBlocks] at hb ⊢
      exact hmono hb

/-- A reserved loan blocks pinning exactly when it is no longer reserved. -/
@[simp] theorem Value.PinBlocks.resLoan_iff {H : Lifetime → Prop} {res : Bool} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Ty} {v_c : Value} {vis : Bool}
    {β₀ : Lifetime} {β : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} :
    (Value.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).PinBlocks H ↔ res = false := by
  cases res with | false | true => simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo]

/-- Pinnability for fewer lifetimes: a path pinnable for `H'` is pinnable for every `H ⊆ H'`. -/
theorem Value.PinnableAlong.mono {H H' : Lifetime → Prop} {v : Value} {P : PathElems}
    (h : v.PinnableAlong H' P) (hH : ∀ η, H η → H' η) : v.PinnableAlong H P := by
  have hmono : ∀ {s : List Lifetime}, (∃ η ∈ s, H η) → ∃ η ∈ s, H' η :=
    fun ⟨η, hη, hη'⟩ => ⟨η, hη, hH η hη'⟩
  have key : ∀ w : Value, w.PinBlocks H → w.PinBlocks H' := by
    intro w hb
    cases w with
    | resLoan res =>
        cases res with
        | false => simp only [Value.PinBlocks]
        | true =>
            simp only [Value.PinBlocks] at hb ⊢
            exact hmono hb
    | bot | pinnedMutBorrow | cyclicMutBorrow | cyclicResLoan | virtualMutLoan | deadMutBorrow
    | deadShrBorrow =>
        simp only [Value.PinBlocks]
    | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | fakeMutLoan
    | shrLoan | shrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow
    | activatedResLoan | box | adt | variants | fnPtr | ifThenElse =>
        simp only [Value.PinBlocks] at hb ⊢
        exact hmono hb
  exact fun P₁ e P₂ w hP hr hb => h P₁ e P₂ w hP hr (key w hb)

/-- **L7.2 for an environment whose named bindings are named bindings of a source satisfying it**,
    with no more hidden lifetimes, at least the anchor pairs, and a context with at least the
    live lifetimes. A mutable borrow at a pinnable path of the target is one of the source: its
    chain only grows, so pinnability for it in the target gives pinnability in the source. -/
theorem Env.HiddenPinned2.of_named {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.HiddenPinned2 Γ Ω)
    (hnamed : ∀ (x : String) (root : Value),
      (BC.Binder.named x, root) ∈ Ω'.bindings → (BC.Binder.named x, root) ∈ Ω.bindings ∨
        ∀ P ℓ α₀ α τ_p_0 τ_p w, ¬ Read root P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) (hhid' : ∀ a ∈ Ω.hidden, a ∈ Ω'.hidden)
    (hanc : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) (hlive : Γ.live ⊆ Γ'.live) :
    Env.HiddenPinned2 Γ' Ω' := by
  intro π ℓ α₀ α τ_p_0 τ_p w hr hpin hα
  obtain ⟨x, root, hget, hpa⟩ := hpin
  have hrd : Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    cases hr with
    | base hl hrd =>
        have hl' : Ω'.lookup π.pos = some root := by simp [Env.lookup, hget]
        obtain rfl := Option.some.inj (hl.symm.trans hl')
        exact hrd
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp
    ((hnamed _ _ (List.mem_of_getElem? hget)).resolve_right fun h => h _ _ _ _ _ _ _ hrd)
  have hr₀ : EnvRead Ω ⟨j, π.projs⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    .base (by simp [Env.lookup, hj]) hrd
  have hpin₀ : Ω.PinnablePath α₀ ⟨j, π.projs⟩ := by
    refine ⟨x, root, hj, ?_⟩
    have hpa' : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω'.chain α₀) π.projs := hpa
    exact hpa'.mono fun η (hη : η = α₀ ∨ η ∈ Ω.chain α₀) =>
      hη.imp_right fun hc => Env.chain_mono hhid' hanc α₀ hc
  exact Env.reach_mono_of_anchors hlive hanc (h _ _ _ _ _ _ _ hr₀ hpin₀ (hhid _ hα))

/-- `Env.HiddenPinned2.of_named` at the alias. -/
theorem Env.HiddenPinned2W.of_named {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.HiddenPinned2W Γ Ω)
    (hnamed : ∀ (x : String) (root : Value),
      (BC.Binder.named x, root) ∈ Ω'.bindings → (BC.Binder.named x, root) ∈ Ω.bindings ∨
        ∀ P ℓ α₀ α τ_p_0 τ_p w, ¬ Read root P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) (hhid' : ∀ a ∈ Ω.hidden, a ∈ Ω'.hidden)
    (hanc : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) (hlive : Γ.live ⊆ Γ'.live) :
    Env.HiddenPinned2W Γ' Ω' :=
  .ofReal (Env.HiddenPinned2.of_named h.real hnamed hhid hhid' hanc hlive)

/-- **L7.2 for an environment whose named bindings are named bindings of a source with held
    values, or those held values** (call entry, the return destination): a mutable borrow at a
    pinnable path of a named binding of the target that was a held value has `α₀` protected by
    P33 (`Env.HeldPinned2`), with the same chain and hidden lifetimes. -/
theorem Env.HiddenPinned2.of_held {Γ Γ' : BC.LftCtx} {held : List Value} {Ω₀ Ω' : Env}
    (h : Env.HiddenPinned2 Γ (Env.consAnonList held Ω₀)) (hh : Env.HeldPinned2 Γ held Ω₀)
    (hnamed : ∀ (x : String) (root : Value),
      (BC.Binder.named x, root) ∈ Ω'.bindings →
        (BC.Binder.named x, root) ∈ (Env.consAnonList held Ω₀).bindings ∨ root ∈ held ∨
        ∀ P ℓ α₀ α τ_p_0 τ_p w, ¬ Read root P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hhid : ∀ a ∈ Ω'.hidden, a ∈ (Env.consAnonList held Ω₀).hidden)
    (hhid' : ∀ a ∈ (Env.consAnonList held Ω₀).hidden, a ∈ Ω'.hidden)
    (hanc : ∀ p ∈ (Env.consAnonList held Ω₀).anchors, p ∈ Ω'.anchors)
    (hlive : Γ.live ⊆ Γ'.live) :
    Env.HiddenPinned2 Γ' Ω' := by
  intro π ℓ α₀ α τ_p_0 τ_p w hr hpin hα
  obtain ⟨x, root, hget, hpa⟩ := hpin
  have hrd : Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    cases hr with
    | base hl hrd =>
        have hl' : Ω'.lookup π.pos = some root := by simp [Env.lookup, hget]
        obtain rfl := Option.some.inj (hl.symm.trans hl')
        exact hrd
  have hpa' : root.PinnableAlong
      (fun η => η = α₀ ∨ η ∈ (Env.consAnonList held Ω₀).chain α₀) π.projs := by
    have hpa₀ : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω'.chain α₀) π.projs := hpa
    exact hpa₀.mono fun η (hη : η = α₀ ∨ η ∈ (Env.consAnonList held Ω₀).chain α₀) =>
      hη.imp_right fun hc => Env.chain_mono hhid' hanc α₀ hc
  rcases hnamed _ _ (List.mem_of_getElem? hget) with hm | hm | hm
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
    exact Env.reach_mono_of_anchors hlive hanc
      (h ⟨j, π.projs⟩ _ _ _ _ _ _ (.base (by unfold Env.lookup; rw [hj]; rfl) hrd)
        ⟨x, root, hj, hpa'⟩
        (hhid _ hα))
  · exact Env.reach_mono_of_anchors hlive hanc (hh root hm _ _ _ _ _ _ _ hrd hpa' (hhid _ hα))
  · exact absurd hrd (hm _ _ _ _ _ _ _)

/-- `Env.HiddenPinned2.of_held` at the alias. -/
theorem Env.HiddenPinned2W.of_held {Γ Γ' : BC.LftCtx} {held : List Value} {Ω₀ Ω' : Env}
    (h : Env.HiddenPinned2W Γ (Env.consAnonList held Ω₀)) (hh : Env.HeldPinned2 Γ held Ω₀)
    (hnamed : ∀ (x : String) (root : Value),
      (BC.Binder.named x, root) ∈ Ω'.bindings →
        (BC.Binder.named x, root) ∈ (Env.consAnonList held Ω₀).bindings ∨ root ∈ held ∨
        ∀ P ℓ α₀ α τ_p_0 τ_p w, ¬ Read root P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hhid : ∀ a ∈ Ω'.hidden, a ∈ (Env.consAnonList held Ω₀).hidden)
    (hhid' : ∀ a ∈ (Env.consAnonList held Ω₀).hidden, a ∈ Ω'.hidden)
    (hanc : ∀ p ∈ (Env.consAnonList held Ω₀).anchors, p ∈ Ω'.anchors)
    (hlive : Γ.live ⊆ Γ'.live) :
    Env.HiddenPinned2W Γ' Ω' :=
  .ofReal (Env.HiddenPinned2.of_held h.real hh hnamed hhid hhid' hanc hlive)

/-- **P33 across a change of the binders and of the context** (the callee's frame popped, its
    context left): the same values, so the same hidden lifetimes, anchor pairs and chains; the
    protected lifetimes grow with the live ones. -/
theorem Env.HeldPinned2.of_values_eq {Γ Γ' : BC.LftCtx} {held : List Value} {Ω Ω' : Env}
    (h : Env.HeldPinned2 Γ held Ω) (heq : Ω'.bindings.map Prod.snd = Ω.bindings.map Prod.snd)
    (hl : Γ.live ⊆ Γ'.live) : Env.HeldPinned2 Γ' held Ω' := by
  have e : ∀ E : Env, E.hidden = (E.bindings.map Prod.snd).flatMap Value.hidden := by
    intro E
    simp only [Env.hidden, List.flatMap_map]
  have hH : ∀ a, a ∈ (Env.consAnonList held Ω').hidden ↔ a ∈ (Env.consAnonList held Ω).hidden := by
    have hc : ∀ E : Env, (Env.consAnonList held E).bindings.map Prod.snd =
        held ++ E.bindings.map Prod.snd := by
      intro E
      simp [Env.bindings_consAnonList, List.map_map]
    intro a
    rw [e, e, hc, hc, heq]
  have hA : ∀ p, p ∈ (Env.consAnonList held Ω').anchors ↔
      p ∈ (Env.consAnonList held Ω).anchors := fun p => by
    rw [Env.anchors_consAnonList, Env.anchors_consAnonList, Env.anchors_of_values_eq heq]
  intro v hv P ℓ α₀ α τ_p_0 τ_p w hr hpin hα
  rw [Env.chain_congr_perm hH hA] at hpin
  exact Env.prot_mono_of_anchors hl (fun p hp => (hA p).mpr hp)
    (h v hv P ℓ α₀ α τ_p_0 τ_p w hr hpin ((hH α₀).mp hα))

/-- The named bindings of a stack of held values over `Ω` are those of `Ω`. -/
theorem Env.consAnonList_named {held held' : List Value} {Ω : Env} {x : String} {root : Value}
    (h : (BC.Binder.named x, root) ∈ (Env.consAnonList held' Ω).bindings) :
    (BC.Binder.named x, root) ∈ (Env.consAnonList held Ω).bindings := by
  simp only [Env.bindings_consAnonList, List.mem_append, List.mem_map] at h ⊢
  rcases h with ⟨_, _, he⟩ | h
  · cases he
  · exact .inr h

/-- A bottom without content holds no mutable borrow. -/
theorem Value.not_read_mutBorrow_bot {τ : BC.Ty} {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} :
    ¬ Read (.bot none τ) P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
  intro h
  cases P with
  | nil => cases Read.det h (.base rfl rfl)
  | cons e P =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp h
      cases e with | deref | loan | cycle | bot | var | field | ifThenElse => simp [Value.childAt] at hc

/-- A named binding of an update by a value holding no mutable borrow is a named binding of the
    source, or holds no mutable borrow. -/
theorem Env.named_of_update {Ω : Env} {i : Nat} {v : Value}
    (hv : ∀ P ℓ α₀ α τ_p_0 τ_p w, ¬ Read v P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) {x : String}
    {root : Value} (h : (BC.Binder.named x, root) ∈ (Ω.update i v).bindings) :
    (BC.Binder.named x, root) ∈ Ω.bindings ∨
      ∀ P ℓ α₀ α τ_p_0 τ_p w, ¬ Read root P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
  rcases Env.mem_bindings_update Ω i v _ h with h | ⟨he, -⟩
  · exact .inl h
  · change root = v at he
    subst he
    exact .inr hv

/-- L7.2 across a change of the held values keeping the hidden lifetimes and the anchor pairs. -/
theorem Env.HiddenPinned2W.stack {Γ : BC.LftCtx} {held held' : List Value} {Ω : Env}
    (h : Env.HiddenPinned2W Γ (Env.consAnonList held Ω))
    (hhid : ∀ a, a ∈ (Env.consAnonList held' Ω).hidden ↔ a ∈ (Env.consAnonList held Ω).hidden)
    (hanc : ∀ p, p ∈ (Env.consAnonList held' Ω).anchors ↔
      p ∈ (Env.consAnonList held Ω).anchors) :
    Env.HiddenPinned2W Γ (Env.consAnonList held' Ω) :=
  h.of_named (fun _ _ hi => .inl (Env.consAnonList_named hi)) (fun a ha => (hhid a).mp ha)
    (fun a ha => (hhid a).mpr ha) (fun p hp => (hanc p).mpr hp) subset_rfl

/-- L10 across a change of the held values keeping the anchor pairs. -/
theorem Env.AnchorsAcyclicW.stack {held held' : List Value} {Ω : Env}
    (h : Env.AnchorsAcyclicW (Env.consAnonList held Ω))
    (hanc : ∀ p, p ∈ (Env.consAnonList held' Ω).anchors ↔
      p ∈ (Env.consAnonList held Ω).anchors) :
    Env.AnchorsAcyclicW (Env.consAnonList held' Ω) :=
  h.of_anchors fun p hp => (hanc p).mp hp

/-! ### L7.2 across a write of a value holding no mutable borrow -/

/-- A write below a node keeps the node's constructor and header, hence whether it blocks
    pinning. -/
theorem Write.pinBlocks_iff {old nt r : Value} {e : PathElem} {S : PathElems}
    {H : Lifetime → Prop} (h : Write old (e :: S) nt r) : r.PinBlocks H ↔ old.PinBlocks H := by
  cases h with
  | base =>
      subst_vars
      exact absurd ‹e :: S = []› (List.cons_ne_nil _ _)
  | resLoan =>
      subst_vars
      simp only [Value.PinBlocks.resLoan_iff]
  | var | derefBox | derefMutBorrow | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
  | fakeMutLoan | bot | shrLoan | activatedResBorrow | activatedResLoan | cyclicResLoan
  | fieldTuple | fieldAdt | fieldVariants | ifThenElse | deadMutBorrow | deadShrBorrow =>
      subst_vars
      simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo]

/-- A write below a mutable borrow keeps it a mutable borrow with the same fields. -/
theorem Write.eq_mutBorrow {old nt : Value} {e : PathElem} {S : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (h : Write old (e :: S) nt (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    ∃ w₀, old = .mutBorrow ℓ α₀ α τ_p_0 τ_p w₀ := by
  cases h with
  | base | var | derefBox | derefMutBorrow | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
  | fakeMutLoan | bot | shrLoan | activatedResBorrow | resLoan | activatedResLoan | cyclicResLoan
  | fieldTuple | fieldAdt | fieldVariants | ifThenElse | deadMutBorrow | deadShrBorrow => simp_all

/-- **A pinnable mutable borrow after a write of a value holding none** was a pinnable mutable
    borrow with the same initial lifetime before it, for fewer pinning lifetimes. -/
theorem Write.pinnable_mutBorrow {root root' nt : Value} {P R : PathElems}
    {H H' : Lifetime → Prop} (hw : Write root P nt root')
    (hnt : ∀ S ℓ α₀ α τ_p_0 τ_p w, ¬ Read nt S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hH : ∀ η, H η → H' η) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hr : Read root' R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hp : root'.PinnableAlong H' R) :
    (∃ w₀, Read root R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀)) ∧ root.PinnableAlong H R := by
  constructor
  · rcases Write.read_cases hw hr with ⟨-, h⟩ | ⟨S, rfl, hS⟩ | ⟨S, -, hS, old, hold, hwo⟩
    · exact ⟨w, h⟩
    · exact absurd hS (hnt _ _ _ _ _ _ _)
    · cases S with
      | nil => exact absurd rfl hS
      | cons e S =>
          obtain ⟨w₀, rfl⟩ := Write.eq_mutBorrow hwo
          exact ⟨w₀, hold⟩
  · intro R₁ e R₂ x hR hx hb
    rw [hR] at hr
    obtain ⟨x', hx', hrest⟩ := hr.split
    have hnb := hp R₁ e R₂ x' hR hx'
    rcases Write.read_cases hw hx' with ⟨-, h⟩ | ⟨S, rfl, hS⟩ | ⟨S, -, hS, old, hold, hwo⟩
    · obtain rfl := Read.det h hx
      exact hnb (hb.mono hH)
    · exact hnt _ _ _ _ _ _ _ (hS.append hrest)
    · obtain rfl := Read.det hold hx
      cases S with
      | nil => exact hS rfl
      | cons e' S =>
          exact hnb ((Write.pinBlocks_iff hwo).mpr (hb.mono hH))

/-- **L7.2 across a write of a value holding no mutable borrow**, for a target whose named
    bindings are those of the written environment, with the same hidden lifetimes and at least the
    anchor pairs. -/
theorem Env.HiddenPinned2.write_noMB {Γ : BC.LftCtx} {Ω Ω₁ Ω' : Env} {π : Path} {nt : Value}
    (h : Env.HiddenPinned2 Γ Ω) (hw : EnvWrite Ω π nt Ω₁)
    (hnt : ∀ S ℓ α₀ α τ_p_0 τ_p w, ¬ Read nt S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnamed : ∀ (x : String) (root : Value),
      (BC.Binder.named x, root) ∈ Ω'.bindings → (BC.Binder.named x, root) ∈ Ω₁.bindings)
    (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) (hhid' : ∀ a ∈ Ω.hidden, a ∈ Ω'.hidden)
    (hanc : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) : Env.HiddenPinned2 Γ Ω' := by
  intro π' ℓ α₀ α τ_p_0 τ_p w hr hpin hα
  obtain ⟨x, root', hget, hpa⟩ := hpin
  have hrd : Read root' π'.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    cases hr with
    | base hl hrd =>
        have hl' : Ω'.lookup π'.pos = some root' := by simp [Env.lookup, hget]
        obtain rfl := Option.some.inj (hl.symm.trans hl')
        exact hrd
  have hH : ∀ η, (η = α₀ ∨ η ∈ Ω.chain α₀) → (η = α₀ ∨ η ∈ Ω'.chain α₀) :=
    fun η hη => hη.imp_right fun hc => Env.chain_mono hhid' hanc α₀ hc
  have hpa' : root'.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω'.chain α₀) π'.projs := hpa
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (hnamed _ _ (List.mem_of_getElem? hget))
  obtain ⟨r₀, r₁, hl₀, hwr, hE⟩ : ∃ r₀ r₁, Ω.lookup π.pos = some r₀ ∧ Write r₀ π.projs nt r₁ ∧
      Ω₁ = Ω.update π.pos r₁ := by
    cases hw with
    | base hl hwr hE => exact ⟨_, _, hl, hwr, hE⟩
  subst hE
  obtain ⟨⟨b, r⟩, hget₀, hr₀⟩ := Option.map_eq_some_iff.mp hl₀
  change r = r₀ at hr₀
  subst hr₀
  rw [Env.bindings_update _ _ _ hget₀] at hj
  have hfin : ∃ (j' : Nat) (root : Value), Ω.bindings[j']? = some (BC.Binder.named x, root) ∧
      (∃ w₀, Read root π'.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀)) ∧
      root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π'.projs := by
    by_cases hjp : j = π.pos
    · subst hjp
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget₀).1] at hj
      simp only [Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      exact ⟨π.pos, r, hget₀, Write.pinnable_mutBorrow hwr hnt hH hrd hpa'⟩
    · rw [List.getElem?_set_ne (Ne.symm hjp)] at hj
      exact ⟨j, root', hj, ⟨w, hrd⟩, hpa'.mono hH⟩
  obtain ⟨j', root, hj', ⟨w₀, hrd₀⟩, hpa₀⟩ := hfin
  exact Env.reach_mono_of_anchors subset_rfl hanc
    (h ⟨j', π'.projs⟩ ℓ α₀ α τ_p_0 τ_p w₀ (.base (by simp [Env.lookup, hj']) hrd₀)
      ⟨x, root, hj', hpa₀⟩ (hhid _ hα))

/-- `Env.HiddenPinned2.write_noMB` at the alias. -/
theorem Env.HiddenPinned2W.write_noMB {Γ : BC.LftCtx} {Ω Ω₁ Ω' : Env} {π : Path} {nt : Value}
    (h : Env.HiddenPinned2W Γ Ω) (hw : EnvWrite Ω π nt Ω₁)
    (hnt : ∀ S ℓ α₀ α τ_p_0 τ_p w, ¬ Read nt S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnamed : ∀ (x : String) (root : Value),
      (BC.Binder.named x, root) ∈ Ω'.bindings → (BC.Binder.named x, root) ∈ Ω₁.bindings)
    (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) (hhid' : ∀ a ∈ Ω.hidden, a ∈ Ω'.hidden)
    (hanc : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) : Env.HiddenPinned2W Γ Ω' :=
  .ofReal (Env.HiddenPinned2.write_noMB h.real hw hnt hnamed hhid hhid' hanc)

end BorrowCheck.LLBCA

end
