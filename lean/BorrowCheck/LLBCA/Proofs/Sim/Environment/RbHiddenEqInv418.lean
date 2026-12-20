module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport

/-!
# `rb_hidden_eq`: node rewrites and the field without held values (round m418B)

Proof-only (`reports/bc3-wB-m418.md`). The light half of the producer kit (imports
`Invariant.lean` only): the field at a state with no held value, and a write of a node that keeps
the old node's children and is no reserved borrow (or a harmless one).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The field at a state with no held value. -/
theorem Env.SimInvariant.rbNil_m418B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.SimInvariant D Δ Γ [] Ω) : Env.RbHiddenEq Ω := by
  simpa only [Env.consAnonList_nil] using h.rbHiddenEq

/-- **A node with the old node's children** keeps the value-level form. -/
theorem Value.RbEqOn.sameChildren {H : List Lifetime} {old new : Value} (h : old.RbEqOn H)
    (hc : ∀ e, old.childAt e = new.childAt e) (hn : new.RbNodeOn H) : new.RbEqOn H :=
  Value.RbEqOn.of_childAt hn fun e c he =>
    h.read (Read.cons_iff.mpr ⟨c, (hc e).trans he, .base rfl rfl⟩)

/-- A leaf that is no reserved borrow. -/
theorem Value.RbEqOn.leafNo {H : List Lifetime} {v : Value} (hc : ∀ e, v.childAt e = none)
    (hn : ∀ res ℓ a₀ α τ_p τs b₀ β g f, v ≠ .resBorrow res ℓ a₀ α τ_p τs b₀ β g f) :
    v.RbEqOn H :=
  Value.RbEqOn.of_leaf (.of_ne hn) hc

/-- A literal. -/
theorem Value.RbEqOn.lit {H : List Lifetime} {q : Option (SymbolicId × Bool)} {l : Literal} :
    (Value.lit q l).RbEqOn H :=
  .leafNo (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
    fun _ _ _ _ _ _ _ _ _ _ he => by cases he

/-- A conditional wrapping a value with the form. -/
theorem Value.RbEqOn.ite {H : List Lifetime} {s : SymbolicId} {b : Bool} {v : Value}
    {τ τ' : BC.Ty} (h : v.RbEqOn H) : (Value.ifThenElse s b v τ τ').RbEqOn H := by
  refine Value.RbEqOn.of_childAt (.of_ne fun _ _ _ _ _ _ _ _ _ _ he => by cases he) ?_
  intro e c he
  cases e with
  | ifThenElse =>
      simp only [Value.childAt, Option.some.injEq] at he
      subst he
      exact h
  | var | deref | loan | cycle | bot | field => simp [Value.childAt] at he

/-- The bindings after an environment write of a value with the form, for the source's hidden
    lifetimes. -/
theorem EnvWrite.rbValues_m418B {Ω Ω' : Env} {π : Path} {w : Value} (h : Env.RbHiddenEq Ω)
    (hw : EnvWrite Ω π w Ω') (hwv : w.RbEqOn Ω.hidden) :
    ∀ p ∈ Ω'.bindings, p.2.RbEqOn Ω.hidden := by
  cases hw with
  | base hl hW hΩ =>
      subst hΩ
      intro p hp
      rcases Env.mem_bindings_update_m418B hp with h' | h'
      · exact h.value h'
      · exact h' ▸ (h.lookup hl).write hwv hW

/-- **A push of a value with the form** whose hidden lifetimes are the environment's. -/
theorem Env.RbHiddenEq.consAnon {Ω : Env} {v : Value} (h : Env.RbHiddenEq Ω)
    (hv : v.RbEqOn Ω.hidden) (hvh : ∀ a ∈ v.hidden, a ∈ Ω.hidden) :
    Env.RbHiddenEq (Env.consAnon v Ω) := by
  refine Env.RbHiddenEq.of_values Ω.hidden (fun p hp => ?_) (fun a ha => ?_)
  · rw [Env.bindings_consAnon] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hv
    · exact h.value hp
  · rw [Env.hidden_consAnon] at ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hvh a ha
    · exact ha

/-- A push of a value read in the environment (a copy). -/
theorem Env.RbHiddenEq.consAnonRead {Ω : Env} {π : Path} {v : Value} (h : Env.RbHiddenEq Ω)
    (hr : EnvRead Ω π v) : Env.RbHiddenEq (Env.consAnon v Ω) :=
  h.consAnon (h.envRead hr) fun a ha => hr.hidden_subset a ha

/-- **A write and a push**: the place is overwritten by a value with the form and a value with
    the form is pushed (Op-Free: the freed box's content); no hidden lifetime is added. -/
theorem Env.RbHiddenEq.writePush {Ω Ω' : Env} {π : Path} {v w : Value} (h : Env.RbHiddenEq Ω)
    (hw : EnvWrite Ω π w Ω') (hwv : w.RbEqOn Ω.hidden) (hv : v.RbEqOn Ω.hidden)
    (hH : ∀ a ∈ (Env.consAnon v Ω').hidden, a ∈ Ω.hidden) :
    Env.RbHiddenEq (Env.consAnon v Ω') := by
  refine Env.RbHiddenEq.of_values Ω.hidden (fun p hp => ?_) hH
  rw [Env.bindings_consAnon] at hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hv
  · exact EnvWrite.rbValues_m418B h hw hwv p hp

/-- **Op-Move**: the moved value is pushed, its place overwritten by a value with the form; no
    hidden lifetime is added. -/
theorem Env.RbHiddenEq.movePush {Ω Ω' : Env} {π : Path} {v w : Value} (h : Env.RbHiddenEq Ω)
    (hr : EnvRead Ω π v) (hw : EnvWrite Ω π w Ω') (hwv : w.RbEqOn Ω.hidden)
    (hH : ∀ a ∈ (Env.consAnon v Ω').hidden, a ∈ Ω.hidden) :
    Env.RbHiddenEq (Env.consAnon v Ω') := by
  refine Env.RbHiddenEq.of_values Ω.hidden (fun p hp => ?_) hH
  rw [Env.bindings_consAnon] at hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h.envRead hr
  · exact EnvWrite.rbValues_m418B h hw hwv p hp

/-- A `⊥` leaf. -/
theorem Value.RbEqOn.botNone {H : List Lifetime} {τ : BC.Ty} : (Value.bot none τ).RbEqOn H :=
  .leafNo (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
    fun _ _ _ _ _ _ _ _ _ _ he => by cases he

/-- **A stack collapse** (Op-Tuple, Op-Construct): the held values `vs` (on top, reversed) are
    packed into one node `w` whose children are among them; no hidden lifetime is added. -/
theorem Env.RbHiddenEq.pack_m418B {vs held : List Value} {Ω : Env} {w : Value}
    (h : Env.RbHiddenEq (Env.consAnonList (vs.reverse ++ held) Ω))
    (hn : ∀ res ℓ a₀ α τ_p τs b₀ β g f, w ≠ .resBorrow res ℓ a₀ α τ_p τs b₀ β g f)
    (hc : ∀ e c, w.childAt e = some c → c ∈ vs)
    (hH : ∀ a ∈ (Env.consAnonList (w :: held) Ω).hidden,
      a ∈ (Env.consAnonList (vs.reverse ++ held) Ω).hidden) :
    Env.RbHiddenEq (Env.consAnonList (w :: held) Ω) := by
  refine Env.RbHiddenEq.of_values _ (fun p hp => ?_) hH
  rw [Env.bindings_consAnonList] at hp
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
    rcases List.mem_cons.mp hu with rfl | hu
    · refine Value.RbEqOn.of_childAt (.of_ne hn) fun e c he => ?_
      exact h.value (p := (.anon, c)) (by
        rw [Env.bindings_consAnonList]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨c, List.mem_append_left _
          (List.mem_reverse.mpr (hc e c he)), rfl⟩))
    · exact h.value (p := (.anon, u)) (by
        rw [Env.bindings_consAnonList]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨u, List.mem_append_right _ hu, rfl⟩))
  · exact h.value (by rw [Env.bindings_consAnonList]; exact List.mem_append_right _ hp)

/-- **A borrow step** (Rv-MutBorrow, Rv-ReservedBorrow, Rv-SharedBorrow): the place's value `v` is
    wrapped by the written node `w` and/or by the pushed node `u` (each node's children are `v`),
    both nodes have the node form; no hidden lifetime is added. -/
theorem Env.RbHiddenEq.borrowPush_m418B {Ω Ω' : Env} {π : Path} {v w u : Value}
    (h : Env.RbHiddenEq Ω) (hr : EnvRead Ω π v) (hw : EnvWrite Ω π w Ω')
    (hwn : w.RbNodeOn Ω.hidden) (hwc : ∀ e c, w.childAt e = some c → c = v)
    (hun : u.RbNodeOn Ω.hidden) (huc : ∀ e c, u.childAt e = some c → c = v)
    (hH : ∀ a ∈ (Env.consAnon u Ω').hidden, a ∈ Ω.hidden) :
    Env.RbHiddenEq (Env.consAnon u Ω') := by
  have hv := h.envRead hr
  refine Env.RbHiddenEq.of_values Ω.hidden (fun p hp => ?_) hH
  rw [Env.bindings_consAnon] at hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact Value.RbEqOn.of_childAt hun fun e c he => (huc e c he) ▸ hv
  · exact EnvWrite.rbValues_m418B h hw
      (Value.RbEqOn.of_childAt hwn fun e c he => (hwc e c he) ▸ hv) p hp

/-- **A pop of held values** (the field on the remaining environment). -/
theorem Env.RbHiddenEq.popAnonList {vs : List Value} {Ω : Env}
    (h : Env.RbHiddenEq (Env.consAnonList vs Ω)) : Env.RbHiddenEq Ω :=
  h.of_bindings (fun p hp => .inl (by
    rw [Env.bindings_consAnonList]
    exact List.mem_append_right _ hp)) fun a ha => by
    rw [Env.hidden_consAnonList]
    exact List.mem_append_right _ ha

/-- A pop of one held value. -/
theorem Env.RbHiddenEq.popAnon {v : Value} {Ω : Env} (h : Env.RbHiddenEq (Env.consAnon v Ω)) :
    Env.RbHiddenEq Ω :=
  Env.RbHiddenEq.popAnonList (vs := [v]) h

/-- **A node rewrite** (Reorg-PinDeadMutableBorrow, the End's keep / reset steps, …): the written
    node has the old node's children and is no reserved borrow with a hidden initial lifetime;
    no hidden lifetime is added. -/
theorem Env.RbHiddenEq.ofNode {Ω Ω' : Env} {π : Path} {old new : Value} (h : Env.RbHiddenEq Ω)
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old) (hc : ∀ e, old.childAt e = new.childAt e)
    (hn : new.RbNodeOn Ω.hidden) (hH : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) : Env.RbHiddenEq Ω' :=
  h.envWrite hw ((h.envRead hr).sameChildren hc hn) hH

/-- A node rewrite that is no reserved borrow. -/
theorem Env.RbHiddenEq.ofNodeNo {Ω Ω' : Env} {π : Path} {old new : Value} (h : Env.RbHiddenEq Ω)
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old) (hc : ∀ e, old.childAt e = new.childAt e)
    (hn : ∀ res ℓ a₀ α τ_p τs b₀ β g f, new ≠ .resBorrow res ℓ a₀ α τ_p τs b₀ β g f)
    (hH : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) : Env.RbHiddenEq Ω' :=
  h.ofNode hw hr hc (.of_ne hn) hH

/-- A rewrite of a reserved borrow keeping its two initial lifetimes. -/
theorem Env.RbHiddenEq.ofResBorrow {Ω Ω' : Env} {π : Path} (h : Env.RbHiddenEq Ω)
    {res res' : Bool} {ℓ ℓ' : LoanId} {a₀ α α' : Lifetime} {τ_p τ_p' : BC.Ty}
    {τs τs' : List BC.Ty} {b₀ : Lifetime} {β β' : Option Lifetime} {g g' f f' : BC.Ty}
    (hw : EnvWrite Ω π (.resBorrow res' ℓ' a₀ α' τ_p' τs' b₀ β' g' f') Ω')
    (hr : EnvRead Ω π (.resBorrow res ℓ a₀ α τ_p τs b₀ β g f))
    (hH : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) : Env.RbHiddenEq Ω' := by
  refine h.ofNode hw hr (fun e => by cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => rfl) ?_ hH
  have hn := (h.envRead hr).node
  intro r l x y z w u v s t he hh
  simp only [Value.resBorrow.injEq] at he
  obtain ⟨-, -, h₁, -, -, -, h₂, -, -, -⟩ := he
  rw [← h₁]
  rw [← h₂] at hh ⊢
  exact hn res ℓ a₀ α τ_p τs b₀ β g f rfl hh

end BorrowCheck.LLBCA

end
