module

public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.LLBCA.Proofs.Env
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases

/-!
# `rb_hidden_eq(Ω)` (round m418B)

Proof-only (`reports/bc3-wB-m418.md`; design m363I, attack `reports/bc3-wC-m415.md`: ADOPT). The
stored conjunct `rb_hidden_eq` of `sim_inv` (`Env.SimInvariant.rbHiddenEq`): a reserved borrow,
at any path of any binding (named or anonymous, any frame; the held values included when the
conjunct is stated on `Env.consAnonList held Ω`), whose initial reservation lifetime `α₀` or
initial borrow lifetime `β₀` is hidden has `α₀ = β₀`.

The value-level form `Value.RbEqOn H v` (the same statement inside one value, for a list `H` of
lifetimes) makes the producers compositional: the conjunct holds iff every binding's value has it
for the hidden lifetimes of the environment (`Env.RbHiddenEq.iff_values`); it is kept by reads
(`Value.RbEqOn.read`), writes (`Value.RbEqOn.write`), smaller lists (`Value.RbEqOn.anti`) and
node-wise constructions (`Value.RbEqOn.of_childAt`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **`rb_hidden_eq(Ω)`** (`doc/Proofs/llbca.typ`, § Self-referential values): every reserved
    borrow of `Ω`, at any path of any binding, whose initial reservation lifetime `α₀` or initial
    borrow lifetime `β₀` is hidden has `α₀ = β₀`. -/
def Env.RbHiddenEq (Ω : Env) : Prop :=
  ∀ (π : Path) (res : Bool) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p : BC.Ty) (τs : List BC.Ty)
    (β₀ : Lifetime) (β : Option Lifetime) (τ_f_0 τ_f : BC.Ty),
    EnvRead Ω π (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f) →
    (α₀ ∈ Ω.hidden ∨ β₀ ∈ Ω.hidden) → α₀ = β₀

/-- The value-level form of `rb_hidden_eq`: every reserved borrow inside `v` whose initial
    lifetime `α₀` or `β₀` is in `H` has `α₀ = β₀`. -/
def Value.RbEqOn (H : List Lifetime) (v : Value) : Prop :=
  ∀ (P : PathElems) (res : Bool) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p : BC.Ty)
    (τs : List BC.Ty) (β₀ : Lifetime) (β : Option Lifetime) (τ_f_0 τ_f : BC.Ty),
    Read v P (.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f) → (α₀ ∈ H ∨ β₀ ∈ H) → α₀ = β₀

/-- The node-level form: if `v` itself is a reserved borrow with an initial lifetime in `H`, its
    two initial lifetimes agree. -/
def Value.RbNodeOn (H : List Lifetime) (v : Value) : Prop :=
  ∀ (res : Bool) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p : BC.Ty) (τs : List BC.Ty) (β₀ : Lifetime)
    (β : Option Lifetime) (τ_f_0 τ_f : BC.Ty),
    v = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f → (α₀ ∈ H ∨ β₀ ∈ H) → α₀ = β₀

/-! ### Value level -/

/-- A sub-value keeps the value-level form. -/
theorem Value.RbEqOn.read {H : List Lifetime} {v w : Value} {P : PathElems} (h : v.RbEqOn H)
    (hr : Read v P w) : w.RbEqOn H :=
  fun Q res ℓ a₀ α τ_p τs b₀ β g f hq hh => h (P ++ Q) res ℓ a₀ α τ_p τs b₀ β g f (hr.append hq) hh

/-- A smaller list of lifetimes keeps the value-level form. -/
theorem Value.RbEqOn.anti {H H' : List Lifetime} {v : Value} (h : v.RbEqOn H)
    (hH : ∀ a ∈ H', a ∈ H) : v.RbEqOn H' :=
  fun P res ℓ a₀ α τ_p τs b₀ β g f hr hh =>
    h P res ℓ a₀ α τ_p τs b₀ β g f hr (hh.imp (hH _) (hH _))

/-- The node itself. -/
theorem Value.RbEqOn.node {H : List Lifetime} {v : Value} (h : v.RbEqOn H) : v.RbNodeOn H :=
  fun res ℓ a₀ α τ_p τs b₀ β g f he hh =>
    h [] res ℓ a₀ α τ_p τs b₀ β g f (.base rfl he.symm) hh

/-- A node that is no reserved borrow. -/
theorem Value.RbNodeOn.of_ne {H : List Lifetime} {v : Value}
    (h : ∀ res ℓ a₀ α τ_p τs b₀ β g f, v ≠ .resBorrow res ℓ a₀ α τ_p τs b₀ β g f) :
    v.RbNodeOn H :=
  fun res ℓ a₀ α τ_p τs b₀ β g f he _ => absurd he (h res ℓ a₀ α τ_p τs b₀ β g f)

/-- A reserved borrow whose two initial lifetimes are outside `H`, or equal. -/
theorem Value.RbNodeOn.resBorrow {H : List Lifetime} {res : Bool} {ℓ : LoanId} {a₀ α : Lifetime}
    {τ_p : BC.Ty} {τs : List BC.Ty} {b₀ : Lifetime} {β : Option Lifetime} {g f : BC.Ty}
    (h : (a₀ ∉ H ∧ b₀ ∉ H) ∨ a₀ = b₀) :
    (Value.resBorrow res ℓ a₀ α τ_p τs b₀ β g f).RbNodeOn H := by
  intro res' ℓ' a₀' α' τ_p' τs' b₀' β' g' f' he hh
  simp only [Value.resBorrow.injEq] at he
  obtain ⟨-, -, rfl, -, -, -, rfl, -, -, -⟩ := he
  rcases h with ⟨ha, hb⟩ | he
  · rcases hh with h' | h'
    · exact absurd h' ha
    · exact absurd h' hb
  · exact he

/-- **Node-wise construction**: the node and every child. -/
theorem Value.RbEqOn.of_childAt {H : List Lifetime} {v : Value} (hn : v.RbNodeOn H)
    (hc : ∀ e c, v.childAt e = some c → c.RbEqOn H) : v.RbEqOn H := by
  intro P res ℓ a₀ α τ_p τs b₀ β g f hr hh
  cases P with
  | nil =>
      have he := Read.det hr (.base rfl rfl)
      exact hn res ℓ a₀ α τ_p τs b₀ β g f he.symm hh
  | cons e Q =>
      obtain ⟨c, hce, hcr⟩ := Read.cons_iff.mp hr
      exact hc e c hce Q res ℓ a₀ α τ_p τs b₀ β g f hcr hh

/-- A value with no reserved borrow at any path. -/
theorem Value.RbEqOn.of_noRb {H : List Lifetime} {v : Value}
    (h : ∀ P res ℓ a₀ α τ_p τs b₀ β g f, ¬ Read v P (.resBorrow res ℓ a₀ α τ_p τs b₀ β g f)) :
    v.RbEqOn H :=
  fun P res ℓ a₀ α τ_p τs b₀ β g f hr _ => absurd hr (h P res ℓ a₀ α τ_p τs b₀ β g f)

/-- A value with no child and no reserved borrow node. -/
theorem Value.RbEqOn.of_leaf {H : List Lifetime} {v : Value} (hn : v.RbNodeOn H)
    (hc : ∀ e, v.childAt e = none) : v.RbEqOn H :=
  Value.RbEqOn.of_childAt hn fun e c he => by rw [hc e] at he; cases he

/-- **A write keeps the value-level form** when the written value has it. -/
theorem Value.RbEqOn.write {H : List Lifetime} {old new res : Value} {P : PathElems}
    (ho : old.RbEqOn H) (hn : new.RbEqOn H) (hw : Write old P new res) : res.RbEqOn H := by
  intro R r ℓ a₀ α τ_p τs b₀ β g f hr hh
  rcases hw.read_cases hr with ⟨-, h⟩ | ⟨S, -, h⟩ | ⟨S, -, hS, o, ho', hW⟩
  · exact ho R r ℓ a₀ α τ_p τs b₀ β g f h hh
  · exact hn S r ℓ a₀ α τ_p τs b₀ β g f h hh
  · cases hW with
    | base hp _ => exact absurd hp hS
    | _ => simp_all

/-- A value read in one with the form, under a relabelled list. -/
theorem Value.RbEqOn.read_anti {H H' : List Lifetime} {v w : Value} {P : PathElems}
    (h : v.RbEqOn H) (hr : Read v P w) (hH : ∀ a ∈ H', a ∈ H) : w.RbEqOn H' :=
  (h.read hr).anti hH

/-! ### Environment level -/

/-- **`rb_hidden_eq` is the value-level form of every binding**, for the hidden lifetimes of the
    environment. -/
theorem Env.RbHiddenEq.iff_values {Ω : Env} :
    Env.RbHiddenEq Ω ↔ ∀ p ∈ Ω.bindings, p.2.RbEqOn Ω.hidden := by
  constructor
  · intro h p hp P res ℓ a₀ α τ_p τs b₀ β g f hr hh
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
    exact h ⟨i, P⟩ res ℓ a₀ α τ_p τs b₀ β g f
      (.base (by simp [Env.lookup, hi]) hr) hh
  · intro h π res ℓ a₀ α τ_p τs b₀ β g f hr hh
    cases hr with
    | base hl hi =>
        obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hl
        exact h _ hmem _ res ℓ a₀ α τ_p τs b₀ β g f hi hh

/-- The value of a binding. -/
theorem Env.RbHiddenEq.value {Ω : Env} (h : Env.RbHiddenEq Ω) {p : BC.Binder × Value}
    (hp : p ∈ Ω.bindings) : p.2.RbEqOn Ω.hidden :=
  Env.RbHiddenEq.iff_values.mp h p hp

/-- The value read at a path. -/
theorem Env.RbHiddenEq.envRead {Ω : Env} (h : Env.RbHiddenEq Ω) {π : Path} {v : Value}
    (hr : EnvRead Ω π v) : v.RbEqOn Ω.hidden := by
  cases hr with
  | base hl hi =>
      obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hl
      exact (h.value hmem).read hi

/-- The value at a position. -/
theorem Env.RbHiddenEq.lookup {Ω : Env} (h : Env.RbHiddenEq Ω) {i : Nat} {v : Value}
    (hl : Ω.lookup i = some v) : v.RbEqOn Ω.hidden :=
  h.envRead (π := ⟨i, []⟩) (.base hl (.base rfl rfl))

/-- **From the bindings' values**, for a list `H` containing the hidden lifetimes. -/
theorem Env.RbHiddenEq.of_values {Ω : Env} (H : List Lifetime)
    (h : ∀ p ∈ Ω.bindings, p.2.RbEqOn H) (hH : ∀ a ∈ Ω.hidden, a ∈ H) : Env.RbHiddenEq Ω :=
  Env.RbHiddenEq.iff_values.mpr fun p hp => (h p hp).anti hH

/-- **A step whose every binding of the target is a binding of the source or has the
    value-level form** for the source's hidden lifetimes, and which adds no hidden lifetime. -/
theorem Env.RbHiddenEq.of_bindings {Ω Ω' : Env} (h : Env.RbHiddenEq Ω)
    (hb : ∀ p ∈ Ω'.bindings, p ∈ Ω.bindings ∨ p.2.RbEqOn Ω.hidden)
    (hH : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) : Env.RbHiddenEq Ω' :=
  Env.RbHiddenEq.of_values Ω.hidden (fun p hp => by
    rcases hb p hp with h' | h'
    · exact h.value h'
    · exact h') hH

/-- The bindings of an updated environment: the updated one or an old one. -/
theorem Env.mem_bindings_update_m418B {Ω : Env} {i : Nat} {v : Value} {p : BC.Binder × Value}
    (hp : p ∈ (Ω.update i v).bindings) : p ∈ Ω.bindings ∨ p.2 = v := by
  cases hb : Ω.bindings[i]? with
  | none =>
      rw [Env.bindings_update_of_none Ω i v hb] at hp
      exact .inl hp
  | some q =>
      obtain ⟨b, w⟩ := q
      rw [Env.bindings_update Ω i v hb] at hp
      rcases List.mem_or_eq_of_mem_set hp with h' | h'
      · exact .inl h'
      · exact .inr (by rw [h'])

/-- **An environment write** of a value with the value-level form, adding no hidden lifetime. -/
theorem Env.RbHiddenEq.envWrite {Ω Ω' : Env} {π : Path} {v : Value} (h : Env.RbHiddenEq Ω)
    (hw : EnvWrite Ω π v Ω') (hv : v.RbEqOn Ω.hidden) (hH : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden) :
    Env.RbHiddenEq Ω' := by
  cases hw with
  | base hl hW hΩ =>
      subst hΩ
      refine h.of_bindings (fun p hp => ?_) hH
      rcases Env.mem_bindings_update_m418B hp with h' | h'
      · exact .inl h'
      · exact .inr (h' ▸ (h.lookup hl).write hv hW)

/-- **An update of one position** with a value having the value-level form. -/
theorem Env.RbHiddenEq.update {Ω : Env} {i : Nat} {v : Value} (h : Env.RbHiddenEq Ω)
    (hv : v.RbEqOn Ω.hidden) (hH : ∀ a ∈ (Ω.update i v).hidden, a ∈ Ω.hidden) :
    Env.RbHiddenEq (Ω.update i v) :=
  h.of_bindings (fun p hp => by
    rcases Env.mem_bindings_update_m418B hp with h' | h'
    · exact .inl h'
    · exact .inr (h' ▸ hv)) hH

/-- The held values of `rb_hidden_eq` on an extended environment. -/
theorem Env.RbHiddenEq.consAnonList_iff {held : List Value} {Ω : Env} :
    Env.RbHiddenEq (Env.consAnonList held Ω) ↔
      (∀ v ∈ held, v.RbEqOn (Env.consAnonList held Ω).hidden) ∧
      ∀ p ∈ Ω.bindings, p.2.RbEqOn (Env.consAnonList held Ω).hidden := by
  rw [Env.RbHiddenEq.iff_values, Env.bindings_consAnonList]
  constructor
  · intro h
    exact ⟨fun v hv => h (.anon, v) (List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩)),
      fun p hp => h p (List.mem_append_right _ hp)⟩
  · rintro ⟨h₁, h₂⟩ p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
      exact h₁ v hv
    · exact h₂ p hp

/-- The hidden lifetimes of an extended environment. -/
theorem Env.hidden_consAnonList_m418B (vs : List Value) (Ω : Env) :
    (Env.consAnonList vs Ω).hidden = vs.flatMap Value.hidden ++ Ω.hidden := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      show (Env.consAnon v (Env.consAnonList vs Ω)).bindings.flatMap _ = _
      rw [Env.bindings_consAnon, List.flatMap_cons]
      change v.hidden ++ (Env.consAnonList vs Ω).hidden = _
      rw [ih, List.flatMap_cons, List.append_assoc]

/-- **No hidden lifetime**: vacuous (the wrapper's base case, `Env.SimInvariant.Base.toSimB`). -/
theorem Env.RbHiddenEq.of_hidden_nil {Ω : Env} (h : Ω.hidden = []) : Env.RbHiddenEq Ω := by
  intro π res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f _ hh
  rw [h] at hh
  simp at hh

/-! ### Maps (port of m415C's kernel-checked kit) -/

/-- **Preservation along a map** `σ` of lifetimes: every reserved borrow of `Ω'` is the `σ`-image of
    one of `Ω` or has both initial lifetimes visible in `Ω'` (a new one), every hidden lifetime of
    `Ω'` is the image of a hidden one of `Ω`, and `σ` reflects hiddenness at the reserved borrows'
    initial lifetimes. -/
theorem Env.RbHiddenEq.map {Ω Ω' : Env} {σ : Lifetime → Lifetime}
    (h : Env.RbHiddenEq Ω)
    (hrb : ∀ (π' : Path) (res' : Bool) (ℓ' : LoanId) (a₀' α' : Lifetime) (τ_p' : BC.Ty)
      (τs' : List BC.Ty) (b₀' : Lifetime) (β' : Option Lifetime) (g' f' : BC.Ty),
      EnvRead Ω' π' (.resBorrow res' ℓ' a₀' α' τ_p' τs' b₀' β' g' f') →
      (a₀' ∉ Ω'.hidden ∧ b₀' ∉ Ω'.hidden) ∨
      ∃ (π : Path) (res : Bool) (ℓ : LoanId) (a₀ α : Lifetime) (τ_p : BC.Ty) (τs : List BC.Ty)
        (b₀ : Lifetime) (β : Option Lifetime) (g f : BC.Ty),
        EnvRead Ω π (.resBorrow res ℓ a₀ α τ_p τs b₀ β g f) ∧ a₀' = σ a₀ ∧ b₀' = σ b₀ ∧
        ∀ x ∈ Ω.hidden, (σ a₀ = σ x → a₀ = x) ∧ (σ b₀ = σ x → b₀ = x))
    (hhid : ∀ y ∈ Ω'.hidden, ∃ x ∈ Ω.hidden, y = σ x) :
    Env.RbHiddenEq Ω' := by
  intro π' res' ℓ' a₀' α' τ_p' τs' b₀' β' g' f' hr hh
  rcases hrb π' res' ℓ' a₀' α' τ_p' τs' b₀' β' g' f' hr with ⟨ha, hb⟩ | hex
  · rcases hh with h' | h'
    · exact absurd h' ha
    · exact absurd h' hb
  · obtain ⟨π, res, ℓ, a₀, α, τ_p, τs, b₀, β, g, f, hr₀, rfl, rfl, hrefl⟩ := hex
    rcases hh with h' | h'
    · obtain ⟨x, hx, hxe⟩ := hhid _ h'
      have := (hrefl x hx).1 hxe
      subst this
      rw [h π res ℓ a₀ α τ_p τs b₀ β g f hr₀ (.inl hx)]
    · obtain ⟨x, hx, hxe⟩ := hhid _ h'
      have := (hrefl x hx).2 hxe
      subst this
      rw [h π res ℓ a₀ α τ_p τs b₀ β g f hr₀ (.inr hx)]

/-- **σ = id**: every reserved borrow of `Ω'` is one of `Ω` (same initial lifetimes) or new with
    visible initial lifetimes, and `hidden(Ω') ⊆ hidden(Ω)`. -/
theorem Env.RbHiddenEq.mono {Ω Ω' : Env} (h : Env.RbHiddenEq Ω)
    (hrb : ∀ (π' : Path) (res' : Bool) (ℓ' : LoanId) (a₀ α' : Lifetime) (τ_p' : BC.Ty)
      (τs' : List BC.Ty) (b₀ : Lifetime) (β' : Option Lifetime) (g' f' : BC.Ty),
      EnvRead Ω' π' (.resBorrow res' ℓ' a₀ α' τ_p' τs' b₀ β' g' f') →
      (a₀ ∉ Ω'.hidden ∧ b₀ ∉ Ω'.hidden) ∨
      ∃ (π : Path) (res : Bool) (ℓ : LoanId) (α : Lifetime) (τ_p : BC.Ty) (τs : List BC.Ty)
        (β : Option Lifetime) (g f : BC.Ty),
        EnvRead Ω π (.resBorrow res ℓ a₀ α τ_p τs b₀ β g f))
    (hhid : ∀ y ∈ Ω'.hidden, y ∈ Ω.hidden) :
    Env.RbHiddenEq Ω' := by
  refine h.map (σ := id) ?_ (fun y hy => ⟨y, hhid y hy, rfl⟩)
  intro π' res' ℓ' a₀ α' τ_p' τs' b₀ β' g' f' hr
  rcases hrb π' res' ℓ' a₀ α' τ_p' τs' b₀ β' g' f' hr with hn | ⟨π, res, ℓ, α, τ_p, τs, β, g, f, h₀⟩
  · exact .inl hn
  · exact .inr ⟨π, res, ℓ, a₀, α, τ_p, τs, b₀, β, g, f, h₀, rfl, rfl,
      fun _ _ => ⟨id, id⟩⟩

/-- **Same hidden lifetimes and same reserved borrows up to their initial lifetimes**: the
    value-level form transfers along a relation that keeps every reserved borrow's initial
    lifetimes (`hrb`: every reserved borrow of `w` is one of `v` with the same `α₀`, `β₀`). -/
theorem Value.RbEqOn.back {H : List Lifetime} {v w : Value} (h : v.RbEqOn H)
    (hrb : ∀ (P : PathElems) (res : Bool) (ℓ : LoanId) (a₀ α : Lifetime) (τ_p : BC.Ty)
      (τs : List BC.Ty) (b₀ : Lifetime) (β : Option Lifetime) (g f : BC.Ty),
      Read w P (.resBorrow res ℓ a₀ α τ_p τs b₀ β g f) →
      ∃ (Q : PathElems) (res' : Bool) (ℓ' : LoanId) (α' : Lifetime) (τ_p' : BC.Ty)
        (τs' : List BC.Ty) (β' : Option Lifetime) (g' f' : BC.Ty),
        Read v Q (.resBorrow res' ℓ' a₀ α' τ_p' τs' b₀ β' g' f')) :
    w.RbEqOn H := by
  intro P res ℓ a₀ α τ_p τs b₀ β g f hr hh
  obtain ⟨Q, res', ℓ', α', τ_p', τs', β', g', f', hq⟩ := hrb P res ℓ a₀ α τ_p τs b₀ β g f hr
  exact h Q res' ℓ' a₀ α' τ_p' τs' b₀ β' g' f' hq hh

end BorrowCheck.LLBCA

end
