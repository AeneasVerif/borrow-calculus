module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.E2Core
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.DeadForms
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.NotSubject
public import BorrowCheck.LLBCA.Proofs.ProtWP2
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.LiveFullVacuity
public import BorrowCheck.BC.Proofs.Tactics.Lemmas
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PmbAnchorsHidden
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FksV2Transport

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # The invariant kit, binding by binding (proof layer)

`reports/bc3-hcs-design-v17.md` R27.16 (KI-c): the evaluation and Call producers of
`Env.SimInvariant` move values between bindings (moves onto the stack, writes of held values,
borrows wrapping a place). The conjuncts `phi_fold_exists` and `pmb_anchors_hidden` read a
position through the value of its binding only, and so do the BC headers (`Env.BCHeaderAt` reads
the binding's own value, R27.15 §1). This file states them per binding (`Value.HeaderAt`,
`Value.PhiFoldExistsV`) and proves the two transports
the producers need:

* **descent along a visible path** (`*.read`): the headers below a visible position are the headers
  of the value read there (`Value.HeaderAt.append_iff`);
* **writes at a visible path** (`Env.PhiFoldExistsIn.envWrite`). -/

/-! ### BC headers, per binding -/

/-- `Env.BCHeaderAt`, read in the value `root` of the binding at the projections `Q`. -/
inductive Value.HeaderAt (D : BC.DeclCtx) (root : Value) (Q : PathElems)
    (β : Option Lifetime) (P C : BC.Value) : Prop where
  | visible {u : Value} :
      root.VisibleAlong Q →
      Read root Q u →
      u.toBC = .mutBorrow β P C →
      Value.HeaderAt D root Q β P C
  | folded {Q_f : PathElems} {k : Nat} {R : BC.PathElems} {T : String} {n : Nat}
      {αs : List (Option Lifetime)} {θ₀ : BC.Value} {τs : List BC.Value} {vs : List Value}
      {ηs : List Lifetime} {φ : Bool} {v : Value} {T_d : BC.TypeDecl} {τf : BC.Value} :
      Q = Q_f ++ .field k :: R.toLLBCA →
      root.VisibleAlongUpToFolded Q_f →
      Read root Q_f (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) →
      vs[k]? = some v →
      v.VisibleAlong R.toLLBCA →
      D.HasTypeDecl T T_d →
      (T_d.fieldTypes n αs τs (ηs.map some))[k]? = some τf →
      BC.Value.StructAt τf R (.mutBorrow β P C) →
      Value.HeaderAt D root Q β P C

/-- **Headers are per binding**: `Env.BCHeaderAt` is `Value.HeaderAt` in the value of the
    binding. -/
theorem Env.bcHeaderAt_iff_value {D : BC.DeclCtx} {Ω : Env} {π : Path} {β : Option Lifetime}
    {P C : BC.Value} :
    Ω.BCHeaderAt D π β P C ↔
      ∃ b v, Ω.bindings[π.pos]? = some (b, v) ∧ v.HeaderAt D π.projs β P C := by
  constructor
  · intro h
    cases h with
    | visible hv hr he =>
        obtain ⟨b, v, hb, hva⟩ := hv
        obtain ⟨b', v', hb', hrd⟩ := EnvRead.iff_bindings.mp hr
        rw [hb] at hb'
        cases hb'
        exact ⟨b, v, hb, .visible hva hrd he⟩
    | @folded π_f k R T n αs θ₀ τs vs ηs φ v T_d τf hpos hprojs hvf hr hk hvis hd hτf hst =>
        obtain ⟨b, root, hb, hra⟩ := hvf
        obtain ⟨b', v', hb', hrd⟩ := EnvRead.iff_bindings.mp hr
        rw [hb] at hb'
        cases hb'
        rw [← hpos] at hb
        exact ⟨b, root, hb, .folded hprojs hra hrd hk hvis hd hτf hst⟩
  · rintro ⟨b, v, hb, h⟩
    cases h with
    | visible hva hrd he =>
        exact .visible ⟨b, v, hb, hva⟩ (EnvRead.iff_bindings.mpr ⟨b, v, hb, hrd⟩) he
    | @folded Q_f k R T n αs θ₀ τs vs ηs φ w T_d τf hprojs hra hrd hk hvis hd hτf hst =>
        exact .folded (π_f := ⟨π.pos, Q_f⟩) rfl hprojs ⟨b, v, hb, hra⟩
          (EnvRead.iff_bindings.mpr ⟨b, v, hb, hrd⟩) hk hvis hd hτf hst

/-- A mutable borrow at a visible position has a (visible) header. -/
theorem Value.HeaderAt.of_visible_mutBorrow {D : BC.DeclCtx} {root : Value} {Q : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {w : Value}
    (hv : root.VisibleAlong Q) (hr : Read root Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    ∃ β P C, root.HeaderAt D Q β P C :=
  ⟨α, τ_p, w.toBC, .visible hv hr (by simp only [Value.toBC])⟩

/-- A folded ADT value is not visible below. -/
theorem Value.not_visibleAlong_folded_cons {T : String} {n : Nat} {hdr : Option AdtHeader}
    {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {e : PathElem} {S : PathElems} :
    ¬ (Value.adt T n false hdr τs vs ηs ζ φ).VisibleAlong (e :: S) := by
  intro h
  cases e with
  | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.VisibleAlong] at h

/-- A visible path does not strictly cross a folded value. -/
theorem Value.VisibleAlong.not_cross_folded {root : Value} {Q_f c : PathElems} {e : PathElem}
    {T : String} {n : Nat} {hdr : Option AdtHeader} {τs : List BC.Value} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hv : root.VisibleAlong (Q_f ++ e :: c)) (hr : Read root Q_f (.adt T n false hdr τs vs ηs ζ φ)) :
    False :=
  Value.not_visibleAlong_folded_cons ((Read.visibleAlong_append hr _).mp hv).2

/-- **Headers below a visible position** are the headers of the value read there. -/
theorem Value.HeaderAt.append_iff {D : BC.DeclCtx} {v u : Value} {Q S : PathElems}
    (hr : Read v Q u) (hvis : v.VisibleAlong Q) {β : Option Lifetime} {P C : BC.Value} :
    v.HeaderAt D (Q ++ S) β P C ↔ u.HeaderAt D S β P C := by
  constructor
  · intro h
    cases h with
    | visible hv hrd he =>
        obtain ⟨m, hm, hmS⟩ := Read.split hrd
        obtain rfl := Read.det hm hr
        exact .visible ((Read.visibleAlong_append hr S).mp hv).2 hmS he
    | folded hprojs hra hrd hk hvisR hd hτf hst =>
        rename_i Q_f k R T n αs θ₀ τs vs ηs φ w T_d τf
        rcases List.append_eq_append_iff.mp hprojs with ⟨a', hQf, hS⟩ | ⟨c', hQ, hX⟩
        · subst hQf
          obtain ⟨m, hm, hma⟩ := Read.split hrd
          obtain rfl := Read.det hm hr
          exact .folded hS ((Read.visibleAlongUpToFolded_append hr a').mp hra).2 hma hk hvisR hd
            hτf hst
        · cases c' with
          | nil =>
              simp only [List.append_nil] at hQ
              subst hQ
              obtain rfl := Read.det hrd hr
              simp only [List.nil_append] at hX
              exact .folded (Q_f := []) (by simpa using hX.symm)
                (Value.visibleAlongUpToFolded_nil _) (.base rfl rfl) hk hvisR hd hτf hst
          | cons e c'' =>
              subst hQ
              exact (Value.VisibleAlong.not_cross_folded hvis hrd).elim
  · intro h
    cases h with
    | visible hv hrd he =>
        exact .visible ((Read.visibleAlong_append hr S).mpr ⟨hvis, hv⟩) (hr.append hrd) he
    | folded hprojs hra hrd hk hvisR hd hτf hst =>
        rename_i Q_f k R T n αs θ₀ τs vs ηs φ w T_d τf
        refine .folded (Q_f := Q ++ Q_f) (by rw [hprojs, List.append_assoc])
          ((Read.visibleAlongUpToFolded_append hr Q_f).mpr ⟨hvis.upToFolded, hra⟩)
          (hr.append hrd) hk hvisR hd hτf hst

/-! ### Inside a folded value hiding a chain, per binding -/

/-- `Env.InsideFoldedHidingChain`, read in the value `root` of the binding, for the chain `ch`. -/
def Value.InsideFoldedHidingIn (α₀ : Lifetime) (ch : Finset Lifetime) (root : Value)
    (Q : PathElems) : Prop :=
  ∃ (Q_f : PathElems) (e : PathElem) (S : PathElems) (Tau : String) (n : Nat)
    (αs : Option AdtHeader) (τs : List BC.Value) (υs : List Value) (ηs : List Lifetime)
    (ζ : Option Lifetime) (φ : Bool),
    Q = Q_f ++ e :: S ∧ Read root Q_f (.adt Tau n false αs τs υs ηs ζ φ) ∧
      (α₀ ∈ ηs ∨ ∃ η ∈ ηs, η ∈ ch)

theorem Env.insideFoldedHidingChain_iff_value {Ω : Env} {π : Path} {α₀ : Lifetime} :
    Ω.InsideFoldedHidingChain π α₀ ↔
      ∃ b v, Ω.bindings[π.pos]? = some (b, v) ∧
        v.InsideFoldedHidingIn α₀ (Env.chain Ω α₀) π.projs := by
  constructor
  · rintro ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, hη⟩
    obtain ⟨b, v, hb, hrd⟩ := EnvRead.iff_bindings.mp hr
    rw [hpos] at hb
    exact ⟨b, v, hb, π_f.projs, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hprojs, hrd, hη⟩
  · rintro ⟨b, v, hb, Q_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hprojs, hrd, hη⟩
    exact ⟨⟨π.pos, Q_f⟩, e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hprojs,
      EnvRead.iff_bindings.mpr ⟨b, v, hb, hrd⟩, hη⟩

theorem Value.InsideFoldedHidingIn.append_iff {α₀ : Lifetime} {ch : Finset Lifetime}
    {v u : Value} {Q S : PathElems} (hr : Read v Q u) (hvis : v.VisibleAlong Q) :
    v.InsideFoldedHidingIn α₀ ch (Q ++ S) ↔ u.InsideFoldedHidingIn α₀ ch S := by
  constructor
  · rintro ⟨Q_f, e, S', T, n, αs, τs, υs, ηs, ζ, φ, hprojs, hrd, hη⟩
    rcases List.append_eq_append_iff.mp hprojs with ⟨a', hQf, hS⟩ | ⟨c', hQ, hX⟩
    · subst hQf
      obtain ⟨m, hm, hma⟩ := Read.split hrd
      obtain rfl := Read.det hm hr
      exact ⟨a', e, S', T, n, αs, τs, υs, ηs, ζ, φ, hS, hma, hη⟩
    · cases c' with
      | nil =>
          simp only [List.append_nil] at hQ
          subst hQ
          obtain rfl := Read.det hrd hr
          exact ⟨[], e, S', T, n, αs, τs, υs, ηs, ζ, φ, by simpa using hX.symm, .base rfl rfl, hη⟩
      | cons e' c'' =>
          subst hQ
          exact (Value.VisibleAlong.not_cross_folded hvis hrd).elim
  · rintro ⟨Q_f, e, S', T, n, αs, τs, υs, ηs, ζ, φ, hprojs, hrd, hη⟩
    exact ⟨Q ++ Q_f, e, S', T, n, αs, τs, υs, ηs, ζ, φ, by rw [hprojs, List.append_assoc],
      hr.append hrd, hη⟩

/-! ### The value-level conjuncts -/

/-- `phi_fold_exists` in the value of one binding. -/
def Value.PhiFoldExistsV (root : Value) : Prop :=
  ∀ (Q : PathElems) (T : String) (n : Nat) (cons : Bool) (hdr : Option AdtHeader)
    (τs : List BC.Value) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime),
    Read root Q (.adt T n cons hdr τs vs ηs ζ true) → ηs ≠ []

/-- `phi_fold_exists` at every binding. -/
def Env.PhiFoldExistsIn (Ω : Env) : Prop :=
  ∀ b v, (b, v) ∈ Ω.bindings → Value.PhiFoldExistsV v

theorem Env.phiFoldExists_iff_in {Ω : Env} : Env.PhiFoldExists Ω ↔ Env.PhiFoldExistsIn Ω := by
  constructor
  · intro h b v hm Q T n cons hdr τs vs ηs ζ hr
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    exact h (π := ⟨i, Q⟩) (EnvRead.iff_bindings.mpr ⟨b, v, hi, hr⟩)
  · intro h π T n cons hdr τs vs ηs ζ hr
    obtain ⟨b, v, hb, hrd⟩ := EnvRead.iff_bindings.mp hr
    exact h b v (List.mem_of_getElem? hb) _ _ _ _ _ _ _ _ _ hrd

/-! ### Descent along a visible path -/

theorem Value.PhiFoldExistsV.read {v u : Value} {Q : PathElems} (h : Value.PhiFoldExistsV v)
    (hr : Read v Q u) : Value.PhiFoldExistsV u := fun S T n cons hdr τs vs ηs ζ hS =>
  h (Q ++ S) T n cons hdr τs vs ηs ζ (hr.append hS)

/-! ### Values without mutable borrows or folds -/

/-- A leaf: no child. -/
theorem Read.eq_of_leaf {v r : Value} {Q : PathElems} (hleaf : ∀ e, v.childAt e = none)
    (hr : Read v Q r) : Q = [] ∧ r = v := by
  cases Q with
  | nil => exact ⟨rfl, Read.det hr (.base rfl rfl)⟩
  | cons e Q =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
      rw [hleaf e] at hc
      cases hc

theorem Value.PhiFoldExistsV.of_leaf {v : Value} (hleaf : ∀ e, v.childAt e = none)
    (hnf : ∀ T n cons hdr τs vs ηs ζ, v ≠ .adt T n cons hdr τs vs ηs ζ true) :
    Value.PhiFoldExistsV v := fun Q T n cons hdr τs vs ηs ζ hr => by
  obtain ⟨-, he⟩ := Read.eq_of_leaf hleaf hr
  exact absurd he.symm (hnf T n cons hdr τs vs ηs ζ)

/-! ### Binding lists -/

theorem Env.PhiFoldExistsIn.consAnon {Ω : Env} {v : Value} (h : Env.PhiFoldExistsIn Ω)
    (hv : Value.PhiFoldExistsV v) : Env.PhiFoldExistsIn (Env.consAnon v Ω) := by
  intro b u hm
  rw [Env.bindings_consAnon, List.mem_cons] at hm
  rcases hm with he | hm
  · cases he
    exact hv
  · exact h b u hm

theorem Env.PhiFoldExistsIn.of_consAnon {Ω : Env} {v : Value}
    (h : Env.PhiFoldExistsIn (Env.consAnon v Ω)) : Env.PhiFoldExistsIn Ω :=
  fun b u hm => h b u (by rw [Env.bindings_consAnon]; exact List.mem_cons_of_mem _ hm)

theorem Env.PhiFoldExistsIn.top {Ω : Env} {v : Value}
    (h : Env.PhiFoldExistsIn (Env.consAnon v Ω)) : Value.PhiFoldExistsV v :=
  h .anon v (by simp)

theorem Env.PhiFoldExistsIn.of_bindings {Ω Ω' : Env} (h : Env.PhiFoldExistsIn Ω)
    (hb : ∀ p ∈ Ω'.bindings, p ∈ Ω.bindings) : Env.PhiFoldExistsIn Ω' :=
  fun b u hm => h b u (hb _ hm)

theorem Env.PhiFoldExistsIn.envRead {Ω : Env} {π : Path} {v : Value}
    (h : Env.PhiFoldExistsIn Ω) (hr : EnvRead Ω π v) : Value.PhiFoldExistsV v := by
  obtain ⟨b, r, hb, hrd⟩ := EnvRead.iff_bindings.mp hr
  exact (h b r (List.mem_of_getElem? hb)).read hrd

/-! ### Writes at a visible path -/

/-- **Writes at any path keep `phi_fold_exists`** in the value of the binding, when the written
    value has it. -/
theorem Value.PhiFoldExistsV.write {w w' nt : Value} {P : PathElems} (hw : Write w P nt w')
    (h : Value.PhiFoldExistsV w) (hnt : Value.PhiFoldExistsV nt) : Value.PhiFoldExistsV w' := by
  intro Q T n cons hdr τs vs ηs ζ hread
  rcases hw.read_cases hread with ⟨-, hr'⟩ | ⟨S, rfl, hn⟩ | ⟨S, rfl, hS, old', hro, hwo⟩
  · exact h Q T n cons hdr τs vs ηs ζ hr'
  · exact hnt S T n cons hdr τs vs ηs ζ hn
  · obtain ⟨vs₀, rfl⟩ := hwo.adt_inv hS
    exact h Q T n cons hdr τs vs₀ ηs ζ hro

theorem Env.PhiFoldExistsIn.envWrite {Ω Ω' : Env} {π : Path} {nt : Value}
    (h : Env.PhiFoldExistsIn Ω) (hw : EnvWrite Ω π nt Ω') (hnt : Value.PhiFoldExistsV nt) :
    Env.PhiFoldExistsIn Ω' := by
  obtain ⟨b₀, r, out, hb, hb', hW⟩ := hw.binding_cases
  intro b u hm
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  by_cases hpos : i = π.pos
  · subst hpos
    rw [hb'] at hi
    cases hi
    exact (h b₀ r (List.mem_of_getElem? hb)).write hW hnt
  · rw [hw.bindings_getElem?_ne hpos] at hi
    exact h b u (List.mem_of_getElem? hi)

end BorrowCheck.LLBCA

end
