module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.MembersUnexposedBasic
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OutOffset
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXEval
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedCrossPromiseKit

/-!
# `outer_unexposed` across a write at any frame (round m248B)

Low twins (below `Rvalue/RvalueBorrowSim.lean` in the import graph) of the binding-wise
combinators of `Call/Frame/TrackedNotExposed.lean` (`Env.TrackedUnexposed.of_pointwise`,
`.update`), and their use for the producers of `Env.SimInvariant` that write at a place of any
frame (m238I's R2):
- `Env.TrackedUnexposed.of_pointwise_m248B`, `.update_m248B` (verbatim twins);
- `Env.TrackedUnexposed.slIns_m248B` (the hidden wrap of a shared reborrow inserts a shared loan
  node: the exposure pulls back, `Value.ExposedMB.slBack_m23`);
- `Env.MembersUnexposed_m210C.of_tracked_subset_m248B` (the member family of the target is
  contained in that of the source) and `.slInsPush_m248B` (the stored conjunct across the hidden
  wrap and the push of the new borrow).
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Low twin of `Env.TrackedUnexposed.of_pointwise` (round m248B). -/
theorem Env.TrackedUnexposed.of_pointwise_m248B {L Φ L' Φ' : Nat → Finset Lifetime}
    {Ω Ω' : Env} (h : Env.TrackedUnexposed D L Φ Ω)
    (hoff : ∀ d, Call.Env.outOffset d Ω' = Call.Env.outOffset d Ω)
    (hback : ∀ (k j : Nat) (x : String) (v' : Value), Call.Env.outOffset (k + 1) Ω ≤ j →
      Ω'.bindings[j]? = some (.named x, v') →
      ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
        (τ_p_0 τ_p : BC.Ty) (w : Value), Read v' S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
        Env.TrackedAtD L' Φ' k α₀ α → v'.ExposedMB D S →
        ∃ (v : Value) (S₀ : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime)
          (τ₁ τ₂ : BC.Ty) (w₀ : Value), Ω.bindings[j]? = some (.named x, v) ∧
          Read v S₀ (.mutBorrow ℓ' α₀' α' τ₁ τ₂ w₀) ∧ Env.TrackedAtD L Φ k α₀' α' ∧
          v.ExposedMB D S₀) :
    Env.TrackedUnexposed D L' Φ' Ω' := by
  intro d π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr htr hx
  have hj := Env.outsideCurFrame_iterate_tuD ho
  rw [hoff, hoff] at hj
  rw [Call.Env.iterate_outFrames_getElem?, hoff] at hb
  obtain ⟨v, S₀, ℓ', α₀', α', τ₁, τ₂, w₀, hb₀, hr₀, htr₀, hx₀⟩ :=
    hback d _ x root hj hb π.projs ℓ α₀ α τ_p_0 τ_p w hr htr hx
  refine h d ⟨π.pos, S₀⟩ x v ℓ' α₀' α' τ₁ τ₂ w₀
    (Env.outsideCurFrame_of_offset_tuD (fun _ => rfl) hj) ?_ hr₀ htr₀ hx₀
  rw [Call.Env.iterate_outFrames_getElem?]
  exact hb₀

/-- Low twin of `Env.TrackedUnexposed.update` (round m248B). -/
theorem Env.TrackedUnexposed.update_m248B {L Φ : Nat → Finset Lifetime} {Ω : Env} {p : Nat}
    {b : BC.Binder} {root out : Value} (h : Env.TrackedUnexposed D L Φ Ω)
    (hget : Ω.bindings[p]? = some (b, root))
    (hback : ∀ (k : Nat) (x : String), b = .named x →
      ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
        (τ_p_0 τ_p : BC.Ty) (w : Value), Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
        Env.TrackedAtD L Φ k α₀ α → out.ExposedMB D S →
        ∃ (S₀ : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime)
          (τ₁ τ₂ : BC.Ty) (w₀ : Value), Read root S₀ (.mutBorrow ℓ' α₀' α' τ₁ τ₂ w₀) ∧
          Env.TrackedAtD L Φ k α₀' α' ∧ root.ExposedMB D S₀) :
    Env.TrackedUnexposed D L Φ (Ω.update p out) := by
  have hl : Ω.lookup p = some root := by simp [Env.lookup, hget]
  have hoff := Call.EnvWrite.outOffset_eq
    (EnvWrite.base (π := ⟨p, []⟩) hl (.base rfl rfl) rfl : EnvWrite Ω ⟨p, []⟩ out (Ω.update p out))
  refine h.of_pointwise_m248B hoff fun k j x v' _ hb S ℓ α₀ α τ_p_0 τ_p w hr htr hx => ?_
  rw [Env.bindings_update Ω p out hget] at hb
  by_cases hj : j = p
  · subst hj
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨S₀, ℓ', α₀', α', τ₁, τ₂, w₀, h₁, h₂, h₃⟩ :=
      hback k x rfl S ℓ α₀ α τ_p_0 τ_p w hr htr hx
    exact ⟨root, S₀, ℓ', α₀', α', τ₁, τ₂, w₀, hget, h₁, h₂, h₃⟩
  · rw [List.getElem?_set_ne (Ne.symm hj)] at hb
    exact ⟨v', S, ℓ, α₀, α, τ_p_0, τ_p, w, hb, hr, htr, hx⟩

/-- **P3-N across the insertion of a shared loan node** (round m248B; the hidden wrap of a shared
    reborrow, at any frame; twin of `Env.TrackedUncrossableX.hiddenWrap_m23`): a borrow below the
    node is read at the path without the node, and its exposure pulls back
    (`Value.ExposedMB.slBack_m23`); a borrow elsewhere is read back by
    `Write.mutBorrow_back_m55A`, its exposure by `Value.ExposedMB.write_back_m23`. -/
theorem Env.TrackedUnexposed.slIns_m248B {L Φ : Nat → Finset Lifetime} {Ω : Env} {i : Nat}
    {root new m : Value} {Q : PathElems} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    (h : Env.TrackedUnexposed D L Φ Ω) (hl : Ω.lookup i = some root) (hr : Read root Q m)
    (hw : Write root Q (.shrLoan vis ℓ α m) new) :
    Env.TrackedUnexposed D L Φ (Ω.update i new) := by
  obtain ⟨⟨b, r₀⟩, hget, hr₀⟩ := Option.map_eq_some_iff.mp hl
  change r₀ = root at hr₀
  subst hr₀
  refine h.update_m248B hget fun k x _ S ℓ' α₀ α' τ_p_0 τ_p w hrr htr hx => ?_
  by_cases hWS : Q <+: S
  · obtain ⟨X, rfl⟩ := hWS
    obtain ⟨m', hm', hmX⟩ := Read.split hrr
    obtain rfl := Read.det hm' hw.readback
    cases X with
    | nil => cases Read.det hmX (.base rfl rfl)
    | cons e T =>
        obtain ⟨c, hc, hcT⟩ := Read.cons_iff.mp hmX
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact ⟨Q ++ T, ℓ', α₀, α', τ_p_0, τ_p, w, hr.append hcT, htr,
              hx.slBack_m23 hr hw⟩
        | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hc
  · obtain ⟨w₀, hr₀, -⟩ := Write.mutBorrow_back_m55A hw hr hrr hWS
    exact ⟨S, ℓ', α₀, α', τ_p_0, τ_p, w₀, hr₀, htr, hx.write_back_m23 hw hr hWS id⟩

/-- **The stored form from P3-N at a larger member family** (round m248B). -/
theorem Env.MembersUnexposed_m210C.of_tracked_subset_m248B {Γ : BC.LftCtx} {Ω : Env}
    {M : Finset Lifetime} (h : Env.TrackedUnexposed D (Env.famAt0_m210C M) (fun _ => ∅) Ω)
    (hM : Env.memLfts_m210C Γ Ω ⊆ M) : Env.MembersUnexposed_m210C D Γ Ω := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr htr
  refine h k π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr ?_
  simp only [Env.famAt0_m210C] at htr ⊢
  by_cases hk : k = 0
  · simp only [hk, if_true] at htr ⊢
    rcases htr with ⟨h₀, h₀'⟩ | ⟨a, ha, h₁, h₁'⟩
    · exact .inl ⟨hM h₀, h₀'⟩
    · exact .inr ⟨a, ha, hM h₁, h₁'⟩
  · simp only [hk, if_false, Finset.notMem_empty, false_and, and_false, exists_false,
      or_false] at htr

/-- **`outer_unexposed` across the hidden wrap of a shared reborrow and the push of the new
    borrow** (round m248B; the shared reborrow of an existing loan, at any frame). -/
theorem Env.MembersUnexposed_m210C.slInsPush_m248B {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {root new m u : Value} {Q : PathElems} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    (h : Env.MembersUnexposed_m210C D Γ Ω) (hl : Ω.lookup i = some root) (hr : Read root Q m)
    (hw : Write root Q (.shrLoan vis ℓ α m) new)
    (hA : ∀ p, p ∈ (Env.consAnon u (Ω.update i new)).anchors ↔ p ∈ Ω.anchors) :
    Env.MembersUnexposed_m210C D Γ (Env.consAnon u (Ω.update i new)) :=
  Env.MembersUnexposed_m210C.of_tracked_subset_m248B
    ((Env.TrackedUnexposed.slIns_m248B h hl hr hw).of_outFrames_eq_m244B
      (Env.outFrames_consAnonList [u] _))
    (Env.memLfts_m210C_subset_m244B subset_rfl subset_rfl hA)

end BorrowCheck.LLBCA

end
