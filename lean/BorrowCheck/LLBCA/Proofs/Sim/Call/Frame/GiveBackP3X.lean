module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.GiveBackLanding
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXCore
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.P3DResidue

/-!
# P3-X across the give-backs of the End run (round m50, worker B)

Part (ii) of `Env.TrackedUncrossable.endPhase_TODO` in its P3-X form (`Env.TrackedUncrossableX`,
P3 at exposed borrows): a give-back (`DirectReorgEnd.GiveBack`) writing outside the current frame
keeps P3-X.

* The dead-borrow write at the borrow's path (`DMB(…, none)`) is a leaf write
  (`Env.TrackedUncrossableX.envWrite_leaf_m23`).
* The write of the given-back value at the slot (`Env.TrackedUncrossableX.slotWrite_m50B`): the
  slot of a dying (or soft) loan outside the current frame is landed chain-free
  (`Env.DyingOuterLanded.slot_tuD`, `Env.SoftSlotsLanded.slot_tuD`), so every arrived borrow is
  landed chain-free (`Value.LandedFreeD.arrival_tuD`, G-SLOT) and therefore **not exposed**: this
  is crate TA's arrival (`reports/bc3-w3-m27.md`), the reason for the switch to P3-X. A borrow
  outside the arrived value keeps its head and exposure, and its crossings pull back unless they
  pass strictly through the slot (`Value.WrapCrossableAt.write_back_notThru_m50B`); such a
  crossing puts the slot on a folded spine, so the off-spine slot is proved and the buried slot is
  the residue row `Env.P3DTransportOpen.p3xSlotCross_m50B`.
* ReorgEnd-ReservedBorrow-Cyclic writes a node whose borrows are buried and whose box/borrow
  paths are loan steps (`Env.TrackedUncrossableX.selfWrite_m53A`, round m53A).
* The two reserved give-backs creating a mutable borrow at the borrow's path (round m95D) write a
  mutable loan (`selfWrite_m53A`) and then the new borrow at a soft slot (`Env.SoftSlotsLanded`:
  the reserved borrow's path is not exposed), i.e. a slot write (`slotWrite_m50B`). The former row
  `p3xGbReserved_m50B` (FALSE as a bare proposition) is deleted.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### Box/borrow paths -/

/-- A box/borrow path passing conditionals and the loans folded spines pass is a folded spine. -/
theorem Value.BoxBorrowIteAlong.toFolded_m50B :
    ∀ {P : PathElems} {v : Value}, v.BoxBorrowIteAlong P → v.FoldedSpineAlong P
  | [], _, _ => trivial
  | e :: P, v, h => by
      obtain ⟨-, c, hc, h'⟩ := Value.boxBorrowIteAlong_cons_iff.mp h
      have ih := Value.BoxBorrowIteAlong.toFolded_m50B h'
      cases v with
      | box w =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact ih
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.BoxBorrowIteAlong] at h
      | mutBorrow ℓ α₀ α τ₀ τ w =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact ih
          | var | loan | cycle | bot | field | ifThenElse => simp [Value.BoxBorrowIteAlong] at h
      | tuple vs =>
          cases e with
          | field i =>
              simp only [Value.childAt] at hc
              exact ⟨c, hc, ih⟩
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.BoxBorrowIteAlong] at h
      | ifThenElse s b w τ₀ τ' =>
          cases e with
          | ifThenElse =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact ih
          | var | deref | loan | cycle | bot | field => simp [Value.BoxBorrowIteAlong] at h
      | fakeMutLoan α w =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact ih
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.BoxBorrowIteAlong] at h
      | shrLoan vis ℓ α w =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact ih
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.BoxBorrowIteAlong] at h
      | resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs =>
          cases res with
          | true =>
              cases e with
              | loan =>
                  simp only [Value.childAt, Option.some.injEq] at hc
                  subst hc
                  exact ih
              | var | deref | cycle | bot | field | ifThenElse =>
                  simp [Value.BoxBorrowIteAlong] at h
          | false => simp [Value.BoxBorrowIteAlong] at h
      | activatedResLoan α τ_p τ_c β τ_f w =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact ih
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.BoxBorrowIteAlong] at h
      | activatedResBorrow α τ_p β τ_f w =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact ih
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.BoxBorrowIteAlong] at h
      | _ => simp [Value.BoxBorrowIteAlong] at h

/-- **Box/borrow paths are kept by a write that is not strictly above their end** (the twin of
    `Value.FoldedSpineAlong.write_tuD`). -/
theorem Value.BoxBorrowIteAlong.write_notThru_m50B : ∀ {P : PathElems} {v : Value}
    {W : PathElems} {x v' : Value}, v.BoxBorrowIteAlong P → Write v W x v' →
    (∀ e Y, P ≠ W ++ e :: Y) → v'.BoxBorrowIteAlong P
  | [], _, _, _, _, _, _, _ => trivial
  | e :: P, v, W, x, v', h, hw, hW => by
      cases W with
      | nil => exact absurd rfl (hW e P)
      | cons e' W =>
          obtain ⟨hs, c, hc, hP⟩ := Value.boxBorrowIteAlong_cons_iff.mp h
          refine Value.boxBorrowIteAlong_cons_iff.mpr
            ⟨(Write.boxBorrowIteAlong_single hw e).mpr hs, ?_⟩
          obtain ⟨c₀, c', hc₀, hw', rfl⟩ := Write.cons_tuD hw
          by_cases he : e = e'
          · subst he
            rw [hc] at hc₀
            cases hc₀
            exact ⟨c', Value.childAt_setChildTuD_self hc,
              Value.BoxBorrowIteAlong.write_notThru_m50B hP hw' fun e₂ Y h =>
                hW e₂ Y (by rw [h]; rfl)⟩
          · exact ⟨c, by rw [Value.childAt_setChildTuD_ne hc₀ he]; exact hc, hP⟩

/-! ### Crossings across a write -/

/-- A crossing through `W` puts `W` on a folded spine. -/
theorem Value.WrapCrossThru_m50B.foldedSpine {root : Value} {S W : PathElems}
    (h : root.WrapCrossThru_m50B D S W) : root.FoldedSpineAlong W := by
  obtain ⟨Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, R, P₂, e, Y, -, hQ, hrK, hB, -, heq⟩ := h
  have hK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).FoldedSpineAlong
      (.field k :: (R ++ .deref :: P₂)) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, hB.toFolded_m50B⟩
  have hfull := (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr ⟨hQ, hK⟩
  rw [heq] at hfull
  exact Value.FoldedSpineAlong.of_append_tuD hfull

/-- **Wrap-crossability pulls back across a write at `W` for a given crossing walk that does not
    pass strictly through `W`** (round m53A; extracted from
    `Value.WrapCrossableAt.write_back_notThru_m50B`): the borrow `M` at `Q ++ .field k :: R`,
    not inside the written value, and the walk of the fold at `Q` through `M` along
    `R ++ .deref :: P₂` give the same crossing before the write. -/
theorem Value.WrapCrossableAt.write_back_walk_m53A {root out x n : Value} {W : PathElems}
    (hw : Write root W x out) (hrW : Read root W n) {Q : PathElems} {T : String} {n' : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vsc : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vsc.length)
    {R P₂ : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hWS : ¬ W <+: Q ++ .field k :: R)
    (hr : Read out (Q ++ .field k :: R) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hQ : out.FoldedSpineAlong Q)
    (hrK : Read out Q (.adt T n' false (some (αs, θ₀)) τs vsc ηs ζ φ))
    (hB : vsc[k].BoxBorrowIteAlong (R ++ .deref :: P₂))
    (hT : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n' αs τs (ηs.map some)).length), ∃ A : BC.Ty,
        BC.Ty.StructAtI (T_d.fieldTypesExists n' αs τs (ηs.map some))[k]
          (PathElems.toBCI (R ++ .deref :: P₂)) (.bot A))
    (hnot : ∀ e Y, Q ++ .field k :: (R ++ .deref :: P₂) ≠ W ++ e :: Y) :
    ∃ w₀, Read root (Q ++ .field k :: R) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) ∧
      root.WrapCrossableAt D (Q ++ .field k :: R) := by
  have hrev : Write out W n root := Write.reverse_tuD hw hrW
  have hQW : ∀ e Y, Q ≠ W ++ e :: Y := fun e Y h => hnot e (Y ++ .field k :: (R ++ .deref :: P₂))
    (by rw [h]; simp)
  have hQ₀ : root.FoldedSpineAlong Q := Value.FoldedSpineAlong.write_tuD hQ hrev hQW
  obtain ⟨K', hK', hKR⟩ := hr.split
  obtain rfl := Read.det hK' hrK
  obtain ⟨u, hu, huR⟩ := Read.cons_iff.mp hKR
  simp only [Value.childAt] at hu
  have hu' : u = vsc[k] := ((List.getElem?_eq_some_iff.mp hu).2).symm
  subst hu'
  rcases hw.read_cases hrK with ⟨hdisj, hrK₀⟩ | ⟨S', hQS, -⟩ | ⟨S'', hWS', hne, old, hold, hwo⟩
  · rcases hw.read_cases hr with ⟨-, hr₀⟩ | ⟨S₃, hS₃, -⟩ | ⟨S₄, hS₄, -, -⟩
    · exact ⟨w, hr₀, Q, T, n', αs, θ₀, τs, vsc, ηs, ζ, φ, k, hk, R, P₂, rfl, hQ₀, hrK₀, hB, hT⟩
    · exact absurd ⟨S₃, hS₃.symm⟩ hWS
    · exact absurd ⟨PathElem.field k :: R ++ S₄, by rw [hS₄]; simp⟩ hdisj.2
  · exfalso
    cases S' with
    | nil =>
        rw [List.append_nil] at hQS
        subst hQS
        exact hnot (.field k) (R ++ .deref :: P₂) rfl
    | cons e S'' => exact hQW e S'' hQS
  · obtain ⟨j, σ, σ', S₂, vs₀, hS''e, rfl, hσ, rfl, hwσ⟩ := Write.adt_back hwo hne rfl
    have hk₀ : k < vs₀.length := by simpa using hk
    by_cases hjk : j = k
    · subst hjk
      have he : (vs₀.set j σ')[j]'hk = σ' := by simp
      have hσe : vs₀[j]'hk₀ = σ := ((List.getElem?_eq_some_iff.mp hσ).2)
      rw [he] at hB huR
      have hrσ : Read σ S₂ n := by
        rw [hWS', hS''e] at hrW
        obtain ⟨o, ho, hoX⟩ := hrW.split
        obtain rfl := Read.det ho hold
        obtain ⟨c, hc, hcX⟩ := Read.cons_iff.mp hoX
        simp only [Value.childAt, hσ, Option.some.injEq] at hc
        subst hc
        exact hcX
      have hB₀ : σ.BoxBorrowIteAlong (R ++ .deref :: P₂) :=
        Value.BoxBorrowIteAlong.write_notThru_m50B hB (Write.reverse_tuD hwσ hrσ)
          fun e Y h => hnot e Y (by rw [hWS', hS''e, h]; simp)
      have hread : ∃ w₀, Read σ R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) := by
        rcases hwσ.read_cases huR with ⟨-, h₀⟩ | ⟨S₃, hR, -⟩ | ⟨S₄, -, hne₄, old', hold', hwo'⟩
        · exact ⟨w, h₀⟩
        · exact absurd ⟨S₃, by rw [hWS', hS''e, hR]; simp⟩ hWS
        · obtain ⟨w₀, rfl⟩ := Write.mutBorrow_back hwo' hne₄ rfl
          exact ⟨w₀, hold'⟩
      obtain ⟨w₀, hR₀⟩ := hread
      refine ⟨w₀, hold.append (Read.cons_iff.mpr ⟨σ, by simp [Value.childAt, hσ], hR₀⟩),
        Q, T, n', αs, θ₀, τs, vs₀, ηs, ζ, φ, j, hk₀, R, P₂, rfl, hQ₀, hold, ?_,
        fun T_d hT' hk' => hT T_d hT' hk'⟩
      rw [hσe]
      exact hB₀
    · have he : (vs₀.set j σ')[k]'hk = vs₀[k]'hk₀ := by simp [hjk]
      rw [he] at hB huR
      refine ⟨w, hold.append (Read.cons_iff.mpr ⟨vs₀[k], by simp [Value.childAt, hk₀], huR⟩),
        Q, T, n', αs, θ₀, τs, vs₀, ηs, ζ, φ, k, hk₀, R, P₂, rfl, hQ₀, hold, hB,
        fun T_d hT' hk' => hT T_d hT' hk'⟩


/-- **A crossing whose walk ends at or above the write position pulls back** (round m53A; the
    sub-case of `Env.P3DTransportOpen.p3xSlotCross_m50B` where the `⊥` lies on `M`'s own crossing
    walk at or above the slot): `Value.WrapCrossableAt.write_back_walk_m53A`, the walk not passing
    strictly through `W`. -/
theorem Value.WrapCrossAbove_m53A.write_back_m53A {root out x n : Value} {W S : PathElems}
    (h : out.WrapCrossAbove_m53A D S W) (hw : Write root W x out) (hrW : Read root W n)
    (hWS : ¬ W <+: S) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    ∃ w₀, Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) ∧ root.WrapCrossableAt D S := by
  obtain ⟨Q, T, n', αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, R, P₂, Z, rfl, hQ, hrK, hB, hT, hW⟩ := h
  refine Value.WrapCrossableAt.write_back_walk_m53A hw hrW hk hWS hr hQ hrK hB hT
    fun e Y h' => ?_
  have hlen := congrArg List.length h'
  rw [hW] at hlen
  simp only [List.length_append, List.length_cons] at hlen
  omega

/-- **Wrap-crossability pulls back across any write at `W` not at or above the borrow**, unless
    the crossing walk passes strictly through `W` (the generalization of
    `Value.WrapCrossableAt.write_back_leaf`: no assumption on the new node `x`). -/
theorem Value.WrapCrossableAt.write_back_notThru_m50B {root out x n : Value} {W : PathElems}
    (hw : Write root W x out) (hrW : Read root W n) {S : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} (hWS : ¬ W <+: S)
    (hr : Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hc : out.WrapCrossableAt D S) :
    (∃ w₀, Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) ∧ root.WrapCrossableAt D S) ∨
      out.WrapCrossThru_m50B D S W := by
  obtain ⟨Q, T, n', αs, θ₀, τs, vsc, ηs, ζ, φ, k, hk, R, P₂, rfl, hQ, hrK, hB, hT⟩ := hc
  by_cases hthru : ∃ e Y, Q ++ .field k :: (R ++ .deref :: P₂) = W ++ e :: Y
  · obtain ⟨e, Y, heq⟩ := hthru
    exact .inr ⟨Q, T, n', αs, θ₀, τs, vsc, ηs, ζ, φ, k, hk, R, P₂, e, Y, rfl, hQ, hrK, hB, hT,
      heq⟩
  exact .inl (Value.WrapCrossableAt.write_back_walk_m53A hw hrW hk hWS hr hQ hrK hB hT
    fun e Y h => hthru ⟨e, Y, h⟩)

/-! ### Crossings through a node whose box/borrow paths are loan steps (round m53A) -/

/-- The BC path of a list of `loan` steps is empty. -/
theorem PathElems.toBCI_loans_m53A : ∀ {Y : PathElems}, (∀ z ∈ Y, z = .loan) →
    PathElems.toBCI Y = []
  | [], _ => rfl
  | e :: Y, h => by
      obtain rfl := h e (by simp)
      simp only [PathElems.toBCI]
      exact PathElems.toBCI_loans_m53A fun z hz => h z (List.mem_cons_of_mem _ hz)

/-- A box/borrow path splits at an intermediate node. -/
theorem Value.BoxBorrowIteAlong.append_m53A : ∀ {A B : PathElems} {v m : Value}, Read v A m →
    v.BoxBorrowIteAlong (A ++ B) → v.BoxBorrowIteAlong A ∧ m.BoxBorrowIteAlong B
  | [], B, v, m, hr, h => by
      obtain rfl := Read.det hr (.base rfl rfl)
      exact ⟨trivial, h⟩
  | e :: A, B, v, m, hr, h => by
      obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
      rw [List.cons_append] at h
      obtain ⟨h₁, c', hc', h'⟩ := Value.boxBorrowIteAlong_cons_iff.mp h
      rw [hc] at hc'
      cases hc'
      obtain ⟨hA, hB⟩ := Value.BoxBorrowIteAlong.append_m53A hr' h'
      exact ⟨Value.boxBorrowIteAlong_cons_iff.mpr ⟨h₁, c, hc, hA⟩, hB⟩

/-- Proof-only (round m53A): every box/borrow path of `x` from `x` itself consists of `loan`
    steps (which `PathElems.toBCI` erases). -/
def Value.LoanOnlyBBI_m53A (x : Value) : Prop :=
  ∀ e Y, x.BoxBorrowIteAlong (e :: Y) → ∀ z ∈ e :: Y, z = .loan

/-- A cyclic reserved loan has no non-empty box/borrow path. -/
theorem Value.loanOnlyBBI_cyclicResLoan_m53A {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β₀ β : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {c : Value} :
    (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c).LoanOnlyBBI_m53A := by
  intro e Y h
  cases e with
  | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.BoxBorrowIteAlong] at h

/-- A fake loan over a node whose box/borrow paths are loan steps. -/
theorem Value.LoanOnlyBBI_m53A.fakeMutLoan {α : Option Lifetime} {c : Value}
    (h : c.LoanOnlyBBI_m53A) : (Value.fakeMutLoan α c).LoanOnlyBBI_m53A := by
  intro e Y hb
  cases e with
  | loan =>
      simp only [Value.BoxBorrowIteAlong] at hb
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · rfl
      · cases Y with
        | nil => simp at hz'
        | cons e' Y' => exact h e' Y' hb z hz'
  | var | deref | cycle | bot | field | ifThenElse => simp [Value.BoxBorrowIteAlong] at hb

/-- An activated reserved loan over a node whose box/borrow paths are loan steps. -/
theorem Value.LoanOnlyBBI_m53A.activatedResLoan {α : Option Lifetime} {τ_p τ_c : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {c : Value} (h : c.LoanOnlyBBI_m53A) :
    (Value.activatedResLoan α τ_p τ_c β τ_f c).LoanOnlyBBI_m53A := by
  intro e Y hb
  cases e with
  | loan =>
      simp only [Value.BoxBorrowIteAlong] at hb
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · rfl
      · cases Y with
        | nil => simp at hz'
        | cons e' Y' => exact h e' Y' hb z hz'
  | var | deref | cycle | bot | field | ifThenElse => simp [Value.BoxBorrowIteAlong] at hb

/-- `Value.LoanOnlyBBI_m53A` of a conditional choice of nodes. -/
theorem Value.LoanOnlyBBI_m53A.ite {c : Prop} [Decidable c] {a b : Value}
    (ha : a.LoanOnlyBBI_m53A) (hb : b.LoanOnlyBBI_m53A) : (if c then a else b).LoanOnlyBBI_m53A := by
  split
  · exact ha
  · exact hb

/-- Proof-only (round m53A): every mutable borrow inside `x` is off `x`'s folded spines or in
    activated content of `x`. -/
def Value.MBBuried_m53A (x : Value) : Prop :=
  ∀ (X : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), Read x X (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    ¬ x.FoldedSpineAlong X ∨ x.InArlArbContent X

/-- No folded spine passes a cyclic reserved loan. -/
theorem Value.mbBuried_cyclicResLoan_m53A {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β₀ β : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {c : Value} :
    (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c).MBBuried_m53A := by
  intro X ℓ' α₀ α τ_p_0 τ_p w hr
  left
  intro hs
  cases X with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e X =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp [Value.FoldedSpineAlong] at hs

/-- A fake loan over a node whose mutable borrows are buried. -/
theorem Value.MBBuried_m53A.fakeMutLoan {α : Option Lifetime} {c : Value}
    (h : c.MBBuried_m53A) : (Value.fakeMutLoan α c).MBBuried_m53A := by
  intro X ℓ' α₀ α' τ_p_0 τ_p w hr
  cases X with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e X =>
      obtain ⟨c', hc, hr'⟩ := Read.cons_iff.mp hr
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          rcases h X ℓ' α₀ α' τ_p_0 τ_p w hr' with hns | ⟨Q₀, R, u, hX, hru, hu⟩
          · exact .inl fun hs => hns (by simpa only [Value.FoldedSpineAlong] using hs)
          · exact .inr ⟨.loan :: Q₀, R, u, by rw [hX]; rfl, Read.cons_iff.mpr ⟨_, rfl, hru⟩, hu⟩
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- Every mutable borrow inside an activated reserved loan is in its activated content. -/
theorem Value.mbBuried_activatedResLoan_m53A {α : Option Lifetime} {τ_p τ_c : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {c : Value} :
    (Value.activatedResLoan α τ_p τ_c β τ_f c).MBBuried_m53A := by
  intro X ℓ' α₀ α' τ_p_0 τ_p' w hr
  cases X with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e X =>
      cases e with
      | loan => exact .inr ⟨[], X, _, rfl, .base rfl rfl, .inr ⟨_, _, _, _, _, _, rfl⟩⟩
      | var | deref | cycle | bot | field | ifThenElse =>
          exact .inl fun hs => by simp [Value.FoldedSpineAlong] at hs

/-- A mutable loan has no non-empty box/borrow path (round m95D). -/
theorem Value.loanOnlyBBI_mutLoan_m95D {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_f : BC.Ty}
    {τs : List BC.Ty} :
    (Value.mutLoan vis ℓ α₀ α τ_f τs).LoanOnlyBBI_m53A := by
  intro e Y h
  cases e with
  | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.BoxBorrowIteAlong] at h

/-- A mutable loan holds no mutable borrow (round m95D). -/
theorem Value.mbBuried_mutLoan_m95D {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_f : BC.Ty}
    {τs : List BC.Ty} :
    (Value.mutLoan vis ℓ α₀ α τ_f τs).MBBuried_m53A := by
  intro X ℓ' α₀' α' τ_p_0 τ_p w hr
  cases X with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e X =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- `Value.MBBuried_m53A` of a conditional choice of nodes. -/
theorem Value.MBBuried_m53A.ite {c : Prop} [Decidable c] {a b : Value}
    (ha : a.MBBuried_m53A) (hb : b.MBBuried_m53A) : (if c then a else b).MBBuried_m53A := by
  split
  · exact ha
  · exact hb

/-- **A crossing through the write position ends in loan steps below it** (round m53A): when every
    box/borrow path of the written node `x` is made of `loan` steps, a crossing of `M` (not inside
    `x`) after the write passing strictly through `W` is, cut at `W`, a crossing after the write
    that does not pass strictly through `W` (`PathElems.toBCI` erases the loan steps), hence a
    crossing before it (`Value.WrapCrossableAt.write_back_walk_m53A`). -/
theorem Value.WrapCrossThru_m50B.shorten_m53A {root out x n : Value} {W S : PathElems}
    (h : out.WrapCrossThru_m50B D S W) (hw : Write root W x out) (hrW : Read root W n)
    (hWS : ¬ W <+: S) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hlo : x.LoanOnlyBBI_m53A) :
    ∃ w₀, Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) ∧ root.WrapCrossableAt D S := by
  obtain ⟨Q, T, n', αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, R, P₂, e, Y, rfl, hQ, hrK, hB, hT, heq⟩ := h
  have hsplit : ∃ P₂', W = Q ++ .field k :: (R ++ .deref :: P₂') ∧ P₂ = P₂' ++ e :: Y := by
    have heq' : (Q ++ .field k :: R) ++ .deref :: P₂ = W ++ e :: Y := by
      simpa only [List.append_assoc, List.cons_append] using heq
    rcases List.append_eq_append_iff.mp heq' with ⟨a', hW, hb⟩ | ⟨c', hA, -⟩
    · cases a' with
      | nil => exact (hWS ⟨[], by simp [hW]⟩).elim
      | cons d c'' =>
          simp only [List.cons_append, List.cons.injEq] at hb
          obtain ⟨rfl, hP⟩ := hb
          exact ⟨c'', by simp [hW], hP⟩
    · exact (hWS ⟨c', hA.symm⟩).elim
  obtain ⟨P₂', rfl, rfl⟩ := hsplit
  have hrx : Read vs[k] (R ++ .deref :: P₂') x := by
    obtain ⟨K, hK, hKx⟩ := hw.readback.split
    obtain rfl := Read.det hK hrK
    obtain ⟨u, hu, hux⟩ := Read.cons_iff.mp hKx
    simp only [Value.childAt] at hu
    obtain ⟨hk₁, hku⟩ := List.getElem?_eq_some_iff.mp hu
    subst hku
    exact hux
  have hB2 : vs[k].BoxBorrowIteAlong ((R ++ .deref :: P₂') ++ e :: Y) := by
    simpa only [List.append_assoc, List.cons_append] using hB
  obtain ⟨hB', hBx⟩ := Value.BoxBorrowIteAlong.append_m53A hrx hB2
  have hloans := hlo e Y hBx
  have hbci : PathElems.toBCI (R ++ .deref :: (P₂' ++ e :: Y)) =
      PathElems.toBCI (R ++ .deref :: P₂') := by
    rw [show R ++ .deref :: (P₂' ++ e :: Y) = (R ++ .deref :: P₂') ++ e :: Y by simp,
      PathElems.toBCI_append, PathElems.toBCI_loans_m53A hloans, List.append_nil]
  refine Value.WrapCrossableAt.write_back_walk_m53A hw hrW hk hWS hr hQ hrK hB'
    (fun T_d hd hk' => ?_) fun e' Y' h' => ?_
  · obtain ⟨A, hA⟩ := hT T_d hd hk'
    exact ⟨A, by rwa [hbci] at hA⟩
  · have hlen := congrArg List.length h'
    simp only [List.length_append, List.length_cons] at hlen
    omega

/-! ### The slot write -/

/-- **P3-X across the write of a given-back value at a slot landed chain-free** (`hslot`, where
    the slot is a named binding outside the current frame): an arrived borrow is landed
    chain-free (`Value.LandedFreeD.arrival_tuD`; G-SLOT, `Value.BelowBotD.write_slot_tuD`, with
    the residue `Env.P3DTransportOpen.outerSlotRobust` at a live reservation), so not exposed; a
    borrow outside the arrived value keeps its head and exposure
    (`Value.ExposedMB.write_back_m23`), and its crossing pulls back
    (`Value.WrapCrossableAt.write_back_notThru_m50B`) unless it passes strictly through the slot,
    which is then on a folded spine: impossible at an off-spine slot, the residue
    `Env.P3DTransportOpen.p3xSlotCross_m50B` at a buried one. -/
theorem Env.TrackedUncrossableX.slotWrite_m50B {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π_l : Path} {x : Value} (h : Env.TrackedUncrossableX D L Φ Ω) (hw : EnvWrite Ω π_l x Ω')
    (hslot : ∀ k x root, Call.Env.outOffset (k + 1) Ω ≤ π_l.pos →
      Ω.bindings[π_l.pos]? = some (.named x, root) → root.LandedFreeD D π_l.projs) :
    Env.TrackedUncrossableX D L Φ Ω' := by
  have hoff : ∀ d, Call.Env.outOffset d Ω' = Call.Env.outOffset d Ω :=
    Call.EnvWrite.outOffset_eq hw
  obtain ⟨p, W⟩ := π_l
  cases hw with
  | @base root out hl hwr hΩ =>
  obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
  change root₀ = root at hroot
  subst hroot hΩ
  obtain ⟨n, hrn⟩ := Write.read_source_tuD hwr
  refine h.of_pointwise_m23 hoff fun k j x' v' hj hb S ℓ α₀ α τ_p_0 τ_p w' hr htr hx hcr => ?_
  rw [Env.bindings_update Ω p out hget] at hb
  by_cases hjp : j = p
  · subst hjp
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hfree := hslot k x' root₀ hj hget
    by_cases hWS : W <+: S
    · exfalso
      obtain ⟨X, rfl⟩ := hWS
      obtain ⟨m, hm, hmX⟩ := Read.split hr
      obtain rfl := Read.det hm hwr.readback
      have hbb : root₀.FoldedSpineAlong W → ¬ root₀.InArlArbContent W → root₀.BelowBotD D W →
          out.BelowBotD D (W ++ X) := fun hsp hna hbb₀ => by
        have hend : ∀ y', Read m X y' → y'.childAt .ifThenElse = none := fun y' hy' => by
          obtain rfl := Read.det hy' hmX
          rfl
        by_cases hnl : ∀ Z z, Z <+: X → Read m Z z → z.HoldsLiveRes →
            ∃ Z' z', Z' <+: Z ∧ Z' ≠ Z ∧ Read m Z' z' ∧ z'.childAt .ifThenElse = none
        · exact hbb₀.write_slot_tuD hwr ⟨_, hmX⟩ hend hnl
        · push Not at hnl
          exact Env.P3DTransportOpen.residue_TODO (.outerSlotRobust
            (le_trans (Env.curFrame_length_le_outOffset_tuD _ k) hj) hget hbb₀ hsp hna hwr ⟨_, hmX⟩
            hnl)
      rcases hfree.arrival_tuD hwr hrn hbb with hns | hbd | harl
      · exact hns hx.1
      · exact hx.2.1 hbd
      · exact hx.2.2 harl
    · have hx₀ : root₀.ExposedMB D S := hx.write_back_m23 hwr hrn hWS
      rcases Value.WrapCrossableAt.write_back_notThru_m50B hwr hrn hWS hr hcr with
        ⟨w₀, hr₀, hc₀⟩ | hthru
      · exact ⟨root₀, S, ℓ, α₀, α, τ_p_0, τ_p, w₀, hget, hr₀, htr, hx₀, hc₀⟩
      · have hsW : root₀.FoldedSpineAlong W :=
          Value.FoldedSpineAlong.write_tuD hthru.foldedSpine (Write.reverse_tuD hwr hrn)
            fun e Y he => by simpa using congrArg List.length he
        by_cases hab : out.WrapCrossAbove_m53A D S W
        · obtain ⟨w₀, hr₀, hc₀⟩ := hab.write_back_m53A hwr hrn hWS hr
          exact ⟨root₀, S, ℓ, α₀, α, τ_p_0, τ_p, w₀, hget, hr₀, htr, hx₀, hc₀⟩
        rcases hfree with hns | hbd | harl
        · exact absurd hsW hns
        · obtain ⟨w₀, hr₀, hc₀⟩ := Env.P3DTransportOpen.residue_TODO
            (.p3xSlotCross_m50B hwr hrn hsW (.inl hbd) hWS hr hx hthru hab)
          exact ⟨root₀, S, ℓ, α₀, α, τ_p_0, τ_p, w₀, hget, hr₀, htr, hx₀, hc₀⟩
        · obtain ⟨w₀, hr₀, hc₀⟩ := Env.P3DTransportOpen.residue_TODO
            (.p3xSlotCross_m50B hwr hrn hsW (.inr harl) hWS hr hx hthru hab)
          exact ⟨root₀, S, ℓ, α₀, α, τ_p_0, τ_p, w₀, hget, hr₀, htr, hx₀, hc₀⟩
  · rw [List.getElem?_set_ne (Ne.symm hjp)] at hb
    exact ⟨v', S, ℓ, α₀, α, τ_p_0, τ_p, w', hb, hr, htr, hx, hcr⟩

/-- **P3-X across a write of a node whose borrows are buried and whose box/borrow paths are loan
    steps** (round m53A; the write of ReorgEnd-ReservedBorrow-Cyclic): an arrived borrow is off
    the written node's folded spines or in its activated content, so not exposed; a borrow outside
    the written value keeps its head and exposure (`Value.ExposedMB.write_back_m23`), and its
    crossing pulls back (`Value.WrapCrossableAt.write_back_notThru_m50B`), also when it passes
    strictly through the write position (`Value.WrapCrossThru_m50B.shorten_m53A`). No landing
    fact is needed. -/
theorem Env.TrackedUncrossableX.selfWrite_m53A {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env}
    {π_l : Path} {x : Value} (h : Env.TrackedUncrossableX D L Φ Ω) (hw : EnvWrite Ω π_l x Ω')
    (hns : x.MBBuried_m53A) (hlo : x.LoanOnlyBBI_m53A) :
    Env.TrackedUncrossableX D L Φ Ω' := by
  have hoff : ∀ d, Call.Env.outOffset d Ω' = Call.Env.outOffset d Ω :=
    Call.EnvWrite.outOffset_eq hw
  obtain ⟨p, W⟩ := π_l
  cases hw with
  | @base root out hl hwr hΩ =>
  obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
  change root₀ = root at hroot
  subst hroot hΩ
  obtain ⟨n, hrn⟩ := Write.read_source_tuD hwr
  refine h.of_pointwise_m23 hoff fun k j x' v' _ hb S ℓ α₀ α τ_p_0 τ_p w' hr htr hx hcr => ?_
  rw [Env.bindings_update Ω p out hget] at hb
  by_cases hjp : j = p
  · subst hjp
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    by_cases hWS : W <+: S
    · exfalso
      obtain ⟨X, rfl⟩ := hWS
      obtain ⟨m, hm, hmX⟩ := Read.split hr
      obtain rfl := Read.det hm hwr.readback
      rcases hns X ℓ α₀ α τ_p_0 τ_p w' hmX with hsp | ⟨Q₀, R, u, hX, hru, hu⟩
      · exact hsp ((Value.FoldedSpineAlong.append_iff_tuD hm).mp hx.1).2
      · exact hx.2.2 ⟨W ++ Q₀, R, u, by rw [hX, List.append_assoc], hm.append hru, hu⟩
    · have hx₀ : root₀.ExposedMB D S := hx.write_back_m23 hwr hrn hWS
      rcases Value.WrapCrossableAt.write_back_notThru_m50B hwr hrn hWS hr hcr with
        ⟨w₀, hr₀, hc₀⟩ | hthru
      · exact ⟨root₀, S, ℓ, α₀, α, τ_p_0, τ_p, w₀, hget, hr₀, htr, hx₀, hc₀⟩
      · obtain ⟨w₀, hr₀, hc₀⟩ := hthru.shorten_m53A hwr hrn hWS hr hlo
        exact ⟨root₀, S, ℓ, α₀, α, τ_p_0, τ_p, w₀, hget, hr₀, htr, hx₀, hc₀⟩
  · rw [List.getElem?_set_ne (Ne.symm hjp)] at hb
    exact ⟨v', S, ℓ, α₀, α, τ_p_0, τ_p, w', hb, hr, htr, hx, hcr⟩

/-! ### The give-backs -/

/-- **P3-X across a give-back** (part (ii) of `Env.TrackedUncrossable.endPhase_TODO`, round m50;
    since round m95D without the premise that the step writes outside the current frame, which only
    the deleted row used): ReorgEnd-MutableBorrow-Kill,
    ReorgEnd-PinnedMutableBorrow-Kill and ReorgEnd-CyclicMutableBorrow (a leaf write of the dead
    borrow, then the slot write), ReorgEnd-VirtualMutableLoan and the mutable return of a cyclic
    reserved borrow (the slot write) by `Env.TrackedUncrossableX.slotWrite_m50B`, the slot being
    landed chain-free as in the landing proof `Env.OuterLoansLandedD.giveBack` (a dying loan,
    `Env.DyingOuterLanded.slot_tuD`, or a soft slot, `Env.SoftSlotsLanded.slot_tuD`);
    ReorgEnd-ReservedBorrow-Cyclic (round m53A) by `Env.TrackedUncrossableX.selfWrite_m53A`: it
    writes an activated reserved loan, a cyclic reserved loan or a fake loan over one, whose
    borrows are buried and whose box/borrow paths are at most two `loan` steps.
    Round m95D: the two reserved give-backs that create a mutable borrow at the borrow's path
    (ReorgEnd-ReservedBorrow-Activate, ReorgEnd-CyclicReservedBorrow; the former row
    `p3xGbReserved_m50B`, FALSE as a bare proposition, `reports/bc3-wC-m85.md` (a)) write the loan's
    node first (a mutable loan, possibly under a fake loan or an activated reserved loan: no mutable
    borrow, loan-only box/borrow paths, `selfWrite_m53A`) and then the new borrow at the reserved
    borrow's path, which is a soft slot (`Value.SoftSlotD`: a cyclic reserved borrow, or a reserved
    borrow whose `α₀` dies) hence landed chain-free (`hsl`, i.e. not exposed before the step — the
    premise `hnx` of m85's corrected row) and kept so by the disjoint first write
    (`Env.slot_envWrite_tuD`): the slot write `slotWrite_m50B`. Round m132D (plan R3): `hsl` is
    only the borrow-slot fact `Env.BorrowSlotsLanded_m130I`; the cyclic reserved loan of
    ReorgEnd-CyclicReservedBorrow-MutReturn, a soft subject of the dying `β₀`, is landed by `hdl`
    (`Env.DyingOuterLanded.softSlot_m130I`). -/
theorem Env.TrackedUncrossableX.giveBack_m50B {Δ : TyVarCtx} {G : BC.LftCtx}
    {L Φ : Nat → Finset Lifetime} {F : Finset Lifetime} {a b : Env}
    (hg : DirectReorgEnd.GiveBack D Δ G a b)
    (hP : Env.TrackedUncrossableX D L Φ a) (hdl : Env.DyingOuterLanded D G a)
    (hG : ∀ α₀, α₀ ∉ G.live → α₀ ∉ a.hidden) (hsl : Env.BorrowSlotsLanded_m130I D F a)
    (hFG : ∀ x ∈ F, x ∈ G.live) : Env.TrackedUncrossableX D L Φ b := by
  have hleaf : ∀ {Ω₁ : Env} {π : Path} {α : Option Lifetime} {τ₁ τ₂ τ₃ τ₄ : BC.Ty},
      EnvWrite a π (.deadMutBorrow α τ₁ τ₂ τ₃ τ₄ none) Ω₁ → Env.TrackedUncrossableX D L Φ Ω₁ :=
    fun hw => hP.envWrite_leaf_m23 hw (fun _ _ h => by simp [Value.BoxBorrowIteAlong] at h)
      (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
      (fun _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
  cases hg with
  | mutBorrowKill _ hl hdisj hdead _ hw₁ _ _ _ hw₂ =>
      exact (hleaf hw₁).slotWrite_m50B hw₂ (Env.slot_envWrite_tuD hw₁ hdisj
        (hdl.slot_tuD hG hl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩)) hdead))
  | pinnedMutBorrowKill _ hl hdisj hdead _ hw₁ _ _ _ hw₂ =>
      exact (hleaf hw₁).slotWrite_m50B hw₂ (Env.slot_envWrite_tuD hw₁ hdisj
        (hdl.slot_tuD hG hl (.inl (.inl ⟨_, _, _, _, _, .base rfl rfl⟩)) hdead))
  | virtualMutLoan hl hdead _ _ _ _ hw =>
      exact hP.slotWrite_m50B hw (hdl.slot_tuD hG hl (.inl (.inr ⟨_, _, _, _, .base rfl rfl⟩))
        hdead)
  | cyclicMutBorrow _ hl hdisj hw₁ _ _ _ hw₂ =>
      exact (hleaf hw₁).slotWrite_m50B hw₂ (Env.slot_envWrite_tuD hw₁ hdisj
        (hsl.slot hl (.inl ⟨_, _, _, _, _, _, rfl⟩)))
  | cyclicResBorrowMutReturn hl _ hβ₀ _ _ _ _ _ _ _ hw =>
      exact hP.slotWrite_m50B hw (hdl.softSlot_m130I hG hl rfl hβ₀)
  | resBorrowCyclic _ _ _ _ _ _ _ _ hvl hv'l hv''l hw =>
      subst hvl hv'l hv''l
      exact hP.selfWrite_m53A hw
        (.ite Value.mbBuried_activatedResLoan_m53A
          (.ite (Value.MBBuried_m53A.fakeMutLoan Value.mbBuried_cyclicResLoan_m53A)
            Value.mbBuried_cyclicResLoan_m53A))
        (.ite (Value.LoanOnlyBBI_m53A.activatedResLoan
            (.ite (Value.LoanOnlyBBI_m53A.fakeMutLoan Value.loanOnlyBBI_cyclicResLoan_m53A)
              Value.loanOnlyBBI_cyclicResLoan_m53A))
          (.ite (Value.LoanOnlyBBI_m53A.fakeMutLoan Value.loanOnlyBBI_cyclicResLoan_m53A)
            Value.loanOnlyBBI_cyclicResLoan_m53A))
  | resBorrowActivate _ hb hdead hdisj _ _ _ _ _ _ _ hvl hv'l hv''l hw₁ hw₂ =>
      /- Round m95D: the reserved borrow's path is a soft slot (its `α₀` dies), landed chain-free
         (`hsl`); the loan's write holds no mutable borrow. -/
      subst hvl hv'l hv''l
      have hP₁ := hP.selfWrite_m53A hw₁
        (.ite Value.mbBuried_activatedResLoan_m53A
          (.ite (Value.MBBuried_m53A.fakeMutLoan Value.mbBuried_mutLoan_m95D)
            Value.mbBuried_mutLoan_m95D))
        (.ite (Value.LoanOnlyBBI_m53A.activatedResLoan
            (.ite (Value.LoanOnlyBBI_m53A.fakeMutLoan Value.loanOnlyBBI_mutLoan_m95D)
              Value.loanOnlyBBI_mutLoan_m95D))
          (.ite (Value.LoanOnlyBBI_m53A.fakeMutLoan Value.loanOnlyBBI_mutLoan_m95D)
            Value.loanOnlyBBI_mutLoan_m95D))
      exact hP₁.slotWrite_m50B hw₂ (Env.slot_envWrite_tuD hw₁ hdisj
        (hsl.slot hb (.inr (.inr ⟨_, _, _, _, _, _, _, _, _, _, rfl,
          BC.LftDead.not_mem_tuD hdead hFG⟩))))
  | cyclicResBorrow _ hb hdisj _ _ _ hw₁ hw₂ =>
      /- Round m95D: the cyclic reserved borrow's path is a soft slot, landed chain-free
         (`hsl`); the loan's write is a mutable loan. -/
      exact (hP.selfWrite_m53A hw₁ Value.mbBuried_mutLoan_m95D
        Value.loanOnlyBBI_mutLoan_m95D).slotWrite_m50B hw₂ (Env.slot_envWrite_tuD hw₁ hdisj
          (hsl.slot hb (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩))))

end BorrowCheck.LLBCA

end
