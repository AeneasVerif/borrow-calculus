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

/- Round m262B (step 5 of `reports/bc3-wB-m258.md`): the P3-X transports across the give-backs —
   `Env.TrackedUncrossableX.slotWrite_m50B` (the slot write, the only reader of the row
   `Env.P3DTransportOpen.p3xSlotCross_m50B`), `Env.TrackedUncrossableX.selfWrite_m53A` and
   `Env.TrackedUncrossableX.giveBack_m50B` — are DELETED with the row: the caller carries are P3-N
   (`Env.TrackedUnexposed.giveBack`, `Call/Frame/TrackedNotExposed.lean`), and P3-X is read off
   P3-N where the kill carry needs it. The value-level lemmas above stay (read by the P3-N kit). -/

end BorrowCheck.LLBCA

end
