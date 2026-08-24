import BorrowCheck.BC.Proofs.Transitivity.Scratch.GatedContraContract

/-!
  Scratch.LaneShrMutRow — ⭐⭐ **laneShr: the MUTABLE contravariant row.**

  ⛔ **PROTOTYPE LOCK.**  This module edits **nothing**.  It builds
  `con [block, gate] MutB` entirely off-tree, calling every main-tree lemma at
  its **current** signature.  ⇒ ⭐ if this typechecks, **channel 2 (callers of a
  shared lemma whose signature moves) is provably empty for this construction**,
  because the construction moves no signature.

  ## The cell

  `("con", "block,gate", "mutBorrowDeadRight", "MutB")` — the last unowned cell of
  the ORDER axis, and (per the gate) the sole blocker on 7-of-7.

  ## ⭐ What transfers from the shared row, and what does not

  | axis | shared (`Gen.contractShrBlkContra?`, landed) | mutable (here) |
  |---|---|---|
  | guard | `0 < g.declSize` | **same** |
  | block reader | `Gen.asShrBorrowF?` | ⭐ `Gen.asMutBorrowBlkFF?` (PREREQUISITE M, landed 11:08) |
  | gate rule | `SubtypeT.shrBorrowDeadRight` (4 premises) | ⚠ `SubtypeT.mutBorrowDeadRight` (**5** premises) |
  | `LftDead` | `LftDead.leDead` on the nose | **same** |
  | endpoint pin | one `injection`, 2 equations | ⚠ one `injection`, **3** equations |

  ## ⚠⚠ THE VARIANCE TRAP — CHECKED, AND IT IS *NOT* THE ONE FEARED

  `report-laneShr-contravariant.md` §21.1 found that `WfVariance.mutLoan` demands
  `p.reverse ≤ variance` where `WfVariance.shrBorrow` demands `p ≤ variance`.
  ⭐ **`WfVariance.mutBorrow` demands `p ≤ variance` — the SAME as `shrBorrow`**
  (`DeclWellFormed.lean:136` vs `:145`).  ⇒ the lifetime-variance flip does
  **not** recur here.

  ⛔ **But mutable carries two obligations shared does not**, and they are the
  real cost of this cell:
  1. `WfVariance.mutBorrow` adds `(shared = false → WfVariance D shared p.reverse T_d τ_p)`
     — the promise half at **reversed** polarity;
  2. `SubtypeT.mutBorrowDeadRight` adds **`Compat D τ_p τ_c`** — an *internal*
     promise/content compat with no analogue in `shrBorrowDeadRight`.

  ⭐ (2) is discharged by chaining the block's **two children** — which sit at
  *opposite* variances — through the gate's own `Compat`:
  `Compat τ_p' τ_p` ✕ `Compat τ_p τ_c` ✕ `Compat τ_c τ_c'`.
-/

namespace BorrowCheck.BC
namespace LaneShrMutRow

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- ⭐⭐ **THE MUTABLE CONTRAVARIANT `[block, gate]` ROW.** -/
noncomputable def contractMutBlkContra? {p : Variance} {a m b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b) :
    Option { r : PairContract D Δ Γ p a b g.measure h.measure
        g.nodes h.nodes // ∀ S : GenKinds, r.elem.Uses S } := by
  refine dite (0 < g.declSize) (fun hpos => ?_) (fun _ => none)
  refine Option.bind g.asMutBorrowBlkFF? (fun w => ?_)
  cases h with
  | base hh =>
      cases hh with
      | contravariant hht =>
          cases hht with
          | mutBorrowDeadRight hvm hd hf hpc hc =>
              have heq := w.2.2.2.2.2.2.2.1.down.symm.trans hvm
              injection heq with hα hτp hτc
              subst hα; subst hτp; subst hτc
              refine some ⟨⟨.base (.contravariant
                (.mutBorrowDeadRight w.2.2.2.2.2.2.1.down ?_ hf ?_ ?_)),
                ?_, ?_⟩, ?_⟩
              · exact LftDead.leDead hd w.2.2.2.2.2.2.2.2.1.down
              · -- ⭐⭐ **THE "NEW" OBLIGATION IS FREE.**  `Value.WellFormed` of a
                -- `mutBorrow` **is** `Compat τ_p τ_c ∧ …` (`BC/WellFormed.lean:25`),
                -- so the promise/content compat the mutable gate demands is the
                -- FIRST COMPONENT of `hwa`, which the row already receives.
                -- ⛔ No transport, no chaining, no extra premise on the caller.
                rw [w.2.2.2.2.2.2.1.down] at hwa
                simp only [Value.WellFormed] at hwa
                exact hwa.1
              · -- the outer `Compat`, mirroring the shared row exactly
                have hwm : m.WellFormed D Δ :=
                  (Subtype.wellFormed_iff hD g.denote.out_contra.toProp).mpr hwa
                have hcm : Compat D m a :=
                  Subtype.toCompat hD g.denote.out_contra.toProp hwm
                rw [w.2.2.2.2.2.2.2.1.down] at hcm
                exact w.2.2.2.2.2.2.1.down ▸ Compat.trans hc hcm
              · simp only [Gen.measure, Gen.npromoAt, Gen.declSize, Gen.mass,
                  Descends, SubtypeVT.npromo, SubtypeVT.size, SubtypeT.npromo,
                  SubtypeT.size]
                exact ⟨Nat.le_add_left _ _, Nat.le_add_left _ _,
                  Nat.le_add_left _ _, Or.inl (by omega)⟩
              · simp only [Gen.nodes, SubtypeVT.nodes_contravariant,
                  SubtypeT.nodes, SubtypeT.skel,
                  DerivSkel.nodes_ordinary .mutBorrowDeadRight rfl,
                  List.map_cons, List.map_nil, List.flatten_cons,
                  List.flatten_nil, List.append_nil]
                exact (List.Sublist.refl _).trans (List.sublist_append_right _ _)
              · intro S
                simp only [Gen.Uses]
          | _ => exact none
      | covariant _ => exact none
      | invariant _ _ => exact none
  | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => exact none
  | flip _ => exact none
  | both _ _ => exact none

/-! ## §2 — ⭐⭐ **IT FIRES.**

⭐ Per this lane's own §4.1 lesson: *a row that is built but not proved to fire is
the "green but incomplete" outcome, and must not be presented as closing a cell.*

⛔ Proved over an **abstract** block — read only through
`asMutBorrowBlkFF?.isSome`, so `subst`, `declSub`, `both` **and one `flip`** all
qualify.  Not one term is reduced. -/

theorem contractMutBlkContra?_isSome_gate {a m b : Value}
    {α : Option Lifetime} {τ_p τ_c : Value}
    (hvm : m = .mutBorrow α τ_p τ_c) (hd : LftDead Γ α)
    (hf : ForgettableT D Δ Γ false b) (hpc : Compat D τ_p τ_c)
    (hc : Compat D b (.mutBorrow α τ_p τ_c))
    (head : Gen D Δ Γ .contravariant a m) (hD : D.WellFormed)
    (hwa : a.WellFormed D Δ) (hpos : 0 < head.declSize)
    (hbf : head.asMutBorrowBlkFF?.isSome = true) :
    (contractMutBlkContra? hD hwa head
      (Gen.base (Γ := Γ) (p := .contravariant)
        (SubtypeVT.contravariant
          (SubtypeT.mutBorrowDeadRight (v₀ := b) hvm hd hf hpc hc)))).isSome
      = true := by
  simp only [contractMutBlkContra?]
  rw [dif_pos hpos]
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hbf
  obtain ⟨α', τp', τc', β, τ'p, τ'c, ha', ⟨hm⟩, hlc, gp, gc⟩ := v
  rw [hv]
  simp only [Option.bind_some]
  subst hvm
  injection hm with hαe hτpe hτce
  subst hαe; subst hτpe; subst hτce
  rfl

/-! ## §3 — the decline facts the landing's call sites will need -/

/-- Mirrors `Gen.contractShrBlkContra?_eq_none_of_noShrBorrow`: this row binds the
    **left** element's reader, so that is the side its decline fact names. -/
theorem contractMutBlkContra?_eq_none_of_noMutBorrow {p : Variance} {a m b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hs : g.asMutBorrowBlkFF? = none) :
    contractMutBlkContra? hD hwa g h = none := by
  simp only [contractMutBlkContra?]
  split
  · rw [hs]; rfl
  · rfl

/-- ⭐ …and it declines with a `base` on the left, for the same reason the shared
    row does: `Gen.declSize (base _) = 0` falsifies the guard.  ⇒ every existing
    decline site with a `base` left element survives the landing **verbatim**. -/
theorem contractMutBlkContra?_eq_none_of_base {p : Variance} {a m b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (h₀ : SubtypeVT D Δ Γ p a m) (h : Gen D Δ Γ p m b) :
    contractMutBlkContra? hD hwa (Gen.base h₀) h = none := by
  simp only [contractMutBlkContra?]
  rw [dif_neg (by simp [Gen.declSize])]

/-- ⛔ **Disjoint from `hse`**, exactly as the shared row is: `Gen.IsElim` is the
    LOAN-dead-LEFT family, this row's right element is a BORROW-dead-RIGHT gate. -/
theorem contractMutBlkContra?_none_of_isElim {p : Variance} {a m b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b) (he : Gen.IsElim h) :
    contractMutBlkContra? hD hwa g h = none := by
  simp only [contractMutBlkContra?]
  split
  · rename_i hpos
    cases hb : g.asMutBorrowBlkFF? with
    | none => simp [hb]
    | some w =>
        simp only [hb, Option.bind_some]
        cases h with
        | base hh =>
            cases hh with
            | contravariant hht =>
                cases hht with
                | mutBorrowDeadRight hvm hd hf hpc hc =>
                    exact absurd he (by rintro (h' | h') <;> exact Bool.noConfusion h')
                | _ => rfl
            | covariant _ => rfl
            | invariant _ _ => rfl
        | subst _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
        | declSub _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
        | flip _ => rfl
        | both _ _ => rfl
  · rfl

/-! ## §4 — ⭐⭐ **THE INHABITED WITNESS.**

⛔ My own §4.2 standard: *"the honest completeness claim is not «the row fires on
some pair» but «the row fires on THE pair»."*  §2's `_isSome_gate` is stated over
abstract hypotheses; ⭐ **this section shows those hypotheses are inhabited**, so
RULE 59 cannot be evaded.

⚠ Modelled on `GatedShrBlockDecline.blockW`/`gateW`, with the mutable
differences: `WfVariance.mutBorrow` carries the **promise half at reversed
polarity**, and `ForgettableT` for a mutable borrow is **not** outright — it needs
`ForgettableT.mutBorrowEndable` with a `SubtypeT τ_c τ_p`.  ⭐ With
`τ_p = τ_c = .lit .i32` that is `SubtypeT.refl`. -/

/-- One lifetime, no type variables.  ⚠ Not required to be in `D`.
    ⭐ Lifetime variance is **contravariant**, exactly as `Tw`'s — because
    `WfVariance.mutBorrow` wants `p ≤ variance`, **not** `mutLoan`'s
    `p.reverse ≤ variance`. -/
def Tm : TypeDecl where
  lifetimes := [⟨⟨"w"⟩, .contravariant⟩]
  typeVars := []
  constructors := []
  move := none
  forget := none
  «end» := []
  lifetimeConstraints := ∅

/-- The block's declared type: a **mutable borrow** at the bound lifetime. -/
def σm : Value := .mutBorrow (some ⟨"w"⟩) (.lit .i32) (.lit .i32)

/-- …and its instantiation. -/
def am : Value := .mutBorrow none (.lit .i32) (.lit .i32)

theorem substDecl_σm : σm.substDecl Tm [] [] = am := by
  simp [σm, am, Value.substDecl, TypeDecl.lftArg, Tm]

/-- ⭐ **THE MUTABLE-BORROW BLOCK**, at `contravariant`, over an arbitrary
    well-formed `D`. -/
noncomputable def blockM (hD : D.WellFormed) :
    Gen D Δ Γ .contravariant (σm.substDecl Tm [] []) (σm.substDecl Tm [] []) :=
  Gen.subst (D := D) (Δ := Δ) (Γ := Γ) (p := .contravariant) Tm σm [] [] [] []
    (WfVariance.mutBorrow (i := 0) (by simp [Tm]) rfl rfl rfl
      (fun _ => WfVariance.lit rfl) (WfVariance.lit rfl))
    (by simp [σm, Value.WellFormed, Compat.refl]) (by simp [σm, Value.ArityOk])
    (by intro l hl
        have hl0 : l = 0 := by
          simp only [Tm, List.length_cons, List.length_nil] at hl; omega
        subst hl0
        exact LftLe.refl rfl)
    (by intro j hj; simp [Tm] at hj)
    ⟨hD, rfl, rfl, by simp, by simp, rfl⟩
    (by intro i hi; simp [Tm] at hi)

/-- ⭐ **THE CONTRAVARIANT `Subtype-MutableBorrow-Dead-Right` GATE** behind it. -/
noncomputable def gateM :
    Gen D Δ Γ .contravariant (σm.substDecl Tm [] []) (σm.substDecl Tm [] []) :=
  Gen.base (.contravariant
    (SubtypeT.mutBorrowDeadRight (v₀ := σm.substDecl Tm [] [])
      (v₁ := σm.substDecl Tm [] []) (α := none)
      (τ_p := .lit .i32) (τ_c := .lit .i32)
      substDecl_σm LftDead.empty
      (ForgettableT.mutBorrowEndable substDecl_σm (SubtypeT.refl rfl))
      (Compat.refl rfl)
      (by rw [substDecl_σm]; exact Compat.refl' am)))

theorem am_wellFormed : (σm.substDecl Tm [] []).WellFormed D Δ := by
  rw [substDecl_σm]; simp [am, Value.WellFormed, Compat.refl]

theorem blockM_declSize_pos (hD : D.WellFormed) :
    0 < (blockM (D := D) (Δ := Δ) (Γ := Γ) hD).declSize := by
  simp [blockM, Gen.declSize, σm]

theorem blockM_asMutBorrowBlkFF (hD : D.WellFormed) :
    (blockM (D := D) (Δ := Δ) (Γ := Γ) hD).asMutBorrowBlkFF?.isSome = true := rfl

/-- ⭐⭐⭐ **THE CELL IS INHABITED AND THE ROW FIRES ON IT.**
    `("con","block,gate","mutBorrowDeadRight","MutB")`. -/
theorem contractMutBlkContra?_isSome_W (hD : D.WellFormed) :
    (contractMutBlkContra? (Δ := Δ) (Γ := Γ) hD am_wellFormed
      (blockM hD) gateM).isSome = true :=
  contractMutBlkContra?_isSome_gate substDecl_σm LftDead.empty
    (ForgettableT.mutBorrowEndable substDecl_σm (SubtypeT.refl rfl))
    (Compat.refl rfl)
    (by rw [substDecl_σm]; exact Compat.refl' am)
    (blockM hD) hD am_wellFormed
    (blockM_declSize_pos hD) (blockM_asMutBorrowBlkFF hD)

/-! ## §5 — ⛔ **THE ONE CHANNEL-1 CASUALTY, AND ITS REPAIR, SHIPPED WITH THE ROW**

⚠ `ScanDecline.pairContractBlk?_eq_none_of_mid` is keyed on
`hm : ∀ α τ, m ≠ .shrBorrow α τ` — *"the shared endpoint is not a shared
borrow"*.  ⛔ **That does not block this row**: the mutable reader's payload pins
`m = .mutBorrow β τ'_p τ'_c`, which **satisfies** `hm`.  ⇒ the lemma becomes
FALSE at the landing unless its hypothesis is widened.

⭐ The repair is the exact mirror of the shared row's, and it is proved here so
it lands in the same pass as the row — ⛔ **the casualty must never exist in a
committed state.** -/

theorem contractMutBlkContra?_eq_none_of_mid {p : Variance} {a m b : Value}
    (hD : D.WellFormed) (hwa : a.WellFormed D Δ)
    (g : Gen D Δ Γ p a m) (h : Gen D Δ Γ p m b)
    (hm : ∀ (α : Option Lifetime) (τ_p τ_c : Value),
      m ≠ .mutBorrow α τ_p τ_c) :
    contractMutBlkContra? hD hwa g h = none := by
  have hb : g.asMutBorrowBlkFF? = none := by
    cases hq : g.asMutBorrowBlkFF? with
    | none => rfl
    | some w => exact absurd w.2.2.2.2.2.2.2.1.down (hm _ _ _)
  exact contractMutBlkContra?_eq_none_of_noMutBorrow hD hwa g h hb

end LaneShrMutRow
end BorrowCheck.BC

section Audit
#print axioms BorrowCheck.BC.LaneShrMutRow.contractMutBlkContra?
#print axioms BorrowCheck.BC.LaneShrMutRow.contractMutBlkContra?_isSome_gate
#print axioms BorrowCheck.BC.LaneShrMutRow.contractMutBlkContra?_eq_none_of_noMutBorrow
#print axioms BorrowCheck.BC.LaneShrMutRow.contractMutBlkContra?_eq_none_of_base
#print axioms BorrowCheck.BC.LaneShrMutRow.contractMutBlkContra?_none_of_isElim
#print axioms BorrowCheck.BC.LaneShrMutRow.Tm
#print axioms BorrowCheck.BC.LaneShrMutRow.σm
#print axioms BorrowCheck.BC.LaneShrMutRow.am
#print axioms BorrowCheck.BC.LaneShrMutRow.substDecl_σm
#print axioms BorrowCheck.BC.LaneShrMutRow.blockM
#print axioms BorrowCheck.BC.LaneShrMutRow.gateM
#print axioms BorrowCheck.BC.LaneShrMutRow.am_wellFormed
#print axioms BorrowCheck.BC.LaneShrMutRow.blockM_declSize_pos
#print axioms BorrowCheck.BC.LaneShrMutRow.blockM_asMutBorrowBlkFF
#print axioms BorrowCheck.BC.LaneShrMutRow.contractMutBlkContra?_isSome_W
#print axioms BorrowCheck.BC.LaneShrMutRow.contractMutBlkContra?_eq_none_of_mid
end Audit
