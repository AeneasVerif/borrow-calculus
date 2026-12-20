module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterFormsCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterE2Steps
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksLower
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.MovingKitM9
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Refinement.PreparationFrame
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.TcK
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.LandingSource
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.InsertBotBack
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Finish

@[expose] public section

/-! # The outer forms across the steps touching a caller frame (proof layer)

Proves `Call.Env.OuterFormsCarry.touch_TODO` (declared for `Env.KillCarry`). It dispatches one
case per constructor of `Env.OuterTouchStep` (`OuterFormsCarry.lean`). Rounds 14 and 16,
`reports/bc3-w1-r14.md` and `reports/bc3-w1-r16.md`.

Namespace `BorrowCheck.LLBCA` (value- and write-level facts):
* *The BC views of the moving writes*: the BC-view lemmas of the give-back and
  reserved-activation writes (`Value.giveBack_mutLoan_le`, `Value.resActivate_loan`, ...);
* *Below a cyclic conversion* and *Below a reserved cyclic conversion*:
  `Value.cyclicConvert_back`, `Value.resCyc_core_oft`;
* *A write keeping the subjects*: `Env.OuterFormsF.write_ofc_core` and `write_ofc`;
* *Landing writes*: `Env.OuterFormsF.land_ofc`, with the back-maps `back_refl_oft` and
  `back_noMB_oft`;
* *Up to the sets of the cyclic values*: `Env.OuterFormsF.of_cyclicSetsEq_oft`.

Namespace `BorrowCheck.LLBCA.Call` (the carries, one per step shape):
* MB-Keep (`Env.OuterFormsCarry.mbKeep_oft`, with `Env.killStep_or_container`), `pin`,
  `hiddenWrap`, `outerWrap`, `shrBorrowKill`, `dropDeadHidden`, `substCompat`, `expandFn`,
  `endLifetimes`, the two preparations, and the in-place lowerings (`swap_oft`);
* the give-backs up to their landing obligation (`Env.OuterFormsCarry.land_oft`). Each
  give-back is tied to its rule by `Env.GiveBackLast_oft`;
* the residue `Env.OuterTouchOpen`, closed only through `Env.OuterFormsCarry.touchOpen_TODO`
  (the file's only open proof). It holds MB-Keep at a hidden protected `α₀` only
  (`mbKeepProt`; the unprotected case is closed by TC-K; round 41: the row `walkCrossH`, the
  crossing fact of a walk step, is deleted, unused); its row `outerWrapAtUnc` (the post-phase
  walk's depth wrap under P3) is
  discharged there by `Env.OuterFormsCarry.outerWrapAt_oft` (round 34). (The source fact of a
  give-back's landed value, `endStep`'s `hland`, is
  supplied by the producer: `Call.Env.LandingSource_oft.of_phase`, with
  `Call.Env.GiveBackOpen_oft.evidence_ce` for the give-backs E2 at the step's source does not
  cover; round 34.)
* the dispatcher `Env.OuterFormsCarry.touch_TODO`. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-! ### The BC views of the moving writes -/

section Views

variable {K : BC.LftCtx}

theorem Value.giveBack_mutLoan_le {vis_l : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime}
    {α'_l : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {v_f : Value}
    (hto : v_f.toBC = latestFuture τ_f τs) (hsplit : α'_l = some α_l ∨ α'_l = none)
    (Α : BC.LftSet) :
    BC.Subtype D Δ.toBC K Α (if vis_l then Value.fakeMutLoan α'_l v_f else v_f).toBC
      (Value.mutLoan vis_l ℓ α₀ α_l τ_f τs).toBC := by
  cases vis_l with
  | false => exact .reflOld (by simp only [Bool.false_eq_true, ↓reduceIte, Value.toBC, hto])
  | true =>
      simp only [↓reduceIte, Value.toBC, hto]
      rcases hsplit with rfl | rfl
      · exact .mutLoan (α := some α_l) (β := some α_l) rfl rfl (.reflOld rfl) (.reflOld rfl)
      · exact .mutLoan (α := none) (β := some α_l) rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)

theorem Value.giveBack_virtualMutLoan_le {α₀ α : Lifetime} {α' : Option Lifetime}
    {v v_f : Value} {τ_f : BC.Ty} {τs : List BC.Ty}
    (hto : v_f.toBC = latestFuture τ_f τs) (hsplit : α' = some α ∨ α' = none) (Α : BC.LftSet) :
    BC.Subtype D Δ.toBC K Α (Value.fakeMutLoan α' v_f).toBC
      (Value.virtualMutLoan α₀ α v τ_f τs).toBC := by
  simp only [Value.toBC, hto]
  rcases hsplit with rfl | rfl
  · exact .mutLoan (α := some α) (β := some α) rfl rfl (.reflOld rfl) (.reflOld rfl)
  · exact .mutLoan (α := none) (β := some α) rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)

theorem Value.cyclicMutLoan_le_mutLoan {vis_l : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α₀ α_l : Lifetime} {α'_l : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (hsplit : α'_l = some α_l ∨ α'_l = none) (Α : BC.LftSet) :
    BC.Subtype D Δ.toBC K Α (Value.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs).toBC
      (Value.mutLoan vis_l ℓ α₀ α_l τ_f τs).toBC := by
  cases vis_l with
  | false => exact .reflOld (by simp only [Value.toBC])
  | true =>
      simp only [Value.toBC]
      rcases hsplit with rfl | rfl
      · exact .mutLoan (α := some α_l) (β := some α_l) rfl rfl (.reflOld rfl) (.reflOld rfl)
      · exact .mutLoan (α := none) (β := some α_l) rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)

/-- The loan side of ReorgEnd-ReservedBorrow-Activate: same BC view, no mutable borrow. -/
theorem Value.resActivate_loan {res_l vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α_l β_l : Option Lifetime} {τ_p_l τ_f_l : BC.Ty} {τ_s_l : List BC.Ty} {v_c : Value} :
    (if res_l then
        Value.activatedResLoan α_l τ_p_l v_c.toBC β_l (latestFuture τ_f_l τ_s_l)
          (if vis && β_l.isNone then
            .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
          else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
      else (if vis && β_l.isNone then
            .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
          else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)).toBC =
      (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).toBC ∧
    (if res_l then
        Value.activatedResLoan α_l τ_p_l v_c.toBC β_l (latestFuture τ_f_l τ_s_l)
          (if vis && β_l.isNone then
            .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
          else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
      else (if vis && β_l.isNone then
            .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
          else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)).NoMutBorrow := by
  have hnoML : ∀ v : Value, v = (if vis && β_l.isNone then
      .fakeMutLoan none (.mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l)
      else .mutLoan (vis && β_l.isSome) ℓ β₀ (β_l.getD β₀) τ_f_l τ_s_l) → v.NoMutBorrow := by
    intro v hv
    subst hv
    split
    · exact Value.NoMutBorrow.mutLoan.fakeMutLoan
    · exact Value.NoMutBorrow.mutLoan
  refine ⟨?_, ?_⟩
  · cases res_l with
    | false => cases vis with
      | false => simp [Value.toBC]
      | true => cases β_l with
        | none => simp [Value.toBC]
        | some _ => simp [Value.toBC]
    | true => cases vis with
      | false => simp [Value.toBC]
      | true => cases β_l with
        | none => simp [Value.toBC]
        | some _ => simp [Value.toBC]
  · cases res_l
    · exact hnoML _ (by simp)
    · exact (hnoML _ rfl).activatedResLoan

/-- The inner write of ReorgEnd-ReservedBorrow-Cyclic: same BC view. -/
theorem Value.resCyclic_borrow {res_b : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α₀ α_b β₀ : Lifetime} {β_b : Option Lifetime} {τ_p_b τ_f_b_0 τ_f_b : BC.Ty}
    {τ_s_b : List BC.Ty} :
    (if res_b then
        Value.activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b)
      else .cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b).toBC =
      (Value.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b).toBC := by
  cases res_b with
  | false => simp [Value.toBC]
  | true => simp [Value.toBC]

/-- The loan side of ReorgEnd-ReservedBorrow-Cyclic: its BC view lowers with the content's. -/
theorem Value.resCyclic_loan_le {res_l vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {α₀ β₀ : Lifetime} {α_l β_l : Option Lifetime} {τ_p_l τ_f_l : BC.Ty}
    {τ_s_l : List BC.Ty} {v_c v'_c : Value}
    (hle : ∀ Α, BC.Subtype D Δ.toBC K Α v'_c.toBC v_c.toBC) (Α : BC.LftSet) :
    BC.Subtype D Δ.toBC K Α (if res_l then
        Value.activatedResLoan α_l τ_p_l v'_c.toBC β_l (latestFuture τ_f_l τ_s_l)
          (if vis && β_l.isNone then
            .fakeMutLoan none (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l
              τ_s_l v'_c)
          else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)
      else (if vis && β_l.isNone then
            .fakeMutLoan none (.cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l
              τ_s_l v'_c)
          else .cyclicResLoan (vis && β_l.isSome) ℓ Α_c β₀ (β_l.getD β₀) τ_f_l τ_s_l v'_c)).toBC
      (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).toBC := by
  cases res_l with
  | true =>
      simp only [↓reduceIte, Value.toBC]
      exact .resLoan rfl rfl (.reflOld rfl) (.reflOld rfl) (.reflOld rfl) (hle _) (.reflOld rfl)
  | false =>
      refine .reflOld ?_
      cases vis with
      | false => simp [Value.toBC]
      | true => cases β_l with
        | none => simp [Value.toBC]
        | some _ => simp [Value.toBC]

theorem Value.cyclicResLoan_mutLoan {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β₀ β : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value} :
    (Value.mutLoan vis ℓ β₀ β τ_f τs).toBC = (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c).toBC :=
  by cases vis with
    | false => simp [Value.toBC]
    | true => simp [Value.toBC]

/-- ReorgEnd-CyclicReservedBorrow-MutReturn: the returned content behind a fake loan at a
    lifetime below the cyclic loan's. -/
theorem Value.mutReturn_le {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β_l : Lifetime}
    {β' : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {v_c v_f : Value}
    (hto : v_f.toBC = latestFuture τ_f τs) (hβ : BC.LftLe K β' (some β_l)) (Α : BC.LftSet) :
    BC.Subtype D Δ.toBC K Α (if vis then Value.fakeMutLoan β' v_f else v_f).toBC
      (Value.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f τs v_c).toBC := by
  cases vis with
  | false => exact .reflOld (by simp [Value.toBC, hto])
  | true =>
      simp only [↓reduceIte, Value.toBC, hto]
      exact .mutLoan rfl rfl hβ (.reflOld rfl)

end Views

/-! ### Below a cyclic conversion (moved from `CyclicConvert.lean`) -/

/-- A write below a folded ADT value keeps its header and hidden lifetimes. -/
private theorem Write.adt_shape' {T : String} {n : Nat} {cons : Bool} {h : Option AdtHeader}
    {τs : List BC.Ty} {υs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {e : PathElem} {P : PathElems} {nv out : Value}
    (hw : Write (.adt T n cons h τs υs ηs ζ φ) (e :: P) nv out) :
    ∃ υs', out = .adt T n cons h τs υs' ηs ζ φ := by
  cases hw with
  | fieldAdt hv _ _ hout _ =>
      cases hv
      exact ⟨_, hout⟩
  | base hp _ => cases hp
  | var | derefBox | derefMutBorrow | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
  | fakeMutLoan | bot | deadMutBorrow | deadShrBorrow | shrLoan | activatedResBorrow | resLoan | activatedResLoan
  | cyclicResLoan | fieldTuple | fieldVariants | ifThenElse => simp_all

/-- A folded ADT value read at a strict prefix of a write path is read, with the same header and
    hidden lifetimes, in the written value. -/
theorem Write.adt_at_prefix {root root' nv : Value} {A B : PathElems} {e : PathElem}
    {T : String} {n : Nat} {cons : Bool} {h : Option AdtHeader} {τs : List BC.Ty}
    {υs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hw : Write root (A ++ e :: B) nv root') (hA : Read root A (.adt T n cons h τs υs ηs ζ φ)) :
    ∃ υs', Read root' A (.adt T n cons h τs υs' ηs ζ φ) := by
  obtain ⟨v₁, v₁', hr₁, hw₁, hw₀⟩ := Write.split hw
  obtain rfl := Read.det hr₁ hA
  obtain ⟨υs', rfl⟩ := Write.adt_shape' hw₁
  exact ⟨υs', hw₀.readback⟩

/-- A folded ADT value of the content of a cyclic conversion is one of the converted content. -/
theorem Write.adt_leafWrite {v v' lo ln : Value} {L R : PathElems} (hrl : Read v L lo)
    (hwl : Write v L ln v') (hlo : ∀ e, lo.childAt e = none)
    (hloadt : ∀ T n cons h τs υs ηs ζ φ, lo ≠ .adt T n cons h τs υs ηs ζ φ)
    {T : String} {n : Nat} {cons : Bool} {h : Option AdtHeader} {τs : List BC.Ty}
    {υs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hR : Read v R (.adt T n cons h τs υs ηs ζ φ)) :
    ∃ υs', Read v' R (.adt T n cons h τs υs' ηs ζ φ) := by
  by_cases hLR : L <+: R
  · obtain ⟨U, rfl⟩ := hLR
    obtain ⟨m, hm, hmU⟩ := Read.split hR
    obtain rfl := Read.det hm hrl
    cases U with
    | nil => exact absurd (Read.det hmU (.base rfl rfl)).symm (hloadt _ _ _ _ _ _ _ _ _)
    | cons u U =>
        obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hmU
        rw [hlo u] at hc
        cases hc
  by_cases hRL : R <+: L
  · obtain ⟨U, rfl⟩ := hRL
    cases U with
    | nil =>
        simp at hLR
    | cons u U => exact Write.adt_at_prefix hwl hR
  · exact ⟨υs, (Write.read_disjoint_value hwl ⟨hLR, hRL⟩).mpr hR⟩

/-- **A mutable borrow below a cyclic conversion is one of the source** (value level): `root`
    reads the borrow `o` (content `v_c`, at `.deref`) at `Q`, and `root'` is `root` with the
    cyclic borrow of content `v'_c` written there, `v'_c` being `v_c` with the childless loan `lo`
    at `L` replaced by the childless `ln`, below it in BC. -/
theorem Value.cyclicConvert_back {G : BC.LftCtx} {root root' o v_c v'_c lo ln : Value}
    {Q L : PathElems} {ℓc : LoanId} {Αc : BC.LftSet} {β : Option Lifetime}
    {τ₀ τ₁ τ₂ τ₃ : BC.Ty}
    (hrd : Read root Q o) (hwr : Write root Q (.cyclicMutBorrow ℓc Αc β τ₀ τ₁ τ₂ τ₃ v'_c) root')
    (ho : o.childAt .deref = some v_c)
    (hoadt : ∀ T n cons h τs υs ηs ζ φ, o ≠ .adt T n cons h τs υs ηs ζ φ)
    (hrl : Read v_c L lo) (hwl : Write v_c L ln v'_c) (hlo : ∀ e, lo.childAt e = none)
    (hln : ∀ e, ln.childAt e = none)
    (hloadt : ∀ T n cons h τs υs ηs ζ φ, lo ≠ .adt T n cons h τs υs ηs ζ φ)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC G Α ln.toBC lo.toBC) (hvw : root.VariantsWf D Δ.toBC)
    {S : PathElems} {ℓ : LoanId} {a₀ : Lifetime} {a : Option Lifetime} {p₀ p : BC.Ty}
    {w : Value} (hx : Read root' (Q ++ S) (.mutBorrow ℓ a₀ a p₀ p w)) :
    ∃ S₁ w₀, S = .cycle :: S₁ ∧ Read root (Q ++ .deref :: S₁) (.mutBorrow ℓ a₀ a p₀ p w₀) ∧
      (∀ Α, BC.Subtype D Δ.toBC G Α w.toBC w₀.toBC) ∧
      (∀ x, root.InsideFoldedHidingAlong (Q ++ .deref :: S₁) x →
        root'.InsideFoldedHidingAlong (Q ++ .cycle :: S₁) x) ∧
      (∀ x, ¬ root'.InsideFoldedNotHidingAlong (Q ++ .cycle :: S₁) x) := by
  have hQ' : Read root' Q (.cyclicMutBorrow ℓc Αc β τ₀ τ₁ τ₂ τ₃ v'_c) := hwr.readback
  obtain ⟨m, hm, hmS⟩ := Read.split hx
  obtain rfl := Read.det hm hQ'
  obtain ⟨e, S₁, rfl⟩ : ∃ e S₁, S = e :: S₁ := by
    cases S with
    | nil => cases Read.det hmS (.base rfl rfl)
    | cons e S₁ => exact ⟨e, S₁, rfl⟩
  obtain ⟨c, hc, hcS⟩ := Read.cons_iff.mp hmS
  obtain rfl : e = .cycle := by
    cases e with
    | cycle => rfl
    | _ => simp [Value.childAt] at hc
  simp only [Value.childAt, Option.some.injEq] at hc
  subst hc
  have hvc : Read root (Q ++ [.deref]) v_c := hrd.append (Read.cons_iff.mpr ⟨v_c, ho, .base rfl rfl⟩)
  /- the borrow in the source content, at most lowered -/
  obtain ⟨w₀, hw₀, hle⟩ : ∃ w₀, Read v_c S₁ (.mutBorrow ℓ a₀ a p₀ p w₀) ∧
      ∀ Α, BC.Subtype D Δ.toBC G Α w.toBC w₀.toBC := by
    rcases Write.read_cases hwl hcS with ⟨-, hs⟩ | ⟨T, rfl, hT⟩ | ⟨T, hLT, hTne, old, hold, hwo⟩
    · exact ⟨w, hs, fun _ => BC.Subtype.refl' _⟩
    · cases T with
      | nil =>
          have h' := hln .deref
          rw [← Read.det hT (.base rfl rfl)] at h'
          simp [Value.childAt] at h'
      | cons t T =>
          obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hT
          rw [hln t] at hd
          cases hd
    · cases T with
      | nil => exact absurd rfl hTne
      | cons t T =>
          obtain ⟨w₀, rfl, hwT, rfl⟩ := Write.cons_inv_mutBorrow hwo
          subst hLT
          obtain ⟨m', hm', hm'T⟩ := Read.split hrl
          obtain rfl := Read.det hm' hold
          obtain ⟨d, hd, hdT⟩ := Read.cons_iff.mp hm'T
          simp only [Value.childAt, Option.some.injEq] at hd
          subst hd
          exact ⟨w₀, hold, hwT.subtype_back_le hdT hsub
            ((((hvw.read hrd).child ho).read hold).child (e := .deref) rfl)⟩
  refine ⟨S₁, w₀, rfl, ?_, hle, ?_, ?_⟩
  · simpa using hvc.append hw₀
  · rintro x ⟨A, e', R, T, n, αs, τs, υs, ηs, ζ, φ, hP, hA, hη⟩
    rcases List.append_eq_append_iff.mp hP with ⟨a', hA', hrest⟩ | ⟨c', hQc, hrest⟩
    · subst hA'
      cases a' with
      | nil =>
          simp only [List.append_nil] at hA
          exact absurd (Read.det hrd hA) (hoadt _ _ _ _ _ _ _ _ _)
      | cons t a'' =>
          simp only [List.cons_append, List.cons.injEq] at hrest
          obtain ⟨rfl, rfl⟩ := hrest
          obtain ⟨m', hm', hm'a⟩ := Read.split (π₀ := Q ++ [.deref]) (by simpa using hA)
          obtain rfl := Read.det hm' hvc
          obtain ⟨υs', h'⟩ := Write.adt_leafWrite hrl hwl hlo hloadt hm'a
          exact ⟨Q ++ .cycle :: a'', e', R, T, n, αs, τs, υs', ηs, ζ, φ, by simp,
            by simpa using hQ'.append (Read.cons_iff.mpr ⟨v'_c, rfl, h'⟩), hη⟩
    · cases c' with
      | nil =>
          simp only [List.append_nil] at hQc
          subst hQc
          exact absurd (Read.det hrd hA) (hoadt _ _ _ _ _ _ _ _ _)
      | cons t c'' =>
          simp only [List.cons_append, List.cons.injEq] at hrest
          obtain ⟨rfl, rfl⟩ := hrest
          subst hQc
          obtain ⟨υs', h'⟩ := Write.adt_at_prefix hwr hA
          exact ⟨A, e', c'' ++ .cycle :: S₁, T, n, αs, τs, υs', ηs, ζ, φ, by simp, h', hη⟩
  · rintro x ⟨A, k, R, T, n, αs, τs, υs, ηs, ζ, φ, υ, hP, hvis, hA, -, hυ, hυR⟩
    rcases List.append_eq_append_iff.mp hP with ⟨a', hA', hrest⟩ | ⟨c', hQc, hrest⟩
    · subst hA'
      cases a' with
      | nil =>
          simp only [List.append_nil] at hA
          cases Read.det hQ' hA
      | cons t a'' =>
          simp only [List.cons_append, List.cons.injEq] at hrest
          obtain ⟨rfl, -⟩ := hrest
          have h' := ((Read.visibleAlongUpToFolded_append hQ' _).mp hvis).2
          simp [Value.visibleAlongUpToFolded_cons, Value.upToFoldedChildAt] at h'
    · cases c' with
      | nil =>
          simp only [List.append_nil] at hQc
          subst hQc
          cases Read.det hQ' hA
      | cons t c'' =>
          simp only [List.cons_append, List.cons.injEq] at hrest
          obtain ⟨rfl, rfl⟩ := hrest
          subst hQc
          have hυc : Read υ c'' (.cyclicMutBorrow ℓc Αc β τ₀ τ₁ τ₂ τ₃ v'_c) := by
            obtain ⟨m', hm', hm'c⟩ := Read.split (π₀ := A) hQ'
            obtain rfl := Read.det hm' hA
            obtain ⟨d, hd, hdc⟩ := Read.cons_iff.mp hm'c
            simp only [Value.childAt] at hd
            rw [hυ] at hd
            cases hd
            exact hdc
          have h' := ((Read.visibleAlong_append hυc _).mp hυR).2
          simp [Value.visibleAlong_cons, Value.visibleChildAt] at h'


/-! ### Below a reserved cyclic conversion -/

/-- A mutable borrow read below a node with a single child, which is no mutable borrow, is read
    below the child. -/
private theorem Read.peel_oft {v c : Value} {e : PathElem}
    (hc : ∀ e' d, v.childAt e' = some d → e' = e ∧ d = c)
    (hnot : ∀ ℓ α₀ α τ_p_0 τ_p w, v ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) {T : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : Read v T (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    ∃ T', T = e :: T' ∧ Read c T' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
  cases T with
  | nil => exact absurd (Read.det hr (.base rfl rfl)).symm (hnot ℓ α₀ α τ_p_0 τ_p w)
  | cons e' T' =>
      obtain ⟨d, hd, hdT⟩ := Read.cons_iff.mp hr
      obtain ⟨rfl, rfl⟩ := hc e' d hd
      exact ⟨T', rfl, hdT⟩

/-- A mutable borrow of the content of a reserved cyclic conversion is one of the source content,
    with a content at most lowered: the content `v'_c` is `v_c` with the childless `lo` at `Pb`
    replaced by `ln`, which has no mutable borrow and is below `lo` in BC. -/
private theorem Value.resCyc_core_oft {K : LftCtx} {v_c v'_c lo ln : Value} {Pb : PathElems}
    (hrl : Read v_c Pb lo) (hwl : Write v_c Pb ln v'_c) (hno : ln.NoMutBorrow)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC K Α ln.toBC lo.toBC) (hvw : v_c.VariantsWf D Δ.toBC)
    {T' : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hT : Read v'_c T' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) :
    ∃ w₀, Read v_c T' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w₀) ∧
      ∀ Α, BC.Subtype D Δ.toBC K Α w.toBC w₀.toBC := by
  rcases Write.read_cases hwl hT with ⟨-, hs⟩ | ⟨S, rfl, hS⟩ | ⟨S, hPb, hne, old, hold, hwo⟩
  · exact ⟨w, hs, fun _ => BC.Subtype.refl' _⟩
  · exact absurd hS (hno S ℓ α₀ none τ_p_0 τ_p w)
  · cases S with
    | nil => exact absurd rfl hne
    | cons t S'' =>
        obtain ⟨w₀, rfl, hwT, rfl⟩ := Write.cons_inv_mutBorrow hwo
        subst hPb
        obtain ⟨m', hm', hm'T⟩ := Read.split hrl
        obtain rfl := Read.det hm' hold
        obtain ⟨d, hd, hdT⟩ := Read.cons_iff.mp hm'T
        simp only [Value.childAt, Option.some.injEq] at hd
        subst hd
        exact ⟨w₀, hold, hwT.subtype_back_le hdT hsub ((hvw.read hold).child (e := .deref) rfl)⟩

/-! ### A write keeping the subjects -/

private theorem path_not_strict_extends_oft {q π : Path} {S : PathElems}
    (hπ : π = q ++ S) (hne : S ≠ []) : ∀ (e : PathElem) (S' : PathElems), q ≠ π ++ (e :: S') := by
  intro e S' he
  have h1 : q.projs = π.projs ++ e :: S' := congrArg Path.projs he
  have h2 : π.projs = q.projs ++ S := congrArg Path.projs hπ
  have h3 := congrArg List.length h1
  rw [h2, List.length_append, List.length_append, List.length_cons] at h3
  have : S.length ≠ 0 := by simpa using hne
  omega

private theorem path_append_cons_oft (q : Path) (e : PathElem) (S : PathElems) :
    q ++ (e :: S) = q ++ [e] ++ S := by
  obtain ⟨p, P⟩ := q
  show (⟨p, P ++ e :: S⟩ : Path) = ⟨p, (P ++ [e]) ++ S⟩
  simp

/-- The folded clause of `Env.OuterFormsF.write_ofc` from a correspondence of the folded values
    (same hidden lists). -/
theorem Env.along_of_corr_oft {v nv : Value} {T₀ T : PathElems}
    (h : ∀ (a : PathElems) (e : PathElem) (S : PathElems) (Tau : String) (n : Nat)
      (αs : Option AdtHeader) (τs : List BC.Ty) (υs : List Value) (ηs : List Lifetime)
      (ζ : Option Lifetime) (φ : Bool),
      T₀ = a ++ e :: S → Read v a (.adt Tau n false αs τs υs ηs ζ φ) →
      ∃ (a' : PathElems) (e' : PathElem) (S' : PathElems) (Tau' : String) (n' : Nat)
        (αs' : Option AdtHeader) (τs' : List BC.Ty) (υs' : List Value)
        (ζ' : Option Lifetime) (φ' : Bool),
        T = a' ++ e' :: S' ∧ Read nv a' (.adt Tau' n' false αs' τs' υs' ηs ζ' φ')) :
    ∀ x, v.InsideFoldedHidingAlong T₀ x → nv.InsideFoldedHidingAlong T x := by
  rintro x ⟨a, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hS, hra, hx⟩
  obtain ⟨a', e', S', Tau', n', αs', τs', υs', ζ', φ', hT, hra'⟩ :=
    h a e S Tau n αs τs υs ηs ζ φ hS hra
  exact ⟨a', e', S', Tau', n', αs', τs', υs', ηs, ζ', φ', hT, hra', hx⟩

/-- **The outer forms across a write keeping the subjects.** The write at `π` replaces `v_a` by
    `nv` with a lower BC view (so the subjects above `π` lower the BC view of their contents); every
    subject inside `nv` is one inside `v_a` with a BC-equal content, and every folded value of `v_a`
    above that subject is one of `nv` above the new one, with the same hidden list (`hin`); the
    hidden lifetimes and the anchor pairs are kept. -/
theorem Env.OuterFormsF.write_ofc_core {K K' : LftCtx} {F : Finset Lifetime} {k : Nat}
    {Ω Ω' : Env} {π : Path} {v_a nv : Value} (hr : EnvRead Ω π v_a) (hw : EnvWrite Ω π nv Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC K' Α nv.toBC v_a.toBC)
    (hvw : Env.VariantsWf D Δ Ω ∨ nv.toBC = v_a.toBC)
    (hin : ∀ (T : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      Read nv T (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
      (∃ T₀ w₀, Read v_a T₀ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w₀) ∧
        (∀ Α, BC.Subtype D Δ.toBC K' Α w.toBC w₀.toBC) ∧
        ∀ x, v_a.InsideFoldedHidingAlong T₀ x → nv.InsideFoldedHidingAlong T x) ∨
      (k ≤ Ω'.frameDepth π.pos → ¬ Ω'.InsideFoldedHidingChain (π ++ T) α₀ → α₀ ∈ Ω'.hidden →
        HasType D Δ K' ∅ w τ_p ∨ α₀ ∈ F ∪ Ω'.reach F))
    (hh : ∀ x, x ∈ Ω'.hidden ↔ x ∈ Ω.hidden) (ha : ∀ q, q ∈ Ω'.anchors ↔ q ∈ Ω.anchors)
    (hle : BC.Ctx.Le K K') (h : Env.OuterFormsF D Δ K F k Ω) : Env.OuterFormsF D Δ K' F k Ω' := by
  have hch : ∀ β, Env.chain Ω β = Env.chain Ω' β :=
    Env.chain_congr_perm (fun x => (hh x).symm) (fun p => (ha p).symm)
  have hreach : Ω.reach F ⊆ Ω'.reach F :=
    Env.reach_mono_of_anchors subset_rfl fun p hp => (ha p).mpr hp
  have hty : ∀ {v v₀ : Value} {τ : BC.Ty}, (∀ Α, BC.Subtype D Δ.toBC K' Α v.toBC v₀.toBC) →
      HasType D Δ K ∅ v₀ τ → HasType D Δ K' ∅ v τ := by
    intro v v₀ τ he ht
    have ht' := HasType.mono hle ht
    unfold HasType at ht' ⊢
    exact (he ∅).trans ht'
  /- the chain exemption along a map of the plain exemptions -/
  have hchain : ∀ {q q' : Path} {α₀ : Lifetime},
      (∀ β, Ω.InsideFoldedHiding q β → Ω'.InsideFoldedHiding q' β) →
      Ω.InsideFoldedHidingChain q α₀ → Ω'.InsideFoldedHidingChain q' α₀ := fun hT hi =>
    Env.InsideFoldedHidingChain.transport (fun η hη => hch _ ▸ hη) hT hi
  intro q ℓ α₀ τ_p_0 τ_p w hd hq hex hhid
  have hd₀ : k ≤ Ω.frameDepth q.pos := by rwa [hw.frameDepth_oe2] at hd
  have hhid₀ : α₀ ∈ Ω.hidden := (hh α₀).mp hhid
  rcases EnvWrite.read_cases hw hq with ⟨hdj, hr₀⟩ | ⟨T, rfl, hT⟩ | ⟨S, hπ, hne, old, hold, hW⟩
  · have hqext : ∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S) := fun e S he =>
      hdj.1 ⟨by rw [he]; rfl, by
        rw [he]
        exact List.prefix_append _ _⟩
    exact (h q ℓ α₀ τ_p_0 τ_p w hd₀ hr₀
      (fun hi => hex (hchain (fun β => (hw.insideFoldedHiding_iff q hqext).mpr) hi)) hhid₀).imp
      (HasType.mono hle) (fun hz => Finset.union_subset_union subset_rfl hreach hz)
  · rcases hin T ℓ α₀ τ_p_0 τ_p w hT with ⟨T₀, w₀, hT₀, hwe, hfold⟩ | hdir
    swap
    · exact hdir hd hex hhid
    have hπself : ∀ (e : PathElem) (S : PathElems), π ≠ π ++ (e :: S) := by
      intro e S he
      have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs he
      simp at h'
    have hnvr : EnvRead Ω' π nv := EnvWrite.read_written hw
    obtain ⟨πp, πP⟩ := π
    have hr₀ : EnvRead Ω ⟨πp, πP ++ T₀⟩ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w₀) := hr.append hT₀
    have hex₀ : ¬ Ω.InsideFoldedHidingChain ⟨πp, πP ++ T₀⟩ α₀ := by
      refine fun hi => hex (hchain (fun β hiβ => ?_) hi)
      rcases Env.InsideFoldedHiding.append_cases (T := T₀) hr hiβ with
        hiβ | ⟨a, e, S, r, hS, hra, Tau, n, αs, τs, υs, ηs, ζ, φ, rfl, hβ⟩
      · exact ((hw.insideFoldedHiding_iff _ hπself).mpr hiβ).append T
      · obtain ⟨a', e', S', Tau', n', αs', τs', υs', ηs', ζ', φ', rfl, hra', hβ'⟩ :=
          hfold β ⟨a, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hS, hra, hβ⟩
        exact Env.InsideFoldedHiding.of_read hnvr hra' ⟨_, _, _, _, _, _, _, _, rfl, hβ'⟩
    exact (h ⟨πp, πP ++ T₀⟩ ℓ α₀ τ_p_0 τ_p w₀ hd₀ hr₀ hex₀ hhid₀).imp (hty hwe)
      (fun hz => Finset.union_subset_union subset_rfl hreach hz)
  · cases S with
    | nil => exact absurd rfl hne
    | cons e S'' =>
        obtain ⟨w₀, rfl, hW', rfl⟩ := Write.cons_inv_mutBorrow hW
        have hπ' : π = q ++ [PathElem.deref] ++ S'' := by
          rw [hπ, path_append_cons_oft]
        have hq' : EnvRead Ω (q ++ [PathElem.deref]) w₀ :=
          hold.append (.derefMutBorrow rfl rfl (.base rfl rfl))
        have hwe : ∀ Α, BC.Subtype D Δ.toBC K' Α w.toBC w₀.toBC := by
          have hr' : EnvRead Ω ⟨(q ++ [PathElem.deref]).pos, (q ++ [PathElem.deref]).projs ++ S''⟩
              v_a := by
            rw [hπ'] at hr
            exact hr
          obtain ⟨m, hm, hmS⟩ := EnvRead.split hr'
          have he : m = w₀ := EnvRead.det hm hq'
          subst he
          rcases hvw with hvw | heq
          · exact hW'.subtype_back_le hmS hsub (hvw _ _ hq')
          · exact fun _ => .reflOld (Write.toBC_congr hW' hmS heq)
        have hne' := path_not_strict_extends_oft hπ hne
        exact (h q ℓ α₀ τ_p_0 τ_p w₀ hd₀ hold
          (fun hi => hex (hchain (fun β => (hw.insideFoldedHiding_iff q hne').mpr) hi))
          hhid₀).imp (fun hf => by
            have hf' := HasType.mono hle hf
            unfold HasType at hf' ⊢
            exact (hwe ∅).trans hf')
          (fun hz => Finset.union_subset_union subset_rfl hreach hz)

/-! ### Landing writes (the give-backs) -/

/-- **The outer forms across a write keeping the subjects** (`Env.OuterFormsF.write_ofc_core`,
    every subject inside `nv` being one of `v_a`). -/
theorem Env.OuterFormsF.write_ofc {K K' : LftCtx} {F : Finset Lifetime} {k : Nat} {Ω Ω' : Env}
    {π : Path} {v_a nv : Value} (hr : EnvRead Ω π v_a) (hw : EnvWrite Ω π nv Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC K' Α nv.toBC v_a.toBC)
    (hvw : Env.VariantsWf D Δ Ω ∨ nv.toBC = v_a.toBC)
    (hin : ∀ (T : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      Read nv T (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
      ∃ T₀ w₀, Read v_a T₀ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w₀) ∧
        (∀ Α, BC.Subtype D Δ.toBC K' Α w.toBC w₀.toBC) ∧
        ∀ x, v_a.InsideFoldedHidingAlong T₀ x → nv.InsideFoldedHidingAlong T x)
    (hh : ∀ x, x ∈ Ω'.hidden ↔ x ∈ Ω.hidden) (ha : ∀ q, q ∈ Ω'.anchors ↔ q ∈ Ω.anchors)
    (hle : BC.Ctx.Le K K') (h : Env.OuterFormsF D Δ K F k Ω) : Env.OuterFormsF D Δ K' F k Ω' :=
  Env.OuterFormsF.write_ofc_core hr hw hsub hvw
    (fun T ℓ α₀ τ_p_0 τ_p w hT => .inl (hin T ℓ α₀ τ_p_0 τ_p w hT)) hh ha hle h

/-- **The outer forms across a write landing a content** (the last write of a give-back step),
    from a state `Ω₁` whose subjects come from `Ω` (`hback`: same subject, lower content, the
    plain exemption kept) at the same depths: the write at `π` lowers the BC view there, so the
    subjects above it lower their contents; the subjects inside the landed value are the landing
    obligation `hland`; the hidden lifetimes and the anchor pairs of `Ω'` are those of `Ω`. -/
theorem Env.OuterFormsF.land_ofc {K K' : LftCtx} {F : Finset Lifetime} {k : Nat}
    {Ω Ω₁ Ω' : Env} {π : Path} {n nv : Value}
    (hback : ∀ (q : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w₁ : Value),
      EnvRead Ω₁ q (.mutBorrow ℓ α₀ none τ_p_0 τ_p w₁) →
      ∃ w₀, EnvRead Ω q (.mutBorrow ℓ α₀ none τ_p_0 τ_p w₀) ∧
        (∀ Α, BC.Subtype D Δ.toBC K' Α w₁.toBC w₀.toBC) ∧
        ∀ β, Ω.InsideFoldedHiding q β → Ω₁.InsideFoldedHiding q β)
    (hdepth : ∀ i, Ω₁.frameDepth i = Ω.frameDepth i)
    (hr : EnvRead Ω₁ π n) (hw : EnvWrite Ω₁ π nv Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC K' Α nv.toBC n.toBC) (hvw₁ : Env.VariantsWf D Δ Ω₁)
    (hland : ∀ (T : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      k ≤ Ω'.frameDepth π.pos → Read nv T (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
      ¬ Ω'.InsideFoldedHidingChain (π ++ T) α₀ → α₀ ∈ Ω'.hidden →
      HasType D Δ K' ∅ w τ_p ∨ α₀ ∈ F ∪ Ω'.reach F)
    (hh : ∀ x, x ∈ Ω'.hidden ↔ x ∈ Ω.hidden) (ha : ∀ q, q ∈ Ω'.anchors ↔ q ∈ Ω.anchors)
    (hle : BC.Ctx.Le K K') (h : Env.OuterFormsF D Δ K F k Ω) : Env.OuterFormsF D Δ K' F k Ω' := by
  have hch : ∀ β, Env.chain Ω β = Env.chain Ω' β :=
    Env.chain_congr_perm (fun x => (hh x).symm) (fun p => (ha p).symm)
  have hreach : Ω.reach F ⊆ Ω'.reach F :=
    Env.reach_mono_of_anchors subset_rfl fun p hp => (ha p).mpr hp
  have hty : ∀ {v v₀ : Value} {τ : BC.Ty}, (∀ Α, BC.Subtype D Δ.toBC K' Α v.toBC v₀.toBC) →
      HasType D Δ K ∅ v₀ τ → HasType D Δ K' ∅ v τ := by
    intro v v₀ τ he ht
    have ht' := HasType.mono hle ht
    unfold HasType at ht' ⊢
    exact (he ∅).trans ht'
  have hchain : ∀ {q q' : Path} {α₀ : Lifetime},
      (∀ β, Ω.InsideFoldedHiding q β → Ω'.InsideFoldedHiding q' β) →
      Ω.InsideFoldedHidingChain q α₀ → Ω'.InsideFoldedHidingChain q' α₀ := fun hT hi =>
    Env.InsideFoldedHidingChain.transport (fun η hη => hch _ ▸ hη) hT hi
  intro q ℓ α₀ τ_p_0 τ_p w hd hq hex hhid
  have hd₀ : k ≤ Ω.frameDepth q.pos := by rwa [hw.frameDepth_oe2, hdepth] at hd
  have hhid₀ : α₀ ∈ Ω.hidden := (hh α₀).mp hhid
  rcases EnvWrite.read_cases hw hq with ⟨hdj, hq₁⟩ | ⟨T, rfl, hT⟩ | ⟨S, hπ, hne, old, hold, hW⟩
  · have hqext : ∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S) := fun e S he =>
      hdj.1 ⟨by rw [he]; rfl, by
        rw [he]
        exact List.prefix_append _ _⟩
    obtain ⟨w₀, hq₀, hsw, hifh⟩ := hback q ℓ α₀ τ_p_0 τ_p w hq₁
    exact (h q ℓ α₀ τ_p_0 τ_p w₀ hd₀ hq₀
      (fun hi => hex (hchain (fun β hβ => (hw.insideFoldedHiding_iff q hqext).mpr (hifh β hβ)) hi))
      hhid₀).imp (hty hsw) (fun hz => Finset.union_subset_union subset_rfl hreach hz)
  · exact hland T ℓ α₀ τ_p_0 τ_p w hd hT hex hhid
  · cases S with
    | nil => exact absurd rfl hne
    | cons e S'' =>
        obtain ⟨w₁, rfl, hW', rfl⟩ := Write.cons_inv_mutBorrow hW
        have hπ' : π = q ++ [PathElem.deref] ++ S'' := by
          rw [hπ, path_append_cons_oft]
        have hq' : EnvRead Ω₁ (q ++ [PathElem.deref]) w₁ :=
          hold.append (.derefMutBorrow rfl rfl (.base rfl rfl))
        have hwe : ∀ Α, BC.Subtype D Δ.toBC K' Α w.toBC w₁.toBC := by
          have hr' : EnvRead Ω₁ ⟨(q ++ [PathElem.deref]).pos, (q ++ [PathElem.deref]).projs ++ S''⟩
              n := by
            rw [hπ'] at hr
            exact hr
          obtain ⟨m, hm, hmS⟩ := EnvRead.split hr'
          have he : m = w₁ := EnvRead.det hm hq'
          subst he
          exact hW'.subtype_back_le hmS hsub (hvw₁ _ _ hq')
        have hne' := path_not_strict_extends_oft hπ hne
        obtain ⟨w₀, hq₀, hsw, hifh⟩ := hback q ℓ α₀ τ_p_0 τ_p w₁ hold
        exact (h q ℓ α₀ τ_p_0 τ_p w₀ hd₀ hq₀
          (fun hi => hex (hchain (fun β hβ => (hw.insideFoldedHiding_iff q hne').mpr (hifh β hβ))
            hi)) hhid₀).imp (hty fun Α => (hwe Α).trans (hsw Α))
          (fun hz => Finset.union_subset_union subset_rfl hreach hz)

/-- The trivial `hback` of `Env.OuterFormsF.land_ofc` (a one-write landing step). -/
theorem Env.OuterFormsF.back_refl_oft {K' : LftCtx} {Ω : Env} :
    ∀ (q : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w₁ : Value),
      EnvRead Ω q (.mutBorrow ℓ α₀ none τ_p_0 τ_p w₁) →
      ∃ w₀, EnvRead Ω q (.mutBorrow ℓ α₀ none τ_p_0 τ_p w₀) ∧
        (∀ Α, BC.Subtype D Δ.toBC K' Α w₁.toBC w₀.toBC) ∧
        ∀ β, Ω.InsideFoldedHiding q β → Ω.InsideFoldedHiding q β :=
  fun _ _ _ _ _ w₁ hq => ⟨w₁, hq, fun _ => BC.Subtype.refl' _, fun _ => id⟩

/-- The `hback` of `Env.OuterFormsF.land_ofc` across a first write of a value without mutable
    borrows lowering the BC view (the borrow or loan side of a two-write give-back). -/
theorem Env.OuterFormsF.back_noMB_oft {K' : LftCtx} {Ω Ω₁ : Env} {π : Path} {n nv : Value}
    (hr : EnvRead Ω π n) (hw : EnvWrite Ω π nv Ω₁) (hno : nv.NoMutBorrow)
    (hvw : Env.VariantsWf D Δ Ω) (hsub : ∀ Α, BC.Subtype D Δ.toBC K' Α nv.toBC n.toBC) :
    ∀ (q : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w₁ : Value),
      EnvRead Ω₁ q (.mutBorrow ℓ α₀ none τ_p_0 τ_p w₁) →
      ∃ w₀, EnvRead Ω q (.mutBorrow ℓ α₀ none τ_p_0 τ_p w₀) ∧
        (∀ Α, BC.Subtype D Δ.toBC K' Α w₁.toBC w₀.toBC) ∧
        ∀ β, Ω.InsideFoldedHiding q β → Ω₁.InsideFoldedHiding q β := by
  intro q ℓ α₀ τ_p_0 τ_p w₁ hq
  rcases EnvWrite.read_cases hw hq with ⟨hdj, hq₀⟩ | ⟨T, rfl, hT⟩ | ⟨S, hπ, hne, old, hold, hW⟩
  · have hqext : ∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S) := fun e S he =>
      hdj.1 ⟨by rw [he]; rfl, by
        rw [he]
        exact List.prefix_append _ _⟩
    exact ⟨w₁, hq₀, fun _ => BC.Subtype.refl' _, fun β => (hw.insideFoldedHiding_iff q hqext).mpr⟩
  · exact absurd hT (hno T ℓ α₀ none τ_p_0 τ_p w₁)
  · cases S with
    | nil => exact absurd rfl hne
    | cons e S'' =>
        obtain ⟨w₀, rfl, hW', rfl⟩ := Write.cons_inv_mutBorrow hW
        have hπ' : π = q ++ [PathElem.deref] ++ S'' := by
          rw [hπ, path_append_cons_oft]
        have hq' : EnvRead Ω (q ++ [PathElem.deref]) w₀ :=
          hold.append (.derefMutBorrow rfl rfl (.base rfl rfl))
        have hwe : ∀ Α, BC.Subtype D Δ.toBC K' Α w₁.toBC w₀.toBC := by
          have hr' : EnvRead Ω ⟨(q ++ [PathElem.deref]).pos, (q ++ [PathElem.deref]).projs ++ S''⟩
              n := by
            rw [hπ'] at hr
            exact hr
          obtain ⟨m, hm, hmS⟩ := EnvRead.split hr'
          have he : m = w₀ := EnvRead.det hm hq'
          subst he
          exact hW'.subtype_back_le hmS hsub (hvw _ _ hq')
        exact ⟨w₀, hold, hwe,
          fun β => (hw.insideFoldedHiding_iff q (path_not_strict_extends_oft hπ hne)).mpr⟩

/-! ### Up to the sets of the cyclic values -/

private theorem Env.depthAt_eraseCyclicSets_oft (U : Finset BC.LftConstraint) :
    ∀ (es : List EnvElem) (i : Nat),
    Env.depthAt (Env.mk es U).eraseCyclicSets.elems i = Env.depthAt es i
  | [], _ => rfl
  | .frame :: es, i => by
      have ih := Env.depthAt_eraseCyclicSets_oft U es i
      simp only [Env.eraseCyclicSets, List.map_cons] at ih ⊢
      simp only [Env.depthAt, ih]
  | .binding _ _ :: _, 0 => rfl
  | .binding _ _ :: es, i + 1 => by
      have ih := Env.depthAt_eraseCyclicSets_oft U es i
      simp only [Env.eraseCyclicSets, List.map_cons] at ih ⊢
      simp only [Env.depthAt, ih]

/-- Equal up to cyclic sets, the frame depths agree. -/
theorem Env.CyclicSetsEq.frameDepth_oft {Ω Ω' : Env} (heq : Env.CyclicSetsEq Ω Ω') (i : Nat) :
    Ω'.frameDepth i = Ω.frameDepth i := by
  obtain ⟨es, U⟩ := Ω
  obtain ⟨es', U'⟩ := Ω'
  have h := congrArg (fun E : Env => Env.depthAt E.elems i) heq
  simp only [Env.depthAt_eraseCyclicSets_oft] at h
  exact h.symm

private theorem Env.depthAt_dropDeadHidden_oft (U : Finset BC.LftConstraint) :
    ∀ (es : List EnvElem) (i : Nat),
    Env.depthAt (Env.mk es U).dropDeadHidden.elems i = Env.depthAt es i
  | [], _ => rfl
  | .frame :: es, i => by
      have ih := Env.depthAt_dropDeadHidden_oft U es i
      simp only [Env.dropDeadHidden, List.map_cons] at ih ⊢
      simp only [Env.depthAt, ih]
  | .binding _ _ :: _, 0 => rfl
  | .binding _ _ :: es, i + 1 => by
      have ih := Env.depthAt_dropDeadHidden_oft U es i
      simp only [Env.dropDeadHidden, List.map_cons] at ih ⊢
      simp only [Env.depthAt, ih]

/-- The drop of the dead hidden loans keeps the frame depths. -/
theorem Env.frameDepth_dropDeadHidden_oft (Ω : Env) (i : Nat) :
    Ω.dropDeadHidden.frameDepth i = Ω.frameDepth i := by
  obtain ⟨es, U⟩ := Ω
  exact Env.depthAt_dropDeadHidden_oft U es i

/-- The chain exemption along `Env.CyclicSetsEq`. -/
private theorem Env.InsideFoldedHidingChain.of_cyclicSetsEq_oft {Ω Ω' : Env}
    (heq : Env.CyclicSetsEq Ω Ω') {π : Path} {α₀ : Lifetime}
    (hi : Ω.InsideFoldedHidingChain π α₀) : Ω'.InsideFoldedHidingChain π α₀ := by
  have ha : Ω.anchors = Ω'.anchors := by simp only [Env.anchors, heq.folds]
  obtain ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hrQ, hm⟩ := hi
  obtain ⟨x, hx, hex⟩ := EnvRead.cyclicSetsEq hrQ heq
  cases x with
  | adt T' n' c' αs' τs' υs' ηs' ζ' φ' =>
      simp only [Value.eraseCyclicSets, Value.adt.injEq] at hex
      obtain ⟨rfl, rfl, rfl, rfl, rfl, -, rfl, rfl, rfl⟩ := hex
      refine ⟨π_f, e, S, _, _, _, _, _, _, _, _, hpos, hprojs, hx, ?_⟩
      rwa [← Env.chain_congr heq.hidden.symm ha α₀]
  | bot o τ =>
      cases o with
      | none => simp [Value.eraseCyclicSets] at hex
      | some u₀ => simp [Value.eraseCyclicSets] at hex
  | _ => simp [Value.eraseCyclicSets] at hex

/-- **The outer forms up to the sets of the cyclic values**: the subjects agree up to cyclic sets,
    which neither the forms (`HasType.of_eraseCyclicSets`) nor the classes read. -/
theorem Env.OuterFormsF.of_cyclicSetsEq_oft {K : LftCtx} {F : Finset Lifetime} {k : Nat}
    {Ω Ω' : Env} (heq : Env.CyclicSetsEq Ω Ω') (h : Env.OuterFormsF D Δ K F k Ω) :
    Env.OuterFormsF D Δ K F k Ω' := by
  have ha : Ω.anchors = Ω'.anchors := by simp only [Env.anchors, heq.folds]
  intro π ℓ α₀ τ_p_0 τ_p w hd hr hex hhid
  obtain ⟨v, hr₀, he⟩ := hr.cyclicSetsEq heq.symm
  simp only [Value.eraseCyclicSets] at he
  obtain ⟨w₀, rfl, hw⟩ := Value.eq_mutBorrow_of_eraseCyclicSets he.symm
  rcases h π ℓ α₀ τ_p_0 τ_p w₀ (by rwa [heq.frameDepth_oft] at hd) hr₀
      (fun hi => hex (hi.of_cyclicSetsEq_oft heq)) (by rwa [heq.hidden] at hhid) with hf | hf
  · exact .inl (hf.of_eraseCyclicSets hw.symm)
  · exact .inr (Finset.union_subset_union subset_rfl
      (Env.reach_mono_of_anchors subset_rfl fun p hp => ha ▸ hp) hf)

end BorrowCheck.LLBCA

namespace BorrowCheck.LLBCA.Call

open BorrowCheck.BC (LftCtx LftLive LftDead)

/-- A property of every path element, from its constructors. -/
theorem PathElem.forall_oft {P : PathElem → Prop} (hd : P .deref) (hl : P .loan) (hb : P .bot)
    (hv : P .var) (hc : P .cycle) (hf : ∀ i, P (.field i)) (hi : P .ifThenElse) : ∀ e, P e
  | .deref => hd
  | .loan => hl
  | .bot => hb
  | .var => hv
  | .cycle => hc
  | .field i => hf i
  | .ifThenElse => hi

/-- A dead mutable borrow has no child. -/
theorem Value.childAt_deadMutBorrow_oft {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} :
    ∀ (e : PathElem) (c : Value),
      (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c none).childAt e = some c → False :=
  PathElem.forall_oft (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ h => nomatch h)

/-- A cyclic reserved borrow has no child. -/
theorem Value.childAt_cyclicResBorrow_oft {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime}
    {β_b : Option Lifetime} {τ_b_0 τ_b τ_p : BC.Ty} {τs : List BC.Ty} :
    ∀ (e : PathElem) (c : Value),
      (Value.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs).childAt e = some c → False :=
  PathElem.forall_oft (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ h => nomatch h)

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {L : Nat → Finset Lifetime}

/-- **`Env.killStep_or_typedContainer` for any initial lifetime**: a mutable borrow at a position
    BC does not see has its kill-step at its current lifetime, or lies below a typed container (an
    anchored value or one visible up to folded values), or below a var payload. The carried
    kill-steps track initial lifetimes that may be frozen, so the var payloads (frozen) are not
    excluded. -/
theorem Env.killStep_or_container {K : BC.LftCtx} {E : Env} {ad : Bool}
    (hD : D.WellFormed) (hwfb : ∀ p ∈ E.bindings, p.2.WellFormed D Δ K ∅ ad)
    (hlive : ∀ η ∈ E.hidden, η ∈ K.live) (hanon : Env.AnonDroppable D Δ K E)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : EnvRead E π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hnv : ¬ E.VisiblePath π) :
    HasType D Δ (K.killOpt α) ∅ w τ_p ∨
      ∃ (π_y : Path) (y : Value) (e : PathElem) (c : Value) (R : PathElems),
        EnvRead E π_y y ∧
        ((y.IsTypedContainer ∧ (y.IsAnchored ∨ E.VisiblePathUpToFolded π_y)) ∨
          ∃ name, y = .var name c) ∧
        y.childAt e = some c ∧ Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ π_y.pos = π.pos ∧
        π.projs = π_y.projs ++ e :: R := by
  obtain ⟨p, P⟩ := π
  obtain ⟨root, hl', hrr⟩ : ∃ root, E.lookup p = some root ∧
      Read root P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    cases hr with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  obtain ⟨⟨b, root'⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl'
  change root' = root at hroot
  subst hroot
  have hmem : (b, root') ∈ E.bindings := List.mem_of_getElem? hget
  have hwfr : root'.WellFormed D Δ K ∅ ad := hwfb _ hmem
  have hlv : ∀ {Q : PathElems} {c : Value}, Read root' Q c → ∀ η ∈ c.hidden, η ∈ K.live :=
    fun hQ η hη => hlive η (List.mem_flatMap.mpr ⟨(b, root'), hmem, hQ.hidden_subset η hη⟩)
  have hforget : ∀ {Q R : PathElems} {c : Value} {Α : BC.LftSet} {inside : Bool},
      Read root' Q c → Forgettable D Δ K Α inside c →
      Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → P = Q ++ R →
      HasType D Δ (K.killOpt α) ∅ w τ_p ∨
        ∃ (π_y : Path) (y : Value) (e : PathElem) (c : Value) (R : PathElems),
          EnvRead E π_y y ∧
          ((y.IsTypedContainer ∧ (y.IsAnchored ∨ E.VisiblePathUpToFolded π_y)) ∨
            ∃ name, y = .var name c) ∧
          y.childAt e = some c ∧ Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ π_y.pos = p ∧
          P = π_y.projs ++ e :: R := by
    intro Q R c Α inside hQ hf hR hP
    obtain ⟨Α', hwfc⟩ := hwfr.read hQ hD
    rcases Forgettable.killStep_or_blocked hD (.inl ⟨_, _, hf⟩) hwfc (hlv hQ) hR with
      hk | ⟨Q', e, R', y, d, rfl, hy, hyd, hdR, ⟨name, rfl⟩ |
        ⟨T, n, cons, αs, τs, υs, ηs, z, φ, rfl⟩⟩
    · exact .inl hk
    · exact .inr ⟨⟨p, Q ++ Q'⟩, _, e, d, R', .base hl' (hQ.append hy), .inr ⟨name, rfl⟩,
        hyd, hdR, rfl, by simp [hP]⟩
    · exact .inr ⟨⟨p, Q ++ Q'⟩, _, e, d, R', .base hl' (hQ.append hy), .inl ⟨.inr rfl, .inl rfl⟩,
        hyd, hdR, rfl, by simp [hP]⟩
  cases b with
  | anon => exact hforget (Q := []) (.base rfl rfl) (hanon hmem rfl) hrr rfl
  | named x =>
      rcases hrr.visibleAlong_cover' with hvis | ⟨Q, e, R, y, c, rfl, hQv, hy, hyc, hyv, hcR⟩
      · exact absurd ⟨x, root', hget, hvis⟩ hnv
      have hQc : Read root' (Q ++ [e]) c := hy.append (Read.cons_iff.mpr ⟨c, hyc, .base rfl rfl⟩)
      have hP : Q ++ e :: R = (Q ++ [e]) ++ R := by simp
      obtain ⟨Α'', hwfy⟩ := hwfr.read hy hD
      rcases Value.visibleBlocked_cases hyc hyv with
        ⟨name, rfl⟩ | htc | ⟨α₀', α', τ_f, τs, rfl⟩ |
          ⟨ℓ', α₀', α', τ_p', vis, β₀, β, τ_f, τs, rfl⟩ | ⟨vis, ℓ', Α_c, β₀, β, τ_f, τs, rfl⟩ |
          ⟨τ, rfl⟩ | ⟨αd, τd_p_0, τd_p, τd_c_0, τd_c, rfl⟩ | ⟨αd, τd₀, τd, rfl⟩
      · exact .inr ⟨⟨p, Q⟩, _, e, c, R, .base hl' hy, .inr ⟨name, rfl⟩, hyc, hcR, rfl, rfl⟩
      · exact .inr ⟨⟨p, Q⟩, y, e, c, R, .base hl' hy,
          .inl ⟨htc, .inr ⟨x, root', hget, hQv.upToFolded⟩⟩, hyc, hcR, rfl, rfl⟩
      · exact hforget hQc hwfy.2.2.2.2.1 hcR hP
      · exact hforget hQc (hwfy.2.2.2.2.2.2.2.1 rfl).2.2 hcR hP
      · exact hforget hQc hwfy.2.2.2.2.1 hcR hP
      · exact hforget hQc hwfy.1 hcR hP
      · exact hforget hQc hwfy.2.2.2.2.2.2.2.1 hcR hP
      · exact hforget hQc hwfy.2.2.2.2.1 hcR hP

/-- **ReorgEnd-MutableBorrow-Keep carries the outer forms**, given the live form of the kept
    borrow when its current lifetime was a lifetime (`hform`): the written borrow, now dead, is the
    only new subject; its content and everything else are kept, the BC view lowered. -/
theorem Env.OuterFormsCarry.mbKeep_oft {Ξ : LftCtx} {Ω Ω' : Env} {π : Path} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c)) (hd : BC.LftDead (Env.hctx Ξ Ω) α)
    (hw : EnvWrite Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) Ω') (hvw : Env.VariantsWf D Δ Ω)
    (hh : ∀ x, x ∈ Ω'.hidden ↔ x ∈ Ω.hidden) (ha : ∀ q, q ∈ Ω'.anchors ↔ q ∈ Ω.anchors)
    (hctx : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω)
    (hform : ∀ a, α = some a → 1 ≤ Ω.frameDepth π.pos → ¬ Ω'.InsideFoldedHidingChain π α₀ →
      α₀ ∈ Ω'.hidden → HasType D Δ (Env.hctx Ξ.thaw Ω) ∅ v_c τ_p) :
    Env.OuterFormsCarry D Δ L Ξ Ω Ξ Ω' := by
  intro k F _ h
  rw [hctx]
  refine Env.OuterFormsF.write_ofc_core hr hw (fun _ => by
    simp only [Value.toBC]
    exact .mutBorrow rfl rfl (.deadLe ((Env.hctx_le_thaw Ξ Ω).lftDead hd)) (.reflOld rfl)
      (.reflOld rfl)) (.inl hvw) ?_ hh ha (BC.Ctx.Le.refl _) h
  intro T ℓ' a₀ p₀ p w' hT
  cases T with
  | nil =>
      cases Read.det hT (.base rfl rfl)
      cases α with
      | none =>
          exact .inl ⟨[], v_c, .base rfl rfl, fun _ => BC.Subtype.refl' _, fun _ hx => hx⟩
      | some a =>
          refine .inr fun hdep hex hhid => .inl (hform a rfl ?_ ?_ hhid)
          · rw [hw.frameDepth_oe2] at hdep
            omega
          · have hπe : π ++ ([] : PathElems) = π := by
              obtain ⟨p, P⟩ := π
              show (⟨p, P ++ []⟩ : Path) = ⟨p, P⟩
              simp
            rwa [hπe] at hex
  | cons e T' =>
      obtain ⟨c, hc, hcT⟩ := Read.cons_iff.mp hT
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          refine .inl ⟨.deref :: T', w', Read.cons_iff.mpr ⟨_, rfl, hcT⟩,
            fun _ => BC.Subtype.refl' _, ?_⟩
          rintro x ⟨a, e₂, S, Tau, m, αs, τs, υs, ηs, ζ, φ, hS, hra, hx⟩
          cases a with
          | nil => cases Read.det hra (.base rfl rfl)
          | cons e₁ a'' =>
              obtain ⟨c₁, hc₁, hra''⟩ := Read.cons_iff.mp hra
              cases e₁ with
              | deref =>
                  simp only [Value.childAt, Option.some.injEq] at hc₁
                  subst hc₁
                  exact ⟨.deref :: a'', e₂, S, Tau, m, αs, τs, υs, ηs, ζ, φ, hS,
                    Read.cons_iff.mpr ⟨_, rfl, hra''⟩, hx⟩
              | _ => simp [Value.childAt] at hc₁
      | _ => simp [Value.childAt] at hc

/-- `Env.OuterFormsF.write_ofc` as a carry. -/
theorem Env.OuterFormsCarry.write_oft {Ξ : LftCtx} {Ω Ω' : Env} {π : Path} {v_a nv : Value}
    (hr : EnvRead Ω π v_a) (hw : EnvWrite Ω π nv Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α nv.toBC v_a.toBC)
    (hvw : Env.VariantsWf D Δ Ω ∨ nv.toBC = v_a.toBC)
    (hin : ∀ (T : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      Read nv T (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
      ∃ T₀ w₀, Read v_a T₀ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w₀) ∧
        (∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α w.toBC w₀.toBC) ∧
        ∀ x, v_a.InsideFoldedHidingAlong T₀ x → nv.InsideFoldedHidingAlong T x)
    (hh : ∀ x, x ∈ Ω'.hidden ↔ x ∈ Ω.hidden) (ha : ∀ q, q ∈ Ω'.anchors ↔ q ∈ Ω.anchors) :
    Env.OuterFormsCarry D Δ L Ξ Ω Ξ Ω' := by
  have hctx : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω :=
    Env.hctx_congr hh ha (by cases hw with | base _ _ hΩ => subst hΩ; exact Env.upConstraints_update _ _ _)
  intro _ _ _ h
  refine Env.OuterFormsF.write_ofc hr hw (by rw [hctx]; exact hsub) hvw (by rw [hctx]; exact hin) hh
    ha ?_ h
  rw [hctx]
  exact BC.Ctx.Le.refl _

/-- **The pin** (Reorg-PinDeadMutableBorrow): the pinned borrow is no subject, its content is
    kept below it. -/
theorem Env.OuterFormsCarry.pin_oft {Ξ : LftCtx} {Ω Ω' : Env} {π : Path} {ℓ : LoanId}
    {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hw : EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p w.toBC w) Ω')
    (hh : Ω'.hidden = Ω.hidden) (ha : ∀ q, q ∈ Ω'.anchors ↔ q ∈ Ω.anchors) :
    Env.OuterFormsCarry D Δ L Ξ Ω Ξ Ω' := by
  refine Env.OuterFormsCarry.write_oft hr hw (fun _ => by
    simp only [Value.toBC]
    exact BC.Subtype.refl' _) (.inr (by simp only [Value.toBC])) ?_ (fun x => by rw [hh]) ha
  intro T ℓ' α₀' p0 p w' hT
  cases T with
  | nil => cases Read.det hT (.base rfl rfl)
  | cons e T' =>
      obtain ⟨c, hc, hcT⟩ := Read.cons_iff.mp hT
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          refine ⟨.deref :: T', w', Read.cons_iff.mpr ⟨_, rfl, hcT⟩, fun _ => BC.Subtype.refl' _, Env.along_of_corr_oft ?_⟩
          intro a e S Tau n αs τs υs ηs ζ φ hS hra
          cases a with
          | nil => cases Read.det hra (.base rfl rfl)
          | cons e₁ a'' =>
              obtain ⟨c₁, hc₁, hra''⟩ := Read.cons_iff.mp hra
              simp only [List.cons_append, List.cons.injEq] at hS
              obtain ⟨rfl, rfl⟩ := hS
              simp only [Value.childAt, Option.some.injEq] at hc₁
              subst hc₁
              exact ⟨.deref :: a'', e, S, Tau, n, αs, τs, υs, ζ, φ, rfl,
                Read.cons_iff.mpr ⟨_, rfl, hra''⟩⟩
      | _ => simp [Value.childAt] at hc

/-- **The hidden shared-loan wrap** of a shared borrow's place: the wrapped value is the only
    child of the hidden loan, with the same BC view. -/
theorem Env.OuterFormsCarry.hiddenWrap_oft {Ξ : LftCtx} {Ω Ω' : Env} {π : Path} {v_a : Value}
    {ℓ : LoanId} {β : Option Lifetime} (hr : EnvRead Ω π v_a)
    (hw : EnvWrite Ω π (.shrLoan false ℓ β v_a) Ω') :
    Env.OuterFormsCarry D Δ L Ξ Ω Ξ Ω' := by
  refine Env.OuterFormsCarry.write_oft hr hw (fun _ => by
    simp only [Value.toBC]
    exact BC.Subtype.refl' _) (.inr (by simp only [Value.toBC])) ?_
    (fun x => by rw [EnvWrite.hidden_eq hw hr (by simp only [Value.hidden])])
    (hw.anchors_iff_of_folds hr (by simp only [Value.folds]))
  intro T ℓ' α₀' p0 p w' hT
  cases T with
  | nil => cases Read.det hT (.base rfl rfl)
  | cons e T' =>
      obtain ⟨c, hc, hcT⟩ := Read.cons_iff.mp hT
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          refine ⟨T', w', hcT, fun _ => BC.Subtype.refl' _, Env.along_of_corr_oft ?_⟩
          intro a e S Tau n αs τs υs ηs ζ φ hS hra
          exact ⟨.loan :: a, e, S, Tau, n, αs, τs, υs, ζ, φ, by rw [hS]; rfl,
            Read.cons_iff.mpr ⟨_, rfl, hra⟩⟩
      | _ => simp [Value.childAt] at hc

/-- **The outer `⊥`-wrap of a field** of a folded value: the folded node keeps its BC view and
    its hidden list, the wrapped field is the only child of the `⊥`. -/
theorem Env.OuterFormsCarry.outerWrap_oft {Ξ : LftCtx} {Ω Ω' : Env} {π : Path} {k : Nat}
    {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {τ_b : BC.Ty} (hk : k < vs.length)
    (hr : EnvRead Ω π (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω π (.adt T n false h τs (vs.set k (.bot (some vs[k]) τ_b)) ηs ζ φ) Ω')
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors) :
    Env.OuterFormsCarry D Δ L Ξ Ω Ξ Ω' := by
  have hbc : (Value.adt T n false h τs (vs.set k (.bot (some vs[k]) τ_b)) ηs ζ φ).toBC =
      (Value.adt T n false h τs vs ηs ζ φ).toBC := by
    cases h with
    | none => simp only [Value.toBC]
    | some hd =>
        obtain ⟨αs, x⟩ := hd
        simp only [Value.toBC]
  refine Env.OuterFormsCarry.write_oft hr hw (fun _ => by rw [hbc]; exact BC.Subtype.refl' _)
    (.inr hbc) ?_
    (fun x => by rw [hh]) (fun q => by rw [ha])
  intro P ℓ' α₀' p0 p w' hP
  cases P with
  | nil => cases Read.det hP (.base rfl rfl)
  | cons e P' =>
      obtain ⟨c, hc, hcP⟩ := Read.cons_iff.mp hP
      cases e with
      | field j =>
          simp only [Value.childAt] at hc
          by_cases hj : j = k
          · subst hj
            rw [List.getElem?_set_self hk, Option.some.injEq] at hc
            subst hc
            cases P' with
            | nil => cases Read.det hcP (.base rfl rfl)
            | cons e₂ P'' =>
                obtain ⟨c₂, hc₂, hcP''⟩ := Read.cons_iff.mp hcP
                cases e₂ with
                | bot =>
                    simp only [Value.childAt, Option.some.injEq] at hc₂
                    subst hc₂
                    have hvk : (Value.adt T n false h τs vs ηs ζ φ).childAt (.field j) =
                        some vs[j] := by
                      simp only [Value.childAt, List.getElem?_eq_getElem hk]
                    refine ⟨.field j :: P'', w', Read.cons_iff.mpr ⟨_, hvk, hcP''⟩, fun _ => BC.Subtype.refl' _, Env.along_of_corr_oft ?_⟩
                    intro a e S Tau' n' αs' τs' υs' ηs' ζ' φ' hS hra
                    cases a with
                    | nil =>
                        cases Read.det hra (.base rfl rfl)
                        exact ⟨[], .field j, .bot :: P'', _, _, _, _, _, _, _, rfl, .base rfl rfl⟩
                    | cons e₁ a'' =>
                        obtain ⟨c₁, hc₁, hra''⟩ := Read.cons_iff.mp hra
                        simp only [List.cons_append, List.cons.injEq] at hS
                        obtain ⟨rfl, rfl⟩ := hS
                        rw [hvk, Option.some.injEq] at hc₁
                        subst hc₁
                        refine ⟨.field j :: .bot :: a'', e, S, Tau', n', αs', τs', υs', ζ', φ',
                          rfl, Read.cons_iff.mpr ⟨.bot (some vs[j]) τ_b, ?_,
                            Read.cons_iff.mpr ⟨vs[j], rfl, hra''⟩⟩⟩
                        simp only [Value.childAt, List.getElem?_set_self hk]
                | _ => simp [Value.childAt] at hc₂
          · have hc' : vs[j]? = some c := by
              rwa [List.getElem?_set_ne (Ne.symm hj)] at hc
            have hvj : (Value.adt T n false h τs vs ηs ζ φ).childAt (.field j) = some c := by
              simp only [Value.childAt, hc']
            refine ⟨.field j :: P', w', Read.cons_iff.mpr ⟨_, hvj, hcP⟩, fun _ => BC.Subtype.refl' _, Env.along_of_corr_oft ?_⟩
            intro a e S Tau' n' αs' τs' υs' ηs' ζ' φ' hS hra
            cases a with
            | nil =>
                cases Read.det hra (.base rfl rfl)
                exact ⟨[], .field j, P', _, _, _, _, _, _, _, rfl, .base rfl rfl⟩
            | cons e₁ a'' =>
                obtain ⟨c₁, hc₁, hra''⟩ := Read.cons_iff.mp hra
                simp only [List.cons_append, List.cons.injEq] at hS
                obtain ⟨rfl, rfl⟩ := hS
                rw [hvj, Option.some.injEq] at hc₁
                subst hc₁
                refine ⟨.field j :: a'', e, S, Tau', n', αs', τs', υs', ζ', φ', rfl,
                  Read.cons_iff.mpr ⟨_, ?_, hra''⟩⟩
                simp only [Value.childAt, List.getElem?_set_ne (Ne.symm hj), hc']
      | _ => simp [Value.childAt] at hc

/-- **The outer `⊥`-wrap at depth, with the crossing fact in the form of `Value.CrossTransfer`**
    (round 41): as `Env.OuterFormsCarry.outerWrapAt_oft`, the crossed hidden borrows retyped only
    in the contexts at least as dead as `Θ` (`Env.WrapCrossHAtCT`), `Θ` below the forms' context
    `Env.hctx Ξ.thaw Ω` (`hΘ`). -/
theorem Env.OuterFormsCarry.outerWrapAt_oftCT {Ξ Θ : LftCtx} {Ω Ω' : Env} {p : Nat}
    {Q P : PathElems} {c f' : Value} {k : Nat} {T : String} {n : Nat} {h : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {τ_b : BC.Ty} (hk : k < vs.length)
    (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors)
    (hcrossH : Env.WrapCrossHAtCT D Δ Θ Ω vs[k] P c τ_b)
    (hΘ : BC.Ctx.Le Θ (Env.hctx Ξ.thaw Ω)) :
    Env.OuterFormsCarry D Δ L Ξ Ω Ξ Ω' := by
  have hctx : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω :=
    Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha])
      (by cases hw with | base _ _ hΩ => subst hΩ; exact Env.upConstraints_update _ _ _)
  obtain ⟨hrW, hwW⟩ := EnvWrite.wrapAt_insert hk hr hw hrc hwP
  have hbe : (Value.adt T n false h τs (vs.set k f') ηs ζ φ).toBC =
      (Value.adt T n false h τs vs ηs ζ φ).toBC := by
    cases h with
    | none => simp only [Value.toBC]
    | some hd =>
        obtain ⟨αs, x⟩ := hd
        simp only [Value.toBC]
  have hbc : ∀ (G : LftCtx) (Α : BC.LftSet), BC.Subtype D Δ.toBC G Α
      (Value.adt T n false h τs (vs.set k f') ηs ζ φ).toBC
      (Value.adt T n false h τs vs ηs ζ φ).toBC := fun G Α => by
    rw [hbe]
    exact BC.Subtype.refl' _
  have hch : ∀ β, Env.chain Ω β = Env.chain Ω' β :=
    Env.chain_congr_perm (fun x => by rw [hh]) (fun q => by rw [ha])
  have hchain : ∀ {q q' : Path} {α₀ : Lifetime},
      (∀ β, Ω.InsideFoldedHiding q β → Ω'.InsideFoldedHiding q' β) →
      Ω.InsideFoldedHidingChain q α₀ → Ω'.InsideFoldedHidingChain q' α₀ := fun hT hi =>
    Env.InsideFoldedHidingChain.transport (fun η hη => hch _ ▸ hη) hT hi
  intro k' F _ hf
  rw [hctx]
  have hreach : Ω.reach F ⊆ Ω'.reach F :=
    Env.reach_mono_of_anchors subset_rfl fun q hq => by rw [ha]; exact hq
  intro q ℓ α₀ τ_p_0 τ_p w hd hq hex hhid
  have hd₀ : k' + 1 ≤ Ω.frameDepth q.pos := by rwa [hwW.frameDepth_oe2] at hd
  have hhid₀ : α₀ ∈ Ω.hidden := by rwa [hh] at hhid
  rcases EnvWrite.insertBot_back hrW hwW hq with ⟨T', rfl, hx₀, hIFH, -⟩ |
    ⟨hne, w₀, hx₀, hcase⟩
  · exact (hf ((⟨p, Q ++ .field k :: P⟩ : Path) ++ T') ℓ α₀ τ_p_0 τ_p w hd₀ hx₀
      (fun hi => hex (hchain hIFH hi)) hhid₀).imp_right
      fun hz => Finset.union_subset_union subset_rfl hreach hz
  have hex₀ : ¬ Ω.InsideFoldedHidingChain q α₀ := fun hi =>
    hex (hchain (fun β => (hwW.insideFoldedHiding_iff q hne).mpr) hi)
  refine (hf q ℓ α₀ τ_p_0 τ_p w₀ hd₀ hx₀ hex₀ hhid₀).imp (fun ht => ?_)
    fun hz => Finset.union_subset_union subset_rfl hreach hz
  rcases hcase with rfl | ⟨P₂, hπ, hwr⟩
  · exact ht
  obtain ⟨qp, qP⟩ := q
  have hπP : Q ++ .field k :: P = qP ++ .deref :: P₂ := congrArg Path.projs hπ
  have hpos : p = qp := congrArg Path.pos hπ
  subst hpos
  rcases List.append_eq_append_iff.mp hπP with ⟨a', rfl, hfa⟩ | ⟨c', rfl, hdc⟩
  · cases a' with
    | nil => simp at hfa
    | cons e₁ P₁ =>
        simp only [List.cons_append, List.cons.injEq] at hfa
        obtain ⟨rfl, hP⟩ := hfa
        obtain ⟨K', hK', hKr⟩ := EnvRead.split (π₀ := Q) (π₁ := .field k :: P₁) hx₀
        obtain rfl := EnvRead.det hK' hr
        obtain ⟨u, hu, huP⟩ := Read.cons_iff.mp hKr
        simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hu
        subst hu
        exact hcrossH P₁ P₂ ℓ α₀ τ_p_0 τ_p w₀ w hP huP hwr hhid₀ _ hΘ ht
  · cases c' with
    | nil => simp at hdc
    | cons e₁ R =>
        simp only [List.cons_append, List.cons.injEq] at hdc
        obtain ⟨rfl, rfl⟩ := hdc
        obtain ⟨m, hm, hmR⟩ := EnvRead.split (π₀ := qP) (π₁ := .deref :: R) hr
        obtain rfl := EnvRead.det hm hx₀
        obtain ⟨u, hu, huR⟩ := Read.cons_iff.mp hmR
        simp only [Value.childAt, Option.some.injEq] at hu
        subst hu
        obtain ⟨v₁, v₁', hv₁, hw₁, hw₂⟩ := Write.split hwr
        obtain rfl := Read.det hv₁ huR
        obtain rfl := Write.det hw₁ (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP)
        unfold HasType at ht ⊢
        rw [Write.toBC_congr hw₂ huR hbe]
        exact ht

/-- **The outer `⊥`-wrap at depth** (`reports/bc3-atk-call.md` claim 6; round 34): the wrap
    inserts `⊥(some c, τ_b)` over `c` at `Q ++ .field k :: P` (`EnvWrite.wrapAt_insert`). A subject
    below the new `⊥` is the source's one `⊥` shallower (`EnvWrite.insertBot_back`); a subject off
    the wrapped path is the source's; a subject crossed by the wrap inside the field is retyped by
    the crossing fact `hcrossH`, and one crossed above the folded value keeps its BC content, the
    folded value's view being unchanged. The hidden lifetimes and the anchor pairs are kept. -/
theorem Env.OuterFormsCarry.outerWrapAt_oft {Ξ : LftCtx} {Ω Ω' : Env} {p : Nat}
    {Q P : PathElems} {c f' : Value} {k : Nat} {T : String} {n : Nat} {h : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {τ_b : BC.Ty} (hk : k < vs.length)
    (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors)
    (hcrossH : Env.WrapCrossHAt D Δ Ω vs[k] P c τ_b) :
    Env.OuterFormsCarry D Δ L Ξ Ω Ξ Ω' :=
  Env.OuterFormsCarry.outerWrapAt_oftCT hk hr hw hrc hwP hh ha hcrossH.toCT (BC.Ctx.Le.refl _)

/-- **ReorgEnd-SharedBorrow-Kill of a hard shared borrow**: the dead shared borrow is below the
    live one and holds no subject. -/
theorem Env.OuterFormsCarry.shrBorrowKill_oft {Ξ : LftCtx} {Ω Ω' : Env} {π : Path} {ℓ : LoanId}
    {α₀ : Lifetime} {τ₀ : BC.Ty} {α : Option Lifetime} {τ : BC.Ty}
    (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ)) (hd : BC.LftDead (Env.hctx Ξ Ω) α)
    (hw : EnvWrite Ω π (.deadShrBorrow none τ₀ τ none) Ω') (hvw : Env.VariantsWf D Δ Ω) :
    Env.OuterFormsCarry D Δ L Ξ Ω Ξ Ω' := by
  refine Env.OuterFormsCarry.write_oft hr hw (fun _ => by
    simp only [Value.toBC]
    exact .shrBorrow rfl rfl (.deadLe ((Env.hctx_le_thaw Ξ Ω).lftDead hd)) (.reflOld rfl))
    (.inl hvw) ?_
    (fun x => by rw [EnvWrite.hidden_eq hw hr (by simp only [Value.hidden])])
    (hw.anchors_iff_of_folds hr (by simp only [Value.folds]))
  intro T ℓ' α₀' p0 p w' hT
  cases T with
  | nil => cases Read.det hT (.base rfl rfl)
  | cons e T' =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hT
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hc

/-- **The drop of the dead hidden loans**: every subject of the dropped environment is one of the
    source along a corresponding path (`Read.dropDeadHidden_corr`), with the same BC view of its
    content; the folded values above it correspond (`DropCorr.insideFoldedHidingAlong`), and the
    folds are kept. -/
theorem Env.OuterFormsCarry.dropDeadHidden_oft {Ξ : LftCtx} (Ω : Env) :
    Env.OuterFormsCarry D Δ L Ξ Ω Ξ Ω.dropDeadHidden := by
  have hfo := Env.folds_dropDeadHidden Ω
  have hhid := Env.hidden_dropDeadHidden Ω
  have hanc : Ω.dropDeadHidden.anchors = Ω.anchors := by simp only [Env.anchors, hfo]
  have hch : ∀ β, Env.chain Ω β = Env.chain Ω.dropDeadHidden β :=
    Env.chain_congr hhid.symm hanc.symm
  intro k F _ h π' ℓ α₀ τ_p_0 τ_p c hd hr hex hh
  rw [Env.hctx_dropDeadHidden]
  obtain ⟨p, Q⟩ := π'
  obtain ⟨root', hl, hrd⟩ : ∃ r, Ω.dropDeadHidden.lookup p = some r ∧
      Read r Q (.mutBorrow ℓ α₀ none τ_p_0 τ_p c) := by
    cases hr with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  have hget : ∃ b r, Ω.bindings[p]? = some (b, r) ∧ root' = r.dropDeadHidden := by
    simp only [Env.lookup, Env.bindings_dropDeadHidden, List.getElem?_map] at hl
    obtain ⟨⟨b, r⟩, hbr, hroot⟩ := Option.map_eq_some_iff.mp
      (Option.map_map _ _ _ ▸ hl)
    exact ⟨b, r, hbr, by simpa using hroot.symm⟩
  obtain ⟨b, r, hbr, rfl⟩ := hget
  have hlr : Ω.lookup p = some r := by simp [Env.lookup, hbr]
  obtain ⟨Q', u', hr', hcorr, hu⟩ := Read.dropDeadHidden_corr Q hrd
  obtain ⟨c', rfl, hcc⟩ : ∃ c', u' = .mutBorrow ℓ α₀ none τ_p_0 τ_p c' ∧
      c.toBC = c'.toBC := by
    rcases hu with hu | ⟨hu, hx⟩
    · exact ⟨c, hu.symm, rfl⟩
    · cases u' with
      | mutBorrow =>
          simp only [Value.dropDeadHidden, Value.mutBorrow.injEq] at hu
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hu
          exact ⟨_, rfl, Value.toBC_dropDeadHidden _⟩
      | shrLoan vis ℓ' a' w =>
          cases vis with
          | true => simp [Value.dropDeadHidden] at hu
          | false =>
              cases a' with
              | none => exact absurd rfl (hx ℓ' w)
              | some a'' => simp [Value.dropDeadHidden] at hu
      | bot v =>
          cases v with
          | none => simp [Value.dropDeadHidden] at hu
          | some v' => simp [Value.dropDeadHidden] at hu
      | _ => simp [Value.dropDeadHidden] at hu
  have hd₀ : k + 1 ≤ Ω.frameDepth p := by rwa [Env.frameDepth_dropDeadHidden_oft] at hd
  have hex₀ : ¬ Ω.InsideFoldedHidingChain ⟨p, Q'⟩ α₀ := by
    refine fun hi => hex (Env.InsideFoldedHidingChain.transport (fun η hη => hch α₀ ▸ hη)
      (fun β hβ => ?_) hi)
    obtain ⟨v, hlv, hal⟩ := Env.insideFoldedHiding_iff_along_lookup.mp hβ
    change Ω.lookup p = some v at hlv
    rw [hlr, Option.some.injEq] at hlv
    subst hlv
    exact Env.insideFoldedHiding_iff_along_lookup.mpr ⟨_, hl, hcorr.insideFoldedHidingAlong hal⟩
  rcases h ⟨p, Q'⟩ ℓ α₀ τ_p_0 τ_p c' hd₀ (.base hlr hr') hex₀ (by rwa [hhid] at hh) with hf | hf
  · refine .inl ?_
    unfold HasType at hf ⊢
    rw [hcc]
    exact hf
  · exact .inr (by rwa [Env.reach_eq_of_folds_fdc hfo])

/-- The substitution of a thawed context is the thawed substitution. -/
theorem BC.LftCtx.substLifetimesTight_thaw (σ : Lifetime → Lifetime) (Ξ : BC.LftCtx)
    [hc : LftSubstCompat σ Ξ.thaw] :
    BC.LftCtx.substLifetimesTight σ Ξ.thaw = (BC.LftCtx.substLifetimes σ Ξ).thaw := by
  rw [BC.LftCtx.substLifetimesTight_eq hc Ξ.thaw.frozenLive]
  apply BorrowCheck.BC.LftCtx.ext
  · rfl
  · simp [BC.LftCtx.thaw, BorrowCheck.BC.LftCtx.substLifetimes]
  · rfl

/-- **A substitution of lifetimes compatible with the context**, keeping the hidden lifetimes
    apart and fixing the tracked ones: the forms are equivariant (`HasType.substLifetimes`), the
    chain exemption and the frozen escape follow the substitution, and `σ` fixes `F ⊆ L k`. -/
theorem Env.OuterFormsCarry.substCompat_oft {Ξ : LftCtx} {Ω : Env} (σ : Lifetime → Lifetime)
    [hc : LftSubstCompat σ Ξ.thaw] (hsep : LftSubstSep σ Ω.hidden)
    (hfixL : ∀ k, ∀ a ∈ L k, σ a = a) :
    Env.OuterFormsCarry D Δ L Ξ Ω (BC.LftCtx.substLifetimes σ Ξ) (Ω.substLifetimes σ) := by
  obtain ⟨hcW, hleW, -, -⟩ := Env.hctx_subst_of_extend (σ := σ) (Γ := Ξ.thaw) (Ω := Ω)
    ⟨LftSubstCompat.extend_sep (fun c hc => absurd hc List.not_mem_nil) hsep, by
      rw [Env.hidden_substLifetimes]
      exact LftSubstCompat.tight_extend_sep (hc := hc) (ηs := Ω.hidden) (C := [])
        (fun c hc => absurd hc List.not_mem_nil) hsep⟩
    (fun c _ _ hnh hm => by
      rw [Env.hidden_substLifetimes] at hm
      obtain ⟨η, hη, he⟩ := List.mem_map.mp hm
      exact hnh (hsep η hη c.longer he.symm ▸ hη))
  rw [BC.LftCtx.substLifetimesTight_thaw] at hleW
  intro k F hF h π ℓ α₀ τ_p_0 τ_p w hd hr hex hhid
  obtain ⟨v₀, hr₀, hv⟩ := EnvRead.substLifetimes_inv σ hr
  obtain ⟨α₀', α', p0, p, w', rfl, rfl, hα', rfl, rfl, rfl⟩ :=
    Value.substLifetimes_eq_mutBorrow hv
  rw [Option.map_eq_none_iff] at hα'
  subst hα'
  rw [Env.frameDepth_substLifetimes] at hd
  have hhid₀ : α₀' ∈ Ω.hidden := by
    rw [Env.hidden_substLifetimes] at hhid
    obtain ⟨η, hη, he⟩ := List.mem_map.mp hhid
    rw [hsep η hη α₀' he.symm]
    exact hη
  rcases h π ℓ α₀' p0 p w' hd hr₀ (fun hi => hex (hi.substLifetimes σ)) hhid₀ with hf | hf
  · refine .inl ?_
    have h' := HasType.substLifetimes σ (hcompat := hcW) hf
    simp only [Finset.image_empty] at h'
    exact HasType.mono hleW h'
  · refine .inr ?_
    rcases Finset.mem_union.mp hf with hF₀ | hR
    · exact Finset.mem_union_left _ (by rw [hfixL k α₀' (hF hF₀)]; exact hF₀)
    · exact Finset.mem_union_right _
        (Env.reach_substLifetimes_of (fun b hb => by rw [hfixL k b (hF hb)]; exact hb) hR)

private theorem Env.depthAt_expandFn_oft (s : SymbolicId) (c : Bool)
    (U : Finset BC.LftConstraint) : ∀ (es : List EnvElem) (i : Nat),
    Env.depthAt ((Env.mk es U).expandFn s c).elems i = Env.depthAt es i
  | [], _ => rfl
  | .frame :: es, i => by
      have ih := Env.depthAt_expandFn_oft s c U es i
      simp only [Env.expandFn, List.map_cons] at ih ⊢
      simp only [Env.depthAt, ih]
  | .binding _ _ :: _, 0 => rfl
  | .binding _ _ :: es, i + 1 => by
      have ih := Env.depthAt_expandFn_oft s c U es i
      simp only [Env.expandFn, List.map_cons] at ih ⊢
      simp only [Env.depthAt, ih]

/-- **Symbolic expansion** (`Eval-Switch-Symbolic`), as `Env.DeadFormsOuter.expandFn`: a subject
    of the expanded environment is one of the source at the untranslated path, and its form
    follows the expansion (`HasType.expandFn`); the folds are kept. -/
theorem Env.OuterFormsCarry.expandFn_oft {Ξ : LftCtx} {Ω : Env} {s : SymbolicId} {c : Bool}
    (hD : D.WellFormed) (hg : Ω.GuardsAgree s c)
    (hwk : ∀ {π : Path} {v : Value}, EnvRead Ω π v → v.WeakWellFormed D Δ) :
    Env.OuterFormsCarry D Δ L Ξ Ω Ξ (Ω.expandFn s c) := by
  have hA : ∀ p, p ∈ (Ω.expandFn s c).anchors ↔ p ∈ Ω.anchors := fun p => by
    simp only [Env.anchors, Env.folds, Env.expand_bindings, List.flatMap_map, Value.folds_expandFn]
  intro k F _ h π ℓ α₀ τ_p_0 τ_p w hd hr hex hhid
  obtain ⟨π', y, hry, hx, hy, rfl⟩ := EnvRead.of_expand hr
  obtain ⟨τ_p₀_0, τ_p₀, v₀, rfl, rfl, rfl, rfl⟩ := Value.expand_eq_mutBorrow hx.symm hy
  have hd₀ : k + 1 ≤ Ω.frameDepth π'.pos := by
    obtain ⟨es, U⟩ := Ω
    have he := Env.depthAt_expandFn_oft s c U es π'.pos
    unfold Env.frameDepth at hd ⊢
    exact he ▸ hd
  rcases h π' ℓ α₀ τ_p₀_0 τ_p₀ v₀ hd₀ hry (fun hi => hex hi.expandFn)
      (by rwa [Env.hidden_expandFn] at hhid) with hf | hf
  · have hgv : v₀.GuardsAgree s c :=
      hg.read (hry.append (.derefMutBorrow rfl rfl (.base rfl rfl)))
    have hwv : v₀.WeakWellFormed D Δ := hwk (hry.append (.derefMutBorrow rfl rfl (.base rfl rfl)))
    rw [Env.hctx_expandFn]
    exact .inl (HasType.expandFn hD s c hwv hgv hf)
  · exact .inr (Finset.union_subset_union subset_rfl
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mpr hp) hf)

/-- The lift of the closing `jend` keeps what live lifetimes reach: it drops only the anchor
    pairs of dead lifetimes. -/
theorem Env.EndLifetimes.reach_eq {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.EndLifetimes D Γ Ω Ω') {F : Finset Lifetime} (hF : F ⊆ Γ.live) :
    Ω'.reach F = Ω.reach F := by
  have hlive : ∀ x ∈ Ω.hidden, x ∈ (Env.hctx Γ Ω).live :=
    fun x hx => Finset.mem_union_right _ (List.mem_toFinset.mpr hx)
  have hstep : ∀ a b, Env.AnchorStep Ω' a b ↔ Env.AnchorStep Ω a b ∧ a ∈ (Env.hctx Γ Ω).live :=
    fun a b => by simp only [Env.anchorStep_iff, h.mem_anchors]
  have hlast : ∀ {a b}, Relation.TransGen (Env.AnchorStep Ω) a b → b ∈ Ω.hidden := by
    intro a b hab
    cases hab with
    | single hs => exact hs.2
    | tail _ hs => exact hs.2
  have hkey : ∀ {a b}, Relation.TransGen (Env.AnchorStep Ω) a b →
      a ∈ (Env.hctx Γ Ω).live → Relation.TransGen (Env.AnchorStep Ω') a b := by
    intro a b hab
    induction hab with
    | single hs => exact fun ha => .single ((hstep _ _).mpr ⟨hs, ha⟩)
    | tail hab' hs ih => exact fun ha => .tail (ih ha) ((hstep _ _).mpr ⟨hs, hlive _ (hlast hab')⟩)
  ext η
  simp only [Env.mem_reach, Env.Reaches]
  constructor
  · rintro ⟨ζ, hζ, hr⟩
    refine ⟨ζ, hζ, ?_⟩
    induction hr with
    | single hs => exact .single ((hstep _ _).mp hs).1
    | tail _ hs ih => exact .tail ih ((hstep _ _).mp hs).1
  · rintro ⟨ζ, hζ, hr⟩
    exact ⟨ζ, hζ, hkey hr (Finset.mem_union_left _ (hF hζ))⟩

/-- The lift of the closing `jend` keeps `Γ'^Ω` for every context `Γ'` with the live lifetimes of
    the ending one (the proof of `Env.EndLifetimes.hctx_eq`, for the thawed carry context). -/
theorem Env.EndLifetimes.hctx_eq_of_live {D : BC.DeclCtx} {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.EndLifetimes D Γ Ω Ω') (hl : Γ'.live = Γ.live) :
    Env.hctx Γ' Ω' = Env.hctx Γ' Ω := by
  have hh := h.mem_hidden
  have hreach : Ω'.reach Γ'.frozen = Ω.reach Γ'.frozen :=
    Env.EndLifetimes.reach_eq h fun _ hζ => hl ▸ Γ'.frozenLive hζ
  apply BC.LftCtx.ext
  · change Γ'.live ∪ Ω'.hidden.toFinset = Γ'.live ∪ Ω.hidden.toFinset
    congr 1
    ext x
    simp only [List.mem_toFinset, hh]
  · change Γ'.frozen ∪ Ω'.reach Γ'.frozen = Γ'.frozen ∪ Ω.reach Γ'.frozen
    rw [hreach]
  · change (Γ'.constraints ∪ Env.hctxAnchors Γ' Ω') ∪ Env.hctxUp Γ' Ω' =
      (Γ'.constraints ∪ Env.hctxAnchors Γ' Ω) ∪ Env.hctxUp Γ' Ω
    congr 1
    · congr 1
      ext c
      simp only [Env.mem_hctxAnchors, h.mem_anchors, hh, Env.hctx_live, Finset.mem_union,
        List.mem_toFinset, hl]
      tauto
    · ext c
      simp only [Env.mem_hctxUp, h.2.2, hh]

private theorem Env.depthAt_of_frames_oft (U U' : Finset BC.LftConstraint) :
    ∀ (es es' : List EnvElem) (i : Nat),
    (Env.mk es U).frames = (Env.mk es' U').frames → Env.depthAt es' i = Env.depthAt es i
  | [], [], _, _ => rfl
  | [], .frame :: _, _, h => by simp [Env.frames] at h
  | [], .binding _ _ :: _, _, h => by simp [Env.frames] at h
  | .frame :: _, [], _, h => by simp [Env.frames] at h
  | .binding _ _ :: _, [], _, h => by simp [Env.frames] at h
  | .frame :: es, .frame :: es', i, h => by
      simp only [Env.frames, List.map_cons, List.cons.injEq, true_and] at h
      simp only [Env.depthAt, Env.depthAt_of_frames_oft U U' es es' i h]
  | .frame :: _, .binding _ _ :: _, _, h => by simp [Env.frames] at h
  | .binding _ _ :: _, .frame :: _, _, h => by simp [Env.frames] at h
  | .binding _ _ :: _, .binding _ _ :: _, 0, _ => rfl
  | .binding _ _ :: es, .binding _ _ :: es', i + 1, h => by
      simp only [Env.frames, List.map_cons, List.cons.injEq, true_and] at h
      simp only [Env.depthAt, Env.depthAt_of_frames_oft U U' es es' i h]

/-- **The BC `End` transform of the whole environment** (`Reorg-EndLifetimes`' metadata End): a
    subject after it is the End of a subject before it (same loan and initial lifetime, at the same
    path), whose content and promise follow the End (`BC.Subtype.endLifetimesCtx` in the run
    context, in which the ended lifetimes are dead); the End keeps the hidden lifetimes and the
    chain steps (their source is hidden, hence live in `Γ^Ω`), and what the tracked (live)
    lifetimes reach. -/
theorem Env.OuterFormsCarry.endLifetimes_oft {Ξ : LftCtx} {Ω Ω' : Env} {allowDead : Bool}
    (hD : D.WellFormed)
    (hwf : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Env.hctx Ξ Ω) ∅ allowDead)
    (hnone : Ω.noLifetimeFor Ξ) (hend : Env.EndLifetimes D Ξ Ω Ω') (hL : ∀ k, L k ⊆ Ξ.live) :
    Env.OuterFormsCarry D Δ L Ξ Ω Ξ Ω' := by
  have hrel : Env.EndRel D (Env.hctx Ξ Ω) Ω Ω' :=
    let ⟨hfr, hbd, _⟩ := Env.EndLifetimes.iff_hctx.mp hend
    ⟨hfr, hbd⟩
  have hch : ∀ β, ∀ η ∈ Env.chain Ω β, η ∈ Env.chain Ω' β := by
    classical
    intro β η hη
    simp only [Env.chain, Finset.mem_filter, List.mem_toFinset] at hη ⊢
    refine ⟨(hend.mem_hidden η).mpr hη.1, Relation.TransGen.mono (fun a b hab => ?_) _ _ hη.2⟩
    exact ⟨hend.mem_anchors.mpr ⟨hab.1, Finset.mem_union_right _ (List.mem_toFinset.mpr hab.2)⟩,
      (hend.mem_hidden a).mpr hab.2⟩
  intro k F hF h π ℓ α₀ τ_p_0 τ_p w' hd hr hex hhid
  obtain ⟨src, hsrc', hendv⟩ := hrel.read_right hr
  obtain ⟨σ_p_0, σ_p, w, rfl, -, hendp, hendc⟩ := hendv.mutBorrow_right_inv
  have hd₀ : k + 1 ≤ Ω.frameDepth π.pos := by
    obtain ⟨es, U⟩ := Ω
    obtain ⟨es', U'⟩ := Ω'
    unfold Env.frameDepth at hd ⊢
    rwa [Env.depthAt_of_frames_oft U U' es es' π.pos hrel.1] at hd
  rcases h π ℓ α₀ σ_p_0 σ_p w hd₀ hsrc'
      (fun hi => hex (Env.InsideFoldedHidingChain.transport (hch α₀)
        (fun β hβ => hrel.insideFoldedHiding hβ) hi))
      ((hend.mem_hidden α₀).mp hhid) with hf | hf
  · refine .inl ?_
    rw [Env.EndLifetimes.hctx_eq_of_live (Γ' := Ξ.thaw) hend rfl]
    have hn := Env.noLifetimeFor_read hnone hsrc'
    simp only [Value.noLifetimeFor] at hn
    have hv := Env.wellFormed_read_at hwf hsrc'
    have hctx := BC.EndCtx.of_dead (K := Env.hctx Ξ.thaw Ω) (Ξ := Env.hctx Ξ Ω)
      (fun _ hd => (Env.hctx_le_thaw Ξ Ω).lftDead hd)
    have hendw := hendc.toBC_of_noLifetimeFor hn.2.2
    unfold HasType at hf ⊢
    exact BC.Subtype.endLifetimesCtx hD hctx hf (hv.2.2.2.1.weak hD).toBCWF hendw hendp
      hv.2.2.2.2.closed
  · exact .inr (by rwa [Env.EndLifetimes.reach_eq hend (hF.trans (hL k))])

/-- A checked refinement step keeps the anchor pairs (the proof of `DirectRefine.hctx_eq`). -/
theorem _root_.BorrowCheck.LLBCA.DirectRefine.anchors_iff {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : DirectRefine D Δ Γ Ω Ω') (hD : D.WellFormed) :
    ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors := by
  cases h with
  | physical hlook hsub _ _ hcheck hw =>
      rw [hw.root_eq hlook]
      exact Env.anchors_update_iff hlook fun p => by rw [Subtype.anchorList_eq hsub]
  | initial hlook hread _ _ hwrite hcheck hw =>
      rw [hw.root_eq hlook]
      exact Env.anchors_update_iff hlook fun p => (hwrite.anchorList_perm fun r hr => by
        rw [Read.det hr hread]; exact .refl _).mem_iff
  | current hlook hspine _ _ _ hwrite hcheck hw =>
      rw [hw.root_eq hlook]
      exact Env.anchors_update_iff hlook fun p => (hwrite.anchorList_perm fun r hr => by
        rw [Read.det hr hspine.read_target]; exact .refl _).mem_iff
  | cyclic hlook hrel hcheck _ _ _ hw =>
      rw [hw.root_eq hlook]
      obtain ⟨-, -, -, hwfv, -⟩ := id hcheck
      exact Env.anchors_update_iff hlook (hrel.anchorList_iff hD hwfv)

/-- A checked refinement keeps the anchor pairs. -/
theorem _root_.BorrowCheck.LLBCA.Refine.anchors_iff {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : Refine D Δ Γ Ω Ω') (hD : D.WellFormed) :
    ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors := by
  induction h with
  | refl he => rw [he]; exact fun _ => Iff.rfl
  | step hd _ ih => exact fun p => (ih p).trans (hd.anchors_iff hD p)

/-- **The outer forms along a pointwise relation of the roots** keeping the frames, the hidden
    lifetimes and the anchor pairs: every subject of the target is one of the source at the same
    path, with its content's typing transported (`hmb`), and the folded values of the source are
    folded values of the target with the same hidden lists (`hadt`). -/
theorem Env.OuterFormsF.pointwise_oft {K K' : LftCtx} {F : Finset Lifetime} {k : Nat}
    {Ω Ω' : Env} {R : Value → Value → Prop}
    (hfr : Ω.frames = Ω'.frames)
    (hb : ∀ i : Nat, Option.Rel (fun p q : Binder × Value => p.1 = q.1 ∧ R p.2 q.2)
      Ω.bindings[i]? Ω'.bindings[i]?)
    (hmb : ∀ {v v' : Value} {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
      {τ_p_0 τ_p : BC.Ty} {c' : Value}, R v v' →
      Read v' P (.mutBorrow ℓ α₀ none τ_p_0 τ_p c') →
      ∃ c, Read v P (.mutBorrow ℓ α₀ none τ_p_0 τ_p c) ∧
        (HasType D Δ K ∅ c τ_p → HasType D Δ K' ∅ c' τ_p))
    (hadt : ∀ {v v' : Value} {P : PathElems} {T : String} {n : Nat}
      {αs : Option AdtHeader} {τs : List BC.Ty} {cs : List Value}
      {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}, R v v' →
      Read v P (.adt T n false αs τs cs ηs ζ φ) → ηs ≠ [] →
      ∃ (T' : String) (n' : Nat) (αs' : Option AdtHeader) (τs' : List BC.Ty)
        (cs' : List Value) (ζ' : Option Lifetime) (φ' : Bool),
        Read v' P (.adt T' n' false αs' τs' cs' ηs ζ' φ'))
    (hh : ∀ x, x ∈ Ω'.hidden ↔ x ∈ Ω.hidden) (ha : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors)
    (h : Env.OuterFormsF D Δ K F k Ω) : Env.OuterFormsF D Δ K' F k Ω' := by
  have hch : ∀ β, Env.chain Ω β = Env.chain Ω' β :=
    Env.chain_congr_perm (fun x => (hh x).symm) (fun p => (ha p).symm)
  intro π' ℓ α₀ τ_p_0 τ_p w hd hr hex hhid
  obtain ⟨root', hl', hrd'⟩ : ∃ root', Ω'.lookup π'.pos = some root' ∧
      Read root' π'.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) := by
    cases hr with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  obtain ⟨⟨b, u⟩, hq, rfl⟩ := Option.map_eq_some_iff.mp hl'
  have hrel := hb π'.pos
  rw [hq] at hrel
  obtain ⟨⟨b₀, r⟩, hget, hb₀, hR⟩ : ∃ p, Ω.bindings[π'.pos]? = some p ∧ p.1 = b ∧ R p.2 u := by
    revert hrel
    cases Ω.bindings[π'.pos]? with
    | none => intro hrel; cases hrel
    | some p => intro hrel; cases hrel with
      | some hpq => exact ⟨p, rfl, hpq.1, hpq.2⟩
  have hlr : Ω.lookup π'.pos = some r := by simp only [Env.lookup, hget, Option.map_some]
  obtain ⟨c, hrc, hto⟩ := hmb hR hrd'
  have hr₀ : EnvRead Ω π' (.mutBorrow ℓ α₀ none τ_p_0 τ_p c) := .base hlr hrc
  have hd₀ : k ≤ Ω.frameDepth π'.pos := by
    obtain ⟨es, U⟩ := Ω
    obtain ⟨es', U'⟩ := Ω'
    unfold Env.frameDepth at hd ⊢
    rwa [Env.depthAt_of_frames_oft U U' es es' π'.pos hfr] at hd
  have hex₀ : ¬ Ω.InsideFoldedHidingChain π' α₀ := by
    rintro ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hrf, hη⟩
    have hne : ηs ≠ [] := by
      rcases hη with hm | ⟨η, hm, -⟩
      · exact List.ne_nil_of_mem hm
      · exact List.ne_nil_of_mem hm
    cases hrf with
    | base hl hrd =>
        rw [hpos, hlr] at hl
        cases hl
        obtain ⟨T', n', αs', τs', cs', ζ', φ', hrd''⟩ := hadt hR hrd hne
        refine hex ⟨π_f, e, S, T', n', αs', τs', cs', ηs, ζ', φ', hpos, hprojs,
          .base (by rw [hpos]; exact hl') hrd'', ?_⟩
        rwa [← hch α₀]
  rcases h π' ℓ α₀ τ_p_0 τ_p c hd₀ hr₀ hex₀ ((hh α₀).mp hhid) with hf | hf
  · exact .inl (hto hf)
  · exact .inr (Finset.union_subset_union subset_rfl
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (ha p).mpr hp) hf)

/-- **The initial-view preparation of a `match`** (`Env.InitialViews`): the BC views of the
    contents of the mutable borrows are kept, the refinement keeps the frames, the hidden lifetimes
    and the anchor pairs. -/
theorem Env.OuterFormsCarry.initialPreparation_oft {Γ : LftCtx} {Ω Ω' : Env}
    (h : InitialPreparation D Δ Γ Ω Ω') (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Env.OuterFormsCarry D Δ L Γ Ω Γ Ω' := by
  have hD : D.WellFormed := hinv.core.wellFormedAndLive.declsWf
  have ha := h.refinement.anchors_iff hD
  have hctx : Env.hctx Γ.thaw Ω' = Env.hctx Γ.thaw Ω :=
    Env.hctx_congr (fun x => by rw [h.refinement.hidden_eq]) ha h.refinement.upConstraints_eq
  intro _ _ _ hk
  rw [hctx]
  refine Env.OuterFormsF.pointwise_oft (R := LLBCA.InitialViews D Δ (Env.hctx Γ Ω))
    (refine_frames h.refinement).symm h.views ?_ ?_
    (fun x => by rw [h.refinement.hidden_eq]) ha hk
  · intro v v' P ℓ α₀ τ_p_0 τ_p c' hR hr
    obtain ⟨r, hr₀, hrr⟩ := hR.read_back hr
    obtain ⟨c, rfl, hcc⟩ := hrr.mutBorrow_back
    refine ⟨c, hr₀, fun ht => ?_⟩
    unfold HasType at ht ⊢
    rw [hcc.toBC_eq]
    exact ht
  · intro v v' P T n αs τs cs ηs ζ φ hR hr _
    obtain ⟨s, hs, hrs⟩ := hR.read hr
    obtain ⟨ds, rfl, -⟩ := hrs.adt_fwd
    exact ⟨T, n, αs, τs, ds, ζ, φ, hs⟩

/-- **The cyclic preparation of a `match`** (`Env.CyclicRepr`): the contents of the mutable
    borrows only lower, in the step's own context `Γ^Ω`, which the thawed carry context weakens
    (`CyclicRepr.toBC_subtype`, as `Env.CallerKillSteps.cyclicRepr`). -/
theorem Env.OuterFormsCarry.cyclicPreparation_oft {Γ : LftCtx} {Ω Ω' : Env}
    (h : CyclicPreparation D Δ Γ Ω Ω') (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    Env.OuterFormsCarry D Δ L Γ Ω Γ Ω' := by
  have hD : D.WellFormed := hinv.core.wellFormedAndLive.declsWf
  have ha := h.refinement.anchors_iff hD
  have hctx : Env.hctx Γ.thaw Ω' = Env.hctx Γ.thaw Ω :=
    Env.hctx_congr (fun x => by rw [h.refinement.hidden_eq]) ha h.refinement.upConstraints_eq
  let R : Value → Value → Prop := fun v v' => LLBCA.CyclicRepr D Δ (Env.hctx Γ Ω) v v' ∧
    CyclicRepr.OrdinaryBases D Δ (Env.hctx Γ Ω) v v' ∧ v.WellFormed D Δ (Env.hctx Γ Ω) ∅ false
  have hb : ∀ i : Nat, Option.Rel (fun p q : Binder × Value => p.1 = q.1 ∧ R p.2 q.2)
      Ω.bindings[i]? Ω'.bindings[i]? := by
    intro i
    have hr := h.views i
    generalize hget : Ω.bindings[i]? = o at hr ⊢
    generalize hget' : Ω'.bindings[i]? = o' at hr ⊢
    cases hr with
    | none => exact .none
    | @some p q hpq =>
        obtain ⟨b, v⟩ := p
        obtain ⟨b', v'⟩ := q
        have hl : Ω.lookup i = some v := by simp [Env.lookup, hget]
        have hl' : Ω'.lookup i = some v' := by simp [Env.lookup, hget']
        have hwf := hinv.core.wellFormedAndLive.bindingsWf (b, v) (List.mem_of_getElem? hget)
        simp only [Env.consAnonList] at hwf
        exact .some ⟨hpq.1, hpq.2, h.ordinaryBases i v v' hl hl', hwf⟩
  have hderef : ∀ {x c : Value}, x.childAt .deref = some c → Read x [.deref] c :=
    fun hc => Read.cons_iff.mpr ⟨_, hc, .base rfl rfl⟩
  intro _ _ _ hk
  rw [hctx]
  refine Env.OuterFormsF.pointwise_oft (R := R) (refine_frames h.refinement).symm hb ?_ ?_
    (fun x => by rw [h.refinement.hidden_eq]) ha hk
  · intro v v' P ℓ α₀ τ_p_0 τ_p c' hR hr
    obtain ⟨hrel', hob', hwfv⟩ := hR
    obtain ⟨r, hr₀, hrr⟩ := hrel'.read_back hr
    obtain ⟨c, rfl, hcc⟩ := hrr.invert_back
    have hrc : Read v (P ++ [.deref]) c := hr₀.append (hderef rfl)
    have hrc' : Read v' (P ++ [.deref]) c' := hr.append (hderef rfl)
    have hobc := hob'.subread hrc hrc'
    have hwc := (hwfv.read_at hrc hD).weak hD
    refine ⟨c, hr₀, fun ht => ?_⟩
    unfold HasType at ht ⊢
    exact BC.Subtype.trans ((hcc.toBC_subtype hobc hwc).mono (Env.hctx_le_thaw Γ Ω)) ht
  · intro v v' P T n αs τs cs ηs ζ φ hR hr hne
    obtain ⟨hrel', -, hwfv⟩ := hR
    obtain ⟨s, hs, hrs⟩ := hrel'.read hr
    obtain ⟨q', αs', ds, ζ', φ', rfl, hq, -, -⟩ := hrs.invert
    rcases hq with ⟨rfl, rfl⟩ | ⟨-, -, -, T_d, hT, hex⟩
    · exact ⟨T, n, _, τs, ds, ζ', φ', hs⟩
    · exact absurd ((hwfv.read_at hr hD).adt_hidden_nil hT hex) hne

/-- **A write swapping a node for one with the same children** (the lowering runtime steps of
    `Reorg-EndLifetimes` that rewrite a node in place: its current lifetime set to `∅`), the new
    node lowering the BC view, being no subject and the old one no folded value. -/
theorem Env.OuterFormsCarry.swap_oft {Ξ : LftCtx} {Ω Ω' : Env} {π : Path} {n nv : Value}
    (hr : EnvRead Ω π n) (hw : EnvWrite Ω π nv Ω')
    (hc : ∀ e, nv.childAt e = n.childAt e)
    (hnmb : ∀ ℓ α₀ τ_p_0 τ_p w, nv ≠ .mutBorrow ℓ α₀ none τ_p_0 τ_p w)
    (hnadt : ∀ T m αs τs vs ηs ζ φ, n ≠ .adt T m false αs τs vs ηs ζ φ)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α nv.toBC n.toBC)
    (hh : Ω'.hidden = Ω.hidden) (ha : ∀ q, q ∈ Ω'.anchors ↔ q ∈ Ω.anchors)
    (hvw : Env.VariantsWf D Δ Ω) :
    Env.OuterFormsCarry D Δ L Ξ Ω Ξ Ω' := by
  refine Env.OuterFormsCarry.write_oft hr hw hsub (.inl hvw) ?_ (fun x => by rw [hh]) ha
  intro T ℓ α₀ τ_p_0 τ_p w hT
  cases T with
  | nil => exact absurd (Read.det hT (.base rfl rfl)).symm (hnmb ℓ α₀ τ_p_0 τ_p w)
  | cons e T' =>
      obtain ⟨c, hce, hcT⟩ := Read.cons_iff.mp hT
      refine ⟨e :: T', w, Read.cons_iff.mpr ⟨c, (hc e) ▸ hce, hcT⟩, fun _ => BC.Subtype.refl' _, Env.along_of_corr_oft ?_⟩
      intro a e₂ S Tau m αs τs υs ηs ζ φ hS hra
      cases a with
      | nil => exact absurd (Read.det hra (.base rfl rfl)).symm (hnadt Tau m αs τs υs ηs ζ φ)
      | cons e₁ a'' =>
          obtain ⟨c₁, hc₁, hra''⟩ := Read.cons_iff.mp hra
          exact ⟨e₁ :: a'', e₂, S, Tau, m, αs, τs, υs, ζ, φ, hS,
            Read.cons_iff.mpr ⟨c₁, (hc e₁).trans hc₁, hra''⟩⟩

/-- `Env.OuterFormsF.of_cyclicSetsEq_oft` as a carry. -/
theorem Env.OuterFormsCarry.of_cyclicSetsEq_oft {Ξ : LftCtx} {Ω Ω' : Env}
    (heq : Env.CyclicSetsEq Ω Ω') : Env.OuterFormsCarry D Δ L Ξ Ω Ξ Ω' := by
  intro _ _ _ h
  rw [heq.hctx]
  exact h.of_cyclicSetsEq_oft heq

/-- Proof-only: **an in-place lowering write** from `Ω` to `Ω'` (the shape of
    `Env.OuterFormsCarry.swap_oft`): a node swapped for one with the same children, lowering the BC
    view in the thawed carry context, the new node no subject and the old one no folded value, the
    hidden lifetimes and anchor pairs kept. -/
def Env.OuterSwapStep_oft (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : LftCtx) (Ω Ω' : Env) : Prop :=
  ∃ (π : Path) (n nv : Value), EnvRead Ω π n ∧ EnvWrite Ω π nv Ω' ∧
    (∀ e, nv.childAt e = n.childAt e) ∧
    (∀ ℓ α₀ τ_p_0 τ_p w, nv ≠ .mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∧
    (∀ T m αs τs vs ηs ζ φ, n ≠ .adt T m false αs τs vs ηs ζ φ) ∧
    (∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α nv.toBC n.toBC) ∧
    Ω'.hidden = Ω.hidden ∧ (∀ q, q ∈ Ω'.anchors ↔ q ∈ Ω.anchors)

/-- The `LftLe` premises of the writes that end a current lifetime. -/
theorem BC.LftLe.endLft_le {Γ Γ' : BC.LftCtx} (α : Option Lifetime)
    (h : BC.Ctx.Le Γ Γ') : BC.LftLe Γ' (Γ.endLft α) α ∧ BC.LftLe Γ' α (Γ.endLft α) := by
  unfold BC.LftCtx.endLft
  split
  · exact ⟨.deadLe (.emptyDead rfl), .deadLe (h.lftDead ‹_›)⟩
  · exact ⟨.reflOld rfl, .reflOld rfl⟩

/-- An in-place lowering write in the run context `Γ^Ω` keeping the folds below it. -/
theorem Env.OuterSwapStep_oft.mk' {Ξ : LftCtx} {Ω Ω' : Env} {π : Path} {n nv : Value}
    (hr : EnvRead Ω π n) (hw : EnvWrite Ω π nv Ω') (hc : ∀ e, nv.childAt e = n.childAt e)
    (hnmb : ∀ ℓ α₀ τ_p_0 τ_p w, nv ≠ .mutBorrow ℓ α₀ none τ_p_0 τ_p w)
    (hnadt : ∀ T m αs τs vs ηs ζ φ, n ≠ .adt T m false αs τs vs ηs ζ φ)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ Ω) Α nv.toBC n.toBC)
    (hhid : nv.hidden = n.hidden) (hfo : nv.folds = n.folds) :
    Env.OuterSwapStep_oft D Δ Ξ Ω Ω' :=
  ⟨π, n, nv, hr, hw, hc, hnmb, hnadt, fun Α => BC.Subtype.mono (Env.hctx_le_thaw Ξ Ω) (hsub Α),
    EnvWrite.hidden_eq hw hr hhid, hw.anchors_iff_of_folds hr hfo⟩

/-- Proof-only: **the landing obligation of a give-back step**: after the step `Ω → Ω'` whose
    last write lands `nv` at `π`, every subject inside `nv` at a depth `≥ k + 1` has its form in
    the step's thawed context or a frozen escape relative to the tracked `F ⊆ L k`, given the
    carried outer forms of `Ω`. -/
def Env.LandingForms_oft (D : BC.DeclCtx) (Δ : TyVarCtx) (L : Nat → Finset Lifetime)
    (Ξ : LftCtx) (Ω Ω' : Env) (π : Path) (nv : Value) : Prop :=
  ∀ (k : Nat) (F : Finset Lifetime), F ⊆ L k →
    Env.OuterFormsF D Δ (Env.hctx Ξ.thaw Ω) F (k + 1) Ω →
    ∀ (T : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      k + 1 ≤ Ω'.frameDepth π.pos → Read nv T (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
      ¬ Ω'.InsideFoldedHidingChain (π ++ T) α₀ → α₀ ∈ Ω'.hidden →
      HasType D Δ (Env.hctx Ξ.thaw Ω') ∅ w τ_p ∨ α₀ ∈ F ∪ Ω'.reach F

/-- **The landing obligation from the source of the landed value** (round 29, E2,
    `reports/bc3-inv-call.md` §4): every landed dead-viewed subject has its form in the run
    context (`Call.Env.LandingSource_oft.hasType`, from the reorganization invariant of the
    reached state, `hpostT`), whatever its site and whatever content (fold, PMB/CMB, VML,
    `RL(false)`, ARB, ARL, CRL) it lies below. -/
theorem Env.LandingForms_oft.of_source {Ξ : LftCtx} {Ω Ω' : Env} {π : Path} {nv : Value}
    (hpostT : ∃ (Γ₀ : LftCtx) (A₀ : Finset Lifetime) (Ω_r : BC.Env),
      Env.hctx Ξ Ω = Env.hctx (Γ₀.kill A₀) Ω' ∧ Env.ReorgInvariant D Δ Γ₀ A₀ Ω_r Ω')
    (hctx : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω) (hrd : EnvRead Ω' π nv)
    (hsrc : Ω'.curFrame.bindings.length ≤ π.pos →
      Env.LandingSource_oft D Δ (Env.hctx Ξ Ω) nv) :
    Env.LandingForms_oft D Δ L Ξ Ω Ω' π nv := by
  intro k F hF h T ℓ α₀ τ_p_0 τ_p w hd hr hnifhc hh
  have ht := (hsrc (Env.outsideCurFrame_of_depth (le_trans (Nat.le_add_left 1 k) hd))).hasType
    hpostT hrd hr
  rw [hctx]
  exact .inl (HasType.mono (Env.hctx_le_thaw Ξ Ω) ht)

/-! ### The moving rest at P2-K's class G₂ (m212I, m218I; ported m223A)

The ten fields of `Env.ClassKillFormsMovingRest` at the class G₂ of the former row
`OuterTouchOpen.p2kMoving` (residue `Env.OuterFormsCarry.touchOpen_TODO`), given the give-back forms
`Env.GiveBackFormsM44` (proved downstream, `Env.giveBackForms_m44`) and the run fact `outer_frozen`
in the phase start's context (in the state predicate, `ReorgEnd.Checked.outerFramesFrozen_m223A`).
`reports/bc3-wI-m212.md` cp. 3.1, `reports/bc3-wI-m218.md` cp. 1–2. -/

/-- The class of P2-K's moving rest (G₂ at an outer position, with the state facts, off the
    positions of `Env.FormedAtM21`). -/
abbrev Env.G2C_m212I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γs : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω₀ : Env) : Env → Path → Lifetime → Option Lifetime → Prop :=
  Env.AndStateNfrM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) (Env.OuterGateClass (Env.G2Gate Γs Ω₀))
    (Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀))

/-- The state predicate of P2-K's moving rest: reached, with `outer_frozen` in the phase start's
    context (m212's `hOF`), a phase source, the state facts. -/
abbrev Env.G2R_m223A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γs : BC.LftCtx) (Alpha : Finset Lifetime)
    (Ω₀ : Env) : Env → Prop :=
  fun s => (ReorgEnd.KSReach D Δ Γs Alpha Ω₀ s ∧ Env.OuterFramesFrozen (Env.hctx Γs Ω₀) s) ∧
    Env.PhaseSrcM6 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s ∧
    Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s

/-- The view of a G₂ member is not frozen in the phase context. -/
theorem Env.G2Gate.view_notFrozen_m212I {Γs : BC.LftCtx} {Alpha : Finset Lifetime} {Ω₀ : Env}
    {α₀ a : Lifetime} (h : Env.G2Gate Γs Ω₀ α₀ a) :
    a ∉ (Env.hctx (Γs.kill Alpha) Ω₀).frozen := by
  classical
  obtain ⟨-, hah, haf⟩ := h
  intro hm
  rcases Finset.mem_union.mp hm with hm | hm
  · exact haf (And.left (Finset.mem_filter.mp hm))
  · exact hah (Env.frz_subset_hidden _ _ hm)

/-- **A G₂ member of a written value is in the give-back slice** `Env.GBSliceM44`. -/
theorem Env.G2C_m212I.gbSlice {Γs : BC.LftCtx} {Alpha : Finset Lifetime} {Ω₀ s t : Env}
    {π_w : Path} {nv : Value} {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hs : Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s)
    (hr : Read nv S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hc : Env.G2C_m212I D Δ Γs Alpha Ω₀ t (π_w ++ S) α₀ α) :
    Env.GBSliceM44 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s t π_w nv S := by
  obtain ⟨⟨hout, a, rfl, hg⟩, ht, -⟩ := hc
  exact ⟨hs, ht, hout, ℓ, α₀, some a, τ_p_0, τ_p, w, hr,
    .inr ⟨a, rfl, Env.G2Gate.view_notFrozen_m212I hg⟩⟩

/-- **No G₂ member is visible in an outer frame** of a state whose outer frames are frozen in the
    phase start's context: its view would be frozen at the start or hidden there. -/
theorem Env.G2_visible_false_m212I {Γs : BC.LftCtx} {Ω₀ s : Env}
    (hOF : Env.OuterFramesFrozen (Env.hctx Γs Ω₀) s) {ρ : Path} {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead s ρ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w))
    (hout : s.OutsideCurFrame ρ) (hvis : s.VisiblePath ρ) (hg : Env.G2Gate Γs Ω₀ α₀ a) :
    False := by
  obtain ⟨x, root, hget, hva⟩ := hvis
  obtain ⟨b, root', hb, hrd⟩ := EnvRead.iff_bindings.mp hr
  rw [hget] at hb
  cases hb
  have hmem : (BC.Binder.named x, root) ∈ s.outFrames.bindings :=
    Env.mem_outFrames_bindings_iff.mpr ⟨ρ.pos, hout, hget⟩
  have ha : a ∈ root.toBC.lifetimes :=
    Read.toBC_lifetimes_subset hrd hva (by
      simp [Value.toBC, BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
  have hf := hOF x root hmem (Finset.mem_union_left _ ha)
  obtain ⟨-, hah, haf⟩ := hg
  rcases Finset.mem_union.mp hf with hf | hf
  · exact haf hf
  · exact hah (Env.frz_subset_hidden _ _ hf)

/-- **The transfer of a source member's form** (the three in-place moving rules MB-Cyclic,
    PMB-Cyclic, RB-Cyclic): a member of the moved content that is in G₂ at the target and was
    neither a non-visible G₂ member nor fold-sealed at the source was at a position of
    `Env.FormedAtM21` of the source — its form is the source's — since it cannot have been
    visible there. -/
theorem Env.G2_transfer_m212I {Γs : BC.LftCtx} {Alpha : Finset Lifetime} {Ω₀ s t : Env}
    {ρ_s ρ_t : Path} (hOF : Env.OuterFramesFrozen (Env.hctx Γs Ω₀) s)
    (hs : Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s)
    (hpos : ρ_s.pos = ρ_t.pos)
    (hlen : t.curFrame.bindings.length = s.curFrame.bindings.length)
    {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {σ_0 σ : BC.Ty} {w : Value}
    (hr : EnvRead s ρ_s (.mutBorrow ℓ β₀ β σ_0 σ w))
    (hC : Env.G2C_m212I D Δ Γs Alpha Ω₀ t ρ_t β₀ β)
    (hn : ¬ (((¬ s.VisiblePath ρ_s ∨ False) ∧ Env.G2C_m212I D Δ Γs Alpha Ω₀ s ρ_s β₀ β) ∨
      Env.FoldSealAtM18 D s ρ_s)) :
    HasType D Δ ((Env.hctx (Γs.kill Alpha) Ω₀).killOpt β) ∅ w σ := by
  by_cases hfr : Env.FormedAtM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) s ρ_s
  · exact hs.formedKill_m21 hfr hr
  · exfalso
    obtain ⟨⟨hout, a, rfl, hg⟩, -, -⟩ := hC
    have houts : s.OutsideCurFrame ρ_s := by
      unfold Env.OutsideCurFrame at hout ⊢
      omega
    have hCs : Env.G2C_m212I D Δ Γs Alpha Ω₀ s ρ_s β₀ (some a) :=
      ⟨⟨houts, a, rfl, hg⟩, hs, hfr⟩
    have hvis : s.VisiblePath ρ_s := by
      by_contra h
      exact hn (.inl ⟨.inl h, hCs⟩)
    exact Env.G2_visible_false_m212I hOF hr houts hvis hg

/- m231B: the three give-back twins of m218I (`Env.GBSliceM44.cyclicMutBorrow_m218I`,
   `…cyclicResBorrow_m218I`, `…resBorrowActivate_m218I`) and `Env.hidden_two_writes_m218I` moved to
   `Core/FksExit.lean` (namespace `Call` kept), for Route K's rest at `hRKA`'s class. -/

/-- **P2-K's moving rest at the class G₂** (m212I's seven fields, m218I's three; m223A): the ten
    fields of `Env.ClassKillFormsMovingRest` at G₂, given the give-back forms. The four give-backs
    and the two cyclic activations are vacuous or the give-back twins: every G₂ member of the
    written value is on the give-back slice (outer position, a view not frozen in the phase
    context); the three in-place conversions transfer the source's form (`Env.G2_transfer_m212I`,
    with `outer_frozen` in the phase start's context from the state predicate); the activation
    of a reserved borrow is `Env.GBSliceM44.resBorrowActivate_m218I` for every landed member. -/
theorem Env.ClassKillFormsMovingRest.g2_m223A {Γs : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω₀ : Env} (hG : Env.GiveBackFormsM44 D Δ) :
    Env.ClassKillFormsMovingRest D Δ (Env.hctx (Γs.kill Alpha) Ω₀) (fun _ => False)
      (Env.G2C_m212I D Δ Γs Alpha Ω₀) (Env.G2R_m223A D Δ Γs Alpha Ω₀) := by
  refine { mutBorrowKill := ?_, virtualMutLoan := ?_, mutBorrowCyclic := ?_,
           pinnedMutBorrowKill := ?_, pinnedMutBorrowCyclic := ?_, cyclicMutBorrow := ?_,
           resBorrowActivate := ?_, resBorrowCyclic := ?_, cyclicResBorrow := ?_,
           cyclicResBorrowMutReturn := ?_ }
  · -- mutBorrowKill: every G₂ member is on the give-back slice
    intro s Ω₁ t π_b π_l vis_l ℓ α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v_f Α_l _ _ hR _ _ _ _ _ _ _
      _ _ S_t ℓ' β₀ β σ_0 σ w' hnP hr _ hc _
    exact absurd (.inr (Env.G2C_m212I.gbSlice hR.2.2 hr hc)) hnP
  · -- virtualMutLoan
    intro s t π_l α₀ α α' v v_f τ_f τs Α_l _ _ hR _ _ _ _ _ _ S_t ℓ' β₀ β σ_0 σ w' hnP hr _ hc _
    exact absurd (Env.G2C_m212I.gbSlice hR.2.2 hr hc) hnP
  · -- mutBorrowCyclic: the source's form
    intro s t π_b π_l vis_l ℓ Α_c α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v'_c _ _ hR _ hrb _ _ _ _
      hw S ℓ' β₀ β σ_0 σ w hrS hC hn
    exact Env.G2_transfer_m212I (ρ_s := π_b ++ (PathElem.deref :: S))
      (ρ_t := π_b ++ (PathElem.cycle :: S)) hR.1.2 hR.2.2 rfl
      hw.curFrame_bindings_length (hrb.append (Read.cons_iff.mpr ⟨v_c, rfl, hrS⟩)) hC hn
  · -- pinnedMutBorrowKill
    intro s Ω₁ t π_b π_l vis_l ℓ α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v_f Α_l _ _ hR _ _ _ _
      _ _ _ _ _ S_t ℓ' β₀ β' σ_0 σ w' hnP hr _ hc _
    exact absurd (.inr (Env.G2C_m212I.gbSlice hR.2.2 hr hc)) hnP
  · -- pinnedMutBorrowCyclic
    intro s t π_b π_l vis_l ℓ Α_c α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v'_c _ _ hR _ hrb _ _
      _ _ hw S ℓ' β₀ β' σ_0 σ w hrS hC hn
    exact Env.G2_transfer_m212I (ρ_s := π_b ++ (PathElem.deref :: S))
      (ρ_t := π_b ++ (PathElem.cycle :: S)) hR.1.2 hR.2.2 rfl
      hw.curFrame_bindings_length (hrb.append (Read.cons_iff.mpr ⟨v_c, rfl, hrS⟩)) hC hn
  · -- cyclicMutBorrow: the give-back twin into an escaped cycle entry
    intro s Ω₁ t π_b π_l vis_l ℓ Α_c α_l β τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c v_f Α_l hwf hΞ hR _ hrb
      hrl hdisj hw₁ hseq hw₂ S_t ℓ' β₀ β' σ_0 σ w' _ hr _ hc _
    have hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden :=
      Env.hidden_two_writes_m218I hrb hw₁ ((hw₁.read_disjoint hdisj).mpr hrl) hw₂ (by
        cases vis_l with | false | true => simp [Value.hidden, hseq.hidden_eq])
    exact Env.GBSliceM44.cyclicMutBorrow_m218I hG hwf hΞ hrb hrl hdisj hw₁ hseq
      hw₂ hhid (Env.G2C_m212I.gbSlice hR.2.2 hr hc) hr
  · -- resBorrowActivate: every landed member, under the field's two premises on `nl`
    intro s Ω₁ t π_l π_b res_l res_b vis ℓ α₀ α_b β₀ α_l β_b β_l τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b
      τ_s_l τ_s_b v_c v_p Α_b nl _ hΞ hR _ hrl hrb hα₀ hdisj hseq _ hnlw heq hnlH hnlh hw₁ hw₂
      S_t ℓ' β₀' β' σ_0 σ w' _ hr _ hc _
    have hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden :=
      Env.hidden_two_writes_m218I hrl hw₁ ((hw₁.read_disjoint hdisj).mpr hrb) hw₂ (by
        cases res_b with
        | false | true => simp [Value.hidden, hseq.hidden_eq, hnlh])
    exact Env.GBSliceM44.resBorrowActivate_m218I hG hΞ hrl hrb hα₀ hdisj hseq heq hnlw
      hnlH hw₁ hw₂ hhid (Env.G2C_m212I.gbSlice hR.2.2 hr hc) hr
  · -- resBorrowCyclic: the source's form
    intro s t π_l nv _ _ hR _ _ hw oldL v_c hro hch S_t S ℓ' β₀ β σ_0 σ w hrS _ hC hn
    exact Env.G2_transfer_m212I (ρ_s := π_l ++ (PathElem.loan :: S))
      (ρ_t := π_l ++ S_t) hR.1.2 hR.2.2 rfl
      hw.curFrame_bindings_length (hro.append (Read.cons_iff.mpr ⟨v_c, hch, hrS⟩)) hC hn
  · -- cyclicResBorrow: the give-back twin into an escaped cycle entry
    intro s Ω₁ t π_l π_b vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c v_p Α_b _ _ hR _ hrl hrb
      hdisj hseq hw₁ hw₂ S_t ℓ' β₀' β' σ_0 σ w' _ hr _ hc _
    have hhid : ∀ a, a ∈ s.hidden → a ∈ t.hidden :=
      Env.hidden_two_writes_m218I hrl hw₁ ((hw₁.read_disjoint hdisj).mpr hrb) hw₂ (by
        simp [Value.hidden, hseq.hidden_eq])
    exact Env.GBSliceM44.cyclicResBorrow_m218I hG hrl hrb hdisj hseq hw₁ hw₂
      hhid (Env.G2C_m212I.gbSlice hR.2.2 hr hc) hr
  · -- cyclicResBorrowMutReturn
    intro s t π_l vis ℓ Α_c β₀ β_l τ_f τs v_c v_p v_f Α_l _ _ hR _ _ _ _ _ S_t ℓ' β₀' β σ_0 σ w'
      hnP hr _ hc _
    exact absurd (Env.G2C_m212I.gbSlice hR.2.2 hr hc) hnP

/-- Proof-only: **the open obligations of the outer forms across the steps touching a caller
    frame** (`Env.OuterFormsCarry.touchOpen_TODO`), indexed by the proposition each one owes:
    ReorgEnd-MutableBorrow-Keep at a hidden **protected** `α₀` below a typed container
    (`mbKeepProt`) owes the form, `outerWrapAtUnc` the carry (discharged, round 34:
    `Env.OuterFormsCarry.outerWrapAt_oft`; the row stays for its producer in
    `TrackedUncrossable.lean`). (Round 41: the row `walkCrossH`, unused, is deleted. The
    round-30 row `srcPhase` is gone, round 32: the
    cleanup run is a `ReorgEnd.CheckedAt` trace, which records the run's own invariant at each
    step source; the round-33 rows `landingOpen` and `resBorrowSourceForm` are gone, round 34:
    `Call.Env.GiveBackOpen_oft.evidence_ce`, `BCValueEndableSource.resBorrowNoneForm_rbk`.)
    The hypotheses are those of the constructors of `Env.OuterTouchStep`, with, at MB-Keep, its
    own premises. -/
inductive Env.OuterTouchOpen (D : BC.DeclCtx) (Δ : TyVarCtx) (L : Nat → Finset Lifetime) :
    Prop → Prop where
  /- Round m223A: the row `p2kMoving` (P2-K's moving rest at the class G₂) is deleted — proved,
     `Env.ClassKillFormsMovingRest.g2_m223A`, given the give-back forms, which `endStep` now
     carries (`Env.SlotFormsM10`, proved downstream: `Env.slotForms_m44`). -/
  /-- An outer ⊥-wrap at depth with no crossing fact for the tracked lifetimes (the walk of
      `Env.PostWrapStep` under P3, `Env.TrackedUncrossable`, `reports/bc3-w1-r17.md` part 2;
      the fold pass's own WRAP): P3 makes the crossed borrows untracked by the kill-steps; the
      outer forms' hidden subjects crossed are retyped by `hcrossH` (round 28). -/
  | outerWrapAtUnc {Ξ : LftCtx} {Ω Ω' : Env} {p : Nat} {Q P : PathElems} {c f' : Value}
      {k : Nat} {T : String} {n : Nat} {h : Option AdtHeader}
      {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
      {τ_b : BC.Ty} (hD : D.WellFormed) (hk : k < vs.length)
      (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
      (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) Ω')
      (hwfv : vs[k].WeakWellFormed D Δ) (hP : vs[k].BoxBorrowAlong P) (hrc : Read vs[k] P c)
      (hwP : Write vs[k] P (.bot (some c) τ_b) f')
      (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors)
      (hcrossH : Env.WrapCrossHAt D Δ Ω vs[k] P c τ_b) :
      Env.OuterTouchOpen D Δ L (Env.OuterFormsCarry D Δ L Ξ Ω Ξ Ω')

/-- **A landing End step carries the outer forms**, given its landing obligation
    (`Env.OuterFormsF.land_ofc`, in the step's thawed context, which the step keeps). -/
theorem Env.OuterFormsCarry.land_oft {Ξ : LftCtx} {Ω Ω₁ Ω' : Env} {π : Path} {n nv : Value}
    (hback : ∀ (q : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w₁ : Value),
      EnvRead Ω₁ q (.mutBorrow ℓ α₀ none τ_p_0 τ_p w₁) →
      ∃ w₀, EnvRead Ω q (.mutBorrow ℓ α₀ none τ_p_0 τ_p w₀) ∧
        (∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α w₁.toBC w₀.toBC) ∧
        ∀ β, Ω.InsideFoldedHiding q β → Ω₁.InsideFoldedHiding q β)
    (hdepth : ∀ i, Ω₁.frameDepth i = Ω.frameDepth i)
    (hr : EnvRead Ω₁ π n) (hw : EnvWrite Ω₁ π nv Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α nv.toBC n.toBC)
    (hland : Env.LandingForms_oft D Δ L Ξ Ω Ω' π nv)
    (hh : ∀ x, x ∈ Ω'.hidden ↔ x ∈ Ω.hidden) (ha : ∀ q, q ∈ Ω'.anchors ↔ q ∈ Ω.anchors)
    (hctx : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω) (hvw₁ : Env.VariantsWf D Δ Ω₁) :
    Env.OuterFormsCarry D Δ L Ξ Ω Ξ Ω' := by
  intro k F hF h
  have hl := hland k F hF h
  rw [hctx] at hl ⊢
  exact Env.OuterFormsF.land_ofc hback hdepth hr hw hsub hvw₁ hl hh ha (BC.Ctx.Le.refl _) h

/-- An in-place lowering write carries the outer forms (`Env.OuterFormsCarry.swap_oft`). -/
theorem Env.OuterFormsCarry.of_swapStep_oft {Ξ : LftCtx} {Ω Ω' : Env}
    (hvw : Env.VariantsWf D Δ Ω) (hs : Env.OuterSwapStep_oft D Δ Ξ Ω Ω') :
    Env.OuterFormsCarry D Δ L Ξ Ω Ξ Ω' := by
  obtain ⟨π, n, nv, hr, hw, hc, hnmb, hnadt, hsub, hh, ha⟩ := hs
  exact Env.OuterFormsCarry.swap_oft hr hw hc hnmb hnadt hsub hh ha hvw

/-- TODO(selfref): **the open obligations of the outer forms across the steps touching a caller
    frame** (`Env.OuterTouchOpen`; rounds 14 and 16, `reports/bc3-w1-r14.md`,
    `reports/bc3-w1-r16.md`). Verdicts:
    * `p2kMoving` (round 55; **proved and deleted**, round m223A:
      `Env.ClassKillFormsMovingRest.g2_m223A` from the give-back forms carried by `endStep`, with
      `outer_frozen` in the phase start's context threaded into the state predicate). For the
      record: the landed forms of the moving steps for P2-K's class G₂, the
      shared residue `hmove` of `ReorgEnd.p2kForms_run_m6`, asked off the ORC slots
      (`Env.ClassKillFormsMovingRest` at `KSReach ∧ PhaseSrcM6`, rounds m6/m9; the slots' forms
      are `Env.orcSlotForms_m9`; m21: with the run states' facts `Env.StateFactsM21`, off
      `Env.FormedAtM21`; m30: whose fold seal runs through loans, `Env.FoldSealAtM30`, so the
      landings into a fold's loans and L6 at CyclicReservedBorrow inside a fold are excluded
      when the declared node is `&β mut(X | X)`). It
      replaces the row `mbKeepProt`, now proved from it (`ReorgEnd.tcK_mbKeepProt_oft`); the
      former verdict, for the record: `mbKeepProt` (ReorgEnd-MutableBorrow-Keep at a caller
      borrow whose hidden initial lifetime is **protected** at the phase start; narrowed round
      28): only the kept borrow **below a
      typed container**; the kill-step and `var` cases and the visible case (vacuous: the view is
      a frozen BC lifetime of a caller binding, live in the run) are proved in `touch_TODO`
      without the protection premise. It splits (`reports/bc3-inv-call.md` §3.3): (P1) `α₀`
      loses its protection in this End: wired (round 34) to `ReorgEnd.TckResidual`'s first
      disjunct (`ReorgEnd.tcK_mbKeepLost_oft`, through `ReorgEnd.tckResidual_of_trace`); the row
      now holds only (P2) `α₀` stays protected (`hpk`): **UNKNOWN,
      leaning TRUE** (`reports/bc3-atk-call.md` P2: BC never lets a live view `a ≤ α₀` coexist
      with the hiding of `α₀`, so the view comes from a give-back into an outer `⊥`-slot, whose
      content is `Forgettable` at the give-back, a kill-step carried kill-monotonically to the
      MB-Keep; the residual risk is a dead-left subtyping on a lifetime hidden at the MB-Keep, no
      shape found). Not mechanised (round 34, `reports/bc3-w1-r34.md` part 2): no invariant
      carries the form, or the typing of the container content, at a protected hidden `α₀`
      (`frozen_kill_steps` covers `hidden \ prot` only; `outer_revealed_covered` excludes
      mutable borrows);
    * `outerWrapAtUnc` (and the former row `outerWrapAt`; round 28: with `hcrossH`, the crossing
      fact of the crossed dead hidden-`α₀` borrows, `Call.Env.WrapCrossHAt`): **proved**, round 34
      (`Env.OuterFormsCarry.outerWrapAt_oft`; `reports/bc3-atk-call.md` claim 6): subjects inside
      `c` stay subjects below the new `⊥` with the same content and depth, the crossed ones inside
      the field are retyped by `hcrossH`, those crossed above the folded value keep their BC
      content, the others are off the written path, and the hidden lifetimes and anchors are
      kept. Without `hcrossH` they were FALSE as stated (claim 4, `AtkCallWrapScratch`). -/
theorem Env.OuterFormsCarry.touchOpen_TODO {P : Prop} (h : Env.OuterTouchOpen D Δ L P) : P := by
  cases h with
  | outerWrapAtUnc _ hk hr hw _ _ hrc hwP hh ha hcrossH =>
      exact Env.OuterFormsCarry.outerWrapAt_oft hk hr hw hrc hwP hh ha hcrossH

/-- **The form at an MB-Keep step whose initial lifetime is hidden at the phase start** ((P2),
    `reports/bc3-inv-mbkeep.md` §1.2; since round m278B with no protection premise — m274I's
    `ReorgEnd.tcK_mbKeepW_oft_m274I`, P2-K-W: protected after the kill or not, inside the chain
    folds or not): the kept borrow is in P2-K's class G₂ at the phase start — its view `a` dies in
    this End, so it is neither hidden nor frozen — so P2-K's kill-step at `a` along the phase (`ReorgEnd.p2kFormsRest_run_m21`, given the landed forms off the ORC slots
    — `Env.ClassKillFormsMovingRest.g2_m223A`, m223A — the ORC slots of K4 and K-C and the
    give-back forms by `hSl`, proved downstream: `Env.slotForms_m44`) is the form. -/
theorem ReorgEnd.tcK_mbKeepProt_oft {Γs : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω₀ Ω_b Ω_f : Env} {Ω'_r : BC.Env}
    (hinv₀ : Env.SimInvariant D Δ Γs [] Ω₀)
    (hbatch : ShrEnvEnd (Env.hctx (Γs.kill Alpha) Ω₀) Ω₀ Ω_b)
    (hpre : ReorgEnd.Checked D Δ (Env.hctx (Γs.kill Alpha) Ω₀) Ω_b Ω)
    (hpost : ReorgEnd.Checked D Δ (Env.hctx (Γs.kill Alpha) Ω₀) Ω Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γs Alpha Ω'_r Ω_f)
    {π : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p v_c)) (hnv : ¬ Ω.VisiblePath π)
    (hdep : 1 ≤ Ω.frameDepth π.pos) (hh : α₀ ∈ Ω₀.hidden)
    (hd : BC.LftDead (Env.hctx (Γs.kill Alpha) Ω) (some a))
    (hSl : Env.SlotFormsM10 D Δ) :
    HasType D Δ (Env.hctx (Γs.kill Alpha) Ω) ∅ v_c τ_p := by
  have htr : ReorgEnd D Δ (Env.hctx (Γs.kill Alpha) Ω₀) Ω₀ Ω :=
    (ShrEnvEnd.toReorgEnd' (D := D) (Δ := Δ) hbatch).trans hpre.toReorgEnd
  have hF : ∀ {x : Env}, ReorgEnd.Checked D Δ (Env.hctx (Γs.kill Alpha) Ω₀) Ω_b x →
      ReorgEnd.Checked D Δ (Env.hctx (Γs.kill Alpha) Ω₀) x Ω →
      Env.StateFactsM21 D Δ (Env.hctx (Γs.kill Alpha) Ω₀) x := fun h₀ hx =>
    ReorgEnd.Checked.stateFactsM44 hinv₀ hbatch h₀ (hx.trans hpost) hinvf
  have hK : Env.hctx (Γs.kill Alpha) Ω = Env.hctx (Γs.kill Alpha) Ω₀ :=
    ReorgEnd.hctx_eq (D := D) (Δ := Δ) htr
  have hanot : a ∉ (Γs.kill Alpha).live := fun h =>
    hd.not_live ((Env.hctx_live_mem_iff _ Ω a).2 (.inl h))
  have hah : a ∉ Ω₀.hidden := fun h =>
    hd.not_live ((Env.hctx_live_mem_iff _ Ω a).2 (.inr ((ReorgEnd.hidden_iff_oe2 htr a).2 h)))
  have haf : a ∉ Γs.frozen := fun h => hanot (hinvf.group.frozen_live h)
  have hgate : Env.G2Gate Γs Ω₀ α₀ a :=
    ⟨List.mem_toFinset.mpr hh, fun h => hah (List.mem_toFinset.mp h), haf⟩
  have h := ReorgEnd.p2kFormsRest_run_m21 hinv₀ hinvf.group
    (fun c hc => hinvf.upWf.2 c ((ReorgEnd.upConstraints_eq (htr.trans hpost.toReorgEnd)).symm ▸ hc))
    hbatch hpre hF hSl
    (Env.ClassKillFormsMovingRest.g2_m223A hSl.2.2)
    π ℓ α₀ (some a) τ_p_0 τ_p v_c hr (.inl hnv)
    ⟨Env.outsideCurFrame_of_depth hdep, a, rfl, hgate⟩
  rw [← hK, BC.LftCtx.kill_eq_of_dead hd] at h
  exact h

/-- **TC-K at an MB-Keep step whose hidden initial lifetime loses its protection** in this End
    ((P1), `reports/bc3-inv-call.md` §3.3; round 34): `α₀` protected at the phase start but not
    after the kill is the hidden disjunct of `ReorgEnd.TckResidual`
    (`ReorgEnd.tckResidual_of_trace`), whose clauses (`Env.EstClauses`) give the live form at the
    dead view. -/
theorem ReorgEnd.tcK_mbKeepLost_oft {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω Ω_b u Ω_f : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hpre : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b u)
    (hpost : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) u Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f) (hSl : Env.SlotFormsM10 D Δ)
    (hG19 : ReorgEnd.G19RunIfHard_m384A D Δ Γ Alpha Ω)
    {π : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead u π (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hnv : ¬ u.VisiblePath π)
    (hbtc : u.BelowTypedContainer π ℓ α₀ (some a) τ_p_0 τ_p w)
    (hh : α₀ ∈ Ω.hidden) (hp : α₀ ∈ Env.prot Γ Ω) (hpk : α₀ ∉ Env.prot (Γ.kill Alpha) u)
    (hnc : ¬ u.InsideFoldedHidingChain π α₀)
    (hd : BC.LftDead (Env.hctx (Γ.kill Alpha) u) (some a)) :
    HasType D Δ (Env.hctx (Γ.kill Alpha) u) ∅ w τ_p := by
  have htr : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω u :=
    (ShrEnvEnd.toReorgEnd' hbatch).trans hpre.toReorgEnd
  have hK : Env.hctx (Γ.kill Alpha) u = Env.hctx (Γ.kill Alpha) Ω :=
    ReorgEnd.hctx_eq (D := D) (Δ := Δ) htr
  rw [hK] at hd ⊢
  have hhu : α₀ ∈ u.hidden := (ReorgEnd.hidden_iff htr α₀).mpr hh
  have h := ReorgEnd.tckResidual_of_trace hinv hbatch (Relation.ReflTransGen.trans hpre hpost)
    hinvf hSl hG19 (Env.endableRootPos D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω)
    (fun hm he => Env.mem_endableRootPos hm he) (fun _ h => h) u Ω.hidden hpre hpost
    (fun _ => Iff.rfl) π ℓ α₀ (some a) τ_p_0 τ_p w hr hnv hbtc
    (.inl ⟨Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hhu, fun hm =>
      (Finset.mem_sdiff.mp hm).2 (Finset.mem_sdiff.mpr ⟨hp, hpk⟩)⟩, hnc⟩)
    (fun _ _ _ => .inl ⟨by simp, some α₀, fun hd' => by
      cases hd' with
      | emptyDead hα_eq => cases hα_eq
      | dead hα_eq hn => cases hα_eq; exact hn ((Env.hctx_live_mem_iff _ _ _).2 (.inr hh)), .reflOld rfl⟩)
  /- round m309A: `h.1` is `Env.EstClauses` (the residual concludes `Env.EstClausesV_m303I`) -/
  exact h.1.1 (.inr ⟨hd, (Env.hctx_live_mem_iff _ _ _).2 (.inr hh)⟩)

/-- **The outer forms across the steps touching a caller frame** (round 13,
    `reports/bc3-w1-r13.md` Checkpoint 4; round 14, `reports/bc3-w1-r14.md`): the
    `Env.OuterFormsCarry` field of `Env.KillCarry` at the producers whose step may change a caller
    subject, one case per constructor of `Env.OuterTouchStep`; it serves R-RET-FRZ. Only the
    subjects with a **hidden** initial lifetime are carried (`Env.OuterFormsF`). The open cases
    are `Env.OuterFormsCarry.touchOpen_TODO` (MB-Keep at a hidden protected `α₀`); the outer
    `⊥`-wrap at depth is `Env.OuterFormsCarry.outerWrapAt_oft` (round 34); the landed subjects of
    the give-backs have their forms by
    `Env.LandingForms_oft.of_source` from `endStep`'s `hland` (round 30). Every other case is proved here, including
    MB-Keep at an unprotected `α₀` (`Env.OuterFormsCarry.mbKeep_oft`, `ReorgEnd.tcK_mbKeep`):
    one write keeping the subjects
    (`Env.OuterFormsF.write_ofc`: `pin`, `outerWrap`, `hiddenWrap`, `shrBorrowKill`, the in-place
    lowerings of `endStep` (`Env.OuterFormsCarry.swap_oft`) and the cyclic conversions
    (`Value.cyclicConvert_back`, `Value.resCyc_core_oft`)), the give-backs up to their landing
    obligation (`Env.OuterFormsF.land_ofc`), `cyclicSetsEq` (and `endStep`'s
    `enlargeCyclicSets`), `dropDeadHidden`, `expandFn`, `substCompat`, `endLifetimes`, and the two
    preparations. (Its name is kept for its consumers; it is closed
    except through `touchOpen_TODO`.) -/
theorem Env.OuterFormsCarry.touch_TODO {Ξ Ξ' : LftCtx} {Ω Ω' : Env}
    (h : Env.OuterTouchStep D Δ L Ξ Ω Ξ' Ω') : Env.OuterFormsCarry D Δ L Ξ Ω Ξ' Ω' := by
  cases h with
  | shrBorrowKill hr hd hw hvw => exact Env.OuterFormsCarry.shrBorrowKill_oft hr hd hw hvw
  | pin hr hw _ hh ha => exact Env.OuterFormsCarry.pin_oft hr hw hh ha
  | outerWrap hk hr hw hh ha => exact Env.OuterFormsCarry.outerWrap_oft hk hr hw hh ha
  | hiddenWrap hr hw => exact Env.OuterFormsCarry.hiddenWrap_oft hr hw
  | cyclicSetsEq heq => exact Env.OuterFormsCarry.of_cyclicSetsEq_oft heq
  | dropDeadHidden Ω => exact Env.OuterFormsCarry.dropDeadHidden_oft Ω
  | expandFn hD hg hwk => exact Env.OuterFormsCarry.expandFn_oft hD hg hwk
  | initialPreparation h hinv => exact Env.OuterFormsCarry.initialPreparation_oft h hinv
  | cyclicPreparation h hinv => exact Env.OuterFormsCarry.cyclicPreparation_oft h hinv
  | endLifetimes hD hwf hnone hend hL =>
      exact Env.OuterFormsCarry.endLifetimes_oft hD hwf hnone hend hL
  | substCompat σ hc hsep hfixL => exact Env.OuterFormsCarry.substCompat_oft σ (hc := hc) hsep hfixL
  | outerWrapAt _ hk hr hw _ _ hrc hwP hh ha _ _ hcrossH =>
      exact Env.OuterFormsCarry.outerWrapAt_oft hk hr hw hrc hwP hh ha hcrossH
  | @endStep Γs Γf Alpha _ _ hwf hstep hΞ hgroup hF hfl hC Ω₀ _ _ _ hinv₀ hbatch hpre hpost hinvf
      hanon hFp hvar hpostT hland hSl =>
      have hD : D.WellFormed := hwf.declsWf
      have hwfb := hwf.bindingsWf
      simp only [Env.hctx_idem] at hwfb
      have hth := Env.hctx_le_thaw Ξ Ω
      have hhS : ∀ x, x ∈ Ω'.hidden ↔ x ∈ Ω.hidden := Env.oe2_endStep_hidden hstep
      have haS : ∀ q, q ∈ Ω'.anchors ↔ q ∈ Ω.anchors := fun q =>
        (DirectReorgEnd.hiddenEndStep (K := Env.hctx Ξ Ω) (fun _ => Iff.rfl) hstep).anchorsPerm.mem_iff
      have hctxS : Env.hctx Ξ.thaw Ω' = Env.hctx Ξ.thaw Ω := Env.oe2_endStep_hctx hstep
      have landOf : ∀ {Ω₁ : Env} {π : Path} {nv : Value},
          Env.GiveBackLast_oft D Δ (Env.hctx Ξ Ω) Ω Ω' Ω₁ π nv →
          Env.LandingForms_oft D Δ L Ξ Ω Ω' π nv := fun hgb =>
        Env.LandingForms_oft.of_source hpostT hctxS hgb.read (hland hgb)
      have noMBdead : ∀ {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty},
          (Value.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none).NoMutBorrow :=
        .of_children (fun _ _ _ _ _ _ => nofun)
          (fun e c h => (Value.childAt_deadMutBorrow_oft e c h).elim)
      cases hstep with
      | @deadMutBorrow _ _ _ _ _ _ v? hr hw =>
          cases v? with
          | none =>
              have hd := (Env.wellFormed_read_at hwfb hr hD).2.1
              exact Env.OuterFormsCarry.of_swapStep_oft hwf.variantsWf (.mk' hr hw (PathElem.forall_oft rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (fun _ _ _ _ _ h => by cases h)
                (fun _ _ _ _ _ _ _ _ h => by cases h)
                (fun _ => by simp only [Value.toBC]; exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl))
                (by simp [Value.hidden]) (by simp [Value.folds]))
          | some w =>
              have hd := (Env.wellFormed_read_at hwfb hr hD).2.1
              exact Env.OuterFormsCarry.of_swapStep_oft hwf.variantsWf (.mk' hr hw (PathElem.forall_oft rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (fun _ _ _ _ _ h => by cases h)
                (fun _ _ _ _ _ _ _ _ h => by cases h)
                (fun _ => by simp only [Value.toBC]; exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl))
                (by simp [Value.hidden]) (by simp [Value.folds]))
      | @deadShrBorrow _ _ _ _ v? hr hw =>
          cases v? with
          | none =>
              have hd := (Env.wellFormed_read_at hwfb hr hD).1
              exact Env.OuterFormsCarry.of_swapStep_oft hwf.variantsWf (.mk' hr hw (PathElem.forall_oft rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (fun _ _ _ _ _ h => by cases h)
                (fun _ _ _ _ _ _ _ _ h => by cases h)
                (fun _ => by simp only [Value.toBC]; exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl))
                (by simp [Value.hidden]) (by simp [Value.folds]))
          | some w =>
              have hd := (Env.wellFormed_read_at hwfb hr hD).1
              exact Env.OuterFormsCarry.of_swapStep_oft hwf.variantsWf (.mk' hr hw (PathElem.forall_oft rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (fun _ _ _ _ _ h => by cases h)
                (fun _ _ _ _ _ _ _ _ h => by cases h)
                (fun _ => by simp only [Value.toBC]; exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl))
                (by simp [Value.hidden]) (by simp [Value.folds]))
      | shrBorrowKeep hr hd _ hw =>
          exact Env.OuterFormsCarry.of_swapStep_oft hwf.variantsWf (.mk' hr hw (PathElem.forall_oft rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (fun _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ _ _ h => by cases h)
            (fun _ => by simp only [Value.toBC]; exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl))
            (by simp [Value.hidden]) (by simp [Value.folds]))
      | shrBorrowKill hr hd hw =>
          have hle := (Env.wellFormed_read_at hwfb hr hD).1
          exact Env.OuterFormsCarry.of_swapStep_oft hwf.variantsWf (.mk' hr hw (PathElem.forall_oft rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (fun _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ _ _ h => by cases h)
            (fun _ => by simp only [Value.toBC]; exact .shrBorrow rfl rfl (.deadLe (BC.LftDead.leDead hd hle)) (.reflOld rfl))
            (by simp [Value.hidden]) (by simp [Value.folds]))
      | @shrLoan π vis ℓ α v hr _ hw =>
          cases vis with
          | true =>
              exact Env.OuterFormsCarry.of_swapStep_oft hwf.variantsWf (.mk' hr hw (PathElem.forall_oft rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (fun _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ _ _ h => by cases h)
                (fun _ => by simp only [Value.toBC]; exact .shrLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl))
                (by simp [Value.hidden]) (by simp [Value.folds]))
          | false =>
              exact Env.OuterFormsCarry.of_swapStep_oft hwf.variantsWf (.mk' hr hw (PathElem.forall_oft rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (fun _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ _ _ h => by cases h)
                (fun _ => by simp only [Value.toBC]; exact .reflOld rfl)
                (by simp [Value.hidden]) (by simp [Value.folds]))
      | fakeMutLoan hr _ hw =>
          exact Env.OuterFormsCarry.of_swapStep_oft hwf.variantsWf (.mk' hr hw (PathElem.forall_oft rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (fun _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ _ _ h => by cases h)
            (fun _ => by simp only [Value.toBC]; exact .mutLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl))
            (by simp [Value.hidden]) (by simp [Value.folds]))
      | cyclicMutBorrowKeep hr hw =>
          have hd := (Env.wellFormed_read_at hwfb hr hD).2.1
          exact Env.OuterFormsCarry.of_swapStep_oft hwf.variantsWf (.mk' hr hw (PathElem.forall_oft rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (fun _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ _ _ h => by cases h)
            (fun _ => by simp only [Value.toBC]; exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl))
            (by simp [Value.hidden]) (by simp [Value.folds]))
      | pinnedMutBorrowReset hr _ hw =>
          have hd := (Env.wellFormed_read_at hwfb hr hD).2.2.2.2.2.2
          exact Env.OuterFormsCarry.of_swapStep_oft hwf.variantsWf (.mk' hr hw (PathElem.forall_oft rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (fun _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ _ _ h => by cases h)
            (fun _ => by simp only [Value.toBC]; exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl))
            (by simp [Value.hidden]) (by simp [Value.folds]))
      | @cyclicMutLoan π vis ℓ Α_c α τ_f τs hr _ hw =>
          cases vis with
          | true =>
              exact Env.OuterFormsCarry.of_swapStep_oft hwf.variantsWf (.mk' hr hw (PathElem.forall_oft rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (fun _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ _ _ h => by cases h)
                (fun _ => by simp only [Value.toBC]; exact .mutLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl))
                (by simp [Value.hidden]) (by simp [Value.folds]))
          | false =>
              exact Env.OuterFormsCarry.of_swapStep_oft hwf.variantsWf (.mk' hr hw (PathElem.forall_oft rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (fun _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ _ _ h => by cases h)
                (fun _ => by simp only [Value.toBC]; exact .reflOld rfl)
                (by simp [Value.hidden]) (by simp [Value.folds]))
      | @resBorrowKeep π res ℓ α₀ α β₀ β τ_p τ_f_0 τ_f τs hr hd _ hw =>
          cases res with
          | true =>
              exact Env.OuterFormsCarry.of_swapStep_oft hwf.variantsWf (.mk' hr hw (PathElem.forall_oft rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (fun _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ _ _ h => by cases h)
                (fun _ => by
                  simp only [Value.toBC]
                  exact .resBorrow (α := some α) (α' := some α) (β := none) (β' := β)
                    (τ_p := latestFuture τ_p τs) (τ'_p := latestFuture τ_p τs) (τ_f := τ_f)
                    (τ'_f := τ_f) rfl (by cases β with | none => rfl | some _ => rfl) (.reflOld rfl) (.deadLe hd)
                    (.reflOld rfl) (.reflOld rfl))
                (by simp [Value.hidden]) (by simp [Value.folds]))
          | false =>
              exact Env.OuterFormsCarry.of_swapStep_oft hwf.variantsWf (.mk' hr hw (PathElem.forall_oft rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (fun _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ _ _ h => by cases h)
                (fun _ => by simp only [Value.toBC]; exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl))
                (by simp [Value.hidden]) (by simp [Value.folds]))
      | cyclicResBorrowKeep hr hd _ hw =>
          exact Env.OuterFormsCarry.of_swapStep_oft hwf.variantsWf (.mk' hr hw (PathElem.forall_oft rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (fun _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ _ _ h => by cases h)
            (fun _ => by simp only [Value.toBC]; exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl))
            (by simp [Value.hidden]) (by simp [Value.folds]))
      | activatedResBorrow hr hα hβ hw =>
          subst hα hβ
          exact Env.OuterFormsCarry.of_swapStep_oft hwf.variantsWf (.mk' hr hw (PathElem.forall_oft rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (fun _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ _ _ h => by cases h)
            (fun _ => by
              simp only [Value.toBC]
              exact .resBorrow rfl rfl (BC.LftLe.endLft_le _ (BC.Ctx.Le.refl _)).1
                (BC.LftLe.endLft_le _ (BC.Ctx.Le.refl _)).2 (.reflOld rfl) (.reflOld rfl))
            (by simp [Value.hidden]) (by simp [Value.folds]))
      | @resLoanKeep π res vis ℓ α₀ β₀ α β τ_p τ_f τs v_c hr hd _ hw =>
          cases res with
          | true =>
              exact Env.OuterFormsCarry.of_swapStep_oft hwf.variantsWf (.mk' hr hw (PathElem.forall_oft rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (fun _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ _ _ h => by cases h)
                (fun _ => by
                  simp only [Value.toBC]
                  exact .resLoan rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl) (.reflOld rfl) (.reflOld rfl))
                (by simp [Value.hidden]) (by simp [Value.folds]))
          | false =>
              cases vis with
              | true =>
                  exact Env.OuterFormsCarry.of_swapStep_oft hwf.variantsWf (.mk' hr hw (PathElem.forall_oft rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (fun _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ _ _ h => by cases h)
                    (fun _ => by simp only [Value.toBC]; exact .reflOld rfl)
                    (by simp [Value.hidden]) (by simp [Value.folds]))
              | false =>
                  exact Env.OuterFormsCarry.of_swapStep_oft hwf.variantsWf (.mk' hr hw (PathElem.forall_oft rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (fun _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ _ _ h => by cases h)
                    (fun _ => by simp only [Value.toBC]; exact .reflOld rfl)
                    (by simp [Value.hidden]) (by simp [Value.folds]))
      | activatedResLoan hr hα hβ hw =>
          subst hα hβ
          exact Env.OuterFormsCarry.of_swapStep_oft hwf.variantsWf (.mk' hr hw (PathElem.forall_oft rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (fun _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ _ _ h => by cases h)
            (fun _ => by
              simp only [Value.toBC]
              exact .resLoan rfl rfl (BC.LftLe.endLft_le _ (BC.Ctx.Le.refl _)).2
                (BC.LftLe.endLft_le _ (BC.Ctx.Le.refl _)).1 (.reflOld rfl) (.reflOld rfl) (.reflOld rfl))
            (by simp [Value.hidden]) (by simp [Value.folds]))
      | enlargeCyclicSets he => exact Env.OuterFormsCarry.of_cyclicSetsEq_oft he.cyclicSetsEq
      | @mutBorrowKeep π ℓ α₀ α τ_p_0 τ_p v_c hr hd hl hw =>
          cases α with
          | none =>
              exact Env.OuterFormsCarry.mbKeep_oft hr hd hw hwf.variantsWf hhS haS hctxS (fun _ h => by cases h)
          | some a =>
          refine Env.OuterFormsCarry.mbKeep_oft hr hd hw hwf.variantsWf hhS haS hctxS ?_
          intro a' ha' hdep hnc hhid
          cases ha'
          have htr : ReorgEnd D Δ (Env.hctx (Γs.kill Alpha) Ω₀) Ω₀ Ω :=
            (ShrEnvEnd.toReorgEnd' (D := D) (Δ := Δ) hbatch).trans hpre.toReorgEnd
          have hh₀ : α₀ ∈ Ω₀.hidden := (ReorgEnd.hidden_iff_oe2 htr α₀).1 ((hhS α₀).1 hhid)
          have hhw : Env.HiddenWf Γs Ω₀ := by simpa [Env.consAnonList] using hinv₀.hiddenWf
          /- not visible (round 28, no protection premise): a visible view `a` is a BC lifetime of
             a caller binding, frozen there (`hF`), so frozen at the phase start, hence live after
             the kill (`hgroup`), or hidden, hence live in the run context: not dead -/
          have hnv : ¬ Ω.VisiblePath π := by
            rintro ⟨x, v, hb, hvis⟩
            obtain ⟨b', v', hb', hrd⟩ := EnvRead.iff_bindings.1 hr
            rw [hb] at hb'
            cases hb'
            have hmem := Env.mem_outFrames_of_ge (Env.outsideCurFrame_of_depth hdep) hb
            have haf : a ∈ Γf.frozen := hF x v hmem (Finset.mem_union_left _
              (Read.toBC_lifetimes_subset hrd hvis
                (by simp [Value.toBC, BC.Ty.lifetimes])))
            apply hd.not_live
            rcases hfl a haf with hs | hh
            · subst hΞ
              exact (Env.hctx_live_mem_iff _ Ω a).2 (.inl (hgroup.frozen_live hs))
            · exact (Env.hctx_live_mem_iff Ξ Ω a).2 (.inr hh)
          have hq : ∀ (e : PathElem) (S : PathElems), π ≠ π ++ (e :: S) := by
            intro e S h
            have := congrArg (fun q : Path => q.projs.length) h
            simp [HAppend.hAppend] at this
            change _ = (π.projs ++ e :: S).length at this
            simp at this
          have hchain : Env.chain Ω₀ α₀ = Env.chain Ω' α₀ :=
            Env.chain_congr_perm (fun x => (ReorgEnd.hidden_iff_oe2 htr x).symm.trans (hhS x).symm)
              (fun q => (ReorgEnd.anchors_iff htr q).symm.trans (haS q).symm) α₀
          have hex : ¬ ∃ η ∈ insert α₀ (Env.chain Ω₀ α₀), Ω.InsideFoldedHiding π η := by
            rintro ⟨η, hη, hin⟩
            have hin' := (hw.insideFoldedHiding_iff π (hq) (α₀ := η)).2 hin
            apply hnc
            rw [Env.InsideFoldedHidingChain.iff_exists]
            rcases Finset.mem_insert.1 hη with rfl | hc
            · exact .inl hin'
            · exact .inr ⟨η, hchain ▸ hc, hin'⟩
          have hlive : ∀ η ∈ Ω.hidden, η ∈ (Env.hctx Ξ Ω).live :=
            fun η h => (Env.hctx_live_mem_iff Ξ Ω η).2 (Or.inr h)
          rcases Env.killStep_or_container (K := Env.hctx Ξ Ω) hD hwfb hlive hanon hr hnv with
            hk | ⟨π_y, y, e, c, R, hy, ⟨-, -⟩ | ⟨name, hyv⟩, -, hcR, -, -⟩
          · rw [BC.LftCtx.kill_eq_of_dead hd] at hk
            exact HasType.mono hth hk
          · subst hΞ
            /- round m384A: the outer subject needs no typed-container fact
               (`ReorgEnd.tckOuter_m384A`) -/
            by_cases hp : α₀ ∈ Env.prot Γs Ω₀
            · /- round m278B (P2-K-W): protected after the kill or not -/
              exact HasType.mono hth (ReorgEnd.tcK_mbKeepProt_oft hinv₀ hbatch hpre hpost hinvf hr
                hnv hdep hh₀ hd hSl)
            · exact HasType.mono hth
                (ReorgEnd.tcK_mbKeep hinv₀ hbatch hpre hpost hinvf hSl hr hnv
                  (Env.outsideCurFrame_of_depth hdep) hh₀ hp hex hd)
          · subst hyv
            obtain ⟨b, v, hgb, hrd⟩ := EnvRead.iff_bindings.1 hy
            have hs : α₀ ∈ Γs.frozen := ((hvar _ (List.mem_of_getElem? hgb) hrd).read hcR).1
            exact absurd (Γs.frozenLive hs) (hhw.not_live α₀ hh₀)
      | mutBorrowKill hb hl hdisj hα₀ hsplit hw₀ hsrc hos hseq hw₁ =>
          have hv := Env.wellFormed_read_at hwfb hb hD
          exact Env.OuterFormsCarry.land_oft (Env.OuterFormsF.back_noMB_oft hb hw₀ noMBdead hwf.variantsWf
              (fun _ => by simp only [Value.toBC]; exact .mutBorrow rfl rfl (.deadLe (hth.lftDead (hα₀.leDead hv.1))) (.reflOld rfl) (.reflOld rfl)))
            (fun i => hw₀.frameDepth_oe2 i) ((hw₀.read_disjoint hdisj).mpr hl) hw₁
            (fun Α => Value.giveBack_mutLoan_le hseq.toBC_latest (hsplit.imp (·.2) (·.2)) Α)
            (landOf (.mutBorrowKill hb hl hdisj hα₀ hsplit hw₀ hsrc hos hseq hw₁)) hhS haS hctxS
            (hw₀.variantsWf hwf.variantsWf
              (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)))
      | pinnedMutBorrowKill hb hl hdisj hd' hsplit hw₀ hsrc hos hseq hw₁ =>
          have hv := Env.wellFormed_read_at hwfb hb hD
          exact Env.OuterFormsCarry.land_oft (Env.OuterFormsF.back_noMB_oft hb hw₀ noMBdead hwf.variantsWf
              (fun _ => by simp only [Value.toBC]; exact .mutBorrow rfl rfl (.deadLe (hth.lftDead hv.2.2.2.2.2.2)) (.reflOld rfl) (.reflOld rfl)))
            (fun i => hw₀.frameDepth_oe2 i) ((hw₀.read_disjoint hdisj).mpr hl) hw₁
            (fun Α => Value.giveBack_mutLoan_le hseq.toBC_latest (hsplit.imp (·.2) (·.2)) Α)
            (landOf (.pinnedMutBorrowKill hb hl hdisj hd' hsplit hw₀ hsrc hos hseq hw₁)) hhS haS hctxS
            (hw₀.variantsWf hwf.variantsWf
              (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)))
      | cyclicMutBorrow hb hl hdisj hw₀ hsrc hos hseq hw₁ =>
          have hv := Env.wellFormed_read_at hwfb hb hD
          exact Env.OuterFormsCarry.land_oft (Env.OuterFormsF.back_noMB_oft hb hw₀ noMBdead hwf.variantsWf
              (fun _ => by simp only [Value.toBC]; exact .mutBorrow rfl rfl (.deadLe (hth.lftDead hv.2.1)) (.reflOld rfl) (.reflOld rfl)))
            (fun i => hw₀.frameDepth_oe2 i) ((hw₀.read_disjoint hdisj).mpr hl) hw₁
            (fun Α => Value.giveBack_cyclicMutLoan_le hseq.toBC_latest Α)
            (landOf (.cyclicMutBorrow hb hl hdisj hw₀ hsrc hos hseq hw₁)) hhS haS hctxS
            (hw₀.variantsWf hwf.variantsWf
              (.of_leaf (fun _ _ _ _ _ => nofun) (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)))
      | virtualMutLoan hl hd' hsplit hsrc hos hseq hw =>
          exact Env.OuterFormsCarry.land_oft Env.OuterFormsF.back_refl_oft (fun _ => rfl) hl hw
            (fun Α => Value.giveBack_virtualMutLoan_le hseq.toBC_latest (hsplit.imp (·.2) (·.2)) Α)
            (landOf (.virtualMutLoan hl hd' hsplit hsrc hos hseq hw)) hhS haS hctxS
            hwf.variantsWf
      | cyclicResBorrowMutReturn hl hrb hd' hwc hseq0 hsrc hos hseq hβ hv hw =>
          subst hβ hv
          exact Env.OuterFormsCarry.land_oft Env.OuterFormsF.back_refl_oft (fun _ => rfl) hl hw
            (fun Α => Value.mutReturn_le hseq.toBC_latest (BC.LftLe.endLft_le _ hth).1 Α)
            (landOf (.cyclicResBorrowMutReturn hl hrb hd' hwc hseq0 hsrc hos hseq rfl rfl hw))
            hhS haS hctxS
            hwf.variantsWf
      | cyclicResBorrow hl hb hdisj hsrc hos hseq hw₀ hw₁ =>
          exact Env.OuterFormsCarry.land_oft
            (Env.OuterFormsF.back_noMB_oft hl hw₀ Value.NoMutBorrow.mutLoan hwf.variantsWf
              (fun _ => .reflOld Value.cyclicResLoan_mutLoan))
            (fun i => hw₀.frameDepth_oe2 i) ((hw₀.read_disjoint hdisj).mpr hb) hw₁
            (fun _ => .reflOld (Value.cyclicResBorrow_mutBorrow hseq.toBC_latest))
            (landOf (.cyclicResBorrow hl hb hdisj hsrc hos hseq hw₀ hw₁)) hhS haS hctxS
            (hw₀.variantsWf hwf.variantsWf Value.VariantsWf.mutLoan)
      | resBorrowActivate hl hb hd' hdisj hsrc hos hseq hvb hv'b hβ' hvis' hvl hv'l hv''l hw₀ hw₁ =>
          subst hvb hv'b hβ' hvis' hvl hv'l hv''l
          obtain ⟨heq₀, hno₀⟩ := Value.resActivate_loan
          exact Env.OuterFormsCarry.land_oft
            (Env.OuterFormsF.back_noMB_oft hl hw₀ hno₀ hwf.variantsWf (fun _ => .reflOld heq₀))
            (fun i => hw₀.frameDepth_oe2 i) ((hw₀.read_disjoint hdisj).mpr hb) hw₁
            (fun _ => .reflOld (Value.resActivate_borrow hseq.toBC_latest))
            (landOf (.resBorrowActivate hl hb hd' hdisj hsrc hos hseq rfl rfl rfl rfl rfl rfl rfl
              hw₀ hw₁)) hhS haS hctxS
            (hw₀.variantsWf hwf.variantsWf Value.resBorrowActivate_loan_variantsWf)
      | @mutBorrowCyclic π_b π_l vis_l ℓ Α_c α₀ α_l α α'_l τ_p_0 τ_p τ_f τs v_c v'_c hb hl hα₀ hsplit hwi hw =>
          have hv := Env.wellFormed_read_at hwfb hb hD
          have hcv := hb.child_read rfl hl
          have hlow := Value.cyclicMutLoan_le_mutLoan (D := D) (Δ := Δ) (K := Env.hctx Ξ.thaw Ω)
            (vis_l := vis_l) (ℓ := ℓ) (Α_c := Α_c) (α₀ := α₀) (τ_f := τ_f) (τs := τs)
            (hsplit.imp (·.2) (·.2))
          have hle := hwi.subtype_back_le hcv hlow ((hwf.variantsWf _ _ hb).child (e := .deref) rfl)
          refine Env.OuterFormsCarry.write_oft hb hw (fun _ => by
            simp only [Value.toBC]
            exact .mutBorrow rfl rfl (.deadLe (hth.lftDead (hα₀.leDead hv.1))) (.reflOld rfl) (hle _)) (.inl hwf.variantsWf) ?_ hhS haS
          intro T ℓ' a₀ p₀ p w' hT
          obtain ⟨S₁, w₀, rfl, hr₀, hle', hifh, -⟩ := Value.cyclicConvert_back (Q := []) (root := .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c)
            (.base rfl rfl) (.base rfl rfl) rfl (by intro _ _ _ _ _ _ _ _ _ h; cases h) hcv hwi
            (PathElem.forall_oft rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (PathElem.forall_oft rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
            (by intro _ _ _ _ _ _ _ _ _ h; cases h) hlow (hwf.variantsWf _ _ hb) (by simpa using hT)
          exact ⟨.deref :: S₁, w₀, by simpa using hr₀, hle',
            fun x hx => by simpa using hifh x (by simpa using hx)⟩
      | @pinnedMutBorrowCyclic π_b π_l vis_l ℓ Α_c α₀ α_l β α'_l τ_p_0 τ_p τ_c τ_f τs v_c v'_c hb hl _ hsplit hwi hw =>
          have hv := Env.wellFormed_read_at hwfb hb hD
          have hcv := hb.child_read rfl hl
          have hlow := Value.cyclicMutLoan_le_mutLoan (D := D) (Δ := Δ) (K := Env.hctx Ξ.thaw Ω)
            (vis_l := vis_l) (ℓ := ℓ) (Α_c := Α_c) (α₀ := α₀) (τ_f := τ_f) (τs := τs)
            (hsplit.imp (·.2) (·.2))
          have hle := hwi.subtype_back_le hcv hlow ((hwf.variantsWf _ _ hb).child (e := .deref) rfl)
          refine Env.OuterFormsCarry.write_oft hb hw (fun _ => by
            simp only [Value.toBC]
            exact .mutBorrow rfl rfl (.deadLe (hth.lftDead hv.2.2.2.2.2.2)) (.reflOld rfl) (.reflOld rfl)) (.inl hwf.variantsWf) ?_ hhS haS
          intro T ℓ' a₀ p₀ p w' hT
          obtain ⟨S₁, w₀, rfl, hr₀, hle', hifh, -⟩ := Value.cyclicConvert_back (Q := []) (root := .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c)
            (.base rfl rfl) (.base rfl rfl) rfl (by intro _ _ _ _ _ _ _ _ _ h; cases h) hcv hwi
            (PathElem.forall_oft rfl rfl rfl rfl rfl (fun _ => rfl) rfl) (PathElem.forall_oft rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
            (by intro _ _ _ _ _ _ _ _ _ h; cases h) hlow (hwf.variantsWf _ _ hb) (by simpa using hT)
          exact ⟨.deref :: S₁, w₀, by simpa using hr₀, hle',
            fun x hx => by simpa using hifh x (by simpa using hx)⟩
      | @resBorrowCyclic π_l Pi_b res_l res_b vis vis' ℓ Α_c α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l
          τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v'_c v_b v'_b v_l v'_l v''_l
          hl hrb _ hvb hv'b hwi hβ' hvis' hvl hv'l hv''l hw =>
          subst hvb hv'b hβ' hvis' hvl hv'l hv''l
          have hle := hwi.subtype_back_le (D := D) (Δ := Δ) (Γ := Env.hctx Ξ.thaw Ω) hrb
            (fun _ => .reflOld Value.resCyclic_borrow) ((hwf.variantsWf _ _ hl).child (e := .loan) rfl)
          have hcrb : (Value.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b).NoMutBorrow :=
            .of_children (fun _ _ _ _ _ _ => nofun)
              (fun e c h => (Value.childAt_cyclicResBorrow_oft e c h).elim)
          have hno : (if res_b then
              Value.activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
                (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b)
              else .cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b).NoMutBorrow := by
            cases res_b with
            | true =>
                refine .of_children (fun _ _ _ _ _ _ => nofun) (fun e c h => ?_)
                cases e with
                | loan =>
                    simp only [↓reduceIte, Value.childAt, Option.some.injEq] at h
                    subst h
                    exact hcrb
                | _ => simp [Value.childAt] at h
            | false => exact hcrb
          refine Env.OuterFormsCarry.write_oft hl hw (fun Α => Value.resCyclic_loan_le hle Α)
            (.inl hwf.variantsWf) ?_
            hhS haS
          have fin : ∀ (W T' : PathElems) {nv : Value} {ℓ' : LoanId} {a₀ : Lifetime}
              {p₀ p : BC.Ty} {w' : Value}, (∀ a r, Read v'_c a r → Read nv (W ++ a) r) →
              Read v'_c T' (.mutBorrow ℓ' a₀ none p₀ p w') →
              ∃ T₀ w₀, Read (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l) T₀
                  (.mutBorrow ℓ' a₀ none p₀ p w₀) ∧
                (∀ Α, BC.Subtype D Δ.toBC (Env.hctx Ξ.thaw Ω) Α w'.toBC w₀.toBC) ∧
                ∀ x, (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).InsideFoldedHidingAlong
                  T₀ x → nv.InsideFoldedHidingAlong (W ++ T') x := by
            intro W T' nv ℓ' a₀ p₀ p w' hwrap hT'
            obtain ⟨w₀, h₀, hle'⟩ := Value.resCyc_core_oft hrb hwi hno
              (fun _ => .reflOld Value.resCyclic_borrow)
              ((hwf.variantsWf _ _ hl).child (e := .loan) rfl) hT'
            refine ⟨.loan :: T', w₀, Read.cons_iff.mpr ⟨v_c, rfl, h₀⟩, hle', ?_⟩
            rintro x ⟨a, e, S, Tau, m, αs, τs, υs, ηs, ζ, φ, hS, hra, hx⟩
            cases a with
            | nil => cases Read.det hra (.base rfl rfl)
            | cons e₁ a'' =>
                obtain ⟨c, hc, hra''⟩ := Read.cons_iff.mp hra
                simp only [List.cons_append, List.cons.injEq] at hS
                obtain ⟨rfl, rfl⟩ := hS
                simp only [Value.childAt, Option.some.injEq] at hc
                subst hc
                obtain ⟨υs', h'⟩ := Write.adt_leafWrite hrb hwi (PathElem.forall_oft rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
                  (by intro _ _ _ _ _ _ _ _ _ h; cases h) hra''
                exact ⟨W ++ a'', e, S, Tau, m, αs, τs, υs', ηs, ζ, φ, by simp, hwrap _ _ h', hx⟩
          have hcl : ∀ {vis'' : Bool} {β' : Lifetime},
              ∀ e' d, (Value.cyclicResLoan vis'' ℓ Α_c β₀ β' τ_f_l τ_s_l v'_c).childAt e' = some d →
                e' = .loan ∧ d = v'_c := fun e' d h => by
            cases e' with
            | loan => simp only [Value.childAt, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩
            | _ => simp [Value.childAt] at h
          have hfk : ∀ {c : Value}, ∀ e' d, (Value.fakeMutLoan none c).childAt e' = some d →
              e' = .loan ∧ d = c := fun e' d h => by
            cases e' with
            | loan => simp only [Value.childAt, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩
            | _ => simp [Value.childAt] at h
          have har : ∀ {c : Value}, ∀ e' d, (Value.activatedResLoan α_l τ_p_l v'_c.toBC β_l
              (latestFuture τ_f_l τ_s_l) c).childAt e' = some d → e' = .loan ∧ d = c :=
            fun e' d h => by
              cases e' with
              | loan => simp only [Value.childAt, Option.some.injEq] at h; exact ⟨rfl, h.symm⟩
              | _ => simp [Value.childAt] at h
          intro T ℓ' a₀ p₀ p w' hT
          cases res_l with
          | false =>
              cases hf : (vis && β_l.isNone) with
              | false =>
                  simp only [hf, Bool.false_eq_true, ↓reduceIte] at hT ⊢
                  obtain ⟨T', rfl, hT'⟩ := Read.peel_oft hcl (fun _ _ _ _ _ _ h => by cases h) hT
                  exact fin [.loan] T' (fun a r h => Read.cons_iff.mpr ⟨_, rfl, h⟩) hT'
              | true =>
                  simp only [hf, ↓reduceIte] at hT ⊢
                  obtain ⟨T₁, rfl, hT₁⟩ := Read.peel_oft hfk (fun _ _ _ _ _ _ h => by cases h) hT
                  obtain ⟨T', rfl, hT'⟩ := Read.peel_oft hcl (fun _ _ _ _ _ _ h => by cases h) hT₁
                  exact fin [.loan, .loan] T'
                    (fun a r h => Read.cons_iff.mpr ⟨_, rfl, Read.cons_iff.mpr ⟨_, rfl, h⟩⟩) hT'
          | true =>
              cases hf : (vis && β_l.isNone) with
              | false =>
                  simp only [hf, Bool.false_eq_true, ↓reduceIte] at hT ⊢
                  obtain ⟨T₁, rfl, hT₁⟩ := Read.peel_oft har (fun _ _ _ _ _ _ h => by cases h) hT
                  obtain ⟨T', rfl, hT'⟩ := Read.peel_oft hcl (fun _ _ _ _ _ _ h => by cases h) hT₁
                  exact fin [.loan, .loan] T'
                    (fun a r h => Read.cons_iff.mpr ⟨_, rfl, Read.cons_iff.mpr ⟨_, rfl, h⟩⟩) hT'
              | true =>
                  simp only [hf, ↓reduceIte] at hT ⊢
                  obtain ⟨T₂, rfl, hT₂⟩ := Read.peel_oft har (fun _ _ _ _ _ _ h => by cases h) hT
                  obtain ⟨T₁, rfl, hT₁⟩ := Read.peel_oft hfk (fun _ _ _ _ _ _ h => by cases h) hT₂
                  obtain ⟨T', rfl, hT'⟩ := Read.peel_oft hcl (fun _ _ _ _ _ _ h => by cases h) hT₁
                  exact fin [.loan, .loan, .loan] T'
                    (fun a r h => Read.cons_iff.mpr ⟨_, rfl, Read.cons_iff.mpr ⟨_, rfl,
                      Read.cons_iff.mpr ⟨_, rfl, h⟩⟩⟩) hT'

end BorrowCheck.LLBCA.Call

end
