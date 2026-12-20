module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassActSlr514
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalkKit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkFvh303

/-!
# The fold pass: RAISE-DR as a pass move (round m570B, P-RAISE-DR)

`reports/bc3-wB-m570.md`; round R2 of `reports/bc3-wI-m560.md` (class PA1: a STALE activated
reserved borrow — stored current naming a hidden lifetime — on the subject's path, crates HG-X″F of
`reports/bc3-wI-m560.md` (depth 1) and HG-A″F of `reports/bc3-wC-m551.md` (depth 2)), designed by
m551C (cp. 4 (P)). The pass had no move re-choosing an activated reserved borrow's stored
current. The walk's fifth kind RAISE-DR (`Env.PostWalkStepRD_m385I`: a chain
`Value.RaiseDR_m385I` of fold-header / ARB-current raises at a current-frame anchor keeping its BC
view, ending in a Dead-Right / VML / DEMOTE leaf) is a semantic current-frame reorganization, so it
is a move of the pass as it stands:

* `Value.RaiseDR_m385I.rlMb_m570B` — the chain never raises `rlTrueCount` and lowers it or
  `openMbCount` (the pass measure's first two components; `Value.RaiseDR_m385I.lex_m543A` is the
  walk's);
* `Env.PassRaiseDR_m570B` — a RAISE-DR step exists (any walk gate);
* `fold_pass_raiseDR_m570B` — a RAISE-DR step is a step of the pass (`Env.FoldPassMove.cur`):
  Reorg-Subtype at the anchor (`Value.RaiseDR_m385I.subtype`), `sim_inv` by
  `Env.RetargetFacts.updateCur` + `Env.RetargetFacts.simInvariantCur_m144A`, F‴ₕ by the walk's
  `Env.PostWalkStepRD_m385I.fvh_m391A` (its crossing fact covers every F‴ₕ subject crossed), the
  visible dead pins (nothing below the anchor is visible), `var_frozen` by the payloads of an LLBCα
  subtyping, R10.3 by `Env.ffOrBS_m533B`.

Proof-only; no rule or invariant changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **The pass measure of a raise chain** (round m570B): the chain never raises `rlTrueCount`, and
    it lowers it (a DEMOTE leaf, `arbLeafA`) or lowers `openMbCount` (a dead wrap / VML over the leaf
    node `C`, which holds an open mutable borrow); a header or stored-current raise changes neither
    count. -/
theorem Value.RaiseDR_m385I.rlMb_m570B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {K K' C : Value} {P : PathElems} (h : Value.RaiseDR_m385I D Δ Γ Α K K' P C) :
    K'.rlTrueCount ≤ K.rlTrueCount ∧
      (K'.rlTrueCount < K.rlTrueCount ∨ K'.openMbCount < K.openMbCount) := by
  induction h with
  | @leafDR _ _ _ _ _ _ _ vs _ _ _ k hk _ f' _ _ _ _ _ _ _ _ hP hrN hwP _ _ _ hm =>
      obtain ⟨hb, hnv⟩ := hP.botVml
      have h1 := hwP.openMbCount_add hrN hb hnv
      have h2 := hm.pos
      have h3 := hwP.rlTrueCount_add hrN
      have h4 := Values.rlTrueCount_set (x := f') (List.getElem?_eq_getElem hk)
      simp only [Value.openMbCount] at h1
      simp only [Value.rlTrueCount] at h3
      refine ⟨?_, .inr (Value.openMbCount_adt_set_lt hk (by omega))⟩
      simp only [Value.rlTrueCount]
      omega
  | @step _ _ _ _ _ _ _ vs _ _ _ k hk _ _ _ _ f' _ _ _ _ _ hR hrK₁ _ hwR _ ih =>
      obtain ⟨hb, hnv⟩ := hR.botVml
      have h1 := hwR.openMbCount_add hrK₁ hb hnv
      have h3 := hwR.rlTrueCount_add hrK₁
      have h4 := Values.rlTrueCount_set (x := f') (List.getElem?_eq_getElem hk)
      obtain ⟨ihl, ih2 | ih2⟩ := ih
      · refine ⟨?_, .inl ?_⟩
        · simp only [Value.rlTrueCount]
          omega
        · simp only [Value.rlTrueCount]
          omega
      · refine ⟨?_, .inr (Value.openMbCount_adt_set_lt hk (by omega))⟩
        simp only [Value.rlTrueCount]
        omega
  | arbLeaf _ _ _ hP hrN hwP _ _ _ hm =>
      obtain ⟨hb, hnv⟩ := hP.botVml
      have h1 := hwP.openMbCount_add hrN hb hnv
      have h2 := hm.pos
      have h3 := hwP.rlTrueCount_add hrN
      simp only [Value.openMbCount] at h1
      simp only [Value.rlTrueCount] at h3
      simp only [Value.openMbCount, Value.rlTrueCount]
      exact ⟨by omega, .inr (by omega)⟩
  | arbStep _ _ _ hR hrK₁ _ hwR _ ih =>
      obtain ⟨hb, hnv⟩ := hR.botVml
      have h1 := hwR.openMbCount_add hrK₁ hb hnv
      have h3 := hwR.rlTrueCount_add hrK₁
      simp only [Value.openMbCount, Value.rlTrueCount]
      obtain ⟨ihl, ih2 | ih2⟩ := ih
      · exact ⟨by omega, .inl (by omega)⟩
      · exact ⟨by omega, .inr (by omega)⟩
  | arbLeafA _ _ _ _ hP hrN hleaf hwP _ _ _ hm =>
      obtain ⟨hb, hnv⟩ := hP.botVml
      have h1 := hwP.openMbCount_add hrN hb hnv
      have h3 := hwP.rlTrueCount_add hrN
      have h2 := hm.pos
      simp only [Value.openMbCount, Value.rlTrueCount]
      rcases hleaf with ⟨ρ, τ_N, rfl, -⟩ | ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, rfl, rfl⟩
      · simp only [Value.openMbCount] at h1
        simp only [Value.rlTrueCount] at h3
        exact ⟨by omega, .inr (by omega)⟩
      · simp only [Value.rlTrueCount] at h3
        exact ⟨by omega, .inl (by omega)⟩

/-- Proof-only (round m570B, P-RAISE-DR): **a RAISE-DR step exists** at `Ω` (for some walk gate):
    a current-frame anchor (a fold or an activated reserved borrow at a folded spine) rewritten by a
    raise chain `Value.RaiseDR_m385I` keeping its BC view, the crossed borrows the gate selects
    carrying the crossing fact. -/
def Env.PassRaiseDR_m570B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∃ (Tr : Nat → Lifetime → Prop) (Ω' : Env), Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω'

private theorem write_pin_back_m570B {v v' old nt : Value} {W U : PathElems} {H : Lifetime → Prop}
    (hrW : Read v W old) (hw : Write v W nt v')
    (hsub : ∀ {S ℓ α₀ a τ0 τp w}, Read nt S (.mutBorrow ℓ α₀ (some a) τ0 τp w) →
      nt.PinnableAlong H S →
      ∃ w₀, Read old S (.mutBorrow ℓ α₀ (some a) τ0 τp w₀) ∧ old.PinnableAlong H S)
    {ℓ : LoanId} {α₀ a : Lifetime} {τ0 τp : BC.Ty} {w : Value}
    (hr : Read v' U (.mutBorrow ℓ α₀ (some a) τ0 τp w)) (hpal : v'.PinnableAlong H U) :
    ∃ w₀, Read v U (.mutBorrow ℓ α₀ (some a) τ0 τp w₀) ∧ v.PinnableAlong H U := by
  by_cases hU : ∀ S, U ≠ W ++ S
  · obtain ⟨r, hr₀, hrel⟩ := hw.read_back_nonext hrW hU hr
    obtain ⟨w₀, hr₀'⟩ : ∃ w₀, Read v U (.mutBorrow ℓ α₀ (some a) τ0 τp w₀) := by
      rcases hrel with rfl | ⟨T, hWT, hwT, -⟩
      · exact ⟨w, hr₀⟩
      · cases T with
        | nil => exact (hU [] (by simpa using hWT.symm)).elim
        | cons _ _ =>
            obtain ⟨w₀, rfl, -, -⟩ := Write.cons_inv_mutBorrow hwT
            exact ⟨w₀, hr₀⟩
    refine ⟨w₀, hr₀', fun P₁ e₁ P₂ y₁ hP₁ hy hbl => ?_⟩
    have hQ₁ : ∀ U₁, P₁ ≠ W ++ U₁ := fun U₁ hU₁ =>
      hU (U₁ ++ e₁ :: P₂) (by rw [hP₁, hU₁, List.append_assoc])
    obtain ⟨y', hy', hrel'⟩ := Write.read_fwd_nonext hw hrW hQ₁ hy
    refine hpal P₁ e₁ P₂ y' hP₁ hy' ?_
    rcases hrel' with rfl | ⟨T', hWT, hwT, -⟩
    · exact hbl
    · cases T' with
      | nil => exact (hQ₁ [] (by simpa using hWT.symm)).elim
      | cons _ _ => exact ((Write.head_cons hwT).1 _).mpr hbl
  · push Not at hU
    obtain ⟨S, rfl⟩ := hU
    obtain ⟨m, hm, hmS⟩ := hr.split
    cases Read.det hm hw.readback
    have hpalS := Value.PinnableAlong.suffix_of_read hw.readback hpal
    obtain ⟨w₀, hr₀, hpal₀⟩ := hsub hmS hpalS
    refine ⟨w₀, hrW.append hr₀, ?_⟩
    have hpalW : v.PinnableAlong H W := by
      intro P₁ e₁ P₂ y₁ hP₁ hy hbl
      have hQ₁ : ∀ U₁, P₁ ≠ W ++ U₁ := fun U₁ hU₁ => by
        have := congrArg List.length hP₁
        rw [hU₁] at this
        simp only [List.length_append, List.length_cons] at this
        omega
      obtain ⟨y', hy', hrel'⟩ := Write.read_fwd_nonext hw hrW hQ₁ hy
      refine hpal P₁ e₁ (P₂ ++ S) y' (by rw [hP₁, List.append_assoc, List.cons_append]) hy' ?_
      rcases hrel' with rfl | ⟨T', hWT, hwT, -⟩
      · exact hbl
      · cases T' with
        | nil => exact (hQ₁ [] (by simpa using hWT.symm)).elim
        | cons _ _ => exact ((Write.head_cons hwT).1 _).mpr hbl
    intro P₁ e₁ P₂ y₁ hP₁ hy hbl
    rcases List.append_eq_append_iff.mp hP₁ with ⟨R, hR, hR'⟩ | ⟨R, hR, hR'⟩
    · cases R with
      | nil =>
          rw [List.append_nil] at hR
          subst hR
          cases Read.det hy hrW
          exact hpal₀ [] e₁ P₂ old hR' (.base rfl rfl) hbl
      | cons e₂ R' =>
          subst hR
          obtain ⟨m₁, hm₁, hmR⟩ := hy.split
          cases Read.det hm₁ hrW
          exact hpal₀ (e₂ :: R') e₁ P₂ y₁ (by simpa [List.cons_append] using hR') hmR hbl
    · cases R with
      | nil =>
          rw [List.append_nil] at hR
          subst hR
          cases Read.det hy hrW
          exact hpal₀ [] e₁ P₂ old (by simpa using hR'.symm) (.base rfl rfl) hbl
      | cons e₂ R' =>
          exact hpalW P₁ e₂ R' y₁ hR hy hbl

private theorem raiseDR_pin_back_m570B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {K K' C : Value} {P : PathElems}
    (hrw : Value.RaiseDR_m385I D Δ Γ Α K K' P C) {H : Lifetime → Prop} :
    ∀ {U : PathElems} {ℓ : LoanId} {α₀ a : Lifetime} {τ0 τp : BC.Ty} {w : Value},
      Read K' U (.mutBorrow ℓ α₀ (some a) τ0 τp w) → K'.PinnableAlong H U →
      ∃ w₀, Read K U (.mutBorrow ℓ α₀ (some a) τ0 τp w₀) ∧ K.PinnableAlong H U := by
  have hblocker : ∀ {old nt : Value}, nt.PinBlocks H →
      (∀ ℓ α₀ α τ0 τp w, nt ≠ .mutBorrow ℓ α₀ α τ0 τp w) →
      ∀ {S ℓ α₀ a τ0 τp w}, Read nt S (.mutBorrow ℓ α₀ (some a) τ0 τp w) →
      nt.PinnableAlong H S →
      ∃ w₀, Read old S (.mutBorrow ℓ α₀ (some a) τ0 τp w₀) ∧ old.PinnableAlong H S := by
    intro old nt hblk hnm S ℓ α₀ a τ0 τp w hrS hpalS
    cases S with
    | nil => exact (hnm _ _ _ _ _ _ (Read.det (.base rfl rfl) hrS)).elim
    | cons e S' => exact (hpalS [] e S' nt rfl (.base rfl rfl) hblk).elim
  induction hrw with
  | @leafDR _ _ _ _ _ _ _ _ _ _ _ k hk _ f' _ _ _ _ _ _ _ _ _ hrN hwP _ _ _ _ =>
      intro U ℓ α₀ a τ0 τp w hr hpal
      cases U with
      | nil => cases Read.det (.base rfl rfl) hr
      | cons e U' =>
          obtain ⟨d, hd, hdU⟩ := Read.cons_iff.mp hr
          cases e with
          | field j =>
              simp only [Value.childAt] at hd
              by_cases hj : j = k
              · subst hj
                rw [List.getElem?_set_self hk] at hd
                cases hd
                have hpal' := Value.PinnableAlong.suffix_of_read
                  (Read.cons_iff.mpr ⟨f', by simp [Value.childAt, List.getElem?_set_self hk],
                    .base rfl rfl⟩) hpal
                obtain ⟨w₀, hr₀, hp₀⟩ := write_pin_back_m570B hrN hwP
                  (hblocker (by simp [Value.PinBlocks]) (fun _ _ _ _ _ _ he => by cases he))
                  hdU hpal'
                refine ⟨w₀, Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hk], hr₀⟩, ?_⟩
                intro P₁ e₁ P₂ u hP hu hbu
                cases P₁ with
                | nil =>
                    cases hP
                    cases Read.det (.base rfl rfl) hu
                    exact hpal [] (.field j) U' _ rfl (.base rfl rfl)
                      (by simpa [Value.PinBlocks, Value.ownHidden, Value.foldInfo] using hbu)
                | cons e₂ P₁' =>
                    simp only [List.cons_append, List.cons.injEq] at hP
                    obtain ⟨rfl, rfl⟩ := hP
                    obtain ⟨d', hd', hdP⟩ := Read.cons_iff.mp hu
                    simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hd'
                    subst hd'
                    exact hp₀ P₁' e₁ P₂ u rfl hdP hbu
              · rw [List.getElem?_set_ne (Ne.symm hj)] at hd
                refine ⟨w, Read.cons_iff.mpr ⟨d, by simp [Value.childAt, hd], hdU⟩, ?_⟩
                intro P₁ e₁ P₂ u hP hu hbu
                cases P₁ with
                | nil =>
                    cases hP
                    cases Read.det (.base rfl rfl) hu
                    exact hpal [] (.field j) U' _ rfl (.base rfl rfl)
                      (by simpa [Value.PinBlocks, Value.ownHidden, Value.foldInfo] using hbu)
                | cons e₂ P₁' =>
                    simp only [List.cons_append, List.cons.injEq] at hP
                    obtain ⟨rfl, rfl⟩ := hP
                    obtain ⟨d', hd', hdP⟩ := Read.cons_iff.mp hu
                    simp only [Value.childAt, hd, Option.some.injEq] at hd'
                    subst hd'
                    exact hpal (.field j :: P₁') e₁ P₂ u rfl
                      (Read.cons_iff.mpr ⟨d, by
                        simp [Value.childAt, List.getElem?_set_ne (Ne.symm hj), hd], hdP⟩) hbu
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hd
  | @step _ _ _ _ _ _ _ _ _ _ _ k hk _ _ _ _ f' _ _ _ _ _ _ hrK₁ _ hwR _ ih =>
      intro U ℓ α₀ a τ0 τp w hr hpal
      cases U with
      | nil => cases Read.det (.base rfl rfl) hr
      | cons e U' =>
          obtain ⟨d, hd, hdU⟩ := Read.cons_iff.mp hr
          cases e with
          | field j =>
              simp only [Value.childAt] at hd
              by_cases hj : j = k
              · subst hj
                rw [List.getElem?_set_self hk] at hd
                cases hd
                have hpal' := Value.PinnableAlong.suffix_of_read
                  (Read.cons_iff.mpr ⟨f', by simp [Value.childAt, List.getElem?_set_self hk],
                    .base rfl rfl⟩) hpal
                obtain ⟨w₀, hr₀, hp₀⟩ := write_pin_back_m570B hrK₁ hwR ih hdU hpal'
                refine ⟨w₀, Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hk], hr₀⟩, ?_⟩
                intro P₁ e₁ P₂ u hP hu hbu
                cases P₁ with
                | nil =>
                    cases hP
                    cases Read.det (.base rfl rfl) hu
                    exact hpal [] (.field j) U' _ rfl (.base rfl rfl)
                      (by simpa [Value.PinBlocks, Value.ownHidden, Value.foldInfo] using hbu)
                | cons e₂ P₁' =>
                    simp only [List.cons_append, List.cons.injEq] at hP
                    obtain ⟨rfl, rfl⟩ := hP
                    obtain ⟨d', hd', hdP⟩ := Read.cons_iff.mp hu
                    simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hd'
                    subst hd'
                    exact hp₀ P₁' e₁ P₂ u rfl hdP hbu
              · rw [List.getElem?_set_ne (Ne.symm hj)] at hd
                refine ⟨w, Read.cons_iff.mpr ⟨d, by simp [Value.childAt, hd], hdU⟩, ?_⟩
                intro P₁ e₁ P₂ u hP hu hbu
                cases P₁ with
                | nil =>
                    cases hP
                    cases Read.det (.base rfl rfl) hu
                    exact hpal [] (.field j) U' _ rfl (.base rfl rfl)
                      (by simpa [Value.PinBlocks, Value.ownHidden, Value.foldInfo] using hbu)
                | cons e₂ P₁' =>
                    simp only [List.cons_append, List.cons.injEq] at hP
                    obtain ⟨rfl, rfl⟩ := hP
                    obtain ⟨d', hd', hdP⟩ := Read.cons_iff.mp hu
                    simp only [Value.childAt, hd, Option.some.injEq] at hd'
                    subst hd'
                    exact hpal (.field j :: P₁') e₁ P₂ u rfl
                      (Read.cons_iff.mpr ⟨d, by
                        simp [Value.childAt, List.getElem?_set_ne (Ne.symm hj), hd], hdP⟩) hbu
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hd
  | arbLeaf _ _ _ _ hrN hwP =>
      intro U ℓ α₀ a τ0 τp w hr hpal
      cases U with
      | nil => cases Read.det (.base rfl rfl) hr
      | cons e U' =>
          obtain ⟨d, hd, hdU⟩ := Read.cons_iff.mp hr
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hd
              subst hd
              have hpal' := Value.PinnableAlong.suffix_of_read
                (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩) hpal
              obtain ⟨w₀, hr₀, hp₀⟩ := write_pin_back_m570B hrN hwP
                (hblocker (by simp [Value.PinBlocks]) (fun _ _ _ _ _ _ he => by cases he))
                hdU hpal'
              refine ⟨w₀, Read.cons_iff.mpr ⟨_, rfl, hr₀⟩, ?_⟩
              intro P₁ e₁ P₂ u hP hu hbu
              cases P₁ with
              | nil =>
                  cases hP
                  cases Read.det (.base rfl rfl) hu
                  simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at hbu
              | cons e₂ P₁' =>
                  simp only [List.cons_append, List.cons.injEq] at hP
                  obtain ⟨rfl, rfl⟩ := hP
                  obtain ⟨d', hd', hdP⟩ := Read.cons_iff.mp hu
                  simp only [Value.childAt, Option.some.injEq] at hd'
                  subst hd'
                  exact hp₀ P₁' e₁ P₂ u rfl hdP hbu
          | var | deref | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hd
  | arbStep _ _ _ _ hrK₁ _ hwR _ ih =>
      intro U ℓ α₀ a τ0 τp w hr hpal
      cases U with
      | nil => cases Read.det (.base rfl rfl) hr
      | cons e U' =>
          obtain ⟨d, hd, hdU⟩ := Read.cons_iff.mp hr
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hd
              subst hd
              have hpal' := Value.PinnableAlong.suffix_of_read
                (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩) hpal
              obtain ⟨w₀, hr₀, hp₀⟩ := write_pin_back_m570B hrK₁ hwR ih hdU hpal'
              refine ⟨w₀, Read.cons_iff.mpr ⟨_, rfl, hr₀⟩, ?_⟩
              intro P₁ e₁ P₂ u hP hu hbu
              cases P₁ with
              | nil =>
                  cases hP
                  cases Read.det (.base rfl rfl) hu
                  simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at hbu
              | cons e₂ P₁' =>
                  simp only [List.cons_append, List.cons.injEq] at hP
                  obtain ⟨rfl, rfl⟩ := hP
                  obtain ⟨d', hd', hdP⟩ := Read.cons_iff.mp hu
                  simp only [Value.childAt, Option.some.injEq] at hd'
                  subst hd'
                  exact hp₀ P₁' e₁ P₂ u rfl hdP hbu
          | var | deref | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hd
  | @arbLeafA _ _ _ _ _ _ _ _ _ _ d_leaf _ _ _ _ _ _ hrN hleaf hwP _ _ _ _ =>
      intro U ℓ α₀ a τ0 τp w hr hpal
      cases U with
      | nil => cases Read.det (.base rfl rfl) hr
      | cons e U' =>
          obtain ⟨d, hd, hdU⟩ := Read.cons_iff.mp hr
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hd
              subst hd
              have hpal' := Value.PinnableAlong.suffix_of_read
                (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩) hpal
              have hnm : ∀ ℓ α₀ α τ0 τp w, d_leaf ≠ Value.mutBorrow ℓ α₀ α τ0 τp w := by
                intro ℓ α₀ α τ0 τp w he
                rcases hleaf with ⟨_, _, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, -, rfl⟩
                · cases he
                · cases he
              obtain ⟨w₀, hr₀, hp₀⟩ := write_pin_back_m570B hrN hwP
                (hblocker (hleaf.pinBlocks H) hnm) hdU hpal'
              refine ⟨w₀, Read.cons_iff.mpr ⟨_, rfl, hr₀⟩, ?_⟩
              intro P₁ e₁ P₂ u hP hu hbu
              cases P₁ with
              | nil =>
                  cases hP
                  cases Read.det (.base rfl rfl) hu
                  simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at hbu
              | cons e₂ P₁' =>
                  simp only [List.cons_append, List.cons.injEq] at hP
                  obtain ⟨rfl, rfl⟩ := hP
                  obtain ⟨d', hd', hdP⟩ := Read.cons_iff.mp hu
                  simp only [Value.childAt, Option.some.injEq] at hd'
                  subst hd'
                  exact hp₀ P₁' e₁ P₂ u rfl hdP hbu
          | var | deref | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hd

/-- **RAISE-DR is a step of the pass** (round m570B; m551C's P-RAISE-DR): the anchor's Reorg-Subtype
    (`Value.RaiseDR_m385I.subtype`, congruence to the binding), the retarget facts of a current-frame
    update, F‴ₕ by `Env.PostWalkStepRD_m385I.fvh_m391A`; nothing below the anchor is visible; the
    outer frames are kept. It keeps or lowers `rlTrueCount` and lowers it or `openMbCount`. -/
theorem fold_pass_raiseDR_m570B {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {A : Lifetime → Prop}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) (h : Env.PostWalkStepRD_m385I D Δ Γ₀ Tr Ω Ω') :
    Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ (Ω'.rlTrueCount < Ω.rlTrueCount ∨
      (Ω'.rlTrueCount = Ω.rlTrueCount ∧ Ω'.openMbCount < Ω.openMbCount)) := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have h₀ := h
  obtain ⟨i, x, root, out, Q, K, K', P, C, -, hget, hQ, hrK, hwK, hrw, hto, rfl, hcur⟩ := h
  obtain ⟨-, hKv', hKmb, -, -⟩ := hrw.ends
  set Γh := Env.hctx Γ₀ Ω
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hwfRoot := hwf.bindingsWf _ hmem
  have halRoot : root.AllValidLifetimes Γh := hwf.allLive_read_hctx hrootRead
  have hHL : root.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ₀ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
  have hrE : EnvRead Ω ⟨i, Q⟩ K := .base hl hrK
  have hwE : EnvWrite Ω ⟨i, Q⟩ K' (Ω.update i out) := .base hl hwK rfl
  /- the Reorg-Subtype at the anchor -/
  have hsubK := hrw.subtype hD Ω.loanSet hrE.loanSet_subset
  have hs : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq_at_m109C hD Q hQ hrK hwK hto hwfRoot.to_allowDead
      hrootRead.loanSet_subset hsubK
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs) hrw.wf.2
  have halOut := halRoot.write hwK (hrw.allValid (halRoot.read hrK))
  obtain ⟨hmbOut, hsbOut⟩ := hs.linked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead)
    (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead)
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs halOut hwfOut hmbOut hsbOut
    (hwK.acKept hrK hQ.bot_not_mem hrw.anchors)
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  have hvv := Env.VariantsValid.update_of_hiddenWf_m637 hwf'.allLive hhw hget hb.hidden_eq
    (hwK.toBC_congr hrK hto)
  have hreorg : Reorg D Δ Γ₀ Ω Γ₀ (Ω.update i out) :=
    Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive hvv)
  have hhid : (Ω.update i out).hidden = Ω.hidden := hb.hidden_eq
  have hancE : (Ω.update i out).anchors = Ω.anchors := hb.anchors_eq
  have hto' : out.toBC = root.toBC := hwK.toBC_congr hrK hto
  have htoE : (Ω.update i out).toBC = Ω.toBC := Env.toBC_update_of_toBC hl hto'
  have hres : root.ResKept out := Write.resKept_of_kept hwK hrK hrw.resKept
  have hf := Env.RetargetFacts.updateCur hhw hinv.outerRevealedCovered hget hcur hb hhid hto' hres
  /- F‴ₕ of the target: the walk's RAISE-DR transport -/
  have hfva : Env.FksViewHidUnprot_m112D D Δ Γ₀ (Ω.update i out) := by
    have hI := Env.SimInvariant.toEC_m90I hinv
    have hsrc : Env.FksViewHidUnprot_m112D D Δ Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hI.fksViewHidUnprot
    exact h₀.fvh_m391A hsrc hhid hancE
  have hinv' : Env.SimInvariant D Δ Γ₀ [] (Ω.update i out) :=
    hf.simInvariantCur_m144A hinv (Env.update_rest hget out) hcur
      (hfvf := fun _ => by simpa [Env.consAnonList] using hfva)
      (hpin2V := (by simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V :
        Env.CurHiddenPinned2V Γ₀ Ω).writeOfSub_m216A hget hrK hwK hhid
        (fun p => by rw [hancE])
        fun U ℓ' α₀' b' τ0 τp w hmU hal hcurU hbU => by
          have hpalU := Value.PinnableAlong.suffix_of_read hwK.readback hal
          obtain ⟨w₀, hrK₀, hpalK₀⟩ := raiseDR_pin_back_m570B hrw hmU hpalU
          have hpalQ : root.PinnableAlong (fun η => η = b' ∨ η ∈ Ω.chain b') Q := by
            intro P₁ e₁ P₂ y₁ hP₁ hy hbl
            have hQ₁ : ∀ U₁, P₁ ≠ Q ++ U₁ := fun U₁ hU₁ => by
              have := congrArg List.length hP₁
              rw [hU₁] at this
              simp only [List.length_append, List.length_cons] at this
              omega
            obtain ⟨y', hy', hrel'⟩ := Write.read_fwd_nonext hwK hrK hQ₁ hy
            refine hal P₁ e₁ (P₂ ++ U) y' (by rw [hP₁, List.append_assoc, List.cons_append]) hy' ?_
            rcases hrel' with rfl | ⟨T', hWT, hwT, -⟩
            · exact hbl
            · cases T' with
              | nil => exact (hQ₁ [] (by simpa using hWT.symm)).elim
              | cons _ _ => exact ((Write.head_cons hwT).1 _).mpr hbl
          have hpalRoot : root.PinnableAlong (fun η => η = b' ∨ η ∈ Ω.chain b') (Q ++ U) := by
            intro P₁ e₁ P₂ y₁ hP₁ hy hbl
            rcases List.append_eq_append_iff.mp hP₁ with ⟨R, hR, hR'⟩ | ⟨R, hR, hR'⟩
            · cases R with
              | nil =>
                  rw [List.append_nil] at hR
                  subst hR
                  cases Read.det hy hrK
                  exact hpalK₀ [] e₁ P₂ K hR' (.base rfl rfl) hbl
              | cons e₂ R' =>
                  subst hR
                  obtain ⟨m₁, hm₁, hmR⟩ := hy.split
                  cases Read.det hm₁ hrK
                  exact hpalK₀ (e₂ :: R') e₁ P₂ y₁ (by simpa [List.cons_append] using hR') hmR hbl
            · cases R with
              | nil =>
                  rw [List.append_nil] at hR
                  subst hR
                  cases Read.det hy hrK
                  exact hpalK₀ [] e₁ P₂ K (by simpa using hR'.symm) (.base rfl rfl) hbl
              | cons e₂ R' => exact hpalQ P₁ e₂ R' y₁ hR hy hbl
          exact (by simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V :
            Env.CurHiddenPinned2V Γ₀ Ω) ⟨i, Q ++ U⟩ ℓ' α₀' b' τ0 τp w₀ (.base hl (hrK.append hrK₀))
            hcurU ⟨x, root, hget, hpalRoot⟩ hbU)
  /- the visible dead pins: nothing below the anchor is visible -/
  have hdvp' := hdvp.write_noVisibleBelow hwE (fun e S hv => by
      obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hv
      rw [hKv' e] at hd
      cases hd)
    (fun ℓ α₀ τ_p_0 τ_p v_c => hKmb ℓ α₀ none τ_p_0 τ_p v_c)
  /- the caller-frame facts: the payloads of an LLBCα subtyping are kept; the outer frames too -/
  have hout : (Ω.update i out).outFrames = Ω.outFrames := Env.outFrames_update_of_lt Ω i out hcur
  have hfr : Call.Env.FoldPassFramed Ω (Ω.update i out) := by
    refine ⟨fun Γv hv => Env.VarPayloadsFrozen.write_samePayloads (Γ := Γv) hv hrE hwE
      (fun hm => hQ.var_not_mem hm) (Call.subtype_varPayloads hsubK), ?_,
      Env.upConstraints_update Ω i out⟩
    rw [hout]
    exact Call.FrameTransport.refl _
  /- the measure -/
  have hbQ : PathElem.bot ∉ Q := hQ.var_bot_not_mem.2
  have h1 := hwK.openMbCount_add hrK hbQ (Value.FoldedSpineAlong.noVml hQ)
  have h2 := hwK.rlTrueCount_add hrK
  have henv := EnvWrite.rlTrueCount_add (π := ⟨i, []⟩) (nv := out) (.base hl (.base rfl rfl))
    (.base hl (Write.base rfl rfl) rfl)
  change (Ω.update i out).rlTrueCount + root.rlTrueCount = Ω.rlTrueCount + out.rlTrueCount
    at henv
  have hprog : (Ω.update i out).rlTrueCount < Ω.rlTrueCount ∨
      ((Ω.update i out).rlTrueCount = Ω.rlTrueCount ∧
        (Ω.update i out).openMbCount < Ω.openMbCount) := by
    obtain ⟨hle, hlt | hlt⟩ := hrw.rlMb_m570B
    · exact .inl (by omega)
    · by_cases heq : K'.rlTrueCount = K.rlTrueCount
      · exact .inr ⟨by omega, Env.openMbCount_update_lt hget (by omega)⟩
      · exact .inl (by omega)
  have h0 : Env.FoldPassStep0 D Δ Γ₀ A Ω (Ω.update i out) :=
    ⟨hreorg, hinv', htoE, hdvp', hhid, fun q => by rw [hancE], hfr⟩
  exact ⟨⟨hreorg, hinv', htoE, hdvp', hhid, fun q => by rw [hancE], hfr,
    fun _ _ _ hL _ _ _ =>
      (Env.FoldPassCarry.of_outFrames_eq hout hhid (fun q => by rw [hancE])).toX hL,
    .single_move h0 (.cur hout), Env.ffOrBS_m533B hinv'⟩, hprog⟩

/-- **A RAISE-DR candidate gives a step of the pass with progress** (round m570B). -/
theorem fold_pass_passRaiseDR_m570B {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {A : Lifetime → Prop}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (hdvp : Env.DeadVisiblePinnedP A Ω)
    (h : Env.PassRaiseDR_m570B D Δ Γ₀ Ω) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ (Ω'.rlTrueCount < Ω.rlTrueCount ∨
      (Ω'.rlTrueCount = Ω.rlTrueCount ∧ Ω'.openMbCount < Ω.openMbCount)) := by
  obtain ⟨Tr, Ω', hst⟩ := h
  exact ⟨Ω', fold_pass_raiseDR_m570B hinv hdvp hst⟩

end BorrowCheck.LLBCA

end
