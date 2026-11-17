module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ArlLoanPath
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ActCongAt

/-!
# The congruence image along the transparent descent of an activated reserved loan's re-check
(round m94A, `reports/bc3-wA-m94.md`; plan R2′ of `reports/bc3-wC-m85.md` (e))

The exit walk's WRAP below a `⊥` of `u = ARL(…, β, τ_f, FML(γ, v))`'s stored type finds the `⊥`
by the transparent descent of the re-check `⌊γ mut toBC v⌋ ≤ ⌊β mut τ_f⌋`
(`BC.SubtypeTF.arlTop_inv`), which passes the `-Right` layers of the target
(`BC.Ty.ArlPathAt`). The clause `Env.ActWrapCrossImg_m80I` that the step records asks the `⊥` to
be a congruence image (`Value.CongAt_m80I`, with the transparent type steps of round m94A). The
descent's outcome `BC.SubtypeTF.ArlPre` does not record that the structural steps above the `⊥`
were congruences (a mutable borrow related only by Subtype-MutableBorrow-Dead-Right stops the
descent, but the outcome does not say so), so this file re-runs the descent with one more
conjunct:

* `BC.Ty.ArlCongAt_m94A`: the type-level congruence path — the source's structural heads matched
  with heads of the same kind of the target (box, tuple, constructor (same name and index), a
  constructor below an ADT type at its instantiated field types, mutable borrow at its current
  type), the target's `-Right` layers passed while the source is a structural head;
* `BC.SubtypeTF.arlChild_stepC_m94A`, `arlPath_stepC_m94A`, `arlPath_invC_m94A`,
  `arlTop_invC_m94A`: copies of `BC.SubtypeTF.arlChild_step`, `arlPath_step`, `arlPath_inv`,
  `arlTop_inv` whose node-judgement outcome (`BC.SubtypeTF.ArlPreC_m94A`,
  `BC.SubtypeTF.ArlPreTopC_m94A`) also gives `BC.Ty.ArlCongAt_m94A` to the judged node's image;
* `Value.congAt_of_arlCong_m94A`: on a structural path of a value, the type-level congruence path
  is the value-level congruence image;
* `Env.ActWrapCrossImg_m80I.fml_of_arlCongBot_m94A`: the clause at the WRAP below a `⊥` found by the
  descent (closes conjunct (7) of the residue `Env.exitLiveWalk_arlCrossOther_res`).

Proof-only; no rule, invariant or simulation definition is changed.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- Proof-only (round m94A): **the type-level congruence path of `P` from the source `σ` in the
    target `τ` reaches `u`**: structural heads of the source matched with target heads of the same
    kind (Subtype-Box, -Tuple, -Cons, -Cons-Adt, -MutableBorrow), and the target's transparent
    `-Right` layers (mutable / shared loan, reserved loan into the mutable loan of its future type,
    reserved borrow into the mutable borrow it reverses) passed without consuming a path element
    while the source is a structural head. -/
inductive Ty.ArlCongAt_m94A (D : DeclCtx) : Ty → Ty → PathElems → Ty → Prop
  | nil {σ τ : Ty} : Ty.ArlCongAt_m94A D σ τ [] τ
  | mutLoan {σ τ u : Ty} {ρ : Option LftVar} {P : PathElems} :
      σ.StructHead → Ty.ArlCongAt_m94A D σ τ P u → Ty.ArlCongAt_m94A D σ (.mutLoan ρ τ) P u
  | shrLoan {σ τ u : Ty} {ρ : Option LftVar} {P : PathElems} :
      σ.StructHead → Ty.ArlCongAt_m94A D σ τ P u → Ty.ArlCongAt_m94A D σ (.shrLoan ρ τ) P u
  | resLoan {σ u τ_p τ_c τ_f : Ty} {α β : Option LftVar} {P : PathElems} :
      σ.StructHead → Ty.ArlCongAt_m94A D σ (.mutLoan β τ_f) P u →
      Ty.ArlCongAt_m94A D σ (.resLoan α τ_p τ_c β τ_f) P u
  | resBorrow {σ u τ_p τ_f : Ty} {α β : Option LftVar} {P : PathElems} :
      σ.StructHead → Ty.ArlCongAt_m94A D σ (.mutBorrow β τ_f τ_p) P u →
      Ty.ArlCongAt_m94A D σ (.resBorrow α τ_p β τ_f) P u
  | box {σ τ u : Ty} {P : PathElems} :
      Ty.ArlCongAt_m94A D σ τ P u → Ty.ArlCongAt_m94A D (.box σ) (.box τ) (.deref :: P) u
  | tuple {σs τs : List Ty} {i : Nat} {σ τ u : Ty} {P : PathElems} :
      σs[i]? = some σ → τs[i]? = some τ → Ty.ArlCongAt_m94A D σ τ P u →
      Ty.ArlCongAt_m94A D (.tuple σs) (.tuple τs) (.field i :: P) u
  | cons {T : String} {n k : Nat} {τs υs τs' υs' : List Ty} {υ υ' u : Ty} {P : PathElems} :
      υs[k]? = some υ → υs'[k]? = some υ' → Ty.ArlCongAt_m94A D υ υ' P u →
      Ty.ArlCongAt_m94A D (.cons T n τs υs) (.cons T n τs' υs') (.field k :: P) u
  | consAdt {T : String} {T_d : TypeDecl} {n k : Nat} {αs : List (Option Lifetime)}
      {τs υs τs' : List Ty} {υ F u : Ty} {P : PathElems} :
      D.HasTypeDecl T T_d → T_d.ctorExists n = [] → (T_d.fieldTypes n αs τs')[k]? = some F →
      υs[k]? = some υ → Ty.ArlCongAt_m94A D υ F P u →
      Ty.ArlCongAt_m94A D (.cons T n τs υs) (.adt T (αs.map LftVar.ofOpt) τs') (.field k :: P) u
  | mutBorrow {α β : Option LftVar} {p c p' c' u : Ty} {P : PathElems} :
      Ty.ArlCongAt_m94A D c c' P u →
      Ty.ArlCongAt_m94A D (.mutBorrow α p c) (.mutBorrow β p' c') (.deref :: P) u

/-- The transparent layers of a target passed at the empty path, for a structural source. -/
theorem Ty.ArlCongAt_m94A.of_nilPath {D : DeclCtx} {σ τ τ₀ u : Ty} {P : PathElems}
    (hσ : σ.StructHead) (hp : Ty.ArlPathAt D τ [] τ₀) (h : Ty.ArlCongAt_m94A D σ τ₀ P u) :
    Ty.ArlCongAt_m94A D σ τ P u := by
  generalize hQ : ([] : PathElems) = Q at hp
  induction hp with
  | nil => exact h
  | box => cases hQ
  | tuple => cases hQ
  | cons => cases hQ
  | mutBorrow => cases hQ
  | consAdt => cases hQ
  | mutLoan _ ih => exact .mutLoan hσ (ih h hQ)
  | shrLoan _ ih => exact .shrLoan hσ (ih h hQ)
  | resLoan _ ih => exact .resLoan hσ (ih h hQ)
  | resBorrow _ ih => exact .resBorrow hσ (ih h hQ)

/-- **A structural step of a subtyping is a congruence of the same kind** (trans-free): a
    structural source below a target that has the same structural step relates heads of the same
    kind (a box is never below a mutable borrow type, a tuple never below a constructor type, two
    constructor types share the name and the index). -/
theorem Ty.ArlCongAt_m94A.headStep {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {σ τ₀ σ₀ τu t : Ty} {e : PathElem} {Q : PathElems} (hs : SubtypeTF D Δ Γ Α σ τ₀)
    (h₁ : Ty.StructAt σ [e] σ₀) (h₂ : Ty.StructAt τ₀ [e] τu)
    (hc : Ty.ArlCongAt_m94A D σ₀ τu Q t) : Ty.ArlCongAt_m94A D σ τ₀ (e :: Q) t := by
  cases h₁ with
  | box h =>
      cases h
      cases h₂ with
      | box h' =>
          cases h'
          exact .box hc
      | mutBorrow h' =>
          exfalso
          cases hs with
          | refl he => cases he
          | mutBorrowDeadRight _ _ _ _ hc' => exact absurd hc'.toShape (by simp [Ty.shape])
          | _ =>
              subst_vars
              simp only [reduceCtorEq] at *
  | mutBorrow h =>
      cases h
      cases h₂ with
      | mutBorrow h' =>
          cases h'
          exact .mutBorrow hc
      | box h' =>
          exfalso
          cases hs with
          | refl he => cases he
          | _ =>
              subst_vars
              simp only [reduceCtorEq] at *
  | tuple hget h =>
      cases h
      cases h₂ with
      | tuple hget' h' =>
          cases h'
          exact .tuple hget hget' hc
      | cons hget' h' =>
          exfalso
          cases hs with
          | refl he => cases he
          | mutBorrowDeadRight h1 => cases h1
          | _ =>
              subst_vars
              simp only [reduceCtorEq] at *
  | cons hget h =>
      cases h
      cases h₂ with
      | tuple hget' h' =>
          exfalso
          cases hs with
          | refl he => cases he
          | mutBorrowDeadRight h1 => cases h1
          | _ =>
              subst_vars
              simp only [reduceCtorEq] at *
      | @cons T' n' τs' υs' k' υ' _ _ hget' h' =>
          cases h'
          obtain ⟨rfl, rfl⟩ : _ ∧ _ := by
            cases hs with
            | refl he =>
                simp only [Ty.cons.injEq] at he
                exact ⟨he.1, he.2.1⟩
            | cons h0 h1 =>
                simp only [Ty.cons.injEq] at h0 h1
                obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
                obtain ⟨rfl, rfl, -, rfl⟩ := h1
                exact ⟨rfl, rfl⟩
            | mutBorrowDeadRight h1 => cases h1
            | _ =>
                subst_vars
                simp only [reduceCtorEq] at *
          exact .cons hget hget' hc

/-- `SubtypeTF.arlChild_step` (round m4 version) with the congruence step of the child. -/
theorem SubtypeTF.arlChild_stepC_m94A {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {σ σ₀ τ₀ : Ty} {e : PathElem} {Α₀ : LftSet} (hσ : σ.StructHead) (hwf : σ.WellFormed D Δ)
    (h₁ : Ty.StructAt σ [e] σ₀) (hh : τ₀.ArlHead ∨ τ₀.ArlStopNode)
    (hs : SubtypeTF D Δ Γ Α₀ σ τ₀) :
    (∃ τu, (∀ {Q t'}, Ty.ArlPathAt D τu Q t' → Ty.ArlPathAt D τ₀ (e :: Q) t') ∧
      τu.lifetimes ⊆ τ₀.lifetimes ∧
      SubtypeTF D Δ Γ (Ty.alphaS Γ Α₀ σ [e]) σ₀ τu ∧
      (∀ σ₀' σ', Ty.ReplaceAt σ [e] σ₀ σ₀' σ' →
        SubtypeTF D Δ Γ (Ty.alphaS Γ Α₀ σ [e]) σ₀' τu → SubtypeTF D Δ Γ Α₀ σ' τ₀) ∧
      (∀ {Q t'}, Ty.ArlCongAt_m94A D σ₀ τu Q t' → Ty.ArlCongAt_m94A D σ τ₀ (e :: Q) t')) ∨
      SubtypeTF.ArlPreJ D Δ Γ Α₀ σ τ₀ := by
  rcases hh with hh | ⟨T', αs, τs', rfl⟩
  · rcases SubtypeTF.structPath_inv h₁ hwf hs with ⟨τu, hstu, hsu, hru⟩ |
        ⟨Q₁, e', Q₂, τ₁, hQ, hst₁, hn⟩ | hdr
    rotate_right
    · obtain ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, hQ, hσ₁, hτ₁, hodr⟩ := hdr
      cases Q₁ with
      | cons x Q₁' =>
          simp only [List.cons_append, List.cons.injEq, List.nil_eq, List.append_eq_nil_iff,
            reduceCtorEq, and_false] at hQ
      | nil =>
          cases hσ₁
          cases hτ₁
          simp only [Ty.alphaS] at hodr
          obtain ⟨hf, hc⟩ := SubtypeTF.DeadRightAlongF.node hwf hs hodr
          exact .inr (.inr (.inr ⟨.inl ⟨β, τ'_p, τ'_c, rfl, hodr.1⟩, hf, hc⟩))
    · refine .inl ⟨τu, fun h => ?_, (Ty.ArlPathAt.of_structAt (D := D) hstu).lifetimes_subset,
        hsu, hru, fun hc => Ty.ArlCongAt_m94A.headStep hs h₁ hstu hc⟩
      simpa only [List.singleton_append] using (Ty.ArlPathAt.of_structAt (D := D) hstu).append h
    · exfalso
      cases Q₁ with
      | nil =>
          cases hst₁
          exact hn hh
      | cons x Q₁' =>
          simp only [List.cons_append, List.cons.injEq, List.nil_eq, List.append_eq_nil_iff,
            reduceCtorEq, and_false] at hQ
  · obtain ⟨n, τs, υs, T_d, αs', rfl, hd, rfl, hex, hall, hlen, hreb⟩ :=
      SubtypeTF.structHead_adt_inv_arlLoan hσ hs
    cases h₁ with
    | @cons _ _ _ _ k υ _ _ hget h₂ =>
        have hυ : σ₀ = υ := by
          cases h₂
          rfl
        subst hυ
        obtain ⟨F, hF⟩ := hlen k σ₀ hget
        have hα : Ty.alphaS Γ Α₀ (.cons T' n τs υs) [.field k] = Α₀ := by
          simp only [Ty.alphaS, hget]
        have hsu : SubtypeTF D Δ Γ (Ty.alphaS Γ Α₀ (.cons T' n τs υs) [.field k]) σ₀ F := by
          rw [hα]
          exact hall k σ₀ F hget hF
        refine .inl ⟨F, fun h => .consAdt hd hex hF h,
          Ty.ArlPathAt.fieldType_lifetimes_subset hF, hsu, fun σ₀' σ' hr hw => ?_,
          fun hc => .consAdt hd hex hF hget hc⟩
        rw [hα] at hw
        cases hr with
        | cons hg hr' =>
            rw [hget] at hg
            cases hg
            cases hr'
            obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp hget
            refine hreb _ (List.length_set ..) fun k' υ' F' hυ' hF' => ?_
            by_cases hkk : k' = k
            · subst hkk
              rw [List.getElem?_set_self hk] at hυ'
              cases hυ'
              rw [hF] at hF'
              cases hF'
              exact hw
            · rw [List.getElem?_set_ne (Ne.symm hkk)] at hυ'
              exact hall k' υ' F' hυ' hF'

/-- Proof-only (round m94A): `SubtypeTF.ArlPre` with the type-level congruence path to the
    judged node's image. -/
def SubtypeTF.ArlPreC_m94A (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) (σ τ : Ty)
    (P : PathElems) : Prop :=
  ∃ P₁ P₂ u₁ t Α', P = P₁ ++ P₂ ∧ Ty.StructAt σ P₁ u₁ ∧ Ty.ArlPathAt D τ P₁ t ∧
    SubtypeTF.ArlPreJ D Δ Γ Α' u₁ t ∧
    (AlphaRetarget Γ Α' (Ty.alphaS Γ Α σ P₁) ∨ Ty.ArlHasShr D τ P₁) ∧
    (∀ w σ', Ty.ReplaceAt σ P₁ u₁ w σ' → SubtypeTF D Δ Γ Α' w t → SubtypeTF D Δ Γ Α σ' τ) ∧
    Ty.ArlCongAt_m94A D σ τ P₁ t

/-- `SubtypeTF.ArlPre.of_peel` with the congruence path (the layers of the peel). -/
theorem SubtypeTF.ArlPreC_m94A.of_peel {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α₀ : LftSet} {σ τ τ₀ : Ty} {P : PathElems} (hσ : σ.StructHead)
    (hp : Ty.ArlPathAt D τ [] τ₀)
    (hj : SubtypeTF.ArlPreJ D Δ Γ Α₀ σ τ₀) (hi : AlphaRetarget Γ Α₀ Α ∨ Ty.ArlHasShr D τ [])
    (hr : ∀ σ', SubtypeTF D Δ Γ Α₀ σ' τ₀ → SubtypeTF D Δ Γ Α σ' τ) :
    SubtypeTF.ArlPreC_m94A D Δ Γ Α σ τ P := by
  refine ⟨[], P, σ, τ₀, Α₀, rfl, .nil, hp, hj, ?_, fun w σ' hr' hw => ?_,
    Ty.ArlCongAt_m94A.of_nilPath hσ hp .nil⟩
  · rcases hi with hi | hi
    · left
      simpa only [Ty.alphaS] using hi
    · exact .inr hi
  · cases hr'
    exact hr w hw

/-- Proof-only (round m110A, `reports/bc3-wA-m110.md`, task 3): `SubtypeTF.ArlFound` with the
    type-level congruence path to the found node's image (the copy of the found outcome that
    round m94A left out). -/
def SubtypeTF.ArlFoundC_m110A (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) (σ τ : Ty)
    (P : PathElems) (u : Ty) : Prop :=
  ∃ t Α', Ty.ArlPathAt D τ P t ∧ t.ArlHead ∧ SubtypeTF D Δ Γ Α' u t ∧
    LftSet.ArlBound Γ Α τ Α' ∧
    (∀ w σ', Ty.ReplaceAt σ P u w σ' → SubtypeTF D Δ Γ Α' w t → SubtypeTF D Δ Γ Α σ' τ) ∧
    Ty.ArlCongAt_m94A D σ τ P t

/-- `SubtypeTF.arlPath_step` with the congruence path in both outcomes (node judgement: round
    m94A; found node: round m110A). -/
theorem SubtypeTF.arlPath_stepC_m94A {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {σ σ₀ u : Ty}
    {e : PathElem} {P : PathElems} (hσ : σ.StructHead) (hwf : σ.WellFormed D Δ)
    (h₁ : Ty.StructAt σ [e] σ₀)
    (hrep : ∀ P' u' w σ', Ty.ReplaceAt σ (e :: P') u' w σ' →
      ∃ σ₀', Ty.ReplaceAt σ₀ P' u' w σ₀' ∧ Ty.ReplaceAt σ [e] σ₀ σ₀' σ')
    (ih : ∀ {Α : LftSet} {τ : Ty}, SubtypeTF D Δ Γ Α σ₀ τ →
      SubtypeTF.ArlFoundC_m110A D Δ Γ Α σ₀ τ P u ∨ SubtypeTF.ArlPreC_m94A D Δ Γ Α σ₀ τ P)
    {Α : LftSet} {τ : Ty} (h : SubtypeTF D Δ Γ Α σ τ) :
    SubtypeTF.ArlFoundC_m110A D Δ Γ Α σ τ (e :: P) u ∨
      SubtypeTF.ArlPreC_m94A D Δ Γ Α σ τ (e :: P) := by
  rcases SubtypeTF.arlPeel (τ.size + 1) (Nat.lt_succ_self _) hσ h with
    ⟨τ₀, Α₀, hp, hh, hs, hb, hi, hr⟩ | ⟨τ₀, Α₀, hp, hj, hi, hr⟩
  swap
  · exact .inr (SubtypeTF.ArlPreC_m94A.of_peel hσ hp hj hi hr)
  rcases SubtypeTF.arlChild_stepC_m94A hσ hwf h₁ hh hs with
    ⟨τu, hstep, hlu, hsu, hru, hcg⟩ | hjDR
  swap
  · exact .inr (SubtypeTF.ArlPreC_m94A.of_peel hσ hp hjDR hi hr)
  rcases ih hsu with ⟨t, Α', hpt, hht, hut, hbt, hrt, hct⟩ |
      ⟨P₁, P₂, u₁, t, Α', hP, hst, hpt, hjt, hit, hrt, hct⟩
  · refine .inl ⟨t, Α', hp.stepWith hstep hpt, hht, hut, ?_, fun w σ' hr' hw => ?_,
      Ty.ArlCongAt_m94A.of_nilPath hσ hp (hcg hct)⟩
    · exact hb.trans (LftSet.ArlBound.of_alphaS.trans hbt hlu) hp.lifetimes_subset
    · obtain ⟨σ₀', hr₀, hr₁⟩ := hrep P u w σ' hr'
      exact hr σ' (hru σ₀' σ' hr₁ (hrt w σ₀' hr₀ hw))
  · refine .inr ⟨e :: P₁, P₂, u₁, t, Α', by rw [hP]; rfl, h₁.cons_arlLoan hst,
      hp.stepWith hstep hpt, hjt, ?_, fun w σ' hr' hw => ?_,
      Ty.ArlCongAt_m94A.of_nilPath hσ hp (hcg hct)⟩
    · rcases hi with hi | hi
      · rcases hit with hit | hit
        · left
          rw [Ty.alphaS_cons_arlLoan h₁]
          exact hit.trans_arlLoan (AlphaRetarget.alphaS_arlLoan hst
            (AlphaRetarget.alphaS_arlLoan h₁ hi))
        · exact .inr (Ty.ArlHasShr.stepWith hp hstep hit)
      · exact .inr hi.nil_any
    · obtain ⟨σ₀', hr₀, hr₁⟩ := hrep P₁ u₁ w σ' hr'
      exact hr σ' (hru σ₀' σ' hr₁ (hrt w σ₀' hr₀ hw))

/-- `SubtypeTF.arlPath_inv` with the congruence path in both outcomes. -/
theorem SubtypeTF.arlPath_invC_m94A {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ {σ P u}, Ty.StructAt σ P u → u.StructHead →
      (∀ T n τs υs, u ≠ .cons T n τs υs) → ∀ {Α : LftSet} {τ : Ty},
      σ.WellFormed D Δ → SubtypeTF D Δ Γ Α σ τ →
      SubtypeTF.ArlFoundC_m110A D Δ Γ Α σ τ P u ∨ SubtypeTF.ArlPreC_m94A D Δ Γ Α σ τ P := by
  intro σ P u hσ hu hnc
  induction hσ with
  | nil =>
      intro Α τ _ h
      rcases SubtypeTF.arlPeel (τ.size + 1) (Nat.lt_succ_self _) hu h with
        ⟨τ₀, Α₀, hp, hh, hs, hb, -, hr⟩ | ⟨τ₀, Α₀, hp, hj, hi, hr⟩
      · rcases hh with hh | ⟨T', αs, τs', rfl⟩
        · refine .inl ⟨τ₀, Α₀, hp, hh, hs, hb, fun w σ' hrep hw => ?_,
            Ty.ArlCongAt_m94A.of_nilPath hu hp .nil⟩
          cases hrep
          exact hr w hw
        · obtain ⟨n, τs, υs, -, -, rfl, -⟩ := SubtypeTF.structHead_adt_inv_arlLoan hu hs
          exact absurd rfl (hnc _ n τs υs)
      · exact .inr (SubtypeTF.ArlPreC_m94A.of_peel hu hp hj hi hr)
  | @box σ₀ u P hσ₀ ih =>
      intro Α τ hwf h
      have hwf₀ := Ty.WellFormed.box_iff.mp hwf
      refine SubtypeTF.arlPath_stepC_m94A (show (Ty.box σ₀).StructHead from trivial) hwf
        (.box .nil) (fun P' u' w σ' hr => ?_) (fun h' => ih hu hnc hwf₀ h') h
      cases hr with
      | box hr' => exact ⟨_, hr', .box .nil⟩
  | @tuple σs i σ₀ u P hget hσ₀ ih =>
      intro Α τ hwf h
      have hwf₀ := Ty.WellFormed.tuple_iff.mp hwf _ (List.mem_of_getElem? hget)
      refine SubtypeTF.arlPath_stepC_m94A (show (Ty.tuple σs).StructHead from trivial) hwf
        (.tuple hget .nil) (fun P' u' w σ' hr => ?_) (fun h' => ih hu hnc hwf₀ h') h
      cases hr with
      | tuple hg hr' =>
          rw [hget] at hg
          cases hg
          exact ⟨_, hr', .tuple hget .nil⟩
  | @cons T n τs υs k υ u P hget hσ₀ ih =>
      intro Α τ hwf h
      have hwf₀ := (Ty.WellFormed.cons_iff.mp hwf).2.2 _ (List.mem_of_getElem? hget)
      refine SubtypeTF.arlPath_stepC_m94A (show (Ty.cons T n τs υs).StructHead from trivial) hwf
        (.cons hget .nil) (fun P' u' w σ' hr => ?_) (fun h' => ih hu hnc hwf₀ h') h
      cases hr with
      | cons hg hr' =>
          rw [hget] at hg
          cases hg
          exact ⟨_, hr', .cons hget .nil⟩
  | @mutBorrow α τ_p τ_c u P hσ₀ ih =>
      intro Α τ hwf h
      have hwf₀ := (Ty.WellFormed.mutBorrow_iff.mp hwf).2.2.1
      refine SubtypeTF.arlPath_stepC_m94A
        (show (Ty.mutBorrow α τ_p τ_c).StructHead from trivial) hwf (.mutBorrow .nil)
        (fun P' u' w σ' hr => ?_) (fun h' => ih hu hnc hwf₀ h') h
      cases hr with
      | mutBorrow hr' => exact ⟨_, hr', .mutBorrow .nil⟩

/-- Proof-only (round m94A): `SubtypeTF.ArlPreTop` with the type-level congruence path from the
    loan's content to the judged node's image in the target `X`. -/
def SubtypeTF.ArlPreTopC_m94A (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet)
    (γ : Option Lifetime) (σ X : Ty) (P : PathElems) : Prop :=
  ∃ P₁ P₂ u₁ t Α', P = P₁ ++ P₂ ∧ Ty.StructAt σ P₁ u₁ ∧ Ty.ArlPathAt D X P₁ t ∧
    SubtypeTF.ArlPreJ D Δ Γ Α' u₁ t ∧
    (AlphaRetarget Γ Α' (Ty.alphaS Γ Α σ P₁) ∨ Ty.ArlHasShr D X P₁) ∧
    (∀ w σ', Ty.ReplaceAt σ P₁ u₁ w σ' → SubtypeTF D Δ Γ Α' w t →
      SubtypeTF D Δ Γ Α (.mutLoan (LftVar.ofOpt γ) σ') X) ∧
    Ty.ArlCongAt_m94A D σ X P₁ t

/-- Proof-only (round m110A): `SubtypeTF.ArlFoundTop` with the type-level congruence path from
    the loan's content to the found node's image in the target `X`. -/
def SubtypeTF.ArlFoundTopC_m110A (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet)
    (γ : Option Lifetime) (σ X : Ty) (P : PathElems) (u : Ty) : Prop :=
  ∃ t Α', Ty.ArlPathAt D X P t ∧ t.ArlHead ∧ SubtypeTF D Δ Γ Α' u t ∧
    LftSet.ArlBound Γ Α X Α' ∧
    (∀ w σ', Ty.ReplaceAt σ P u w σ' → SubtypeTF D Δ Γ Α' w t →
      SubtypeTF D Δ Γ Α (.mutLoan (LftVar.ofOpt γ) σ') X) ∧
    Ty.ArlCongAt_m94A D σ X P t

/-- Proof-only (round m94A): `SubtypeTF.ArlTopRes` with the congruence path in its second
    outcome; round m110A: also in its first. -/
def SubtypeTF.ArlTopResC_m94A (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet)
    (γ : Option Lifetime) (σ X : Ty) (P : PathElems) (u : Ty) : Prop :=
  SubtypeTF.ArlFoundTopC_m110A D Δ Γ Α γ σ X P u ∨ SubtypeTF.ArlPreTopC_m94A D Δ Γ Α γ σ X P ∨
    SubtypeTF.ArlLoanLevel D Δ Γ Α γ σ X

/-- Forgetting the congruence path. -/
theorem SubtypeTF.ArlTopResC_m94A.toTopRes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {γ : Option Lifetime} {σ X u : Ty} {P : PathElems}
    (h : SubtypeTF.ArlTopResC_m94A D Δ Γ Α γ σ X P u) : SubtypeTF.ArlTopRes D Δ Γ Α γ σ X P u := by
  rcases h with ⟨t, Α', hp, hh, hs, hb, hr, -⟩ | ⟨P₁, P₂, u₁, t, Α', hP, hst, hp, hj, hi, hr, -⟩ |
      h
  · exact .inl ⟨t, Α', hp, hh, hs, hb, hr⟩
  · exact .inr (.inl ⟨P₁, P₂, u₁, t, Α', hP, hst, hp, hj, hi, hr⟩)
  · exact .inr (.inr h)

/-- `SubtypeTF.ArlTopRes.of_path` with the congruence path. -/
theorem SubtypeTF.ArlTopResC_m94A.of_path {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {γ : Option Lifetime} {σ τ X u : Ty} {P : PathElems}
    (h : SubtypeTF.ArlFoundC_m110A D Δ Γ Α σ τ P u ∨ SubtypeTF.ArlPreC_m94A D Δ Γ Α σ τ P)
    (hpath : ∀ {Q t}, Ty.ArlPathAt D τ Q t → Ty.ArlPathAt D X Q t)
    (hcong : ∀ {Q t}, Ty.ArlCongAt_m94A D σ τ Q t → Ty.ArlCongAt_m94A D σ X Q t)
    (hbound : ∀ {B}, LftSet.ArlBound Γ Α τ B → LftSet.ArlBound Γ Α X B)
    (hreb : ∀ {σ'}, SubtypeTF D Δ Γ Α σ' τ →
      SubtypeTF D Δ Γ Α (.mutLoan (LftVar.ofOpt γ) σ') X) :
    SubtypeTF.ArlTopResC_m94A D Δ Γ Α γ σ X P u := by
  rcases h with ⟨t, Α', hp, hh, hs, hb, hr, hc⟩ | ⟨P₁, P₂, u₁, t, Α', hP, hst, hp, hj, hi, hr, hc⟩
  · exact .inl ⟨t, Α', hpath hp, hh, hs, hbound hb, fun w σ' hrep hw => hreb (hr w σ' hrep hw),
      hcong hc⟩
  · exact .inr (.inl ⟨P₁, P₂, u₁, t, Α', hP, hst, hpath hp, hj,
      hi.imp id fun hs => hs.lift hpath, fun w σ' hrep hw => hreb (hr w σ' hrep hw), hcong hc⟩)

/-- `SubtypeTF.ArlTopRes.lift` with the congruence path. -/
theorem SubtypeTF.ArlTopResC_m94A.lift {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α' : LftSet}
    {γ : Option Lifetime} {σ X' u : Ty} {P : PathElems}
    (h : SubtypeTF.ArlTopResC_m94A D Δ Γ Α' γ σ X' P u) {Α : LftSet} {X : Ty}
    (hpath : ∀ {Q t}, Ty.ArlPathAt D X' Q t → Ty.ArlPathAt D X Q t)
    (hcong : ∀ {Q t}, Ty.ArlCongAt_m94A D σ X' Q t → Ty.ArlCongAt_m94A D σ X Q t)
    (hbound : ∀ {B}, LftSet.ArlBound Γ Α' X' B → LftSet.ArlBound Γ Α X B)
    (hidx : ∀ {B Q}, (AlphaRetarget Γ B (Ty.alphaS Γ Α' σ Q) ∨ Ty.ArlHasShr D X' Q) →
      (AlphaRetarget Γ B (Ty.alphaS Γ Α σ Q) ∨ Ty.ArlHasShr D X Q))
    (hidx₀ : ∀ {B}, (AlphaRetarget Γ B Α' ∨ Ty.ArlHasShr D X' []) →
      (AlphaRetarget Γ B Α ∨ Ty.ArlHasShr D X []))
    (hreb : ∀ {s}, SubtypeTF D Δ Γ Α' s X' → SubtypeTF D Δ Γ Α s X) :
    SubtypeTF.ArlTopResC_m94A D Δ Γ Α γ σ X P u := by
  rcases h with ⟨t, Β, hp, hh, hs, hb, hr, hc⟩ | ⟨P₁, P₂, u₁, t, Β, hP, hst, hp, hj, hi, hr, hc⟩ |
      ⟨t, Β, hp, hj, hi, hr⟩
  · exact .inl ⟨t, Β, hpath hp, hh, hs, hbound hb, fun w σ' hrep hw => hreb (hr w σ' hrep hw),
      hcong hc⟩
  · exact .inr (.inl ⟨P₁, P₂, u₁, t, Β, hP, hst, hpath hp, hj, hidx hi,
      fun w σ' hrep hw => hreb (hr w σ' hrep hw), hcong hc⟩)
  · exact .inr (.inr ⟨t, Β, hpath hp, hj, hidx₀ hi, fun s hs => hreb (hr s hs)⟩)

/-- **`SubtypeTF.arlTop_inv` with the congruence path** (round m94A): the transparent descent of
    the re-check `mut_loan γ σ ≤ X` along a structural path of `σ`; its node-judgement outcome at a
    prefix also gives the type-level congruence path from `σ` to the judged node's image in `X`.
    Same recursion as `SubtypeTF.arlTop_inv`. -/
theorem SubtypeTF.arlTop_invC_m94A {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed) :
    ∀ (n : Nat) {Α : LftSet} {γ : Option Lifetime} {σ X : Ty} {P : PathElems} {u : Ty},
      X.size < n → Ty.StructAt σ P u → u.StructHead → (∀ T n τs υs, u ≠ .cons T n τs υs) →
      σ.WellFormed D Δ →
      SubtypeTF D Δ Γ Α (.mutLoan (LftVar.ofOpt γ) σ) X →
      SubtypeTF.ArlTopResC_m94A D Δ Γ Α γ σ X P u := by
  intro n
  induction n with
  | zero =>
      intro Α γ σ X P u hn
      exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
      intro Α γ σ X P u hn hσ hu hnc hwf h
      have hσh : σ.StructHead := Ty.StructAt.structHead hσ hu
      have hmono : ∀ {ρ : Option LftVar} {τ' : Ty} {B},
          LftSet.ArlBound Γ Α τ' B → LftSet.ArlBound Γ Α (.mutLoan ρ τ') B := fun hb =>
        hb.mono fun x hx => by
          simp only [Ty.lifetimes, Finset.mem_union]
          exact .inr hx
      cases h with
      | refl he =>
          subst he
          exact SubtypeTF.ArlTopResC_m94A.of_path
            (SubtypeTF.arlPath_invC_m94A hσ hu hnc hwf (.refl rfl))
            .mutLoan (.mutLoan hσh) hmono fun hw => .mutLoan (α := γ) (β := γ)
              (by simp only [LftVar.monadLift_eq_ofOpt])
              (by simp only [LftVar.monadLift_eq_ofOpt]) (.reflOld rfl) hw
      | @mutLoan _ _ _ _ α β τ₁ τ' h0 h1 hle hsub =>
          simp only [LftVar.monadLift_eq_ofOpt, Ty.mutLoan.injEq, LftVar.ofOpt_inj] at h0
          obtain ⟨rfl, rfl⟩ := h0
          subst h1
          exact SubtypeTF.ArlTopResC_m94A.of_path (SubtypeTF.arlPath_invC_m94A hσ hu hnc hwf hsub)
            .mutLoan (.mutLoan hσh) hmono
            fun hw => .mutLoan (by simp only [LftVar.monadLift_eq_ofOpt]) rfl hle hw
      | @mutLoanDeadLeft _ _ _ _ α τ₁ τ' h0 h1 hd hsub =>
          simp only [LftVar.monadLift_eq_ofOpt, Ty.mutLoan.injEq, LftVar.ofOpt_inj] at h0
          obtain ⟨rfl, rfl⟩ := h0
          subst h1
          exact SubtypeTF.ArlTopResC_m94A.of_path (SubtypeTF.arlPath_invC_m94A hσ hu hnc hwf hsub)
            id id id
            fun hw => .mutLoanDeadLeft (by simp only [LftVar.monadLift_eq_ofOpt]) rfl hd hw
      | @mutLoanRight _ _ _ _ ρ τ₁ τ' h0 h1 hsub =>
          subst h0 h1
          have hlt : τ'.size < n := by
            simp only [Ty.size] at hn
            omega
          exact (ih hlt hσ hu hnc hwf hsub).lift .mutLoan (.mutLoan hσh) hmono
            (fun hi => hi.imp id fun hs => hs.lift .mutLoan)
            (fun hi => hi.imp id fun hs => hs.lift .mutLoan) (.mutLoanRight rfl rfl)
      | @mutLoanRightForget _ _ _ _ ρ τ₁ τ' h0 h1 hsub hf =>
          subst h0 h1
          have hlt : τ'.size < n := by
            simp only [Ty.size] at hn
            omega
          by_cases hρ : LftDead Γ ρ
          · rw [LftCtx.kill_eq_of_dead hρ] at hsub
            exact (ih hlt hσ hu hnc hwf hsub).lift .mutLoan (.mutLoan hσh) hmono
              (fun hi => hi.imp id fun hs => hs.lift .mutLoan)
              (fun hi => hi.imp id fun hs => hs.lift .mutLoan) (.mutLoanRight rfl rfl)
          · exact .inr (.inr ⟨_, Α, .nil,
              .inr (.inl ⟨ρ, τ', by simp only [LftVar.monadLift_eq_ofOpt], hρ, hsub, hf⟩),
              .inl AlphaRetarget.same, fun _ hs => hs⟩)
      | @shrLoanRight _ _ _ _ ρ τ₁ τ' h0 h1 hsub =>
          subst h0 h1
          have hlt : τ'.size < n := by
            simp only [Ty.size] at hn
            omega
          refine (ih hlt hσ hu hnc hwf hsub).lift .shrLoan (.shrLoan hσh) (fun hb => ?_)
            (fun {_ Q} _ => .inr ⟨[], Q, _, _, rfl, .nil⟩)
            (fun _ => .inr ⟨[], [], _, _, rfl, .nil⟩) (.shrLoanRight rfl rfl)
          refine LftSet.ArlBound.trans ?_ hb fun x hx => ?_
          · simpa only [LftVar.monadLift_eq_ofOpt] using
              (LftSet.ArlBound.insert_shrLoan (Γ := Γ) (Α := Α) (ρ := ρ) (τ' := τ'))
          · simp only [Ty.lifetimes, Finset.mem_union]
            exact .inr hx
      | @resLoanRight _ _ _ _ α β τ_p τ_c τ_f h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
          subst h1
          simp only [LftVar.monadLift_eq_ofOpt] at hsub hn ⊢
          have hlt : Ty.size (.mutLoan (LftVar.ofOpt β) τ_f) < n := by
            simp only [Ty.size] at hn ⊢
            omega
          refine (ih hlt hσ hu hnc hwf hsub).lift .resLoan (.resLoan hσh)
            (fun hb => hb.mono fun x hx => ?_)
            (fun hi => hi.imp id fun hs => hs.lift .resLoan)
            (fun hi => hi.imp id fun hs => hs.lift .resLoan)
            (fun hw => .resLoanRight (α := α) (β := β)
              (by simp only [LftVar.monadLift_eq_ofOpt]) hd hc₁ hc₂
              (by simpa only [LftVar.monadLift_eq_ofOpt] using hw) hw₁ hw₂)
          simp only [Ty.lifetimes, Finset.mem_union] at hx ⊢
          rcases hx with hx | hx
          · exact .inl (.inr hx)
          · exact .inr hx
      | @resBorrowRight _ _ _ _ α β τ_p τ_f h1 hsub hwτ =>
          subst h1
          obtain ⟨hd, hs⟩ := SubtypeTF.mutLoan_mutBorrow_inv_arlLoan hD hwf hsub
          refine SubtypeTF.ArlTopResC_m94A.of_path (SubtypeTF.arlPath_invC_m94A hσ hu hnc hwf hs)
            .resBorrow (.resBorrow hσh) (fun hb => hb.mono fun x hx => ?_)
            fun hw => .resBorrowRight rfl
              (.mutLoanDeadLeft (by simp only [LftVar.monadLift_eq_ofOpt]) rfl hd hw) hwτ
          simp only [Ty.lifetimes, Finset.mem_union] at hx ⊢
          tauto
      | @bot _ _ _ _ _ A h0 h1 hf hc hwA =>
          subst h1
          exact .inr (.inr ⟨_, Α, .nil, .inl ⟨A, rfl, .bot h0 rfl hf hc hwA⟩,
            .inl AlphaRetarget.same, fun _ hs => hs⟩)
      | literalValue h0 => cases h0
      | symbolicElim h0 => cases h0
      | symbolicSubtype h0 => cases h0
      | ifThenElse h0 => cases h0
      | symbolicLeft h0 => cases h0
      | mutBorrow h0 => cases h0
      | shrBorrow h0 => cases h0
      | shrLoan h0 => cases h0
      | resLoan h0 => cases h0
      | resBorrow h0 => cases h0
      | resLoanLeft h0 => cases h0
      | resBorrowLeft h0 => cases h0
      | shrLoanSubsumed h0 => cases h0
      | box h0 => cases h0
      | tuple h0 => cases h0
      | shrLoanDeadLeft h0 => cases h0
      | adt h0 => cases h0
      | cons h0 => cases h0
      | consAdt _ h0 => cases h0
      | adtStruct _ h0 => cases h0
      | adtStructAdt _ h0 => cases h0
      | fnPtr h0 => cases h0
      | mutBorrowDeadRight h1 hd hf _ hc =>
          exact .inr (.inr ⟨_, Α, .nil, .inr (.inr ⟨.inl ⟨_, _, _, h1, hd⟩, hf, h1 ▸ hc⟩),
            .inl AlphaRetarget.same, fun _ hs => hs⟩)
      | shrBorrowDeadRight h1 hd hf hc =>
          exact .inr (.inr ⟨_, Α, .nil, .inr (.inr ⟨.inr ⟨_, _, h1, hd⟩, hf, h1 ▸ hc⟩),
            .inl AlphaRetarget.same, fun _ hs => hs⟩)

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- The BC image of a non-empty path is a non-empty path. -/
theorem PathElems.toBCS_cons_m94A (e : PathElem) (R : PathElems) :
    ∃ x, PathElems.toBCS (e :: R) = x :: PathElems.toBCS R := by
  cases e with
  | field i => exact ⟨_, rfl⟩
  | var | deref | loan | cycle | bot | ifThenElse => exact ⟨_, rfl⟩

/-- **On a structural path of a value, the type-level congruence path of its BC view is the
    value-level congruence image** (round m94A): the source's heads are the BC views of the
    value's nodes (a box, a mutable borrow, a tuple, a constructor value), and the target's
    transparent layers are passed by the guarded type steps of `Value.CongAt_m80I` (the node's
    view is a structural head, not a loan). -/
theorem Value.congAt_of_arlCong_m94A {v : Value} {R : PathElems} {τ X : BC.Ty}
    (hs : v.StructAlong R) (h : BC.Ty.ArlCongAt_m94A D v.toBC τ (PathElems.toBCS R) X) :
    Value.CongAt_m80I D v τ R X := by
  generalize hσ : v.toBC = σ at h
  generalize hP : PathElems.toBCS R = P at h
  induction h generalizing v R with
  | nil =>
      cases R with
      | nil => exact .nil
      | cons e R =>
          obtain ⟨x, hx⟩ := PathElems.toBCS_cons_m94A e R
          rw [hx] at hP
          cases hP
  | mutLoan hσh _ ih =>
      refine .tyMutLoan (fun ρ' τ' he => ?_) (ih hs hσ hP)
      rw [hσ] at he
      subst he
      simp [BC.Ty.StructHead] at hσh
  | shrLoan hσh _ ih =>
      refine .tyShrLoan (fun ρ' τ' he => ?_) (ih hs hσ hP)
      rw [hσ] at he
      subst he
      simp [BC.Ty.StructHead] at hσh
  | resLoan hσh _ ih =>
      refine .tyResLoan (fun α' τ_p' τ_c' β' τ_f' he => ?_) (ih hs hσ hP)
      rw [hσ] at he
      subst he
      simp [BC.Ty.StructHead] at hσh
  | resBorrow hσh _ ih =>
      refine .tyResBorrow (fun α' τ_p' β' τ_f' he => ?_) (ih hs hσ hP)
      rw [hσ] at he
      subst he
      simp [BC.Ty.StructHead] at hσh
  | box _ ih =>
      cases R with
      | nil => simp [PathElems.toBCS] at hP
      | cons e R =>
          cases v with
          | box w =>
              cases e with
              | deref =>
                  simp only [PathElems.toBCS, List.cons.injEq] at hP
                  simp only [Value.toBC, BC.Ty.box.injEq] at hσ
                  exact .box (ih hs hσ hP.2)
              | _ => exact (show False from hs).elim
          | mutBorrow ℓ α₀ α τp0 τp w => simp [Value.toBC] at hσ
          | tuple ws => simp [Value.toBC] at hσ
          | adt T n c h τs vs ηs ζ φ =>
              cases c with
              | true => simp [Value.toBC] at hσ
              | false => simp [Value.StructAlong] at hs
          | _ => simp [Value.StructAlong] at hs
  | mutBorrow _ ih =>
      cases R with
      | nil => simp [PathElems.toBCS] at hP
      | cons e R =>
          cases v with
          | mutBorrow ℓ α₀ α τp0 τp w =>
              cases e with
              | deref =>
                  simp only [PathElems.toBCS, List.cons.injEq] at hP
                  simp only [Value.toBC, BC.Ty.mutBorrow.injEq] at hσ
                  exact .mutBorrow (ih hs hσ.2.2 hP.2)
              | _ => exact (show False from hs).elim
          | box w => simp [Value.toBC] at hσ
          | tuple ws => simp [Value.toBC] at hσ
          | adt T n c h τs vs ηs ζ φ =>
              cases c with
              | true => simp [Value.toBC] at hσ
              | false => simp [Value.StructAlong] at hs
          | _ => simp [Value.StructAlong] at hs
  | @tuple σs τs i σ₀ τ₀ u P hσi hτi _ ih =>
      cases R with
      | nil => simp [PathElems.toBCS] at hP
      | cons e R =>
          cases v with
          | tuple ws =>
              cases e with
              | field j =>
                  obtain ⟨w, hw, hs'⟩ := hs
                  simp only [PathElems.toBCS, List.cons.injEq, BC.PathElem.field.injEq] at hP
                  obtain ⟨rfl, hP⟩ := hP
                  simp only [Value.toBC, BC.Ty.tuple.injEq] at hσ
                  subst hσ
                  have hwσ : w.toBC = σ₀ := by
                    rw [List.getElem?_map, hw] at hσi
                    simpa using hσi
                  exact .tuple hw hτi (ih hs' hwσ hP)
              | _ => exact (show False from hs).elim
          | box w => simp [Value.toBC] at hσ
          | mutBorrow ℓ α₀ α τp0 τp w => simp [Value.toBC] at hσ
          | adt T n c h τs vs ηs ζ φ =>
              cases c with
              | true => simp [Value.toBC] at hσ
              | false => simp [Value.StructAlong] at hs
          | _ => simp [Value.StructAlong] at hs
  | @cons T n k τs υs τs' υs' υ υ' u P hυ hυ' _ ih =>
      cases R with
      | nil => simp [PathElems.toBCS] at hP
      | cons e R =>
          cases v with
          | adt T₀ n₀ c h τs₀ vs ηs ζ φ =>
              cases c with
              | true =>
                  cases e with
                  | field j =>
                      obtain ⟨w, hw, hs'⟩ := hs
                      simp only [PathElems.toBCS, List.cons.injEq, BC.PathElem.field.injEq] at hP
                      obtain ⟨rfl, hP⟩ := hP
                      simp only [Value.toBC, BC.Ty.cons.injEq] at hσ
                      obtain ⟨rfl, rfl, rfl, rfl⟩ := hσ
                      have hwσ : w.toBC = υ := by
                        rw [List.getElem?_map, hw] at hυ
                        simpa using hυ
                      exact .cons hw hυ' (ih hs' hwσ hP)
                  | _ => exact (show False from hs).elim
              | false => simp [Value.StructAlong] at hs
          | box w => simp [Value.toBC] at hσ
          | mutBorrow ℓ α₀ α τp0 τp w => simp [Value.toBC] at hσ
          | tuple ws => simp [Value.toBC] at hσ
          | _ => simp [Value.StructAlong] at hs
  | @consAdt T T_d n k αs τs υs τs' υ F u P hT _ hF hυ _ ih =>
      cases R with
      | nil => simp [PathElems.toBCS] at hP
      | cons e R =>
          cases v with
          | adt T₀ n₀ c h τs₀ vs ηs ζ φ =>
              cases c with
              | true =>
                  cases e with
                  | field j =>
                      obtain ⟨w, hw, hs'⟩ := hs
                      simp only [PathElems.toBCS, List.cons.injEq, BC.PathElem.field.injEq] at hP
                      obtain ⟨rfl, hP⟩ := hP
                      simp only [Value.toBC, BC.Ty.cons.injEq] at hσ
                      obtain ⟨rfl, rfl, rfl, rfl⟩ := hσ
                      have hwσ : w.toBC = υ := by
                        rw [List.getElem?_map, hw] at hυ
                        simpa using hυ
                      have he : T_d.fieldTypesExists n₀ αs τs' [] = T_d.fieldTypes n₀ αs τs' :=
                        BC.TypeDecl.fieldTypesExists_replicate_none T_d n₀ αs τs' 0
                      exact .adt hT hw (by rw [he]; exact hF) (ih hs' hwσ hP)
                  | _ => exact (show False from hs).elim
              | false => simp [Value.StructAlong] at hs
          | box w => simp [Value.toBC] at hσ
          | mutBorrow ℓ α₀ α τp0 τp w => simp [Value.toBC] at hσ
          | tuple ws => simp [Value.toBC] at hσ
          | _ => simp [Value.StructAlong] at hs

/-- **The clause at a WRAP below a `⊥` found by the transparent descent** (round m94A; closes
    conjunct (7) of `Env.exitLiveWalk_arlCrossOther_res`): the descent of the re-check reaches
    `⊥ A` at the image `P₁` of a prefix of `R` along a type-level congruence path of `toBC v` in
    `⌊β mut τ_f⌋` (`BC.SubtypeTF.ArlPreTopC_m94A`), and no mutable borrow of `toBC v` is crossed at
    or below `P₁` on `R`'s image: every borrow crossed by `R` is above `P₁`, where the value-level
    congruence image is `⊥ A` (`Value.congAt_of_arlCong_m94A`). -/
theorem Env.ActWrapCrossImg_m80I.fml_of_arlCongBot_m94A {γ : Option Lifetime} {v : Value}
    {R : PathElems} {β : Option BC.LftVar} {τ_f A : BC.Ty} {P₁ P₂ : BC.PathElems}
    (hR : v.StructAlong R) (hP : PathElems.toBCS R = P₁ ++ P₂)
    (hcg : BC.Ty.ArlCongAt_m94A D v.toBC (.mutLoan β τ_f) P₁ (.bot A))
    (hnm₂ : ∀ Q₁ Q₂ (b : Option BC.LftVar) p c, P₂ = Q₁ ++ .deref :: Q₂ →
      BC.Ty.StructAt v.toBC (P₁ ++ Q₁) (.mutBorrow b p c) → False) :
    Env.ActWrapCrossImg_m80I D (.fakeMutLoan γ v) (.mutLoan β τ_f) (.loan :: R) := by
  obtain ⟨R_N, R_r, rfl, hN, hr⟩ := PathElems.toBCS_eq_append_m86I hP
  have hsN : v.StructAlong R_N := Value.StructAlong.prefix_m86I hR
  have hcgτ : BC.Ty.ArlCongAt_m94A D v.toBC τ_f P₁ (.bot A) := by
    generalize v.toBC = σ at hcg ⊢
    cases hcg with
    | mutLoan _ h => exact h
  have hcgv : Value.CongAt_m80I D v τ_f R_N (.bot A) :=
    Value.congAt_of_arlCong_m94A hsN (hN ▸ hcgτ)
  refine Env.ActWrapCrossImg_m80I.fml_of_prefix_m86I rfl hcgv ?_
  intro c' R₂ ℓ' β₀ β' σ_0 σ u hRr hrd
  subst hRr
  have hs' : v.StructAlong (R_N ++ c') :=
    Value.StructAlong.prefix_m86I (Q := .deref :: R₂) (by rw [List.append_assoc]; exact hR)
  have hst := Read.structAt_toBC hrd hs'
  simp only [Value.toBC] at hst
  rw [PathElems.toBCS_append_m86I, hN] at hst
  refine hnm₂ (PathElems.toBCS c') (PathElems.toBCS R₂) _ _ _ ?_ hst
  rw [← hr, PathElems.toBCS_append_m86I]
  rfl

/-- **The image clause of an ActNORM from the congruence path of the descent's found outcome**
    (round m110A, `reports/bc3-wA-m110.md`, task 3): the found node's image `t` in
    `⌊β mut τ_f⌋` (not itself a mutable loan type) is reached through the loan layer, then along
    the congruence path from `toBC v` in `τ_f`, the value-level congruence image of `R`
    (`Value.congAt_of_arlCong_m94A`); every borrow crossed on `.loan :: R` then has a congruence
    image of its current (`Env.ActNormCrossImg_m96C.of_congAt_m96C`). -/
theorem Env.ActNormCrossImg_m96C.of_arlCongFound_m110A {γ : Option Lifetime} {v : Value}
    {R : PathElems} {β : Option Lifetime} {τ_f t : BC.Ty} (hR : v.StructAlong R)
    (hc : BC.Ty.ArlCongAt_m94A D v.toBC (.mutLoan (BC.LftVar.ofOpt β) τ_f) (PathElems.toBCS R) t)
    (hnt : ∀ ρ τ, t ≠ .mutLoan ρ τ) :
    Env.ActNormCrossImg_m96C D (.fakeMutLoan γ v) (.mutLoan (BC.LftVar.ofOpt β) τ_f)
      (.loan :: R) := by
  generalize hX : BC.Ty.mutLoan (BC.LftVar.ofOpt β) τ_f = X at hc
  generalize hP : PathElems.toBCS R = P at hc
  generalize hσ : v.toBC = σ at hc
  cases hc with
  | nil =>
      subst hX
      exact absurd rfl (hnt _ _)
  | mutLoan _ hc' =>
      simp only [BC.Ty.mutLoan.injEq] at hX
      obtain ⟨-, rfl⟩ := hX
      subst hP hσ
      exact .of_congAt_m96C (.fakeMutLoan (Value.congAt_of_arlCong_m94A hR hc'))
  | shrLoan => cases hX
  | resLoan => cases hX
  | resBorrow => cases hX
  | box => cases hX
  | tuple => cases hX
  | cons => cases hX
  | consAdt => cases hX
  | mutBorrow => cases hX

end BorrowCheck.LLBCA

end
