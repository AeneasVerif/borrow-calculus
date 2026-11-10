module

public import BorrowCheck.BC.Proofs.BotRegion

@[expose] public section

namespace BorrowCheck.BC

/-! # Inverting a subtyping along a structural path of the source (proof lemma)

`reports/bc3-hcs-design-v17.md` R9.2 (i) item 2 (`SubtypeTF.structPath_inv`). If `σ ≤ τ` (trans-free
form) and `Q` is a structural path of `σ` (boxes, tuples, constructor values, mutable-borrow
currents), then either `τ` follows `Q` with the same structural heads, the two nodes at the end are
related at the index tracked along `Q` (`Value.alphaS`), and replacing `σ`'s node by any subtype
of `τ`'s node keeps the subtyping (the congruences, siblings unchanged); or `τ` leaves the
structural heads strictly above the end of `Q` (a `⊥`, a loan, an ADT header, …). No BC rule is
changed. -/

/-- The outcome of `SubtypeTF.structPath_inv`. -/
def SubtypeTF.StructPathInv (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet)
    (σ τ : Value) (Q : PathElems) (u : Value) : Prop :=
  (∃ τu, Value.StructAt τ Q τu ∧ SubtypeTF D Δ Γ (Value.alphaS Γ Α σ Q) u τu ∧
    ∀ w σ', Value.ReplaceAt σ Q u w σ' →
      SubtypeTF D Δ Γ (Value.alphaS Γ Α σ Q) w τu → SubtypeTF D Δ Γ Α σ' τ) ∨
  (∃ Q₁ e Q₂ τ₁, Q = Q₁ ++ e :: Q₂ ∧ Value.StructAt τ Q₁ τ₁ ∧ ¬ τ₁.StructHead)

namespace SubtypeTF.StructPathInv

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}

theorem here {σ τ : Value} {e : PathElem} {Q : PathElems} {u : Value} (hτ : ¬ τ.StructHead) :
    SubtypeTF.StructPathInv D Δ Γ Α σ τ (e :: Q) u :=
  .inr ⟨[], e, Q, τ, rfl, .nil, hτ⟩

theorem lift_box {σ₀ τ₀ : Value} {Q : PathElems} {u : Value}
    (h : SubtypeTF.StructPathInv D Δ Γ Α σ₀ τ₀ Q u) :
    SubtypeTF.StructPathInv D Δ Γ Α (.box σ₀) (.box τ₀) (.deref :: Q) u := by
  rcases h with ⟨τu, hst, hsub, hc⟩ | ⟨Q₁, e, Q₂, τ₁, hQ, hst, hn⟩
  · refine .inl ⟨τu, .box hst, by simpa only [Value.alphaS] using hsub, fun w σ' hr hw => ?_⟩
    cases hr with
    | box hr' => exact .box rfl rfl (hc w _ hr' (by simpa only [Value.alphaS] using hw))
  · exact .inr ⟨.deref :: Q₁, e, Q₂, τ₁, by simp [hQ], .box hst, hn⟩

theorem lift_mutBorrow {α β : Option Lifetime} {τ_p τ'_p σ₀ τ₀ : Value} {Q : PathElems}
    {u : Value} (hge : LftGe Γ α β) (hp : SubtypeTF D Δ Γ ∅ τ'_p τ_p)
    (hwf : Value.WellFormed D Δ τ'_p)
    (h : SubtypeTF.StructPathInv D Δ Γ (LftSet.filterLe Γ α Α) σ₀ τ₀ Q u) :
    SubtypeTF.StructPathInv D Δ Γ Α (.mutBorrow α τ_p σ₀) (.mutBorrow β τ'_p τ₀)
      (.deref :: Q) u := by
  have hα : Value.alphaS Γ Α (.mutBorrow α τ_p σ₀) (.deref :: Q) =
      Value.alphaS Γ (LftSet.filterLe Γ α Α) σ₀ Q := by
    simp only [Value.alphaS, LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt]
  rcases h with ⟨τu, hst, hsub, hc⟩ | ⟨Q₁, e, Q₂, τ₁, hQ, hst, hn⟩
  · refine .inl ⟨τu, .mutBorrow hst, hα ▸ hsub, fun w σ' hr hw => ?_⟩
    cases hr with
    | mutBorrow hr' => exact .mutBorrow rfl rfl hge hp (hc w _ hr' (hα ▸ hw)) hwf
  · exact .inr ⟨.deref :: Q₁, e, Q₂, τ₁, by simp [hQ], .mutBorrow hst, hn⟩

theorem lift_tuple {τs τs' : List Value} {i : Nat} {σ₀ τ₀ : Value} {Q : PathElems} {u : Value}
    (hget : τs[i]? = some σ₀) (hget' : τs'[i]? = some τ₀) (hlen : τs.length = τs'.length)
    (hall : ∀ j (hj : j < τs.length), SubtypeTF D Δ Γ Α τs[j] τs'[j])
    (h : SubtypeTF.StructPathInv D Δ Γ Α σ₀ τ₀ Q u) :
    SubtypeTF.StructPathInv D Δ Γ Α (.tuple τs) (.tuple τs') (.field i :: Q) u := by
  have hα : Value.alphaS Γ Α (.tuple τs) (.field i :: Q) = Value.alphaS Γ Α σ₀ Q := by
    simp only [Value.alphaS, hget]
  rcases h with ⟨τu, hst, hsub, hc⟩ | ⟨Q₁, e, Q₂, τ₁, hQ, hst, hn⟩
  · refine .inl ⟨τu, .tuple hget' hst, hα ▸ hsub, fun w σ' hr hw => ?_⟩
    cases hr with
    | @tuple _ _ σ₁ σ₁' _ _ _ hg hr' =>
        rw [hget] at hg
        cases hg
        refine .tuple rfl rfl (by simpa using hlen) fun j hj => ?_
        have hj' : j < τs.length := by simpa using hj
        by_cases hji : j = i
        · subst hji
          have e₁ : τs'[j]'(hlen ▸ hj') = τ₀ := (List.getElem?_eq_some_iff.mp hget').2
          simp only [List.getElem_set_self, e₁]
          exact hc w _ hr' (hα ▸ hw)
        · simp only [List.getElem_set_ne (Ne.symm hji)]
          exact hall j hj'
  · exact .inr ⟨.field i :: Q₁, e, Q₂, τ₁, by simp [hQ], .tuple hget' hst, hn⟩

theorem lift_cons {T : String} {n : Nat} {τs τs' υs υs' : List Value} {k : Nat}
    {σ₀ τ₀ : Value} {Q : PathElems} {u : Value}
    (hget : υs[k]? = some σ₀) (hget' : υs'[k]? = some τ₀) (hlenτ : τs.length = τs'.length)
    (hcomp : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hlen : υs.length = υs'.length)
    (hall : ∀ j (hj : j < υs.length), SubtypeTF D Δ Γ Α υs[j] υs'[j])
    (hwf : ∀ j (hj : j < τs'.length), Value.WellFormed D Δ τs'[j])
    (h : SubtypeTF.StructPathInv D Δ Γ Α σ₀ τ₀ Q u) :
    SubtypeTF.StructPathInv D Δ Γ Α (.cons T n τs υs) (.cons T n τs' υs') (.field k :: Q) u := by
  have hα : Value.alphaS Γ Α (.cons T n τs υs) (.field k :: Q) = Value.alphaS Γ Α σ₀ Q := by
    simp only [Value.alphaS, hget]
  rcases h with ⟨τu, hst, hsub, hc⟩ | ⟨Q₁, e, Q₂, τ₁, hQ, hst, hn⟩
  · refine .inl ⟨τu, .cons hget' hst, hα ▸ hsub, fun w σ' hr hw => ?_⟩
    cases hr with
    | @cons _ _ _ _ _ σ₁ σ₁' _ _ _ hg hr' =>
        rw [hget] at hg
        cases hg
        refine .cons rfl rfl hlenτ hcomp (by simpa using hlen) (fun j hj => ?_) hwf
        have hj' : j < υs.length := by simpa using hj
        by_cases hjk : j = k
        · subst hjk
          have e₁ : υs'[j]'(hlen ▸ hj') = τ₀ := (List.getElem?_eq_some_iff.mp hget').2
          simp only [List.getElem_set_self, e₁]
          exact hc w _ hr' (hα ▸ hw)
        · simp only [List.getElem_set_ne (Ne.symm hjk)]
          exact hall j hj'
  · exact .inr ⟨.field k :: Q₁, e, Q₂, τ₁, by simp [hQ], .cons hget' hst, hn⟩

end SubtypeTF.StructPathInv

/-- **Inversion along a structural path of the source** (R9.2 (i) item 2). -/
theorem SubtypeTF.structPath_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ {σ Q u}, Value.StructAt σ Q u → ∀ {Α : LftSet} {τ : Value}, σ.WellFormed D Δ →
      SubtypeTF D Δ Γ Α σ τ → SubtypeTF.StructPathInv D Δ Γ Α σ τ Q u := by
  intro σ Q u hσ
  induction hσ with
  | nil =>
      intro Α τ _ h
      refine .inl ⟨τ, .nil, by simpa only [Value.alphaS] using h, fun w σ' hr hw => ?_⟩
      cases hr
      simpa only [Value.alphaS] using hw
  | @box σ₀ u P _ ih =>
      intro Α τ hwf h
      have hwf₀ := Value.WellFormed.box_iff.mp hwf
      by_cases hτ : τ.StructHead
      · cases h with
        | refl he =>
            subst he
            exact SubtypeTF.StructPathInv.lift_box (ih hwf₀ (.refl rfl))
        | box h0 h1 hc =>
            cases h0
            subst h1
            exact SubtypeTF.StructPathInv.lift_box (ih hwf₀ hc)
        | _ =>
            subst_vars
            simp only [Value.StructHead, reduceCtorEq] at *
      · exact .here hτ
  | @mutBorrow α τ_p σ₀ u P _ ih =>
      intro Α τ hwf h
      obtain ⟨-, hwfp, hwf₀, hcl⟩ := Value.WellFormed.mutBorrow_iff.mp hwf
      obtain ⟨a, rfl⟩ : ∃ a : Option Lifetime, (a : Option LftVar) = α := by
        rcases α with _ | (x | ⟨d, i⟩)
        · exact ⟨none, rfl⟩
        · exact ⟨some x, rfl⟩
        · simp [LftVar.ClosedIn] at hcl
      by_cases hτ : τ.StructHead
      · cases h with
        | refl he =>
            subst he
            exact SubtypeTF.StructPathInv.lift_mutBorrow (BC.LftLe.refl rfl) (.refl rfl) hwfp
              (ih hwf₀ (.refl rfl))
        | mutBorrow h0 h1 hge hp hc hwfp' =>
            simp only [Value.mutBorrow.injEq] at h0
            obtain ⟨e0, rfl, rfl⟩ := h0
            subst h1
            have e0' := congrArg LftVar.toFree? e0
            simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e0'
            subst e0'
            exact SubtypeTF.StructPathInv.lift_mutBorrow hge hp hwfp' (ih hwf₀ hc)
        | _ =>
            subst_vars
            simp only [Value.StructHead, reduceCtorEq] at *
      · exact .here hτ
  | @tuple τs i σ₀ u P hget _ ih =>
      intro Α τ hwf h
      have hwf₀ : σ₀.WellFormed D Δ :=
        Value.WellFormed.tuple_iff.mp hwf σ₀ (List.mem_of_getElem? hget)
      by_cases hτ : τ.StructHead
      · cases h with
        | refl he =>
            subst he
            exact SubtypeTF.StructPathInv.lift_tuple hget hget rfl (fun _ _ => .refl rfl)
              (ih hwf₀ (.refl rfl))
        | @tuple _ _ _ _ _ τs' h0 h1 hlen hall =>
            cases h0
            subst h1
            have hi : i < τs.length := (List.getElem?_eq_some_iff.mp hget).1
            have e₀ : τs[i] = σ₀ := (List.getElem?_eq_some_iff.mp hget).2
            have hget' : τs'[i]? = some τs'[i] := List.getElem?_eq_getElem (hlen ▸ hi)
            have h₁ := hall i hi
            rw [e₀] at h₁
            exact SubtypeTF.StructPathInv.lift_tuple hget hget' hlen hall (ih hwf₀ h₁)
        | _ =>
            subst_vars
            simp only [Value.StructHead, reduceCtorEq] at *
      · exact .here hτ
  | @cons T n τs υs k σ₀ u P hget _ ih =>
      intro Α τ hwf h
      obtain ⟨hwfτs, -, hwfυs⟩ := Value.WellFormed.cons_iff.mp hwf
      have hwf₀ : σ₀.WellFormed D Δ := hwfυs σ₀ (List.mem_of_getElem? hget)
      by_cases hτ : τ.StructHead
      · cases h with
        | refl he =>
            subst he
            exact SubtypeTF.StructPathInv.lift_cons hget hget rfl (fun _ _ => Compat.refl rfl)
              rfl (fun _ _ => .refl rfl) (fun j hj => hwfτs _ (List.getElem_mem hj))
              (ih hwf₀ (.refl rfl))
        | cons h0 h1 hlenτ hcomp hlen hall hwf' =>
            simp only [Value.cons.injEq] at h0
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
            subst h1
            rename_i τs' υs'
            have hk : k < υs.length := (List.getElem?_eq_some_iff.mp hget).1
            have e₀ : υs[k] = σ₀ := (List.getElem?_eq_some_iff.mp hget).2
            have hget' : υs'[k]? = some υs'[k] := List.getElem?_eq_getElem (hlen ▸ hk)
            have h₁ := hall k hk
            rw [e₀] at h₁
            exact SubtypeTF.StructPathInv.lift_cons hget hget' hlenτ hcomp hlen hall hwf'
              (ih hwf₀ h₁)
        | _ =>
            subst_vars
            simp only [Value.StructHead, reduceCtorEq] at *
      · exact .here hτ

/-- A structural path reads a single node. -/
theorem Value.StructAt.det {τ x y : Value} {Q : PathElems} (hx : Value.StructAt τ Q x)
    (hy : Value.StructAt τ Q y) : x = y := by
  induction hx with
  | nil => cases hy; rfl
  | box _ ih => cases hy with | box hy' => exact ih hy'
  | mutBorrow _ ih => cases hy with | mutBorrow hy' => exact ih hy'
  | tuple hget _ ih =>
      cases hy with
      | tuple hget' hy' =>
          rw [hget] at hget'
          cases hget'
          exact ih hy'
  | cons hget _ ih =>
      cases hy with
      | cons hget' hy' =>
          rw [hget] at hget'
          cases hget'
          exact ih hy'

/-- Every node strictly above the end of a structural path has a structural head. -/
theorem Value.StructAt.prefix_structHead {τ x y : Value} {Q₁ Q₂ : PathElems} {e : PathElem}
    (hx : Value.StructAt τ (Q₁ ++ e :: Q₂) x) (hy : Value.StructAt τ Q₁ y) : y.StructHead := by
  induction Q₁ generalizing τ with
  | nil =>
      cases hy
      cases hx <;> trivial
  | cons e₁ Q₁ ih =>
      cases hx with
      | box hx' => cases hy with | box hy' => exact ih hx' hy'
      | mutBorrow hx' => cases hy with | mutBorrow hy' => exact ih hx' hy'
      | tuple hget hx' =>
          cases hy with
          | tuple hget' hy' =>
              rw [hget] at hget'
              cases hget'
              exact ih hx' hy'
      | cons hget hx' =>
          cases hy with
          | cons hget' hy' =>
              rw [hget] at hget'
              cases hget'
              exact ih hx' hy'

/-- The tracked index stays empty from the empty index. -/
theorem Value.alphaS_empty {Γ : LftCtx} : ∀ (σ : Value) (Q : PathElems),
    Value.alphaS Γ ∅ σ Q = ∅
  | .box τ, .deref :: P => by simp only [Value.alphaS]; exact Value.alphaS_empty τ P
  | .mutBorrow α _ τ_c, .deref :: P => by
      simp only [Value.alphaS, LftSet.filterLe_empty]
      exact Value.alphaS_empty τ_c P
  | .tuple τs, .field i :: P => by
      simp only [Value.alphaS]
      split
      · exact Value.alphaS_empty _ P
      · rfl
  | .cons _ _ _ υs, .field k :: P => by
      simp only [Value.alphaS]
      split
      · exact Value.alphaS_empty _ P
      · rfl
  | .box _, [] | .mutBorrow .., [] | .tuple _, [] | .cons .., [] => by simp only [Value.alphaS]
  | .box _, .field _ :: _ | .mutBorrow .., .field _ :: _ | .tuple _, .deref :: _
  | .cons .., .deref :: _ | .box _, .loan :: _ | .mutBorrow .., .loan :: _ | .tuple _, .loan :: _
  | .cons .., .loan :: _ => by simp only [Value.alphaS]
  | .lit _, _ | .symbolic .., _ | .shrBorrow .., _ | .mutLoan .., _ | .shrLoan .., _
  | .resLoan .., _ | .resBorrow .., _ | .bot _, _ | .adt .., _ | .ifThenElse .., _
  | .fnPtr .., _ | .var _, _ => by simp only [Value.alphaS]

/-- NORM's leaf at a dead region (R9.2 (i) item 2): if `&α mut (τ_p | τ_c) ≤ &β mut (τ'_p | τ'_c)`
    at the empty index and `β` is dead, then `&∅ mut (τ_p | τ_c) ≤ &β mut (τ'_p | τ'_c)`. -/
theorem SubtypeTF.mutBorrow_none_of_deadRegion {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {α β : Option Lifetime} {τ_p τ_c τ'_p τ'_c : Value}
    (h : SubtypeTF D Δ Γ ∅ (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c))
    (hb : LftDead Γ β) (hwf : τ_p.WellFormed D Δ) :
    SubtypeTF D Δ Γ ∅ (.mutBorrow (none : Option Lifetime) τ_p τ_c) (.mutBorrow β τ'_p τ'_c) := by
  cases h with
  | refl he =>
      simp only [Value.mutBorrow.injEq] at he
      obtain ⟨-, rfl, rfl⟩ := he
      exact .mutBorrow rfl rfl (.deadLe hb) (.refl rfl) (.refl rfl) hwf
  | mutBorrow h0 h1 _ hp hc hwfp =>
      simp only [Value.mutBorrow.injEq] at h0 h1
      obtain ⟨-, rfl, rfl⟩ := h0
      obtain ⟨e1, rfl, rfl⟩ := h1
      have e1' := congrArg LftVar.toFree? e1
      simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e1'
      subst e1'
      rw [LftSet.filterLe_empty] at hc
      exact .mutBorrow rfl rfl (.deadLe hb) hp (by simpa only [LftSet.filterLe_empty] using hc) hwfp
  | _ => simp only [reduceCtorEq] at *

/-- **NORM below a structural path, at a dead region** (R9.2 (i) item 2): at the empty index, if
    the target has a mutable borrow `&β mut` with `β` dead at the end of a structural path of the
    source that reads `&α mut (τ_p | τ_c)`, then putting the view `∅` there keeps the subtyping. -/
theorem SubtypeTF.replace_norm_deadRegion {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {σ σ' τ τ_p τ_c τ'_p τ'_c : Value} {Q : PathElems} {α β : Option Lifetime}
    (hσQ : Value.StructAt σ Q (.mutBorrow α τ_p τ_c)) (hwfσ : σ.WellFormed D Δ)
    (h : SubtypeTF D Δ Γ ∅ σ τ) (hτQ : Value.StructAt τ Q (.mutBorrow β τ'_p τ'_c))
    (hb : LftDead Γ β)
    (hrep : Value.ReplaceAt σ Q (.mutBorrow α τ_p τ_c)
      (.mutBorrow (none : Option Lifetime) τ_p τ_c) σ') :
    SubtypeTF D Δ Γ ∅ σ' τ := by
  have hwfu : (Value.mutBorrow (α : Option LftVar) τ_p τ_c).WellFormed D Δ := hσQ.wellFormed hwfσ
  rcases SubtypeTF.structPath_inv hσQ hwfσ h with ⟨τu, hst, hsub, hc⟩ | ⟨Q₁, e, Q₂, τ₁, hQ, hst, hn⟩
  · cases hst.det hτQ
    rw [Value.alphaS_empty] at hsub hc
    exact hc _ _ hrep (SubtypeTF.mutBorrow_none_of_deadRegion hsub hb
      (Value.WellFormed.mutBorrow_iff.mp hwfu).2.1)
  · subst hQ
    exact absurd (hτQ.prefix_structHead hst) hn

end BorrowCheck.BC

end
