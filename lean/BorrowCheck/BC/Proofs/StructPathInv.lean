module

public import BorrowCheck.BC.Proofs.BotRegion
public import BorrowCheck.BC.Proofs.Shapes

@[expose] public section

namespace BorrowCheck.BC

/-! # Inverting a subtyping along a structural path of the source (proof lemma)

`reports/bc3-hcs-design-v17.md` R9.2 (i) item 2 (`SubtypeTF.structPath_inv`). If `σ ≤ τ` (trans-free
form) and `Q` is a structural path of `σ` (boxes, tuples, constructor values, mutable-borrow
currents), then either `τ` follows `Q` with the same structural heads, the two nodes at the end are
related at the index tracked along `Q` (`Value.alphaS`), and replacing `σ`'s node by any subtype
of `τ`'s node keeps the subtyping (the congruences, siblings unchanged); or `τ` leaves the
structural heads strictly above the end of `Q` (a `⊥`, a loan, an ADT header, …); or (merge with
`main`) a mutable borrow crossed by `Q` is related only by Subtype-MutableBorrow-Dead-Right, which
does not compare the contents (`SubtypeTF.DeadRightAlong`). No BC rule is changed. -/

/-- Proof-only: at the index `Α`, `&α mut (τ_p | τ_c)` and `&β mut (τ'_p | τ'_c)`, `β` dead, are
    related only by Subtype-MutableBorrow-Dead-Right: the premises of Subtype-MutableBorrow
    fail. -/
def SubtypeTF.OnlyDeadRight (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet)
    (α β : Option Lifetime) (τ_p τ_c τ'_p τ'_c : Ty) : Prop :=
  LftDead Γ β ∧
    ¬ (LftGe Γ α β ∧ SubtypeTF D Δ Γ ∅ τ'_p τ_p ∧
      SubtypeTF D Δ Γ (LftSet.filterLe Γ α Α) τ_c τ'_c ∧ τ'_p.WellFormed D Δ)

/-- Proof-only: some mutable borrow crossed by the structural path `Q` (strictly above its end) is
    related only by Subtype-MutableBorrow-Dead-Right (`SubtypeTF.OnlyDeadRight`), at the index
    tracked along `Q`. -/
def SubtypeTF.DeadRightAlong (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet)
    (σ τ : Ty) (Q : PathElems) : Prop :=
  ∃ (Q₁ Q₂ : PathElems) (α β : Option Lifetime) (τ_p τ_c τ'_p τ'_c : Ty),
    Q = Q₁ ++ .deref :: Q₂ ∧ Ty.StructAt σ Q₁ (.mutBorrow α τ_p τ_c) ∧
    Ty.StructAt τ Q₁ (.mutBorrow β τ'_p τ'_c) ∧
    SubtypeTF.OnlyDeadRight D Δ Γ (Ty.alphaS Γ Α σ Q₁) α β τ_p τ_c τ'_p τ'_c

/-- The outcome of `SubtypeTF.structPath_inv`. -/
def SubtypeTF.StructPathInv (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet)
    (σ τ : Ty) (Q : PathElems) (u : Ty) : Prop :=
  (∃ τu, Ty.StructAt τ Q τu ∧ SubtypeTF D Δ Γ (Ty.alphaS Γ Α σ Q) u τu ∧
    ∀ w σ', Ty.ReplaceAt σ Q u w σ' →
      SubtypeTF D Δ Γ (Ty.alphaS Γ Α σ Q) w τu → SubtypeTF D Δ Γ Α σ' τ) ∨
  (∃ Q₁ e Q₂ τ₁, Q = Q₁ ++ e :: Q₂ ∧ Ty.StructAt τ Q₁ τ₁ ∧ ¬ τ₁.StructHead) ∨
  SubtypeTF.DeadRightAlong D Δ Γ Α σ τ Q

namespace SubtypeTF.StructPathInv

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}

theorem here {σ τ : Ty} {e : PathElem} {Q : PathElems} {u : Ty} (hτ : ¬ τ.StructHead) :
    SubtypeTF.StructPathInv D Δ Γ Α σ τ (e :: Q) u :=
  .inr (.inl ⟨[], e, Q, τ, rfl, .nil, hτ⟩)

theorem deadRight {α β : Option Lifetime} {τ_p τ_c τ'_p τ'_c : Ty} {Q : PathElems} {u : Ty}
    (h : SubtypeTF.OnlyDeadRight D Δ Γ Α α β τ_p τ_c τ'_p τ'_c) :
    SubtypeTF.StructPathInv D Δ Γ Α (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c)
      (.deref :: Q) u :=
  .inr (.inr ⟨[], Q, α, β, τ_p, τ_c, τ'_p, τ'_c, rfl, .nil, .nil,
    by simpa only [Ty.alphaS] using h⟩)

theorem lift_box {σ₀ τ₀ : Ty} {Q : PathElems} {u : Ty}
    (h : SubtypeTF.StructPathInv D Δ Γ Α σ₀ τ₀ Q u) :
    SubtypeTF.StructPathInv D Δ Γ Α (.box σ₀) (.box τ₀) (.deref :: Q) u := by
  rcases h with ⟨τu, hst, hsub, hc⟩ | ⟨Q₁, e, Q₂, τ₁, hQ, hst, hn⟩ |
      ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, hQ, hσ₁, hτ₁, hdr⟩
  · refine .inl ⟨τu, .box hst, by simpa only [Ty.alphaS] using hsub, fun w σ' hr hw => ?_⟩
    cases hr with
    | box hr' => exact .box rfl rfl (hc w _ hr' (by simpa only [Ty.alphaS] using hw))
  · exact .inr (.inl ⟨.deref :: Q₁, e, Q₂, τ₁, by simp [hQ], .box hst, hn⟩)
  · exact .inr (.inr ⟨.deref :: Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, by simp [hQ], .box hσ₁,
      .box hτ₁, by simpa only [Ty.alphaS] using hdr⟩)

theorem lift_mutBorrow {α β : Option Lifetime} {τ_p τ'_p σ₀ τ₀ : Ty} {Q : PathElems}
    {u : Ty} (hge : LftGe Γ α β) (hp : SubtypeTF D Δ Γ ∅ τ'_p τ_p)
    (hwf : Ty.WellFormed D Δ τ'_p)
    (h : SubtypeTF.StructPathInv D Δ Γ (LftSet.filterLe Γ α Α) σ₀ τ₀ Q u) :
    SubtypeTF.StructPathInv D Δ Γ Α (.mutBorrow α τ_p σ₀) (.mutBorrow β τ'_p τ₀)
      (.deref :: Q) u := by
  have hα' : ∀ Q', Ty.alphaS Γ Α (.mutBorrow α τ_p σ₀) (.deref :: Q') =
      Ty.alphaS Γ (LftSet.filterLe Γ α Α) σ₀ Q' := fun Q' => by
    simp only [Ty.alphaS, LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt]
  have hα := hα' Q
  rcases h with ⟨τu, hst, hsub, hc⟩ | ⟨Q₁, e, Q₂, τ₁, hQ, hst, hn⟩ |
      ⟨Q₁, Q₂, α₁, β₁, τ_p₁, τ_c₁, τ'_p₁, τ'_c₁, hQ, hσ₁, hτ₁, hdr⟩
  · refine .inl ⟨τu, .mutBorrow hst, hα ▸ hsub, fun w σ' hr hw => ?_⟩
    cases hr with
    | mutBorrow hr' => exact .mutBorrow rfl rfl hge hp (hc w _ hr' (hα ▸ hw)) hwf
  · exact .inr (.inl ⟨.deref :: Q₁, e, Q₂, τ₁, by simp [hQ], .mutBorrow hst, hn⟩)
  · exact .inr (.inr ⟨.deref :: Q₁, Q₂, α₁, β₁, τ_p₁, τ_c₁, τ'_p₁, τ'_c₁, by simp [hQ],
      .mutBorrow hσ₁, .mutBorrow hτ₁, (hα' Q₁) ▸ hdr⟩)

theorem lift_tuple {τs τs' : List Ty} {i : Nat} {σ₀ τ₀ : Ty} {Q : PathElems} {u : Ty}
    (hget : τs[i]? = some σ₀) (hget' : τs'[i]? = some τ₀) (hlen : τs.length = τs'.length)
    (hall : ∀ j (hj : j < τs.length), SubtypeTF D Δ Γ Α τs[j] τs'[j])
    (h : SubtypeTF.StructPathInv D Δ Γ Α σ₀ τ₀ Q u) :
    SubtypeTF.StructPathInv D Δ Γ Α (.tuple τs) (.tuple τs') (.field i :: Q) u := by
  have hα' : ∀ Q', Ty.alphaS Γ Α (.tuple τs) (.field i :: Q') = Ty.alphaS Γ Α σ₀ Q' :=
    fun Q' => by simp only [Ty.alphaS, hget]
  have hα := hα' Q
  rcases h with ⟨τu, hst, hsub, hc⟩ | ⟨Q₁, e, Q₂, τ₁, hQ, hst, hn⟩ |
      ⟨Q₁, Q₂, α₁, β₁, τ_p₁, τ_c₁, τ'_p₁, τ'_c₁, hQ, hσ₁, hτ₁, hdr⟩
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
  · exact .inr (.inl ⟨.field i :: Q₁, e, Q₂, τ₁, by simp [hQ], .tuple hget' hst, hn⟩)
  · exact .inr (.inr ⟨.field i :: Q₁, Q₂, α₁, β₁, τ_p₁, τ_c₁, τ'_p₁, τ'_c₁, by simp [hQ],
      .tuple hget hσ₁, .tuple hget' hτ₁, (hα' Q₁) ▸ hdr⟩)

theorem lift_cons {T : String} {n : Nat} {τs τs' υs υs' : List Ty} {k : Nat}
    {σ₀ τ₀ : Ty} {Q : PathElems} {u : Ty}
    (hget : υs[k]? = some σ₀) (hget' : υs'[k]? = some τ₀) (hlenτ : τs.length = τs'.length)
    (hcomp : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hlen : υs.length = υs'.length)
    (hall : ∀ j (hj : j < υs.length), SubtypeTF D Δ Γ Α υs[j] υs'[j])
    (hwf : ∀ j (hj : j < τs'.length), Ty.WellFormed D Δ τs'[j])
    (h : SubtypeTF.StructPathInv D Δ Γ Α σ₀ τ₀ Q u) :
    SubtypeTF.StructPathInv D Δ Γ Α (.cons T n τs υs) (.cons T n τs' υs') (.field k :: Q) u := by
  have hα' : ∀ Q', Ty.alphaS Γ Α (.cons T n τs υs) (.field k :: Q') = Ty.alphaS Γ Α σ₀ Q' :=
    fun Q' => by simp only [Ty.alphaS, hget]
  have hα := hα' Q
  rcases h with ⟨τu, hst, hsub, hc⟩ | ⟨Q₁, e, Q₂, τ₁, hQ, hst, hn⟩ |
      ⟨Q₁, Q₂, α₁, β₁, τ_p₁, τ_c₁, τ'_p₁, τ'_c₁, hQ, hσ₁, hτ₁, hdr⟩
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
  · exact .inr (.inl ⟨.field k :: Q₁, e, Q₂, τ₁, by simp [hQ], .cons hget' hst, hn⟩)
  · exact .inr (.inr ⟨.field k :: Q₁, Q₂, α₁, β₁, τ_p₁, τ_c₁, τ'_p₁, τ'_c₁, by simp [hQ],
      .cons hget hσ₁, .cons hget' hτ₁, (hα' Q₁) ▸ hdr⟩)

end SubtypeTF.StructPathInv

/-- **Inversion along a structural path of the source** (R9.2 (i) item 2). A crossed mutable
    borrow of the target related only by Subtype-MutableBorrow-Dead-Right, which does not compare
    the contents, is the third outcome (`SubtypeTF.DeadRightAlong`). -/
theorem SubtypeTF.structPath_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ {σ Q u}, Ty.StructAt σ Q u → ∀ {Α : LftSet} {τ : Ty}, σ.WellFormed D Δ →
      SubtypeTF D Δ Γ Α σ τ → SubtypeTF.StructPathInv D Δ Γ Α σ τ Q u := by
  intro σ Q u hσ
  induction hσ with
  | nil =>
      intro Α τ _ h
      refine .inl ⟨τ, .nil, by simpa only [Ty.alphaS] using h, fun w σ' hr hw => ?_⟩
      cases hr
      simpa only [Ty.alphaS] using hw
  | @box σ₀ u P _ ih =>
      intro Α τ hwf h
      have hwf₀ := Ty.WellFormed.box_iff.mp hwf
      by_cases hτ : τ.StructHead
      · cases h with
        | refl he =>
            subst he
            exact SubtypeTF.StructPathInv.lift_box (ih hwf₀ (.refl rfl))
        | box h0 h1 hc =>
            cases h0
            subst h1
            exact SubtypeTF.StructPathInv.lift_box (ih hwf₀ hc)
        | mutBorrowDeadRight _ _ _ _ hc' => exact absurd hc'.toShape (by simp [Ty.shape])
        | _ =>
            subst_vars
            simp only [Ty.StructHead, reduceCtorEq] at *
      · exact .here hτ
  | @mutBorrow α τ_p σ₀ u P _ ih =>
      intro Α τ hwf h
      obtain ⟨-, hwfp, hwf₀, hcl⟩ := Ty.WellFormed.mutBorrow_iff.mp hwf
      obtain ⟨a, rfl⟩ : ∃ a : Option Lifetime, (a : Option LftVar) = α := by
        rcases α with _ | (x | ⟨d, i⟩)
        · exact ⟨none, rfl⟩
        · exact ⟨some x, rfl⟩
        · simp [LftVar.ClosedIn] at hcl
      by_cases hτ : τ.StructHead
      · cases h with
        | refl he =>
            subst he
            exact SubtypeTF.StructPathInv.lift_mutBorrow (BC.LftLe.reflOld rfl) (.refl rfl) hwfp
              (ih hwf₀ (.refl rfl))
        | mutBorrow h0 h1 hge hp hc hwfp' =>
            simp only [Ty.mutBorrow.injEq] at h0
            obtain ⟨e0, rfl, rfl⟩ := h0
            subst h1
            have e0' := congrArg LftVar.toFree? e0
            simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e0'
            subst e0'
            exact SubtypeTF.StructPathInv.lift_mutBorrow hge hp hwfp' (ih hwf₀ hc)
        | @mutBorrowDeadRight _ _ _ _ β τ'_p τ'_c h1 hd _ _ _ =>
            subst h1
            by_cases hcg : LftGe Γ a β ∧ SubtypeTF D Δ Γ ∅ τ'_p τ_p ∧
                SubtypeTF D Δ Γ (LftSet.filterLe Γ a Α) σ₀ τ'_c ∧ τ'_p.WellFormed D Δ
            · obtain ⟨hge, hp, hc, hwfp'⟩ := hcg
              exact SubtypeTF.StructPathInv.lift_mutBorrow hge hp hwfp' (ih hwf₀ hc)
            · exact SubtypeTF.StructPathInv.deadRight ⟨hd, hcg⟩
        | _ =>
            subst_vars
            simp only [Ty.StructHead, reduceCtorEq] at *
      · exact .here hτ
  | @tuple τs i σ₀ u P hget _ ih =>
      intro Α τ hwf h
      have hwf₀ : σ₀.WellFormed D Δ :=
        Ty.WellFormed.tuple_iff.mp hwf σ₀ (List.mem_of_getElem? hget)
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
        | mutBorrowDeadRight _ _ _ _ hc' => exact absurd hc'.toShape (by simp [Ty.shape])
        | _ =>
            subst_vars
            simp only [Ty.StructHead, reduceCtorEq] at *
      · exact .here hτ
  | @cons T n τs υs k σ₀ u P hget _ ih =>
      intro Α τ hwf h
      obtain ⟨hwfτs, -, hwfυs⟩ := Ty.WellFormed.cons_iff.mp hwf
      have hwf₀ : σ₀.WellFormed D Δ := hwfυs σ₀ (List.mem_of_getElem? hget)
      by_cases hτ : τ.StructHead
      · cases h with
        | refl he =>
            subst he
            exact SubtypeTF.StructPathInv.lift_cons hget hget rfl (fun _ _ => Compat.reflOld rfl)
              rfl (fun _ _ => .refl rfl) (fun j hj => hwfτs _ (List.getElem_mem hj))
              (ih hwf₀ (.refl rfl))
        | cons h0 h1 hlenτ hcomp hlen hall hwf' =>
            simp only [Ty.cons.injEq] at h0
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
        | mutBorrowDeadRight _ _ _ _ hc' => exact absurd hc'.toShape (by simp [Ty.shape])
        | _ =>
            subst_vars
            simp only [Ty.StructHead, reduceCtorEq] at *
      · exact .here hτ

/-- A structural path reads a single node. -/
theorem Ty.StructAt.det {τ x y : Ty} {Q : PathElems} (hx : Ty.StructAt τ Q x)
    (hy : Ty.StructAt τ Q y) : x = y := by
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
theorem Ty.StructAt.prefix_structHead {τ x y : Ty} {Q₁ Q₂ : PathElems} {e : PathElem}
    (hx : Ty.StructAt τ (Q₁ ++ e :: Q₂) x) (hy : Ty.StructAt τ Q₁ y) : y.StructHead := by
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
theorem Ty.alphaS_empty {Γ : LftCtx} : ∀ (σ : Ty) (Q : PathElems),
    Ty.alphaS Γ ∅ σ Q = ∅
  | .box τ, .deref :: P => by simp only [Ty.alphaS]; exact Ty.alphaS_empty τ P
  | .mutBorrow α _ τ_c, .deref :: P => by
      simp only [Ty.alphaS, LftSet.filterLe_empty]
      exact Ty.alphaS_empty τ_c P
  | .tuple τs, .field i :: P => by
      simp only [Ty.alphaS]
      split
      · exact Ty.alphaS_empty _ P
      · rfl
  | .cons _ _ _ υs, .field k :: P => by
      simp only [Ty.alphaS]
      split
      · exact Ty.alphaS_empty _ P
      · rfl
  | .box _, [] | .mutBorrow .., [] | .tuple _, [] | .cons .., [] => by simp only [Ty.alphaS]
  | .box _, .field _ :: _ | .mutBorrow .., .field _ :: _ | .tuple _, .deref :: _
  | .cons .., .deref :: _ | .box _, .loan :: _ | .mutBorrow .., .loan :: _ | .tuple _, .loan :: _
  | .cons .., .loan :: _ => by simp only [Ty.alphaS]
  | .lit _, _ | .symbolic .., _ | .shrBorrow .., _ | .mutLoan .., _ | .shrLoan .., _
  | .resLoan .., _ | .resBorrow .., _ | .bot _, _ | .adt .., _ | .ifThenElse .., _
  | .fnPtr .., _ | .var _, _ | .variants .., _ => by simp only [Ty.alphaS]

/-- NORM's leaf at a dead region (R9.2 (i) item 2): if `&α mut (τ_p | τ_c) ≤ &β mut (τ'_p | τ'_c)`
    at the empty index and `β` is dead, then `&∅ mut (τ_p | τ_c) ≤ &β mut (τ'_p | τ'_c)`, unless
    the two are related only by Subtype-MutableBorrow-Dead-Right (the source is only forgettable)
    and `Γ ⊢ τ_c ≤ τ_p` fails (Forgettable-MutableBorrow at `∅` needs it). -/
theorem SubtypeTF.mutBorrow_none_of_deadRegion {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {α β : Option Lifetime} {τ_p τ_c τ'_p τ'_c : Ty}
    (h : SubtypeTF D Δ Γ ∅ (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c))
    (hb : LftDead Γ β) (hwfu : (Ty.mutBorrow α τ_p τ_c).WellFormed D Δ) :
    SubtypeTF D Δ Γ ∅ (.mutBorrow (none : Option Lifetime) τ_p τ_c) (.mutBorrow β τ'_p τ'_c) ∨
      (SubtypeTF.OnlyDeadRight D Δ Γ ∅ α β τ_p τ_c τ'_p τ'_c ∧ ¬ Subtype D Δ Γ ∅ τ_c τ_p) := by
  have hwf : τ_p.WellFormed D Δ := (Ty.WellFormed.mutBorrow_iff.mp hwfu).2.1
  cases h with
  | refl he =>
      simp only [Ty.mutBorrow.injEq] at he
      obtain ⟨-, rfl, rfl⟩ := he
      exact .inl (.mutBorrow rfl rfl (.deadLe hb) (.refl rfl) (.refl rfl) hwf)
  | mutBorrow h0 h1 _ hp hc hwfp =>
      simp only [Ty.mutBorrow.injEq] at h0 h1
      obtain ⟨-, rfl, rfl⟩ := h0
      obtain ⟨e1, rfl, rfl⟩ := h1
      have e1' := congrArg LftVar.toFree? e1
      simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e1'
      subst e1'
      rw [LftSet.filterLe_empty] at hc
      exact .inl (.mutBorrow rfl rfl (.deadLe hb) hp
        (by simpa only [LftSet.filterLe_empty] using hc) hwfp)
  | mutBorrowDeadRight h1 hd hf hpc' hc =>
      have e1 := h1
      simp only [Ty.mutBorrow.injEq] at e1
      obtain ⟨e1, rfl, rfl⟩ := e1
      have e1' := congrArg LftVar.toFree? e1
      simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e1'
      subst e1'
      by_cases hcg : LftGe Γ α β ∧ SubtypeTF D Δ Γ ∅ τ'_p τ_p ∧
          SubtypeTF D Δ Γ (LftSet.filterLe Γ α ∅) τ_c τ'_c ∧ τ'_p.WellFormed D Δ
      · obtain ⟨-, hp, hc', hwfp⟩ := hcg
        rw [LftSet.filterLe_empty] at hc'
        exact .inl (.mutBorrow rfl rfl (.deadLe hb) hp
          (by simpa only [LftSet.filterLe_empty] using hc') hwfp)
      by_cases hpc : Subtype D Δ Γ ∅ τ_c τ_p
      · obtain ⟨-, hfc⟩ := Forgettable.mutBorrow_inv hD hwfu hf
        rw [LftSet.filterLe_empty] at hfc
        have hfc' : Forgettable D Δ Γ (LftSet.filterLe Γ none ∅) true τ_c := by
          rw [LftSet.filterLe_empty]
          exact hfc
        exact .inl (.mutBorrowDeadRight h1 hd (.mutBorrow rfl hpc hfc') hpc'
          (.trans (.mutBorrow rfl rfl (.reflOld rfl) (.reflOld rfl)) hc))
      · exact .inr ⟨⟨hb, hcg⟩, hpc⟩
  | _ => simp only [reduceCtorEq] at *

/-- **NORM below a structural path, at a dead region** (R9.2 (i) item 2): at the empty index, if
    the target has a mutable borrow `&β mut` with `β` dead at the end of a structural path of the
    source that reads `&α mut (τ_p | τ_c)`, then putting the view `∅` there keeps the subtyping,
    unless (merge with `main`) a mutable borrow crossed by the path is related only by
    Subtype-MutableBorrow-Dead-Right (`SubtypeTF.DeadRightAlong`), or the end is, with
    `Γ ⊢ τ_c ≤ τ_p` failing. -/
theorem SubtypeTF.replace_norm_deadRegion {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx}
    {σ σ' τ τ_p τ_c τ'_p τ'_c : Ty} {Q : PathElems} {α β : Option Lifetime}
    (hσQ : Ty.StructAt σ Q (.mutBorrow α τ_p τ_c)) (hwfσ : σ.WellFormed D Δ)
    (h : SubtypeTF D Δ Γ ∅ σ τ) (hτQ : Ty.StructAt τ Q (.mutBorrow β τ'_p τ'_c))
    (hb : LftDead Γ β)
    (hrep : Ty.ReplaceAt σ Q (.mutBorrow α τ_p τ_c)
      (.mutBorrow (none : Option Lifetime) τ_p τ_c) σ') :
    SubtypeTF D Δ Γ ∅ σ' τ ∨ SubtypeTF.DeadRightAlong D Δ Γ ∅ σ τ Q ∨
      (SubtypeTF.OnlyDeadRight D Δ Γ ∅ α β τ_p τ_c τ'_p τ'_c ∧ ¬ Subtype D Δ Γ ∅ τ_c τ_p) := by
  have hwfu : (Ty.mutBorrow (α : Option LftVar) τ_p τ_c).WellFormed D Δ := hσQ.wellFormed hwfσ
  rcases SubtypeTF.structPath_inv hσQ hwfσ h with ⟨τu, hst, hsub, hc⟩ |
      ⟨Q₁, e, Q₂, τ₁, hQ, hst, hn⟩ | hdr
  · cases hst.det hτQ
    rw [Ty.alphaS_empty] at hsub hc
    rcases SubtypeTF.mutBorrow_none_of_deadRegion hD hsub hb hwfu with hle | hleaf
    · exact .inl (hc _ _ hrep hle)
    · exact .inr (.inr hleaf)
  · subst hQ
    exact absurd (hτQ.prefix_structHead hst) hn
  · exact .inr (.inl hdr)

/-! ### `⊥` regions without `Ty.PathLive` (merge with `main`)

`SubtypeTF.at_bot_alpha` and `SubtypeTF.replaceBot` assume that no mutable borrow of the target
crossed by the path is dead (`Ty.PathLive`). The variants below follow the congruence
Subtype-MutableBorrow at every crossed borrow whose congruence premises hold, also when the borrow
is dead, and return `SubtypeTF.DeadRightAlong` only when a crossed borrow is related only by
Subtype-MutableBorrow-Dead-Right. -/

namespace SubtypeTF.DeadRightAlong

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}

theorem here {α β : Option Lifetime} {τ_p τ_c τ'_p τ'_c : Ty} {Q : PathElems}
    (h : SubtypeTF.OnlyDeadRight D Δ Γ Α α β τ_p τ_c τ'_p τ'_c) :
    SubtypeTF.DeadRightAlong D Δ Γ Α (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c)
      (.deref :: Q) :=
  ⟨[], Q, α, β, τ_p, τ_c, τ'_p, τ'_c, rfl, .nil, .nil, by simpa only [Ty.alphaS] using h⟩

theorem lift_box {σ₀ τ₀ : Ty} {Q : PathElems}
    (h : SubtypeTF.DeadRightAlong D Δ Γ Α σ₀ τ₀ Q) :
    SubtypeTF.DeadRightAlong D Δ Γ Α (.box σ₀) (.box τ₀) (.deref :: Q) := by
  obtain ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, hQ, hσ₁, hτ₁, hdr⟩ := h
  exact ⟨.deref :: Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, by simp [hQ], .box hσ₁, .box hτ₁,
    by simpa only [Ty.alphaS] using hdr⟩

theorem lift_mutBorrow {α : Option Lifetime} {β : Option LftVar} {τ_p τ'_p σ₀ τ₀ : Ty}
    {Q : PathElems} (h : SubtypeTF.DeadRightAlong D Δ Γ (LftSet.filterLe Γ α Α) σ₀ τ₀ Q) :
    SubtypeTF.DeadRightAlong D Δ Γ Α (.mutBorrow α τ_p σ₀) (.mutBorrow β τ'_p τ₀)
      (.deref :: Q) := by
  obtain ⟨Q₁, Q₂, α₁, β₁, τ_p₁, τ_c₁, τ'_p₁, τ'_c₁, hQ, hσ₁, hτ₁, hdr⟩ := h
  exact ⟨.deref :: Q₁, Q₂, α₁, β₁, τ_p₁, τ_c₁, τ'_p₁, τ'_c₁, by simp [hQ], .mutBorrow hσ₁,
    .mutBorrow hτ₁,
    by simpa only [Ty.alphaS, LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] using hdr⟩

theorem lift_tuple {τs τs' : List Ty} {i : Nat} {σ₀ τ₀ : Ty} {Q : PathElems}
    (hget : τs[i]? = some σ₀) (hget' : τs'[i]? = some τ₀)
    (h : SubtypeTF.DeadRightAlong D Δ Γ Α σ₀ τ₀ Q) :
    SubtypeTF.DeadRightAlong D Δ Γ Α (.tuple τs) (.tuple τs') (.field i :: Q) := by
  obtain ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, hQ, hσ₁, hτ₁, hdr⟩ := h
  exact ⟨.field i :: Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, by simp [hQ], .tuple hget hσ₁,
    .tuple hget' hτ₁, by simpa only [Ty.alphaS, hget] using hdr⟩

theorem lift_cons {T : String} {n : Nat} {τs τs' υs υs' : List Ty} {k : Nat} {σ₀ τ₀ : Ty}
    {Q : PathElems} (hget : υs[k]? = some σ₀) (hget' : υs'[k]? = some τ₀)
    (h : SubtypeTF.DeadRightAlong D Δ Γ Α σ₀ τ₀ Q) :
    SubtypeTF.DeadRightAlong D Δ Γ Α (.cons T n τs υs) (.cons T n τs' υs') (.field k :: Q) := by
  obtain ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, hQ, hσ₁, hτ₁, hdr⟩ := h
  exact ⟨.field k :: Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, by simp [hQ], .cons hget hσ₁,
    .cons hget' hτ₁, by simpa only [Ty.alphaS, hget] using hdr⟩

end SubtypeTF.DeadRightAlong

/-- **`SubtypeTF.at_bot_alpha` without `Ty.PathLive`**: the source node at a `⊥` of the target is
    below that `⊥` at the tracked index, or a mutable borrow crossed by the path is related only by
    Subtype-MutableBorrow-Dead-Right (`SubtypeTF.DeadRightAlong`). A dead crossed borrow whose
    congruence premises hold is followed by Subtype-MutableBorrow. -/
theorem SubtypeTF.at_bot_alpha_or_deadRight {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {σ Q u}, Ty.StructAt σ Q u →
      ∀ {Γ : LftCtx} {Α : LftSet} {τ A : Ty}, σ.WellFormed D Δ → SubtypeTF D Δ Γ Α σ τ →
        Ty.StructAt τ Q (.bot A) →
          SubtypeTF D Δ Γ (Ty.alphaS Γ Α σ Q) u (.bot A) ∨
            SubtypeTF.DeadRightAlong D Δ Γ Α σ τ Q := by
  intro σ Q u hσ
  induction hσ with
  | nil =>
      intro Γ Α τ A _ h hτ
      cases hτ
      exact .inl (by simpa only [Ty.alphaS] using h)
  | @box τ₀ u P _ ih =>
      intro Γ Α τ A hwf h hτ
      have hwf₀ := Ty.WellFormed.box_iff.mp hwf
      simp only [Ty.alphaS]
      cases hτ with
      | @box τ₁ _ _ hτ₁ =>
          cases h with
          | refl he =>
              cases he
              exact (ih hwf₀ (.refl rfl) hτ₁).imp id SubtypeTF.DeadRightAlong.lift_box
          | box h0 h1 hc =>
              cases h0
              cases h1
              exact (ih hwf₀ hc hτ₁).imp id SubtypeTF.DeadRightAlong.lift_box
          | _ => simp only [reduceCtorEq] at *
      | mutBorrow =>
          cases h with
          | mutBorrowDeadRight _ _ _ _ hc' => exact absurd hc'.toShape (by simp [Ty.shape])
          | _ => simp only [reduceCtorEq] at *
  | @mutBorrow α τ_p τ_c u P _ ih =>
      intro Γ Α τ A hwf h hτ
      obtain ⟨-, -, hwf₀, hcl⟩ := Ty.WellFormed.mutBorrow_iff.mp hwf
      obtain ⟨a, rfl⟩ : ∃ a : Option Lifetime, (a >>= fun x => pure (LftVar.free x)) = α := by
        rcases α with _ | (x | ⟨d, i⟩)
        · exact ⟨none, rfl⟩
        · exact ⟨some x, rfl⟩
        · simp [LftVar.ClosedIn] at hcl
      have hα : ∀ {Α' : LftSet},
          SubtypeTF D Δ Γ (Ty.alphaS Γ (LftSet.filterLe Γ a Α') τ_c P) u (.bot A) →
          SubtypeTF D Δ Γ (Ty.alphaS Γ Α' (.mutBorrow (a >>= fun x => pure (LftVar.free x)) τ_p
            τ_c) (.deref :: P)) u (.bot A) := fun h' => by
        simpa only [Ty.alphaS, LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] using h'
      cases hτ with
      | @mutBorrow β₀ τ'_p τ'_c _ _ hτ₁ =>
          cases h with
          | refl he =>
              injection he with e1 e2 e3
              subst e1 e2 e3
              exact (ih (Α := LftSet.filterLe Γ a Α) hwf₀ (.refl rfl) hτ₁).imp hα
                SubtypeTF.DeadRightAlong.lift_mutBorrow
          | mutBorrow h0 h1 _ _ hcur _ =>
              simp only [Ty.mutBorrow.injEq] at h0 h1
              obtain ⟨e0, rfl, rfl⟩ := h0
              obtain ⟨e1, rfl, rfl⟩ := h1
              have e0' := congrArg LftVar.toFree? e0
              simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e0'
              subst e0'
              exact (ih hwf₀ hcur hτ₁).imp hα SubtypeTF.DeadRightAlong.lift_mutBorrow
          | @mutBorrowDeadRight _ _ _ _ β τ'_p₂ τ'_c₂ h1 hd _ _ _ =>
              simp only [Ty.mutBorrow.injEq] at h1
              obtain ⟨rfl, rfl, rfl⟩ := h1
              by_cases hcg : LftGe Γ a β ∧ SubtypeTF D Δ Γ ∅ τ'_p τ_p ∧
                  SubtypeTF D Δ Γ (LftSet.filterLe Γ a Α) τ_c τ'_c ∧ τ'_p.WellFormed D Δ
              · obtain ⟨-, -, hc, -⟩ := hcg
                exact (ih hwf₀ hc hτ₁).imp hα SubtypeTF.DeadRightAlong.lift_mutBorrow
              · exact .inr (SubtypeTF.DeadRightAlong.here ⟨hd, hcg⟩)
          | _ => simp only [reduceCtorEq] at *
      | box =>
          cases h with
          | _ => simp only [reduceCtorEq] at *
  | @tuple τs i τ₀ u P hget _ ih =>
      intro Γ Α τ A hwf h hτ
      have hwf₀ : τ₀.WellFormed D Δ :=
        Ty.WellFormed.tuple_iff.mp hwf τ₀ (List.mem_of_getElem? hget)
      simp only [Ty.alphaS, hget]
      cases hτ with
      | @tuple τs' _ τ₁ _ _ hget' hτ₁ =>
          cases h with
          | refl he =>
              cases he
              rw [hget] at hget'
              cases hget'
              exact (ih hwf₀ (.refl rfl) hτ₁).imp id
                (SubtypeTF.DeadRightAlong.lift_tuple hget hget)
          | tuple h0 h1 hlen hall =>
              cases h0
              cases h1
              have hi : i < τs.length := (List.getElem?_eq_some_iff.mp hget).1
              have e₀ : τs[i] = τ₀ := (List.getElem?_eq_some_iff.mp hget).2
              have e₁ : τs'[i]'(hlen ▸ hi) = τ₁ := (List.getElem?_eq_some_iff.mp hget').2
              have h₁ := hall i hi
              rw [e₀, e₁] at h₁
              exact (ih hwf₀ h₁ hτ₁).imp id (SubtypeTF.DeadRightAlong.lift_tuple hget hget')
          | _ => simp only [reduceCtorEq] at *
      | cons =>
          cases h with
          | _ => simp only [reduceCtorEq] at *
  | @cons T n τs υs k υ u P hget _ ih =>
      intro Γ Α τ A hwf h hτ
      obtain ⟨-, -, hwfυs⟩ := Ty.WellFormed.cons_iff.mp hwf
      have hwf₀ : υ.WellFormed D Δ := hwfυs υ (List.mem_of_getElem? hget)
      simp only [Ty.alphaS, hget]
      cases hτ with
      | @cons _ _ τs' υs' _ υ₁ _ _ hget' hτ₁ =>
          cases h with
          | refl he =>
              cases he
              rw [hget] at hget'
              cases hget'
              exact (ih hwf₀ (.refl rfl) hτ₁).imp id
                (SubtypeTF.DeadRightAlong.lift_cons hget hget)
          | cons h0 h1 _ _ hlen hall _ =>
              cases h0
              cases h1
              have hk : k < υs.length := (List.getElem?_eq_some_iff.mp hget).1
              have e₀ : υs[k] = υ := (List.getElem?_eq_some_iff.mp hget).2
              have e₁ : υs'[k]'(hlen ▸ hk) = υ₁ := (List.getElem?_eq_some_iff.mp hget').2
              have h₁ := hall k hk
              rw [e₀, e₁] at h₁
              exact (ih hwf₀ h₁ hτ₁).imp id (SubtypeTF.DeadRightAlong.lift_cons hget hget')
          | _ => simp only [reduceCtorEq] at *
      | tuple =>
          cases h with
          | _ => simp only [reduceCtorEq] at *

/-- **`SubtypeTF.replaceBot` without `Ty.PathLive`**: replacing the source's node at a `⊥` of the
    target by `⊥ τ_b` keeps the subtyping, or a mutable borrow crossed by the path is related only
    by Subtype-MutableBorrow-Dead-Right (`SubtypeTF.DeadRightAlong`). A dead crossed borrow whose
    congruence premises hold is followed by Subtype-MutableBorrow. -/
theorem SubtypeTF.replaceBot_or_deadRight {D : DeclCtx} {Δ : TyVarCtx} {A τ_b : Ty}
    (hc : Compat D A (.bot τ_b)) :
    ∀ {σ P u w σ'}, Ty.ReplaceAt σ P u w σ' → w = .bot τ_b →
      ∀ {Γ : LftCtx} {Α : LftSet} {τ : Ty}, σ.WellFormed D Δ → SubtypeTF D Δ Γ Α σ τ →
        τ.WellFormed D Δ → Ty.StructAt τ P (.bot A) →
          SubtypeTF D Δ Γ Α σ' τ ∨ SubtypeTF.DeadRightAlong D Δ Γ Α σ τ P := by
  intro σ P u w σ' hrep hwb
  induction hrep with
  | nil =>
      intro Γ Α τ _ _ hwf hτ
      subst hwb
      cases hτ
      exact .inl (.bot rfl rfl (.bot rfl) hc (Ty.WellFormed.bot_iff.mp hwf))
  | @box τ₀ τ₀' u w P hrep ih =>
      intro Γ Α τ hwfσ h hwf hτ
      have hwfσ₀ := Ty.WellFormed.box_iff.mp hwfσ
      cases hτ with
      | @box τ₁ _ _ hτ₁ =>
          have hwf₁ := Ty.WellFormed.box_iff.mp hwf
          cases h with
          | refl he =>
              cases he
              exact (ih hwb hwfσ₀ (.refl rfl) hwf₁ hτ₁).imp (fun h' => .box rfl rfl h')
                SubtypeTF.DeadRightAlong.lift_box
          | box h0 h1 hc' =>
              cases h0
              cases h1
              exact (ih hwb hwfσ₀ hc' hwf₁ hτ₁).imp (fun h' => .box rfl rfl h')
                SubtypeTF.DeadRightAlong.lift_box
          | _ => simp only [reduceCtorEq] at *
      | mutBorrow =>
          cases h with
          | mutBorrowDeadRight _ _ _ _ hc' => exact absurd hc'.toShape (by simp [Ty.shape])
          | _ => simp only [reduceCtorEq] at *
  | @mutBorrow α τ_p τ_c τ'_c u w P hrep ih =>
      intro Γ Α τ hwfσ h hwf hτ
      obtain ⟨-, -, hwfσ₀, hclσ⟩ := Ty.WellFormed.mutBorrow_iff.mp hwfσ
      obtain ⟨a, rfl⟩ : ∃ a : Option Lifetime, (a >>= fun x => pure (LftVar.free x)) = α := by
        rcases α with _ | (x | ⟨d, i⟩)
        · exact ⟨none, rfl⟩
        · exact ⟨some x, rfl⟩
        · simp [LftVar.ClosedIn] at hclσ
      cases hτ with
      | @mutBorrow β τ'_p τ₁ _ _ hτ₁ =>
          obtain ⟨-, hwfp, hwf₁, -⟩ := Ty.WellFormed.mutBorrow_iff.mp hwf
          cases h with
          | refl he =>
              injection he with e1 e2 e3
              subst e1 e2 e3
              exact (ih (Α := LftSet.filterLe Γ a Α) hwb hwfσ₀ (.refl rfl) hwf₁ hτ₁).imp
                (fun h' => .mutBorrow rfl rfl (BC.LftLe.reflOld rfl) (.refl rfl) h' hwfp)
                SubtypeTF.DeadRightAlong.lift_mutBorrow
          | mutBorrow h0 h1 hge hp hcur hw =>
              simp only [Ty.mutBorrow.injEq] at h0 h1
              obtain ⟨e0, rfl, rfl⟩ := h0
              obtain ⟨e1, rfl, rfl⟩ := h1
              subst e1
              have e0' := congrArg LftVar.toFree? e0
              simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e0'
              subst e0'
              exact (ih hwb hwfσ₀ hcur hwf₁ hτ₁).imp (fun h' => .mutBorrow rfl rfl hge hp h' hw)
                SubtypeTF.DeadRightAlong.lift_mutBorrow
          | @mutBorrowDeadRight _ _ _ _ β' τ'_p' τ'_c' h1 hd _ _ _ =>
              simp only [Ty.mutBorrow.injEq] at h1
              obtain ⟨rfl, rfl, rfl⟩ := h1
              by_cases hcg : LftGe Γ a β' ∧ SubtypeTF D Δ Γ ∅ τ'_p τ_p ∧
                  SubtypeTF D Δ Γ (LftSet.filterLe Γ a Α) τ_c τ₁ ∧ τ'_p.WellFormed D Δ
              · obtain ⟨hge, hp, hcur, hw⟩ := hcg
                exact (ih hwb hwfσ₀ hcur hwf₁ hτ₁).imp
                  (fun h' => .mutBorrow rfl rfl hge hp h' hw)
                  SubtypeTF.DeadRightAlong.lift_mutBorrow
              · exact .inr (SubtypeTF.DeadRightAlong.here ⟨hd, hcg⟩)
          | _ => simp only [reduceCtorEq] at *
      | box =>
          cases h with
          | _ => simp only [reduceCtorEq] at *
  | @tuple τs i τ₀ τ₀' u w P hget hrep ih =>
      intro Γ Α τ hwfσ h hwf hτ
      have hwfσ₀ : τ₀.WellFormed D Δ :=
        Ty.WellFormed.tuple_iff.mp hwfσ τ₀ (List.mem_of_getElem? hget)
      cases hτ with
      | @tuple τs' _ τ₁ _ _ hget' hτ₁ =>
          have hwf₁ : τ₁.WellFormed D Δ :=
            Ty.WellFormed.tuple_iff.mp hwf τ₁ (List.mem_of_getElem? hget')
          have key : ∀ (hlen : τs.length = τs'.length), SubtypeTF D Δ Γ Α τ₀' τ₁ →
              (∀ j (hj : j < τs.length), SubtypeTF D Δ Γ Α τs[j] (τs'[j]'(hlen ▸ hj))) →
              SubtypeTF D Δ Γ Α (.tuple (τs.set i τ₀')) (.tuple τs') := by
            intro hlen h₁ hall
            refine .tuple rfl rfl (by simpa using hlen) fun j hj => ?_
            have hj' : j < τs.length := by simpa using hj
            by_cases hji : j = i
            · subst hji
              have e₁ : τs'[j]'(hlen ▸ hj') = τ₁ := (List.getElem?_eq_some_iff.mp hget').2
              simp only [List.getElem_set_self, e₁]
              exact h₁
            · simp only [List.getElem_set_ne (Ne.symm hji)]
              exact hall j hj'
          cases h with
          | refl he =>
              cases he
              rw [hget] at hget'
              cases hget'
              exact (ih hwb hwfσ₀ (.refl rfl) hwf₁ hτ₁).imp
                (fun h' => key rfl h' fun j hj => .refl rfl)
                (SubtypeTF.DeadRightAlong.lift_tuple hget hget)
          | tuple h0 h1 hlen hall =>
              cases h0
              cases h1
              have hi : i < τs.length := (List.getElem?_eq_some_iff.mp hget).1
              have e₀ : τs[i] = τ₀ := (List.getElem?_eq_some_iff.mp hget).2
              have e₁ : τs'[i]'(hlen ▸ hi) = τ₁ := (List.getElem?_eq_some_iff.mp hget').2
              have h₁ := hall i hi
              rw [e₀, e₁] at h₁
              exact (ih hwb hwfσ₀ h₁ hwf₁ hτ₁).imp (fun h' => key hlen h' hall)
                (SubtypeTF.DeadRightAlong.lift_tuple hget hget')
          | _ => simp only [reduceCtorEq] at *
      | cons =>
          cases h with
          | _ => simp only [reduceCtorEq] at *
  | @cons T n τs υs k υ υ' u w P hget hrep ih =>
      intro Γ Α τ hwfσ h hwf hτ
      obtain ⟨-, -, hwfσυs⟩ := Ty.WellFormed.cons_iff.mp hwfσ
      have hwfσ₀ : υ.WellFormed D Δ := hwfσυs υ (List.mem_of_getElem? hget)
      cases hτ with
      | @cons _ _ τs' υs' _ υ₁ _ _ hget' hτ₁ =>
          obtain ⟨hwfτs, -, hwfυs⟩ := Ty.WellFormed.cons_iff.mp hwf
          have hwf₁ : υ₁.WellFormed D Δ := hwfυs υ₁ (List.mem_of_getElem? hget')
          have key : ∀ (hlenτ : τs.length = τs'.length)
              (hc' : ∀ j (hj : j < τs.length), Compat D τs[j] (τs'[j]'(hlenτ ▸ hj)))
              (hlen : υs.length = υs'.length), SubtypeTF D Δ Γ Α υ' υ₁ →
              (∀ j (hj : j < υs.length), SubtypeTF D Δ Γ Α υs[j] (υs'[j]'(hlen ▸ hj))) →
              SubtypeTF D Δ Γ Α (.cons T n τs (υs.set k υ')) (.cons T n τs' υs') := by
            intro hlenτ hc' hlen h₁ hall
            refine .cons rfl rfl hlenτ hc' (by simpa using hlen) (fun j hj => ?_)
              (fun j hj => hwfτs _ (List.getElem_mem hj))
            have hj' : j < υs.length := by simpa using hj
            by_cases hjk : j = k
            · subst hjk
              have e₁ : υs'[j]'(hlen ▸ hj') = υ₁ := (List.getElem?_eq_some_iff.mp hget').2
              simp only [List.getElem_set_self, e₁]
              exact h₁
            · simp only [List.getElem_set_ne (Ne.symm hjk)]
              exact hall j hj'
          cases h with
          | refl he =>
              cases he
              rw [hget] at hget'
              cases hget'
              exact (ih hwb hwfσ₀ (.refl rfl) hwf₁ hτ₁).imp
                (fun h' => key rfl (fun _ _ => .reflOld rfl) rfl h' fun j hj => .refl rfl)
                (SubtypeTF.DeadRightAlong.lift_cons hget hget)
          | cons h0 h1 hlenτ hc' hlen hall _ =>
              cases h0
              cases h1
              have hk : k < υs.length := (List.getElem?_eq_some_iff.mp hget).1
              have e₀ : υs[k] = υ := (List.getElem?_eq_some_iff.mp hget).2
              have e₁ : υs'[k]'(hlen ▸ hk) = υ₁ := (List.getElem?_eq_some_iff.mp hget').2
              have h₁ := hall k hk
              rw [e₀, e₁] at h₁
              exact (ih hwb hwfσ₀ h₁ hwf₁ hτ₁).imp (fun h' => key hlenτ hc' hlen h' hall)
                (SubtypeTF.DeadRightAlong.lift_cons hget hget')
          | _ => simp only [reduceCtorEq] at *
      | tuple =>
          cases h with
          | _ => simp only [reduceCtorEq] at *

/-- **`BC.Subtype.replace_botAt` without `Ty.PathLive`**: the replacement keeps the subtyping, or a
    mutable borrow of the target crossed by the path is related only by
    Subtype-MutableBorrow-Dead-Right (`SubtypeTF.DeadRightAlong`). -/
theorem Subtype.replace_botAt_or_deadRight {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {σ τ σ' u A τ_b : Ty} {P : PathElems}
    (h : Subtype D Δ Γ Α σ τ) (hwfσ : σ.WellFormed D Δ) (hwfτ : τ.WellFormed D Δ)
    (hrep : Ty.ReplaceAt σ P u (.bot τ_b) σ') (hτ : Ty.StructAt τ P (.bot A))
    (hc : Compat D A (.bot τ_b)) :
    Subtype D Δ Γ Α σ' τ ∨ SubtypeTF.DeadRightAlong D Δ Γ Α σ τ P :=
  ((h.toTransFree hD hwfσ).replaceBot_or_deadRight hc hrep rfl hwfσ hwfτ hτ).imp
    SubtypeTF.toSubtype id

end BorrowCheck.BC

end
