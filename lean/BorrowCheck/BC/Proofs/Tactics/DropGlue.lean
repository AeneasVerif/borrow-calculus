module

public import BorrowCheck.BC.Proofs.Tactics.StorageDead
public import BorrowCheck.BC.Proofs.EnvLegacy

@[expose] public section

/-!
# The drop of a place

The extracted rustc tests drop a place `p` of type `τ` with
`_dk = &mut p; _rk = drop_glue::<'static, 'α, τ>(move _dk);`, followed by a
`match _rk`: a fresh `α`, `α ≤ 'static`, the borrow promising `⊥(τ)`, the call,
then the end of `α` and the removal of the dead loan of `p`.

`wpBlock_dropGlue` derives this sequence once and for all, the end of `α` (and
the removal of the loan) being performed before the `match` (a reorganization
before the next statement). As for `wpBlock_storageDead`, the bindings other
than the root of `p`, `_dk` and `_rk` are checked unchanged by the end of `α`
by `Env.endStableExceptB`; the root of `p`, holding the loan of `α` below the
projections of `p`, is checked by `Ty.dropEndB`.
-/

namespace BorrowCheck.BC.Tactics

open BorrowCheck.BC

/-! ### Values holding the loan of the ended lifetime -/

/-- An optional lifetime of a type which is the free lifetime `α`. -/
def lftIsB (α : Lifetime) : Option LftVar → Bool
  | some (.free a) => decide (a = α)
  | _ => false

mutual

/-- `τ` is end-stable (`Ty.endStableB`) except for mutable loans of `α`
    (dead in `Γ`) holding end-stable values, reached through tuples, boxes,
    constructors, the current values of mutable borrows and other mutable
    loans: the end of `α` turns them into dead loans (`Ty.endLoan`), which
    Reorg-Subtype removes (`Ty.cleanLoan`). -/
def Ty.dropEndB (D : DeclCtx) (Γ : LftCtx) (α : Lifetime) : Ty → Bool
  | .lit _ => true
  | .var _ => true
  | .tuple τs => Ty.dropEndListB D Γ α τs
  | .mutBorrow β τ_p τ_c =>
    lftLiveB Γ β && Ty.endStableB D Γ τ_p && Ty.dropEndB D Γ α τ_c
  | .shrBorrow β τ => Ty.endStableB D Γ (.shrBorrow β τ)
  | .mutLoan β τ =>
    (lftIsB α β && Ty.endStableB D Γ τ) || (lftLiveB Γ β && Ty.dropEndB D Γ α τ)
  | .shrLoan β τ => Ty.endStableB D Γ (.shrLoan β τ)
  | .resBorrow β τ_p γ τ_f => Ty.endStableB D Γ (.resBorrow β τ_p γ τ_f)
  | .resLoan β τ_p τ_c γ τ_f => Ty.endStableB D Γ (.resLoan β τ_p τ_c γ τ_f)
  | .box τ => Ty.dropEndB D Γ α τ
  | .adt T βs τs => Ty.endStableB D Γ (.adt T βs τs)
  | .cons _ _ _ υs => Ty.dropEndListB D Γ α υs
  | .bot _ => true
  | .fnPtr .. => false
  | .symbolic .. => true
  | .ifThenElse s τ₀ τ₁ => Ty.endStableB D Γ (.ifThenElse s τ₀ τ₁)
  | .variants .. => false

/-- `Ty.dropEndB` on every element of a list. -/
def Ty.dropEndListB (D : DeclCtx) (Γ : LftCtx) (α : Lifetime) : List Ty → Bool
  | [] => true
  | τ :: τs => Ty.dropEndB D Γ α τ && Ty.dropEndListB D Γ α τs

end

mutual

/-- The mutable loans of `α` (below tuples, boxes, constructors, current values
    of mutable borrows and mutable loans) made dead loans. -/
def Ty.endLoan (α : Lifetime) : Ty → Ty
  | .tuple τs => .tuple (Ty.endLoanList α τs)
  | .mutBorrow β τ_p τ_c => .mutBorrow β τ_p (Ty.endLoan α τ_c)
  | .mutLoan β τ => if lftIsB α β then .mutLoan none τ else .mutLoan β (Ty.endLoan α τ)
  | .box τ => .box (Ty.endLoan α τ)
  | .cons T n τs υs => .cons T n τs (Ty.endLoanList α υs)
  | τ => τ

/-- `Ty.endLoan` on every element of a list. -/
def Ty.endLoanList (α : Lifetime) : List Ty → List Ty
  | [] => []
  | τ :: τs => Ty.endLoan α τ :: Ty.endLoanList α τs

end

mutual

/-- The mutable loans of `α` (as for `Ty.endLoan`) removed. -/
def Ty.cleanLoan (α : Lifetime) : Ty → Ty
  | .tuple τs => .tuple (Ty.cleanLoanList α τs)
  | .mutBorrow β τ_p τ_c => .mutBorrow β τ_p (Ty.cleanLoan α τ_c)
  | .mutLoan β τ => if lftIsB α β then τ else .mutLoan β (Ty.cleanLoan α τ)
  | .box τ => .box (Ty.cleanLoan α τ)
  | .cons T n τs υs => .cons T n τs (Ty.cleanLoanList α υs)
  | τ => τ

/-- `Ty.cleanLoan` on every element of a list. -/
def Ty.cleanLoanList (α : Lifetime) : List Ty → List Ty
  | [] => []
  | τ :: τs => Ty.cleanLoan α τ :: Ty.cleanLoanList α τs

end

theorem Value.endLoanList_eq_map (α : Lifetime) :
    ∀ τs : List Ty, Ty.endLoanList α τs = τs.map (Ty.endLoan α)
  | [] => rfl
  | τ :: τs => by rw [Ty.endLoanList, Value.endLoanList_eq_map α τs, List.map_cons]

theorem Value.cleanLoanList_eq_map (α : Lifetime) :
    ∀ τs : List Ty, Ty.cleanLoanList α τs = τs.map (Ty.cleanLoan α)
  | [] => rfl
  | τ :: τs => by rw [Ty.cleanLoanList, Value.cleanLoanList_eq_map α τs, List.map_cons]

theorem Ty.dropEndListB_iff {D : DeclCtx} {Γ : LftCtx} {α : Lifetime} :
    ∀ {τs : List Ty}, Ty.dropEndListB D Γ α τs = true ↔
      ∀ i (hi : i < τs.length), Ty.dropEndB D Γ α τs[i] = true
  | [] => by simp [Ty.dropEndListB]
  | τ :: τs => by
    rw [Ty.dropEndListB, Bool.and_eq_true, Ty.dropEndListB_iff]
    constructor
    · rintro ⟨h, hs⟩ i hi
      cases i with
      | zero => exact h
      | succ i => exact hs i (by simpa using hi)
    · intro h
      exact ⟨h 0 (by simp), fun i hi => h (i + 1) (by simpa using hi)⟩

theorem lftIsB_sound {α : Lifetime} {β : Option LftVar} (h : lftIsB α β = true) :
    β = some (.free α) := by
  match β, h with
  | some (.free a), h =>
    rw [lftIsB, decide_eq_true_eq] at h
    rw [h]

/-- The conclusions of `Ty.dropEndB`: the end of `α` turns `τ` into
    `Ty.endLoan α τ` (Reorg-EndLifetimes), which is a subtype of
    `Ty.cleanLoan α τ` (Reorg-Subtype). -/
def DropEnd (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (α : Lifetime) (τ : Ty) : Prop :=
  τ.EndLifetimes D Γ (Ty.endLoan α τ) ∧ τ.Endable D Δ Γ ∧
    (∀ Α, SubtypeM D Δ Γ Α .regular (Ty.endLoan α τ) (Ty.cleanLoan α τ)) ∧
    (Ty.cleanLoan α τ).ValidLifetimes Γ

/-- An end-stable value without loan of `α` is left unchanged. -/
theorem DropEnd.of_endStable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {α : Lifetime}
    {τ : Ty} (h : Ty.endStableB D Γ τ = true) (he : Ty.endLoan α τ = τ)
    (hc : Ty.cleanLoan α τ = τ) : DropEnd D Δ Γ α τ := by
  have S := Ty.endStableB_sound (Δ := Δ) τ h
  unfold DropEnd
  refine ⟨?_, S.2.1, fun _ => ?_, ?_⟩
  · rw [he]
    exact S.1
  · rw [he, hc]
    exact SubtypeM.reflOld rfl
  · rw [hc]
    exact S.2.2

theorem Ty.dropEndB_sound {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {α : Lifetime}
    (hα : α ∉ Γ.live) : ∀ (τ : Ty), Ty.dropEndB D Γ α τ = true → DropEnd D Δ Γ α τ
  | .lit _, _ => DropEnd.of_endStable rfl rfl rfl
  | .var _, _ => DropEnd.of_endStable rfl rfl rfl
  | .tuple τs, h => by
    rw [Ty.dropEndB, Ty.dropEndListB_iff] at h
    have ih : ∀ i (hi : i < τs.length), DropEnd D Δ Γ α τs[i] := fun i hi =>
      Ty.dropEndB_sound hα τs[i] (h i hi)
    unfold DropEnd
    refine ⟨.tuple (τs' := τs.map (Ty.endLoan α)) rfl ?_ ?_ ?_, .tuple rfl (fun i hi => (ih i hi).2.1), fun Α => ?_, ?_⟩
    · rw [Ty.endLoan, Value.endLoanList_eq_map]
    · simp
    · intro i hi
      simpa using (ih i hi).1
    · rw [Ty.endLoan, Ty.cleanLoan, Value.endLoanList_eq_map, Value.cleanLoanList_eq_map]
      exact SubtypeM.tuple rfl rfl (by simp) (fun i hi => by simpa using (ih i (by simpa using hi)).2.2.1 Α)
    · rw [Ty.cleanLoan, Value.cleanLoanList_eq_map]
      exact .tuple rfl (fun i hi => by simpa using (ih i (by simpa using hi)).2.2.2)
  | .mutBorrow β τ_p τ_c, h => by
    simp only [Ty.dropEndB, Bool.and_eq_true] at h
    obtain ⟨⟨hβ, hp⟩, hc⟩ := h
    obtain ⟨a, rfl, ha⟩ := lftLiveB_sound hβ
    have Sp := Ty.endStableB_sound (Δ := Δ) τ_p hp
    have ihc := Ty.dropEndB_sound (Δ := Δ) hα τ_c hc
    unfold DropEnd
    refine ⟨.mutBorrowLive (α := some a) rfl rfl ha Sp.1 ihc.1,
      .mutBorrow (α := some a) rfl (fun hd => absurd hd (not_lftDead_of_mem ha)) ihc.2.1,
      fun Α => .mutBorrow (α := some a) (β := some a) rfl rfl (LftLe.refl) (.refl)
        (ihc.2.2.1 _),
      .mutBorrow (α := some a) rfl (LftValid_some.mpr ha) Sp.2.2 ihc.2.2.2⟩
  | .shrBorrow β τ, h => DropEnd.of_endStable h rfl rfl
  | .mutLoan β τ, h => by
    simp only [Ty.dropEndB, Bool.or_eq_true, Bool.and_eq_true] at h
    by_cases hβ : lftIsB α β = true
    · have hβ' := lftIsB_sound hβ
      subst hβ'
      have S : Ty.endStableB D Γ τ = true := by
        rcases h with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · obtain ⟨a, ha, hlive⟩ := lftLiveB_sound h
          cases ha
          exact absurd hlive hα
      have S' := Ty.endStableB_sound (Δ := Δ) τ S
      have he : Ty.endLoan α (.mutLoan (some (.free α)) τ) = .mutLoan none τ := by
        rw [Ty.endLoan, ite_eq_left hβ]
      have hc : Ty.cleanLoan α (.mutLoan (some (.free α)) τ) = τ := by
        rw [Ty.cleanLoan, ite_eq_left hβ]
      unfold DropEnd
      refine ⟨?_, .mutLoan (α := some α) rfl S'.2.1, fun Α => ?_, ?_⟩
      · rw [he]
        exact .mutLoanDead (α := some α) rfl rfl (LftDead.dead rfl hα) S'.1
      · rw [he, hc]
        exact .mutLoanDeadLeftOld (α := none) rfl rfl (by decide) (LftDead.emptyDead rfl) (.refl)
      · rw [hc]
        exact S'.2.2
    · have h' : lftLiveB Γ β = true ∧ Ty.dropEndB D Γ α τ = true := by
        rcases h with ⟨h, _⟩ | h
        · exact absurd h hβ
        · exact h
      obtain ⟨hl, hτ⟩ := h'
      obtain ⟨a, rfl, ha⟩ := lftLiveB_sound hl
      have ih := Ty.dropEndB_sound (Δ := Δ) hα τ hτ
      have he : Ty.endLoan α (.mutLoan (some (.free a)) τ) =
          .mutLoan (some (.free a)) (Ty.endLoan α τ) := by
        rw [Ty.endLoan, ite_eq_right hβ]
      have hc : Ty.cleanLoan α (.mutLoan (some (.free a)) τ) =
          .mutLoan (some (.free a)) (Ty.cleanLoan α τ) := by
        rw [Ty.cleanLoan, ite_eq_right hβ]
      unfold DropEnd
      refine ⟨?_, .mutLoan (α := some a) rfl ih.2.1, fun Α => ?_, ?_⟩
      · rw [he]
        exact .mutLoanLive (α := some a) rfl rfl ha ih.1
      · rw [he, hc]
        exact .mutLoan (α := some a) (β := some a) rfl rfl (LftLe.refl) (ih.2.2.1 Α)
      · rw [hc]
        exact .mutLoan (α := some a) rfl (LftValid_some.mpr ha) ih.2.2.2
  | .shrLoan β τ, h => DropEnd.of_endStable h rfl rfl
  | .resBorrow β τ_p γ τ_f, h => DropEnd.of_endStable h rfl rfl
  | .resLoan β τ_p τ_c γ τ_f, h => DropEnd.of_endStable h rfl rfl
  | .box τ, h => by
    rw [Ty.dropEndB] at h
    have ih := Ty.dropEndB_sound (Δ := Δ) hα τ h
    unfold DropEnd
    exact ⟨.box rfl rfl ih.1, .box rfl ih.2.1, fun Α => .box rfl rfl (ih.2.2.1 Α),
      .box rfl ih.2.2.2⟩
  | .adt T βs τs, h => DropEnd.of_endStable h rfl rfl
  | .cons T n τs υs, h => by
    rw [Ty.dropEndB, Ty.dropEndListB_iff] at h
    have ih : ∀ k (hk : k < υs.length), DropEnd D Δ Γ α υs[k] := fun k hk =>
      Ty.dropEndB_sound hα υs[k] (h k hk)
    unfold DropEnd
    refine ⟨.cons (υs' := υs.map (Ty.endLoan α)) rfl ?_ rfl (fun _ _ => .refl) ?_ ?_, .cons rfl (fun k hk => (ih k hk).2.1),
      fun Α => ?_, ?_⟩
    · rw [Ty.endLoan, Value.endLoanList_eq_map]
    · simp
    · intro k hk
      simpa using (ih k hk).1
    · rw [Ty.endLoan, Ty.cleanLoan, Value.endLoanList_eq_map, Value.cleanLoanList_eq_map]
      exact SubtypeM.cons rfl rfl rfl (fun _ _ => .refl) (by simp)
        (fun k hk => by simpa using (ih k (by simpa using hk)).2.2.1 Α)
    · rw [Ty.cleanLoan, Value.cleanLoanList_eq_map]
      exact .cons rfl (fun k hk => by simpa using (ih k (by simpa using hk)).2.2.2)
  | .bot _, _ => DropEnd.of_endStable rfl rfl rfl
  | .fnPtr .., h => absurd h (by simp [Ty.dropEndB])
  | .symbolic .., _ => DropEnd.of_endStable rfl rfl rfl
  | .ifThenElse s τ₀ τ₁, h => DropEnd.of_endStable h rfl rfl
  | .variants .., h => absurd h (by simp [Ty.dropEndB])
decreasing_by
  all_goals remove_invImage_assumptions
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem (List.getElem_mem (by assumption)); omega)

/-! ### The drop of a place -/

/-- `_dk = &mut p; _rk = f::<αs, τ>(move _dk);` (the drop of `p`, `f` being
    `drop_glue<'static, 'a, T>(x: &'a mut (⊥(T) | T)) -> Result<()>
    where 'a <= 'static`) evaluated as: the lifetimes `βs` made live and the
    fresh `α` (Reorg-FreshLifetime), `α ≤ s` (Reorg-AddConstraint), the borrow
    of `p` with loan and borrow lifetime `α` promising `⊥(τ)` (`Eval-Assign`,
    `Rv-MutBorrow`), the call (`Eval-Call`), then, before the rest of the block
    (the `match` on `_rk`), the end of `α` and `βs` (Reorg-EndLifetimes), back to
    `Γ`, and the removal of the dead loan of `p` (Reorg-Subtype). The root of
    `p` (at position `i`) is written by the borrow (`v'_x`), checked by
    `Ty.dropEndB` and ends as `Ty.cleanLoan α v'_x`; `_dk` and `_rk` end up
    with the moved-out borrow and the output of the call; the other bindings,
    checked by `Env.endStableExceptB`, are unchanged. The premises on the call,
    on the place and on the previous values of `_dk` and `_rk` are those of the
    rules, in the lifetime context `Γ₂` of the call. -/
theorem wpBlock_dropGlue {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ₂ : LftCtx} {Ω : Env}
    {rest : Block} {Q : Outcome → Prop} {p : Place} {dk rk f : String} {α s : Lifetime}
    {βs αs : List Lifetime} {τ v_x τ_c v'_x v''_x v_dk v_rk τ_out : Ty} {Pi : PathElems}
    {f_d : FunDecl} {i j k : Nat}
    (hα : α ∉ Γ.live) (hαβ : α ∉ βs) (hβs : ∀ β ∈ βs, β ∉ Γ.live) (hnd : βs.Nodup)
    (hs : s ∈ Γ.live) (hΓ₂ : Γ.storageDeadCtx βs α s hs = Γ₂)
    (hx : Ω.pos p.var = some i) (hv_x : Ω.lookup i = some v_x)
    (hdk : Ω.pos dk = some j) (hv_dk : Ω.lookup j = some v_dk)
    (hrk : Ω.pos rk = some k) (hv_rk : Ω.lookup k = some v_rk)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hacc : Ty.PlaceProj Γ₂ v_x p.projs .mut τ_c Pi)
    (hcompat_x : Compat D (.bot τ) τ_c)
    (hwrite : Ty.Write v_x Pi (.mutLoan (some (.free α)) (.bot τ)) v'_x)
    (hforget_dk : Forgettable D Δ Γ₂ ∅ false v_dk)
    (hcompat_dk : Compat D (.mutBorrow (some (.free α)) (.bot τ) τ_c) v_dk)
    (hmoveable : (Ty.mutBorrow (some (.free α)) (.bot τ) τ_c).Moveable D Δ)
    (hdecl : D.HasFunDecl f f_d)
    (hαs : αs.length = f_d.lifetimes.length)
    (hτs : [τ].length = f_d.typeVars.length)
    (hlive : ∀ a ∈ αs, LftLive Γ₂ a)
    (hτlive : ∀ τ' ∈ [τ], Ty.LiveLifetimes Γ₂ τ')
    (hτwf : ∀ τ' ∈ [τ], Ty.WellFormed D Δ τ')
    (hcs : ∀ c ∈ f_d.lifetimeConstraints,
      LftLe Γ₂ (f_d.lftSubst αs c.shorter) (f_d.lftSubst αs c.longer))
    (hmove : ∀ j τ_j, [τ][j]? = some τ_j → f_d.varIsMove j = true → τ_j.Moveable D Δ)
    (hcopy : ∀ j τ_j, [τ][j]? = some τ_j → f_d.varIsCopy j = true → Copyable D Δ τ_j)
    (hforget : ∀ j τ_j, [τ][j]? = some τ_j → f_d.varIsForget j = true →
      Forgettable D Δ Γ₂ ∅ false τ_j)
    (hargs : List.Forall₂ (fun υ (xτ : String × Ty) =>
      Subtype D Δ Γ₂ ∅ υ (Ty.substFunDecl f_d αs [τ] xτ.2))
      [.mutBorrow (some (.free α)) (.bot τ) τ_c] f_d.inputs)
    (hout : Ty.substFunDecl f_d αs [τ] f_d.output = τ_out)
    (hforget_rk : Forgettable D Δ Γ₂ ∅ false v_rk)
    (hcompat_rk : Compat D τ_out v_rk)
    (hrest : Env.endStableExceptB D Γ [i, j, k] 0 Ω.bindings = true)
    (hroot : Ty.dropEndB D Γ α v'_x = true)
    (hclean : Ty.cleanLoan α v'_x = v''_x)
    (hout_stable : Ty.endStableB D Γ τ_out = true)
    (h : WPBlock D Δ Γ (((Ω.update i v''_x).update j
      (.bot (.mutBorrow (some (.free α)) (.bot τ) τ_c))).update k τ_out) rest Q) :
    WPBlock D Δ Γ Ω (.assign ⟨dk, []⟩ (.mutBorrow p) ::
      .call ⟨rk, []⟩ f αs [τ] [.move ⟨dk, []⟩] :: rest) Q := by
  subst hΓ₂ hout hclean
  have hjk' : k ≠ j := Ne.symm hjk
  have hik' : k ≠ i := Ne.symm hik
  have hij' : j ≠ i := Ne.symm hij
  have hαΓ₂ : α ∈ (Γ.storageDeadCtx βs α s hs).live := by
    rw [LftCtx.storageDeadCtx_live]
    exact Finset.mem_insert_self _ _
  -- Reorg-FreshLifetime (`βs`, `α`), Reorg-AddConstraint (`α ≤ s`)
  refine wpBlock_addLiveList hβs hnd ?_
  refine wpBlock_directReorg (DirectReorg.freshLifetime (α := α)
    (LftCtx.fresh_of_not_live ?_) rfl rfl) ?_
  · rw [LftCtx.addLiveList_live, Finset.mem_union, List.mem_toFinset, not_or]
    exact ⟨hα, hαβ⟩
  refine wpBlock_directReorg (DirectReorg.addConstraint (α := α) (β := s) ?_ ?_ rfl rfl) ?_
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (by
      rw [LftCtx.addLiveList_live]
      exact Finset.mem_union_left _ hs)
  change WPBlock D Δ (Γ.storageDeadCtx βs α s hs) Ω _ Q
  -- `_dk = &mut p`
  set mb : Ty := .mutBorrow (some (.free α)) (.bot τ) τ_c with hmb
  set Ω₁ := Ω.update i v'_x with hΩ₁
  have hdk₁ : Ω₁.pos dk = some j := by rw [Env.update_findVarPos]; exact hdk
  have hv_dk₁ : Ω₁.lookup j = some v_dk := by rw [Env.update_lookup, hv_dk]; simp [hij']
  refine wpBlock_cons .refl ?_
  refine wpStmt_assign (EvalRv.mutBorrow (α := α) (β := α) (τ_p := .bot τ) rfl
    (Env.PlaceProj.baseOld hx hv_x hacc rfl) hcompat_x (.bot rfl) hαΓ₂ LftLe.refl
    (Env.Write.baseOld hv_x hwrite rfl) rfl)
    (envAccess_var hdk₁ hv_dk₁) hforget_dk hcompat_dk (envWrite_var hv_dk₁) ?_
  rw [SeqPost.unit]
  -- `_rk = f::<αs, τ>(move _dk)`
  set Ω₂ := Ω₁.update j mb with hΩ₂
  have hdk₂ : Ω₂.pos dk = some j := by rw [Env.update_findVarPos]; exact hdk₁
  have hv_dk₂ : Ω₂.lookup j = some mb := by rw [Env.update_lookup, hv_dk₁]; simp
  set Ω₃ := Ω₂.update j (.bot mb) with hΩ₃
  have hrk₃ : Ω₃.pos rk = some k := by
    rw [Env.update_findVarPos, Env.update_findVarPos, Env.update_findVarPos]; exact hrk
  have hv_rk₃ : Ω₃.lookup k = some v_rk := by
    rw [Env.update_lookup, Env.update_lookup, Env.update_lookup, hv_rk]; simp [hjk', hik']
  refine wpBlock_cons .refl ?_
  refine wpStmt_call' hdecl hαs hτs hlive hτlive hτwf hcs hmove hcopy hforget
    (EvalOps.cons (EvalOp.move rfl (envAccess_var hdk₂ hv_dk₂) hmoveable (envWrite_var hv_dk₂))
      (EvalOps.nil rfl))
    hargs (envAccess_var hrk₃ hv_rk₃) hforget_rk hcompat_rk (envWrite_var hv_rk₃) ?_
  rw [SeqPost.unit, Env.update_update_same]
  set τ_o := Ty.substFunDecl f_d αs [τ] f_d.output with hτ_o
  have hkill := LftCtx.storageDeadCtx_killSet (βs := βs) (s := s) (hs := hs) hα hβs
  have hother : ∀ (n : Nat) q, Ω.bindings[n]? = some q → n ≠ i → n ≠ j → n ≠ k →
      EndStable D Δ Γ q.2 := by
    intro n q hq hni hnj hnk
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hq
    have hB := Env.endStableExceptB_sound hrest n hlt (by simp [hni, hnj, hnk])
    rw [heq] at hB
    exact Ty.endStableB_sound q.2 hB
  have hτ_oS : EndStable D Δ Γ τ_o := Ty.endStableB_sound τ_o hout_stable
  have hrootS : DropEnd D Δ Γ α v'_x := Ty.dropEndB_sound hα v'_x hroot
  -- Reorg-EndLifetimes: `α` and `βs`
  refine wpBlock_directReorg
    (Ω' := ((Ω.update i (Ty.endLoan α v'_x)).update j (.bot mb)).update k τ_o)
    (DirectReorg.endLifetimes (Alpha := (α :: βs).toFinset) ?_ ?_ ?_ rfl) ?_
  · rw [NoOutliveFrozen, hkill]
    intro a ha
    rw [LftFrozen, LftCtx.storageDeadCtx_frozen] at ha
    exact Γ.frozenLive ha
  · rw [hkill]
    exact fun x τ hp => Env.update3_forall_mem (P := fun v => v.Endable D Δ Γ) hτ_oS.2.1
      (.bot rfl) hrootS.2.1 (fun n q hq hni hnj hnk => (hother n q hq hni hnj hnk).2.1) (x, τ) hp
  · rw [hkill]
    exact Env.update3_forall₂ (R := Ty.EndLifetimes D Γ) hτ_oS.1
      (.bot rfl rfl .refl) hrootS.1
      (fun n q hq hni hnj hnk => (hother n q hq hni hnj hnk).1)
  rw [hkill]
  -- Reorg-Subtype: the dead loan of `p`
  refine wpBlock_directReorg (DirectReorg.subtype rfl ?_ ?_) h
  · exact Env.Subtype.iff_forall₂.mpr (Env.update3_forall₂ (R := Subtype D Δ Γ ∅) .refl .refl
      (hrootS.2.2.1 ∅) (fun _ _ _ _ _ _ => .refl))
  · exact fun x τ hp => Env.update3_forall_mem (P := Ty.ValidLifetimes Γ) hτ_oS.2.2
      (.bot rfl) hrootS.2.2.2 (fun n q hq hni hnj hnk => (hother n q hq hni hnj hnk).2.2) (x, τ) hp

end BorrowCheck.BC.Tactics

end
