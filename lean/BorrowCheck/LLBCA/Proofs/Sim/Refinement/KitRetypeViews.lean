module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KitRetype
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.RefinementPinned

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # BC views along a current-view spine (proof layer)

`reports/bc3-w1-ki-c.md` (KI-c, `CheckBinding.simInvariant`). Along a current-view spine (boxes,
mutable borrows, shared loans, fake mutable loans, tuples, constructed ADTs) the BC view of a node is
built covariantly from the BC view of its child, so a leaf write decreasing the BC view of the leaf
decreases the BC view of every ancestor (`CurrentViewSpine.write_toBC_subtype`); a BC view of a
mutable borrow is one before and after, with the same lifetime and promise
(`CurrentViewSpine.write_mutBorrow_views`). Hence `Value.RetypeViews.of_spine`. -/

section Spine

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {K Γs : LftCtx} {nt old : Value}

/-- A leaf write along a current-view spine decreases the BC view of the root. -/
theorem CurrentViewSpine.write_toBC_subtype
    (hleaf : ∀ Α, BC.Subtype D Δ.toBC K Α nt.toBC old.toBC) :
    ∀ (T : PathElems) {r r' : Value}, CurrentViewSpine Γs r T old → Write r T nt r' →
      ∀ Α, BC.Subtype D Δ.toBC K Α r'.toBC r.toBC
  | [], r, r', hs, hw => by
      have hro : r = old := hs
      subst hro
      cases hw with
      | base _ ho => subst ho; exact hleaf
      | _ => simp_all
  | e :: T, r, r', hs, hw => by
      cases hw with
      | base hp _ => cases hp
      | derefBox hv hP hout hw' =>
          subst hv hout
          cases hP
          have ih := CurrentViewSpine.write_toBC_subtype hleaf T hs hw'
          intro Α
          simp only [Value.toBC]
          exact BC.SubtypeM.box rfl rfl (ih Α)
      | derefMutBorrow hv hP hout hw' =>
          subst hv hout
          cases hP
          have ih := CurrentViewSpine.write_toBC_subtype hleaf T hs hw'
          intro Α
          simp only [Value.toBC]
          exact BC.SubtypeM.mutBorrow rfl rfl (BC.LftLe.refl rfl) (BC.SubtypeM.refl rfl) (ih _)
      | @shrLoan _ _ _ _ _ vis ℓ α _ _ hv hP hout hw' =>
          subst hv hout
          cases hP
          have ih := CurrentViewSpine.write_toBC_subtype hleaf T hs hw'
          cases vis with
          | true =>
              intro Α
              simp only [Value.toBC]
              exact BC.SubtypeM.shrLoan rfl rfl (BC.LftLe.refl rfl) (ih _)
          | false => simpa [Value.toBC] using ih
      | fakeMutLoan hv hP hout hw' =>
          subst hv hout
          cases hP
          have ih := CurrentViewSpine.write_toBC_subtype hleaf T hs.2 hw'
          intro Α
          simp only [Value.toBC]
          exact BC.SubtypeM.mutLoan rfl rfl (BC.LftLe.refl rfl) (ih Α)
      | @fieldTuple _ _ _ v_i v_i' vs i _ _ hv hi hP hout hw' =>
          subst hv hout
          cases hP
          obtain ⟨hf, hs'⟩ := hs
          have hvi : vs[i] = v_i := by
            rw [List.getElem?_eq_getElem hf] at hi
            exact Option.some.inj hi
          subst hvi
          have ih := CurrentViewSpine.write_toBC_subtype hleaf T hs' hw'
          intro Α
          refine BC.SubtypeM.tuple (τs := (vs.set i v_i').map Value.toBC)
            (τs' := vs.map Value.toBC) (by simp [Value.toBC]) (by simp [Value.toBC])
            (by simp) fun j hj => ?_
          simp only [List.getElem_map, List.getElem_set]
          split_ifs with hji
          · subst hji
            exact ih Α
          · exact BC.SubtypeM.refl rfl
      | @fieldAdt _ _ _ υ_f υ' T₀ n cons αs? τs υs ηs ζ φ f _ _ hv hi hP hout hw' =>
          subst hv hout
          cases hP
          cases cons with
          | false => simp [CurrentViewSpine] at hs
          | true =>
              obtain ⟨hf, hs'⟩ := hs
              have hvi : υs[f] = υ_f := by
                rw [List.getElem?_eq_getElem hf] at hi
                exact Option.some.inj hi
              subst hvi
              have ih := CurrentViewSpine.write_toBC_subtype hleaf T hs' hw'
              intro Α
              simp only [Value.toBC]
              refine BC.SubtypeM.cons (τs := τs) (τs' := τs)
                (υs := (υs.set f υ').map Value.toBC) (υs' := υs.map Value.toBC)
                rfl rfl rfl
                (fun j hj => BC.Compat.refl rfl) (by simp) fun k hk => ?_
              simp only [List.getElem_map, List.getElem_set]
              split_ifs with hkf
              · subst hkf
                exact ih Α
              · exact BC.SubtypeM.refl rfl
      | _ => simp_all [CurrentViewSpine]

/-- Along a current-view spine, the BC view of a node is a mutable borrow before a leaf write iff
    after it, with the same lifetime and promise and a decreased current type, when neither leaf
    has a mutable-borrow BC view. -/
theorem CurrentViewSpine.write_mutBorrow_views
    (hleaf : ∀ Α, BC.Subtype D Δ.toBC K Α nt.toBC old.toBC)
    (hnt : ∀ β P C, nt.toBC ≠ .mutBorrow β P C) (hold : ∀ β P C, old.toBC ≠ .mutBorrow β P C) :
    ∀ (T : PathElems) {r r' : Value}, CurrentViewSpine Γs r T old → Write r T nt r' →
      ∀ (β : Option Lifetime) (P : BC.Value),
      ((∃ C', r'.toBC = .mutBorrow β P C') ↔ (∃ C, r.toBC = .mutBorrow β P C)) ∧
      ∀ C' C, r'.toBC = .mutBorrow β P C' → r.toBC = .mutBorrow β P C →
        ∀ Α, BC.Subtype D Δ.toBC K Α C' C
  | [], r, r', hs, hw, β, P => by
      have hro : r = old := hs
      subst hro
      cases hw with
      | base _ ho =>
          subst ho
          exact ⟨⟨fun ⟨C', h⟩ => absurd h (hnt _ _ _), fun ⟨C, h⟩ => absurd h (hold _ _ _)⟩,
            fun C' _ h' => absurd h' (hnt _ _ _)⟩
      | _ => simp_all
  | e :: T, r, r', hs, hw, β, P => by
      cases hw with
      | base hp _ => cases hp
      | derefBox hv hP hout hw' =>
          subst hv hout
          cases hP
          exact ⟨by simp [Value.toBC], fun C' C h' => by simp [Value.toBC] at h'⟩
      | derefMutBorrow hv hP hout hw' =>
          subst hv hout
          cases hP
          have hsub := CurrentViewSpine.write_toBC_subtype hleaf T hs hw'
          refine ⟨by simp [Value.toBC], fun C' C h' h => ?_⟩
          simp only [Value.toBC, BC.Value.mutBorrow.injEq] at h' h
          obtain ⟨-, -, rfl⟩ := h'
          obtain ⟨-, -, rfl⟩ := h
          exact hsub
      | @shrLoan _ _ _ _ _ vis ℓ α _ _ hv hP hout hw' =>
          subst hv hout
          cases hP
          cases vis with
          | true => exact ⟨by simp [Value.toBC], fun C' C h' => by simp [Value.toBC] at h'⟩
          | false =>
              simpa [Value.toBC] using
                CurrentViewSpine.write_mutBorrow_views hleaf hnt hold T hs hw' β P
      | fakeMutLoan hv hP hout hw' =>
          subst hv hout
          cases hP
          exact ⟨by simp [Value.toBC], fun C' C h' => by simp [Value.toBC] at h'⟩
      | fieldTuple hv hi hP hout hw' =>
          subst hv hout
          cases hP
          exact ⟨by simp [Value.toBC], fun C' C h' => by simp [Value.toBC] at h'⟩
      | @fieldAdt _ _ _ υ_f υ' T₀ n cons αs? τs υs ηs ζ φ f _ _ hv hi hP hout hw' =>
          subst hv hout
          cases hP
          cases cons with
          | false => simp [CurrentViewSpine] at hs
          | true => exact ⟨by simp [Value.toBC], fun C' C h' => by simp [Value.toBC] at h'⟩
      | _ => simp_all [CurrentViewSpine]

end Spine

/-- **The BC views of a leaf write along a current-view spine change downwards.** -/
theorem Value.RetypeViews.of_spine {D : BC.DeclCtx} {Δ : TyVarCtx} {K Γs : LftCtx}
    {root nt old : Value} {Pi : PathElems} (hsp : CurrentViewSpine Γs root Pi old)
    (hleaf : ∀ Α, BC.Subtype D Δ.toBC K Α nt.toBC old.toBC)
    (hnt : ∀ β P C, nt.toBC ≠ .mutBorrow β P C) (hold : ∀ β P C, old.toBC ≠ .mutBorrow β P C) :
    Value.RetypeViews D Δ K root nt Pi := by
  intro S T r r' β P _ hPi hrS hw
  subst hPi
  obtain ⟨x, hx, hxs⟩ := CurrentViewSpine.split hsp
  obtain rfl := Read.det hx hrS
  exact CurrentViewSpine.write_mutBorrow_views hleaf hnt hold T hxs hw β P

/-- `CurrentViewSpine.toBC_lifetimes_subset` (`CurrentViewConstruction.lean`, which imports the
    refinement), restated for `Refinement.lean`. -/
theorem CurrentViewSpine.leaf_toBC_lifetimes_subset {Γ : BC.LftCtx} {w : Value} :
    ∀ {Pi : PathElems} {v : Value}, CurrentViewSpine Γ v Pi w →
      w.toBC.lifetimes ⊆ v.toBC.lifetimes := by
  intro Pi
  induction Pi with
  | nil =>
      intro v h
      simp only [CurrentViewSpine] at h
      subst h
      exact subset_refl _
  | cons e Pi ih =>
      intro v h x hx
      match v, e, h with
      | .box v, .deref, h =>
          have h' := ih h hx
          simpa only [Value.toBC, BC.Value.lifetimes] using h'
      | .mutBorrow _ _ _ _ _ v, .deref, h =>
          have h' := ih h hx
          simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union]
          tauto
      | .shrLoan vis _ _ v, .loan, h =>
          have h' := ih h hx
          cases vis with
          | false => simpa only [Value.toBC] using h'
          | true =>
              simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union]
              tauto
      | .fakeMutLoan _ v, .loan, h =>
          have h' := ih h.2 hx
          simp only [Value.toBC, BC.Value.lifetimes, Finset.mem_union]
          tauto
      | .tuple vs, .field f, ⟨hf, h⟩ =>
          have h' := ih h hx
          simp only [Value.toBC, BC.Value.lifetimes]
          exact mem_foldl_union_lifetimes.mpr
            (Or.inr ⟨vs[f].toBC, List.mem_map.mpr ⟨vs[f], List.getElem_mem hf, rfl⟩, h'⟩)
      | .adt _ _ true _ _ vs _ _ _, .field f, ⟨hf, h⟩ =>
          have h' := ih h hx
          simp only [Value.toBC, BC.Value.lifetimes]
          exact mem_foldl_union_lifetimes.mpr
            (Or.inr ⟨vs[f].toBC, List.mem_map.mpr ⟨vs[f], List.getElem_mem hf, rfl⟩, h'⟩)

end BorrowCheck.LLBCA

end
