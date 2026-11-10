module

public import BorrowCheck.BC.Proofs.BotRegion
public import BorrowCheck.LLBCA.Proofs.WellFormed

@[expose] public section

/-!
# The pin premise of a dead mutable borrow at a `⊥` region (LLBCα form)

`reports/bc3-hcs-design-v17.md` §3.1 step 3 (D1) and §3.0 (regions); BC core:
`BC.Subtype.pinPremise_of_botRegion`. A value `υ` typed at `τ` (`HasType`), whose type has a `⊥` at
a structural path `Q` (box contents, tuple components, constructor fields, mutable-borrow
currents), and a dead mutable borrow read in `υ` at a structural path `Q ++ R`: the borrow's
content is typed at its promise, which is the premise of Reorg-PinDeadMutableBorrow.
Paths crossing a loan are not structural (the restriction of `replace_botAt`, R2.3).
-/

namespace BorrowCheck.LLBCA

/-- `P` is a structural path of `v`: it only goes through tuple components, box contents,
    mutable-borrow currents and fields of constructed ADT values. -/
def Value.StructAlong : Value → PathElems → Prop
  | _, [] => True
  | .tuple vs, .field i :: P => ∃ v, vs[i]? = some v ∧ v.StructAlong P
  | .box v, .deref :: P => v.StructAlong P
  | .mutBorrow _ _ _ _ _ v, .deref :: P => v.StructAlong P
  | .adt _ _ true _ _ vs _ _ _, .field i :: P => ∃ v, vs[i]? = some v ∧ v.StructAlong P
  | _, _ :: _ => False

/-- The BC value path of a structural path (`deref` and `field` are kept). -/
def PathElems.toBCS : PathElems → BC.PathElems
  | [] => []
  | .field i :: P => .field i :: PathElems.toBCS P
  | _ :: P => .deref :: PathElems.toBCS P

/-- A read along a structural path is a structural read of the BC view. -/
theorem Read.structAt_toBC {v r : Value} {P : PathElems} (hr : Read v P r)
    (hs : v.StructAlong P) : BC.Value.StructAt v.toBC (PathElems.toBCS P) r.toBC := by
  induction P generalizing v with
  | nil =>
      cases Read.det hr (.base rfl rfl)
      exact .nil
  | cons e P ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      cases v with
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨c', hc', hs'⟩ := hs
              simp only [Value.childAt] at hc
              rw [hc] at hc'
              cases hc'
              simp only [Value.toBC, PathElems.toBCS]
              exact .tuple (by rw [List.getElem?_map, hc]; rfl) (ih hcr hs')
          | _ => exact (show False from hs).elim
      | box d =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              simp only [Value.toBC, PathElems.toBCS]
              exact .box (ih hcr hs)
          | _ => exact (show False from hs).elim
      | mutBorrow ℓ α₀ α τ_p_0 τ_p d =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              simp only [Value.toBC, PathElems.toBCS]
              exact .mutBorrow (ih hcr hs)
          | _ => exact (show False from hs).elim
      | adt T n cons αs τs vs ηs ζ φ =>
          cases cons with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨c', hc', hs'⟩ := hs
                  simp only [Value.childAt] at hc
                  rw [hc] at hc'
                  cases hc'
                  simp only [Value.toBC, PathElems.toBCS]
                  exact .cons (by rw [List.getElem?_map, hc]; rfl) (ih hcr hs')
              | _ => exact (show False from hs).elim
          | false => cases e <;> exact (show False from hs).elim
      | _ => cases e <;> exact (show False from hs).elim

/-- Structural paths compose. -/
theorem Value.StructAlong.append {v u : Value} {Q R : PathElems} (hr : Read v Q u)
    (hQ : v.StructAlong Q) (hR : u.StructAlong R) : v.StructAlong (Q ++ R) := by
  induction Q generalizing v with
  | nil =>
      cases Read.det hr (.base rfl rfl)
      exact hR
  | cons e Q ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      cases v with
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨c', hc', hs'⟩ := hQ
              simp only [Value.childAt] at hc
              rw [hc] at hc'
              cases hc'
              exact ⟨c, hc, ih hcr hs'⟩
          | _ => exact (show False from hQ).elim
      | box d =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact ih hcr hQ
          | _ => exact (show False from hQ).elim
      | mutBorrow ℓ α₀ α τ_p_0 τ_p d =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact ih hcr hQ
          | _ => exact (show False from hQ).elim
      | adt T n cons αs τs vs ηs ζ φ =>
          cases cons with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨c', hc', hs'⟩ := hQ
                  simp only [Value.childAt] at hc
                  rw [hc] at hc'
                  cases hc'
                  exact ⟨c, hc, ih hcr hs'⟩
              | _ => exact (show False from hQ).elim
          | false => cases e <;> exact (show False from hQ).elim
      | _ => cases e <;> exact (show False from hQ).elim

/-- `P` follows the recursion of `Forgettable` in `v` (deep D1, `reports/bc3-assess-g18.md` §4.1):
    a structural path that may also enter the contents of fake mutable loans and shared loans. -/
def Value.ForgetRecAlong : Value → PathElems → Prop
  | _, [] => True
  | .tuple vs, .field i :: P => ∃ v, vs[i]? = some v ∧ v.ForgetRecAlong P
  | .box v, .deref :: P => v.ForgetRecAlong P
  | .mutBorrow _ _ _ _ _ v, .deref :: P => v.ForgetRecAlong P
  | .adt _ _ true _ _ vs _ _ _, .field i :: P => ∃ v, vs[i]? = some v ∧ v.ForgetRecAlong P
  | .fakeMutLoan _ v, .loan :: P => v.ForgetRecAlong P
  | .shrLoan _ _ _ v, .loan :: P => v.ForgetRecAlong P
  | _, _ :: _ => False

/-- A read along a `ForgetRecAlong` path follows `ForgetAt` in the BC view (a hidden shared loan is
    transparent). -/
theorem Read.forgetAt_toBC {v r : Value} {P : PathElems} (hr : Read v P r)
    (hs : v.ForgetRecAlong P) : BC.Value.ForgetAt v.toBC r.toBC := by
  induction P generalizing v with
  | nil =>
      cases Read.det hr (.base rfl rfl)
      exact .nil
  | cons e P ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      cases v with
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨c', hc', hs'⟩ := hs
              simp only [Value.childAt] at hc
              rw [hc] at hc'
              cases hc'
              simp only [Value.toBC]
              exact .tuple (List.mem_map_of_mem (List.mem_of_getElem? hc)) (ih hcr hs')
          | _ => exact (show False from hs).elim
      | box d =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              simp only [Value.toBC]
              exact .box (ih hcr hs)
          | _ => exact (show False from hs).elim
      | mutBorrow ℓ α₀ α τ_p_0 τ_p d =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              simp only [Value.toBC]
              exact .mutBorrow (ih hcr hs)
          | _ => exact (show False from hs).elim
      | fakeMutLoan α d =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              simp only [Value.toBC]
              exact .mutLoan (ih hcr hs)
          | _ => exact (show False from hs).elim
      | shrLoan vis ℓ α d =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              cases vis with
              | true =>
                  simp only [Value.toBC]
                  exact .shrLoan (ih hcr hs)
              | false =>
                  simp only [Value.toBC]
                  exact ih hcr hs
          | _ => exact (show False from hs).elim
      | adt T n cons αs τs vs ηs ζ φ =>
          cases cons with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨c', hc', hs'⟩ := hs
                  simp only [Value.childAt] at hc
                  rw [hc] at hc'
                  cases hc'
                  simp only [Value.toBC]
                  exact .cons (List.mem_map_of_mem (List.mem_of_getElem? hc)) (ih hcr hs')
              | _ => exact (show False from hs).elim
          | false =>
              cases e with
              | _ => exact (show False from hs).elim
      | _ =>
          cases e with
          | _ => exact (show False from hs).elim

/-- **The pin premise at a `⊥` region** (D1, LLBCα form): a dead mutable borrow read at the
    path `Q ++ R` of a value typed at `τ`, whose type has a `⊥` at the structural path `Q`, and
    with `R` following the recursion of `Forgettable` (`Value.ForgetRecAlong`), has its content
    typed at its promise. -/
theorem HasType.pinPremise_of_botRegion {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {υ u : Value} {τ A : BC.Value} {Q R : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Value} {v_c : Value}
    (h : HasType D Δ Γ Α υ τ) (hwf : υ.toBC.WellFormed D Δ.toBC)
    (hQ : Read υ Q u) (hsQ : υ.StructAlong Q)
    (hτQ : BC.Value.StructAt τ (PathElems.toBCS Q) (.bot A))
    (hR : Read u R (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c)) (hsR : u.ForgetRecAlong R) :
    BC.Subtype D Δ.toBC Γ ∅ v_c.toBC τ_p := by
  have hR' := hR.forgetAt_toBC hsR
  simp only [Value.toBC] at hR'
  have h' := BC.Subtype.pinPremise_of_botRegion_deep hD h hwf (hQ.structAt_toBC hsQ) hτQ hR'
  simpa [BC.LftCtx.kill, BC.LftVar.toFree?] using h'

end BorrowCheck.LLBCA

end
