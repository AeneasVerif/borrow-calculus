module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLiveArlAdt
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ArlDeadRegion

/-!
# The clause `Env.ActWrapCrossImg_m80I` at the ADT disjunct of `Env.ArlCongrWrapShape` (round m86I)

`reports/bc3-wI-m86.md`. The congruence WRAP of crossWrap (`Env.exitLiveWalk_arlNonStruct_crossWrap`)
in the ADT disjunct of `Env.ArlCongrWrapShape`: `τ_f` records an ADT type at `P₁` (the image of a
constructor value of `v`), the instantiated field `k` has a `⊥` above the wrapped node, and no
mutable borrow is crossed inside the field. The clause: Subtype-Cons-Adt at the constructor
(`BC.SubtypeTF.structPath_inv` above it), the field's subtyping gives the congruence image inside
the field (`Value.congAt_of_subtypeTF_m86I`), and the images compose through the constructor
(`Value.CongAt_m80I.adt`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **The clause at the congruence WRAP of `Env.ArlCongrWrapShape`, ADT disjunct** (round m86I). -/
theorem Env.ActWrapCrossImg_m80I.fml_of_congrAdt_m86I {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {γ : Option Lifetime} {v : Value} {R : PathElems}
    {τ_f : BC.Ty} {P₁ P₂' : BC.PathElems} {T' : String} {αs : List (Option BC.LftVar)}
    {τs' : List BC.Ty} {k : Nat} {β : Option BC.LftVar}
    (hwfv : v.toBC.WellFormed D Δ) (hR : v.StructAlong R)
    (hP : PathElems.toBCS R = P₁ ++ .field k :: P₂')
    (hτ₁ : BC.Ty.StructAt τ_f P₁ (.adt T' αs τs'))
    (hF : ∀ (T_d : BC.TypeDecl) (αs' : List (Option Lifetime)) (n : Nat) (F : BC.Ty),
      D.HasTypeDecl T' T_d → αs = αs'.map BC.LftVar.ofOpt →
      (T_d.fieldTypes n αs' τs')[k]? = some F →
      ∃ P₃ P₄ A, P₂' = P₃ ++ P₄ ∧ BC.Ty.StructAt F P₃ (.bot A))
    (hnmF : ∀ Q₁ Q₂ (b : Option BC.LftVar) p c, P₂' = Q₁ ++ .deref :: Q₂ →
      BC.Ty.StructAt v.toBC (P₁ ++ .field k :: Q₁) (.mutBorrow b p c) → False)
    (hsub : BC.SubtypeTF D Δ Γ Α v.toBC τ_f)
    (hndr : ¬ BC.SubtypeTF.DeadRightAlong D Δ Γ Α v.toBC τ_f P₁) :
    Env.ActWrapCrossImg_m80I D (.fakeMutLoan γ v) (.mutLoan β τ_f) (.loan :: R) := by
  obtain ⟨R_N, R_r, rfl, hN, hr⟩ := PathElems.toBCS_eq_append_m86I hP
  /- the rest starts with the field step `k` -/
  obtain ⟨R_r', rfl, hr'⟩ : ∃ R_r', R_r = .field k :: R_r' ∧ PathElems.toBCS R_r' = P₂' := by
    cases R_r with
    | nil => simp [PathElems.toBCS] at hr
    | cons e R_r' =>
        cases e with
        | field i =>
            simp only [PathElems.toBCS, List.cons.injEq, BC.PathElem.field.injEq] at hr
            obtain ⟨rfl, hr⟩ := hr
            exact ⟨R_r', rfl, hr⟩
        | var | deref | loan | cycle | bot | ifThenElse =>
            simp [PathElems.toBCS] at hr
  have hsN : v.StructAlong R_N := Value.StructAlong.prefix_m86I hR
  obtain ⟨y, hry⟩ := Value.StructAlong.read_m86I hsN
  have hsy := (Value.StructAlong.split_fw hR hry).2
  have hstN₀ := Read.structAt_toBC hry hsN
  rw [hN] at hstN₀
  /- Subtype-Cons-Adt at the node (`BC.SubtypeTF.structPath_inv` above it) -/
  rcases BC.SubtypeTF.structPath_inv hstN₀ hwfv hsub with ⟨τu, hstu, hsubu, -⟩ |
      ⟨Q₁, e, Q₂, τ₂, hQ, hst₂, hn₂⟩ | hdr
  rotate_left
  · rw [hQ] at hτ₁
    exact absurd (hτ₁.prefix_structHead hst₂) hn₂
  · exact (hndr hdr).elim
  cases hstu.det hτ₁
  /- the node is a constructor value with field `k` (a tuple is not below an ADT type) -/
  obtain ⟨T, n, h', τs₀, vs, ηs, ζ, φ, c, rfl, hc, hsc⟩ :
      ∃ T n h' τs₀ vs ηs ζ φ c, y = .adt T n true h' τs₀ vs ηs ζ φ ∧ vs[k]? = some c ∧
        c.StructAlong R_r' := by
    cases y with
    | adt T n cons h' τs₀ vs ηs ζ φ =>
        cases cons with
        | true =>
            obtain ⟨c, hc, hsc⟩ := hsy
            exact ⟨T, n, h', τs₀, vs, ηs, ζ, φ, c, rfl, hc, hsc⟩
        | false => simp [Value.StructAlong] at hsy
    | tuple ws =>
        exfalso
        simp only [Value.toBC] at hsubu
        cases hsubu with
        | refl he => cases he
        | mutBorrowDeadRight h1 => cases h1
        | _ =>
            subst_vars
            simp only [reduceCtorEq] at *
    | _ => simp [Value.StructAlong] at hsy
  have hstN : BC.Ty.StructAt v.toBC P₁ (.cons T n τs₀ (vs.map Value.toBC)) := by
    simpa only [Value.toBC] using hstN₀
  simp only [Value.toBC] at hsubu
  have hcget : (vs.map Value.toBC)[k]? = some c.toBC := by
    rw [List.getElem?_map, hc]
    rfl
  obtain ⟨T_d, αs', τf, hT, rfl, hτf, hall⟩ : ∃ (T_d : BC.TypeDecl) (αs' : List (Option Lifetime))
      (τf : List BC.Ty), D.HasTypeDecl T' T_d ∧ αs = αs'.map BC.LftVar.ofOpt ∧
      T_d.fieldTypes n αs' τs' = τf ∧ T' = T ∧
      ∃ F, τf[k]? = some F ∧
        BC.SubtypeTF D Δ Γ (BC.Ty.alphaS Γ Α v.toBC P₁) c.toBC F := by
    cases hsubu with
    | @consAdt _ _ _ _ _ T_d _ αs'' _ _ _ τf _ h0 h1 hT _ _ _ _ _ _ hτf hlenυ hall =>
        simp only [BC.Ty.cons.injEq] at h0
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
        simp only [BC.Ty.adt.injEq] at h1
        obtain ⟨rfl, rfl, rfl⟩ := h1
        have hk : k < (vs.map Value.toBC).length := (List.getElem?_eq_some_iff.mp hcget).1
        have e₀ : (vs.map Value.toBC)[k] = c.toBC := (List.getElem?_eq_some_iff.mp hcget).2
        have h₁ := hall k hk
        rw [e₀] at h₁
        exact ⟨T_d, αs'', τf, hT, rfl, hτf, rfl, _, List.getElem?_eq_getElem (hlenυ ▸ hk), h₁⟩
    | refl he => cases he
    | mutBorrowDeadRight h1 => cases h1
    | _ =>
        subst_vars
        simp only [reduceCtorEq] at *
  obtain ⟨hTT, F, hFget, hsubF⟩ := hall
  subst hTT
  obtain ⟨P₃, P₄, A, hP₂', hFst⟩ := hF T_d αs' n F hT rfl (by rw [hτf]; exact hFget)
  subst hP₂'
  obtain ⟨R₃, R₄, rfl, hR₃, hR₄⟩ := PathElems.toBCS_eq_append_m86I hr'
  /- inside the field: no crossing, so no Dead-Right-only crossing -/
  have hndrF : ¬ BC.SubtypeTF.DeadRightAlong D Δ Γ (BC.Ty.alphaS Γ Α v.toBC P₁) c.toBC F
      (PathElems.toBCS R₃) := by
    rintro ⟨Q₁, Q₂, α, β₁, τ_p, τ_c, τ'_p, τ'_c, hQ, hσ₁, -, -⟩
    refine hnmF Q₁ (Q₂ ++ P₄) α τ_p τ_c (by rw [← hR₃, hQ]; simp) ?_
    exact BC.Ty.StructAt.append_arlShapes hstN (.cons hcget hσ₁)
  have hcgF : Value.CongAt_m80I D c F R₃ (.bot A) :=
    Value.congAt_of_subtypeTF_m86I R₃ (Value.StructAlong.prefix_m86I hsc) hsubF (hR₃ ▸ hFst)
      hndrF
  have hcgN : Value.CongAt_m80I D v τ_f R_N (.adt T' (αs'.map BC.LftVar.ofOpt) τs') :=
    Value.congAt_of_subtypeTF_m86I R_N hsN hsub (hN ▸ hτ₁) (hN ▸ hndr)
  have he : T_d.fieldTypesExists n αs' τs' [] = T_d.fieldTypes n αs' τs' :=
    BC.TypeDecl.fieldTypesExists_replicate_none T_d n αs' τs' 0
  have hcg : Value.CongAt_m80I D v τ_f (R_N ++ .field k :: R₃) (.bot A) :=
    hcgN.append_m86I hry (.adt hT hc (by rw [he, hτf]; exact hFget) hcgF)
  refine Env.ActWrapCrossImg_m80I.fml_of_prefix_m86I (R_N := R_N ++ .field k :: R₃) (R_r := R₄)
    (by simp) hcg ?_
  intro c' R₂ ℓ' β₀ β' σ_0 σ u hRr hrd
  subst hRr
  have hs' : v.StructAlong (R_N ++ .field k :: R₃ ++ c') :=
    Value.StructAlong.prefix_m86I (Q := .deref :: R₂) (by simpa using hR)
  have hst := Read.structAt_toBC hrd hs'
  simp only [Value.toBC] at hst
  have hpath : PathElems.toBCS (R_N ++ .field k :: R₃ ++ c') =
      P₁ ++ .field k :: (P₃ ++ PathElems.toBCS c') := by
    rw [PathElems.toBCS_append_m86I, PathElems.toBCS_append_m86I, hN, ← hR₃]
    simp [PathElems.toBCS]
  rw [hpath] at hst
  have hP₂ : P₃ ++ P₄ = (P₃ ++ PathElems.toBCS c') ++ .deref :: PathElems.toBCS R₂ := by
    rw [← hR₄, PathElems.toBCS_append_m86I]
    simp [PathElems.toBCS]
  exact hnmF _ _ _ _ _ hP₂ hst

end BorrowCheck.LLBCA

end
