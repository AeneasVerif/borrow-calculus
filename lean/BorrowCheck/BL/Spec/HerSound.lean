module

public import BorrowCheck.BL.Spec.HerBudgetReduce
public import BorrowCheck.BL.Spec.SettleOnAbsent
public import BorrowCheck.BC.Reorganization

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! The soundness of BC's type layer at the owner's order `LeHf` (`frozen-mode-on-paper.md` §3.1), as corollaries of
    the budgeted development at `LeHf` (route R2). -/

namespace BorrowCheck.BL.Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC Share
open Worlds (dead)

variable [Adts]

section Meanings
variable {W A : Type} [Worlds W A]

/-- `Forgets` with `DroppableH`. -/
def ForgetsHf (Δ : TyVarCtx) (T : TyArgs A) (w : W) : Prop :=
  (∀ a, TyVarForget Δ a → (T.ty a).DroppableH w) ∧ Δ.names.Finite ∧ ReadsOn T

variable (W A)

def ForgSemHf (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) (inside : Bool) (τ : Ty) : Prop :=
  ∀ (ι : Interp A) (w : W), ForgetsHf Δ ι.args w → CodesOk ι w → Models ι.lft Γ w →
    (shareIn ι τ).FundedH w ∧ (inside = false → ∀ v, w ≤ v → (∀ γ ∈ Α, dead v (ι.lft γ)) → (shareIn ι τ).DroppableH v)

def SubOrdHf (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) (m : SubtypeMode) (τ τ' : Ty) : Prop :=
  ∀ (ι : Interp A) (w : W), ForgetsHf Δ ι.args w → CodesOk ι w → Models ι.lft Γ w →
    w ⊩ shareIn ι τ ≤ʳ shareIn ι τ' ∧ (m ≠ .shared →
      LeF LeHf w (shareIn ι τ) (shareIn ι τ') ∧ PayCl LeHf w (shareIn ι τ) (shareIn ι τ') ∧
      ∀ v, w ≤ v → (∀ γ ∈ Α, dead v (ι.lft γ)) → v ⊩ shareIn ι τ ≤ₕ shareIn ι τ')

end Meanings

section Sound
variable {W A : Type} [Worlds W A] [Kill W A] {D : DeclCtx} {Δ : TyVarCtx}

theorem subtype_soundHf [AdtsDecls D] (hD : D.WellFormed) {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {τ τ' : Ty}
    (h : SubtypeM D Δ Γ Α m τ τ') (hw : τ.WellFormed D Δ) : SubOrdHf W A Δ Γ Α m τ τ' := by
  intro ι w hf _ hm
  have hfin := hf.2.1
  have hc : ∀ a, TyVarForget Δ a → ForgCertH D w (ι.args.ty a) := fun a ha => .actual (hf.1 a ha)
  refine ⟨subtype_subR (W := W) (A := A) hD hfin h hw ι w hf.2.2 hm, fun h0 => ?_⟩
  have S := fun k => subGH_all (W := W) hD k hfin h h0 hw ι w (argsH_of_certH hD hc hfin hf.2.2) hm
  refine ⟨subPairF_leF hD ⟨Δ, Γ, Α, m, τ, τ', ι, w, h, h0, hw, hfin, hf.2.2, hc, hm, le_rfl, rfl, rfl⟩,
    PayCl.of_paysN fun v hv k => ((S k).2.1 k le_rfl v hv).mono_rel fun x y g => (candOfH_le hD).1 v x y g,
    fun v hv hΑ => derivPairH_le hD (.inl ⟨Δ, Γ, Α, m, τ, τ', ι, w, h, h0, hw, hfin, hf.2.2, hc, hm, hv, hΑ, rfl, rfl⟩)⟩

theorem forgettable_soundHf [AdtsDecls D] (hD : D.WellFormed) {Γ : LftCtx} {Α : LftSet} {inside : Bool} {τ : Ty}
    (h : Forgettable D Δ Γ Α inside τ) (hw : τ.WellFormed D Δ) : ForgSemHf W A Δ Γ Α inside τ := by
  intro ι w hf _ hm
  have hfin := hf.2.1
  have hc : ∀ a, TyVarForget Δ a → ForgCertH D w (ι.args.ty a) := fun a ha => .actual (hf.1 a ha)
  have F := fun n => forgGH_all (W := W) hD n Δ hfin Γ Α inside τ h hw ι w (argsH_of_certH hD hc hfin hf.2.2) hm
  have fund : (shareIn ι τ).FundedH w := fun v hv π k C P hm' => by
    obtain ⟨n, hn⟩ := Share.DueP.exists_duePN hm'
    exact (candOfH_le hD).1 v C P ((F n).1 v hv _ (Share.DuePN.toDueN hn))
  exact ⟨fund, fun hi v hv hΑ => Share.droppableH_iff.2 fun u hu =>
    ⟨(F 0).2 hi u (hv.trans hu) fun γ hγ => Worlds.dead_mono hu (hΑ γ hγ), fund u (hv.trans hu)⟩⟩

/-- **Existential constructor folding** (`BC.Fold`): folding a constructor with existential witnesses `γs`
    into an ADT yields `shareIn ι v₀ ≤ₕ shareIn ι v₁` when `γs = []`, and
    `.ex (γs.map (ι.lft ∘ some)) (shareIn ι v₀) ≤ₕ shareIn ι v₁` when `γs ≠ []`. -/
theorem fold_cons [AdtsDecls D] (hD : D.WellFormed) {Γ : LftCtx} {γs : List Lifetime} {v₀ v₁ : Ty}
    (hf : Fold D Δ Γ γs v₀ v₁) (hw₀ : v₀.WellFormed D Δ) (hw₁ : v₁.WellFormed D Δ)
    (ι : Interp A) (w : W) (ha : ForgetsHf Δ ι.args w) (hco : CodesOk ι w) (hm : Models ι.lft Γ w) :
    if γs = [] then w ⊩ shareIn ι v₀ ≤ₕ shareIn ι v₁
    else w ⊩ .ex (γs.map (ι.lft ∘ some)) (shareIn ι v₀) ≤ₕ shareIn ι v₁ := by
  cases hf with
  | @cons T T_d n αs' τs τs' υs τf e₀ e₁ hd hn hα hlenτ hcomp hlenγ _ htf hlenυ hsub =>
    subst e₀ e₁ htf
    have hτd' : τs'.length = T_d.typeVars.length := by
      obtain ⟨⟨T_d', hd', -, hlen⟩, -⟩ := Ty.WellFormed.adt_iff.1 hw₁
      obtain rfl := hd.unique hd'
      exact hlen.symm
    have hs' := shapes_ofI (ι := ι) (P := fun _ => True) hlenτ hcomp
    have hwfυ : ∀ k (hk : k < υs.length), υs[k].WellFormed D Δ := fun k hk =>
      (Ty.WellFormed.cons_iff.1 hw₀).2.2 _ (List.getElem_mem hk)
    have hleFields : List.Forall₂ (LeHf w) (υs.map (shareIn ι))
        ((T_d.fieldTypesExists n αs' τs' (γs.map some)).map (shareIn ι)) := by
      refine forall₂_of_getElem (by simpa using hlenυ) fun k h₁ h₂ => ?_
      have hk : k < υs.length := by simpa using h₁
      simp only [List.getElem_map]
      exact ((subtype_soundHf hD (hsub k hk) (hwfυ k hk) ι w ha hco hm).2 (by decide)).2.2 w le_rfl (by simp)
    have hlenγ' : (γs.map some).length = (T_d.ctorExists n).length := by simpa using hlenγ
    obtain ⟨alt, hlenAlt, halt, htag, hinst⟩ :=
      unfoldEx_shareIn_adt_instList (ι := ι) hD hd hn hα hτd' hlenγ'
    have hmap : (γs.map some).map ι.lft = γs.map (ι.lft ∘ some) := by
      simp [List.map_map]
    split_ifs with hnil
    · subst hnil
      have h0 : alt.exCount = 0 := by simpa using hlenAlt.symm
      rw [shareIn_cons, shareIn_adt', hs']
      refine con_leHf_nom0 halt htag h0 ?_
      rw [← NomAlt.inst_zero (γs := fun i => (h0 ▸ i).elim0) h0]
      have hlist : alt.instList ((([] : List Lifetime).map some).map ι.lft) hlenAlt =
          alt.inst (fun i => (h0 ▸ i).elim0) := by
        simp only [NomAlt.instList]
        congr 1; funext i; exact (h0 ▸ i).elim0
      rw [← hlist, hinst]
      exact hleFields
    · have hpos : 0 < alt.exCount := by
        have : 0 < γs.length := List.length_pos_of_ne_nil hnil
        simp only [List.length_map] at hlenAlt; omega
      have hlenAlt' : (γs.map (ι.lft ∘ some)).length = alt.exCount := hmap ▸ hlenAlt
      rw [shareIn_cons, shareIn_adt', hs']
      refine ex_con_leHf_nom halt htag hlenAlt' hpos ?_
      have heqInst : alt.instList (γs.map (ι.lft ∘ some)) hlenAlt' =
          alt.instList ((γs.map some).map ι.lft) hlenAlt := by
        simp only [NomAlt.instList]
        congr 1; funext i; simp [List.getElem_map]
      rw [heqInst, hinst]
      exact hleFields

/-- Replacing a sub-type along a `NoBorrowLoanPath` preserves the type's shape when the replacement has the same shape. -/
theorem shape_eq_of_noBorrowLoanPath_write {τ τ' υ υ' : Ty} {Pi : PathElems}
    (hp : NoBorrowLoanPath τ Pi) (hr : Ty.Read τ Pi υ) (hw : Ty.Write τ Pi υ' τ')
    (hsh : υ.shape = υ'.shape) : τ.shape = τ'.shape := by
  revert τ' υ υ' hr hw hsh
  induction hp with
  | empty e =>
    intro τ' υ υ' hr hw hsh
    subst e
    cases hr using Ty.Read.casesOn with
    | empty =>
      cases hw using Ty.Write.casesOn with
      | empty => exact hsh
      | _ => simp only [reduceCtorEq] at *
    | _ => simp only [reduceCtorEq] at *
  | box e₁ e₂ _ ih =>
    intro τ' υ υ' hr hw hsh
    subst e₁ e₂
    cases hr using Ty.Read.casesOn with
    | derefBox h1 h2 hr' =>
      cases h1; cases h2
      cases hw using Ty.Write.casesOn with
      | derefBox h1 h2 h3 hw' =>
        cases h1; cases h2; subst h3
        simp only [Ty.shape, ih hr' hw' hsh]
      | _ => simp only [reduceCtorEq] at *
    | _ => simp only [reduceCtorEq] at *
  | fieldTuple e₁ hget e₂ _ ih =>
    intro τ' υ υ' hr hw hsh
    subst e₁ e₂
    cases hr using Ty.Read.casesOn with
    | fieldTuple h1 h2 hf hr' =>
      injection h1 with h1; subst h1
      injection h2 with h2 h2'; injection h2 with h2; subst h2 h2'
      rw [List.getElem?_eq_getElem hf, Option.some.injEq] at hget; subst hget
      cases hw using Ty.Write.casesOn with
      | fieldTuple h1 h2 h3 _ hw' =>
        injection h1 with h1; subst h1
        injection h2 with h2 h2'; injection h2 with h2; subst h2 h2' h3
        simp only [Ty.shape, Shape.tuple.injEq]
        refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
        simp only [List.getElem_map, List.getElem_set]
        split_ifs with hfj
        · subst hfj; exact ih hr' hw' hsh
        · rfl
      | _ => simp only [reduceCtorEq] at *
    | _ => simp only [reduceCtorEq] at *
  | fieldCons e₁ hget e₂ _ ih =>
    intro τ' υ υ' hr hw hsh
    subst e₁ e₂
    cases hw using Ty.Write.casesOn with
    | fieldCons h1 h2 h3 _ _ =>
      injection h1 with h1 h2' h3' h4; subst h1 h2' h3' h4 h3
      simp only [Ty.shape]
    | _ => simp only [reduceCtorEq] at *

/-- Bridge from BC's `NoBorrowLoanPath` + `Ty.Read` + `Ty.Write` to `Share.ReplaceAt` on `shareIn ι`:
    an existential fold at path `Pi` corresponds to wrapping the exact sub-share at `SharePath` `p`! -/
theorem replaceAt_of_noBorrowLoanPath (ι : Interp A) {τ τ' υ υ' : Ty} {Pi : PathElems}
    (hp : NoBorrowLoanPath τ Pi) (hr : Ty.Read τ Pi υ) (hw : Ty.Write τ Pi υ' τ')
    (hsh : υ.shape = υ'.shape) :
    ∃ p : SharePath, Share.ReplaceAt (shareIn ι υ) (shareIn ι υ') p (shareIn ι τ) (shareIn ι τ') := by
  revert τ' υ υ' hr hw hsh
  induction hp with
  | empty e =>
    intro τ' υ υ' hr hw hsh
    subst e
    cases hr using Ty.Read.casesOn with
    | empty =>
      cases hw using Ty.Write.casesOn with
      | empty => exact ⟨.empty, .empty⟩
      | _ => simp only [reduceCtorEq] at *
    | _ => simp only [reduceCtorEq] at *
  | box e₁ e₂ hp' ih =>
    intro τ' υ υ' hr hw hsh
    subst e₁ e₂
    cases hr using Ty.Read.casesOn with
    | derefBox h1 h2 hr' =>
      cases h1; cases h2
      cases hw using Ty.Write.casesOn with
      | derefBox h1 h2 h3 hw' =>
        cases h1; cases h2; subst h3
        obtain ⟨p, hrep⟩ := ih hr' hw' hsh
        have hsh' := shape_eq_of_noBorrowLoanPath_write hp' hr' hw' hsh
        refine ⟨.ptr p, ?_⟩
        simp only [shareIn_box, shapeOf_eq hsh']
        exact .ptr hrep
      | _ => simp only [reduceCtorEq] at *
    | _ => simp only [reduceCtorEq] at *
  | @fieldTuple _ _ _ i _ _ e₁ hget e₂ _ ih =>
    intro τ' υ υ' hr hw hsh
    subst e₁ e₂
    cases hr using Ty.Read.casesOn with
    | fieldTuple h1 h2 hf hr' =>
      injection h1 with h1; subst h1
      injection h2 with h2 h2'; injection h2 with h2; subst h2 h2'
      rw [List.getElem?_eq_getElem hf, Option.some.injEq] at hget; subst hget
      cases hw using Ty.Write.casesOn with
      | fieldTuple h1 h2 h3 _ hw' =>
        injection h1 with h1; subst h1
        injection h2 with h2 h2'; injection h2 with h2; subst h2 h2' h3
        obtain ⟨p, hrep⟩ := ih hr' hw' hsh
        refine ⟨.tup i p, ?_⟩
        simp only [shareIn_tuple]
        refine .tup (by simp) (by simpa using hf)
          (by rw [List.getElem?_map, List.getElem?_eq_getElem hf]; rfl)
          (by rw [List.getElem?_map, List.getElem?_set_self (by omega)]; rfl)
          (fun j hj => by rw [List.getElem?_map, List.getElem?_map, List.getElem?_set_ne hj.symm])
          hrep
      | _ => simp only [reduceCtorEq] at *
    | _ => simp only [reduceCtorEq] at *
  | @fieldCons _ _ _ _ _ _ f _ _ e₁ hget e₂ _ ih =>
    intro τ' υ υ' hr hw hsh
    subst e₁ e₂
    cases hr using Ty.Read.casesOn with
    | fieldCons h1 h2 hf hr' =>
      injection h1 with h1 h2' h3' h4; subst h1 h2' h3' h4
      injection h2 with h2 h2''; injection h2 with h2; subst h2 h2''
      rw [List.getElem?_eq_getElem hf, Option.some.injEq] at hget; subst hget
      cases hw using Ty.Write.casesOn with
      | fieldCons h1 h2 h3 _ hw' =>
        injection h1 with h1 h2' h3' h4; subst h1 h2' h3' h4
        injection h2 with h2 h2''; injection h2 with h2; subst h2 h2'' h3
        obtain ⟨p, hrep⟩ := ih hr' hw' hsh
        refine ⟨.con f p, ?_⟩
        simp only [shareIn_cons, Share.con]
        refine .con (by simp) (by simpa using hf)
          (by rw [List.getElem?_map, List.getElem?_eq_getElem hf]; rfl)
          (by rw [List.getElem?_map, List.getElem?_set_self (by omega)]; rfl)
          (fun j hj => by rw [List.getElem?_map, List.getElem?_map, List.getElem?_set_ne hj.symm])
          hrep
      | _ => simp only [reduceCtorEq] at *
    | _ => simp only [reduceCtorEq] at *

end Sound

end BorrowCheck.BL.Sound
