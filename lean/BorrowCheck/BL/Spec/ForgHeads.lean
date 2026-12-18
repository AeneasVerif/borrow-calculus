module

public import BorrowCheck.BL.Spec.ForgNoLoan

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! The heads of the instances of declared types: an instance is complete (`Cp.complete`), because its fields reach
    outside an indirection no live loan (`nl_forget`) and its forget-marked arguments are droppable. A reserved loan
    whose borrow part is alive is no gap: its continuation, the loan of the final content at a dead atom over a
    complete share, is not silent. -/

namespace BorrowCheck.BL.Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC Share
open Worlds (dead)

variable [Adts]

variable (D : DeclCtx) in
/-- The `j`-th variable of `U_d` is reached by a field outside an indirection. -/
def OwnedO (U_d : TypeDecl) (j : Nat) : Prop :=
  ∃ hj : j < U_d.typeVars.length, ∃ n k, ∃ υ ∈ (U_d.ctor n).types, RchO D k υ (.var U_d.typeVars[j].name)

section Cp
variable {W A : Type} [Worlds W A] {D : DeclCtx}

variable (D) in
/-- Shares that are complete at `v`: closed under the constructors, a pointer asks nothing of its target, a life at a
    dead atom, a live borrow over a continuation that is not silent, a declared type at a dead empty lifetime whose
    arguments reached outside an indirection are of the kind. -/
inductive Cp (v : W) : Sh A → Prop
  | base {σ : Sh A} : σ.complete (dead v) → Cp v σ
  | tuple {σs : List (Sh A)} : (∀ σ ∈ σs, Cp v σ) → Cp v (.tuple σs)
  | variant {b : Shape} {alts : List (Nat × List (Sh A))} : (∀ a ∈ alts, ∀ σ ∈ a.2, Cp v σ) → Cp v (.variant b alts)
  | ptr {b : Shape} {σ : Sh A} : Cp v (.ptr b σ)
  | life {π : Access A BCLeaf Shape} {a : A} {σ : Sh A} : dead v a → Cp v σ → Cp v (.life π a σ)
  | editAlive {C P : Sh A} {a : A} {σ : Sh A} : dead v a = false → σ.silent (dead v) = false →
      Cp v (.life (.edit C P) a σ)
  | nom {kc} {U : String} {U_d : TypeDecl} {ss : List Shape} {a₀ : A} {as : List A} {σs : List (Sh A)} :
      D.HasTypeDecl U U_d → U_d.typeVars.length ≤ σs.length → dead v a₀ →
      (∀ j (hj : j < σs.length), OwnedO D U_d j → Cp v σs[j]) → Cp v (.nom (.adt U ss) kc (a₀ :: as) σs)

theorem Cp.silent {v : W} {σ : Sh A} (h : Cp D v σ) : σ.silent (dead v) = false := by
  induction h with
  | base hc => exact Share.silent_eq_false_of_complete hc
  | tuple => rfl
  | variant => rfl
  | ptr => rfl
  | @life π a σ hd _ ih => cases π <;> simp [Share.silent, hd, ih]
  | editAlive hd _ => simp [Share.silent, hd]
  | nom => rfl

/-- A loan of a field reached outside an indirection is at no free lifetime. -/
theorem toFree_none_of_dead {T_d : TypeDecl} {hc : T_d.Consistent} {n : Nat} {α : Option LftVar}
    (h0 : LftDead (T_d.ctorLftCtx n hc) (LftVar.toFree? α))
    (hL : LftVar.freeLifetimes α ⊆ T_d.boundLifetimes ∪ (T_d.ctorExists n).toFinset) :
    LftVar.toFree? α = Option.none := by
  rcases α with _ | (a | b)
  · rfl
  · cases h0 with
    | dead e hn =>
      simp only [LftVar.toFree?, Option.some.injEq] at e; subst e
      exact absurd (hL (by simp [LftVar.freeLifetimes, LftVar.toFree?])) hn
    | emptyDead e => simp [LftVar.toFree?] at e
  · rfl

/-- A field read at its declaration: complete where its loans are at no free lifetime, its empty lifetime is dead
    and the arguments it reaches outside an indirection are complete. -/
theorem cp_shareR {v : W} {lft : Option Lifetime → A} {shp : String → Shape} {ty : String → Sh A}
    {sym : SymbolicId → Literal.Ty → Literal.Val} {p : Variance} {T_d : TypeDecl} {hc : T_d.Consistent} {n : Nat} {υ : Ty}
    (h : WfVariance D p T_d υ) (hN : ∀ k y, RchO D k υ y → LoanOK (T_d.ctorLftCtx n hc) ∅ y)
    (hL : υ.lifetimes ⊆ T_d.boundLifetimes ∪ (T_d.ctorExists n).toFinset) (hz : dead v (lft Option.none))
    (ht : ∀ k b, RchO D k υ (.var b) → Cp D v (ty b)) :
    Cp D v (shareR lft shp ck ca ty sym υ) := by
  induction h with
  | lit hv => subst hv; exact .base fun g => by simp only [shareR] at g; cases g
  | var _ hv => subst hv; exact ht 0 _ .refl
  | tuple hv _ ih =>
    subst hv
    simp only [shareR, shareRs_eq]
    refine .tuple fun σ hσ => ?_
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hσ
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
    exact ih i hi (fun k y r => hN k y (.tuple hτ r))
      (fun x hx => hL (by simp only [Ty.lifetimes]; exact mem_foldl_lifetimes hτ hx))
      (fun k b r => ht k b (.tuple hτ r))
  | mutBorrow hv => subst hv; exact .ptr
  | shrBorrow hv => subst hv; exact .ptr
  | resBorrow hv => subst hv; exact .ptr
  | mutLoan hv _ _ ih =>
    subst hv
    have h0 := hN 0 _ .refl
    simp only [LoanOK] at h0
    simp only [shareR]
    rw [toFree_none_of_dead h0 (fun x hx => hL (by simp only [Ty.lifetimes]; exact Finset.mem_union_left _ hx))]
    exact .life hz (ih (fun k y r => hN k y (.mutLoan r))
      (fun x hx => hL (by simp only [Ty.lifetimes]; exact Finset.mem_union_right _ hx))
      (fun k b r => ht k b (.mutLoan r)))
  | shrLoan hv _ _ ih =>
    subst hv
    have h0 := hN 0 _ .refl
    simp only [LoanOK, Cov] at h0
    simp only [shareR]
    rw [toFree_none_of_dead (h0.resolve_right (by simp))
      (fun x hx => hL (by simp only [Ty.lifetimes]; exact Finset.mem_union_left _ hx))]
    exact .life hz (ih (fun k y r => hN k y (.shrLoan r))
      (fun x hx => hL (by simp only [Ty.lifetimes]; exact Finset.mem_union_right _ hx))
      (fun k b r => ht k b (.shrLoan r)))
  | resLoan hv _ _ _ _ _ _ _ ihf =>
    subst hv
    have h0 := hN 0 _ .refl
    simp only [LoanOK] at h0
    simp only [shareR]
    split
    · rw [toFree_none_of_dead h0 (fun x hx => hL (by simp only [Ty.lifetimes, Finset.mem_union]; tauto))]
      have hF := ihf (fun k y r => hN k y (.resLoanF r))
        (fun x hx => hL (by simp only [Ty.lifetimes, Finset.mem_union]; tauto))
        (fun k b r => ht k b (.resLoanF r))
      have hcont : Cp D v (.life .none (lft Option.none) _) := .life hz hF
      cases hd : dead v (lft (LftVar.toFree? _))
      · exact .editAlive hd hcont.silent
      · exact .life hd hcont
    · exact .base (Share.not_gap_absurdOf _ _)
  | box hv => subst hv; exact .ptr
  | @adt p T_d v' Υ U_d αs τs hv hd hlenα hlenτ _ _ ih =>
    subst hv
    simp only [shareR, shareRs_eq]
    refine .nom hd (by simp [hlenτ]) hz fun j hj ho => ?_
    have hj' : j < τs.length := by simpa using hj
    obtain ⟨hjU, n, k₁, υ', hυ', r₁⟩ := ho
    simp only [List.getElem_map]
    exact ih j hj' (fun k y r => hN _ y (.adt hd hυ' hjU r₁ hj' r))
      (fun x hx => hL (by
        simp only [Ty.lifetimes]
        exact Finset.mem_union_right _ (mem_foldl_lifetimes (List.getElem_mem hj') hx)))
      (fun k b r => ht _ b (.adt hd hυ' hjU r₁ hj' r))
  | cons hv _ ih =>
    subst hv
    simp only [shareR, shareRs_eq, Share.con]
    refine .variant fun a ha σ hσ => ?_
    rw [List.mem_singleton] at ha
    subst ha
    obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hσ
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
    exact ih i hi (fun k y r => hN _ y (.cons hτ r))
      (fun x hx => hL (by simp only [Ty.lifetimes]; exact mem_foldl_lifetimes hτ hx))
      (fun k b r => ht _ b (.cons hτ r))
  | fnPtr hv => subst hv; exact .base fun g => by simp only [shareR] at g; cases g
  | bot hv => subst hv; exact .base fun g => by simp only [shareR] at g; cases g

/-- The fields of a nominal node of the kind are of the kind (for any existential witnesses `γs`). -/
theorem cp_fields [AdtsDecls D] (hD : D.WellFormed) {v : W} {U : String} {U_d : TypeDecl} {ss : List Shape} {sks : List Ty}
    {a₀ : A} {as : List A} {σs : List (Sh A)} (hU : D.HasTypeDecl U U_d) (hl : U_d.typeVars.length ≤ σs.length)
    (h₀ : dead v a₀) (hargs : ∀ j (hj : j < σs.length), OwnedO D U_d j → Cp D v σs[j])
    {alt : NomAlt A BCLeaf Shape} (ha : alt ∈ declAltsEx U_d ss sks a₀ as σs) {γs : Fin alt.exCount → A}
    {σ : Sh A} (hσ : σ ∈ alt.inst γs) : Cp D v σ := by
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 ha
  have hn' : n < U_d.constructors.length := by simpa [declAltsEx] using hn
  have hc : U_d.constructors[n] = U_d.ctor n := by simp [TypeDecl.ctor, List.getElem?_eq_getElem hn']
  have heq := declAltsEx_getElem U_d ss sks a₀ as σs hn'
  have hmem : ∀ (alt' : NomAlt A BCLeaf Shape) (e : alt' = (declAltsEx U_d ss sks a₀ as σs)[n]'hn)
      (γs : Fin alt'.exCount → A), σ ∈ alt'.inst γs → Cp D v σ := by
    intro alt' e γs hmem'
    rw [heq] at e; subst e
    rw [declAltsEx_inst U_d ss sks a₀ as σs hn' γs] at hmem'
    obtain ⟨υ, hυ, rfl⟩ := List.mem_map.1 hmem'
    have hυ' : υ ∈ (U_d.ctor n).types := hc ▸ hυ
    obtain ⟨hcons, hF⟩ := forg_field hD hU hυ'
    have hC : U_d.ctor n ∈ U_d.constructors := by rw [← hc]; exact List.getElem_mem hn'
    refine cp_shareR (hc := hcons) (n := n) (hD.ctor_wfVariance hU n hυ')
      (fun k y r => nl_forget hD k hF rfl k le_rfl ∅ subset_rfl k y r le_rfl)
      (hcons.1 _ hC _ hυ').1 h₀ fun k b r => ?_
    simp only [declTy]
    split
    · rename_i j hj
      have hjl := tyIdx_lt hj
      obtain ⟨hlt, hjn', -⟩ := List.findIdx?_eq_some_iff_getElem.1 hj
      have hjn : U_d.typeVars[j].name = b := by simpa using hjn'
      by_cases hjσ : j < σs.length
      · rw [getD_lt _ hjσ]
        exact hargs j hjσ ⟨hjl, n, k, υ, hυ', hjn ▸ r⟩
      · exact absurd (lt_of_lt_of_le hjl hl) hjσ
    · rename_i hnone
      exfalso
      obtain ⟨i, hi, he, -⟩ := rch_variance hD r.rch rfl (hD.ctor_wfVariance hU n hυ') (by decide)
      have := List.findIdx?_eq_none_iff.1 hnone (U_d.typeVars[i].name) (List.mem_map_of_mem (List.getElem_mem hi))
      simp [he] at this
  exact hmem _ rfl γs hσ

theorem Cp.complete [AdtsDecls D] (hD : D.WellFormed) {v : W} {σ : Sh A} (h : Cp D v σ) : σ.complete (dead v) := by
  intro g
  induction g with
  | none => cases h with | base hc => exact hc .none
  | live hπ hd =>
    cases h with
    | base hc => exact hc (.live hπ hd)
    | life hdd => simp [hdd] at hd
    | editAlive => exact hπ _ _ rfl
  | liveEdit hd hs =>
    cases h with
    | base hc => exact hc (.liveEdit hd hs)
    | life hdd => simp [hdd] at hd
    | editAlive _ hs' => simp [hs] at hs'
  | dead hd g ih =>
    cases h with
    | base hc => exact hc (.dead hd g)
    | life _ h' => exact ih h'
    | editAlive hdf => simp [hd] at hdf
  | pin g _ => cases h with | base hc => exact hc (.pin g)
  | tuple hm g ih =>
    cases h with
    | base hc => exact hc (.tuple hm g)
    | tuple hall => exact ih (hall _ hm)
  | variant ha hm g ih =>
    cases h with
    | base hc => exact hc (.variant ha hm g)
    | variant hall => exact ih (hall _ ha _ hm)
  | ex he g _ => cases h with | base hc => exact hc (.ex he g)
  | nom ha hm g ih =>
    cases h with
    | base hc => exact hc (.nom ha hm g)
    | nom hU hl h₀ hargs =>
      rw [unfoldEx_adt hU] at ha
      exact ih (cp_fields hD hU hl h₀ hargs ha hm)

end Cp

end BorrowCheck.BL.Sound
