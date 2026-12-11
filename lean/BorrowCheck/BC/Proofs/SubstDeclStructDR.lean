module

public import BorrowCheck.BC.Proofs.StructPathInv
public import BorrowCheck.BC.Proofs.FieldTypesExists
public import BorrowCheck.BC.Proofs.EndDeadSubtype

@[expose] public section

namespace BorrowCheck.BC

/-! # Mutable borrows at a common structural position of two instantiations (proof lemma)

`reports/bc3-inv-deadright.md` #20 (WP3). Two instantiations `g[A]`, `g[A']` of the same declared
type `g` (same type arguments) read, at a common structural path, mutable borrows that are the
instantiations of the same declared node (or the same type argument's node): their promises and
currents are instantiations of the same declared components, hence related as Subtype-MutableBorrow
asks whenever the instantiations of a declared type at `A`, `A'` are related at its variance (`hS`,
e.g. at equal lifetime arguments, `WfVariance.substDecl`). In particular the two field types of a
constructor at two headers of equal lifetimes have no Dead-Right-only crossing
(`TypeDecl.fieldTypesExists_lftEq_noDeadRight`). Proof-only. -/

/-- Inversion of `WfVariance` at a mutable borrow. -/
theorem WfVariance.mutBorrow_inv_drr {D : DeclCtx} {p : Variance} {B : TypeDecl}
    {y : Option LftVar} {P C : Ty} (h : WfVariance D p B (.mutBorrow y P C)) :
    WfVariance D p.reverse B P ∧ WfVariance D p B C := by
  cases h with
  | mutBorrow he _ hp hc =>
      simp only [Ty.mutBorrow.injEq] at he
      obtain ⟨-, rfl, rfl⟩ := he
      exact ⟨hp, hc⟩
  | _ => simp only [reduceCtorEq] at *

/-- Inversion of `WfVariance` at a box. -/
theorem WfVariance.box_inv_drr {D : DeclCtx} {p : Variance} {B : TypeDecl} {τ : Ty}
    (h : WfVariance D p B (.box τ)) : WfVariance D p B τ := by
  cases h with
  | box he hτ =>
      simp only [Ty.box.injEq] at he
      subst he
      exact hτ
  | _ => simp only [reduceCtorEq] at *

/-- Inversion of `WfVariance` at a tuple. -/
theorem WfVariance.tuple_inv_drr {D : DeclCtx} {p : Variance} {B : TypeDecl} {τs : List Ty}
    (h : WfVariance D p B (.tuple τs)) : ∀ i (hi : i < τs.length), WfVariance D p B τs[i] := by
  cases h with
  | tuple he hτ =>
      simp only [Ty.tuple.injEq] at he
      subst he
      exact hτ
  | _ => simp only [reduceCtorEq] at *

/-- Inversion of `WfVariance` at a constructor value. -/
theorem WfVariance.cons_inv_drr {D : DeclCtx} {p : Variance} {B : TypeDecl} {U : String}
    {n : Nat} {τs υs : List Ty} (h : WfVariance D p B (.cons U n τs υs)) :
    ∀ k (hk : k < υs.length), WfVariance D p B υs[k] := by
  cases h with
  | cons he hυ =>
      simp only [Ty.cons.injEq] at he
      obtain ⟨-, -, -, rfl⟩ := he
      exact hυ
  | _ => simp only [reduceCtorEq] at *

/-- **The components of the mutable borrows at a common structural position of two
    instantiations of a declared type**, given the variance-respecting relation `hS` of the
    instantiations of every declared sub-type. -/
theorem Ty.substDecl_structAt_mutBorrow_drr {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {B : TypeDecl} {A A' : List (Option LftVar)} {τs : List Ty}
    (hS : ∀ (v : Variance) (g : Ty), WfVariance D v B g → Ty.fnVars D g ⊆ B.callVars →
      g.WellFormed D B.tyVarCtx → g.noEmptyLifetime →
      SubtypeV D Δ Γ v (g.substDecl B A τs) (g.substDecl B A' τs)) :
    ∀ (Q : PathElems) (g : Ty), WfVariance D .covariant B g → Ty.fnVars D g ⊆ B.callVars →
      g.WellFormed D B.tyVarCtx → g.noEmptyLifetime →
      ∀ {α β : Option LftVar} {p c p' c' : Ty},
      Ty.StructAt (g.substDecl B A τs) Q (.mutBorrow α p c) →
      Ty.StructAt (g.substDecl B A' τs) Q (.mutBorrow β p' c') →
      Subtype D Δ Γ ∅ p' p ∧ Subtype D Δ Γ ∅ c c' := by
  have hvar : ∀ (a : String) (Q : PathElems) {α β : Option LftVar} {p c p' c' : Ty},
      Ty.StructAt ((Ty.var a).substDecl B A τs) Q (.mutBorrow α p c) →
      Ty.StructAt ((Ty.var a).substDecl B A' τs) Q (.mutBorrow β p' c') →
      Subtype D Δ Γ ∅ p' p ∧ Subtype D Δ Γ ∅ c c' := by
    intro a Q α β p c p' c' h h'
    simp only [Ty.substDecl] at h h'
    cases h.det h'
    exact ⟨.refl, .refl⟩
  intro Q
  induction Q with
  | nil =>
      intro g hv hfv hw hne α β p c p' c' h h'
      cases g with
      | var a => exact hvar a [] h h'
      | mutBorrow y P₀ C₀ =>
          simp only [Ty.substDecl] at h h'
          cases h
          cases h'
          obtain ⟨hp, hc⟩ := WfVariance.mutBorrow_inv_drr hv
          obtain ⟨-, hwp, hwc, hcl⟩ := Ty.WellFormed.mutBorrow_iff.mp hw
          simp only [Ty.noEmptyLifetime] at hne
          obtain ⟨a, rfl⟩ : ∃ a : Option Lifetime, (a : Option LftVar) = y := by
            rcases y with _ | (x | ⟨d, i⟩)
            · exact ⟨none, rfl⟩
            · exact ⟨some x, rfl⟩
            · simp [LftVar.ClosedIn] at hcl
          have hsp := hS _ _ hp (fun x hx => hfv (Ty.InFnVars.mutBorrowPromised rfl hx)) hwp hne.2.1
          have hsc := hS _ _ hc (fun x hx => hfv (Ty.InFnVars.mutBorrowCurrent rfl hx)) hwc hne.2.2
          cases hsp with
          | contravariant hsp =>
          cases hsc with
          | covariant hsc => exact ⟨hsp, hsc⟩
      | _ =>
          simp only [Ty.substDecl] at h
          cases h
  | cons e Q ih =>
      intro g hv hfv hw hne α β p c p' c' h h'
      cases g with
      | var a => exact hvar a _ h h'
      | box g₀ =>
          simp only [Ty.substDecl] at h h'
          cases h with
          | box h₁ =>
          cases h' with
          | box h₁' =>
          exact ih g₀ hv.box_inv_drr (fun x hx => hfv (Ty.InFnVars.box rfl hx))
            (Ty.WellFormed.box_iff.mp hw) (by simpa only [Ty.noEmptyLifetime] using hne) h₁ h₁'
      | mutBorrow y P₀ C₀ =>
          simp only [Ty.substDecl] at h h'
          cases h with
          | mutBorrow h₁ =>
          cases h' with
          | mutBorrow h₁' =>
          obtain ⟨-, hc⟩ := hv.mutBorrow_inv_drr
          obtain ⟨-, -, hwc, hcl⟩ := Ty.WellFormed.mutBorrow_iff.mp hw
          obtain ⟨a, rfl⟩ : ∃ a : Option Lifetime, (a : Option LftVar) = y := by
            rcases y with _ | (x | ⟨d, i⟩)
            · exact ⟨none, rfl⟩
            · exact ⟨some x, rfl⟩
            · simp [LftVar.ClosedIn] at hcl
          simp only [Ty.noEmptyLifetime] at hne
          exact ih C₀ hc (fun x hx => hfv (Ty.InFnVars.mutBorrowCurrent rfl hx)) hwc hne.2.2
            h₁ h₁'
      | tuple gs =>
          simp only [Ty.substDecl] at h h'
          cases h with
          | tuple hget h₁ =>
          cases h' with
          | tuple hget' h₁' =>
          rw [List.getElem?_map] at hget hget'
          obtain ⟨g₀, hg₀, rfl⟩ := Option.map_eq_some_iff.mp hget
          rw [hg₀, Option.map_some, Option.some.injEq] at hget'
          subst hget'
          obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hg₀
          have hmem := List.mem_of_getElem? hg₀
          simp only [Ty.noEmptyLifetime] at hne
          exact ih g₀ (he ▸ hv.tuple_inv_drr _ hi)
            (fun x hx => hfv (Ty.InFnVars.tuple rfl hi (he ▸ hx)))
            (Ty.WellFormed.tuple_iff.mp hw g₀ hmem) (hne g₀ hmem) h₁ h₁'
      | cons U n us ws =>
          simp only [Ty.substDecl] at h h'
          cases h with
          | cons hget h₁ =>
          cases h' with
          | cons hget' h₁' =>
          rw [List.getElem?_map] at hget hget'
          obtain ⟨g₀, hg₀, rfl⟩ := Option.map_eq_some_iff.mp hget
          rw [hg₀, Option.map_some, Option.some.injEq] at hget'
          subst hget'
          obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hg₀
          have hmem := List.mem_of_getElem? hg₀
          simp only [Ty.noEmptyLifetime] at hne
          exact ih g₀ (he ▸ hv.cons_inv_drr _ hi)
            (fun x hx => hfv (Ty.InFnVars.cons rfl hi (he ▸ hx)))
            ((Ty.WellFormed.cons_iff.mp hw).2.2 g₀ hmem) (hne.2 g₀ hmem) h₁ h₁'
      | _ =>
          simp only [Ty.substDecl] at h
          cases h

/-- **The mutable borrows at a common structural position of the field types at two headers of
    equal lifetimes** (#20 of `reports/bc3-inv-deadright.md`): they instantiate the same declared
    node (or are the same type argument's node), so the promise of the second is below that of the
    first and the current of the first below that of the second, at `∅`
    (`Ty.substDecl_structAt_mutBorrow_drr` with `WfVariance.substDecl` at equal lifetime
    arguments). -/
theorem TypeDecl.fieldTypesExists_lftEq_mutBorrow_drr {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} (hD : D.WellFormed) {T : String} {T_d : TypeDecl} {n : Nat}
    {αs αs' : List (Option Lifetime)} {τs : List Ty} {γs : List (Option Lifetime)}
    (hT : D.HasTypeDecl T T_d) (hlenτ : T_d.typeVars.length = τs.length)
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ) (hlenα : αs.length = αs'.length)
    (heq : ∀ i (hi : i < αs.length), LftEq Γ αs[i] (αs'[i]'(hlenα ▸ hi)))
    (k : Nat) (hk : k < (T_d.fieldTypesExists n αs τs γs).length)
    (hk' : k < (T_d.fieldTypesExists n αs' τs γs).length) {R : PathElems}
    {α β : Option LftVar} {p c p' c' : Ty}
    (hσ : Ty.StructAt (T_d.fieldTypesExists n αs τs γs)[k] R (.mutBorrow α p c))
    (hτ : Ty.StructAt (T_d.fieldTypesExists n αs' τs γs)[k] R (.mutBorrow β p' c')) :
    Subtype D Δ Γ ∅ p' p ∧ Subtype D Δ Γ ∅ c c' := by
  have hcons := hD.consistent hT
  have hvar := hD.wfVarianceCond hT
  have hctors := hD.wellFormedCtors hT
  have hcall := hD.wfCall hT
  have hok : SubstWfOk D T_d Δ τs τs :=
    ⟨hD, hlenτ, hlenτ, fun v hv => (hargs v hv).toL, fun v hv => (hargs v hv).toL, rfl,
      fun v hv => (hargs v hv).closed, fun v hv => (hargs v hv).closed⟩
  have hkc : k < (T_d.ctor n).types.length := by
    simpa only [TypeDecl.fieldTypesExists_eq_substDecl, List.length_map] using hk
  have hn : n < T_d.constructors.length := by
    by_contra hn
    have hempty : T_d.ctor n = ⟨none, [], []⟩ := by
      simp only [TypeDecl.ctor,
        List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega),
        Option.getD_none]
    rw [hempty] at hkc
    simp at hkc
  have hmemk := List.getElem_mem hkc
  have hS : ∀ (v : Variance) (g : Ty), WfVariance D v (T_d.ctorBinders n) g →
      Ty.fnVars D g ⊆ (T_d.ctorBinders n).callVars →
      g.WellFormed D (T_d.ctorBinders n).tyVarCtx → g.noEmptyLifetime →
      SubtypeV D Δ Γ v
        (g.substDecl (T_d.ctorBinders n)
          ((T_d.lifetimes.mapIdx (fun i _ => (αs[i]?).getD none) ++ γs).map LftVar.ofOpt) τs)
        (g.substDecl (T_d.ctorBinders n)
          ((T_d.lifetimes.mapIdx (fun i _ => (αs'[i]?).getD none) ++ γs).map LftVar.ofOpt) τs) :=
    fun v g hwv hfv hwg hneg =>
      hwv.substDecl hfv rfl
        (TypeDecl.lftArg_bridge_ctorBinders hcons hn hlenα
          (fun i hi => LftEq.lftComp (heq i hi) _) γs)
        (TypeDecl.tyArg_bridge (T_d := T_d) hcons.2.2.2.2.2.1 rfl
          (fun j _ => SubtypeMV.of_both (.reflOld rfl) (.reflOld rfl) _))
        ((SubstWfOkC.of_positional hok hargs hargs hcons.2.2.2.2.2.1).ctorBinders n) hwg
        (Ty.WellFormed.arityOk hwg) hneg
  have hwv : WfVariance D .covariant (T_d.ctorBinders n) ((T_d.ctor n).types[k]'hkc) :=
    WfVariance.extendLfts (γs := T_d.ctorExists n) _ _ (Nat.lt_succ_self _)
      (hvar.types (TypeDecl.ctor_mem hn) hmemk)
  have hσ' := hσ
  have hτ' := hτ
  simp only [TypeDecl.fieldTypesExists_eq_substDecl, List.getElem_map] at hσ' hτ'
  exact Ty.substDecl_structAt_mutBorrow_drr hS R _ hwv
    (hcall.field hctors (TypeDecl.ctor_mem hn) hmemk) (hctors.types (TypeDecl.ctor_mem hn) k hkc)
    (hcons.2.2.1 _ (TypeDecl.ctor_mem hn) _ hmemk) hσ' hτ'

/-- **No Dead-Right-only crossing between the field types at two headers of equal lifetimes**
    (#20 of `reports/bc3-inv-deadright.md`): at a common structural position the two mutable
    borrows are related as Subtype-MutableBorrow asks
    (`TypeDecl.fieldTypesExists_lftEq_mutBorrow_drr`). -/
theorem TypeDecl.fieldTypesExists_lftEq_noDeadRight {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} (hD : D.WellFormed) {T : String} {T_d : TypeDecl} {n : Nat}
    {αs αs' : List (Option Lifetime)} {τs : List Ty} {γs : List (Option Lifetime)}
    (hT : D.HasTypeDecl T T_d) (hlenτ : T_d.typeVars.length = τs.length)
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ) (hlenα : αs.length = αs'.length)
    (heq : ∀ i (hi : i < αs.length), LftEq Γ αs[i] (αs'[i]'(hlenα ▸ hi)))
    (k : Nat) (hk : k < (T_d.fieldTypesExists n αs τs γs).length)
    (hk' : k < (T_d.fieldTypesExists n αs' τs γs).length) (R : PathElems) :
    ¬ SubtypeTF.DeadRightAlong D Δ Γ ∅ (T_d.fieldTypesExists n αs τs γs)[k]
      (T_d.fieldTypesExists n αs' τs γs)[k] R := by
  rintro ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, -, hσ₁, hτ₁, hodr⟩
  obtain ⟨hp, hc⟩ := TypeDecl.fieldTypesExists_lftEq_mutBorrow_drr hD hT hlenτ hargs hlenα heq k
    hk hk' hσ₁ hτ₁
  have hwF := TypeDecl.fieldTypesExists_wellFormed_of_args (n := n) (αs := αs) (γs := γs) hD hT
    hlenτ hargs k hk
  have hwF' := TypeDecl.fieldTypesExists_wellFormed_of_args (n := n) (αs := αs') (γs := γs) hD hT
    hlenτ hargs k hk'
  obtain ⟨-, -, hwc, -⟩ := Ty.WellFormed.mutBorrow_iff.mp (hσ₁.wellFormed hwF)
  obtain ⟨-, hwp', -, -⟩ := Ty.WellFormed.mutBorrow_iff.mp (hτ₁.wellFormed hwF')
  rw [Ty.alphaS_empty] at hodr
  refine hodr.2 ⟨.deadLe hodr.1, hp.toTransFree hD hwp', ?_, hwp'⟩
  rw [LftSet.filterLe_empty]
  exact hc.toTransFree hD hwc

end BorrowCheck.BC

end
