/-
  BorrowCheck.BC.Proofs.OffLayoutEq — values equal outside their layout annotations.

  `Value.OffLayoutEq τ τ'` holds when `τ` and `τ'` coincide outside their layout annotations
  (the type carried by a bottom, the type arguments of a constructor application), the layout
  annotations only having the same erasure (`Value.eraseFree`). Unlike a lifetime renaming,
  the relation is positional: it relates values in which the same lifetime is changed at some
  layout occurrences only. Such values are layout equivalent
  (`Value.OffLayoutEq.layoutEquivalent`), hence subtypes of each other in both directions.
  Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.LftRel
public import BorrowCheck.BC.Proofs.LayoutSubstDecl
public import BorrowCheck.BC.Proofs.HR.LayoutRename
public import BorrowCheck.BC.Proofs.Equivariance

@[expose] public section

namespace BorrowCheck.BC

/-- `τ` and `τ'` are equal outside their layout annotations, whose erasures are equal.
    Proof-only. -/
inductive Value.OffLayoutEq : Value → Value → Prop
  | lit (l : Literal.Ty) : OffLayoutEq (.lit l) (.lit l)
  | var (a : String) : OffLayoutEq (.var a) (.var a)
  | tuple {τs τs' : List Value} (hlen : τs.length = τs'.length)
      (h : ∀ i (hi : i < τs.length) (hi' : i < τs'.length), OffLayoutEq τs[i] τs'[i]) :
      OffLayoutEq (.tuple τs) (.tuple τs')
  | mutBorrow (α : Option LftVar) {τ_p τ_p' τ_c τ_c' : Value} (hp : OffLayoutEq τ_p τ_p')
      (hc : OffLayoutEq τ_c τ_c') : OffLayoutEq (.mutBorrow α τ_p τ_c) (.mutBorrow α τ_p' τ_c')
  | shrBorrow (α : Option LftVar) {τ τ' : Value} (h : OffLayoutEq τ τ') :
      OffLayoutEq (.shrBorrow α τ) (.shrBorrow α τ')
  | mutLoan (α : Option LftVar) {τ τ' : Value} (h : OffLayoutEq τ τ') :
      OffLayoutEq (.mutLoan α τ) (.mutLoan α τ')
  | shrLoan (α : Option LftVar) {τ τ' : Value} (h : OffLayoutEq τ τ') :
      OffLayoutEq (.shrLoan α τ) (.shrLoan α τ')
  | resBorrow (α β : Option LftVar) {τ_p τ_p' τ_f τ_f' : Value} (hp : OffLayoutEq τ_p τ_p')
      (hf : OffLayoutEq τ_f τ_f') :
      OffLayoutEq (.resBorrow α τ_p β τ_f) (.resBorrow α τ_p' β τ_f')
  | resLoan (α β : Option LftVar) {τ_p τ_p' τ_c τ_c' τ_f τ_f' : Value}
      (hp : OffLayoutEq τ_p τ_p') (hc : OffLayoutEq τ_c τ_c') (hf : OffLayoutEq τ_f τ_f') :
      OffLayoutEq (.resLoan α τ_p τ_c β τ_f) (.resLoan α τ_p' τ_c' β τ_f')
  | box {τ τ' : Value} (h : OffLayoutEq τ τ') : OffLayoutEq (.box τ) (.box τ')
  | adt (T : String) (αs : List (Option LftVar)) {τs τs' : List Value}
      (hlen : τs.length = τs'.length)
      (h : ∀ i (hi : i < τs.length) (hi' : i < τs'.length), OffLayoutEq τs[i] τs'[i]) :
      OffLayoutEq (.adt T αs τs) (.adt T αs τs')
  | cons (T : String) (n : Nat) {τs τs' υs υs' : List Value} (hlenτ : τs.length = τs'.length)
      (hτ : ∀ i (hi : i < τs.length) (hi' : i < τs'.length), τs[i].eraseFree = τs'[i].eraseFree)
      (hlen : υs.length = υs'.length)
      (h : ∀ i (hi : i < υs.length) (hi' : i < υs'.length), OffLayoutEq υs[i] υs'[i]) :
      OffLayoutEq (.cons T n τs υs) (.cons T n τs' υs')
  | bot {τ τ' : Value} (h : τ.eraseFree = τ'.eraseFree) : OffLayoutEq (.bot τ) (.bot τ')
  | fnPtr (n : Nat) (C : List LftVarConstraint) {τs τs' : List Value} {τ τ' : Value}
      (hlen : τs.length = τs'.length)
      (h : ∀ i (hi : i < τs.length) (hi' : i < τs'.length), OffLayoutEq τs[i] τs'[i])
      (hτ : OffLayoutEq τ τ') : OffLayoutEq (.fnPtr n C τs τ) (.fnPtr n C τs' τ')
  | symbolic (s : SymbolId) (l : Literal.Ty) : OffLayoutEq (.symbolic s l) (.symbolic s l)
  | ifThenElse (s : SymbolId) {τ₀ τ₀' τ₁ τ₁' : Value} (h₀ : OffLayoutEq τ₀ τ₀')
      (h₁ : OffLayoutEq τ₁ τ₁') : OffLayoutEq (.ifThenElse s τ₀ τ₁) (.ifThenElse s τ₀' τ₁')

/-- Every value is equal to itself outside its layout annotations. -/
theorem Value.OffLayoutEq.refl (τ : Value) : Value.OffLayoutEq τ τ := by
  induction τ using Value.induct with
  | lit l => exact .lit l
  | var a => exact .var a
  | symbolic s l => exact .symbolic s l
  | tuple vs ih => exact .tuple rfl fun i hi _ => ih _ (List.getElem_mem hi)
  | mutBorrow α p c ihp ihc => exact .mutBorrow α ihp ihc
  | shrBorrow α τ ih => exact .shrBorrow α ih
  | mutLoan α τ ih => exact .mutLoan α ih
  | shrLoan α τ ih => exact .shrLoan α ih
  | resLoan α p c β f ihp ihc ihf => exact .resLoan α β ihp ihc ihf
  | resBorrow α p β f ihp ihf => exact .resBorrow α β ihp ihf
  | box τ ih => exact .box ih
  | adt T αs τs ih => exact .adt T αs rfl fun i hi _ => ih _ (List.getElem_mem hi)
  | cons T n τs υs _ ihυ =>
      exact .cons T n rfl (fun _ _ _ => rfl) rfl fun i hi _ => ihυ _ (List.getElem_mem hi)
  | bot τ _ => exact .bot rfl
  | fnPtr n C τs τ ihs ih => exact .fnPtr n C rfl (fun i hi _ => ihs _ (List.getElem_mem hi)) ih
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => exact .ifThenElse s ih₀ ih₁

/-- Opening a binder on both sides keeps the relation. -/
theorem Value.OffLayoutEq.openLft {τ τ' : Value} (h : Value.OffLayoutEq τ τ') :
    ∀ (k : Nat) (βs : List (Option Lifetime)),
      Value.OffLayoutEq (τ.openLft k βs) (τ'.openLft k βs) := by
  have herase : ∀ {a b : Value}, a.eraseFree = b.eraseFree → ∀ k (βs : List (Option Lifetime)),
      (a.openLft k βs).eraseFree = (b.openLft k βs).eraseFree := by
    intro a b hab k βs
    simp only [Value.eraseFree, Value.mapOptLifetimes_openLft]
    exact congrArg (fun v => v.openLft k (βs.map fun _ => none)) hab
  induction h with
  | lit l =>
      intro k βs
      simp only [Value.openLft]
      exact .lit l
  | var a =>
      intro k βs
      simp only [Value.openLft]
      exact .var a
  | symbolic s l =>
      intro k βs
      simp only [Value.openLft]
      exact .symbolic s l
  | tuple hlen _ ih =>
      intro k βs
      simp only [Value.openLft]
      exact .tuple (by simp [hlen]) fun i hi hi' => by
        simp only [List.getElem_map]
        exact ih i (by simpa using hi) (by simpa using hi') k βs
  | mutBorrow α _ _ ihp ihc =>
      intro k βs
      simp only [Value.openLft]
      exact .mutBorrow _ (ihp k βs) (ihc k βs)
  | shrBorrow α _ ih =>
      intro k βs
      simp only [Value.openLft]
      exact .shrBorrow _ (ih k βs)
  | mutLoan α _ ih =>
      intro k βs
      simp only [Value.openLft]
      exact .mutLoan _ (ih k βs)
  | shrLoan α _ ih =>
      intro k βs
      simp only [Value.openLft]
      exact .shrLoan _ (ih k βs)
  | resBorrow α β _ _ ihp ihf =>
      intro k βs
      simp only [Value.openLft]
      exact .resBorrow _ _ (ihp k βs) (ihf k βs)
  | resLoan α β _ _ _ ihp ihc ihf =>
      intro k βs
      simp only [Value.openLft]
      exact .resLoan _ _ (ihp k βs) (ihc k βs) (ihf k βs)
  | box _ ih =>
      intro k βs
      simp only [Value.openLft]
      exact .box (ih k βs)
  | adt T αs hlen _ ih =>
      intro k βs
      simp only [Value.openLft]
      exact .adt T _ (by simp [hlen]) fun i hi hi' => by
        simp only [List.getElem_map]
        exact ih i (by simpa using hi) (by simpa using hi') k βs
  | cons T n hlenτ hτ hlen _ ih =>
      intro k βs
      simp only [Value.openLft]
      refine .cons T n (by simp [hlenτ]) (fun i hi hi' => ?_) (by simp [hlen]) fun i hi hi' => ?_
      · simp only [List.getElem_map]
        exact herase (hτ i (by simpa using hi) (by simpa using hi')) k βs
      · simp only [List.getElem_map]
        exact ih i (by simpa using hi) (by simpa using hi') k βs
  | bot hab =>
      intro k βs
      simp only [Value.openLft]
      exact .bot (herase hab k βs)
  | fnPtr n C hlen _ _ ih ihτ =>
      intro k βs
      simp only [Value.openLft]
      exact .fnPtr n _ (by simp [hlen]) (fun i hi hi' => by
        simp only [List.getElem_map]
        exact ih i (by simpa using hi) (by simpa using hi') (k + 1) βs) (ihτ (k + 1) βs)
  | ifThenElse s _ _ ih₀ ih₁ =>
      intro k βs
      simp only [Value.openLft]
      exact .ifThenElse s (ih₀ k βs) (ih₁ k βs)

/-- A lifetime map applied outside the layout annotations on both sides keeps the relation. -/
theorem Value.OffLayoutEq.mapNoLayout (g : Option Lifetime → Option Lifetime) {τ τ' : Value}
    (h : Value.OffLayoutEq τ τ') :
    Value.OffLayoutEq (τ.mapOptLifetimesNoLayout g) (τ'.mapOptLifetimesNoLayout g) := by
  induction h with
  | lit l =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .lit l
  | var a =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .var a
  | symbolic s l =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .symbolic s l
  | tuple hlen _ ih =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .tuple (by simp [hlen]) fun i hi hi' => by
        simp only [List.getElem_map]
        exact ih i (by simpa using hi) (by simpa using hi')
  | mutBorrow α _ _ ihp ihc =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .mutBorrow _ ihp ihc
  | shrBorrow α _ ih =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .shrBorrow _ ih
  | mutLoan α _ ih =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .mutLoan _ ih
  | shrLoan α _ ih =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .shrLoan _ ih
  | resBorrow α β _ _ ihp ihf =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .resBorrow _ _ ihp ihf
  | resLoan α β _ _ _ ihp ihc ihf =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .resLoan _ _ ihp ihc ihf
  | box _ ih =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .box ih
  | adt T αs hlen _ ih =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .adt T _ (by simp [hlen]) fun i hi hi' => by
        simp only [List.getElem_map]
        exact ih i (by simpa using hi) (by simpa using hi')
  | cons T n hlenτ hτ hlen _ ih =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .cons T n hlenτ hτ (by simp [hlen]) fun i hi hi' => by
        simp only [List.getElem_map]
        exact ih i (by simpa using hi) (by simpa using hi')
  | bot hab =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .bot hab
  | fnPtr n C hlen _ _ ih ihτ =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .fnPtr n _ (by simp [hlen]) (fun i hi hi' => by
        simp only [List.getElem_map]
        exact ih i (by simpa using hi) (by simpa using hi')) ihτ
  | ifThenElse s _ _ ih₀ ih₁ =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .ifThenElse s ih₀ ih₁

private theorem fix_foldl' {k : Option Lifetime → Option Lifetime} {τs : List Value}
    (hk : ∀ x ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅, k (some x) = some x) :
    ∀ τ ∈ τs, ∀ x ∈ τ.lifetimes, k (some x) = some x :=
  fun τ hτ x hx => hk x ((mem_foldl_union _ _ _ _).mpr (Or.inr ⟨τ, hτ, hx⟩))

/-- A lifetime map fixing the lifetimes of `τ` outside its layout annotations only changes
    those annotations. -/
theorem Value.OffLayoutEq.of_mapOpt {k : Option Lifetime → Option Lifetime}
    (hk0 : k none = none) :
    ∀ τ : Value, (∀ x ∈ τ.lifetimes, k (some x) = some x) →
      Value.OffLayoutEq (τ.mapOptLifetimes k) τ := by
  have hfix : ∀ α : Option LftVar,
      (∀ x ∈ LftVar.freeLifetimes α, k (some x) = some x) → LftVar.mapFree k α = α :=
    fun α hα => LftVar.mapFree_eq_self (k := k) hk0 (α := α) hα
  have herase : ∀ τ : Value, (τ.mapOptLifetimes k).eraseFree = τ.eraseFree := fun τ => by
    simp only [Value.eraseFree, Value.eraseFree_mapOptLifetimes]
  intro τ
  induction τ using Value.induct with
  | lit l =>
      intro _
      simp only [Value.mapOptLifetimes]
      exact .lit l
  | var a =>
      intro _
      simp only [Value.mapOptLifetimes]
      exact .var a
  | symbolic s l =>
      intro _
      simp only [Value.mapOptLifetimes]
      exact .symbolic s l
  | tuple τs ih =>
      intro hk
      simp only [Value.lifetimes] at hk
      simp only [Value.mapOptLifetimes]
      exact .tuple (by simp) fun i hi _ => by
        simp only [List.getElem_map]
        exact ih _ (List.getElem_mem _) (fix_foldl' hk _ (List.getElem_mem _))
  | mutBorrow α p c ihp ihc =>
      intro hk
      simp only [Value.lifetimes, Finset.mem_union] at hk
      simp only [Value.mapOptLifetimes]
      rw [hfix α (fun x hx => hk x (Or.inl (Or.inl hx)))]
      exact .mutBorrow α (ihp fun x hx => hk x (Or.inl (Or.inr hx)))
        (ihc fun x hx => hk x (Or.inr hx))
  | shrBorrow α τ ih =>
      intro hk
      simp only [Value.lifetimes, Finset.mem_union] at hk
      simp only [Value.mapOptLifetimes]
      rw [hfix α (fun x hx => hk x (Or.inl hx))]
      exact .shrBorrow α (ih fun x hx => hk x (Or.inr hx))
  | mutLoan α τ ih =>
      intro hk
      simp only [Value.lifetimes, Finset.mem_union] at hk
      simp only [Value.mapOptLifetimes]
      rw [hfix α (fun x hx => hk x (Or.inl hx))]
      exact .mutLoan α (ih fun x hx => hk x (Or.inr hx))
  | shrLoan α τ ih =>
      intro hk
      simp only [Value.lifetimes, Finset.mem_union] at hk
      simp only [Value.mapOptLifetimes]
      rw [hfix α (fun x hx => hk x (Or.inl hx))]
      exact .shrLoan α (ih fun x hx => hk x (Or.inr hx))
  | resBorrow α p β f ihp ihf =>
      intro hk
      simp only [Value.lifetimes, Finset.mem_union] at hk
      simp only [Value.mapOptLifetimes]
      rw [hfix α (fun x hx => hk x (Or.inl (Or.inl (Or.inl hx)))),
        hfix β (fun x hx => hk x (Or.inl (Or.inr hx)))]
      exact .resBorrow α β (ihp fun x hx => hk x (Or.inl (Or.inl (Or.inr hx))))
        (ihf fun x hx => hk x (Or.inr hx))
  | resLoan α p c β f ihp ihc ihf =>
      intro hk
      simp only [Value.lifetimes, Finset.mem_union] at hk
      simp only [Value.mapOptLifetimes]
      rw [hfix α (fun x hx => hk x (Or.inl (Or.inl (Or.inl (Or.inl hx))))),
        hfix β (fun x hx => hk x (Or.inl (Or.inr hx)))]
      exact .resLoan α β (ihp fun x hx => hk x (Or.inl (Or.inl (Or.inl (Or.inr hx)))))
        (ihc fun x hx => hk x (Or.inl (Or.inl (Or.inr hx))))
        (ihf fun x hx => hk x (Or.inr hx))
  | box τ ih =>
      intro hk
      simp only [Value.lifetimes] at hk
      simp only [Value.mapOptLifetimes]
      exact .box (ih hk)
  | adt T αs τs ih =>
      intro hk
      simp only [Value.lifetimes, Finset.mem_union] at hk
      have hαs : αs.map (LftVar.mapFree k) = αs := by
        refine (List.map_congr_left (g := id)
          (fun α hα => hfix α (fun x hx => hk x (Or.inl ?_)))).trans (List.map_id αs)
        simp only [List.mem_toFinset, List.mem_flatMap]
        exact ⟨α, hα, by simpa [LftVar.freeLifetimes] using hx⟩
      simp only [Value.mapOptLifetimes, hαs]
      exact .adt T αs (by simp) fun i hi _ => by
        simp only [List.getElem_map]
        exact ih _ (List.getElem_mem _)
          (fix_foldl' (fun x hx => hk x (Or.inr hx)) _ (List.getElem_mem _))
  | cons T n τs υs _ ihυ =>
      intro hk
      simp only [Value.lifetimes] at hk
      simp only [Value.mapOptLifetimes]
      refine .cons T n (by simp) (fun i hi _ => ?_) (by simp) fun i hi _ => ?_
      · simp only [List.getElem_map]
        exact herase _
      · simp only [List.getElem_map]
        exact ihυ _ (List.getElem_mem _) (fix_foldl' hk _ (List.getElem_mem _))
  | bot τ _ =>
      intro _
      simp only [Value.mapOptLifetimes]
      exact .bot (herase τ)
  | fnPtr n C τs τ ihs ih =>
      intro hk
      simp only [Value.lifetimes, Finset.mem_union] at hk
      have hC : LftVarConstraint.mapFree k C = C := by
        simp only [LftVarConstraint.mapFree]
        conv_rhs => rw [← List.map_id C]
        refine List.map_congr_left (fun c hc' => ?_)
        have hs := hfix c.shorter (fun x hx => hk x (Or.inl (Or.inl
          (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc', Or.inl hx⟩))))
        have hl := hfix c.longer (fun x hx => hk x (Or.inl (Or.inl
          (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc', Or.inr hx⟩))))
        simp only [hs, hl, id]
      simp only [Value.mapOptLifetimes, hC]
      exact .fnPtr n C (by simp) (fun i hi _ => by
        simp only [List.getElem_map]
        exact ihs _ (List.getElem_mem _)
          (fix_foldl' (fun x hx => hk x (Or.inl (Or.inr hx))) _ (List.getElem_mem _)))
        (ih fun x hx => hk x (Or.inr hx))
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro hk
      simp only [Value.lifetimes, Finset.mem_union] at hk
      simp only [Value.mapOptLifetimes]
      exact .ifThenElse s (ih₀ fun x hx => hk x (Or.inl hx)) (ih₁ fun x hx => hk x (Or.inr hx))

/-- Two closed, well-formed values equal outside their layout annotations are layout
    equivalent. -/
theorem Value.OffLayoutEq.layoutEquivalent {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} :
    ∀ τ τ' : Value, Value.OffLayoutEq τ τ' → τ.WellFormedL D Δ → τ'.WellFormedL D Δ →
      τ.Closed → τ'.Closed → Value.LayoutEquivalent D τ τ' := by
  have hcompat : ∀ {a b : Value}, a.eraseFree = b.eraseFree → a.WellFormedL D Δ →
      b.WellFormedL D Δ → a.Closed → b.Closed → Compat D a b := by
    intro a b hab hwa hwb hca hcb
    refine Compat.ofShapeRec hwa hwb hca hcb ?_
    rw [← Value.shape_mapOptLifetimes (fun _ => none) a,
      ← Value.shape_mapOptLifetimes (fun _ => none) b]
    exact congrArg Value.shape hab
  intro τ
  induction τ using Value.induct_open with
  | lit l =>
      intro τ' h _ _ _ _
      cases h
      exact .refl rfl
  | var a =>
      intro τ' h _ _ _ _
      cases h
      exact .refl rfl
  | symbolic s l =>
      intro τ' h _ _ _ _
      cases h
      exact .refl rfl
  | tuple τs ih =>
      intro τ' h hw hw' hc hc'
      cases h with
      | tuple hlen h =>
          simp only [Value.WellFormedL.tuple_iff] at hw hw'
          simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc hc'
          exact .tuple rfl rfl hlen fun i hi => ih _ (List.getElem_mem hi) _ (h i hi (hlen ▸ hi))
            (hw _ (List.getElem_mem hi)) (hw' _ (List.getElem_mem _))
            (hc _ (List.getElem_mem hi)) (hc' _ (List.getElem_mem _))
  | mutBorrow α p c ihp ihc =>
      intro τ' h hw hw' hc hc'
      cases h with
      | mutBorrow _ hp hc₀ =>
          simp only [Value.WellFormedL.mutBorrow_iff] at hw hw'
          simp only [Value.Closed, Value.ClosedIn] at hc hc'
          exact .mutBorrow rfl rfl (ihp _ hp hw.2.1 hw'.2.1 hc.2.1 hc'.2.1)
            (ihc _ hc₀ hw.2.2 hw'.2.2 hc.2.2 hc'.2.2)
  | shrBorrow α a ih =>
      intro τ' h hw hw' hc hc'
      cases h with
      | shrBorrow _ h =>
          simp only [Value.WellFormedL.shrBorrow_iff] at hw hw'
          simp only [Value.Closed, Value.ClosedIn] at hc hc'
          exact .shrBorrow rfl rfl (ih _ h hw hw' hc.2 hc'.2)
  | mutLoan α a ih =>
      intro τ' h hw hw' hc hc'
      cases h with
      | mutLoan _ h =>
          simp only [Value.WellFormedL.mutLoan_iff] at hw hw'
          simp only [Value.Closed, Value.ClosedIn] at hc hc'
          exact .mutLoan rfl rfl (ih _ h hw hw' hc.2 hc'.2)
  | shrLoan α a ih =>
      intro τ' h hw hw' hc hc'
      cases h with
      | shrLoan _ h =>
          simp only [Value.WellFormedL.shrLoan_iff] at hw hw'
          simp only [Value.Closed, Value.ClosedIn] at hc hc'
          exact .shrLoan rfl rfl (ih _ h hw hw' hc.2 hc'.2)
  | resBorrow α p β f ihp ihf =>
      intro τ' h hw hw' hc hc'
      cases h with
      | resBorrow _ _ hp hf =>
          simp only [Value.WellFormedL.resBorrow_iff] at hw hw'
          simp only [Value.Closed, Value.ClosedIn] at hc hc'
          exact .resBorrow rfl rfl (ihp _ hp hw.2.1 hw'.2.1 hc.2.1 hc'.2.1)
            (ihf _ hf hw.2.2 hw'.2.2 hc.2.2.2 hc'.2.2.2)
  | resLoan α p c β f ihp ihc ihf =>
      intro τ' h hw hw' hc hc'
      cases h with
      | resLoan _ _ hp hc₀ hf =>
          simp only [Value.WellFormedL.resLoan_iff] at hw hw'
          simp only [Value.Closed, Value.ClosedIn] at hc hc'
          exact .resLoan rfl rfl (ihp _ hp hw.2.2.1 hw'.2.2.1 hc.2.1 hc'.2.1)
            (ihc _ hc₀ hw.2.2.2.1 hw'.2.2.2.1 hc.2.2.1 hc'.2.2.1)
            (ihf _ hf hw.2.2.2.2 hw'.2.2.2.2 hc.2.2.2.2 hc'.2.2.2.2)
  | box a ih =>
      intro τ' h hw hw' hc hc'
      cases h with
      | box h =>
          simp only [Value.WellFormedL.box_iff] at hw hw'
          simp only [Value.Closed, Value.ClosedIn] at hc hc'
          exact .box rfl rfl (ih _ h hw hw' hc hc')
  | adt T αs τs ih =>
      intro τ' h hw hw' hc hc'
      cases h with
      | adt _ _ hlen h =>
          rw [Value.WellFormedL.adt_iff] at hw hw'
          obtain ⟨⟨T_d, hd, _, _⟩, hws⟩ := hw
          simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc hc'
          exact .adt rfl rfl hd hlen fun i hi => ih _ (List.getElem_mem hi) _ (h i hi (hlen ▸ hi))
            (hws _ (List.getElem_mem hi)) (hw'.2 _ (List.getElem_mem _))
            (hc.2 _ (List.getElem_mem hi)) (hc'.2 _ (List.getElem_mem _))
  | cons T n τs υs _ ihυ =>
      intro τ' h hw hw' hc hc'
      cases h with
      | cons _ _ hlenτ hτ hlen h =>
          rw [Value.WellFormedL.cons_iff] at hw hw'
          simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc hc'
          exact .cons rfl rfl hlenτ
            (fun i hi => hcompat (hτ i hi (hlenτ ▸ hi)) (hw.1 _ (List.getElem_mem hi))
              (hw'.1 _ (List.getElem_mem _)) (hc.1 _ (List.getElem_mem hi))
              (hc'.1 _ (List.getElem_mem _)))
            hlen fun i hi => ihυ _ (List.getElem_mem hi) _ (h i hi (hlen ▸ hi))
              (hw.2.2 _ (List.getElem_mem hi)) (hw'.2.2 _ (List.getElem_mem _))
              (hc.2 _ (List.getElem_mem hi)) (hc'.2 _ (List.getElem_mem _))
  | bot a _ =>
      intro τ' h hw hw' hc hc'
      cases h with
      | bot hab =>
          simp only [Value.WellFormedL.bot_iff] at hw hw'
          simp only [Value.Closed, Value.ClosedIn] at hc hc'
          exact .bot rfl rfl (hcompat hab hw hw' hc hc')
  | fnPtr n C τs τ _ _ ihopen =>
      intro τ' h hw hw' hc hc'
      cases h with
      | fnPtr _ _ hlen h hτ =>
          have hcl := hc
          have hcl' := hc'
          simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hcl hcl'
          refine .fnPtr rfl rfl hlen (fun βs hβs i hi => ?_) (fun βs hβs => ?_)
          · have hβ : (βs.map some).length = n := by simpa using hβs
            have hwo := Value.WellFormedL.fnPtr_open hD hw hc (βs.map some) hβ
            have hwo' := Value.WellFormedL.fnPtr_open hD hw' hc' (βs.map some) hβ
            exact (ihopen 0 (βs.map some)).1 _ (List.getElem_mem hi) _
              ((h i hi (hlen ▸ hi)).openLft 0 (βs.map some))
              (hwo.2.1 _ (List.getElem_mem hi)) (hwo'.2.1 _ (List.getElem_mem _))
              (Value.LC_openBody hβ (hcl.2.1 _ (List.getElem_mem hi)))
              (Value.LC_openBody hβ (hcl'.2.1 _ (List.getElem_mem _)))
          · have hβ : (βs.map some).length = n := by simpa using hβs
            have hwo := Value.WellFormedL.fnPtr_open hD hw hc (βs.map some) hβ
            have hwo' := Value.WellFormedL.fnPtr_open hD hw' hc' (βs.map some) hβ
            exact (ihopen 0 (βs.map some)).2 _ (hτ.openLft 0 (βs.map some)) hwo.2.2 hwo'.2.2
              (Value.LC_openBody hβ hcl.2.2) (Value.LC_openBody hβ hcl'.2.2)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro τ' h hw hw' hc hc'
      cases h with
      | ifThenElse _ h₀ h₁ =>
          simp only [Value.WellFormedL.ifThenElse_iff] at hw hw'
          simp only [Value.Closed, Value.ClosedIn] at hc hc'
          exact .ifThenElse rfl rfl (ih₀ _ h₀ hw.2.1 hw'.2.1 hc.1 hc'.1)
            (ih₁ _ h₁ hw.2.2 hw'.2.2 hc.2 hc'.2)

private theorem foldl_rel_lifetimes {τs τs' : List Value} {P : Lifetime → Prop} {a : Lifetime}
    (hlen : τs.length = τs'.length)
    (ih : ∀ i (hi : i < τs.length), a ∈ (τs'[i]'(hlen ▸ hi)).lifetimes →
      a ∈ τs[i].lifetimes ∨ P a)
    (ha : a ∈ τs'.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅) :
    a ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ ∨ P a := by
  rcases Values.mem_foldl_lifetimes_iff.mp ha with ha | ⟨τ', hτ', ha⟩
  · simp at ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ'
  rcases ih i (hlen ▸ hi) ha with ha | hp
  · exact Or.inl (Values.mem_foldl_lifetimes_iff.mpr
      (Or.inr ⟨_, List.getElem_mem (hlen ▸ hi), ha⟩))
  · exact Or.inr hp

/-- The lifetimes outside the layout annotations of the right-hand side of a relation come
    from those of the left-hand side, or from the image of the relation. -/
theorem Value.LftRel.lifetimes {R : Option Lifetime → Option Lifetime → Prop}
    {P : Lifetime → Prop} (hR : ∀ x x' a, R x x' → x' = some a → x = some a ∨ P a)
    {τ τ' : Value} (h : Value.LftRel R τ τ') {a : Lifetime} (ha : a ∈ τ'.lifetimes) :
    a ∈ τ.lifetimes ∨ P a := by
  induction h with
  | lit l h₁ h₂ => subst h₁ h₂; simp [Value.lifetimes] at ha
  | var _ h₁ h₂ => subst h₁ h₂; simp [Value.lifetimes] at ha
  | symbolic _ _ h₁ h₂ => subst h₁ h₂; simp [Value.lifetimes] at ha
  | tuple h₁ h₂ hlen _ ih =>
      subst h₁ h₂
      simp only [Value.lifetimes] at ha ⊢
      exact foldl_rel_lifetimes hlen ih ha
  | mutBorrow h₁ h₂ hα _ _ ihp ihc =>
      subst h₁ h₂
      simp only [Value.lifetimes, Finset.mem_union] at ha ⊢
      rcases ha with (ha | ha) | ha
      · rcases hα.freeLifetimes hR ha with ha | hp
        · exact Or.inl (Or.inl (Or.inl ha))
        · exact Or.inr hp
      · rcases ihp ha with ha | hp
        · exact Or.inl (Or.inl (Or.inr ha))
        · exact Or.inr hp
      · rcases ihc ha with ha | hp
        · exact Or.inl (Or.inr ha)
        · exact Or.inr hp
  | shrBorrow h₁ h₂ hα _ ih =>
      subst h₁ h₂
      simp only [Value.lifetimes, Finset.mem_union] at ha ⊢
      rcases ha with ha | ha
      · rcases hα.freeLifetimes hR ha with ha | hp
        · exact Or.inl (Or.inl ha)
        · exact Or.inr hp
      · rcases ih ha with ha | hp
        · exact Or.inl (Or.inr ha)
        · exact Or.inr hp
  | mutLoan h₁ h₂ hα _ ih =>
      subst h₁ h₂
      simp only [Value.lifetimes, Finset.mem_union] at ha ⊢
      rcases ha with ha | ha
      · rcases hα.freeLifetimes hR ha with ha | hp
        · exact Or.inl (Or.inl ha)
        · exact Or.inr hp
      · rcases ih ha with ha | hp
        · exact Or.inl (Or.inr ha)
        · exact Or.inr hp
  | shrLoan h₁ h₂ hα _ ih =>
      subst h₁ h₂
      simp only [Value.lifetimes, Finset.mem_union] at ha ⊢
      rcases ha with ha | ha
      · rcases hα.freeLifetimes hR ha with ha | hp
        · exact Or.inl (Or.inl ha)
        · exact Or.inr hp
      · rcases ih ha with ha | hp
        · exact Or.inl (Or.inr ha)
        · exact Or.inr hp
  | resBorrow h₁ h₂ hα _ hβ _ ihp ihf =>
      subst h₁ h₂
      simp only [Value.lifetimes, Finset.mem_union] at ha ⊢
      rcases ha with ((ha | ha) | ha) | ha
      · rcases hα.freeLifetimes hR ha with ha | hp
        · exact Or.inl (Or.inl (Or.inl (Or.inl ha)))
        · exact Or.inr hp
      · rcases ihp ha with ha | hp
        · exact Or.inl (Or.inl (Or.inl (Or.inr ha)))
        · exact Or.inr hp
      · rcases hβ.freeLifetimes hR ha with ha | hp
        · exact Or.inl (Or.inl (Or.inr ha))
        · exact Or.inr hp
      · rcases ihf ha with ha | hp
        · exact Or.inl (Or.inr ha)
        · exact Or.inr hp
  | resLoan h₁ h₂ hα _ _ hβ _ ihp ihc ihf =>
      subst h₁ h₂
      simp only [Value.lifetimes, Finset.mem_union] at ha ⊢
      rcases ha with (((ha | ha) | ha) | ha) | ha
      · rcases hα.freeLifetimes hR ha with ha | hp
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ha))))
        · exact Or.inr hp
      · rcases ihp ha with ha | hp
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ha))))
        · exact Or.inr hp
      · rcases ihc ha with ha | hp
        · exact Or.inl (Or.inl (Or.inl (Or.inr ha)))
        · exact Or.inr hp
      · rcases hβ.freeLifetimes hR ha with ha | hp
        · exact Or.inl (Or.inl (Or.inr ha))
        · exact Or.inr hp
      · rcases ihf ha with ha | hp
        · exact Or.inl (Or.inr ha)
        · exact Or.inr hp
  | box h₁ h₂ _ ih =>
      subst h₁ h₂
      simpa only [Value.lifetimes] using ih (by simpa only [Value.lifetimes] using ha)
  | bot h₁ h₂ _ _ => subst h₁ h₂; simp [Value.lifetimes] at ha
  | adt h₁ h₂ hlenα hα hlen _ ih =>
      subst h₁ h₂
      simp only [Value.lifetimes, Finset.mem_union] at ha ⊢
      rcases ha with ha | ha
      · simp only [List.mem_toFinset, List.mem_flatMap] at ha ⊢
        obtain ⟨α', hα', ha⟩ := ha
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hα'
        have hi' := hlenα ▸ hi
        rcases (hα i hi').freeLifetimes hR (by simpa [LftVar.freeLifetimes] using ha) with
          ha | hp
        · exact Or.inl (Or.inl ⟨_, List.getElem_mem hi', by
            simpa [LftVar.freeLifetimes] using ha⟩)
        · exact Or.inr hp
      · rcases foldl_rel_lifetimes hlen ih ha with ha | hp
        · exact Or.inl (Or.inr ha)
        · exact Or.inr hp
  | cons h₁ h₂ _ _ hlenυ _ _ ihυ =>
      subst h₁ h₂
      simp only [Value.lifetimes] at ha ⊢
      exact foldl_rel_lifetimes hlenυ ihυ ha
  | fnPtr h₁ h₂ hC hlen _ _ ih iho =>
      subst h₁ h₂
      simp only [Value.lifetimes, Finset.mem_union] at ha ⊢
      rcases ha with (ha | ha) | ha
      · rcases hC.lifetimes hR ha with ha | hp
        · exact Or.inl (Or.inl (Or.inl ha))
        · exact Or.inr hp
      · rcases foldl_rel_lifetimes hlen ih ha with ha | hp
        · exact Or.inl (Or.inl (Or.inr ha))
        · exact Or.inr hp
      · rcases iho ha with ha | hp
        · exact Or.inl (Or.inr ha)
        · exact Or.inr hp
  | ifThenElse h₁ h₂ _ _ ih₀ ih₁ =>
      subst h₁ h₂
      simp only [Value.lifetimes, Finset.mem_union] at ha ⊢
      rcases ha with ha | ha
      · rcases ih₀ ha with ha | hp
        · exact Or.inl (Or.inl ha)
        · exact Or.inr hp
      · rcases ih₁ ha with ha | hp
        · exact Or.inl (Or.inr ha)
        · exact Or.inr hp


private theorem exists_list_of_forall {n : Nat} {P : Nat → Value → Prop}
    (h : ∀ i, i < n → ∃ y, P i y) :
    ∃ ys : List Value, ys.length = n ∧ ∀ i (hi : i < ys.length), P i ys[i] := by
  induction n generalizing P with
  | zero => exact ⟨[], rfl, fun i hi => absurd hi (by simp)⟩
  | succ n ih =>
      obtain ⟨y, hy⟩ := h 0 (by omega)
      obtain ⟨ys, hlen, hys⟩ := ih (P := fun i v => P (i + 1) v) (fun i hi => h (i + 1) (by omega))
      refine ⟨y :: ys, by simp [hlen], fun i hi => ?_⟩
      cases i with
      | zero => simpa using hy
      | succ i => simpa using hys i (by simpa using hi)

private theorem LftVar.Rel.keep {R : Option Lifetime → Option Lifetime → Prop} {a : Lifetime}
    {α α' : Option LftVar} (h : LftVar.Rel R α α') (ha : a ∉ LftVar.freeLifetimes α) :
    LftVar.Rel (fun x y => y = x ∨ (R x y ∧ x ≠ some a)) α α' := by
  cases h with
  | free x x' h₁ h₂ hr =>
      refine .free x x' h₁ h₂ (Or.inr ⟨hr, fun hx => ha ?_⟩)
      subst h₁ hx
      simp [LftVar.freeLifetimes, LftVar.ofOpt, LftVar.toFree?]
  | bound b h₁ h₂ => exact .bound b h₁ h₂

private theorem LftVarConstraint.Rel.keep {R : Option Lifetime → Option Lifetime → Prop}
    {a : Lifetime} {C C' : List LftVarConstraint} (h : LftVarConstraint.Rel R C C')
    (ha : a ∉ LftVarConstraint.lifetimes C) :
    LftVarConstraint.Rel (fun x y => y = x ∨ (R x y ∧ x ≠ some a)) C C' := by
  obtain ⟨hlen, h⟩ := h
  refine ⟨hlen, fun i hi => ⟨(h i hi).1.keep fun hm => ha ?_, (h i hi).2.keep fun hm => ha ?_⟩⟩
  · exact LftVarConstraint.mem_lifetimes_iff.mpr ⟨C[i], List.getElem_mem hi, Or.inl hm⟩
  · exact LftVarConstraint.mem_lifetimes_iff.mpr ⟨C[i], List.getElem_mem hi, Or.inr hm⟩

private theorem keep_list {R : Option Lifetime → Option Lifetime → Prop} {a : Lifetime}
    {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (ih : ∀ i (hi : i < τs.length), a ∉ τs[i].lifetimes → ∃ τ₂,
      Value.LftRel (fun x y => y = x ∨ (R x y ∧ x ≠ some a)) τs[i] τ₂ ∧
        Value.OffLayoutEq (τs'[i]'(hlen ▸ hi)) τ₂)
    (ha : a ∉ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅) :
    ∃ ys : List Value, ∃ hys : τs.length = ys.length,
      (∀ i (hi : i < τs.length),
        Value.LftRel (fun x y => y = x ∨ (R x y ∧ x ≠ some a)) τs[i] (ys[i]'(hys ▸ hi))) ∧
      (∀ i (hi : i < τs'.length) (hi' : i < ys.length), Value.OffLayoutEq τs'[i] ys[i]) := by
  obtain ⟨ys, hlenys, hys⟩ := exists_list_of_forall (n := τs.length)
    (P := fun i y => ∀ (hi : i < τs.length) (hi' : i < τs'.length),
      Value.LftRel (fun x y => y = x ∨ (R x y ∧ x ≠ some a)) τs[i] y ∧ Value.OffLayoutEq τs'[i] y)
    (fun i hi => by
      obtain ⟨y, hy₁, hy₂⟩ := ih i hi fun hm =>
        ha (Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨_, List.getElem_mem hi, hm⟩))
      exact ⟨y, fun _ _ => ⟨hy₁, hy₂⟩⟩)
  exact ⟨ys, hlenys.symm, fun i hi => (hys i (by omega) hi (by omega)).1,
    fun i hi hi' => (hys i hi' (by omega) hi).2⟩

/-- **Keeping a lifetime at its layout occurrences.** If `τ₁` re-instantiates `τ₀` along `R`
    (`Value.LftRel R τ₀ τ₁`) and `a` occurs in `τ₀` only inside layout annotations, then some
    `τ₂` equal to `τ₁` outside the layout annotations re-instantiates `τ₀` keeping every
    occurrence of `a` (and, outside the layout annotations, along `R`): its layout
    annotations are those of `τ₀`. -/
theorem Value.LftRel.keepLayout {R : Option Lifetime → Option Lifetime → Prop} {a : Lifetime}
    {τ₀ τ₁ : Value} (h : Value.LftRel R τ₀ τ₁) (ha : a ∉ τ₀.lifetimes) :
    ∃ τ₂, Value.LftRel (fun x y => y = x ∨ (R x y ∧ x ≠ some a)) τ₀ τ₂ ∧
      Value.OffLayoutEq τ₁ τ₂ := by
  have hrefl : ∀ τ : Value, Value.LftRel (fun x y => y = x ∨ (R x y ∧ x ≠ some a)) τ τ :=
    Value.LftRel.refl fun _ => Or.inl rfl
  induction h with
  | lit l h₁ h₂ =>
      subst h₁ h₂
      exact ⟨.lit l, .lit l rfl rfl, .lit l⟩
  | var b h₁ h₂ =>
      subst h₁ h₂
      exact ⟨.var b, .var b rfl rfl, .var b⟩
  | symbolic s l h₁ h₂ =>
      subst h₁ h₂
      exact ⟨.symbolic s l, .symbolic s l rfl rfl, .symbolic s l⟩
  | tuple h₁ h₂ hlen _ ih =>
      subst h₁ h₂
      simp only [Value.lifetimes] at ha
      obtain ⟨ys, hys, hr, ho⟩ := keep_list hlen ih ha
      exact ⟨.tuple ys, .tuple rfl rfl hys hr, .tuple (by omega) ho⟩
  | mutBorrow h₁ h₂ hα _ _ ihp ihc =>
      subst h₁ h₂
      simp only [Value.lifetimes, Finset.mem_union, not_or] at ha
      obtain ⟨p₂, hp₁, hp₂⟩ := ihp ha.1.2
      obtain ⟨c₂, hc₁, hc₂⟩ := ihc ha.2
      exact ⟨.mutBorrow _ p₂ c₂, .mutBorrow rfl rfl (hα.keep ha.1.1) hp₁ hc₁,
        .mutBorrow _ hp₂ hc₂⟩
  | shrBorrow h₁ h₂ hα _ ih =>
      subst h₁ h₂
      simp only [Value.lifetimes, Finset.mem_union, not_or] at ha
      obtain ⟨b₂, hb₁, hb₂⟩ := ih ha.2
      exact ⟨.shrBorrow _ b₂, .shrBorrow rfl rfl (hα.keep ha.1) hb₁, .shrBorrow _ hb₂⟩
  | mutLoan h₁ h₂ hα _ ih =>
      subst h₁ h₂
      simp only [Value.lifetimes, Finset.mem_union, not_or] at ha
      obtain ⟨b₂, hb₁, hb₂⟩ := ih ha.2
      exact ⟨.mutLoan _ b₂, .mutLoan rfl rfl (hα.keep ha.1) hb₁, .mutLoan _ hb₂⟩
  | shrLoan h₁ h₂ hα _ ih =>
      subst h₁ h₂
      simp only [Value.lifetimes, Finset.mem_union, not_or] at ha
      obtain ⟨b₂, hb₁, hb₂⟩ := ih ha.2
      exact ⟨.shrLoan _ b₂, .shrLoan rfl rfl (hα.keep ha.1) hb₁, .shrLoan _ hb₂⟩
  | resBorrow h₁ h₂ hα _ hβ _ ihp ihf =>
      subst h₁ h₂
      simp only [Value.lifetimes, Finset.mem_union, not_or] at ha
      obtain ⟨p₂, hp₁, hp₂⟩ := ihp ha.1.1.2
      obtain ⟨f₂, hf₁, hf₂⟩ := ihf ha.2
      exact ⟨.resBorrow _ p₂ _ f₂,
        .resBorrow rfl rfl (hα.keep ha.1.1.1) hp₁ (hβ.keep ha.1.2) hf₁, .resBorrow _ _ hp₂ hf₂⟩
  | resLoan h₁ h₂ hα _ _ hβ _ ihp ihc ihf =>
      subst h₁ h₂
      simp only [Value.lifetimes, Finset.mem_union, not_or] at ha
      obtain ⟨p₂, hp₁, hp₂⟩ := ihp ha.1.1.1.2
      obtain ⟨c₂, hc₁, hc₂⟩ := ihc ha.1.1.2
      obtain ⟨f₂, hf₁, hf₂⟩ := ihf ha.2
      exact ⟨.resLoan _ p₂ c₂ _ f₂,
        .resLoan rfl rfl (hα.keep ha.1.1.1.1) hp₁ hc₁ (hβ.keep ha.1.2) hf₁,
        .resLoan _ _ hp₂ hc₂ hf₂⟩
  | box h₁ h₂ _ ih =>
      subst h₁ h₂
      simp only [Value.lifetimes] at ha
      obtain ⟨b₂, hb₁, hb₂⟩ := ih ha
      exact ⟨.box b₂, .box rfl rfl hb₁, .box hb₂⟩
  | bot h₁ h₂ hr _ =>
      subst h₁ h₂
      exact ⟨.bot _, .bot rfl rfl (hrefl _), .bot hr.eraseFree_eq⟩
  | adt h₁ h₂ hlenα hα hlen _ ih =>
      subst h₁ h₂
      simp only [Value.lifetimes, Finset.mem_union, not_or] at ha
      obtain ⟨ys, hys, hr, ho⟩ := keep_list hlen ih ha.2
      refine ⟨.adt _ _ ys, .adt rfl rfl hlenα (fun i hi => (hα i hi).keep fun hm => ha.1 ?_)
        hys hr, .adt _ _ (by omega) ho⟩
      simp only [List.mem_toFinset, List.mem_flatMap]
      exact ⟨_, List.getElem_mem hi, by simpa [LftVar.freeLifetimes] using hm⟩
  | cons h₁ h₂ hlen hts hlenυ _ _ ihυ =>
      subst h₁ h₂
      simp only [Value.lifetimes] at ha
      obtain ⟨ys, hys, hr, ho⟩ := keep_list hlenυ ihυ ha
      exact ⟨.cons _ _ _ ys, .cons rfl rfl rfl (fun i _ => hrefl _) hys hr,
        .cons _ _ hlen.symm (fun i hi hi' => (hts i (by omega)).eraseFree_eq) (by omega) ho⟩
  | fnPtr h₁ h₂ hC hlen _ _ ih iho =>
      subst h₁ h₂
      simp only [Value.lifetimes, Finset.mem_union, not_or] at ha
      obtain ⟨ys, hys, hr, ho⟩ := keep_list hlen ih ha.1.2
      obtain ⟨o₂, ho₁, ho₂⟩ := iho ha.2
      exact ⟨.fnPtr _ _ ys o₂, .fnPtr rfl rfl (hC.keep ha.1.1) hys hr ho₁,
        .fnPtr _ _ (by omega) ho ho₂⟩
  | ifThenElse h₁ h₂ _ _ ih₀ ih₁ =>
      subst h₁ h₂
      simp only [Value.lifetimes, Finset.mem_union, not_or] at ha
      obtain ⟨u₂, hu₁, hu₂⟩ := ih₀ ha.1
      obtain ⟨v₂, hv₁, hv₂⟩ := ih₁ ha.2
      exact ⟨.ifThenElse _ u₂ v₂, .ifThenElse rfl rfl hu₁ hv₁, .ifThenElse _ hu₂ hv₂⟩



/-- `Value.LftRel.keepLayout` on lists of types. -/
theorem Values.LftRel.keepLayout {R : Option Lifetime → Option Lifetime → Prop} {a : Lifetime}
    {τs τs' : List Value} (hlen : τs'.length = τs.length)
    (h : ∀ j (hj : j < τs.length), Value.LftRel R τs[j] (τs'[j]'(hlen ▸ hj)))
    (ha : ∀ τ ∈ τs, a ∉ τ.lifetimes) :
    ∃ τs₂ : List Value, ∃ hlen₂ : τs₂.length = τs.length,
      (∀ j (hj : j < τs.length),
        Value.LftRel (fun x y => y = x ∨ (R x y ∧ x ≠ some a)) τs[j] (τs₂[j]'(hlen₂ ▸ hj))) ∧
      (∀ j (hj : j < τs.length),
        Value.OffLayoutEq (τs'[j]'(hlen ▸ hj)) (τs₂[j]'(hlen₂ ▸ hj))) := by
  obtain ⟨ys, hys, hP⟩ := exists_list_of_forall (n := τs.length)
    (P := fun j y => ∀ (hj : j < τs.length) (hj' : j < τs'.length),
      Value.LftRel (fun x y => y = x ∨ (R x y ∧ x ≠ some a)) τs[j] y ∧
        Value.OffLayoutEq τs'[j] y)
    (fun j hj => by
      obtain ⟨y, hy₁, hy₂⟩ := (h j hj).keepLayout (ha _ (List.getElem_mem hj))
      exact ⟨y, fun _ _ => ⟨hy₁, hy₂⟩⟩)
  exact ⟨ys, hys, fun j hj => (hP j (by omega) hj (by omega)).1,
    fun j hj => (hP j (by omega) hj (by omega)).2⟩

/-- **Instantiated signatures at layout-equivalent type arguments are layout equivalent.** -/
theorem FunDecl.sig_layoutEquivalent {D : DeclCtx} (hD : D.WellFormed) {f : String}
    {f_d : FunDecl} (hf : D.HasFunDecl f f_d) {Δ : TyVarCtx} {βs : List Lifetime}
    (hβ : βs.Nodup) (κs : List (Option Lifetime)) {τs us : List Value}
    (hlτ : τs.length = f_d.typeVars.length) (hlen : τs.length = us.length)
    (hwτ : ∀ τ ∈ τs, τ.WellFormed D Δ) (hwu : ∀ u ∈ us, u.WellFormed D Δ)
    (hr : ∀ i (hi : i < τs.length), Value.LayoutEquivalent D τs[i] (us[i]'(hlen ▸ hi))) :
    Value.LayoutEquivalent D (f_d.sig βs κs τs) (f_d.sig βs κs us) := by
  have hwf := hD.2 f f_d hf
  have hdecl : ∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output],
      τ.WellFormed D f_d.binders.boundTyVarCtx := by
    intro τ hτ
    have hτwf : τ.WellFormed D f_d.tyVarCtx := hwf.2.2.2.2.2.2.2.2.2.2.1 τ (by
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hτ ⊢
      rcases hτ with ⟨p, hp, rfl⟩ | rfl
      · exact Or.inl ⟨p, Or.inl hp, rfl⟩
      · exact Or.inr rfl)
    exact (Value.WellFormed.names_congr (FunDecl.binders_boundTyVarCtx_names f_d) τ).mpr hτwf
  have hlenT : f_d.binders.typeVars.length = τs.length := by simpa [FunDecl.binders] using hlτ.symm
  have hlenT' : f_d.binders.typeVars.length = us.length := hlenT.trans hlen
  have hinst : ∀ {ts : List Value}, f_d.binders.typeVars.length = ts.length →
      (∀ τ ∈ ts, τ.WellFormed D Δ) → ∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output],
      (τ.substDecl f_d.binders (κs.map LftVar.ofOpt) ts).Closed := fun hl hw τ hτ =>
    (Value.WellFormed.substDecl hD (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα) hl hw
      (hdecl τ hτ)).closed
  have hsub : ∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output],
      Value.LayoutEquivalent D (τ.substDecl f_d.binders (κs.map LftVar.ofOpt) τs)
        (τ.substDecl f_d.binders (κs.map LftVar.ofOpt) us) := fun τ hτ =>
    Value.substDecl_layout_args (αs := κs) hD hlenT hlen (fun v hv => (hwτ v hv).toV)
      (fun v hv => (hwu v hv).toL) hr τ (hdecl τ hτ)
  have hfr : ∀ a ∈ βs, a ∉ (f_d.sig βs κs τs).allLifetimes ∪ (f_d.sig βs κs us).allLifetimes :=
    fun a ha => by
      simp only [Finset.mem_union, not_or]
      exact ⟨FunDecl.not_mem_allLifetimes_sig f_d βs κs τs (Or.inl ha),
        FunDecl.not_mem_allLifetimes_sig f_d βs κs us (Or.inl ha)⟩
  simp only [FunDecl.sig] at hfr ⊢
  refine Value.LayoutEquivalent.fnPtr_fresh (by simp) βs rfl hβ hfr (fun i hi => ?_) ?_
  · simp only [List.getElem_map]
    have hi' : i < f_d.inputs.length := by simpa using hi
    have hm : f_d.inputs[i].2 ∈ f_d.inputs.map Prod.snd ++ [f_d.output] :=
      List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem hi'))
    rw [Value.openBody_closeBody βs (hinst hlenT (hwτ) _ hm),
      Value.openBody_closeBody βs (hinst hlenT' (hwu) _ hm)]
    exact hsub _ hm
  · have hm : f_d.output ∈ f_d.inputs.map Prod.snd ++ [f_d.output] :=
      List.mem_append_right _ (List.mem_singleton_self _)
    rw [Value.openBody_closeBody βs (hinst hlenT (hwτ) _ hm),
      Value.openBody_closeBody βs (hinst hlenT' (hwu) _ hm)]
    exact hsub _ hm

/-- Callability transfers from the right to the left of a layout equivalence:
    layout annotations are not inspected, and the binder of a function pointer is
    re-opened at lifetimes fresh for both values (`Value.CallableAt.fnPtr_forall`). -/
theorem Value.LayoutEquivalent.callableAt_left {D : DeclCtx} {v w : Value}
    (h : LayoutEquivalent D v w) {Δ : TyVarCtx} {live : LftCtx → Option Lifetime → Prop}
    (hl : ∀ (ρ : Equiv.Perm Lifetime) Γ α, live Γ α →
      live (Γ.substLifetimes ρ) (α.map ρ)) :
    ∀ {Γ : LftCtx}, w.CallableAt D Δ (live := live) Γ → v.CallableAt D Δ (live := live) Γ := by
  induction h with
  | refl hv =>
      subst hv
      exact fun hc => hc
  | tuple hv hw hlen hs ih =>
      subst hv; subst hw
      intro Γ hc
      cases hc with
      | tuple he hτs =>
          cases he
          exact .tuple rfl (fun i hi => ih i hi (hτs i (by omega)))
      | lit he | var he | mutBorrow he | shrBorrow he | box he | adt he | cons he
      | fnPtr he => cases he
  | mutBorrow hv hw hp hc ihp ihc =>
      subst hv; subst hw
      intro Γ h'
      cases h' with
      | mutBorrow he hlv hp' hc' =>
          cases he
          exact .mutBorrow rfl hlv (ihp hp') (ihc hc')
      | lit he | var he | tuple he | shrBorrow he | box he | adt he | cons he
      | fnPtr he => cases he
  | shrBorrow hv hw h ih =>
      subst hv; subst hw
      intro Γ h'
      cases h' with
      | shrBorrow he hlv h'' =>
          cases he
          exact .shrBorrow rfl hlv (ih h'')
      | lit he | var he | tuple he | mutBorrow he | box he | adt he | cons he
      | fnPtr he => cases he
  | mutLoan hv hw h ih =>
      subst hv; subst hw
      intro Γ h'
      cases h' with
      | lit he | var he | tuple he | mutBorrow he | shrBorrow he | box he | adt he | cons he
      | fnPtr he => cases he
  | shrLoan hv hw h ih =>
      subst hv; subst hw
      intro Γ h'
      cases h' with
      | lit he | var he | tuple he | mutBorrow he | shrBorrow he | box he | adt he | cons he
      | fnPtr he => cases he
  | resBorrow hv hw hp hf ihp ihf =>
      subst hv; subst hw
      intro Γ h'
      cases h' with
      | lit he | var he | tuple he | mutBorrow he | shrBorrow he | box he | adt he | cons he
      | fnPtr he => cases he
  | resLoan hv hw hp hc hf ihp ihc ihf =>
      subst hv; subst hw
      intro Γ h'
      cases h' with
      | lit he | var he | tuple he | mutBorrow he | shrBorrow he | box he | adt he | cons he
      | fnPtr he => cases he
  | box hv hw h ih =>
      subst hv; subst hw
      intro Γ h'
      cases h' with
      | box he h'' =>
          cases he
          exact .box rfl (ih h'')
      | lit he | var he | tuple he | mutBorrow he | shrBorrow he | adt he | cons he
      | fnPtr he => cases he
  | adt hv hw hd hlen hs ih =>
      subst hv; subst hw
      intro Γ h'
      cases h' with
      | adt he hd' hc hαs hτs =>
          cases he
          exact .adt rfl hd' hc hαs (fun j hj => ih j hj (hτs j (by omega)))
      | lit he | var he | tuple he | mutBorrow he | shrBorrow he | box he | cons he
      | fnPtr he => cases he
  | cons hv hw hlent ht hlen hs ih =>
      subst hv; subst hw
      intro Γ h'
      cases h' with
      | cons he hυs =>
          cases he
          exact .cons rfl (fun k hk => ih k hk (hυs k (by omega)))
      | lit he | var he | tuple he | mutBorrow he | shrBorrow he | box he | adt he
      | fnPtr he => cases he
  | bot hv hw hc =>
      subst hv; subst hw
      intro Γ h'
      cases h' with
      | lit he | var he | tuple he | mutBorrow he | shrBorrow he | box he | adt he | cons he
      | fnPtr he => cases he
  | ifThenElse hv hw ha hb iha ihb =>
      subst hv; subst hw
      intro Γ h'
      cases h' with
      | lit he | var he | tuple he | mutBorrow he | shrBorrow he | box he | adt he | cons he
      | fnPtr he => cases he
  | @fnPtr v w n C τs τs' τ τ' hv hw hlen hs h ihs ih =>
      subst hv; subst hw
      intro Γ h'
      obtain ⟨βs, hfr⟩ := Fresh.exists (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
        (Value.fnPtr n C τs' τ').allLifetimes) n
      have hfr_w : Fresh n βs (Γ.lifetimes ∪ (Value.fnPtr n C τs' τ').allLifetimes) :=
        hfr.mono fun x hx => by
          simp only [Finset.mem_union] at hx ⊢
          tauto
      have hfr_v : Fresh n βs (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes) :=
        hfr.mono fun x hx => by
          simp only [Finset.mem_union] at hx ⊢
          tauto
      obtain ⟨hτs', hτ'⟩ := h'.fnPtr_forall hl hfr_w
      exact .fnPtr rfl hfr_v
        (fun k hk => ihs βs hfr.1 k hk (hτs' _ (List.getElem_mem (by omega))))
        (ih βs hfr.1 hτ')

end BorrowCheck.BC

end
