module

public import BorrowCheck.BC.Substitution
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.OpenClose
public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.BC.Proofs.SubstDeclSyntax
public import BorrowCheck.BC.Proofs.Callable

@[expose] public section

/-!
# Occurrence-wise relations on the lifetimes of a type (`Value.LftRel`)

Facts on `Value.LftRel` (used by the pin's re-instantiation of the dead lifetimes,
`LLBCA.ReinstDead`): the related types have the same erasure, the relation is monotone and
commutes with lifetime maps outside the layout annotations, and the lifetimes of the right-hand
side come from the left-hand side or from the image of the relation.
-/

namespace BorrowCheck.BC

theorem LftVar.Rel.mono {R R' : Option Lifetime → Option Lifetime → Prop}
    (hR : ∀ x x', R x x' → R' x x') {α α' : Option LftVar} (h : LftVar.Rel R α α') :
    LftVar.Rel R' α α' := by
  cases h with
  | free x x' h₁ h₂ hr => exact .free x x' h₁ h₂ (hR x x' hr)
  | bound b h₁ h₂ => exact .bound b h₁ h₂

theorem LftVar.Rel.mapFree {R R' : Option Lifetime → Option Lifetime → Prop}
    (g : Option Lifetime → Option Lifetime) (hR : ∀ x x', R x x' → R' (g x) (g x'))
    {α α' : Option LftVar} (h : LftVar.Rel R α α') :
    LftVar.Rel R' (LftVar.mapFree g α) (LftVar.mapFree g α') := by
  cases h with
  | free x x' h₁ h₂ hr =>
      subst h₁ h₂
      exact .free (g x) (g x') (LftVar.mapFree_ofOpt g x) (LftVar.mapFree_ofOpt g x')
        (hR x x' hr)
  | bound b h₁ h₂ =>
      subst h₁ h₂
      exact .bound b rfl rfl

theorem LftVar.Rel.erase {R : Option Lifetime → Option Lifetime → Prop}
    {α α' : Option LftVar} (h : LftVar.Rel R α α') :
    LftVar.mapFree (fun _ => none) α' = LftVar.mapFree (fun _ => none) α := by
  cases h with
  | free x x' h₁ h₂ _ =>
      subst h₁ h₂
      rw [LftVar.mapFree_ofOpt, LftVar.mapFree_ofOpt]
  | bound b h₁ h₂ =>
      subst h₁ h₂
      rfl

theorem LftVar.Rel.freeLifetimes {R : Option Lifetime → Option Lifetime → Prop}
    {P : Lifetime → Prop} (hR : ∀ x x' a, R x x' → x' = some a → x = some a ∨ P a)
    {α α' : Option LftVar} (h : LftVar.Rel R α α') {a : Lifetime}
    (ha : a ∈ LftVar.freeLifetimes α') : a ∈ LftVar.freeLifetimes α ∨ P a := by
  cases h with
  | free x x' h₁ h₂ hr =>
      subst h₁ h₂
      rcases x' with _ | b
      · simp [LftVar.freeLifetimes, LftVar.ofOpt, LftVar.toFree?] at ha
      · simp only [LftVar.freeLifetimes, LftVar.ofOpt, Option.map_some, LftVar.toFree?,
          Option.toList_some, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
          Finset.mem_singleton] at ha
        subst ha
        rcases hR x (some a) a hr rfl with hx | hp
        · subst hx
          left
          simp [LftVar.freeLifetimes, LftVar.ofOpt, LftVar.toFree?]
        · exact Or.inr hp
  | bound b h₁ h₂ =>
      subst h₁ h₂
      simp [LftVar.freeLifetimes, LftVar.toFree?] at ha

theorem LftVarConstraint.Rel.mono {R R' : Option Lifetime → Option Lifetime → Prop}
    (hR : ∀ x x', R x x' → R' x x') {C C' : List LftVarConstraint}
    (h : LftVarConstraint.Rel R C C') : LftVarConstraint.Rel R' C C' := by
  obtain ⟨hlen, h⟩ := h
  exact ⟨hlen, fun i hi => ⟨(h i hi).1.mono hR, (h i hi).2.mono hR⟩⟩

theorem LftVarConstraint.Rel.mapFree {R R' : Option Lifetime → Option Lifetime → Prop}
    (g : Option Lifetime → Option Lifetime) (hR : ∀ x x', R x x' → R' (g x) (g x'))
    {C C' : List LftVarConstraint} (h : LftVarConstraint.Rel R C C') :
    LftVarConstraint.Rel R' (LftVarConstraint.mapFree g C) (LftVarConstraint.mapFree g C') := by
  obtain ⟨hlen, h⟩ := h
  refine ⟨by simp [LftVarConstraint.mapFree, hlen], fun i hi => ?_⟩
  simp only [LftVarConstraint.mapFree, List.length_map] at hi
  simp only [LftVarConstraint.mapFree, List.getElem_map]
  exact ⟨(h i hi).1.mapFree g hR, (h i hi).2.mapFree g hR⟩

theorem LftVarConstraint.Rel.erase {R : Option Lifetime → Option Lifetime → Prop}
    {C C' : List LftVarConstraint} (h : LftVarConstraint.Rel R C C') :
    LftVarConstraint.mapFree (fun _ => none) C' = LftVarConstraint.mapFree (fun _ => none) C := by
  obtain ⟨hlen, h⟩ := h
  refine List.ext_getElem (by simp [LftVarConstraint.mapFree, hlen]) fun i hi hi' => ?_
  simp only [LftVarConstraint.mapFree, List.length_map] at hi'
  simp only [LftVarConstraint.mapFree, List.getElem_map]
  rw [(h i hi').1.erase, (h i hi').2.erase]

theorem LftVarConstraint.Rel.lifetimes {R : Option Lifetime → Option Lifetime → Prop}
    {P : Lifetime → Prop} (hR : ∀ x x' a, R x x' → x' = some a → x = some a ∨ P a)
    {C C' : List LftVarConstraint} (h : LftVarConstraint.Rel R C C') {a : Lifetime}
    (ha : a ∈ LftVarConstraint.lifetimes C') : a ∈ LftVarConstraint.lifetimes C ∨ P a := by
  obtain ⟨hlen, h⟩ := h
  unfold LftVarConstraint.lifetimes at ha ⊢
  have hu := mem_foldl_union (fun c : LftVarConstraint =>
    LftVar.freeLifetimes c.shorter ∪ LftVar.freeLifetimes c.longer)
  simp only [Finset.union_assoc] at ha ⊢
  rcases (hu C' ∅ a).mp ha with ha | ⟨c', hc', ha⟩
  · simp at ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc'
  have hi' : i < C.length := hlen ▸ hi
  have key : a ∈ LftVar.freeLifetimes C[i].shorter ∪ LftVar.freeLifetimes C[i].longer ∨ P a := by
    rcases Finset.mem_union.mp ha with ha | ha
    · rcases (h i hi').1.freeLifetimes hR ha with ha | hp
      · exact Or.inl (Finset.mem_union_left _ ha)
      · exact Or.inr hp
    · rcases (h i hi').2.freeLifetimes hR ha with ha | hp
      · exact Or.inl (Finset.mem_union_right _ ha)
      · exact Or.inr hp
  rcases key with ha | hp
  · exact Or.inl ((hu C ∅ a).mpr (Or.inr ⟨C[i], List.getElem_mem hi', ha⟩))
  · exact Or.inr hp

private theorem list_map_eq_of_rel {f : Value → Value} {τs τs' : List Value}
    (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), f (τs'[i]'(hlen ▸ hi)) = f τs[i]) :
    τs'.map f = τs.map f :=
  List.ext_getElem (by simp [hlen]) fun i hi _ => by
    simp only [List.getElem_map]
    exact h i (by simpa [hlen] using hi)

/-- Related types have the same erasure. -/
theorem Value.LftRel.eraseFree_eq {R : Option Lifetime → Option Lifetime → Prop}
    {τ τ' : Value} (h : Value.LftRel R τ τ') : τ'.eraseFree = τ.eraseFree := by
  induction h with
  | lit l h₁ h₂ => subst h₁ h₂; rfl
  | var a h₁ h₂ => subst h₁ h₂; rfl
  | symbolic s l h₁ h₂ => subst h₁ h₂; rfl
  | tuple h₁ h₂ hlen _ ih =>
      subst h₁ h₂
      simp only [Value.eraseFree, Value.mapOptLifetimes]
      rw [list_map_eq_of_rel hlen ih]
  | mutBorrow h₁ h₂ hα _ _ ihp ihc =>
      subst h₁ h₂
      simp only [Value.eraseFree, Value.mapOptLifetimes] at ihp ihc ⊢
      rw [hα.erase, ihp, ihc]
  | shrBorrow h₁ h₂ hα _ ih =>
      subst h₁ h₂
      simp only [Value.eraseFree, Value.mapOptLifetimes] at ih ⊢
      rw [hα.erase, ih]
  | mutLoan h₁ h₂ hα _ ih =>
      subst h₁ h₂
      simp only [Value.eraseFree, Value.mapOptLifetimes] at ih ⊢
      rw [hα.erase, ih]
  | shrLoan h₁ h₂ hα _ ih =>
      subst h₁ h₂
      simp only [Value.eraseFree, Value.mapOptLifetimes] at ih ⊢
      rw [hα.erase, ih]
  | resBorrow h₁ h₂ hα _ hβ _ ihp ihf =>
      subst h₁ h₂
      simp only [Value.eraseFree, Value.mapOptLifetimes] at ihp ihf ⊢
      rw [hα.erase, hβ.erase, ihp, ihf]
  | resLoan h₁ h₂ hα _ _ hβ _ ihp ihc ihf =>
      subst h₁ h₂
      simp only [Value.eraseFree, Value.mapOptLifetimes] at ihp ihc ihf ⊢
      rw [hα.erase, hβ.erase, ihp, ihc, ihf]
  | box h₁ h₂ _ ih =>
      subst h₁ h₂
      simp only [Value.eraseFree, Value.mapOptLifetimes] at ih ⊢
      rw [ih]
  | bot h₁ h₂ _ ih =>
      subst h₁ h₂
      simp only [Value.eraseFree, Value.mapOptLifetimes] at ih ⊢
      rw [ih]
  | adt h₁ h₂ hlenα hα hlen _ ih =>
      subst h₁ h₂
      simp only [Value.eraseFree, Value.mapOptLifetimes]
      rw [list_map_eq_of_rel hlen ih]
      congr 1
      exact List.ext_getElem (by simp [hlenα]) fun i hi _ => by
        simp only [List.getElem_map]
        exact (hα i (by simpa [hlenα] using hi)).erase
  | cons h₁ h₂ hlen _ hlenυ _ ih ihυ =>
      subst h₁ h₂
      simp only [Value.eraseFree, Value.mapOptLifetimes]
      rw [list_map_eq_of_rel hlen ih, list_map_eq_of_rel hlenυ ihυ]
  | fnPtr h₁ h₂ hC hlen _ _ ih iho =>
      subst h₁ h₂
      simp only [Value.eraseFree, Value.mapOptLifetimes] at iho ⊢
      rw [hC.erase, list_map_eq_of_rel hlen ih, iho]
  | ifThenElse h₁ h₂ _ _ ih₀ ih₁ =>
      subst h₁ h₂
      simp only [Value.eraseFree, Value.mapOptLifetimes] at ih₀ ih₁ ⊢
      rw [ih₀, ih₁]

/-- `Value.LftRel` is monotone in the relation. -/
theorem Value.LftRel.mono {R R' : Option Lifetime → Option Lifetime → Prop}
    (hR : ∀ x x', R x x' → R' x x') {τ τ' : Value} (h : Value.LftRel R τ τ') :
    Value.LftRel R' τ τ' := by
  induction h with
  | lit l h₁ h₂ => exact .lit l h₁ h₂
  | var a h₁ h₂ => exact .var a h₁ h₂
  | symbolic s l h₁ h₂ => exact .symbolic s l h₁ h₂
  | tuple h₁ h₂ hlen _ ih => exact .tuple h₁ h₂ hlen ih
  | mutBorrow h₁ h₂ hα _ _ ihp ihc => exact .mutBorrow h₁ h₂ (hα.mono hR) ihp ihc
  | shrBorrow h₁ h₂ hα _ ih => exact .shrBorrow h₁ h₂ (hα.mono hR) ih
  | mutLoan h₁ h₂ hα _ ih => exact .mutLoan h₁ h₂ (hα.mono hR) ih
  | shrLoan h₁ h₂ hα _ ih => exact .shrLoan h₁ h₂ (hα.mono hR) ih
  | resBorrow h₁ h₂ hα _ hβ _ ihp ihf =>
      exact .resBorrow h₁ h₂ (hα.mono hR) ihp (hβ.mono hR) ihf
  | resLoan h₁ h₂ hα _ _ hβ _ ihp ihc ihf =>
      exact .resLoan h₁ h₂ (hα.mono hR) ihp ihc (hβ.mono hR) ihf
  | box h₁ h₂ _ ih => exact .box h₁ h₂ ih
  | bot h₁ h₂ _ ih => exact .bot h₁ h₂ ih
  | adt h₁ h₂ hlenα hα hlen _ ih =>
      exact .adt h₁ h₂ hlenα (fun i hi => (hα i hi).mono hR) hlen ih
  | cons h₁ h₂ hlen _ hlenυ _ ih ihυ => exact .cons h₁ h₂ hlen ih hlenυ ihυ
  | fnPtr h₁ h₂ hC hlen _ _ ih iho => exact .fnPtr h₁ h₂ (hC.mono hR) hlen ih iho
  | ifThenElse h₁ h₂ _ _ ih₀ ih₁ => exact .ifThenElse h₁ h₂ ih₀ ih₁

/-- A lifetime map applied outside the layout annotations on both sides keeps the relation,
    when it maps related lifetimes to related lifetimes (the unchanged layout annotations
    being related by the weaker relation too). -/
theorem Value.LftRel.mapNoLayout {R R' : Option Lifetime → Option Lifetime → Prop}
    (g : Option Lifetime → Option Lifetime) (hg : ∀ x x', R x x' → R' (g x) (g x'))
    (hR : ∀ x x', R x x' → R' x x') {τ τ' : Value} (h : Value.LftRel R τ τ') :
    Value.LftRel R' (τ.mapOptLifetimesNoLayout g) (τ'.mapOptLifetimesNoLayout g) := by
  induction h with
  | lit l h₁ h₂ => subst h₁ h₂; simp only [Value.mapOptLifetimesNoLayout]; exact .lit l rfl rfl
  | var a h₁ h₂ => subst h₁ h₂; simp only [Value.mapOptLifetimesNoLayout]; exact .var a rfl rfl
  | symbolic s l h₁ h₂ => subst h₁ h₂; simp only [Value.mapOptLifetimesNoLayout]; exact .symbolic s l rfl rfl
  | tuple h₁ h₂ hlen _ ih =>
      subst h₁ h₂
      rw [Value.mapOptLifetimesNoLayout, Value.mapOptLifetimesNoLayout]
      exact .tuple rfl rfl (by simp [hlen]) fun i hi => by
        simp only [List.getElem_map]
        exact ih i (by simpa using hi)
  | mutBorrow h₁ h₂ hα _ _ ihp ihc =>
      subst h₁ h₂
      rw [Value.mapOptLifetimesNoLayout, Value.mapOptLifetimesNoLayout]
      exact .mutBorrow rfl rfl (hα.mapFree g hg) ihp ihc
  | shrBorrow h₁ h₂ hα _ ih =>
      subst h₁ h₂
      rw [Value.mapOptLifetimesNoLayout, Value.mapOptLifetimesNoLayout]
      exact .shrBorrow rfl rfl (hα.mapFree g hg) ih
  | mutLoan h₁ h₂ hα _ ih =>
      subst h₁ h₂
      rw [Value.mapOptLifetimesNoLayout, Value.mapOptLifetimesNoLayout]
      exact .mutLoan rfl rfl (hα.mapFree g hg) ih
  | shrLoan h₁ h₂ hα _ ih =>
      subst h₁ h₂
      rw [Value.mapOptLifetimesNoLayout, Value.mapOptLifetimesNoLayout]
      exact .shrLoan rfl rfl (hα.mapFree g hg) ih
  | resBorrow h₁ h₂ hα _ hβ _ ihp ihf =>
      subst h₁ h₂
      rw [Value.mapOptLifetimesNoLayout, Value.mapOptLifetimesNoLayout]
      exact .resBorrow rfl rfl (hα.mapFree g hg) ihp (hβ.mapFree g hg) ihf
  | resLoan h₁ h₂ hα _ _ hβ _ ihp ihc ihf =>
      subst h₁ h₂
      rw [Value.mapOptLifetimesNoLayout, Value.mapOptLifetimesNoLayout]
      exact .resLoan rfl rfl (hα.mapFree g hg) ihp ihc (hβ.mapFree g hg) ihf
  | box h₁ h₂ _ ih =>
      subst h₁ h₂
      rw [Value.mapOptLifetimesNoLayout, Value.mapOptLifetimesNoLayout]
      exact .box rfl rfl ih
  | bot h₁ h₂ h₀ _ =>
      subst h₁ h₂
      rw [Value.mapOptLifetimesNoLayout, Value.mapOptLifetimesNoLayout]
      exact .bot rfl rfl (h₀.mono hR)
  | adt h₁ h₂ hlenα hα hlen _ ih =>
      subst h₁ h₂
      rw [Value.mapOptLifetimesNoLayout, Value.mapOptLifetimesNoLayout]
      refine .adt rfl rfl (by simp [hlenα]) (fun i hi => ?_) (by simp [hlen]) fun i hi => ?_
      · simp only [List.getElem_map]
        exact (hα i (by simpa using hi)).mapFree g hg
      · simp only [List.getElem_map]
        exact ih i (by simpa using hi)
  | cons h₁ h₂ hlen hτs hlenυ _ _ ihυ =>
      subst h₁ h₂
      rw [Value.mapOptLifetimesNoLayout, Value.mapOptLifetimesNoLayout]
      refine .cons rfl rfl hlen (fun i hi => (hτs i hi).mono hR) (by simp [hlenυ])
        fun i hi => ?_
      simp only [List.getElem_map]
      exact ihυ i (by simpa using hi)
  | fnPtr h₁ h₂ hC hlen _ _ ih iho =>
      subst h₁ h₂
      rw [Value.mapOptLifetimesNoLayout, Value.mapOptLifetimesNoLayout]
      refine .fnPtr rfl rfl (hC.mapFree g hg) (by simp [hlen]) (fun i hi => ?_) iho
      simp only [List.getElem_map]
      exact ih i (by simpa using hi)
  | ifThenElse h₁ h₂ _ _ ih₀ ih₁ =>
      subst h₁ h₂
      rw [Value.mapOptLifetimesNoLayout, Value.mapOptLifetimesNoLayout]
      exact .ifThenElse rfl rfl ih₀ ih₁

/-- A lifetime map applied everywhere on both sides keeps the relation, when it maps related
    lifetimes to related lifetimes. -/
theorem Value.LftRel.mapOpt {R R' : Option Lifetime → Option Lifetime → Prop}
    (g : Option Lifetime → Option Lifetime) (hg : ∀ x x', R x x' → R' (g x) (g x'))
    {τ τ' : Value} (h : Value.LftRel R τ τ') :
    Value.LftRel R' (τ.mapOptLifetimes g) (τ'.mapOptLifetimes g) := by
  induction h with
  | lit l h₁ h₂ => subst h₁ h₂; simp only [Value.mapOptLifetimes]; exact .lit l rfl rfl
  | var a h₁ h₂ => subst h₁ h₂; simp only [Value.mapOptLifetimes]; exact .var a rfl rfl
  | symbolic s l h₁ h₂ => subst h₁ h₂; simp only [Value.mapOptLifetimes]; exact .symbolic s l rfl rfl
  | tuple h₁ h₂ hlen _ ih =>
      subst h₁ h₂
      rw [Value.mapOptLifetimes, Value.mapOptLifetimes]
      exact .tuple rfl rfl (by simp [hlen]) fun i hi => by
        simp only [List.getElem_map]
        exact ih i (by simpa using hi)
  | mutBorrow h₁ h₂ hα _ _ ihp ihc =>
      subst h₁ h₂
      rw [Value.mapOptLifetimes, Value.mapOptLifetimes]
      exact .mutBorrow rfl rfl (hα.mapFree g hg) ihp ihc
  | shrBorrow h₁ h₂ hα _ ih =>
      subst h₁ h₂
      rw [Value.mapOptLifetimes, Value.mapOptLifetimes]
      exact .shrBorrow rfl rfl (hα.mapFree g hg) ih
  | mutLoan h₁ h₂ hα _ ih =>
      subst h₁ h₂
      rw [Value.mapOptLifetimes, Value.mapOptLifetimes]
      exact .mutLoan rfl rfl (hα.mapFree g hg) ih
  | shrLoan h₁ h₂ hα _ ih =>
      subst h₁ h₂
      rw [Value.mapOptLifetimes, Value.mapOptLifetimes]
      exact .shrLoan rfl rfl (hα.mapFree g hg) ih
  | resBorrow h₁ h₂ hα _ hβ _ ihp ihf =>
      subst h₁ h₂
      rw [Value.mapOptLifetimes, Value.mapOptLifetimes]
      exact .resBorrow rfl rfl (hα.mapFree g hg) ihp (hβ.mapFree g hg) ihf
  | resLoan h₁ h₂ hα _ _ hβ _ ihp ihc ihf =>
      subst h₁ h₂
      rw [Value.mapOptLifetimes, Value.mapOptLifetimes]
      exact .resLoan rfl rfl (hα.mapFree g hg) ihp ihc (hβ.mapFree g hg) ihf
  | box h₁ h₂ _ ih =>
      subst h₁ h₂
      rw [Value.mapOptLifetimes, Value.mapOptLifetimes]
      exact .box rfl rfl ih
  | bot h₁ h₂ _ ih =>
      subst h₁ h₂
      rw [Value.mapOptLifetimes, Value.mapOptLifetimes]
      exact .bot rfl rfl ih
  | adt h₁ h₂ hlenα hα hlen _ ih =>
      subst h₁ h₂
      rw [Value.mapOptLifetimes, Value.mapOptLifetimes]
      refine .adt rfl rfl (by simp [hlenα]) (fun i hi => ?_) (by simp [hlen]) fun i hi => ?_
      · simp only [List.getElem_map]
        exact (hα i (by simpa using hi)).mapFree g hg
      · simp only [List.getElem_map]
        exact ih i (by simpa using hi)
  | cons h₁ h₂ hlen _ hlenυ _ ih ihυ =>
      subst h₁ h₂
      rw [Value.mapOptLifetimes, Value.mapOptLifetimes]
      refine .cons rfl rfl (by simp [hlen]) (fun i hi => ?_) (by simp [hlenυ]) fun i hi => ?_
      · simp only [List.getElem_map]
        exact ih i (by simpa using hi)
      · simp only [List.getElem_map]
        exact ihυ i (by simpa using hi)
  | fnPtr h₁ h₂ hC hlen _ _ ih iho =>
      subst h₁ h₂
      rw [Value.mapOptLifetimes, Value.mapOptLifetimes]
      refine .fnPtr rfl rfl (hC.mapFree g hg) (by simp [hlen]) (fun i hi => ?_) iho
      simp only [List.getElem_map]
      exact ih i (by simpa using hi)
  | ifThenElse h₁ h₂ _ _ ih₀ ih₁ =>
      subst h₁ h₂
      rw [Value.mapOptLifetimes, Value.mapOptLifetimes]
      exact .ifThenElse rfl rfl ih₀ ih₁

private theorem foldl_rel {τs τs' : List Value} {P : Lifetime → Prop} {a : Lifetime}
    (hlen : τs.length = τs'.length)
    (ih : ∀ i (hi : i < τs.length), a ∈ (τs'[i]'(hlen ▸ hi)).allLifetimes →
      a ∈ τs[i].allLifetimes ∨ P a)
    (ha : a ∈ τs'.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅) :
    a ∈ τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ ∨ P a := by
  rcases Values.mem_foldl_allLifetimes_iff.mp ha with ha | ⟨τ', hτ', ha⟩
  · simp at ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ'
  rcases ih i (hlen ▸ hi) ha with ha | hp
  · exact Or.inl (Values.mem_foldl_allLifetimes_iff.mpr
      (Or.inr ⟨_, List.getElem_mem (hlen ▸ hi), ha⟩))
  · exact Or.inr hp

/-- The lifetimes of the right-hand side of a relation come from the left-hand side, or from
    the image of the relation. -/
theorem Value.LftRel.allLifetimes {R : Option Lifetime → Option Lifetime → Prop}
    {P : Lifetime → Prop} (hR : ∀ x x' a, R x x' → x' = some a → x = some a ∨ P a)
    {τ τ' : Value} (h : Value.LftRel R τ τ') {a : Lifetime} (ha : a ∈ τ'.allLifetimes) :
    a ∈ τ.allLifetimes ∨ P a := by
  induction h with
  | lit l h₁ h₂ => subst h₁ h₂; simp [Value.allLifetimes] at ha
  | var _ h₁ h₂ => subst h₁ h₂; simp [Value.allLifetimes] at ha
  | symbolic _ _ h₁ h₂ => subst h₁ h₂; simp [Value.allLifetimes] at ha
  | tuple h₁ h₂ hlen _ ih =>
      subst h₁ h₂
      simp only [Value.allLifetimes] at ha ⊢
      exact foldl_rel hlen ih ha
  | mutBorrow h₁ h₂ hα _ _ ihp ihc =>
      subst h₁ h₂
      simp only [Value.allLifetimes, Finset.mem_union] at ha ⊢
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
      simp only [Value.allLifetimes, Finset.mem_union] at ha ⊢
      rcases ha with ha | ha
      · rcases hα.freeLifetimes hR ha with ha | hp
        · exact Or.inl (Or.inl ha)
        · exact Or.inr hp
      · rcases ih ha with ha | hp
        · exact Or.inl (Or.inr ha)
        · exact Or.inr hp
  | mutLoan h₁ h₂ hα _ ih =>
      subst h₁ h₂
      simp only [Value.allLifetimes, Finset.mem_union] at ha ⊢
      rcases ha with ha | ha
      · rcases hα.freeLifetimes hR ha with ha | hp
        · exact Or.inl (Or.inl ha)
        · exact Or.inr hp
      · rcases ih ha with ha | hp
        · exact Or.inl (Or.inr ha)
        · exact Or.inr hp
  | shrLoan h₁ h₂ hα _ ih =>
      subst h₁ h₂
      simp only [Value.allLifetimes, Finset.mem_union] at ha ⊢
      rcases ha with ha | ha
      · rcases hα.freeLifetimes hR ha with ha | hp
        · exact Or.inl (Or.inl ha)
        · exact Or.inr hp
      · rcases ih ha with ha | hp
        · exact Or.inl (Or.inr ha)
        · exact Or.inr hp
  | resBorrow h₁ h₂ hα _ hβ _ ihp ihf =>
      subst h₁ h₂
      simp only [Value.allLifetimes, Finset.mem_union] at ha ⊢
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
      simp only [Value.allLifetimes, Finset.mem_union] at ha ⊢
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
      simpa only [Value.allLifetimes] using ih (by simpa only [Value.allLifetimes] using ha)
  | bot h₁ h₂ _ ih =>
      subst h₁ h₂
      simpa only [Value.allLifetimes] using ih (by simpa only [Value.allLifetimes] using ha)
  | adt h₁ h₂ hlenα hα hlen _ ih =>
      subst h₁ h₂
      simp only [Value.allLifetimes, Finset.mem_union] at ha ⊢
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
      · rcases foldl_rel hlen ih ha with ha | hp
        · exact Or.inl (Or.inr ha)
        · exact Or.inr hp
  | cons h₁ h₂ hlen _ hlenυ _ ih ihυ =>
      subst h₁ h₂
      simp only [Value.allLifetimes, Finset.mem_union] at ha ⊢
      rcases ha with ha | ha
      · rcases foldl_rel hlen ih ha with ha | hp
        · exact Or.inl (Or.inl ha)
        · exact Or.inr hp
      · rcases foldl_rel hlenυ ihυ ha with ha | hp
        · exact Or.inl (Or.inr ha)
        · exact Or.inr hp
  | fnPtr h₁ h₂ hC hlen _ _ ih iho =>
      subst h₁ h₂
      simp only [Value.allLifetimes, Finset.mem_union] at ha ⊢
      rcases ha with (ha | ha) | ha
      · rcases hC.lifetimes hR ha with ha | hp
        · exact Or.inl (Or.inl (Or.inl ha))
        · exact Or.inr hp
      · rcases foldl_rel hlen ih ha with ha | hp
        · exact Or.inl (Or.inl (Or.inr ha))
        · exact Or.inr hp
      · rcases iho ha with ha | hp
        · exact Or.inl (Or.inr ha)
        · exact Or.inr hp
  | ifThenElse h₁ h₂ _ _ ih₀ ih₁ =>
      subst h₁ h₂
      simp only [Value.allLifetimes, Finset.mem_union] at ha ⊢
      rcases ha with ha | ha
      · rcases ih₀ ha with ha | hp
        · exact Or.inl (Or.inl ha)
        · exact Or.inr hp
      · rcases ih₁ ha with ha | hp
        · exact Or.inl (Or.inr ha)
        · exact Or.inr hp

/-- Related types have the same well-formedness. -/
theorem Value.LftRel.wellFormed {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {R : Option Lifetime → Option Lifetime → Prop} {τ τ' : Value} (h : Value.LftRel R τ τ')
    (hw : τ.WellFormed D Δ) : τ'.WellFormed D Δ :=
  hw.of_eraseFree hD h.eraseFree_eq

/-- Related types have the same shape. -/
theorem Value.LftRel.shape_eq {R : Option Lifetime → Option Lifetime → Prop} {τ τ' : Value}
    (h : Value.LftRel R τ τ') : τ'.shape = τ.shape := by
  rw [← Value.shape_mapOptLifetimes (fun _ => none) τ',
    ← Value.shape_mapOptLifetimes (fun _ => none) τ]
  exact congrArg Value.shape h.eraseFree_eq

/-- Related types have the same symbols. -/
theorem Value.LftRel.symbols_eq {R : Option Lifetime → Option Lifetime → Prop} {τ τ' : Value}
    (h : Value.LftRel R τ τ') : τ'.symbols = τ.symbols := by
  rw [← Value.symbols_mapOptLifetimes (fun _ => none) τ',
    ← Value.symbols_mapOptLifetimes (fun _ => none) τ]
  exact congrArg Value.symbols h.eraseFree_eq

theorem LftVar.Rel.refl {R : Option Lifetime → Option Lifetime → Prop} (hR : ∀ x, R x x) :
    ∀ α : Option LftVar, LftVar.Rel R α α
  | none => .free none none rfl rfl (hR none)
  | some (.free a) => .free (some a) (some a) rfl rfl (hR (some a))
  | some (.bound b) => .bound b rfl rfl

/-- A reflexive relation relates every type to itself. -/
theorem Value.LftRel.refl {R : Option Lifetime → Option Lifetime → Prop} (hR : ∀ x, R x x)
    (τ : Value) : Value.LftRel R τ τ := by
  induction τ using Value.induct with
  | lit l => exact .lit l rfl rfl
  | var a => exact .var a rfl rfl
  | symbolic s l => exact .symbolic s l rfl rfl
  | tuple vs ih => exact .tuple rfl rfl rfl fun i hi => ih _ (List.getElem_mem hi)
  | mutBorrow α p c ihp ihc => exact .mutBorrow rfl rfl (LftVar.Rel.refl hR α) ihp ihc
  | shrBorrow α τ ih => exact .shrBorrow rfl rfl (LftVar.Rel.refl hR α) ih
  | mutLoan α τ ih => exact .mutLoan rfl rfl (LftVar.Rel.refl hR α) ih
  | shrLoan α τ ih => exact .shrLoan rfl rfl (LftVar.Rel.refl hR α) ih
  | resLoan α p c β f ihp ihc ihf =>
      exact .resLoan rfl rfl (LftVar.Rel.refl hR α) ihp ihc (LftVar.Rel.refl hR β) ihf
  | resBorrow α p β f ihp ihf =>
      exact .resBorrow rfl rfl (LftVar.Rel.refl hR α) ihp (LftVar.Rel.refl hR β) ihf
  | box τ ih => exact .box rfl rfl ih
  | bot τ ih => exact .bot rfl rfl ih
  | adt T αs vs ih =>
      exact .adt rfl rfl rfl (fun i _ => LftVar.Rel.refl hR _) rfl
        fun i hi => ih _ (List.getElem_mem hi)
  | cons T n vs us ihv ihu =>
      exact .cons rfl rfl rfl (fun i hi => ihv _ (List.getElem_mem hi)) rfl
        fun i hi => ihu _ (List.getElem_mem hi)
  | fnPtr n C vs τ ihs ih =>
      exact .fnPtr rfl rfl ⟨rfl, fun i _ => ⟨LftVar.Rel.refl hR _, LftVar.Rel.refl hR _⟩⟩ rfl
        (fun i hi => ihs _ (List.getElem_mem hi)) ih
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => exact .ifThenElse rfl rfl ih₀ ih₁

end BorrowCheck.BC

end
