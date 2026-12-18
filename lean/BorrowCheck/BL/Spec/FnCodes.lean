module

public import BorrowCheck.BL.Spec.FnCode
public import BorrowCheck.BC.Proofs.SubstDeclSyntax
public import BorrowCheck.BC.Proofs.FullLifetimes

@[expose] public section

set_option linter.unusedSectionVars false

/-! The codes of type variables in pointer types, syntactically: a type read through codes for its variables (a
    skeleton and atoms per variable). `skelIn` substitutes the code skeletons and erases the free lifetimes;
    `atomsIn` lists the slots, read by `f`, a variable's atoms spliced where it stands. Both commute with BC's
    substitutions. -/

namespace BorrowCheck.BC

/-- **Codes commute with substitution (skeletons).** -/
theorem Ty.skelIn_subst (sk : String → Ty) (σ : Subst) (τ : Ty) :
    (τ.subst σ).skelIn sk = τ.skelIn fun a => (σ.tyVars a).skelIn sk := by
  exact Ty.subst_comp τ σ _ _ (fun α => by rcases σ.lftVars α <;> rfl) fun _ => rfl

section Atoms
variable {X : Type*} {f : Option Lifetime → X} {va : String → List X}

theorem LftVar.slot_shift (c : Nat) : ∀ α : Option LftVar, LftVar.slot (α.map (LftVar.shift c)) = LftVar.slot α
  | none => rfl
  | some (.free _) => rfl
  | some (.bound ⟨d, i⟩) => by simp only [Option.map_some, LftVar.shift]; split <;> rfl

theorem LftVarConstraint.slots_shift (c : Nat) (C : List LftVarConstraint) :
    LftVarConstraint.slots (LftVarConstraint.shift c C) = LftVarConstraint.slots C := by
  simp [LftVarConstraint.slots, LftVarConstraint.shift, List.flatMap_map, LftVar.slot_shift]

/-- Shifting the bound lifetimes changes no slot. -/
theorem Ty.atomsIn_shiftLft : ∀ (τ : Ty) (c : Nat), (τ.shiftLft c).atomsIn f va = τ.atomsIn f va := by
  intro τ
  induction τ using Ty.induct with
  | lit | var | symbolic => intro c; simp [Ty.shiftLft, Ty.atomsIn]
  | tuple τs ih =>
    intro c; simp only [Ty.shiftLft, Ty.atomsIn, Tys.atomsIn_eq, List.flatMap_map]
    exact List.flatMap_congr fun τ h => ih τ h c
  | mutBorrow α p q ihp ihq => intro c; simp only [Ty.shiftLft, Ty.atomsIn, LftVar.slot_shift, ihp, ihq]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
    intro c; simp only [Ty.shiftLft, Ty.atomsIn, LftVar.slot_shift, ih]
  | box τ ih => intro c; simp only [Ty.shiftLft, Ty.atomsIn, ih]
  | bot τ _ => intro c; simp only [Ty.shiftLft, Ty.atomsIn]
  | resLoan α p q β r ihp ihq ihr => intro c; simp only [Ty.shiftLft, Ty.atomsIn, LftVar.slot_shift, ihp, ihq, ihr]
  | resBorrow α p β r ihp ihr => intro c; simp only [Ty.shiftLft, Ty.atomsIn, LftVar.slot_shift, ihp, ihr]
  | adt T αs τs ih =>
    intro c; simp only [Ty.shiftLft, Ty.atomsIn, Tys.atomsIn_eq, List.flatMap_map, LftVar.slot_shift]
    rw [List.flatMap_congr fun τ h => ih τ h c]
  | cons T n τs υs _ ihυ =>
    intro c; simp only [Ty.shiftLft, Ty.atomsIn, Tys.atomsIn_eq, List.flatMap_map]
    rw [List.flatMap_congr fun τ h => ihυ τ h c]
  | fnPtr n C τs τ ihs ih =>
    intro c; simp only [Ty.shiftLft, Ty.atomsIn, Tys.atomsIn_eq, List.flatMap_map, LftVarConstraint.slots_shift, ih]
    rw [List.flatMap_congr fun τ h => ihs τ h (c + 1)]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => intro c; simp only [Ty.shiftLft, Ty.atomsIn, ih₀, ih₁]
  | variants T τs V _ ihV =>
    intro c
    rw [Ty.shiftLft_variants]
    simp only [Ty.atomsIn, Variants.atomsIn_eq, List.flatMap_map]
    refine List.flatMap_congr fun υs? hmem => ?_
    cases υs? with
    | none => rfl
    | some υs =>
        simp only [Option.map_some, Option.getD_some, List.flatMap_map]
        exact List.flatMap_congr fun υ hυ => ihV υs hmem υ hυ c

theorem LftVar.slot_subst (σ : Subst) :
    ∀ α : Option LftVar, (LftVar.slot (LftVar.subst σ α)).map f = (LftVar.slot α).map fun x => f (x.bind σ.lftVars)
  | none => rfl
  | some (.bound _) => rfl
  | some (.free α) => by simp only [LftVar.subst, LftVar.slot_ofOpt]; rfl

theorem LftVarConstraint.slots_subst (σ : Subst) (C : List LftVarConstraint) :
    (LftVarConstraint.slots (C.map fun c => ⟨LftVar.subst σ c.shorter, LftVar.subst σ c.longer⟩)).map f =
      (LftVarConstraint.slots C).map fun x => f (x.bind σ.lftVars) := by
  simp only [LftVarConstraint.slots, List.flatMap_map, List.map_flatMap, List.map_append, LftVar.slot_subst]

/-- **Codes commute with substitution (atoms).** The variables of `τ` read through the substituted types. -/
theorem Ty.atomsIn_subst : ∀ (τ : Ty) (σ : Subst),
    (τ.subst σ).atomsIn f va = τ.atomsIn (fun x => f (x.bind σ.lftVars)) (fun a => (σ.tyVars a).atomsIn f va) := by
  intro τ
  induction τ using Ty.induct with
  | lit | symbolic => intro σ; simp [Ty.subst, Ty.atomsIn]
  | var a => intro σ; simp [Ty.subst, Ty.atomsIn]
  | tuple τs ih =>
    intro σ; simp only [Ty.subst, Ty.atomsIn, Tys.atomsIn_eq, List.flatMap_map]
    exact List.flatMap_congr fun τ h => ih τ h σ
  | mutBorrow α p q ihp ihq => intro σ; simp only [Ty.subst, Ty.atomsIn, LftVar.slot_subst, ihp, ihq]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
    intro σ; simp only [Ty.subst, Ty.atomsIn, LftVar.slot_subst, ih]
  | box τ ih => intro σ; simp only [Ty.subst, Ty.atomsIn, ih]
  | bot τ _ => intro σ; simp only [Ty.subst, Ty.atomsIn]
  | resLoan α p q β r ihp ihq ihr => intro σ; simp only [Ty.subst, Ty.atomsIn, LftVar.slot_subst, ihp, ihq, ihr]
  | resBorrow α p β r ihp ihr => intro σ; simp only [Ty.subst, Ty.atomsIn, LftVar.slot_subst, ihp, ihr]
  | adt T αs τs ih =>
    intro σ
    simp only [Ty.subst, Ty.atomsIn, Tys.atomsIn_eq, List.flatMap_map, List.map_flatMap, LftVar.slot_subst]
    rw [List.flatMap_congr fun τ h => ih τ h σ]
  | cons T n τs υs _ ihυ =>
    intro σ; simp only [Ty.subst, Ty.atomsIn, Tys.atomsIn_eq, List.flatMap_map]
    rw [List.flatMap_congr fun τ h => ihυ τ h σ]
  | fnPtr n C τs τ ihs ih =>
    intro σ
    simp only [Ty.subst, Ty.atomsIn, Tys.atomsIn_eq, List.flatMap_map, LftVarConstraint.slots_subst, ih]
    rw [List.flatMap_congr fun τ h => ihs τ h σ.shift]
    simp only [Subst.shift, Ty.atomsIn_shiftLft]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => intro σ; simp only [Ty.subst, Ty.atomsIn, ih₀, ih₁]
  | variants T τs V _ ihV =>
    intro σ
    rw [Ty.subst_variants]
    simp only [Ty.atomsIn, Variants.atomsIn_eq, List.flatMap_map]
    refine List.flatMap_congr fun υs? hmem => ?_
    cases υs? with
    | none => rfl
    | some υs =>
        simp only [Option.map_some, Option.getD_some, List.flatMap_map]
        exact List.flatMap_congr fun υ hυ => ihV υs hmem υ hυ σ

theorem LftVar.mem_freeLifetimes_of_slot {α : Option LftVar} {x : Lifetime} (h : some x ∈ LftVar.slot α) :
    x ∈ LftVar.freeLifetimes α := by
  rcases α with _ | (y | b)
  · simp [LftVar.slot, LftVar.toFree?] at h
  · simp only [LftVar.slot, LftVar.toFree?, List.mem_singleton, Option.some.injEq] at h
    subst h; simp [LftVar.freeLifetimes, LftVar.toFree?]
  · simp [LftVar.slot] at h

/-- The names in the slots of a type are among its full lifetimes. -/
private theorem Tys.mem_foldl_lifetimes' {τs : List Ty} {a : Lifetime} {τ : Ty} (hτ : τ ∈ τs)
    (ha : a ∈ τ.lifetimes) : a ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ :=
  Tys.mem_foldl_union_iff.2 (.inr ⟨τ, hτ, ha⟩)

/-- A named slot is a free lifetime outside the annotations. -/
theorem Ty.mem_lifetimes_of_slot : ∀ (τ : Ty) {x : Lifetime}, some x ∈ τ.slots → x ∈ τ.lifetimes := by
  apply Ty.induct
  case lit => intros; simp_all [Ty.slots]
  case var => intros; simp_all [Ty.slots]
  case symbolic => intros; simp_all [Ty.slots]
  case bot => intros; simp_all [Ty.slots]
  case mutBorrow =>
    intro α _ _ ih₁ ih₂ x h
    simp only [Ty.slots, List.mem_append] at h
    simp only [Ty.lifetimes, Finset.mem_union]
    rcases h with (h | h) | h
    exacts [.inl (.inl (LftVar.mem_freeLifetimes_of_slot h)), .inl (.inr (ih₁ h)), .inr (ih₂ h)]
  case mutLoan | shrBorrow | shrLoan =>
    intro α _ ih x h
    simp only [Ty.slots, List.mem_append] at h
    simp only [Ty.lifetimes, Finset.mem_union]
    rcases h with h | h
    exacts [.inl (LftVar.mem_freeLifetimes_of_slot h), .inr (ih h)]
  case box => intro _ ih x h; simp only [Ty.slots] at h; simp only [Ty.lifetimes]; exact ih h
  case resBorrow =>
    intro α _ β _ ih₁ ih₂ x h
    simp only [Ty.slots, List.mem_append] at h
    simp only [Ty.lifetimes, Finset.mem_union]
    rcases h with ((h | h) | h) | h
    exacts [.inl (.inl (.inl (LftVar.mem_freeLifetimes_of_slot h))), .inl (.inl (.inr (ih₁ h))),
      .inl (.inr (LftVar.mem_freeLifetimes_of_slot h)), .inr (ih₂ h)]
  case resLoan =>
    intro α _ _ β _ ih₁ ih₂ ih₃ x h
    simp only [Ty.slots, List.mem_append] at h
    simp only [Ty.lifetimes, Finset.mem_union]
    rcases h with (((h | h) | h) | h) | h
    exacts [.inl (.inl (.inl (.inl (LftVar.mem_freeLifetimes_of_slot h)))), .inl (.inl (.inl (.inr (ih₁ h)))),
      .inl (.inl (.inr (ih₂ h))), .inl (.inr (LftVar.mem_freeLifetimes_of_slot h)), .inr (ih₃ h)]
  case ifThenElse =>
    intro _ _ _ ih₁ ih₂ x h
    simp only [Ty.slots, List.mem_append] at h
    simp only [Ty.lifetimes, Finset.mem_union]
    rcases h with h | h
    exacts [.inl (ih₁ h), .inr (ih₂ h)]
  case tuple =>
    intro τs ih x h
    simp only [Ty.slots, Tys.slots_eq, List.mem_flatMap] at h
    obtain ⟨τ, hτ, h⟩ := h
    simp only [Ty.lifetimes]
    exact Tys.mem_foldl_lifetimes' hτ (ih τ hτ h)
  case adt =>
    intro _ αs τs ih x h
    simp only [Ty.slots, Tys.slots_eq, List.mem_append, List.mem_flatMap] at h
    simp only [Ty.lifetimes, Finset.mem_union]
    rcases h with ⟨α, hα, h⟩ | ⟨τ, hτ, h⟩
    · have := LftVar.mem_freeLifetimes_of_slot h
      simp only [LftVar.freeLifetimes, List.mem_toFinset] at this
      exact .inl (List.mem_toFinset.2 (List.mem_flatMap.2 ⟨α, hα, this⟩))
    · exact .inr (Tys.mem_foldl_lifetimes' hτ (ih τ hτ h))
  case cons =>
    intro _ _ _ υs _ ih₂ x h
    simp only [Ty.slots, Tys.slots_eq, List.mem_flatMap] at h
    obtain ⟨τ, hτ, h⟩ := h
    simp only [Ty.lifetimes]
    exact Tys.mem_foldl_lifetimes' hτ (ih₂ τ hτ h)
  case fnPtr =>
    intro _ C τs τ ihs ih x h
    simp only [Ty.slots, Tys.slots_eq, List.mem_append, List.mem_flatMap] at h
    simp only [Ty.lifetimes, Finset.mem_union]
    rcases h with (h | ⟨τ', hτ', h⟩) | h
    · simp only [LftVarConstraint.slots, List.mem_flatMap, List.mem_append] at h
      obtain ⟨c, hc, h | h⟩ := h
      · exact .inl (.inl (LftVarConstraint.mem_lifetimes_iff.2 ⟨c, hc, .inl (LftVar.mem_freeLifetimes_of_slot h)⟩))
      · exact .inl (.inl (LftVarConstraint.mem_lifetimes_iff.2 ⟨c, hc, .inr (LftVar.mem_freeLifetimes_of_slot h)⟩))
    · exact .inl (.inr (Tys.mem_foldl_lifetimes' hτ' (ihs τ' hτ' h)))
    · exact .inr (ih h)
  case variants =>
    intro _ _ V _ ihV x h
    simp only [Ty.slots, Variants.slots_eq, List.mem_flatMap] at h
    obtain ⟨υs?, hυs?, υ, hυ, hx⟩ := h
    cases υs? with
    | none => simp at hυ
    | some υs =>
        simp only [Option.getD_some] at hυ
        exact Ty.mem_lifetimes_variants.mpr ⟨υs, hυs?, υ, hυ, ihV υs hυs? υ hυ hx⟩

/-- The atoms of a type read by `f` depend on `f` at its slots only. -/
theorem Ty.atomsIn_congr_lft {X : Type*} {f g : Option Lifetime → X} (va : String → List X) : ∀ τ : Ty,
    (∀ x ∈ τ.slots, f x = g x) → τ.atomsIn f va = τ.atomsIn g va := by
  apply Ty.induct
  case lit => intros; simp [Ty.atomsIn]
  case var => intros; simp [Ty.atomsIn]
  case symbolic => intros; simp [Ty.atomsIn]
  case bot => intros; simp [Ty.atomsIn]
  case mutBorrow =>
    intro α p q ih₁ ih₂ hs
    simp only [Ty.slots, List.mem_append] at hs
    simp only [Ty.atomsIn, List.map_congr_left fun x h => hs x (.inl (.inl h)),
      ih₁ fun x h => hs x (.inl (.inr h)), ih₂ fun x h => hs x (.inr h)]
  case mutLoan | shrBorrow | shrLoan =>
    intro α τ ih hs
    simp only [Ty.slots, List.mem_append] at hs
    simp only [Ty.atomsIn, List.map_congr_left fun x h => hs x (.inl h), ih fun x h => hs x (.inr h)]
  case box => intro τ ih hs; simp only [Ty.slots] at hs; simp only [Ty.atomsIn, ih hs]
  case resBorrow =>
    intro α p β q ih₁ ih₂ hs
    simp only [Ty.slots, List.mem_append] at hs
    simp only [Ty.atomsIn, List.map_congr_left fun x h => hs x (.inl (.inl (.inl h))),
      List.map_congr_left fun x h => hs x (.inl (.inr h)),
      ih₁ fun x h => hs x (.inl (.inl (.inr h))), ih₂ fun x h => hs x (.inr h)]
  case resLoan =>
    intro α p q β r ih₁ ih₂ ih₃ hs
    simp only [Ty.slots, List.mem_append] at hs
    simp only [Ty.atomsIn, List.map_congr_left fun x h => hs x (.inl (.inl (.inl (.inl h)))),
      List.map_congr_left fun x h => hs x (.inl (.inr h)),
      ih₁ fun x h => hs x (.inl (.inl (.inl (.inr h)))), ih₂ fun x h => hs x (.inl (.inl (.inr h))),
      ih₃ fun x h => hs x (.inr h)]
  case ifThenElse =>
    intro s p q ih₁ ih₂ hs
    simp only [Ty.slots, List.mem_append] at hs
    simp only [Ty.atomsIn, ih₁ fun x h => hs x (.inl h), ih₂ fun x h => hs x (.inr h)]
  case tuple =>
    intro τs ih hs
    simp only [Ty.slots, Tys.slots_eq, List.mem_flatMap] at hs
    simp only [Ty.atomsIn, Tys.atomsIn_eq]
    exact List.flatMap_congr fun τ hτ => ih τ hτ fun x h => hs x ⟨τ, hτ, h⟩
  case adt =>
    intro T αs τs ih hs
    simp only [Ty.slots, Tys.slots_eq, List.mem_append, List.mem_flatMap] at hs
    simp only [Ty.atomsIn, Tys.atomsIn_eq]
    rw [List.map_congr_left fun x h => hs x (.inl (List.mem_flatMap.1 h)),
      List.flatMap_congr fun τ hτ => ih τ hτ fun x h => hs x (.inr ⟨τ, hτ, h⟩)]
  case cons =>
    intro T n τs υs _ ih hs
    simp only [Ty.slots, Tys.slots_eq, List.mem_flatMap] at hs
    simp only [Ty.atomsIn, Tys.atomsIn_eq]
    exact List.flatMap_congr fun τ hτ => ih τ hτ fun x h => hs x ⟨τ, hτ, h⟩
  case fnPtr =>
    intro n C τs τ ihs ih hs
    simp only [Ty.slots, Tys.slots_eq, List.mem_append, List.mem_flatMap] at hs
    simp only [Ty.atomsIn, Tys.atomsIn_eq]
    rw [List.map_congr_left fun x h => hs x (.inl (.inl h)),
      List.flatMap_congr fun τ hτ => ihs τ hτ fun x h => hs x (.inl (.inr ⟨τ, hτ, h⟩)), ih fun x h => hs x (.inr h)]
  case variants =>
    intro _ _ V _ ihV hs
    simp only [Ty.slots, Variants.slots_eq, List.mem_flatMap] at hs
    simp only [Ty.atomsIn, Variants.atomsIn_eq]
    refine List.flatMap_congr fun υs? hmem => ?_
    cases υs? with
    | none => rfl
    | some υs =>
        simp only [Option.getD_some]
        exact List.flatMap_congr fun υ hυ => ihV υs hmem υ hυ fun x hx =>
          hs x ⟨some υs, hmem, υ, hυ, hx⟩


theorem Ty.slots_shiftLft_length : ∀ (τ : Ty) (c : Nat), (τ.shiftLft c).slots.length = τ.slots.length := by
  intro τ c
  have h := Ty.atomsIn_shiftLft (f := fun _ => ()) (va := fun _ => []) τ c
  have e : ∀ τ : Ty, (τ.atomsIn (fun _ => ()) (fun _ => [])).length = τ.slots.length := by
    apply Ty.induct
    case lit | var | symbolic | bot => intros; simp [Ty.atomsIn, Ty.slots]
    case mutBorrow => intro _ _ _ ih₁ ih₂; simp [Ty.atomsIn, Ty.slots, ih₁, ih₂]
    case mutLoan | shrBorrow | shrLoan => intro _ _ ih; simp [Ty.atomsIn, Ty.slots, ih]
    case box => intro _ ih; simp [Ty.atomsIn, Ty.slots, ih]
    case resBorrow => intro _ _ _ _ ih₁ ih₂; simp [Ty.atomsIn, Ty.slots, ih₁, ih₂]
    case resLoan => intro _ _ _ _ _ ih₁ ih₂ ih₃; simp [Ty.atomsIn, Ty.slots, ih₁, ih₂, ih₃]
    case ifThenElse => intro _ _ _ ih₁ ih₂; simp [Ty.atomsIn, Ty.slots, ih₁, ih₂]
    case tuple => intro τs ih; simp [Ty.atomsIn, Ty.slots, List.length_flatMap, List.map_congr_left ih]
    case adt => intro _ _ τs ih; simp [Ty.atomsIn, Ty.slots, List.length_flatMap, List.map_congr_left ih]
    case cons => intro _ _ _ υs _ ih; simp [Ty.atomsIn, Ty.slots, List.length_flatMap, List.map_congr_left ih]
    case fnPtr => intro _ _ τs τ ihs ih; simp [Ty.atomsIn, Ty.slots, List.length_flatMap, List.map_congr_left ihs, ih]
    case variants =>
      intro _ _ V _ ihV
      simp only [Ty.atomsIn, Ty.slots, Variants.atomsIn_eq, Variants.slots_eq, List.length_flatMap]
      refine congrArg List.sum (List.map_congr_left fun υs? hmem => ?_)
      cases υs? with
      | none => rfl
      | some υs =>
          simp only [Option.getD_some]
          exact congrArg List.sum (List.map_congr_left (ihV υs hmem))
  rw [← e, ← e, h]

/-- The atoms of a type read through codes whose atom lists fit their skeletons fit its skeleton. -/
theorem Ty.atomsIn_length_subst {X : Type*} (f : Option Lifetime → X) (va : String → List X) :
    ∀ (τ : Ty) (σ : Subst), (∀ a, (va a).length = (σ.tyVars a).slots.length) →
      (τ.atomsIn f va).length = (τ.subst σ).slots.length := by
  have hα : ∀ (σ : Subst) (α : Option LftVar), (LftVar.slot (LftVar.subst σ α)).length = (LftVar.slot α).length :=
    fun σ α => by
      have := congrArg List.length (LftVar.slot_subst (f := id) σ α)
      simpa using this
  apply Ty.induct
  case lit | symbolic | bot => intros; simp [Ty.atomsIn, Ty.subst, Ty.slots]
  case var => intro a σ h; simpa [Ty.atomsIn, Ty.subst] using h a
  case mutBorrow => intro α _ _ ih₁ ih₂ σ h; simp only [Ty.atomsIn, Ty.subst, Ty.slots, List.length_append, ih₁ σ h, ih₂ σ h, hα, List.length_map]
  case mutLoan | shrBorrow | shrLoan => intro α _ ih σ h; simp only [Ty.atomsIn, Ty.subst, Ty.slots, List.length_append, ih σ h, hα, List.length_map]
  case box => intro _ ih σ h; simp only [Ty.atomsIn, Ty.subst, Ty.slots, ih σ h]
  case resBorrow => intro α _ β _ ih₁ ih₂ σ h; simp only [Ty.atomsIn, Ty.subst, Ty.slots, List.length_append, ih₁ σ h, ih₂ σ h, hα, List.length_map]
  case resLoan =>
    intro α _ _ β _ ih₁ ih₂ ih₃ σ h; simp only [Ty.atomsIn, Ty.subst, Ty.slots, List.length_append, ih₁ σ h, ih₂ σ h, ih₃ σ h, hα, List.length_map]
  case ifThenElse => intro _ _ _ ih₁ ih₂ σ h; simp only [Ty.atomsIn, Ty.subst, Ty.slots, List.length_append, ih₁ σ h, ih₂ σ h]
  case tuple =>
    intro τs ih σ h; simp only [Ty.atomsIn, Ty.subst, Ty.slots, Tys.atomsIn_eq, Tys.slots_eq, List.length_flatMap, List.flatMap_map]
    exact congrArg List.sum (List.map_congr_left fun τ hτ => ih τ hτ σ h)
  case adt =>
    intro _ αs τs ih σ h
    simp only [Ty.atomsIn, Ty.subst, Ty.slots, Tys.atomsIn_eq, Tys.slots_eq, List.length_append, List.length_flatMap,
      List.flatMap_map, List.length_map]
    congr 1
    · exact congrArg List.sum (List.map_congr_left fun α _ => by simp [hα σ α])
    · exact congrArg List.sum (List.map_congr_left fun τ hτ => ih τ hτ σ h)
  case cons =>
    intro _ _ _ υs _ ih σ h; simp only [Ty.atomsIn, Ty.subst, Ty.slots, Tys.atomsIn_eq, Tys.slots_eq, List.length_flatMap, List.flatMap_map]
    exact congrArg List.sum (List.map_congr_left fun τ hτ => ih τ hτ σ h)
  case fnPtr =>
    intro _ C τs τ ihs ih σ h
    have h' : ∀ a, (va a).length = (σ.shift.tyVars a).slots.length := fun a => by
      simp only [Subst.shift, Ty.slots_shiftLft_length, h a]
    have hC := congrArg List.length (LftVarConstraint.slots_subst (f := f) σ C)
    simp only [List.length_map] at hC
    simp only [Ty.atomsIn, Ty.subst, Ty.slots, Tys.atomsIn_eq, Tys.slots_eq, List.length_append, List.length_flatMap,
      List.flatMap_map, List.length_map, ih σ.shift h', hC]
    congr 2
    exact congrArg List.sum (List.map_congr_left fun τ hτ => ihs τ hτ σ.shift h')
  case variants =>
    intro _ _ V _ ihV σ h
    rw [Ty.subst_variants]
    simp only [Ty.atomsIn, Ty.slots, Variants.atomsIn_eq, Variants.slots_eq, List.length_flatMap, List.flatMap_map]
    refine congrArg List.sum (List.map_congr_left fun υs? hmem => ?_)
    cases υs? with
    | none => rfl
    | some υs =>
        simp only [Option.map_some, Option.getD_some, List.map_map]
        exact congrArg List.sum (List.map_congr_left fun υ hυ => ihV υs hmem υ hυ σ h)



section ResolveLft
variable (sym : SymbolicId → Literal.Ty → Literal.Val)

theorem Ty.resolve_open (βs : List (Option Lifetime)) :
    ∀ (τ : Ty) (k : Nat), (τ.open βs k).resolve sym = (τ.resolve sym).open βs k := by
  apply Ty.induct
  case lit => intros; simp [Ty.open, Ty.resolve]
  case var => intros; simp [Ty.open, Ty.resolve]
  case symbolic => intros; simp [Ty.open, Ty.resolve]
  case bot => intros; simp [Ty.open, Ty.resolve]
  case mutBorrow => intro _ _ _ ih₁ ih₂ k; simp [Ty.open, Ty.resolve, ih₁, ih₂]
  case mutLoan => intro _ _ ih k; simp [Ty.open, Ty.resolve, ih]
  case shrBorrow => intro _ _ ih k; simp [Ty.open, Ty.resolve, ih]
  case shrLoan => intro _ _ ih k; simp [Ty.open, Ty.resolve, ih]
  case box => intro _ ih k; simp [Ty.open, Ty.resolve, ih]
  case resBorrow => intro _ _ _ _ ih₁ ih₂ k; simp [Ty.open, Ty.resolve, ih₁, ih₂]
  case resLoan => intro _ _ _ _ _ ih₁ ih₂ ih₃ k; simp [Ty.open, Ty.resolve, ih₁, ih₂, ih₃]
  case ifThenElse => intro _ _ _ ih₁ ih₂ k; simp only [Ty.open, Ty.resolve, ih₁, ih₂]; split <;> rfl
  case tuple => intro τs ih k; simp only [Ty.open, Ty.resolve, List.map_map]; congr 1; exact List.map_congr_left fun τ h => ih τ h k
  case adt => intro _ _ τs ih k; simp only [Ty.open, Ty.resolve, List.map_map]; congr 1; exact List.map_congr_left fun τ h => ih τ h k
  case cons =>
    intro _ _ _ υs _ ih k; simp only [Ty.open, Ty.resolve, List.map_map, List.map_nil]; congr 1
    exact List.map_congr_left fun τ h => ih τ h k
  case fnPtr =>
    intro _ _ τs τ ihs ih k; simp only [Ty.open, Ty.resolve, List.map_map, ih]; congr 1
    exact List.map_congr_left fun τ h => ihs τ h (k + 1)
  case variants =>
    intro _ _ V _ ihV k
    rw [Ty.open_variants, Ty.resolve_variants, Ty.resolve_variants, Ty.open_variants,
      List.map_nil, Variants.map_optMap_map, Variants.map_optMap_map]
    congr 1
    exact Variants.map_optMap_congr fun υs hυs => List.map_congr_left fun υ hυ => ihV υs hυs υ hυ k

theorem Ty.resolve_close (βs : List Lifetime) :
    ∀ (τ : Ty) (k : Nat), (τ.close βs k).resolve sym = (τ.resolve sym).close βs k := by
  apply Ty.induct
  case lit => intros; simp [Ty.close, Ty.resolve]
  case var => intros; simp [Ty.close, Ty.resolve]
  case symbolic => intros; simp [Ty.close, Ty.resolve]
  case bot => intros; simp [Ty.close, Ty.resolve]
  case mutBorrow => intro _ _ _ ih₁ ih₂ k; simp [Ty.close, Ty.resolve, ih₁, ih₂]
  case mutLoan => intro _ _ ih k; simp [Ty.close, Ty.resolve, ih]
  case shrBorrow => intro _ _ ih k; simp [Ty.close, Ty.resolve, ih]
  case shrLoan => intro _ _ ih k; simp [Ty.close, Ty.resolve, ih]
  case box => intro _ ih k; simp [Ty.close, Ty.resolve, ih]
  case resBorrow => intro _ _ _ _ ih₁ ih₂ k; simp [Ty.close, Ty.resolve, ih₁, ih₂]
  case resLoan => intro _ _ _ _ _ ih₁ ih₂ ih₃ k; simp [Ty.close, Ty.resolve, ih₁, ih₂, ih₃]
  case ifThenElse => intro _ _ _ ih₁ ih₂ k; simp only [Ty.close, Ty.resolve, ih₁, ih₂]; split <;> rfl
  case tuple => intro τs ih k; simp only [Ty.close, Ty.resolve, List.map_map]; congr 1; exact List.map_congr_left fun τ h => ih τ h k
  case adt => intro _ _ τs ih k; simp only [Ty.close, Ty.resolve, List.map_map]; congr 1; exact List.map_congr_left fun τ h => ih τ h k
  case cons =>
    intro _ _ _ υs _ ih k; simp only [Ty.close, Ty.resolve, List.map_map, List.map_nil]; congr 1
    exact List.map_congr_left fun τ h => ih τ h k
  case fnPtr =>
    intro _ _ τs τ ihs ih k; simp only [Ty.close, Ty.resolve, List.map_map, ih]; congr 1
    exact List.map_congr_left fun τ h => ihs τ h (k + 1)
  case variants =>
    intro _ _ V _ ihV k
    rw [Ty.close_variants, Ty.resolve_variants, Ty.resolve_variants, Ty.close_variants,
      List.map_nil, Variants.map_optMap_map, Variants.map_optMap_map]
    congr 1
    exact Variants.map_optMap_congr fun υs hυs => List.map_congr_left fun υ hυ => ihV υs hυs υ hυ k

/-- After `resolve`, every lifetime is a free lifetime outside the annotations of the original. -/
theorem Ty.fullLifetimes_resolve : ∀ (τ : Ty) {x : Lifetime}, x ∈ (τ.resolve sym).fullLifetimes → x ∈ τ.lifetimes := by
  apply Ty.induct
  case lit => intros; simp_all [Ty.resolve, Ty.fullLifetimes]
  case var => intros; simp_all [Ty.resolve, Ty.fullLifetimes]
  case symbolic => intros; simp_all [Ty.resolve, Ty.fullLifetimes]
  case bot => intros; simp_all [Ty.resolve, Ty.fullLifetimes]
  case mutBorrow =>
    intro _ _ _ ih₁ ih₂ x h; simp only [Ty.resolve, Ty.fullLifetimes, Ty.lifetimes, Finset.mem_union] at h ⊢
    rcases h with (h | h) | h
    exacts [.inl (.inl h), .inl (.inr (ih₁ h)), .inr (ih₂ h)]
  case mutLoan | shrBorrow | shrLoan =>
    intro _ _ ih x h; simp only [Ty.resolve, Ty.fullLifetimes, Ty.lifetimes, Finset.mem_union] at h ⊢
    rcases h with h | h
    exacts [.inl h, .inr (ih h)]
  case box => intro _ ih x h; simp only [Ty.resolve, Ty.fullLifetimes, Ty.lifetimes] at h ⊢; exact ih h
  case resBorrow =>
    intro _ _ _ _ ih₁ ih₂ x h; simp only [Ty.resolve, Ty.fullLifetimes, Ty.lifetimes, Finset.mem_union] at h ⊢
    rcases h with ((h | h) | h) | h
    exacts [.inl (.inl (.inl h)), .inl (.inl (.inr (ih₁ h))), .inl (.inr h), .inr (ih₂ h)]
  case resLoan =>
    intro _ _ _ _ _ ih₁ ih₂ ih₃ x h; simp only [Ty.resolve, Ty.fullLifetimes, Ty.lifetimes, Finset.mem_union] at h ⊢
    rcases h with (((h | h) | h) | h) | h
    exacts [.inl (.inl (.inl (.inl h))), .inl (.inl (.inl (.inr (ih₁ h)))), .inl (.inl (.inr (ih₂ h))),
      .inl (.inr h), .inr (ih₃ h)]
  case ifThenElse =>
    intro _ _ _ ih₁ ih₂ x h; simp only [Ty.resolve] at h; simp only [Ty.lifetimes, Finset.mem_union]
    split at h
    exacts [.inl (ih₁ h), .inr (ih₂ h)]
  case tuple =>
    intro τs ih x h; simp only [Ty.resolve, Ty.fullLifetimes, Ty.lifetimes] at h ⊢
    obtain ⟨τ, hτ, h⟩ := (Tys.mem_foldl_union_iff.1 h).resolve_left (Finset.notMem_empty _)
    obtain ⟨τ, hτ', rfl⟩ := List.mem_map.1 hτ
    exact Tys.mem_foldl_union_iff.2 (.inr ⟨τ, hτ', ih τ hτ' h⟩)
  case adt =>
    intro _ αs τs ih x h; simp only [Ty.resolve, Ty.fullLifetimes, Ty.lifetimes, Finset.mem_union] at h ⊢
    rcases h with h | h
    · exact .inl h
    · obtain ⟨τ, hτ, h⟩ := (Tys.mem_foldl_union_iff.1 h).resolve_left (Finset.notMem_empty _)
      obtain ⟨τ, hτ', rfl⟩ := List.mem_map.1 hτ
      exact .inr (Tys.mem_foldl_union_iff.2 (.inr ⟨τ, hτ', ih τ hτ' h⟩))
  case cons =>
    intro _ _ _ υs _ ih x h; simp only [Ty.resolve, Ty.fullLifetimes, Ty.lifetimes, Finset.mem_union, List.foldl_nil,
      Finset.notMem_empty, false_or] at h ⊢
    obtain ⟨τ, hτ, h⟩ := (Tys.mem_foldl_union_iff.1 h).resolve_left (Finset.notMem_empty _)
    obtain ⟨τ, hτ', rfl⟩ := List.mem_map.1 hτ
    exact Tys.mem_foldl_union_iff.2 (.inr ⟨τ, hτ', ih τ hτ' h⟩)
  case fnPtr =>
    intro _ C τs τ ihs ih x h; simp only [Ty.resolve, Ty.fullLifetimes, Ty.lifetimes, Finset.mem_union] at h ⊢
    rcases h with (h | h) | h
    · exact .inl (.inl h)
    · obtain ⟨τ', hτ, h⟩ := (Tys.mem_foldl_union_iff.1 h).resolve_left (Finset.notMem_empty _)
      obtain ⟨τ', hτ', rfl⟩ := List.mem_map.1 hτ
      exact .inl (.inr (Tys.mem_foldl_union_iff.2 (.inr ⟨τ', hτ', ihs τ' hτ' h⟩)))
    · exact .inr (ih h)
  case variants =>
    intro _ _ V _ ihV x h
    rw [Ty.resolve_variants, Ty.mem_fullLifetimes_variants] at h
    rcases h with h | ⟨υs', hυs', υ', hυ', hx⟩
    · simp at h
    · obtain ⟨υs, hυs, rfl⟩ := Variants.some_mem_map_optMap.mp hυs'
      obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
      exact Ty.mem_lifetimes_variants.mpr ⟨υs, hυs, υ, hυ, ihV υs hυs υ hυ hx⟩

theorem Ty.mem_lifetimes_of_slot_resolve (τ : Ty) {x : Lifetime} (h : some x ∈ (τ.resolve sym).slots) :
    x ∈ τ.lifetimes :=
  Ty.fullLifetimes_resolve sym τ (Ty.lifetimes_subset_fullLifetimes _ (Ty.mem_lifetimes_of_slot _ h))

end ResolveLft

end Atoms

end BorrowCheck.BC
