/-
  BorrowCheck.BC.Proofs.HR.LCv — local closedness outside the layout
  annotations.

  `Ty.LCv A τ` is `Ty.Closed τ` without the bottom contents and the
  constructor layout arguments, which no lifetime judgement inspects. It is what
  the former inductive `valid` guarantees about bound lifetimes
  (`Ty.ValidLifetimesRec.toLCv`; `Γ ⊢ valid(τ)` now ignores bound
  lifetimes), and what the structural reflexivity of layout-equivalent types
  needs (`Ty.LayoutEquivalent.subtypeRecCS`).
-/
module

public import BorrowCheck.BC.Proofs.HR.Ctx
public import BorrowCheck.BC.Proofs.Binders
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.BC

mutual
/-- `lc(A, τ)` outside the layout annotations: bottom contents and constructor
    layout arguments are not inspected. Proof-only. -/
def Ty.LCv (A : List Nat) : Ty → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs => Tys.LCv A τs
  | .mutBorrow α τ_p τ_c => LftVar.ClosedIn A α ∧ Ty.LCv A τ_p ∧ Ty.LCv A τ_c
  | .shrBorrow α τ => LftVar.ClosedIn A α ∧ Ty.LCv A τ
  | .mutLoan α τ => LftVar.ClosedIn A α ∧ Ty.LCv A τ
  | .shrLoan α τ => LftVar.ClosedIn A α ∧ Ty.LCv A τ
  | .resBorrow α τ_p β τ_f =>
      LftVar.ClosedIn A α ∧ Ty.LCv A τ_p ∧ LftVar.ClosedIn A β ∧ Ty.LCv A τ_f
  | .resLoan α τ_p τ_c β τ_f =>
      LftVar.ClosedIn A α ∧ Ty.LCv A τ_p ∧ Ty.LCv A τ_c ∧
        LftVar.ClosedIn A β ∧ Ty.LCv A τ_f
  | .box τ => Ty.LCv A τ
  | .adt _ αs τs => (∀ α ∈ αs, LftVar.ClosedIn A α) ∧ Tys.LCv A τs
  | .cons _ _ _ υs => Tys.LCv A υs
  | .bot _ => True
  | .fnPtr n C τs τ =>
      (∀ c ∈ C, LftVar.ClosedIn (n :: A) c.shorter ∧ LftVar.ClosedIn (n :: A) c.longer) ∧
        Tys.LCv (n :: A) τs ∧ Ty.LCv (n :: A) τ
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ => Ty.LCv A τ₀ ∧ Ty.LCv A τ₁
  | .variants _ _ V => Variants.LCv A V

/-- `Ty.LCv`, pointwise. Proof-only. -/
def Tys.LCv (A : List Nat) : List Ty → Prop
  | [] => True
  | τ :: τs => Ty.LCv A τ ∧ Tys.LCv A τs

/-- `Ty.LCv` on the field types of a set of variants. Proof-only. -/
def Variants.LCv (A : List Nat) : List (Option (List Ty)) → Prop
  | [] => True
  | υs? :: V => OptTys.LCv A υs? ∧ Variants.LCv A V

/-- `Ty.LCv` on optional field types. Proof-only. -/
def OptTys.LCv (A : List Nat) : Option (List Ty) → Prop
  | none => True
  | some υs => Tys.LCv A υs
end

theorem Tys.LCv_iff {τs : List Ty} :
    Tys.LCv A τs ↔ ∀ τ ∈ τs, Ty.LCv A τ := by
  induction τs with
  | nil => simp [Tys.LCv]
  | cons τ τs ih => simp [Tys.LCv, ih]

theorem OptTys.LCv_iff {A : List Nat} {υs? : Option (List Ty)} :
    OptTys.LCv A υs? ↔ ∀ υs, υs? = some υs → ∀ υ ∈ υs, Ty.LCv A υ := by
  cases υs? with
  | none => simp [OptTys.LCv]
  | some υs => simp [OptTys.LCv, Tys.LCv_iff]

theorem Variants.LCv_iff {A : List Nat} {V : List (Option (List Ty))} :
    Variants.LCv A V ↔ ∀ υs, some υs ∈ V → ∀ υ ∈ υs, Ty.LCv A υ := by
  induction V with
  | nil => simp [Variants.LCv]
  | cons υs? V ih =>
      simp only [Variants.LCv, ih, OptTys.LCv_iff, List.mem_cons]
      constructor
      · rintro ⟨h₀, h⟩ υs (he | hmem)
        · exact h₀ υs he.symm
        · exact h υs hmem
      · intro h
        exact ⟨fun υs he => h υs (Or.inl he.symm), fun υs hmem => h υs (Or.inr hmem)⟩

/-- Local closedness implies local closedness outside the layout annotations. -/
theorem Ty.ClosedIn.toLCvIn (τ : Ty) : ∀ (A : List Nat), τ.ClosedIn A → τ.LCv A := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ (A : List Nat), τ.ClosedIn A → τ.LCv A)
    (motive_2 := fun τs => ∀ (A : List Nat), Tys.ClosedIn A τs → Tys.LCv A τs)
    (motive_3 := fun V => ∀ (A : List Nat), Variants.ClosedIn A V → Variants.LCv A V)
    (motive_4 := fun υs? => ∀ (A : List Nat), OptTys.ClosedIn A υs? → OptTys.LCv A υs?)
    (t := τ)
  case lit | var | symbolic | bot => intros; simp only [Ty.LCv]
  case tuple =>
    intro τs ih A h
    simp only [Ty.ClosedIn, Ty.LCv] at h ⊢
    exact ih A h
  case mutBorrow =>
    intro α p q ihp ihq A h
    simp only [Ty.ClosedIn, Ty.LCv] at h ⊢
    exact ⟨h.1, ihp A h.2.1, ihq A h.2.2⟩
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih A h
    simp only [Ty.ClosedIn, Ty.LCv] at h ⊢
    exact ⟨h.1, ih A h.2⟩
  case box =>
    intro τ ih A h
    simp only [Ty.ClosedIn, Ty.LCv] at h ⊢
    exact ih A h
  case resBorrow =>
    intro α p β f ihp ihf A h
    simp only [Ty.ClosedIn, Ty.LCv] at h ⊢
    exact ⟨h.1, ihp A h.2.1, h.2.2.1, ihf A h.2.2.2⟩
  case resLoan =>
    intro α p q β f ihp ihq ihf A h
    simp only [Ty.ClosedIn, Ty.LCv] at h ⊢
    exact ⟨h.1, ihp A h.2.1, ihq A h.2.2.1, h.2.2.2.1, ihf A h.2.2.2.2⟩
  case adt =>
    intro T αs τs ih A h
    simp only [Ty.ClosedIn, Ty.LCv] at h ⊢
    exact ⟨h.1, ih A h.2⟩
  case cons =>
    intro T m τs υs _ ihυ A h
    simp only [Ty.ClosedIn, Ty.LCv] at h ⊢
    exact ihυ A h.2
  case fnPtr =>
    intro m C τs τ ihs ih A h
    simp only [Ty.ClosedIn, Ty.LCv] at h ⊢
    exact ⟨h.1, ihs (m :: A) h.2.1, ih (m :: A) h.2.2⟩
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ A h
    simp only [Ty.ClosedIn, Ty.LCv] at h ⊢
    exact ⟨ih₀ A h.1, ih₁ A h.2⟩
  case variants =>
    intro T τs V _ ihV A h
    simp only [Ty.ClosedIn, Ty.LCv] at h ⊢
    exact ihV A h.2
  case nil => intros; trivial
  case cons =>
    intro τ τs ih ihs A h
    exact ⟨ih A h.1, ihs A h.2⟩
  case nil => intros; trivial
  case cons =>
    intro υs? V h₀ h A hc
    exact ⟨h₀ A hc.1, h A hc.2⟩
  case none => intros; trivial
  case some =>
    intro υs ih A hc
    exact ih A hc

private theorem LftVar.closedIn_append' {α : Option LftVar} {A : List Nat}
    (B : List Nat) (h : LftVar.ClosedIn A α) : LftVar.ClosedIn (A ++ B) α := by
  rcases α with _ | (a | ⟨d, i⟩)
  · trivial
  · trivial
  · obtain ⟨hd, hi⟩ := h
    refine ⟨by simp; omega, ?_⟩
    rw [List.getElem_append_left hd]
    exact hi

/-- Local closedness outside the layout annotations is stable under adding outer
    binders. -/
theorem Ty.LCv.append (B : List Nat) (τ : Ty) :
    ∀ (A : List Nat), τ.LCv A → τ.LCv (A ++ B) := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ (A : List Nat), τ.LCv A → τ.LCv (A ++ B))
    (motive_2 := fun τs => ∀ (A : List Nat), Tys.LCv A τs → Tys.LCv (A ++ B) τs)
    (motive_3 := fun V => ∀ (A : List Nat), Variants.LCv A V → Variants.LCv (A ++ B) V)
    (motive_4 := fun υs? => ∀ (A : List Nat), OptTys.LCv A υs? → OptTys.LCv (A ++ B) υs?)
    (t := τ)
  case lit | var | symbolic | bot => intros; simp only [Ty.LCv]
  case tuple =>
    intro τs ih A h
    simp only [Ty.LCv] at h ⊢
    exact ih A h
  case mutBorrow =>
    intro α p q ihp ihq A h
    simp only [Ty.LCv] at h ⊢
    exact ⟨LftVar.closedIn_append' B h.1, ihp A h.2.1, ihq A h.2.2⟩
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih A h
    simp only [Ty.LCv] at h ⊢
    exact ⟨LftVar.closedIn_append' B h.1, ih A h.2⟩
  case box =>
    intro τ ih A h
    simp only [Ty.LCv] at h ⊢
    exact ih A h
  case resBorrow =>
    intro α p β f ihp ihf A h
    simp only [Ty.LCv] at h ⊢
    exact ⟨LftVar.closedIn_append' B h.1, ihp A h.2.1, LftVar.closedIn_append' B h.2.2.1,
      ihf A h.2.2.2⟩
  case resLoan =>
    intro α p q β f ihp ihq ihf A h
    simp only [Ty.LCv] at h ⊢
    exact ⟨LftVar.closedIn_append' B h.1, ihp A h.2.1, ihq A h.2.2.1,
      LftVar.closedIn_append' B h.2.2.2.1, ihf A h.2.2.2.2⟩
  case adt =>
    intro T αs τs ih A h
    simp only [Ty.LCv] at h ⊢
    exact ⟨fun a ha => LftVar.closedIn_append' B (h.1 a ha), ih A h.2⟩
  case cons =>
    intro T m τs υs _ ihυ A h
    simp only [Ty.LCv] at h ⊢
    exact ihυ A h
  case fnPtr =>
    intro m C τs τ ihs ih A h
    simp only [Ty.LCv] at h ⊢
    exact ⟨fun c hc => ⟨LftVar.closedIn_append' (A := m :: A) B (h.1 c hc).1,
      LftVar.closedIn_append' (A := m :: A) B (h.1 c hc).2⟩, ihs (m :: A) h.2.1, ih (m :: A) h.2.2⟩
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ A h
    simp only [Ty.LCv] at h ⊢
    exact ⟨ih₀ A h.1, ih₁ A h.2⟩
  case variants =>
    intro T τs V _ ihV A h
    simp only [Ty.LCv] at h ⊢
    exact ihV A h
  case nil => intros; trivial
  case cons =>
    intro τ τs ih ihs A h
    exact ⟨ih A h.1, ihs A h.2⟩
  case nil => intros; trivial
  case cons =>
    intro υs? V h₀ h A hc
    exact ⟨h₀ A hc.1, h A hc.2⟩
  case none => intros; trivial
  case some =>
    intro υs ih A hc
    exact ih A hc

/-- Local closedness implies local closedness outside the layout annotations. -/
theorem Ty.ClosedIn.toLCv' (τ : Ty) : ∀ (A : List Nat), τ.Closed → τ.LCv A := fun A h =>
  Ty.LCv.append A τ [] (Ty.ClosedIn.toLCvIn τ [] h)

/-- `Ty.LC_openLft` outside the layout annotations. -/
theorem Ty.LCv_openLft {n : Nat} {βs : List (Option Lifetime)}
    (hβ : βs.length = n) (τ : Ty) :
    ∀ (A : List Nat), τ.LCv (A ++ [n]) → (τ.open βs A.length).LCv A := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ (A : List Nat), τ.LCv (A ++ [n]) →
      (τ.open βs A.length).LCv A)
    (motive_2 := fun τs => ∀ (A : List Nat), Tys.LCv (A ++ [n]) τs →
      Tys.LCv A (τs.map (Ty.open βs A.length)))
    (motive_3 := fun V => ∀ (A : List Nat), Variants.LCv (A ++ [n]) V →
      Variants.LCv A (V.map (Option.map (List.map (Ty.open βs A.length)))))
    (motive_4 := fun υs? => ∀ (A : List Nat), OptTys.LCv (A ++ [n]) υs? →
      OptTys.LCv A (υs?.map (List.map (Ty.open βs A.length))))
    (t := τ)
  case lit | var | symbolic | bot => intros; simp only [Ty.open, Ty.LCv]
  case tuple =>
    intro τs ih A h
    simp only [Ty.open, Ty.LCv] at h ⊢
    exact ih A h
  case mutBorrow =>
    intro α p q ihp ihq A h
    simp only [Ty.open, Ty.LCv] at h ⊢
    exact ⟨LftVar.LC_openLft hβ h.1, ihp A h.2.1, ihq A h.2.2⟩
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih A h
    simp only [Ty.open, Ty.LCv] at h ⊢
    exact ⟨LftVar.LC_openLft hβ h.1, ih A h.2⟩
  case box =>
    intro τ ih A h
    simp only [Ty.open, Ty.LCv] at h ⊢
    exact ih A h
  case resBorrow =>
    intro α p β f ihp ihf A h
    simp only [Ty.open, Ty.LCv] at h ⊢
    exact ⟨LftVar.LC_openLft hβ h.1, ihp A h.2.1, LftVar.LC_openLft hβ h.2.2.1,
      ihf A h.2.2.2⟩
  case resLoan =>
    intro α p q β f ihp ihq ihf A h
    simp only [Ty.open, Ty.LCv] at h ⊢
    exact ⟨LftVar.LC_openLft hβ h.1, ihp A h.2.1, ihq A h.2.2.1,
      LftVar.LC_openLft hβ h.2.2.2.1, ihf A h.2.2.2.2⟩
  case adt =>
    intro T αs τs ih A h
    simp only [Ty.open, Ty.LCv] at h ⊢
    refine ⟨fun a ha => ?_, ih A h.2⟩
    obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha
    exact LftVar.LC_openLft hβ (h.1 a₀ ha₀)
  case cons =>
    intro T m τs υs _ ihυ A h
    simp only [Ty.open, Ty.LCv] at h ⊢
    exact ihυ A h
  case fnPtr =>
    intro m C τs τ ihs ih A h
    simp only [Ty.open, Ty.LCv] at h ⊢
    refine ⟨fun c hc => ?_, ihs (m :: A) h.2.1, ih (m :: A) h.2.2⟩
    simp only [LftVarConstraint.open, List.mem_map] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := hc
    exact ⟨LftVar.LC_openLft (A := m :: A) hβ (h.1 c₀ hc₀).1,
      LftVar.LC_openLft (A := m :: A) hβ (h.1 c₀ hc₀).2⟩
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ A h
    simp only [Ty.open, Ty.LCv] at h ⊢
    exact ⟨ih₀ A h.1, ih₁ A h.2⟩
  case variants =>
    intro T τs V _ ihV A h
    simp only [Ty.open_variants, Ty.LCv] at h ⊢
    exact ihV A h
  case nil => intros; trivial
  case cons =>
    intro τ τs ih ihs A h
    exact ⟨ih A h.1, ihs A h.2⟩
  case nil => intros; trivial
  case cons =>
    intro υs? V h₀ h A hc
    exact ⟨h₀ A hc.1, h A hc.2⟩
  case none => intros; trivial
  case some =>
    intro υs ih A hc
    exact ih A hc

/-- Opening the body of a function pointer closes it outside the layout
    annotations. -/
theorem Ty.LCv_openBody {n : Nat} {βs : List (Option Lifetime)}
    (hβ : βs.length = n) {τ : Ty} (h : τ.LCv [n]) : (τ.open βs).LCv [] :=
  Ty.LCv_openLft hβ τ [] h

/-- The converse of `Ty.LCv_openLft`. -/
theorem Ty.LCv_of_openLft {n : Nat} {βs : List (Option Lifetime)}
    (hβ : βs.length = n) (τ : Ty) :
    ∀ (A : List Nat), (τ.open βs A.length).LCv A → τ.LCv (A ++ [n]) := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ (A : List Nat), (τ.open βs A.length).LCv A →
      τ.LCv (A ++ [n]))
    (motive_2 := fun τs => ∀ (A : List Nat),
      Tys.LCv A (τs.map (Ty.open βs A.length)) → Tys.LCv (A ++ [n]) τs)
    (motive_3 := fun V => ∀ (A : List Nat),
      Variants.LCv A (V.map (Option.map (List.map (Ty.open βs A.length)))) →
        Variants.LCv (A ++ [n]) V)
    (motive_4 := fun υs? => ∀ (A : List Nat),
      OptTys.LCv A (υs?.map (List.map (Ty.open βs A.length))) → OptTys.LCv (A ++ [n]) υs?)
    (t := τ)
  case lit | var | symbolic | bot => intros; simp only [Ty.LCv]
  case tuple =>
    intro τs ih A h
    simp only [Ty.open, Ty.LCv] at h ⊢
    exact ih A h
  case mutBorrow =>
    intro α p q ihp ihq A h
    simp only [Ty.open, Ty.LCv] at h ⊢
    exact ⟨LftVar.closedIn_of_openLft hβ h.1, ihp A h.2.1, ihq A h.2.2⟩
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih A h
    simp only [Ty.open, Ty.LCv] at h ⊢
    exact ⟨LftVar.closedIn_of_openLft hβ h.1, ih A h.2⟩
  case box =>
    intro τ ih A h
    simp only [Ty.open, Ty.LCv] at h ⊢
    exact ih A h
  case resBorrow =>
    intro α p β f ihp ihf A h
    simp only [Ty.open, Ty.LCv] at h ⊢
    exact ⟨LftVar.closedIn_of_openLft hβ h.1, ihp A h.2.1,
      LftVar.closedIn_of_openLft hβ h.2.2.1, ihf A h.2.2.2⟩
  case resLoan =>
    intro α p q β f ihp ihq ihf A h
    simp only [Ty.open, Ty.LCv] at h ⊢
    exact ⟨LftVar.closedIn_of_openLft hβ h.1, ihp A h.2.1, ihq A h.2.2.1,
      LftVar.closedIn_of_openLft hβ h.2.2.2.1, ihf A h.2.2.2.2⟩
  case adt =>
    intro T αs τs ih A h
    simp only [Ty.open, Ty.LCv] at h ⊢
    exact ⟨fun a ha => LftVar.closedIn_of_openLft hβ (h.1 _ (List.mem_map_of_mem ha)),
      ih A h.2⟩
  case cons =>
    intro T m τs υs _ ihυ A h
    simp only [Ty.open, Ty.LCv] at h ⊢
    exact ihυ A h
  case fnPtr =>
    intro m C τs τ ihs ih A h
    simp only [Ty.open, Ty.LCv, LftVarConstraint.open, List.forall_mem_map] at h ⊢
    exact ⟨fun c hc => ⟨LftVar.closedIn_of_openLft (A := m :: A) hβ (h.1 c hc).1,
      LftVar.closedIn_of_openLft (A := m :: A) hβ (h.1 c hc).2⟩,
      ihs (m :: A) h.2.1, ih (m :: A) h.2.2⟩
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ A h
    simp only [Ty.open, Ty.LCv] at h ⊢
    exact ⟨ih₀ A h.1, ih₁ A h.2⟩
  case variants =>
    intro T τs V _ ihV A h
    simp only [Ty.open_variants, Ty.LCv] at h ⊢
    exact ihV A h
  case nil => intros; trivial
  case cons =>
    intro τ τs ih ihs A h
    exact ⟨ih A h.1, ihs A h.2⟩
  case nil => intros; trivial
  case cons =>
    intro υs? V h₀ h A hc
    exact ⟨h₀ A hc.1, h A hc.2⟩
  case none => intros; trivial
  case some =>
    intro υs ih A hc
    exact ih A hc

theorem Tys.allValid_iff {Γ : LftCtx} {τs : List Ty} :
    Tys.ValidLifetimes Γ τs ↔ ∀ τ ∈ τs, τ.ValidLifetimes Γ :=
  Iff.rfl

theorem Tys.allLive_iff {Γ : LftCtx} {τs : List Ty} :
    Tys.LiveLifetimes Γ τs ↔ ∀ τ ∈ τs, τ.LiveLifetimes Γ :=
  Iff.rfl

/-- The former inductive `Γ ⊢ valid(τ)` makes `τ` closed outside the layout
    annotations. -/
theorem Ty.ValidLifetimesRec.toLCv {Γ : LftCtx} :
    (τ : Ty) → τ.ValidLifetimesRec Γ → τ.LCv [] := by
  intro τ h
  induction h with
  | lit heq => subst heq; simp only [Ty.LCv]
  | var heq => subst heq; simp only [Ty.LCv]
  | tuple heq _ ih =>
    subst heq
    simp only [Ty.LCv, Tys.LCv_iff, List.forall_mem_iff_forall_getElem]
    exact ih
  | mutBorrow heq _ _ _ ihp ihc =>
    subst heq
    exact ⟨LftVar.monadLift_eq_ofOpt _ ▸ LftVar.closed_ofOpt _, ihp, ihc⟩
  | shrBorrow heq _ _ ih =>
    subst heq
    exact ⟨LftVar.monadLift_eq_ofOpt _ ▸ LftVar.closed_ofOpt _, ih⟩
  | mutLoan heq _ _ ih =>
    subst heq
    exact ⟨LftVar.monadLift_eq_ofOpt _ ▸ LftVar.closed_ofOpt _, ih⟩
  | shrLoan heq _ _ ih =>
    subst heq
    exact ⟨LftVar.monadLift_eq_ofOpt _ ▸ LftVar.closed_ofOpt _, ih⟩
  | resBorrow heq _ _ _ _ ihp ihf =>
    subst heq
    exact ⟨LftVar.monadLift_eq_ofOpt _ ▸ LftVar.closed_ofOpt _, ihp,
      LftVar.monadLift_eq_ofOpt _ ▸ LftVar.closed_ofOpt _, ihf⟩
  | resLoan heq _ _ _ _ _ ihp ihc ihf =>
    subst heq
    exact ⟨LftVar.monadLift_eq_ofOpt _ ▸ LftVar.closed_ofOpt _, ihp, ihc,
      LftVar.monadLift_eq_ofOpt _ ▸ LftVar.closed_ofOpt _, ihf⟩
  | box heq _ ih => subst heq; exact ih
  | adt heq _ _ ih =>
    subst heq
    simp only [Ty.LCv, Tys.LCv_iff, List.forall_mem_iff_forall_getElem]
    exact ⟨fun i hi => by
      simp only [List.getElem_map]
      exact LftVar.closed_ofOpt _, ih⟩
  | cons heq _ ih =>
    subst heq
    simp only [Ty.LCv, Tys.LCv_iff, List.forall_mem_iff_forall_getElem]
    exact ih
  | bot heq => subst heq; simp only [Ty.LCv]
  | symbolic heq => subst heq; simp only [Ty.LCv]
  | ifThenElse heq _ _ ih₀ ih₁ => subst heq; exact ⟨ih₀, ih₁⟩
  | @fnPtr Γ v n C τs τ βs heq hfresh hC _ _ ihs ih =>
    subst heq
    have hlen' : (βs.map some).length = n := by simp [hfresh.1]
    refine ⟨fun c hc => ?_, ?_, Ty.LCv_of_openLft hlen' τ [] ih⟩
    · obtain ⟨a, b, hab, -, -⟩ := hC _ (List.mem_map_of_mem hc)
      injection hab with ha hb
      have ha' : LftVar.ClosedIn [] (c.shorter.bind (LftVar.open (βs.map some) ([] : List Nat).length)) := by
        rw [List.length_nil, ha]
        simp only [LftVar.monadLift_eq_ofOpt]
        exact LftVar.closed_ofOpt a
      have hb' : LftVar.ClosedIn [] (c.longer.bind (LftVar.open (βs.map some) ([] : List Nat).length)) := by
        rw [List.length_nil, hb]
        simp only [LftVar.monadLift_eq_ofOpt]
        exact LftVar.closed_ofOpt b
      exact ⟨LftVar.closedIn_of_openLft hlen' ha', LftVar.closedIn_of_openLft hlen' hb'⟩
    · rw [Tys.LCv_iff]
      intro τ' hτ'
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ'
      exact Ty.LCv_of_openLft hlen' _ [] (ihs i hi)

theorem Ty.ClosedIn.toLCv {τ : Ty} (h : τ.Closed) : τ.LCv A :=
  Ty.ClosedIn.toLCv' τ A h

theorem Ty.Closed.toLCv {τ : Ty} (h : τ.Closed) : τ.LCv A :=
  Ty.ClosedIn.toLCv h

/-- `Ty.ClosedIn.toLCvIn`, pointwise; used by `lcv_close`. -/
theorem Tys.ClosedIn.toLCvIn {A : List Nat} {τs : List Ty} (h : Tys.ClosedIn A τs) :
    Tys.LCv A τs :=
  Tys.LCv_iff.mpr fun τ hτ => Ty.ClosedIn.toLCvIn τ A (Tys.LC_iff.mp h τ hτ)

/-- The lifetime arguments of an ADT closed outside its layout annotations are
    locally closed. -/
theorem Ty.LCv.adt_lft {T : String} {αs : List (Option LftVar)}
    {τs : List Ty} (h : (Ty.adt T αs τs).LCv A) : ∀ α ∈ αs, LftVar.ClosedIn A α := by
  simp only [Ty.LCv] at h
  exact h.1

end BorrowCheck.BC

end
