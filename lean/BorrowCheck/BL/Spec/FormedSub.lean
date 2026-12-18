module

public import BorrowCheck.BL.Spec.Formed
public import BorrowCheck.BC.EvalStatement
public import BorrowCheck.BC.Proofs.Reorganization

/-! `Ty.Formed` along subtyping, lifetime ending and symbol expansion. -/

@[expose] public section

namespace BorrowCheck.BC

namespace FormedAux

variable {D : DeclCtx}

theorem forall_congr_idx {P Q : Ty → Prop} {τs τs' : List Ty} (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), P τs[i] ↔ Q τs'[i]) : (∀ τ ∈ τs, P τ) ↔ (∀ τ ∈ τs', Q τ) := by
  constructor
  · intro ha w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    exact (h i (by omega)).mp (ha _ (List.getElem_mem _))
  · intro ha w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    exact (h i hi).mpr (ha _ (List.getElem_mem _))

theorem map_shape_idx {τs τs' : List Ty} (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), τs[i].shape = τs'[i].shape) : τs.map Ty.shape = τs'.map Ty.shape :=
  List.ext_getElem (by simpa using hlen) fun i hi _ => by
    simpa only [List.getElem_map] using h i (by simpa using hi)

theorem tuple_iff {τs : List Ty} : (Ty.tuple τs).Formed D ↔ ∀ τ ∈ τs, τ.Formed D :=
  ⟨fun h => by cases h; assumption, .tuple⟩
theorem mutBorrow_iff {α} {p c : Ty} : (Ty.mutBorrow α p c).Formed D ↔ p.Formed D ∧ c.Formed D :=
  ⟨fun h => by cases h; constructor <;> assumption, fun h => .mutBorrow _ h.1 h.2⟩
theorem shrBorrow_iff {α} {τ : Ty} : (Ty.shrBorrow α τ).Formed D ↔ τ.Formed D :=
  ⟨fun h => by cases h; assumption, .shrBorrow _⟩
theorem box_iff {τ : Ty} : (Ty.box τ).Formed D ↔ τ.Formed D :=
  ⟨fun h => by cases h; assumption, .box⟩
theorem bot_iff {τ : Ty} : (Ty.bot τ).Formed D ↔ τ.Formed D :=
  ⟨fun h => by cases h; assumption, .bot⟩
theorem mutLoan_iff {α} {τ : Ty} : (Ty.mutLoan α τ).Formed D ↔ τ.Formed D :=
  ⟨fun h => by cases h; assumption, .mutLoan _⟩
theorem shrLoan_iff {α} {τ : Ty} : (Ty.shrLoan α τ).Formed D ↔ τ.Formed D :=
  ⟨fun h => by cases h; assumption, .shrLoan _⟩
theorem resBorrow_iff {α β} {p f : Ty} : (Ty.resBorrow α p β f).Formed D ↔ p.Formed D ∧ f.Formed D :=
  ⟨fun h => by cases h; constructor <;> assumption, fun h => .resBorrow _ _ h.1 h.2⟩
theorem resLoan_iff {α β} {p c f : Ty} :
    (Ty.resLoan α p c β f).Formed D ↔ p.Formed D ∧ c.Formed D ∧ f.Formed D ∧ c.shape = f.shape :=
  ⟨fun h => by cases h; exact ⟨by assumption, by assumption, by assumption, by assumption⟩,
    fun h => .resLoan _ _ h.1 h.2.1 h.2.2.1 h.2.2.2⟩
theorem adt_iff {T αs} {τs : List Ty} : (Ty.adt T αs τs).Formed D ↔
    (∀ T_d, D.HasTypeDecl T T_d → T_d.lifetimes.length = αs.length ∧ T_d.typeVars.length = τs.length) ∧ ∀ τ ∈ τs, τ.Formed D :=
  ⟨fun h => by cases h; constructor <;> assumption, fun h => .adt h.1 h.2⟩
theorem cons_iff {T n} {τs υs : List Ty} : (Ty.cons T n τs υs).Formed D ↔
    (∀ τ ∈ τs, τ.Formed D) ∧ ∀ υ ∈ υs, υ.Formed D :=
  ⟨fun h => by cases h; constructor <;> assumption, fun h => .cons h.1 h.2⟩
theorem fnPtr_iff {n C} {τs : List Ty} {τ : Ty} : (Ty.fnPtr n C τs τ).Formed D ↔
    (∀ τ' ∈ τs, τ'.Formed D) ∧ τ.Formed D :=
  ⟨fun h => by cases h; constructor <;> assumption, fun h => .fnPtr h.1 h.2⟩
theorem ite_iff {s} {τ₀ τ₁ : Ty} : (Ty.ifThenElse s τ₀ τ₁).Formed D ↔
    τ₀.Formed D ∧ τ₁.Formed D ∧ τ₀.shape = τ₁.shape :=
  ⟨fun h => by cases h; exact ⟨by assumption, by assumption, by assumption⟩,
    fun h => .ifThenElse _ h.1 h.2.1 h.2.2⟩
theorem variants_iff {T} {τs : List Ty} {V : List (Option (List Ty))} :
    (Ty.variants T τs V).Formed D ↔
      (∀ τ ∈ τs, τ.Formed D) ∧ ∀ υs, some υs ∈ V → ∀ υ ∈ υs, υ.Formed D :=
  ⟨fun h => by cases h; constructor <;> assumption, fun h => .variants h.1 h.2⟩

theorem fieldTypes_formed (hD : D.WellFormed) {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d)
    {n : Nat} {αs : List (Option Lifetime)} {τs : List Ty} (h : ∀ τ ∈ τs, τ.Formed D) :
    ∀ τ ∈ T_d.fieldTypes n αs τs, τ.Formed D := by
  intro τ hτ
  simp only [TypeDecl.fieldTypes, List.mem_map] at hτ
  obtain ⟨υ, hυ, rfl⟩ := hτ
  exact Ty.Formed.subst (hD.ctor_formed hd n υ hυ) (TypeDecl.substParams_formed h)

def forgetMotive (D : DeclCtx) : Ty → Prop
  | .mutBorrow _ τ_p τ_c => τ_c.Formed D ↔ τ_p.Formed D
  | .resBorrow _ τ_p _ τ_f => τ_p.Formed D ↔ τ_f.Formed D
  | .mutLoan _ τ => forgetMotive D τ
  | .shrLoan _ τ => forgetMotive D τ
  | .resLoan _ τ_p τ_c _ τ_f => (τ_c.Formed D ↔ τ_p.Formed D) ∧ forgetMotive D τ_f
  | .ifThenElse _ τ₀ τ₁ => forgetMotive D τ₀ ∧ forgetMotive D τ₁
  | _ => True

end FormedAux

variable {D : DeclCtx} {Δ : TyVarCtx}

open FormedAux in
theorem subtypeM_formedAux (hD : D.WellFormed) :
    ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty}
      (h : SubtypeM D Δ Γ Α m v₀ v₁),
      (fun _ _ m v₀ v₁ _ => (v₀.Formed D ↔ v₁.Formed D) ∧ (v₀.Formed D → v₀.shape = v₁.shape) ∧
        (m = .regular → forgetMotive D v₁ → forgetMotive D v₀)) Γ Α m v₀ v₁ h := by
  refine @SubtypeM.recAll D Δ
      (fun _ _ m v₀ v₁ _ => (v₀.Formed D ↔ v₁.Formed D) ∧ (v₀.Formed D → v₀.shape = v₁.shape) ∧
        (m = .regular → forgetMotive D v₁ → forgetMotive D v₀))
      (fun _ _ _ τ τ' _ => (τ.Formed D ↔ τ'.Formed D) ∧ (τ.Formed D → τ.shape = τ'.shape))
      (fun _ _ _ v _ => forgetMotive D v)
      ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRightForget ?mutLoanRight ?shrLoanRight
      ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse
      ?variants ?consVariants ?variantsCons ?variantsAdt
      ?sharedShrLoanLeft ?sharedBot
      ?sharedMutBorrowDeadRight ?sharedShrBorrowDeadRight
      ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
      ?covariant ?contravariant ?invariant ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse ?fVariants
  case literalValue =>
      intros; subst_vars
      rename_i lit
      refine ⟨⟨fun _ => .lit _, fun _ => .lit _⟩, fun _ => ?_, fun _ _ => trivial⟩
      cases lit <;> simp [Ty.shape, Literal.Ty.shape, Literal.Val.toType, Literal.Val.ty]
  case symbolicElim =>
      intros; subst_vars
      exact ⟨⟨fun _ => .lit _, fun _ => .symbolic _ _⟩, fun _ => by simp only [Ty.shape], fun _ _ => trivial⟩
  case symbolicSubtype =>
      intros; subst_vars; rename_i ih
      exact ⟨⟨fun _ => .symbolic _ _, fun _ => .symbolic _ _⟩,
        fun _ => by simpa only [Ty.shape] using ih.2.1 (.lit _), fun _ _ => trivial⟩
  case ifThenElse =>
      intros; rename_i he₀ he₁ h₀ h₁ ih₀ ih₁
      subst he₀; subst he₁
      refine ⟨?_, fun hf => ?_, fun hm hM => ⟨ih₀.2.2 hm hM.1, ih₁.2.2 hm hM.2⟩⟩
      · simp only [ite_iff]
        constructor
        · rintro ⟨a, b, e⟩
          exact ⟨ih₀.1.mp a, ih₁.1.mp b, (ih₀.2.1 a).symm.trans (e.trans (ih₁.2.1 b))⟩
        · rintro ⟨a, b, e⟩
          have a' := ih₀.1.mpr a
          have b' := ih₁.1.mpr b
          exact ⟨a', b', (ih₀.2.1 a').trans (e.trans (ih₁.2.1 b').symm)⟩
      · rw [ite_iff] at hf
        simpa only [Ty.shape] using ih₀.2.1 hf.1
  case fSymbolic => intros; subst_vars; trivial
  case fIfThenElse =>
      intros; rename_i hv _ _ ih₀ ih₁
      subst hv
      exact ⟨ih₀, ih₁⟩
  case variants =>
      intros
      rename_i he0 he1 hd hlenτ _ hcompatτ _ _ hsub hlenυ _ hσ hlenυ' hcompatυ' ih
      subst he0; subst he1; subst hσ
      have hargsIff := forall_congr_idx (P := Ty.Formed D) (Q := Ty.Formed D) hlenτ
        fun j hj => Compat.formed_iff hD (hcompatτ j hj)
      refine ⟨?_, fun _ => ?_, fun _ _ => trivial⟩
      · simp only [variants_iff]
        constructor
        · rintro ⟨ha, hV⟩
          have ha' := hargsIff.mp ha
          refine ⟨ha', fun υs' hυs' υ hυ => ?_⟩
          obtain ⟨n, hn'⟩ := Variants.exists_lookup_of_mem hυs'
          obtain ⟨k, hk', rfl⟩ := List.mem_iff_getElem.mp hυ
          cases hVn : Variants.lookup _ n with
          | none =>
              have hkf := hlenυ' n υs' ⟨hVn, hn'⟩ ▸ hk'
              exact (Compat.formed_iff hD (hcompatυ' n υs' ⟨hVn, hn'⟩ k hk' hkf)).mp
                (Ty.Formed.subst (hD.ctor_formed hd n _ (List.mem_map_of_mem (List.getElem_mem hkf)))
                  (TypeDecl.substParams_formed ha'))
          | some υs =>
              have hk := (hlenυ n υs υs' ⟨hVn, hn'⟩).symm ▸ hk'
              exact (ih n υs υs' ⟨hVn, hn'⟩ k hk hk').1.mp
                (hV υs (Variants.lookup_mem hVn) _ (List.getElem_mem hk))
        · rintro ⟨ha', hV'⟩
          refine ⟨hargsIff.mpr ha', fun υs hυs υ hυ => ?_⟩
          obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hυs
          have hne : Variants.lookup _ n ≠ none := hsub n (by rw [hn]; exact Option.some_ne_none _)
          obtain ⟨υs', hn'⟩ := Option.ne_none_iff_exists'.mp hne
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hυ
          have hk' := hlenυ n υs υs' ⟨hn, hn'⟩ ▸ hk
          exact (ih n υs υs' ⟨hn, hn'⟩ k hk hk').1.mpr
            (hV' υs' (Variants.lookup_mem hn') _ (List.getElem_mem hk'))
      · simp only [Ty.shape]
        rw [map_shape_idx hlenτ fun j hj => (hcompatτ j hj).toShape]
  case consVariants =>
      intros
      rename_i n _ _ _ he0 he1 _ _ hn hnone
      subst he0; subst he1
      refine ⟨?_, fun _ => by simp only [Ty.shape], fun _ _ => trivial⟩
      simp only [cons_iff, variants_iff]
      refine and_congr Iff.rfl ⟨fun h υs' hυs' => ?_, fun h => h _ (Variants.lookup_mem hn)⟩
      obtain ⟨m, hm⟩ := Variants.exists_lookup_of_mem hυs'
      by_cases hmn : m = n
      · subst hmn
        rw [hn] at hm
        cases hm
        exact h
      · rw [hnone m hmn] at hm
        cases hm
  case variantsCons =>
      intros
      rename_i n _ _ _ _ _ he0 he1 _ _ hlenτ hcompatτ hn hnone hlenυ _ ih
      subst he0; subst he1
      have hargsIff := forall_congr_idx (P := Ty.Formed D) (Q := Ty.Formed D) hlenτ
        fun j hj => Compat.formed_iff hD (hcompatτ j hj)
      have hυsIff := forall_congr_idx (P := Ty.Formed D) (Q := Ty.Formed D) hlenυ
        fun k hk => (ih k hk).1
      refine ⟨?_, fun _ => ?_, fun _ _ => trivial⟩
      · simp only [variants_iff, cons_iff]
        refine and_congr hargsIff ⟨fun h => hυsIff.mp (h _ (Variants.lookup_mem hn)), fun h υs₀ hυs₀ => ?_⟩
        obtain ⟨m, hm⟩ := Variants.exists_lookup_of_mem hυs₀
        by_cases hmn : m = n
        · subst hmn
          rw [hn] at hm
          cases hm
          exact hυsIff.mpr h
        · rw [hnone m hmn] at hm
          cases hm
      · simp only [Ty.shape]
        rw [map_shape_idx hlenτ fun j hj => (hcompatτ j hj).toShape]
  case variantsAdt =>
      intros
      rename_i he0 he1 hd hα hlenτ hlenT hcompatτ _ _ hσ hlenυ _ ih
      subst he0; subst he1; subst hσ
      have hargsIff := forall_congr_idx (P := Ty.Formed D) (Q := Ty.Formed D) hlenτ
        fun j hj => Compat.formed_iff hD (hcompatτ j hj)
      refine ⟨?_, fun _ => ?_, fun _ _ => trivial⟩
      · simp only [variants_iff, adt_iff]
        constructor
        · rintro ⟨ha, -⟩
          refine ⟨fun T_d' hd' => ?_, hargsIff.mp ha⟩
          have heq := hd.unique hd'
          subst heq
          exact ⟨by simp [hα], by omega⟩
        · rintro ⟨-, ha⟩
          refine ⟨hargsIff.mpr ha, fun υs hυs υ hυ => ?_⟩
          obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hυs
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hυ
          have hk' := hlenυ n υs hn ▸ hk
          exact (ih n υs hn k hk hk').1.mpr
            (Ty.Formed.subst (hD.ctor_formed hd n _ (List.mem_map_of_mem (List.getElem_mem hk')))
              (TypeDecl.substParams_formed ha))
      · simp only [Ty.shape]
        rw [map_shape_idx hlenτ fun j hj => (hcompatτ j hj).toShape]
  case fVariants => intros; subst_vars; trivial
  case refl =>
      intro _ _ _ _ _ he₀; subst he₀; exact ⟨Iff.rfl, fun _ => rfl, fun _ hM => hM⟩
  case resLoan =>
      intros; rename_i he₀ he₁ _ _ _ _ _ ihp ihc ihf
      subst he₀; subst he₁
      refine ⟨?_, fun hf => ?_, fun hm hM => ⟨ihc.1.trans (hM.1.trans ihp.1), ihf.2.2 hm hM.2⟩⟩
      · simp only [resLoan_iff]
        constructor
        · rintro ⟨a, b, c, e⟩
          exact ⟨ihp.1.mpr a, ihc.1.mp b, ihf.1.mp c, (ihc.2.1 b).symm.trans (e.trans (ihf.2.1 c))⟩
        · rintro ⟨a, b, c, e⟩
          have b' := ihc.1.mpr b
          have c' := ihf.1.mpr c
          exact ⟨ihp.1.mp a, b', c', (ihc.2.1 b').trans (e.trans (ihf.2.1 c').symm)⟩
      rw [resLoan_iff] at hf
      simpa only [Ty.shape] using ihc.2.1 hf.2.1
  case resBorrow =>
      intros; rename_i he₀ he₁ _ _ _ _ ihp ihf
      subst he₀; subst he₁
      refine ⟨by simp only [resBorrow_iff]; exact and_congr ihp.1 ihf.1.symm,
        fun hf => ?_, fun _ hM => ihp.1.trans (hM.trans ihf.1)⟩
      rw [resBorrow_iff] at hf
      simp only [Ty.shape, ihp.2.1 hf.1, (ihf.2.1 (ihf.1.mpr hf.2)).symm]
  case resLoanActivate =>
      intros; rename_i he₀ he₁ _ hd hcf hf ih
      subst he₀; subst he₁
      refine ⟨⟨fun hw => mutLoan_iff.mpr (resLoan_iff.mp hw).2.2.1, fun hw => ?_⟩,
        fun _ => by simpa only [Ty.shape] using hcf.toShape, fun _ hM => ⟨ih, hM⟩⟩
      have hw' := mutLoan_iff.mp hw
      have hc := (Compat.formed_iff hD hcf).mpr hw'
      exact resLoan_iff.mpr ⟨ih.mp hc, hc, hw', hcf.toShape⟩
  case resBorrowActivate =>
      intros; rename_i he₀ he₁ _ _
      subst he₀; subst he₁
      exact ⟨by simp only [resBorrow_iff, mutBorrow_iff]; exact and_comm, fun _ => by simp only [Ty.shape], fun _ hM => hM⟩
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ _ _ hpc hcf
      subst he₀; subst he₁
      have hp := Compat.formed_iff hD hpc
      have hc := Compat.formed_iff hD hcf
      refine ⟨?_, fun _ => by simpa only [Ty.shape] using hcf.toShape.symm, fun _ hM => hM.2⟩
      simp only [mutLoan_iff, resLoan_iff]
      exact ⟨fun hf => ⟨hp.mpr (hc.mpr hf), hc.mpr hf, hf, hcf.toShape⟩, fun hr => hr.2.2.1⟩
  case resBorrowRight =>
      intros; rename_i he₀ he₁
      subst he₀; subst he₁
      exact ⟨by simp only [resBorrow_iff, mutBorrow_iff]; exact and_comm, fun _ => by simp only [Ty.shape], fun _ hM => hM⟩
  case fResLoan =>
      intros; rename_i hv _ _ ihc ihf
      subst hv
      exact ⟨ihc, ihf⟩
  case fResBorrow =>
      intros; rename_i hv _ ih
      subst hv
      exact ih
  case transRule =>
      intro _ _ _ _ _ _ _ _ ih₀ ih₁
      exact ⟨ih₀.1.trans ih₁.1, fun hf => (ih₀.2.1 hf).trans (ih₁.2.1 (ih₀.1.mp hf)),
        fun hm hM => ih₀.2.2 hm (ih₁.2.2 hm hM)⟩
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ _ he0 he1 _ _ _ ihp ihc
      subst he0; subst he1
      refine ⟨by simp only [mutBorrow_iff]; exact and_congr ihp.1.symm ihc.1, fun hf => ?_,
        fun _ hM => ihc.1.trans (hM.trans ihp.1)⟩
      rw [mutBorrow_iff] at hf
      simp only [Ty.shape, (ihp.2.1 (ihp.1.mpr hf.1)).symm, ihc.2.1 hf.2]
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      refine ⟨by simp only [shrBorrow_iff]; exact ih.1, fun hf => ?_, fun _ _ => trivial⟩
      simp only [Ty.shape, ih.2.1 (shrBorrow_iff.mp hf)]
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      exact ⟨by simp only [mutLoan_iff]; exact ih.1,
        fun hf => by simpa only [Ty.shape] using ih.2.1 (mutLoan_iff.mp hf), ih.2.2⟩
  case shrLoan =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      exact ⟨by simp only [shrLoan_iff]; exact ih.1,
        fun hf => by simpa only [Ty.shape] using ih.2.1 (shrLoan_iff.mp hf), ih.2.2⟩
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ _ _ _ ih
      subst he0; subst he1
      exact ⟨by simp only [shrLoan_iff]; exact ih.1,
        fun hf => by simpa only [Ty.shape] using ih.2.1 (shrLoan_iff.mp hf), ih.2.2⟩
  case box =>
      intro _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      exact ⟨by simp only [box_iff]; exact ih.1,
        fun hf => by simp only [Ty.shape, ih.2.1 (box_iff.mp hf)], fun _ _ => trivial⟩
  case tuple =>
      intro _ _ _ _ _ τs τs' he0 he1 hlen _ ih
      subst he0; subst he1
      refine ⟨by simp only [tuple_iff]; exact forall_congr_idx hlen fun i hi => (ih i hi).1,
        fun hf => ?_, fun _ _ => trivial⟩
      rw [tuple_iff] at hf
      simp only [Ty.shape]
      rw [map_shape_idx hlen fun i hi => (ih i hi).2.1 (hf _ (List.getElem_mem hi))]
  case bot =>
      intro _ _ _ _ _ _ _ he0 he1 _ hc _ ihf
      subst he0; subst he1
      exact ⟨by simp only [bot_iff]; exact (Compat.formed_iff hD hc).symm,
        fun _ => by simpa only [Ty.shape] using hc.toShape.symm, fun _ _ => ihf⟩
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ _ ih
      subst he0; subst he1
      exact ⟨by simp only [mutLoan_iff]; exact ih.1,
        fun hf => by simpa only [Ty.shape] using ih.2.1 (mutLoan_iff.mp hf), ih.2.2⟩
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ _ ih
      subst he0; subst he1
      exact ⟨by simp only [shrLoan_iff]; exact ih.1,
        fun hf => by simpa only [Ty.shape] using ih.2.1 (shrLoan_iff.mp hf), ih.2.2⟩
  case mutLoanRightForget =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ _ ih ihf
      subst he0; subst he1
      exact ⟨by simp only [mutLoan_iff]; exact ih.1,
        fun hf => by simpa only [Ty.shape] using ih.2.1 hf, fun _ _ => ihf⟩
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      exact ⟨by simp only [mutLoan_iff]; exact ih.1,
        fun hf => by simpa only [Ty.shape] using ih.2.1 hf, ih.2.2⟩
  case shrLoanRight =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      exact ⟨by simp only [shrLoan_iff]; exact ih.1,
        fun hf => by simpa only [Ty.shape] using ih.2.1 hf, ih.2.2⟩
  case mutBorrowDeadRight =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ _ _ _ hc ihf
      subst he0; subst he1
      exact ⟨Compat.formed_iff hD hc, fun _ => hc.toShape, fun _ _ => ihf⟩
  case shrBorrowDeadRight =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ _ hc ihf
      subst he0; subst he1
      exact ⟨Compat.formed_iff hD hc, fun _ => hc.toShape, fun _ _ => ihf⟩
  case adt =>
      intro _ _ _ _ _ _ _ _ _ _ _ he0 he1 hd hlenα _ hlenτ _ ih
      subst he0; subst he1
      refine ⟨?_, fun hf => ?_, fun _ _ => trivial⟩
      · simp only [adt_iff, List.length_map, hlenα, hlenτ]
        exact and_congr Iff.rfl (forall_congr_idx hlenτ fun j hj => (ih j hj).1)
      · rw [adt_iff] at hf
        simp only [Ty.shape]
        rw [map_shape_idx hlenτ fun j hj => (ih j hj).2 (hf.2 _ (List.getElem_mem hj))]
  case cons =>
      intros; rename_i he0 he1 hlenτ hargs hlenυ _ ihf
      subst he0; subst he1
      refine ⟨?_, fun _ => ?_, fun _ _ => trivial⟩
      · simp only [cons_iff]
        exact and_congr (forall_congr_idx hlenτ fun j hj => Compat.formed_iff hD (hargs j hj))
          (forall_congr_idx hlenυ fun k hk => (ihf k hk).1)
      · simp only [Ty.shape]
        rw [map_shape_idx hlenτ fun j hj => (hargs j hj).toShape]
  case consAdt =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ he0 he1 hd hα hlenτ hargs _ hf hlenυ _ ihf _ _
      subst he0; subst he1; subst hf
      have hargsIff := forall_congr_idx (P := Ty.Formed D) (Q := Ty.Formed D) hlenτ
        fun j hj => Compat.formed_iff hD (hargs j hj)
      refine ⟨?_, fun _ => ?_, fun _ _ => trivial⟩
      · simp only [cons_iff, adt_iff]
        constructor
        · rintro ⟨ha, -⟩
          refine ⟨fun T_d' hd' => ?_, hargsIff.mp ha⟩
          have heq := hd.unique hd'
          subst heq
          exact ⟨by simp [hα], by omega⟩
        · rintro ⟨-, ha⟩
          refine ⟨hargsIff.mpr ha, fun υ hυ => ?_⟩
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hυ
          exact (ihf k hk).1.mpr (fieldTypes_formed hD hd ha _ (List.getElem_mem _))
      · simp only [Ty.shape]
        rw [map_shape_idx hlenτ fun j hj => (hargs j hj).toShape]
  case adtStruct =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ he0 he1 hd hα _ hlenτ hargs hf hlenυ _ ihf _ _
      subst he0; subst he1; subst hf
      have hargsIff := forall_congr_idx (P := Ty.Formed D) (Q := Ty.Formed D) hlenτ
        fun j hj => Compat.formed_iff hD (hargs j hj)
      refine ⟨?_, fun _ => ?_, fun _ _ => trivial⟩
      · simp only [cons_iff, adt_iff]
        constructor
        · rintro ⟨-, ha⟩
          refine ⟨hargsIff.mp ha, fun υ hυ => ?_⟩
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hυ
          exact (ihf k (by omega)).1.mp (fieldTypes_formed hD hd ha _ (List.getElem_mem _))
        · rintro ⟨ha, -⟩
          refine ⟨fun T_d' hd' => ?_, hargsIff.mpr ha⟩
          have heq := hd.unique hd'
          subst heq
          exact ⟨by simp [hα], by omega⟩
      · simp only [Ty.shape]
        rw [map_shape_idx hlenτ fun j hj => (hargs j hj).toShape]
  case covariant => intro _ _ _ _ _ ih; exact ⟨ih.1, ih.2.1⟩
  case contravariant =>
      intro _ _ _ _ _ ih; exact ⟨ih.1.symm, fun hf => (ih.2.1 (ih.1.mpr hf)).symm⟩
  case invariant => intro _ _ _ _ _ _ ih _; exact ⟨ih.1, ih.2.1⟩
  case fSubtype =>
      intros; rename_i _ _ ihs ihf
      exact ihs.2.2 rfl ihf
  case fVar => intros; subst_vars; trivial
  case fBox => intros; subst_vars; trivial
  case fTuple => intros; subst_vars; trivial
  case fLit => intros; subst_vars; trivial
  case fMutBorrow =>
      intros; rename_i hv _ _ ih _
      subst hv
      exact ih.1
  case fShrBorrow => intros; subst_vars; trivial
  case fMutLoan =>
      intros; rename_i hv _ _ ih
      subst hv
      exact ih
  case fShrLoan =>
      intros; rename_i hv _ _ ih
      subst hv
      exact ih
  case fAdt => intros; subst_vars; trivial
  case fCons => intros; subst_vars; trivial
  case fStruct => intros; subst_vars; trivial
  case fBot => intros; subst_vars; trivial
  case fnPtr =>
      intro Γ Γ_fb _ _ _ _ v₀ v₁ γ _ n _ C C' τs τs' τ τ' βs ιs _ hΓ_fb hv₀ hv₁ hlen _ _ _ _ _ _ _ _
        _ _ _ ihargs ihret
      subst hΓ_fb
      unfold Ty.replaceDead at hv₀ hv₁
      have hfn : forgetMotive D v₀ := by
        obtain ⟨_, _, _, rfl⟩ := Ty.eq_fnPtr_of_mapOptLifetimes hv₀
        trivial
      have hiff : v₀.Formed D ↔ v₁.Formed D := by
        rw [← Ty.Formed.mapOptLifetimes_iff (Γ.replaceDead γ) v₀,
          ← Ty.Formed.mapOptLifetimes_iff (Γ.replaceDead γ) v₁, hv₀, hv₁]
        simp only [fnPtr_iff]
        refine and_congr (forall_congr_idx hlen fun i hi => ?_) ?_
        · have := (ihargs i hi).1
          simp only [Ty.Formed.open_iff] at this
          exact this.symm
        · simpa only [Ty.Formed.open_iff] using ihret.1
      refine ⟨hiff, fun hf => ?_, fun _ _ => hfn⟩
      have hf' := (Ty.Formed.mapOptLifetimes_iff (Γ.replaceDead γ) v₀).mpr hf
      rw [hv₀, fnPtr_iff] at hf'
      rw [← Ty.shape_mapOptLifetimes (Γ.replaceDead γ) v₀,
        ← Ty.shape_mapOptLifetimes (Γ.replaceDead γ) v₁, hv₀, hv₁]
      have hr := ihret.2.1 ((Ty.Formed.open_iff _ _ _).mpr hf'.2)
      simp only [Ty.shape_openBody] at hr
      simp only [Ty.shape, hr]
      rw [map_shape_idx hlen fun i hi => ?_]
      have hi' := (ihargs i hi).1.mpr ((Ty.Formed.open_iff _ _ _).mpr (hf'.1 _ (List.getElem_mem hi)))
      have := (ihargs i hi).2.1 hi'
      simp only [Ty.shape_openBody] at this
      exact this.symm
  case fFnPtr => intros; subst_vars; trivial
  case sharedResLoan =>
      intros; rename_i hsh he₀ he₁ _ _ hp _ _ ihc ihf
      subst he₀; subst he₁; subst hsh
      refine ⟨?_, fun hf => ?_, nofun⟩
      · simp only [resLoan_iff]
        constructor
        · rintro ⟨a, b, c, e⟩
          exact ⟨(Compat.formed_iff hD hp).mp a, ihc.1.mp b, ihf.1.mp c, (ihc.2.1 b).symm.trans (e.trans (ihf.2.1 c))⟩
        · rintro ⟨a, b, c, e⟩
          have b' := ihc.1.mpr b
          have c' := ihf.1.mpr c
          exact ⟨(Compat.formed_iff hD hp).mpr a, b', c', (ihc.2.1 b').trans (e.trans (ihf.2.1 c').symm)⟩
      simpa only [Ty.shape] using ihc.2.1 (resLoan_iff.mp hf).2.1
  case sharedResLoanActivate =>
      intros; rename_i hsh he₀ he₁ hd hpc hcf
      subst he₀; subst he₁; subst hsh
      refine ⟨⟨fun hw => mutLoan_iff.mpr (resLoan_iff.mp hw).2.2.1, fun hf => ?_⟩,
        fun _ => by simpa only [Ty.shape] using hcf.toShape, nofun⟩
      have hf' := mutLoan_iff.mp hf
      have hc := (Compat.formed_iff hD hcf).mpr hf'
      exact resLoan_iff.mpr ⟨(Compat.formed_iff hD hpc).mpr hc, hc, hf', hcf.toShape⟩
  case sharedBot =>
      intro _ _ _ _ _ _ _ hsh he0 he1 hc
      subst he0; subst he1; subst hsh
      exact ⟨by simp only [bot_iff]; exact Compat.formed_iff hD hc,
        fun _ => by simpa only [Ty.shape] using hc.toShape, nofun⟩
  case sharedMutBorrowDeadRight =>
      intro _ _ _ _ _ _ _ _ _ hsh he0 he1 _ hc
      subst he0; subst he1; subst hsh
      exact ⟨Compat.formed_iff hD hc, fun _ => hc.toShape, nofun⟩
  case sharedShrBorrowDeadRight =>
      intro _ _ _ _ _ _ _ _ hsh he0 he1 _ hc
      subst he0; subst he1; subst hsh
      exact ⟨Compat.formed_iff hD hc, fun _ => hc.toShape, nofun⟩
  case sharedShrLoanLeft =>
      intro _ _ _ _ _ _ _ _ hsh he0 he1 _ ih
      subst he0; subst he1; subst hsh
      exact ⟨by simp only [shrLoan_iff]; exact ih.1,
        fun hf => by simpa only [Ty.shape] using ih.2.1 (shrLoan_iff.mp hf), nofun⟩
  case sharedMutLoanRight =>
      intro _ _ _ _ _ _ _ _ hsh he0 he1 _ ih
      subst he0; subst he1; subst hsh
      exact ⟨by simp only [mutLoan_iff]; exact ih.1,
        fun hf => by simpa only [Ty.shape] using ih.2.1 hf, nofun⟩

theorem SubtypeM.formed_iff (hD : D.WellFormed) {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {τ τ' : Ty}
    (h : SubtypeM D Δ Γ Α m τ τ') : τ.Formed D ↔ τ'.Formed D :=
  (subtypeM_formedAux hD h).1

open FormedAux

theorem FormedAux.envSubtype_formedAux (hD : D.WellFormed) {Γ : LftCtx} :
    ∀ (l l' : List (String × Ty)), Env.Subtype D Δ Γ ⟨l⟩ ⟨l'⟩ →
      (∀ p ∈ l, p.2.Formed D) → ∀ p ∈ l', p.2.Formed D
  | [], [], _, _ => by simp
  | (x, τ) :: l, (x', τ') :: l', h, hf => by
    simp only [Env.Subtype] at h
    obtain ⟨-, hs, h⟩ := h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (SubtypeM.formed_iff hD hs).mp (hf _ List.mem_cons_self)
    · exact FormedAux.envSubtype_formedAux hD l l' h (fun q hq => hf q (List.mem_cons_of_mem _ hq)) p hp
  | [], _ :: _, h, _ => by simp [Env.Subtype] at h
  | _ :: _, [], h, _ => by simp [Env.Subtype] at h

theorem FormedAux.forall₂_mem_right {α β : Type _} {R : α → β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → ∀ b ∈ l', ∃ a ∈ l, R a b
  | _, _, .nil, b, hb => by simp at hb
  | _, _, .cons h hs, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨a, ha, hr⟩ := FormedAux.forall₂_mem_right hs b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

theorem Env.Subtype.formed (hD : D.WellFormed) {Γ : LftCtx} {Ω Ω' : Env} (h : Env.Subtype D Δ Γ Ω Ω')
    (hf : Env.Formed D Ω) : Env.Formed D Ω' := by
  obtain ⟨l⟩ := Ω
  obtain ⟨l'⟩ := Ω'
  intro x τ hx
  exact envSubtype_formedAux hD l l' h (fun p hp => hf p.1 p.2 hp) (x, τ) hx

theorem Ty.EndLifetimes.formed (hD : D.WellFormed) {Γ : LftCtx} {τ τ' : Ty} (h : Ty.EndLifetimes D Γ τ τ')
    (hf : τ.Formed D) : τ'.Formed D := by
  induction h with
  | lit h0 h1 => subst h0 h1; exact .lit _
  | var h0 h1 => subst h0 h1; exact .var _
  | symbolic h0 h1 => subst h0 h1; exact .symbolic _ _
  | box h0 h1 _ ih => subst h0 h1; exact .box (ih (box_iff.mp hf))
  | mutBorrowDead h0 h1 _ _ _ ihp ihc | mutBorrowLive h0 h1 _ _ _ ihp ihc =>
    subst h0 h1
    exact mutBorrow_iff.mpr ⟨ihp (mutBorrow_iff.mp hf).1, ihc (mutBorrow_iff.mp hf).2⟩
  | shrBorrowDead h0 h1 _ _ ih | shrBorrowLive h0 h1 _ _ ih =>
    subst h0 h1; exact .shrBorrow _ (ih (shrBorrow_iff.mp hf))
  | mutLoanDead h0 h1 _ _ ih | mutLoanLive h0 h1 _ _ ih =>
    subst h0 h1; exact .mutLoan _ (ih (mutLoan_iff.mp hf))
  | shrLoanDead h0 h1 _ _ ih | shrLoanLive h0 h1 _ _ ih =>
    subst h0 h1; exact .shrLoan _ (ih (shrLoan_iff.mp hf))
  | resBorrow h0 h1 _ _ _ _ ihp ihf =>
    subst h0 h1
    exact resBorrow_iff.mpr ⟨ihp (resBorrow_iff.mp hf).1, ihf (resBorrow_iff.mp hf).2⟩
  | resLoan h0 h1 _ _ _ hc hf' ihp ihc ihf =>
    subst h0 h1
    have := resLoan_iff.mp hf
    exact resLoan_iff.mpr ⟨ihp this.1, ihc this.2.1, ihf this.2.2.1, by rw [hc.shape, hf'.shape, this.2.2.2]⟩
  | bot h0 h1 hc => subst h0 h1; exact .bot ((Compat.formed_iff hD hc).mp (bot_iff.mp hf))
  | fnPtr h0 h1 _ _ hlen hlen' _ hcl _ hcl₀ _ _ ihs ih =>
    subst h0 h1 hcl₀
    have hf' := fnPtr_iff.mp hf
    refine fnPtr_iff.mpr ⟨fun υ hυ => ?_, (Ty.Formed.close_iff _ _ _).mpr (ih ((Ty.Formed.open_iff _ _ _).mpr hf'.2))⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hυ
    rw [hcl k (by omega)]
    exact (Ty.Formed.close_iff _ _ _).mpr
      (ihs k (by omega) ((Ty.Formed.open_iff _ _ _).mpr (hf'.1 _ (List.getElem_mem _))))
  | tuple h0 h1 hlen _ ih =>
    subst h0 h1
    have hf' := tuple_iff.mp hf
    refine tuple_iff.mpr fun υ hυ => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hυ
    exact ih k (by omega) (hf' _ (List.getElem_mem _))
  | adt h0 h1 hlenα _ hlen _ ih =>
    subst h0 h1
    have hf' := adt_iff.mp hf
    refine adt_iff.mpr ⟨fun T_d hd => by simpa [hlenα, hlen] using hf'.1 T_d hd, fun υ hυ => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hυ
    exact ih k (by omega) (hf'.2 _ (List.getElem_mem _))
  | cons h0 h1 hlenτ hargs hlenυ _ ih =>
    subst h0 h1
    have hf' := cons_iff.mp hf
    refine cons_iff.mpr ⟨fun υ hυ => ?_, fun υ hυ => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hυ
      exact (Compat.formed_iff hD (hargs k (by omega))).mp (hf'.1 _ (List.getElem_mem _))
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hυ
      exact ih k (by omega) (hf'.2 _ (List.getElem_mem _))
  | ifThenElse h0 h1 e₀ e₁ ih₀ ih₁ =>
    subst h0 h1
    have hf' := ite_iff.mp hf
    exact ite_iff.mpr ⟨ih₀ hf'.1, ih₁ hf'.2.1, by rw [e₀.shape, e₁.shape]; exact hf'.2.2⟩
  | variants h0 h1 hlenτ hargs _ hnone hlenυ _ ih =>
    subst h0 h1
    have hf' := variants_iff.mp hf
    refine variants_iff.mpr ⟨fun υ hυ => ?_, fun υs' hυs' υ hυ => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hυ
      exact (Compat.formed_iff hD (hargs k (by omega))).mp (hf'.1 _ (List.getElem_mem _))
    · obtain ⟨n, hn'⟩ := Variants.exists_lookup_of_mem hυs'
      have hne : Variants.lookup _ n ≠ none := fun h => by
        rw [(hnone n).mp h] at hn'; cases hn'
      obtain ⟨υs, hn⟩ := Option.ne_none_iff_exists'.mp hne
      obtain ⟨k, hk', rfl⟩ := List.mem_iff_getElem.mp hυ
      have hk := (hlenυ n υs υs' ⟨hn, hn'⟩).symm ▸ hk'
      exact ih n υs υs' ⟨hn, hn'⟩ k hk hk' (hf'.2 υs (Variants.lookup_mem hn) _ (List.getElem_mem hk))

theorem Ty.Expand.formed {s : SymbolicId} {b : Bool} {τ τ' : Ty} (h : Ty.Expand s b τ τ') (hf : τ.Formed D) :
    τ'.Formed D ∧ τ'.shape = τ.shape := by
  induction h using Ty.Expand.rec with
  | lit h0 h1 | var h0 h1 | bot h0 h1 | symbolic h0 h1 => subst h0 h1; exact ⟨hf, rfl⟩
  | tuple h0 h1 hlen _ ih =>
    subst h0 h1
    have hf' := tuple_iff.mp hf
    have ih' := fun i hi => ih i hi (hf' _ (List.getElem_mem hi))
    refine ⟨tuple_iff.mpr fun υ hυ => ?_, ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hυ
      exact (ih' k (by omega)).1
    · simp only [Ty.shape]
      rw [map_shape_idx hlen fun i hi => (ih' i hi).2.symm]
  | mutBorrow h0 h1 _ _ ihp ihc =>
    subst h0 h1
    have hf' := mutBorrow_iff.mp hf
    obtain ⟨a, e₁⟩ := ihp hf'.1
    obtain ⟨c, e₂⟩ := ihc hf'.2
    exact ⟨mutBorrow_iff.mpr ⟨a, c⟩, by simp only [Ty.shape, e₁, e₂]⟩
  | shrBorrow h0 h1 _ ih =>
    subst h0 h1
    obtain ⟨a, e⟩ := ih (shrBorrow_iff.mp hf)
    exact ⟨.shrBorrow _ a, by simp only [Ty.shape, e]⟩
  | resBorrow h0 h1 _ _ ihp ihf =>
    subst h0 h1
    have hf' := resBorrow_iff.mp hf
    obtain ⟨a, e₁⟩ := ihp hf'.1
    obtain ⟨c, e₂⟩ := ihf hf'.2
    exact ⟨resBorrow_iff.mpr ⟨a, c⟩, by simp only [Ty.shape, e₁, e₂]⟩
  | box h0 h1 _ ih =>
    subst h0 h1
    obtain ⟨a, e⟩ := ih (box_iff.mp hf)
    exact ⟨.box a, by simp only [Ty.shape, e]⟩
  | adt h0 h1 hlen _ ih =>
    subst h0 h1
    have hf' := adt_iff.mp hf
    have ih' := fun i hi => ih i hi (hf'.2 _ (List.getElem_mem hi))
    refine ⟨adt_iff.mpr ⟨fun T_d hd => by simpa [hlen] using hf'.1 T_d hd, fun υ hυ => ?_⟩, ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hυ
      exact (ih' k (by omega)).1
    · simp only [Ty.shape]
      rw [map_shape_idx hlen fun i hi => (ih' i hi).2.symm]
  | cons h0 h1 hlen _ ih =>
    subst h0 h1
    have hf' := cons_iff.mp hf
    refine ⟨cons_iff.mpr ⟨hf'.1, fun υ hυ => ?_⟩, by simp only [Ty.shape]⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hυ
    exact (ih k (by omega) (hf'.2 _ (List.getElem_mem _))).1
  | mutLoan h0 h1 _ ih =>
    subst h0 h1
    obtain ⟨a, e⟩ := ih (mutLoan_iff.mp hf)
    exact ⟨.mutLoan _ a, by simp only [Ty.shape, e]⟩
  | shrLoan h0 h1 _ ih =>
    subst h0 h1
    obtain ⟨a, e⟩ := ih (shrLoan_iff.mp hf)
    exact ⟨.shrLoan _ a, by simp only [Ty.shape, e]⟩
  | resLoan h0 h1 _ _ _ ihp ihc ihf =>
    subst h0 h1
    have hf' := resLoan_iff.mp hf
    obtain ⟨a, _⟩ := ihp hf'.1
    obtain ⟨c, e⟩ := ihc hf'.2.1
    obtain ⟨d, e'⟩ := ihf hf'.2.2.1
    exact ⟨resLoan_iff.mpr ⟨a, c, d, e.trans (hf'.2.2.2.trans e'.symm)⟩, by simp only [Ty.shape, e]⟩
  | fnPtr h0 h1 _ hlen hlen' _ hcl _ hcl₀ ihs ih =>
    subst h0 h1 hcl₀
    have hf' := fnPtr_iff.mp hf
    obtain ⟨a, e⟩ := ih ((Ty.Formed.open_iff _ _ _).mpr hf'.2)
    have hk := fun k (hk : k < _) => ihs k hk ((Ty.Formed.open_iff _ _ _).mpr (hf'.1 _ (List.getElem_mem hk)))
    refine ⟨fnPtr_iff.mpr ⟨fun υ hυ => ?_, (Ty.Formed.close_iff _ _ _).mpr a⟩, ?_⟩
    · obtain ⟨k, hk', rfl⟩ := List.mem_iff_getElem.mp hυ
      rw [hcl k (by omega)]
      exact (Ty.Formed.close_iff _ _ _).mpr (hk k (by omega)).1
    · simp only [Ty.shape, Ty.shape_closeLft, e, Ty.shape_openLft]
      rw [map_shape_idx (hlen.symm) fun i hi => ?_]
      rw [hcl i (by omega), Ty.shape_closeLft, (hk i (by omega)).2, Ty.shape_openLft]
  | ifThenElseTrue h0 hb _ ih =>
    subst h0 hb
    obtain ⟨a, e⟩ := ih (ite_iff.mp hf).1
    exact ⟨a, by simp only [Ty.shape, e]⟩
  | ifThenElseFalse h0 hb _ ih =>
    subst h0 hb
    have hf' := ite_iff.mp hf
    obtain ⟨a, e⟩ := ih hf'.2.1
    exact ⟨a, by simp only [Ty.shape, e, hf'.2.2]⟩
  | ifThenElseOther h0 _ h1 _ _ ih₀ ih₁ =>
    subst h0 h1
    have hf' := ite_iff.mp hf
    obtain ⟨a, e₀⟩ := ih₀ hf'.1
    obtain ⟨c, e₁⟩ := ih₁ hf'.2.1
    exact ⟨ite_iff.mpr ⟨a, c, by rw [e₀, e₁]; exact hf'.2.2⟩, by simp only [Ty.shape, e₀]⟩
  | variants h0 h1 _ hnone hlenυ _ ih =>
    subst h0 h1
    have hf' := variants_iff.mp hf
    refine ⟨variants_iff.mpr ⟨hf'.1, fun υs' hυs' υ hυ => ?_⟩, by simp only [Ty.shape]⟩
    obtain ⟨n, hn'⟩ := Variants.exists_lookup_of_mem hυs'
    have hne : Variants.lookup _ n ≠ none := fun h => by
      rw [(hnone n).mp h] at hn'; cases hn'
    obtain ⟨υs, hn⟩ := Option.ne_none_iff_exists'.mp hne
    obtain ⟨k, hk', rfl⟩ := List.mem_iff_getElem.mp hυ
    have hk := (hlenυ n υs υs' ⟨hn, hn'⟩).symm ▸ hk'
    exact (ih n υs υs' ⟨hn, hn'⟩ k hk hk' (hf'.2 υs (Variants.lookup_mem hn) _ (List.getElem_mem hk))).1

theorem Env.Expand.formed {s : SymbolicId} {b : Bool} {Ω Ω' : Env} (h : Env.Expand s b Ω Ω')
    (hf : Env.Formed D Ω) : Env.Formed D Ω' := by
  intro x τ' hx
  obtain ⟨⟨y, τ⟩, hy, -, he⟩ := forall₂_mem_right h (x, τ') hx
  exact (Ty.Expand.formed he (hf y τ hy)).1

end BorrowCheck.BC
