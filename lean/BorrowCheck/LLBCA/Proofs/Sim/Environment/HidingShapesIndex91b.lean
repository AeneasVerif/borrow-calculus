module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesIndex87

@[expose] public section

/-! # The replay of a forgettability premise (round m91D)

Proof-only (`reports/bc3-wD-m91.md`). Pure BC. Round m87D's index lemma
`BC.SubtypeTF.replay_m87D` takes the replay of a `Forgettable … false` premise as a hypothesis
(`BC.ForgetReplay_m87D`). This file proves it at well-formed types **for every head but an ADT**
(`BC.forgetReplayWF_of_adt_m91D`): by strong induction on the size of the type, the premises of
the structural rule matching the head are read back by `BC.Forgettable.forgetHead` (which needs
a well-formed type, hence the premise added in `BC.ForgetReplayWF_m91D`) and the rule is
rebuilt at the new index; the parts behind an indirection are index-free
(`BC.Forgettable.change_alpha_inside`); a shared loan's side condition is replayed exactly as
Subtype-SharedLoan-Subsumed is (dead, below a member of the new index, or covered — excluded by
`BC.Ty.Unc_m87D`).

ADT heads are the named hypothesis `BC.ForgetReplayAdt_m91D`. At a **structure** it reduces to
its instantiated field types (`BC.forgetReplayAdt_struct_m91D`, one unfolding, rebuilt by
Forgettable-Struct); a full induction would need the nesting of structures without indirection
to be well founded, which `BC.DeclCtx.WellFormed` does not state. At an **enum** reached through
Forgettable-Subtype the premises of Forgettable-Adt are not read back by `ForgetHead`. -/

namespace BorrowCheck.BC

/-- Proof-only (round m91D): **`BC.ForgetReplay_m87D` at well-formed types** (a definition). -/
def ForgetReplayWF_m91D (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ (Γ : LftCtx) (B Α Α' : LftSet) (τ : Ty), τ.WellFormed D Δ →
    Forgettable D Δ Γ Α false τ → LftSet.IdxRel_m87D Γ B Α Α' → Ty.Unc_m87D D Γ B τ →
    Forgettable D Δ Γ Α' false τ

/-- Proof-only (round m91D): **the ADT instances of `BC.ForgetReplayWF_m91D`** (a definition;
    not proved). Verdict: TRUE-argued at structures whose nesting without indirection is well
    founded (`BC.forgetReplayAdt_struct_m91D` is the unfolding step); UNKNOWN at enums reached
    through Forgettable-Subtype (round m87D: the rebuild needs Forgettable-Adt, whose premises
    `BC.ForgetHead` does not keep). -/
def ForgetReplayAdt_m91D (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ (Γ : LftCtx) (B Α Α' : LftSet) (T : String) (αs : List (Option LftVar)) (τs : List Ty),
    (Ty.adt T αs τs).WellFormed D Δ → Forgettable D Δ Γ Α false (.adt T αs τs) →
    LftSet.IdxRel_m87D Γ B Α Α' → Ty.Unc_m87D D Γ B (.adt T αs τs) →
    Forgettable D Δ Γ Α' false (.adt T αs τs)

/-- The side condition of Forgettable-SharedLoan outside an indirection replays. -/
theorem LftSet.IdxRel_m87D.shrSide_m91D {Γ : LftCtx} {B Α Α' : LftSet} {β : Option Lifetime}
    (hI : LftSet.IdxRel_m87D Γ B Α Α')
    (hU : LftDead Γ β ∨ ¬ LftSet.Covers_m87D Γ B β)
    (h : LftDead Γ β ∨ ∃ γ ∈ Α, LftLe Γ β γ) : LftDead Γ β ∨ ∃ γ ∈ Α', LftLe Γ β γ := by
  rcases h with hd | ⟨γ, hγ, hle⟩
  · exact Or.inl hd
  · rcases hI γ hγ with hd | ⟨δ, hδ, hle'⟩ | ⟨g, hg, hγg, hgd⟩
    · exact Or.inl (hd.leDead hle)
    · exact Or.inr ⟨δ, hδ, hle.trans hle'⟩
    · rcases hU with hd | hn
      · exact Or.inl hd
      · exact absurd ⟨g, hg, hle.trans hγg, hgd⟩ hn

/-- **The replay of a forgettability premise at well-formed types, from its ADT instances**
    (proved): by strong induction on the size of the type. -/
theorem forgetReplayWF_of_adt_m91D {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (hA : ForgetReplayAdt_m91D D Δ) : ForgetReplayWF_m91D D Δ := by
  suffices h : ∀ (n : Nat) (τ : Ty), sizeOf τ = n → ∀ (Γ : LftCtx) (B Α Α' : LftSet),
      τ.WellFormed D Δ → Forgettable D Δ Γ Α false τ → LftSet.IdxRel_m87D Γ B Α Α' →
      Ty.Unc_m87D D Γ B τ → Forgettable D Δ Γ Α' false τ from
    fun Γ B Α Α' τ hw hf hI hU => h _ τ rfl Γ B Α Α' hw hf hI hU
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro τ hn Γ B Α Α' hw hf hI hU
  have ih : ∀ τ', sizeOf τ' < sizeOf τ → ∀ (Α₁ Α₁' : LftSet),
      τ'.WellFormed D Δ → Forgettable D Δ Γ Α₁ false τ' → LftSet.IdxRel_m87D Γ B Α₁ Α₁' →
      Ty.Unc_m87D D Γ B τ' → Forgettable D Δ Γ Α₁' false τ' :=
    fun τ' hlt Α₁ Α₁' => ihn (sizeOf τ') (hn ▸ hlt) τ' rfl Γ B Α₁ Α₁'
  have hh := hf.forgetHead hD hw
  cases τ with
  | lit l => exact .lit rfl
  | symbolic s l => exact .symbolic rfl
  | var a => exact .var rfl hh
  | bot τ₀ => exact .bot rfl
  | fnPtr k C τs τ₀ => exact .fnPtr rfl
  | shrBorrow β τ₀ =>
      obtain ⟨β', rfl⟩ := LftVar.LC_nil_exists (Ty.WellFormed.shrBorrow_iff.mp hw).2
      exact .shrBorrow (β := β') (by rw [LftVar.monadLift_eq_ofOpt])
  | box τ₀ => exact .box rfl hh.change_alpha_inside
  | mutBorrow β p c =>
      obtain ⟨β', rfl⟩ := LftVar.LC_nil_exists (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.2
      simp only [ForgetHead, LftVar.toFree?_ofOpt] at hh
      exact .mutBorrow (β := β') (by rw [LftVar.monadLift_eq_ofOpt]) hh.1 hh.2.change_alpha_inside
  | resBorrow α p β f =>
      obtain ⟨-, -, -, hαc, hβc⟩ := Ty.WellFormed.resBorrow_iff.mp hw
      obtain ⟨α', rfl⟩ := LftVar.LC_nil_exists hαc
      obtain ⟨β', rfl⟩ := LftVar.LC_nil_exists hβc
      simp only [ForgetHead, LftVar.toFree?_ofOpt] at hh
      exact .resBorrow (α := α') (β := β') (by rw [LftVar.monadLift_eq_ofOpt,
        LftVar.monadLift_eq_ofOpt]) (.mutBorrow rfl hh.1 hh.2.change_alpha_inside)
  | tuple τs =>
      have hws := Ty.WellFormed.tuple_iff.mp hw
      have hUs := hU.inv_tuple
      simp only [ForgetHead] at hh
      refine .tuple rfl fun i hi => ?_
      have hm := List.getElem_mem hi
      exact ih τs[i] (by simp only [Ty.tuple.sizeOf_spec]; have := List.sizeOf_lt_of_mem hm; omega)
        Α Α' (hws _ hm) (hh _ hm) hI (hUs _ hm)
  | mutLoan β τ₀ =>
      obtain ⟨hw₀, hβc⟩ := Ty.WellFormed.mutLoan_iff.mp hw
      obtain ⟨β', rfl⟩ := LftVar.LC_nil_exists hβc
      simp only [ForgetHead, LftVar.toFree?_ofOpt, Bool.false_eq_true, false_or] at hh
      exact .mutLoan (β := β') (by rw [LftVar.monadLift_eq_ofOpt])
        (ih τ₀ (by simp only [Ty.mutLoan.sizeOf_spec]; omega) Α Α' hw₀ hh.2.1 hI
          hU.inv_mutLoan) (Or.inr hh.1)
  | shrLoan β τ₀ =>
      obtain ⟨hw₀, hβc⟩ := Ty.WellFormed.shrLoan_iff.mp hw
      obtain ⟨β', rfl⟩ := LftVar.LC_nil_exists hβc
      obtain ⟨hside, hU₀⟩ := hU.inv_shrLoan
      simp only [ForgetHead, LftVar.toFree?_ofOpt, Bool.false_eq_true, false_or] at hh hside
      have hI' : LftSet.IdxRel_m87D Γ B (insert β' Α) (Α' ∪ {β'}) := by
        rw [Finset.union_comm, ← Finset.insert_eq]
        exact hI.insert_le LftLe.refl
      exact .shrLoan (β := β') (by rw [LftVar.monadLift_eq_ofOpt])
        (ih τ₀ (by simp only [Ty.shrLoan.sizeOf_spec]; omega) _ _ hw₀ hh.2.1 hI' hU₀)
        (Or.inr (hI.shrSide_m91D hside hh.1))
  | resLoan α p c β f =>
      obtain ⟨-, -, -, -, hwf, hαc, hβc⟩ := Ty.WellFormed.resLoan_iff.mp hw
      obtain ⟨α', rfl⟩ := LftVar.LC_nil_exists hαc
      obtain ⟨β', rfl⟩ := LftVar.LC_nil_exists hβc
      simp only [ForgetHead, LftVar.toFree?_ofOpt, Bool.false_eq_true, false_or] at hh
      exact .resLoan (α := α') (β := β') (by rw [LftVar.monadLift_eq_ofOpt,
        LftVar.monadLift_eq_ofOpt]) (.mutBorrow rfl hh.1.1 hh.1.2.change_alpha_inside)
        (.mutLoan rfl (ih f (by simp only [Ty.resLoan.sizeOf_spec]; omega) Α Α' hwf hh.2.2.1 hI
          hU.inv_resLoan.2) (Or.inr hh.2.1))
  | variants T τs V =>
      obtain ⟨-, ⟨T_d, hd, hlenτ, hlenV, hlens, -⟩, -⟩ := Ty.WellFormedL.variants_iff.mp hw.toL
      have hwυ := (Ty.WellFormed.variants_inv hw).2
      have hUs := hU.inv_variants
      simp only [ForgetHead] at hh
      refine .variants rfl hd hlenτ hlenV.symm (fun m υs h => (hlens m υs h).symm)
        fun m υs h k hk => ?_
      have hm := Variants.lookup_mem h
      have hmk := List.getElem_mem hk
      have h1 := List.sizeOf_lt_of_mem hmk
      have h2 := List.sizeOf_lt_of_mem hm
      exact ih υs[k] (by
          simp only [Ty.variants.sizeOf_spec, Option.some.sizeOf_spec] at h2 ⊢
          omega)
        Α Α' (hwυ m υs h k hk) (hh υs hm _ hmk) hI (hUs υs hm _ hmk)
  | ifThenElse s τ₀ τ₁ =>
      obtain ⟨-, hw₀, hw₁⟩ := Ty.WellFormed.ifThenElse_iff.mp hw
      obtain ⟨hU₀, hU₁⟩ := hU.inv_ifThenElse
      simp only [ForgetHead] at hh
      exact .ifThenElse rfl
        (ih τ₀ (by simp only [Ty.ifThenElse.sizeOf_spec]; omega) Α Α' hw₀ hh.1 hI hU₀)
        (ih τ₁ (by simp only [Ty.ifThenElse.sizeOf_spec]; omega) Α Α' hw₁ hh.2 hI hU₁)
  | cons T k τs υs =>
      obtain ⟨-, ⟨T_d, hT, hlenτ, hk, hlenυ, -⟩, hwυ⟩ := Ty.WellFormed.cons_iff.mp hw
      have hUs := hU.inv_cons
      simp only [ForgetHead] at hh
      refine .cons rfl hT hlenτ hk
        (by simpa [TypeDecl.fieldTypes, Constructor.types] using hlenυ.symm) fun j hj => ?_
      have hm := List.getElem_mem hj
      exact ih υs[j] (by simp only [Ty.cons.sizeOf_spec]; have := List.sizeOf_lt_of_mem hm; omega)
        Α Α' (hwυ _ hm) (hh _ hm) hI (hUs _ hm)
  | adt T αs τs => exact hA Γ B Α Α' T αs τs hw hf hI hU

/-- **The structure step** (proved): at a folded structure, the replay of a forgettability
    premise follows from the replay at its instantiated field types (one unfolding: the field
    premises are read back by `BC.Forgettable.forgetHead`, the rule rebuilt is
    Forgettable-Struct). -/
theorem forgetReplayAdt_struct_m91D {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (hR : ForgetReplayWF_m91D D Δ) {Γ : LftCtx} {B Α Α' : LftSet} {T : String}
    {αs : List (Option Lifetime)} {τs : List Ty} {T_d : TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hone : T_d.constructors.length = 1) (hex : T_d.ctorExists 0 = [])
    (hw : (Ty.adt T (αs.map LftVar.ofOpt) τs).WellFormed D Δ)
    (hf : Forgettable D Δ Γ Α false (.adt T (αs.map LftVar.ofOpt) τs))
    (hI : LftSet.IdxRel_m87D Γ B Α Α')
    (hU : Ty.Unc_m87D D Γ B (.adt T (αs.map LftVar.ofOpt) τs)) :
    Forgettable D Δ Γ Α' false (.adt T (αs.map LftVar.ofOpt) τs) := by
  have hh := hf.forgetHead hD hw
  simp only [ForgetHead] at hh
  obtain ⟨⟨T_d', hT', hlenα, hlenτ⟩, -, -⟩ := Ty.WellFormed.adt_iff.mp hw
  cases hT.unique hT'
  have hUf := hU.inv_adtFields hT
  have hwf := TypeDecl.fieldTypes_wellFormed (n := 0) hD hT hw
  have he : T_d.fieldTypesExists 0 αs τs (List.replicate 0 none) = T_d.fieldTypes 0 αs τs :=
    TypeDecl.fieldTypesExists_replicate_none T_d 0 αs τs 0
  have hmem : ∀ k (hk : k < (T_d.fieldTypes 0 αs τs).length),
      (T_d.fieldTypes 0 αs τs)[k] ∈ T_d.fieldTypesExists 0
        ((αs.map LftVar.ofOpt).map LftVar.toFree?) τs (List.replicate 0 none) := by
    intro k hk
    simp only [List.map_map, Function.comp_def, LftVar.toFree?_ofOpt, List.map_id', he]
    exact List.getElem_mem hk
  refine .struct rfl hT (by simpa using hlenα) hlenτ hone hex rfl fun k hk => ?_
  have hk' : k < (T_d.fieldTypes 0 αs τs).length := by
    simpa [TypeDecl.fieldTypes, Constructor.types] using hk
  have hek : (T_d.fieldTypes 0 αs τs)[k] =
      Ty.subst (T_d.substParams αs τs) (T_d.ctor 0).fields[k] := by
    simp [TypeDecl.fieldTypes, Constructor.types]
  rw [← hek]
  exact hR Γ B Α Α' _ (hwf k hk') (hh T_d hT 0 _ _ (hmem k hk')) hI (hUf k hk')

/-- Proof-only (round m91D): **`BC.CoreReplay_m87D` with a well-formedness premise** (a
    definition; not proved). Verdict: TRUE-argued: `BC.Subtype.toTransFree` at the well-formed
    source, then `BC.SubtypeTF.replayWF_m91D` itself; the current type of a reserved loan is a
    strict subterm of it. The induction is not done, and no size measure supports it: along a
    trans-free derivation the source moves to the instantiated field types of a structure
    (Subtype-Adt-Struct, the round trip), which are not smaller, and declared field types may
    themselves hold reserved-loan types (WfVariance-ReservedLoan), whose current types may
    mention the structure again. -/
def CoreReplayWF_m91D (D : DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ (Γ : LftCtx) (B Α Α' : LftSet) (τ τ' : Ty), τ.WellFormed D Δ → Subtype D Δ Γ Α τ τ' →
    LftSet.IdxRel_m87D Γ B Α Α' → Ty.Unc_m87D D Γ B τ → Subtype D Δ Γ Α' τ τ'

/-- **H1a at well-formed sources** (proved, round m91D, from the well-formed replay hypotheses):
    `BC.SubtypeTF.replay_m87D` with the source's well-formedness threaded through the
    derivation, so that the forgettability premises are replayed by `BC.ForgetReplayWF_m91D`
    (proved for every head but an ADT, `BC.forgetReplayWF_of_adt_m91D`) and the core premises by
    `BC.CoreReplayWF_m91D`. -/
theorem SubtypeTF.replayWF_m91D {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (hF : ForgetReplayWF_m91D D Δ) (hS : CoreReplayWF_m91D D Δ) {Γ : LftCtx} {Α : LftSet}
    {v₀ v₁ : Ty} (h : SubtypeTF D Δ Γ Α v₀ v₁) :
    ∀ (B Α' : LftSet), LftSet.IdxRel_m87D Γ B Α Α' → Ty.Unc_m87D D Γ B v₀ →
      v₀.WellFormed D Δ → SubtypeTF D Δ Γ Α' v₀ v₁ := by
  refine SubtypeTF.rec
    (motive_1 := fun Γ Α v₀ v₁ _ =>
      ∀ (B Α' : LftSet), LftSet.IdxRel_m87D Γ B Α Α' → Ty.Unc_m87D D Γ B v₀ →
        v₀.WellFormed D Δ → SubtypeTF D Δ Γ Α' v₀ v₁)
    (motive_2 := fun _ _ _ _ _ => True)
    ?refl ?literalValue ?symbolicElim ?symbolicSubtype ?ifThenElse
    ?symbolicLeft ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?resLoanLeft ?resBorrowLeft ?resLoanRight ?resBorrowRight
    ?shrLoanSubsumed ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRightForget ?mutLoanRight ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?adtStructAdt ?fnPtr ?variants ?consVariants ?variantsAdt ?adtVariants ?variantsStruct
    ?variantsCons ?covariant ?contravariant ?invariant h
  case refl => intro _ _ _ _ he₀ _ _ _ _ _; exact .refl he₀
  case literalValue =>
      intro _ _ _ _ _ h₀ h₁ _ _ _ _ _
      exact .literalValue h₀ h₁
  case symbolicElim =>
      intro _ _ _ _ _ _ h₀ h₁ _ _ _ _ _
      exact .symbolicElim h₀ h₁
  case symbolicSubtype =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih B Α' hI _ _
      exact .symbolicSubtype he₀ he₁ (ih B Α' hI Ty.Unc_m87D.lit (Ty.WellFormed.lit_iff.mpr trivial))
  case ifThenElse =>
      intro _ _ _ _ _ _ _ _ _ he₀ he₁ _ _ ih₀ ih₁ B Α' hI hU hw
      obtain ⟨hU₀, hU₁⟩ := (he₀ ▸ hU).inv_ifThenElse
      obtain ⟨-, hw₀, hw₁⟩ := Ty.WellFormed.ifThenElse_iff.mp (he₀ ▸ hw)
      exact .ifThenElse he₀ he₁ (ih₀ B Α' hI hU₀ hw₀) (ih₁ B Α' hI hU₁ hw₁)
  case symbolicLeft =>
      intro _ _ _ _ _ _ he _ ih B Α' hI _ _
      exact .symbolicLeft he (ih B Α' hI Ty.Unc_m87D.lit (Ty.WellFormed.lit_iff.mpr trivial))
  case mutBorrow =>
      intro _ _ _ _ α _ _ _ _ _ he₀ he₁ hle hp _ hwf _ ihc B Α' hI hU hw
      have hUc := (he₀ ▸ hU).inv_mutBorrow
      rw [LftVar.toFree?_bind_free] at hUc
      have hwc := (Ty.WellFormed.mutBorrow_iff.mp (he₀ ▸ hw)).2.2.1
      exact .mutBorrow he₀ he₁ hle hp (ihc _ _ (hI.filterLe α) hUc hwc) hwf
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hle hss _ _ _ _ _
      exact .shrBorrow he₀ he₁ hle hss
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hle _ ih B Α' hI hU hw
      exact .mutLoan he₀ he₁ hle (ih B Α' hI (he₀ ▸ hU).inv_mutLoan
        (Ty.WellFormed.mutLoan_iff.mp (he₀ ▸ hw)).1)
  case shrLoan =>
      intro _ _ _ _ _ β _ _ he₀ he₁ hle _ ih B Α' hI hU hw
      exact .shrLoan he₀ he₁ hle
        (ih B (insert β Α') (hI.insert_le LftLe.refl) (he₀ ▸ hU).inv_shrLoan.2
          (Ty.WellFormed.shrLoan_iff.mp (he₀ ▸ hw)).1)
  case resLoan =>
      intro _ _ _ _ α _ _ _ _ _ _ _ _ _ he₀ he₁ hα hβ hp _ _ hwf _ ihc ihf B Α' hI hU hw
      obtain ⟨hUc, hUf⟩ := (he₀ ▸ hU).inv_resLoan
      rw [LftVar.toFree?_bind_free] at hUc
      obtain ⟨-, -, -, hwc, hwf', -⟩ := Ty.WellFormed.resLoan_iff.mp (he₀ ▸ hw)
      exact .resLoan he₀ he₁ hα hβ hp (ihc _ _ (hI.filterLe α) hUc hwc) (ihf B Α' hI hUf hwf')
        hwf
  case resBorrow =>
      intro _ _ _ _ _ _ β _ _ _ _ _ he₀ he₁ hα hβ _ hf hwf ihp _ B Α' hI hU hw
      have hUp := (he₀ ▸ hU).inv_resBorrow
      rw [LftVar.toFree?_bind_free] at hUp
      have hwp := (Ty.WellFormed.resBorrow_iff.mp (he₀ ▸ hw)).2.1
      exact .resBorrow he₀ he₁ hα hβ (ihp _ _ (hI.filterLe β) hUp hwp) hf hwf
  case resLoanLeft =>
      intro Γ _ _ _ α _ _ _ _ _ he hpc hcf hs hce hf _ hwf ih B Α' hI hU hw
      obtain ⟨hUc, hUf⟩ := (he ▸ hU).inv_resLoan
      rw [LftVar.toFree?_bind_free] at hUc
      obtain ⟨-, -, -, hwc, hwf', -, hβc⟩ := Ty.WellFormed.resLoan_iff.mp (he ▸ hw)
      exact .resLoanLeft he hpc hcf (hS Γ _ _ _ _ _ hwc hs (hI.filterLe α) hUc) hce hf
        (ih B Α' hI (Ty.Unc_m87D.mutLoan hUf) (Ty.WellFormed.mutLoan_iff.mpr ⟨hwf', hβc⟩)) hwf
  case resBorrowLeft =>
      intro _ _ _ _ _ _ _ _ he hd _ ih B Α' hI hU hw
      obtain ⟨hpf, hwp, hwf, -, hβc⟩ := Ty.WellFormed.resBorrow_iff.mp (he ▸ hw)
      exact .resBorrowLeft he hd (ih B Α' hI (Ty.Unc_m87D.mutBorrow (he ▸ hU).inv_resBorrow)
        (Ty.WellFormed.mutBorrow_iff.mpr ⟨Compat.symm hpf, hwf, hwp, hβc⟩))
  case resLoanRight =>
      intro _ _ _ _ _ _ _ _ _ he hd hpc hcf _ hwp hwc ih B Α' hI hU hw
      exact .resLoanRight he hd hpc hcf (ih B Α' hI hU hw) hwp hwc
  case resBorrowRight =>
      intro _ _ _ _ _ _ _ _ he _ hwf ih B Α' hI hU hw
      exact .resBorrowRight he (ih B Α' hI hU hw) hwf
  case shrLoanSubsumed =>
      intro Γ _ _ _ α _ _ _ he₀ he₁ hmem hle _ ih B Α' hI hU hw
      obtain ⟨hside, hUc⟩ := (he₀ ▸ hU).inv_shrLoan
      rw [LftVar.toFree?_bind_free] at hside
      have hwc := (Ty.WellFormed.shrLoan_iff.mp (he₀ ▸ hw)).1
      rcases hI _ hmem with hdead | ⟨β', hmem', hle'⟩ | ⟨g, hg, hβg, hgd⟩
      · exact .shrLoanDeadLeft he₀ he₁ (LftDead.leDead hdead hle) (ih B Α' hI hUc hwc)
      · exact .shrLoanSubsumed he₀ he₁ hmem' (LftLe.trans hle hle') (ih B Α' hI hUc hwc)
      · rcases hside with hd | hnc
        · exact .shrLoanDeadLeft he₀ he₁ hd (ih B Α' hI hUc hwc)
        · exact absurd ⟨g, hg, hle.trans hβg, hgd⟩ hnc
  case box =>
      intro _ _ _ _ _ _ he₀ he₁ _ ih B Α' hI hU hw
      exact .box he₀ he₁ (ih B Α' hI (he₀ ▸ hU).inv_box (Ty.WellFormed.box_iff.mp (he₀ ▸ hw)))
  case tuple =>
      intro _ _ _ _ _ _ he₀ he₁ hlen _ ih B Α' hI hU hw
      have hUs := (he₀ ▸ hU).inv_tuple
      have hws := Ty.WellFormed.tuple_iff.mp (he₀ ▸ hw)
      exact .tuple he₀ he₁ hlen (fun i hi => ih i hi B Α' hI (hUs _ (List.getElem_mem hi))
        (hws _ (List.getElem_mem hi)))
  case bot =>
      intro Γ _ _ _ _ _ he₀ he₁ hf hc hwf B Α' hI hU hw
      subst he₀
      exact .bot rfl he₁ (hF Γ B _ Α' _ hw hf hI hU) hc hwf
  case mutBorrowDeadRight =>
      intro Γ _ _ _ _ _ _ he hdead hf hpc hc B Α' hI hU hw
      exact .mutBorrowDeadRight he hdead (hF Γ B _ Α' _ hw hf hI hU) hpc hc
  case shrBorrowDeadRight =>
      intro Γ _ _ _ _ _ he hdead hf hc B Α' hI hU hw
      exact .shrBorrowDeadRight he hdead (hF Γ B _ Α' _ hw hf hI hU) hc
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih B Α' hI hU hw
      exact .mutLoanDeadLeft he₀ he₁ hdead (ih B Α' hI (he₀ ▸ hU).inv_mutLoan
        (Ty.WellFormed.mutLoan_iff.mp (he₀ ▸ hw)).1)
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih B Α' hI hU hw
      exact .shrLoanDeadLeft he₀ he₁ hdead (ih B Α' hI (he₀ ▸ hU).inv_shrLoan.2
        (Ty.WellFormed.shrLoan_iff.mp (he₀ ▸ hw)).1)
  case mutLoanRightForget =>
      intro _ _ _ _ α _ _ he₀ he₁ _ hf ih B Α' hI hU hw
      subst he₀
      exact .mutLoanRightForget rfl he₁ (ih B Α' (hI.kill α) (hU.kill α) hw)
        hf.change_alpha_inside
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih B Α' hI hU hw
      subst he₀
      exact .mutLoanRight rfl he₁ (ih B Α' hI hU hw)
  case shrLoanRight =>
      intro _ _ _ _ α _ _ he₀ he₁ _ ih B Α' hI hU hw
      subst he₀
      exact .shrLoanRight rfl he₁ (ih B (insert α Α') (hI.insert_le LftLe.refl) hU hw)
  case adt =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hd hlenα hα hlenτ hτ hcall hwf hwS _ _ _ _ _ _
      exact .adt he₀ he₁ hd hlenα hα hlenτ hτ hcall hwf hwS
  case cons =>
      intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hlenτ hcompat hlenυ _ hwf ihυ B Α' hI hU hw
      have hUs := (he₀ ▸ hU).inv_cons
      obtain ⟨-, -, hwυ⟩ := Ty.WellFormed.cons_iff.mp (he₀ ▸ hw)
      exact .cons he₀ he₁ hlenτ hcompat hlenυ
        (fun k hk => ihυ k hk B Α' hI (hUs _ (List.getElem_mem hk))
          (hwυ _ (List.getElem_mem hk))) hwf
  case consAdt =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ harity he₀ he₁ hd hlenα hlenτ hcompat hwf hn hex hτf hlenυ _
        ihυ B Α' hI hU hw
      have hUs := (he₀ ▸ hU).inv_cons
      obtain ⟨-, -, hwυ⟩ := Ty.WellFormed.cons_iff.mp (he₀ ▸ hw)
      exact .consAdt harity he₀ he₁ hd hlenα hlenτ hcompat hwf hn hex hτf hlenυ
        (fun k hk => ihυ k hk B Α' hI (hUs _ (List.getElem_mem hk))
          (hwυ _ (List.getElem_mem hk)))
  case adtStruct =>
      intro _ _ _ _ _ _ _ _ _ _ _ harity he₀ he₁ hd hlenα hone hex hlenτ hcompat hτf hlenυ _ hws
        hws' ihυ B Α' hI hU hw
      have hUf := (he₀ ▸ hU).inv_adtFields hd
      have hwF := TypeDecl.fieldTypes_wellFormed (n := 0) hD hd (he₀ ▸ hw)
      subst hτf
      exact .adtStruct harity he₀ he₁ hd hlenα hone hex hlenτ hcompat rfl hlenυ
        (fun k hk => ihυ k hk B Α' hI (hUf k hk) (hwF k hk)) hws hws'
  case adtStructAdt =>
      intro _ _ _ _ _ _ _ _ _ _ harity he₀ he₁ hd hone hex hlenα hlenα' hlenτ hcompat hwf _ hws₀
        ih B Α' hI hU hw
      have hUf := (he₀ ▸ hU).inv_adtFields hd
      have hwF := TypeDecl.fieldTypes_wellFormed (n := 0) hD hd (he₀ ▸ hw)
      exact .adtStructAdt harity he₀ he₁ hd hone hex hlenα hlenα' hlenτ hcompat hwf
        (fun k hk => ih k hk B Α' hI (hUf k hk) (hwF k hk)) hws₀
  case fnPtr =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ h _ _ _ _ _
      exact .fnPtr he₀ he₁ h
  case variants =>
      intro Γ _ _ _ _ _ _ _ _ he₀ he₁ hsub hincl hlen _ ih B Α' hI hU hw
      have hUs := (he₀ ▸ hU).inv_variants
      have hwυ := (Ty.WellFormed.variants_inv (he₀ ▸ hw)).2
      exact .variants he₀ he₁ (hS Γ B _ Α' _ _ hw hsub hI hU) hincl hlen
        (fun n υs υs' h k hk hk' => ih n υs υs' h k hk hk' B Α' hI
          (hUs υs (Variants.lookup_mem h.1) _ (List.getElem_mem hk)) (hwυ n υs h.1 k hk))
  case consVariants =>
      intro Γ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hsub hlk hlenυ _ ih B Α' hI hU hw
      have hUs := (he₀ ▸ hU).inv_cons
      obtain ⟨-, -, hwυ⟩ := Ty.WellFormed.cons_iff.mp (he₀ ▸ hw)
      exact .consVariants he₀ he₁ (hS Γ B _ Α' _ _ hw hsub hI hU) hlk hlenυ
        (fun k hk => ih k hk B Α' hI (hUs _ (List.getElem_mem hk)) (hwυ _ (List.getElem_mem hk)))
  case variantsAdt =>
      intro Γ _ _ _ _ _ _ _ _ _ he₀ he₁ hsub hd hex hlen _ ih B Α' hI hU hw
      have hUs := (he₀ ▸ hU).inv_variants
      have hwυ := (Ty.WellFormed.variants_inv (he₀ ▸ hw)).2
      exact .variantsAdt he₀ he₁ (hS Γ B _ Α' _ _ hw hsub hI hU) hd hex hlen
        (fun n υs h k hk hk' => ih n υs h k hk hk' B Α' hI
          (hUs υs (Variants.lookup_mem h) _ (List.getElem_mem hk)) (hwυ n υs h k hk))
  case adtVariants =>
      intro Γ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hsub hd hone hex hlk hlen _ ih B Α' hI hU hw
      have hUf := (he₀ ▸ hU).inv_adtFields hd
      have hwF := TypeDecl.fieldTypes_wellFormed (n := 0) hD hd (he₀ ▸ hw)
      exact .adtVariants he₀ he₁ (hS Γ B _ Α' _ _ hw hsub hI hU) hd hone hex hlk hlen
        (fun k hk => ih k hk B Α' hI (hUf k hk) (hwF k hk))
  case variantsStruct =>
      intro Γ _ _ _ _ _ _ _ _ _ he₀ he₁ hsub hd hone hex hlen _ ih B Α' hI hU hw
      have hUs := (he₀ ▸ hU).inv_variants
      have hwυ := (Ty.WellFormed.variants_inv (he₀ ▸ hw)).2
      exact .variantsStruct he₀ he₁ (hS Γ B _ Α' _ _ hw hsub hI hU) hd hone hex hlen
        (fun ws h k hk hk' => ih ws h k hk hk' B Α' hI
          (hUs ws (Variants.lookup_mem h) _ (List.getElem_mem hk)) (hwυ 0 ws h k hk))
  case variantsCons =>
      intro Γ _ _ _ _ _ _ _ _ _ he₀ he₁ hsub hnone hlen _ ih B Α' hI hU hw
      have hUs := (he₀ ▸ hU).inv_variants
      have hwυ := (Ty.WellFormed.variants_inv (he₀ ▸ hw)).2
      exact .variantsCons he₀ he₁ (hS Γ B _ Α' _ _ hw hsub hI hU) hnone hlen
        (fun ws h k hk hk' => ih ws h k hk hk' B Α' hI
          (hUs ws (Variants.lookup_mem h) _ (List.getElem_mem hk)) (hwυ _ ws h k hk))
  case covariant => intros; trivial
  case contravariant => intros; trivial
  case invariant => intros; trivial

/-- `BC.SubtypeTF.replayWF_m91D` at the covering index itself, to every index. -/
theorem SubtypeTF.replayAllWF_m91D {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (hF : ForgetReplayWF_m91D D Δ) (hS : CoreReplayWF_m91D D Δ) {Γ : LftCtx} {B : LftSet}
    {v₀ v₁ : Ty} (h : SubtypeTF D Δ Γ B v₀ v₁) (hU : Ty.Unc_m87D D Γ B v₀)
    (hw : v₀.WellFormed D Δ) (Α' : LftSet) : SubtypeTF D Δ Γ Α' v₀ v₁ :=
  h.replayWF_m91D hD hF hS B Α' LftSet.IdxRel_m87D.ofCover hU hw

end BorrowCheck.BC

end
