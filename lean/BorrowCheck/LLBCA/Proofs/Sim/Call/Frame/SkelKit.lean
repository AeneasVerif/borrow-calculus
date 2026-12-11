module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDSame
public import BorrowCheck.BC.Proofs.Binders
public import BorrowCheck.BC.Proofs.SubstDead

@[expose] public section

/-! # The ⊥-skeleton kit of the landing walk (proof layer)

Round 51 (`reports/bc3-w1-r51.md`; `reports/bc3-inv-actlower.md` §1.6, with F6(b)'s two-target
`tyIte`): the landing walk to a `⊥` reads of a type only its constructors, the reserved
structure, the branches of a conditional and the field types of a declaration, never a lifetime,
a `⊥`'s annotation or a function pointer. `Value.skelTuD` forgets exactly those; landing walks
to a `⊥` transport across types with equal skeletons (`Value.StructAtD.skel_tuD`), and
instantiating a declaration at arguments with equal skeletons gives field types with equal
skeletons (`TypeDecl.fieldTypes_skel_tuD`). -/

namespace BorrowCheck.BC

/-- `LftVar.mapFree` erasing every free lifetime and `∅`, keeping the bound ones. -/
abbrev LftVar.eraseTuD : Option LftVar → Option LftVar :=
  LftVar.mapFree fun _ => none

/-- Proof-only: **the ⊥-skeleton of a type**: lifetimes, `⊥` annotations and function pointers
    forgotten (an ADT keeps its bound lifetime arguments). -/
def Ty.skelTuD : Ty → Ty
  | .lit l => .lit l
  | .var a => .var a
  | .tuple τs => .tuple (τs.map Ty.skelTuD)
  | .mutBorrow _ τ_p τ_c => .mutBorrow none τ_p.skelTuD τ_c.skelTuD
  | .shrBorrow _ τ => .shrBorrow none τ.skelTuD
  | .mutLoan _ τ => .mutLoan none τ.skelTuD
  | .shrLoan _ τ => .shrLoan none τ.skelTuD
  | .resBorrow _ τ_p _ τ_f => .resBorrow none τ_p.skelTuD none τ_f.skelTuD
  | .resLoan _ τ_p τ_c _ τ_f => .resLoan none τ_p.skelTuD τ_c.skelTuD none τ_f.skelTuD
  | .box τ => .box τ.skelTuD
  | .adt T αs τs => .adt T (αs.map LftVar.eraseTuD) (τs.map Ty.skelTuD)
  | .cons T n τs υs => .cons T n (τs.map Ty.skelTuD) (υs.map Ty.skelTuD)
  | .bot _ => .bot (.tuple [])
  | .fnPtr n _ _ _ => .fnPtr n [] [] (.tuple [])
  | .symbolic s τ => .symbolic s τ
  | .ifThenElse s τ₀ τ₁ => .ifThenElse s τ₀.skelTuD τ₁.skelTuD
  | .variants T τs V =>
      .variants T (τs.map Ty.skelTuD) (V.map fun υs? => match _ : υs? with
        | none => none
        | some υs => some (υs.map Ty.skelTuD))

theorem Ty.skelTuD_variants (T : String) (τs : List Ty) (V : List (Option (List Ty))) :
    Ty.skelTuD (.variants T τs V) =
      .variants T (τs.map Ty.skelTuD) (V.map (Option.map (List.map Ty.skelTuD))) := by
  simp only [Ty.skelTuD, Ty.variants.injEq, true_and]
  congr 1
  funext υs?
  cases υs? with
  | none => rfl
  | some υs => rfl

/-! ### Skeletons of instantiations -/

/-- Erasing a free lifetime's instantiation depends only on the erased arguments. -/
theorem TypeDecl.erase_substLftVar_tuD {T_d : TypeDecl} {L L' : List (Option LftVar)}
    (hL : L.map LftVar.eraseTuD = L'.map LftVar.eraseTuD) (x : Option LftVar) :
    LftVar.eraseTuD (T_d.substLftVar L x) = LftVar.eraseTuD (T_d.substLftVar L' x) := by
  rcases x with _ | x
  · rfl
  · cases x with
    | bound b => rfl
    | free α =>
        simp only [TypeDecl.substLftVar, TypeDecl.lftArg]
        cases T_d.lifetimes.findIdx? (fun b => b.name = α) with
        | none => rfl
        | some i =>
            simp only
            have h := congrArg (fun l => l[i]?) hL
            simp only [List.getElem?_map] at h
            cases hi : L[i]? with
            | none =>
                cases hi' : L'[i]? with
                | none => rfl
                | some y =>
                    rw [hi, hi'] at h
                    simp at h
            | some y =>
                cases hi' : L'[i]? with
                | none =>
                    rw [hi, hi'] at h
                    simp at h
                | some y' =>
                    rw [hi, hi'] at h
                    simp only [Option.map_some, Option.some.injEq] at h
                    exact h

/-- **Instantiations at arguments with erased lifetime arguments and type-argument skeletons
    equal have equal skeletons.** -/
theorem Ty.skel_substDecl_tuD {T_d : TypeDecl} :
    ∀ σ : Ty, ∀ {L L' : List (Option LftVar)} {τs τs' : List Ty},
      L.map LftVar.eraseTuD = L'.map LftVar.eraseTuD →
      (∀ a, ((T_d.tyArg τs a).getD (.var a)).skelTuD =
        ((T_d.tyArg τs' a).getD (.var a)).skelTuD) →
      (σ.substDecl T_d L τs).skelTuD = (σ.substDecl T_d L' τs').skelTuD := by
  intro σ
  induction σ using Ty.induct with
  | lit => intros; simp only [Ty.substDecl, Ty.skelTuD]
  | symbolic => intros; simp only [Ty.substDecl, Ty.skelTuD]
  | var a =>
      intro _ _ _ _ _ hτ
      simp only [Ty.substDecl]
      exact hτ a
  | tuple ts ih =>
      intro L L' τs τs' hL hτ
      simp only [Ty.substDecl, Ty.skelTuD, List.map_map]
      congr 1
      exact List.map_congr_left fun t ht => by
        simpa only [Function.comp_apply] using ih t ht hL hτ
  | mutBorrow α p c ihp ihc =>
      intro L L' τs τs' hL hτ
      simp only [Ty.substDecl, Ty.skelTuD, ihp hL hτ, ihc hL hτ]
  | shrBorrow α t ih | mutLoan α t ih | shrLoan α t ih =>
      intro L L' τs τs' hL hτ
      simp only [Ty.substDecl, Ty.skelTuD, ih hL hτ]
  | resBorrow α p β f ihp ihf =>
      intro L L' τs τs' hL hτ
      simp only [Ty.substDecl, Ty.skelTuD, ihp hL hτ, ihf hL hτ]
  | resLoan α p c β f ihp ihc ihf =>
      intro L L' τs τs' hL hτ
      simp only [Ty.substDecl, Ty.skelTuD, ihp hL hτ, ihc hL hτ, ihf hL hτ]
  | box t ih =>
      intro L L' τs τs' hL hτ
      simp only [Ty.substDecl, Ty.skelTuD, ih hL hτ]
  | adt U βs υs ih =>
      intro L L' τs τs' hL hτ
      simp only [Ty.substDecl, Ty.skelTuD, List.map_map]
      congr 1
      · exact List.map_congr_left fun x _ => by
          simpa only [Function.comp_apply] using TypeDecl.erase_substLftVar_tuD hL x
      · exact List.map_congr_left fun t ht => by
          simpa only [Function.comp_apply] using ih t ht hL hτ
  | cons U n υs ws ihυ ihw =>
      intro L L' τs τs' hL hτ
      simp only [Ty.substDecl, Ty.skelTuD, List.map_map]
      congr 1
      · exact List.map_congr_left fun t ht => by
          simpa only [Function.comp_apply] using ihυ t ht hL hτ
      · exact List.map_congr_left fun t ht => by
          simpa only [Function.comp_apply] using ihw t ht hL hτ
  | bot => intros; simp only [Ty.substDecl, Ty.skelTuD]
  | fnPtr => intros; simp only [Ty.substDecl, Ty.skelTuD]
  | ifThenElse s a b iha ihb =>
      intro L L' τs τs' hL hτ
      simp only [Ty.substDecl, Ty.skelTuD, iha hL hτ, ihb hL hτ]
  | variants U υs W ihυ ihW =>
      intro L L' τs τs' hL hτ
      rw [Ty.substDecl_variants, Ty.substDecl_variants, Ty.skelTuD_variants, Ty.skelTuD_variants,
        Variants.map_optMap_map, Variants.map_optMap_map, List.map_map, List.map_map]
      congr 1
      · exact List.map_congr_left fun t ht => by
          simpa only [Function.comp_apply] using ihυ t ht hL hτ
      · refine Variants.map_optMap_congr fun ws hws => ?_
        exact List.map_congr_left fun t ht => by
          simpa only [Function.comp_apply] using ihW ws hws t ht hL hτ

/-- An optional lifetime of a type, erased, is `∅`. -/
theorem LftVar.eraseTuD_ofOpt (a : Option Lifetime) :
    LftVar.eraseTuD (LftVar.ofOpt a) = none := by
  rcases a with _ | a
  · rfl
  · rfl

/-- **The field types of a declaration, at type arguments with equal skeletons, have equal
    skeletons**, whatever the lifetime arguments. -/
theorem TypeDecl.fieldTypes_skel_tuD (T_d : TypeDecl) (n : Nat)
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty} (γs : List (Option Lifetime))
    (hτ : τs.map Ty.skelTuD = τs'.map Ty.skelTuD) :
    (T_d.fieldTypesExists n αs τs γs).map Ty.skelTuD =
      (T_d.fieldTypesExists n αs' τs' γs).map Ty.skelTuD := by
  simp only [TypeDecl.fieldTypesExists_eq_substDecl, List.map_map]
  refine List.map_congr_left fun σ _ => ?_
  simp only [Function.comp_apply]
  refine Ty.skel_substDecl_tuD σ ?_ fun a => ?_
  · simp only [List.map_map, Function.comp_def, LftVar.eraseTuD_ofOpt, List.map_const',
      List.length_append, List.length_mapIdx]
  · simp only [TypeDecl.tyArg]
    cases (T_d.ctorBinders n).typeVars.findIdx? (fun b => b.name = a) with
    | none => rfl
    | some j =>
        simp only
        have h := congrArg (fun l => l[j]?) hτ
        simp only [List.getElem?_map] at h
        cases hj : τs[j]? with
        | none =>
            cases hj' : τs'[j]? with
            | none => rfl
            | some y =>
                rw [hj, hj'] at h
                simp at h
        | some y =>
            cases hj' : τs'[j]? with
            | none =>
                rw [hj, hj'] at h
                simp at h
            | some y' =>
                rw [hj, hj'] at h
                simp only [Option.map_some, Option.some.injEq] at h
                simpa using h

/-- The skeleton forgets lifetimes: an erasure keeps it. -/
theorem Ty.skel_eraseLifetimes_tuD (τ : Ty) : τ.eraseLifetimes.skelTuD = τ.skelTuD := by
  unfold Ty.eraseLifetimes
  induction τ using Ty.induct with
  | lit => simp only [Ty.mapOptLifetimes, Ty.skelTuD]
  | symbolic => simp only [Ty.mapOptLifetimes, Ty.skelTuD]
  | var => simp only [Ty.mapOptLifetimes, Ty.skelTuD]
  | tuple ts ih =>
      simp only [Ty.mapOptLifetimes, Ty.skelTuD, List.map_map]
      congr 1
      exact List.map_congr_left fun t ht => by simpa only [Function.comp_apply] using ih t ht
  | mutBorrow α p c ihp ihc => simp only [Ty.mapOptLifetimes, Ty.skelTuD, ihp, ihc]
  | shrBorrow α t ih | mutLoan α t ih | shrLoan α t ih =>
      simp only [Ty.mapOptLifetimes, Ty.skelTuD, ih]
  | resBorrow α p β f ihp ihf => simp only [Ty.mapOptLifetimes, Ty.skelTuD, ihp, ihf]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Ty.mapOptLifetimes, Ty.skelTuD, ihp, ihc, ihf]
  | box t ih => simp only [Ty.mapOptLifetimes, Ty.skelTuD, ih]
  | adt U βs υs ih =>
      simp only [Ty.mapOptLifetimes, Ty.skelTuD, List.map_map]
      congr 1
      · refine List.map_congr_left fun x _ => ?_
        rcases x with _ | x
        · rfl
        · cases x with
          | bound b => rfl
          | free a => rfl
      · exact List.map_congr_left fun t ht => by simpa only [Function.comp_apply] using ih t ht
  | cons U n υs ws ihυ ihw =>
      simp only [Ty.mapOptLifetimes, Ty.skelTuD, List.map_map]
      congr 1
      · exact List.map_congr_left fun t ht => by simpa only [Function.comp_apply] using ihυ t ht
      · exact List.map_congr_left fun t ht => by simpa only [Function.comp_apply] using ihw t ht
  | bot => simp only [Ty.mapOptLifetimes, Ty.skelTuD]
  | fnPtr => simp only [Ty.mapOptLifetimes, Ty.skelTuD]
  | ifThenElse s a b iha ihb => simp only [Ty.mapOptLifetimes, Ty.skelTuD, iha, ihb]
  | variants U υs W ihυ ihW =>
      rw [Ty.mapOptLifetimes_variants, Ty.skelTuD_variants, Ty.skelTuD_variants,
        Variants.map_optMap_map, List.map_map]
      congr 1
      · exact List.map_congr_left fun t ht => by simpa only [Function.comp_apply] using ihυ t ht
      · refine Variants.map_optMap_congr fun ws hws => ?_
        exact List.map_congr_left fun t ht => by
          simpa only [Function.comp_apply] using ihW ws hws t ht

/-- Lists of types with equal erased shapes have equal skeletons (round m335A, NRAISE). -/
theorem Ty.skelMap_of_erase_m335A {τs τs' : List Ty}
    (h : τs'.map Ty.eraseLifetimes = τs.map Ty.eraseLifetimes) :
    τs'.map Ty.skelTuD = τs.map Ty.skelTuD := by
  have h' := congrArg (List.map Ty.skelTuD) h
  simpa only [List.map_map, Function.comp_def, Ty.skel_eraseLifetimes_tuD] using h'


/-- An entry of a list with the skeletons of another has an entry there with the same
    skeleton. -/
theorem List.getElem?_skel_tuD {τs τs' : List Ty} {i : Nat} {τ : Ty}
    (hs : τs'.map Ty.skelTuD = τs.map Ty.skelTuD) (h : τs[i]? = some τ) :
    ∃ τ', τs'[i]? = some τ' ∧ τ'.skelTuD = τ.skelTuD := by
  have hi := congrArg (fun l => l[i]?) hs
  simp only [List.getElem?_map, h, Option.map_some] at hi
  cases h' : τs'[i]? with
  | none => rw [h'] at hi; simp at hi
  | some τ' =>
      rw [h'] at hi
      simp only [Option.map_some, Option.some.injEq] at hi
      exact ⟨τ', rfl, hi⟩

/-- Lifetime arguments erased to `∅` are optional lifetimes of a type. -/
theorem List.eq_map_ofOpt_of_erase_tuD {βs : List (Option LftVar)} {αs : List (Option Lifetime)}
    (h : βs.map LftVar.eraseTuD = (αs.map LftVar.ofOpt).map LftVar.eraseTuD) :
    ∃ αs' : List (Option Lifetime), βs = αs'.map LftVar.ofOpt := by
  induction βs generalizing αs with
  | nil => exact ⟨[], rfl⟩
  | cons β βs ih =>
      cases αs with
      | nil => simp at h
      | cons a αs =>
          simp only [List.map_cons, List.cons.injEq] at h
          obtain ⟨αs', hαs'⟩ := ih h.2
          rcases β with _ | β
          · exact ⟨none :: αs', by simp [hαs']⟩
          · cases β with
            | free b => exact ⟨some b :: αs', by simp [hαs']⟩
            | bound c =>
                exfalso
                have h1 := h.1
                rw [LftVar.eraseTuD_ofOpt] at h1
                simp [LftVar.eraseTuD, LftVar.mapFree] at h1

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **Landing walks to a `⊥` transport across types with equal skeletons** (F6(b): both branches
    of a type-level conditional reach some `⊥`; `reports/bc3-inv-actlower.md` §1.6, lemma 3). -/
theorem Value.StructAtD.skel_tuD {lt : Bool} {v : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.StructAtD D lt v τ P u) (hlt : lt = true) (hu : ∃ A, u = .bot A) :
    ∀ τ', τ'.skelTuD = τ.skelTuD → ∃ A', Value.StructAtD D lt v τ' P (.bot A') := by
  induction h with
  | nil =>
      intro τ' hs
      obtain ⟨A, rfl⟩ := hu
      cases τ' with
      | bot A' => exact ⟨A', .nil⟩
      | _ => simp [BC.Ty.skelTuD] at hs
  | @tyIte v₀ s τ₀ τ₁ A₀ A₁ P hlt' _ _ ih₀ ih₁ =>
      intro τ' hs
      cases τ' with
      | ifThenElse s' a b =>
          simp only [BC.Ty.skelTuD, BC.Ty.ifThenElse.injEq] at hs
          obtain ⟨rfl, ha, hb⟩ := hs
          obtain ⟨A₀', h₀⟩ := ih₀ ⟨A₀, rfl⟩ a ha
          obtain ⟨A₁', h₁⟩ := ih₁ ⟨A₁, rfl⟩ b hb
          exact ⟨A₀', .tyIte hlt' h₀ h₁⟩
      | _ => simp [BC.Ty.skelTuD] at hs
  | @botBelow v₀ A P hlt' =>
      intro τ' hs
      cases τ' with
      | bot A' => exact ⟨A', .botBelow hlt'⟩
      | _ => simp [BC.Ty.skelTuD] at hs
  | tyMutLoan hlt' _ ih =>
      intro τ' hs
      cases τ' with
      | mutLoan α' t =>
          simp only [BC.Ty.skelTuD, BC.Ty.mutLoan.injEq, true_and] at hs
          obtain ⟨A', h'⟩ := ih hu t hs
          exact ⟨A', .tyMutLoan hlt' h'⟩
      | _ => simp [BC.Ty.skelTuD] at hs
  | tyShrLoan hlt' _ ih =>
      intro τ' hs
      cases τ' with
      | shrLoan α' t =>
          simp only [BC.Ty.skelTuD, BC.Ty.shrLoan.injEq, true_and] at hs
          obtain ⟨A', h'⟩ := ih hu t hs
          exact ⟨A', .tyShrLoan hlt' h'⟩
      | _ => simp [BC.Ty.skelTuD] at hs
  | tyMutLoanE _ ih =>
      intro τ' hs
      cases τ' with
      | mutLoan α' t =>
          simp only [BC.Ty.skelTuD, BC.Ty.mutLoan.injEq, true_and] at hs
          obtain ⟨A', h'⟩ := ih hu t hs
          exact ⟨A', .tyMutLoan hlt h'⟩
      | _ => simp [BC.Ty.skelTuD] at hs
  | tyShrLoanE _ ih =>
      intro τ' hs
      cases τ' with
      | shrLoan α' t =>
          simp only [BC.Ty.skelTuD, BC.Ty.shrLoan.injEq, true_and] at hs
          obtain ⟨A', h'⟩ := ih hu t hs
          exact ⟨A', .tyShrLoan hlt h'⟩
      | _ => simp [BC.Ty.skelTuD] at hs
  | tyResLoan hlt' hres _ ih =>
      intro τ' hs
      cases τ' with
      | resLoan α' p c β' f =>
          simp only [BC.Ty.skelTuD, BC.Ty.resLoan.injEq, true_and] at hs
          obtain ⟨A', h'⟩ := ih hu f hs.2.2
          exact ⟨A', .tyResLoan hlt' hres h'⟩
      | _ => simp [BC.Ty.skelTuD] at hs
  | resLoanCur hlt' _ ih =>
      intro τ' hs
      cases τ' with
      | resLoan α' p c β' f =>
          simp only [BC.Ty.skelTuD, BC.Ty.resLoan.injEq, true_and] at hs
          obtain ⟨A', h'⟩ := ih hu c hs.2.1
          exact ⟨A', .resLoanCur hlt' h'⟩
      | _ => simp [BC.Ty.skelTuD] at hs
  | @ite s b w τ_i_0 τ'' τ₀ τ₁ u P _ ih =>
      intro τ' hs
      cases τ' with
      | ifThenElse s' a c =>
          simp only [BC.Ty.skelTuD, BC.Ty.ifThenElse.injEq] at hs
          obtain ⟨rfl, ha, hc⟩ := hs
          cases b with
          | true =>
              obtain ⟨A', h'⟩ := ih hu a ha
              exact ⟨A', .ite h'⟩
          | false =>
              obtain ⟨A', h'⟩ := ih hu c hc
              exact ⟨A', .ite h'⟩
      | _ => simp [BC.Ty.skelTuD] at hs
  | vIte _ ih =>
      intro τ' hs
      obtain ⟨A', h'⟩ := ih hu τ' hs
      exact ⟨A', .vIte h'⟩
  | vLoan hl hsp hres _ ih =>
      intro τ' hs
      obtain ⟨A', h'⟩ := ih hu τ' hs
      exact ⟨A', .vLoan hl hsp hres h'⟩
  | box _ ih =>
      intro τ' hs
      cases τ' with
      | box t =>
          simp only [BC.Ty.skelTuD, BC.Ty.box.injEq] at hs
          obtain ⟨A', h'⟩ := ih hu t hs
          exact ⟨A', .box h'⟩
      | _ => simp [BC.Ty.skelTuD] at hs
  | mutBorrow _ ih =>
      intro τ' hs
      cases τ' with
      | mutBorrow β' p c =>
          simp only [BC.Ty.skelTuD, BC.Ty.mutBorrow.injEq, true_and] at hs
          obtain ⟨A', h'⟩ := ih hu c hs.2
          exact ⟨A', .mutBorrow h'⟩
      | _ => simp [BC.Ty.skelTuD] at hs
  | resBorrow hlt' _ ih =>
      intro τ' hs
      cases τ' with
      | resBorrow α' c β' f =>
          simp only [BC.Ty.skelTuD, BC.Ty.resBorrow.injEq, true_and] at hs
          obtain ⟨A', h'⟩ := ih hu c hs.1
          exact ⟨A', .resBorrow hlt' h'⟩
      | _ => simp [BC.Ty.skelTuD] at hs
  | tuple hw hτ _ ih =>
      intro τ' hs
      cases τ' with
      | tuple ts =>
          simp only [BC.Ty.skelTuD, BC.Ty.tuple.injEq] at hs
          obtain ⟨t, ht, hst⟩ := BC.List.getElem?_skel_tuD hs hτ
          obtain ⟨A', h'⟩ := ih hu t hst
          exact ⟨A', .tuple hw ht h'⟩
      | _ => simp [BC.Ty.skelTuD] at hs
  | cons hw hυ _ ih =>
      intro τ' hs
      cases τ' with
      | cons T' n' ts us =>
          simp only [BC.Ty.skelTuD, BC.Ty.cons.injEq] at hs
          obtain ⟨rfl, rfl, -, hus⟩ := hs
          obtain ⟨t, ht, hst⟩ := BC.List.getElem?_skel_tuD hus hυ
          obtain ⟨A', h'⟩ := ih hu t hst
          exact ⟨A', .cons hw ht h'⟩
      | _ => simp [BC.Ty.skelTuD] at hs
  | variants hltV hnV hw hυ _ ih =>
      intro τ' hs
      cases τ' with
      | variants T' ts W' =>
          rw [BC.Ty.skelTuD_variants, BC.Ty.skelTuD_variants, BC.Ty.variants.injEq] at hs
          obtain ⟨rfl, -, hV⟩ := hs
          obtain ⟨us, hnV', hus⟩ := BC.Variants.lookup_of_map_optMap_eq hV hnV
          obtain ⟨t, ht, hst⟩ := BC.List.getElem?_skel_tuD hus hυ
          obtain ⟨A', h'⟩ := ih hu t hst
          exact ⟨A', .variants hltV hnV' hw ht h'⟩
      | _ => simp [BC.Ty.skelTuD] at hs
  | @vField _ n _ _ _ _ _ _ _ _ _ hltV hw hυ _ ih =>
      intro τ' hs
      cases hυ with
      | variants hnV hυk =>
          cases τ' with
          | variants T' ts W' =>
              rw [BC.Ty.skelTuD_variants, BC.Ty.skelTuD_variants, BC.Ty.variants.injEq] at hs
              obtain ⟨rfl, -, hV⟩ := hs
              obtain ⟨us, hnV', hus⟩ := BC.Variants.lookup_of_map_optMap_eq hV hnV
              obtain ⟨t, ht, hst⟩ := BC.List.getElem?_skel_tuD hus hυk
              obtain ⟨A', h'⟩ := ih hu t hst
              exact ⟨A', .vField hltV hw (.variants hnV' ht) h'⟩
          | _ => simp [BC.Ty.skelTuD] at hs
      | cons hυk =>
          cases τ' with
          | cons T' n' ts us =>
              simp only [BC.Ty.skelTuD, BC.Ty.cons.injEq] at hs
              obtain ⟨rfl, rfl, -, hus⟩ := hs
              obtain ⟨t, ht, hst⟩ := BC.List.getElem?_skel_tuD hus hυk
              obtain ⟨A', h'⟩ := ih hu t hst
              exact ⟨A', .vField hltV hw (.cons ht) h'⟩
          | _ => simp [BC.Ty.skelTuD] at hs
      | @adt T_d αsT τsT _ hT hτk =>
          cases τ' with
          | adt T' βs ts =>
              simp only [BC.Ty.skelTuD, BC.Ty.adt.injEq] at hs
              obtain ⟨rfl, hβ, hts⟩ := hs
              obtain ⟨αs', rfl⟩ := BC.List.eq_map_ofOpt_of_erase_tuD hβ
              have hft := T_d.fieldTypes_skel_tuD n (αs := αsT) (αs' := αs') [] hts.symm
              rw [Value.fieldTypes_getElem?_nil_m637S] at hτk
              obtain ⟨t, ht, hst⟩ := BC.List.getElem?_skel_tuD hft.symm hτk
              rw [← Value.fieldTypes_getElem?_nil_m637S] at ht
              obtain ⟨A', h'⟩ := ih hu t hst
              exact ⟨A', .vField hltV hw (.adt hT ht) h'⟩
          | _ => simp [BC.Ty.skelTuD] at hs
  | @adt T n c h τs' vs ηs ζ φ T_d αsT τsT k w τ₀ u P hT hw hτ _ ih =>
      intro τ' hs
      cases τ' with
      | adt T' βs ts =>
          simp only [BC.Ty.skelTuD, BC.Ty.adt.injEq] at hs
          obtain ⟨rfl, hβ, hts⟩ := hs
          obtain ⟨αs', rfl⟩ := BC.List.eq_map_ofOpt_of_erase_tuD hβ
          have hft := T_d.fieldTypes_skel_tuD n (αs := αsT) (αs' := αs')
            (if c then [] else ηs.map some) hts.symm
          obtain ⟨t, ht, hst⟩ := BC.List.getElem?_skel_tuD hft.symm hτ
          obtain ⟨A', h'⟩ := ih hu t hst
          exact ⟨A', .adt hT hw ht h'⟩
      | _ => simp [BC.Ty.skelTuD] at hs

/-! ### Same-shape rewrites changing anchor types up to their skeleton -/

/-- Proof-only: `x` keeps what a typing anchor reads at `n` up to the skeleton of the anchor's type:
    a folded value's type arguments (up to skeleton; any header lifetimes) and hidden list; an
    activated reserved borrow's promise and future type, and an activated reserved loan's future
    type, up to skeleton. -/
def Value.AnchorHeadSkelTuD (n x : Value) : Prop :=
  (∀ T k αs θ₀ τs vs ηs ζ φ, n = .adt T k false (some (αs, θ₀)) τs vs ηs ζ φ →
    ∃ αs' θ₀' τs' ζ' φ', x = .adt T k false (some (αs', θ₀')) τs' vs ηs ζ' φ' ∧
      τs'.map BC.Ty.skelTuD = τs.map BC.Ty.skelTuD) ∧
  (∀ α τ_p β τ_f c, n = .activatedResBorrow α τ_p β τ_f c →
    ∃ α' τ_p' β' τ_f', x = .activatedResBorrow α' τ_p' β' τ_f' c ∧
      τ_p'.skelTuD = τ_p.skelTuD ∧ τ_f'.skelTuD = τ_f.skelTuD) ∧
  (∀ α τ_p τ_c β τ_f c, n = .activatedResLoan α τ_p τ_c β τ_f c →
    ∃ α' τ_p' τ_c' β' τ_f', x = .activatedResLoan α' τ_p' τ_c' β' τ_f' c ∧
      τ_f'.skelTuD = τ_f.skelTuD)

/-- **A typing anchor is kept by a same-shape rewrite changing anchor types up to skeleton**, with
    every landing walk to a `⊥` from its node. -/
theorem Value.TypeAnchor.write_skel_tuD {root root' x n v : Value} {W Q : PathElems}
    {τ : BC.Ty} (h : root.TypeAnchor D Q v τ) (hw : Write root W x root') (hr : Read root W n)
    (hH : Value.WalkHeadEqTuD n x) (hA : Value.AnchorHeadSkelTuD n x) :
    ∃ v' τ', root'.TypeAnchor D Q v' τ' ∧
      ∀ P A, Value.StructAtD D true v τ P (.bot A) →
        ∃ A', Value.StructAtD D true v' τ' P (.bot A') := by
  obtain ⟨Q₀, hsp, hrQ, hcase⟩ := h
  have hsp' := Value.FoldedSpineAlong.write_same_tuD hsp hw hr hH
  obtain ⟨v', hrQ', hv'⟩ := Write.read_same_tuD hw hr hH.1 hrQ
  have hwalk : ∀ P A, Value.StructAtD D true v τ P (.bot A) →
      Value.StructAtD D true v' τ P (.bot A) := by
    intro P A hst
    rcases hv' with ⟨rfl, rfl, rfl⟩ | rfl | ⟨Z, rfl, -, hwZ⟩
    · exact hst.of_headEq_tuD hH
    · exact hst
    · obtain ⟨m, hrm, hrest⟩ := Read.split hr
      obtain rfl := Read.det hrm hrQ
      exact hst.write_same_tuD hwZ hrest hH
  have hskel : ∀ τ', τ'.skelTuD = τ.skelTuD → ∀ P A, Value.StructAtD D true v τ P (.bot A) →
      ∃ A', Value.StructAtD D true v' τ' P (.bot A') := fun τ' hs P A hst =>
    (hwalk P A hst).skel_tuD rfl ⟨A, rfl⟩ τ' hs
  rcases hcase with ⟨k, T, m, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hrK, hT, hτ⟩ |
      ⟨α, τ_p, β, τ_f, c, rfl, hrB, hτe⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl, hrL, hcs, hres, hτe⟩
  · obtain ⟨n', hrn', hn'⟩ := Write.read_same_tuD hw hr hH.1 hrK
    obtain ⟨αs₁, θ₁, τs₁, vs', ζ₁, φ₁, rfl, hs₁⟩ : ∃ αs₁ θ₁ τs₁ vs' ζ₁ φ₁,
        n' = .adt T m false (some (αs₁, θ₁)) τs₁ vs' ηs ζ₁ φ₁ ∧
          τs₁.map BC.Ty.skelTuD = τs.map BC.Ty.skelTuD := by
      rcases hn' with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
      · obtain ⟨αs₁, θ₁, τs₁, ζ₁, φ₁, he, hs⟩ := hA.1 _ _ _ _ _ _ _ _ _ rfl
        exact ⟨αs₁, θ₁, τs₁, vs, ζ₁, φ₁, he, hs⟩
      · exact ⟨αs, θ₀, τs, vs, ζ, φ, rfl, rfl⟩
      · obtain ⟨vs', he⟩ := Write.adt_fwd_tuD hwZ hZ
        exact ⟨αs, θ₀, τs, vs', ζ, φ, he, rfl⟩
    have hft := T_d.fieldTypes_skel_tuD m (αs := αs₁) (αs' := αs) (ηs.map some) hs₁
    obtain ⟨τ', hτ', hsτ⟩ := BC.List.getElem?_skel_tuD hft hτ
    exact ⟨v', τ', ⟨Q₀, hsp', hrQ', .inl ⟨k, T, m, αs₁, θ₁, τs₁, vs', ηs, ζ₁, φ₁, T_d, rfl, hrn',
      hT, hτ'⟩⟩, hskel τ' hsτ⟩
  · obtain ⟨n', hrn', hn'⟩ := Write.read_same_tuD hw hr hH.1 hrB
    obtain ⟨α₁, τ_p₁, β₁, τ_f₁, c', rfl, hp₁, hf₁⟩ : ∃ α₁ τ_p₁ β₁ τ_f₁ c',
        n' = .activatedResBorrow α₁ τ_p₁ β₁ τ_f₁ c' ∧ τ_p₁.skelTuD = τ_p.skelTuD ∧
          τ_f₁.skelTuD = τ_f.skelTuD := by
      rcases hn' with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
      · obtain ⟨α₁, τ_p₁, β₁, τ_f₁, he, hp, hf⟩ := hA.2.1 _ _ _ _ _ rfl
        exact ⟨α₁, τ_p₁, β₁, τ_f₁, c, he, hp, hf⟩
      · exact ⟨α, τ_p, β, τ_f, c, rfl, rfl, rfl⟩
      · obtain ⟨c', he⟩ := Write.arb_fwd_tuD hwZ hZ
        exact ⟨α, τ_p, β, τ_f, c', he, rfl, rfl⟩
    subst hτe
    refine ⟨v', .mutBorrow β₁ τ_f₁ τ_p₁, ⟨Q₀, hsp', hrQ', .inr (.inl ⟨α₁, τ_p₁, β₁, τ_f₁, c', rfl,
      hrn', rfl⟩)⟩, hskel _ ?_⟩
    simp only [BC.Ty.skelTuD, hp₁, hf₁]
  · obtain ⟨n', hrn', hn'⟩ := Write.read_same_tuD hw hr hH.1 hrL
    obtain ⟨α₁, τ_p₁, τ_c₁, β₁, τ_f₁, c₁, rfl, hf₁⟩ : ∃ α₁ τ_p₁ τ_c₁ β₁ τ_f₁ c₁,
        n' = .activatedResLoan α₁ τ_p₁ τ_c₁ β₁ τ_f₁ c₁ ∧ τ_f₁.skelTuD = τ_f.skelTuD := by
      rcases hn' with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
      · obtain ⟨α₁, τ_p₁, τ_c₁, β₁, τ_f₁, he, hf⟩ := hA.2.2 _ _ _ _ _ _ rfl
        exact ⟨α₁, τ_p₁, τ_c₁, β₁, τ_f₁, c, he, hf⟩
      · exact ⟨α, τ_p, τ_c, β, τ_f, c, rfl, rfl⟩
      · obtain ⟨c', he⟩ := Write.arl_fwd_tuD hwZ hZ
        exact ⟨α, τ_p, τ_c, β, τ_f, c', he, rfl⟩
    have hrc : Read root (Q₀ ++ [.loan]) c := hrL.append (Read.cons_iff.mpr ⟨c, rfl, .base rfl rfl⟩)
    obtain ⟨c₂, hrc₂, hc₂⟩ := Write.read_same_tuD hw hr hH.1 hrc
    have hrc₁ : Read root' (Q₀ ++ [.loan]) c₁ :=
      hrn'.append (Read.cons_iff.mpr ⟨c₁, rfl, .base rfl rfl⟩)
    obtain rfl := Read.det hrc₂ hrc₁
    subst hτe
    refine ⟨v', τ_f₁, ⟨Q₀, hsp', hrQ', .inr (.inr ⟨α₁, τ_p₁, τ_c₁, β₁, τ_f₁, c₂, rfl, hrn', ?_, ?_,
      rfl⟩)⟩, hskel τ_f₁ hf₁⟩
    · rcases hc₂ with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
      · exact hH.2.1 _ hcs
      · exact hcs
      · cases Z with
        | nil => exact absurd rfl hZ
        | cons e₁ Z => exact (Write.foldedSpineAlong_single hwZ .loan).mpr hcs
    · rcases hc₂ with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, hWZ, -, hwZ⟩
      · exact fun h => hres (hH.2.2.2.2.2.2.2.2.2.1 h)
      · exact hres
      · refine fun h => hres (Write.holdsLiveRes_back hwZ (fun hx m hm => ?_) h)
        obtain rfl := Read.det (hWZ ▸ hr) (hrc.append hm)
        exact hH.2.2.2.2.2.2.2.2.2.1 hx

/-- **Deep below ⊥ is kept by a same-shape rewrite changing anchor types up to skeleton.** -/
theorem Value.BelowBotD.write_skel_tuD {root root' x n : Value} {W S : PathElems}
    (h : root.BelowBotD D S) (hw : Write root W x root') (hr : Read root W n)
    (hH : Value.WalkHeadEqTuD n x) (hA : Value.AnchorHeadSkelTuD n x) : root'.BelowBotD D S := by
  obtain ⟨Q, v, τ, S₁, S₂, A, rfl, hanc, hst⟩ := h
  obtain ⟨v', τ', hanc', hwalk⟩ := hanc.write_skel_tuD hw hr hH hA
  obtain ⟨A', hst'⟩ := hwalk _ _ hst
  exact ⟨Q, v', τ', S₁, S₂, A', rfl, hanc', hst'⟩

/-- Activated contents are kept by a same-shape rewrite changing anchor types up to skeleton. -/
theorem Value.InArlArbContent.write_skel_tuD {root root' x n : Value} {W P : PathElems}
    (h : root.InArlArbContent P) (hw : Write root W x root') (hr : Read root W n)
    (hH : Value.WalkHeadEqTuD n x) (hA : Value.AnchorHeadSkelTuD n x) :
    root'.InArlArbContent P := by
  obtain ⟨Q₀, R, u, rfl, hru, hu⟩ := h
  obtain ⟨u', hru', hu'⟩ := Write.read_same_tuD hw hr hH.1 hru
  refine ⟨Q₀, R, u', rfl, hru', ?_⟩
  rcases hu with ⟨α, τ_p, β, τ_f, c, rfl⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl⟩
  · rcases hu' with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
    · obtain ⟨α₁, τ_p₁, β₁, τ_f₁, he, -⟩ := hA.2.1 _ _ _ _ _ rfl
      exact .inl ⟨_, _, _, _, _, he⟩
    · exact .inl ⟨_, _, _, _, _, rfl⟩
    · obtain ⟨c', he⟩ := Write.arb_fwd_tuD hwZ hZ
      exact .inl ⟨_, _, _, _, _, he⟩
  · rcases hu' with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, -, hZ, hwZ⟩
    · obtain ⟨α₁, τ_p₁, τ_c₁, β₁, τ_f₁, he, -⟩ := hA.2.2 _ _ _ _ _ _ rfl
      exact .inr ⟨_, _, _, _, _, _, he⟩
    · exact .inr ⟨_, _, _, _, _, _, rfl⟩
    · obtain ⟨c', he⟩ := Write.arl_fwd_tuD hwZ hZ
      exact .inr ⟨_, _, _, _, _, _, he⟩

/-- A folded value with its header's lifetime arguments changed has the same shape both ways and
    keeps its anchors up to skeleton (the End exit's LOWER, `Env.LowerStepAtDepthF`). -/
theorem Value.headSkel_adtHeader_tuD {T : String} {k : Nat} {αs αs' : List (Option Lifetime)}
    {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} :
    Value.WalkHeadEqTuD (.adt T k false (some (αs, θ)) τs vs ηs none φ)
      (.adt T k false (some (αs', θ)) τs vs ηs none φ) ∧
    Value.WalkHeadEqTuD (.adt T k false (some (αs', θ)) τs vs ηs none φ)
      (.adt T k false (some (αs, θ)) τs vs ηs none φ) ∧
    Value.AnchorHeadSkelTuD (.adt T k false (some (αs, θ)) τs vs ηs none φ)
      (.adt T k false (some (αs', θ)) τs vs ηs none φ) ∧
    ∀ a, ¬ (Value.adt T k false (some (αs', θ)) τs vs ηs none φ).HardLoanAt [] a := by
  have hW : ∀ {β β' : List (Option Lifetime)},
      Value.WalkHeadEqTuD (.adt T k false (some (β, θ)) τs vs ηs none φ)
        (.adt T k false (some (β', θ)) τs vs ηs none φ) := fun {_ _} =>
    ⟨PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl,
      fun e he => by
        cases e with
        | field j => simpa [Value.FoldedSpineAlong] using he
        | var | deref | loan | cycle | bot | ifThenElse => simp [Value.FoldedSpineAlong] at he,
      (fun _ _ _ _ _ he => by cases he), (fun _ he => by cases he),
      (fun _ _ _ _ _ _ he => by cases he), (fun _ he => by cases he),
      (fun _ _ _ _ _ _ _ _ _ he => by cases he; exact ⟨_, _, _, _, rfl⟩), (fun h => h),
      (fun _ _ _ _ _ _ _ _ _ _ he => by cases he), (fun h => h),
      (fun _ _ _ _ _ he => by cases he)⟩
  refine ⟨hW, hW, ⟨fun _ _ _ _ _ _ _ _ _ he => ?_, (fun _ _ _ _ _ he => by cases he),
    (fun _ _ _ _ _ _ he => by cases he)⟩, fun a hl => ?_⟩
  · cases he
    exact ⟨αs', θ, τs, none, φ, rfl, rfl⟩
  · rcases hl with (⟨_, _, _, _, _, hr⟩ | ⟨_, _, _, _, hr⟩) | ⟨_, _, _, _, _, _, _, _, _, _, hr, -⟩
    · cases Read.det hr (.base rfl rfl)
    · cases Read.det hr (.base rfl rfl)
    · cases Read.det hr (.base rfl rfl)

/-- **The skeleton facts of NRAISE-L** (round m420A; m414I's `Value.headSkel_adtHeaderL_tuD_m414I`):
    `Value.headSkel_adtHeaderTy_tuD_m335A` with the lifetime arguments changed too (`αs ↦ αs'`, the
    anchor witness `αs'`); read by `Env.EndKit_m196C.cascadeStep_m216A`'s NRAISE case. -/
theorem Value.headSkel_adtHeaderL_tuD_m414I {T : String} {k : Nat} {αs αs' : List (Option Lifetime)}
    {θ : BC.Ty} {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool}
    (hs : τs'.map BC.Ty.skelTuD = τs.map BC.Ty.skelTuD) :
    Value.WalkHeadEqTuD (.adt T k false (some (αs, θ)) τs vs ηs none φ)
      (.adt T k false (some (αs', θ)) τs' vs ηs none φ) ∧
    Value.WalkHeadEqTuD (.adt T k false (some (αs', θ)) τs' vs ηs none φ)
      (.adt T k false (some (αs, θ)) τs vs ηs none φ) ∧
    Value.AnchorHeadSkelTuD (.adt T k false (some (αs, θ)) τs vs ηs none φ)
      (.adt T k false (some (αs', θ)) τs' vs ηs none φ) ∧
    ∀ a, ¬ (Value.adt T k false (some (αs', θ)) τs' vs ηs none φ).HardLoanAt [] a := by
  have hW : ∀ {βs βs' : List (Option Lifetime)} {σs σs' : List BC.Ty},
      Value.WalkHeadEqTuD (.adt T k false (some (βs, θ)) σs vs ηs none φ)
        (.adt T k false (some (βs', θ)) σs' vs ηs none φ) := fun {_ _ _ _} =>
    ⟨PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl,
      fun e he => by
        cases e with
        | field j => simpa [Value.FoldedSpineAlong] using he
        | var | deref | loan | cycle | bot | ifThenElse => simp [Value.FoldedSpineAlong] at he,
      (fun _ _ _ _ _ he => by cases he), (fun _ he => by cases he),
      (fun _ _ _ _ _ _ he => by cases he), (fun _ he => by cases he),
      (fun _ _ _ _ _ _ _ _ _ he => by cases he; exact ⟨_, _, _, _, rfl⟩), (fun h => h),
      (fun _ _ _ _ _ _ _ _ _ _ he => by cases he), (fun h => h),
      (fun _ _ _ _ _ he => by cases he)⟩
  refine ⟨hW, hW, ⟨fun _ _ _ _ _ _ _ _ _ he => ?_, (fun _ _ _ _ _ he => by cases he),
    (fun _ _ _ _ _ _ he => by cases he)⟩, fun a hl => ?_⟩
  · cases he
    exact ⟨αs', θ, τs', none, φ, rfl, hs⟩
  · rcases hl with (⟨_, _, _, _, _, hr⟩ | ⟨_, _, _, _, hr⟩) | ⟨_, _, _, _, _, _, _, _, _, _, hr, -⟩
    · cases Read.det hr (.base rfl rfl)
    · cases Read.det hr (.base rfl rfl)
    · cases Read.det hr (.base rfl rfl)

/-- An unanchored folded value with its type arguments changed up to skeleton has the same shape
    both ways and keeps its anchors up to skeleton (the End exit's NRAISE,
    `Env.NestedRaiseStep_m334I`; round m335A). -/
theorem Value.headSkel_adtHeaderTy_tuD_m335A {T : String} {k : Nat} {αs : List (Option Lifetime)}
    {θ : BC.Ty} {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool}
    (hs : τs'.map BC.Ty.skelTuD = τs.map BC.Ty.skelTuD) :
    Value.WalkHeadEqTuD (.adt T k false (some (αs, θ)) τs vs ηs none φ)
      (.adt T k false (some (αs, θ)) τs' vs ηs none φ) ∧
    Value.WalkHeadEqTuD (.adt T k false (some (αs, θ)) τs' vs ηs none φ)
      (.adt T k false (some (αs, θ)) τs vs ηs none φ) ∧
    Value.AnchorHeadSkelTuD (.adt T k false (some (αs, θ)) τs vs ηs none φ)
      (.adt T k false (some (αs, θ)) τs' vs ηs none φ) ∧
    ∀ a, ¬ (Value.adt T k false (some (αs, θ)) τs' vs ηs none φ).HardLoanAt [] a :=
  Value.headSkel_adtHeaderL_tuD_m414I hs

/-- An activated reserved loan with its future type changed up to skeleton has the same shape
    both ways and keeps its anchors up to skeleton (the End exit's ActLOWER,
    `Env.ActLowerStep`). -/
theorem Value.headSkel_arlFuture_tuD {a β : Option Lifetime} {τ_p τ_c τ_f τ'_f : BC.Ty}
    {c : Value} (hs : τ'_f.skelTuD = τ_f.skelTuD) :
    Value.WalkHeadEqTuD (.activatedResLoan a τ_p τ_c β τ_f c)
      (.activatedResLoan a τ_p τ_c β τ'_f c) ∧
    Value.WalkHeadEqTuD (.activatedResLoan a τ_p τ_c β τ'_f c)
      (.activatedResLoan a τ_p τ_c β τ_f c) ∧
    Value.AnchorHeadSkelTuD (.activatedResLoan a τ_p τ_c β τ_f c)
      (.activatedResLoan a τ_p τ_c β τ'_f c) ∧
    ∀ a', ¬ (Value.activatedResLoan a τ_p τ_c β τ'_f c).HardLoanAt [] a' := by
  have hW : ∀ {f f' : BC.Ty}, Value.WalkHeadEqTuD (.activatedResLoan a τ_p τ_c β f c)
      (.activatedResLoan a τ_p τ_c β f' c) := fun {_ _} =>
    Value.WalkHeadEqTuD.of_not_tuD (PathElem.forall_tu rfl rfl rfl rfl rfl (fun _ => rfl) rfl)
      (fun e he => by
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp [Value.FoldedSpineAlong] at he ⊢)
      (fun _ _ _ _ _ he => by cases he) (fun _ he => by cases he)
      (fun _ _ _ _ _ _ he => by cases he) (fun _ he => by cases he)
      (fun _ _ _ _ _ _ _ _ _ he => by cases he) (fun h => h) (fun h => h) (fun h => h)
  refine ⟨hW, hW, ⟨(fun _ _ _ _ _ _ _ _ _ he => by cases he), (fun _ _ _ _ _ he => by cases he),
    fun _ _ _ _ _ _ he => ?_⟩, fun a' hl => ?_⟩
  · cases he
    exact ⟨a, τ_p, τ_c, β, τ'_f, rfl, hs⟩
  · rcases hl with (⟨_, _, _, _, _, hr⟩ | ⟨_, _, _, _, hr⟩) | ⟨_, _, _, _, _, _, _, _, _, _, hr, -⟩
    · cases Read.det hr (.base rfl rfl)
    · cases Read.det hr (.base rfl rfl)
    · cases Read.det hr (.base rfl rfl)

end BorrowCheck.LLBCA

end

