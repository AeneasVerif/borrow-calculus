module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterMbSynKit367B
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.LayoutRestoreKill
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SkelKit

/-!
# The landing clauses across the restore of a caller's layout

`Value.restoreLayout` rewrites a binding `v` of an outer frame into a value `v'` with the erasure of
`v` and layout-equivalent stored types (`Value.PathLE`; the relaid value itself, no strict view,
round m227A). The two stored landing clauses `loans_landed` and `promise_landed`
(`Env.LoansLandedOuter`, `Env.PromiseLandedOuter`) transport (plan P2 of `reports/bc3-wI-m225.md`):

* the landing walk `Value.StructAtD` (landing reading) reads of a type only its constructors, the
  reserved structure, the branches of a conditional and the field types of a declaration, never a
  lifetime, a `⊥`'s annotation, a function pointer or the type arguments of a constructor
  application. `BC.Ty.walkSkel_m227A` forgets exactly those; layout-equivalent types have equal
  walk skeletons (`BC.Ty.LayoutEquivalent.walkSkel_m227A`), and walks to a `⊥` transport across
  equal walk skeletons (`Value.StructAtD.walkSkel_m227A`, the twin of `Value.StructAtD.skel_tuD`);
* the walk's value steps read node kinds and children, which the erasure keeps
  (`Value.StructAtD.eraseTypes_m227A`);
* the typing anchors sit in typed containers, whose contents the erasure keeps; their types are
  components of the BC view of the container, so `Value.PathLE` gives their layout equivalence
  (`Value.TypeAnchor.layout_m227A`);
* subjects, spines, activated content and hiding folds are read off the erasure.

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.BC

/-! ### The walk skeleton of a type -/

/-- Proof-only: **the walk skeleton of a type**: the ⊥-skeleton (`Ty.skelTuD`) with the type
    arguments of a constructor application and of a set of variants forgotten too (the landing walk
    reads only the field types of a constructor application or of a variant). -/
def Ty.walkSkel_m227A : Ty → Ty
  | .lit l => .lit l
  | .var a => .var a
  | .tuple τs => .tuple (τs.map Ty.walkSkel_m227A)
  | .mutBorrow _ τ_p τ_c => .mutBorrow none τ_p.walkSkel_m227A τ_c.walkSkel_m227A
  | .shrBorrow _ τ => .shrBorrow none τ.walkSkel_m227A
  | .mutLoan _ τ => .mutLoan none τ.walkSkel_m227A
  | .shrLoan _ τ => .shrLoan none τ.walkSkel_m227A
  | .resBorrow _ τ_p _ τ_f => .resBorrow none τ_p.walkSkel_m227A none τ_f.walkSkel_m227A
  | .resLoan _ τ_p τ_c _ τ_f =>
      .resLoan none τ_p.walkSkel_m227A τ_c.walkSkel_m227A none τ_f.walkSkel_m227A
  | .box τ => .box τ.walkSkel_m227A
  | .adt T αs τs => .adt T (αs.map LftVar.eraseTuD) (τs.map Ty.walkSkel_m227A)
  | .cons T n _ υs => .cons T n [] (υs.map Ty.walkSkel_m227A)
  | .bot _ => .bot (.tuple [])
  | .fnPtr n _ _ _ => .fnPtr n [] [] (.tuple [])
  | .symbolic s τ => .symbolic s τ
  | .ifThenElse s τ₀ τ₁ => .ifThenElse s τ₀.walkSkel_m227A τ₁.walkSkel_m227A
  | .variants T _ V =>
      .variants T [] (V.map fun υs? => match _ : υs? with
        | none => none
        | some υs => some (υs.map Ty.walkSkel_m227A))

/-- The walk skeleton of a set of variants forgets its type arguments and keeps the walk skeletons
    of its variants' field types. -/
theorem Ty.walkSkel_variants_m637A (T : String) (τs : List Ty) (V : List (Option (List Ty))) :
    Ty.walkSkel_m227A (.variants T τs V) =
      .variants T [] (V.map (Option.map (List.map Ty.walkSkel_m227A))) := by
  simp only [Ty.walkSkel_m227A, Ty.variants.injEq, true_and]
  congr 1
  funext υs?
  cases υs? with
  | none => rfl
  | some υs => rfl

/-- Two lists of the same length with pointwise equal images have equal maps. -/
theorem List.map_eq_of_getElem_m227A {α β : Type} {f : α → β} {xs ys : List α}
    (hlen : xs.length = ys.length) (h : ∀ i (hi : i < xs.length), f xs[i] = f ys[i]) :
    xs.map f = ys.map f := by
  apply List.ext_getElem (by simp only [List.length_map, hlen])
  intro i hi hi'
  simp only [List.getElem_map]
  exact h i (by simpa only [List.length_map] using hi)

/-- An entry of a list with the images of another has an entry there with the same image. -/
theorem List.getElem?_map_eq_m227A {α β : Type} {f : α → β} {xs ys : List α} {i : Nat} {x : α}
    (hs : ys.map f = xs.map f) (h : xs[i]? = some x) :
    ∃ y, ys[i]? = some y ∧ f y = f x := by
  have hi := congrArg (fun l => l[i]?) hs
  simp only [List.getElem?_map, h, Option.map_some] at hi
  cases h' : ys[i]? with
  | none =>
      rw [h'] at hi
      simp at hi
  | some y =>
      rw [h'] at hi
      simp only [Option.map_some, Option.some.injEq] at hi
      exact ⟨y, rfl, hi⟩

/-- **Layout-equivalent types have equal walk skeletons.** -/
theorem Ty.LayoutEquivalent.walkSkel_m227A {D : DeclCtx} {τ τ' : Ty}
    (h : LayoutEquivalent D τ τ') : τ.walkSkel_m227A = τ'.walkSkel_m227A := by
  induction h with
  | refl he => rw [he]
  | tuple hv hw hlen _ ih =>
      subst hv
      subst hw
      simp only [Ty.walkSkel_m227A]
      rw [List.map_eq_of_getElem_m227A hlen ih]
  | mutBorrow hv hw _ _ ihp ihc =>
      subst hv
      subst hw
      simp only [Ty.walkSkel_m227A, ihp, ihc]
  | shrBorrow hv hw _ ih | mutLoan hv hw _ ih | shrLoan hv hw _ ih | box hv hw _ ih =>
      subst hv
      subst hw
      simp only [Ty.walkSkel_m227A, ih]
  | resBorrow hv hw _ _ ihp ihf =>
      subst hv
      subst hw
      simp only [Ty.walkSkel_m227A, ihp, ihf]
  | resLoan hv hw _ _ _ ihp ihc ihf =>
      subst hv
      subst hw
      simp only [Ty.walkSkel_m227A, ihp, ihc, ihf]
  | adt hv hw _ hlen _ ih =>
      subst hv
      subst hw
      simp only [Ty.walkSkel_m227A]
      rw [List.map_eq_of_getElem_m227A hlen ih]
  | cons hv hw _ _ hlen _ ih =>
      subst hv
      subst hw
      simp only [Ty.walkSkel_m227A]
      rw [List.map_eq_of_getElem_m227A hlen ih]
  | bot hv hw _ | fnPtr hv hw =>
      subst hv
      subst hw
      simp only [Ty.walkSkel_m227A]
  | ifThenElse hv hw _ _ iha ihb =>
      subst hv
      subst hw
      simp only [Ty.walkSkel_m227A, iha, ihb]
  | @variants _ _ T τs τs' V V' hv hw _ _ hV hnone hlenυ _ ih =>
      subst hv
      subst hw
      rw [Ty.walkSkel_variants_m637A, Ty.walkSkel_variants_m637A]
      congr 1
      refine Variants.ext_lookup (by simp only [List.length_map, hV]) fun n => ?_
      rw [Variants.lookup_map_optMap, Variants.lookup_map_optMap]
      cases h₀ : Variants.lookup V n with
      | none => simp only [(hnone n).mp h₀, Option.map_none]
      | some υs =>
          cases h₁ : Variants.lookup V' n with
          | none =>
              rw [(hnone n).mpr h₁] at h₀
              simp at h₀
          | some υs' =>
              simp only [Option.map_some, Option.some.injEq]
              have hl := hlenυ n υs υs' h₀ h₁
              exact List.map_eq_of_getElem_m227A hl fun k hk =>
                ih n υs υs' h₀ h₁ k hk (by rw [← hl]; exact hk)

/-- **Instantiations at arguments with erased lifetime arguments and type-argument walk skeletons
    equal have equal walk skeletons** (the twin of `Ty.skel_substDecl_tuD`). -/
theorem Ty.walkSkel_substDecl_m227A {T_d : TypeDecl} :
    ∀ σ : Ty, ∀ {L L' : List (Option LftVar)} {τs τs' : List Ty},
      L.map LftVar.eraseTuD = L'.map LftVar.eraseTuD →
      (∀ a, ((T_d.tyArg τs a).getD (.var a)).walkSkel_m227A =
        ((T_d.tyArg τs' a).getD (.var a)).walkSkel_m227A) →
      (σ.substDecl T_d L τs).walkSkel_m227A = (σ.substDecl T_d L' τs').walkSkel_m227A := by
  intro σ
  induction σ using Ty.induct with
  | lit => intros; simp only [Ty.substDecl, Ty.walkSkel_m227A]
  | symbolic => intros; simp only [Ty.substDecl, Ty.walkSkel_m227A]
  | var a =>
      intro _ _ _ _ _ hτ
      simp only [Ty.substDecl]
      exact hτ a
  | tuple ts ih =>
      intro L L' τs τs' hL hτ
      simp only [Ty.substDecl, Ty.walkSkel_m227A, List.map_map]
      congr 1
      exact List.map_congr_left fun t ht => by
        simpa only [Function.comp_apply] using ih t ht hL hτ
  | mutBorrow α p c ihp ihc =>
      intro L L' τs τs' hL hτ
      simp only [Ty.substDecl, Ty.walkSkel_m227A, ihp hL hτ, ihc hL hτ]
  | shrBorrow α t ih | mutLoan α t ih | shrLoan α t ih =>
      intro L L' τs τs' hL hτ
      simp only [Ty.substDecl, Ty.walkSkel_m227A, ih hL hτ]
  | resBorrow α p β f ihp ihf =>
      intro L L' τs τs' hL hτ
      simp only [Ty.substDecl, Ty.walkSkel_m227A, ihp hL hτ, ihf hL hτ]
  | resLoan α p c β f ihp ihc ihf =>
      intro L L' τs τs' hL hτ
      simp only [Ty.substDecl, Ty.walkSkel_m227A, ihp hL hτ, ihc hL hτ, ihf hL hτ]
  | box t ih =>
      intro L L' τs τs' hL hτ
      simp only [Ty.substDecl, Ty.walkSkel_m227A, ih hL hτ]
  | adt U βs υs ih =>
      intro L L' τs τs' hL hτ
      simp only [Ty.substDecl, Ty.walkSkel_m227A, List.map_map]
      congr 1
      · exact List.map_congr_left fun x _ => by
          simpa only [Function.comp_apply] using TypeDecl.erase_substLftVar_tuD hL x
      · exact List.map_congr_left fun t ht => by
          simpa only [Function.comp_apply] using ih t ht hL hτ
  | cons U n υs ws _ ihw =>
      intro L L' τs τs' hL hτ
      simp only [Ty.substDecl, Ty.walkSkel_m227A, List.map_map]
      congr 1
      exact List.map_congr_left fun t ht => by
        simpa only [Function.comp_apply] using ihw t ht hL hτ
  | bot => intros; simp only [Ty.substDecl, Ty.walkSkel_m227A]
  | fnPtr => intros; simp only [Ty.substDecl, Ty.walkSkel_m227A]
  | ifThenElse s a b iha ihb =>
      intro L L' τs τs' hL hτ
      simp only [Ty.substDecl, Ty.walkSkel_m227A, iha hL hτ, ihb hL hτ]
  | variants U υs V _ ihV =>
      intro L L' τs τs' hL hτ
      rw [Ty.substDecl_variants, Ty.substDecl_variants, Ty.walkSkel_variants_m637A,
        Ty.walkSkel_variants_m637A]
      congr 1
      refine Variants.map_optMap_comm fun ws hws => ?_
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun t ht => by
        simpa only [Function.comp_apply] using ihV ws hws t ht hL hτ

/-- **The field types of a declaration, at type arguments with equal walk skeletons, have equal
    walk skeletons**, whatever the lifetime arguments (the twin of `TypeDecl.fieldTypes_skel_tuD`). -/
theorem TypeDecl.fieldTypes_walkSkel_m227A (T_d : TypeDecl) (n : Nat)
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty} (γs : List (Option Lifetime))
    (hτ : τs.map Ty.walkSkel_m227A = τs'.map Ty.walkSkel_m227A) :
    (T_d.fieldTypesExists n αs τs γs).map Ty.walkSkel_m227A =
      (T_d.fieldTypesExists n αs' τs' γs).map Ty.walkSkel_m227A := by
  simp only [TypeDecl.fieldTypesExists_eq_substDecl, List.map_map]
  refine List.map_congr_left fun σ _ => ?_
  simp only [Function.comp_apply]
  refine Ty.walkSkel_substDecl_m227A σ ?_ fun a => ?_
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

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### Landing walks across equal walk skeletons -/

/-- **Landing walks to a `⊥` transport across types with equal walk skeletons** (the twin of
    `Value.StructAtD.skel_tuD`, whose skeleton also keeps the type arguments of a constructor
    application). -/
theorem Value.StructAtD.walkSkel_m227A {lt : Bool} {v : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.StructAtD D lt v τ P u) (hlt : lt = true) (hu : ∃ A, u = .bot A) :
    ∀ τ', τ'.walkSkel_m227A = τ.walkSkel_m227A → ∃ A', Value.StructAtD D lt v τ' P (.bot A') := by
  induction h with
  | nil =>
      intro τ' hs
      obtain ⟨A, rfl⟩ := hu
      cases τ' with
      | bot A' => exact ⟨A', .nil⟩
      | _ => simp [BC.Ty.walkSkel_m227A] at hs
  | @tyIte v₀ s τ₀ τ₁ A₀ A₁ P hlt' _ _ ih₀ ih₁ =>
      intro τ' hs
      cases τ' with
      | ifThenElse s' a b =>
          simp only [BC.Ty.walkSkel_m227A, BC.Ty.ifThenElse.injEq] at hs
          obtain ⟨rfl, ha, hb⟩ := hs
          obtain ⟨A₀', h₀⟩ := ih₀ ⟨A₀, rfl⟩ a ha
          obtain ⟨A₁', h₁⟩ := ih₁ ⟨A₁, rfl⟩ b hb
          exact ⟨A₀', .tyIte hlt' h₀ h₁⟩
      | _ => simp [BC.Ty.walkSkel_m227A] at hs
  | @botBelow v₀ A P hlt' =>
      intro τ' hs
      cases τ' with
      | bot A' => exact ⟨A', .botBelow hlt'⟩
      | _ => simp [BC.Ty.walkSkel_m227A] at hs
  | tyMutLoan hlt' _ ih =>
      intro τ' hs
      cases τ' with
      | mutLoan α' t =>
          simp only [BC.Ty.walkSkel_m227A, BC.Ty.mutLoan.injEq, true_and] at hs
          obtain ⟨A', h'⟩ := ih hu t hs
          exact ⟨A', .tyMutLoan hlt' h'⟩
      | _ => simp [BC.Ty.walkSkel_m227A] at hs
  | tyShrLoan hlt' _ ih =>
      intro τ' hs
      cases τ' with
      | shrLoan α' t =>
          simp only [BC.Ty.walkSkel_m227A, BC.Ty.shrLoan.injEq, true_and] at hs
          obtain ⟨A', h'⟩ := ih hu t hs
          exact ⟨A', .tyShrLoan hlt' h'⟩
      | _ => simp [BC.Ty.walkSkel_m227A] at hs
  | tyMutLoanE _ ih =>
      intro τ' hs
      cases τ' with
      | mutLoan α' t =>
          simp only [BC.Ty.walkSkel_m227A, BC.Ty.mutLoan.injEq, true_and] at hs
          obtain ⟨A', h'⟩ := ih hu t hs
          exact ⟨A', .tyMutLoan hlt h'⟩
      | _ => simp [BC.Ty.walkSkel_m227A] at hs
  | tyShrLoanE _ ih =>
      intro τ' hs
      cases τ' with
      | shrLoan α' t =>
          simp only [BC.Ty.walkSkel_m227A, BC.Ty.shrLoan.injEq, true_and] at hs
          obtain ⟨A', h'⟩ := ih hu t hs
          exact ⟨A', .tyShrLoan hlt h'⟩
      | _ => simp [BC.Ty.walkSkel_m227A] at hs
  | tyResLoan hlt' hres _ ih =>
      intro τ' hs
      cases τ' with
      | resLoan α' p c β' f =>
          simp only [BC.Ty.walkSkel_m227A, BC.Ty.resLoan.injEq, true_and] at hs
          obtain ⟨A', h'⟩ := ih hu f hs.2.2
          exact ⟨A', .tyResLoan hlt' hres h'⟩
      | _ => simp [BC.Ty.walkSkel_m227A] at hs
  | resLoanCur hlt' _ ih =>
      intro τ' hs
      cases τ' with
      | resLoan α' p c β' f =>
          simp only [BC.Ty.walkSkel_m227A, BC.Ty.resLoan.injEq, true_and] at hs
          obtain ⟨A', h'⟩ := ih hu c hs.2.1
          exact ⟨A', .resLoanCur hlt' h'⟩
      | _ => simp [BC.Ty.walkSkel_m227A] at hs
  | @ite s b w τ_i_0 τ'' τ₀ τ₁ u P _ ih =>
      intro τ' hs
      cases τ' with
      | ifThenElse s' a c =>
          simp only [BC.Ty.walkSkel_m227A, BC.Ty.ifThenElse.injEq] at hs
          obtain ⟨rfl, ha, hc⟩ := hs
          cases b with
          | true =>
              obtain ⟨A', h'⟩ := ih hu a ha
              exact ⟨A', .ite h'⟩
          | false =>
              obtain ⟨A', h'⟩ := ih hu c hc
              exact ⟨A', .ite h'⟩
      | _ => simp [BC.Ty.walkSkel_m227A] at hs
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
          simp only [BC.Ty.walkSkel_m227A, BC.Ty.box.injEq] at hs
          obtain ⟨A', h'⟩ := ih hu t hs
          exact ⟨A', .box h'⟩
      | _ => simp [BC.Ty.walkSkel_m227A] at hs
  | mutBorrow _ ih =>
      intro τ' hs
      cases τ' with
      | mutBorrow β' p c =>
          simp only [BC.Ty.walkSkel_m227A, BC.Ty.mutBorrow.injEq, true_and] at hs
          obtain ⟨A', h'⟩ := ih hu c hs.2
          exact ⟨A', .mutBorrow h'⟩
      | _ => simp [BC.Ty.walkSkel_m227A] at hs
  | resBorrow hlt' _ ih =>
      intro τ' hs
      cases τ' with
      | resBorrow α' c β' f =>
          simp only [BC.Ty.walkSkel_m227A, BC.Ty.resBorrow.injEq, true_and] at hs
          obtain ⟨A', h'⟩ := ih hu c hs.1
          exact ⟨A', .resBorrow hlt' h'⟩
      | _ => simp [BC.Ty.walkSkel_m227A] at hs
  | tuple hw hτ _ ih =>
      intro τ' hs
      cases τ' with
      | tuple ts =>
          simp only [BC.Ty.walkSkel_m227A, BC.Ty.tuple.injEq] at hs
          obtain ⟨t, ht, hst⟩ := BC.List.getElem?_map_eq_m227A hs hτ
          obtain ⟨A', h'⟩ := ih hu t hst
          exact ⟨A', .tuple hw ht h'⟩
      | _ => simp [BC.Ty.walkSkel_m227A] at hs
  | cons hw hυ _ ih =>
      intro τ' hs
      cases τ' with
      | cons T' n' ts us =>
          simp only [BC.Ty.walkSkel_m227A, BC.Ty.cons.injEq] at hs
          obtain ⟨rfl, rfl, -, hus⟩ := hs
          obtain ⟨t, ht, hst⟩ := BC.List.getElem?_map_eq_m227A hus hυ
          obtain ⟨A', h'⟩ := ih hu t hst
          exact ⟨A', .cons hw ht h'⟩
      | _ => simp [BC.Ty.walkSkel_m227A] at hs
  | variants hltV hnV hw hυ _ ih =>
      intro τ' hs
      cases τ' with
      | variants T' ts W' =>
          rw [BC.Ty.walkSkel_variants_m637A, BC.Ty.walkSkel_variants_m637A,
            BC.Ty.variants.injEq] at hs
          obtain ⟨rfl, -, hV⟩ := hs
          obtain ⟨us, hnV', hus⟩ := BC.Variants.lookup_of_map_optMap_eq hV hnV
          obtain ⟨t, ht, hst⟩ := BC.List.getElem?_map_eq_m227A hus hυ
          obtain ⟨A', h'⟩ := ih hu t hst
          exact ⟨A', .variants hltV hnV' hw ht h'⟩
      | _ => simp [BC.Ty.walkSkel_m227A] at hs
  | vField hltV hw hυ _ ih =>
      intro τ' hs
      cases hυ with
      | variants hnV hυk =>
          cases τ' with
          | variants T' ts W' =>
              rw [BC.Ty.walkSkel_variants_m637A, BC.Ty.walkSkel_variants_m637A,
                BC.Ty.variants.injEq] at hs
              obtain ⟨rfl, -, hV⟩ := hs
              obtain ⟨us, hnV', hus⟩ := BC.Variants.lookup_of_map_optMap_eq hV hnV
              obtain ⟨t, ht, hst⟩ := BC.List.getElem?_map_eq_m227A hus hυk
              obtain ⟨A', h'⟩ := ih hu t hst
              exact ⟨A', .vField hltV hw (.variants hnV' ht) h'⟩
          | _ => simp [BC.Ty.walkSkel_m227A] at hs
      | cons hυk =>
          cases τ' with
          | cons T' n' ts us =>
              simp only [BC.Ty.walkSkel_m227A, BC.Ty.cons.injEq] at hs
              obtain ⟨rfl, rfl, -, hus⟩ := hs
              obtain ⟨t, ht, hst⟩ := BC.List.getElem?_map_eq_m227A hus hυk
              obtain ⟨A', h'⟩ := ih hu t hst
              exact ⟨A', .vField hltV hw (.cons ht) h'⟩
          | _ => simp [BC.Ty.walkSkel_m227A] at hs
      | @adt T_d αsT τsT _ hT hτk =>
          cases τ' with
          | adt T' βs ts =>
              simp only [BC.Ty.walkSkel_m227A, BC.Ty.adt.injEq] at hs
              obtain ⟨rfl, hβ, hts⟩ := hs
              obtain ⟨αs', rfl⟩ := BC.List.eq_map_ofOpt_of_erase_tuD hβ
              rw [Value.fieldTypes_getElem?_nil_m637S] at hτk
              obtain ⟨t, ht, hst⟩ := BC.List.getElem?_map_eq_m227A
                (T_d.fieldTypes_walkSkel_m227A _ (αs := αsT) (αs' := αs') [] hts.symm).symm hτk
              rw [← Value.fieldTypes_getElem?_nil_m637S] at ht
              obtain ⟨A', h'⟩ := ih hu t hst
              exact ⟨A', .vField hltV hw (.adt hT ht) h'⟩
          | _ => simp [BC.Ty.walkSkel_m227A] at hs
  | @adt T n c h τs' vs ηs ζ φ T_d αsT τsT k w τ₀ u P hT hw hτ _ ih =>
      intro τ' hs
      cases τ' with
      | adt T' βs ts =>
          simp only [BC.Ty.walkSkel_m227A, BC.Ty.adt.injEq] at hs
          obtain ⟨rfl, hβ, hts⟩ := hs
          obtain ⟨αs', rfl⟩ := BC.List.eq_map_ofOpt_of_erase_tuD hβ
          have hft := T_d.fieldTypes_walkSkel_m227A n (αs := αsT) (αs' := αs')
            (if c then [] else ηs.map some) hts.symm
          obtain ⟨t, ht, hst⟩ := BC.List.getElem?_map_eq_m227A hft.symm hτ
          obtain ⟨A', h'⟩ := ih hu t hst
          exact ⟨A', .adt hT hw ht h'⟩
      | _ => simp [BC.Ty.walkSkel_m227A] at hs

/-! ### Landing walks across an erasure of the walked value -/

/-- The erasure keeps a live reservation. -/
theorem Value.isLiveRes_eraseTypes_m227A (v : Value) : v.eraseTypes.IsLiveRes ↔ v.IsLiveRes := by
  cases v with
  | resLoan res => cases res with | true | false => simp [Value.eraseTypes, Value.IsLiveRes]
  | adt T n cons => cases cons with | false | true => simp [Value.eraseTypes, Value.IsLiveRes]
  | bot o => cases o with | none | some => simp [Value.eraseTypes, Value.IsLiveRes]
  | deadMutBorrow α p₀ p c₀ c o =>
      cases o with | none | some => simp [Value.eraseTypes, Value.IsLiveRes]
  | deadShrBorrow α τ₀ τ o =>
      cases o with | none | some => simp [Value.eraseTypes, Value.IsLiveRes]
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | activatedResLoan | cyclicResLoan | box | fnPtr | ifThenElse | variants =>
      simp [Value.eraseTypes, Value.IsLiveRes]

/-- The erasure keeps the nodes holding a live reservation. -/
theorem Value.holdsLiveRes_eraseTypes_m227A :
    ∀ v : Value, v.eraseTypes.HoldsLiveRes ↔ v.HoldsLiveRes
  | .shrLoan _ _ _ c | .fakeMutLoan _ c | .ifThenElse _ _ c _ _ => by
      simp only [Value.eraseTypes, Value.HoldsLiveRes]
      exact Value.holdsLiveRes_eraseTypes_m227A c
  | .resLoan true .. | .resLoan false .. | .adt _ _ false .. | .adt _ _ true .. | .bot none _
  | .bot (some _) _ | .deadMutBorrow _ _ _ _ _ none | .deadMutBorrow _ _ _ _ _ (some _)
  | .deadShrBorrow _ _ _ none | .deadShrBorrow _ _ _ (some _) | .lit .. | .var .. | .tuple ..
  | .mutLoan .. | .mutBorrow .. | .cyclicMutLoan .. | .cyclicMutBorrow .. | .pinnedMutBorrow ..
  | .virtualMutLoan .. | .shrBorrow .. | .resBorrow .. | .activatedResBorrow ..
  | .cyclicResBorrow .. | .activatedResLoan .. | .cyclicResLoan .. | .box .. | .fnPtr ..
  | .variants .. => by
      simp [Value.eraseTypes, Value.HoldsLiveRes]

/-- Values related by the erasure have the same erasure. -/
theorem Value.EraseRel.eraseTypes_eq_m227A {x y : Value} (h : x.EraseRel y) :
    x.eraseTypes = y.eraseTypes := by
  rcases h with rfl | h
  · rfl
  · exact h

/-- **Landing walks transport across an erasure of the walked value** (same type): the walk's value
    steps read node kinds and children, which the erasure keeps. -/
theorem Value.StructAtD.eraseTypes_m227A {v : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.StructAtD D true v τ P u) :
    ∀ {w : Value}, w.eraseTypes = v.eraseTypes → Value.StructAtD D true w τ P u := by
  induction h with
  | nil => intro w _; exact .nil
  | tyIte hlt _ _ ih₀ ih₁ => intro w he; exact .tyIte hlt (ih₀ he) (ih₁ he)
  | botBelow hlt => intro w _; exact .botBelow hlt
  | tyMutLoan hlt _ ih => intro w he; exact .tyMutLoan hlt (ih he)
  | tyShrLoan hlt _ ih => intro w he; exact .tyShrLoan hlt (ih he)
  | tyMutLoanE _ ih => intro w he; exact .tyMutLoanE (ih he)
  | tyShrLoanE _ ih => intro w he; exact .tyShrLoanE (ih he)
  | @tyResLoan v₀ α τ_p τ_c β τ_f u P hlt hres _ ih =>
      intro w he
      refine .tyResLoan hlt (fun hw => hres ?_) (ih he)
      rw [← Value.holdsLiveRes_eraseTypes_m227A, ← he, Value.holdsLiveRes_eraseTypes_m227A]
      exact hw
  | resLoanCur hlt _ ih =>
      intro w he
      simp only [Value.eraseTypes] at he
      obtain ⟨_, c', _, _, rfl, hc⟩ := Value.eraseTypes_eq_resLoan_m227A he
      exact .resLoanCur hlt (ih hc)
  | ite _ ih =>
      intro w he
      simp only [Value.eraseTypes] at he
      obtain ⟨c', _, _, rfl, hc⟩ := Value.eraseTypes_eq_ifThenElse_m227A he
      exact .ite (ih hc)
  | vIte _ ih =>
      intro w he
      simp only [Value.eraseTypes] at he
      obtain ⟨c', _, _, rfl, hc⟩ := Value.eraseTypes_eq_ifThenElse_m227A he
      exact .vIte (ih hc)
  | @vLoan v₀ c τ u P hl _ hres _ ih =>
      intro w he
      obtain ⟨c', hc', hcc⟩ := Value.childAt_of_eraseTypes he hl
      refine .vLoan hc' (fun h => Bool.noConfusion h) (fun hw => hres ?_)
        (ih hcc.eraseTypes_eq_m227A)
      rw [← Value.isLiveRes_eraseTypes_m227A, ← he, Value.isLiveRes_eraseTypes_m227A]
      exact hw
  | box _ ih =>
      intro w he
      simp only [Value.eraseTypes] at he
      obtain ⟨c', rfl, hc⟩ := Value.eraseTypes_eq_box_m227A he
      exact .box (ih hc)
  | mutBorrow _ ih =>
      intro w he
      simp only [Value.eraseTypes] at he
      obtain ⟨_, _, c', rfl, hc⟩ := Value.eraseTypes_eq_mutBorrow_m227A he
      exact .mutBorrow (ih hc)
  | resBorrow hlt _ ih =>
      intro w he
      simp only [Value.eraseTypes] at he
      obtain ⟨_, _, c', rfl, hc⟩ := Value.eraseTypes_eq_mutBorrow_m227A he
      exact .resBorrow hlt (ih hc)
  | tuple hw hτ _ ih =>
      intro w he
      simp only [Value.eraseTypes] at he
      obtain ⟨ws', rfl, hws⟩ := Value.eraseTypes_eq_tuple_m227A he
      obtain ⟨c', hc', hcc⟩ := Values.getElem?_of_eraseTypes hws hw
      exact .tuple hc' hτ (ih hcc.eraseTypes_eq_m227A)
  | @cons T n c hd τs' vs ηs ζ φ τs υs k x υ u P hw hυ _ ih =>
      intro w he
      cases c with
      | true =>
          simp only [Value.eraseTypes] at he
          obtain ⟨_, vs', rfl, hvs, -⟩ := Value.eraseTypes_eq_adt_m227A he
          obtain ⟨c', hc', hcc⟩ := Values.getElem?_of_eraseTypes (hvs rfl) hw
          exact .cons hc' hυ (ih hcc.eraseTypes_eq_m227A)
      | false =>
          simp only [Value.eraseTypes] at he
          obtain ⟨_, vs', rfl, -, hvs⟩ := Value.eraseTypes_eq_adt_m227A he
          obtain rfl := hvs rfl
          exact .cons hw hυ (ih rfl)
  | @variants T n c hd τs' vs ηs ζ φ τs Vv υs k x υ u P hltV hnV hw hυ _ ih =>
      intro w he
      cases c with
      | true =>
          simp only [Value.eraseTypes] at he
          obtain ⟨_, vs', rfl, hvs, -⟩ := Value.eraseTypes_eq_adt_m227A he
          obtain ⟨c', hc', hcc⟩ := Values.getElem?_of_eraseTypes (hvs rfl) hw
          exact .variants hltV hnV hc' hυ (ih hcc.eraseTypes_eq_m227A)
      | false =>
          simp only [Value.eraseTypes] at he
          obtain ⟨_, vs', rfl, -, hvs⟩ := Value.eraseTypes_eq_adt_m227A he
          obtain rfl := hvs rfl
          exact .variants hltV hnV hw hυ (ih rfl)
  | vField hltV hw hυ _ ih =>
      intro w he
      simp only [Value.eraseTypes] at he
      obtain ⟨_, vs', _, rfl, hvs⟩ := Value.eraseTypes_eq_variants_m637A he
      obtain ⟨c', hc', hcc⟩ := Values.getElem?_of_eraseTypes hvs hw
      exact .vField hltV hc' hυ (ih hcc.eraseTypes_eq_m227A)
  | @adt T n c hd τs' vs ηs ζ φ T_d αsT τsT k x τ u P hT hw hτ _ ih =>
      intro w he
      cases c with
      | true =>
          simp only [Value.eraseTypes] at he
          obtain ⟨_, vs', rfl, hvs, -⟩ := Value.eraseTypes_eq_adt_m227A he
          obtain ⟨c', hc', hcc⟩ := Values.getElem?_of_eraseTypes (hvs rfl) hw
          exact .adt hT hc' hτ (ih hcc.eraseTypes_eq_m227A)
      | false =>
          simp only [Value.eraseTypes] at he
          obtain ⟨_, vs', rfl, -, hvs⟩ := Value.eraseTypes_eq_adt_m227A he
          obtain rfl := hvs rfl
          exact .adt hT hw hτ (ih rfl)

/-- **(W) The landing walk across a layout restore**: same erasure, layout-equivalent walked type
    (m225I's `structAtD_of_layout`). -/
theorem Value.StructAtD.layout_m227A {v w : Value} {τ τ' A : BC.Ty} {S : PathElems}
    (h : Value.StructAtD D true v τ S (.bot A)) (hew : w.eraseTypes = v.eraseTypes)
    (hle : BC.Ty.LayoutEquivalent D τ τ') :
    ∃ A', Value.StructAtD D true w τ' S (.bot A') :=
  (h.eraseTypes_m227A hew).walkSkel_m227A rfl ⟨A, rfl⟩ τ' hle.walkSkel_m227A.symm

/-! ### Positions across an erasure -/

theorem Value.eraseTypes_eq_mutLoan_m227A {v : Value} {vis : Bool} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (h : v.eraseTypes = .mutLoan vis ℓ α₀ α τ_f τs) :
    ∃ τ_f' τs', v = .mutLoan vis ℓ α₀ α τ_f' τs' := by
  cases v with
  | mutLoan vis' ℓ' α₀' α' τ_f' τs' =>
      simp only [Value.eraseTypes, Value.mutLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, -, -⟩ := h
      exact ⟨τ_f', τs', rfl⟩
  | lit | var | tuple | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | fnPtr | ifThenElse
  | variants =>
      simp [Value.eraseTypes] at h
  | deadMutBorrow α p₀ p c₀ c o => cases o with | none | some => simp [Value.eraseTypes] at h
  | deadShrBorrow α τ₀ τ o => cases o with | none | some => simp [Value.eraseTypes] at h
  | bot o τ => cases o with | none | some => simp [Value.eraseTypes] at h
  | adt T n cons => cases cons with | false | true => simp [Value.eraseTypes] at h

theorem Value.eraseTypes_eq_cyclicResLoan_m227A {v c : Value} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (h : v.eraseTypes = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c) :
    ∃ τ_f' τs' c', v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f' τs' c' := by
  cases v with
  | cyclicResLoan vis' ℓ' Α_c' β₀' β' τ_f' τs' c' =>
      simp only [Value.eraseTypes, Value.cyclicResLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, -, -, -⟩ := h
      exact ⟨τ_f', τs', c', rfl⟩
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | resLoan | activatedResLoan | box | fnPtr | ifThenElse | variants =>
      simp [Value.eraseTypes] at h
  | deadMutBorrow α p₀ p c₀ c o => cases o with | none | some => simp [Value.eraseTypes] at h
  | deadShrBorrow α τ₀ τ o => cases o with | none | some => simp [Value.eraseTypes] at h
  | bot o τ => cases o with | none | some => simp [Value.eraseTypes] at h
  | adt T n cons => cases cons with | false | true => simp [Value.eraseTypes] at h

/-- **Folded spines transport across the erasure.** -/
theorem Value.FoldedSpineAlong.eraseRel_m227A :
    ∀ (P : PathElems) {x y : Value}, x.EraseRel y → x.FoldedSpineAlong P → y.FoldedSpineAlong P
  | [], _, _, _, _ => trivial
  | e :: P, x, y, hxy, h => by
      rcases hxy with rfl | he
      · exact h
      cases x with
      | box c =>
          cases e with
          | deref =>
              simp only [Value.eraseTypes] at he
              obtain ⟨c', rfl, hc⟩ := Value.eraseTypes_eq_box_m227A he.symm
              exact Value.FoldedSpineAlong.eraseRel_m227A P (.inr hc.symm) h
          | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h
      | mutBorrow ℓ α₀ α p₀ p c =>
          cases e with
          | deref =>
              simp only [Value.eraseTypes] at he
              obtain ⟨_, _, c', rfl, hc⟩ := Value.eraseTypes_eq_mutBorrow_m227A he.symm
              exact Value.FoldedSpineAlong.eraseRel_m227A P (.inr hc.symm) h
          | loan | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h
      | tuple ws =>
          cases e with
          | field i =>
              simp only [Value.eraseTypes] at he
              obtain ⟨ws', rfl, hws⟩ := Value.eraseTypes_eq_tuple_m227A he.symm
              obtain ⟨c, hc, hcP⟩ := h
              obtain ⟨c', hc', hcc⟩ := Values.getElem?_of_eraseTypes hws hc
              exact ⟨c', hc', Value.FoldedSpineAlong.eraseRel_m227A P hcc.symm hcP⟩
          | deref | loan | bot | var | cycle | ifThenElse => simp [Value.FoldedSpineAlong] at h
      | adt T n cons αs τs ws ηs ζ φ =>
          cases e with
          | field i =>
              obtain ⟨c, hc, hcP⟩ := h
              cases cons with
              | true =>
                  simp only [Value.eraseTypes] at he
                  obtain ⟨_, ws', rfl, hws, -⟩ := Value.eraseTypes_eq_adt_m227A he.symm
                  obtain ⟨c', hc', hcc⟩ := Values.getElem?_of_eraseTypes (hws rfl) hc
                  exact ⟨c', hc', Value.FoldedSpineAlong.eraseRel_m227A P hcc.symm hcP⟩
              | false =>
                  simp only [Value.eraseTypes] at he
                  obtain ⟨_, ws', rfl, -, hws⟩ := Value.eraseTypes_eq_adt_m227A he.symm
                  obtain rfl := hws rfl
                  exact ⟨c, hc, hcP⟩
          | deref | loan | bot | var | cycle | ifThenElse => simp [Value.FoldedSpineAlong] at h
      | variants T n τs ws V =>
          cases e with
          | field i =>
              simp only [Value.eraseTypes] at he
              obtain ⟨_, ws', _, rfl, hws⟩ := Value.eraseTypes_eq_variants_m637A he.symm
              obtain ⟨c, hc, hcP⟩ := h
              obtain ⟨c', hc', hcc⟩ := Values.getElem?_of_eraseTypes hws hc
              exact ⟨c', hc', Value.FoldedSpineAlong.eraseRel_m227A P hcc.symm hcP⟩
          | deref | loan | bot | var | cycle | ifThenElse => simp [Value.FoldedSpineAlong] at h
      | fakeMutLoan α c =>
          cases e with
          | loan =>
              simp only [Value.eraseTypes] at he
              obtain ⟨c', rfl, hc⟩ := Value.eraseTypes_eq_fakeMutLoan_m227A he.symm
              exact Value.FoldedSpineAlong.eraseRel_m227A P (.inr hc.symm) h
          | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h
      | shrLoan vis ℓ α c =>
          cases e with
          | loan =>
              simp only [Value.eraseTypes] at he
              obtain ⟨c', rfl, hc⟩ := Value.eraseTypes_eq_shrLoan_m227A he.symm
              exact Value.FoldedSpineAlong.eraseRel_m227A P (.inr hc.symm) h
          | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h
      | resLoan res ℓ α₀ α p c vis β₀ β τ_f τs =>
          cases res with
          | true =>
              cases e with
              | loan =>
                  simp only [Value.eraseTypes] at he
                  obtain ⟨_, c', _, _, rfl, hc⟩ := Value.eraseTypes_eq_resLoan_m227A he.symm
                  exact Value.FoldedSpineAlong.eraseRel_m227A P (.inr hc.symm) h
              | deref | bot | var | cycle | field _ | ifThenElse =>
                  simp [Value.FoldedSpineAlong] at h
          | false => simp [Value.FoldedSpineAlong] at h
      | activatedResLoan α p τ β τ_f c =>
          cases e with
          | loan =>
              simp only [Value.eraseTypes] at he
              obtain ⟨_, _, _, rfl⟩ := Value.eraseTypes_eq_activatedResLoan_m227A he.symm
              exact h
          | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h
      | activatedResBorrow α p β τ_f c =>
          cases e with
          | loan =>
              simp only [Value.eraseTypes] at he
              obtain ⟨_, _, rfl⟩ := Value.eraseTypes_eq_activatedResBorrow_m227A he.symm
              exact h
          | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.FoldedSpineAlong] at h
      | ifThenElse s b c τ_i_0 τ =>
          cases e with
          | ifThenElse =>
              simp only [Value.eraseTypes] at he
              obtain ⟨c', _, _, rfl, hc⟩ := Value.eraseTypes_eq_ifThenElse_m227A he.symm
              exact Value.FoldedSpineAlong.eraseRel_m227A P (.inr hc.symm) h
          | deref | loan | bot | var | cycle | field _ => simp [Value.FoldedSpineAlong] at h
      | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
      | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan
      | bot | fnPtr =>
          simp [Value.FoldedSpineAlong] at h

/-- Activated content transports across the erasure. -/
theorem Value.InArlArbContent.eraseRel_m227A {x y : Value} (hxy : x.EraseRel y) {P : PathElems}
    (h : x.InArlArbContent P) : y.InArlArbContent P := by
  obtain ⟨Q₀, R, u, rfl, hr, hk⟩ := h
  obtain ⟨u', hu', huu⟩ := Value.read_of_eraseTypes hxy.symm hr
  have he := huu.eraseTypes_eq_m227A
  rcases hk with ⟨α, τ_p, β, τ_f, c, rfl⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl⟩
  · simp only [Value.eraseTypes] at he
    obtain ⟨_, _, rfl⟩ := Value.eraseTypes_eq_activatedResBorrow_m227A he
    exact ⟨Q₀, R, _, rfl, hu', .inl ⟨_, _, _, _, _, rfl⟩⟩
  · simp only [Value.eraseTypes] at he
    obtain ⟨_, _, _, rfl⟩ := Value.eraseTypes_eq_activatedResLoan_m227A he
    exact ⟨Q₀, R, _, rfl, hu', .inr ⟨_, _, _, _, _, _, rfl⟩⟩

/-- A folded value read in `x` is read, with the same fields and hidden lifetimes, in a value
    related by the erasure. -/
theorem Value.read_adt_eraseRel_m227A {x y : Value} (hxy : x.EraseRel y) {Q : PathElems}
    {T : String} {n : Nat} {αs : Option AdtHeader} {τs : List BC.Ty} {υs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hr : Read x Q (.adt T n false αs τs υs ηs ζ φ)) :
    ∃ τs₀, Read y Q (.adt T n false αs τs₀ υs ηs ζ φ) := by
  obtain ⟨u, hu, huu⟩ := Value.read_of_eraseTypes hxy.symm hr
  rcases huu with rfl | huu
  · exact ⟨τs, hu⟩
  · obtain ⟨τs₀, rfl⟩ := Value.eq_adt_of_eraseTypes huu
    exact ⟨τs₀, hu⟩

/-- The anchor chains of two environments with the same hidden lifetimes and anchors agree. -/
theorem Env.chain_congr_m227A {Ω Ω' : Env} (hhid : Ω'.hidden = Ω.hidden)
    (hanch : Ω'.anchors = Ω.anchors) (a : Lifetime) : Env.chain Ω' a = Env.chain Ω a := by
  have hs : Env.ChainStep Ω' = Env.ChainStep Ω := by
    funext ζ η
    simp only [Env.ChainStep, hhid, hanch]
  unfold Env.chain
  rw [hhid]
  congr 1
  rw [hs]

/-- Hiding-chain folds transport across the erasure, between environments with the same anchor
    chains. -/
theorem Value.InsideFoldedHidingChainAlong.layout_m227A {Ω Ω' : Env} {x y : Value}
    (hxy : x.EraseRel y) (hch : ∀ a, Env.chain Ω' a = Env.chain Ω a) {P : PathElems}
    {a : Lifetime} (h : x.InsideFoldedHidingChainAlong Ω P a) :
    y.InsideFoldedHidingChainAlong Ω' P a := by
  obtain ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη⟩ := h
  obtain ⟨τs₀, hr'⟩ := Value.read_adt_eraseRel_m227A hxy hr
  exact ⟨Q, e, S, T, n, αs, τs₀, υs, ηs, ζ, φ, hP, hr', by simpa only [hch] using hη⟩

/-- **Landing subjects pull back across the erasure.** -/
theorem Value.LandSubjectAt.eraseRel_m227A {x y : Value} (hxy : x.EraseRel y) {P : PathElems}
    {a : Lifetime} (h : y.LandSubjectAt P a) : x.LandSubjectAt P a := by
  rcases h with ((⟨vis, ℓ, α, τ_f, τs, hr⟩ | ⟨α, c, τ_f, τs, hr⟩) |
      ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr, ha⟩) | hs
  · obtain ⟨u, hu, huu⟩ := Value.read_of_eraseTypes hxy hr
    have he := huu.eraseTypes_eq_m227A
    simp only [Value.eraseTypes] at he
    obtain ⟨_, _, rfl⟩ := Value.eraseTypes_eq_mutLoan_m227A he
    exact .inl (.inl (.inl ⟨vis, ℓ, α, _, _, hu⟩))
  · obtain ⟨u, hu, huu⟩ := Value.read_of_eraseTypes hxy hr
    have he := huu.eraseTypes_eq_m227A
    simp only [Value.eraseTypes] at he
    obtain ⟨c', _, _, rfl, -⟩ := Value.eraseTypes_eq_virtualMutLoan_m227A he
    exact .inl (.inl (.inr ⟨α, c', _, _, hu⟩))
  · obtain ⟨u, hu, huu⟩ := Value.read_of_eraseTypes hxy hr
    have he := huu.eraseTypes_eq_m227A
    simp only [Value.eraseTypes] at he
    obtain ⟨_, c', _, _, rfl, -⟩ := Value.eraseTypes_eq_resLoan_m227A he
    exact .inl (.inr ⟨ℓ, α₀, α, _, c', vis, β₀, β, _, _, hu, ha⟩)
  · rcases hs with ⟨ℓ, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr⟩ |
        ⟨vis, ℓ, Α_c, β, τ_f, τs, v_c, hr⟩
    · obtain ⟨u, hu, huu⟩ := Value.read_of_eraseTypes hxy hr
      have he := huu.eraseTypes_eq_m227A
      simp only [Value.eraseTypes] at he
      obtain ⟨_, c', _, _, rfl, -⟩ := Value.eraseTypes_eq_resLoan_m227A he
      exact .inr (.inl ⟨ℓ, α, _, c', vis, β₀, β, _, _, hu⟩)
    · obtain ⟨u, hu, huu⟩ := Value.read_of_eraseTypes hxy hr
      have he := huu.eraseTypes_eq_m227A
      simp only [Value.eraseTypes] at he
      obtain ⟨_, _, c', rfl⟩ := Value.eraseTypes_eq_cyclicResLoan_m227A he
      exact .inr (.inr ⟨vis, ℓ, Α_c, β, _, _, c', hu⟩)

/-! ### Typing anchors and deep `⊥` across a layout restore -/

/-- **A typing anchor of the source is one of the restored value**, at the same node, with a type of
    the same walk skeleton: the anchors sit in typed containers (folded values, activated reserved
    nodes), whose contents the erasure keeps, and their types are components of the container's BC
    view, which `Value.PathLE` relates by layout equivalence. -/
theorem Value.TypeAnchor.layout_m227A {v v' x : Value} {Q : PathElems} {τ : BC.Ty}
    (hew : v'.eraseTypes = v.eraseTypes) (hpl : Value.PathLE D v v')
    (h : v.TypeAnchor D Q x τ) :
    ∃ τ', v'.TypeAnchor D Q x τ' ∧ τ'.walkSkel_m227A = τ.walkSkel_m227A := by
  obtain ⟨Q₀, hs, hr, hk⟩ := h
  have hrel : v.EraseRel v' := .inr hew.symm
  have hs' := Value.FoldedSpineAlong.eraseRel_m227A Q₀ hrel hs
  rcases hk with ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hr₀, hT, hτ⟩ |
      ⟨α, τ_p, β, τ_f, c, rfl, hr₀, rfl⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl, hr₀, hcs, hcl, rfl⟩
  · obtain ⟨τs₀, hu'⟩ := Value.read_adt_eraseRel_m227A hrel hr₀
    obtain ⟨x₀, hx₀, hle⟩ := hpl Q₀ _ hu'
    obtain rfl := Read.det hx₀ hr₀
    simp only [Value.toBC] at hle
    obtain ⟨us, hus, hlen, hpt⟩ := BC.Ty.LayoutEquivalent.inv_adt hle
    simp only [BC.Ty.adt.injEq, true_and] at hus
    subst hus
    have hsk : τs.map BC.Ty.walkSkel_m227A = τs₀.map BC.Ty.walkSkel_m227A :=
      BC.List.map_eq_of_getElem_m227A hlen fun i hi => (hpt i hi).walkSkel_m227A
    have hft := T_d.fieldTypes_walkSkel_m227A n (αs := αs) (αs' := αs) (ηs.map some) hsk
    obtain ⟨τ', hτ', hst⟩ := BC.List.getElem?_map_eq_m227A hft.symm hτ
    have hrx : Read v' (Q₀ ++ [.field k]) x := by
      obtain ⟨m, hm, hmx⟩ := Read.split hr
      obtain rfl := Read.det hm hr₀
      refine hu'.append ?_
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hmx
      exact Read.cons_iff.mpr ⟨c, by simpa only [Value.childAt] using hc, hcr⟩
    exact ⟨τ', ⟨Q₀, hs', hrx, .inl ⟨k, T, n, αs, θ₀, τs₀, vs, ηs, ζ, φ, T_d, rfl, hu', hT, hτ'⟩⟩,
      hst⟩
  · obtain ⟨u', hu', huu⟩ := Value.read_of_eraseTypes hrel.symm hr₀
    have he := huu.eraseTypes_eq_m227A
    simp only [Value.eraseTypes] at he
    obtain ⟨τ_p', τ_f', rfl⟩ := Value.eraseTypes_eq_activatedResBorrow_m227A he
    obtain ⟨x₀, hx₀, hle⟩ := hpl Q₀ _ hu'
    obtain rfl := Read.det hx₀ hr₀
    simp only [Value.toBC] at hle
    obtain ⟨p', f', hpf, hlp, hlf⟩ := BC.Ty.LayoutEquivalent.inv_resBorrow hle
    simp only [BC.Ty.resBorrow.injEq, true_and] at hpf
    obtain ⟨rfl, rfl⟩ := hpf
    have hrx : Read v' (Q₀ ++ [.loan]) x := by
      obtain ⟨m, hm, hmx⟩ := Read.split hr
      obtain rfl := Read.det hm hr₀
      refine hu'.append ?_
      obtain ⟨c₀, hc, hcr⟩ := Read.cons_iff.mp hmx
      exact Read.cons_iff.mpr ⟨c₀, by simpa only [Value.childAt] using hc, hcr⟩
    refine ⟨.mutBorrow β τ_f' τ_p', ⟨Q₀, hs', hrx, .inr (.inl ⟨α, τ_p', β, τ_f', c, rfl, hu', rfl⟩)⟩,
      ?_⟩
    simp only [BC.Ty.walkSkel_m227A, hlp.walkSkel_m227A, hlf.walkSkel_m227A]
  · obtain ⟨u', hu', huu⟩ := Value.read_of_eraseTypes hrel.symm hr₀
    have he := huu.eraseTypes_eq_m227A
    simp only [Value.eraseTypes] at he
    obtain ⟨τ_p', τ_c', τ_f', rfl⟩ := Value.eraseTypes_eq_activatedResLoan_m227A he
    obtain ⟨x₀, hx₀, hle⟩ := hpl Q₀ _ hu'
    obtain rfl := Read.det hx₀ hr₀
    simp only [Value.toBC] at hle
    obtain ⟨p', c', f', hpf, -, -, hlf⟩ := BC.Ty.LayoutEquivalent.inv_resLoan hle
    simp only [BC.Ty.resLoan.injEq, true_and] at hpf
    obtain ⟨rfl, rfl, rfl⟩ := hpf
    have hrx : Read v' (Q₀ ++ [.loan, .loan]) x := by
      obtain ⟨m, hm, hmx⟩ := Read.split hr
      obtain rfl := Read.det hm hr₀
      refine hu'.append ?_
      obtain ⟨c₀, hc, hcr⟩ := Read.cons_iff.mp hmx
      exact Read.cons_iff.mpr ⟨c₀, by simpa only [Value.childAt] using hc, hcr⟩
    exact ⟨τ_f', ⟨Q₀, hs', hrx, .inr (.inr ⟨α, τ_p', τ_c', β, τ_f', c, rfl, hu', hcs, hcl, rfl⟩)⟩,
      hlf.walkSkel_m227A.symm⟩

/-- **Deep-below-`⊥` across a layout restore** (m225I's `belowBotD_of_layout`). -/
theorem Value.BelowBotD.layout_m227A {v v' : Value} (hew : v'.eraseTypes = v.eraseTypes)
    (hpl : Value.PathLE D v v') {S : PathElems} (h : v.BelowBotD D S) : v'.BelowBotD D S := by
  obtain ⟨Q, x, τ, S₁, S₂, A, rfl, ha, hw⟩ := h
  obtain ⟨τ', ha', hsk⟩ := ha.layout_m227A hew hpl
  obtain ⟨A', hw'⟩ := hw.walkSkel_m227A rfl ⟨A, rfl⟩ τ' hsk
  exact ⟨Q, x, τ', S₁, S₂, A', rfl, ha', hw'⟩

/-- The contents of corresponding mutable borrows of two values related by `Value.PathLE` are
    related by `Value.PathLE`. -/
theorem Value.PathLE.mutBorrowContent_m227A {v v' : Value} (hpl : Value.PathLE D v v')
    {S : PathElems} {ℓ ℓ' : LoanId} {α₀ α₀' : Lifetime} {α α' : Option Lifetime}
    {τ₀ τ τ₀' τ' : BC.Ty} {c c' : Value}
    (hr : Read v S (.mutBorrow ℓ α₀ α τ₀ τ c)) (hr' : Read v' S (.mutBorrow ℓ' α₀' α' τ₀' τ' c')) :
    Value.PathLE D c c' := by
  intro P x' hx'
  obtain ⟨x, hx, hle⟩ := hpl (S ++ .deref :: P) x' (hr'.append (Read.cons_iff.mpr ⟨c', rfl, hx'⟩))
  obtain ⟨m, hm, hmx⟩ := Read.split hx
  obtain rfl := Read.det hm hr
  obtain ⟨c₀, hc₀, hcr⟩ := Read.cons_iff.mp hmx
  simp only [Value.childAt, Option.some.injEq] at hc₀
  subst hc₀
  exact ⟨x, hcr, hle⟩

/-- **`Value.PromiseLanded` across a layout restore**: of the root (erasure), of the borrow's content
    (erasure and `Value.PathLE`) and of its promise (layout equivalence). -/
theorem Value.PromiseLanded.layout_m227A {Ω Ω' : Env} {v v' w w' : Value} {S X : PathElems}
    {τ_p τ_p' : BC.Ty} {a : Lifetime} (hrel : v.EraseRel v')
    (hch : ∀ a, Env.chain Ω' a = Env.chain Ω a) (hew : w'.eraseTypes = w.eraseTypes)
    (hpl : Value.PathLE D w w') (hle : BC.Ty.LayoutEquivalent D τ_p τ_p')
    (h : Value.PromiseLanded D Ω v S w τ_p X a) : Value.PromiseLanded D Ω' v' S w' τ_p' X a := by
  rcases h with ⟨S₁, S₂, B, rfl, hw⟩ | hns | hb | harl | hhid
  · obtain ⟨B', hw'⟩ := hw.layout_m227A hew hle
    exact .inl ⟨S₁, S₂, B', rfl, hw'⟩
  · exact .inr (.inl fun hs => hns (Value.FoldedSpineAlong.eraseRel_m227A X (.inr hew) hs))
  · exact .inr (.inr (.inl (hb.layout_m227A hew hpl)))
  · exact .inr (.inr (.inr (.inl (harl.eraseRel_m227A (.inr hew.symm)))))
  · exact .inr (.inr (.inr (.inr (hhid.layout_m227A hrel hch))))

/-! ### The two stored landing clauses across a layout restore -/

/-- **`loans_landed` (stored clause) across a layout restore of every binding** (m225I's
    `loansLandedOuter_of_layout`). -/
theorem Env.LoansLandedOuter.layout_m227A {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.LoansLandedOuter D Γ Ω)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hhid : Ω'.hidden = Ω.hidden) (hch : ∀ a, Env.chain Ω' a = Env.chain Ω a)
    (hlay : ∀ (i : Nat) (b : BC.Binder) (v' : Value), Ω'.bindings[i]? = some (b, v') →
      ∃ v, Ω.bindings[i]? = some (b, v) ∧ v'.eraseTypes = v.eraseTypes ∧ Value.PathLE D v v') :
    Env.LoansLandedOuter D Γ Ω' := by
  intro i x root' P α₀ hb hsub hi hcond
  obtain ⟨v, hb₀, hew, hpl⟩ := hlay i _ root' hb
  have hrel : v.EraseRel root' := .inr hew.symm
  have hl := h i x v P α₀ hb₀ (hsub.eraseRel_m227A hrel) (hcur ▸ hi)
    (by rw [← hhid]; exact hcond)
  rcases hl with hns | hbb | harl | hhd
  · exact .inl fun hs => hns (Value.FoldedSpineAlong.eraseRel_m227A P hrel.symm hs)
  · exact .inr (.inl (hbb.layout_m227A hew hpl))
  · exact .inr (.inr (.inl (harl.eraseRel_m227A hrel)))
  · exact .inr (.inr (.inr (hhd.layout_m227A hrel hch)))

/-- Reserved-borrow subjects pull back across the erasure. -/
theorem Value.RbNeAt_m402A.eraseRel_m402A {x y : Value} (hxy : x.EraseRel y) {P : PathElems}
    {a : Lifetime} (h : y.RbNeAt_m402A P a) : x.RbNeAt_m402A P a := by
  obtain ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, hr, hne⟩ := h
  obtain ⟨u, hu, huu⟩ := Value.read_of_eraseTypes hxy hr
  have he := huu.eraseTypes_eq_m227A
  simp only [Value.eraseTypes] at he
  cases u with
  | resBorrow res' ℓ' α₀' α' τ_p' τs' β₀' β' τ_f_0' τ_f' =>
      simp only [Value.eraseTypes, Value.resBorrow.injEq] at he
      obtain ⟨-, -, rfl, -, -, -, rfl, -, -, -⟩ := he
      exact ⟨res', ℓ', α', τ_p', τs', β₀', β', τ_f_0', τ_f', hu, hne⟩
  | lit | var | tuple | mutLoan | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | mutBorrow | activatedResBorrow
  | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | fnPtr | ifThenElse
  | variants =>
      simp [Value.eraseTypes] at he
  | adt T n c αs τs₀ vs ηs ζ φ => cases c with | true | false => simp [Value.eraseTypes] at he
  | deadMutBorrow α p₀ p c₀ c o => cases o with | none | some => simp [Value.eraseTypes] at he
  | deadShrBorrow α τ₀ τ o => cases o with | none | some => simp [Value.eraseTypes] at he
  | bot o τ => cases o with | none | some => simp [Value.eraseTypes] at he

/-- **V1's subjects pull back across the erasure** (round m402A): the landing subjects by
    `Value.LandSubjectAt.eraseRel_m227A`; a reserved borrow erases to one with the same initial
    lifetimes. -/
theorem Value.SubjA_m402A.eraseRel_m402A {x y : Value} (hxy : x.EraseRel y) {P : PathElems}
    {a : Lifetime} (h : y.SubjA_m402A P a) : x.SubjA_m402A P a :=
  h.imp (fun h => h.eraseRel_m227A hxy) (fun h => h.eraseRel_m402A hxy)

/-- **`outer_nf_syn` across a layout restore of every binding** (round m354A; the syntactic twin of
    `Env.LoansLandedOuter.layout_m227A`: the relaid values erase to the same values, which keeps
    the folded spines, activated contents and hiding-chain folds). -/
theorem Env.OuterNFSyn_m349I.layout_m354A {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.OuterNFSyn_m349I Γ Ω)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hch : ∀ a, Env.chain Ω' a = Env.chain Ω a)
    (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors)
    (hlay : ∀ (i : Nat) (b : BC.Binder) (v' : Value), Ω'.bindings[i]? = some (b, v') →
      ∃ v, Ω.bindings[i]? = some (b, v) ∧ v'.eraseTypes = v.eraseTypes ∧ Value.PathLE D v v') :
    Env.OuterNFSyn_m349I Γ Ω' := by
  intro i x root' P α₀ hi hb hsub
  obtain ⟨v, hb₀, hew, -⟩ := hlay i _ root' hb
  have hrel : v.EraseRel root' := .inr hew.symm
  have hsub₀ : (v.LandSubjectAt P α₀ ∧ α₀ ∉ Γ.frozen) ∨
      (v.RbNeAt_m402A P α₀ ∧ α₀ ∉ Γ.frozen ∧ α₀ ∉ Env.frz Γ Ω) := by
    rcases hsub with ⟨hl, hf⟩ | ⟨hrb, hf, hfrz⟩
    · exact .inl ⟨hl.eraseRel_m227A hrel, hf⟩
    · exact .inr ⟨hrb.eraseRel_m402A hrel, hf, fun hm => hfrz (Env.frz_sub_of_iff_m367B subset_rfl hA hm)⟩
  rcases h i x v P α₀ (hcur ▸ hi) hb₀ hsub₀ with hns | hhd
  · exact .inl fun hs => hns (Value.FoldedSpineAlong.eraseRel_m227A P hrel.symm hs)
  · exact .inr (hhd.layout_m227A hrel hch)

/-- **`outer_mb_syn` across a layout restore of every binding** (round m367B; the borrow twin of
    `Env.OuterNFSyn_m349I.layout_m354A`: a subject of the target erases to one of the source, with
    the same initial lifetime). -/
theorem Env.OuterMbSyn_m353I.layout_m367B {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.OuterMbSyn_m353I Γ Ω)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hch : ∀ a, Env.chain Ω' a = Env.chain Ω a)
    (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors)
    (hlay : ∀ (i : Nat) (b : BC.Binder) (v' : Value), Ω'.bindings[i]? = some (b, v') →
      ∃ v, Ω.bindings[i]? = some (b, v) ∧ v'.eraseTypes = v.eraseTypes ∧ Value.PathLE D v v') :
    Env.OuterMbSyn_m353I Γ Ω' := by
  intro i x root' P ℓ α₀ α τ_p_0' τ_p' w' hi hb hr
  obtain ⟨v, hb₀, hew, -⟩ := hlay i _ root' hb
  have hrel : v.EraseRel root' := .inr hew.symm
  obtain ⟨u, hu, huu⟩ := Value.read_of_eraseTypes hrel hr
  have hue := huu.eraseTypes_eq_m227A
  simp only [Value.eraseTypes] at hue
  obtain ⟨τ_p_0, τ_p, w, rfl, -⟩ := Value.eraseTypes_eq_mutBorrow_m227A hue
  have h0 := h i x v P ℓ α₀ α τ_p_0 τ_p w (hcur ▸ hi) hb₀ hu
  have htr : ∀ {b}, ¬ v.FoldedSpineAlong P ∨ v.InsideFoldedHidingChainAlong Ω P b →
      ¬ root'.FoldedSpineAlong P ∨ root'.InsideFoldedHidingChainAlong Ω' P b := by
    intro b hvb
    rcases hvb with hns | hhd
    · exact .inl fun hs => hns (Value.FoldedSpineAlong.eraseRel_m227A P hrel.symm hs)
    · exact .inr (hhd.layout_m227A hrel hch)
  exact ⟨fun hf hfrz =>
      htr (h0.1 hf (fun hm => hfrz (Env.frz_sub_of_iff_m367B subset_rfl hA hm))),
    fun a ha hf hfrz =>
      htr (h0.2 a ha hf (fun hm => hfrz (Env.frz_sub_of_iff_m367B subset_rfl hA hm)))⟩

/-- **`promise_landed` (stored clause) across a layout restore of every binding** (m225I's
    `promiseLandedOuter_of_layout`). -/
theorem Env.PromiseLandedOuter.layout_m227A {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.PromiseLandedOuter D Γ Ω)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hhid : Ω'.hidden = Ω.hidden) (hch : ∀ a, Env.chain Ω' a = Env.chain Ω a)
    (hlay : ∀ (i : Nat) (b : BC.Binder) (v' : Value), Ω'.bindings[i]? = some (b, v') →
      ∃ v, Ω.bindings[i]? = some (b, v) ∧ v'.eraseTypes = v.eraseTypes ∧ Value.PathLE D v v') :
    Env.PromiseLandedOuter D Γ Ω' := by
  intro i x root' S ℓ α₀ α τ_p_0' τ_p' w' X a hb hr hi hps hexp hsub hcond
  obtain ⟨v, hb₀, hew, hpl⟩ := hlay i _ root' hb
  have hrel : v.EraseRel root' := .inr hew.symm
  obtain ⟨u, hu, huu⟩ := Value.read_of_eraseTypes hrel hr
  have hue := huu.eraseTypes_eq_m227A
  simp only [Value.eraseTypes] at hue
  obtain ⟨τ_p_0, τ_p, w, rfl, hww⟩ := Value.eraseTypes_eq_mutBorrow_m227A hue
  obtain ⟨x₀, hx₀, hle⟩ := hpl S _ hr
  obtain rfl := Read.det hx₀ hu
  simp only [Value.toBC] at hle
  obtain ⟨p', c', hpc, hlp, -⟩ := BC.Ty.LayoutEquivalent.inv_mutBorrow hle
  simp only [BC.Ty.mutBorrow.injEq, true_and] at hpc
  obtain ⟨rfl, -⟩ := hpc
  have hps₀ : Env.PromiseSubject Γ Ω i α₀ α := by
    unfold Env.PromiseSubject at hps ⊢
    rw [← hhid, ← hcur]
    exact hps
  have hexp₀ : v.ExposedMB D S :=
    ⟨Value.FoldedSpineAlong.eraseRel_m227A S hrel.symm hexp.1,
      fun hb' => hexp.2.1 (hb'.layout_m227A hew hpl),
      fun ha => hexp.2.2 (ha.eraseRel_m227A hrel)⟩
  exact (h i x v S ℓ α₀ α τ_p_0 τ_p w X a hb₀ hu (hcur ▸ hi) hps₀ hexp₀
    (hsub.eraseRel_m227A (.inr hww)) (by rw [← hhid]; exact hcond)).layout_m227A hrel hch
    hww.symm (hpl.mutBorrowContent_m227A hu hr) hlp

end BorrowCheck.LLBCA

end
