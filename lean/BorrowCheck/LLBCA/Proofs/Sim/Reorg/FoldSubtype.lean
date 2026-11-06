module

public import BorrowCheck.BC.Proofs.SubtypingBase
public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.Proofs.HR.Ctx
public import BorrowCheck.BC.Proofs.AllValid

/-!
# Folds without hidden lifetimes are BC subtyping steps

A BC Reorg-Fold that hides no lifetime (`γ⃗ = []`) only replaces, at a place reached with
`mut`, a constructor application by its folded type, which is Subtype-Cons-Adt; likewise a BC
Reorg-Forget-MutableBorrow that hides no lifetime (`H = ∅`) only forgets the borrow, which is
Subtype-Bot. Subtyping is a congruence along the paths BC reaches with `mut`, so both steps are
instances of BC Reorg-Subtype (`BC.EnvSubtype`), whose simulation is already available.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BC in
/-- Subtyping lifts along a path reached with `mut`: writing a supertype of the accessed type
    gives a supertype of the root. -/
theorem bcAccess_mut_subtype_write {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {τ τ' : BC.Value} {ps : List BC.Proj} {Pi : BC.PathElems}
    (ha : BC.Access Γ τ ps .mut τ' Pi) :
    ∀ {τ_n out : BC.Value}, BC.Write τ Pi τ_n out →
      (∀ Α, BC.Subtype D Δ Γ Α τ' τ_n) → ∀ Α, BC.Subtype D Δ Γ Α τ out := by
  generalize hk : BC.Capa.mut = k at ha
  induction ha with
  | base hps hτ hps' =>
      intro τ_n out hw hsub Α
      subst hps' hτ
      cases hw with
      | base _ hout => subst hout; exact hsub Α
      | derefBox _ hp => cases hp
      | derefMutBorrow _ hp => cases hp
      | mutLoan _ hp => cases hp
      | derefShrBorrow _ hp => cases hp
      | shrLoan _ hp => cases hp
      | resLoan _ hp => cases hp
      | fieldTuple _ _ hp => cases hp
      | fieldCons _ _ hp => cases hp
  | derefBox hv hps hps' ha ih =>
      intro τ_n out hw hsub Α
      subst hv hps'
      cases hw with
      | derefBox hv' hp hout hw' =>
          cases hv'
          cases hp
          subst hout
          exact .box rfl rfl (ih hk hw' hsub Α)
      | base hp => cases hp
      | derefMutBorrow hv' => cases hv'
      | mutLoan _ hp => cases hp
      | derefShrBorrow hv' => cases hv'
      | shrLoan _ hp => cases hp
      | resLoan _ hp => cases hp
      | fieldTuple _ _ hp => cases hp
      | fieldCons _ _ hp => cases hp
  | derefMutBorrow hv hps hps' hcap ha ih =>
      intro τ_n out hw hsub Α
      subst hv hps'
      cases hw with
      | derefMutBorrow hv' hp hout hw' =>
          injection hv' with hα hτp hτc
          subst hτp hτc
          cases hp
          subst hout
          rw [← hα]
          exact .mutBorrow (α := some _) (β := some _) rfl rfl (BC.LftLe.refl rfl) (.refl rfl) (ih hk hw' hsub _)
      | base hp => cases hp
      | derefBox hv' => cases hv'
      | mutLoan _ hp => cases hp
      | derefShrBorrow hv' => cases hv'
      | shrLoan _ hp => cases hp
      | resLoan _ hp => cases hp
      | fieldTuple _ _ hp => cases hp
      | fieldCons _ _ hp => cases hp
  | derefSharedBorrow hv hps hps' hcap =>
      subst hk
      rcases hcap with hcap | ⟨β, hcap, _⟩
      · cases hcap
      · cases hcap
  | enterMutableLoan hv hdead hps hps' ha ih =>
      intro τ_n out hw hsub Α
      subst hv hps'
      cases hw with
      | mutLoan hv' hp hout hw' =>
          injection hv' with hα hτ
          subst hτ
          cases hp
          subst hout
          rw [← hα]
          exact .mutLoan rfl rfl (BC.LftLe.refl rfl) (ih hk hw' hsub Α)
      | base hp => cases hp
      | derefBox _ hp => cases hp
      | derefMutBorrow _ hp => cases hp
      | derefShrBorrow _ hp => cases hp
      | shrLoan hv' => cases hv'
      | resLoan hv' => cases hv'
      | fieldTuple _ _ hp => cases hp
      | fieldCons _ _ hp => cases hp
  | enterSharedLoan hv hne =>
      subst hk
      exact (hne rfl).elim
  | enterReservedLoan hv hlive hcap hps hps' ha ih =>
      intro τ_n out hw hsub Α
      subst hv hps'
      cases hw with
      | resLoan hv' hp hout hw' =>
          injection hv' with hα hτp hτc hβ hτf
          subst hτp hτc hτf
          cases hp
          subst hout
          rw [← hα, ← hβ]
          exact .resLoan rfl rfl (BC.LftLe.refl rfl) (BC.LftLe.refl rfl) (.refl rfl)
            (ih hk hw' hsub _) (.refl rfl)
      | base hp => cases hp
      | derefBox _ hp => cases hp
      | derefMutBorrow _ hp => cases hp
      | derefShrBorrow _ hp => cases hp
      | mutLoan hv' => cases hv'
      | shrLoan hv' => cases hv'
      | fieldTuple _ _ hp => cases hp
      | fieldCons _ _ hp => cases hp
  | @fieldTuple v τ₀ τ'₀ τs i ps P ps' Pi k hv hget hps hps' ha ih =>
      intro τ_n out hw hsub Α
      subst hv hps'
      cases hw with
      | fieldTuple hv' hget' hp hout hw' =>
          cases hv'
          cases hp
          subst hout
          rw [hget] at hget'
          cases hget'
          refine .tuple rfl rfl (by simp) (fun j hj => ?_)
          by_cases hji : j = i
          · subst hji
            simp only [List.getElem_set_self]
            rw [(List.getElem?_eq_some_iff.mp hget).2]
            exact ih hk hw' hsub Α
          · rw [List.getElem_set_ne (Ne.symm hji)]
            exact .refl rfl
      | base hp => cases hp
      | derefBox _ hp => cases hp
      | derefMutBorrow _ hp => cases hp
      | mutLoan _ hp => cases hp
      | derefShrBorrow _ hp => cases hp
      | shrLoan _ hp => cases hp
      | resLoan _ hp => cases hp
      | fieldCons hv' => cases hv'
  | @fieldCons v τ'₀ υ_f T n τs υs i ps P ps' Pi k hv hget hps hps' ha ih =>
      intro τ_n out hw hsub Α
      subst hv hps'
      cases hw with
      | fieldCons hv' hget' hp hout hw' =>
          cases hv'
          cases hp
          subst hout
          rw [hget] at hget'
          cases hget'
          refine .cons rfl rfl rfl (fun j hj => BC.Compat.refl rfl) (by simp) (fun j hj => ?_)
          by_cases hji : j = i
          · subst hji
            simp only [List.getElem_set_self]
            rw [(List.getElem?_eq_some_iff.mp hget).2]
            exact ih hk hw' hsub Α
          · rw [List.getElem_set_ne (Ne.symm hji)]
            exact .refl rfl
      | base hp => cases hp
      | derefBox _ hp => cases hp
      | derefMutBorrow _ hp => cases hp
      | mutLoan _ hp => cases hp
      | derefShrBorrow _ hp => cases hp
      | shrLoan _ hp => cases hp
      | resLoan _ hp => cases hp
      | fieldTuple hv' => cases hv'

open BC in
/-- Subtyping lifts along a path reached with `mut`: writing two related types at the same
    path gives related roots (the context of the access plays no role). -/
theorem bcAccess_mut_write_congr {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Γa : BC.LftCtx}
    {τ τ' : BC.Value} {ps : List BC.Proj} {Pi : BC.PathElems}
    (ha : BC.Access Γa τ ps .mut τ' Pi) :
    ∀ {a b o o' : BC.Value}, BC.Write τ Pi a o → BC.Write τ Pi b o' →
      (∀ Α, BC.Subtype D Δ Γ Α a b) → ∀ Α, BC.Subtype D Δ Γ Α o o' := by
  generalize hk : BC.Capa.mut = k at ha
  induction ha with
  | base hps hτ hps' =>
      intro a b o o' hw₁ hw₂ hsub Α
      subst hps' hτ
      cases hw₁ with
      | base _ hout =>
          subst hout
          cases hw₂ with
          | base _ hout' => subst hout'; exact hsub Α
          | derefBox _ hp => cases hp
          | derefMutBorrow _ hp => cases hp
          | mutLoan _ hp => cases hp
          | derefShrBorrow _ hp => cases hp
          | shrLoan _ hp => cases hp
          | resLoan _ hp => cases hp
          | fieldTuple _ _ hp => cases hp
          | fieldCons _ _ hp => cases hp
      | derefBox _ hp => cases hp
      | derefMutBorrow _ hp => cases hp
      | mutLoan _ hp => cases hp
      | derefShrBorrow _ hp => cases hp
      | shrLoan _ hp => cases hp
      | resLoan _ hp => cases hp
      | fieldTuple _ _ hp => cases hp
      | fieldCons _ _ hp => cases hp
  | derefBox hv hps hps' ha ih =>
      intro a b o o' hw₁ hw₂ hsub Α
      subst hv hps'
      cases hw₁ with
      | derefBox hv₁ hp₁ hout₁ hw₁' =>
          cases hv₁
          cases hp₁
          subst hout₁
          cases hw₂ with
          | derefBox hv₂ hp₂ hout₂ hw₂' =>
              cases hv₂
              cases hp₂
              subst hout₂
              exact .box rfl rfl (ih hk hw₁' hw₂' hsub Α)
          | base hp => cases hp
          | derefMutBorrow hv' => cases hv'
          | mutLoan _ hp => cases hp
          | derefShrBorrow hv' => cases hv'
          | shrLoan _ hp => cases hp
          | resLoan _ hp => cases hp
          | fieldTuple _ _ hp => cases hp
          | fieldCons _ _ hp => cases hp
      | base hp => cases hp
      | derefMutBorrow hv' => cases hv'
      | mutLoan _ hp => cases hp
      | derefShrBorrow hv' => cases hv'
      | shrLoan _ hp => cases hp
      | resLoan _ hp => cases hp
      | fieldTuple _ _ hp => cases hp
      | fieldCons _ _ hp => cases hp
  | derefMutBorrow hv hps hps' hcap ha ih =>
      intro a b o o' hw₁ hw₂ hsub Α
      subst hv hps'
      cases hw₁ with
      | derefMutBorrow hv₁ hp₁ hout₁ hw₁' =>
          injection hv₁ with hα₁ hτp₁ hτc₁
          subst hτp₁ hτc₁
          cases hp₁
          subst hout₁
          cases hw₂ with
          | derefMutBorrow hv₂ hp₂ hout₂ hw₂' =>
              injection hv₂ with hα₂ hτp₂ hτc₂
              subst hτp₂ hτc₂
              cases hp₂
              subst hout₂
              rw [← hα₁, ← hα₂]
              exact .mutBorrow (α := some _) (β := some _) rfl rfl (BC.LftLe.refl rfl) (.refl rfl)
                (ih hk hw₁' hw₂' hsub _)
          | base hp => cases hp
          | derefBox hv' => cases hv'
          | mutLoan _ hp => cases hp
          | derefShrBorrow hv' => cases hv'
          | shrLoan _ hp => cases hp
          | resLoan _ hp => cases hp
          | fieldTuple _ _ hp => cases hp
          | fieldCons _ _ hp => cases hp
      | base hp => cases hp
      | derefBox hv' => cases hv'
      | mutLoan _ hp => cases hp
      | derefShrBorrow hv' => cases hv'
      | shrLoan _ hp => cases hp
      | resLoan _ hp => cases hp
      | fieldTuple _ _ hp => cases hp
      | fieldCons _ _ hp => cases hp
  | derefSharedBorrow hv hps hps' hcap =>
      subst hk
      rcases hcap with hcap | ⟨β, hcap, _⟩
      · cases hcap
      · cases hcap
  | enterMutableLoan hv hdead hps hps' ha ih =>
      intro a b o o' hw₁ hw₂ hsub Α
      subst hv hps'
      cases hw₁ with
      | mutLoan hv₁ hp₁ hout₁ hw₁' =>
          injection hv₁ with hα₁ hτ₁
          subst hτ₁
          cases hp₁
          subst hout₁
          cases hw₂ with
          | mutLoan hv₂ hp₂ hout₂ hw₂' =>
              injection hv₂ with hα₂ hτ₂
              subst hτ₂
              cases hp₂
              subst hout₂
              rw [← hα₁, ← hα₂]
              exact .mutLoan rfl rfl (BC.LftLe.refl rfl) (ih hk hw₁' hw₂' hsub Α)
          | base hp => cases hp
          | derefBox _ hp => cases hp
          | derefMutBorrow _ hp => cases hp
          | derefShrBorrow _ hp => cases hp
          | shrLoan hv' => cases hv'
          | resLoan hv' => cases hv'
          | fieldTuple _ _ hp => cases hp
          | fieldCons _ _ hp => cases hp
      | base hp => cases hp
      | derefBox _ hp => cases hp
      | derefMutBorrow _ hp => cases hp
      | derefShrBorrow _ hp => cases hp
      | shrLoan hv' => cases hv'
      | resLoan hv' => cases hv'
      | fieldTuple _ _ hp => cases hp
      | fieldCons _ _ hp => cases hp
  | enterSharedLoan hv hne =>
      subst hk
      exact (hne rfl).elim
  | enterReservedLoan hv hlive hcap hps hps' ha ih =>
      intro a b o o' hw₁ hw₂ hsub Α
      subst hv hps'
      cases hw₁ with
      | resLoan hv₁ hp₁ hout₁ hw₁' =>
          injection hv₁ with hα₁ hτp₁ hτc₁ hβ₁ hτf₁
          subst hτp₁ hτc₁ hτf₁
          cases hp₁
          subst hout₁
          cases hw₂ with
          | resLoan hv₂ hp₂ hout₂ hw₂' =>
              injection hv₂ with hα₂ hτp₂ hτc₂ hβ₂ hτf₂
              subst hτp₂ hτc₂ hτf₂
              cases hp₂
              subst hout₂
              rw [← hα₁, ← hβ₁, ← hα₂, ← hβ₂]
              exact .resLoan rfl rfl (BC.LftLe.refl rfl) (BC.LftLe.refl rfl) (.refl rfl)
                (ih hk hw₁' hw₂' hsub _) (.refl rfl)
          | base hp => cases hp
          | derefBox _ hp => cases hp
          | derefMutBorrow _ hp => cases hp
          | derefShrBorrow _ hp => cases hp
          | mutLoan hv' => cases hv'
          | shrLoan hv' => cases hv'
          | fieldTuple _ _ hp => cases hp
          | fieldCons _ _ hp => cases hp
      | base hp => cases hp
      | derefBox _ hp => cases hp
      | derefMutBorrow _ hp => cases hp
      | derefShrBorrow _ hp => cases hp
      | mutLoan hv' => cases hv'
      | shrLoan hv' => cases hv'
      | fieldTuple _ _ hp => cases hp
      | fieldCons _ _ hp => cases hp
  | @fieldTuple v τ₀ τ'₀ τs i ps P ps' Pi k hv hget hps hps' ha ih =>
      intro a b o o' hw₁ hw₂ hsub Α
      subst hv hps'
      cases hw₁ with
      | fieldTuple hv₁ hget₁ hp₁ hout₁ hw₁' =>
          cases hv₁
          cases hp₁
          subst hout₁
          rw [hget] at hget₁
          cases hget₁
          cases hw₂ with
          | fieldTuple hv₂ hget₂ hp₂ hout₂ hw₂' =>
              cases hv₂
              cases hp₂
              subst hout₂
              rw [hget] at hget₂
              cases hget₂
              refine .tuple rfl rfl (by simp) (fun j hj => ?_)
              by_cases hji : j = i
              · subst hji
                simp only [List.getElem_set_self]
                exact ih hk hw₁' hw₂' hsub Α
              · rw [List.getElem_set_ne (Ne.symm hji), List.getElem_set_ne (Ne.symm hji)]
                exact .refl rfl
          | base hp => cases hp
          | derefBox _ hp => cases hp
          | derefMutBorrow _ hp => cases hp
          | mutLoan _ hp => cases hp
          | derefShrBorrow _ hp => cases hp
          | shrLoan _ hp => cases hp
          | resLoan _ hp => cases hp
          | fieldCons hv' => cases hv'
      | base hp => cases hp
      | derefBox _ hp => cases hp
      | derefMutBorrow _ hp => cases hp
      | mutLoan _ hp => cases hp
      | derefShrBorrow _ hp => cases hp
      | shrLoan _ hp => cases hp
      | resLoan _ hp => cases hp
      | fieldCons hv' => cases hv'
  | @fieldCons v τ'₀ υ_f T n τs υs i ps P ps' Pi k hv hget hps hps' ha ih =>
      intro a b o o' hw₁ hw₂ hsub Α
      subst hv hps'
      cases hw₁ with
      | fieldCons hv₁ hget₁ hp₁ hout₁ hw₁' =>
          cases hv₁
          cases hp₁
          subst hout₁
          rw [hget] at hget₁
          cases hget₁
          cases hw₂ with
          | fieldCons hv₂ hget₂ hp₂ hout₂ hw₂' =>
              cases hv₂
              cases hp₂
              subst hout₂
              rw [hget] at hget₂
              cases hget₂
              refine .cons rfl rfl rfl (fun j hj => BC.Compat.refl rfl) (by simp) (fun j hj => ?_)
              by_cases hji : j = i
              · subst hji
                simp only [List.getElem_set_self]
                exact ih hk hw₁' hw₂' hsub Α
              · rw [List.getElem_set_ne (Ne.symm hji), List.getElem_set_ne (Ne.symm hji)]
                exact .refl rfl
          | base hp => cases hp
          | derefBox _ hp => cases hp
          | derefMutBorrow _ hp => cases hp
          | mutLoan _ hp => cases hp
          | derefShrBorrow _ hp => cases hp
          | shrLoan _ hp => cases hp
          | resLoan _ hp => cases hp
          | fieldTuple hv' => cases hv'
      | base hp => cases hp
      | derefBox _ hp => cases hp
      | derefMutBorrow _ hp => cases hp
      | mutLoan _ hp => cases hp
      | derefShrBorrow _ hp => cases hp
      | shrLoan _ hp => cases hp
      | resLoan _ hp => cases hp
      | fieldTuple hv' => cases hv'

private theorem forall₂_set {α : Type} {R : α → α → Prop} :
    ∀ {l : List α} {i : Nat} {x y : α}, (∀ a ∈ l, R a a) → l[i]? = some x → R x y →
      List.Forall₂ R l (l.set i y)
  | [], _, _, _, _, hget, _ => by simp at hget
  | a :: l, 0, x, y, hrefl, hget, hxy => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      exact .cons hxy (List.forall₂_same.mpr fun b hb => hrefl b (List.mem_cons_of_mem _ hb))
  | a :: l, i + 1, x, y, hrefl, hget, hxy => by
      simp only [List.getElem?_cons_succ] at hget
      exact .cons (hrefl a (List.mem_cons_self ..))
        (forall₂_set (fun b hb => hrefl b (List.mem_cons_of_mem _ hb)) hget hxy)

private theorem forall₂_set_set {α : Type} {R : α → α → Prop} :
    ∀ {l : List α} {i : Nat} {y z : α}, (∀ a ∈ l, R a a) → R y z →
      List.Forall₂ R (l.set i y) (l.set i z)
  | [], _, _, _, _, _ => by simp
  | a :: l, 0, y, z, hrefl, hyz => by
      simp only [List.set_cons_zero]
      exact .cons hyz (List.forall₂_same.mpr fun b hb => hrefl b (List.mem_cons_of_mem _ hb))
  | a :: l, i + 1, y, z, hrefl, hyz => by
      simp only [List.set_cons_succ]
      exact .cons (hrefl a (List.mem_cons_self ..))
        (forall₂_set_set (fun b hb => hrefl b (List.mem_cons_of_mem _ hb)) hyz)

/-- BC Reorg-Subtype from a write of a supertype at a place reached with `mut`. -/
theorem bcEnvSubtype_of_access_write {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : BC.Env} {p : BC.Place} {τ' τ_n : BC.Value} {π : BC.Path}
    (ha : BC.EnvAccess Γ Ω p .mut τ' π) (hw : BC.EnvWrite Ω π τ_n Ω')
    (hsub : ∀ Α, BC.Subtype D Δ Γ Α τ' τ_n) : BC.EnvSubtype D Δ Γ Ω Ω' := by
  cases ha with
  | base hf hl hacc hπ =>
      subst hπ
      cases hw with
      | base hl' hwr hΩ =>
          rw [hl] at hl'
          cases hl'
          subst hΩ
          have hroot := bcAccess_mut_subtype_write hacc hwr hsub ∅
          obtain ⟨⟨x, τ₀⟩, hget, he⟩ := Option.map_eq_some_iff.mp hl
          simp only at he
          subst he
          unfold BC.EnvSubtype BC.Env.update
          simp only [hget]
          exact forall₂_set (fun q _ => ⟨rfl, .refl rfl⟩) hget ⟨rfl, hroot⟩

/-- BC Reorg-Subtype between two writes of related types at a place reached with `mut`. -/
theorem bcEnvSubtype_of_access_write_congr {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ Γa : BC.LftCtx} {Ω Ω₁ Ω₂ : BC.Env} {p : BC.Place} {τ' a b : BC.Value} {π : BC.Path}
    (ha : BC.EnvAccess Γa Ω p .mut τ' π) (hw₁ : BC.EnvWrite Ω π a Ω₁)
    (hw₂ : BC.EnvWrite Ω π b Ω₂) (hsub : ∀ Α, BC.Subtype D Δ Γ Α a b) :
    BC.EnvSubtype D Δ Γ Ω₁ Ω₂ := by
  cases ha with
  | base hf hl hacc hπ =>
      subst hπ
      cases hw₁ with
      | base hl₁ hwr₁ hΩ₁ =>
          cases hw₂ with
          | base hl₂ hwr₂ hΩ₂ =>
              rw [hl] at hl₁ hl₂
              cases hl₁
              cases hl₂
              subst hΩ₁ hΩ₂
              have hroot := bcAccess_mut_write_congr hacc hwr₁ hwr₂ hsub ∅
              obtain ⟨⟨x, τ₀⟩, hget, he⟩ := Option.map_eq_some_iff.mp hl
              simp only at he
              subst he
              unfold BC.EnvSubtype BC.Env.update
              simp only [hget]
              exact forall₂_set_set (fun q _ => ⟨rfl, .refl rfl⟩) ⟨rfl, hroot⟩

/-- A fold that hides no lifetime is Subtype-Cons-Adt. -/
theorem bcFold_nil_subtype {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {τ τ' : BC.Value} (hf : BC.Fold D Δ Γ [] τ τ') : ∀ Α, BC.Subtype D Δ Γ Α τ τ' := by
  intro Α
  cases hf with
  | cons hv hv' hT hn hlenα hlenτ hcompat hlenγ _ hτf hlenυ hfields =>
      subst hv hv'
      have hex : _ = [] := List.eq_nil_of_length_eq_zero hlenγ.symm
      refine BC.SubtypeM.mono_alpha (Α := ∅) ?_ (Finset.empty_subset Α)
      exact .consAdt rfl rfl hT hlenα hlenτ hcompat hn hex (by simpa using hτf) hlenυ hfields

theorem killSet_emptyset_eq (Γ : BC.LftCtx) : Γ.killSet ∅ = Γ := by
  apply BC.LftCtx.ext
  · simp [BC.LftCtx.killSet]
  · simp [BC.LftCtx.killSet]
  · simp [BC.LftCtx.killSet]

/-- Subtyping lifts along a borrow-free path (`fold_path`). -/
theorem bcFoldPath_subtype_write {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {τ : BC.Value} {P : BC.PathElems} (hp : BC.FoldPath τ P) :
    ∀ {υ υ' out : BC.Value}, BC.Read τ P υ → BC.Write τ P υ' out →
      (∀ Α, BC.Subtype D Δ Γ Α υ υ') → ∀ Α, BC.Subtype D Δ Γ Α τ out := by
  induction hp with
  | empty hP =>
      intro υ υ' out hr hw hsub Α
      subst hP
      cases hr with
      | base _ hυ =>
          subst hυ
          cases hw with
          | base _ hout => subst hout; exact hsub Α
          | derefBox _ hp => cases hp
          | derefMutBorrow _ hp => cases hp
          | mutLoan _ hp => cases hp
          | derefShrBorrow _ hp => cases hp
          | shrLoan _ hp => cases hp
          | resLoan _ hp => cases hp
          | fieldTuple _ _ hp => cases hp
          | fieldCons _ _ hp => cases hp
      | derefBox _ hp => cases hp
      | derefMutBorrow _ hp => cases hp
      | mutLoan _ hp => cases hp
      | derefShrBorrow _ hp => cases hp
      | shrLoan _ hp => cases hp
      | resLoan _ hp => cases hp
      | fieldTuple _ _ hp => cases hp
      | fieldCons _ _ hp => cases hp
  | @box v τ₀ projs Pi hv hP hp ih =>
      intro υ υ' out hr hw hsub Α
      subst hv hP
      have hr' : BC.Read τ₀ Pi υ := by
        cases hr with
        | derefBox hv' hp' hr' =>
            cases hv'
            cases hp'
            exact hr'
        | base hp' => cases hp'
        | derefMutBorrow hv' => cases hv'
        | mutLoan _ hp' => cases hp'
        | derefShrBorrow hv' => cases hv'
        | shrLoan _ hp' => cases hp'
        | resLoan _ hp' => cases hp'
        | fieldTuple _ _ hp' => cases hp'
        | fieldCons _ _ hp' => cases hp'
      cases hw with
      | derefBox hv' hp' hout hw' =>
          cases hv'
          cases hp'
          subst hout
          exact .box rfl rfl (ih hr' hw' hsub Α)
      | base hp' => cases hp'
      | derefMutBorrow hv' => cases hv'
      | mutLoan _ hp' => cases hp'
      | derefShrBorrow hv' => cases hv'
      | shrLoan _ hp' => cases hp'
      | resLoan _ hp' => cases hp'
      | fieldTuple _ _ hp' => cases hp'
      | fieldCons _ _ hp' => cases hp'
  | @fieldTuple v τ_i τs i projs Pi hv hget hP hp ih =>
      intro υ υ' out hr hw hsub Α
      subst hv hP
      have hr' : BC.Read τ_i Pi υ := by
        cases hr with
        | fieldTuple hv' hget' hp' hr' =>
            cases hv'
            cases hp'
            rw [hget] at hget'
            cases hget'
            exact hr'
        | base hp' => cases hp'
        | derefBox _ hp' => cases hp'
        | derefMutBorrow _ hp' => cases hp'
        | mutLoan _ hp' => cases hp'
        | derefShrBorrow _ hp' => cases hp'
        | shrLoan _ hp' => cases hp'
        | resLoan _ hp' => cases hp'
        | fieldCons hv' => cases hv'
      cases hw with
      | fieldTuple hv' hget' hp' hout hw' =>
          cases hv'
          cases hp'
          subst hout
          rw [hget] at hget'
          cases hget'
          refine .tuple rfl rfl (by simp) (fun j hj => ?_)
          by_cases hji : j = i
          · subst hji
            simp only [List.getElem_set_self]
            rw [(List.getElem?_eq_some_iff.mp hget).2]
            exact ih hr' hw' hsub Α
          · rw [List.getElem_set_ne (Ne.symm hji)]
            exact .refl rfl
      | base hp' => cases hp'
      | derefBox _ hp' => cases hp'
      | derefMutBorrow _ hp' => cases hp'
      | mutLoan _ hp' => cases hp'
      | derefShrBorrow _ hp' => cases hp'
      | shrLoan _ hp' => cases hp'
      | resLoan _ hp' => cases hp'
      | fieldCons hv' => cases hv'
  | @fieldCons v υ_f T n τs υs f projs Pi hv hget hP hp ih =>
      intro υ υ' out hr hw hsub Α
      subst hv hP
      have hr' : BC.Read υ_f Pi υ := by
        cases hr with
        | fieldCons hv' hget' hp' hr' =>
            cases hv'
            cases hp'
            rw [hget] at hget'
            cases hget'
            exact hr'
        | base hp' => cases hp'
        | derefBox _ hp' => cases hp'
        | derefMutBorrow _ hp' => cases hp'
        | mutLoan _ hp' => cases hp'
        | derefShrBorrow _ hp' => cases hp'
        | shrLoan _ hp' => cases hp'
        | resLoan _ hp' => cases hp'
        | fieldTuple hv' => cases hv'
      cases hw with
      | fieldCons hv' hget' hp' hout hw' =>
          cases hv'
          cases hp'
          subst hout
          rw [hget] at hget'
          cases hget'
          refine .cons rfl rfl rfl (fun j hj => BC.Compat.refl rfl) (by simp) (fun j hj => ?_)
          by_cases hji : j = f
          · subst hji
            simp only [List.getElem_set_self]
            rw [(List.getElem?_eq_some_iff.mp hget).2]
            exact ih hr' hw' hsub Α
          · rw [List.getElem_set_ne (Ne.symm hji)]
            exact .refl rfl
      | base hp' => cases hp'
      | derefBox _ hp' => cases hp'
      | derefMutBorrow _ hp' => cases hp'
      | mutLoan _ hp' => cases hp'
      | derefShrBorrow _ hp' => cases hp'
      | shrLoan _ hp' => cases hp'
      | resLoan _ hp' => cases hp'
      | fieldTuple hv' => cases hv'

/-- A Reorg-Forget-MutableBorrow that hides no lifetime (`H = ∅`) is a BC Reorg-Subtype step:
    its folds hide nothing, so they are Subtype-Cons-Adt along borrow-free paths, and the forget
    is Subtype-Bot at a place reached with `mut`. The hypotheses are the premises of the rule. -/
theorem bcForget_nil_envSubtype {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : BC.Env} {p : BC.Place} {π : BC.Path} {β : BC.Lifetime} {τ_p τ_c : BC.Value} {n : Nat}
    {Pis : List BC.PathElems} {γss : List (List BC.Lifetime)} {τs υs υs' : List BC.Value}
    (hacc : BC.EnvAccess Γ Ω p .mut (.mutBorrow (some β) τ_p τ_c) π)
    (hlenPi : Pis.length = γss.length)
    (hlenγ : γss.length = n)
    (hlenτ : τs.length = n + 1)
    (hlenυ : υs.length = n)
    (hlenυ' : υs'.length = n)
    (h0 : τs[0] = τ_c)
    (hH : (∅ : Finset BC.Lifetime) = γss.flatten.toFinset)
    (hsteps : ∀ k (hk : k < n),
        BC.FoldPath τs[k] Pis[k] ∧
        BC.Read τs[k] Pis[k] υs[k] ∧
        BC.Fold D Δ (Γ.kill (some β)) γss[k] υs[k] υs'[k] ∧
        BC.Write τs[k] Pis[k] υs'[k] τs[k + 1])
    (hkill : BC.Subtype D Δ (Γ.kill (some β)) ∅ τs[n] τ_p)
    (hforg : BC.Forgettable D Δ (Γ.extendConstraints ((∅ : Finset BC.Lifetime).image
        (fun γ => (⟨β, γ⟩ : BC.LftConstraint)))) ∅ true τ_c)
    (hwrite : BC.EnvWrite Ω π (.bot (.mutBorrow (some β) τ_p τ_c)) Ω') :
    BC.EnvSubtype D Δ Γ Ω Ω' := by
  have hnil : ∀ k (hk : k < n), γss[k] = [] := by
    intro k hk
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    have hxH : x ∈ γss.flatten.toFinset :=
      List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨_, List.getElem_mem _, hx⟩)
    rw [← hH] at hxH
    exact Finset.notMem_empty x hxH
  have hchain : ∀ k (hk : k ≤ n) Α,
      BC.Subtype D Δ (Γ.kill (some β)) Α τs[0] τs[k] := by
    intro k
    induction k with
    | zero => intro _ Α; exact .refl rfl
    | succ k ih =>
        intro hk Α
        obtain ⟨hpath, hread, hfold, hwr⟩ := hsteps k (by omega)
        have hfold' := hfold
        rw [hnil k (by omega)] at hfold'
        exact .transRule (ih (by omega) Α)
          (bcFoldPath_subtype_write hpath hread hwr (bcFold_nil_subtype hfold') Α)
  have hstep : BC.SubtypeM D Δ (Γ.kill (some β)) ∅ .regular τ_c τ_p := by
    have h := hchain n le_rfl ∅
    rw [h0] at h
    exact .transRule h hkill
  have hforgΓ : BC.Forgettable D Δ Γ ∅ true τ_c := by
    simpa [BC.LftCtx.extendConstraints, BC.LftCtx.extend_nil_nil] using hforg
  exact bcEnvSubtype_of_access_write hacc hwrite fun Α =>
    .bot rfl rfl (.mutBorrow (β := some β) rfl hstep hforgΓ.of_empty_alpha)
      (BC.Compat.refl rfl) (fun h => by cases h)

/-- An unfold of a structure without existential lifetimes is Subtype-Adt-Struct. -/
theorem bcUnfold_nil_subtype {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {T : String} {αs : List (Option BC.Lifetime)} {τs : List BC.Value} {T_d : BC.TypeDecl}
    (hT : D.HasTypeDecl T T_d) (hone : T_d.constructors.length = 1)
    (hex : T_d.ctorExists 0 = []) (hlenα : αs.length = T_d.lifetimes.length) :
    ∀ Α, BC.Subtype D Δ Γ Α (.adt T (αs.map BC.LftVar.ofOpt) τs)
      (.cons T 0 τs (T_d.fieldTypes 0 αs τs (([] : List BC.Lifetime).map some))) := fun _ =>
  .adtStruct rfl rfl hT hlenα hone hex rfl (fun _ _ => BC.Compat.refl rfl) rfl rfl
    (fun _ _ => .refl rfl)

/-- A write of a valid value into a valid value is valid. -/
theorem bcWrite_allValid {Γ : BC.LftCtx} {τ n out : BC.Value} {P : BC.PathElems}
    (hw : BC.Write τ P n out) (hτ : τ.AllValidLifetimes Γ) (hn : n.AllValidLifetimes Γ) :
    out.AllValidLifetimes Γ := by
  induction hw with
  | base _ hout => subst hout; exact hn
  | derefBox hv _ hout _ ih =>
      subst hv hout
      rw [BC.Value.AllValidLifetimes_box] at hτ ⊢
      exact ih hτ hn
  | derefMutBorrow hv _ hout _ ih =>
      subst hv hout
      rw [BC.Value.AllValidLifetimes_mutBorrow] at hτ ⊢
      exact ⟨hτ.1, hτ.2.1, ih hτ.2.2 hn⟩
  | mutLoan hv _ hout _ ih =>
      subst hv hout
      rw [BC.Value.AllValidLifetimes_mutLoan] at hτ ⊢
      exact ⟨hτ.1, ih hτ.2 hn⟩
  | derefShrBorrow hv _ hout _ ih =>
      subst hv hout
      rw [BC.Value.AllValidLifetimes_shrBorrow] at hτ ⊢
      exact ⟨hτ.1, ih hτ.2 hn⟩
  | shrLoan hv _ hout _ ih =>
      subst hv hout
      rw [BC.Value.AllValidLifetimes_shrLoan] at hτ ⊢
      exact ⟨hτ.1, ih hτ.2 hn⟩
  | resLoan hv _ hout _ ih =>
      subst hv hout
      rw [BC.Value.AllValidLifetimes_resLoan] at hτ ⊢
      exact ⟨hτ.1, hτ.2.1, hτ.2.2.1, ih hτ.2.2.2.1 hn, hτ.2.2.2.2⟩
  | fieldTuple hv hget _ hout _ ih =>
      subst hv hout
      rw [BC.Value.AllValidLifetimes_tuple] at hτ ⊢
      intro x hx
      rcases List.mem_or_eq_of_mem_set hx with hx | hx
      · exact hτ x hx
      · subst hx
        exact ih (hτ _ (List.mem_of_getElem? hget)) hn
  | fieldCons hv hget _ hout _ ih =>
      subst hv hout
      rw [BC.Value.AllValidLifetimes_cons] at hτ ⊢
      intro x hx
      rcases List.mem_or_eq_of_mem_set hx with hx | hx
      · exact hτ x hx
      · subst hx
        exact ih (hτ _ (List.mem_of_getElem? hget)) hn

/-- An environment write of a valid value keeps the environment valid. -/
theorem bcEnvWrite_allValid {Γ : BC.LftCtx} {Ω Ω' : BC.Env} {π : BC.Path} {n : BC.Value}
    (hw : BC.EnvWrite Ω π n Ω') (hΩ : BC.Env.AllValidLifetimes Γ Ω)
    (hn : n.AllValidLifetimes Γ) : BC.Env.AllValidLifetimes Γ Ω' := by
  cases hw with
  | base hl hwr hΩ' =>
      subst hΩ'
      obtain ⟨⟨x, τ₀⟩, hget, he⟩ := Option.map_eq_some_iff.mp hl
      simp only at he
      subst he
      unfold BC.Env.update
      simp only [hget]
      intro q hq
      rcases List.mem_or_eq_of_mem_set hq with hq | hq
      · exact hΩ q hq
      · subst hq
        exact bcWrite_allValid hwr (hΩ _ (List.mem_of_getElem? hget)) hn

/-- The value written by a BC write is valid when the result is. -/
theorem bcWrite_new_allValid {Γ : BC.LftCtx} {τ n out : BC.Value} {P : BC.PathElems}
    (hw : BC.Write τ P n out) (hout : out.AllValidLifetimes Γ) : n.AllValidLifetimes Γ := by
  induction hw with
  | base _ hout' => subst hout'; exact hout
  | derefBox _ _ hout' _ ih =>
      subst hout'
      rw [BC.Value.AllValidLifetimes_box] at hout
      exact ih hout
  | derefMutBorrow _ _ hout' _ ih =>
      subst hout'
      rw [BC.Value.AllValidLifetimes_mutBorrow] at hout
      exact ih hout.2.2
  | mutLoan _ _ hout' _ ih =>
      subst hout'
      rw [BC.Value.AllValidLifetimes_mutLoan] at hout
      exact ih hout.2
  | derefShrBorrow _ _ hout' _ ih =>
      subst hout'
      rw [BC.Value.AllValidLifetimes_shrBorrow] at hout
      exact ih hout.2
  | shrLoan _ _ hout' _ ih =>
      subst hout'
      rw [BC.Value.AllValidLifetimes_shrLoan] at hout
      exact ih hout.2
  | resLoan _ _ hout' _ ih =>
      subst hout'
      rw [BC.Value.AllValidLifetimes_resLoan] at hout
      exact ih hout.2.2.2.1
  | fieldTuple _ hget _ hout' _ ih =>
      subst hout'
      rw [BC.Value.AllValidLifetimes_tuple] at hout
      exact ih (hout _ (List.mem_set (List.getElem?_eq_some_iff.mp hget).1 _))
  | fieldCons _ hget _ hout' _ ih =>
      subst hout'
      rw [BC.Value.AllValidLifetimes_cons] at hout
      exact ih (hout _ (List.mem_set (List.getElem?_eq_some_iff.mp hget).1 _))

/-- The value written by a BC environment write is valid when the result is. -/
theorem bcEnvWrite_new_allValid {Γ : BC.LftCtx} {Ω Ω' : BC.Env} {π : BC.Path} {n : BC.Value}
    (hw : BC.EnvWrite Ω π n Ω') (hΩ' : BC.Env.AllValidLifetimes Γ Ω') :
    n.AllValidLifetimes Γ := by
  cases hw with
  | base hl hwr hΩe =>
      subst hΩe
      obtain ⟨⟨x, τ₀⟩, hget, he⟩ := Option.map_eq_some_iff.mp hl
      simp only at he
      subst he
      unfold BC.Env.update at hΩ'
      simp only [hget] at hΩ'
      exact bcWrite_new_allValid hwr (hΩ' _ (List.mem_set (List.getElem?_eq_some_iff.mp hget).1 _))

end BorrowCheck.LLBCA
