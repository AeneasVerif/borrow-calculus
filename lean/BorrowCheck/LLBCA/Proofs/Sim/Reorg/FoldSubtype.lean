module

public import BorrowCheck.BC.Proofs.SubtypingBase
public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.Proofs.HR.Ctx
public import BorrowCheck.BC.Proofs.AllValid
public import BorrowCheck.BC.Proofs.Legacy
public import BorrowCheck.BC.Proofs.FieldTypesExists
public import BorrowCheck.BC.Proofs.EnvLegacy
public import BorrowCheck.BC.Proofs.SubstDecl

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
    {τ τ' : BC.Ty} {ps : List BC.Proj} {Pi : BC.PathElems}
    (ha : BC.Ty.PlaceProj Γ τ ps .mut τ' Pi) :
    ∀ {τ_n out : BC.Ty}, BC.Ty.Write τ Pi τ_n out →
      (∀ Α, BC.Subtype D Δ Γ Α τ' τ_n) → ∀ Α, BC.Subtype D Δ Γ Α τ out := by
  generalize hk : BC.Capa.mut = k at ha
  induction ha with
  | base hps hτ hps' =>
      intro τ_n out hw hsub Α
      subst hps' hτ
      cases hw with
      | empty _ hout => subst hout; exact hsub Α
      | derefBox _ hp => cases hp
      | mutBorrow _ hp => cases hp
      | mutLoan _ hp => cases hp
      | shrBorrow _ hp => cases hp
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
      | empty hp => cases hp
      | mutBorrow hv' => cases hv'
      | mutLoan _ hp => cases hp
      | shrBorrow hv' => cases hv'
      | shrLoan _ hp => cases hp
      | resLoan _ hp => cases hp
      | fieldTuple _ _ hp => cases hp
      | fieldCons _ _ hp => cases hp
  | derefMutBorrow hv hps hps' hcap ha ih =>
      intro τ_n out hw hsub Α
      subst hv hps'
      cases hw with
      | mutBorrow hv' hp hout hw' =>
          injection hv' with hα hτp hτc
          subst hτp hτc
          cases hp
          subst hout
          rw [← hα]
          exact .mutBorrow (α := some _) (β := some _) rfl rfl (BC.LftLe.reflOld rfl) (.reflOld rfl) (ih hk hw' hsub _)
      | empty hp => cases hp
      | derefBox hv' => cases hv'
      | mutLoan _ hp => cases hp
      | shrBorrow hv' => cases hv'
      | shrLoan _ hp => cases hp
      | resLoan _ hp => cases hp
      | fieldTuple _ _ hp => cases hp
      | fieldCons _ _ hp => cases hp
  | derefShrBorrow hv hps hps' hcap =>
      subst hk
      rcases hcap with hcap | ⟨β, hcap, _⟩
      · cases hcap
      · cases hcap
  | enterMutLoan hv hdead hps hps' ha ih =>
      intro τ_n out hw hsub Α
      subst hv hps'
      cases hw with
      | mutLoan hv' hp hout hw' =>
          injection hv' with hα hτ
          subst hτ
          cases hp
          subst hout
          rw [← hα]
          exact .mutLoan rfl rfl (BC.LftLe.reflOld rfl) (ih hk hw' hsub Α)
      | empty hp => cases hp
      | derefBox _ hp => cases hp
      | mutBorrow _ hp => cases hp
      | shrBorrow _ hp => cases hp
      | shrLoan hv' => cases hv'
      | resLoan hv' => cases hv'
      | fieldTuple _ _ hp => cases hp
      | fieldCons _ _ hp => cases hp
  | enterShrLoan hv hne =>
      subst hk
      exact (hne rfl).elim
  | enterResLoan hv hlive hcap hps hps' ha ih =>
      intro τ_n out hw hsub Α
      subst hv hps'
      cases hw with
      | resLoan hv' hp hout hw' =>
          injection hv' with hα hτp hτc hβ hτf
          subst hτp hτc hτf
          cases hp
          subst hout
          rw [← hα, ← hβ]
          exact .resLoan rfl rfl (BC.LftLe.reflOld rfl) (BC.LftLe.reflOld rfl) (.reflOld rfl)
            (ih hk hw' hsub _) (.reflOld rfl)
      | empty hp => cases hp
      | derefBox _ hp => cases hp
      | mutBorrow _ hp => cases hp
      | shrBorrow _ hp => cases hp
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
            exact .reflOld rfl
      | empty hp => cases hp
      | derefBox _ hp => cases hp
      | mutBorrow _ hp => cases hp
      | mutLoan _ hp => cases hp
      | shrBorrow _ hp => cases hp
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
          refine .cons rfl rfl rfl (fun j hj => BC.Compat.reflOld rfl) (by simp) (fun j hj => ?_)
          by_cases hji : j = i
          · subst hji
            simp only [List.getElem_set_self]
            rw [(List.getElem?_eq_some_iff.mp hget).2]
            exact ih hk hw' hsub Α
          · rw [List.getElem_set_ne (Ne.symm hji)]
            exact .reflOld rfl
      | empty hp => cases hp
      | derefBox _ hp => cases hp
      | mutBorrow _ hp => cases hp
      | mutLoan _ hp => cases hp
      | shrBorrow _ hp => cases hp
      | shrLoan _ hp => cases hp
      | resLoan _ hp => cases hp
      | fieldTuple hv' => cases hv'

open BC in
/-- Subtyping lifts along a path reached with `mut`: writing two related types at the same
    path gives related roots (the context of the access plays no role). -/
theorem bcAccess_mut_write_congr {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ Γa : BC.LftCtx}
    {τ τ' : BC.Ty} {ps : List BC.Proj} {Pi : BC.PathElems}
    (ha : BC.Ty.PlaceProj Γa τ ps .mut τ' Pi) :
    ∀ {a b o o' : BC.Ty}, BC.Ty.Write τ Pi a o → BC.Ty.Write τ Pi b o' →
      (∀ Α, BC.Subtype D Δ Γ Α a b) → ∀ Α, BC.Subtype D Δ Γ Α o o' := by
  generalize hk : BC.Capa.mut = k at ha
  induction ha with
  | base hps hτ hps' =>
      intro a b o o' hw₁ hw₂ hsub Α
      subst hps' hτ
      cases hw₁ with
      | empty _ hout =>
          subst hout
          cases hw₂ with
          | empty _ hout' => subst hout'; exact hsub Α
          | derefBox _ hp => cases hp
          | mutBorrow _ hp => cases hp
          | mutLoan _ hp => cases hp
          | shrBorrow _ hp => cases hp
          | shrLoan _ hp => cases hp
          | resLoan _ hp => cases hp
          | fieldTuple _ _ hp => cases hp
          | fieldCons _ _ hp => cases hp
      | derefBox _ hp => cases hp
      | mutBorrow _ hp => cases hp
      | mutLoan _ hp => cases hp
      | shrBorrow _ hp => cases hp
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
          | empty hp => cases hp
          | mutBorrow hv' => cases hv'
          | mutLoan _ hp => cases hp
          | shrBorrow hv' => cases hv'
          | shrLoan _ hp => cases hp
          | resLoan _ hp => cases hp
          | fieldTuple _ _ hp => cases hp
          | fieldCons _ _ hp => cases hp
      | empty hp => cases hp
      | mutBorrow hv' => cases hv'
      | mutLoan _ hp => cases hp
      | shrBorrow hv' => cases hv'
      | shrLoan _ hp => cases hp
      | resLoan _ hp => cases hp
      | fieldTuple _ _ hp => cases hp
      | fieldCons _ _ hp => cases hp
  | derefMutBorrow hv hps hps' hcap ha ih =>
      intro a b o o' hw₁ hw₂ hsub Α
      subst hv hps'
      cases hw₁ with
      | mutBorrow hv₁ hp₁ hout₁ hw₁' =>
          injection hv₁ with hα₁ hτp₁ hτc₁
          subst hτp₁ hτc₁
          cases hp₁
          subst hout₁
          cases hw₂ with
          | mutBorrow hv₂ hp₂ hout₂ hw₂' =>
              injection hv₂ with hα₂ hτp₂ hτc₂
              subst hτp₂ hτc₂
              cases hp₂
              subst hout₂
              rw [← hα₁, ← hα₂]
              exact .mutBorrow (α := some _) (β := some _) rfl rfl (BC.LftLe.reflOld rfl) (.reflOld rfl)
                (ih hk hw₁' hw₂' hsub _)
          | empty hp => cases hp
          | derefBox hv' => cases hv'
          | mutLoan _ hp => cases hp
          | shrBorrow hv' => cases hv'
          | shrLoan _ hp => cases hp
          | resLoan _ hp => cases hp
          | fieldTuple _ _ hp => cases hp
          | fieldCons _ _ hp => cases hp
      | empty hp => cases hp
      | derefBox hv' => cases hv'
      | mutLoan _ hp => cases hp
      | shrBorrow hv' => cases hv'
      | shrLoan _ hp => cases hp
      | resLoan _ hp => cases hp
      | fieldTuple _ _ hp => cases hp
      | fieldCons _ _ hp => cases hp
  | derefShrBorrow hv hps hps' hcap =>
      subst hk
      rcases hcap with hcap | ⟨β, hcap, _⟩
      · cases hcap
      · cases hcap
  | enterMutLoan hv hdead hps hps' ha ih =>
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
              exact .mutLoan rfl rfl (BC.LftLe.reflOld rfl) (ih hk hw₁' hw₂' hsub Α)
          | empty hp => cases hp
          | derefBox _ hp => cases hp
          | mutBorrow _ hp => cases hp
          | shrBorrow _ hp => cases hp
          | shrLoan hv' => cases hv'
          | resLoan hv' => cases hv'
          | fieldTuple _ _ hp => cases hp
          | fieldCons _ _ hp => cases hp
      | empty hp => cases hp
      | derefBox _ hp => cases hp
      | mutBorrow _ hp => cases hp
      | shrBorrow _ hp => cases hp
      | shrLoan hv' => cases hv'
      | resLoan hv' => cases hv'
      | fieldTuple _ _ hp => cases hp
      | fieldCons _ _ hp => cases hp
  | enterShrLoan hv hne =>
      subst hk
      exact (hne rfl).elim
  | enterResLoan hv hlive hcap hps hps' ha ih =>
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
              exact .resLoan rfl rfl (BC.LftLe.reflOld rfl) (BC.LftLe.reflOld rfl) (.reflOld rfl)
                (ih hk hw₁' hw₂' hsub _) (.reflOld rfl)
          | empty hp => cases hp
          | derefBox _ hp => cases hp
          | mutBorrow _ hp => cases hp
          | shrBorrow _ hp => cases hp
          | mutLoan hv' => cases hv'
          | shrLoan hv' => cases hv'
          | fieldTuple _ _ hp => cases hp
          | fieldCons _ _ hp => cases hp
      | empty hp => cases hp
      | derefBox _ hp => cases hp
      | mutBorrow _ hp => cases hp
      | shrBorrow _ hp => cases hp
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
                exact .reflOld rfl
          | empty hp => cases hp
          | derefBox _ hp => cases hp
          | mutBorrow _ hp => cases hp
          | mutLoan _ hp => cases hp
          | shrBorrow _ hp => cases hp
          | shrLoan _ hp => cases hp
          | resLoan _ hp => cases hp
          | fieldCons hv' => cases hv'
      | empty hp => cases hp
      | derefBox _ hp => cases hp
      | mutBorrow _ hp => cases hp
      | mutLoan _ hp => cases hp
      | shrBorrow _ hp => cases hp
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
              refine .cons rfl rfl rfl (fun j hj => BC.Compat.reflOld rfl) (by simp) (fun j hj => ?_)
              by_cases hji : j = i
              · subst hji
                simp only [List.getElem_set_self]
                exact ih hk hw₁' hw₂' hsub Α
              · rw [List.getElem_set_ne (Ne.symm hji), List.getElem_set_ne (Ne.symm hji)]
                exact .reflOld rfl
          | empty hp => cases hp
          | derefBox _ hp => cases hp
          | mutBorrow _ hp => cases hp
          | mutLoan _ hp => cases hp
          | shrBorrow _ hp => cases hp
          | shrLoan _ hp => cases hp
          | resLoan _ hp => cases hp
          | fieldTuple hv' => cases hv'
      | empty hp => cases hp
      | derefBox _ hp => cases hp
      | mutBorrow _ hp => cases hp
      | mutLoan _ hp => cases hp
      | shrBorrow _ hp => cases hp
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
    {Ω Ω' : BC.Env} {p : BC.Place} {τ' τ_n : BC.Ty} {π : BC.Path}
    (ha : BC.Env.PlaceProj Γ Ω p .mut τ' π) (hw : BC.Env.Write Ω π τ_n Ω')
    (hsub : ∀ Α, BC.Subtype D Δ Γ Α τ' τ_n) : BC.Env.Subtype D Δ Γ Ω Ω' := by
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
          rw [BC.Env.Subtype.iff_forall₂]
          unfold BC.Env.update
          simp only [hget]
          exact forall₂_set (fun q _ => ⟨rfl, .reflOld rfl⟩) hget ⟨rfl, hroot⟩

/-- BC Reorg-Subtype between two writes of related types at a place reached with `mut`. -/
theorem bcEnvSubtype_of_access_write_congr {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ Γa : BC.LftCtx} {Ω Ω₁ Ω₂ : BC.Env} {p : BC.Place} {τ' a b : BC.Ty} {π : BC.Path}
    (ha : BC.Env.PlaceProj Γa Ω p .mut τ' π) (hw₁ : BC.Env.Write Ω π a Ω₁)
    (hw₂ : BC.Env.Write Ω π b Ω₂) (hsub : ∀ Α, BC.Subtype D Δ Γ Α a b) :
    BC.Env.Subtype D Δ Γ Ω₁ Ω₂ := by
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
              rw [BC.Env.Subtype.iff_forall₂]
              unfold BC.Env.update
              simp only [hget]
              exact forall₂_set_set (fun q _ => ⟨rfl, .reflOld rfl⟩) ⟨rfl, hroot⟩

theorem tysArityOk_iff {D : BC.DeclCtx} :
    ∀ {l : List BC.Ty}, BC.Tys.ArityOk D l ↔ ∀ τ ∈ l, τ.ArityOk D
  | [] => by simp [BC.Tys.ArityOk]
  | τ :: l => by simp [BC.Tys.ArityOk, tysArityOk_iff]

/-- Reading along a path keeps the arities. -/
theorem bcRead_arityOk {D : BC.DeclCtx} {τ υ : BC.Ty} {P : BC.PathElems}
    (h : BC.Ty.Read τ P υ) : τ.ArityOk D → υ.ArityOk D := by
  induction h with
  | empty _ he => intro hτ; subst he; exact hτ
  | derefBox he _ _ ih => intro hτ; subst he; exact ih hτ
  | mutBorrow he _ _ ih =>
      intro hτ
      subst he
      simp only [BC.Ty.ArityOk] at hτ
      exact ih hτ.2
  | mutLoan he _ _ ih => intro hτ; subst he; exact ih hτ
  | shrBorrow he _ _ ih => intro hτ; subst he; exact ih hτ
  | shrLoan he _ _ ih => intro hτ; subst he; exact ih hτ
  | resLoan he _ _ ih =>
      intro hτ
      subst he
      simp only [BC.Ty.ArityOk] at hτ
      exact ih hτ.2.1
  | fieldTuple he hl _ _ ih =>
      intro hτ
      subst he
      simp only [BC.Ty.ArityOk] at hτ
      exact ih (tysArityOk_iff.mp hτ _ (List.mem_of_getElem? hl))
  | fieldCons he hl _ _ ih =>
      intro hτ
      subst he
      simp only [BC.Ty.ArityOk] at hτ
      obtain ⟨_, _, _, _, hυ⟩ := hτ
      exact ih (tysArityOk_iff.mp hυ _ (List.mem_of_getElem? hl))

/-- Writing a value with correct arities along a path keeps the arities. -/
theorem bcWrite_arityOk {D : BC.DeclCtx} {τ n out : BC.Ty} {P : BC.PathElems}
    (h : BC.Ty.Write τ P n out) : τ.ArityOk D → n.ArityOk D → out.ArityOk D := by
  induction h with
  | empty _ ho => intro _ hn; subst ho; exact hn
  | derefBox he _ ho _ ih => intro hτ hn; subst he ho; exact ih hτ hn
  | mutBorrow he _ ho _ ih =>
      intro hτ hn
      subst he ho
      simp only [BC.Ty.ArityOk] at hτ ⊢
      exact ⟨hτ.1, ih hτ.2 hn⟩
  | mutLoan he _ ho _ ih => intro hτ hn; subst he ho; exact ih hτ hn
  | shrBorrow he _ ho _ ih => intro hτ hn; subst he ho; exact ih hτ hn
  | shrLoan he _ ho _ ih => intro hτ hn; subst he ho; exact ih hτ hn
  | resLoan he _ ho _ ih =>
      intro hτ hn
      subst he ho
      simp only [BC.Ty.ArityOk] at hτ ⊢
      exact ⟨hτ.1, ih hτ.2.1 hn, hτ.2.2⟩
  | fieldTuple he hl _ ho _ ih =>
      intro hτ hn
      subst he ho
      simp only [BC.Ty.ArityOk] at hτ ⊢
      refine tysArityOk_iff.mpr fun x hx => ?_
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact tysArityOk_iff.mp hτ x hx
      · exact ih (tysArityOk_iff.mp hτ _ (List.mem_of_getElem? hl)) hn
  | fieldCons he hl _ ho _ ih =>
      intro hτ hn
      subst he ho
      simp only [BC.Ty.ArityOk] at hτ ⊢
      obtain ⟨T_d, hd, hlen, hτs, hυ⟩ := hτ
      refine ⟨T_d, hd, hlen, hτs, tysArityOk_iff.mpr fun x hx => ?_⟩
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact tysArityOk_iff.mp hυ x hx
      · exact ih (tysArityOk_iff.mp hυ _ (List.mem_of_getElem? hl)) hn

/-- A fold keeps the arities (the type arguments are compatible). -/
theorem bcFold_arityOk {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {γs : List BC.Lifetime} {τ τ' : BC.Ty} (hf : BC.Fold D Δ Γ γs τ τ')
    (hτ : τ.ArityOk D) : τ'.ArityOk D := by
  cases hf with
  | cons hv hv' hT _ _ hlenτ hcompat _ _ _ _ _ =>
      subst hv hv'
      simp only [BC.Ty.ArityOk] at hτ ⊢
      obtain ⟨T_d', hd', hlen', hτs, -⟩ := hτ
      obtain rfl := hT.unique hd'
      refine ⟨_, hT, hlen'.trans hlenτ, tysArityOk_iff.mpr fun x hx => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      exact (BC.Compat.arityOk_iff hD (hcompat j (by omega))).mp
        (tysArityOk_iff.mp hτs _ (List.getElem_mem _))

/-- A fold that hides no lifetime is Subtype-Cons-Adt (the arity of the folded constructor
    application, needed by main's Subtype-Cons-Adt, is a hypothesis). -/
theorem bcFold_nil_subtype {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {τ τ' : BC.Ty} (hf : BC.Fold D Δ Γ [] τ τ') (hw : τ.ArityOk D) :
    ∀ Α, BC.Subtype D Δ Γ Α τ τ' := by
  intro Α
  cases hf with
  | cons hv hv' hT hn hlenα hlenτ hcompat hlenγ _ hτf hlenυ hfields =>
      subst hv hv'
      have hex : _ = [] := List.eq_nil_of_length_eq_zero hlenγ.symm
      simp only [BC.Ty.ArityOk] at hw
      obtain ⟨T_d', hd', hlen', -⟩ := hw
      obtain rfl := hT.unique hd'
      rw [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex] at hτf
      refine BC.SubtypeM.mono_alpha (Α := ∅) ?_ (Finset.empty_subset Α)
      exact .consAdtOld rfl rfl hT hlenα hlenτ hcompat hn hτf hlenυ hfields
        (hlenτ.symm.trans hlen'.symm) hex

theorem killSet_emptyset_eq (Γ : BC.LftCtx) : Γ.kill ∅ = Γ := by
  apply BC.LftCtx.ext
  · simp [BC.LftCtx.kill]
  · simp [BC.LftCtx.kill]
  · simp [BC.LftCtx.kill]

/-- Subtyping lifts along a borrow-free path (`no_borrow_loan_path`). -/
theorem bcNoBorrowLoanPath_subtype_write {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {τ : BC.Ty} {P : BC.PathElems} (hp : BC.NoBorrowLoanPath τ P) :
    ∀ {υ υ' out : BC.Ty}, BC.Ty.Read τ P υ → BC.Ty.Write τ P υ' out →
      (∀ Α, BC.Subtype D Δ Γ Α υ υ') → ∀ Α, BC.Subtype D Δ Γ Α τ out := by
  induction hp with
  | empty hP =>
      intro υ υ' out hr hw hsub Α
      subst hP
      cases hr with
      | empty _ hυ =>
          subst hυ
          cases hw with
          | empty _ hout => subst hout; exact hsub Α
          | derefBox _ hp => cases hp
          | mutBorrow _ hp => cases hp
          | mutLoan _ hp => cases hp
          | shrBorrow _ hp => cases hp
          | shrLoan _ hp => cases hp
          | resLoan _ hp => cases hp
          | fieldTuple _ _ hp => cases hp
          | fieldCons _ _ hp => cases hp
      | derefBox _ hp => cases hp
      | mutBorrow _ hp => cases hp
      | mutLoan _ hp => cases hp
      | shrBorrow _ hp => cases hp
      | shrLoan _ hp => cases hp
      | resLoan _ hp => cases hp
      | fieldTuple _ _ hp => cases hp
      | fieldCons _ _ hp => cases hp
  | @box v τ₀ projs Pi hv hP hp ih =>
      intro υ υ' out hr hw hsub Α
      subst hv hP
      have hr' : BC.Ty.Read τ₀ Pi υ := by
        cases hr with
        | derefBox hv' hp' hr' =>
            cases hv'
            cases hp'
            exact hr'
        | empty hp' => cases hp'
        | mutBorrow hv' => cases hv'
        | mutLoan _ hp' => cases hp'
        | shrBorrow hv' => cases hv'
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
      | empty hp' => cases hp'
      | mutBorrow hv' => cases hv'
      | mutLoan _ hp' => cases hp'
      | shrBorrow hv' => cases hv'
      | shrLoan _ hp' => cases hp'
      | resLoan _ hp' => cases hp'
      | fieldTuple _ _ hp' => cases hp'
      | fieldCons _ _ hp' => cases hp'
  | @fieldTuple v τ_i τs i projs Pi hv hget hP hp ih =>
      intro υ υ' out hr hw hsub Α
      subst hv hP
      have hr' : BC.Ty.Read τ_i Pi υ := by
        cases hr with
        | fieldTuple hv' hget' hp' hr' =>
            cases hv'
            cases hp'
            rw [hget] at hget'
            cases hget'
            exact hr'
        | empty hp' => cases hp'
        | derefBox _ hp' => cases hp'
        | mutBorrow _ hp' => cases hp'
        | mutLoan _ hp' => cases hp'
        | shrBorrow _ hp' => cases hp'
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
            exact .reflOld rfl
      | empty hp' => cases hp'
      | derefBox _ hp' => cases hp'
      | mutBorrow _ hp' => cases hp'
      | mutLoan _ hp' => cases hp'
      | shrBorrow _ hp' => cases hp'
      | shrLoan _ hp' => cases hp'
      | resLoan _ hp' => cases hp'
      | fieldCons hv' => cases hv'
  | @fieldCons v υ_f T n τs υs f projs Pi hv hget hP hp ih =>
      intro υ υ' out hr hw hsub Α
      subst hv hP
      have hr' : BC.Ty.Read υ_f Pi υ := by
        cases hr with
        | fieldCons hv' hget' hp' hr' =>
            cases hv'
            cases hp'
            rw [hget] at hget'
            cases hget'
            exact hr'
        | empty hp' => cases hp'
        | derefBox _ hp' => cases hp'
        | mutBorrow _ hp' => cases hp'
        | mutLoan _ hp' => cases hp'
        | shrBorrow _ hp' => cases hp'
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
          refine .cons rfl rfl rfl (fun j hj => BC.Compat.reflOld rfl) (by simp) (fun j hj => ?_)
          by_cases hji : j = f
          · subst hji
            simp only [List.getElem_set_self]
            rw [(List.getElem?_eq_some_iff.mp hget).2]
            exact ih hr' hw' hsub Α
          · rw [List.getElem_set_ne (Ne.symm hji)]
            exact .reflOld rfl
      | empty hp' => cases hp'
      | derefBox _ hp' => cases hp'
      | mutBorrow _ hp' => cases hp'
      | mutLoan _ hp' => cases hp'
      | shrBorrow _ hp' => cases hp'
      | shrLoan _ hp' => cases hp'
      | resLoan _ hp' => cases hp'
      | fieldTuple hv' => cases hv'

/-- A Reorg-Forget-MutableBorrow that hides no lifetime (`H = ∅`) is a BC Reorg-Subtype step:
    its folds hide nothing, so they are Subtype-Cons-Adt along borrow-free paths, and the forget
    is Subtype-Bot at a place reached with `mut`. The hypotheses are the premises of the rule. -/
theorem bcForget_nil_envSubtype {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : BC.Env} {p : BC.Place} {π : BC.Path} {β : BC.Lifetime} {τ_p τ_c : BC.Ty} {n : Nat}
    {Pis : List BC.PathElems} {γss : List (List BC.Lifetime)} {τs υs υs' : List BC.Ty}
    (hacc : BC.Env.PlaceProj Γ Ω p .mut (.mutBorrow (some β) τ_p τ_c) π)
    (hlenPi : Pis.length = γss.length)
    (hlenγ : γss.length = n)
    (hlenτ : τs.length = n + 1)
    (hlenυ : υs.length = n)
    (hlenυ' : υs'.length = n)
    (h0 : τs[0] = τ_c)
    (hH : (∅ : Finset BC.Lifetime) = γss.flatten.toFinset)
    (hsteps : ∀ k (hk : k < n),
        BC.NoBorrowLoanPath τs[k] Pis[k] ∧
        BC.Ty.Read τs[k] Pis[k] υs[k] ∧
        BC.Fold D Δ (Γ.killOpt (some β)) γss[k] υs[k] υs'[k] ∧
        BC.Ty.Write τs[k] Pis[k] υs'[k] τs[k + 1])
    (hkill : BC.Subtype D Δ (Γ.killOpt (some β)) ∅ τs[n] τ_p)
    (hforg : BC.Forgettable D Δ (Γ.extendConstraints ((∅ : Finset BC.Lifetime).image
        (fun γ => (⟨β, γ⟩ : BC.LftConstraint)))) ∅ true τ_c)
    (hwrite : BC.Env.Write Ω π (.bot (.mutBorrow (some β) τ_p τ_c)) Ω')
    (hD : D.WellFormed) (hτc : τ_c.ArityOk D) :
    BC.Env.Subtype D Δ Γ Ω Ω' := by
  have harity : ∀ k (hk : k ≤ n), (τs[k]'(by omega)).ArityOk D := by
    intro k
    induction k with
    | zero => intro _; simpa only [h0] using hτc
    | succ k ih =>
        intro hk
        obtain ⟨_, hread, hfold, hwr⟩ := hsteps k (by omega)
        exact bcWrite_arityOk hwr (ih (by omega))
          (bcFold_arityOk hD hfold (bcRead_arityOk hread (ih (by omega))))
  have hnil : ∀ k (hk : k < n), γss[k] = [] := by
    intro k hk
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    have hxH : x ∈ γss.flatten.toFinset :=
      List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨_, List.getElem_mem _, hx⟩)
    rw [← hH] at hxH
    exact Finset.notMem_empty x hxH
  have hchain : ∀ k (hk : k ≤ n) Α,
      BC.Subtype D Δ (Γ.killOpt (some β)) Α τs[0] τs[k] := by
    intro k
    induction k with
    | zero => intro _ Α; exact .reflOld rfl
    | succ k ih =>
        intro hk Α
        obtain ⟨hpath, hread, hfold, hwr⟩ := hsteps k (by omega)
        have hfold' := hfold
        rw [hnil k (by omega)] at hfold'
        exact .trans (ih (by omega) Α)
          (bcNoBorrowLoanPath_subtype_write hpath hread hwr
            (bcFold_nil_subtype hfold' (bcRead_arityOk hread (harity k (by omega)))) Α)
  have hstep : BC.SubtypeM D Δ (Γ.killOpt (some β)) ∅ .regular τ_c τ_p := by
    have h := hchain n le_rfl ∅
    rw [h0] at h
    exact .trans h hkill
  have hforgΓ : BC.Forgettable D Δ Γ ∅ true τ_c := by
    simpa [BC.LftCtx.extendConstraints, BC.LftCtx.extend_nil_nil] using hforg
  exact bcEnvSubtype_of_access_write hacc hwrite fun Α =>
    .botOld rfl rfl (.mutBorrow (β := some β) rfl hstep hforgΓ.of_empty_alpha)
      (BC.Compat.reflOld rfl) (fun h => by cases h)

/-- An unfold of a structure without existential lifetimes is Subtype-Adt-Struct. -/
theorem bcUnfold_nil_subtype {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {T : String} {αs : List (Option BC.Lifetime)} {τs : List BC.Ty} {T_d : BC.TypeDecl}
    (hT : D.HasTypeDecl T T_d) (hone : T_d.constructors.length = 1)
    (hex : T_d.ctorExists 0 = []) (hlenα : αs.length = T_d.lifetimes.length)
    (harity : τs.length = T_d.typeVars.length) :
    ∀ Α, BC.Subtype D Δ Γ Α (.adt T (αs.map BC.LftVar.ofOpt) τs)
      (.cons T 0 τs (T_d.fieldTypesExists 0 αs τs (([] : List BC.Lifetime).map some))) :=
  fun _ => by
    rw [BC.TypeDecl.fieldTypes_of_ctorExists_nil hex]
    exact .adtStructOld rfl rfl hT hlenα hone rfl (fun _ _ => BC.Compat.reflOld rfl) rfl rfl
      (fun _ _ => .reflOld rfl) harity hex

/-- A write of a valid value into a valid value is valid. -/
theorem bcWrite_allValid {Γ : BC.LftCtx} {τ n out : BC.Ty} {P : BC.PathElems}
    (hw : BC.Ty.Write τ P n out) (hτ : τ.ValidLifetimes Γ) (hn : n.ValidLifetimes Γ) :
    out.ValidLifetimes Γ := by
  induction hw with
  | empty _ hout => subst hout; exact hn
  | derefBox hv _ hout _ ih =>
      subst hv hout
      rw [BC.Ty.ValidLifetimes_box] at hτ ⊢
      exact ih hτ hn
  | mutBorrow hv _ hout _ ih =>
      subst hv hout
      rw [BC.Ty.ValidLifetimes_mutBorrow] at hτ ⊢
      exact ⟨hτ.1, hτ.2.1, ih hτ.2.2 hn⟩
  | mutLoan hv _ hout _ ih =>
      subst hv hout
      rw [BC.Ty.ValidLifetimes_mutLoan] at hτ ⊢
      exact ⟨hτ.1, ih hτ.2 hn⟩
  | shrBorrow hv _ hout _ ih =>
      subst hv hout
      rw [BC.Ty.ValidLifetimes_shrBorrow] at hτ ⊢
      exact ⟨hτ.1, ih hτ.2 hn⟩
  | shrLoan hv _ hout _ ih =>
      subst hv hout
      rw [BC.Ty.ValidLifetimes_shrLoan] at hτ ⊢
      exact ⟨hτ.1, ih hτ.2 hn⟩
  | resLoan hv _ hout _ ih =>
      subst hv hout
      rw [BC.Ty.ValidLifetimes_resLoan] at hτ ⊢
      exact ⟨hτ.1, hτ.2.1, hτ.2.2.1, ih hτ.2.2.2.1 hn, hτ.2.2.2.2⟩
  | fieldTuple hv hget _ hout _ ih =>
      subst hv hout
      rw [BC.Ty.ValidLifetimes_tuple] at hτ ⊢
      intro x hx
      rcases List.mem_or_eq_of_mem_set hx with hx | hx
      · exact hτ x hx
      · subst hx
        exact ih (hτ _ (List.mem_of_getElem? hget)) hn
  | fieldCons hv hget _ hout _ ih =>
      subst hv hout
      rw [BC.Ty.ValidLifetimes_cons] at hτ ⊢
      intro x hx
      rcases List.mem_or_eq_of_mem_set hx with hx | hx
      · exact hτ x hx
      · subst hx
        exact ih (hτ _ (List.mem_of_getElem? hget)) hn

/-- An environment write of a valid value keeps the environment valid. -/
theorem bcEnvWrite_allValid {Γ : BC.LftCtx} {Ω Ω' : BC.Env} {π : BC.Path} {n : BC.Ty}
    (hw : BC.Env.Write Ω π n Ω') (hΩ : BC.Env.ValidLifetimes Γ Ω)
    (hn : n.ValidLifetimes Γ) : BC.Env.ValidLifetimes Γ Ω' := by
  cases hw with
  | base hl hwr hΩ' =>
      subst hΩ'
      obtain ⟨⟨x, τ₀⟩, hget, he⟩ := Option.map_eq_some_iff.mp hl
      simp only at he
      subst he
      unfold BC.Env.update
      simp only [hget]
      intro q τq hq
      rcases List.mem_or_eq_of_mem_set hq with hq | hq
      · exact hΩ q τq hq
      · cases hq
        exact bcWrite_allValid hwr (hΩ _ _ (List.mem_of_getElem? hget)) hn

/-- The value written by a BC write is valid when the result is. -/
theorem bcWrite_new_allValid {Γ : BC.LftCtx} {τ n out : BC.Ty} {P : BC.PathElems}
    (hw : BC.Ty.Write τ P n out) (hout : out.ValidLifetimes Γ) : n.ValidLifetimes Γ := by
  induction hw with
  | empty _ hout' => subst hout'; exact hout
  | derefBox _ _ hout' _ ih =>
      subst hout'
      rw [BC.Ty.ValidLifetimes_box] at hout
      exact ih hout
  | mutBorrow _ _ hout' _ ih =>
      subst hout'
      rw [BC.Ty.ValidLifetimes_mutBorrow] at hout
      exact ih hout.2.2
  | mutLoan _ _ hout' _ ih =>
      subst hout'
      rw [BC.Ty.ValidLifetimes_mutLoan] at hout
      exact ih hout.2
  | shrBorrow _ _ hout' _ ih =>
      subst hout'
      rw [BC.Ty.ValidLifetimes_shrBorrow] at hout
      exact ih hout.2
  | shrLoan _ _ hout' _ ih =>
      subst hout'
      rw [BC.Ty.ValidLifetimes_shrLoan] at hout
      exact ih hout.2
  | resLoan _ _ hout' _ ih =>
      subst hout'
      rw [BC.Ty.ValidLifetimes_resLoan] at hout
      exact ih hout.2.2.2.1
  | fieldTuple _ hget _ hout' _ ih =>
      subst hout'
      rw [BC.Ty.ValidLifetimes_tuple] at hout
      exact ih (hout _ (List.mem_set (List.getElem?_eq_some_iff.mp hget).1 _))
  | fieldCons _ hget _ hout' _ ih =>
      subst hout'
      rw [BC.Ty.ValidLifetimes_cons] at hout
      exact ih (hout _ (List.mem_set (List.getElem?_eq_some_iff.mp hget).1 _))

/-- The value written by a BC environment write is valid when the result is. -/
theorem bcEnvWrite_new_allValid {Γ : BC.LftCtx} {Ω Ω' : BC.Env} {π : BC.Path} {n : BC.Ty}
    (hw : BC.Env.Write Ω π n Ω') (hΩ' : BC.Env.ValidLifetimes Γ Ω') :
    n.ValidLifetimes Γ := by
  cases hw with
  | base hl hwr hΩe =>
      subst hΩe
      obtain ⟨⟨x, τ₀⟩, hget, he⟩ := Option.map_eq_some_iff.mp hl
      simp only at he
      subst he
      unfold BC.Env.update at hΩ'
      simp only [hget] at hΩ'
      exact bcWrite_new_allValid hwr (hΩ' _ _ (List.mem_set (List.getElem?_eq_some_iff.mp hget).1 _))

end BorrowCheck.LLBCA
