module

public import BorrowCheck.BC.Proofs.HR.FnptrViews
public import BorrowCheck.BC.Proofs.FieldTypesExists

/-!
# Covariant views through reserved-loan futures (round 35, Route F of Q-DR)

`Ty.CovViewF` is `Ty.CovView` (`BC/Proofs/HR/FnptrViews.lean`) extended by one step: from a
reserved loan into its **future** (`resLoanFuture`). A future is compared covariantly at the same
set and mode by Subtype-ReservedLoan, and descended by `Ty.WellFormed.resLoan` and
`AllLiveLifetimes.resLoan`; `WfVariance.resLoan` places it at the enclosing variance, as the
current. So the three results of `FnptrViews.lean` hold for the extended views, by copies of their
proofs with one more case each:

* `Ty.CovViewF.substDecl` — views of an instantiated declared type;
* `SubtypeM.fnptr_covViewF` — `fnptr` subtyping keeps every view: a source reserved loan is matched
  only by Subtype-ReservedLoan (whose future premise carries the view), by the target-wrapping
  `mutLoanRight` / `shrLoanRight`, or by reflexivity and transitivity (`reports/bc3-atk-qdr.md`
  claim 2); the activations, Dead-Right and the forgetting rules are excluded in `fnptr` mode;
* `Ty.CovViewF.live`, `SubtypeM.fnptr_covViewF_live` — the views of an all-live type are live.

Reserved-*borrow* futures are compared contravariantly and are not descended. A future can hold a
live mutable borrow of the instantiated CallPtr output (crate QDR-F, `reports/bc3-inv-qdr.md` §2),
so the G19 vacuity uses these views. The private helpers of `FnptrViews.lean` are duplicated with an
`F` suffix; `FnptrViews.lean` is not modified. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- Proof-only: `g` is a covariant view of `τ`, also through reserved-loan futures (round 35). -/
inductive Ty.CovViewF (D : DeclCtx) : Ty → Option Lifetime → Prop where
  | mutBorrow {v : Ty} {α : Option Lifetime} {τ_p τ_c : Ty} :
      v = .mutBorrow (LftVar.ofOpt α) τ_p τ_c → Ty.CovViewF D v α
  | mutBorrowCurrent {v : Ty} {α : Option LftVar} {g : Option Lifetime} {τ_p τ_c : Ty} :
      v = .mutBorrow α τ_p τ_c → Ty.CovViewF D τ_c g → Ty.CovViewF D v g
  | resBorrow {v : Ty} {α : Option LftVar} {β : Option Lifetime} {τ_p τ_f : Ty} :
      v = .resBorrow α τ_p (LftVar.ofOpt β) τ_f → Ty.CovViewF D v β
  | resBorrowPromise {v : Ty} {α β : Option LftVar} {g : Option Lifetime} {τ_p τ_f : Ty} :
      v = .resBorrow α τ_p β τ_f → Ty.CovViewF D τ_p g → Ty.CovViewF D v g
  | mutLoan {v : Ty} {α : Option LftVar} {g : Option Lifetime} {τ : Ty} :
      v = .mutLoan α τ → Ty.CovViewF D τ g → Ty.CovViewF D v g
  | shrLoan {v : Ty} {α : Option LftVar} {g : Option Lifetime} {τ : Ty} :
      v = .shrLoan α τ → Ty.CovViewF D τ g → Ty.CovViewF D v g
  | resLoan {v : Ty} {α β : Option LftVar} {g : Option Lifetime} {τ_p τ_c τ_f : Ty} :
      v = .resLoan α τ_p τ_c β τ_f → Ty.CovViewF D τ_c g → Ty.CovViewF D v g
  | box {v : Ty} {g : Option Lifetime} {τ : Ty} :
      v = .box τ → Ty.CovViewF D τ g → Ty.CovViewF D v g
  | tuple {v : Ty} {g : Option Lifetime} {τs : List Ty} {τ : Ty} :
      v = .tuple τs → τ ∈ τs → Ty.CovViewF D τ g → Ty.CovViewF D v g
  | cons {v : Ty} {g : Option Lifetime} {T : String} {n : Nat} {τs υs : List Ty}
      {υ : Ty} :
      v = .cons T n τs υs → υ ∈ υs → Ty.CovViewF D υ g → Ty.CovViewF D v g
  | ifThenElseLeft {v : Ty} {g : Option Lifetime} {s : SymbolicId} {τ₀ τ₁ : Ty} :
      v = .ifThenElse s τ₀ τ₁ → Ty.CovViewF D τ₀ g → Ty.CovViewF D v g
  | ifThenElseRight {v : Ty} {g : Option Lifetime} {s : SymbolicId} {τ₀ τ₁ : Ty} :
      v = .ifThenElse s τ₀ τ₁ → Ty.CovViewF D τ₁ g → Ty.CovViewF D v g
  | adt {v : Ty} {g : Option Lifetime} {T : String} {T_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs : List Ty} {n : Nat} {f : Ty} :
      v = .adt T (αs.map LftVar.ofOpt) τs → D.HasTypeDecl T T_d → T_d.ctorExists n = [] →
      f ∈ T_d.fieldTypes n αs τs → Ty.CovViewF D f g → Ty.CovViewF D v g
  | resLoanFuture {v : Ty} {α β : Option LftVar} {g : Option Lifetime} {τ_p τ_c τ_f : Ty} :
      v = .resLoan α τ_p τ_c β τ_f → Ty.CovViewF D τ_f g → Ty.CovViewF D v g
  /-- The fields of the variants of a set of variants, as for a constructor application. -/
  | variants {v : Ty} {g : Option Lifetime} {T : String} {τs : List Ty}
      {V : List (Option (List Ty))} {υs : List Ty} {υ : Ty} :
      v = .variants T τs V → some υs ∈ V → υ ∈ υs → Ty.CovViewF D υ g → Ty.CovViewF D v g

/-- One step of `Ty.CovViewF`, by the head of the type: `Q` stands for the covariant
    views of the children. -/
def Ty.covViewFChild (D : DeclCtx) (Q : Ty → Prop) (g : Option Lifetime) :
    Ty → Prop
  | .mutBorrow α _ τ_c => α = LftVar.ofOpt g ∨ Q τ_c
  | .resBorrow _ τ_p β _ => β = LftVar.ofOpt g ∨ Q τ_p
  | .mutLoan _ τ => Q τ
  | .shrLoan _ τ => Q τ
  | .resLoan _ _ τ_c _ τ_f => Q τ_c ∨ Q τ_f
  | .box τ => Q τ
  | .tuple τs => ∃ τ ∈ τs, Q τ
  | .cons _ _ _ υs => ∃ υ ∈ υs, Q υ
  | .ifThenElse _ τ₀ τ₁ => Q τ₀ ∨ Q τ₁
  | .adt T lts τs => ∃ (αs : List (Option Lifetime)) (T_d : TypeDecl) (n : Nat) (f : Ty),
      lts = αs.map LftVar.ofOpt ∧ D.HasTypeDecl T T_d ∧ T_d.ctorExists n = [] ∧
        f ∈ T_d.fieldTypes n αs τs ∧ Q f
  | .variants _ _ V => ∃ υs, some υs ∈ V ∧ ∃ υ ∈ υs, Q υ
  | _ => False

theorem Ty.CovViewF.iff {D : DeclCtx} {v : Ty} {g : Option Lifetime} :
    Ty.CovViewF D v g ↔ Ty.covViewFChild D (Ty.CovViewF D · g) g v := by
  constructor
  · intro h
    cases h with
    | mutBorrow he => subst he; exact .inl rfl
    | mutBorrowCurrent he h => subst he; exact .inr h
    | resBorrow he => subst he; exact .inl rfl
    | resBorrowPromise he h => subst he; exact .inr h
    | mutLoan he h => subst he; exact h
    | shrLoan he h => subst he; exact h
    | resLoan he h => subst he; exact .inl h
    | resLoanFuture he h => subst he; exact .inr h
    | box he h => subst he; exact h
    | tuple he hm h => subst he; exact ⟨_, hm, h⟩
    | cons he hm h => subst he; exact ⟨_, hm, h⟩
    | ifThenElseLeft he h => subst he; exact .inl h
    | ifThenElseRight he h => subst he; exact .inr h
    | adt he hd hex hm h => subst he; exact ⟨_, _, _, _, rfl, hd, hex, hm, h⟩
    | variants he hV hm h => subst he; exact ⟨_, hV, _, hm, h⟩
  · intro h
    cases v with
    | mutBorrow α τ_p τ_c =>
        rcases h with rfl | h
        · exact .mutBorrow rfl
        · exact .mutBorrowCurrent rfl h
    | resBorrow α τ_p β τ_f =>
        rcases h with rfl | h
        · exact .resBorrow rfl
        · exact .resBorrowPromise rfl h
    | mutLoan α τ => exact .mutLoan rfl h
    | shrLoan α τ => exact .shrLoan rfl h
    | resLoan α τ_p τ_c β τ_f =>
        rcases h with h | h
        · exact .resLoan rfl h
        · exact .resLoanFuture rfl h
    | box τ => exact .box rfl h
    | tuple τs =>
        obtain ⟨τ, hm, h⟩ := h
        exact .tuple rfl hm h
    | cons T n τs υs =>
        obtain ⟨υ, hm, h⟩ := h
        exact .cons rfl hm h
    | ifThenElse s τ₀ τ₁ =>
        rcases h with h | h
        · exact .ifThenElseLeft rfl h
        · exact .ifThenElseRight rfl h
    | adt T lts τs =>
        obtain ⟨αs, T_d, n, f, rfl, hd, hex, hm, h⟩ := h
        exact .adt rfl hd hex hm h
    | variants T τs V =>
        obtain ⟨υs, hV, υ, hm, h⟩ := h
        exact .variants rfl hV hm h
    | lit _ => exact h.elim
    | var _ => exact h.elim
    | shrBorrow _ _ => exact h.elim
    | bot _ => exact h.elim
    | fnPtr _ _ _ _ => exact h.elim
    | symbolic _ _ => exact h.elim

theorem Ty.CovViewF.inv {D : DeclCtx} {v : Ty} {g : Option Lifetime}
    (h : Ty.CovViewF D v g) : Ty.covViewFChild D (Ty.CovViewF D · g) g v :=
  Ty.CovViewF.iff.mp h

/-- A covariant view is a covariant view through futures. -/
theorem Ty.CovView.toF {D : DeclCtx} {v : Ty} {g : Option Lifetime}
    (h : Ty.CovView D v g) : Ty.CovViewF D v g := by
  induction h with
  | mutBorrow he => exact .mutBorrow he
  | mutBorrowCurrent he _ ih => exact .mutBorrowCurrent he ih
  | resBorrow he => exact .resBorrow he
  | resBorrowPromise he _ ih => exact .resBorrowPromise he ih
  | mutLoan he _ ih => exact .mutLoan he ih
  | shrLoan he _ ih => exact .shrLoan he ih
  | resLoan he _ ih => exact .resLoan he ih
  | box he _ ih => exact .box he ih
  | tuple he hm _ ih => exact .tuple he hm ih
  | cons he hm _ ih => exact .cons he hm ih
  | ifThenElseLeft he _ ih => exact .ifThenElseLeft he ih
  | ifThenElseRight he _ ih => exact .ifThenElseRight he ih
  | adt he hd hex hm _ ih => exact .adt he hd hex hm ih
  | variants he hV hm _ ih => exact .variants he hV hm ih

/-! ### Covariant views of an instantiated declared type -/

/-- An instantiated declared binder, read in the lifted form of a borrow. -/
private theorem substLftVar_nameF' (T_d : TypeDecl) (αs : List (Option Lifetime)) (a : Lifetime) :
    T_d.substLftVar (αs.map LftVar.ofOpt) (some (LftVar.free a)) =
      LftVar.ofOpt (T_d.lftArg αs a) := by
  rw [← LftVar.monadLift_eq_ofOpt]
  exact TypeDecl.substLftVar_bind T_d αs (some a)

/-- `substLftVar_nameF'`, with the binder in the lifted form. -/
private theorem substLftVar_nameMF (T_d : TypeDecl) (αs : List (Option Lifetime)) (a : Lifetime) :
    T_d.substLftVar (αs.map LftVar.ofOpt) ((some a) >>= fun β => pure (LftVar.free β)) =
      LftVar.ofOpt (T_d.lftArg αs a) := by
  rw [TypeDecl.substLftVar_bind, LftVar.monadLift_eq_ofOpt]
  rfl

/-- The type-variable case of `Ty.CovViewF.substDecl` and `Ty.CovViewF.substDecl_forall`. -/
private theorem WfDeclTy.var_tyDF {D : DeclCtx} {p : Variance} {T_d : TypeDecl} {a : String}
    (hv : WfDeclTy D p T_d (.var a)) :
    ∃ i, ∃ hi : i < T_d.typeVars.length, a = (T_d.typeVars[i]).name ∧
      p ≤ (T_d.typeVars[i]).variance ∧
      ∀ (αs : List (Option Lifetime)) (τs : List Ty),
        (Ty.var a).substDecl T_d (αs.map LftVar.ofOpt) τs = tyD T_d τs i hi := by
  cases hv.variance with
  | var hi heq hname hle =>
      cases heq
      subst hname
      exact ⟨_, hi, rfl, hle, fun _ _ => by simp only [Ty.substDecl, tyD]⟩
  | lit heq => cases heq
  | tuple heq => cases heq
  | mutBorrow heq => cases heq
  | shrBorrow heq => cases heq
  | mutLoan heq => cases heq
  | resBorrow heq => cases heq
  | resLoan heq => cases heq
  | shrLoan heq => cases heq
  | box heq => cases heq
  | adt heq => cases heq
  | cons heq => cases heq
  | fnPtr heq => cases heq
  | bot heq => cases heq

/-- No declared type is a conditional. -/
private theorem WfDeclTy.not_ifThenElseF {D : DeclCtx} {p : Variance} {T_d : TypeDecl}
    {s : SymbolicId} {a b : Ty} : ¬ WfDeclTy D p T_d (.ifThenElse s a b) := by
  intro h
  cases h.variance with
  | var _ heq => cases heq
  | lit heq => cases heq
  | tuple heq => cases heq
  | mutBorrow heq => cases heq
  | shrBorrow heq => cases heq
  | mutLoan heq => cases heq
  | resBorrow heq => cases heq
  | resLoan heq => cases heq
  | shrLoan heq => cases heq
  | box heq => cases heq
  | adt heq => cases heq
  | cons heq => cases heq
  | fnPtr heq => cases heq
  | bot heq => cases heq

/-- No declared type is a set of variants. -/
private theorem WfDeclTy.not_variantsF {D : DeclCtx} {p : Variance} {T_d : TypeDecl}
    {T : String} {τs : List Ty} {V : List (Option (List Ty))} :
    ¬ WfDeclTy D p T_d (.variants T τs V) := by
  intro h
  cases h.variance with
  | var _ heq => cases heq
  | lit heq => cases heq
  | tuple heq => cases heq
  | mutBorrow heq => cases heq
  | shrBorrow heq => cases heq
  | mutLoan heq => cases heq
  | resBorrow heq => cases heq
  | resLoan heq => cases heq
  | shrLoan heq => cases heq
  | box heq => cases heq
  | adt heq => cases heq
  | cons heq => cases heq
  | fnPtr heq => cases heq
  | bot heq => cases heq

/-- The nested-ADT step: the fields of an instantiated declared ADT `U` are the instantiations
    of the fields of the declared ADT, which are `WfDeclTy`. -/
private theorem WfDeclTy.adt_fieldF {D : DeclCtx} (hD : D.WellFormed) {p : Variance}
    {T_d : TypeDecl} {U : String} {cs₀ : List (Option LftVar)} {υs₀ : List Ty}
    (hv : WfDeclTy D p T_d (.adt U cs₀ υs₀)) {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d)
    {n : Nat} (hex : U_d.ctorExists n = []) :
    ∃ βs₀ : List (Option Lifetime), cs₀ = βs₀.map LftVar.ofOpt ∧
      (∀ (αs : List (Option Lifetime)) (τs : List Ty),
        (Ty.adt U cs₀ υs₀).substDecl T_d (αs.map LftVar.ofOpt) τs =
          .adt U ((βs₀.map (fun b => b.bind (T_d.lftArg αs))).map LftVar.ofOpt)
            (υs₀.map (Ty.substDecl T_d (αs.map LftVar.ofOpt) τs))) ∧
      ∀ (αs : List (Option Lifetime)) (τs : List Ty) (f : Ty),
        f ∈ U_d.fieldTypes n (βs₀.map (fun b => b.bind (T_d.lftArg αs)))
          (υs₀.map (Ty.substDecl T_d (αs.map LftVar.ofOpt) τs)) →
        ∃ F, WfDeclTy D p T_d F ∧ f = F.substDecl T_d (αs.map LftVar.ofOpt) τs ∧
          ∀ (αs' : List (Option Lifetime)) (τs' : List Ty),
            F.substDecl T_d (αs'.map LftVar.ofOpt) τs' ∈
              U_d.fieldTypes n (βs₀.map (fun b => b.bind (T_d.lftArg αs')))
                (υs₀.map (Ty.substDecl T_d (αs'.map LftVar.ofOpt) τs')) := by
  have hvv := hv.variance
  cases hvv with
  | @adt _ _ _ U₁ U_d₀ βs₀ υs₁ heq hd₀ hlenα₀ hlenτ₀ _ _ =>
      injection heq with hU hcs hυs
      subst hU hcs hυs
      obtain rfl := hd.unique hd₀
      have hυ : U_d.typeVars.length ≤ υs₀.length := by omega
      refine ⟨βs₀, rfl, fun αs τs => ?_, fun αs τs f hf => ?_⟩
      · simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt]
      · rw [← TypeDecl.fieldTypes_substDecl hD hd hυ] at hf
        obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hf
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hF
        obtain ⟨f₀, hf₀, heq⟩ := WfDeclTy.fieldType hD hd hv hex hk
        refine ⟨f₀, hf₀, (heq _ _).symm, fun αs' τs' => ?_⟩
        rw [heq, ← TypeDecl.fieldTypes_substDecl hD hd hυ]
        exact List.mem_map_of_mem (List.getElem_mem hk)
  | lit heq => cases heq
  | var _ heq => cases heq
  | tuple heq => cases heq
  | mutBorrow heq => cases heq
  | shrBorrow heq => cases heq
  | mutLoan heq => cases heq
  | resBorrow heq => cases heq
  | resLoan heq => cases heq
  | shrLoan heq => cases heq
  | box heq => cases heq
  | cons heq => cases heq
  | fnPtr heq => cases heq
  | bot heq => cases heq

/-- **Covariant views of an instantiated declared type.** Given two instantiations
    `(αs, τs)` and `(αs', τs')` of `T_d`, the lifetime arguments compared at their declared
    variances and every covariant view of a covariantly used type argument of the first having
    a smaller covariant view in the second, every covariant view of the first instantiation of
    a declared type `f` has a smaller covariant view in the second. The induction is on the
    view, not on the type: a view may go through a nested ADT, unfolded into its declaration. -/
theorem Ty.CovViewF.substDecl {D : DeclCtx} (hD : D.WellFormed) {Γ : LftCtx}
    {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hlft : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name) (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hargs : ∀ j (hj : j < T_d.typeVars.length), .covariant ≤ (T_d.typeVars[j]).variance →
      ∀ g, Ty.CovViewF D (tyD T_d τs j hj) g →
        ∃ t, Ty.CovViewF D (tyD T_d τs' j hj) t ∧ LftLe Γ t g)
    {x : Ty} {g : Option Lifetime} (h : Ty.CovViewF D x g) :
    ∀ {f : Ty}, f.substDecl T_d (αs.map LftVar.ofOpt) τs = x →
      WfDeclTy D .covariant T_d f →
      ∃ t, Ty.CovViewF D (f.substDecl T_d (αs'.map LftVar.ofOpt) τs') t ∧ LftLe Γ t g := by
  have hvar : ∀ {a : String}, WfDeclTy D .covariant T_d (.var a) → ∀ {g : Option Lifetime},
      Ty.CovViewF D ((Ty.var a).substDecl T_d (αs.map LftVar.ofOpt) τs) g →
      ∃ t, Ty.CovViewF D ((Ty.var a).substDecl T_d (αs'.map LftVar.ofOpt) τs') t ∧
        LftLe Γ t g := by
    intro a hv g hg
    obtain ⟨i, hi, -, hle, hsub⟩ := WfDeclTy.var_tyDF hv
    rw [hsub] at hg ⊢
    exact hargs i hi hle g hg
  induction h with
  | @mutBorrow x α τ_p τ_c hx =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .mutBorrow hx)
      | mutBorrow α₀ fp fc =>
          obtain ⟨i, hi, hα, hle, -⟩ := hv.mutBorrow_inv
          subst hα hx
          simp only [Ty.substDecl, Ty.mutBorrow.injEq] at hf
          obtain ⟨hαt, -, -⟩ := hf
          rw [substLftVar_nameMF] at hαt
          obtain rfl := LftVar.ofOpt_inj.mp hαt
          refine ⟨_, Ty.CovViewF.iff.mpr ?_, LftComp.of_le hle (hlft i hi)⟩
          simp only [Ty.substDecl, Ty.covViewFChild, substLftVar_nameMF]
          exact .inl trivial
      | lit _ | tuple _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _ | resBorrow _ _ _ _
      | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
      | symbolic _ _ | ifThenElse _ _ _ | variants _ _ _ =>
          subst hx
          simp [Ty.substDecl] at hf
  | @mutBorrowCurrent x α g τ_p τ_c hx hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .mutBorrowCurrent hx hc)
      | mutBorrow α₀ fp fc =>
          obtain ⟨i, hi, hα, -, hgc⟩ := hv.mutBorrow_inv
          subst hα hx
          simp only [Ty.substDecl, Ty.mutBorrow.injEq] at hf
          obtain ⟨-, -, hfc⟩ := hf
          obtain ⟨t, ht, hle⟩ := ih hfc hgc
          refine ⟨t, Ty.CovViewF.iff.mpr ?_, hle⟩
          simp only [Ty.substDecl, Ty.covViewFChild]
          exact .inr ht
      | lit _ | tuple _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _ | resBorrow _ _ _ _
      | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
      | symbolic _ _ | ifThenElse _ _ _ | variants _ _ _ =>
          subst hx
          simp [Ty.substDecl] at hf
  | @resBorrow x α β τ_p τ_f hx =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .resBorrow hx)
      | resBorrow α₀ fp β₀ ff =>
          obtain ⟨-, -, j, hj, -, hβ, -, hβle, -, -⟩ := hv.resBorrow_invTF
          subst hβ hx
          simp only [Ty.substDecl, Ty.resBorrow.injEq] at hf
          obtain ⟨-, -, hβt, -⟩ := hf
          rw [substLftVar_nameF'] at hβt
          obtain rfl := LftVar.ofOpt_inj.mp hβt
          refine ⟨_, Ty.CovViewF.iff.mpr ?_, LftComp.of_le hβle (hlft j hj)⟩
          simp only [Ty.substDecl, Ty.covViewFChild, substLftVar_nameF']
          exact .inl trivial
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
      | symbolic _ _ | ifThenElse _ _ _ | variants _ _ _ =>
          subst hx
          simp [Ty.substDecl] at hf
  | @resBorrowPromise x α β g τ_p τ_f hx hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .resBorrowPromise hx hc)
      | resBorrow α₀ fp β₀ ff =>
          obtain ⟨-, -, -, -, -, -, -, -, hfp, -⟩ := hv.resBorrow_invTF
          subst hx
          simp only [Ty.substDecl, Ty.resBorrow.injEq] at hf
          obtain ⟨-, hfp', -, -⟩ := hf
          obtain ⟨t, ht, hle⟩ := ih hfp' hfp
          refine ⟨t, Ty.CovViewF.iff.mpr ?_, hle⟩
          simp only [Ty.substDecl, Ty.covViewFChild]
          exact .inr ht
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
      | symbolic _ _ | ifThenElse _ _ _ | variants _ _ _ =>
          subst hx
          simp [Ty.substDecl] at hf
  | @mutLoan x α g τ hx hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .mutLoan hx hc)
      | mutLoan α₀ f₀ =>
          obtain ⟨-, -, -, -, hg⟩ := hv.mutLoan_inv
          subst hx
          simp only [Ty.substDecl, Ty.mutLoan.injEq] at hf
          obtain ⟨t, ht, hle⟩ := ih hf.2 hg
          refine ⟨t, Ty.CovViewF.iff.mpr ?_, hle⟩
          simp only [Ty.substDecl, Ty.covViewFChild]
          exact ht
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | shrLoan _ _ | resBorrow _ _ _ _
      | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
      | symbolic _ _ | ifThenElse _ _ _ | variants _ _ _ =>
          subst hx
          simp [Ty.substDecl] at hf
  | @shrLoan x α g τ hx hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .shrLoan hx hc)
      | shrLoan α₀ f₀ =>
          have hg := hv.shrLoan_inv
          subst hx
          simp only [Ty.substDecl, Ty.shrLoan.injEq] at hf
          obtain ⟨t, ht, hle⟩ := ih hf.2 hg
          refine ⟨t, Ty.CovViewF.iff.mpr ?_, hle⟩
          simp only [Ty.substDecl, Ty.covViewFChild]
          exact ht
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | resBorrow _ _ _ _
      | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
      | symbolic _ _ | ifThenElse _ _ _ | variants _ _ _ =>
          subst hx
          simp [Ty.substDecl] at hf
  | @resLoan x α β g τ_p τ_c τ_f hx hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .resLoan hx hc)
      | resLoan α₀ fp fc β₀ ff =>
          obtain ⟨-, -, -, -, -, -, -, -, -, hfc, -⟩ := hv.resLoan_invTF
          subst hx
          simp only [Ty.substDecl, Ty.resLoan.injEq] at hf
          obtain ⟨t, ht, hle⟩ := ih hf.2.2.1 hfc
          refine ⟨t, Ty.CovViewF.iff.mpr ?_, hle⟩
          simp only [Ty.substDecl, Ty.covViewFChild]
          exact .inl ht
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
      | symbolic _ _ | ifThenElse _ _ _ | variants _ _ _ =>
          subst hx
          simp [Ty.substDecl] at hf
  | @resLoanFuture x α β g τ_p τ_c τ_f hx hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .resLoanFuture hx hc)
      | resLoan α₀ fp fc β₀ ff =>
          obtain ⟨-, -, -, -, -, -, -, -, -, -, hff⟩ := hv.resLoan_invTF
          subst hx
          simp only [Ty.substDecl, Ty.resLoan.injEq] at hf
          obtain ⟨t, ht, hle⟩ := ih hf.2.2.2.2 hff
          refine ⟨t, Ty.CovViewF.iff.mpr ?_, hle⟩
          simp only [Ty.substDecl, Ty.covViewFChild]
          exact .inr ht
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
      | symbolic _ _ | ifThenElse _ _ _ | variants _ _ _ =>
          subst hx
          simp [Ty.substDecl] at hf
  | @box x g τ hx hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .box hx hc)
      | box f₀ =>
          subst hx
          simp only [Ty.substDecl, Ty.box.injEq] at hf
          obtain ⟨t, ht, hle⟩ := ih hf hv.box_inv
          refine ⟨t, Ty.CovViewF.iff.mpr ?_, hle⟩
          simp only [Ty.substDecl, Ty.covViewFChild]
          exact ht
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | adt _ _ _ | cons _ _ _ _ | bot _
      | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ | variants _ _ _ =>
          subst hx
          simp [Ty.substDecl] at hf
  | @tuple x g τs τ hx hm hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .tuple hx hm hc)
      | tuple fs =>
          subst hx
          simp only [Ty.substDecl, Ty.tuple.injEq] at hf
          subst hf
          obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hm
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hF
          obtain ⟨t, ht, hle⟩ := ih rfl (hv.tuple_inv k hk)
          refine ⟨t, Ty.CovViewF.iff.mpr ?_, hle⟩
          simp only [Ty.substDecl, Ty.covViewFChild]
          exact ⟨_, List.mem_map_of_mem (List.getElem_mem hk), ht⟩
      | lit _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _
      | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ | variants _ _ _ =>
          subst hx
          simp [Ty.substDecl] at hf
  | @cons x g U n τs υs υ hx hm hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .cons hx hm hc)
      | cons U₀ n₀ us fs =>
          subst hx
          simp only [Ty.substDecl, Ty.cons.injEq] at hf
          obtain ⟨rfl, rfl, -, rfl⟩ := hf
          obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hm
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hF
          obtain ⟨t, ht, hle⟩ := ih rfl (hv.cons_inv.2 k hk)
          refine ⟨t, Ty.CovViewF.iff.mpr ?_, hle⟩
          simp only [Ty.substDecl, Ty.covViewFChild]
          exact ⟨_, List.mem_map_of_mem (List.getElem_mem hk), ht⟩
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | bot _
      | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ | variants _ _ _ =>
          subst hx
          simp [Ty.substDecl] at hf
  | @ifThenElseLeft x g s τ₀ τ₁ hx hc _ =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .ifThenElseLeft hx hc)
      | ifThenElse _ _ _ => exact absurd hv WfDeclTy.not_ifThenElseF
      | variants _ _ _ => exact absurd hv WfDeclTy.not_variantsF
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _
      | fnPtr _ _ _ _ | symbolic _ _ =>
          subst hx
          simp [Ty.substDecl] at hf
  | @ifThenElseRight x g s τ₀ τ₁ hx hc _ =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .ifThenElseRight hx hc)
      | ifThenElse _ _ _ => exact absurd hv WfDeclTy.not_ifThenElseF
      | variants _ _ _ => exact absurd hv WfDeclTy.not_variantsF
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _
      | fnPtr _ _ _ _ | symbolic _ _ =>
          subst hx
          simp [Ty.substDecl] at hf
  | @adt x g U U_d βt τt n fx hx hd hex hm hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .adt hx hd hex hm hc)
      | adt U₀ cs₀ υs₀ =>
          subst hx
          have hU : U₀ = U := by
            simp only [Ty.substDecl, Ty.adt.injEq] at hf
            exact hf.1
          subst hU
          obtain ⟨βs₀, rfl, hsub, hfield⟩ := WfDeclTy.adt_fieldF hD hv hd hex
          rw [hsub] at hf
          simp only [Ty.adt.injEq, LftVar.map_ofOpt_inj] at hf
          obtain ⟨-, rfl, rfl⟩ := hf
          obtain ⟨F, hF, rfl, hmem⟩ := hfield αs τs fx hm
          obtain ⟨t, ht, hle⟩ := ih rfl hF
          exact ⟨t, .adt (hsub αs' τs') hd hex (hmem αs' τs') ht, hle⟩
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | cons _ _ _ _ | bot _
      | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ | variants _ _ _ =>
          subst hx
          simp [Ty.substDecl] at hf
  | @variants x g U τt V υs υ hx hV hm hc _ =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .variants hx hV hm hc)
      | variants _ _ _ => exact absurd hv WfDeclTy.not_variantsF
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _
      | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ =>
          subst hx
          simp [Ty.substDecl] at hf

/-! ### Covariant views along `fnptr`-mode subtyping -/

/-- A function pointer, even after `replace_dead`, has no covariant view. -/
theorem Ty.CovViewF.of_replaceDead_fnPtr {D : DeclCtx} {Γ : LftCtx} {γ : Lifetime}
    {τ : Ty} {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ₀ : Ty}
    (hv : Ty.replaceDead Γ γ τ = .fnPtr n C τs τ₀) {g : Option Lifetime}
    (h : Ty.CovViewF D τ g) : False := by
  cases τ with
  | fnPtr _ _ _ _ => exact h.inv.elim
  | lit _ | var _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _
  | shrLoan _ _ | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _
  | cons _ _ _ _ | bot _ | symbolic _ _ | ifThenElse _ _ _ | variants _ _ _ =>
      simp [Ty.replaceDead, Ty.mapOptLifetimes] at hv

/-- **Covariant views along `fnptr`-mode subtyping** (the block form). -/
theorem subtypeBlock_fnptr_covViewF {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) :
    (∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {τ τ' : Ty}
      (h : SubtypeM D Δ Γ Α m τ τ'),
      (fun Γ _ m τ τ' _ => m = .fnptr → ∀ g, Ty.CovViewF D τ g → ∃ t, Ty.CovViewF D τ' t ∧ LftLe Γ t g) Γ Α m τ τ' h) := by
  refine @SubtypeM.recAll D Δ
      (fun Γ _ m τ τ' _ => m = .fnptr → ∀ g, Ty.CovViewF D τ g → ∃ t, Ty.CovViewF D τ' t ∧ LftLe Γ t g)
      (fun Γ m p τ τ' _ => m = .fnptr → (p = .covariant ∨ p = .invariant) →
        ∀ g, Ty.CovViewF D τ g → ∃ t, Ty.CovViewF D τ' t ∧ LftLe Γ t g)
      (fun _ _ _ _ _ => True)
      ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRightForget ?mutLoanRight ?shrLoanRight
      ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse
      ?variants ?consVariants ?variantsCons ?variantsAdt
      ?sharedShrLoanLeft ?sharedBot
      ?sharedMutBorrowDeadRight ?sharedShrBorrowDeadRight ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
      ?covariant ?contravariant ?invariant ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow
      ?fShrBorrow ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot
      ?fFnPtr ?fSymbolic ?fIfThenElse ?fVariants
  case refl =>
      intros; rename_i he _ g hg
      subst he
      exact ⟨g, hg, .reflOld rfl⟩
  case transRule =>
      intros; rename_i ih₀ ih₁ hm g hg
      obtain ⟨t₁, h₁, hl₁⟩ := ih₀ hm g hg
      obtain ⟨t, h, hl⟩ := ih₁ hm t₁ h₁
      exact ⟨t, h, hl.trans hl₁⟩
  case literalValue =>
      intros; rename_i he₀ _ _ g hg
      subst he₀
      exact hg.inv.elim
  case mutBorrow =>
      intros; rename_i Γ _ _ _ _ α β _ _ τ_c _ he₀ he₁ hge _ _ _ ihc hm g hg
      subst he₀ he₁
      rcases hg.inv with hα | hg
      · rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hα
        subst hα
        exact ⟨β, .mutBorrow (by rw [LftVar.monadLift_eq_ofOpt]), hge⟩
      · obtain ⟨t, ht, hl⟩ := ihc hm g hg
        exact ⟨t, .mutBorrowCurrent rfl ht, hl⟩
  case shrBorrow =>
      intros; rename_i he₀ _ _ _ _ _ g hg
      subst he₀
      exact hg.inv.elim
  case mutLoan =>
      intros; rename_i he₀ he₁ _ _ ih hm g hg
      subst he₀ he₁
      obtain ⟨t, ht, hl⟩ := ih hm g hg.inv
      exact ⟨t, .mutLoan rfl ht, hl⟩
  case shrLoan =>
      intros; rename_i he₀ he₁ _ _ ih hm g hg
      subst he₀ he₁
      obtain ⟨t, ht, hl⟩ := ih hm g hg.inv
      exact ⟨t, .shrLoan rfl ht, hl⟩
  case resBorrow =>
      intros; rename_i he₀ he₁ _ hβ _ _ ihp _ hm g hg
      subst he₀ he₁
      rcases hg.inv with hb | hg
      · rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
        subst hb
        refine ⟨_, Ty.CovViewF.iff.mpr ?_, hβ⟩
        simp only [Ty.covViewFChild, LftVar.monadLift_eq_ofOpt]
        exact .inl trivial
      · obtain ⟨t, ht, hl⟩ := ihp hm g hg
        exact ⟨t, .resBorrowPromise rfl ht, hl⟩
  case resBorrowActivate =>
      intros; rename_i hne _ hm _ _
      exact absurd hm hne
  case resBorrowRight =>
      intros; rename_i he₀ he₁ _ g hg
      subst he₀ he₁
      rcases hg.inv with hb | hg
      · rw [LftVar.monadLift_eq_ofOpt, LftVar.ofOpt_inj] at hb
        subst hb
        refine ⟨_, Ty.CovViewF.iff.mpr ?_, .reflOld rfl⟩
        simp only [Ty.covViewFChild, LftVar.monadLift_eq_ofOpt]
        exact .inl trivial
      · exact ⟨g, .resBorrowPromise rfl hg, .reflOld rfl⟩
  case resLoan =>
      intros; rename_i he₀ he₁ _ _ _ _ _ _ ihc ihf hm g hg
      subst he₀ he₁
      rcases hg.inv with hg | hg
      · obtain ⟨t, ht, hl⟩ := ihc hm g hg
        exact ⟨t, .resLoan rfl ht, hl⟩
      · obtain ⟨t, ht, hl⟩ := ihf hm g hg
        exact ⟨t, .resLoanFuture rfl ht, hl⟩
  case resLoanActivate =>
      intros; rename_i hne _ _ _ _ hm _ _
      exact absurd hm hne
  case resLoanDeadRight =>
      intros; rename_i hne _ _ _ hm _ _
      exact absurd hm hne
  case shrLoanSubsumed =>
      intros; rename_i hne _ _ _ _ hm _ _
      exact absurd hm hne
  case box =>
      intros; rename_i he₀ he₁ _ ih hm g hg
      subst he₀ he₁
      obtain ⟨t, ht, hl⟩ := ih hm g hg.inv
      exact ⟨t, .box rfl ht, hl⟩
  case tuple =>
      intros; rename_i τs τs' he₀ he₁ hlen _ ih hm g hg
      subst he₀ he₁
      obtain ⟨τ, hτ, hg⟩ := hg.inv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
      obtain ⟨t, ht, hl⟩ := ih i hi hm g hg
      exact ⟨t, .tuple rfl (List.getElem_mem _) ht, hl⟩
  case bot =>
      intros; rename_i he₀ _ _ _ hbot _ hm g hg
      subst he₀
      obtain ⟨τ'', rfl⟩ := hbot hm
      exact hg.inv.elim
  case mutLoanDeadLeft =>
      intros; rename_i hne _ _ _ hm _ _
      exact absurd hm hne
  case shrLoanDeadLeft =>
      intros; rename_i hne _ _ _ hm _ _
      exact absurd hm hne
  case mutLoanRightForget =>
      intros; rename_i hne _ _ _ _ hm _ _
      exact absurd hm hne
  case mutBorrowDeadRight =>
      intros; rename_i hne _ _ _ _ _ hm _ _
      exact absurd hm hne
  case shrBorrowDeadRight =>
      intros; rename_i hne _ _ _ _ hm _ _
      exact absurd hm hne
  case mutLoanRight =>
      intros; rename_i he₀ he₁ _ ih hm g hg
      subst he₀ he₁
      obtain ⟨t, ht, hl⟩ := ih hm g hg
      exact ⟨t, .mutLoan rfl ht, hl⟩
  case shrLoanRight =>
      intros; rename_i he₀ he₁ _ ih hm g hg
      subst he₀ he₁
      obtain ⟨t, ht, hl⟩ := ih hm g hg
      exact ⟨t, .shrLoan rfl ht, hl⟩
  case adt =>
      intro Γ _ m _ _ T T_d αs αs' τs τs' he₀ he₁ hd hlenα hlft hlenτ _ ih hm g hg
      subst he₀ he₁ hm
      obtain ⟨αs₁, T_d₁, n, f, hαs, hd₁, hex, hf, hg⟩ := hg.inv
      rw [LftVar.map_ofOpt_inj] at hαs
      subst hαs
      obtain rfl := hd.unique hd₁
      obtain ⟨hn, F, hF, rfl⟩ := TypeDecl.mem_fieldTypes_nil hf
      have hcons := hD.consistent hd
      have hlftB := TypeDecl.lftArg_bridge hcons.2.2.2.2.1 hlenα hlft
      have hargsC : ∀ j (hj : j < T_d.typeVars.length),
          .covariant ≤ (T_d.typeVars[j]).variance →
          ∀ g, Ty.CovViewF D (tyD T_d τs j hj) g →
            ∃ t, Ty.CovViewF D (tyD T_d τs' j hj) t ∧ LftLe Γ t g := by
        intro j hj hle g hg
        simp only [tyD, TypeDecl.tyArg_getElem hcons.2.2.2.2.2.1 hj] at hg ⊢
        by_cases hjτ : j < τs.length
        · rw [List.getElem?_eq_getElem hjτ, Option.getD_some] at hg
          rw [List.getElem?_eq_getElem (show j < τs'.length by omega), Option.getD_some]
          have hmode : T_d.adtMode j .fnptr = .fnptr := by
            unfold TypeDecl.adtMode
            split
            · rfl
            · rfl
          have hvar : T_d.tyVarVariance j = .covariant ∨ T_d.tyVarVariance j = .invariant := by
            rw [TypeDecl.tyVarVariance_getElem hj]
            rcases Variance.le_elim hle with h | h
            · exact .inr h
            · exact .inl h.symm
          exact ih j hjτ hmode hvar g hg
        · rw [List.getElem?_eq_none (by omega), Option.getD_none] at hg
          exact hg.inv.elim
      obtain ⟨t, ht, hl⟩ := Ty.CovViewF.substDecl hD hlftB hargsC hg rfl
        (hD.ctor_wfDeclTy hd n hex hF)
      refine ⟨t, .adt rfl hd hex ?_ ht, hl⟩
      simp only [TypeDecl.fieldTypes_eq_substDecl]
      exact List.mem_map_of_mem hF
  case cons =>
      intros; rename_i υs υs' he₀ he₁ _ _ _ _ ih hm g hg
      subst he₀ he₁
      obtain ⟨υ, hυ, hg⟩ := hg.inv
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
      obtain ⟨t, ht, hl⟩ := ih k hk hm g hg
      exact ⟨t, .cons rfl (List.getElem_mem _) ht, hl⟩
  case consAdt =>
      intros; rename_i T T_d _ αs' _ τs' υs τf he₀ he₁ hd _ _ _ _ hf _ _ ih _ hex hm g hg
      subst he₀ he₁ hf
      obtain ⟨υ, hυ, hg⟩ := hg.inv
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
      obtain ⟨t, ht, hl⟩ := ih k hk hm g hg
      exact ⟨t, .adt rfl hd hex (List.getElem_mem _) ht, hl⟩
  case adtStruct =>
      intros; rename_i T T_d αs _ _ υs τf he₀ he₁ hd _ hone _ _ hf _ _ ih _ hex₀ hm g hg
      subst he₀ he₁ hf
      obtain ⟨αs₁, T_d₁, n, f, hαs, hd₁, hex, hfm, hg⟩ := hg.inv
      rw [LftVar.map_ofOpt_inj] at hαs
      subst hαs
      obtain rfl := hd.unique hd₁
      obtain ⟨hn, -⟩ := TypeDecl.mem_fieldTypes_nil hfm
      obtain rfl : n = 0 := by omega
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hfm
      obtain ⟨t, ht, hl⟩ := ih k hk hm g hg
      exact ⟨t, .cons rfl (List.getElem_mem _) ht, hl⟩
  case fnPtr =>
      intros; rename_i hv₀ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g hg
      exact (Ty.CovViewF.of_replaceDead_fnPtr hv₀ hg).elim
  case symbolicElim =>
      intros; rename_i hne hm _ _
      exact absurd hm hne
  case symbolicSubtype =>
      intros; rename_i he₀ _ _ _ _ _ g hg
      subst he₀
      exact hg.inv.elim
  case ifThenElse =>
      intros; rename_i he₀ he₁ _ _ ih₀ ih₁ hm g hg
      subst he₀ he₁
      rcases hg.inv with hg | hg
      · obtain ⟨t, ht, hl⟩ := ih₀ hm g hg
        exact ⟨t, .ifThenElseLeft rfl ht, hl⟩
      · obtain ⟨t, ht, hl⟩ := ih₁ hm g hg
        exact ⟨t, .ifThenElseRight rfl ht, hl⟩
  case variants =>
      intros; rename_i he₀ he₁ _ _ _ _ _ _ hnone hlenυ _ _ _ _ ih hm g hg
      subst he₀ he₁
      obtain ⟨υs, hV, υ, hυ, hg⟩ := hg.inv
      obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hV
      obtain ⟨υs', hn'⟩ := Option.ne_none_iff_exists'.mp (hnone n (by rw [hn]; simp))
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
      have hk' : k < υs'.length := hlenυ n υs υs' ⟨hn, hn'⟩ ▸ hk
      obtain ⟨t, ht, hl⟩ := ih n υs υs' ⟨hn, hn'⟩ k hk hk' hm g hg
      exact ⟨t, .variants rfl (Variants.lookup_mem hn') (List.getElem_mem _) ht, hl⟩
  case consVariants =>
      intros; rename_i he₀ he₁ _ _ hn _ _ g hg
      subst he₀ he₁
      obtain ⟨υ, hυ, hg⟩ := hg.inv
      exact ⟨g, .variants rfl (Variants.lookup_mem hn) hυ hg, .reflOld rfl⟩
  case variantsCons =>
      intros; rename_i he₀ he₁ _ _ _ _ hn hnone _ _ ih hm g hg
      subst he₀ he₁
      obtain ⟨υs₀, hV, υ, hυ, hg⟩ := hg.inv
      obtain ⟨n₀, hn₀⟩ := Variants.exists_lookup_of_mem hV
      obtain rfl : n₀ = _ := by
        by_contra hne
        rw [hnone n₀ hne] at hn₀
        cases hn₀
      rw [hn] at hn₀
      cases hn₀
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
      obtain ⟨t, ht, hl⟩ := ih k hk hm g hg
      exact ⟨t, .cons rfl (List.getElem_mem _) ht, hl⟩
  case variantsAdt =>
      intros; rename_i T T_d αs' _ τs' _ _ he₀ he₁ hd _ _ _ _ _ hex hσ hlen _ ih hm g hg
      subst he₀ he₁ hσ
      obtain ⟨υs, hV, υ, hυ, hg⟩ := hg.inv
      obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hV
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
      have hk' : k < (T_d.ctor n).fields.length := hlen n υs hn ▸ hk
      have hkf : k < (T_d.fieldTypes n αs' τs').length := by
        simpa [TypeDecl.fieldTypes, Constructor.types] using hk'
      obtain ⟨t, ht, hl⟩ := ih n υs hn k hk hk' hm g hg
      refine ⟨t, .adt rfl hd (hex n υs hn) ?_ ht, hl⟩
      rw [← TypeDecl.getElem_fieldTypes hkf hk']
      exact List.getElem_mem _
  case sharedShrLoanLeft =>
      intros; rename_i hsh _ _ _ _ hm _ _
      exact absurd (hsh.symm.trans hm) (by decide)
  case sharedBot =>
      intros; rename_i hsh _ _ _ hm _ _
      exact absurd (hsh.symm.trans hm) (by decide)
  case sharedMutBorrowDeadRight =>
      intros; rename_i hsh _ _ _ _ hm _ _
      exact absurd (hsh.symm.trans hm) (by decide)
  case sharedShrBorrowDeadRight =>
      intros; rename_i hsh _ _ _ _ hm _ _
      exact absurd (hsh.symm.trans hm) (by decide)
  case sharedMutLoanRight =>
      intros; rename_i hsh _ _ _ _ hm _ _
      exact absurd (hsh.symm.trans hm) (by decide)
  case sharedResLoan =>
      intros; rename_i hsh _ _ _ _ _ _ _ _ _ hm _ _
      exact absurd (hsh.symm.trans hm) (by decide)
  case sharedResLoanActivate =>
      intros; rename_i hsh _ _ _ _ _ hm _ _
      exact absurd (hsh.symm.trans hm) (by decide)
  case covariant =>
      intros; rename_i ih hm _ g hg
      exact ih hm g hg
  case contravariant =>
      intros; rename_i _ _ hp _ _
      rcases hp with hp | hp
      · cases hp
      · cases hp
  case invariant =>
      intros; rename_i ih _ hm _ g hg
      exact ih hm g hg
  case fSubtype => intros; trivial
  case fVariants => intros; trivial
  case fVar => intros; trivial
  case fBox => intros; trivial
  case fTuple => intros; trivial
  case fLit => intros; trivial
  case fMutBorrow => intros; trivial
  case fShrBorrow => intros; trivial
  case fMutLoan => intros; trivial
  case fShrLoan => intros; trivial
  case fResBorrow => intros; trivial
  case fResLoan => intros; trivial
  case fAdt => intros; trivial
  case fCons => intros; trivial
  case fStruct => intros; trivial
  case fBot => intros; trivial
  case fFnPtr => intros; trivial
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial

/-- **Covariant views along `fnptr`-mode subtyping.** Every covariant view `g` of the
    source of an `fnptr` subtyping has a covariant view `t ≤ g` in the target. -/
theorem SubtypeM.fnptr_covViewF {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {Γ : LftCtx}
    {Α : LftSet} {τ τ' : Ty} (h : SubtypeM D Δ Γ Α .fnptr τ τ') {g : Option Lifetime}
    (hg : Ty.CovViewF D τ g) : ∃ t, Ty.CovViewF D τ' t ∧ LftLe Γ t g :=
  subtypeBlock_fnptr_covViewF hD h rfl g hg

/-! ### Covariant views of live types -/

/-- **The covariant views of an instantiated declared type** satisfy a property `Φ` when the
    lifetime arguments do and the covariant views of the type arguments do. -/
theorem Ty.CovViewF.substDecl_forall {D : DeclCtx} (hD : D.WellFormed) {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Ty} {Φ : Option Lifetime → Prop}
    (hlft : ∀ l (hl : l < T_d.lifetimes.length), Φ (T_d.lftArg αs (T_d.lifetimes[l]).name))
    (hargs : ∀ j (hj : j < T_d.typeVars.length) g, Ty.CovViewF D (tyD T_d τs j hj) g → Φ g)
    {x : Ty} {g : Option Lifetime} (h : Ty.CovViewF D x g) :
    ∀ {f : Ty}, f.substDecl T_d (αs.map LftVar.ofOpt) τs = x →
      WfDeclTy D .covariant T_d f → Φ g := by
  have hvar : ∀ {a : String}, WfDeclTy D .covariant T_d (.var a) → ∀ {g : Option Lifetime},
      Ty.CovViewF D ((Ty.var a).substDecl T_d (αs.map LftVar.ofOpt) τs) g → Φ g := by
    intro a hv g hg
    obtain ⟨i, hi, -, -, hsub⟩ := WfDeclTy.var_tyDF hv
    rw [hsub] at hg
    exact hargs i hi g hg
  induction h with
  | @mutBorrow x α τ_p τ_c hx =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .mutBorrow hx)
      | mutBorrow α₀ fp fc =>
          obtain ⟨i, hi, hα, -, -⟩ := hv.mutBorrow_inv
          subst hα hx
          simp only [Ty.substDecl, Ty.mutBorrow.injEq] at hf
          obtain ⟨hαt, -, -⟩ := hf
          rw [substLftVar_nameMF] at hαt
          obtain rfl := LftVar.ofOpt_inj.mp hαt
          exact hlft i hi
      | lit _ | tuple _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _ | resBorrow _ _ _ _
      | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
      | symbolic _ _ | ifThenElse _ _ _ | variants _ _ _ =>
          subst hx
          simp [Ty.substDecl] at hf
  | @mutBorrowCurrent x α g τ_p τ_c hx hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .mutBorrowCurrent hx hc)
      | mutBorrow α₀ fp fc =>
          obtain ⟨-, -, -, -, hgc⟩ := hv.mutBorrow_inv
          subst hx
          simp only [Ty.substDecl, Ty.mutBorrow.injEq] at hf
          exact ih hf.2.2 hgc
      | lit _ | tuple _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _ | resBorrow _ _ _ _
      | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
      | symbolic _ _ | ifThenElse _ _ _ | variants _ _ _ =>
          subst hx
          simp [Ty.substDecl] at hf
  | @resBorrow x α β τ_p τ_f hx =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .resBorrow hx)
      | resBorrow α₀ fp β₀ ff =>
          obtain ⟨-, -, j, hj, -, hβ, -, -, -, -⟩ := hv.resBorrow_invTF
          subst hβ hx
          simp only [Ty.substDecl, Ty.resBorrow.injEq] at hf
          obtain ⟨-, -, hβt, -⟩ := hf
          rw [substLftVar_nameF'] at hβt
          obtain rfl := LftVar.ofOpt_inj.mp hβt
          exact hlft j hj
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
      | symbolic _ _ | ifThenElse _ _ _ | variants _ _ _ =>
          subst hx
          simp [Ty.substDecl] at hf
  | @resBorrowPromise x α β g τ_p τ_f hx hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .resBorrowPromise hx hc)
      | resBorrow α₀ fp β₀ ff =>
          obtain ⟨-, -, -, -, -, -, -, -, hfp, -⟩ := hv.resBorrow_invTF
          subst hx
          simp only [Ty.substDecl, Ty.resBorrow.injEq] at hf
          exact ih hf.2.1 hfp
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
      | symbolic _ _ | ifThenElse _ _ _ | variants _ _ _ =>
          subst hx
          simp [Ty.substDecl] at hf
  | @mutLoan x α g τ hx hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .mutLoan hx hc)
      | mutLoan α₀ f₀ =>
          obtain ⟨-, -, -, -, hg⟩ := hv.mutLoan_inv
          subst hx
          simp only [Ty.substDecl, Ty.mutLoan.injEq] at hf
          exact ih hf.2 hg
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | shrLoan _ _ | resBorrow _ _ _ _
      | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
      | symbolic _ _ | ifThenElse _ _ _ | variants _ _ _ =>
          subst hx
          simp [Ty.substDecl] at hf
  | @shrLoan x α g τ hx hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .shrLoan hx hc)
      | shrLoan α₀ f₀ =>
          subst hx
          simp only [Ty.substDecl, Ty.shrLoan.injEq] at hf
          exact ih hf.2 hv.shrLoan_inv
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | resBorrow _ _ _ _
      | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
      | symbolic _ _ | ifThenElse _ _ _ | variants _ _ _ =>
          subst hx
          simp [Ty.substDecl] at hf
  | @resLoan x α β g τ_p τ_c τ_f hx hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .resLoan hx hc)
      | resLoan α₀ fp fc β₀ ff =>
          obtain ⟨-, -, -, -, -, -, -, -, -, hfc, -⟩ := hv.resLoan_invTF
          subst hx
          simp only [Ty.substDecl, Ty.resLoan.injEq] at hf
          exact ih hf.2.2.1 hfc
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
      | symbolic _ _ | ifThenElse _ _ _ | variants _ _ _ =>
          subst hx
          simp [Ty.substDecl] at hf
  | @resLoanFuture x α β g τ_p τ_c τ_f hx hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .resLoanFuture hx hc)
      | resLoan α₀ fp fc β₀ ff =>
          obtain ⟨-, -, -, -, -, -, -, -, -, -, hff⟩ := hv.resLoan_invTF
          subst hx
          simp only [Ty.substDecl, Ty.resLoan.injEq] at hf
          exact ih hf.2.2.2.2 hff
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _ | fnPtr _ _ _ _
      | symbolic _ _ | ifThenElse _ _ _ | variants _ _ _ =>
          subst hx
          simp [Ty.substDecl] at hf
  | @box x g τ hx hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .box hx hc)
      | box f₀ =>
          subst hx
          simp only [Ty.substDecl, Ty.box.injEq] at hf
          exact ih hf hv.box_inv
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | adt _ _ _ | cons _ _ _ _ | bot _
      | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ | variants _ _ _ =>
          subst hx
          simp [Ty.substDecl] at hf
  | @tuple x g τs τ hx hm hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .tuple hx hm hc)
      | tuple fs =>
          subst hx
          simp only [Ty.substDecl, Ty.tuple.injEq] at hf
          subst hf
          obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hm
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hF
          exact ih rfl (hv.tuple_inv k hk)
      | lit _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _
      | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ | variants _ _ _ =>
          subst hx
          simp [Ty.substDecl] at hf
  | @cons x g U n τs υs υ hx hm hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .cons hx hm hc)
      | cons U₀ n₀ us fs =>
          subst hx
          simp only [Ty.substDecl, Ty.cons.injEq] at hf
          obtain ⟨rfl, rfl, -, rfl⟩ := hf
          obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hm
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hF
          exact ih rfl (hv.cons_inv.2 k hk)
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | bot _
      | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ | variants _ _ _ =>
          subst hx
          simp [Ty.substDecl] at hf
  | @ifThenElseLeft x g s τ₀ τ₁ hx hc _ =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .ifThenElseLeft hx hc)
      | ifThenElse _ _ _ => exact absurd hv WfDeclTy.not_ifThenElseF
      | variants _ _ _ => exact absurd hv WfDeclTy.not_variantsF
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _
      | fnPtr _ _ _ _ | symbolic _ _ =>
          subst hx
          simp [Ty.substDecl] at hf
  | @ifThenElseRight x g s τ₀ τ₁ hx hc _ =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .ifThenElseRight hx hc)
      | ifThenElse _ _ _ => exact absurd hv WfDeclTy.not_ifThenElseF
      | variants _ _ _ => exact absurd hv WfDeclTy.not_variantsF
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _
      | fnPtr _ _ _ _ | symbolic _ _ =>
          subst hx
          simp [Ty.substDecl] at hf
  | @adt x g U U_d βt τt n fx hx hd hex hm hc ih =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .adt hx hd hex hm hc)
      | adt U₀ cs₀ υs₀ =>
          subst hx
          have hU : U₀ = U := by
            simp only [Ty.substDecl, Ty.adt.injEq] at hf
            exact hf.1
          subst hU
          obtain ⟨βs₀, rfl, hsub, hfield⟩ := WfDeclTy.adt_fieldF hD hv hd hex
          rw [hsub] at hf
          simp only [Ty.adt.injEq, LftVar.map_ofOpt_inj] at hf
          obtain ⟨-, rfl, rfl⟩ := hf
          obtain ⟨F, hF, rfl, -⟩ := hfield αs τs fx hm
          exact ih rfl hF
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | cons _ _ _ _ | bot _
      | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ | variants _ _ _ =>
          subst hx
          simp [Ty.substDecl] at hf
  | @variants x g U τt V υs υ hx hV hm hc _ =>
      intro f hf hv
      cases f with
      | var a => exact hvar hv (hf ▸ .variants hx hV hm hc)
      | variants _ _ _ => exact absurd hv WfDeclTy.not_variantsF
      | lit _ | tuple _ | mutBorrow _ _ _ | shrBorrow _ _ | mutLoan _ _ | shrLoan _ _
      | resBorrow _ _ _ _ | resLoan _ _ _ _ _ | box _ | adt _ _ _ | cons _ _ _ _ | bot _
      | fnPtr _ _ _ _ | symbolic _ _ | ifThenElse _ _ _ =>
          subst hx
          simp [Ty.substDecl] at hf

/-- **The covariant views of a well-formed type with all its lifetimes live are live.** -/
theorem Ty.CovViewF.live {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ (τ : Ty), τ.WellFormed D Δ → τ.LiveLifetimes Γ → ∀ {g : Option Lifetime},
      Ty.CovViewF D τ g → ∃ x, g = some x ∧ LftLive Γ x := by
  have hnv : ∀ {α : Option LftVar} {g : Option Lifetime}, LftLiveOptV Γ α →
      α = LftVar.ofOpt g → ∃ x, g = some x ∧ LftLive Γ x := by
    intro α g hα he
    subst he
    rcases g with _ | x
    · simp [LftLiveOptV, LftVar.ofOpt, LftVar.toFree?, LftLiveOpt] at hα
    · exact ⟨x, rfl, by simpa [LftLiveOptV, LftVar.ofOpt, LftVar.toFree?, LftLiveOpt, LftLive] using hα⟩
  intro τ
  induction τ using Ty.induct with
  | lit _ => intro _ _ g hg; exact hg.inv.elim
  | var _ => intro _ _ g hg; exact hg.inv.elim
  | mutBorrow α τ_p τ_c _ ihc =>
      intro hw hl g hg
      rw [Ty.WellFormed.mutBorrow_iff] at hw
      rw [Ty.LiveLifetimes_mutBorrow] at hl
      rcases hg.inv with he | hg
      · exact hnv hl.1 he
      · exact ihc hw.2.2.1 hl.2.2 hg
  | mutLoan α τ ih =>
      intro hw hl g hg
      rw [Ty.WellFormed.mutLoan_iff] at hw
      rw [Ty.LiveLifetimes_mutLoan] at hl
      exact ih hw.1 hl.2 hg.inv
  | shrBorrow _ _ _ => intro _ _ g hg; exact hg.inv.elim
  | shrLoan α τ ih =>
      intro hw hl g hg
      rw [Ty.WellFormed.shrLoan_iff] at hw
      rw [Ty.LiveLifetimes_shrLoan] at hl
      exact ih hw.1 hl.2 hg.inv
  | resBorrow α τ_p β τ_f ihp _ =>
      intro hw hl g hg
      rw [Ty.WellFormed.resBorrow_iff] at hw
      rw [Ty.LiveLifetimes_resBorrow] at hl
      rcases hg.inv with he | hg
      · exact hnv hl.2.1 he
      · exact ihp hw.2.1 hl.2.2.1 hg
  | resLoan α τ_p τ_c β τ_f _ ihc ihf =>
      intro hw hl g hg
      rw [Ty.WellFormed.resLoan_iff] at hw
      rw [Ty.LiveLifetimes_resLoan] at hl
      rcases hg.inv with hg | hg
      · exact ihc hw.2.2.2.1 hl.2.2.2.1 hg
      · exact ihf hw.2.2.2.2.1 hl.2.2.2.2 hg
  | box τ ih =>
      intro hw hl g hg
      rw [Ty.WellFormed.box_iff] at hw
      rw [Ty.LiveLifetimes_box] at hl
      exact ih hw hl hg.inv
  | tuple τs ih =>
      intro hw hl g hg
      rw [Ty.WellFormed.tuple_iff] at hw
      rw [Ty.LiveLifetimes_tuple] at hl
      obtain ⟨τ, hτ, hg⟩ := hg.inv
      exact ih τ hτ (hw τ hτ) (hl τ hτ) hg
  | adt T lts τs ih =>
      intro hw hl g hg
      obtain ⟨αs, T_d, n, f, rfl, hd, hex, hf, hg⟩ := hg.inv
      obtain ⟨⟨T_d₁, hd₁, hlenα, hlenτ⟩, hwτs, -⟩ := Ty.WellFormed.adt_iff.mp hw
      obtain rfl := hd.unique hd₁
      rw [Ty.LiveLifetimes_adt] at hl
      obtain ⟨hn, F, hF, rfl⟩ := TypeDecl.mem_fieldTypes_nil hf
      have hcons := hD.consistent hd
      simp only [List.length_map] at hlenα
      refine Ty.CovViewF.substDecl_forall (Φ := fun g => ∃ x, g = some x ∧ LftLive Γ x) hD
        (fun l hl' => ?_) (fun j hj g hg => ?_) hg rfl
        (hD.ctor_wfDeclTy hd n hex hF)
      · rw [TypeDecl.lftArg_getElem hcons.2.2.2.2.1 hl',
          List.getElem?_eq_getElem (show l < αs.length by omega), Option.getD_some]
        exact hnv (hl.1 _ (List.mem_map_of_mem (List.getElem_mem _))) rfl
      · simp only [tyD, TypeDecl.tyArg_getElem hcons.2.2.2.2.2.1 hj,
          List.getElem?_eq_getElem (show j < τs.length by omega), Option.getD_some] at hg
        exact ih _ (List.getElem_mem _) (hwτs _ (List.getElem_mem _))
          (hl.2 _ (List.getElem_mem _)) hg
  | cons T n τs υs _ ihυ =>
      intro hw hl g hg
      obtain ⟨-, -, hwυ⟩ := Ty.WellFormed.cons_iff.mp hw
      rw [Ty.LiveLifetimes_cons] at hl
      obtain ⟨υ, hυ, hg⟩ := hg.inv
      exact ihυ υ hυ (hwυ υ hυ) (hl υ hυ) hg
  | bot _ _ => intro _ _ g hg; exact hg.inv.elim
  | fnPtr _ _ _ _ _ _ => intro _ _ g hg; exact hg.inv.elim
  | symbolic _ _ => intro _ _ g hg; exact hg.inv.elim
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro hw hl g hg
      rw [Ty.WellFormed.ifThenElse_iff] at hw
      rw [Ty.LiveLifetimes_ifThenElse] at hl
      rcases hg.inv with hg | hg
      · exact ih₀ hw.2.1 hl.1 hg
      · exact ih₁ hw.2.2 hl.2 hg
  | variants T τs V _ ihV =>
      intro hw hl g hg
      obtain ⟨-, hwυ⟩ := Ty.WellFormed.variants_inv hw
      rw [Ty.LiveLifetimes_variants] at hl
      obtain ⟨υs, hV, υ, hυ, hg⟩ := hg.inv
      obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hV
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
      exact ihV υs hV _ (List.getElem_mem hk) (hwυ n υs hn k hk) (hl υs hV _ (List.getElem_mem hk)) hg

/-! ### No view `γ` or `∅` below an all-live type -/
/-- **No covariant view `γ` or `∅` below an all-live type.** In `Γ.freshBelow γ`, a type
    `fnptr`-below a well-formed type whose lifetimes are all live in `Γ` has no covariant view
    `γ` or `∅`. -/
theorem SubtypeM.fnptr_covViewF_live {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ : LftCtx} {γ : Lifetime} (hγ : γ ∉ Γ.live) {Α : LftSet} {τ τ' : Ty}
    (h : SubtypeM D Δ (Γ.freshBelow γ) Α .fnptr τ τ') (hw : τ'.WellFormed D Δ)
    (hl : τ'.LiveLifetimes Γ) {g : Option Lifetime} (hg : Ty.CovViewF D τ g)
    (hgγ : g = none ∨ g = some γ) : False := by
  obtain ⟨t, ht, hle⟩ := h.fnptr_covViewF hD hg
  obtain ⟨x, rfl, hx⟩ := Ty.CovViewF.live hD τ' hw hl ht
  exact LftLe.freshBelow_live_not_le hγ hx hgγ hle

end BorrowCheck.BC

end
