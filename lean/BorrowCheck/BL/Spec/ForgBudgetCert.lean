module

public import BorrowCheck.BL.Spec.ForgBudget
public import BorrowCheck.BL.Spec.ForgDeriv

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! The certificate of forgettability of an argument (`ForgCert`, least, independent of any candidate): droppable
    in the order, later, or a forgettable type read at an interpretation whose forget-marked variables are certified.
    `ArgN`: a certified argument complete in every future whose dues at budget `n` are paid. A declaration read at an
    instance (`declI`: its lifetimes through `declLft`, its type variables through `declShp` / `declTy`), and the step
    of the budget at a declared type (`fieldPay_succ`): the dues of an instance at `n + 1` are paid once its fields'
    forgettability pays at `n`. -/

namespace BorrowCheck.BL.Sound

open BorrowCheck.BC BorrowCheck.BL.FromBC Share
open Worlds (dead)

variable [Adts] {W A : Type} [Worlds W A]

/-- **The certificate of forgettability.** -/
inductive ForgCert (D : DeclCtx) : W → Sh A → Prop
  | actual {w : W} {x : Sh A} : x.Droppable w → ForgCert D w x
  | future {w v : W} {x : Sh A} : ForgCert D w x → w ≤ v → ForgCert D v x
  | typed {w : W} {Δ : TyVarCtx} {Γ : LftCtx} {τ : Ty} {ι : Interp A} : Forgettable D Δ Γ ∅ false τ →
      τ.WellFormed D Δ → Δ.names.Finite → ReadsOn ι.args → Models ι.lft Γ w → (∀ a, TyVarForget Δ a → ForgCert D w (ι.args.ty a)) → ForgCert D w (shareIn ι τ)

/-- An argument at budget `n`: certified, complete and paid at `n` in every future. -/
def ArgN (D : DeclCtx) (R : W → Sh A → Sh A → Prop) (n : Nat) (w : W) (x : Sh A) : Prop :=
  ForgCert D w x ∧ ∀ v, w ≤ v → x.complete (dead v) ∧ PayN (R v) (dead v) n x

theorem PayN.down {R : Sh A → Sh A → Prop} {d : A → Bool} {n m : Nat} {x : Sh A} (h : PayN R d n x) (hm : m ≤ n) :
    PayN R d m x := fun o ho => h o (Share.DueN.mono ho hm)

theorem ArgN.down {D : DeclCtx} {R : W → Sh A → Sh A → Prop} {n m : Nat} {w : W} {x : Sh A} (h : ArgN D R n w x)
    (hm : m ≤ n) : ArgN D R m w x :=
  ⟨h.1, fun v hv => ⟨(h.2 v hv).1, PayN.down (h.2 v hv).2 hm⟩⟩

/-- A declaration read at an instance: lifetimes through `declLft`, type variables through `declShp` / `declTy`. -/
def declI (ι : Interp A) (T_d : TypeDecl) (αs : List (Option Lifetime)) (τs : List Ty) : Interp A where
  lft := declLft T_d (ι.lft none) (αs.map ι.lft)
  sym := fun _ _ => default
  args := (instI ι T_d τs).args

theorem shareIn_declI (ι : Interp A) (T_d : TypeDecl) (αs : List (Option Lifetime)) (τs : List Ty) (υ : Ty) :
    shareR (declLft T_d (ι.lft none) ((αs.map ι.lft ++ ι.argAtoms τs).take
        ((αs.map ι.lft ++ ι.argAtoms τs).length - declCodeLen (ι.argSks τs)))) (declShp T_d (τs.map ι.shapeOf))
      (declCk T_d (ι.argSks τs)) (declCa T_d (ι.argSks τs) (αs.map ι.lft ++ ι.argAtoms τs))
      (declTy T_d (τs.map ι.shapeOf) (τs.map (shareIn ι))) (fun _ _ => default) υ = shareIn (declI ι T_d αs τs) υ := by
  have hdl := (declLfts_app (l := αs.map ι.lft) (argAtoms_length ι τs)).1
  simp only [declLfts] at hdl
  rw [hdl]
  have hck : declCk T_d (ι.argSks τs) = (instI ι T_d τs).args.codeSk := by
    funext a
    simp only [declCk, instI, TyArgs.codeSk, Interp.argSks]
    rcases T_d.tyIdx a with _ | j
    · rfl
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases τs[j]? <;> rfl
  have hca : declCa T_d (ι.argSks τs) (αs.map ι.lft ++ ι.argAtoms τs) = (instI ι T_d τs).args.codeAtoms := by
    funext a
    have hdr : (αs.map ι.lft ++ ι.argAtoms τs).drop
        ((αs.map ι.lft ++ ι.argAtoms τs).length - declCodeLen (ι.argSks τs)) = ι.argAtoms τs := by
      rw [List.length_append, argAtoms_length, Nat.add_sub_cancel, List.length_map, ← List.length_map (f := ι.lft),
        List.drop_left]
    simp only [declCa, instI, TyArgs.codeAtoms, hdr, blocks_argAtoms]
    rcases T_d.tyIdx a with _ | j
    · rfl
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases τs[j]? <;> rfl
  rw [hck, hca]
  rfl

/-- A declaration constructor read at an instance with arbitrary existential witnesses `γs`. -/
def declIEx (ι : Interp A) (T_d : TypeDecl) (C : Constructor) (αs : List (Option Lifetime)) (τs : List Ty)
    (γs : Fin C.exists.length → A) : Interp A where
  lft := declLftExists T_d C (ι.lft none) (αs.map ι.lft) γs
  sym := fun _ _ => default
  args := (instI ι T_d τs).args

theorem shareIn_declIEx (ι : Interp A) (T_d : TypeDecl) (C : Constructor) (αs : List (Option Lifetime))
    (τs : List Ty) (γs : Fin C.exists.length → A) (υ : Ty) :
    shareR (declLftExists T_d C (ι.lft none) ((αs.map ι.lft ++ ι.argAtoms τs).take
        ((αs.map ι.lft ++ ι.argAtoms τs).length - declCodeLen (ι.argSks τs))) γs) (declShp T_d (τs.map ι.shapeOf))
      (declCk T_d (ι.argSks τs)) (declCa T_d (ι.argSks τs) (αs.map ι.lft ++ ι.argAtoms τs))
      (declTy T_d (τs.map ι.shapeOf) (τs.map (shareIn ι))) (fun _ _ => default) υ =
      shareIn (declIEx ι T_d C αs τs γs) υ := by
  have hdl := (declLfts_app (l := αs.map ι.lft) (argAtoms_length ι τs)).1
  simp only [declLfts] at hdl
  rw [hdl]
  have hck : declCk T_d (ι.argSks τs) = (instI ι T_d τs).args.codeSk := by
    funext a
    simp only [declCk, instI, TyArgs.codeSk, Interp.argSks]
    rcases T_d.tyIdx a with _ | j
    · rfl
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases τs[j]? <;> rfl
  have hca : declCa T_d (ι.argSks τs) (αs.map ι.lft ++ ι.argAtoms τs) = (instI ι T_d τs).args.codeAtoms := by
    funext a
    have hdr : (αs.map ι.lft ++ ι.argAtoms τs).drop
        ((αs.map ι.lft ++ ι.argAtoms τs).length - declCodeLen (ι.argSks τs)) = ι.argAtoms τs := by
      rw [List.length_append, argAtoms_length, Nat.add_sub_cancel, List.length_map, ← List.length_map (f := ι.lft),
        List.drop_left]
    simp only [declCa, instI, TyArgs.codeAtoms, hdr, blocks_argAtoms]
    rcases T_d.tyIdx a with _ | j
    · rfl
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases τs[j]? <;> rfl
  rw [hck, hca]
  rfl

theorem declI_ty_forget {D : DeclCtx} (hD : D.WellFormed) {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d)
    {ι : Interp A} {αs : List (Option Lifetime)} {τs : List Ty} (hlτ : T_d.typeVars.length = τs.length) {a : String}
    (ha : TyVarForget T_d.tyVarCtx a) :
    ∃ j, ∃ hj : j < τs.length, T_d.varIsForget j = true ∧ (declI ι T_d αs τs).args.ty a = shareIn ι τs[j] := by
  have hnd := (hD.lookup_nodup hd).2
  simp only [TyVarForget, TypeDecl.tyVarCtx, Set.mem_ofPred_eq] at ha
  obtain ⟨i, hi, hf, he⟩ := ha
  simp only [TyVarConstraint.mk.injEq, and_true] at he
  subst he
  have hi' : i < τs.length := hlτ ▸ hi
  refine ⟨i, hi', hf, ?_⟩
  simp only [declI, instI, declTy, tyIdx_self hnd hi]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']

/-- **The step of the budget at a declared type**, for any notion of argument closed under lowering the budget: the dues of an instance at budget `n + 1` are paid once
    forgettable fields pay at `n` under arguments at `n` — the declaration's own field derivations
    (`WfForgettable`) read at `declI`, whose lifetime context is modelled by `models_decl`. -/
theorem fieldPay_succ_of {D : DeclCtx} [AdtsDecls D] (hD : D.WellFormed) {R : W → Sh A → Sh A → Prop} {n : Nat}
    (Ar : Nat → W → Sh A → Prop) (hdn : ∀ n w x, Ar (n + 1) w x → Ar n w x)
    (FS : ∀ (Δ' : TyVarCtx) (Γ' : LftCtx) (φ : Ty) (ι' : Interp A) (w' : W), Forgettable D Δ' Γ' ∅ false φ →
      φ.WellFormed D Δ' → Δ'.names.Finite → ReadsOn ι'.args → Models ι'.lft Γ' w' → (∀ a, TyVarForget Δ' a → Ar n w' (ι'.args.ty a)) →
      ∀ v, w' ≤ v → PayN (R v) (dead v) n (shareIn ι' φ))
    {Γ : LftCtx} {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Ty} {ι : Interp A} {w : W}
    (hd : D.HasTypeDecl T T_d) (hlτ : T_d.typeVars.length = τs.length) (hl : AdtLftForgettable D Γ T αs)
    (hm : Models ι.lft Γ w) {Δ : TyVarCtx} (hfin : Δ.names.Finite) (hR : ReadsOn ι.args)
    (hτ : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hargs : ∀ j (hj : j < τs.length), T_d.varIsForget j = true → Ar (n + 1) w (shareIn ι τs[j])) :
    ∀ v, w ≤ v → PayN (R v) (dead v) (n + 1) (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs)) := by
  intro v hv o ho
  obtain ⟨hc, -, -, -, -, hF, -, -⟩ := hD.typeDecl hd
  have hA : ∀ a, TyVarForget T_d.tyVarCtx a → Ar n w ((instI ι T_d τs).args.ty a) := fun a ha => by
    obtain ⟨j, hj, hf, he⟩ := declI_ty_forget (αs := αs) hD hd hlτ ha
    change Ar n w ((declI ι T_d αs τs).args.ty a)
    rw [he]; exact hdn _ _ _ (hargs j hj hf)
  rw [shareIn_adt'] at ho
  cases ho with
  | @nom _ _ _ _ _ alt γs σ _ ha hσ hdue =>
    rw [unfoldEx_shareIn_adt hd] at ha
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 ha
    have hk' : k < T_d.constructors.length := by simpa [declAltsEx] using hk
    have hctor : T_d.constructors[k] = T_d.ctor k := by simp [TypeDecl.ctor, List.getElem?_eq_getElem hk']
    have heq := declAltsEx_getElem T_d (τs.map ι.shapeOf) (ι.argSks τs) (ι.lft none)
      (αs.map ι.lft ++ ι.argAtoms τs) (τs.map (shareIn ι)) hk'
    have hstep : ∀ (alt' : NomAlt A BCLeaf Shape)
        (e : alt' = (declAltsEx T_d (τs.map ι.shapeOf) (ι.argSks τs) (ι.lft none)
          (αs.map ι.lft ++ ι.argAtoms τs) (τs.map (shareIn ι)))[k]'hk)
        (γs : Fin alt'.exCount → A), σ ∈ alt'.inst γs → R v o.1 o.2 := by
      intro alt' e γs hmem
      rw [heq] at e; subst e
      rw [declAltsEx_inst T_d (τs.map ι.shapeOf) (ι.argSks τs) (ι.lft none)
        (αs.map ι.lft ++ ι.argAtoms τs) (τs.map (shareIn ι)) hk' γs] at hmem
      obtain ⟨υ, hυ, rfl⟩ := List.mem_map.1 hmem
      have hgo : ∀ (C : Constructor) (eC : C = T_d.ctor k) (γs : Fin C.exists.length → A)
          (hυ' : υ ∈ C.types),
          (shareR (declLftExists T_d C (ι.lft none) ((αs.map ι.lft ++ ι.argAtoms τs).take
              ((αs.map ι.lft ++ ι.argAtoms τs).length - declCodeLen (ι.argSks τs))) γs)
            (declShp T_d (τs.map ι.shapeOf)) (declCk T_d (ι.argSks τs))
            (declCa T_d (ι.argSks τs) (αs.map ι.lft ++ ι.argAtoms τs))
            (declTy T_d (τs.map ι.shapeOf) (τs.map (shareIn ι))) (fun _ _ => default) υ).DueN (dead v) n o →
          R v o.1 o.2 := by
        rintro C rfl γs hυ' hdue'
        rw [shareIn_declIEx] at hdue'
        have hder := hF.types hk' hυ'
        have hmd := models_declEx hc γs hd hm hl
        have hD' : Adts.decls.WellFormed := AdtsDecls.decls_eq (D := D) ▸ hD
        exact FS _ _ _ (declIEx ι T_d (T_d.ctor k) αs τs γs) w hder (hD.ctor_wellFormed hd k hυ')
          (List.finite_toSet _) (readsOn_instI hD' hfin hR fun τ h => AdtsDecls.decls_eq (D := D) ▸ hτ τ h)
          hmd hA v hv o hdue'
      exact hgo T_d.constructors[k] hctor γs hυ hdue
    exact hstep _ rfl γs hσ

theorem fieldPay_succ {D : DeclCtx} [AdtsDecls D] (hD : D.WellFormed) {R : W → Sh A → Sh A → Prop} {n : Nat}
    (FS : ∀ (Δ' : TyVarCtx) (Γ' : LftCtx) (φ : Ty) (ι' : Interp A) (w' : W), Forgettable D Δ' Γ' ∅ false φ →
      φ.WellFormed D Δ' → Δ'.names.Finite → ReadsOn ι'.args → Models ι'.lft Γ' w' → (∀ a, TyVarForget Δ' a → ArgN D R n w' (ι'.args.ty a)) →
      ∀ v, w' ≤ v → PayN (R v) (dead v) n (shareIn ι' φ))
    {Γ : LftCtx} {T : String} {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Ty} {ι : Interp A} {w : W}
    (hd : D.HasTypeDecl T T_d) (hlτ : T_d.typeVars.length = τs.length) (hl : AdtLftForgettable D Γ T αs)
    (hm : Models ι.lft Γ w) {Δ : TyVarCtx} (hfin : Δ.names.Finite) (hR : ReadsOn ι.args)
    (hτ : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hargs : ∀ j (hj : j < τs.length), T_d.varIsForget j = true → ArgN D R (n + 1) w (shareIn ι τs[j])) :
    ∀ v, w ≤ v → PayN (R v) (dead v) (n + 1) (shareIn ι (.adt T (αs.map LftVar.ofOpt) τs)) :=
  fieldPay_succ_of hD (fun n w x => ArgN D R n w x) (fun _ _ _ h => h.down (Nat.le_succ _)) FS hd hlτ hl hm hfin hR hτ
    hargs

end BorrowCheck.BL.Sound
