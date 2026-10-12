/-
  BorrowCheck.BC.Proofs.DeepTF.Header — the ADT header data of the deep
  substitution transport (`DeepTF/SubstDeclTrans.lean`).

  `SubstHdrD … G` relates two instantiations `(αs, τs)` and `(αs', τs')` of a
  declaration `T_d`. It carries, at every binder `j`, the four one-sided shared
  compositions of the type arguments, and — for the binders with `G j = true` —
  the four one-sided regular ones. A header built from `Subtype-Adt` has `G` true
  everywhere; one built from `SharedSubtype-Adt` has `G` false everywhere, since
  its type arguments are only related by shared subtyping.

  The declared types the regular transport walks down are bundled with a
  *guard* (`WfDeclTyG`: every type variable of the type has `G`); those the
  shared transport walks down need none (`WfDeclTyS`), since shared subtyping
  stays shared inside function pointers and ADT arguments. Inversions keep the
  guards, including through ADT unfolding (`Value.tyvars_substDecl`).
-/
module

public import BorrowCheck.BC.Proofs.DeepTF.Variance

@[expose] public section

namespace BorrowCheck.BC

/-- The instantiated `j`-th type argument of `T_d`. -/
def tyDDTF (T_d : TypeDecl) (τs : List Value) (j : Nat)
    (hj : j < T_d.typeVars.length) : Value :=
  (T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)

/-- Header data relating two instantiations of `T_d`, for the deep forms. -/
structure SubstHdrD (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value) (G : Nat → Bool) : Prop where
  wf : SubstWfOk D T_d Δ τs τs'
  lft : ∀ l (hl : l < T_d.lifetimes.length),
    LftComp Γ (T_d.lifetimes[l]).variance
      (T_d.lftArg αs (T_d.lifetimes[l]).name)
      (T_d.lftArg αs' (T_d.lifetimes[l]).name)
  post : ∀ j (hj : j < T_d.typeVars.length), G j = true →
    .covariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      SubtypeDTF D Δ Γ' Α w (tyDDTF T_d τs j hj) →
      SubtypeDTF D Δ Γ' Α w (tyDDTF T_d τs' j hj)
  postRev : ∀ j (hj : j < T_d.typeVars.length), G j = true →
    .contravariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      SubtypeDTF D Δ Γ' Α w (tyDDTF T_d τs' j hj) →
      SubtypeDTF D Δ Γ' Α w (tyDDTF T_d τs j hj)
  pre : ∀ j (hj : j < T_d.typeVars.length), G j = true →
    .covariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      SubtypeDTF D Δ Γ' Α (tyDDTF T_d τs' j hj) w →
      SubtypeDTF D Δ Γ' Α (tyDDTF T_d τs j hj) w
  preRev : ∀ j (hj : j < T_d.typeVars.length), G j = true →
    .contravariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
      SubtypeDTF D Δ Γ' Α (tyDDTF T_d τs j hj) w →
      SubtypeDTF D Δ Γ' Α (tyDDTF T_d τs' j hj) w
  spost : ∀ j (hj : j < T_d.typeVars.length),
    .covariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
      SharedDTF D Δ Γ' w (tyDDTF T_d τs j hj) →
      SharedDTF D Δ Γ' w (tyDDTF T_d τs' j hj)
  spostRev : ∀ j (hj : j < T_d.typeVars.length),
    .contravariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
      SharedDTF D Δ Γ' w (tyDDTF T_d τs' j hj) →
      SharedDTF D Δ Γ' w (tyDDTF T_d τs j hj)
  spre : ∀ j (hj : j < T_d.typeVars.length),
    .covariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
      SharedDTF D Δ Γ' (tyDDTF T_d τs' j hj) w →
      SharedDTF D Δ Γ' (tyDDTF T_d τs j hj) w
  spreRev : ∀ j (hj : j < T_d.typeVars.length),
    .contravariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
      SharedDTF D Δ Γ' (tyDDTF T_d τs j hj) w →
      SharedDTF D Δ Γ' (tyDDTF T_d τs' j hj) w

/-- A declared type walked by the regular transport: every type variable has
    the guard. -/
structure WfDeclTyG (D : DeclCtx) (G : Nat → Bool) (p : Variance) (T_d : TypeDecl)
    (f : Value) : Prop where
  ty : WfDeclTy D false p T_d f
  guard : ∀ j (hj : j < T_d.typeVars.length), (T_d.typeVars[j]).name ∈ f.tyvars → G j = true

/-- A declared type walked by the shared transport. -/
structure WfDeclTyS (D : DeclCtx) (p : Variance) (T_d : TypeDecl) (f : Value) : Prop where
  ty : WfDeclTy D true p T_d f

/-! ### Header projections -/

section Hdr

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
  {αs αs' : List (Option Lifetime)} {τs τs' : List Value} {G : Nat → Bool}

theorem SubstHdrD.lftAt (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G) {Γ' : LftCtx}
    (hΓ : Ctx.Le Γ Γ') {i : Nat} (hi : i < T_d.lifetimes.length) {q : Variance}
    (hq : q ≤ (T_d.lifetimes[i]).variance) :
    LftComp Γ' q (T_d.lftArg αs (T_d.lifetimes[i]).name)
      (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
  LftComp.of_le hq ((hdr.lft i hi).mono hΓ)

theorem SubstHdrD.compat (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G) {g : Value}
    (hg : g.WellFormed D T_d.boundTyVarCtx) :
    Compat D (g.substDecl T_d αs τs) (g.substDecl T_d αs' τs') :=
  Value.compat_substDecl hdr.wf hg (Value.WellFormed.arityOk hg)

theorem SubstHdrD.wfInst (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G) {g : Value}
    (hg : g.WellFormed D T_d.boundTyVarCtx) : (g.substDecl T_d αs τs).WellFormed D Δ :=
  Value.WellFormed.substDecl hdr.wf.decls hdr.wf.len hdr.wf.args hg
    (Value.WellFormed.arityOk hg)

theorem SubstHdrD.wfInst' (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G) {g : Value}
    (hg : g.WellFormed D T_d.boundTyVarCtx) : (g.substDecl T_d αs' τs').WellFormed D Δ :=
  Value.WellFormed.substDecl hdr.wf.decls hdr.wf.len' hdr.wf.args' hg
    (Value.WellFormed.arityOk hg)

/-- The raw regular header premise at a guarded binder. -/
private theorem SubstHdrD.tyV (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G) :
    ∀ j (hj : j < T_d.typeVars.length), G j = true →
      SubtypeVDTF D Δ Γ (T_d.typeVars[j]).variance
        (tyDDTF T_d τs j hj) (tyDDTF T_d τs' j hj) := by
  intro j hj hG
  cases hv : (T_d.typeVars[j]).variance with
  | covariant =>
      exact .covariant (hdr.post j hj hG (by rw [hv]; exact Variance.le_refl)
        (Ctx.Le.refl _) (.refl rfl))
  | contravariant =>
      exact .contravariant (hdr.preRev j hj hG (by rw [hv]; exact Variance.le_refl)
        (Ctx.Le.refl _) (.refl rfl))
  | invariant =>
      exact .invariant
        (hdr.post j hj hG (by rw [hv]; exact Variance.le_invariant) (Ctx.Le.refl _) (.refl rfl))
        (hdr.postRev j hj hG (by rw [hv]; exact Variance.le_invariant) (Ctx.Le.refl _)
          (.refl rfl))

/-- The raw shared header premise. -/
private theorem SubstHdrD.styV (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G) :
    ∀ j (hj : j < T_d.typeVars.length),
      SharedVDTF D Δ Γ (T_d.typeVars[j]).variance
        (tyDDTF T_d τs j hj) (tyDDTF T_d τs' j hj) := by
  intro j hj
  cases hv : (T_d.typeVars[j]).variance with
  | covariant =>
      exact .covariant (hdr.spost j hj (by rw [hv]; exact Variance.le_refl)
        (Ctx.Le.refl _) (.refl rfl))
  | contravariant =>
      exact .contravariant (hdr.spreRev j hj (by rw [hv]; exact Variance.le_refl)
        (Ctx.Le.refl _) (.refl rfl))
  | invariant =>
      exact .invariant
        (hdr.spost j hj (by rw [hv]; exact Variance.le_invariant) (Ctx.Le.refl _) (.refl rfl))
        (hdr.spostRev j hj (by rw [hv]; exact Variance.le_invariant) (Ctx.Le.refl _)
          (.refl rfl))

/-- The header's regular variance transport. -/
theorem SubstHdrD.transport (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G) {Γ' : LftCtx}
    (hΓ : Ctx.Le Γ Γ') {p : Variance} {f : Value} (hf : WfDeclTyG D G p T_d f) :
    SubtypeVDTF D Δ Γ' p (f.substDecl T_d αs τs) (f.substDecl T_d αs' τs') :=
  (hf.ty.variance.substDeclBothD.2 rfl) hdr.wf.shape
    (fun l hl => (hdr.lft l hl).mono hΓ)
    (fun j hj hm => (hdr.tyV j hj (hf.guard j hj hm)).mono hΓ)
    (fun j hj => (hdr.styV j hj).mono hΓ)
    hdr.wf hf.ty.wf hf.ty.arity

/-- The header's shared variance transport. -/
theorem SubstHdrD.stransport (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G) {Γ' : LftCtx}
    (hΓ : Ctx.Le Γ Γ') {p : Variance} {f : Value} (hf : WfDeclTyS D p T_d f) :
    SharedVDTF D Δ Γ' p (f.substDecl T_d αs τs) (f.substDecl T_d αs' τs') :=
  hf.ty.variance.substDeclBothD.1 hdr.wf.shape
    (fun l hl => (hdr.lft l hl).mono hΓ)
    (fun j hj => (hdr.styV j hj).mono hΓ)
    hdr.wf hf.ty.wf hf.ty.arity

/-- The `f = .var a` case of the regular transport. -/
theorem SubstHdrD.varTrans (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G) {Γ' : LftCtx}
    (hΓ : Ctx.Le Γ Γ') {p : Variance} {a : String} (hf : WfDeclTyG D G p T_d (.var a))
    {Α : LftSet} {v w : Value} (d : SubtypeDTF D Δ Γ' Α v w) :
    (.covariant ≤ p → w = (Value.var a).substDecl T_d αs τs →
       SubtypeDTF D Δ Γ' Α v ((Value.var a).substDecl T_d αs' τs')) ∧
    (.contravariant ≤ p → w = (Value.var a).substDecl T_d αs' τs' →
       SubtypeDTF D Δ Γ' Α v ((Value.var a).substDecl T_d αs τs)) ∧
    (.covariant ≤ p → v = (Value.var a).substDecl T_d αs' τs' →
       SubtypeDTF D Δ Γ' Α ((Value.var a).substDecl T_d αs τs) w) ∧
    (.contravariant ≤ p → v = (Value.var a).substDecl T_d αs τs →
       SubtypeDTF D Δ Γ' Α ((Value.var a).substDecl T_d αs' τs') w) := by
  have hguard := hf.guard
  cases hf.ty.variance with
  | @var _ _ _ _ _ i hi heq hname hle =>
      injection heq with ha
      subst ha
      have hG : G i = true := hguard i hi (by simp [Value.tyvars, hname])
      have hsub : ∀ (βs : List (Option Lifetime)) (ρs : List Value),
          (Value.var a).substDecl T_d βs ρs = tyDDTF T_d ρs i hi := by
        intro _ _
        simp only [Value.substDecl, tyDDTF, hname]
      simp only [hsub]
      exact ⟨fun hp he => hdr.post i hi hG (Variance.le_trans hp hle) hΓ (he ▸ d),
        fun hp he => hdr.postRev i hi hG (Variance.le_trans hp hle) hΓ (he ▸ d),
        fun hp he => hdr.pre i hi hG (Variance.le_trans hp hle) hΓ (he ▸ d),
        fun hp he => hdr.preRev i hi hG (Variance.le_trans hp hle) hΓ (he ▸ d)⟩
  | _ => simp only [reduceCtorEq] at *

/-- The `f = .var a` case of the shared transport. -/
theorem SubstHdrD.svarTrans (hdr : SubstHdrD D Δ Γ T_d αs αs' τs τs' G) {Γ' : LftCtx}
    (hΓ : Ctx.Le Γ Γ') {p : Variance} {a : String} (hf : WfDeclTyS D p T_d (.var a))
    {v w : Value} (d : SharedDTF D Δ Γ' v w) :
    (.covariant ≤ p → w = (Value.var a).substDecl T_d αs τs →
       SharedDTF D Δ Γ' v ((Value.var a).substDecl T_d αs' τs')) ∧
    (.contravariant ≤ p → w = (Value.var a).substDecl T_d αs' τs' →
       SharedDTF D Δ Γ' v ((Value.var a).substDecl T_d αs τs)) ∧
    (.covariant ≤ p → v = (Value.var a).substDecl T_d αs' τs' →
       SharedDTF D Δ Γ' ((Value.var a).substDecl T_d αs τs) w) ∧
    (.contravariant ≤ p → v = (Value.var a).substDecl T_d αs τs →
       SharedDTF D Δ Γ' ((Value.var a).substDecl T_d αs' τs') w) := by
  cases hf.ty.variance with
  | @var _ _ _ _ _ i hi heq hname hle =>
      injection heq with ha
      subst ha
      have hsub : ∀ (βs : List (Option Lifetime)) (ρs : List Value),
          (Value.var a).substDecl T_d βs ρs = tyDDTF T_d ρs i hi := by
        intro _ _
        simp only [Value.substDecl, tyDDTF, hname]
      simp only [hsub]
      exact ⟨fun hp he => hdr.spost i hi (Variance.le_trans hp hle) hΓ (he ▸ d),
        fun hp he => hdr.spostRev i hi (Variance.le_trans hp hle) hΓ (he ▸ d),
        fun hp he => hdr.spre i hi (Variance.le_trans hp hle) hΓ (he ▸ d),
        fun hp he => hdr.spreRev i hi (Variance.le_trans hp hle) hΓ (he ▸ d)⟩
  | _ => simp only [reduceCtorEq] at *

end Hdr

/-! ### Guarded inversions -/

section Inv

variable {D : DeclCtx} {G : Nat → Bool} {p : Variance} {T_d : TypeDecl}

/-- A guard is inherited along an inclusion of type variables. -/
private theorem guard_sub {f g : Value} {X : Value → Finset String}
    (hg : X g ⊆ X f)
    (h : ∀ j (hj : j < T_d.typeVars.length), (T_d.typeVars[j]).name ∈ X f → G j = true) :
    ∀ j (hj : j < T_d.typeVars.length), (T_d.typeVars[j]).name ∈ X g → G j = true :=
  fun j hj hm => h j hj (hg hm)

theorem WfDeclTyG.ofTrue {f : Value} (h : WfDeclTy D false p T_d f) :
    WfDeclTyG D (fun _ => true) p T_d f :=
  ⟨h, fun _ _ _ => rfl⟩

theorem WfDeclTyG.box_inv {g : Value} (h : WfDeclTyG D G p T_d (.box g)) :
    WfDeclTyG D G p T_d g :=
  ⟨h.ty.box_inv, guard_sub (X := Value.tyvars) (by simp [Value.tyvars]) h.guard⟩

theorem WfDeclTyG.tuple_inv {gs : List Value} (h : WfDeclTyG D G p T_d (.tuple gs)) :
    ∀ i (hi : i < gs.length), WfDeclTyG D G p T_d gs[i] := fun i hi =>
  ⟨h.ty.tuple_inv i hi,
    guard_sub (X := Value.tyvars) (Value.tyvars_tuple_sub (List.getElem_mem hi)) h.guard⟩

theorem WfDeclTyG.mutBorrow_inv {α : Option Lifetime} {gp gc : Value}
    (h : WfDeclTyG D G p T_d (.mutBorrow α gp gc)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ p ≤ (T_d.lifetimes[i]).variance ∧
        WfDeclTyG D G p T_d gc := by
  obtain ⟨i, hi, hα, hle, hg⟩ := h.ty.mutBorrow_inv
  exact ⟨i, hi, hα, hle, ⟨hg, guard_sub (X := Value.tyvars)
    (by simp [Value.tyvars]) h.guard⟩⟩

theorem WfDeclTyG.mutBorrow_inv_promise {α : Option Lifetime} {gp gc : Value}
    (h : WfDeclTyG D G p T_d (.mutBorrow α gp gc)) : WfDeclTyG D G p.reverse T_d gp :=
  ⟨h.ty.mutBorrow_inv_promise, guard_sub (X := Value.tyvars) (by simp [Value.tyvars]) h.guard⟩

theorem WfDeclTyG.shrBorrow_inv {α : Option Lifetime} {g : Value}
    (h : WfDeclTyG D G p T_d (.shrBorrow α g)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ p ≤ (T_d.lifetimes[i]).variance ∧
        WfDeclTyS D p T_d g := by
  obtain ⟨i, hi, hα, hle, hg⟩ := h.ty.shrBorrow_inv
  exact ⟨i, hi, hα, hle, ⟨hg⟩⟩

theorem WfDeclTyG.mutLoan_inv {α : Option Lifetime} {g : Value}
    (h : WfDeclTyG D G p T_d (.mutLoan α g)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ p.reverse ≤ (T_d.lifetimes[i]).variance ∧
        WfDeclTyG D G p T_d g := by
  obtain ⟨i, hi, hα, hle, hg⟩ := h.ty.mutLoan_inv
  exact ⟨i, hi, hα, hle, ⟨hg, guard_sub (X := Value.tyvars) (by simp [Value.tyvars]) h.guard⟩⟩

theorem WfDeclTyG.shrLoanRegular_inv {α : Option Lifetime} {g : Value}
    (h : WfDeclTyG D G p T_d (.shrLoan α g)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ p.reverse ≤ (T_d.lifetimes[i]).variance ∧
        WfDeclTyG D G p T_d g := by
  obtain ⟨i, hi, hα, hle, hg⟩ := h.ty.shrLoanRegular_inv
  exact ⟨i, hi, hα, hle, ⟨hg, guard_sub (X := Value.tyvars) (by simp [Value.tyvars]) h.guard⟩⟩

theorem WfDeclTyG.adt_inv {U : String} {U_d : TypeDecl}
    {cs : List (Option Lifetime)} {gs : List Value} (hd : D.HasTypeDecl U U_d)
    (h : WfDeclTyG D G p T_d (.adt U cs gs)) :
    cs.length = U_d.lifetimes.length ∧
      (∀ i (hi : i < cs.length), ∃ l, ∃ hl : l < T_d.lifetimes.length,
        cs[i] = some (T_d.lifetimes[l]).name ∧
          p.compose (U_d.lftVariance i) ≤ (T_d.lifetimes[l]).variance) ∧
      gs.length = U_d.typeVars.length ∧
      ∀ j (hj : j < gs.length), WfDeclTyG D G (p.compose (U_d.tyVarVariance j)) T_d gs[j] := by
  obtain ⟨hlα, hcl, hlτ, hgl⟩ := h.ty.adt_inv hd
  exact ⟨hlα, hcl, hlτ, fun j hj => ⟨hgl j hj, guard_sub (X := Value.tyvars)
    (Value.tyvars_adt_sub (List.getElem_mem hj)) h.guard⟩⟩

theorem WfDeclTyG.cons_inv {U : String} {n : Nat} {gs ws : List Value}
    (h : WfDeclTyG D G p T_d (.cons U n gs ws)) :
    (∀ g ∈ gs, g.WellFormed D T_d.boundTyVarCtx) ∧
      ∀ k (hk : k < ws.length), WfDeclTyG D G p T_d ws[k] := by
  obtain ⟨hargs, hws⟩ := h.ty.cons_inv
  exact ⟨hargs, fun k hk => ⟨hws k hk, guard_sub (X := Value.tyvars)
    (Value.tyvars_cons_sub (List.getElem_mem hk)) h.guard⟩⟩

theorem WfDeclTyG.resLoan_inv {α β : Option Lifetime} {gp gc gf : Value}
    (h : WfDeclTyG D G p T_d (.resLoan α gp gc β gf)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length, ∃ j, ∃ hj : j < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ β = some (T_d.lifetimes[j]).name ∧
      p ≤ (T_d.lifetimes[i]).variance ∧ p.reverse ≤ (T_d.lifetimes[j]).variance ∧
      WfDeclTyG D G p.reverse T_d gp ∧ WfDeclTyG D G p T_d gc ∧ WfDeclTyG D G p T_d gf := by
  obtain ⟨i, hi, j, hj, hα, hβ, hqα, hqβ, hgp, hgc, hgf⟩ := h.ty.resLoan_invTF
  exact ⟨i, hi, j, hj, hα, hβ, hqα, hqβ,
    ⟨hgp, guard_sub (X := Value.tyvars) (fun y hy => by simp [Value.tyvars, hy]) h.guard⟩,
    ⟨hgc, guard_sub (X := Value.tyvars) (fun y hy => by simp [Value.tyvars, hy]) h.guard⟩,
    ⟨hgf, guard_sub (X := Value.tyvars) (fun y hy => by simp [Value.tyvars, hy]) h.guard⟩⟩

theorem WfDeclTyG.resBorrow_inv {α β : Option Lifetime} {gp gf : Value}
    (h : WfDeclTyG D G p T_d (.resBorrow α gp β gf)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length, ∃ j, ∃ hj : j < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ β = some (T_d.lifetimes[j]).name ∧
      p.reverse ≤ (T_d.lifetimes[i]).variance ∧ p ≤ (T_d.lifetimes[j]).variance ∧
      WfDeclTyG D G p T_d gp ∧ WfDeclTyG D G p.reverse T_d gf := by
  obtain ⟨i, hi, j, hj, hα, hβ, hqα, hqβ, hgp, hgf⟩ := h.ty.resBorrow_invTF
  exact ⟨i, hi, j, hj, hα, hβ, hqα, hqβ,
    ⟨hgp, guard_sub (X := Value.tyvars) (by simp [Value.tyvars]) h.guard⟩,
    ⟨hgf, guard_sub (X := Value.tyvars) (by simp [Value.tyvars]) h.guard⟩⟩

theorem WfDeclTyG.fnPtr_inv {fs : List Value} {f₀ : Value}
    (h : WfDeclTyG D G p T_d (.fnPtr fs f₀)) :
    (∀ k (hk : k < fs.length), WfDeclTyG D G p.reverse T_d fs[k]) ∧
      WfDeclTyG D G p T_d f₀ := by
  obtain ⟨hvs, hv₀⟩ := h.ty.variance.fnPtr_invTF
  have hwf := Value.WellFormed.fnPtr_iff.mp h.ty.wf
  exact ⟨fun k hk => ⟨⟨hvs k hk, hwf.1 _ (List.getElem_mem hk)⟩, guard_sub (X := Value.tyvars)
      (Value.tyvars_fnPtr_in_sub (List.getElem_mem hk)) h.guard⟩,
    ⟨⟨hv₀, hwf.2⟩, guard_sub (X := Value.tyvars) Value.tyvars_fnPtr_out_sub h.guard⟩⟩

/-- The position of a bound type variable. -/
theorem TypeDecl.tyArg_of_bound {D : DeclCtx} {U_d : TypeDecl} {υs : List Value}
    (hlen : U_d.typeVars.length ≤ υs.length) {a : String}
    (ha : (Value.var a).WellFormed D U_d.boundTyVarCtx) :
    ∃ j, ∃ hj : j < U_d.typeVars.length, (U_d.typeVars[j]).name = a ∧
      (U_d.tyArg υs a).getD (.var a) = υs[j]'(by omega) := by
  rw [Value.WellFormed.var_iff] at ha
  change a ∈ U_d.boundTypeVars at ha
  simp only [TypeDecl.boundTypeVars, List.mem_toFinset, List.mem_map] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  have hsome : (U_d.typeVars.findIdx? (fun x => x.name = b.name)).isSome := by
    rw [List.findIdx?_isSome, List.any_eq_true]
    exact ⟨b, hb, by simp⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hsome
  have hj' := List.findIdx?_eq_some_iff_getElem.mp hj
  obtain ⟨hjlt, hjname, -⟩ := hj'
  refine ⟨j, hjlt, by simpa using hjname, ?_⟩
  simp only [TypeDecl.tyArg, hj, List.getElem?_eq_getElem (show j < υs.length by omega),
    Option.getD_some]

/-- Every type variable of an instantiated declared type is a type variable of
    the argument at a binder used by the declared type. -/
theorem Value.tyvars_substDecl {D : DeclCtx} {U_d : TypeDecl}
    {βs : List (Option Lifetime)} {υs : List Value}
    (hlen : U_d.typeVars.length ≤ υs.length) :
    ∀ g : Value, g.WellFormed D U_d.boundTyVarCtx →
      ∀ x ∈ (g.substDecl U_d βs υs).tyvars,
        ∃ j, ∃ hj : j < U_d.typeVars.length,
          (U_d.typeVars[j]).name ∈ g.tyvars ∧ x ∈ (υs[j]'(by omega)).tyvars := by
  have hlist : ∀ {gs : List Value},
      (∀ g ∈ gs, g.WellFormed D U_d.boundTyVarCtx →
        ∀ x ∈ (g.substDecl U_d βs υs).tyvars,
          ∃ j, ∃ hj : j < U_d.typeVars.length,
            (U_d.typeVars[j]).name ∈ g.tyvars ∧ x ∈ (υs[j]'(by omega)).tyvars) →
      (∀ g ∈ gs, g.WellFormed D U_d.boundTyVarCtx) →
      ∀ x ∈ (gs.map (Value.substDecl U_d βs υs)).foldl (fun acc τ => acc ∪ τ.tyvars) ∅,
        ∃ j, ∃ hj : j < U_d.typeVars.length,
          (U_d.typeVars[j]).name ∈ gs.foldl (fun acc τ => acc ∪ τ.tyvars) ∅ ∧
            x ∈ (υs[j]'(by omega)).tyvars := by
    intro gs ih hw x hx
    obtain (hx | ⟨τ, hτ, hx⟩) := foldl_union_mem.mp hx
    · simp at hx
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hτ
      obtain ⟨j, hj, hn, hx⟩ := ih g hg (hw g hg) x hx
      exact ⟨j, hj, foldl_union_mem.mpr (.inr ⟨g, hg, hn⟩), hx⟩
  have hsub : ∀ {g g' : Value}, g.tyvars ⊆ g'.tyvars →
      (∀ x ∈ (g.substDecl U_d βs υs).tyvars, ∃ j, ∃ hj : j < U_d.typeVars.length,
        (U_d.typeVars[j]).name ∈ g.tyvars ∧ x ∈ (υs[j]'(by omega)).tyvars) →
      ∀ x ∈ (g.substDecl U_d βs υs).tyvars, ∃ j, ∃ hj : j < U_d.typeVars.length,
        (U_d.typeVars[j]).name ∈ g'.tyvars ∧ x ∈ (υs[j]'(by omega)).tyvars := by
    intro g g' hgg' h x hx
    obtain ⟨j, hj, hn, hx⟩ := h x hx
    exact ⟨j, hj, hgg' hn, hx⟩
  refine Value.induct ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resLoan ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intro _ _ x hx; simp [Value.substDecl, Value.tyvars] at hx
  case var =>
    intro a hw x hx
    obtain ⟨j, hj, hn, he⟩ := TypeDecl.tyArg_of_bound (υs := υs) hlen hw
    simp only [Value.substDecl, he] at hx
    exact ⟨j, hj, by simp [Value.tyvars, hn], hx⟩
  case tuple =>
    intro gs ih hw x hx
    simp only [Value.substDecl, Value.tyvars] at hx ⊢
    exact hlist ih (Value.WellFormed.tuple_iff.mp hw) x hx
  case mutBorrow =>
    intro α gp gc ihp ihc hw x hx
    rw [Value.WellFormed.mutBorrow_iff] at hw
    simp only [Value.substDecl, Value.tyvars, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact hsub (by simp [Value.tyvars]) (ihp hw.2.1) x hx
    · exact hsub (by simp [Value.tyvars]) (ihc hw.2.2) x hx
  case shrBorrow =>
    intro α g ih hw x hx
    simp only [Value.substDecl, Value.tyvars] at hx
    exact hsub (by simp [Value.tyvars]) (ih (Value.WellFormed.shrBorrow_iff.mp hw)) x hx
  case mutLoan =>
    intro α g ih hw x hx
    simp only [Value.substDecl, Value.tyvars] at hx
    exact hsub (by simp [Value.tyvars]) (ih (Value.WellFormed.mutLoan_iff.mp hw)) x hx
  case shrLoan =>
    intro α g ih hw x hx
    simp only [Value.substDecl, Value.tyvars] at hx
    exact hsub (by simp [Value.tyvars]) (ih (Value.WellFormed.shrLoan_iff.mp hw)) x hx
  case resLoan =>
    intro α gp gc β gf ihp ihc ihf hw x hx
    rw [Value.WellFormed.resLoan_iff] at hw
    simp only [Value.substDecl, Value.tyvars, Finset.mem_union] at hx
    rcases hx with (hx | hx) | hx
    · exact hsub (fun y hy => by simp [Value.tyvars, hy]) (ihp hw.2.2.1) x hx
    · exact hsub (fun y hy => by simp [Value.tyvars, hy]) (ihc hw.2.2.2.1) x hx
    · exact hsub (fun y hy => by simp [Value.tyvars, hy]) (ihf hw.2.2.2.2) x hx
  case resBorrow =>
    intro α gp β gf ihp ihf hw x hx
    rw [Value.WellFormed.resBorrow_iff] at hw
    simp only [Value.substDecl, Value.tyvars, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact hsub (by simp [Value.tyvars]) (ihp hw.2.1) x hx
    · exact hsub (by simp [Value.tyvars]) (ihf hw.2.2) x hx
  case box =>
    intro g ih hw x hx
    simp only [Value.substDecl, Value.tyvars] at hx
    exact hsub (by simp [Value.tyvars]) (ih (Value.WellFormed.box_iff.mp hw)) x hx
  case adt =>
    intro U cs gs ih hw x hx
    simp only [Value.substDecl, Value.tyvars] at hx ⊢
    exact hlist ih (Value.WellFormed.adt_iff.mp hw).2 x hx
  case cons =>
    intro U n ts gs _ ih hw x hx
    simp only [Value.substDecl, Value.tyvars] at hx ⊢
    exact hlist ih (Value.WellFormed.cons_iff.mp hw).2.2 x hx
  case bot => intro _ _ _ x hx; simp [Value.substDecl, Value.tyvars] at hx
  case fnPtr =>
    intro gs g ihs ih hw x hx
    rw [Value.WellFormed.fnPtr_iff] at hw
    simp only [Value.substDecl, Value.tyvars, Finset.mem_union] at hx
    rcases hx with hx | hx
    · obtain ⟨j, hj, hn, hx⟩ := hlist ihs hw.1 x hx
      exact ⟨j, hj, by simp only [Value.tyvars, Finset.mem_union]; exact .inl hn, hx⟩
    · exact hsub Value.tyvars_fnPtr_out_sub (ih hw.2) x hx
  case symbolic => intro _ _ _ x hx; simp [Value.substDecl, Value.tyvars] at hx
  case ifThenElse =>
    intro s g₀ g₁ ih₀ ih₁ hw x hx
    rw [Value.WellFormed.ifThenElse_iff] at hw
    simp only [Value.substDecl, Value.tyvars, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact hsub (by simp [Value.tyvars]) (ih₀ hw.2.1) x hx
    · exact hsub (by simp [Value.tyvars]) (ih₁ hw.2.2) x hx

/-- An instantiated field of an ADT walked by the regular transport. -/
theorem WfDeclTyG.fieldType (hD : D.WellFormed) {U : String} {U_d : TypeDecl}
    {βs : List (Option Lifetime)} {υs : List Value} (hd : D.HasTypeDecl U U_d)
    (hadt : WfDeclTyG D G p T_d (.adt U βs υs)) {n k : Nat}
    (hk : k < (U_d.fieldTypes n βs υs).length) :
    WfDeclTyG D G p T_d ((U_d.fieldTypes n βs υs)[k]) := by
  refine ⟨WfDeclTy.fieldType_false hD hd hadt.ty hk, fun j hj hm => hadt.guard j hj ?_⟩
  obtain ⟨⟨U_d', hd', -, hlτ⟩, -⟩ := Value.WellFormed.adt_iff.mp hadt.ty.wf
  obtain rfl := hd.unique hd'
  simp only [TypeDecl.fieldTypes, List.length_map] at hk
  have hn : n < U_d.constructors.length := TypeDecl.lt_of_fieldTypes hk
  have hwf := hD.ctor_wellFormed hd n (List.getElem_mem hk)
  simp only [TypeDecl.fieldTypes, List.getElem_map] at hm
  obtain ⟨i, hi, -, hx⟩ := Value.tyvars_substDecl (βs := βs) (υs := υs) (by omega) _ hwf _ hm
  exact Value.tyvars_adt_sub (List.getElem_mem (by omega)) hx

theorem WfDeclTyS.box_inv {g : Value} (h : WfDeclTyS D p T_d (.box g)) :
    WfDeclTyS D p T_d g :=
  ⟨h.ty.box_inv⟩

theorem WfDeclTyS.tuple_inv {gs : List Value} (h : WfDeclTyS D p T_d (.tuple gs)) :
    ∀ i (hi : i < gs.length), WfDeclTyS D p T_d gs[i] := fun i hi =>
  ⟨h.ty.tuple_inv i hi⟩

theorem WfDeclTyS.mutBorrow_inv {α : Option Lifetime} {gp gc : Value}
    (h : WfDeclTyS D p T_d (.mutBorrow α gp gc)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ p ≤ (T_d.lifetimes[i]).variance ∧
        WfDeclTyS D p T_d gc := by
  obtain ⟨i, hi, hα, hle, hg⟩ := h.ty.mutBorrow_inv
  exact ⟨i, hi, hα, hle, ⟨hg⟩⟩

theorem WfDeclTyS.mutBorrow_inv_promise {α : Option Lifetime} {gp gc : Value}
    (h : WfDeclTyS D p T_d (.mutBorrow α gp gc)) : WfDeclTyS D p.reverse T_d gp :=
  ⟨h.ty.mutBorrow_inv_promise⟩

theorem WfDeclTyS.shrBorrow_inv {α : Option Lifetime} {g : Value}
    (h : WfDeclTyS D p T_d (.shrBorrow α g)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ p ≤ (T_d.lifetimes[i]).variance ∧
        WfDeclTyS D p T_d g := by
  obtain ⟨i, hi, hα, hle, hg⟩ := h.ty.shrBorrow_inv
  exact ⟨i, hi, hα, hle, ⟨hg⟩⟩

theorem WfDeclTyS.mutLoan_inv {α : Option Lifetime} {g : Value}
    (h : WfDeclTyS D p T_d (.mutLoan α g)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ p.reverse ≤ (T_d.lifetimes[i]).variance ∧
        WfDeclTyS D p T_d g := by
  obtain ⟨i, hi, hα, hle, hg⟩ := h.ty.mutLoan_inv
  exact ⟨i, hi, hα, hle, ⟨hg⟩⟩

theorem WfDeclTyS.shrLoan_inv {α : Option Lifetime} {g : Value}
    (h : WfDeclTyS D p T_d (.shrLoan α g)) : WfDeclTyS D p T_d g :=
  ⟨h.ty.shrLoan_inv⟩

theorem WfDeclTyS.resLoan_inv {α β : Option Lifetime} {gp gc gf : Value}
    (h : WfDeclTyS D p T_d (.resLoan α gp gc β gf)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length, ∃ j, ∃ hj : j < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ β = some (T_d.lifetimes[j]).name ∧
      p ≤ (T_d.lifetimes[i]).variance ∧ p.reverse ≤ (T_d.lifetimes[j]).variance ∧
      gp.WellFormed D T_d.boundTyVarCtx ∧
      WfDeclTyS D p T_d gc ∧ WfDeclTyS D p T_d gf := by
  obtain ⟨hv, hw⟩ := h.ty
  cases hv with
  | resLoan hi hj he hα hβ hαle hβle _ hc hf =>
      injection he
      subst_vars
      rw [Value.WellFormed.resLoan_iff] at hw
      exact ⟨_, hi, _, hj, rfl, rfl, hαle, hβle, hw.2.2.1,
        ⟨⟨hc, hw.2.2.2.1⟩⟩, ⟨⟨hf, hw.2.2.2.2⟩⟩⟩
  | _ => simp only [reduceCtorEq] at *

theorem WfDeclTyS.resBorrow_inv {α β : Option Lifetime} {gp gf : Value}
    (h : WfDeclTyS D p T_d (.resBorrow α gp β gf)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length, ∃ j, ∃ hj : j < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ β = some (T_d.lifetimes[j]).name ∧
      p.reverse ≤ (T_d.lifetimes[i]).variance ∧ p ≤ (T_d.lifetimes[j]).variance ∧
      WfDeclTyS D p T_d gp ∧ WfDeclTyS D p.reverse T_d gf := by
  obtain ⟨hv, hw⟩ := h.ty
  cases hv with
  | resBorrow hi hj he hα hβ hαle hβle hp hf =>
      injection he
      subst_vars
      rw [Value.WellFormed.resBorrow_iff] at hw
      exact ⟨_, hi, _, hj, rfl, rfl, hαle, hβle, ⟨⟨hp, hw.2.1⟩⟩, ⟨⟨hf, hw.2.2⟩⟩⟩
  | _ => simp only [reduceCtorEq] at *

theorem WfDeclTyS.cons_inv {U : String} {n : Nat} {gs ws : List Value}
    (h : WfDeclTyS D p T_d (.cons U n gs ws)) :
    (∀ g ∈ gs, g.WellFormed D T_d.boundTyVarCtx) ∧
      ∀ k (hk : k < ws.length), WfDeclTyS D p T_d ws[k] := by
  obtain ⟨hargs, hws⟩ := h.ty.cons_inv
  exact ⟨hargs, fun k hk => ⟨hws k hk⟩⟩

theorem WfDeclTyS.fnPtr_inv {fs : List Value} {f₀ : Value}
    (h : WfDeclTyS D p T_d (.fnPtr fs f₀)) :
    (∀ k (hk : k < fs.length), WfDeclTyS D p.reverse T_d fs[k]) ∧
      WfDeclTyS D p T_d f₀ := by
  obtain ⟨hvs, hv₀⟩ := h.ty.variance.fnPtr_invTF
  have hwf := Value.WellFormed.fnPtr_iff.mp h.ty.wf
  exact ⟨fun k hk => ⟨⟨hvs k hk, hwf.1 _ (List.getElem_mem hk)⟩⟩, ⟨⟨hv₀, hwf.2⟩⟩⟩

theorem WfDeclTyS.adt_inv {U : String} {U_d : TypeDecl}
    {cs : List (Option Lifetime)} {gs : List Value} (hd : D.HasTypeDecl U U_d)
    (h : WfDeclTyS D p T_d (.adt U cs gs)) :
    cs.length = U_d.lifetimes.length ∧
      (∀ i (hi : i < cs.length), ∃ l, ∃ hl : l < T_d.lifetimes.length,
        cs[i] = some (T_d.lifetimes[l]).name ∧
          p.compose (U_d.lftVariance i) ≤ (T_d.lifetimes[l]).variance) ∧
      gs.length = U_d.typeVars.length ∧
      ∀ j (hj : j < gs.length), WfDeclTyS D (p.compose (U_d.tyVarVariance j)) T_d gs[j] := by
  obtain ⟨hlα, hcl, hlτ, hgl⟩ := h.ty.adt_inv hd
  exact ⟨hlα, hcl, hlτ, fun j hj => ⟨hgl j hj⟩⟩

/-- An instantiated field of an ADT walked by the shared transport. -/
theorem WfDeclTyS.fieldType (hD : D.WellFormed) {U : String} {U_d : TypeDecl}
    {βs : List (Option Lifetime)} {υs : List Value} (hd : D.HasTypeDecl U U_d)
    (hadt : WfDeclTyS D p T_d (.adt U βs υs)) {n k : Nat}
    (hk : k < (U_d.fieldTypes n βs υs).length) :
    WfDeclTyS D p T_d ((U_d.fieldTypes n βs υs)[k]) :=
  ⟨WfDeclTy.fieldType hD hd hadt.ty hk⟩

end Inv

/-! ### Building a header from positional premises -/

/-- Mirror of `SubstHdr.ofPositional`: the compositions are supplied at the
    argument positions and lifted to binder positions; out-of-range binders get
    `.var` on both sides, where every composition is the identity. -/
theorem SubstHdrD.ofPositional {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T_d : TypeDecl}
    {G : Nat → Bool}
    (hndl : (T_d.lifetimes.map LftBinder.name).Nodup)
    (hndt : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hwf : SubstWfOk D T_d Δ τs τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hpost : ∀ j (hj : j < τs.length), G j = true →
      Variance.covariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
        SubtypeDTF D Δ Γ' Α w τs[j] → SubtypeDTF D Δ Γ' Α w (τs'[j]'(by omega)))
    (hpostRev : ∀ j (hj : j < τs.length), G j = true →
      Variance.contravariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
        SubtypeDTF D Δ Γ' Α w (τs'[j]'(by omega)) → SubtypeDTF D Δ Γ' Α w τs[j])
    (hpre : ∀ j (hj : j < τs.length), G j = true →
      Variance.covariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
        SubtypeDTF D Δ Γ' Α (τs'[j]'(by omega)) w → SubtypeDTF D Δ Γ' Α τs[j] w)
    (hpreRev : ∀ j (hj : j < τs.length), G j = true →
      Variance.contravariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {Α : LftSet} {w : Value}, Ctx.Le Γ Γ' →
        SubtypeDTF D Δ Γ' Α τs[j] w → SubtypeDTF D Δ Γ' Α (τs'[j]'(by omega)) w)
    (hspost : ∀ j (hj : j < τs.length),
      Variance.covariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
        SharedDTF D Δ Γ' w τs[j] → SharedDTF D Δ Γ' w (τs'[j]'(by omega)))
    (hspostRev : ∀ j (hj : j < τs.length),
      Variance.contravariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
        SharedDTF D Δ Γ' w (τs'[j]'(by omega)) → SharedDTF D Δ Γ' w τs[j])
    (hspre : ∀ j (hj : j < τs.length),
      Variance.covariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
        SharedDTF D Δ Γ' (τs'[j]'(by omega)) w → SharedDTF D Δ Γ' τs[j] w)
    (hspreRev : ∀ j (hj : j < τs.length),
      Variance.contravariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
        SharedDTF D Δ Γ' τs[j] w → SharedDTF D Δ Γ' (τs'[j]'(by omega)) w) :
    SubstHdrD D Δ Γ T_d αs αs' τs τs' G := by
  have hin : ∀ j (hj : j < T_d.typeVars.length) (hlt : j < τs.length),
      tyDDTF T_d τs j hj = τs[j] ∧ tyDDTF T_d τs' j hj = τs'[j]'(by omega) := by
    intro j hj hlt
    constructor
    · simp only [tyDDTF, TypeDecl.tyArg_getElem hndt hj, List.getElem?_eq_getElem hlt,
        Option.getD_some]
    · simp only [tyDDTF, TypeDecl.tyArg_getElem hndt hj,
        List.getElem?_eq_getElem (show j < τs'.length by omega), Option.getD_some]
  have hout : ∀ j (hj : j < T_d.typeVars.length), ¬ j < τs.length →
      tyDDTF T_d τs j hj = tyDDTF T_d τs' j hj := by
    intro j hj hlt
    have h₁ : τs[j]? = none := List.getElem?_eq_none (by omega)
    have h₂ : τs'[j]? = none := List.getElem?_eq_none (by omega)
    simp only [tyDDTF, TypeDecl.tyArg_getElem hndt hj, h₁, h₂]
  have hvar : ∀ j (hj : j < T_d.typeVars.length) (hlt : j < τs.length),
      (T_d.typeVars[j]).variance = T_d.tyVarVariance j :=
    fun j hj _ => (TypeDecl.tyVarVariance_getElem hj).symm
  refine ⟨hwf, TypeDecl.lftArg_bridge hndl hlenα hα, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj hG hp Γ' Α w hΓ h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).2]
      rw [(hin j hj hlt).1] at h
      exact hpost j hlt hG ((hvar j hj hlt) ▸ hp) hΓ h
    · rw [← hout j hj hlt]; exact h
  · intro j hj hG hp Γ' Α w hΓ h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).1]
      rw [(hin j hj hlt).2] at h
      exact hpostRev j hlt hG ((hvar j hj hlt) ▸ hp) hΓ h
    · rw [hout j hj hlt]; exact h
  · intro j hj hG hp Γ' Α w hΓ h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).1]
      rw [(hin j hj hlt).2] at h
      exact hpre j hlt hG ((hvar j hj hlt) ▸ hp) hΓ h
    · rw [hout j hj hlt]; exact h
  · intro j hj hG hp Γ' Α w hΓ h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).2]
      rw [(hin j hj hlt).1] at h
      exact hpreRev j hlt hG ((hvar j hj hlt) ▸ hp) hΓ h
    · rw [← hout j hj hlt]; exact h
  · intro j hj hp Γ' w hΓ h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).2]
      rw [(hin j hj hlt).1] at h
      exact hspost j hlt ((hvar j hj hlt) ▸ hp) hΓ h
    · rw [← hout j hj hlt]; exact h
  · intro j hj hp Γ' w hΓ h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).1]
      rw [(hin j hj hlt).2] at h
      exact hspostRev j hlt ((hvar j hj hlt) ▸ hp) hΓ h
    · rw [hout j hj hlt]; exact h
  · intro j hj hp Γ' w hΓ h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).1]
      rw [(hin j hj hlt).2] at h
      exact hspre j hlt ((hvar j hj hlt) ▸ hp) hΓ h
    · rw [hout j hj hlt]; exact h
  · intro j hj hp Γ' w hΓ h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).2]
      rw [(hin j hj hlt).1] at h
      exact hspreRev j hlt ((hvar j hj hlt) ▸ hp) hΓ h
    · rw [← hout j hj hlt]; exact h

end BorrowCheck.BC

end
