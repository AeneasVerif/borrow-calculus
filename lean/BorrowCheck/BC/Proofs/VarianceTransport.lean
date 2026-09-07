/-
  BorrowCheck.BC.Proofs.VarianceTransport — composing a derivation with an ADT
  header's variance transport.

  `WfVariance.substDeclShared` says that the two instantiations of a declared
  type are related at the polarity the declaration demands. The main result
  here, `SharedSubtype.substDeclTrans`, composes that transport onto *either*
  side of an *arbitrary* shared-subtyping derivation.

  This is what `SharedSubtype.trans` needs in its `Adt ∘ Adt-Struct` case, where
  the manufactured transport sits on the side the transitivity induction is not
  descending on, so it cannot be obtained from an induction hypothesis.

  The recursion is on the arbitrary derivation alone; the declared type `f`, the
  declaration and the header are parameters. That is what lets the `Cons-Adt`
  and `Adt-Struct` cases step into field types: substitution composes
  (`TypeDecl.fieldTypes_substDecl`), so the *same* header applies at a different
  declared type, provided that type is still well-varianced — which is
  `WfVariance.substDecl_wf`, the variance-composition lemma proved below.

  The header's type-argument premises are taken in *already-composed*,
  Γ-generalized form (`SubstHdr.post`/`pre`), which makes the `.var` case
  immediate and the whole development independent of transitivity. Call sites
  inside `trans` supply them from the transitivity induction hypotheses.
-/
module

public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.Variance
public import BorrowCheck.BC.Proofs.SubstDecl

@[expose] public section

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- **`WfVariance` is antitone in the polarity.**  Every side condition has the
    shape `<polarity expression> ≤ <declared variance>`, and each polarity
    expression is monotone, so weakening the polarity only weakens the demands. -/
private theorem WfVariance.of_le {shared : Bool} {T_d : TypeDecl} {q : Variance} :
    ∀ {τ : Value}, WfVariance D shared q T_d τ →
      ∀ {p : Variance}, p ≤ q → WfVariance D shared p T_d τ := by
  intro τ h
  induction h with
  | lit heq => exact fun _ => .lit heq
  | var hi heq hname hle => exact fun hpq => .var hi heq hname (Variance.le_trans hpq hle)
  | tuple heq _ ih => exact fun hpq => .tuple heq (fun i hi => ih i hi hpq)
  | mutBorrow hi heq hname hle _ _ ihp ihc =>
      exact fun hpq => .mutBorrow hi heq hname (Variance.le_trans hpq hle)
        (fun hs => ihp hs (Variance.reverse_le_reverse hpq)) (ihc hpq)
  | shrBorrow hi heq hname hle _ ih =>
      exact fun hpq => .shrBorrow hi heq hname (Variance.le_trans hpq hle) (ih hpq)
  | mutLoan hi heq hname hle _ ih =>
      exact fun hpq => .mutLoan hi heq hname
        (Variance.le_trans (Variance.reverse_le_reverse hpq) hle) (ih hpq)
  | shrLoanRegular hi heq hname hle _ ih =>
      exact fun hpq => .shrLoanRegular hi heq hname
        (Variance.le_trans (Variance.reverse_le_reverse hpq) hle) (ih hpq)
  | shrLoanShared heq _ ih => exact fun hpq => .shrLoanShared heq (ih hpq)
  | box heq _ ih => exact fun hpq => .box heq (ih hpq)
  | adt heq hlenα hl hlenτ _ ih =>
      refine fun hpq => .adt heq hlenα (fun i hi => ?_) hlenτ
        (fun j hj => ih j hj (Variance.compose_le_compose hpq _))
      obtain ⟨l, hl', hname, hle⟩ := hl i hi
      exact ⟨l, hl', hname,
        Variance.le_trans (Variance.compose_le_compose hpq _) hle⟩
  | cons heq _ _ iha ihw =>
      exact fun hpq => .cons heq (iha hpq) (fun k hk => ihw k hk hpq)
  | bot heq => exact fun _ => .bot heq

/-- **`WfVariance` is monotone in the `shared` flag.**  Only the two shared-loan
    rules are flag-sensitive: a `false` derivation ending in
    `WfVariance-SharedLoan-Regular` is reproduced at `true` by
    `WfVariance-SharedLoan-Shared`, whose lifetime premise is simply absent. The
    `mutBorrow` promise premise becomes vacuous at `true`. -/
private theorem WfVariance.shared_mono {T_d : TypeDecl} {p : Variance} {sh : Bool} :
    ∀ {τ : Value}, WfVariance D sh p T_d τ → WfVariance D true p T_d τ := by
  intro τ h
  induction h with
  | lit heq => exact .lit heq
  | var hi heq hname hle => exact .var hi heq hname hle
  | tuple heq _ ih => exact .tuple heq ih
  | mutBorrow hi heq hname hle _ _ _ ihc =>
      exact .mutBorrow hi heq hname hle (fun hs => absurd hs (by simp)) ihc
  | shrBorrow hi heq hname hle _ ih => exact .shrBorrow hi heq hname hle ih
  | mutLoan hi heq hname hle _ ih => exact .mutLoan hi heq hname hle ih
  | shrLoanRegular _ heq _ _ _ ih => exact .shrLoanShared heq ih
  | shrLoanShared heq _ ih => exact .shrLoanShared heq ih
  | box heq _ ih => exact .box heq ih
  | adt heq hlenα hl hlenτ _ ih => exact .adt heq hlenα hl hlenτ ih
  | cons heq _ _ iha ihw => exact .cons heq iha ihw
  | bot heq => exact .bot heq

/-- A `shared = false` derivation is available at any flag. -/
private theorem WfVariance.any_flag {T_d : TypeDecl} {p : Variance} {τ : Value}
    (h : WfVariance D false p T_d τ) : ∀ {sh : Bool}, WfVariance D sh p T_d τ := by
  intro sh
  cases sh with
  | false => exact h
  | true => exact h.shared_mono

/-- The instantiated `j`-th type argument of `T_d`, as `WfVariance.substDeclShared`
    reads it. -/
def tyD (T_d : TypeDecl) (τs : List Value) (j : Nat)
    (hj : j < T_d.typeVars.length) : Value :=
  (T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)

/-- A *declared* type together with the side conditions every declared field
    type satisfies: it is well varianced for `T_d`'s binders and well formed at
    those binders (whence, by `Value.WellFormed.arityOk`, the ADT arity
    invariant). Bundling the two lets the transport inductions below thread a
    single hypothesis. -/
structure WfDeclTy (D : DeclCtx) (shared : Bool) (p : Variance) (T_d : TypeDecl)
    (f : Value) : Prop where
  /-- the type is well varianced for `T_d` -/
  variance : WfVariance D shared p T_d f
  /-- the type is well formed at `T_d`'s own binders -/
  wf : f.WellFormed D T_d.boundTyVarCtx

theorem WfDeclTy.arity {shared p} {T_d : TypeDecl} {f : Value}
    (h : WfDeclTy D shared p T_d f) : f.ArityOk D :=
  Value.WellFormed.arityOk h.wf

/-- The header data relating the two instantiations `(αs, τs)` and `(αs', τs')` of
    `T_d`, with the type-argument premises already composed and Γ-generalized. -/
structure SubstHdr (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T_d : TypeDecl)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Value) : Prop where
  wf : SubstWfOk D T_d Δ τs τs'
  lft : ∀ l (hl : l < T_d.lifetimes.length),
    LftComp Γ (T_d.lifetimes[l]).variance
      (T_d.lftArg αs (T_d.lifetimes[l]).name)
      (T_d.lftArg αs' (T_d.lifetimes[l]).name)
  /- `M` at the `j`-th type argument: available when the declared variance
     supplies the forward transport. -/
  post : ∀ j (hj : j < T_d.typeVars.length),
    .covariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
      SharedSubtype D Δ Γ' w (tyD T_d τs j hj) →
      SharedSubtype D Δ Γ' w (tyD T_d τs' j hj)
  postRev : ∀ j (hj : j < T_d.typeVars.length),
    .contravariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
      SharedSubtype D Δ Γ' w (tyD T_d τs' j hj) →
      SharedSubtype D Δ Γ' w (tyD T_d τs j hj)
  /- `N` at the `j`-th type argument. -/
  pre : ∀ j (hj : j < T_d.typeVars.length),
    .covariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
      SharedSubtype D Δ Γ' (tyD T_d τs' j hj) w →
      SharedSubtype D Δ Γ' (tyD T_d τs j hj) w
  preRev : ∀ j (hj : j < T_d.typeVars.length),
    .contravariant ≤ (T_d.typeVars[j]).variance →
    ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
      SharedSubtype D Δ Γ' (tyD T_d τs j hj) w →
      SharedSubtype D Δ Γ' (tyD T_d τs' j hj) w

/-- The *raw* variance-indexed header premises, as `WfVariance.substDeclShared`
    wants them, recovered by feeding `SharedSubtype.refl` to the composed forms.
    This is what makes the `refl` case of `substDeclTrans` go through. -/
theorem SubstHdr.tyV {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdr D Δ Γ T_d αs αs' τs τs') :
    ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        (tyD T_d τs j hj) (tyD T_d τs' j hj) := by
  intro j hj
  cases hv : (T_d.typeVars[j]).variance with
  | covariant =>
      exact .covariant
        (hdr.post j hj (by rw [hv]; exact Variance.le_refl) (Ctx.Le.refl _) (.refl rfl))
  | contravariant =>
      exact .contravariant
        (hdr.preRev j hj (by rw [hv]; exact Variance.le_refl) (Ctx.Le.refl _) (.refl rfl))
  | invariant =>
      exact .invariant
        (hdr.post j hj (by rw [hv]; exact Variance.le_invariant) (Ctx.Le.refl _) (.refl rfl))
        (hdr.postRev j hj (by rw [hv]; exact Variance.le_invariant) (Ctx.Le.refl _) (.refl rfl))

/-- The two argument lists have equal shapes: this is what
    `WfVariance.substDeclShared` asks for. -/
theorem SubstHdr.shape {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdr D Δ Γ T_d αs αs' τs τs') :
    τs.map Value.shape = τs'.map Value.shape :=
  hdr.wf.shape

/-- **Two instantiations of the same declared type are compatible.**  This is the
    `Compat` companion of `SubstHdr.shape`: since the `Compat` rules compare a
    constructor application against the field types its declaration prescribes,
    shape equality alone does not suffice — well-formedness of the declared
    type supplies the missing premises. -/
theorem SubstHdr.compat {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdr D Δ Γ T_d αs αs' τs τs') {g : Value}
    (hg : g.WellFormed D T_d.boundTyVarCtx) :
    Compat D (g.substDecl T_d αs τs) (g.substDecl T_d αs' τs') :=
  Value.compat_substDecl hdr.wf hg (Value.WellFormed.arityOk hg)

/-- Either instantiation of a well-formed declared type is well formed in the
    ambient context. -/
theorem SubstHdr.wfInst {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdr D Δ Γ T_d αs αs' τs τs') {g : Value}
    (hg : g.WellFormed D T_d.boundTyVarCtx) :
    (g.substDecl T_d αs τs).WellFormed D Δ :=
  Value.WellFormed.substDecl hdr.wf.decls hdr.wf.len hdr.wf.args hg
    (Value.WellFormed.arityOk hg)

/-- `SubstHdr.wfInst` for the second instantiation. -/
theorem SubstHdr.wfInst' {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdr D Δ Γ T_d αs αs' τs τs') {g : Value}
    (hg : g.WellFormed D T_d.boundTyVarCtx) :
    (g.substDecl T_d αs' τs').WellFormed D Δ :=
  Value.WellFormed.substDecl hdr.wf.decls hdr.wf.len' hdr.wf.args' hg
    (Value.WellFormed.arityOk hg)

/-- The header's variance transport itself: the two instantiations of any
    well-varianced declared type are related at the polarity `p`. -/
theorem SubstHdr.transport {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdr D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {p : Variance} {f : Value} (hf : WfDeclTy D true p T_d f) :
    SharedSubtypeV D Δ Γ' p (f.substDecl T_d αs τs) (f.substDecl T_d αs' τs') :=
  hf.variance.substDeclShared hdr.shape
    (fun l hl => (hdr.lft l hl).mono hΓ)
    (fun j hj => (hdr.tyV j hj).mono hΓ)
    hdr.wf hf.wf hf.arity

/-! ### Inverting `WfVariance` at a known head

`WfVariance` states each constructor with an explicit `τ = …` equation, so
inverting it at a concrete head is a `cases` plus an `injection`. These are the
shapes `substDeclTrans` meets. Everything is at `shared = true`, which kills
`WfVariance-SharedLoan-Regular` and makes the `mutBorrow` promise premise vacuous
— exactly matching `SharedSubtype`, whose borrow promise is `Compat` only. -/

private theorem WfVariance.box_inv {shared p} {T_d : TypeDecl} {g : Value}
    (h : WfVariance D shared p T_d (.box g)) : WfVariance D shared p T_d g := by
  cases h with
  | box heq h => injection heq with hg; exact hg ▸ h
  | _ => simp only [reduceCtorEq] at *

private theorem WfVariance.tuple_inv {shared p} {T_d : TypeDecl} {gs : List Value}
    (h : WfVariance D shared p T_d (.tuple gs)) :
    ∀ i (hi : i < gs.length), WfVariance D shared p T_d gs[i] := by
  cases h with
  | tuple heq h => injection heq with hg; subst hg; exact h
  | _ => simp only [reduceCtorEq] at *

private theorem WfVariance.mutBorrow_inv {shared p} {T_d : TypeDecl}
    {α : Option Lifetime} {gp gc : Value}
    (h : WfVariance D shared p T_d (.mutBorrow α gp gc)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ p ≤ (T_d.lifetimes[i]).variance ∧
        WfVariance D shared p T_d gc := by
  cases h with
  | mutBorrow hi heq hname hle _ h =>
      injection heq with hα hp hc
      exact ⟨_, hi, by rw [hα, hname], hle, hc ▸ h⟩
  | _ => simp only [reduceCtorEq] at *

private theorem WfVariance.shrBorrow_inv {shared p} {T_d : TypeDecl}
    {α : Option Lifetime} {g : Value}
    (h : WfVariance D shared p T_d (.shrBorrow α g)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ p ≤ (T_d.lifetimes[i]).variance ∧
        WfVariance D true p T_d g := by
  cases h with
  | shrBorrow hi heq hname hle h =>
      injection heq with hα hg
      exact ⟨_, hi, by rw [hα, hname], hle, hg ▸ h⟩
  | _ => simp only [reduceCtorEq] at *

private theorem WfVariance.mutLoan_inv {shared p} {T_d : TypeDecl}
    {α : Option Lifetime} {g : Value}
    (h : WfVariance D shared p T_d (.mutLoan α g)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ p.reverse ≤ (T_d.lifetimes[i]).variance ∧
        WfVariance D shared p T_d g := by
  cases h with
  | mutLoan hi heq hname hle h =>
      injection heq with hα hg
      exact ⟨_, hi, by rw [hα, hname], hle, hg ▸ h⟩
  | _ => simp only [reduceCtorEq] at *

/-- At `shared = true` a shared loan carries no lifetime condition at all. -/
private theorem WfVariance.shrLoan_inv {p} {T_d : TypeDecl}
    {α : Option Lifetime} {g : Value}
    (h : WfVariance D true p T_d (.shrLoan α g)) : WfVariance D true p T_d g := by
  cases h with
  | shrLoanShared heq h => injection heq with _ hg; exact hg ▸ h
  | _ => simp only [reduceCtorEq] at *

/-- At `shared = false` the promise type of a mutable borrow *is* checked, at
    the reversed polarity. `mutBorrow_inv` drops that premise because the
    shared calculus's borrow promise is a `Compat` and the condition is
    vacuous there; `Subtype-MutableBorrow` has a real contravariant premise and
    needs it. -/
private theorem WfVariance.mutBorrow_inv_promise {p} {T_d : TypeDecl}
    {α : Option Lifetime} {gp gc : Value}
    (h : WfVariance D false p T_d (.mutBorrow α gp gc)) :
    WfVariance D false p.reverse T_d gp := by
  cases h with
  | mutBorrow _ heq _ _ hprom _ =>
      injection heq with _ hp _
      exact hp ▸ hprom rfl
  | _ => simp only [reduceCtorEq] at *

/-- At `shared = false` a shared loan carries the same lifetime condition as a
    mutable loan. -/
private theorem WfVariance.shrLoanRegular_inv {p} {T_d : TypeDecl}
    {α : Option Lifetime} {g : Value}
    (h : WfVariance D false p T_d (.shrLoan α g)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ p.reverse ≤ (T_d.lifetimes[i]).variance ∧
        WfVariance D false p T_d g := by
  cases h with
  | shrLoanRegular hi heq hname hle h =>
      injection heq with hα hg
      exact ⟨_, hi, by rw [hα, hname], hle, hg ▸ h⟩
  | _ => simp only [reduceCtorEq] at *

private theorem WfVariance.adt_inv {shared p} {T_d : TypeDecl} {U : String}
    {cs : List (Option Lifetime)} {gs : List Value}
    (h : WfVariance D shared p T_d (.adt U cs gs)) :
    cs.length = (D.lookup U).lifetimes.length ∧
      (∀ i (hi : i < cs.length), ∃ l, ∃ hl : l < T_d.lifetimes.length,
        cs[i] = some (T_d.lifetimes[l]).name ∧
          p.compose ((D.lookup U).lftVariance i) ≤ (T_d.lifetimes[l]).variance) ∧
      gs.length = (D.lookup U).typeVars.length ∧
      ∀ j (hj : j < gs.length),
        WfVariance D shared (p.compose ((D.lookup U).tyVarVariance j)) T_d gs[j] := by
  cases h with
  | adt heq hlα hl hlτ hg =>
      injection heq with hU hcs hgs
      subst hU; subst hcs; subst hgs
      exact ⟨hlα, hl, hlτ, hg⟩
  | _ => simp only [reduceCtorEq] at *

private theorem WfVariance.cons_inv {shared p} {T_d : TypeDecl} {U : String} {n : Nat}
    {cs : List (Option Lifetime)} {gs ws : List Value}
    (h : WfVariance D shared p T_d (.cons U n cs gs ws)) :
    WfVariance D shared p T_d (.adt U cs gs) ∧
      ∀ k (hk : k < ws.length), WfVariance D shared p T_d ws[k] := by
  cases h with
  | cons heq ha hw =>
      injection heq with hU hn hcs hgs hws
      subst hU; subst hn; subst hcs; subst hgs; subst hws
      exact ⟨ha, hw⟩
  | _ => simp only [reduceCtorEq] at *

/-! ### The same inversions, bundled with well-formedness

`Compat` does not follow from shape equality alone, so the transport
inductions below must carry the well-formedness of the declared type they walk
down. `WfDeclTy` bundles the two, and these are the inversions at each head. -/

theorem WfDeclTy.box_inv {shared p} {T_d : TypeDecl} {g : Value}
    (h : WfDeclTy D shared p T_d (.box g)) : WfDeclTy D shared p T_d g :=
  ⟨h.variance.box_inv, Value.WellFormed.box_iff.mp h.wf⟩

theorem WfDeclTy.tuple_inv {shared p} {T_d : TypeDecl} {gs : List Value}
    (h : WfDeclTy D shared p T_d (.tuple gs)) :
    ∀ i (hi : i < gs.length), WfDeclTy D shared p T_d gs[i] := fun i hi =>
  ⟨h.variance.tuple_inv i hi,
    Value.WellFormed.tuple_iff.mp h.wf gs[i] (List.getElem_mem hi)⟩

/-- The promise side of a mutable borrow is not *varianced* at `shared = true`,
    but it is still well formed — which is all the `Compat` premises need. -/
private theorem WfDeclTy.promise_wf {shared p} {T_d : TypeDecl} {α : Option Lifetime}
    {gp gc : Value} (h : WfDeclTy D shared p T_d (.mutBorrow α gp gc)) :
    gp.WellFormed D T_d.boundTyVarCtx :=
  (Value.WellFormed.mutBorrow_iff.mp h.wf).2.1

theorem WfDeclTy.mutBorrow_inv {shared p} {T_d : TypeDecl}
    {α : Option Lifetime} {gp gc : Value}
    (h : WfDeclTy D shared p T_d (.mutBorrow α gp gc)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ p ≤ (T_d.lifetimes[i]).variance ∧
        WfDeclTy D shared p T_d gc := by
  obtain ⟨i, hi, hα, hle, hg⟩ := h.variance.mutBorrow_inv
  exact ⟨i, hi, hα, hle, ⟨hg, (Value.WellFormed.mutBorrow_iff.mp h.wf).2.2⟩⟩

theorem WfDeclTy.shrBorrow_inv {shared p} {T_d : TypeDecl}
    {α : Option Lifetime} {g : Value}
    (h : WfDeclTy D shared p T_d (.shrBorrow α g)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ p ≤ (T_d.lifetimes[i]).variance ∧
        WfDeclTy D true p T_d g := by
  obtain ⟨i, hi, hα, hle, hg⟩ := h.variance.shrBorrow_inv
  exact ⟨i, hi, hα, hle, ⟨hg, Value.WellFormed.shrBorrow_iff.mp h.wf⟩⟩

theorem WfDeclTy.mutLoan_inv {shared p} {T_d : TypeDecl}
    {α : Option Lifetime} {g : Value}
    (h : WfDeclTy D shared p T_d (.mutLoan α g)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ p.reverse ≤ (T_d.lifetimes[i]).variance ∧
        WfDeclTy D shared p T_d g := by
  obtain ⟨i, hi, hα, hle, hg⟩ := h.variance.mutLoan_inv
  exact ⟨i, hi, hα, hle, ⟨hg, Value.WellFormed.mutLoan_iff.mp h.wf⟩⟩

private theorem WfDeclTy.shrLoan_inv {p} {T_d : TypeDecl} {α : Option Lifetime} {g : Value}
    (h : WfDeclTy D true p T_d (.shrLoan α g)) : WfDeclTy D true p T_d g :=
  ⟨h.variance.shrLoan_inv, Value.WellFormed.shrLoan_iff.mp h.wf⟩

theorem WfDeclTy.shrLoanRegular_inv {p} {T_d : TypeDecl}
    {α : Option Lifetime} {g : Value}
    (h : WfDeclTy D false p T_d (.shrLoan α g)) :
    ∃ i, ∃ hi : i < T_d.lifetimes.length,
      α = some (T_d.lifetimes[i]).name ∧ p.reverse ≤ (T_d.lifetimes[i]).variance ∧
        WfDeclTy D false p T_d g := by
  obtain ⟨i, hi, hα, hle, hg⟩ := h.variance.shrLoanRegular_inv
  exact ⟨i, hi, hα, hle, ⟨hg, Value.WellFormed.shrLoan_iff.mp h.wf⟩⟩

theorem WfDeclTy.mutBorrow_inv_promise {p} {T_d : TypeDecl}
    {α : Option Lifetime} {gp gc : Value}
    (h : WfDeclTy D false p T_d (.mutBorrow α gp gc)) :
    WfDeclTy D false p.reverse T_d gp :=
  ⟨h.variance.mutBorrow_inv_promise, h.promise_wf⟩

theorem WfDeclTy.adt_inv {shared p} {T_d : TypeDecl} {U : String}
    {cs : List (Option Lifetime)} {gs : List Value}
    (h : WfDeclTy D shared p T_d (.adt U cs gs)) :
    cs.length = (D.lookup U).lifetimes.length ∧
      (∀ i (hi : i < cs.length), ∃ l, ∃ hl : l < T_d.lifetimes.length,
        cs[i] = some (T_d.lifetimes[l]).name ∧
          p.compose ((D.lookup U).lftVariance i) ≤ (T_d.lifetimes[l]).variance) ∧
      gs.length = (D.lookup U).typeVars.length ∧
      ∀ j (hj : j < gs.length),
        WfDeclTy D shared (p.compose ((D.lookup U).tyVarVariance j)) T_d gs[j] := by
  obtain ⟨hlα, hcl, hlτ, hgl⟩ := h.variance.adt_inv
  exact ⟨hlα, hcl, hlτ, fun j hj =>
    ⟨hgl j hj, (Value.WellFormed.adt_iff.mp h.wf).2 gs[j] (List.getElem_mem hj)⟩⟩

theorem WfDeclTy.cons_inv {shared p} {T_d : TypeDecl} {U : String} {n : Nat}
    {cs : List (Option Lifetime)} {gs ws : List Value}
    (h : WfDeclTy D shared p T_d (.cons U n cs gs ws)) :
    WfDeclTy D shared p T_d (.adt U cs gs) ∧
      ∀ k (hk : k < ws.length), WfDeclTy D shared p T_d ws[k] := by
  obtain ⟨ha, hw⟩ := h.variance.cons_inv
  obtain ⟨hadt, -, hυ⟩ := Value.WellFormed.cons_iff.mp h.wf
  exact ⟨⟨ha, hadt⟩, fun k hk => ⟨hw k hk, hυ ws[k] (List.getElem_mem hk)⟩⟩

/-- The `shared = true` weakening, lifted to the bundle. -/
private theorem WfDeclTy.shared_mono {shared p} {T_d : TypeDecl} {f : Value}
    (h : WfDeclTy D shared p T_d f) : WfDeclTy D true p T_d f :=
  ⟨h.variance.shared_mono, h.wf⟩

/-- A lifetime bound by `U_d` is the name of one of `U_d`'s binders. -/
private theorem TypeDecl.exists_binder_of_mem_boundLifetimes {U_d : TypeDecl} {α : Lifetime}
    (hα : α ∈ U_d.boundLifetimes) :
    ∃ i, ∃ _ : i < U_d.lifetimes.length, (U_d.lifetimes[i]).name = α := by
  simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map] at hα
  obtain ⟨b, hb, hbname⟩ := hα
  obtain ⟨i, hi, hbi⟩ := List.getElem_of_mem hb
  exact ⟨i, hi, by rw [hbi]; exact hbname⟩

/-- **Variance composition.**  A declared type of `U` that is well-varianced for
    `U`'s own binders becomes well-varianced for `T_d`'s binders once `U`'s binders
    are instantiated by arguments that are themselves well-varianced for `T_d`.

    This is what lets `substDeclTrans` step through `Cons-Adt`/`Adt-Struct`: the
    field types compose (`TypeDecl.fieldTypes_substDecl`), so the *same* header
    applies at the composed declared type — but only if that composed type is
    well-varianced, which is exactly this lemma.

    The conclusion is always at `shared = true`; a `false` premise is absorbed
    because a shared loan needs no lifetime condition at `true`. -/
private theorem WfVariance.substDecl_wf {T_d U_d : TypeDecl} {p : Variance} {U : String}
    {βs : List (Option Lifetime)} {υs : List Value}
    (hU : D.lookup U = U_d)
    (hnd : (U_d.lifetimes.map LftBinder.name).Nodup)
    (hndt : (U_d.typeVars.map TyVarBinder.name).Nodup)
    (hadt : WfVariance D true p T_d (.adt U βs υs)) :
    ∀ {sh : Bool} {q : Variance} {g : Value}, WfVariance D sh q U_d g →
      (∀ a ∈ g.allLifetimes, a ∈ U_d.boundLifetimes) →
      WfVariance D true (p.compose q) T_d (g.substDecl U_d βs υs) := by
  obtain ⟨hlα, hcl, hlτ, hgl⟩ := hadt.adt_inv
  rw [hU] at hlα hcl hlτ hgl
  clear hU hadt
  intro sh q g h
  induction h with
  | lit heq =>
      subst heq
      intro _
      simp only [Value.substDecl]
      exact .lit rfl
  | @var _ _ _ _ _ i hi heq hname hle =>
      subst heq; subst hname
      intro _
      have hiυ : i < υs.length := by omega
      simp only [Value.substDecl, TypeDecl.tyArg_getElem hndt hi,
        List.getElem?_eq_getElem hiυ, Option.getD_some]
      refine (hgl i hiυ).of_le (Variance.compose_le_compose_right ?_ p)
      rw [TypeDecl.tyVarVariance_getElem hi]
      exact hle
  | @tuple _ _ _ _ τs heq _ ih =>
      subst heq
      intro hb
      simp only [Value.substDecl]
      refine .tuple rfl (fun i hi => ?_)
      have hi' : i < τs.length := by simpa only [List.length_map] using hi
      simpa only [List.getElem_map] using
        ih i hi' hnd hndt hlα hcl hlτ hgl (fun a ha => hb a (by
          simpa only [Value.allLifetimes] using
            Values.mem_foldl_allLifetimes (List.getElem_mem hi') ha))
  | @mutBorrow _ _ _ _ _ _ _ i hi heq hname hle _ _ _ ihc =>
      subst heq; subst hname
      intro hb
      have hiβ : i < βs.length := by omega
      obtain ⟨l, hl, hβ, hle'⟩ := hcl i hiβ
      simp only [Value.substDecl, Option.bind_some, TypeDecl.lftArg_getElem hnd hi,
        List.getElem?_eq_getElem hiβ, Option.getD_some, hβ]
      refine .mutBorrow hl rfl rfl ?_ (fun hs => absurd hs (by simp))
        (ihc hnd hndt hlα hcl hlτ hgl (fun a ha => hb a (by
          simpa only [Value.allLifetimes] using Finset.mem_union_right _ ha)))
      refine Variance.le_trans (Variance.compose_le_compose_right ?_ p) hle'
      rw [TypeDecl.lftVariance_getElem hi]
      exact hle
  | @shrBorrow _ _ _ _ _ _ i hi heq hname hle _ ih =>
      subst heq; subst hname
      intro hb
      have hiβ : i < βs.length := by omega
      obtain ⟨l, hl, hβ, hle'⟩ := hcl i hiβ
      simp only [Value.substDecl, Option.bind_some, TypeDecl.lftArg_getElem hnd hi,
        List.getElem?_eq_getElem hiβ, Option.getD_some, hβ]
      refine .shrBorrow hl rfl rfl ?_
        (ih hnd hndt hlα hcl hlτ hgl (fun a ha => hb a (by
          simpa only [Value.allLifetimes] using Finset.mem_union_right _ ha)))
      refine Variance.le_trans (Variance.compose_le_compose_right ?_ p) hle'
      rw [TypeDecl.lftVariance_getElem hi]
      exact hle
  | @mutLoan _ _ _ _ _ _ i hi heq hname hle _ ih =>
      subst heq; subst hname
      intro hb
      have hiβ : i < βs.length := by omega
      obtain ⟨l, hl, hβ, hle'⟩ := hcl i hiβ
      simp only [Value.substDecl, Option.bind_some, TypeDecl.lftArg_getElem hnd hi,
        List.getElem?_eq_getElem hiβ, Option.getD_some, hβ]
      refine .mutLoan hl rfl rfl ?_
        (ih hnd hndt hlα hcl hlτ hgl (fun a ha => hb a (by
          simpa only [Value.allLifetimes] using Finset.mem_union_right _ ha)))
      rw [Variance.compose_reverse]
      refine Variance.le_trans (Variance.compose_le_compose_right ?_ p) hle'
      rw [TypeDecl.lftVariance_getElem hi]
      exact hle
  | @shrLoanRegular _ _ _ _ _ i hi heq hname hle _ ih =>
      subst heq; subst hname
      intro hb
      have hiβ : i < βs.length := by omega
      obtain ⟨l, hl, hβ, hle'⟩ := hcl i hiβ
      simp only [Value.substDecl, Option.bind_some, TypeDecl.lftArg_getElem hnd hi,
        List.getElem?_eq_getElem hiβ, Option.getD_some, hβ]
      exact .shrLoanShared rfl
        (ih hnd hndt hlα hcl hlτ hgl (fun a ha => hb a (by
          simpa only [Value.allLifetimes] using Finset.mem_union_right _ ha)))
  | @shrLoanShared _ _ _ α τ₀ heq _ ih =>
      subst heq
      intro hb
      /- `WfVariance-SharedLoan-Shared` puts no condition on the loan's lifetime,
         so its boundedness has to come from the hypothesis: without it the
         substituted lifetime could be `∅`, for which the rule does not apply. -/
      have hα := hb α (by simp [Value.allLifetimes])
      obtain ⟨i, hi, hname⟩ := TypeDecl.exists_binder_of_mem_boundLifetimes hα
      subst hname
      have hiβ : i < βs.length := by omega
      obtain ⟨l, hl, hβ, hle'⟩ := hcl i hiβ
      simp only [Value.substDecl, Option.bind_some, TypeDecl.lftArg_getElem hnd hi,
        List.getElem?_eq_getElem hiβ, Option.getD_some, hβ]
      exact .shrLoanShared rfl
        (ih hnd hndt hlα hcl hlτ hgl (fun a ha => hb a (by
          simpa only [Value.allLifetimes] using Finset.mem_union_right _ ha)))
  | box heq _ ih =>
      subst heq
      intro hb
      simp only [Value.substDecl]
      exact .box rfl (ih hnd hndt hlα hcl hlτ hgl (fun a ha => hb a (by
        simpa only [Value.allLifetimes] using ha)))
  | @adt _ _ _ _ U' cs gs heq hlenα hl hlenτ _ ih =>
      subst heq
      intro hb
      simp only [Value.substDecl]
      refine .adt rfl (by simpa only [List.length_map] using hlenα) ?_
        (by simpa only [List.length_map] using hlenτ) ?_
      · intro i hi
        simp only [List.length_map] at hi
        obtain ⟨j, hj, hcs, hcle⟩ := hl i hi
        have hjβ : j < βs.length := by omega
        obtain ⟨m, hm, hβ, hle'⟩ := hcl j hjβ
        refine ⟨m, hm, ?_, ?_⟩
        · rw [List.getElem_map, hcs, Option.bind_some,
            TypeDecl.lftArg_getElem hnd hj, List.getElem?_eq_getElem hjβ,
            Option.getD_some, hβ]
        · rw [Variance.compose_assoc]
          refine Variance.le_trans (Variance.compose_le_compose_right ?_ p) hle'
          rw [TypeDecl.lftVariance_getElem hj]
          exact hcle
      · intro j hj
        simp only [List.length_map] at hj
        simp only [List.getElem_map]
        rw [Variance.compose_assoc]
        exact ih j hj hnd hndt hlα hcl hlτ hgl (fun a ha => hb a (by
          simpa only [Value.allLifetimes] using
            Finset.mem_union_right _ (Values.mem_foldl_allLifetimes
              (List.getElem_mem hj) ha)))
  | @cons _ _ _ _ _ _ _ _ υs heq _ _ iha ihw =>
      subst heq
      intro hb
      have iha' := iha hnd hndt hlα hcl hlτ hgl (fun a ha => hb a (by
        simp only [Value.allLifetimes] at ha ⊢
        exact Finset.mem_union_left _ ha))
      simp only [Value.substDecl] at iha' ⊢
      refine .cons rfl iha' (fun k hk => ?_)
      have hk' : k < υs.length := by simpa only [List.length_map] using hk
      simpa only [List.getElem_map] using
        ihw k hk' hnd hndt hlα hcl hlτ hgl (fun a ha => hb a (by
          simpa only [Value.allLifetimes] using
            Finset.mem_union_right _ (Values.mem_foldl_allLifetimes
              (List.getElem_mem hk') ha)))
  | bot heq =>
      subst heq
      intro _
      simp only [Value.substDecl]
      exact .bot rfl


private theorem WfVariance.substDecl_wf_gen {T_d U_d : TypeDecl} {p : Variance} {U : String}
    {βs : List (Option Lifetime)} {υs : List Value}
    (hU : D.lookup U = U_d)
    (hnd : (U_d.lifetimes.map LftBinder.name).Nodup)
    (hndt : (U_d.typeVars.map TyVarBinder.name).Nodup)
    (hadt : WfVariance D false p T_d (.adt U βs υs)) :
    ∀ {sh : Bool} {q : Variance} {g : Value}, WfVariance D sh q U_d g →
      (∀ a ∈ g.allLifetimes, a ∈ U_d.boundLifetimes) →
      WfVariance D sh (p.compose q) T_d (g.substDecl U_d βs υs) := by
  obtain ⟨hlα, hcl, hlτ, hgl⟩ := hadt.adt_inv
  rw [hU] at hlα hcl hlτ hgl
  clear hU hadt
  intro sh q g h
  induction h with
  | lit heq =>
      subst heq
      intro _
      simp only [Value.substDecl]
      exact .lit rfl
  | @var _ _ _ _ _ i hi heq hname hle =>
      subst heq; subst hname
      intro _
      have hiυ : i < υs.length := by omega
      simp only [Value.substDecl, TypeDecl.tyArg_getElem hndt hi,
        List.getElem?_eq_getElem hiυ, Option.getD_some]
      refine WfVariance.any_flag ?_
      refine (hgl i hiυ).of_le (Variance.compose_le_compose_right ?_ p)
      rw [TypeDecl.tyVarVariance_getElem hi]
      exact hle
  | @tuple _ _ _ _ τs heq _ ih =>
      subst heq
      intro hb
      simp only [Value.substDecl]
      refine .tuple rfl (fun i hi => ?_)
      have hi' : i < τs.length := by simpa only [List.length_map] using hi
      simpa only [List.getElem_map] using
        ih i hi' hnd hndt hlα hcl hlτ hgl (fun a ha => hb a (by
          simpa only [Value.allLifetimes] using
            Values.mem_foldl_allLifetimes (List.getElem_mem hi') ha))
  | @mutBorrow _ _ _ _ _ _ _ i hi heq hname hle _ _ ihp ihc =>
      subst heq; subst hname
      intro hb
      have hiβ : i < βs.length := by omega
      obtain ⟨l, hl, hβ, hle'⟩ := hcl i hiβ
      simp only [Value.substDecl, Option.bind_some, TypeDecl.lftArg_getElem hnd hi,
        List.getElem?_eq_getElem hiβ, Option.getD_some, hβ]
      refine .mutBorrow hl rfl rfl ?_
        (fun hs => by
          rw [Variance.compose_reverse]
          exact ihp hs hnd hndt hlα hcl hlτ hgl (fun a ha => hb a (by
            simpa only [Value.allLifetimes] using
              Finset.mem_union_left _ (Finset.mem_union_right _ ha)))
        )
        (ihc hnd hndt hlα hcl hlτ hgl (fun a ha => hb a (by
          simpa only [Value.allLifetimes] using Finset.mem_union_right _ ha)))
      refine Variance.le_trans (Variance.compose_le_compose_right ?_ p) hle'
      rw [TypeDecl.lftVariance_getElem hi]
      exact hle
  | @shrBorrow _ _ _ _ _ _ i hi heq hname hle _ ih =>
      subst heq; subst hname
      intro hb
      have hiβ : i < βs.length := by omega
      obtain ⟨l, hl, hβ, hle'⟩ := hcl i hiβ
      simp only [Value.substDecl, Option.bind_some, TypeDecl.lftArg_getElem hnd hi,
        List.getElem?_eq_getElem hiβ, Option.getD_some, hβ]
      refine .shrBorrow hl rfl rfl ?_
        (ih hnd hndt hlα hcl hlτ hgl (fun a ha => hb a (by
          simpa only [Value.allLifetimes] using Finset.mem_union_right _ ha)))
      refine Variance.le_trans (Variance.compose_le_compose_right ?_ p) hle'
      rw [TypeDecl.lftVariance_getElem hi]
      exact hle
  | @mutLoan _ _ _ _ _ _ i hi heq hname hle _ ih =>
      subst heq; subst hname
      intro hb
      have hiβ : i < βs.length := by omega
      obtain ⟨l, hl, hβ, hle'⟩ := hcl i hiβ
      simp only [Value.substDecl, Option.bind_some, TypeDecl.lftArg_getElem hnd hi,
        List.getElem?_eq_getElem hiβ, Option.getD_some, hβ]
      refine .mutLoan hl rfl rfl ?_
        (ih hnd hndt hlα hcl hlτ hgl (fun a ha => hb a (by
          simpa only [Value.allLifetimes] using Finset.mem_union_right _ ha)))
      rw [Variance.compose_reverse]
      refine Variance.le_trans (Variance.compose_le_compose_right ?_ p) hle'
      rw [TypeDecl.lftVariance_getElem hi]
      exact hle
  | @shrLoanRegular _ _ _ _ _ i hi heq hname hle _ ih =>
      subst heq; subst hname
      intro hb
      have hiβ : i < βs.length := by omega
      obtain ⟨l, hl, hβ, hle'⟩ := hcl i hiβ
      simp only [Value.substDecl, Option.bind_some, TypeDecl.lftArg_getElem hnd hi,
        List.getElem?_eq_getElem hiβ, Option.getD_some, hβ]
      refine .shrLoanRegular hl rfl rfl ?_
        (ih hnd hndt hlα hcl hlτ hgl (fun a ha => hb a (by
          simpa only [Value.allLifetimes] using Finset.mem_union_right _ ha)))
      rw [Variance.compose_reverse]
      refine Variance.le_trans (Variance.compose_le_compose_right ?_ p) hle'
      rw [TypeDecl.lftVariance_getElem hi]
      exact hle
  | @shrLoanShared _ _ _ α τ₀ heq _ ih =>
      subst heq
      intro hb
      /- `WfVariance-SharedLoan-Shared` puts no condition on the loan's lifetime,
         so its boundedness has to come from the hypothesis: without it the
         substituted lifetime could be `∅`, for which the rule does not apply. -/
      have hα := hb α (by simp [Value.allLifetimes])
      obtain ⟨i, hi, hname⟩ := TypeDecl.exists_binder_of_mem_boundLifetimes hα
      subst hname
      have hiβ : i < βs.length := by omega
      obtain ⟨l, hl, hβ, hle'⟩ := hcl i hiβ
      simp only [Value.substDecl, Option.bind_some, TypeDecl.lftArg_getElem hnd hi,
        List.getElem?_eq_getElem hiβ, Option.getD_some, hβ]
      exact .shrLoanShared rfl
        (ih hnd hndt hlα hcl hlτ hgl (fun a ha => hb a (by
          simpa only [Value.allLifetimes] using Finset.mem_union_right _ ha)))
  | box heq _ ih =>
      subst heq
      intro hb
      simp only [Value.substDecl]
      exact .box rfl (ih hnd hndt hlα hcl hlτ hgl (fun a ha => hb a (by
        simpa only [Value.allLifetimes] using ha)))
  | @adt _ _ _ _ U' cs gs heq hlenα hl hlenτ _ ih =>
      subst heq
      intro hb
      simp only [Value.substDecl]
      refine .adt rfl (by simpa only [List.length_map] using hlenα) ?_
        (by simpa only [List.length_map] using hlenτ) ?_
      · intro i hi
        simp only [List.length_map] at hi
        obtain ⟨j, hj, hcs, hcle⟩ := hl i hi
        have hjβ : j < βs.length := by omega
        obtain ⟨m, hm, hβ, hle'⟩ := hcl j hjβ
        refine ⟨m, hm, ?_, ?_⟩
        · rw [List.getElem_map, hcs, Option.bind_some,
            TypeDecl.lftArg_getElem hnd hj, List.getElem?_eq_getElem hjβ,
            Option.getD_some, hβ]
        · rw [Variance.compose_assoc]
          refine Variance.le_trans (Variance.compose_le_compose_right ?_ p) hle'
          rw [TypeDecl.lftVariance_getElem hj]
          exact hcle
      · intro j hj
        simp only [List.length_map] at hj
        simp only [List.getElem_map]
        rw [Variance.compose_assoc]
        exact ih j hj hnd hndt hlα hcl hlτ hgl (fun a ha => hb a (by
          simpa only [Value.allLifetimes] using
            Finset.mem_union_right _ (Values.mem_foldl_allLifetimes
              (List.getElem_mem hj) ha)))
  | @cons _ _ _ _ _ _ _ _ υs' heq _ _ iha ihw =>
      subst heq
      intro hb
      have iha' := iha hnd hndt hlα hcl hlτ hgl (fun a ha => hb a (by
        simp only [Value.allLifetimes] at ha ⊢
        exact Finset.mem_union_left _ ha))
      simp only [Value.substDecl] at iha' ⊢
      refine .cons rfl iha' (fun k hk => ?_)
      have hk' : k < υs'.length := by simpa only [List.length_map] using hk
      simpa only [List.getElem_map] using
        ihw k hk' hnd hndt hlα hcl hlτ hgl (fun a ha => hb a (by
          simpa only [Value.allLifetimes] using
            Finset.mem_union_right _ (Values.mem_foldl_allLifetimes
              (List.getElem_mem hk') ha)))
  | bot heq =>
      subst heq
      intro _
      simp only [Value.substDecl]
      exact .bot rfl

/-- The declared field types of any constructor index are well-varianced.
    Undeclared types are covered too: the default declaration has no
    constructors, so the membership hypothesis is vacuous. -/
theorem DeclCtx.WellFormed.ctor_wfVariance (hD : D.WellFormed) (U : String) (n : Nat)
    {τ : Value} (hτ : τ ∈ ((D.lookup U).ctor n).fields) :
    WfVariance D false .covariant (D.lookup U) τ := by
  by_cases hmem : D.Mem U
  · refine (hD.1 U hmem).2.2.1 ((D.lookup U).ctor n) ?_ τ hτ
    simp only [TypeDecl.ctor] at hτ ⊢
    cases hn : (D.lookup U).constructors[n]? with
    | none => rw [hn] at hτ; simp at hτ
    | some C => simpa using List.mem_of_getElem? hn
  · exfalso
    have hdef : D.lookup U = TypeDecl.default := by
      simp only [DeclCtx.lookup]
      cases hU : D.types U with
      | none => rfl
      | some _ => exact absurd (by simp [DeclCtx.Mem, hU]) hmem
    rw [hdef] at hτ
    simp [TypeDecl.ctor, TypeDecl.default] at hτ

theorem DeclCtx.WellFormed.lookup_nodup (hD : D.WellFormed) (U : String) :
    ((D.lookup U).lifetimes.map LftBinder.name).Nodup ∧
      ((D.lookup U).typeVars.map TyVarBinder.name).Nodup := by
  by_cases hmem : D.Mem U
  · exact ⟨(hD.1 U hmem).1.2.2.2.1, (hD.1 U hmem).1.2.2.2.2.1⟩
  · have hdef : D.lookup U = TypeDecl.default := by
      simp only [DeclCtx.lookup]
      cases hU : D.types U with
      | none => rfl
      | some _ => exact absurd (by simp [DeclCtx.Mem, hU]) hmem
    rw [hdef]
    exact ⟨by simp [TypeDecl.default], by simp [TypeDecl.default]⟩

/-- Every lifetime of a declared field type is bound by the declaration: this is
    the first conjunct of `TypeDecl.Consistent`, and it is what
    `WfVariance.substDecl_wf` needs, since `WfVariance-SharedLoan-Shared` imposes
    no condition of its own on a shared loan's lifetime. -/
private theorem DeclCtx.WellFormed.ctor_field_bound (hD : D.WellFormed) (U : String) (n : Nat)
    {τ : Value} (hτ : τ ∈ ((D.lookup U).ctor n).fields) :
    ∀ a ∈ τ.allLifetimes, a ∈ (D.lookup U).boundLifetimes := by
  by_cases hmem : D.Mem U
  · have hC : ((D.lookup U).ctor n) ∈ (D.lookup U).constructors := by
      simp only [TypeDecl.ctor] at hτ ⊢
      cases hn : (D.lookup U).constructors[n]? with
      | none => rw [hn] at hτ; simp at hτ
      | some C => simpa using List.mem_of_getElem? hn
    exact fun a ha => ((hD.1 U hmem).1.1 _ hC τ hτ).1 ha
  · exfalso
    have hdef : D.lookup U = TypeDecl.default := by
      simp only [DeclCtx.lookup]
      cases hU : D.types U with
      | none => rfl
      | some _ => exact absurd (by simp [DeclCtx.Mem, hU]) hmem
    rw [hdef] at hτ
    simp [TypeDecl.ctor, TypeDecl.default] at hτ

/-- **An instantiated field type inherits the variance of the ADT it comes from.**
    This is `WfVariance.substDecl_wf` at the declared field types, and it is what
    `substDeclTrans` needs in its `Cons-Adt` and `Adt-Struct` cases. -/
private theorem WfVariance.fieldType_wf (hD : D.WellFormed) {T_d : TypeDecl} {p : Variance}
    {U : String} {βs : List (Option Lifetime)} {υs : List Value}
    (hadt : WfVariance D true p T_d (.adt U βs υs)) {n k : Nat}
    (hk : k < ((D.lookup U).fieldTypes n βs υs).length) :
    WfVariance D true p T_d (((D.lookup U).fieldTypes n βs υs)[k]) := by
  obtain ⟨hnd, hndt⟩ := hD.lookup_nodup U
  simp only [TypeDecl.fieldTypes, List.length_map] at hk
  simp only [TypeDecl.fieldTypes, List.getElem_map]
  have hg := (hD.ctor_wfVariance U n (List.getElem_mem hk)).shared_mono
  have hres := WfVariance.substDecl_wf rfl hnd hndt hadt hg
    (hD.ctor_field_bound U n (List.getElem_mem hk))
  rwa [Variance.compose_covariant] at hres

/-- The `shared = false` companion of `fieldType_wf`, for the full subtyping
    transport. No `shared_mono` is needed: `ctor_wfVariance` already delivers a
    `false` derivation. -/
private theorem WfVariance.fieldType_wf_false (hD : D.WellFormed) {T_d : TypeDecl} {p : Variance}
    {U : String} {βs : List (Option Lifetime)} {υs : List Value}
    (hadt : WfVariance D false p T_d (.adt U βs υs)) {n k : Nat}
    (hk : k < ((D.lookup U).fieldTypes n βs υs).length) :
    WfVariance D false p T_d (((D.lookup U).fieldTypes n βs υs)[k]) := by
  obtain ⟨hnd, hndt⟩ := hD.lookup_nodup U
  simp only [TypeDecl.fieldTypes, List.length_map] at hk
  simp only [TypeDecl.fieldTypes, List.getElem_map]
  have hg := hD.ctor_wfVariance U n (List.getElem_mem hk)
  have hres := WfVariance.substDecl_wf_gen rfl hnd hndt hadt hg
    (hD.ctor_field_bound U n (List.getElem_mem hk))
  rwa [Variance.compose_covariant] at hres

/-- The bundled companion of `WfVariance.fieldType_wf`: an instantiated field
    type is well formed at `T_d`'s binders because the ADT it comes from is. -/
private theorem WfDeclTy.fieldType (hD : D.WellFormed) {shared : Bool} {T_d : TypeDecl}
    {p : Variance} {U : String} {βs : List (Option Lifetime)} {υs : List Value}
    (hadt : WfDeclTy D shared p T_d (.adt U βs υs)) {n k : Nat}
    (hk : k < ((D.lookup U).fieldTypes n βs υs).length) :
    WfDeclTy D true p T_d (((D.lookup U).fieldTypes n βs υs)[k]) :=
  ⟨WfVariance.fieldType_wf hD hadt.variance.shared_mono hk,
    TypeDecl.fieldTypes_wellFormed hD hadt.wf k hk⟩

/-- Every declared field type of every constructor is a `WfDeclTy` of its own
    declaration, at covariant polarity and `shared = true`. -/
theorem DeclCtx.WellFormed.ctor_wfDeclTy (hD : D.WellFormed) (U : String) (n : Nat)
    {τ : Value} (hτ : τ ∈ ((D.lookup U).ctor n).fields) :
    WfDeclTy D true .covariant (D.lookup U) τ :=
  ⟨(hD.ctor_wfVariance U n hτ).shared_mono, hD.ctor_wellFormed U n hτ⟩

/-- The `shared = false` companion of `WfDeclTy.fieldType`. -/
theorem WfDeclTy.fieldType_false (hD : D.WellFormed) {T_d : TypeDecl}
    {p : Variance} {U : String} {βs : List (Option Lifetime)} {υs : List Value}
    (hadt : WfDeclTy D false p T_d (.adt U βs υs)) {n k : Nat}
    (hk : k < ((D.lookup U).fieldTypes n βs υs).length) :
    WfDeclTy D false p T_d (((D.lookup U).fieldTypes n βs υs)[k]) :=
  ⟨WfVariance.fieldType_wf_false hD hadt.variance hk,
    TypeDecl.fieldTypes_wellFormed hD hadt.wf k hk⟩

/-- The header comparison for a lifetime binder, read at the polarity the
    position demands. -/
theorem SubstHdr.lftAt {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdr D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {i : Nat} (hi : i < T_d.lifetimes.length) {q : Variance}
    (hq : q ≤ (T_d.lifetimes[i]).variance) :
    LftComp Γ' q (T_d.lftArg αs (T_d.lifetimes[i]).name)
      (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
  LftComp.of_le hq ((hdr.lft i hi).mono hΓ)

/-- The list of shapes is determined by any list of variance-indexed
    comparisons: each `SharedSubtypeV` implies `Compat`, hence equal shapes. -/
theorem SharedSubtypeV.map_shape {Γ : LftCtx} {ps : Nat → Variance}
    {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length), SharedSubtypeV D Δ Γ (ps j) τs[j] (τs'[j]'(by omega))) :
    τs.map Value.shape = τs'.map Value.shape := by
  refine List.ext_getElem (by simp [hlen]) (fun i h₀ h₁ => ?_)
  simp only [List.length_map] at h₀ h₁
  simp only [List.getElem_map]
  exact (hτ i h₀).toShape

/-- **Building a `SubstHdr` from the *positional* premises of `SharedSubtype-Adt`.**

The subtyping rules compare the argument lists positionally, while `SubstHdr`
reads them by binder name; `TypeDecl.lftArg_bridge` and `TypeDecl.tyArg_getElem`
mediate. A binder whose position is out of range of the supplied arguments
receives `.var` on both sides, where all four transports are the identity. -/
theorem SubstHdr.ofPositional {Γ : LftCtx} {T_d : TypeDecl}
    (hndl : (T_d.lifetimes.map LftBinder.name).Nodup)
    (hndt : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hwf : SubstWfOk D T_d Δ τs τs')
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hpost : ∀ j (hj : j < τs.length),
      Variance.covariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
        SharedSubtype D Δ Γ' w τs[j] → SharedSubtype D Δ Γ' w (τs'[j]'(by omega)))
    (hpostRev : ∀ j (hj : j < τs.length),
      Variance.contravariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
        SharedSubtype D Δ Γ' w (τs'[j]'(by omega)) → SharedSubtype D Δ Γ' w τs[j])
    (hpre : ∀ j (hj : j < τs.length),
      Variance.covariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
        SharedSubtype D Δ Γ' (τs'[j]'(by omega)) w → SharedSubtype D Δ Γ' τs[j] w)
    (hpreRev : ∀ j (hj : j < τs.length),
      Variance.contravariant ≤ T_d.tyVarVariance j →
      ∀ {Γ' : LftCtx} {w : Value}, Ctx.Le Γ Γ' →
        SharedSubtype D Δ Γ' τs[j] w → SharedSubtype D Δ Γ' (τs'[j]'(by omega)) w) :
    SubstHdr D Δ Γ T_d αs αs' τs τs' := by
  have hin : ∀ j (hj : j < T_d.typeVars.length) (hlt : j < τs.length),
      tyD T_d τs j hj = τs[j] ∧ tyD T_d τs' j hj = τs'[j]'(by omega) := by
    intro j hj hlt
    constructor
    · simp only [tyD, TypeDecl.tyArg_getElem hndt hj, List.getElem?_eq_getElem hlt,
        Option.getD_some]
    · simp only [tyD, TypeDecl.tyArg_getElem hndt hj,
        List.getElem?_eq_getElem (show j < τs'.length by omega), Option.getD_some]
  have hout : ∀ j (hj : j < T_d.typeVars.length), ¬ j < τs.length →
      tyD T_d τs j hj = tyD T_d τs' j hj := by
    intro j hj hlt
    have h₁ : τs[j]? = none := List.getElem?_eq_none (by omega)
    have h₂ : τs'[j]? = none := List.getElem?_eq_none (by omega)
    simp only [tyD, TypeDecl.tyArg_getElem hndt hj, h₁, h₂]
  have hvar : ∀ j (hj : j < T_d.typeVars.length) (hlt : j < τs.length),
      (T_d.typeVars[j]).variance = T_d.tyVarVariance j :=
    fun j hj _ => (TypeDecl.tyVarVariance_getElem hj).symm
  refine ⟨hwf, TypeDecl.lftArg_bridge hndl hlenα hα, ?_, ?_, ?_, ?_⟩
  · intro j hj hp Γ' w hΓ h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).2]
      rw [(hin j hj hlt).1] at h
      exact hpost j hlt ((hvar j hj hlt) ▸ hp) hΓ h
    · rw [← hout j hj hlt]; exact h
  · intro j hj hp Γ' w hΓ h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).1]
      rw [(hin j hj hlt).2] at h
      exact hpostRev j hlt ((hvar j hj hlt) ▸ hp) hΓ h
    · rw [hout j hj hlt]; exact h
  · intro j hj hp Γ' w hΓ h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).1]
      rw [(hin j hj hlt).2] at h
      exact hpre j hlt ((hvar j hj hlt) ▸ hp) hΓ h
    · rw [hout j hj hlt]; exact h
  · intro j hj hp Γ' w hΓ h
    by_cases hlt : j < τs.length
    · rw [(hin j hj hlt).2]
      rw [(hin j hj hlt).1] at h
      exact hpreRev j hlt ((hvar j hj hlt) ▸ hp) hΓ h
    · rw [← hout j hj hlt]; exact h

/-- **The `f = .var a` case of `substDeclTrans`.**  It needs no recursion at all:
    the composed header hypotheses are exactly the four statements, and the
    `WfVariance-Var` premise `p ≤ variance` upgrades the polarity side condition
    to the declared variance the header is stated at. -/
private theorem SubstHdr.varTrans {Γ Γ' : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdr D Δ Γ T_d αs αs' τs τs') (hΓ : Ctx.Le Γ Γ')
    {p : Variance} {a : String} (hf : WfDeclTy D true p T_d (.var a))
    {v w : Value} (d : SharedSubtype D Δ Γ' v w) :
    (.covariant ≤ p → w = (Value.var a).substDecl T_d αs τs →
       SharedSubtype D Δ Γ' v ((Value.var a).substDecl T_d αs' τs')) ∧
    (.contravariant ≤ p → w = (Value.var a).substDecl T_d αs' τs' →
       SharedSubtype D Δ Γ' v ((Value.var a).substDecl T_d αs τs)) ∧
    (.covariant ≤ p → v = (Value.var a).substDecl T_d αs' τs' →
       SharedSubtype D Δ Γ' ((Value.var a).substDecl T_d αs τs) w) ∧
    (.contravariant ≤ p → v = (Value.var a).substDecl T_d αs τs →
       SharedSubtype D Δ Γ' ((Value.var a).substDecl T_d αs' τs') w) := by
  cases hf.variance with
  | @var _ _ _ _ _ i hi heq hname hle =>
      injection heq with ha
      subst ha
      have hsub : ∀ (βs : List (Option Lifetime)) (ρs : List Value),
          (Value.var a).substDecl T_d βs ρs = tyD T_d ρs i hi := by
        intro _ _
        simp only [Value.substDecl, tyD, hname]
      simp only [hsub]
      exact ⟨fun hp he => hdr.post i hi (Variance.le_trans hp hle) hΓ (he ▸ d),
        fun hp he => hdr.postRev i hi (Variance.le_trans hp hle) hΓ (he ▸ d),
        fun hp he => hdr.pre i hi (Variance.le_trans hp hle) hΓ (he ▸ d),
        fun hp he => hdr.preRev i hi (Variance.le_trans hp hle) hΓ (he ▸ d)⟩
  | _ => simp only [reduceCtorEq] at *

/-- **Composing an arbitrary derivation with an ADT header's variance transport.**

Writing `A = σ(f)` and `B = σ'(f)` for the two instantiations of a well-varianced
declared type `f`, `WfVariance.substDeclShared` gives `SharedSubtypeV p A B`. The
four conjuncts below are the four ways of composing that transport onto one side
of an arbitrary derivation; `.covariant ≤ p` is exactly "the transport supplies
`A ≤ B`" and `.contravariant ≤ p` is "it supplies `B ≤ A`" (`Variance.Le` has
invariance at the top). At the variance-indexed level the two conditions become
`q ≤ p` and `q.reverse ≤ p`.

The recursion is on the derivation alone. `f`, `p` and the header are
universally quantified, so the `consAdt`/`adtStruct` cases may jump to the field
types of a *different* declaration under a *different* header — which is what
makes this lemma possible at all. -/
theorem SharedSubtype.substDeclTrans (hD : D.WellFormed)
    {Γ : LftCtx} {T_d : TypeDecl}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hdr : SubstHdr D Δ Γ T_d αs αs' τs τs')
    {Γ₀ : LftCtx} {v₀ w₀ : Value} (d : SharedSubtype D Δ Γ₀ v₀ w₀) :
    Ctx.Le Γ Γ₀ → ∀ {p : Variance} {f : Value}, WfDeclTy D true p T_d f →
      (.covariant ≤ p → w₀ = f.substDecl T_d αs τs →
         SharedSubtype D Δ Γ₀ v₀ (f.substDecl T_d αs' τs')) ∧
      (.contravariant ≤ p → w₀ = f.substDecl T_d αs' τs' →
         SharedSubtype D Δ Γ₀ v₀ (f.substDecl T_d αs τs)) ∧
      (.covariant ≤ p → v₀ = f.substDecl T_d αs' τs' →
         SharedSubtype D Δ Γ₀ (f.substDecl T_d αs τs) w₀) ∧
      (.contravariant ≤ p → v₀ = f.substDecl T_d αs τs →
         SharedSubtype D Δ Γ₀ (f.substDecl T_d αs' τs') w₀) := by
  have hsh : ∀ g : Value,
      (Value.substDecl T_d αs τs g).shape = (Value.substDecl T_d αs' τs' g).shape :=
    Value.shape_substDecl hdr.shape
  refine SharedSubtype.rec
    (motive_1 := fun Γ' v w _ =>
      Ctx.Le Γ Γ' → ∀ {p : Variance} {f : Value}, WfDeclTy D true p T_d f →
        (.covariant ≤ p → w = f.substDecl T_d αs τs →
           SharedSubtype D Δ Γ' v (f.substDecl T_d αs' τs')) ∧
        (.contravariant ≤ p → w = f.substDecl T_d αs' τs' →
           SharedSubtype D Δ Γ' v (f.substDecl T_d αs τs)) ∧
        (.covariant ≤ p → v = f.substDecl T_d αs' τs' →
           SharedSubtype D Δ Γ' (f.substDecl T_d αs τs) w) ∧
        (.contravariant ≤ p → v = f.substDecl T_d αs τs →
           SharedSubtype D Δ Γ' (f.substDecl T_d αs' τs') w))
    (motive_2 := fun Γ' q a b _ =>
      Ctx.Le Γ Γ' → ∀ {p : Variance} {f : Value}, WfDeclTy D true p T_d f →
        (q ≤ p → b = f.substDecl T_d αs τs →
           SharedSubtypeV D Δ Γ' q a (f.substDecl T_d αs' τs')) ∧
        (q.reverse ≤ p → b = f.substDecl T_d αs' τs' →
           SharedSubtypeV D Δ Γ' q a (f.substDecl T_d αs τs)) ∧
        (q ≤ p → a = f.substDecl T_d αs' τs' →
           SharedSubtypeV D Δ Γ' q (f.substDecl T_d αs τs) b) ∧
        (q.reverse ≤ p → a = f.substDecl T_d αs τs →
           SharedSubtypeV D Δ Γ' q (f.substDecl T_d αs' τs') b))
    ?refl ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanLeft
    ?mutLoanRight ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?covariant ?contravariant ?invariant d
  case refl =>
      intro Γ' v w heq hΓ p f hf
      subst heq
      refine ⟨fun hp he => he ▸ ((hdr.transport hΓ hf).of_le hp).out_cov,
        fun hp he => he ▸ ((hdr.transport hΓ hf).of_le hp).out_contra,
        fun hp he => he ▸ ((hdr.transport hΓ hf).of_le hp).out_cov,
        fun hp he => he ▸ ((hdr.transport hΓ hf).of_le hp).out_contra⟩
  case mutBorrow =>
      intro Γ' v w α β τp τ'p τc τ'c he0 he1 hle hcp hs ih hΓ p f hf
      have d : SharedSubtype D Δ Γ' v w := .mutBorrow he0 he1 hle hcp hs
      subst he0; subst he1
      cases f with
      | mutBorrow γ gp gc =>
          obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutBorrow_inv
          have hcov : Variance.covariant ≤ p →
              LftLe Γ' (T_d.lftArg αs' (T_d.lifetimes[i]).name)
                (T_d.lftArg αs (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans hp hq)
          have hcon : Variance.contravariant ≤ p →
              LftLe Γ' (T_d.lftArg αs (T_d.lifetimes[i]).name)
                (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans hp hq)
          simp only [Value.substDecl, Option.bind_some]
          refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
          · injection he with hβ hgp hgc
            exact .mutBorrow rfl rfl (LftLe.trans (hcov hp) (hβ ▸ hle))
              (Compat.trans (hgp ▸ hcp) (hdr.compat hf.promise_wf))
              ((ih hΓ hg).1 hp hgc)
          · injection he with hβ hgp hgc
            exact .mutBorrow rfl rfl (LftLe.trans (hcon hp) (hβ ▸ hle))
              (Compat.trans (hgp ▸ hcp) (hdr.compat hf.promise_wf).symm)
              ((ih hΓ hg).2.1 hp hgc)
          · injection he with hα hgp hgc
            exact .mutBorrow rfl rfl (LftLe.trans (hα ▸ hle) (hcov hp))
              (Compat.trans (hdr.compat hf.promise_wf) (hgp ▸ hcp))
              ((ih hΓ hg).2.2.1 hp hgc)
          · injection he with hα hgp hgc
            exact .mutBorrow rfl rfl (LftLe.trans (hα ▸ hle) (hcon hp))
              (Compat.trans (hdr.compat hf.promise_wf).symm (hgp ▸ hcp))
              ((ih hΓ hg).2.2.2 hp hgc)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case shrBorrow =>
      intro Γ' v w α β τ τ' he0 he1 hle hs ih hΓ p f hf
      have d : SharedSubtype D Δ Γ' v w := .shrBorrow he0 he1 hle hs
      subst he0; subst he1
      cases f with
      | shrBorrow γ g =>
          obtain ⟨i, hi, rfl, hq, hg⟩ := hf.shrBorrow_inv
          /- a borrow lifetime sits at a covariant position -/
          have hcov : Variance.covariant ≤ p →
              LftLe Γ' (T_d.lftArg αs' (T_d.lifetimes[i]).name)
                (T_d.lftArg αs (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans hp hq)
          have hcon : Variance.contravariant ≤ p →
              LftLe Γ' (T_d.lftArg αs (T_d.lifetimes[i]).name)
                (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans hp hq)
          simp only [Value.substDecl, Option.bind_some]
          refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
          · injection he with hβ hτ'
            exact .shrBorrow rfl rfl (LftLe.trans (hcov hp) (hβ ▸ hle))
              ((ih hΓ hg).1 hp hτ')
          · injection he with hβ hτ'
            exact .shrBorrow rfl rfl (LftLe.trans (hcon hp) (hβ ▸ hle))
              ((ih hΓ hg).2.1 hp hτ')
          · injection he with hα hτ
            exact .shrBorrow rfl rfl (LftLe.trans (hα ▸ hle) (hcov hp))
              ((ih hΓ hg).2.2.1 hp hτ)
          · injection he with hα hτ
            exact .shrBorrow rfl rfl (LftLe.trans (hα ▸ hle) (hcon hp))
              ((ih hΓ hg).2.2.2 hp hτ)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case mutLoan =>
      intro Γ' v w α β τ τ' he0 he1 hle hs ih hΓ p f hf
      have d : SharedSubtype D Δ Γ' v w := .mutLoan he0 he1 hle hs
      subst he0; subst he1
      cases f with
      | mutLoan γ g =>
          obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
          /- a loan sits at a contravariant position, so the forward header
             comparison is the `contravariant` one and vice versa -/
          have hfwd : Variance.covariant ≤ p →
              LftLe Γ' (T_d.lftArg αs (T_d.lifetimes[i]).name)
                (T_d.lftArg αs' (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)
          have hbwd : Variance.contravariant ≤ p →
              LftLe Γ' (T_d.lftArg αs' (T_d.lifetimes[i]).name)
                (T_d.lftArg αs (T_d.lifetimes[i]).name) :=
            fun hp => hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)
          simp only [Value.substDecl, Option.bind_some]
          refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
          · injection he with hβ hτ'
            exact .mutLoan rfl rfl (LftLe.trans (hβ ▸ hle) (hfwd hp))
              ((ih hΓ hg).1 hp hτ')
          · injection he with hβ hτ'
            exact .mutLoan rfl rfl (LftLe.trans (hβ ▸ hle) (hbwd hp))
              ((ih hΓ hg).2.1 hp hτ')
          · injection he with hα hτ
            exact .mutLoan rfl rfl
              (LftLe.trans (hfwd hp) (hα ▸ hle))
              ((ih hΓ hg).2.2.1 hp hτ)
          · injection he with hα hτ
            exact .mutLoan rfl rfl
              (LftLe.trans (hbwd hp) (hα ▸ hle))
              ((ih hΓ hg).2.2.2 hp hτ)
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case shrLoan =>
      intro Γ' v w α β τ τ' he0 he1 hs ih hΓ p f hf
      have d : SharedSubtype D Δ Γ' v w := .shrLoan he0 he1 hs
      subst he0; subst he1
      cases f with
      | shrLoan γ g =>
          have hg := hf.shrLoan_inv
          simp only [Value.substDecl]
          exact ⟨fun hp he => .shrLoan rfl rfl ((ih hΓ hg).1 hp (by injection he)),
            fun hp he => .shrLoan rfl rfl ((ih hΓ hg).2.1 hp (by injection he)),
            fun hp he => .shrLoan rfl rfl ((ih hΓ hg).2.2.1 hp (by injection he)),
            fun hp he => .shrLoan rfl rfl ((ih hΓ hg).2.2.2 hp (by injection he))⟩
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case box =>
      intro Γ' v w τ τ' he0 he1 hs ih hΓ p f hf
      have d : SharedSubtype D Δ Γ' v w := .box he0 he1 hs
      subst he0; subst he1
      cases f with
      | box g =>
          have hg := hf.box_inv
          simp only [Value.substDecl]
          exact ⟨fun hp he => .box rfl rfl ((ih hΓ hg).1 hp (by injection he)),
            fun hp he => .box rfl rfl ((ih hΓ hg).2.1 hp (by injection he)),
            fun hp he => .box rfl rfl ((ih hΓ hg).2.2.1 hp (by injection he)),
            fun hp he => .box rfl rfl ((ih hΓ hg).2.2.2 hp (by injection he))⟩
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case tuple =>
      intro Γ' v w as bs he0 he1 hlen hss ih hΓ p f hf
      have d : SharedSubtype D Δ Γ' v w := .tuple he0 he1 hlen hss
      subst he0; subst he1
      cases f with
      | tuple gs =>
          have hg := hf.tuple_inv
          refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl] at he ⊢
            injection he with hbs
            subst hbs
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            have hig : i < gs.length := by
              simp only [List.length_map] at hlen
              omega
            simp only [List.getElem_map]
            exact (ih i hi hΓ (hg i hig)).1 hp (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hbs
            subst hbs
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            have hig : i < gs.length := by
              simp only [List.length_map] at hlen
              omega
            simp only [List.getElem_map]
            exact (ih i hi hΓ (hg i hig)).2.1 hp (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with has
            subst has
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact (ih i (by simpa only [List.length_map] using hi) hΓ (hg i hi)).2.2.1 hp
              (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with has
            subst has
            refine .tuple rfl rfl (by simpa only [List.length_map] using hlen) ?_
            intro i hi
            simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact (ih i (by simpa only [List.length_map] using hi) hΓ (hg i hi)).2.2.2 hp
              (by simp only [List.getElem_map])
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case bot =>
      intro Γ' v w τ τp he0 he1 hc hΓ p f hf
      have d : SharedSubtype D Δ Γ' v w := .bot he0 he1 hc
      subst he0; subst he1
      refine ⟨fun hp he => ?_, fun hp he => ?_,
        fun _ he => .bot rfl rfl (Compat.trans (hdr.compat hf.wf) (he ▸ hc)),
        fun _ he => .bot rfl rfl (Compat.trans (hdr.compat hf.wf).symm (he ▸ hc))⟩
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | bot g =>
            simp only [Value.substDecl] at he ⊢
            injection he with hg
            exact .bot rfl rfl (Compat.trans hc
              (by rw [hg]; exact hdr.compat (Value.WellFormed.bot_iff.mp hf.wf)))
        | _ => simp [Value.substDecl] at he
      · cases f with
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | bot g =>
            simp only [Value.substDecl] at he ⊢
            injection he with hg
            exact .bot rfl rfl (Compat.trans hc
              (by rw [hg]; exact (hdr.compat (Value.WellFormed.bot_iff.mp hf.wf)).symm))
        | _ => simp [Value.substDecl] at he
  case mutBorrowDeadRight =>
      intro Γ' v w α τp τc he1 hd hc hΓ p f hf
      have d : SharedSubtype D Δ Γ' v w := .mutBorrowDeadRight he1 hd hc
      subst he1
      /- the source is untouched: both `v`-side conjuncts are pure `Compat`
         reasoning, which only sees shapes -/
      refine ⟨?_, ?_,
        fun _ he => .mutBorrowDeadRight rfl hd
          (Compat.trans (hdr.compat hf.wf) (he ▸ hc)),
        fun _ he => .mutBorrowDeadRight rfl hd
          (Compat.trans (hdr.compat hf.wf).symm (he ▸ hc))⟩
      · intro hp he
        cases f with
        | mutBorrow γ gp gc =>
            obtain ⟨i, hi, rfl, hq, _⟩ := hf.mutBorrow_inv
            have hcv := Compat.trans (he ▸ hc) (hdr.compat hf.wf)
            simp only [Value.substDecl, Option.bind_some] at he hcv ⊢
            injection he with hα _ _
            exact .mutBorrowDeadRight rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans hp hq))) hcv
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | mutBorrow γ gp gc =>
            obtain ⟨i, hi, rfl, hq, _⟩ := hf.mutBorrow_inv
            have hcv := Compat.trans (he ▸ hc) (hdr.compat hf.wf).symm
            simp only [Value.substDecl, Option.bind_some] at he hcv ⊢
            injection he with hα _ _
            exact .mutBorrowDeadRight rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans hp hq))) hcv
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | _ => simp [Value.substDecl] at he
  case shrBorrowDeadRight =>
      intro Γ' v w α τ he1 hd hc hΓ p f hf
      have d : SharedSubtype D Δ Γ' v w := .shrBorrowDeadRight he1 hd hc
      subst he1
      refine ⟨?_, ?_,
        fun _ he => .shrBorrowDeadRight rfl hd
          (Compat.trans (hdr.compat hf.wf) (he ▸ hc)),
        fun _ he => .shrBorrowDeadRight rfl hd
          (Compat.trans (hdr.compat hf.wf).symm (he ▸ hc))⟩
      · intro hp he
        cases f with
        | shrBorrow γ g =>
            obtain ⟨i, hi, rfl, hq, _⟩ := hf.shrBorrow_inv
            have hcv := Compat.trans (he ▸ hc) (hdr.compat hf.wf)
            simp only [Value.substDecl, Option.bind_some] at he hcv ⊢
            injection he with hα _
            exact .shrBorrowDeadRight rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans hp hq))) hcv
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | shrBorrow γ g =>
            obtain ⟨i, hi, rfl, hq, _⟩ := hf.shrBorrow_inv
            have hcv := Compat.trans (he ▸ hc) (hdr.compat hf.wf).symm
            simp only [Value.substDecl, Option.bind_some] at he hcv ⊢
            injection he with hα _
            exact .shrBorrowDeadRight rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans hp hq))) hcv
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | _ => simp [Value.substDecl] at he
  case mutLoanDeadLeft =>
      intro Γ' v w α τ τ' he0 he1 hd hs ih hΓ p f hf
      have d : SharedSubtype D Δ Γ' v w := .mutLoanDeadLeft he0 he1 hd hs
      subst he0; subst he1
      /- the target is untouched, so the two `w`-side conjuncts need no
         inversion of `f` at all -/
      refine ⟨fun hp he => .mutLoanDeadLeft rfl rfl hd ((ih hΓ hf).1 hp he),
        fun hp he => .mutLoanDeadLeft rfl rfl hd ((ih hΓ hf).2.1 hp he), ?_, ?_⟩
      · intro hp he
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα hτ
            exact .mutLoanDeadLeft rfl rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
              ((ih hΓ hg).2.2.1 hp hτ)
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα hτ
            exact .mutLoanDeadLeft rfl rfl
              (LftDead.leDead (hα ▸ hd)
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq)))
              ((ih hΓ hg).2.2.2 hp hτ)
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he
        | _ => simp [Value.substDecl] at he
  case shrLoanLeft =>
      intro Γ' v w α τ τ' he0 he1 hs ih hΓ p f hf
      have d : SharedSubtype D Δ Γ' v w := .shrLoanLeft he0 he1 hs
      subst he0; subst he1
      refine ⟨fun hp he => .shrLoanLeft rfl rfl ((ih hΓ hf).1 hp he),
        fun hp he => .shrLoanLeft rfl rfl ((ih hΓ hf).2.1 hp he), ?_, ?_⟩
      · intro hp he
        cases f with
        | shrLoan γ g =>
            have hg := hf.shrLoan_inv
            simp only [Value.substDecl] at he ⊢
            injection he with _ hτ
            exact .shrLoanLeft rfl rfl ((ih hΓ hg).2.2.1 hp hτ)
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | shrLoan γ g =>
            have hg := hf.shrLoan_inv
            simp only [Value.substDecl] at he ⊢
            injection he with _ hτ
            exact .shrLoanLeft rfl rfl ((ih hΓ hg).2.2.2 hp hτ)
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he
        | _ => simp [Value.substDecl] at he
  case mutLoanRight =>
      intro Γ' v w α τ τ' he0 he1 hs ih hΓ p f hf
      have d : SharedSubtype D Δ Γ' v w := .mutLoanRight he0 he1 hs
      subst he0; subst he1
      have hkill : Ctx.Le Γ (Γ'.kill α) := Ctx.Le.trans hΓ (Ctx.Le.kill_self Γ' α)
      refine ⟨?_, ?_,
        fun hp he => .mutLoanRight rfl rfl ((ih hkill hf).2.2.1 hp he),
        fun hp he => .mutLoanRight rfl rfl ((ih hkill hf).2.2.2 hp he)⟩
      · intro hp he
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα hτ'
            subst hα
            exact .mutLoanRight rfl rfl
              (((ih hkill hg).1 hp hτ').mono (Ctx.Le.kill_le
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | mutLoan γ g =>
            obtain ⟨i, hi, rfl, hq, hg⟩ := hf.mutLoan_inv
            simp only [Value.substDecl, Option.bind_some] at he ⊢
            injection he with hα hτ'
            subst hα
            exact .mutLoanRight rfl rfl
              (((ih hkill hg).2.1 hp hτ').mono (Ctx.Le.kill_le
                (hdr.lftAt hΓ hi (Variance.le_trans (Variance.reverse_le_reverse hp) hq))))
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | _ => simp [Value.substDecl] at he
  case shrLoanRight =>
      intro Γ' v w α τ τ' he0 he1 hs ih hΓ p f hf
      have d : SharedSubtype D Δ Γ' v w := .shrLoanRight he0 he1 hs
      subst he0; subst he1
      refine ⟨?_, ?_,
        fun hp he => .shrLoanRight rfl rfl ((ih hΓ hf).2.2.1 hp he),
        fun hp he => .shrLoanRight rfl rfl ((ih hΓ hf).2.2.2 hp he)⟩
      · intro hp he
        cases f with
        | shrLoan γ g =>
            have hg := hf.shrLoan_inv
            simp only [Value.substDecl] at he ⊢
            injection he with _ hτ'
            exact .shrLoanRight rfl rfl ((ih hΓ hg).1 hp hτ')
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | _ => simp [Value.substDecl] at he
      · intro hp he
        cases f with
        | shrLoan γ g =>
            have hg := hf.shrLoan_inv
            simp only [Value.substDecl] at he ⊢
            injection he with _ hτ'
            exact .shrLoanRight rfl rfl ((ih hΓ hg).2.1 hp hτ')
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | _ => simp [Value.substDecl] at he
  case adt =>
      intro Γ' v w U bs bs' σs σs' he0 he1 hlenb hlft hlenσ hsv ihv hΓ p f hf
      have d : SharedSubtype D Δ Γ' v w := .adt he0 he1 hlenb hlft hlenσ hsv
      subst he0; subst he1
      cases f with
      | adt U' cs gs =>
          obtain ⟨_, hcl, _, hgl⟩ := hf.adt_inv
          /- the header comparison for the `i`-th lifetime argument of `U'`, read
             at the variance `U'` declares for that position -/
          have hlfwd : Variance.covariant ≤ p → ∀ i (hi : i < cs.length),
              LftComp Γ' ((D.lookup U').lftVariance i)
                (cs[i].bind (T_d.lftArg αs)) (cs[i].bind (T_d.lftArg αs')) := by
            intro hp i hi
            obtain ⟨l, hl, hcli, hle⟩ := hcl i hi
            rw [hcli]
            exact hdr.lftAt hΓ hl (Variance.le_trans (Variance.le_compose hp) hle)
          have hlbwd : Variance.contravariant ≤ p → ∀ i (hi : i < cs.length),
              LftComp Γ' ((D.lookup U').lftVariance i)
                (cs[i].bind (T_d.lftArg αs')) (cs[i].bind (T_d.lftArg αs)) := by
            intro hp i hi
            obtain ⟨l, hl, hcli, hle⟩ := hcl i hi
            rw [hcli]
            exact LftComp.of_reverse
              (hdr.lftAt hΓ hl (Variance.le_trans (Variance.reverse_le_compose hp) hle))
          refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            have hbc : bs.length = cs.length := by simpa only [List.length_map] using hlenb
            have hgc : σs.length = gs.length := by simpa only [List.length_map] using hlenσ
            refine .adt rfl rfl (by simp only [List.length_map]; omega) ?_
              (by simp only [List.length_map]; omega) ?_
            · intro i hi
              have hprev := hlft i hi
              simp only [List.getElem_map] at hprev ⊢
              exact LftComp.trans hprev (hlfwd hp i (by omega))
            · intro j hj
              simp only [List.getElem_map]
              exact (ihv j hj hΓ (hgl j (by omega))).1 (Variance.le_compose hp)
                (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            have hbc : bs.length = cs.length := by simpa only [List.length_map] using hlenb
            have hgc : σs.length = gs.length := by simpa only [List.length_map] using hlenσ
            refine .adt rfl rfl (by simp only [List.length_map]; omega) ?_
              (by simp only [List.length_map]; omega) ?_
            · intro i hi
              have hprev := hlft i hi
              simp only [List.getElem_map] at hprev ⊢
              exact LftComp.trans hprev (hlbwd hp i (by omega))
            · intro j hj
              simp only [List.getElem_map]
              exact (ihv j hj hΓ (hgl j (by omega))).2.1 (Variance.reverse_le_compose hp)
                (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            have hbc : cs.length = bs'.length := by simpa only [List.length_map] using hlenb
            have hgc : gs.length = σs'.length := by simpa only [List.length_map] using hlenσ
            refine .adt rfl rfl (by simp only [List.length_map]; omega) ?_
              (by simp only [List.length_map]; omega) ?_
            · intro i hi
              simp only [List.length_map] at hi
              have hprev := hlft i (by simpa only [List.length_map] using hi)
              simp only [List.getElem_map] at hprev ⊢
              exact LftComp.trans (hlfwd hp i hi) hprev
            · intro j hj
              simp only [List.length_map] at hj
              simp only [List.getElem_map]
              exact (ihv j (by simpa only [List.length_map] using hj) hΓ (hgl j hj)).2.2.1
                (Variance.le_compose hp) (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            have hbc : cs.length = bs'.length := by simpa only [List.length_map] using hlenb
            have hgc : gs.length = σs'.length := by simpa only [List.length_map] using hlenσ
            refine .adt rfl rfl (by simp only [List.length_map]; omega) ?_
              (by simp only [List.length_map]; omega) ?_
            · intro i hi
              simp only [List.length_map] at hi
              have hprev := hlft i (by simpa only [List.length_map] using hi)
              simp only [List.getElem_map] at hprev ⊢
              exact LftComp.trans (hlbwd hp i hi) hprev
            · intro j hj
              simp only [List.length_map] at hj
              simp only [List.getElem_map]
              exact (ihv j (by simpa only [List.length_map] using hj) hΓ (hgl j hj)).2.2.2
                (Variance.reverse_le_compose hp) (by simp only [List.getElem_map])
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case cons =>
      intro Γ' v w U n bs bs' σs σs' us us' he0 he1 hadtp hlenu hus ihadt ihus hΓ p f hf
      have d : SharedSubtype D Δ Γ' v w := .cons he0 he1 hadtp hlenu hus
      subst he0; subst he1
      cases f with
      | cons U' n' cs gs ws =>
          obtain ⟨hfa, hfw⟩ := hf.cons_inv
          refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hn hb hg hw
            subst hU; subst hn; subst hb; subst hg; subst hw
            have hadt' := (ihadt hΓ hfa).1 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            refine .cons rfl rfl hadt'
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            intro k hk
            simp only [List.getElem_map]
            exact (ihus k hk hΓ (hfw k (by
              simp only [List.length_map] at hlenu; omega))).1 hp
              (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hn hb hg hw
            subst hU; subst hn; subst hb; subst hg; subst hw
            have hadt' := (ihadt hΓ hfa).2.1 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            refine .cons rfl rfl hadt'
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            intro k hk
            simp only [List.getElem_map]
            exact (ihus k hk hΓ (hfw k (by
              simp only [List.length_map] at hlenu; omega))).2.1 hp
              (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hn hb hg hw
            subst hU; subst hn; subst hb; subst hg; subst hw
            have hadt' := (ihadt hΓ hfa).2.2.1 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            refine .cons rfl rfl hadt'
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.1 hp
              (by simp only [List.getElem_map])
          · simp only [Value.substDecl] at he ⊢
            injection he with hU hn hb hg hw
            subst hU; subst hn; subst hb; subst hg; subst hw
            have hadt' := (ihadt hΓ hfa).2.2.2 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            refine .cons rfl rfl hadt'
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.2 hp
              (by simp only [List.getElem_map])
      | var a => exact hdr.varTrans hΓ hf d
      | _ =>
          exact ⟨fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he,
            fun _ he => by simp [Value.substDecl] at he⟩
  case consAdt =>
      intro Γ' v w U n bs bs' σs σs' us tf he0 he1 hadtp hn htf hlenu hus ihadt ihus hΓ p f hf
      have d : SharedSubtype D Δ Γ' v w := .consAdt he0 he1 hadtp hn htf hlenu hus
      subst he0; subst he1
      refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
      · cases f with
        | adt U' cs gs =>
            simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            have hgl : ((D.lookup U).typeVars.length ≤ gs.length) :=
              Nat.le_of_eq hf.adt_inv.2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD (n := n) hgl).symm] at htf
            have hadt' := (ihadt hΓ hf).1 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            have hlenf : us.length = ((D.lookup U).fieldTypes n cs gs).length := by
              rw [hlenu, ← htf, List.length_map]
            refine .consAdt rfl rfl hadt' hn
              (TypeDecl.fieldTypes_substDecl hD (n := n) hgl).symm
              (by simp only [List.length_map]; omega) ?_
            intro k hk
            simp only [List.getElem_map]
            refine (ihus k hk hΓ (WfDeclTy.fieldType hD hf (by omega))).1 hp ?_
            simp only [← htf, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | _ => simp [Value.substDecl] at he
      · cases f with
        | adt U' cs gs =>
            simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            have hgl : ((D.lookup U).typeVars.length ≤ gs.length) :=
              Nat.le_of_eq hf.adt_inv.2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD (n := n) hgl).symm] at htf
            have hadt' := (ihadt hΓ hf).2.1 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            have hlenf : us.length = ((D.lookup U).fieldTypes n cs gs).length := by
              rw [hlenu, ← htf, List.length_map]
            refine .consAdt rfl rfl hadt' hn
              (TypeDecl.fieldTypes_substDecl hD (n := n) hgl).symm
              (by simp only [List.length_map]; omega) ?_
            intro k hk
            simp only [List.getElem_map]
            refine (ihus k hk hΓ (WfDeclTy.fieldType hD hf (by omega))).2.1 hp ?_
            simp only [← htf, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | _ => simp [Value.substDecl] at he
      · cases f with
        | cons U' n' cs gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Value.substDecl] at he ⊢
            injection he with hU hn' hb hg hw
            subst hU; subst hn'; subst hb; subst hg; subst hw
            have hadt' := (ihadt hΓ hfa).2.2.1 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            refine .consAdt rfl rfl hadt' hn htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.1 hp
              (by simp only [List.getElem_map])
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he
        | _ => simp [Value.substDecl] at he
      · cases f with
        | cons U' n' cs gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Value.substDecl] at he ⊢
            injection he with hU hn' hb hg hw
            subst hU; subst hn'; subst hb; subst hg; subst hw
            have hadt' := (ihadt hΓ hfa).2.2.2 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            refine .consAdt rfl rfl hadt' hn htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact (ihus k (by simpa only [List.length_map] using hk) hΓ (hfw k hk)).2.2.2 hp
              (by simp only [List.getElem_map])
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he
        | _ => simp [Value.substDecl] at he
  case adtStruct =>
      intro Γ' v w U bs bs' σs σs' us tf he0 he1 hone hadtp htf hlenu hus ihadt ihus hΓ p f hf
      have d : SharedSubtype D Δ Γ' v w := .adtStruct he0 he1 hone hadtp htf hlenu hus
      subst he0; subst he1
      refine ⟨fun hp he => ?_, fun hp he => ?_, fun hp he => ?_, fun hp he => ?_⟩
      · cases f with
        | cons U' n' cs gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Value.substDecl] at he ⊢
            injection he with hU hn' hb hg hw
            subst hU; subst hn'; subst hb; subst hg; subst hw
            have hadt' := (ihadt hΓ hfa).1 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            refine .adtStruct rfl rfl hone hadt' htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            intro k hk
            simp only [List.getElem_map]
            exact (ihus k hk hΓ (hfw k (by
              simp only [List.length_map] at hlenu; omega))).1 hp
              (by simp only [List.getElem_map])
        | var a => exact (hdr.varTrans hΓ hf d).1 hp he
        | _ => simp [Value.substDecl] at he
      · cases f with
        | cons U' n' cs gs ws =>
            obtain ⟨hfa, hfw⟩ := hf.cons_inv
            simp only [Value.substDecl] at he ⊢
            injection he with hU hn' hb hg hw
            subst hU; subst hn'; subst hb; subst hg; subst hw
            have hadt' := (ihadt hΓ hfa).2.1 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            refine .adtStruct rfl rfl hone hadt' htf
              (by simp only [List.length_map] at hlenu ⊢; omega) ?_
            intro k hk
            simp only [List.getElem_map]
            exact (ihus k hk hΓ (hfw k (by
              simp only [List.length_map] at hlenu; omega))).2.1 hp
              (by simp only [List.getElem_map])
        | var a => exact (hdr.varTrans hΓ hf d).2.1 hp he
        | _ => simp [Value.substDecl] at he
      · cases f with
        | adt U' cs gs =>
            simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            have hgl : ((D.lookup U).typeVars.length ≤ gs.length) :=
              Nat.le_of_eq hf.adt_inv.2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD (n := 0) hgl).symm] at htf
            have hadt' := (ihadt hΓ hf).2.2.1 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            have hlenf : ((D.lookup U).fieldTypes 0 cs gs).length = us.length := by
              rw [← hlenu, ← htf, List.length_map]
            refine .adtStruct rfl rfl hone hadt'
              (TypeDecl.fieldTypes_substDecl hD (n := 0) hgl).symm
              (by simp only [List.length_map]; omega) ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            refine (ihus k (by rw [← htf]; simpa only [List.length_map] using hk) hΓ
              (WfDeclTy.fieldType hD hf hk)).2.2.1 hp ?_
            simp only [← htf, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).2.2.1 hp he
        | _ => simp [Value.substDecl] at he
      · cases f with
        | adt U' cs gs =>
            simp only [Value.substDecl] at he ⊢
            injection he with hU hb hg
            subst hU; subst hb; subst hg
            have hgl : ((D.lookup U).typeVars.length ≤ gs.length) :=
              Nat.le_of_eq hf.adt_inv.2.2.1.symm
            rw [(TypeDecl.fieldTypes_substDecl hD (n := 0) hgl).symm] at htf
            have hadt' := (ihadt hΓ hf).2.2.2 hp (by simp only [Value.substDecl])
            simp only [Value.substDecl] at hadt'
            have hlenf : ((D.lookup U).fieldTypes 0 cs gs).length = us.length := by
              rw [← hlenu, ← htf, List.length_map]
            refine .adtStruct rfl rfl hone hadt'
              (TypeDecl.fieldTypes_substDecl hD (n := 0) hgl).symm
              (by simp only [List.length_map]; omega) ?_
            intro k hk
            simp only [List.length_map] at hk
            simp only [List.getElem_map]
            refine (ihus k (by rw [← htf]; simpa only [List.length_map] using hk) hΓ
              (WfDeclTy.fieldType hD hf hk)).2.2.2 hp ?_
            simp only [← htf, List.getElem_map]
        | var a => exact (hdr.varTrans hΓ hf d).2.2.2 hp he
        | _ => simp [Value.substDecl] at he
  case covariant =>
      intro Γ' a b _ ih hΓ p f hf
      exact ⟨fun hp he => .covariant ((ih hΓ hf).1 hp he),
        fun hp he => .covariant ((ih hΓ hf).2.1 hp he),
        fun hp he => .covariant ((ih hΓ hf).2.2.1 hp he),
        fun hp he => .covariant ((ih hΓ hf).2.2.2 hp he)⟩
  case contravariant =>
      intro Γ' a b _ ih hΓ p f hf
      exact ⟨fun hp he => .contravariant ((ih hΓ hf).2.2.2 hp he),
        fun hp he => .contravariant ((ih hΓ hf).2.2.1 hp he),
        fun hp he => .contravariant ((ih hΓ hf).2.1 hp he),
        fun hp he => .contravariant ((ih hΓ hf).1 hp he)⟩
  case invariant =>
      intro Γ' a b _ _ ih₀ ih₁ hΓ p f hf
      have hco : ∀ {q r : Variance}, (Variance.invariant : Variance) ≤ q → r ≤ q := by
        intro q r hq
        rw [Variance.eq_invariant_of_le hq]
        exact Variance.le_invariant
      exact ⟨fun hp he => .invariant ((ih₀ hΓ hf).1 (hco hp) he) ((ih₁ hΓ hf).2.2.2 (hco hp) he),
        fun hp he => .invariant ((ih₀ hΓ hf).2.1 (hco hp) he) ((ih₁ hΓ hf).2.2.1 (hco hp) he),
        fun hp he => .invariant ((ih₀ hΓ hf).2.2.1 (hco hp) he) ((ih₁ hΓ hf).2.1 (hco hp) he),
        fun hp he => .invariant ((ih₀ hΓ hf).2.2.2 (hco hp) he) ((ih₁ hΓ hf).1 (hco hp) he)⟩

end BorrowCheck.BC

end
