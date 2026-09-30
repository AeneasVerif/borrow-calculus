/-
  BorrowCheck.BC.Proofs.VarianceTransport — composing a derivation with an ADT
  header's variance transport.

  `WfVariance.substDeclShared` says that the two instantiations of a declared
  type are related at the polarity the declaration demands. The main result
  here, `SharedSubtype.substDeclTrans`, composes that transport onto *either*
  side of an *arbitrary* shared-subtyping derivation.

  Primitive shared transitivity composes the manufactured variance comparison
  with the arbitrary derivation. The declaration-variance composition lemmas
  remain available for transporting properties of instantiated field types.

  The header's type-argument premises are taken in *already-composed*,
  Γ-generalized form (`SubstHdr.post`/`pre`), which makes the `.var` case
  immediate. The raw comparisons are recovered from these composed forms by
  feeding them reflexivity.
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
  | resLoan hi hj heq hα hβ hαle hβle _ _ _ ihp ihc ihf =>
      exact fun hpq => .resLoan hi hj heq hα hβ (Variance.le_trans hpq hαle)
        (Variance.le_trans (Variance.reverse_le_reverse hpq) hβle)
        (fun hs => ihp hs (Variance.reverse_le_reverse hpq)) (ihc hpq) (ihf hpq)
  | resBorrow hi hj heq hα hβ hαle hβle _ _ ihp ihf =>
      exact fun hpq => .resBorrow hi hj heq hα hβ
        (Variance.le_trans (Variance.reverse_le_reverse hpq) hαle)
        (Variance.le_trans hpq hβle) (ihp hpq)
        (fun hs => ihf hs (Variance.reverse_le_reverse hpq))
  | shrLoanRegular hi heq hname hle _ ih =>
      exact fun hpq => .shrLoanRegular hi heq hname
        (Variance.le_trans (Variance.reverse_le_reverse hpq) hle) (ih hpq)
  | shrLoanShared heq _ ih => exact fun hpq => .shrLoanShared heq (ih hpq)
  | box heq _ ih => exact fun hpq => .box heq (ih hpq)
  | adt heq hd hlenα hl hlenτ _ ih =>
      refine fun hpq => .adt heq hd hlenα (fun i hi => ?_) hlenτ
        (fun j hj => ih j hj (Variance.compose_le_compose hpq _))
      obtain ⟨l, hl', hname, hle⟩ := hl i hi
      exact ⟨l, hl', hname,
        Variance.le_trans (Variance.compose_le_compose hpq _) hle⟩
  | cons heq _ ihw =>
      exact fun hpq => .cons heq (fun k hk => ihw k hk hpq)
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
  | resLoan hi hj heq hα hβ hαle hβle _ _ _ _ ihc ihf =>
      exact .resLoan hi hj heq hα hβ hαle hβle
        (fun hs => Bool.noConfusion hs) ihc ihf
  | resBorrow hi hj heq hα hβ hαle hβle _ _ ihp _ =>
      exact .resBorrow hi hj heq hα hβ hαle hβle ihp
        (fun hs => Bool.noConfusion hs)
  | shrLoanRegular _ heq _ _ _ ih => exact .shrLoanShared heq ih
  | shrLoanShared heq _ ih => exact .shrLoanShared heq ih
  | box heq _ ih => exact .box heq ih
  | adt heq hd hlenα hl hlenτ _ ih => exact .adt heq hd hlenα hl hlenτ ih
  | cons heq _ ihw => exact .cons heq ihw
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
    These supply the variance comparison composed by `substDeclTrans`. -/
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
inverting it at a concrete head is a `cases` plus an `injection`. At
`shared = true`, mutable-borrow promises need only structural WF; the regular
inversions also expose their contravariant variance derivation. Constructor
inversion exposes field variance, never a folded-header variance premise. -/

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
    {U_d : TypeDecl}
    {cs : List (Option Lifetime)} {gs : List Value}
    (hd : D.HasTypeDecl U U_d)
    (h : WfVariance D shared p T_d (.adt U cs gs)) :
    cs.length = U_d.lifetimes.length ∧
      (∀ i (hi : i < cs.length), ∃ l, ∃ hl : l < T_d.lifetimes.length,
        cs[i] = some (T_d.lifetimes[l]).name ∧
          p.compose (U_d.lftVariance i) ≤ (T_d.lifetimes[l]).variance) ∧
      gs.length = U_d.typeVars.length ∧
      ∀ j (hj : j < gs.length),
        WfVariance D shared (p.compose (U_d.tyVarVariance j)) T_d gs[j] := by
  cases h with
  | adt heq hd' hlα hl hlτ hg =>
      injection heq with hU hcs hgs
      subst hU; subst hcs; subst hgs
      have heq := hd.unique hd'
      subst U_d
      exact ⟨hlα, hl, hlτ, hg⟩
  | _ => simp only [reduceCtorEq] at *

private theorem WfVariance.cons_inv {shared p} {T_d : TypeDecl} {U : String} {n : Nat}
    {gs ws : List Value}
    (h : WfVariance D shared p T_d (.cons U n gs ws)) :
    ∀ k (hk : k < ws.length), WfVariance D shared p T_d ws[k] := by
  cases h with
  | cons heq hw =>
      injection heq with hU hn hgs hws
      subst hU; subst hn; subst hgs; subst hws
      exact hw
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
    {U_d : TypeDecl}
    {cs : List (Option Lifetime)} {gs : List Value}
    (hd : D.HasTypeDecl U U_d)
    (h : WfDeclTy D shared p T_d (.adt U cs gs)) :
    cs.length = U_d.lifetimes.length ∧
      (∀ i (hi : i < cs.length), ∃ l, ∃ hl : l < T_d.lifetimes.length,
        cs[i] = some (T_d.lifetimes[l]).name ∧
          p.compose (U_d.lftVariance i) ≤ (T_d.lifetimes[l]).variance) ∧
      gs.length = U_d.typeVars.length ∧
      ∀ j (hj : j < gs.length),
        WfDeclTy D shared (p.compose (U_d.tyVarVariance j)) T_d gs[j] := by
  obtain ⟨hlα, hcl, hlτ, hgl⟩ := h.variance.adt_inv hd
  exact ⟨hlα, hcl, hlτ, fun j hj =>
    ⟨hgl j hj, (Value.WellFormed.adt_iff.mp h.wf).2 gs[j] (List.getElem_mem hj)⟩⟩

theorem WfDeclTy.cons_inv {shared p} {T_d : TypeDecl} {U : String} {n : Nat}
    {gs ws : List Value}
    (h : WfDeclTy D shared p T_d (.cons U n gs ws)) :
    (∀ g ∈ gs, g.WellFormed D T_d.boundTyVarCtx) ∧
      ∀ k (hk : k < ws.length), WfDeclTy D shared p T_d ws[k] := by
  obtain ⟨hargs, -, hυ⟩ := Value.WellFormed.cons_iff.mp h.wf
  exact ⟨hargs, fun k hk => ⟨h.variance.cons_inv k hk, hυ ws[k] (List.getElem_mem hk)⟩⟩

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

    Together with `TypeDecl.fieldTypes_substDecl`, this transports variance
    into instantiated field types when an explicit folded-ADT variance
    derivation is available. Layout-only constructor annotations do not supply
    such a derivation.

    The conclusion is always at `shared = true`; a `false` premise is absorbed
    because a shared loan needs no lifetime condition at `true`. -/
private theorem WfVariance.substDecl_wf {T_d U_d : TypeDecl} {p : Variance} {U : String}
    {βs : List (Option Lifetime)} {υs : List Value}
    (hU : D.HasTypeDecl U U_d)
    (hnd : (U_d.lifetimes.map LftBinder.name).Nodup)
    (hndt : (U_d.typeVars.map TyVarBinder.name).Nodup)
    (hadt : WfVariance D true p T_d (.adt U βs υs)) :
    ∀ {sh : Bool} {q : Variance} {g : Value}, WfVariance D sh q U_d g →
      (∀ a ∈ g.allLifetimes, a ∈ U_d.boundLifetimes) →
      WfVariance D true (p.compose q) T_d (g.substDecl U_d βs υs) := by
  obtain ⟨hlα, hcl, hlτ, hgl⟩ := hadt.adt_inv hU
  clear hU hadt
  intro sh q g h
  induction h with
  | @resLoan _ _ _ _ _ _ τ_p τ_c τ_f i j hi hj heq hαname hβname hαle hβle _ _ _ _ ihc ihf =>
      subst heq; subst hαname; subst hβname
      intro hb
      have hiβ : i < βs.length := by omega
      have hjβ : j < βs.length := by omega
      obtain ⟨l, hl, hβ, hle⟩ := hcl i hiβ
      obtain ⟨m, hm, hγ, hle'⟩ := hcl j hjβ
      simp only [Value.substDecl, Option.bind_some, TypeDecl.lftArg_getElem hnd hi,
        TypeDecl.lftArg_getElem hnd hj, List.getElem?_eq_getElem hiβ,
        List.getElem?_eq_getElem hjβ, Option.getD_some, hβ, hγ]
      refine .resLoan hl hm rfl rfl rfl ?_ ?_ (fun hs => Bool.noConfusion hs) ?_ ?_
      · refine Variance.le_trans (Variance.compose_le_compose_right ?_ p) hle
        simpa only [TypeDecl.lftVariance_getElem hi] using hαle
      · rw [Variance.compose_reverse]
        refine Variance.le_trans (Variance.compose_le_compose_right ?_ p) hle'
        simpa only [TypeDecl.lftVariance_getElem hj] using hβle
      · exact ihc hnd hndt hlα hcl hlτ hgl
          (fun a ha => hb a (by simp [Value.allLifetimes, ha]))
      · exact ihf hnd hndt hlα hcl hlτ hgl
          (fun a ha => hb a (by simp [Value.allLifetimes, ha]))
  | @resBorrow _ _ _ _ _ _ τ_p τ_f i j hi hj heq hαname hβname hαle hβle _ _ ihp _ =>
      subst heq; subst hαname; subst hβname
      intro hb
      have hiβ : i < βs.length := by omega
      have hjβ : j < βs.length := by omega
      obtain ⟨l, hl, hβ, hle⟩ := hcl i hiβ
      obtain ⟨m, hm, hγ, hle'⟩ := hcl j hjβ
      simp only [Value.substDecl, Option.bind_some, TypeDecl.lftArg_getElem hnd hi,
        TypeDecl.lftArg_getElem hnd hj, List.getElem?_eq_getElem hiβ,
        List.getElem?_eq_getElem hjβ, Option.getD_some, hβ, hγ]
      refine .resBorrow hl hm rfl rfl rfl ?_ ?_ ?_ (fun hs => Bool.noConfusion hs)
      · rw [Variance.compose_reverse]
        refine Variance.le_trans (Variance.compose_le_compose_right ?_ p) hle
        simpa only [TypeDecl.lftVariance_getElem hi] using hαle
      · refine Variance.le_trans (Variance.compose_le_compose_right ?_ p) hle'
        simpa only [TypeDecl.lftVariance_getElem hj] using hβle
      · exact ihp hnd hndt hlα hcl hlτ hgl
          (fun a ha => hb a (by simp [Value.allLifetimes, ha]))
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
  | @adt _ _ _ _ U' U'_d cs gs heq hd' hlenα hl hlenτ _ ih =>
      subst heq
      intro hb
      simp only [Value.substDecl]
      refine .adt rfl hd' (by simpa only [List.length_map] using hlenα) ?_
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
  | @cons _ _ _ _ _ _ _ υs heq _ ihw =>
      subst heq
      intro hb
      simp only [Value.substDecl]
      refine .cons rfl (fun k hk => ?_)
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
    (hU : D.HasTypeDecl U U_d)
    (hnd : (U_d.lifetimes.map LftBinder.name).Nodup)
    (hndt : (U_d.typeVars.map TyVarBinder.name).Nodup)
    (hadt : WfVariance D false p T_d (.adt U βs υs)) :
    ∀ {sh : Bool} {q : Variance} {g : Value}, WfVariance D sh q U_d g →
      (∀ a ∈ g.allLifetimes, a ∈ U_d.boundLifetimes) →
      WfVariance D sh (p.compose q) T_d (g.substDecl U_d βs υs) := by
  obtain ⟨hlα, hcl, hlτ, hgl⟩ := hadt.adt_inv hU
  clear hU hadt
  intro sh q g h
  induction h with
  | @resLoan _ _ _ _ _ _ τ_p τ_c τ_f i j hi hj heq hαname hβname hαle hβle _ _ _ ihp ihc ihf =>
      subst heq; subst hαname; subst hβname
      intro hb
      have hiβ : i < βs.length := by omega
      have hjβ : j < βs.length := by omega
      obtain ⟨l, hl, hβ, hle⟩ := hcl i hiβ
      obtain ⟨m, hm, hγ, hle'⟩ := hcl j hjβ
      simp only [Value.substDecl, Option.bind_some, TypeDecl.lftArg_getElem hnd hi,
        TypeDecl.lftArg_getElem hnd hj, List.getElem?_eq_getElem hiβ,
        List.getElem?_eq_getElem hjβ, Option.getD_some, hβ, hγ]
      refine .resLoan hl hm rfl rfl rfl ?_ ?_ ?_ ?_ ?_
      · refine Variance.le_trans (Variance.compose_le_compose_right ?_ p) hle
        simpa only [TypeDecl.lftVariance_getElem hi] using hαle
      · rw [Variance.compose_reverse]
        refine Variance.le_trans (Variance.compose_le_compose_right ?_ p) hle'
        simpa only [TypeDecl.lftVariance_getElem hj] using hβle
      · intro hs
        rw [Variance.compose_reverse]
        exact ihp hs hnd hndt hlα hcl hlτ hgl
          (fun a ha => hb a (by simp [Value.allLifetimes, ha]))
      · exact ihc hnd hndt hlα hcl hlτ hgl
          (fun a ha => hb a (by simp [Value.allLifetimes, ha]))
      · exact ihf hnd hndt hlα hcl hlτ hgl
          (fun a ha => hb a (by simp [Value.allLifetimes, ha]))
  | @resBorrow _ _ _ _ _ _ τ_p τ_f i j hi hj heq hαname hβname hαle hβle _ _ ihp ihf =>
      subst heq; subst hαname; subst hβname
      intro hb
      have hiβ : i < βs.length := by omega
      have hjβ : j < βs.length := by omega
      obtain ⟨l, hl, hβ, hle⟩ := hcl i hiβ
      obtain ⟨m, hm, hγ, hle'⟩ := hcl j hjβ
      simp only [Value.substDecl, Option.bind_some, TypeDecl.lftArg_getElem hnd hi,
        TypeDecl.lftArg_getElem hnd hj, List.getElem?_eq_getElem hiβ,
        List.getElem?_eq_getElem hjβ, Option.getD_some, hβ, hγ]
      refine .resBorrow hl hm rfl rfl rfl ?_ ?_ ?_ ?_
      · rw [Variance.compose_reverse]
        refine Variance.le_trans (Variance.compose_le_compose_right ?_ p) hle
        simpa only [TypeDecl.lftVariance_getElem hi] using hαle
      · refine Variance.le_trans (Variance.compose_le_compose_right ?_ p) hle'
        simpa only [TypeDecl.lftVariance_getElem hj] using hβle
      · exact ihp hnd hndt hlα hcl hlτ hgl
          (fun a ha => hb a (by simp [Value.allLifetimes, ha]))
      · intro hs
        rw [Variance.compose_reverse]
        exact ihf hs hnd hndt hlα hcl hlτ hgl
          (fun a ha => hb a (by simp [Value.allLifetimes, ha]))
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
  | @adt _ _ _ _ U' U'_d cs gs heq hd' hlenα hl hlenτ _ ih =>
      subst heq
      intro hb
      simp only [Value.substDecl]
      refine .adt rfl hd' (by simpa only [List.length_map] using hlenα) ?_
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
  | @cons _ _ _ _ _ _ _ υs' heq _ ihw =>
      subst heq
      intro hb
      simp only [Value.substDecl]
      refine .cons rfl (fun k hk => ?_)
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

/-- The declared field types of any constructor index are well-varianced. -/
theorem DeclCtx.WellFormed.ctor_wfVariance (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d) (n : Nat)
    {τ : Value} (hτ : τ ∈ (U_d.ctor n).fields) :
    WfVariance D false .covariant U_d τ := by
  refine (hD.1 U U_d hd).2.2.1 (U_d.ctor n) ?_ τ hτ
  simp only [TypeDecl.ctor] at hτ ⊢
  cases hn : U_d.constructors[n]? with
  | none => rw [hn] at hτ; simp at hτ
  | some C => simpa using List.mem_of_getElem? hn

theorem DeclCtx.WellFormed.lookup_nodup (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d) :
    (U_d.lifetimes.map LftBinder.name).Nodup ∧
      (U_d.typeVars.map TyVarBinder.name).Nodup :=
  ⟨(hD.1 U U_d hd).1.2.2.2.1, (hD.1 U U_d hd).1.2.2.2.2.1⟩

/-- Every lifetime of a declared field type is bound by the declaration: this is
    the first conjunct of `TypeDecl.Consistent`, and it is what
    `WfVariance.substDecl_wf` needs, since `WfVariance-SharedLoan-Shared` imposes
    no condition of its own on a shared loan's lifetime. -/
private theorem DeclCtx.WellFormed.ctor_field_bound (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d) (n : Nat)
    {τ : Value} (hτ : τ ∈ (U_d.ctor n).fields) :
    ∀ a ∈ τ.allLifetimes, a ∈ U_d.boundLifetimes := by
  have hC : U_d.ctor n ∈ U_d.constructors := by
    simp only [TypeDecl.ctor] at hτ ⊢
    cases hn : U_d.constructors[n]? with
    | none => rw [hn] at hτ; simp at hτ
    | some C => simpa using List.mem_of_getElem? hn
  exact fun a ha => ((hD.1 U U_d hd).1.1 _ hC τ hτ).1 ha

/-- **An instantiated field type inherits the variance of the ADT it comes from.**
    This applies `WfVariance.substDecl_wf` to declared fields using the supplied
    folded-ADT variance derivation. -/
private theorem WfVariance.fieldType_wf (hD : D.WellFormed) {T_d : TypeDecl} {p : Variance}
    {U : String} {U_d : TypeDecl} {βs : List (Option Lifetime)} {υs : List Value}
    (hd : D.HasTypeDecl U U_d)
    (hadt : WfVariance D true p T_d (.adt U βs υs)) {n k : Nat}
    (hk : k < (U_d.fieldTypes n βs υs).length) :
    WfVariance D true p T_d ((U_d.fieldTypes n βs υs)[k]) := by
  obtain ⟨hnd, hndt⟩ := hD.lookup_nodup hd
  simp only [TypeDecl.fieldTypes, List.length_map] at hk
  simp only [TypeDecl.fieldTypes, List.getElem_map]
  have hg := (hD.ctor_wfVariance hd n (List.getElem_mem hk)).shared_mono
  have hres := WfVariance.substDecl_wf hd hnd hndt hadt hg
    (hD.ctor_field_bound hd n (List.getElem_mem hk))
  rwa [Variance.compose_covariant] at hres

/-- The `shared = false` companion of `fieldType_wf`, for the full subtyping
    transport. No `shared_mono` is needed: `ctor_wfVariance` already delivers a
    `false` derivation. -/
private theorem WfVariance.fieldType_wf_false (hD : D.WellFormed) {T_d : TypeDecl} {p : Variance}
    {U : String} {U_d : TypeDecl} {βs : List (Option Lifetime)} {υs : List Value}
    (hd : D.HasTypeDecl U U_d)
    (hadt : WfVariance D false p T_d (.adt U βs υs)) {n k : Nat}
    (hk : k < (U_d.fieldTypes n βs υs).length) :
    WfVariance D false p T_d ((U_d.fieldTypes n βs υs)[k]) := by
  obtain ⟨hnd, hndt⟩ := hD.lookup_nodup hd
  simp only [TypeDecl.fieldTypes, List.length_map] at hk
  simp only [TypeDecl.fieldTypes, List.getElem_map]
  have hg := hD.ctor_wfVariance hd n (List.getElem_mem hk)
  have hres := WfVariance.substDecl_wf_gen hd hnd hndt hadt hg
    (hD.ctor_field_bound hd n (List.getElem_mem hk))
  rwa [Variance.compose_covariant] at hres

/-- The bundled companion of `WfVariance.fieldType_wf`: an instantiated field
    type is well formed at `T_d`'s binders because the ADT it comes from is. -/
private theorem WfDeclTy.fieldType (hD : D.WellFormed) {shared : Bool} {T_d : TypeDecl}
    {p : Variance} {U : String} {U_d : TypeDecl}
    {βs : List (Option Lifetime)} {υs : List Value}
    (hd : D.HasTypeDecl U U_d)
    (hadt : WfDeclTy D shared p T_d (.adt U βs υs)) {n k : Nat}
    (hk : k < (U_d.fieldTypes n βs υs).length) :
    WfDeclTy D true p T_d ((U_d.fieldTypes n βs υs)[k]) :=
  ⟨WfVariance.fieldType_wf hD hd hadt.variance.shared_mono hk,
    TypeDecl.fieldTypes_wellFormed hD hd hadt.wf k hk⟩

/-- Every declared field type of every constructor is a `WfDeclTy` of its own
    declaration, at covariant polarity and `shared = true`. -/
theorem DeclCtx.WellFormed.ctor_wfDeclTy (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d) (n : Nat)
    {τ : Value} (hτ : τ ∈ (U_d.ctor n).fields) :
    WfDeclTy D true .covariant U_d τ :=
  ⟨(hD.ctor_wfVariance hd n hτ).shared_mono, hD.ctor_wellFormed hd n hτ⟩

/-- The `shared = false` companion of `WfDeclTy.fieldType`. -/
theorem WfDeclTy.fieldType_false (hD : D.WellFormed) {T_d : TypeDecl}
    {p : Variance} {U : String} {U_d : TypeDecl}
    {βs : List (Option Lifetime)} {υs : List Value}
    (hd : D.HasTypeDecl U U_d)
    (hadt : WfDeclTy D false p T_d (.adt U βs υs)) {n k : Nat}
    (hk : k < (U_d.fieldTypes n βs υs).length) :
    WfDeclTy D false p T_d ((U_d.fieldTypes n βs υs)[k]) :=
  ⟨WfVariance.fieldType_wf_false hD hd hadt.variance hk,
    TypeDecl.fieldTypes_wellFormed hD hd hadt.wf k hk⟩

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

The existing variance-soundness theorem supplies the comparison; primitive
shared transitivity supplies all four compositions without inspecting the
arbitrary derivation. -/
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
  let hdr := { hdr with wf := { hdr.wf with decls := hD } }
  intro hΓ p f hf
  have ht := hdr.transport hΓ hf
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hp he
    rw [he] at d
    exact SharedSubtype.transRule d (ht.of_le hp).out_cov
  · intro hp he
    rw [he] at d
    exact SharedSubtype.transRule d (ht.of_le hp).out_contra
  · intro hp he
    rw [he] at d
    exact SharedSubtype.transRule (ht.of_le hp).out_cov d
  · intro hp he
    rw [he] at d
    exact SharedSubtype.transRule (ht.of_le hp).out_contra d

end BorrowCheck.BC

end
