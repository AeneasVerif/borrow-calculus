/-
  BorrowCheck.BC.Proofs.WfVarianceLegacy — `wf_variance` with its former rules.

  The definition layer states the rules of `WfVariance` as in the reference
  (`T_d.typeVars[i] = a^variance` in WfVariance-Var, the coercion encoding
  `open(βs, C) = ↑C_o` of the opened constraints in WfVariance-FnPtr). The
  proofs were written against an earlier presentation of these rules. This
  module restates the former rules as lemmas (`WfVariance.varOld`,
  `WfVariance.fnPtrOld`) and provides eliminators with the former rules
  (`WfVariance.legacyRec`, `WfVariance.legacyCases`, registered as the default
  `induction` and `cases` eliminators), proved from the current definition.
-/
module

public import BorrowCheck.BC.TypeDeclWellFormed
public import BorrowCheck.BC.Proofs.SubtypingLegacy

@[expose] public section

namespace BorrowCheck.BC

variable {D : DeclCtx}

/-- `open(βs, C)` is the coercion of `open_free(βs, C)` when it is closed. -/
theorem LftVarConstraint.openBody_eq_map_openFree {βs : List (Option Lifetime)}
    {C : List LftVarConstraint} (h : LftVarConstraint.Closed (LftVarConstraint.openBody βs C)) :
    LftVarConstraint.openBody βs C =
      (LftVarConstraint.openFree βs C).map LftOptConstraint.toVar :=
  (LftVarConstraint.map_toFree_toVar_of_closed h).symm

/-- When `open(βs, C)` is the coercion of `C_o`, it is closed and `C_o` is
    `open_free(βs, C)`. -/
theorem LftVarConstraint.openFree_of_openBody_eq {βs : List (Option Lifetime)}
    {C : List LftVarConstraint} {C_o : List LftOptConstraint}
    (h : LftVarConstraint.openBody βs C = C_o.map LftOptConstraint.toVar) :
    LftVarConstraint.Closed (LftVarConstraint.openBody βs C) ∧
      LftVarConstraint.openFree βs C = C_o := by
  refine ⟨h ▸ LftOptConstraint.closed_map_toVar C_o, ?_⟩
  rw [LftVarConstraint.openFree, h, LftOptConstraint.map_toVar_toFree]

/-- WfVariance-Var, with its former premises. -/
theorem WfVariance.varOld {p : Variance} {T_d : TypeDecl} {v : Value} {a : String} {i : Nat}
    (hi : i < T_d.typeVars.length) (he : v = .var a) (hn : (T_d.typeVars[i]).name = a)
    (hle : p ≤ (T_d.typeVars[i]).variance) : WfVariance D p T_d v :=
  .var he hi (by rw [← hn]) hle

/-- WfVariance-FnPtr, with its former premises. -/
theorem WfVariance.fnPtrOld {p : Variance} {T_d : TypeDecl} {v : Value} {n : Nat}
    {C : List LftVarConstraint} {τs : List Value} {τ : Value} {βs : List Lifetime}
    (he : v = .fnPtr n C τs τ) (hfr : Fresh n βs (T_d.boundLifetimes ∪ v.lifetimes))
    (hτs : ∀ k (hk : k < τs.length),
      WfVariance D p.reverse T_d (τs[k].openBody (βs.map some)))
    (hτ : WfVariance D p T_d (τ.openBody (βs.map some)))
    (hC : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C))
    (hCv : ∀ c ∈ LftVarConstraint.openFree (βs.map some) C,
      WfVarLft T_d c.shorter p.reverse ∧ WfVarLft T_d c.longer p) :
    WfVariance D p T_d v := by
  subst he
  exact .fnPtr rfl hfr hτs hτ (LftVarConstraint.openBody_eq_map_openFree hC) hCv

/-- `WfVariance`, eliminated with its former rules. -/
@[induction_eliminator]
theorem WfVariance.legacyRec
    {motive : (p : Variance) → (T_d : TypeDecl) → (v : Value) → WfVariance D p T_d v → Prop}
    (lit : ∀ {p : Variance} {T_d : TypeDecl} {v : Value} {τ_lit : Literal.Ty} (he : v = .lit τ_lit),
      motive p T_d v (.lit he))
    (var : ∀ {p : Variance} {T_d : TypeDecl} {v : Value} {a : String} {i : Nat} (hi : i < T_d.typeVars.length)
      (he : v = .var a) (hn : (T_d.typeVars[i]).name = a)
      (hle : p ≤ (T_d.typeVars[i]).variance),
      motive p T_d v (.varOld hi he hn hle))
    (tuple : ∀ {p : Variance} {T_d : TypeDecl} {v : Value} {τs : List Value} (he : v = .tuple τs)
      (h : ∀ i (hi : i < τs.length), WfVariance D p T_d τs[i]),
      (∀ i (hi : i < τs.length), motive p T_d τs[i] (h i hi)) →
      motive p T_d v (.tuple he h))
    (mutBorrow : ∀ {p : Variance} {T_d : TypeDecl} {v : Value} {α : Option Lifetime} {τ_p τ_c : Value}
      (he : v = .mutBorrow α τ_p τ_c) (hα : WfVarLft T_d α p)
      (hp : WfVariance D p.reverse T_d τ_p) (hc : WfVariance D p T_d τ_c),
      motive p.reverse T_d τ_p hp → motive p T_d τ_c hc →
      motive p T_d v (.mutBorrow he hα hp hc))
    (shrBorrow : ∀ {p : Variance} {T_d : TypeDecl} {v : Value} {α : Option Lifetime} {τ : Value}
      (he : v = .shrBorrow α τ) (hα : WfVarLft T_d α p) (h : WfVariance D p T_d τ),
      motive p T_d τ h → motive p T_d v (.shrBorrow he hα h))
    (mutLoan : ∀ {p : Variance} {T_d : TypeDecl} {v : Value} {α : Option Lifetime} {τ : Value}
      (he : v = .mutLoan α τ) (hα : WfVarLft T_d α p.reverse) (h : WfVariance D p T_d τ),
      motive p T_d τ h → motive p T_d v (.mutLoan he hα h))
    (resBorrow : ∀ {p : Variance} {T_d : TypeDecl} {v : Value} {α β : Option Lifetime} {τ_p τ_f : Value}
      (he : v = .resBorrow α τ_p β τ_f) (hα : WfVarLft T_d α p.reverse)
      (hβ : WfVarLft T_d β p) (hp : WfVariance D p T_d τ_p)
      (hf : WfVariance D p.reverse T_d τ_f),
      motive p T_d τ_p hp → motive p.reverse T_d τ_f hf →
      motive p T_d v (.resBorrow he hα hβ hp hf))
    (resLoan : ∀ {p : Variance} {T_d : TypeDecl} {v : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : Value}
      (he : v = .resLoan α τ_p τ_c β τ_f) (hα : WfVarLft T_d α p)
      (hβ : WfVarLft T_d β p.reverse) (hp : WfVariance D p.reverse T_d τ_p)
      (hc : WfVariance D p T_d τ_c) (hf : WfVariance D p T_d τ_f),
      motive p.reverse T_d τ_p hp → motive p T_d τ_c hc → motive p T_d τ_f hf →
      motive p T_d v (.resLoan he hα hβ hp hc hf))
    (shrLoan : ∀ {p : Variance} {T_d : TypeDecl} {v : Value} {α : Option Lifetime} {τ : Value}
      (he : v = .shrLoan α τ) (hα : WfVarLft T_d α p.reverse) (h : WfVariance D p T_d τ),
      motive p T_d τ h → motive p T_d v (.shrLoan he hα h))
    (box : ∀ {p : Variance} {T_d : TypeDecl} {v τ : Value} (he : v = .box τ) (h : WfVariance D p T_d τ),
      motive p T_d τ h → motive p T_d v (.box he h))
    (adt : ∀ {p : Variance} {T_d : TypeDecl} {v : Value} {Υ : String} {U_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs : List Value}
      (he : v = .adt Υ (αs.map LftVar.ofOpt) τs) (hU : D.HasTypeDecl Υ U_d)
      (hlenα : U_d.lifetimes.length = αs.length) (hlenτ : U_d.typeVars.length = τs.length)
      (hα : ∀ i (hi : i < αs.length), WfVarLft T_d αs[i] (p.compose (U_d.lftVariance i)))
      (hτ : ∀ j (hj : j < τs.length),
        WfVariance D (p.compose (U_d.tyVarVariance j)) T_d τs[j]),
      (∀ j (hj : j < τs.length), motive (p.compose (U_d.tyVarVariance j)) T_d τs[j] (hτ j hj)) →
      motive p T_d v (.adt he hU hlenα hlenτ hα hτ))
    (cons : ∀ {p : Variance} {T_d : TypeDecl} {v : Value} {Υ : String} {n : Nat} {τs υs : List Value}
      (he : v = .cons Υ n τs υs) (h : ∀ k (hk : k < υs.length), WfVariance D p T_d υs[k]),
      (∀ k (hk : k < υs.length), motive p T_d υs[k] (h k hk)) →
      motive p T_d v (.cons he h))
    (fnPtr : ∀ {p : Variance} {T_d : TypeDecl} {v : Value} {n : Nat} {C : List LftVarConstraint} {τs : List Value}
      {τ : Value} {βs : List Lifetime}
      (he : v = .fnPtr n C τs τ) (hfr : Fresh n βs (T_d.boundLifetimes ∪ v.lifetimes))
      (hτs : ∀ k (hk : k < τs.length),
        WfVariance D p.reverse T_d (τs[k].openBody (βs.map some)))
      (hτ : WfVariance D p T_d (τ.openBody (βs.map some)))
      (hC : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C))
      (hCv : ∀ c ∈ LftVarConstraint.openFree (βs.map some) C,
        WfVarLft T_d c.shorter p.reverse ∧ WfVarLft T_d c.longer p),
      (∀ k (hk : k < τs.length), motive p.reverse T_d _ (hτs k hk)) →
      motive p T_d _ hτ →
      motive p T_d v (.fnPtrOld he hfr hτs hτ hC hCv))
    (bot : ∀ {p : Variance} {T_d : TypeDecl} {v τ : Value} (he : v = .bot τ), motive p T_d v (.bot he))
    {p : Variance} {T_d : TypeDecl} {v : Value} (h : WfVariance D p T_d v) :
    motive p T_d v h := by
  induction h using WfVariance.rec with
  | lit he => exact lit he
  | @var p T_d v a i variance he hi hT hle =>
      exact var hi he (by rw [hT]) (by rw [hT]; exact hle)
  | tuple he h ih => exact tuple he h ih
  | mutBorrow he hα hp hc ihp ihc => exact mutBorrow he hα hp hc ihp ihc
  | shrBorrow he hα h ih => exact shrBorrow he hα h ih
  | resBorrow he hα hβ hp hf ihp ihf => exact resBorrow he hα hβ hp hf ihp ihf
  | mutLoan he hα h ih => exact mutLoan he hα h ih
  | shrLoan he hα h ih => exact shrLoan he hα h ih
  | resLoan he hα hβ hp hc hf ihp ihc ihf => exact resLoan he hα hβ hp hc hf ihp ihc ihf
  | box he h ih => exact box he h ih
  | adt he hU hlenα hlenτ hα hτ ih => exact adt he hU hlenα hlenτ hα hτ ih
  | cons he h ih => exact cons he h ih
  | fnPtr he hfr hτs hτ hCo hCv ihs ih =>
      obtain ⟨hC, hfree⟩ := LftVarConstraint.openFree_of_openBody_eq hCo
      subst he
      exact fnPtr rfl hfr hτs hτ hC (hfree ▸ hCv) ihs ih
  | bot he => exact bot he

/-- Case analysis on `WfVariance` with its former rules. -/
@[cases_eliminator]
theorem WfVariance.legacyCases
    {motive : (p : Variance) → (T_d : TypeDecl) → (v : Value) → WfVariance D p T_d v → Prop}
    (lit : ∀ {p : Variance} {T_d : TypeDecl} {v : Value} {τ_lit : Literal.Ty} (he : v = .lit τ_lit),
      motive p T_d v (.lit he))
    (var : ∀ {p : Variance} {T_d : TypeDecl} {v : Value} {a : String} {i : Nat} (hi : i < T_d.typeVars.length)
      (he : v = .var a) (hn : (T_d.typeVars[i]).name = a)
      (hle : p ≤ (T_d.typeVars[i]).variance),
      motive p T_d v (.varOld hi he hn hle))
    (tuple : ∀ {p : Variance} {T_d : TypeDecl} {v : Value} {τs : List Value} (he : v = .tuple τs)
      (h : ∀ i (hi : i < τs.length), WfVariance D p T_d τs[i]),
      motive p T_d v (.tuple he h))
    (mutBorrow : ∀ {p : Variance} {T_d : TypeDecl} {v : Value} {α : Option Lifetime} {τ_p τ_c : Value}
      (he : v = .mutBorrow α τ_p τ_c) (hα : WfVarLft T_d α p)
      (hp : WfVariance D p.reverse T_d τ_p) (hc : WfVariance D p T_d τ_c),
      motive p T_d v (.mutBorrow he hα hp hc))
    (shrBorrow : ∀ {p : Variance} {T_d : TypeDecl} {v : Value} {α : Option Lifetime} {τ : Value}
      (he : v = .shrBorrow α τ) (hα : WfVarLft T_d α p) (h : WfVariance D p T_d τ),
      motive p T_d v (.shrBorrow he hα h))
    (mutLoan : ∀ {p : Variance} {T_d : TypeDecl} {v : Value} {α : Option Lifetime} {τ : Value}
      (he : v = .mutLoan α τ) (hα : WfVarLft T_d α p.reverse) (h : WfVariance D p T_d τ),
      motive p T_d v (.mutLoan he hα h))
    (resBorrow : ∀ {p : Variance} {T_d : TypeDecl} {v : Value} {α β : Option Lifetime} {τ_p τ_f : Value}
      (he : v = .resBorrow α τ_p β τ_f) (hα : WfVarLft T_d α p.reverse)
      (hβ : WfVarLft T_d β p) (hp : WfVariance D p T_d τ_p)
      (hf : WfVariance D p.reverse T_d τ_f),
      motive p T_d v (.resBorrow he hα hβ hp hf))
    (resLoan : ∀ {p : Variance} {T_d : TypeDecl} {v : Value} {α β : Option Lifetime} {τ_p τ_c τ_f : Value}
      (he : v = .resLoan α τ_p τ_c β τ_f) (hα : WfVarLft T_d α p)
      (hβ : WfVarLft T_d β p.reverse) (hp : WfVariance D p.reverse T_d τ_p)
      (hc : WfVariance D p T_d τ_c) (hf : WfVariance D p T_d τ_f),
      motive p T_d v (.resLoan he hα hβ hp hc hf))
    (shrLoan : ∀ {p : Variance} {T_d : TypeDecl} {v : Value} {α : Option Lifetime} {τ : Value}
      (he : v = .shrLoan α τ) (hα : WfVarLft T_d α p.reverse) (h : WfVariance D p T_d τ),
      motive p T_d v (.shrLoan he hα h))
    (box : ∀ {p : Variance} {T_d : TypeDecl} {v τ : Value} (he : v = .box τ) (h : WfVariance D p T_d τ),
      motive p T_d v (.box he h))
    (adt : ∀ {p : Variance} {T_d : TypeDecl} {v : Value} {Υ : String} {U_d : TypeDecl}
      {αs : List (Option Lifetime)} {τs : List Value}
      (he : v = .adt Υ (αs.map LftVar.ofOpt) τs) (hU : D.HasTypeDecl Υ U_d)
      (hlenα : U_d.lifetimes.length = αs.length) (hlenτ : U_d.typeVars.length = τs.length)
      (hα : ∀ i (hi : i < αs.length), WfVarLft T_d αs[i] (p.compose (U_d.lftVariance i)))
      (hτ : ∀ j (hj : j < τs.length),
        WfVariance D (p.compose (U_d.tyVarVariance j)) T_d τs[j]),
      motive p T_d v (.adt he hU hlenα hlenτ hα hτ))
    (cons : ∀ {p : Variance} {T_d : TypeDecl} {v : Value} {Υ : String} {n : Nat} {τs υs : List Value}
      (he : v = .cons Υ n τs υs) (h : ∀ k (hk : k < υs.length), WfVariance D p T_d υs[k]),
      motive p T_d v (.cons he h))
    (fnPtr : ∀ {p : Variance} {T_d : TypeDecl} {v : Value} {n : Nat} {C : List LftVarConstraint} {τs : List Value}
      {τ : Value} {βs : List Lifetime}
      (he : v = .fnPtr n C τs τ) (hfr : Fresh n βs (T_d.boundLifetimes ∪ v.lifetimes))
      (hτs : ∀ k (hk : k < τs.length),
        WfVariance D p.reverse T_d (τs[k].openBody (βs.map some)))
      (hτ : WfVariance D p T_d (τ.openBody (βs.map some)))
      (hC : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C))
      (hCv : ∀ c ∈ LftVarConstraint.openFree (βs.map some) C,
        WfVarLft T_d c.shorter p.reverse ∧ WfVarLft T_d c.longer p),
      motive p T_d v (.fnPtrOld he hfr hτs hτ hC hCv))
    (bot : ∀ {p : Variance} {T_d : TypeDecl} {v τ : Value} (he : v = .bot τ), motive p T_d v (.bot he))
    {p : Variance} {T_d : TypeDecl} {v : Value} (h : WfVariance D p T_d v) :
    motive p T_d v h := by
  induction h using WfVariance.legacyRec with
  | lit he => exact lit he
  | var hi he hn hle => exact var hi he hn hle
  | tuple he h => exact tuple he h
  | mutBorrow he hα hp hc => exact mutBorrow he hα hp hc
  | shrBorrow he hα h => exact shrBorrow he hα h
  | mutLoan he hα h => exact mutLoan he hα h
  | resBorrow he hα hβ hp hf => exact resBorrow he hα hβ hp hf
  | resLoan he hα hβ hp hc hf => exact resLoan he hα hβ hp hc hf
  | shrLoan he hα h => exact shrLoan he hα h
  | box he h => exact box he h
  | adt he hU hlenα hlenτ hα hτ => exact adt he hU hlenα hlenτ hα hτ
  | cons he h => exact cons he h
  | fnPtr he hfr hτs hτ hC hCv => exact fnPtr he hfr hτs hτ hC hCv
  | bot he => exact bot he

/-- `lft_variance(T_d, α, q)` for a nonempty lifetime, with the former statement of the
    binder case (`T_d.lifetimes[i].name = α` and `q ≤ T_d.lifetimes[i].variance`). -/
theorem WfVarLft.some_iff_old {T_d : TypeDecl} {a : Lifetime} {q : Variance} :
    WfVarLft T_d (some a) q ↔ a ∉ T_d.boundLifetimes ∨
      ∃ i, ∃ hi : i < T_d.lifetimes.length,
        (T_d.lifetimes[i]).name = a ∧ q ≤ (T_d.lifetimes[i]).variance := by
  simp only [WfVarLft]
  constructor
  · rintro (ha | ⟨i, hi, var, hname, hle⟩)
    · exact .inl ha
    · exact .inr ⟨i, hi, by rw [hname], by rw [hname]; exact hle⟩
  · rintro (ha | ⟨i, hi, hname, hle⟩)
    · exact .inl ha
    · exact .inr ⟨i, hi, _, by rw [← hname], hle⟩

/-- WfVariance-Cons, inverted: the fields of a well-varianced constructor value are
    well-varianced. -/
theorem WfVariance.cons_fields {p : Variance} {T_d : TypeDecl} {T : String} {n : Nat}
    {τs υs : List Value} (h : WfVariance D p T_d (.cons T n τs υs)) :
    ∀ k (hk : k < υs.length), WfVariance D p T_d υs[k] := by
  generalize hv : Value.cons T n τs υs = v at h
  cases h with
  | lit he => subst he; cases hv
  | var _ he => subst he; cases hv
  | tuple he => subst he; cases hv
  | mutBorrow he => subst he; cases hv
  | shrBorrow he => subst he; cases hv
  | mutLoan he => subst he; cases hv
  | resBorrow he => subst he; cases hv
  | resLoan he => subst he; cases hv
  | shrLoan he => subst he; cases hv
  | box he => subst he; cases hv
  | adt he => subst he; cases hv
  | cons he h' =>
      subst he
      injection hv with h₁ h₂ h₃ h₄
      subst h₁ h₂ h₃ h₄
      exact h'
  | fnPtr he => subst he; cases hv
  | bot he => subst he; cases hv

/-- The well-formed variance conditions, read on the declared field types of a
    constructor. -/
theorem TypeDecl.WfVarianceCond.types {T_d : TypeDecl} (h : T_d.WfVarianceCond D)
    {C : Constructor} (hC : C ∈ T_d.constructors) {τ : Value} (hτ : τ ∈ C.types) :
    WfVariance D .covariant T_d τ := by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hC
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hτ
  have hctor : T_d.ctor n = T_d.constructors[n] := by
    simp [TypeDecl.ctor, hn]
  have h' := WfVariance.cons_fields (h n hn) k (by rw [hctor]; exact hk)
  simpa only [hctor] using h'

end BorrowCheck.BC

end
