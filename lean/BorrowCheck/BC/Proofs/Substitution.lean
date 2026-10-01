module

public import Mathlib.Data.Finset.Image
public import BorrowCheck.BC.DeclWellFormed
public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.Variance
public import BorrowCheck.BC.Proofs.SubtypeTransport

@[expose] public section

/-!
# Substitution lemmas for declared field types

`TypeDecl.WellFormed` states its conditions about the *declared* field types, which live
under the declaration's own contexts `T_d.tyVarCtx` and `T_d.lftCtx`. Every use of those
conditions is about an *instantiated* field type `subst(σ, τ)` under the ambient contexts
`Δ` and `Γ`. The lemmas here bridge the two: a declared property transfers to the
instantiation as soon as the type arguments themselves have the property that the
declaration's context ascribes to the corresponding binder.

This is the ingredient the ADT cases of the LLBCα ↔ BC transport proofs were missing.
-/

namespace BorrowCheck.BC

/-- If a type variable is `move` in a declaration's own type-variable context then it is
one of the declaration's binders, and we can name its index. -/
private theorem TyVarMove.tyVarCtx_index {T_d : TypeDecl} {a : String}
    (h : TyVarMove T_d.tyVarCtx a) :
    ∃ i, ∃ _ : i < T_d.typeVars.length, (T_d.typeVars[i]).name = a := by
  simp only [TyVarMove, TypeDecl.tyVarCtx, Set.mem_ofPred_eq] at h
  rcases h with ⟨i, hi, C, _, _, heq⟩ | ⟨i, hi, _, heq⟩
  · exact ⟨i, hi, by injection heq with h1 _; exact h1.symm⟩
  · exact ⟨i, hi, by injection heq with h1 _; exact h1.symm⟩

/-- `findIdx?` on the declaration's binder names succeeds whenever some binder carries the
name we are looking for. -/
private theorem TypeDecl.findIdx?_isSome_of_mem {T_d : TypeDecl} {a : String}
    {i : Nat} (hi : i < T_d.typeVars.length) (hname : (T_d.typeVars[i]).name = a) :
    ∃ j, ∃ _ : j < T_d.typeVars.length,
      T_d.typeVars.findIdx? (fun b => b.name = a) = some j ∧
        (T_d.typeVars[j]).name = a := by
  have hfind : (T_d.typeVars.findIdx? (fun b => b.name = a)).isSome := by
    rw [List.findIdx?_isSome, List.any_eq_true]
    exact ⟨T_d.typeVars[i], List.getElem_mem hi, by simpa using hname⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hfind
  obtain ⟨hjlt, hjname, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
  exact ⟨j, hjlt, hj, by simpa using hjname⟩

/-- A lifetime that is not one of the declaration's binders reads back to
nothing. -/
private theorem TypeDecl.lftArg_eq_none_of_not_bound {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {x : Lifetime}
    (hx : x ∉ T_d.boundLifetimes) :
    T_d.lftArg αs x = none := by
  cases hfind : T_d.lifetimes.findIdx? (fun b => b.name = x) with
  | none => simp [TypeDecl.lftArg, hfind]
  | some i =>
      exfalso
      obtain ⟨hilt, hname, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hfind
      refine hx ?_
      simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map]
      exact ⟨T_d.lifetimes[i], List.getElem_mem hilt, by simpa using hname⟩

/-- Lifetime orderings declared by a type declaration transfer to any ambient
context that entails the declaration's lifetime constraints. -/
private theorem LftLe.substDecl {T_d : TypeDecl} {Γ : LftCtx}
    {hconsistent : T_d.Consistent}
    {αs : List (Option Lifetime)}
    (hlft : ∀ c ∈ T_d.lifetimeConstraints,
      LftLe Γ (T_d.lftArg αs c.shorter) (T_d.lftArg αs c.longer))
    {α β : Option Lifetime}
    (h : LftLe (T_d.lftCtx (hconsistent := hconsistent)) α β) :
    LftLe Γ (α.bind (T_d.lftArg αs)) (β.bind (T_d.lftArg αs)) := by
  induction h with
  | refl heq => exact .refl (congrArg (Option.bind · (T_d.lftArg αs)) heq)
  | @assum a b hmem =>
      exact hlft ⟨a, b⟩ ((LftConstraint.mem_toFinset T_d.boundLifetimes
        T_d.lifetimeConstraints hconsistent.2.2.1 ⟨a, b⟩).mp hmem)
  | trans h₁ h₂ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd =>
      apply LftLe.deadLe
      cases hd with
      | @mem x hnot =>
          have hx : x ∉ T_d.boundLifetimes := hnot
          simp only [Option.bind_some,
            TypeDecl.lftArg_eq_none_of_not_bound (αs := αs) hx]
          exact .empty
      | empty => exact .empty

/-- The lifetime side of an instantiation: the ambient context `Γ` simulates the
declaration-level context `Γ_d` along the substitution of `T_d`'s binders.

Stating it as a *relation* rather than fixing `Γ_d := T_d.lftCtx` is what lets
the substitution induction descend through the `Γ.kill` of
`Forgettable-MutableBorrow`, which may nest arbitrarily. -/
def LftSubstOk (T_d : TypeDecl) (αs : List (Option Lifetime))
    (Γ_d Γ : LftCtx) : Prop :=
  (∀ {α β : Option Lifetime}, LftLe Γ_d α β →
    LftLe Γ (α.bind (T_d.lftArg αs)) (β.bind (T_d.lftArg αs))) ∧
  (∀ {α : Option Lifetime}, LftDead Γ_d α →
    LftDead Γ (α.bind (T_d.lftArg αs)))

/-- At the declaration's own lifetime context, `LftSubstOk` is exactly the
entailment of the declared lifetime constraints. -/
theorem LftSubstOk.of_entailed {T_d : TypeDecl} {Γ : LftCtx}
    {hconsistent : T_d.Consistent}
    {αs : List (Option Lifetime)}
    (hlft : ∀ c ∈ T_d.lifetimeConstraints,
      LftLe Γ (T_d.lftArg αs c.shorter) (T_d.lftArg αs c.longer)) :
    LftSubstOk T_d αs (T_d.lftCtx (hconsistent := hconsistent)) Γ := by
  refine ⟨fun h => LftLe.substDecl (hconsistent := hconsistent) hlft h, fun h => ?_⟩
  cases h with
  | @mem x hlive =>
      have hx : x ∉ T_d.boundLifetimes := hlive
      simp only [Option.bind_some,
        TypeDecl.lftArg_eq_none_of_not_bound (αs := αs) hx]
      exact LftDead.empty
  | empty => exact LftDead.empty

/-- Killing a lifetime on both sides preserves the simulation. -/
theorem LftSubstOk.kill {T_d : TypeDecl} {αs : List (Option Lifetime)}
    {Γ_d Γ : LftCtx} (h : LftSubstOk T_d αs Γ_d Γ) (β : Option Lifetime) :
    LftSubstOk T_d αs (Γ_d.kill β) (Γ.kill (β.bind (T_d.lftArg αs))) := by
  have hkilled : LftDead (Γ.kill (β.bind (T_d.lftArg αs)))
      (β.bind (T_d.lftArg αs)) :=
    LftDead.killed _ _
  have hdead : ∀ {α}, LftDead (Γ_d.kill β) α →
      LftDead (Γ.kill (β.bind (T_d.lftArg αs))) (α.bind (T_d.lftArg αs)) := by
    intro α hd
    cases hd with
    | @mem x hlive =>
        by_cases hx : LftLive Γ_d x
        · exact .leDead hkilled
            ((h.1 (LftLive.le_of_not_live_kill hx hlive)).kill_mono _)
        · exact (h.2 (LftDead.mem hx)).kill_mono _
    | empty => exact .empty
  refine ⟨?_, hdead⟩
  intro α γ hle
  induction hle with
  | refl heq => exact .refl (congrArg (Option.bind · (T_d.lftArg αs)) heq)
  | assum hmem =>
      exact (h.1 (.assum (Γ_d.kill_constraints_subset β hmem))).kill_mono _
  | trans h₁ h₂ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd => exact .deadLe (hdead hd)

mutual
/-- Moveability transfers from a declared field type to its instantiation, provided every
type argument selected as `move` by the declaration is itself moveable.

This is the substitution counterpart of `TypeDecl.WfMoveable`, whose conclusion is stated
under `T_d.tyVarCtx`. -/
theorem Value.isMoveable_substDecl {D : DeclCtx} {Δ : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hlen : τs.length = T_d.typeVars.length)
    (hargs : ∀ j (hj : j < T_d.typeVars.length),
      TyVarMove T_d.tyVarCtx (T_d.typeVars[j]).name →
      ∀ (hj' : j < τs.length), τs[j].isMoveable D Δ) :
    ∀ τ : Value, τ.isMoveable D T_d.tyVarCtx →
      (τ.substDecl T_d αs τs).isMoveable D Δ
  | .lit _, _ => by simp only [Value.substDecl, Value.isMoveable]
  | .var a, h => by
      simp only [Value.isMoveable] at h
      obtain ⟨i, hi, hname⟩ := TyVarMove.tyVarCtx_index h
      obtain ⟨j, hj, hfind, hjname⟩ := TypeDecl.findIdx?_isSome_of_mem hi hname
      have hjτ : j < τs.length := by omega
      simp only [Value.substDecl, TypeDecl.tyArg, hfind,
        List.getElem?_eq_getElem hjτ, Option.getD_some]
      exact hargs j hj (hjname ▸ h) hjτ
  | .tuple vs, h => by
      simp only [Value.substDecl, Value.isMoveable]
      exact Values.isMoveable_substDecl hlen hargs vs h
  | .mutBorrow .., _ => by simp only [Value.substDecl, Value.isMoveable]
  | .shrBorrow .., _ => by simp only [Value.substDecl, Value.isMoveable]
  | .resBorrow .., _ => by simp only [Value.substDecl, Value.isMoveable]
  | .resLoan α τ_p τ_c β τ_f, h => by
      obtain ⟨rfl, rfl, hf⟩ := h
      simp only [Value.substDecl, Value.isMoveable, Option.bind_none]
      exact ⟨trivial, trivial, Value.isMoveable_substDecl hlen hargs τ_f hf⟩
  | .box _, _ => by simp only [Value.substDecl, Value.isMoveable]
  -- A loan is moveable only for the empty lifetime, which substitution preserves.
  | .mutLoan α τ, h => by
      simp only [Value.isMoveable] at h
      obtain ⟨rfl, hτ⟩ := h
      simp only [Value.substDecl, Value.isMoveable, Option.bind_none]
      exact ⟨trivial, Value.isMoveable_substDecl hlen hargs τ hτ⟩
  | .shrLoan α τ, h => by
      simp only [Value.isMoveable] at h
      obtain ⟨rfl, hτ⟩ := h
      simp only [Value.substDecl, Value.isMoveable, Option.bind_none]
      exact ⟨trivial, Value.isMoveable_substDecl hlen hargs τ hτ⟩
  | .adt U βs υs, h => by
      simp only [Value.isMoveable] at h
      obtain ⟨U_d, C, hd, hmove, hsel⟩ := h
      simp only [Value.substDecl, Value.isMoveable]
      exact ⟨U_d, C, hd, hmove, Values.isMoveableSel_substDecl hlen hargs υs C hsel⟩
  | .cons U n υs ws, h => by
      simp only [Value.isMoveable] at h
      simp only [Value.substDecl, Value.isMoveable]
      exact Values.isMoveable_substDecl hlen hargs ws h
  | .bot _, _ => by simp only [Value.substDecl, Value.isMoveable]
  | .symbolic _ _, _ => by simp only [Value.substDecl, Value.isMoveable]
  | .ifThenElse s τ₀ τ₁, h => by
      simp only [Value.substDecl, Value.isMoveable] at h ⊢
      exact ⟨Value.isMoveable_substDecl hlen hargs τ₀ h.1,
        Value.isMoveable_substDecl hlen hargs τ₁ h.2⟩

private theorem Values.isMoveable_substDecl {D : DeclCtx} {Δ : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hlen : τs.length = T_d.typeVars.length)
    (hargs : ∀ j (hj : j < T_d.typeVars.length),
      TyVarMove T_d.tyVarCtx (T_d.typeVars[j]).name →
      ∀ (hj' : j < τs.length), τs[j].isMoveable D Δ) :
    ∀ vs : List Value, Values.isMoveable D T_d.tyVarCtx vs →
      Values.isMoveable D Δ (vs.map (Value.substDecl T_d αs τs))
  | [], _ => trivial
  | v :: vs, h =>
      ⟨Value.isMoveable_substDecl hlen hargs v h.1,
        Values.isMoveable_substDecl hlen hargs vs h.2⟩

private theorem Values.isMoveableSel_substDecl {D : DeclCtx} {Δ : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hlen : τs.length = T_d.typeVars.length)
    (hargs : ∀ j (hj : j < T_d.typeVars.length),
      TyVarMove T_d.tyVarCtx (T_d.typeVars[j]).name →
      ∀ (hj' : j < τs.length), τs[j].isMoveable D Δ) :
    ∀ (vs : List Value) (C : List Bool),
      Values.isMoveableSel D T_d.tyVarCtx vs C →
      Values.isMoveableSel D Δ (vs.map (Value.substDecl T_d αs τs)) C
  | [], _, _ => trivial
  | _ :: _, [], _ => trivial
  | v :: vs, _ :: bs, h =>
      ⟨fun hb => Value.isMoveable_substDecl hlen hargs v (h.1 hb),
        Values.isMoveableSel_substDecl hlen hargs vs bs h.2⟩
end


/-! ### Substitution for shared subtyping

`SharedSubtype` does not mention the type-variable context at all, so the only
data the induction has to carry is the lifetime simulation `LftSubstOk` and the
arity invariant needed by the ADT rules. -/

/-- Variance-indexed lifetime comparison transfers along an instantiation. -/
private theorem LftComp.substDecl {T_d : TypeDecl} {αs : List (Option Lifetime)}
    {Γ_d Γ : LftCtx} (h : LftSubstOk T_d αs Γ_d Γ) {var : Variance}
    {α β : Option Lifetime} (hc : LftComp Γ_d var α β) :
    LftComp Γ var (α.bind (T_d.lftArg αs)) (β.bind (T_d.lftArg αs)) := by
  cases var with
  | covariant => exact h.1 hc
  | contravariant => exact h.1 hc
  | invariant => exact ⟨h.1 hc.1, h.1 hc.2⟩

/-- **Shared subtyping is preserved by instantiating a declaration's binders.**

`SharedSubtype` never inspects the type-variable context, so the conclusion is
available at an arbitrary `Δ'`. -/
private theorem SharedSubtype.substDecl {D : DeclCtx} {Δ_d : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ρs : List Value}
    (hD : D.WellFormed)
    {Γ_d : LftCtx} {v₀ v₁ : Value}
    (h : SharedSubtype D Δ_d Γ_d v₀ v₁) :
    ∀ (Δ' : TyVarCtx) (Γ : LftCtx), LftSubstOk T_d αs Γ_d Γ →
      v₀.ArityOk D → v₁.ArityOk D →
      SharedSubtype D Δ' Γ (v₀.substDecl T_d αs ρs) (v₁.substDecl T_d αs ρs) := by
  refine SharedSubtype.rec
    (motive_1 := fun Γ_d w₀ w₁ _ =>
      ∀ (Δ' : TyVarCtx) (Γ : LftCtx), LftSubstOk T_d αs Γ_d Γ →
        w₀.ArityOk D → w₁.ArityOk D →
        SharedSubtype D Δ' Γ (w₀.substDecl T_d αs ρs) (w₁.substDecl T_d αs ρs))
    (motive_2 := fun Γ_d var w₀ w₁ _ =>
      ∀ (Δ' : TyVarCtx) (Γ : LftCtx), LftSubstOk T_d αs Γ_d Γ →
        w₀.ArityOk D → w₁.ArityOk D →
        SharedSubtypeV D Δ' Γ var (w₀.substDecl T_d αs ρs)
          (w₁.substDecl T_d αs ρs))
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowDeadRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanLeft
    ?mutLoanRight ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?symbolicElim ?symbolicSubtype ?ifThenElse ?ifThenElseElim
    ?covariant ?contravariant ?invariant h
  case literalValue =>
      intros; rename_i he₀ he₁ Δ' Γ hΓ h₀ h₁
      subst he₀; subst he₁
      simp only [Value.substDecl, Literal.Val.toType]
      exact .literalValue rfl rfl
  case symbolicElim =>
      intros; subst_vars
      simp only [Value.substDecl]
      exact .symbolicElim rfl rfl
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ hs ih Δ' Γ hΓ h₀ h₁
      subst he₀; subst he₁
      simp only [Value.substDecl]
      exact .symbolicSubtype rfl rfl
        (by simpa only [Value.substDecl] using ih Δ' Γ hΓ trivial trivial)
  case ifThenElse =>
      intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ Δ' Γ hΓ h₀ h₁
      subst he₀; subst he₁
      simp only [Value.substDecl]
      exact .ifThenElse rfl rfl
        (ih₀ Δ' Γ hΓ h₀.1 h₁.1) (ih₁ Δ' Γ hΓ h₀.2 h₁.2)
  case ifThenElseElim =>
      intros; rename_i he₀ hs₀ hs₁ ih₀ ih₁ Δ' Γ hΓ h₀ h₁
      subst he₀
      simp only [Value.substDecl]
      exact .ifThenElseElim rfl (ih₀ Δ' Γ hΓ h₀.1 h₁) (ih₁ Δ' Γ hΓ h₀.2 h₁)
  case resLoan =>
      intros; rename_i he₀ he₁ hα hβ hp _ _ ihc ihf Δ' Γ hΓ h₀ h₁
      subst he₀; subst he₁
      simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
      exact .resLoan rfl rfl (hΓ.1 hα) (hΓ.1 hβ) (Compat.substDecl hD hp h₀.1)
        (ihc Δ' Γ hΓ h₀.2.1 h₁.2.1) (ihf Δ' Γ hΓ h₀.2.2 h₁.2.2)
  case resBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ hf ihp Δ' Γ hΓ h₀ h₁
      subst he₀; subst he₁
      simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
      exact .resBorrow rfl rfl (hΓ.1 hα) (hΓ.1 hβ)
        (ihp Δ' Γ hΓ h₀.1 h₁.1) (Compat.substDecl hD hf h₀.2)
  case resLoanActivate =>
      intros; rename_i he₀ he₁ hd hpc hcf Δ' Γ hΓ h₀ h₁
      subst he₀; subst he₁
      simp only [Value.substDecl]
      exact .resLoanActivate rfl rfl (hΓ.2 hd)
        (Compat.substDecl hD hpc h₀.1) (Compat.substDecl hD hcf h₀.2.1)
  case resBorrowActivate =>
      intros; rename_i he₀ he₁ hd Δ' Γ hΓ h₀ h₁
      subst he₀; subst he₁
      simp only [Value.substDecl]
      exact .resBorrowActivate rfl rfl (hΓ.2 hd)
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ hd hpc hcf Δ' Γ hΓ h₀ h₁
      subst he₀; subst he₁
      simp only [Value.substDecl]
      exact .resLoanDeadRight rfl rfl (hΓ.2 hd)
        (Compat.substDecl hD hpc h₁.1) (Compat.substDecl hD hcf h₁.2.1)
  case resBorrowDeadRight =>
      intros; rename_i he₀ he₁ hd Δ' Γ hΓ h₀ h₁
      subst he₀; subst he₁
      simp only [Value.substDecl]
      exact .resBorrowDeadRight rfl rfl (hΓ.2 hd)
  case refl =>
      intros; rename_i heq _ _ _ _ _
      exact .refl (by rw [heq])
  case transRule =>
      intro Γ_d w₀ wₘ w₁ hs₀ hs₁ ih₀ ih₁ Δ' Γ hΓ h₀ h₂
      have hwrap : Subtype D Δ_d Γ_d ∅ (.shrBorrow none w₀) (.shrBorrow none wₘ) :=
        .shrBorrow rfl rfl (.refl rfl) hs₀
      have hm : wₘ.ArityOk D := (hwrap.arityOk_iff hD).mp h₀
      exact .transRule (ih₀ Δ' Γ hΓ h₀ hm) (ih₁ Δ' Γ hΓ hm h₂)
  case mutBorrow =>
      intros; rename_i hv₀ hv₁ hge hcp _ ih Δ' Γ hΓ h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
      exact .mutBorrow rfl rfl (hΓ.1 hge) (Compat.substDecl hD hcp h₀.1)
        (ih Δ' Γ hΓ h₀.2 h₁.2)
  case shrBorrow =>
      intros; rename_i hv₀ hv₁ hge _ ih Δ' Γ hΓ h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
      exact .shrBorrow rfl rfl (hΓ.1 hge) (ih Δ' Γ hΓ h₀ h₁)
  case mutLoan =>
      intros; rename_i hv₀ hv₁ hle _ ih Δ' Γ hΓ h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
      exact .mutLoan rfl rfl (hΓ.1 hle) (ih Δ' Γ hΓ h₀ h₁)
  case shrLoan =>
      intros; rename_i hv₀ hv₁ _ ih Δ' Γ hΓ h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
      exact .shrLoan rfl rfl (ih Δ' Γ hΓ h₀ h₁)
  case box =>
      intros; rename_i hv₀ hv₁ _ ih Δ' Γ hΓ h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
      exact .box rfl rfl (ih Δ' Γ hΓ h₀ h₁)
  case tuple =>
      intros; rename_i hv₀ hv₁ hlen _ ih Δ' Γ hΓ h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
      refine .tuple rfl rfl (by simpa using hlen) (fun i hi => ?_)
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact ih i hi Δ' Γ hΓ (h₀.get i hi) (h₁.get i (hlen ▸ hi))
  case bot =>
      intros; rename_i hv₀ hv₁ hcp Δ' Γ hΓ h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.substDecl]
      exact .bot rfl rfl (Compat.substDecl hD hcp h₀)
  case mutBorrowDeadRight =>
      intros; rename_i hv₁ hdead hcp Δ' Γ hΓ h₀ h₁
      subst hv₁
      simp only [Value.substDecl]
      exact .mutBorrowDeadRight rfl (hΓ.2 hdead)
        (by simpa only [Value.substDecl] using Compat.substDecl hD hcp h₀)
  case shrBorrowDeadRight =>
      intros; rename_i hv₁ hdead hcp Δ' Γ hΓ h₀ h₁
      subst hv₁
      simp only [Value.substDecl]
      exact .shrBorrowDeadRight rfl (hΓ.2 hdead)
        (by simpa only [Value.substDecl] using Compat.substDecl hD hcp h₀)
  case mutLoanDeadLeft =>
      intros; rename_i hv₀ hv₁ hdead _ ih Δ' Γ hΓ h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.substDecl, Value.ArityOk] at h₀ ⊢
      exact .mutLoanDeadLeft rfl rfl (hΓ.2 hdead) (ih Δ' Γ hΓ h₀ h₁)
  case shrLoanLeft =>
      intros; rename_i hv₀ hv₁ _ ih Δ' Γ hΓ h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.substDecl, Value.ArityOk] at h₀ ⊢
      exact .shrLoanLeft rfl rfl (ih Δ' Γ hΓ h₀ h₁)
  case mutLoanRight =>
      intros; rename_i hv₀ hv₁ _ ih Δ' Γ hΓ h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.substDecl, Value.ArityOk] at h₁ ⊢
      exact .mutLoanRight rfl rfl (ih Δ' _ (hΓ.kill _) h₀ h₁)
  case shrLoanRight =>
      intros; rename_i hv₀ hv₁ _ ih Δ' Γ hΓ h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.substDecl, Value.ArityOk] at h₁ ⊢
      exact .shrLoanRight rfl rfl (ih Δ' Γ hΓ h₀ h₁)
  case adt =>
      intros; rename_i hv₀ hv₁ hd hlenα hcomp hlenτ _ ih Δ' Γ hΓ h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
      obtain ⟨_, _, _, h₀⟩ := h₀
      obtain ⟨_, _, _, h₁⟩ := h₁
      refine .adt rfl rfl hd (by simpa using hlenα) (fun i hi => ?_)
        (by simpa using hlenτ) (fun j hj => ?_)
      · simp only [List.length_map] at hi
        simp only [List.getElem_map]
        exact LftComp.substDecl hΓ (hcomp i hi)
      · simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact ih j hj Δ' Γ hΓ (h₀.get j hj) (h₁.get j (hlenτ ▸ hj))
  case cons =>
      intros; rename_i hv₀ hv₁ hlenτ hcompat hlenυ _ ih Δ' Γ hΓ h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
      obtain ⟨T_d₀, hd₀, hlen₀, hτ₀, hυ₀⟩ := h₀
      obtain ⟨T_d₁, hd₁, hlen₁, hτ₁, hυ₁⟩ := h₁
      refine .cons rfl rfl (by simpa using hlenτ) ?_
        (by simpa using hlenυ) (fun k hk => ?_)
      · intro j hj
        simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact Compat.substDecl hD (hcompat j hj) (hτ₀.get j hj)
      · simp only [List.length_map] at hk
        simp only [List.getElem_map]
        exact ih k hk Δ' Γ hΓ (hυ₀.get k hk) (hυ₁.get k (hlenυ ▸ hk))
  case consAdt =>
      intros; rename_i τf hv₀ hv₁ hd hlenα hlenτ hcompat hn hτf hlenυ _ ih Δ' Γ hΓ h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
      obtain ⟨T_d₀, hd₀, hlen₀, hτ₀, hυ₀⟩ := h₀
      obtain ⟨T_d₁, hd₁, hlen₁, hτ₁⟩ := h₁
      obtain rfl := hd₁.unique hd
      have harity : Values.ArityOk D τf := by
        rw [← hτf]; exact TypeDecl.fieldTypes_arityOk hD hd hτ₁
      have hsub := le_of_eq hlen₁
      refine .consAdt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ)
        ?_ hn rfl ?_ ?_
      · intro j hj
        simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact Compat.substDecl hD (hcompat j hj) (hτ₀.get j hj)
      · rw [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf]
        simpa using hlenυ
      · intro k hk
        simp only [List.length_map] at hk
        simp only [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf, List.getElem_map]
        exact ih k hk Δ' Γ hΓ (hυ₀.get k hk) (harity.get k (hlenυ ▸ hk))
  case adtStruct =>
      intros; rename_i τf hv₀ hv₁ hd hlenα hone hlenτ hcompat hτf hlenυ _ ih Δ' Γ hΓ h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
      obtain ⟨T_d₀, hd₀, hlen₀, hτ₀⟩ := h₀
      obtain ⟨T_d₁, hd₁, hlen₁, hτ₁, hυ₁⟩ := h₁
      obtain rfl := hd₀.unique hd
      have harity : Values.ArityOk D τf := by
        rw [← hτf]; exact TypeDecl.fieldTypes_arityOk hD hd hτ₀
      have hsub := le_of_eq hlen₀
      refine .adtStruct rfl rfl hd (by simpa using hlenα) hone
        (by simpa using hlenτ) ?_ rfl ?_ ?_
      · intro j hj
        simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact Compat.substDecl hD (hcompat j hj) (hτ₀.get j hj)
      · rw [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf]
        simpa using hlenυ
      · intro k hk
        simp only [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf,
          List.length_map] at hk
        simp only [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf, List.getElem_map]
        exact ih k hk Δ' Γ hΓ (harity.get k hk) (hυ₁.get k (hlenυ ▸ hk))
  case covariant =>
      intros; rename_i _ ih Δ' Γ hΓ h₀ h₁
      exact .covariant (ih Δ' Γ hΓ h₀ h₁)
  case contravariant =>
      intros; rename_i _ ih Δ' Γ hΓ h₀ h₁
      exact .contravariant (ih Δ' Γ hΓ h₁ h₀)
  case invariant =>
      intros; rename_i _ _ ih₀ ih₁ Δ' Γ hΓ h₀ h₁
      exact .invariant (ih₀ Δ' Γ hΓ h₀ h₁) (ih₁ Δ' Γ hΓ h₁ h₀)

/-! ### Substitution for subtyping and forgettability

Unlike `SharedSubtype`, `Forgettable` reads the type-variable context, so the
induction carries one more piece of data: every selected type argument must be
forgettable outside an indirection, as required by the declaration's context.
Both halves have to survive the `Γ.kill` of `Forgettable-MutableBorrow`, which
is why they are bundled and given a single `kill` lemma. -/

/-- The simulation the subtyping substitution descends along. -/
structure SubstOk (D : DeclCtx) (Δ Δ_d : TyVarCtx) (T_d : TypeDecl)
    (αs : List (Option Lifetime)) (ρs : List Value) (Γ_d Γ : LftCtx) : Prop where
  lft : LftSubstOk T_d αs Γ_d Γ
  /- Pinned at `∅`: forgettability is monotone in the index, so this is the
     strongest form of the field, and `Forgettable.of_empty_alpha` reads it at
     whatever index `Forgettable-Var` is applied at. -/
  var : ∀ (a : String), TyVarForget Δ_d a →
    Forgettable D Δ Γ ∅ false ((T_d.tyArg ρs a).getD (.var a))

/-- Public access to the declaration-substitution induction, retaining the
original private theorem and its callers. -/
theorem SharedSubtype.substituteDecl {D : DeclCtx} {Δ_d Δ : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ρs : List Value} {Γ_d Γ : LftCtx}
    {v₀ v₁ : Value} (hD : D.WellFormed) (h : SharedSubtype D Δ_d Γ_d v₀ v₁)
    (hΓ : LftSubstOk T_d αs Γ_d Γ) (h₀ : v₀.ArityOk D) (h₁ : v₁.ArityOk D) :
    SharedSubtype D Δ Γ (v₀.substDecl T_d αs ρs) (v₁.substDecl T_d αs ρs) :=
  SharedSubtype.substDecl hD h Δ Γ hΓ h₀ h₁

/-- Killing a lifetime on both sides preserves the simulation. -/
private theorem SubstOk.kill {D : DeclCtx} {Δ Δ_d : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ρs : List Value} {Γ_d Γ : LftCtx}
    (h : SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ) (β : Option Lifetime) :
    SubstOk D Δ Δ_d T_d αs ρs (Γ_d.kill β) (Γ.kill (β.bind (T_d.lftArg αs))) :=
  ⟨h.lft.kill β, fun a hb => (h.var a hb).mono (Ctx.Le.kill_self _ _)⟩

/-- The minor premises shared by the two eliminations of `substDecl` below.

    `Subtype`, `SubtypeV` and `Forgettable` form one mutual family, so their
    recursors take the *same* minor premises but each returns only its own
    motive. Transporting a `Subtype` and transporting a `Forgettable` through a
    declaration's instantiation therefore need identical case analyses; this
    macro holds them once so the two theorems below can each apply their own
    recursor without duplicating ~250 lines of proof. -/
local syntax "substDeclCases" : tactic

set_option hygiene false in
public meta section
macro_rules
  | `(tactic| substDeclCases) => `(tactic| (
      case literalValue =>
          intros; rename_i he₀ he₁ Γ hΓ h₀ h₁
          subst he₀; subst he₁
          simp only [Value.substDecl, Literal.Val.toType]
          exact .literalValue rfl rfl
      case symbolicElim =>
          intros; subst_vars
          simp only [Value.substDecl]
          exact .symbolicElim rfl rfl
      case symbolicSubtype =>
          intros; rename_i he₀ he₁ hs ih Γ hΓ h₀ h₁
          subst he₀; subst he₁
          simp only [Value.substDecl]
          exact .symbolicSubtype rfl rfl
            (by simpa only [Value.substDecl] using ih Γ hΓ trivial trivial)
      case ifThenElse =>
          intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ Γ hΓ h₀ h₁
          subst he₀; subst he₁
          simp only [Value.substDecl]
          exact .ifThenElse rfl rfl (ih₀ Γ hΓ h₀.1 h₁.1) (ih₁ Γ hΓ h₀.2 h₁.2)
      case ifThenElseElim =>
          intros; rename_i he₀ hs₀ hs₁ ih₀ ih₁ Γ hΓ h₀ h₁
          subst he₀
          simp only [Value.substDecl]
          exact .ifThenElseElim rfl (ih₀ Γ hΓ h₀.1 h₁) (ih₁ Γ hΓ h₀.2 h₁)
      case symbolic =>
          intros; subst_vars
          simp only [Value.substDecl]
          exact .symbolic rfl
      case ifThenElse_1 =>
          intros; rename_i he hs₀ hs₁ ih₀ ih₁ Γ hΓ h₀
          subst he
          simp only [Value.substDecl]
          exact .ifThenElse rfl (ih₀ Γ hΓ h₀.1) (ih₁ Γ hΓ h₀.2)
      case resLoan =>
          intros; rename_i he₀ he₁ hα hβ _ _ _ ihp ihc ihf Γ hΓ h₀ h₁
          subst he₀; subst he₁
          simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
          have hp := ihp Γ hΓ h₁.1 h₀.1
          have hc := ihc Γ hΓ h₀.2.1 h₁.2.1
          rw [Finset.image_empty] at hp hc
          exact .resLoan rfl rfl (hΓ.lft.1 hα) (hΓ.lft.1 hβ) hp hc
            (ihf Γ hΓ h₀.2.2 h₁.2.2)
      case resBorrow =>
          intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf Γ hΓ h₀ h₁
          subst he₀; subst he₁
          simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
          have hp := ihp Γ hΓ h₀.1 h₁.1
          have hf := ihf Γ hΓ h₁.2 h₀.2
          rw [Finset.image_empty] at hp hf
          exact .resBorrow rfl rfl (hΓ.lft.1 hα) (hΓ.lft.1 hβ) hp hf
      case resLoanActivate =>
          intros; rename_i he₀ he₁ hd hcf _ ih Γ hΓ h₀ h₁
          subst he₀; subst he₁
          simp only [Value.substDecl]
          apply Subtype.resLoanActivate rfl rfl (hΓ.lft.2 hd)
            (Compat.substDecl hD hcf h₀.2.1)
          simpa only [Value.substDecl, Finset.image_empty] using
            ih Γ hΓ ⟨h₀.1, h₀.2.1⟩
      case resBorrowActivate =>
          intros; rename_i he₀ he₁ hd Γ hΓ h₀ h₁
          subst he₀; subst he₁
          simp only [Value.substDecl]
          exact .resBorrowActivate rfl rfl (hΓ.lft.2 hd)
      case resLoanDeadRight =>
          intros; rename_i he₀ he₁ hd hpc hcf Γ hΓ h₀ h₁
          subst he₀; subst he₁
          simp only [Value.substDecl]
          exact .resLoanDeadRight rfl rfl (hΓ.lft.2 hd)
            (Compat.substDecl hD hpc h₁.1) (Compat.substDecl hD hcf h₁.2.1)
      case resBorrowDeadRight =>
          intros; rename_i he₀ he₁ hd Γ hΓ h₀ h₁
          subst he₀; subst he₁
          simp only [Value.substDecl]
          exact .resBorrowDeadRight rfl rfl (hΓ.lft.2 hd)
      case resLoan_1 =>
          intros; rename_i hv _ _ ihc ihf Γ hΓ h₀
          subst hv
          simp only [Value.substDecl]
          apply Forgettable.resLoan rfl
          · simpa only [Value.substDecl] using ihc Γ hΓ ⟨h₀.1, h₀.2.1⟩
          · simpa only [Value.substDecl] using ihf Γ hΓ h₀.2.2
      case resBorrow_1 =>
          intros; rename_i hv _ ih Γ hΓ h₀
          subst hv
          simp only [Value.substDecl]
          apply Forgettable.resBorrow rfl
          simpa only [Value.substDecl] using ih Γ hΓ ⟨h₀.2, h₀.1⟩
      case refl =>
          intros; rename_i he₀ _ _ _ _
          exact .refl (by rw [he₀])
      case transRule =>
          /- The middle value's arity invariant comes from the first premise. -/
          intros; rename_i hs₀ _ ih₀ ih₁ Γ hΓ h₀ h₂
          exact .transRule (ih₀ Γ hΓ h₀ ((hs₀.arityOk_iff hD).mp h₀))
            (ih₁ Γ hΓ ((hs₀.arityOk_iff hD).mp h₀) h₂)
      case mutBorrow =>
          intros; rename_i hv₀ hv₁ hge _ _ ihp ihc Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
          /- Both premises sit at `∅`, and `∅` is fixed by the renaming. -/
          have hsp := ihp Γ hΓ h₁.1 h₀.1
          have hsc := ihc Γ hΓ h₀.2 h₁.2
          rw [Finset.image_empty] at hsp hsc
          exact .mutBorrow rfl rfl (hΓ.lft.1 hge) hsp hsc
      case shrBorrow =>
          intros; rename_i hv₀ hv₁ hge hss Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
          exact .shrBorrow rfl rfl (hΓ.lft.1 hge)
            (SharedSubtype.substDecl hD hss Δ Γ hΓ.lft h₀ h₁)
      case mutLoan =>
          intros; rename_i hv₀ hv₁ hle _ ih Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
          exact .mutLoan rfl rfl (hΓ.lft.1 hle) (ih Γ hΓ h₀ h₁)
      case shrLoan =>
          intros; rename_i hv₀ hv₁ hle _ ih Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
          /- The premise sits at `insert β Α`, and the renaming distributes over
             `insert`, which is exactly the index the rebuilt rule needs. -/
          have hin := ih Γ hΓ h₀ h₁
          rw [Finset.image_insert] at hin
          exact .shrLoan rfl rfl (hΓ.lft.1 hle) hin
      case shrLoanSubsumed =>
          intros; rename_i hv₀ hv₁ hmem hle _ ih Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₀ ⊢
          exact .shrLoanSubsumed rfl rfl (Finset.mem_image_of_mem _ hmem)
            (hΓ.lft.1 hle) (ih Γ hΓ h₀ h₁)
      case box =>
          intros; rename_i hv₀ hv₁ _ ih Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
          exact .box rfl rfl (ih Γ hΓ h₀ h₁)
      case tuple =>
          intros; rename_i hv₀ hv₁ hlen _ ih Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
          refine .tuple rfl rfl (by simpa using hlen) (fun i hi => ?_)
          simp only [List.length_map] at hi
          simp only [List.getElem_map]
          exact ih i hi Γ hΓ (h₀.get i hi) (h₁.get i (hlen ▸ hi))
      case bot =>
          intros; rename_i hv₀ hv₁ _ hcp ihf Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl]
          exact .bot rfl rfl (ihf Γ hΓ h₀) (Compat.substDecl hD hcp h₁)
      case mutBorrowDeadRight =>
          intros; rename_i hv₁ hdead _ hcpc hcp ihf Γ hΓ h₀ h₁
          subst hv₁
          simp only [Value.substDecl]
          exact .mutBorrowDeadRight rfl (hΓ.lft.2 hdead) (ihf Γ hΓ h₀)
            (Compat.substDecl hD hcpc h₁.1)
            (by simpa only [Value.substDecl] using Compat.substDecl hD hcp h₀)
      case shrBorrowDeadRight =>
          intros; rename_i hv₁ hdead _ hcp ihf Γ hΓ h₀ h₁
          subst hv₁
          simp only [Value.substDecl]
          exact .shrBorrowDeadRight rfl (hΓ.lft.2 hdead) (ihf Γ hΓ h₀)
            (by simpa only [Value.substDecl] using Compat.substDecl hD hcp h₀)
      case mutLoanDeadLeft =>
          intros; rename_i hv₀ hv₁ hdead _ ih Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₀ ⊢
          exact .mutLoanDeadLeft rfl rfl (hΓ.lft.2 hdead) (ih Γ hΓ h₀ h₁)
      case shrLoanDeadLeft =>
          intros; rename_i hv₀ hv₁ hdead _ ih Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₀ ⊢
          exact .shrLoanDeadLeft rfl rfl (hΓ.lft.2 hdead) (ih Γ hΓ h₀ h₁)
      case mutLoanRight =>
          intros; rename_i hv₀ hv₁ _ _ ihsub ihf Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₁ ⊢
          exact .mutLoanRight rfl rfl (ihsub _ (hΓ.kill _) h₀ h₁) (ihf Γ hΓ h₀)
      case mutLoanSame =>
          intros; rename_i hv₀ hv₁ _ ih Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₁ ⊢
          exact .mutLoanSame rfl rfl (ih Γ hΓ h₀ h₁)
      case shrLoanRight =>
          intros; rename_i hv₀ hv₁ _ ih Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₁ ⊢
          have hin := ih Γ hΓ h₀ h₁
          rw [Finset.image_insert] at hin
          exact .shrLoanRight rfl rfl hin
      case adt =>
          intros; rename_i hv₀ hv₁ hd hlenα hcomp hlenτ _ ih Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
          obtain ⟨_, _, _, h₀⟩ := h₀
          obtain ⟨_, _, _, h₁⟩ := h₁
          refine .adt rfl rfl hd (by simpa using hlenα) (fun i hi => ?_)
            (by simpa using hlenτ) (fun j hj => ?_)
          · simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact LftComp.substDecl hΓ.lft (hcomp i hi)
          · simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact ih j hj Γ hΓ (h₀.get j hj) (h₁.get j (hlenτ ▸ hj))
      case cons =>
          intros; rename_i hv₀ hv₁ hlenτ hcompat hlenυ _ ih Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
          obtain ⟨T_d₀, hd₀, hlen₀, hτ₀, hυ₀⟩ := h₀
          obtain ⟨T_d₁, hd₁, hlen₁, hτ₁, hυ₁⟩ := h₁
          refine .cons rfl rfl (by simpa using hlenτ) ?_
            (by simpa using hlenυ) (fun k hk => ?_)
          · intro j hj
            simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact Compat.substDecl hD (hcompat j hj) (hτ₀.get j hj)
          · simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact ih k hk Γ hΓ (hυ₀.get k hk) (hυ₁.get k (hlenυ ▸ hk))
      case consAdt =>
          intros; rename_i τf hv₀ hv₁ hd hlenα hlenτ hcompat hn hτf hlenυ _ ih Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
          obtain ⟨T_d₀, hd₀, hlen₀, hτ₀, hυ₀⟩ := h₀
          obtain ⟨T_d₁, hd₁, hlen₁, hτ₁⟩ := h₁
          obtain rfl := hd₁.unique hd
          have harity : Values.ArityOk D τf := by
            rw [← hτf]; exact TypeDecl.fieldTypes_arityOk hD hd hτ₁
          have hsub := le_of_eq hlen₁
          refine .consAdt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ)
            ?_ hn rfl ?_ ?_
          · intro j hj
            simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact Compat.substDecl hD (hcompat j hj) (hτ₀.get j hj)
          · rw [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf]
            simpa using hlenυ
          · intro k hk
            simp only [List.length_map] at hk
            simp only [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf, List.getElem_map]
            exact ih k hk Γ hΓ (hυ₀.get k hk) (harity.get k (hlenυ ▸ hk))
      case adtStruct =>
          intros; rename_i τf hv₀ hv₁ hd hlenα hone hlenτ hcompat hτf hlenυ _ ih Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
          obtain ⟨T_d₀, hd₀, hlen₀, hτ₀⟩ := h₀
          obtain ⟨T_d₁, hd₁, hlen₁, hτ₁, hυ₁⟩ := h₁
          obtain rfl := hd₀.unique hd
          have harity : Values.ArityOk D τf := by
            rw [← hτf]; exact TypeDecl.fieldTypes_arityOk hD hd hτ₀
          have hsub := le_of_eq hlen₀
          refine .adtStruct rfl rfl hd (by simpa using hlenα) hone
            (by simpa using hlenτ) ?_ rfl ?_ ?_
          · intro j hj
            simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact Compat.substDecl hD (hcompat j hj) (hτ₀.get j hj)
          · rw [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf]
            simpa using hlenυ
          · intro k hk
            simp only [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf,
              List.length_map] at hk
            simp only [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf, List.getElem_map]
            exact ih k hk Γ hΓ (harity.get k hk) (hυ₁.get k (hlenυ ▸ hk))
      case covariant =>
          intros; rename_i _ ih Γ hΓ h₀ h₁
          /- `SubtypeV`'s premises sit at `∅`, which the renaming fixes. -/
          have hs := ih Γ hΓ h₀ h₁
          rw [Finset.image_empty] at hs
          exact .covariant hs
      case contravariant =>
          intros; rename_i _ ih Γ hΓ h₀ h₁
          have hs := ih Γ hΓ h₁ h₀
          rw [Finset.image_empty] at hs
          exact .contravariant hs
      case invariant =>
          intros; rename_i _ _ ih₀ ih₁ Γ hΓ h₀ h₁
          have hs₀ := ih₀ Γ hΓ h₀ h₁
          have hs₁ := ih₁ Γ hΓ h₁ h₀
          rw [Finset.image_empty] at hs₀ hs₁
          exact .invariant hs₀ hs₁
      case var =>
          intros; rename_i _ ins _ nm hv htv Γ hΓ h₀
          subst hv
          simp only [Value.substDecl]
          /- The simulation supplies the type argument at `∅`; forgettability is
             monotone in the index, so it reads at the image index too. -/
          exact (hΓ.var nm htv).change_indices.of_empty_alpha
      case box_1 =>
          intros; rename_i hv _ ih Γ hΓ h₀
          subst hv
          simp only [Value.substDecl, Value.ArityOk] at h₀ ⊢
          exact .box rfl (ih Γ hΓ h₀)
      case tuple_1 =>
          intros; rename_i hv _ ih Γ hΓ h₀
          subst hv
          simp only [Value.substDecl, Value.ArityOk] at h₀ ⊢
          refine .tuple rfl (fun i hi => ?_)
          simp only [List.length_map] at hi
          simp only [List.getElem_map]
          exact ih i hi Γ hΓ (h₀.get i hi)
      case lit =>
          intros; rename_i hv Γ hΓ h₀
          subst hv
          simp only [Value.substDecl]
          exact .lit rfl
      case mutBorrow_1 =>
          intros; rename_i hv _ _ ihsub ihf Γ hΓ h₀
          subst hv
          simp only [Value.substDecl, Value.ArityOk] at h₀ ⊢
          /- Both premises sit at `∅`, which the renaming fixes. -/
          have hsub := ihsub _ (hΓ.kill _) h₀.2 h₀.1
          have hfc := ihf Γ hΓ h₀.2
          rw [Finset.image_empty] at hsub hfc
          exact .mutBorrow rfl hsub hfc
      case shrBorrow_1 =>
          intros; rename_i hv Γ hΓ h₀
          subst hv
          simp only [Value.substDecl]
          exact .shrBorrow rfl
      case mutLoan_1 =>
          intros; rename_i hv _ hcond ih Γ hΓ h₀
          subst hv
          simp only [Value.substDecl, Value.ArityOk] at h₀ ⊢
          exact .mutLoan rfl (ih Γ hΓ h₀) (hcond.imp id (fun hd => hΓ.lft.2 hd))
      case shrLoan_1 =>
          intros; rename_i hv _ hcond ih Γ hΓ h₀
          subst hv
          simp only [Value.substDecl, Value.ArityOk] at h₀ ⊢
          /- The subsuming loan of the third disjunct is renamed along with the
             index, so `Finset.mem_image_of_mem` names its instantiation. -/
          exact .shrLoan rfl (ih Γ hΓ h₀) (hcond.imp id (fun hc => hc.imp
            (fun hd => hΓ.lft.2 hd)
            (fun ⟨γ, hγ, hle⟩ => ⟨_, Finset.mem_image_of_mem _ hγ, hΓ.lft.1 hle⟩)))
      case adt_1 =>
          intros; rename_i hv hd hlenα hlenτ hlftE _ ih Γ hΓ h₀
          subst hv
          simp only [Value.substDecl, Value.ArityOk] at h₀ ⊢
          obtain ⟨_, _, _, h₀⟩ := h₀
          refine .adt rfl hd (by simpa only [List.length_map] using hlenα)
            (by simpa only [List.length_map] using hlenτ) ?_
            (fun j hj hcj => ?_)
          · obtain ⟨T_dβ, hdβ, βs', hlenβ, hcompβ, hconsβ⟩ := hlftE
            refine ⟨T_dβ, hdβ,
              βs'.map (fun β : Option Lifetime => β.bind (T_d.lftArg αs)),
              by simpa only [List.length_map], fun i hi => ?_, fun c hc => ?_⟩
            · simp only [List.length_map] at hi
              simpa only [List.getElem_map] using
                LftComp.substDecl hΓ.lft (hcompβ i hi)
            · have hle := hΓ.lft.1 (hconsβ c hc)
              simpa only [TypeDecl.lftArg_map
                (f := fun β : Option Lifetime => β.bind (T_d.lftArg αs)) rfl] using hle
          · simp only [List.length_map] at hj
            simp only [List.getElem_map]
            /- `Forgettable-Adt`'s clause premises sit at `∅`. -/
            have hfj := ih j hj hcj Γ hΓ (h₀.get j hj)
            rw [Finset.image_empty] at hfj
            exact hfj
      case cons_1 =>
          intros; rename_i hv hd hlenτ hn hlenυ _ ih Γ hΓ h₀
          subst hv
          simp only [Value.substDecl, Value.ArityOk] at h₀ ⊢
          obtain ⟨_, _, _, _, h₀⟩ := h₀
          refine .cons rfl hd (by simpa only [List.length_map] using hlenτ) hn
            (by simpa only [List.length_map] using hlenυ) (fun k hk => ?_)
          simp only [List.length_map] at hk
          simp only [List.getElem_map]
          exact ih k hk Γ hΓ (h₀.get k hk)
      case struct_1 =>
          intros; rename_i τf hv hd hlenα hlenτ hone hτf _ ih Γ hΓ h₀
          subst hv; subst hτf
          simp only [Value.substDecl, Value.ArityOk] at h₀ ⊢
          obtain ⟨T_d₀, hd₀, hlen₀, hτ₀⟩ := h₀
          obtain rfl := hd₀.unique hd
          refine .struct rfl hd (by simpa only [List.length_map] using hlenα)
            (by simpa only [List.length_map] using hlenτ) hone
            (TypeDecl.fieldTypes_substDecl hD hd (le_of_eq hlen₀)).symm
            (fun k hk => ?_)
          simp only [List.length_map] at hk
          simp only [List.getElem_map]
          exact ih k hk Γ hΓ ((TypeDecl.fieldTypes_arityOk hD hd hτ₀).get k hk)
      case bot_1 =>
          intros; rename_i hv Γ hΓ h₀
          subst hv
          simp only [Value.substDecl]
          exact .bot rfl))

end

/-- **Subtyping is preserved by instantiating a declaration's binders.**

    This is `motive_1` of the shared case analysis; `Forgettable.substDecl`
    below is `motive_3` of the very same one. -/
theorem Subtype.substDecl {D : DeclCtx} {Δ Δ_d : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ρs : List Value}
    (hD : D.WellFormed)
    {Γ_d : LftCtx} {Α_d : LftSet} {w₀ w₁ : Value}
    (h : Subtype D Δ_d Γ_d Α_d w₀ w₁) :
    ∀ Γ : LftCtx, SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
      w₀.ArityOk D → w₁.ArityOk D →
      Subtype D Δ Γ (Α_d.image (fun β => β.bind (T_d.lftArg αs)))
        (w₀.substDecl T_d αs ρs) (w₁.substDecl T_d αs ρs) := by
  refine Subtype.rec (t := h)
    (motive_1 := fun Γ_d Α_d w₀ w₁ _ =>
      ∀ Γ : LftCtx, SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.ArityOk D → w₁.ArityOk D →
        Subtype D Δ Γ (Α_d.image (fun β => β.bind (T_d.lftArg αs)))
          (w₀.substDecl T_d αs ρs) (w₁.substDecl T_d αs ρs))
    (motive_2 := fun Γ_d p w₀ w₁ _ =>
      ∀ Γ : LftCtx, SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.ArityOk D → w₁.ArityOk D →
        SubtypeV D Δ Γ p (w₀.substDecl T_d αs ρs) (w₁.substDecl T_d αs ρs))
    (motive_3 := fun Γ_d Α_d ins w _ =>
      ∀ Γ : LftCtx, SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ → w.ArityOk D →
        Forgettable D Δ Γ (Α_d.image (fun β => β.bind (T_d.lftArg αs))) ins
          (w.substDecl T_d αs ρs))
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowDeadRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?symbolicElim ?symbolicSubtype ?ifThenElse ?ifThenElseElim
    ?covariant ?contravariant ?invariant
    ?var ?box_1 ?tuple_1 ?lit ?mutBorrow_1 ?shrBorrow_1
    ?mutLoan_1 ?shrLoan_1 ?resBorrow_1 ?resLoan_1 ?adt_1 ?cons_1 ?struct_1 ?bot_1
    ?symbolic ?ifThenElse_1
  substDeclCases

/-- `Subtype.substDecl` read at the empty index: `∅` is a fixed point of the
    declaration's lifetime renaming, so a derivation with no enclosing
    target-side shared loan instantiates to one with none either.

    This is the shape every caller pinned at `∅` — `SubtypeV`, `Forgettable`,
    `EquivType` — wants, and it saves them from rewriting with
    `Finset.image_empty` at each use. -/
theorem Subtype.substDecl_empty {D : DeclCtx} {Δ Δ_d : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ρs : List Value}
    (hD : D.WellFormed)
    {Γ_d : LftCtx} {w₀ w₁ : Value}
    (h : Subtype D Δ_d Γ_d ∅ w₀ w₁) :
    ∀ Γ : LftCtx, SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
      w₀.ArityOk D → w₁.ArityOk D →
      Subtype D Δ Γ ∅ (w₀.substDecl T_d αs ρs) (w₁.substDecl T_d αs ρs) := by
  intro Γ hΓ h₀ h₁
  have hs := Subtype.substDecl (Δ := Δ) (ρs := ρs) hD h Γ hΓ h₀ h₁
  rwa [Finset.image_empty] at hs

/-- **Forgettability is preserved by instantiating a declaration's binders.**

    This is `motive_3` of the shared case analysis whose `motive_1` is
    `Subtype.substDecl` above; like it, the index travels along the
    declaration's lifetime renaming. -/
theorem Forgettable.substDecl {D : DeclCtx} {Δ Δ_d : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ρs : List Value}
    (hD : D.WellFormed)
    {Γ_d : LftCtx} {Α_d : LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ_d Γ_d Α_d inside v) :
    ∀ Γ : LftCtx, SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ → v.ArityOk D →
      Forgettable D Δ Γ (Α_d.image (fun β => β.bind (T_d.lftArg αs))) inside
        (v.substDecl T_d αs ρs) := by
  refine Forgettable.rec (t := h)
    (motive_1 := fun Γ_d Α_d w₀ w₁ _ =>
      ∀ Γ : LftCtx, SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.ArityOk D → w₁.ArityOk D →
        Subtype D Δ Γ (Α_d.image (fun β => β.bind (T_d.lftArg αs)))
          (w₀.substDecl T_d αs ρs) (w₁.substDecl T_d αs ρs))
    (motive_2 := fun Γ_d p w₀ w₁ _ =>
      ∀ Γ : LftCtx, SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.ArityOk D → w₁.ArityOk D →
        SubtypeV D Δ Γ p (w₀.substDecl T_d αs ρs) (w₁.substDecl T_d αs ρs))
    (motive_3 := fun Γ_d Α_d ins w _ =>
      ∀ Γ : LftCtx, SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ → w.ArityOk D →
        Forgettable D Δ Γ (Α_d.image (fun β => β.bind (T_d.lftArg αs))) ins
          (w.substDecl T_d αs ρs))
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowDeadRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?symbolicElim ?symbolicSubtype ?ifThenElse ?ifThenElseElim
    ?covariant ?contravariant ?invariant
    ?var ?box_1 ?tuple_1 ?lit ?mutBorrow_1 ?shrBorrow_1
    ?mutLoan_1 ?shrLoan_1 ?resBorrow_1 ?resLoan_1 ?adt_1 ?cons_1 ?struct_1 ?bot_1
    ?symbolic ?ifThenElse_1
  substDeclCases

/-- `Forgettable.substDecl` read at the empty index: `∅` is a fixed point of the
    declaration's lifetime renaming, so a derivation with no enclosing
    target-side shared loan instantiates to one with none either.

    This is the shape every caller pinned at `∅` wants — the premises of
    `Forgettable-MutableBorrow` and `Forgettable-Adt`, and
    `TypeDecl.WfForgettable` — and it saves them from rewriting with
    `Finset.image_empty` at each use. -/
theorem Forgettable.substDecl_empty {D : DeclCtx} {Δ Δ_d : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ρs : List Value}
    (hD : D.WellFormed)
    {Γ_d : LftCtx} {inside : Bool} {v : Value}
    (h : Forgettable D Δ_d Γ_d ∅ inside v) :
    ∀ Γ : LftCtx, SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ → v.ArityOk D →
      Forgettable D Δ Γ ∅ inside (v.substDecl T_d αs ρs) := by
  intro Γ hΓ h₀
  have hf := Forgettable.substDecl (Δ := Δ) (ρs := ρs) hD h Γ hΓ h₀
  rwa [Finset.image_empty] at hf

/-! ### The forgettability conditions of a declaration, read at a use site -/

/-- **Every instantiated field type of a declared ADT is forgettable outside
an indirection**, as soon as the use site satisfies its mandatory constraints:
selected type arguments are forgettable outside an indirection, and the
ambient context entails the declared lifetime constraints.

These are exactly the premises of `Forgettable-Adt`, so a folded ADT that is
forgettable hands down forgettability to each of its instantiated field
types. -/
theorem TypeDecl.fieldTypes_forgettable {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {T : String} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hd : D.HasTypeDecl T T_d)
    (hlen : τs.length = T_d.typeVars.length)
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ)
    (hlft : AdtLftForgettable D Γ T αs)
    (hvars : ∀ j (hj : j < τs.length),
      T_d.forget[j]? = some true → Forgettable D Δ Γ ∅ false τs[j])
    (n : Nat) {τ : Value} (hτ : τ ∈ T_d.fieldTypes n αs τs) :
    Forgettable D Δ Γ ∅ false τ := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hτ
  -- the constructor at index `n` is either a real one or the empty default
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor] at hf ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hf; simp at hf
    | some Ctor => simpa using List.mem_of_getElem? hn
  have hdecl : Forgettable D T_d.tyVarCtx
      (T_d.lftCtx (hD.1 T T_d hd).1) ∅ false f :=
    (hD.1 T T_d hd).2.2.2.2.1 _ hctor f hf
  /- `AdtLftForgettable` only entails the declared constraints at a witness `αs'`
     the arguments may be weakened to, so forgettability is obtained there first
     and pulled back along the resulting subtyping. -/
  obtain ⟨T_dl, hdl, αs', hlenα, hcompα, hcons⟩ := hlft
  rw [hdl.unique hd] at hcompα hcons
  refine (Forgettable.substDeclTrans (Δ := Δ) hD
    (SubstHdrT.ofLft (τs := τs)
      ⟨hD, hlen.symm, hlen.symm, hargs, hargs, rfl⟩
      (TypeDecl.lftArg_bridge (hD.1 T T_d hd).1.2.2.2.1 hlenα hcompα))
    (Γ₀ := Γ) (Α₀ := ∅) (ins₀ := false) (g₀ := f.substDecl T_d αs' τs) ?_
    (Ctx.Le.refl Γ)
    ⟨(hD.1 T T_d hd).2.2.1 _ hctor f hf,
      (by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
        exact hD.wellFormedCtors hd _ hctor i hi)⟩).1 Variance.le_refl rfl
  refine Forgettable.substDecl_empty (Δ := Δ) hD hdecl Γ ⟨LftSubstOk.of_entailed hcons, ?_⟩
    (hD.ctor_arityOk hd n hf)
  intro a hb
  simp only [TyVarForget, TypeDecl.tyVarCtx, Set.mem_ofPred_eq] at hb
  rcases hb with ⟨i, hi, _, _, _, heq⟩ | ⟨i, hi, hvi, heq⟩
  · exact absurd heq (by simp)
  · injection heq with hname hcap
    subst hname
    have hiρ : i < τs.length := by omega
    rw [TypeDecl.tyArg_getElem (hD.1 T T_d hd).1.2.2.2.2.1 hi,
      List.getElem?_eq_getElem hiρ, Option.getD_some]
    exact hvars i hiρ hvi

end BorrowCheck.BC

end
