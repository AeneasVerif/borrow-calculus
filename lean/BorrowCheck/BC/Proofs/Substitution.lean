module

public import Mathlib.Data.Finset.Image
public import BorrowCheck.BC.DeclWellFormed
public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.HR.DeclExtend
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
    {αs : List (Option LftVar)} {x : Lifetime}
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

/-- An argument list of locally closed lifetimes never instantiates a binder
with a bound lifetime. -/
theorem TypeDecl.lftArg_ne_bound {T_d : TypeDecl} {αs : List (Option LftVar)}
    (hlc : ∀ α ∈ αs, LftVar.LC [] α) (γ : Lifetime) (b : BoundLft) :
    T_d.lftArg αs γ ≠ some (.bound b) := by
  intro h
  cases hfind : T_d.lifetimes.findIdx? (fun b => b.name = γ) with
  | none => simp [TypeDecl.lftArg, hfind] at h
  | some i =>
      simp only [TypeDecl.lftArg, hfind] at h
      cases hi : αs[i]? with
      | none => simp [hi] at h
      | some x =>
          simp only [hi, Option.getD_some] at h
          subst h
          have hx := hlc _ (List.mem_of_getElem? hi)
          obtain ⟨d, j⟩ := b
          simp [LftVar.LC] at hx

/-- Lifetime orderings declared by a type declaration transfer to any ambient
context that entails the declaration's lifetime constraints. -/
private theorem LftLe.substDecl {T_d : TypeDecl} {Γ : LftCtx}
    {hconsistent : T_d.Consistent}
    {αs : List (Option LftVar)}
    (hlft : ∀ c ∈ T_d.lifetimeConstraints,
      LftLe Γ (T_d.lftArg αs c.shorter) (T_d.lftArg αs c.longer))
    {α β : Option LftVar}
    (h : LftLe (T_d.lftCtx (hconsistent := hconsistent)) α β) :
    LftLe Γ (T_d.substLftVar αs α) (T_d.substLftVar αs β) := by
  induction h with
  | refl heq => exact .refl (congrArg (T_d.substLftVar αs) heq)
  | @assum a b hmem =>
      exact hlft ⟨a, b⟩ ((LftConstraint.mem_toFinset T_d.boundLifetimes
        T_d.lifetimeConstraints hconsistent.2.2.1 ⟨a, b⟩).mp hmem)
  | trans h₁ h₂ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd =>
      apply LftLe.deadLe
      cases hd with
      | @mem x hnot =>
          have hx : x ∉ T_d.boundLifetimes := hnot
          simp only [TypeDecl.substLftVar,
            TypeDecl.lftArg_eq_none_of_not_bound (αs := αs) hx]
          exact .empty
      | empty => exact .empty

/-- The lifetime side of an instantiation: the ambient context `Γ` simulates the
declaration-level context `Γ_d` along the substitution of `T_d`'s binders.

Stating it as a *relation* rather than fixing `Γ_d := T_d.lftCtx` is what lets
the substitution induction descend through the `Γ.kill` of
`Forgettable-MutableBorrow`, which may nest arbitrarily. -/
def LftSubstOk (T_d : TypeDecl) (αs : List (Option LftVar))
    (Γ_d Γ : LftCtx) : Prop :=
  (∀ {α β : Option LftVar}, LftLe Γ_d α β →
    LftLe Γ (T_d.substLftVar αs α) (T_d.substLftVar αs β)) ∧
  (∀ {α : Option LftVar}, LftDead Γ_d α →
    LftDead Γ (T_d.substLftVar αs α)) ∧
  (∀ (γ : Lifetime) (b : BoundLft), T_d.lftArg αs γ ≠ some (.bound b))

/-- At the declaration's own lifetime context, `LftSubstOk` is exactly the
entailment of the declared lifetime constraints. -/
theorem LftSubstOk.of_entailed {T_d : TypeDecl} {Γ : LftCtx}
    {hconsistent : T_d.Consistent}
    {αs : List (Option LftVar)}
    (hlft : ∀ c ∈ T_d.lifetimeConstraints,
      LftLe Γ (T_d.lftArg αs c.shorter) (T_d.lftArg αs c.longer))
    (hlc : ∀ α ∈ αs, LftVar.LC [] α) :
    LftSubstOk T_d αs (T_d.lftCtx (hconsistent := hconsistent)) Γ := by
  refine ⟨fun h => LftLe.substDecl (hconsistent := hconsistent) hlft h, fun h => ?_,
    TypeDecl.lftArg_ne_bound hlc⟩
  cases h with
  | @mem x hlive =>
      have hx : x ∉ T_d.boundLifetimes := hlive
      simp only [TypeDecl.substLftVar,
        TypeDecl.lftArg_eq_none_of_not_bound (αs := αs) hx]
      exact LftDead.empty
  | empty => exact LftDead.empty

/-- Killing a lifetime on both sides preserves the simulation. -/
theorem LftSubstOk.kill {T_d : TypeDecl} {αs : List (Option LftVar)}
    {Γ_d Γ : LftCtx} (h : LftSubstOk T_d αs Γ_d Γ) (β : Option LftVar) :
    LftSubstOk T_d αs (Γ_d.kill β) (Γ.kill (T_d.substLftVar αs β)) := by
  have hdead : ∀ {α}, LftDead (Γ_d.kill β) α →
      LftDead (Γ.kill (T_d.substLftVar αs β)) (T_d.substLftVar αs α) := by
    intro α hd
    cases hd with
    | @mem x hlive =>
        by_cases hx : LftLive Γ_d x
        · /- `x` was killed, so `β` is a free lifetime, which `αs` sends to a
             free or the empty lifetime. -/
          have hkilled : LftDead (Γ.kill (T_d.substLftVar αs β))
              (T_d.substLftVar αs β) := by
            rcases β with _ | ⟨y⟩ | b
            · exact .empty
            · cases hy : T_d.lftArg αs y with
              | none => simpa only [TypeDecl.substLftVar, hy] using LftDead.empty
              | some z =>
                  rcases z with z | b
                  · simp only [TypeDecl.substLftVar, hy]
                    exact LftDead.killed Γ (some z)
                  · exact absurd hy (h.2.2 y b)
            · exact absurd hx hlive
          exact .leDead hkilled
            ((h.1 (LftLive.le_of_not_live_kill hx hlive)).kill_mono _)
        · exact (h.2.1 (LftDead.mem hx)).kill_mono _
    | empty => exact .empty
  refine ⟨?_, hdead, h.2.2⟩
  intro α γ hle
  induction hle with
  | refl heq => exact .refl (congrArg (T_d.substLftVar αs) heq)
  | assum hmem =>
      exact (h.1 (.assum (Γ_d.kill_constraints_subset β hmem))).kill_mono _
  | trans h₁ h₂ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd => exact .deadLe (hdead hd)

/-- Opening a function-pointer binder at fresh lifetimes on both sides
    preserves the simulation, the fresh lifetimes being instantiated by
    themselves (`TypeDecl.extendLfts`/`TypeDecl.extendArgs`). -/
theorem LftSubstOk.extend {T_d : TypeDecl} {αs : List (Option LftVar)}
    {Γ_d Γ : LftCtx} (h : LftSubstOk T_d αs Γ_d Γ) {βs : List Lifetime}
    (C : List LftVarConstraint)
    (himg : ∀ γ, ∀ β ∈ βs, T_d.lftArg αs γ ≠ some (.free β))
    (hβd : ∀ β ∈ βs, β ∉ Γ_d.live) :
    LftSubstOk (T_d.extendLfts βs) (T_d.extendArgs (αs.map (·.map (LftVar.shift 0))) βs)
      (Γ_d.extend βs C)
      (Γ.extend βs ((T_d.extendLfts βs).substConstraints
        (T_d.extendArgs (αs.map (·.map (LftVar.shift 0))) βs) C)) := by
  have hsh := TypeDecl.substLftVar_map_shift h.2.2 0
  have hb' : ∀ γ b, T_d.lftArg (αs.map (·.map (LftVar.shift 0))) γ ≠ some (.bound b) := by
    intro γ b hγ
    have hγ' := hsh (some (.free γ))
    simp only [TypeDecl.substLftVar] at hγ'
    exact h.2.2 γ b (hγ' ▸ hγ)
  have himg' : ∀ a, ∀ β ∈ βs, T_d.substLftVar αs a ≠ some (.free β) := by
    intro a β hβ
    rcases a with _ | ⟨γ⟩ | b
    · simp [TypeDecl.substLftVar]
    · exact himg γ β hβ
    · simp [TypeDecl.substLftVar]
  have hfree : ∀ x, (T_d.extendLfts βs).substLftVar
      (T_d.extendArgs (αs.map (·.map (LftVar.shift 0))) βs) (some (.free x)) = none ∨
      ∃ y, (T_d.extendLfts βs).substLftVar
        (T_d.extendArgs (αs.map (·.map (LftVar.shift 0))) βs) (some (.free x)) =
          some (.free y) := by
    intro x
    have hnb := TypeDecl.lftArg_extend_ne_bound (βs := βs) hb' x
    simp only [TypeDecl.substLftVar]
    rcases hx : (T_d.extendLfts βs).lftArg
        (T_d.extendArgs (αs.map (·.map (LftVar.shift 0))) βs) x with _ | ⟨y⟩ | b
    · exact Or.inl hx
    · exact Or.inr ⟨y, hx⟩
    · exact absurd hx (hnb b)
  obtain ⟨hle, hdead⟩ := LftCtx.extend_map (C := C)
    ((T_d.extendLfts βs).substLftVar (T_d.extendArgs (αs.map (·.map (LftVar.shift 0))) βs))
    (T_d.substLftVar αs) h.1 h.2.1 himg'
    (fun a ha => (TypeDecl.substLftVar_extend_agree ha).trans (hsh a)) hfree hβd
  exact ⟨hle, hdead, TypeDecl.lftArg_extend_ne_bound hb'⟩

/-- A type argument selected by a declaration is one of the arguments. -/
theorem TypeDecl.tyArg_mem {T_d : TypeDecl} {ρs : List Value} {a : String} {ρ : Value}
    (h : T_d.tyArg ρs a = some ρ) : ρ ∈ ρs := by
  unfold TypeDecl.tyArg at h
  split at h
  · exact List.mem_of_getElem? h
  · cases h

mutual
/-- Moveability transfers from a declared field type to its instantiation, provided every
type argument selected as `move` by the declaration is itself moveable.

This is the substitution counterpart of `TypeDecl.WfMoveable`, whose conclusion is stated
under `T_d.tyVarCtx`. -/
theorem Value.isMoveable_substDecl {D : DeclCtx} {Δ : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option LftVar)} {τs : List Value}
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
      simp only [Value.substDecl, Value.isMoveable, TypeDecl.substLftVar]
      exact ⟨trivial, trivial, Value.isMoveable_substDecl hlen hargs τ_f hf⟩
  | .box _, _ => by simp only [Value.substDecl, Value.isMoveable]
  | .fnPtr .., _ => by simp only [Value.substDecl, Value.isMoveable]
  -- A loan is moveable only for the empty lifetime, which substitution preserves.
  | .mutLoan α τ, h => by
      simp only [Value.isMoveable] at h
      obtain ⟨rfl, hτ⟩ := h
      simp only [Value.substDecl, Value.isMoveable, TypeDecl.substLftVar]
      exact ⟨trivial, Value.isMoveable_substDecl hlen hargs τ hτ⟩
  | .shrLoan α τ, h => by
      simp only [Value.isMoveable] at h
      obtain ⟨rfl, hτ⟩ := h
      simp only [Value.substDecl, Value.isMoveable, TypeDecl.substLftVar]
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
    {αs : List (Option LftVar)} {τs : List Value}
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
    {αs : List (Option LftVar)} {τs : List Value}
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
private theorem LftComp.substDecl {T_d : TypeDecl} {αs : List (Option LftVar)}
    {Γ_d Γ : LftCtx} (h : LftSubstOk T_d αs Γ_d Γ) {var : Variance}
    {α β : Option LftVar} (hc : LftComp Γ_d var α β) :
    LftComp Γ var (T_d.substLftVar αs α) (T_d.substLftVar αs β) := by
  cases var with
  | covariant => exact h.1 hc
  | contravariant => exact h.1 hc
  | invariant => exact ⟨h.1 hc.1, h.1 hc.2⟩

/-! ### Substitution for subtyping and forgettability

Unlike `SharedSubtype`, `Forgettable` reads the type-variable context, so the
induction carries one more piece of data: every selected type argument must be
forgettable outside an indirection, as required by the declaration's context.
Both halves have to survive the `Γ.kill` of `Forgettable-MutableBorrow`, which
is why they are bundled and given a single `kill` lemma. -/

/-- Forgettability of `ρ` survives opening a function-pointer binder at
    lifetimes fresh for `ρ`. -/
def ForgetExtStable (D : DeclCtx) (Δ : TyVarCtx) (ρ : Value) : Prop :=
  ∀ (Γ : LftCtx) (βs : List Lifetime) (C : List LftVarConstraint),
    (∀ β ∈ βs, β ∉ ρ.allLifetimes) → Forgettable D Δ Γ ∅ false ρ → Forgettable D Δ (Γ.extend βs C) ∅ false ρ

/-- The simulation the subtyping substitution descends along. -/
structure SubstOk (D : DeclCtx) (Δ Δ_d : TyVarCtx) (T_d : TypeDecl)
    (αs : List (Option LftVar)) (ρs : List Value) (Γ_d Γ : LftCtx) : Prop where
  lft : LftSubstOk T_d αs Γ_d Γ
  /- Pinned at `∅`: forgettability is monotone in the index, so this is the
     strongest form of the field, and `Forgettable.of_empty_alpha` reads it at
     whatever index `Forgettable-Var` is applied at. -/
  var : ∀ (a : String), TyVarForget Δ_d a →
    Forgettable D Δ Γ ∅ false ((T_d.tyArg ρs a).getD (.var a))
  /- The selected type arguments are locally closed, so the shift the
     instantiation applies to them under a function-pointer binder leaves them
     unchanged … -/
  lc : ∀ (a : String), TyVarForget Δ_d a → ((T_d.tyArg ρs a).getD (.var a)).LC []
  /- … and their forgettability survives opening that binder. -/
  ext : ∀ (a : String), TyVarForget Δ_d a →
    ForgetExtStable D Δ ((T_d.tyArg ρs a).getD (.var a))

/-- Killing a lifetime on both sides preserves the simulation. -/
private theorem SubstOk.kill {D : DeclCtx} {Δ Δ_d : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option LftVar)} {ρs : List Value} {Γ_d Γ : LftCtx}
    (h : SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ) (β : Option LftVar) :
    SubstOk D Δ Δ_d T_d αs ρs (Γ_d.kill β) (Γ.kill (T_d.substLftVar αs β)) :=
  ⟨h.lft.kill β, fun a hb => (h.var a hb).mono (Ctx.Le.kill_self _ _), h.lc, h.ext⟩

/-- Opening a function-pointer binder at fresh lifetimes on both sides
    preserves the simulation (the arguments are shifted past the binder, as
    `Value.substDecl` does). -/
private theorem SubstOk.extend {D : DeclCtx} {Δ Δ_d : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option LftVar)} {ρs : List Value} {Γ_d Γ : LftCtx}
    (h : SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ) {βs : List Lifetime} (C : List LftVarConstraint)
    (himg : ∀ γ, ∀ β ∈ βs, T_d.lftArg αs γ ≠ some (.free β))
    (hβd : ∀ β ∈ βs, β ∉ Γ_d.live)
    (hρ : ∀ β ∈ βs, ∀ ρ ∈ ρs, β ∉ ρ.allLifetimes) :
    SubstOk D Δ Δ_d (T_d.extendLfts βs) (T_d.extendArgs (αs.map (·.map (LftVar.shift 0))) βs)
      (ρs.map (Value.shiftLft 0)) (Γ_d.extend βs C)
      (Γ.extend βs ((T_d.extendLfts βs).substConstraints
        (T_d.extendArgs (αs.map (·.map (LftVar.shift 0))) βs) C)) := by
  have harg : ∀ a, TyVarForget Δ_d a →
      ((T_d.extendLfts βs).tyArg (ρs.map (Value.shiftLft 0)) a).getD (.var a) =
        (T_d.tyArg ρs a).getD (.var a) := by
    intro a hb
    have hlc := h.lc a hb
    rw [TypeDecl.extendLfts_tyArg, TypeDecl.tyArg_map_ext]
    cases hρa : T_d.tyArg ρs a with
    | none => rfl
    | some ρ =>
        rw [hρa] at hlc
        simp only [Option.map_some, Option.getD_some] at hlc ⊢
        exact Value.shiftLft_of_LC ρ [] 0 hlc (Nat.le_refl _)
  refine ⟨h.lft.extend C himg hβd, fun a hb => ?_, fun a hb => ?_, fun a hb => ?_⟩
  · rw [harg a hb]
    refine h.ext a hb Γ βs _ (fun β hβ' hm => ?_) (h.var a hb)
    cases hρa : T_d.tyArg ρs a with
    | none => rw [hρa] at hm; simp [Value.allLifetimes] at hm
    | some ρ =>
        rw [hρa] at hm
        exact hρ β hβ' ρ (TypeDecl.tyArg_mem hρa) hm
  · rw [harg a hb]; exact h.lc a hb
  · rw [harg a hb]; exact h.ext a hb

/-- A lifetime argument instantiating a binder is one of the arguments. -/
theorem TypeDecl.lftArg_some_mem {L : Type} {T_d : TypeDecl} {αs : List (Option L)}
    {γ : Lifetime} {x : L} (h : T_d.lftArg αs γ = some x) : some x ∈ αs := by
  unfold TypeDecl.lftArg at h
  split at h
  · rename_i i _
    cases hi : αs[i]? with
    | none => rw [hi] at h; cases h
    | some y =>
        rw [hi, Option.getD_some] at h
        subst h
        exact List.mem_of_getElem? hi
  · cases h

/-- The freshness facts the function-pointer cases of the substitution need,
    from a single cofinite set. -/
private theorem fnPtr_fresh {L : Finset Lifetime} {Γ_d : LftCtx} {T_d : TypeDecl}
    {αs : List (Option LftVar)} {ρs : List Value} {n : Nat} {C C' : List LftVarConstraint}
    {τs τs' : List Value} {τ τ' : Value} {βs : List Lifetime}
    (hβ : ∀ β ∈ βs, β ∉ L ∪ Γ_d.live ∪ T_d.boundLifetimes ∪
      (αs.flatMap (fun α => (LftVar.toFree? α).toList)).toFinset ∪
      ρs.foldl (fun acc ρ => acc ∪ ρ.allLifetimes) ∅ ∪
      (Value.fnPtr n C τs τ).allLifetimes ∪ (Value.fnPtr n C' τs' τ').allLifetimes) :
    (∀ β ∈ βs, β ∉ L) ∧ (∀ β ∈ βs, β ∉ Γ_d.live) ∧ (∀ β ∈ βs, β ∉ T_d.boundLifetimes) ∧
      (∀ γ, ∀ β ∈ βs, T_d.lftArg αs γ ≠ some (.free β)) ∧
      (∀ β ∈ βs, ∀ ρ ∈ ρs, β ∉ ρ.allLifetimes) ∧
      (∀ β ∈ βs, β ∉ LftVarConstraint.lifetimes C) ∧
      (∀ β ∈ βs, β ∉ LftVarConstraint.lifetimes C') ∧
      (∀ υ ∈ τs, ∀ β ∈ βs, β ∉ υ.allLifetimes) ∧ (∀ υ ∈ τs', ∀ β ∈ βs, β ∉ υ.allLifetimes) ∧
      (∀ β ∈ βs, β ∉ τ.allLifetimes) ∧ (∀ β ∈ βs, β ∉ τ'.allLifetimes) := by
  refine ⟨fun β hb hm => hβ β hb (by simp [hm]), fun β hb hm => hβ β hb (by simp [hm]),
    fun β hb hm => hβ β hb (by simp [hm]), fun γ β hb he => hβ β hb ?_,
    fun β hb ρ hρ hm => hβ β hb (by simp [Values.mem_foldl_allLifetimes hρ hm]),
    fun β hb hm => hβ β hb (by simp [Value.allLifetimes, hm]),
    fun β hb hm => hβ β hb (by simp [Value.allLifetimes, hm]),
    fun υ hυ β hb hm => hβ β hb
      (by simp [Value.allLifetimes, Values.mem_foldl_allLifetimes hυ hm]),
    fun υ hυ β hb hm => hβ β hb
      (by simp [Value.allLifetimes, Values.mem_foldl_allLifetimes hυ hm]),
    fun β hb hm => hβ β hb (by simp [Value.allLifetimes, hm]),
    fun β hb hm => hβ β hb (by simp [Value.allLifetimes, hm])⟩
  have hm : β ∈ (αs.flatMap (fun α => (LftVar.toFree? α).toList)).toFinset :=
    List.mem_toFinset.mpr (List.mem_flatMap.mpr
      ⟨_, TypeDecl.lftArg_some_mem he, by simp [LftVar.toFree?]⟩)
  simp [hm]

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
          intros; rename_i he₀ he₁ T_d αs ρs Γ hΓ h₀ h₁
          subst he₀; subst he₁
          simp only [Value.substDecl, Literal.Val.toType]
          exact .literalValue rfl rfl
      case symbolicElim =>
          intros; subst_vars
          simp only [Value.substDecl]
          exact .symbolicElim rfl rfl
      case symbolicSubtype =>
          intros; rename_i he₀ he₁ hs ih T_d αs ρs Γ hΓ h₀ h₁
          subst he₀; subst he₁
          simp only [Value.substDecl]
          exact .symbolicSubtype rfl rfl
            (by simpa only [Value.substDecl] using ih T_d αs ρs Γ hΓ trivial trivial)
      case ifThenElse =>
          intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ T_d αs ρs Γ hΓ h₀ h₁
          subst he₀; subst he₁
          simp only [Value.substDecl]
          exact .ifThenElse rfl rfl (ih₀ T_d αs ρs Γ hΓ h₀.1 h₁.1) (ih₁ T_d αs ρs Γ hΓ h₀.2 h₁.2)
      case fSymbolic =>
          intros; subst_vars
          simp only [Value.substDecl]
          exact .symbolic rfl
      case fIfThenElse =>
          intros; rename_i he hs₀ hs₁ ih₀ ih₁ T_d αs ρs Γ hΓ h₀
          subst he
          simp only [Value.substDecl]
          exact .ifThenElse rfl (ih₀ T_d αs ρs Γ hΓ h₀.1) (ih₁ T_d αs ρs Γ hΓ h₀.2)
      case resLoan =>
          intros; rename_i he₀ he₁ hα hβ _ _ _ ihp ihc ihf T_d αs ρs Γ hΓ h₀ h₁
          subst he₀; subst he₁
          simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
          have hp := ihp T_d αs ρs Γ hΓ h₁.1 h₀.1
          have hc := ihc T_d αs ρs Γ hΓ h₀.2.1 h₁.2.1
          rw [Finset.image_empty] at hp
          exact .resLoan rfl rfl (hΓ.lft.1 hα) (hΓ.lft.1 hβ) hp
            (hc.change_alpha (LftSet.filterLe_image hΓ.lft.1 hΓ.lft.2.2))
            (ihf T_d αs ρs Γ hΓ h₀.2.2 h₁.2.2)
      case resBorrow =>
          intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf T_d αs ρs Γ hΓ h₀ h₁
          subst he₀; subst he₁
          simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
          have hp := ihp T_d αs ρs Γ hΓ h₀.1 h₁.1
          have hf := ihf T_d αs ρs Γ hΓ h₁.2 h₀.2
          rw [Finset.image_empty] at hf
          exact .resBorrow rfl rfl (hΓ.lft.1 hα) (hΓ.lft.1 hβ)
            (hp.change_alpha (LftSet.filterLe_image hΓ.lft.1 hΓ.lft.2.2)) hf
      case resLoanActivate =>
          intros; rename_i he₀ he₁ hd hcf _ ih T_d αs ρs Γ hΓ h₀ h₁
          subst he₀; subst he₁
          simp only [Value.substDecl]
          apply Subtype.resLoanActivate rfl rfl (hΓ.lft.2.1 hd)
            (Compat.substDecl hD hcf h₀.2.1)
          simpa only [Value.substDecl, Finset.image_empty] using
            ih T_d αs ρs Γ hΓ ⟨h₀.1, h₀.2.1⟩
      case resBorrowActivate =>
          intros; rename_i he₀ he₁ hd T_d αs ρs Γ hΓ h₀ h₁
          subst he₀; subst he₁
          simp only [Value.substDecl]
          exact .resBorrowActivate rfl rfl (hΓ.lft.2.1 hd)
      case resLoanDeadRight =>
          intros; rename_i he₀ he₁ hd hpc hcf T_d αs ρs Γ hΓ h₀ h₁
          subst he₀; subst he₁
          simp only [Value.substDecl]
          exact .resLoanDeadRight rfl rfl (hΓ.lft.2.1 hd)
            (Compat.substDecl hD hpc h₁.1) (Compat.substDecl hD hcf h₁.2.1)
      case resBorrowRight =>
          intros; rename_i he₀ he₁ _ _ _ _ _ _ _
          subst he₀; subst he₁
          simp only [Value.substDecl]
          exact .resBorrowRight rfl rfl
      case fResLoan =>
          intros; rename_i hv _ _ ihc ihf T_d αs ρs Γ hΓ h₀
          subst hv
          simp only [Value.substDecl]
          apply Forgettable.resLoan rfl
          · simpa only [Value.substDecl] using ihc T_d αs ρs Γ hΓ ⟨h₀.1, h₀.2.1⟩
          · simpa only [Value.substDecl] using ihf T_d αs ρs Γ hΓ h₀.2.2
      case fResBorrow =>
          intros; rename_i hv _ ih T_d αs ρs Γ hΓ h₀
          subst hv
          simp only [Value.substDecl]
          apply Forgettable.resBorrow rfl
          simpa only [Value.substDecl] using ih T_d αs ρs Γ hΓ ⟨h₀.2, h₀.1⟩
      case refl =>
          intros; rename_i he₀ _ _ _ _ _ _ _
          exact .refl (by rw [he₀])
      case transRule =>
          /- The middle value's arity invariant comes from the first premise. -/
          intros; rename_i hs₀ _ ih₀ ih₁ T_d αs ρs Γ hΓ h₀ h₂
          exact .transRule (ih₀ T_d αs ρs Γ hΓ h₀ ((hs₀.arityOk_iff hD).mp h₀))
            (ih₁ T_d αs ρs Γ hΓ ((hs₀.arityOk_iff hD).mp h₀) h₂)
      case mutBorrow =>
          intros; rename_i hv₀ hv₁ hge _ _ ihp ihc T_d αs ρs Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
          /- The promise sits at `∅`, which is fixed by the renaming; the
             current value's filtered index travels along it. -/
          have hsp := ihp T_d αs ρs Γ hΓ h₁.1 h₀.1
          have hsc := ihc T_d αs ρs Γ hΓ h₀.2 h₁.2
          rw [Finset.image_empty] at hsp
          exact .mutBorrow rfl rfl (hΓ.lft.1 hge) hsp
            (hsc.change_alpha (LftSet.filterLe_image hΓ.lft.1 hΓ.lft.2.2))
      case shrBorrow =>
          intros; rename_i hv₀ hv₁ hge _ ihs T_d αs ρs Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
          exact .shrBorrow rfl rfl (hΓ.lft.1 hge) (ihs T_d αs ρs Γ hΓ h₀ h₁)
      case mutLoan =>
          intros; rename_i hv₀ hv₁ hle _ ih T_d αs ρs Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
          exact .mutLoan rfl rfl (hΓ.lft.1 hle) (ih T_d αs ρs Γ hΓ h₀ h₁)
      case shrLoan =>
          intros; rename_i hv₀ hv₁ hle _ ih T_d αs ρs Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
          /- The premise sits at `insert β Α`, and the renaming distributes over
             `insert`, which is exactly the index the rebuilt rule needs. -/
          have hin := ih T_d αs ρs Γ hΓ h₀ h₁
          rw [Finset.image_insert] at hin
          exact .shrLoan rfl rfl (hΓ.lft.1 hle) hin
      case shrLoanSubsumed =>
          intros; rename_i hv₀ hv₁ hmem hle _ ih T_d αs ρs Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₀ ⊢
          exact .shrLoanSubsumed rfl rfl (Finset.mem_image_of_mem _ hmem)
            (hΓ.lft.1 hle) (ih T_d αs ρs Γ hΓ h₀ h₁)
      case box =>
          intros; rename_i hv₀ hv₁ _ ih T_d αs ρs Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
          exact .box rfl rfl (ih T_d αs ρs Γ hΓ h₀ h₁)
      case tuple =>
          intros; rename_i hv₀ hv₁ hlen _ ih T_d αs ρs Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
          refine .tuple rfl rfl (by simpa using hlen) (fun i hi => ?_)
          simp only [List.length_map] at hi
          simp only [List.getElem_map]
          exact ih i hi T_d αs ρs Γ hΓ (h₀.get i hi) (h₁.get i (hlen ▸ hi))
      case bot =>
          intros; rename_i hv₀ hv₁ _ hcp ihf T_d αs ρs Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl]
          exact .bot rfl rfl (ihf T_d αs ρs Γ hΓ h₀) (Compat.substDecl hD hcp h₁)
      case mutLoanDeadLeft =>
          intros; rename_i hv₀ hv₁ hdead _ ih T_d αs ρs Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₀ ⊢
          exact .mutLoanDeadLeft rfl rfl (hΓ.lft.2.1 hdead) (ih T_d αs ρs Γ hΓ h₀ h₁)
      case shrLoanDeadLeft =>
          intros; rename_i hv₀ hv₁ hdead _ ih T_d αs ρs Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₀ ⊢
          exact .shrLoanDeadLeft rfl rfl (hΓ.lft.2.1 hdead) (ih T_d αs ρs Γ hΓ h₀ h₁)
      case mutLoanRight =>
          intros; rename_i hv₀ hv₁ _ _ ihsub ihf T_d αs ρs Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₁ ⊢
          exact .mutLoanRight rfl rfl (ihsub T_d αs ρs _ (hΓ.kill _) h₀ h₁) (ihf T_d αs ρs Γ hΓ h₀)
      case mutLoanSame =>
          intros; rename_i hv₀ hv₁ _ ih T_d αs ρs Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₁ ⊢
          exact .mutLoanSame rfl rfl (ih T_d αs ρs Γ hΓ h₀ h₁)
      case shrLoanRight =>
          intros; rename_i hv₀ hv₁ _ ih T_d αs ρs Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₁ ⊢
          have hin := ih T_d αs ρs Γ hΓ h₀ h₁
          rw [Finset.image_insert] at hin
          exact .shrLoanRight rfl rfl hin
      case adt =>
          intros; rename_i hv₀ hv₁ hd hlenα hcomp hlenτ _ ih T_d αs ρs Γ hΓ h₀ h₁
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
            exact ih j hj T_d αs ρs Γ hΓ (h₀.get j hj) (h₁.get j (hlenτ ▸ hj))
      case cons =>
          intros; rename_i hv₀ hv₁ hlenτ hcompat hlenυ _ ih T_d αs ρs Γ hΓ h₀ h₁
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
            exact ih k hk T_d αs ρs Γ hΓ (hυ₀.get k hk) (hυ₁.get k (hlenυ ▸ hk))
      case consAdt =>
          intros; rename_i τf hv₀ hv₁ hd hlenα hlenτ hcompat hn hτf hlenυ _ ih T_d αs ρs Γ hΓ h₀ h₁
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
            exact ih k hk T_d αs ρs Γ hΓ (hυ₀.get k hk) (harity.get k (hlenυ ▸ hk))
      case adtStruct =>
          intros; rename_i τf hv₀ hv₁ hd hlenα hone hlenτ hcompat hτf hlenυ _ ih T_d αs ρs Γ hΓ h₀ h₁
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
            exact ih k hk T_d αs ρs Γ hΓ (harity.get k hk) (hυ₁.get k (hlenυ ▸ hk))
      case covariant =>
          intros; rename_i _ ih T_d αs ρs Γ hΓ h₀ h₁
          /- `SubtypeV`'s premises sit at `∅`, which the renaming fixes. -/
          have hs := ih T_d αs ρs Γ hΓ h₀ h₁
          rw [Finset.image_empty] at hs
          exact .covariant hs
      case contravariant =>
          intros; rename_i _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hs := ih T_d αs ρs Γ hΓ h₁ h₀
          rw [Finset.image_empty] at hs
          exact .contravariant hs
      case invariant =>
          intros; rename_i _ _ ih₀ ih₁ T_d αs ρs Γ hΓ h₀ h₁
          have hs₀ := ih₀ T_d αs ρs Γ hΓ h₀ h₁
          have hs₁ := ih₁ T_d αs ρs Γ hΓ h₁ h₀
          rw [Finset.image_empty] at hs₀ hs₁
          exact .invariant hs₀ hs₁
      case fVar =>
          intros; rename_i _ ins _ nm hv htv T_d αs ρs Γ hΓ h₀
          subst hv
          simp only [Value.substDecl]
          /- The simulation supplies the type argument at `∅`; forgettability is
             monotone in the index, so it reads at the image index too. -/
          exact (hΓ.var nm htv).change_indices.of_empty_alpha
      case fBox =>
          intros; rename_i hv _ ih T_d αs ρs Γ hΓ h₀
          subst hv
          simp only [Value.substDecl, Value.ArityOk] at h₀ ⊢
          exact .box rfl (ih T_d αs ρs Γ hΓ h₀)
      case fTuple =>
          intros; rename_i hv _ ih T_d αs ρs Γ hΓ h₀
          subst hv
          simp only [Value.substDecl, Value.ArityOk] at h₀ ⊢
          refine .tuple rfl (fun i hi => ?_)
          simp only [List.length_map] at hi
          simp only [List.getElem_map]
          exact ih i hi T_d αs ρs Γ hΓ (h₀.get i hi)
      case fLit =>
          intros; rename_i hv T_d αs ρs Γ hΓ h₀
          subst hv
          simp only [Value.substDecl]
          exact .lit rfl
      case fMutBorrow =>
          intros; rename_i hv _ _ ihsub ihf T_d αs ρs Γ hΓ h₀
          subst hv
          simp only [Value.substDecl, Value.ArityOk] at h₀ ⊢
          /- Both premises sit at `∅`, which the renaming fixes. -/
          have hsub := ihsub T_d αs ρs _ (hΓ.kill _) h₀.2 h₀.1
          have hfc := ihf T_d αs ρs Γ hΓ h₀.2
          rw [Finset.image_empty] at hsub hfc
          exact .mutBorrow rfl hsub hfc
      case fShrBorrow =>
          intros; rename_i hv T_d αs ρs Γ hΓ h₀
          subst hv
          simp only [Value.substDecl]
          exact .shrBorrow rfl
      case fMutLoan =>
          intros; rename_i hv _ hcond ih T_d αs ρs Γ hΓ h₀
          subst hv
          simp only [Value.substDecl, Value.ArityOk] at h₀ ⊢
          exact .mutLoan rfl (ih T_d αs ρs Γ hΓ h₀) (hcond.imp id (fun hd => hΓ.lft.2.1 hd))
      case fShrLoan =>
          intros; rename_i hv _ hcond ih T_d αs ρs Γ hΓ h₀
          subst hv
          simp only [Value.substDecl, Value.ArityOk] at h₀ ⊢
          /- The subsuming loan of the third disjunct is renamed along with the
             index, so `Finset.mem_image_of_mem` names its instantiation. -/
          exact .shrLoan rfl (ih T_d αs ρs Γ hΓ h₀) (hcond.imp id (fun hc => hc.imp
            (fun hd => hΓ.lft.2.1 hd)
            (fun ⟨γ, hγ, hle⟩ => ⟨_, Finset.mem_image_of_mem _ hγ, hΓ.lft.1 hle⟩)))
      case fAdt =>
          intros; rename_i hv hd hlenα hlenτ hlftE _ ih T_d αs ρs Γ hΓ h₀
          subst hv
          simp only [Value.substDecl, Value.ArityOk] at h₀ ⊢
          obtain ⟨_, _, _, h₀⟩ := h₀
          refine .adt rfl hd (by simpa only [List.length_map] using hlenα)
            (by simpa only [List.length_map] using hlenτ) ?_
            (fun j hj hcj => ?_)
          · obtain ⟨T_dβ, hdβ, βs', hlenβ, hcompβ, hconsβ⟩ := hlftE
            refine ⟨T_dβ, hdβ,
              βs'.map (T_d.substLftVar αs),
              by simpa only [List.length_map], fun i hi => ?_, fun c hc => ?_⟩
            · simp only [List.length_map] at hi
              simpa only [List.getElem_map] using
                LftComp.substDecl hΓ.lft (hcompβ i hi)
            · have hle := hΓ.lft.1 (hconsβ c hc)
              simpa only [TypeDecl.lftArg_map
                (f := T_d.substLftVar αs) rfl] using hle
          · simp only [List.length_map] at hj
            simp only [List.getElem_map]
            /- `Forgettable-Adt`'s clause premises sit at `∅`. -/
            have hfj := ih j hj hcj T_d αs ρs Γ hΓ (h₀.get j hj)
            rw [Finset.image_empty] at hfj
            exact hfj
      case fCons =>
          intros; rename_i hv hd hlenτ hn hlenυ _ ih T_d αs ρs Γ hΓ h₀
          subst hv
          simp only [Value.substDecl, Value.ArityOk] at h₀ ⊢
          obtain ⟨_, _, _, _, h₀⟩ := h₀
          refine .cons rfl hd (by simpa only [List.length_map] using hlenτ) hn
            (by simpa only [List.length_map] using hlenυ) (fun k hk => ?_)
          simp only [List.length_map] at hk
          simp only [List.getElem_map]
          exact ih k hk T_d αs ρs Γ hΓ (h₀.get k hk)
      case fStruct =>
          intros; rename_i τf hv hd hlenα hlenτ hone hτf _ ih T_d αs ρs Γ hΓ h₀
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
          exact ih k hk T_d αs ρs Γ hΓ ((TypeDecl.fieldTypes_arityOk hD hd hτ₀).get k hk)
      case fBot =>
          intros; rename_i hv T_d αs ρs Γ hΓ h₀
          subst hv
          simp only [Value.substDecl]
          exact .bot rfl
      case fnPtr =>
          intro Γ_d Α_d w₀ w₁ n C C' τs τs' τ τ' hv₀ hv₁ hlen L hC hargs hret
            ihargs ihret T_d αs ρs Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          have hA₀ : Values.ArityOk D τs ∧ τ.ArityOk D := by simpa only [Value.ArityOk] using h₀
          have hA₁ : Values.ArityOk D τs' ∧ τ'.ArityOk D := by
            simpa only [Value.ArityOk] using h₁
          simp only [Value.substDecl]
          refine .fnPtr rfl rfl (by simpa only [List.length_map] using hlen)
            (L ∪ Γ_d.live ∪ T_d.boundLifetimes ∪
              (αs.flatMap (fun α => (LftVar.toFree? α).toList)).toFinset ∪
              ρs.foldl (fun acc ρ => acc ∪ ρ.allLifetimes) ∅ ∪
              (Value.fnPtr n C τs τ).allLifetimes ∪ (Value.fnPtr n C' τs' τ').allLifetimes)
            ?_ ?_ ?_
          · intro βs hn hnd hβ
            obtain ⟨hβL, hβd, hT, himg, hρ, hC₀, hC₁, -, -, -, -⟩ := fnPtr_fresh hβ
            have hΓ' := hΓ.extend (LftVarConstraint.openLft 0 (βs.map some) C') himg hβd hρ
            simp only [LftVarConstraint.openBody]
            rw [TypeDecl.substConstraints_openLft_extend hT 0 αs hC₀,
              TypeDecl.substConstraints_openLft_extend hT 0 αs hC₁]
            intro c hc
            obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
            exact hΓ'.lft.1 (hC βs hn hnd hβL c₀ hc₀)
          · intro βs hn hnd hβ k hk
            obtain ⟨hβL, hβd, hT, himg, hρ, -, hC₁, hτs, hτs', -, -⟩ := fnPtr_fresh hβ
            have hΓ' := hΓ.extend (LftVarConstraint.openLft 0 (βs.map some) C') himg hβd hρ
            have hk' : k < τs.length := by simpa only [List.length_map] using hk
            have hk'' : k < τs'.length := hlen ▸ hk'
            simp only [LftVarConstraint.openBody, Value.openBody, List.getElem_map]
            rw [TypeDecl.substConstraints_openLft_extend hT 0 αs hC₁,
              Value.substDecl_openLft_extend hT (τs'[k]'hk'') 0 αs ρs
                (hτs' _ (List.getElem_mem hk'')),
              Value.substDecl_openLft_extend hT (τs[k]'hk') 0 αs ρs
                (hτs _ (List.getElem_mem hk'))]
            have hs := ihargs βs hn hnd hβL k hk' _ _ _ _ hΓ'
              ((Value.ArityOk.openLft_iff _ _ 0).mpr (hA₁.1.get k hk''))
              ((Value.ArityOk.openLft_iff _ _ 0).mpr (hA₀.1.get k hk'))
            rwa [Finset.image_empty] at hs
          · intro βs hn hnd hβ
            obtain ⟨hβL, hβd, hT, himg, hρ, -, hC₁, -, -, hτ, hτ'⟩ := fnPtr_fresh hβ
            have hΓ' := hΓ.extend (LftVarConstraint.openLft 0 (βs.map some) C') himg hβd hρ
            simp only [LftVarConstraint.openBody, Value.openBody]
            rw [TypeDecl.substConstraints_openLft_extend hT 0 αs hC₁,
              Value.substDecl_openLft_extend hT τ 0 αs ρs hτ,
              Value.substDecl_openLft_extend hT τ' 0 αs ρs hτ']
            have hs := ihret βs hn hnd hβL _ _ _ _ hΓ'
              ((Value.ArityOk.openLft_iff _ _ 0).mpr hA₀.2)
              ((Value.ArityOk.openLft_iff _ _ 0).mpr hA₁.2)
            rwa [Finset.image_empty] at hs
      case fFnPtr =>
          intros; rename_i hv T_d αs ρs Γ hΓ h₀
          subst hv
          simp only [Value.substDecl]
          exact .fnPtr rfl
      case sLiteralValue =>
          intros; rename_i he₀ he₁ T_d αs ρs Γ hΓ h₀ h₁
          subst he₀; subst he₁
          simp only [Value.substDecl, Literal.Val.toType]
          exact .literalValue rfl rfl
      case sSymbolicElim =>
          intros; subst_vars
          simp only [Value.substDecl]
          exact .symbolicElim rfl rfl
      case sSymbolicSubtype =>
          intros; rename_i he₀ he₁ hs ih T_d αs ρs Γ hΓ h₀ h₁
          subst he₀; subst he₁
          simp only [Value.substDecl]
          exact .symbolicSubtype rfl rfl
            (by simpa only [Value.substDecl] using ih T_d αs ρs Γ hΓ trivial trivial)
      case sIfThenElse =>
          intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ T_d αs ρs Γ hΓ h₀ h₁
          subst he₀; subst he₁
          simp only [Value.substDecl]
          exact .ifThenElse rfl rfl
            (ih₀ T_d αs ρs Γ hΓ h₀.1 h₁.1) (ih₁ T_d αs ρs Γ hΓ h₀.2 h₁.2)
      case sResLoan =>
          intros; rename_i he₀ he₁ hα hβ hp _ _ ihc ihf T_d αs ρs Γ hΓ h₀ h₁
          subst he₀; subst he₁
          simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
          exact .resLoan rfl rfl (hΓ.lft.1 hα) (hΓ.lft.1 hβ) (Compat.substDecl hD hp h₀.1)
            (ihc T_d αs ρs Γ hΓ h₀.2.1 h₁.2.1) (ihf T_d αs ρs Γ hΓ h₀.2.2 h₁.2.2)
      case sResBorrow =>
          intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf T_d αs ρs Γ hΓ h₀ h₁
          subst he₀; subst he₁
          simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
          exact .resBorrow rfl rfl (hΓ.lft.1 hα) (hΓ.lft.1 hβ)
            (ihp T_d αs ρs Γ hΓ h₀.1 h₁.1) (ihf T_d αs ρs Γ hΓ h₁.2 h₀.2)
      case sResLoanActivate =>
          intros; rename_i he₀ he₁ hd hpc hcf T_d αs ρs Γ hΓ h₀ h₁
          subst he₀; subst he₁
          simp only [Value.substDecl]
          exact .resLoanActivate rfl rfl (hΓ.lft.2.1 hd)
            (Compat.substDecl hD hpc h₀.1) (Compat.substDecl hD hcf h₀.2.1)
      case sResBorrowActivate =>
          intros; rename_i he₀ he₁ hd T_d αs ρs Γ hΓ h₀ h₁
          subst he₀; subst he₁
          simp only [Value.substDecl]
          exact .resBorrowActivate rfl rfl (hΓ.lft.2.1 hd)
      case sResLoanDeadRight =>
          intros; rename_i he₀ he₁ hd hpc hcf T_d αs ρs Γ hΓ h₀ h₁
          subst he₀; subst he₁
          simp only [Value.substDecl]
          exact .resLoanDeadRight rfl rfl (hΓ.lft.2.1 hd)
            (Compat.substDecl hD hpc h₁.1) (Compat.substDecl hD hcf h₁.2.1)
      case sResBorrowRight =>
          intros; rename_i he₀ he₁ _ _ _ _ _ _ _
          subst he₀; subst he₁
          simp only [Value.substDecl]
          exact .resBorrowRight rfl rfl
      case sRefl =>
          intros; rename_i heq _ _ _ _ _ _ _
          exact .refl (by rw [heq])
      case sTransRule =>
          intro Γ_d w₀ wₘ w₁ hs₀ hs₁ ih₀ ih₁ T_d αs ρs Γ hΓ h₀ h₂
          have hwrap : Subtype D Δ_d Γ_d ∅ (.shrBorrow none w₀) (.shrBorrow none wₘ) :=
            .shrBorrow rfl rfl (.refl rfl) hs₀
          have hm : wₘ.ArityOk D := (hwrap.arityOk_iff hD).mp h₀
          exact .transRule (ih₀ T_d αs ρs Γ hΓ h₀ hm) (ih₁ T_d αs ρs Γ hΓ hm h₂)
      case sMutBorrow =>
          intros; rename_i hv₀ hv₁ hge _ _ ihp ih T_d αs ρs Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
          exact .mutBorrow rfl rfl (hΓ.lft.1 hge) (ihp T_d αs ρs Γ hΓ h₁.1 h₀.1)
            (ih T_d αs ρs Γ hΓ h₀.2 h₁.2)
      case sShrBorrow =>
          intros; rename_i hv₀ hv₁ hge _ ih T_d αs ρs Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
          exact .shrBorrow rfl rfl (hΓ.lft.1 hge) (ih T_d αs ρs Γ hΓ h₀ h₁)
      case sMutLoan =>
          intros; rename_i hv₀ hv₁ hle _ ih T_d αs ρs Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
          exact .mutLoan rfl rfl (hΓ.lft.1 hle) (ih T_d αs ρs Γ hΓ h₀ h₁)
      case sShrLoan =>
          intros; rename_i hv₀ hv₁ _ ih T_d αs ρs Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
          exact .shrLoan rfl rfl (ih T_d αs ρs Γ hΓ h₀ h₁)
      case sBox =>
          intros; rename_i hv₀ hv₁ _ ih T_d αs ρs Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
          exact .box rfl rfl (ih T_d αs ρs Γ hΓ h₀ h₁)
      case sTuple =>
          intros; rename_i hv₀ hv₁ hlen _ ih T_d αs ρs Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
          refine .tuple rfl rfl (by simpa using hlen) (fun i hi => ?_)
          simp only [List.length_map] at hi
          simp only [List.getElem_map]
          exact ih i hi T_d αs ρs Γ hΓ (h₀.get i hi) (h₁.get i (hlen ▸ hi))
      case sBot =>
          intros; rename_i hv₀ hv₁ hcp T_d αs ρs Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl]
          exact .bot rfl rfl (Compat.substDecl hD hcp h₀)
      case sMutLoanDeadLeft =>
          intros; rename_i hv₀ hv₁ hdead _ ih T_d αs ρs Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₀ ⊢
          exact .mutLoanDeadLeft rfl rfl (hΓ.lft.2.1 hdead) (ih T_d αs ρs Γ hΓ h₀ h₁)
      case sShrLoanLeft =>
          intros; rename_i hv₀ hv₁ _ ih T_d αs ρs Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₀ ⊢
          exact .shrLoanLeft rfl rfl (ih T_d αs ρs Γ hΓ h₀ h₁)
      case sMutLoanRight =>
          intros; rename_i hv₀ hv₁ _ ih T_d αs ρs Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₁ ⊢
          exact .mutLoanRight rfl rfl (ih T_d αs ρs _ (hΓ.kill _) h₀ h₁)
      case sShrLoanRight =>
          intros; rename_i hv₀ hv₁ _ ih T_d αs ρs Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          simp only [Value.substDecl, Value.ArityOk] at h₁ ⊢
          exact .shrLoanRight rfl rfl (ih T_d αs ρs Γ hΓ h₀ h₁)
      case sAdt =>
          intros; rename_i hv₀ hv₁ hd hlenα hcomp hlenτ _ ih T_d αs ρs Γ hΓ h₀ h₁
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
            exact ih j hj T_d αs ρs Γ hΓ (h₀.get j hj) (h₁.get j (hlenτ ▸ hj))
      case sCons =>
          intros; rename_i hv₀ hv₁ hlenτ hcompat hlenυ _ ih T_d αs ρs Γ hΓ h₀ h₁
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
            exact ih k hk T_d αs ρs Γ hΓ (hυ₀.get k hk) (hυ₁.get k (hlenυ ▸ hk))
      case sConsAdt =>
          intros; rename_i τf hv₀ hv₁ hd hlenα hlenτ hcompat hn hτf hlenυ _ ih T_d αs ρs Γ hΓ h₀ h₁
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
            exact ih k hk T_d αs ρs Γ hΓ (hυ₀.get k hk) (harity.get k (hlenυ ▸ hk))
      case sAdtStruct =>
          intros; rename_i τf hv₀ hv₁ hd hlenα hone hlenτ hcompat hτf hlenυ _ ih T_d αs ρs Γ hΓ h₀ h₁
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
            exact ih k hk T_d αs ρs Γ hΓ (harity.get k hk) (hυ₁.get k (hlenυ ▸ hk))
      case sCovariant =>
          intros; rename_i _ ih T_d αs ρs Γ hΓ h₀ h₁
          exact .covariant (ih T_d αs ρs Γ hΓ h₀ h₁)
      case sContravariant =>
          intros; rename_i _ ih T_d αs ρs Γ hΓ h₀ h₁
          exact .contravariant (ih T_d αs ρs Γ hΓ h₁ h₀)
      case sInvariant =>
          intros; rename_i _ _ ih₀ ih₁ T_d αs ρs Γ hΓ h₀ h₁
          exact .invariant (ih₀ T_d αs ρs Γ hΓ h₀ h₁) (ih₁ T_d αs ρs Γ hΓ h₁ h₀)
      case sFnPtr =>
          intro Γ_d w₀ w₁ n C C' τs τs' τ τ' hv₀ hv₁ hlen L hC hargs hret
            ihargs ihret T_d αs ρs Γ hΓ h₀ h₁
          subst hv₀; subst hv₁
          have hA₀ : Values.ArityOk D τs ∧ τ.ArityOk D := by simpa only [Value.ArityOk] using h₀
          have hA₁ : Values.ArityOk D τs' ∧ τ'.ArityOk D := by
            simpa only [Value.ArityOk] using h₁
          simp only [Value.substDecl]
          refine .fnPtr rfl rfl (by simpa only [List.length_map] using hlen)
            (L ∪ Γ_d.live ∪ T_d.boundLifetimes ∪
              (αs.flatMap (fun α => (LftVar.toFree? α).toList)).toFinset ∪
              ρs.foldl (fun acc ρ => acc ∪ ρ.allLifetimes) ∅ ∪
              (Value.fnPtr n C τs τ).allLifetimes ∪ (Value.fnPtr n C' τs' τ').allLifetimes)
            ?_ ?_ ?_
          · intro βs hn hnd hβ
            obtain ⟨hβL, hβd, hT, himg, hρ, hC₀, hC₁, -, -, -, -⟩ := fnPtr_fresh hβ
            have hΓ' := hΓ.extend (LftVarConstraint.openLft 0 (βs.map some) C') himg hβd hρ
            simp only [LftVarConstraint.openBody]
            rw [TypeDecl.substConstraints_openLft_extend hT 0 αs hC₀,
              TypeDecl.substConstraints_openLft_extend hT 0 αs hC₁]
            intro c hc
            obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
            exact hΓ'.lft.1 (hC βs hn hnd hβL c₀ hc₀)
          · intro βs hn hnd hβ k hk
            obtain ⟨hβL, hβd, hT, himg, hρ, -, hC₁, hτs, hτs', -, -⟩ := fnPtr_fresh hβ
            have hΓ' := hΓ.extend (LftVarConstraint.openLft 0 (βs.map some) C') himg hβd hρ
            have hk' : k < τs.length := by simpa only [List.length_map] using hk
            have hk'' : k < τs'.length := hlen ▸ hk'
            simp only [LftVarConstraint.openBody, Value.openBody, List.getElem_map]
            rw [TypeDecl.substConstraints_openLft_extend hT 0 αs hC₁,
              Value.substDecl_openLft_extend hT (τs'[k]'hk'') 0 αs ρs
                (hτs' _ (List.getElem_mem hk'')),
              Value.substDecl_openLft_extend hT (τs[k]'hk') 0 αs ρs
                (hτs _ (List.getElem_mem hk'))]
            have hs := ihargs βs hn hnd hβL k hk' _ _ _ _ hΓ'
              ((Value.ArityOk.openLft_iff _ _ 0).mpr (hA₁.1.get k hk''))
              ((Value.ArityOk.openLft_iff _ _ 0).mpr (hA₀.1.get k hk'))
            exact hs
          · intro βs hn hnd hβ
            obtain ⟨hβL, hβd, hT, himg, hρ, -, hC₁, -, -, hτ, hτ'⟩ := fnPtr_fresh hβ
            have hΓ' := hΓ.extend (LftVarConstraint.openLft 0 (βs.map some) C') himg hβd hρ
            simp only [LftVarConstraint.openBody, Value.openBody]
            rw [TypeDecl.substConstraints_openLft_extend hT 0 αs hC₁,
              Value.substDecl_openLft_extend hT τ 0 αs ρs hτ,
              Value.substDecl_openLft_extend hT τ' 0 αs ρs hτ']
            have hs := ihret βs hn hnd hβL _ _ _ _ hΓ'
              ((Value.ArityOk.openLft_iff _ _ 0).mpr hA₀.2)
              ((Value.ArityOk.openLft_iff _ _ 0).mpr hA₁.2)
            exact hs))
end

/-- **Shared subtyping is preserved by instantiating a declaration's binders.**

    The proof shares its case analysis (`substDeclCases`) with the regular
    theorem below, so it takes the same simulation `SubstOk`, and the
    conclusion lives at the target context `Δ`. -/
theorem SharedSubtype.substDecl {D : DeclCtx} {Δ Δ_d : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option LftVar)} {ρs : List Value}
    (hD : D.WellFormed)
    {Γ_d : LftCtx} {v₀ v₁ : Value}
    (h : SharedSubtype D Δ_d Γ_d v₀ v₁) :
    ∀ Γ : LftCtx, SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
      v₀.ArityOk D → v₁.ArityOk D →
      SharedSubtype D Δ Γ (v₀.substDecl T_d αs ρs) (v₁.substDecl T_d αs ρs) := by
  revert T_d αs ρs
  refine @SharedSubtype.rec D Δ_d
    (fun Γ_d w₀ w₁ _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option LftVar)) (ρs : List Value) (Γ : LftCtx),
        SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.ArityOk D → w₁.ArityOk D →
        SharedSubtype D Δ Γ (w₀.substDecl T_d αs ρs) (w₁.substDecl T_d αs ρs))
    (fun Γ_d var w₀ w₁ _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option LftVar)) (ρs : List Value) (Γ : LftCtx),
        SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.ArityOk D → w₁.ArityOk D →
        SharedSubtypeV D Δ Γ var (w₀.substDecl T_d αs ρs) (w₁.substDecl T_d αs ρs))
    (fun Γ_d Α_d w₀ w₁ _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option LftVar)) (ρs : List Value) (Γ : LftCtx),
        SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.ArityOk D → w₁.ArityOk D →
        Subtype D Δ Γ (Α_d.image (T_d.substLftVar αs))
          (w₀.substDecl T_d αs ρs) (w₁.substDecl T_d αs ρs))
    (fun Γ_d p w₀ w₁ _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option LftVar)) (ρs : List Value) (Γ : LftCtx),
        SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.ArityOk D → w₁.ArityOk D →
        SubtypeV D Δ Γ p (w₀.substDecl T_d αs ρs) (w₁.substDecl T_d αs ρs))
    (fun Γ_d Α_d ins w _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option LftVar)) (ρs : List Value) (Γ : LftCtx),
        SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ → w.ArityOk D →
        Forgettable D Δ Γ (Α_d.image (T_d.substLftVar αs)) ins
          (w.substDecl T_d αs ρs))
    ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
    ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
    ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
    ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
    ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
    ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
    ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
    ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse (t := h)
  substDeclCases

/-- Public access to the declaration-substitution induction. -/
theorem SharedSubtype.substituteDecl {D : DeclCtx} {Δ_d Δ : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option LftVar)} {ρs : List Value} {Γ_d Γ : LftCtx}
    {v₀ v₁ : Value} (hD : D.WellFormed) (h : SharedSubtype D Δ_d Γ_d v₀ v₁)
    (hΓ : SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ) (h₀ : v₀.ArityOk D) (h₁ : v₁.ArityOk D) :
    SharedSubtype D Δ Γ (v₀.substDecl T_d αs ρs) (v₁.substDecl T_d αs ρs) :=
  SharedSubtype.substDecl hD h Γ hΓ h₀ h₁

/-- **Subtyping is preserved by instantiating a declaration's binders.**

    This is `motive_1` of the shared case analysis; `Forgettable.substDecl`
    below is `motive_3` of the very same one. -/
theorem Subtype.substDecl {D : DeclCtx} {Δ Δ_d : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option LftVar)} {ρs : List Value}
    (hD : D.WellFormed)
    {Γ_d : LftCtx} {Α_d : LftSet} {w₀ w₁ : Value}
    (h : Subtype D Δ_d Γ_d Α_d w₀ w₁) :
    ∀ Γ : LftCtx, SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
      w₀.ArityOk D → w₁.ArityOk D →
      Subtype D Δ Γ (Α_d.image (T_d.substLftVar αs))
        (w₀.substDecl T_d αs ρs) (w₁.substDecl T_d αs ρs) := by
  revert T_d αs ρs
  refine @Subtype.rec D Δ_d
    (fun Γ_d w₀ w₁ _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option LftVar)) (ρs : List Value) (Γ : LftCtx),
        SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.ArityOk D → w₁.ArityOk D →
        SharedSubtype D Δ Γ (w₀.substDecl T_d αs ρs) (w₁.substDecl T_d αs ρs))
    (fun Γ_d var w₀ w₁ _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option LftVar)) (ρs : List Value) (Γ : LftCtx),
        SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.ArityOk D → w₁.ArityOk D →
        SharedSubtypeV D Δ Γ var (w₀.substDecl T_d αs ρs) (w₁.substDecl T_d αs ρs))
    (fun Γ_d Α_d w₀ w₁ _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option LftVar)) (ρs : List Value) (Γ : LftCtx),
        SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.ArityOk D → w₁.ArityOk D →
        Subtype D Δ Γ (Α_d.image (T_d.substLftVar αs))
          (w₀.substDecl T_d αs ρs) (w₁.substDecl T_d αs ρs))
    (fun Γ_d p w₀ w₁ _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option LftVar)) (ρs : List Value) (Γ : LftCtx),
        SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.ArityOk D → w₁.ArityOk D →
        SubtypeV D Δ Γ p (w₀.substDecl T_d αs ρs) (w₁.substDecl T_d αs ρs))
    (fun Γ_d Α_d ins w _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option LftVar)) (ρs : List Value) (Γ : LftCtx),
        SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ → w.ArityOk D →
        Forgettable D Δ Γ (Α_d.image (T_d.substLftVar αs)) ins
          (w.substDecl T_d αs ρs))
    ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
    ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
    ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
    ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
    ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
    ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
    ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
    ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse (t := h)
  substDeclCases

/-- `Subtype.substDecl` read at the empty index: `∅` is a fixed point of the
    declaration's lifetime renaming, so a derivation with no enclosing
    target-side shared loan instantiates to one with none either.

    This is the shape every caller pinned at `∅` — `SubtypeV`, `Forgettable`,
    `EquivType` — wants, and it saves them from rewriting with
    `Finset.image_empty` at each use. -/
theorem Subtype.substDecl_empty {D : DeclCtx} {Δ Δ_d : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option LftVar)} {ρs : List Value}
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
    {αs : List (Option LftVar)} {ρs : List Value}
    (hD : D.WellFormed)
    {Γ_d : LftCtx} {Α_d : LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ_d Γ_d Α_d inside v) :
    ∀ Γ : LftCtx, SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ → v.ArityOk D →
      Forgettable D Δ Γ (Α_d.image (T_d.substLftVar αs)) inside
        (v.substDecl T_d αs ρs) := by
  revert T_d αs ρs
  refine @Forgettable.rec D Δ_d
    (fun Γ_d w₀ w₁ _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option LftVar)) (ρs : List Value) (Γ : LftCtx),
        SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.ArityOk D → w₁.ArityOk D →
        SharedSubtype D Δ Γ (w₀.substDecl T_d αs ρs) (w₁.substDecl T_d αs ρs))
    (fun Γ_d var w₀ w₁ _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option LftVar)) (ρs : List Value) (Γ : LftCtx),
        SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.ArityOk D → w₁.ArityOk D →
        SharedSubtypeV D Δ Γ var (w₀.substDecl T_d αs ρs) (w₁.substDecl T_d αs ρs))
    (fun Γ_d Α_d w₀ w₁ _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option LftVar)) (ρs : List Value) (Γ : LftCtx),
        SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.ArityOk D → w₁.ArityOk D →
        Subtype D Δ Γ (Α_d.image (T_d.substLftVar αs))
          (w₀.substDecl T_d αs ρs) (w₁.substDecl T_d αs ρs))
    (fun Γ_d p w₀ w₁ _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option LftVar)) (ρs : List Value) (Γ : LftCtx),
        SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.ArityOk D → w₁.ArityOk D →
        SubtypeV D Δ Γ p (w₀.substDecl T_d αs ρs) (w₁.substDecl T_d αs ρs))
    (fun Γ_d Α_d ins w _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option LftVar)) (ρs : List Value) (Γ : LftCtx),
        SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ → w.ArityOk D →
        Forgettable D Δ Γ (Α_d.image (T_d.substLftVar αs)) ins
          (w.substDecl T_d αs ρs))
    ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
    ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
    ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
    ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
    ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
    ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
    ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
    ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
    ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse (t := h)
  substDeclCases

/-- `Forgettable.substDecl` read at the empty index: `∅` is a fixed point of the
    declaration's lifetime renaming, so a derivation with no enclosing
    target-side shared loan instantiates to one with none either.

    This is the shape every caller pinned at `∅` wants — the premises of
    `Forgettable-MutableBorrow` and `Forgettable-Adt`, and
    `TypeDecl.WfForgettable` — and it saves them from rewriting with
    `Finset.image_empty` at each use. -/
theorem Forgettable.substDecl_empty {D : DeclCtx} {Δ Δ_d : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option LftVar)} {ρs : List Value}
    (hD : D.WellFormed)
    {Γ_d : LftCtx} {inside : Bool} {v : Value}
    (h : Forgettable D Δ_d Γ_d ∅ inside v) :
    ∀ Γ : LftCtx, SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ → v.ArityOk D →
      Forgettable D Δ Γ ∅ inside (v.substDecl T_d αs ρs) := by
  intro Γ hΓ h₀
  have hf := Forgettable.substDecl (Δ := Δ) (ρs := ρs) hD h Γ hΓ h₀
  rwa [Finset.image_empty] at hf

/-! ### Opening a binder in a forgettability derivation -/

/-- A type declaration binding exactly the lifetimes of `F` (and no type
    variable), used to express a lifetime map as a declaration
    instantiation. -/
noncomputable def lftDecl (F : Finset Lifetime) : TypeDecl :=
  { lifetimes := F.toList.map (fun α => ⟨α, .invariant⟩)
    typeVars := []
    constructors := []
    move := none
    hasCallable := false
    forget := []
    lifetimeConstraints := ∅ }

theorem lftDecl_lftArg {F : Finset Lifetime} {σ : Lifetime → Lifetime}
    {α : Lifetime} (ha : α ∈ F) :
    (lftDecl F).lftArg (F.toList.map (fun β => some (LftVar.free (σ β)))) α =
      some (.free (σ α)) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr ha)
  have hn : ((lftDecl F).lifetimes.map LftBinder.name).Nodup := by
    simpa [lftDecl, Function.comp_def] using Finset.nodup_toList F
  have hi' : i < (lftDecl F).lifetimes.length := by simpa [lftDecl] using hi
  have hl := TypeDecl.lftArg_getElem
    (αs := F.toList.map (fun β => some (LftVar.free (σ β)))) hn hi'
  simpa [lftDecl, List.getElem?_eq_getElem hi] using hl

theorem lftDecl_lftArg_none {F : Finset Lifetime}
    {αs : List (Option LftVar)} {α : Lifetime} (ha : α ∉ F) :
    (lftDecl F).lftArg αs α = none := by
  cases hfind : (lftDecl F).lifetimes.findIdx? (fun b => b.name = α) with
  | none => simp [TypeDecl.lftArg, hfind]
  | some i =>
      obtain ⟨hi, hn, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hfind
      have he : ((lftDecl F).lifetimes[i]).name = α := by simpa using hn
      obtain ⟨β, hb, hβ⟩ := List.mem_map.mp
        (show (lftDecl F).lifetimes[i] ∈
          F.toList.map (fun β => (⟨β, .invariant⟩ : LftBinder)) from List.getElem_mem hi)
      have hβα : β = α := (congrArg LftBinder.name hβ).trans he
      exact (ha (hβα ▸ Finset.mem_toList.mp hb)).elim

theorem lftDecl_tyArg {F : Finset Lifetime} {τs : List Value} {a : String} :
    (lftDecl F).tyArg τs a = none := by
  simp [TypeDecl.tyArg, lftDecl]

/-- **Opening a binder at fresh lifetimes preserves forgettability.** The
    derivation is instantiated through a declaration binding the live lifetimes
    of `Γ` and the lifetimes of `ρ`, each by itself: the stored constraints of
    `Γ` survive the extension, and a dead lifetime of `ρ` is not one of the
    fresh `β⃗`, so it stays dead. -/
theorem Value.forgetExtStable {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {ρ : Value}
    (ha : ρ.ArityOk D) : ForgetExtStable D Δ ρ := by
  intro Γ βs C hβρ hf
  let F := Γ.live ∪ ρ.allLifetimes
  let αs : List (Option LftVar) := F.toList.map (fun β => some (LftVar.free β))
  have hid : ∀ {x}, x ∈ F → (lftDecl F).lftArg αs x = some (.free x) :=
    fun hx => lftDecl_lftArg (σ := fun x => x) hx
  have hE := LftCtx.extend_eq_killSet Γ βs C
  have hdead : ∀ {α}, LftDead Γ α → LftDead (Γ.extend βs C) ((lftDecl F).substLftVar αs α) := by
    intro α hα
    cases hα with
    | empty => exact .empty
    | @mem a hn =>
        simp only [TypeDecl.substLftVar]
        by_cases haF : a ∈ F
        · rw [hid haF, hE]
          have haρ : a ∈ ρ.allLifetimes :=
            (Finset.mem_union.mp haF).resolve_left hn
          refine LftDead.killSet_mono _ (.mem fun hm => ?_)
          rcases LftCtx.mem_extendPre_live.mp hm with hm | hm
          · exact hn hm
          · exact hβρ a hm haρ
        · rw [lftDecl_lftArg_none haF]
          exact .empty
  have hlft : LftSubstOk (lftDecl F) αs Γ (Γ.extend βs C) := by
    refine ⟨?_, hdead, fun γ b he => ?_⟩
    · intro α β hl
      induction hl with
      | refl he => exact .refl (congrArg ((lftDecl F).substLftVar αs) he)
      | @assum a b hcon =>
          simp only [TypeDecl.substLftVar]
          rw [hid (Finset.mem_union_left _ (Γ.liveValid ⟨a, b⟩ hcon).1),
            hid (Finset.mem_union_left _ (Γ.liveValid ⟨a, b⟩ hcon).2), hE]
          exact (LftLe.assum (Finset.mem_union_left _ hcon)).killSet_mono _
      | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
      | deadLe hd => exact .deadLe (hdead hd)
    · by_cases hγ : γ ∈ F
      · rw [hid hγ] at he
        cases he
      · rw [lftDecl_lftArg_none hγ] at he
        cases he
  have hok : SubstOk D Δ Δ (lftDecl F) αs [] Γ (Γ.extend βs C) :=
    ⟨hlft, fun a hfa => by rw [lftDecl_tyArg]; exact .var rfl hfa,
      fun a _ => by rw [lftDecl_tyArg]; trivial,
      fun a hfa => by rw [lftDecl_tyArg]; exact fun _ _ _ _ _ => .var rfl hfa⟩
  have hs := Forgettable.substDecl (T_d := lftDecl F) (αs := αs) (ρs := []) hD hf _ hok ha
  have hαs : αs.map (·.map (LftVar.shift 0)) = αs := by
    simp only [αs, List.map_map, Function.comp_def, Option.map_some, LftVar.shift]
  rwa [Finset.image_empty, Value.substDecl_eq_self hαs (fun _ => lftDecl_tyArg) ρ
    (fun x hx => hid (Finset.mem_union_right _ hx))] at hs

/-! ### Dropping bound lifetimes from a witness

The witness `α'?⃗` of `AdtLftForgettable` is not required to be locally
closed. A bound lifetime is only related to itself or to dead lifetimes, so
replacing it by `∅` keeps every comparison with a locally closed argument and
every entailed constraint. -/

/-- Replace a bound lifetime by `∅`. -/
private def LftVar.dropBound : Option LftVar → Option LftVar
  | some (.bound _) => none
  | α => α

private theorem LftVar.dropBound_LC (α : Option LftVar) :
    LftVar.LC [] (LftVar.dropBound α) := by
  rcases α with _ | ⟨α⟩ | b
  · trivial
  · trivial
  · trivial

private theorem LftVar.dropBound_of_LC {α : Option LftVar} (h : LftVar.LC [] α) :
    LftVar.dropBound α = α := by
  rcases α with _ | ⟨α⟩ | ⟨d, i⟩
  · rfl
  · rfl
  · simp [LftVar.LC] at h

/-- Only a bound lifetime itself or a dead lifetime is below a bound lifetime. -/
theorem LftLe.bound_right {Γ : LftCtx} {α β : Option LftVar} (h : LftLe Γ α β) :
    ∀ {b : BoundLft}, β = some (.bound b) → α = some (.bound b) ∨ LftDead Γ α := by
  induction h with
  | refl heq => exact fun hb => .inl (heq.trans hb)
  | assum => exact fun hb => by cases hb
  | trans _ _ ih₁ ih₂ =>
      intro b hb
      rcases ih₂ hb with hmid | hdead
      · exact ih₁ hmid
      · rename_i h₁ _
        exact .inr (hdead.leDead h₁)
  | deadLe hd => exact fun _ => .inr hd

/-- A lifetime above a live lifetime is free. -/
theorem LftGe.free_of_live {Γ : LftCtx} {α : LftVar} {β : Lifetime}
    (hβ : LftLive Γ β) (h : LftGe Γ (some α) (some (.free β))) :
    ∃ a, α = .free a := by
  rcases α with a | b
  · exact ⟨a, rfl⟩
  · rcases LftLe.bound_right h rfl with heq | hdead
    · cases heq
    · cases hdead with
      | mem hn => exact absurd hβ hn

/-- A bound lifetime is only below itself. -/
theorem LftLe.bound_left {Γ : LftCtx} {α β : Option LftVar} (h : LftLe Γ α β) :
    ∀ {b : BoundLft}, α = some (.bound b) → β = some (.bound b) := by
  induction h with
  | refl heq => exact fun hb => heq ▸ hb
  | assum => exact fun hb => by cases hb
  | trans _ _ ih₁ ih₂ => exact fun hb => ih₂ (ih₁ hb)
  | deadLe hd =>
      intro b hb
      subst hb
      cases hd

private theorem LftLe.dropBound {Γ : LftCtx} {α β : Option LftVar} (h : LftLe Γ α β) :
    LftLe Γ (LftVar.dropBound α) (LftVar.dropBound β) := by
  rcases β with _ | ⟨β⟩ | b
  · rcases α with _ | ⟨α⟩ | a
    · exact h
    · exact h
    · cases h.bound_left rfl
  · rcases α with _ | ⟨α⟩ | a
    · exact h
    · exact h
    · cases h.bound_left rfl
  · rcases h.bound_right rfl with heq | hdead
    · subst heq
      exact .refl rfl
    · rcases α with _ | ⟨α⟩ | a
      · exact .deadLe hdead
      · exact .deadLe hdead
      · cases hdead

private theorem LftComp.dropBound {Γ : LftCtx} {var : Variance} {α β : Option LftVar}
    (hα : LftVar.LC [] α) (h : LftComp Γ var α β) :
    LftComp Γ var α (LftVar.dropBound β) := by
  have hd := LftVar.dropBound_of_LC hα
  cases var with
  | covariant => simpa only [LftComp, LftGe, hd] using LftLe.dropBound h
  | contravariant => simpa only [LftComp, hd] using LftLe.dropBound h
  | invariant => exact ⟨by simpa only [hd] using LftLe.dropBound h.1,
      by simpa only [hd] using LftLe.dropBound h.2⟩

/-! ### The forgettability conditions of a declaration, read at a use site -/

/-- **Every instantiated field type of a declared ADT is forgettable outside
an indirection**, as soon as the use site satisfies its mandatory constraints:
selected type arguments are forgettable outside an indirection, and the
ambient context entails the declared lifetime constraints. The lifetime and
type arguments are locally closed: the instantiation goes under the
function-pointer binders of the declared field types.

These are exactly the premises of `Forgettable-Adt`, so a folded ADT that is
forgettable hands down forgettability to each of its instantiated field
types. -/
theorem TypeDecl.fieldTypes_forgettableLC {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {T : String} {T_d : TypeDecl}
    {αs : List (Option LftVar)} {τs : List Value}
    (hd : D.HasTypeDecl T T_d)
    (hlen : τs.length = T_d.typeVars.length)
    (hargs : ∀ v ∈ τs, v.WellFormedRec D Δ)
    (hτlc : ∀ v ∈ τs, v.LC [])
    (hlft : AdtLftForgettable D Γ T αs)
    (hαlc : ∀ α ∈ αs, LftVar.LC [] α)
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
    (hD.1 T T_d hd).2.2.2.2.2.1 _ hctor f hf
  /- `AdtLftForgettable` only entails the declared constraints at a witness `αs'`
     the arguments may be weakened to, so forgettability is obtained there first
     and pulled back along the resulting subtyping. -/
  obtain ⟨T_dl, hdl, αs₀, hlenα₀, hcompα₀, hcons₀⟩ := hlft
  rw [hdl.unique hd] at hcompα₀ hcons₀
  set αs' := αs₀.map LftVar.dropBound with hαs'
  have hlenα : αs.length = αs'.length := by simpa [hαs'] using hlenα₀
  have hcompα : ∀ i (hi : i < αs.length),
      LftComp Γ (T_d.lftVariance i) αs[i] (αs'[i]'(by omega)) := fun i hi => by
    simpa only [hαs', List.getElem_map] using
      (hcompα₀ i hi).dropBound (hαlc _ (List.getElem_mem hi))
  have hcons : ∀ c ∈ T_d.lifetimeConstraints,
      LftLe Γ (T_d.lftArg αs' c.shorter) (T_d.lftArg αs' c.longer) := fun c hc => by
    simpa only [hαs', ← TypeDecl.lftArg_map (f := LftVar.dropBound) rfl] using
      (hcons₀ c hc).dropBound
  have hαlc' : ∀ α ∈ αs', LftVar.LC [] α := by
    intro α hα
    obtain ⟨β, -, rfl⟩ := List.mem_map.mp hα
    exact LftVar.dropBound_LC β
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
  refine Forgettable.substDecl_empty (Δ := Δ) hD hdecl Γ
    ⟨LftSubstOk.of_entailed hcons hαlc', ?_, fun a _ => ?_,
      fun a _ => Value.forgetExtStable hD ?_⟩ (hD.ctor_arityOk hd n hf)
  rotate_left
  · cases hρa : T_d.tyArg τs a with
    | none => trivial
    | some ρ => exact hτlc ρ (TypeDecl.tyArg_mem hρa)
  · cases hρa : T_d.tyArg τs a with
    | none => simp [Value.ArityOk]
    | some ρ => exact (hargs ρ (TypeDecl.tyArg_mem hρa)).arityOk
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
