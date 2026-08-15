import BorrowCheck.BC.DeclWellFormed
import BorrowCheck.BC.Proofs.Subtyping
import BorrowCheck.BC.Proofs.SubstDecl
import BorrowCheck.BC.Proofs.Variance
import BorrowCheck.BC.Proofs.SubtypeTransport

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
theorem TyVarMove.tyVarCtx_index {T_d : TypeDecl} {a : String}
    (h : TyVarMove T_d.tyVarCtx a) :
    ∃ i, ∃ _ : i < T_d.typeVars.length, (T_d.typeVars[i]).name = a := by
  simp only [TyVarMove, TypeDecl.tyVarCtx, Set.mem_setOf_eq] at h
  rcases h with ⟨i, hi, C, _, _, heq⟩ | ⟨i, hi, C, inside, _, _, heq⟩
  · exact ⟨i, hi, by injection heq with h1 _; exact h1.symm⟩
  · exact ⟨i, hi, by injection heq with h1 _; exact h1.symm⟩

/-- `findIdx?` on the declaration's binder names succeeds whenever some binder carries the
name we are looking for. -/
theorem TypeDecl.findIdx?_isSome_of_mem {T_d : TypeDecl} {a : String}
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
theorem TypeDecl.lftArg_eq_none_of_not_bound {T_d : TypeDecl}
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
theorem LftLe.substDecl {T_d : TypeDecl} {Γ : LftCtx}
    {αs : List (Option Lifetime)}
    (hlft : ∀ c ∈ T_d.lifetimeConstraints,
      LftLe Γ (T_d.lftArg αs c.shorter) (T_d.lftArg αs c.longer))
    {α β : Option Lifetime} (h : LftLe T_d.lftCtx α β) :
    LftLe Γ (α.bind (T_d.lftArg αs)) (β.bind (T_d.lftArg αs)) := by
  refine LftLe.rec
    (motive_1 := fun α β _ =>
      LftLe Γ (α.bind (T_d.lftArg αs)) (β.bind (T_d.lftArg αs)))
    (motive_2 := fun α _ => LftDead Γ (α.bind (T_d.lftArg αs)))
    ?refl ?assum ?trans ?deadLe ?mem ?empty ?leDead h
  case refl => intros; rename_i heq; exact LftLe.refl (by rw [heq])
  case assum =>
      intros; rename_i a b hmem
      simpa only [Option.bind_some] using hlft ⟨a, b⟩ hmem
  case trans => intros; rename_i ih₀ ih₁; exact LftLe.trans ih₀ ih₁
  case deadLe => intros; rename_i ih; exact LftLe.deadLe ih
  case mem =>
      intros; rename_i x hlive
      have hx : x ∉ T_d.boundLifetimes := by
        simpa only [LftLive, TypeDecl.lftCtx, Set.mem_setOf_eq] using hlive
      simp only [Option.bind_some,
        TypeDecl.lftArg_eq_none_of_not_bound (αs := αs) hx]
      exact LftDead.empty
  case empty => exact LftDead.empty
  case leDead => intros; rename_i ihdead ihle; exact LftDead.leDead ihdead ihle

/-- Compatibility is preserved by instantiating a declaration's binders. -/
theorem Compat.substDecl {D : DeclCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Value}
    {τ τ' : Value} (h : Compat D τ τ') :
    Compat D (τ.substDecl T_d αs τs) (τ'.substDecl T_d αs τs) := by
  induction h with
  | refl => exact .refl
  | var hv₀ hv₁ => subst hv₀; subst hv₁; exact .refl
  | symm _ ih => exact .symm ih
  | tuple hv₀ hv₁ hlen _ ih =>
      subst hv₀; subst hv₁
      simp only [Value.substDecl]
      exact .tuple rfl rfl (by simpa using hlen)
        (fun i hi => by
          simp only [List.getElem_map]
          exact ih i (by simpa using hi))
  | mutBorrow hv₀ hv₁ _ _ ihp ihc =>
      subst hv₀; subst hv₁
      simp only [Value.substDecl]
      exact .mutBorrow rfl rfl ihp ihc
  | shrBorrow hv₀ hv₁ _ ih =>
      subst hv₀; subst hv₁
      simp only [Value.substDecl]
      exact .shrBorrow rfl rfl ih
  | box hv₀ hv₁ _ ih =>
      subst hv₀; subst hv₁
      simp only [Value.substDecl]
      exact .box rfl rfl ih
  | mutLoan hv₀ _ ih =>
      subst hv₀
      simp only [Value.substDecl]
      exact .mutLoan rfl ih
  | shrLoan hv₀ _ ih =>
      subst hv₀
      simp only [Value.substDecl]
      exact .shrLoan rfl ih
  | adt hv₀ hv₁ hlen _ ih =>
      subst hv₀; subst hv₁
      simp only [Value.substDecl]
      exact .adt rfl rfl (by simpa using hlen)
        (fun j hj => by
          simp only [List.getElem_map]
          exact ih j (by simpa using hj))
  | cons hv₀ hv₁ hlen _ ih =>
      subst hv₀; subst hv₁
      simp only [Value.substDecl]
      exact .cons rfl rfl (by simpa using hlen)
        (fun j hj => by
          simp only [List.getElem_map]
          exact ih j (by simpa using hj))
  | consAdt hv₀ hv₁ hlen _ ih =>
      subst hv₀; subst hv₁
      simp only [Value.substDecl]
      exact .consAdt rfl rfl (by simpa using hlen)
        (fun j hj => by
          simp only [List.getElem_map]
          exact ih j (by simpa using hj))
  | bot hv₀ _ ih =>
      subst hv₀
      simp only [Value.substDecl]
      exact .bot rfl ih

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
    {αs : List (Option Lifetime)}
    (hlft : ∀ c ∈ T_d.lifetimeConstraints,
      LftLe Γ (T_d.lftArg αs c.shorter) (T_d.lftArg αs c.longer)) :
    LftSubstOk T_d αs T_d.lftCtx Γ := by
  refine ⟨fun h => LftLe.substDecl hlft h, fun h => ?_⟩
  refine LftDead.rec
    (motive_1 := fun α β _ =>
      LftLe Γ (α.bind (T_d.lftArg αs)) (β.bind (T_d.lftArg αs)))
    (motive_2 := fun α _ => LftDead Γ (α.bind (T_d.lftArg αs)))
    ?refl ?assum ?trans ?deadLe ?mem ?empty ?leDead h
  case refl => intros; rename_i heq; exact LftLe.refl (by rw [heq])
  case assum =>
      intros; rename_i a b hmem
      simpa only [Option.bind_some] using hlft ⟨a, b⟩ hmem
  case trans => intros; rename_i ih₀ ih₁; exact LftLe.trans ih₀ ih₁
  case deadLe => intros; rename_i ih; exact LftLe.deadLe ih
  case mem =>
      intros; rename_i x hlive
      have hx : x ∉ T_d.boundLifetimes := by
        simpa only [LftLive, TypeDecl.lftCtx, Set.mem_setOf_eq] using hlive
      simp only [Option.bind_some,
        TypeDecl.lftArg_eq_none_of_not_bound (αs := αs) hx]
      exact LftDead.empty
  case empty => exact LftDead.empty
  case leDead => intros; rename_i ihdead ihle; exact LftDead.leDead ihdead ihle

/-- Killing a lifetime on both sides preserves the simulation. -/
theorem LftSubstOk.kill {T_d : TypeDecl} {αs : List (Option Lifetime)}
    {Γ_d Γ : LftCtx} (h : LftSubstOk T_d αs Γ_d Γ) (β : Option Lifetime) :
    LftSubstOk T_d αs (Γ_d.kill β) (Γ.kill (β.bind (T_d.lftArg αs))) := by
  have hkilled : LftDead (Γ.kill (β.bind (T_d.lftArg αs)))
      (β.bind (T_d.lftArg αs)) := by
    cases hb : β.bind (T_d.lftArg αs) with
    | none => exact LftDead.empty
    | some x =>
        refine LftDead.mem ?_
        simp [LftLive, LftCtx.kill]
  constructor
  · intro α γ hle
    refine LftLe.rec
      (motive_1 := fun α γ _ =>
        LftLe (Γ.kill (β.bind (T_d.lftArg αs)))
          (α.bind (T_d.lftArg αs)) (γ.bind (T_d.lftArg αs)))
      (motive_2 := fun α _ =>
        LftDead (Γ.kill (β.bind (T_d.lftArg αs))) (α.bind (T_d.lftArg αs)))
      ?refl ?assum ?trans ?deadLe ?mem ?empty ?leDead hle
    case refl => intros; rename_i heq; exact LftLe.refl (by rw [heq])
    case assum =>
        intros; rename_i a b hmem
        exact (h.1 (LftLe.assum
          (by simpa only [LftCtx.kill_constraints] using hmem))).kill_mono _
    case trans => intros; rename_i ih₀ ih₁; exact LftLe.trans ih₀ ih₁
    case deadLe => intros; rename_i ih; exact LftLe.deadLe ih
    case mem =>
        intros; rename_i x hlive
        by_cases hx : LftLive Γ_d x
        · have hbx : β = some x := by
            cases β with
            | none => exact absurd hx (by simpa [LftCtx.kill] using hlive)
            | some b =>
                have hxb : x = b := by
                  by_contra hne
                  exact hlive (by
                    simp only [LftLive, LftCtx.kill, Set.mem_sdiff,
                      Set.mem_singleton_iff]
                    exact ⟨hx, hne⟩)
                rw [hxb]
          subst hbx
          exact hkilled
        · exact (h.2 (LftDead.mem hx)).kill_mono _
    case empty => exact LftDead.empty
    case leDead => intros; rename_i ihdead ihle; exact LftDead.leDead ihdead ihle
  · intro α hdead
    refine LftDead.rec
      (motive_1 := fun α γ _ =>
        LftLe (Γ.kill (β.bind (T_d.lftArg αs)))
          (α.bind (T_d.lftArg αs)) (γ.bind (T_d.lftArg αs)))
      (motive_2 := fun α _ =>
        LftDead (Γ.kill (β.bind (T_d.lftArg αs))) (α.bind (T_d.lftArg αs)))
      ?refl ?assum ?trans ?deadLe ?mem ?empty ?leDead hdead
    case refl => intros; rename_i heq; exact LftLe.refl (by rw [heq])
    case assum =>
        intros; rename_i a b hmem
        exact (h.1 (LftLe.assum
          (by simpa only [LftCtx.kill_constraints] using hmem))).kill_mono _
    case trans => intros; rename_i ih₀ ih₁; exact LftLe.trans ih₀ ih₁
    case deadLe => intros; rename_i ih; exact LftLe.deadLe ih
    case mem =>
        intros; rename_i x hlive
        by_cases hx : LftLive Γ_d x
        · have hbx : β = some x := by
            cases β with
            | none => exact absurd hx (by simpa [LftCtx.kill] using hlive)
            | some b =>
                have hxb : x = b := by
                  by_contra hne
                  exact hlive (by
                    simp only [LftLive, LftCtx.kill, Set.mem_sdiff,
                      Set.mem_singleton_iff]
                    exact ⟨hx, hne⟩)
                rw [hxb]
          subst hbx
          exact hkilled
        · exact (h.2 (LftDead.mem hx)).kill_mono _
    case empty => exact LftDead.empty
    case leDead => intros; rename_i ihdead ihle; exact LftDead.leDead ihdead ihle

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
      obtain ⟨C, hmove, hsel⟩ := h
      simp only [Value.substDecl, Value.isMoveable]
      exact ⟨C, hmove, Values.isMoveableSel_substDecl hlen hargs υs C hsel⟩
  | .cons U n βs υs ws, h => by
      simp only [Value.isMoveable] at h
      simp only [Value.substDecl, Value.isMoveable]
      exact Values.isMoveable_substDecl hlen hargs ws h
  | .bot _, _ => by simp only [Value.substDecl, Value.isMoveable]

theorem Values.isMoveable_substDecl {D : DeclCtx} {Δ : TyVarCtx} {T_d : TypeDecl}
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

theorem Values.isMoveableSel_substDecl {D : DeclCtx} {Δ : TyVarCtx} {T_d : TypeDecl}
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


/-! ### Well-typedness survives instantiation

The substitution lemma for subtyping has to know the *arity* of every ADT node
it meets: `Subtype-Cons-Adt` and `Subtype-Adt-Struct` compare their fields
against the declared field types, and `Value.substDecl_substDecl` only composes
when enough type arguments were supplied. `WellTyped` records exactly that, so
it is the invariant carried alongside the two subjects. -/

/-- Inversion for `WellTyped` at a folded ADT. -/
theorem WellTyped.adt_inv {D : DeclCtx} {T : String}
    {αs : List (Option Lifetime)} {τs : List Value}
    (h : WellTyped D (.adt T αs τs)) :
    D.Mem T ∧ (D.lookup T).lifetimes.length = αs.length ∧
      (D.lookup T).typeVars.length = τs.length ∧
      ∀ j (hj : j < τs.length), WellTyped D τs[j] := by
  cases h with
  | adt hv hmem hα hτ hfields =>
      injection hv with hT hαs hτs
      subst hT; subst hαs; subst hτs
      exact ⟨hmem, hα, hτ, hfields⟩
  | lit hv => simp at hv
  | var hv => simp at hv
  | tuple hv _ => simp at hv
  | mutBorrow hv _ _ => simp at hv
  | shrBorrow hv _ => simp at hv
  | mutLoan hv _ => simp at hv
  | shrLoan hv _ => simp at hv
  | box hv _ => simp at hv
  | bot hv _ => simp at hv
  | cons hv _ _ _ _ _ => simp at hv

theorem WellTyped.substDecl {D : DeclCtx} (hD : D.WellFormed) {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hargs : ∀ τ ∈ τs, WellTyped D τ) :
    ∀ {τ : Value}, WellTyped D τ → WellTyped D (τ.substDecl T_d αs τs) := by
  intro τ h
  induction h with
  | lit hv => subst hv; simp only [Value.substDecl]; exact .lit rfl
  | var hv =>
      subst hv
      simp only [Value.substDecl, TypeDecl.tyArg]
      split
      · rename_i j _
        cases hj : τs[j]? with
        | none => simpa using WellTyped.var (D := D) rfl
        | some τ' => simpa using hargs τ' (List.mem_of_getElem? hj)
      · exact .var rfl
  | tuple hv _ ih =>
      subst hv
      simp only [Value.substDecl]
      exact .tuple rfl (fun i hi => by
        simp only [List.getElem_map]
        exact ih i (by simpa using hi))
  | mutBorrow hv _ _ ihp ihc =>
      subst hv; simp only [Value.substDecl]; exact .mutBorrow rfl ihp ihc
  | shrBorrow hv _ ih =>
      subst hv; simp only [Value.substDecl]; exact .shrBorrow rfl ih
  | mutLoan hv _ ih =>
      subst hv; simp only [Value.substDecl]; exact .mutLoan rfl ih
  | shrLoan hv _ ih =>
      subst hv; simp only [Value.substDecl]; exact .shrLoan rfl ih
  | box hv _ ih => subst hv; simp only [Value.substDecl]; exact .box rfl ih
  | bot hv _ ih => subst hv; simp only [Value.substDecl]; exact .bot rfl ih
  | adt hv hmem hlenα hlenτ _ ih =>
      subst hv
      simp only [Value.substDecl]
      exact .adt rfl hmem (by simpa using hlenα) (by simpa using hlenτ)
        (fun j hj => by
          simp only [List.getElem_map]
          exact ih j (by simpa using hj))
  | @cons _ T n as ts υs τf hv hadt hn hf hlen hcompat _ ihadt ihf =>
      subst hv
      simp only [Value.substDecl]
      -- the arity needed to compose the two instantiations comes from the
      -- `-Adt` premise
      have hlenτ : (D.lookup T).typeVars.length ≤ ts.length :=
        le_of_eq hadt.adt_inv.2.2.1
      subst hf
      refine .cons (τf := ((D.lookup T).fieldTypes n as ts).map
          (Value.substDecl T_d αs τs)) rfl
        (by simpa only [Value.substDecl] using ihadt) hn ?_ ?_ ?_ ?_
      · exact (TypeDecl.fieldTypes_substDecl hD (T_d := T_d) (αs := αs)
          (τs := τs) (n := n) (βs := as) hlenτ).symm
      · simpa using hlen
      · intro k hk
        simp only [List.getElem_map]
        exact Compat.substDecl (hcompat k (by simpa using hk))
      · intro k hk
        simp only [List.getElem_map]
        exact ihf k (by simpa using hk)


/-! ### The arity invariant carried by the substitution lemma

`Subtype-Cons-Adt` and `Subtype-Adt-Struct` compare their fields against
`fieldTypes`, and `Value.substDecl_substDecl` only composes when enough type
arguments were supplied.  `WellTyped` records that, but it also records the
field *layout*, which the subtyping induction would then have to re-establish.
`ArityOk` keeps only what is needed, and is consequently closed under
instantiation with no side conditions. -/

mutual
/-- Every ADT node is applied to at least its declared number of type
    arguments. -/
def Value.ArityOk (D : DeclCtx) : Value → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs => Values.ArityOk D τs
  | .mutBorrow _ τ_p τ_c => τ_p.ArityOk D ∧ τ_c.ArityOk D
  | .shrBorrow _ τ => τ.ArityOk D
  | .mutLoan _ τ => τ.ArityOk D
  | .shrLoan _ τ => τ.ArityOk D
  | .box τ => τ.ArityOk D
  | .adt T _ τs =>
      (D.lookup T).typeVars.length ≤ τs.length ∧ Values.ArityOk D τs
  | .cons T _ _ τs υs =>
      (D.lookup T).typeVars.length ≤ τs.length ∧
        Values.ArityOk D τs ∧ Values.ArityOk D υs
  | .bot τ => τ.ArityOk D

def Values.ArityOk (D : DeclCtx) : List Value → Prop
  | [] => True
  | τ :: τs => τ.ArityOk D ∧ Values.ArityOk D τs
end

theorem Values.ArityOk.get {D : DeclCtx} {τs : List Value}
    (h : Values.ArityOk D τs) (i : Nat) (hi : i < τs.length) :
    τs[i].ArityOk D := by
  induction τs generalizing i with
  | nil => simp at hi
  | cons τ τs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

theorem Values.ArityOk.of_forall {D : DeclCtx} {τs : List Value}
    (h : ∀ τ ∈ τs, τ.ArityOk D) : Values.ArityOk D τs := by
  induction τs with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨h τ (by simp), ih (fun w hw => h w (by simp [hw]))⟩

theorem Values.ArityOk.mem {D : DeclCtx} {τs : List Value}
    (h : Values.ArityOk D τs) {τ : Value} (hτ : τ ∈ τs) : τ.ArityOk D := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ
  exact h.get i hi

mutual
/-- Well-typed values satisfy the arity invariant. -/
theorem WellTyped.arityOk {D : DeclCtx} :
    ∀ {τ : Value}, WellTyped D τ → τ.ArityOk D := by
  intro τ h
  induction h with
  | lit hv => subst hv; trivial
  | var hv => subst hv; trivial
  | tuple hv _ ih =>
      subst hv
      exact Values.ArityOk.of_forall (fun w hw => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
        exact ih i hi)
  | mutBorrow hv _ _ ihp ihc => subst hv; exact ⟨ihp, ihc⟩
  | shrBorrow hv _ ih => subst hv; exact ih
  | mutLoan hv _ ih => subst hv; exact ih
  | shrLoan hv _ ih => subst hv; exact ih
  | box hv _ ih => subst hv; exact ih
  | bot hv _ ih => subst hv; exact ih
  | adt hv _ _ hlenτ _ ih =>
      subst hv
      exact ⟨le_of_eq hlenτ, Values.ArityOk.of_forall (fun w hw => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
        exact ih i hi)⟩
  | cons hv hadt _ _ _ _ _ ihadt ihf =>
      subst hv
      exact ⟨ihadt.1, ihadt.2, Values.ArityOk.of_forall (fun w hw => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
        exact ihf i hi)⟩
end

/-- The arity invariant is closed under instantiation. -/
theorem Value.ArityOk.substDecl {D : DeclCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hargs : Values.ArityOk D τs) :
    ∀ τ : Value, τ.ArityOk D → (τ.substDecl T_d αs τs).ArityOk D := by
  have hmap : ∀ vs : List Value,
      (∀ v ∈ vs, v.ArityOk D → (v.substDecl T_d αs τs).ArityOk D) →
      Values.ArityOk D vs →
      Values.ArityOk D (vs.map (Value.substDecl T_d αs τs)) := by
    intro vs ih h
    refine Values.ArityOk.of_forall (fun w hw => ?_)
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact ih v hv (h.mem hv)
  refine Value.induct ?cLit ?cVar ?cTuple ?cMutBorrow ?cShrBorrow ?cMutLoan
    ?cShrLoan ?cBox ?cAdt ?cCons ?cBot
  case cLit => intro _ _; simp only [Value.substDecl, Value.ArityOk]
  case cVar =>
      intro a _
      simp only [Value.substDecl, TypeDecl.tyArg]
      split
      · rename_i j _
        cases hj : τs[j]? with
        | none => simp only [Option.getD_none, Value.ArityOk]
        | some τ' =>
            simp only [Option.getD_some]
            exact hargs.mem (List.mem_of_getElem? hj)
      · trivial
  case cTuple =>
      intro vs ih h
      simp only [Value.substDecl, Value.ArityOk] at h ⊢
      exact hmap vs ih h
  case cMutBorrow =>
      intro _ τ_p τ_c ihp ihc h
      simp only [Value.substDecl, Value.ArityOk] at h ⊢
      exact ⟨ihp h.1, ihc h.2⟩
  case cShrBorrow | cMutLoan | cShrLoan =>
      intro _ τ ih h
      simp only [Value.substDecl, Value.ArityOk] at h ⊢
      exact ih h
  case cBox | cBot =>
      intro τ ih h
      simp only [Value.substDecl, Value.ArityOk] at h ⊢
      exact ih h
  case cAdt =>
      intro T as vs ih h
      simp only [Value.substDecl, Value.ArityOk] at h ⊢
      exact ⟨by simpa using h.1, hmap vs ih h.2⟩
  case cCons =>
      intro T n as vs υs ihτ ihυ h
      simp only [Value.substDecl, Value.ArityOk] at h ⊢
      exact ⟨by simpa using h.1, hmap vs ihτ h.2.1, hmap υs ihυ h.2.2⟩

/-- Every declared field type of every constructor satisfies the arity
    invariant.  Undeclared types are covered: the default declaration has no
    constructors. -/
theorem DeclCtx.WellFormed.ctor_arityOk {D : DeclCtx} (hD : D.WellFormed)
    (U : String) (n : Nat) {τ : Value} (hτ : τ ∈ ((D.lookup U).ctor n).fields) :
    τ.ArityOk D := by
  by_cases hmem : D.Mem U
  · refine WellTyped.arityOk ((hD U hmem).2.1 ((D.lookup U).ctor n) ?_ τ hτ)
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

/-- The instantiated field types of a constructor satisfy the arity
    invariant. -/
theorem TypeDecl.fieldTypes_arityOk {D : DeclCtx} (hD : D.WellFormed)
    {U : String} {n : Nat} {αs : List (Option Lifetime)} {τs : List Value}
    (hargs : Values.ArityOk D τs) :
    Values.ArityOk D ((D.lookup U).fieldTypes n αs τs) := by
  refine Values.ArityOk.of_forall (fun w hw => ?_)
  simp only [TypeDecl.fieldTypes] at hw
  obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hw
  exact Value.ArityOk.substDecl hargs τ (hD.ctor_arityOk U n hτ)

/-! ### Substitution for shared subtyping

`SharedSubtype` does not mention the type-variable context at all, so the only
data the induction has to carry is the lifetime simulation `LftSubstOk` and the
arity invariant needed by the ADT rules. -/

/-- Variance-indexed lifetime comparison transfers along an instantiation. -/
theorem LftComp.substDecl {T_d : TypeDecl} {αs : List (Option Lifetime)}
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
theorem SharedSubtype.substDecl {D : DeclCtx} {Δ_d : TyVarCtx} {T_d : TypeDecl}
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
    ?refl ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanLeft
    ?mutLoanRight ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?covariant ?contravariant ?invariant h
  case refl =>
      intros; rename_i heq _ _ _ _ _
      exact .refl (by rw [heq])
  case mutBorrow =>
      intros; rename_i hv₀ hv₁ hge hcp _ ih Δ' Γ hΓ h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
      exact .mutBorrow rfl rfl (hΓ.1 hge) (Compat.substDecl hcp)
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
      exact .bot rfl rfl (Compat.substDecl hcp)
  case mutBorrowDeadRight =>
      intros; rename_i hv₁ hdead hcp Δ' Γ hΓ h₀ h₁
      subst hv₁
      simp only [Value.substDecl]
      exact .mutBorrowDeadRight rfl (hΓ.2 hdead)
        (by simpa only [Value.substDecl] using Compat.substDecl hcp)
  case shrBorrowDeadRight =>
      intros; rename_i hv₁ hdead hcp Δ' Γ hΓ h₀ h₁
      subst hv₁
      simp only [Value.substDecl]
      exact .shrBorrowDeadRight rfl (hΓ.2 hdead)
        (by simpa only [Value.substDecl] using Compat.substDecl hcp)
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
      intros; rename_i hv₀ hv₁ hlenα hcomp hlenτ _ ih Δ' Γ hΓ h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
      refine .adt rfl rfl (by simpa using hlenα) (fun i hi => ?_)
        (by simpa using hlenτ) (fun j hj => ?_)
      · simp only [List.length_map] at hi
        simp only [List.getElem_map]
        exact LftComp.substDecl hΓ (hcomp i hi)
      · simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact ih j hj Δ' Γ hΓ (h₀.2.get j hj) (h₁.2.get j (hlenτ ▸ hj))
  case cons =>
      intros; rename_i hv₀ hv₁ _ hlenυ _ ihadt ih Δ' Γ hΓ h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
      have hadt := ihadt Δ' Γ hΓ
        (by simp only [Value.ArityOk]; exact ⟨h₀.1, h₀.2.1⟩)
        (by simp only [Value.ArityOk]; exact ⟨h₁.1, h₁.2.1⟩)
      simp only [Value.substDecl] at hadt
      refine .cons rfl rfl hadt (by simpa using hlenυ) (fun k hk => ?_)
      simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact ih k hk Δ' Γ hΓ (h₀.2.2.get k hk) (h₁.2.2.get k (hlenυ ▸ hk))
  case consAdt =>
      intros; rename_i τf hv₀ hv₁ _ hn hτf hlenυ _ ihadt ih Δ' Γ hΓ h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
      have harity : Values.ArityOk D τf := by
        rw [← hτf]; exact TypeDecl.fieldTypes_arityOk hD h₁.2
      have hadt := ihadt Δ' Γ hΓ
        (by simp only [Value.ArityOk]; exact ⟨h₀.1, h₀.2.1⟩)
        (by simp only [Value.ArityOk]; exact ⟨h₁.1, h₁.2⟩)
      simp only [Value.substDecl] at hadt
      refine .consAdt rfl rfl hadt hn rfl ?_ ?_
      · rw [← TypeDecl.fieldTypes_substDecl hD h₁.1, hτf]
        simpa using hlenυ
      · intro k hk
        simp only [List.length_map] at hk
        simp only [← TypeDecl.fieldTypes_substDecl hD h₁.1, hτf, List.getElem_map]
        exact ih k hk Δ' Γ hΓ (h₀.2.2.get k hk) (harity.get k (hlenυ ▸ hk))
  case adtStruct =>
      intros; rename_i τf hv₀ hv₁ hone _ hτf hlenυ _ ihadt ih Δ' Γ hΓ h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
      have harity : Values.ArityOk D τf := by
        rw [← hτf]; exact TypeDecl.fieldTypes_arityOk hD h₀.2
      have hadt := ihadt Δ' Γ hΓ
        (by simp only [Value.ArityOk]; exact ⟨h₀.1, h₀.2⟩)
        (by simp only [Value.ArityOk]; exact ⟨h₁.1, h₁.2.1⟩)
      simp only [Value.substDecl] at hadt
      refine .adtStruct rfl rfl hone hadt rfl ?_ ?_
      · rw [← TypeDecl.fieldTypes_substDecl hD h₀.1, hτf]
        simpa using hlenυ
      · intro k hk
        simp only [← TypeDecl.fieldTypes_substDecl hD h₀.1, hτf,
          List.length_map] at hk
        simp only [← TypeDecl.fieldTypes_substDecl hD h₀.1, hτf, List.getElem_map]
        exact ih k hk Δ' Γ hΓ (harity.get k hk) (h₁.2.2.get k (hlenυ ▸ hk))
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
induction carries one more piece of data: every type argument must be forgettable
at the level the declaration's own context ascribes to the corresponding binder.
Both halves have to survive the `Γ.kill` of `Forgettable-MutableBorrow`, which
is why they are bundled and given a single `kill` lemma. -/

/-- The simulation the subtyping substitution descends along. -/
structure SubstOk (D : DeclCtx) (Δ Δ_d : TyVarCtx) (T_d : TypeDecl)
    (αs : List (Option Lifetime)) (ρs : List Value) (Γ_d Γ : LftCtx) : Prop where
  lft : LftSubstOk T_d αs Γ_d Γ
  var : ∀ (a : String) (b : Bool), TyVarForget Δ_d a b →
    Forgettable D Δ Γ b ((T_d.tyArg ρs a).getD (.var a))

/-- Killing a lifetime on both sides preserves the simulation. -/
theorem SubstOk.kill {D : DeclCtx} {Δ Δ_d : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ρs : List Value} {Γ_d Γ : LftCtx}
    (h : SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ) (β : Option Lifetime) :
    SubstOk D Δ Δ_d T_d αs ρs (Γ_d.kill β) (Γ.kill (β.bind (T_d.lftArg αs))) :=
  ⟨h.lft.kill β, fun a b hb => (h.var a b hb).mono (Ctx.Le.kill_self _ _)⟩

/-- **Forgettability is preserved by instantiating a declaration's binders.** -/
theorem Forgettable.substDecl {D : DeclCtx} {Δ Δ_d : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ρs : List Value}
    (hD : D.WellFormed)
    {Γ_d : LftCtx} {inside : Bool} {v : Value}
    (h : Forgettable D Δ_d Γ_d inside v) :
    ∀ Γ : LftCtx, SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ → v.ArityOk D →
      Forgettable D Δ Γ inside (v.substDecl T_d αs ρs) := by
  refine Forgettable.rec (t := h)
    (motive_1 := fun Γ_d w₀ w₁ _ =>
      ∀ Γ : LftCtx, SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.ArityOk D → w₁.ArityOk D →
        Subtype D Δ Γ (w₀.substDecl T_d αs ρs) (w₁.substDecl T_d αs ρs))
    (motive_2 := fun Γ_d p w₀ w₁ _ =>
      ∀ Γ : LftCtx, SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.ArityOk D → w₁.ArityOk D →
        SubtypeV D Δ Γ p (w₀.substDecl T_d αs ρs) (w₁.substDecl T_d αs ρs))
    (motive_3 := fun Γ_d ins w _ =>
      ∀ Γ : LftCtx, SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ → w.ArityOk D →
        Forgettable D Δ Γ ins (w.substDecl T_d αs ρs))
    ?refl ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?covariant ?contravariant ?invariant
    ?subtype ?var ?box_1 ?tuple_1 ?lit ?mutBorrow_1 ?mutBorrowEndable ?shrBorrow_1
    ?mutLoan_1 ?shrLoan_1 ?adt_1 ?cons_1 ?struct_1 ?bot_1
  case refl =>
      intros; rename_i heq _ _ _ _
      exact .refl (by rw [heq])
  case mutBorrow =>
      intros; rename_i hv₀ hv₁ hge _ _ ihp ihc Γ hΓ h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
      exact .mutBorrow rfl rfl (hΓ.lft.1 hge) (ihp Γ hΓ h₁.1 h₀.1)
        (ihc Γ hΓ h₀.2 h₁.2)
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
      exact .shrLoan rfl rfl (hΓ.lft.1 hle) (ih Γ hΓ h₀ h₁)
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
      exact .bot rfl rfl (ihf Γ hΓ h₀) (Compat.substDecl hcp)
  case mutBorrowDeadRight =>
      intros; rename_i hv₁ hdead _ hcpc hcp ihf Γ hΓ h₀ h₁
      subst hv₁
      simp only [Value.substDecl]
      exact .mutBorrowDeadRight rfl (hΓ.lft.2 hdead) (ihf Γ hΓ h₀)
        (Compat.substDecl hcpc)
        (by simpa only [Value.substDecl] using Compat.substDecl hcp)
  case shrBorrowDeadRight =>
      intros; rename_i hv₁ hdead _ hcp ihf Γ hΓ h₀ h₁
      subst hv₁
      simp only [Value.substDecl]
      exact .shrBorrowDeadRight rfl (hΓ.lft.2 hdead) (ihf Γ hΓ h₀)
        (by simpa only [Value.substDecl] using Compat.substDecl hcp)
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
      exact .shrLoanRight rfl rfl (ih Γ hΓ h₀ h₁)
  case adt =>
      intros; rename_i hv₀ hv₁ hlenα hcomp hlenτ _ ih Γ hΓ h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
      refine .adt rfl rfl (by simpa using hlenα) (fun i hi => ?_)
        (by simpa using hlenτ) (fun j hj => ?_)
      · simp only [List.length_map] at hi
        simp only [List.getElem_map]
        exact LftComp.substDecl hΓ.lft (hcomp i hi)
      · simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact ih j hj Γ hΓ (h₀.2.get j hj) (h₁.2.get j (hlenτ ▸ hj))
  case cons =>
      intros; rename_i hv₀ hv₁ _ hlenυ _ ihadt ih Γ hΓ h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
      have hadt := ihadt Γ hΓ
        (by simp only [Value.ArityOk]; exact ⟨h₀.1, h₀.2.1⟩)
        (by simp only [Value.ArityOk]; exact ⟨h₁.1, h₁.2.1⟩)
      simp only [Value.substDecl] at hadt
      refine .cons rfl rfl hadt (by simpa using hlenυ) (fun k hk => ?_)
      simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact ih k hk Γ hΓ (h₀.2.2.get k hk) (h₁.2.2.get k (hlenυ ▸ hk))
  case consAdt =>
      intros; rename_i τf hv₀ hv₁ _ hn hτf hlenυ _ ihadt ih Γ hΓ h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
      have harity : Values.ArityOk D τf := by
        rw [← hτf]; exact TypeDecl.fieldTypes_arityOk hD h₁.2
      have hadt := ihadt Γ hΓ
        (by simp only [Value.ArityOk]; exact ⟨h₀.1, h₀.2.1⟩)
        (by simp only [Value.ArityOk]; exact ⟨h₁.1, h₁.2⟩)
      simp only [Value.substDecl] at hadt
      refine .consAdt rfl rfl hadt hn rfl ?_ ?_
      · rw [← TypeDecl.fieldTypes_substDecl hD h₁.1, hτf]
        simpa using hlenυ
      · intro k hk
        simp only [List.length_map] at hk
        simp only [← TypeDecl.fieldTypes_substDecl hD h₁.1, hτf, List.getElem_map]
        exact ih k hk Γ hΓ (h₀.2.2.get k hk) (harity.get k (hlenυ ▸ hk))
  case adtStruct =>
      intros; rename_i τf hv₀ hv₁ hone _ hτf hlenυ _ ihadt ih Γ hΓ h₀ h₁
      subst hv₀; subst hv₁
      simp only [Value.substDecl, Value.ArityOk] at h₀ h₁ ⊢
      have harity : Values.ArityOk D τf := by
        rw [← hτf]; exact TypeDecl.fieldTypes_arityOk hD h₀.2
      have hadt := ihadt Γ hΓ
        (by simp only [Value.ArityOk]; exact ⟨h₀.1, h₀.2⟩)
        (by simp only [Value.ArityOk]; exact ⟨h₁.1, h₁.2.1⟩)
      simp only [Value.substDecl] at hadt
      refine .adtStruct rfl rfl hone hadt rfl ?_ ?_
      · rw [← TypeDecl.fieldTypes_substDecl hD h₀.1, hτf]
        simpa using hlenυ
      · intro k hk
        simp only [← TypeDecl.fieldTypes_substDecl hD h₀.1, hτf,
          List.length_map] at hk
        simp only [← TypeDecl.fieldTypes_substDecl hD h₀.1, hτf, List.getElem_map]
        exact ih k hk Γ hΓ (harity.get k hk) (h₁.2.2.get k (hlenυ ▸ hk))
  case covariant =>
      intros; rename_i _ ih Γ hΓ h₀ h₁
      exact .covariant (ih Γ hΓ h₀ h₁)
  case contravariant =>
      intros; rename_i _ ih Γ hΓ h₀ h₁
      exact .contravariant (ih Γ hΓ h₁ h₀)
  case invariant =>
      intros; rename_i _ _ ih₀ ih₁ Γ hΓ h₀ h₁
      exact .invariant (ih₀ Γ hΓ h₀ h₁) (ih₁ Γ hΓ h₁ h₀)
  case subtype =>
      /- `Forgettable-Subtype` picks an intermediate `τ'` out of thin air, and both
         induction hypotheses need `τ'.ArityOk D`, which the rule does not carry.
         It cannot be recovered: arity is *not* preserved by subtyping, because
         `Compat-Cons` relates two constructor values without relating their
         field lists at all, so `Subtype-Bot`'s `Compat 𝒟 τ_b τ` premise says
         nothing about the arities inside `τ_b`.
         Resolving this needs an author decision — either an arity side
         condition on `Forgettable-Subtype`, or threading `ArityOk` through the
         judgement rather than as an argument to this theorem. -/
      intros
      sorry
  case var =>
      intros; rename_i _ ins ins' _ nm hv htv himp Γ hΓ h₀
      subst hv
      simp only [Value.substDecl]
      have hf := hΓ.var nm ins' htv
      cases ins' with
      | true => cases himp rfl; exact hf
      | false =>
          cases ins with
          | false => exact hf
          | true => exact hf.inside_true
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
      exact .mutBorrow rfl (ihsub _ (hΓ.kill _) h₀.2 h₀.1) (ihf Γ hΓ h₀.2)
  case mutBorrowEndable =>
      intros; rename_i hv _ ihsub Γ hΓ h₀
      subst hv
      simp only [Value.substDecl, Value.ArityOk] at h₀ ⊢
      exact .mutBorrowEndable rfl (ihsub Γ hΓ h₀.2 h₀.1)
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
      exact .shrLoan rfl (ih Γ hΓ h₀) (hcond.imp id (fun hd => hΓ.lft.2 hd))
  case adt_1 =>
      intros; rename_i hv hlenα hlenτ hforget hCinside hlftE _ ih Γ hΓ h₀
      subst hv
      simp only [Value.substDecl, Value.ArityOk] at h₀ ⊢
      refine .adt rfl (by simpa only [List.length_map] using hlenα)
        (by simpa only [List.length_map] using hlenτ) hforget hCinside ?_
        (fun j hj inside_j hcj => ?_)
      · intro c hc
        have hle := hΓ.lft.1 (hlftE c hc)
        simpa only [TypeDecl.lftArg_map
          (f := fun β : Option Lifetime => β.bind (T_d.lftArg αs)) rfl] using hle
      · simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact ih j hj inside_j hcj Γ hΓ (h₀.2.get j hj)
  case cons_1 =>
      intros; rename_i hv hlenα hlenτ hn hlenυ _ ih Γ hΓ h₀
      subst hv
      simp only [Value.substDecl, Value.ArityOk] at h₀ ⊢
      refine .cons rfl (by simpa only [List.length_map] using hlenα)
        (by simpa only [List.length_map] using hlenτ) hn
        (by simpa only [List.length_map] using hlenυ) (fun k hk => ?_)
      simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact ih k hk Γ hΓ (h₀.2.2.get k hk)
  case struct_1 =>
      intros; rename_i τf hv hlenα hlenτ hone hτf _ ih Γ hΓ h₀
      subst hv; subst hτf
      simp only [Value.substDecl, Value.ArityOk] at h₀ ⊢
      refine .struct rfl (by simpa only [List.length_map] using hlenα)
        (by simpa only [List.length_map] using hlenτ) hone
        (TypeDecl.fieldTypes_substDecl hD h₀.1).symm
        (fun k hk => ?_)
      simp only [List.length_map] at hk
      simp only [List.getElem_map]
      exact ih k hk Γ hΓ ((TypeDecl.fieldTypes_arityOk hD h₀.2).get k hk)
  case bot_1 =>
      intros; rename_i hv Γ hΓ h₀
      subst hv
      simp only [Value.substDecl]
      exact .bot rfl

/-! ### The forgettability conditions of a declaration, read at a use site -/

/-- **Every instantiated field type of a declared ADT is forgettable at the
level recorded in its forget clause**, as soon as the use site satisfies the
clause: the type arguments selected by the clause are forgettable at the level
it records, and the ambient context entails the declared lifetime constraints.

These are exactly the premises of `Forgettable-Adt`, so a folded ADT that is
forgettable hands down forgettability to each of its instantiated field
types. -/
theorem TypeDecl.fieldTypes_forgettable {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {T : String} {C : ForgetClause}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hmem : D.Mem T)
    (hforget : (D.lookup T).forget = some C)
    (hlen : τs.length = (D.lookup T).typeVars.length)
    (hlft : AdtLftEntailed D Γ T αs)
    (hvars : ∀ j (hj : j < τs.length) (inside_j : Bool),
      C.vars[j]? = some (some inside_j) → Forgettable D Δ Γ inside_j τs[j])
    (n : Nat) {τ : Value} (hτ : τ ∈ (D.lookup T).fieldTypes n αs τs) :
    Forgettable D Δ Γ C.inside τ := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hτ
  -- the constructor at index `n` is either a real one or the empty default
  have hctor : (D.lookup T).ctor n ∈ (D.lookup T).constructors := by
    simp only [TypeDecl.ctor] at hf ⊢
    cases hn : (D.lookup T).constructors[n]? with
    | none => rw [hn] at hf; simp at hf
    | some Ctor => simpa using List.mem_of_getElem? hn
  have hdecl : Forgettable D (D.lookup T).tyVarCtx (D.lookup T).lftCtx C.inside f :=
    (hD T hmem).2.2.2.2.1.1 C hforget _ hctor f hf
  /- `adt_lft_entailed` now entails the declared constraints at the instantiated
     arguments themselves, so the forgettability of the declared field type
     transports directly — no intermediate witness to pull back along. -/
  refine Forgettable.substDecl (Δ := Δ) hD hdecl Γ ⟨LftSubstOk.of_entailed hlft, ?_⟩
    (hD.ctor_arityOk T n hf)
  intro a b hb
  simp only [TyVarForget, TypeDecl.tyVarCtx, Set.mem_setOf_eq] at hb
  rcases hb with ⟨i, hi, _, _, _, heq⟩ | ⟨i, hi, C', inside, hforget', hvi, heq⟩
  · exact absurd heq (by simp)
  · injection heq with hname hcap
    injection hcap with hins
    subst hname; subst hins
    rw [hforget] at hforget'
    injection hforget' with hCC
    subst hCC
    have hiρ : i < τs.length := by omega
    rw [TypeDecl.tyArg_getElem (hD T hmem).1.2.2.2.2.1 hi,
      List.getElem?_eq_getElem hiρ, Option.getD_some]
    exact hvars i hiρ b hvi

end BorrowCheck.BC
