import BorrowCheck.BC.DeclWellFormed
import BorrowCheck.BC.Proofs.Subtyping
import BorrowCheck.BC.Proofs.SubstDecl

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
  | @cons _ T n as ts υs τf hv hadt hf hlen hcompat _ ihadt ihf =>
      subst hv
      simp only [Value.substDecl]
      -- the arity needed to compose the two instantiations comes from the
      -- `-Adt` premise
      have hlenτ : (D.lookup T).typeVars.length ≤ ts.length :=
        le_of_eq hadt.adt_inv.2.2.1
      subst hf
      refine .cons (τf := ((D.lookup T).fieldTypes n as ts).map
          (Value.substDecl T_d αs τs)) rfl
        (by simpa only [Value.substDecl] using ihadt) ?_ ?_ ?_ ?_
      · exact (TypeDecl.fieldTypes_substDecl hD (T_d := T_d) (αs := αs)
          (τs := τs) (n := n) (βs := as) hlenτ).symm
      · simpa using hlen
      · intro k hk
        simp only [List.getElem_map]
        exact Compat.substDecl (hcompat k (by simpa using hk))
      · intro k hk
        simp only [List.getElem_map]
        exact ihf k (by simpa using hk)

end BorrowCheck.BC
