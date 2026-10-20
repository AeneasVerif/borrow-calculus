module

public import Mathlib.Data.Finset.Image
public import BorrowCheck.BC.DeclWellFormed
public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.HR.OpenPrelude
public import BorrowCheck.BC.Proofs.HR.DeclExtend
public import BorrowCheck.BC.Proofs.HR.DeclPrepend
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
private theorem TypeDecl.lftArg_eq_none_of_not_bound {L : Type} {T_d : TypeDecl}
    {αs : List (Option L)} {x : Lifetime}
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
  | refl heq => exact .refl (congrArg (·.bind (T_d.lftArg αs)) heq)
  | @assum a b hmem =>
      exact hlft ⟨a, b⟩ ((LftConstraint.mem_toFinset T_d.boundLifetimes
        T_d.lifetimeConstraints hconsistent.2.2.1 ⟨a, b⟩).mp hmem)
  | trans h₁ h₂ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd =>
      apply LftLe.deadLe
      cases hd with
      | @mem x hnot =>
          have hx : x ∉ T_d.boundLifetimes := hnot
          simp only [Option.bind_some, TypeDecl.lftArg_eq_none_of_not_bound (αs := αs) hx]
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
  (∀ {α : Option Lifetime}, LftDead Γ_d α → LftDead Γ (α.bind (T_d.lftArg αs)))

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
      simp only [Option.bind_some, TypeDecl.lftArg_eq_none_of_not_bound (αs := αs) hx]
      exact LftDead.empty
  | empty => exact LftDead.empty

/-- Killing a lifetime on both sides preserves the simulation. -/
theorem LftSubstOk.kill {T_d : TypeDecl} {αs : List (Option Lifetime)}
    {Γ_d Γ : LftCtx} (h : LftSubstOk T_d αs Γ_d Γ) (β : Option Lifetime) :
    LftSubstOk T_d αs (Γ_d.kill β) (Γ.kill (β.bind (T_d.lftArg αs))) := by
  have hdead : ∀ {α}, LftDead (Γ_d.kill β) α →
      LftDead (Γ.kill (β.bind (T_d.lftArg αs))) (α.bind (T_d.lftArg αs)) := by
    intro α hd
    cases hd with
    | @mem x hlive =>
        by_cases hx : LftLive Γ_d x
        · have hkilled : LftDead (Γ.kill (β.bind (T_d.lftArg αs)))
              (β.bind (T_d.lftArg αs)) := by
            rcases β with _ | y
            · exact .empty
            · cases hy : T_d.lftArg αs y with
              | none => simpa only [Option.bind_some, hy] using LftDead.empty
              | some z =>
                  simp only [Option.bind_some, hy]
                  exact LftDead.killed Γ (some z)
          exact .leDead hkilled
            ((h.1 (LftLive.le_of_not_live_kill hx hlive)).kill_mono _)
        · exact (h.2 (LftDead.mem hx)).kill_mono _
    | empty => exact .empty
  refine ⟨?_, hdead⟩
  intro α γ hle
  induction hle with
  | refl heq => exact .refl (congrArg (·.bind (T_d.lftArg αs)) heq)
  | assum hmem =>
      exact (h.1 (.assum (Γ_d.kill_constraints_subset β hmem))).kill_mono _
  | trans h₁ h₂ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd => exact .deadLe (hdead hd)

/-- A type argument selected by a declaration is one of the arguments. -/
theorem TypeDecl.tyArg_mem {T_d : TypeDecl} {ρs : List Value} {a : String} {ρ : Value}
    (h : T_d.tyArg ρs a = some ρ) : ρ ∈ ρs := by
  unfold TypeDecl.tyArg at h
  split at h
  · exact List.mem_of_getElem? h
  · cases h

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
      (τ.substDecl T_d (αs.map LftVar.ofOpt) τs).isMoveable D Δ := by
  intro τ h
  induction h with
  | lit hv => subst hv; simp only [Value.substDecl]; exact .lit rfl
  | var hv h =>
      subst hv
      obtain ⟨i, hi, hname⟩ := TyVarMove.tyVarCtx_index h
      obtain ⟨j, hj, hfind, hjname⟩ := TypeDecl.findIdx?_isSome_of_mem hi hname
      have hjτ : j < τs.length := by omega
      simp only [Value.substDecl, TypeDecl.tyArg, hfind,
        List.getElem?_eq_getElem hjτ, Option.getD_some]
      exact hargs j hj (hjname ▸ h) hjτ
  | mutBorrow hv =>
      subst hv
      simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.substLftVar_bind]
      exact .mutBorrow rfl
  | shrBorrow hv =>
      subst hv
      simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.substLftVar_bind]
      exact .shrBorrow rfl
  | resBorrow hv =>
      subst hv
      simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.substLftVar_bind]
      exact .resBorrow rfl
  | box hv => subst hv; simp only [Value.substDecl]; exact .box rfl
  | bot hv => subst hv; simp only [Value.substDecl]; exact .bot rfl
  | fnPtr hv => subst hv; simp only [Value.substDecl]; exact .fnPtr rfl
  | symbolic hv => subst hv; simp only [Value.substDecl]; exact .symbolic rfl
  | tuple hv _ ih =>
      subst hv
      simp only [Value.substDecl]
      refine .tuple rfl fun i hi => ?_
      simp only [List.getElem_map]
      exact ih i (by simpa using hi)
  | cons hv _ ih =>
      subst hv
      simp only [Value.substDecl]
      refine .cons rfl fun k hk => ?_
      simp only [List.getElem_map]
      exact ih k (by simpa using hk)
  | adt hv hd hmove _ ih =>
      subst hv
      simp only [Value.substDecl, TypeDecl.map_substLftVar_ofOpt, TypeDecl.map_substLftVar_ofOpt]
      refine .adt rfl hd hmove fun j hj hc => ?_
      simp only [List.getElem_map]
      exact ih j (by simpa using hj) hc
  | mutLoan hv hα _ ih =>
      subst hv
      rw [LftVar.ofOpt_eq_none] at hα
      subst hα
      simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.substLftVar_bind, Option.bind_none]
      exact .mutLoan rfl rfl ih
  | shrLoan hv hα _ ih =>
      subst hv
      rw [LftVar.ofOpt_eq_none] at hα
      subst hα
      simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.substLftVar_bind, Option.bind_none]
      exact .shrLoan rfl rfl ih
  | resLoan hv hα hβ _ ih =>
      subst hv
      rw [LftVar.ofOpt_eq_none] at hα hβ
      subst hα hβ
      simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.substLftVar_bind, Option.bind_none]
      exact .resLoan rfl rfl rfl ih
  | ifThenElse hv _ _ ih₀ ih₁ =>
      subst hv
      simp only [Value.substDecl]
      exact .ifThenElse rfl ih₀ ih₁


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
  /-- every declared type variable has an argument -/
  len : T_d.typeVars.length ≤ ρs.length
  /-- the arguments are well formed in the target context -/
  args : ∀ v ∈ ρs, v.WellFormed D Δ

/-- Killing a lifetime on both sides preserves the simulation. -/
private theorem SubstOk.kill {D : DeclCtx} {Δ Δ_d : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ρs : List Value} {Γ_d Γ : LftCtx}
    (h : SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ) (β : Option Lifetime) :
    SubstOk D Δ Δ_d T_d αs ρs (Γ_d.kill β) (Γ.kill (β.bind (T_d.lftArg αs))) :=
  ⟨h.lft.kill β, fun a hb => (h.var a hb).mono (Ctx.Le.kill_self _ _), h.len, h.args⟩

/-- The simulation along the binder of a function pointer: the lifetimes `β⃗`
    opening the source binder (fresh for the source context) are prepended to the
    declaration and instantiated by the lifetimes `γ⃗` opening the target binder
    (fresh for the target context, the arguments and the type arguments). -/
private theorem SubstOk.prepend {D : DeclCtx} {Δ Δ_d : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ρs : List Value} {Γ_d Γ : LftCtx}
    (h : SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ) {βs γs : List Lifetime} (hnd : βs.Nodup)
    (hlen : γs.length = βs.length) (hβ : ∀ β ∈ βs, β ∉ Γ_d.live)
    (hγΓ : ∀ γ ∈ γs, γ ∉ Γ.live) (hγα : ∀ γ ∈ γs, some γ ∉ αs)
    (hγρ : ∀ γ ∈ γs, ∀ v ∈ ρs, γ ∉ v.allLifetimes) (C : List LftOptConstraint) :
    SubstOk D Δ Δ_d (T_d.prependLfts βs) (γs.map some ++ αs) ρs (Γ_d.extend βs C)
      (Γ.extend γs (C.map (LftOptConstraint.bindMap
        ((T_d.prependLfts βs).lftArg (γs.map some ++ αs))))) := by
  have hlen' : (γs.map some).length = βs.length := by simpa using hlen
  have hf_not : ∀ x, x ∉ βs →
      (T_d.prependLfts βs).lftArg (γs.map some ++ αs) x = T_d.lftArg αs x :=
    fun x hx => TypeDecl.lftArg_prepend_of_not_mem hlen' hx
  have hf_mem : ∀ x, x ∈ βs → ∃ γ ∈ γs,
      (T_d.prependLfts βs).lftArg (γs.map some ++ αs) x = some γ := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hiγ : i < γs.length := by omega
    refine ⟨γs[i], List.getElem_mem hiγ, ?_⟩
    rw [TypeDecl.lftArg_prepend_getElem hnd hlen' hi]
    simp [List.getElem?_map, List.getElem?_eq_getElem hiγ]
  have hdeadf : ∀ {a : Option Lifetime}, LftDead Γ_d a →
      LftDead Γ (a.bind ((T_d.prependLfts βs).lftArg (γs.map some ++ αs))) := by
    intro a hd
    rcases a with _ | x
    · exact .empty
    · by_cases hx : x ∈ βs
      · obtain ⟨γ, hγ, he⟩ := hf_mem x hx
        simp only [Option.bind_some, he]
        exact .mem (hγΓ γ hγ)
      · simp only [Option.bind_some, hf_not x hx]
        exact h.lft.2 hd
  have hlef : ∀ {a b : Option Lifetime}, LftLe Γ_d a b →
      LftLe Γ (a.bind ((T_d.prependLfts βs).lftArg (γs.map some ++ αs)))
        (b.bind ((T_d.prependLfts βs).lftArg (γs.map some ++ αs))) := by
    intro a b hab
    by_cases hd : LftDead Γ_d a
    · exact .deadLe (hdeadf hd)
    · rcases a with _ | x
      · exact absurd .empty hd
      · rcases b with _ | y
        · exact absurd (LftDead.leDead .empty hab) hd
        · have hx : x ∉ βs := fun hm => hd (.mem (hβ x hm))
          have hy : y ∉ βs := fun hm => hd (LftDead.leDead (.mem (hβ y hm)) hab)
          simp only [Option.bind_some, hf_not x hx, hf_not y hy]
          exact h.lft.1 hab
  have hfav : ∀ x, x ∉ βs →
      LftAvoids γs.toFinset ((T_d.prependLfts βs).lftArg (γs.map some ++ αs) x) := by
    intro x hx z hz heq
    rw [hf_not x hx] at heq
    exact hγα z (List.mem_toFinset.mp hz) (TypeDecl.lftArg_some_mem heq)
  have hext := LftCtx.extend_simulation hlef hdeadf hβ hfav C
  refine ⟨⟨hext.1, hext.2⟩, fun a hb => ?_, h.len, h.args⟩
  refine (h.var a hb).weaken_extend (fun β hβ' => ⟨hγΓ β hβ', ?_, by simp⟩) _
  show β ∉ ((T_d.tyArg ρs a).getD (.var a)).allLifetimes
  cases ht : T_d.tyArg ρs a with
  | none => simp [Value.allLifetimes]
  | some v => simpa using hγρ β hβ' v (TypeDecl.tyArg_mem ht)

/-- The algebra of the function-pointer cases: opening an instantiated component
    at `γ⃗` is instantiating the component opened at `β⃗` at the prepended
    declaration. -/
private theorem Value.substDecl_openBody_prepend {T_d : TypeDecl} {βs γs : List Lifetime}
    (hnd : βs.Nodup) (hlen : γs.length = βs.length) {x : Value}
    (hx : ∀ β ∈ βs, β ∉ x.allLifetimes) (αs : List (Option Lifetime)) {ρs : List Value}
    (hρ : ρs.map (Value.shiftLft 0) = ρs) :
    (x.substDecl T_d ((αs.map LftVar.ofOpt).map (·.map (LftVar.shift 0)))
        (ρs.map (Value.shiftLft 0))).openBody (γs.map some) =
      (x.openBody (βs.map some)).substDecl (T_d.prependLfts βs)
        ((γs.map some ++ αs).map LftVar.ofOpt) ρs := by
  have h := Value.substDecl_openLft_prepend (T_d := T_d) hnd hlen x 0 (αs.map LftVar.ofOpt) ρs hx
  have hpre : γs.map (fun γ => some (LftVar.free γ)) ++ αs.map LftVar.ofOpt =
      (γs.map some ++ αs).map LftVar.ofOpt := by
    simp [List.map_append, List.map_map, Function.comp_def, LftVar.ofOpt]
  rw [LftVar.map_map_ofOpt_shift, hρ, hpre] at h
  rw [LftVar.map_map_ofOpt_shift, hρ]
  exact h

private theorem LftVarConstraint.openBody_substConstraints_prepend {T_d : TypeDecl}
    {βs γs : List Lifetime} (hnd : βs.Nodup) (hlen : γs.length = βs.length)
    {C : List LftVarConstraint} (hC : ∀ β ∈ βs, β ∉ LftVarConstraint.lifetimes C)
    (αs : List (Option Lifetime)) :
    LftVarConstraint.openBody (γs.map some)
        (T_d.substConstraints ((αs.map LftVar.ofOpt).map (·.map (LftVar.shift 0))) C) =
      (T_d.prependLfts βs).substConstraints ((γs.map some ++ αs).map LftVar.ofOpt)
        (LftVarConstraint.openBody (βs.map some) C) := by
  have h := TypeDecl.substConstraints_openLft_prepend (T_d := T_d) hnd hlen 0
    (αs.map LftVar.ofOpt) hC
  have hpre : γs.map (fun γ => some (LftVar.free γ)) ++ αs.map LftVar.ofOpt =
      (γs.map some ++ αs).map LftVar.ofOpt := by
    simp [List.map_append, List.map_map, Function.comp_def, LftVar.ofOpt]
  rw [LftVar.map_map_ofOpt_shift, hpre] at h
  rw [LftVar.map_map_ofOpt_shift]
  exact h

private theorem LftVarConstraint.closed_openBody_substConstraints_prepend {T_d : TypeDecl}
    {βs γs : List Lifetime} (hnd : βs.Nodup) (hlen : γs.length = βs.length)
    {C : List LftVarConstraint} (hC : ∀ β ∈ βs, β ∉ LftVarConstraint.lifetimes C)
    (hcl : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C))
    (αs : List (Option Lifetime)) :
    LftVarConstraint.Closed (LftVarConstraint.openBody (γs.map some)
        (T_d.substConstraints ((αs.map LftVar.ofOpt).map (·.map (LftVar.shift 0))) C)) := by
  rw [LftVarConstraint.openBody_substConstraints_prepend hnd hlen hC]
  intro c hc
  simp only [TypeDecl.substConstraints, List.mem_map] at hc
  obtain ⟨c₀, hc₀, rfl⟩ := hc
  obtain ⟨a, ha⟩ := LftVar.closed_iff_exists_ofOpt.mp (hcl c₀ hc₀).1
  obtain ⟨b, hb⟩ := LftVar.closed_iff_exists_ofOpt.mp (hcl c₀ hc₀).2
  simp only [ha, hb, TypeDecl.substLftVar_ofOpt]
  exact ⟨LftVar.closedIn_ofOpt [] _, LftVar.closedIn_ofOpt [] _⟩

private theorem LftVarConstraint.openFree_substConstraints_prepend {T_d : TypeDecl}
    {βs γs : List Lifetime} (hnd : βs.Nodup) (hlen : γs.length = βs.length)
    {C : List LftVarConstraint} (hC : ∀ β ∈ βs, β ∉ LftVarConstraint.lifetimes C)
    (hcl : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C))
    (αs : List (Option Lifetime)) :
    LftVarConstraint.openFree (γs.map some)
        (T_d.substConstraints ((αs.map LftVar.ofOpt).map (·.map (LftVar.shift 0))) C) =
      (LftVarConstraint.openFree (βs.map some) C).map
        (LftOptConstraint.bindMap ((T_d.prependLfts βs).lftArg (γs.map some ++ αs))) := by
  rw [LftVarConstraint.openFree, LftVarConstraint.openBody_substConstraints_prepend hnd hlen hC,
    LftVarConstraint.openFree]
  simp only [TypeDecl.substConstraints, List.map_map]
  refine List.map_congr_left (fun c₀ hc₀ => ?_)
  obtain ⟨a, ha⟩ := LftVar.closed_iff_exists_ofOpt.mp (hcl c₀ hc₀).1
  obtain ⟨b, hb⟩ := LftVar.closed_iff_exists_ofOpt.mp (hcl c₀ hc₀).2
  simp only [Function.comp_apply, LftVarConstraint.toFree, ha, hb, TypeDecl.substLftVar_ofOpt,
    LftVar.toFree?_ofOpt, LftOptConstraint.bindMap]

/-- The shared setup of the function-pointer cases: lifetimes `γ⃗` opening the
    target binder, fresh for the target context, the instantiated pointers, the
    arguments and the type arguments. -/
private theorem fnPtr_substDecl_setup {D : DeclCtx} {Δ Δ_d : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ρs : List Value} {Γ_d Γ : LftCtx} {n : Nat}
    (_hΓ : SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ) (X : Finset Lifetime) :
    ∃ γs : List Lifetime, Fresh n γs (Γ.lifetimes ∪ X) ∧ (∀ γ ∈ γs, γ ∉ Γ.live) ∧
      (∀ γ ∈ γs, some γ ∉ αs) ∧ (∀ γ ∈ γs, ∀ v ∈ ρs, γ ∉ v.allLifetimes) := by
  obtain ⟨γs, hγ⟩ := Fresh.exists (Γ.lifetimes ∪ X ∪ (αs.filterMap id).toFinset ∪
    (ρs.flatMap (fun v => v.allLifetimes.toList)).toFinset) n
  refine ⟨γs, hγ.mono fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto,
    fun γ hb hm => ?_, fun γ hb hm => ?_, fun γ hb v hv hm => ?_⟩
  · exact hγ.not_mem hb (by
      have := LftCtx.live_sub_lifetimes Γ γ hm
      simp only [Finset.mem_union]; tauto)
  · exact hγ.not_mem hb (by
      have : γ ∈ (αs.filterMap id).toFinset :=
        List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_, hm, rfl⟩)
      simp only [Finset.mem_union]; tauto)
  · exact hγ.not_mem hb (by
      have : γ ∈ (ρs.flatMap (fun v => v.allLifetimes.toList)).toFinset :=
        List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨v, hv, Finset.mem_toList.mpr hm⟩)
      simp only [Finset.mem_union]; tauto)

/-- The `Subtype-FnPtr` case of `Subtype.substDecl`. -/
private theorem Subtype.substDecl_fnPtr {D : DeclCtx} {Δ Δ_d : TyVarCtx} (hD : D.WellFormed)
    {Γ_d : LftCtx} {Α_d : LftSet} {n : Nat} {C C' : List LftVarConstraint}
    {τs τs' : List Value} {τ τ' : Value} {βs : List Lifetime}
    (hlen : τs.length = τs'.length)
    (hfr : Fresh n βs (Γ_d.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n C' τs' τ').allLifetimes))
    (hsat : (Γ_d.extend βs (LftVarConstraint.openFree (βs.map some) C')).SatisfiesList
      (LftVarConstraint.openFree (βs.map some) C))
    (ihargs : ∀ k (hk : k < τs.length) (T_d : TypeDecl) (αs : List (Option Lifetime))
      (ρs : List Value) (Γ : LftCtx),
      SubstOk D Δ Δ_d T_d αs ρs (Γ_d.extend βs (LftVarConstraint.openFree (βs.map some) C')) Γ →
      (τs'[k].openBody (βs.map some)).WellFormed D Δ_d →
      (τs[k].openBody (βs.map some)).WellFormed D Δ_d →
      Subtype D Δ Γ ((∅ : LftSet).image (·.bind (T_d.lftArg αs)))
        ((τs'[k].openBody (βs.map some)).substDecl T_d (αs.map LftVar.ofOpt) ρs)
        ((τs[k].openBody (βs.map some)).substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (ihret : ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LftCtx),
      SubstOk D Δ Δ_d T_d αs ρs (Γ_d.extend βs (LftVarConstraint.openFree (βs.map some) C')) Γ →
      (τ.openBody (βs.map some)).WellFormed D Δ_d →
      (τ'.openBody (βs.map some)).WellFormed D Δ_d →
      Subtype D Δ Γ ((∅ : LftSet).image (·.bind (T_d.lftArg αs)))
        ((τ.openBody (βs.map some)).substDecl T_d (αs.map LftVar.ofOpt) ρs)
        ((τ'.openBody (βs.map some)).substDecl T_d (αs.map LftVar.ofOpt) ρs))
    {T_d : TypeDecl} {αs : List (Option Lifetime)} {ρs : List Value} {Γ : LftCtx}
    (hΓ : SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ)
    (h₀ : (Value.fnPtr n C τs τ).WellFormed D Δ_d)
    (h₁ : (Value.fnPtr n C' τs' τ').WellFormed D Δ_d) :
    Subtype D Δ Γ (Α_d.image (·.bind (T_d.lftArg αs)))
      ((Value.fnPtr n C τs τ).substDecl T_d (αs.map LftVar.ofOpt) ρs)
      ((Value.fnPtr n C' τs' τ').substDecl T_d (αs.map LftVar.ofOpt) ρs) := by
  have hρ0 : ρs.map (Value.shiftLft 0) = ρs := by
    conv_rhs => rw [← List.map_id ρs]
    exact List.map_congr_left fun v hv =>
      Value.shiftLft_of_LC v [] 0 (Value.WellFormed.closed v (hΓ.args v hv)) (by simp)
  obtain ⟨γs, hγ, hγΓ, hγα, hγρ⟩ := fnPtr_substDecl_setup (n := n) hΓ
    (((Value.fnPtr n C τs τ).substDecl T_d (αs.map LftVar.ofOpt) ρs).allLifetimes ∪
      ((Value.fnPtr n C' τs' τ').substDecl T_d (αs.map LftVar.ofOpt) ρs).allLifetimes)
  have hlenγ : γs.length = βs.length := hγ.1.trans hfr.1.symm
  have hnd : βs.Nodup := hfr.2.1
  have hβΓ : ∀ β ∈ βs, β ∉ Γ_d.live := fun β hb hm =>
    hfr.not_mem hb (by
      have := LftCtx.live_sub_lifetimes Γ_d β hm
      simp only [Finset.mem_union]; tauto)
  have hβ₀ : ∀ β ∈ βs, β ∉ (Value.fnPtr n C τs τ).allLifetimes := fun β hb hm =>
    hfr.not_mem hb (by simp only [Finset.mem_union]; tauto)
  have hβ₁ : ∀ β ∈ βs, β ∉ (Value.fnPtr n C' τs' τ').allLifetimes := fun β hb hm =>
    hfr.not_mem hb (by simp only [Finset.mem_union]; tauto)
  obtain ⟨hCv₀, hτsv₀, hτv₀⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C)
    (τs := τs) (τ := τ)
  obtain ⟨hCv₁, hτsv₁, hτv₁⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C')
    (τs := τs') (τ := τ')
  have hC₀ : ∀ β ∈ βs, β ∉ LftVarConstraint.lifetimes C := fun β hb hm => hβ₀ β hb (hCv₀ β hm)
  have hC₁ : ∀ β ∈ βs, β ∉ LftVarConstraint.lifetimes C' := fun β hb hm => hβ₁ β hb (hCv₁ β hm)
  obtain ⟨hcl₀, hw₀s, hw₀⟩ := Value.WellFormed.fnPtr_at hD h₀ hfr.1
  obtain ⟨hcl₁, hw₁s, hw₁⟩ := Value.WellFormed.fnPtr_at hD h₁ hfr.1
  have hS := hΓ.prepend hnd hlenγ hβΓ hγΓ hγα hγρ (LftVarConstraint.openFree (βs.map some) C')
  have hfr' : Fresh n γs (Γ.lifetimes ∪
      ((Value.fnPtr n C τs τ).substDecl T_d (αs.map LftVar.ofOpt) ρs).allLifetimes ∪
      ((Value.fnPtr n C' τs' τ').substDecl T_d (αs.map LftVar.ofOpt) ρs).allLifetimes) :=
    hγ.mono fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto
  simp only [Value.substDecl] at hfr' ⊢
  refine Subtype.fnPtr rfl rfl (by simpa using hlen) hfr'
    (LftVarConstraint.closed_openBody_substConstraints_prepend hnd hlenγ hC₁ hcl₁ αs)
    (by rw [LftVarConstraint.openFree_substConstraints_prepend hnd hlenγ hC₁ hcl₁ αs])
    (LftVarConstraint.closed_openBody_substConstraints_prepend hnd hlenγ hC₀ hcl₀ αs) ?_
    (fun k hk => ?_) ?_
  · rw [LftVarConstraint.openFree_substConstraints_prepend hnd hlenγ hC₀ hcl₀ αs]
    intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    exact hS.lft.1 (hsat c₀ hc₀)
  · have hk' : k < τs.length := by simpa using hk
    have hk₁ : k < τs'.length := by omega
    simp only [List.getElem_map]
    rw [Value.substDecl_openBody_prepend hnd hlenγ
        (fun β hb hm => hβ₁ β hb (hτsv₁ _ (List.getElem_mem hk₁) β hm)) αs hρ0,
      Value.substDecl_openBody_prepend hnd hlenγ
        (fun β hb hm => hβ₀ β hb (hτsv₀ _ (List.getElem_mem hk') β hm)) αs hρ0]
    have := ihargs k hk' _ _ _ _ hS (hw₁s _ (List.getElem_mem hk₁)) (hw₀s _ (List.getElem_mem hk'))
    rwa [Finset.image_empty] at this
  · rw [Value.substDecl_openBody_prepend hnd hlenγ (fun β hb hm => hβ₀ β hb (hτv₀ β hm)) αs hρ0,
      Value.substDecl_openBody_prepend hnd hlenγ (fun β hb hm => hβ₁ β hb (hτv₁ β hm)) αs hρ0]
    have := ihret _ _ _ _ hS hw₀ hw₁
    rwa [Finset.image_empty] at this

/-- The `SharedSubtype-FnPtr` case of `SharedSubtype.substDecl`. -/
private theorem SharedSubtype.substDecl_fnPtr {D : DeclCtx} {Δ Δ_d : TyVarCtx} (hD : D.WellFormed)
    {Γ_d : LftCtx} {n : Nat} {C C' : List LftVarConstraint}
    {τs τs' : List Value} {τ τ' : Value} {βs : List Lifetime}
    (hlen : τs.length = τs'.length)
    (hfr : Fresh n βs (Γ_d.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
      (Value.fnPtr n C' τs' τ').allLifetimes))
    (hsat : (Γ_d.extend βs (LftVarConstraint.openFree (βs.map some) C')).SatisfiesList
      (LftVarConstraint.openFree (βs.map some) C))
    (ihargs : ∀ k (hk : k < τs.length) (T_d : TypeDecl) (αs : List (Option Lifetime))
      (ρs : List Value) (Γ : LftCtx),
      SubstOk D Δ Δ_d T_d αs ρs (Γ_d.extend βs (LftVarConstraint.openFree (βs.map some) C')) Γ →
      (τs'[k].openBody (βs.map some)).WellFormed D Δ_d →
      (τs[k].openBody (βs.map some)).WellFormed D Δ_d →
      SharedSubtype D Δ Γ
        ((τs'[k].openBody (βs.map some)).substDecl T_d (αs.map LftVar.ofOpt) ρs)
        ((τs[k].openBody (βs.map some)).substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (ihret : ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LftCtx),
      SubstOk D Δ Δ_d T_d αs ρs (Γ_d.extend βs (LftVarConstraint.openFree (βs.map some) C')) Γ →
      (τ.openBody (βs.map some)).WellFormed D Δ_d →
      (τ'.openBody (βs.map some)).WellFormed D Δ_d →
      SharedSubtype D Δ Γ
        ((τ.openBody (βs.map some)).substDecl T_d (αs.map LftVar.ofOpt) ρs)
        ((τ'.openBody (βs.map some)).substDecl T_d (αs.map LftVar.ofOpt) ρs))
    {T_d : TypeDecl} {αs : List (Option Lifetime)} {ρs : List Value} {Γ : LftCtx}
    (hΓ : SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ)
    (h₀ : (Value.fnPtr n C τs τ).WellFormed D Δ_d)
    (h₁ : (Value.fnPtr n C' τs' τ').WellFormed D Δ_d) :
    SharedSubtype D Δ Γ
      ((Value.fnPtr n C τs τ).substDecl T_d (αs.map LftVar.ofOpt) ρs)
      ((Value.fnPtr n C' τs' τ').substDecl T_d (αs.map LftVar.ofOpt) ρs) := by
  have hρ0 : ρs.map (Value.shiftLft 0) = ρs := by
    conv_rhs => rw [← List.map_id ρs]
    exact List.map_congr_left fun v hv =>
      Value.shiftLft_of_LC v [] 0 (Value.WellFormed.closed v (hΓ.args v hv)) (by simp)
  obtain ⟨γs, hγ, hγΓ, hγα, hγρ⟩ := fnPtr_substDecl_setup (n := n) hΓ
    (((Value.fnPtr n C τs τ).substDecl T_d (αs.map LftVar.ofOpt) ρs).allLifetimes ∪
      ((Value.fnPtr n C' τs' τ').substDecl T_d (αs.map LftVar.ofOpt) ρs).allLifetimes)
  have hlenγ : γs.length = βs.length := hγ.1.trans hfr.1.symm
  have hnd : βs.Nodup := hfr.2.1
  have hβΓ : ∀ β ∈ βs, β ∉ Γ_d.live := fun β hb hm =>
    hfr.not_mem hb (by
      have := LftCtx.live_sub_lifetimes Γ_d β hm
      simp only [Finset.mem_union]; tauto)
  have hβ₀ : ∀ β ∈ βs, β ∉ (Value.fnPtr n C τs τ).allLifetimes := fun β hb hm =>
    hfr.not_mem hb (by simp only [Finset.mem_union]; tauto)
  have hβ₁ : ∀ β ∈ βs, β ∉ (Value.fnPtr n C' τs' τ').allLifetimes := fun β hb hm =>
    hfr.not_mem hb (by simp only [Finset.mem_union]; tauto)
  obtain ⟨hCv₀, hτsv₀, hτv₀⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C)
    (τs := τs) (τ := τ)
  obtain ⟨hCv₁, hτsv₁, hτv₁⟩ := Value.allLifetimes_fnPtr_components (n := n) (C := C')
    (τs := τs') (τ := τ')
  have hC₀ : ∀ β ∈ βs, β ∉ LftVarConstraint.lifetimes C := fun β hb hm => hβ₀ β hb (hCv₀ β hm)
  have hC₁ : ∀ β ∈ βs, β ∉ LftVarConstraint.lifetimes C' := fun β hb hm => hβ₁ β hb (hCv₁ β hm)
  obtain ⟨hcl₀, hw₀s, hw₀⟩ := Value.WellFormed.fnPtr_at hD h₀ hfr.1
  obtain ⟨hcl₁, hw₁s, hw₁⟩ := Value.WellFormed.fnPtr_at hD h₁ hfr.1
  have hS := hΓ.prepend hnd hlenγ hβΓ hγΓ hγα hγρ (LftVarConstraint.openFree (βs.map some) C')
  have hfr' : Fresh n γs (Γ.lifetimes ∪
      ((Value.fnPtr n C τs τ).substDecl T_d (αs.map LftVar.ofOpt) ρs).allLifetimes ∪
      ((Value.fnPtr n C' τs' τ').substDecl T_d (αs.map LftVar.ofOpt) ρs).allLifetimes) :=
    hγ.mono fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto
  simp only [Value.substDecl] at hfr' ⊢
  refine SharedSubtype.fnPtr rfl rfl (by simpa using hlen) hfr'
    (LftVarConstraint.closed_openBody_substConstraints_prepend hnd hlenγ hC₁ hcl₁ αs)
    (by rw [LftVarConstraint.openFree_substConstraints_prepend hnd hlenγ hC₁ hcl₁ αs])
    (LftVarConstraint.closed_openBody_substConstraints_prepend hnd hlenγ hC₀ hcl₀ αs) ?_
    (fun k hk => ?_) ?_
  · rw [LftVarConstraint.openFree_substConstraints_prepend hnd hlenγ hC₀ hcl₀ αs]
    intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    exact hS.lft.1 (hsat c₀ hc₀)
  · have hk' : k < τs.length := by simpa using hk
    have hk₁ : k < τs'.length := by omega
    simp only [List.getElem_map]
    rw [Value.substDecl_openBody_prepend hnd hlenγ
        (fun β hb hm => hβ₁ β hb (hτsv₁ _ (List.getElem_mem hk₁) β hm)) αs hρ0,
      Value.substDecl_openBody_prepend hnd hlenγ
        (fun β hb hm => hβ₀ β hb (hτsv₀ _ (List.getElem_mem hk') β hm)) αs hρ0]
    exact ihargs k hk' _ _ _ _ hS (hw₁s _ (List.getElem_mem hk₁)) (hw₀s _ (List.getElem_mem hk'))
  · rw [Value.substDecl_openBody_prepend hnd hlenγ (fun β hb hm => hβ₀ β hb (hτv₀ β hm)) αs hρ0,
      Value.substDecl_openBody_prepend hnd hlenγ (fun β hb hm => hβ₁ β hb (hτv₁ β hm)) αs hρ0]
    exact ihret _ _ _ _ hS hw₀ hw₁


/-- The minor premises shared by the two eliminations of `substDecl` below.

    `Subtype`, `SubtypeV` and `Forgettable` form one mutual family, so their
    recursors take the *same* minor premises but each returns only its own
    motive. Transporting a `Subtype` and transporting a `Forgettable` through a
    declaration's instantiation therefore need identical case analyses; this
    macro holds them once so the two theorems below can each apply their own
    recursor without duplicating ~250 lines of proof. -/
local syntax "substDeclCases" : tactic

/-- Well-formedness of a component of the endpoints `hw₀`/`hw₁` of the current case. -/
local syntax "wf_sub" : tactic

set_option hygiene false in
public meta section
macro_rules
  | `(tactic| wf_sub) => `(tactic| (
      try simp only [Value.WellFormed.tuple_iff, Value.WellFormed.mutBorrow_iff,
        Value.WellFormed.shrBorrow_iff, Value.WellFormed.mutLoan_iff,
        Value.WellFormed.shrLoan_iff, Value.WellFormed.resLoan_iff,
        Value.WellFormed.resBorrow_iff, Value.WellFormed.box_iff, Value.WellFormed.bot_iff,
        Value.WellFormed.ifThenElse_iff, Value.WellFormed.adt_iff,
        Value.WellFormed.cons_iff] at *
      try casesm* _ ∧ _
      try and_intros
      all_goals (first
        | solve_by_elim [List.getElem_mem, Compat.symm]
        | fail "wf_sub: could not prove the well-formedness of a component")))
end

set_option hygiene false in
public meta section
macro_rules
  | `(tactic| substDeclCases) => `(tactic| (
      case literalValue =>
          intros; rename_i he₀ he₁ T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst he₀; subst he₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Literal.Val.toType]
          exact .literalValue rfl rfl
      case symbolicElim =>
          intros; subst_vars
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          exact .symbolicElim rfl rfl
      case symbolicSubtype =>
          intros; rename_i he₀ he₁ hs ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst he₀; subst he₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          exact .symbolicSubtype rfl rfl
            (by simpa only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt] using ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
      case ifThenElse =>
          intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst he₀; subst he₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          exact .ifThenElse rfl rfl (ih₀ T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)) (ih₁ T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
      case fSymbolic =>
          intros; subst_vars
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          exact .symbolic rfl
      case fIfThenElse =>
          intros; rename_i he hs₀ hs₁ ih₀ ih₁ T_d αs ρs Γ hΓ h₀
          have hw₀ := h₀
          replace h₀ := hw₀.arityOk
          subst he
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          exact .ifThenElse rfl (ih₀ T_d αs ρs Γ hΓ (by wf_sub)) (ih₁ T_d αs ρs Γ hΓ (by wf_sub))
      case resLoan =>
          intros; rename_i he₀ he₁ hα hβ _ _ _ ihp ihc ihf T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst he₀; subst he₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ h₁ ⊢
          have hp := ihp T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
          have hc := ihc T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
          rw [Finset.image_empty] at hp
          exact .resLoan rfl rfl (hΓ.lft.1 hα) (hΓ.lft.1 hβ) hp
            (hc.change_alpha (LftSet.filterLe_image hΓ.lft.1))
            (ihf T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
      case resBorrow =>
          intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst he₀; subst he₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ h₁ ⊢
          have hp := ihp T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
          have hf := ihf T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
          rw [Finset.image_empty] at hf
          exact .resBorrow rfl rfl (hΓ.lft.1 hα) (hΓ.lft.1 hβ)
            (hp.change_alpha (LftSet.filterLe_image hΓ.lft.1)) hf
      case resLoanActivate =>
          intros; rename_i he₀ he₁ hd hcf _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst he₀; subst he₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          apply Subtype.resLoanActivate rfl rfl (hΓ.lft.2 hd)
            (Compat.substDecl hD hΓ.len hΓ.args hcf (by wf_sub) (by wf_sub))
          simpa only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Finset.image_empty] using
            ih T_d αs ρs Γ hΓ (by wf_sub)
      case resBorrowActivate =>
          intros; rename_i he₀ he₁ hd T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst he₀; subst he₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          exact .resBorrowActivate rfl rfl (hΓ.lft.2 hd)
      case resLoanDeadRight =>
          intros; rename_i he₀ he₁ hd hpc hcf T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst he₀; subst he₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          exact .resLoanDeadRight rfl rfl (hΓ.lft.2 hd)
            (Compat.substDecl hD hΓ.len hΓ.args hpc (by wf_sub) (by wf_sub)) (Compat.substDecl hD hΓ.len hΓ.args hcf (by wf_sub) (by wf_sub))
      case resBorrowRight =>
          intros; rename_i he₀ he₁ _ _ _ _ _ _ _
          subst he₀; subst he₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          exact .resBorrowRight rfl rfl
      case fResLoan =>
          intros; rename_i hv _ _ ihc ihf T_d αs ρs Γ hΓ h₀
          have hw₀ := h₀
          replace h₀ := hw₀.arityOk
          subst hv
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          apply Forgettable.resLoan rfl
          · simpa only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt] using ihc T_d αs ρs Γ hΓ (by wf_sub)
          · simpa only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt] using ihf T_d αs ρs Γ hΓ (by wf_sub)
      case fResBorrow =>
          intros; rename_i hv _ ih T_d αs ρs Γ hΓ h₀
          have hw₀ := h₀
          replace h₀ := hw₀.arityOk
          subst hv
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          apply Forgettable.resBorrow rfl
          simpa only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt] using ih T_d αs ρs Γ hΓ (by wf_sub)
      case refl =>
          intros; rename_i he₀ _ _ _ _ _ _ _
          exact .refl (by rw [he₀])
      case transRule =>
          /- The middle value's arity invariant comes from the first premise. -/
          intros; rename_i hs₀ _ ih₀ ih₁ T_d αs ρs Γ hΓ h₀ h₂
          have hw₀ := h₀; have hw₁ := h₂
          replace h₀ := hw₀.arityOk; replace h₂ := hw₁.arityOk
          have hwm := (hs₀.wellFormed_iff hD).mp hw₀
          exact .transRule (ih₀ T_d αs ρs Γ hΓ hw₀ hwm) (ih₁ T_d αs ρs Γ hΓ hwm hw₁)
      case mutBorrow =>
          intros; rename_i hv₀ hv₁ hge _ _ ihp ihc T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ h₁ ⊢
          /- The promise sits at `∅`, which is fixed by the renaming; the
             current value's filtered index travels along it. -/
          have hsp := ihp T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
          have hsc := ihc T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
          rw [Finset.image_empty] at hsp
          exact .mutBorrow rfl rfl (hΓ.lft.1 hge) hsp
            (hsc.change_alpha (LftSet.filterLe_image hΓ.lft.1))
      case shrBorrow =>
          intros; rename_i hv₀ hv₁ hge _ ihs T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ h₁ ⊢
          exact .shrBorrow rfl rfl (hΓ.lft.1 hge) (ihs T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
      case mutLoan =>
          intros; rename_i hv₀ hv₁ hle _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ h₁ ⊢
          exact .mutLoan rfl rfl (hΓ.lft.1 hle) (ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
      case shrLoan =>
          intros; rename_i hv₀ hv₁ hle _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ h₁ ⊢
          /- The premise sits at `insert β Α`, and the renaming distributes over
             `insert`, which is exactly the index the rebuilt rule needs. -/
          have hin := ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
          rw [Finset.image_insert] at hin
          exact .shrLoan rfl rfl (hΓ.lft.1 hle) hin
      case shrLoanSubsumed =>
          intros; rename_i hv₀ hv₁ hmem hle _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ ⊢
          exact .shrLoanSubsumed rfl rfl (Finset.mem_image_of_mem _ hmem)
            (hΓ.lft.1 hle) (ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
      case box =>
          intros; rename_i hv₀ hv₁ _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ h₁ ⊢
          exact .box rfl rfl (ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
      case tuple =>
          intros; rename_i hv₀ hv₁ hlen _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ h₁ ⊢
          refine .tuple rfl rfl (by simpa using hlen) (fun i hi => ?_)
          simp only [List.length_map] at hi
          simp only [List.getElem_map]
          exact ih i hi T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
      case bot =>
          intros; rename_i hv₀ hv₁ _ hcp ihf T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          exact .bot rfl rfl (ihf T_d αs ρs Γ hΓ (by wf_sub)) (Compat.substDecl hD hΓ.len hΓ.args hcp (by wf_sub) (by wf_sub))
      case mutLoanDeadLeft =>
          intros; rename_i hv₀ hv₁ hdead _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ ⊢
          exact .mutLoanDeadLeft rfl rfl (hΓ.lft.2 hdead) (ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
      case shrLoanDeadLeft =>
          intros; rename_i hv₀ hv₁ hdead _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ ⊢
          exact .shrLoanDeadLeft rfl rfl (hΓ.lft.2 hdead) (ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
      case mutLoanRight =>
          intros; rename_i hv₀ hv₁ _ _ ihsub ihf T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₁ ⊢
          exact .mutLoanRight rfl rfl (ihsub T_d αs ρs _ (hΓ.kill _) (by wf_sub) (by wf_sub)) (ihf T_d αs ρs Γ hΓ (by wf_sub))
      case mutLoanSame =>
          intros; rename_i hv₀ hv₁ _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₁ ⊢
          exact .mutLoanSame rfl rfl (ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
      case shrLoanRight =>
          intros; rename_i hv₀ hv₁ _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₁ ⊢
          have hin := ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
          rw [Finset.image_insert] at hin
          exact .shrLoanRight rfl rfl hin
      case adt =>
          intros; rename_i hv₀ hv₁ hd hlenα hcomp hlenτ _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ h₁ ⊢
          obtain ⟨_, _, _, h₀⟩ := h₀
          obtain ⟨_, _, _, h₁⟩ := h₁
          refine .adt rfl rfl hd (by simpa using hlenα) (fun i hi => ?_)
            (by simpa using hlenτ) (fun j hj => ?_)
          · simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact LftComp.substDecl hΓ.lft (hcomp i hi)
          · simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact ih j hj T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
      case cons =>
          intros; rename_i hv₀ hv₁ hlenτ hcompat hlenυ _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ h₁ ⊢
          obtain ⟨T_d₀, hd₀, hlen₀, hτ₀, hυ₀⟩ := h₀
          obtain ⟨T_d₁, hd₁, hlen₁, hτ₁, hυ₁⟩ := h₁
          refine .cons rfl rfl (by simpa using hlenτ) ?_
            (by simpa using hlenυ) (fun k hk => ?_)
          · intro j hj
            simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact Compat.substDecl hD hΓ.len hΓ.args (hcompat j hj) (by wf_sub) (by wf_sub)
          · simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact ih k hk T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
      case consAdt =>
          intros; rename_i τf hv₀ hv₁ hd hlenα hlenτ hcompat hn hτf hlenυ _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ h₁ ⊢
          obtain ⟨T_d₀, hd₀, hlen₀, hτ₀, hυ₀⟩ := h₀
          obtain ⟨T_d₁, hd₁, hlen₁, hτ₁⟩ := h₁
          obtain rfl := hd₁.unique hd
          have harity : Values.ArityOk D τf := by
            rw [← hτf]; exact TypeDecl.fieldTypes_arityOk hD hd hτ₁
          have hwτf : ∀ k (hk : k < τf.length), τf[k].WellFormed D Δ_d := by
            subst hτf; exact TypeDecl.fieldTypes_wellFormed hD hd hw₁
          have hsub := le_of_eq hlen₁
          refine .consAdt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ)
            ?_ hn rfl ?_ ?_
          · intro j hj
            simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact Compat.substDecl hD hΓ.len hΓ.args (hcompat j hj) (by wf_sub) (by wf_sub)
          · rw [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf]
            simpa using hlenυ
          · intro k hk
            simp only [List.length_map] at hk
            simp only [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf, List.getElem_map]
            exact ih k hk T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
      case adtStruct =>
          intros; rename_i τf hv₀ hv₁ hd hlenα hone hlenτ hcompat hτf hlenυ _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ h₁ ⊢
          obtain ⟨T_d₀, hd₀, hlen₀, hτ₀⟩ := h₀
          obtain ⟨T_d₁, hd₁, hlen₁, hτ₁, hυ₁⟩ := h₁
          obtain rfl := hd₀.unique hd
          have harity : Values.ArityOk D τf := by
            rw [← hτf]; exact TypeDecl.fieldTypes_arityOk hD hd hτ₀
          have hwτf : ∀ k (hk : k < τf.length), τf[k].WellFormed D Δ_d := by
            subst hτf; exact TypeDecl.fieldTypes_wellFormed hD hd hw₀
          have hsub := le_of_eq hlen₀
          refine .adtStruct rfl rfl hd (by simpa using hlenα) hone
            (by simpa using hlenτ) ?_ rfl ?_ ?_
          · intro j hj
            simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact Compat.substDecl hD hΓ.len hΓ.args (hcompat j hj) (by wf_sub) (by wf_sub)
          · rw [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf]
            simpa using hlenυ
          · intro k hk
            simp only [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf,
              List.length_map] at hk
            simp only [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf, List.getElem_map]
            exact ih k hk T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
      case covariant =>
          intros; rename_i _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          /- `SubtypeV`'s premises sit at `∅`, which the renaming fixes. -/
          have hs := ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
          rw [Finset.image_empty] at hs
          exact .covariant hs
      case contravariant =>
          intros; rename_i _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          have hs := ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
          rw [Finset.image_empty] at hs
          exact .contravariant hs
      case invariant =>
          intros; rename_i _ _ ih₀ ih₁ T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          have hs₀ := ih₀ T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
          have hs₁ := ih₁ T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
          rw [Finset.image_empty] at hs₀ hs₁
          exact .invariant hs₀ hs₁
      case fVar =>
          intros; rename_i _ ins _ nm hv htv T_d αs ρs Γ hΓ h₀
          have hw₀ := h₀
          replace h₀ := hw₀.arityOk
          subst hv
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          /- The simulation supplies the type argument at `∅`; forgettability is
             monotone in the index, so it reads at the image index too. -/
          exact (hΓ.var nm htv).change_indices.of_empty_alpha
      case fBox =>
          intros; rename_i hv _ ih T_d αs ρs Γ hΓ h₀
          have hw₀ := h₀
          replace h₀ := hw₀.arityOk
          subst hv
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ ⊢
          exact .box rfl (ih T_d αs ρs Γ hΓ (by wf_sub))
      case fTuple =>
          intros; rename_i hv _ ih T_d αs ρs Γ hΓ h₀
          have hw₀ := h₀
          replace h₀ := hw₀.arityOk
          subst hv
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ ⊢
          refine .tuple rfl (fun i hi => ?_)
          simp only [List.length_map] at hi
          simp only [List.getElem_map]
          exact ih i hi T_d αs ρs Γ hΓ (by wf_sub)
      case fLit =>
          intros; rename_i hv T_d αs ρs Γ hΓ h₀
          have hw₀ := h₀
          replace h₀ := hw₀.arityOk
          subst hv
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          exact .lit rfl
      case fMutBorrow =>
          intros; rename_i hv _ _ ihsub ihf T_d αs ρs Γ hΓ h₀
          have hw₀ := h₀
          replace h₀ := hw₀.arityOk
          subst hv
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ ⊢
          /- Both premises sit at `∅`, which the renaming fixes. -/
          have hsub := ihsub T_d αs ρs _ (hΓ.kill _) (by wf_sub) (by wf_sub)
          have hfc := ihf T_d αs ρs Γ hΓ (by wf_sub)
          rw [Finset.image_empty] at hsub hfc
          exact .mutBorrow rfl hsub hfc
      case fShrBorrow =>
          intros; rename_i hv T_d αs ρs Γ hΓ h₀
          have hw₀ := h₀
          replace h₀ := hw₀.arityOk
          subst hv
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          exact .shrBorrow rfl
      case fMutLoan =>
          intros; rename_i hv _ hcond ih T_d αs ρs Γ hΓ h₀
          have hw₀ := h₀
          replace h₀ := hw₀.arityOk
          subst hv
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ ⊢
          exact .mutLoan rfl (ih T_d αs ρs Γ hΓ (by wf_sub)) (hcond.imp id (fun hd => hΓ.lft.2 hd))
      case fShrLoan =>
          intros; rename_i hv _ hcond ih T_d αs ρs Γ hΓ h₀
          have hw₀ := h₀
          replace h₀ := hw₀.arityOk
          subst hv
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ ⊢
          /- The subsuming loan of the third disjunct is renamed along with the
             index, so `Finset.mem_image_of_mem` names its instantiation. -/
          exact .shrLoan rfl (ih T_d αs ρs Γ hΓ (by wf_sub)) (hcond.imp id (fun hc => hc.imp
            (fun hd => hΓ.lft.2 hd)
            (fun ⟨γ, hγ, hle⟩ => ⟨_, Finset.mem_image_of_mem _ hγ, hΓ.lft.1 hle⟩)))
      case fAdt =>
          intros; rename_i hv hd hlenα hlenτ hlftE _ ih T_d αs ρs Γ hΓ h₀
          have hw₀ := h₀
          replace h₀ := hw₀.arityOk
          subst hv
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ ⊢
          obtain ⟨_, _, _, h₀⟩ := h₀
          refine .adt rfl hd (by simpa only [List.length_map] using hlenα)
            (by simpa only [List.length_map] using hlenτ) ?_
            (fun j hj hcj => ?_)
          · obtain ⟨T_dβ, hdβ, βs', hlenβ, hcompβ, hconsβ⟩ := hlftE
            refine ⟨T_dβ, hdβ,
              βs'.map (·.bind (T_d.lftArg αs)),
              by simpa only [List.length_map], fun i hi => ?_, fun c hc => ?_⟩
            · simp only [List.length_map] at hi
              simpa only [List.getElem_map] using
                LftComp.substDecl hΓ.lft (hcompβ i hi)
            · have hle := hΓ.lft.1 (hconsβ c hc)
              simpa only [TypeDecl.lftArg_map
                (f := (·.bind (T_d.lftArg αs))) rfl] using hle
          · simp only [List.length_map] at hj
            simp only [List.getElem_map]
            /- `Forgettable-Adt`'s clause premises sit at `∅`. -/
            have hfj := ih j hj hcj T_d αs ρs Γ hΓ (by wf_sub)
            rw [Finset.image_empty] at hfj
            exact hfj
      case fCons =>
          intros; rename_i hv hd hlenτ hn hlenυ _ ih T_d αs ρs Γ hΓ h₀
          have hw₀ := h₀
          replace h₀ := hw₀.arityOk
          subst hv
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ ⊢
          obtain ⟨_, _, _, _, h₀⟩ := h₀
          refine .cons rfl hd (by simpa only [List.length_map] using hlenτ) hn
            (by simpa only [List.length_map] using hlenυ) (fun k hk => ?_)
          simp only [List.length_map] at hk
          simp only [List.getElem_map]
          exact ih k hk T_d αs ρs Γ hΓ (by wf_sub)
      case fStruct =>
          intros; rename_i τf hv hd hlenα hlenτ hone hτf _ ih T_d αs ρs Γ hΓ h₀
          have hw₀ := h₀
          replace h₀ := hw₀.arityOk
          subst hv; subst hτf
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ ⊢
          obtain ⟨T_d₀, hd₀, hlen₀, hτ₀⟩ := h₀
          obtain rfl := hd₀.unique hd
          refine .struct rfl hd (by simpa only [List.length_map] using hlenα)
            (by simpa only [List.length_map] using hlenτ) hone
            (TypeDecl.fieldTypes_substDecl hD hd (le_of_eq hlen₀)).symm
            (fun k hk => ?_)
          simp only [List.length_map] at hk
          simp only [List.getElem_map]
          exact ih k hk T_d αs ρs Γ hΓ
            (TypeDecl.fieldTypes_wellFormed_of_args hD hd hlen₀
              (Value.WellFormed.adt_iff.mp hw₀).2.1 k hk)
      case fBot =>
          intros; rename_i hv T_d αs ρs Γ hΓ h₀
          have hw₀ := h₀
          replace h₀ := hw₀.arityOk
          subst hv
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          exact .bot rfl
      case fnPtr =>
          intros; rename_i he₀ he₁ hlen hfr _ hΓ' _ hsat _ _ ihargs ihret T_d αs ρs Γ hΓ h₀ h₁
          subst he₀ he₁ hΓ'
          exact Subtype.substDecl_fnPtr hD hlen hfr hsat ihargs ihret hΓ h₀ h₁
      case fFnPtr =>
          intros; rename_i hv T_d αs ρs Γ hΓ h₀
          have hw₀ := h₀
          replace h₀ := hw₀.arityOk
          subst hv
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          exact .fnPtr rfl
      case sLiteralValue =>
          intros; rename_i he₀ he₁ T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst he₀; subst he₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Literal.Val.toType]
          exact .literalValue rfl rfl
      case sSymbolicElim =>
          intros; subst_vars
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          exact .symbolicElim rfl rfl
      case sSymbolicSubtype =>
          intros; rename_i he₀ he₁ hs ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst he₀; subst he₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          exact .symbolicSubtype rfl rfl
            (by simpa only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt] using ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
      case sIfThenElse =>
          intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst he₀; subst he₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          exact .ifThenElse rfl rfl
            (ih₀ T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)) (ih₁ T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
      case sResLoan =>
          intros; rename_i he₀ he₁ hα hβ hp _ _ ihc ihf T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst he₀; subst he₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ h₁ ⊢
          exact .resLoan rfl rfl (hΓ.lft.1 hα) (hΓ.lft.1 hβ) (Compat.substDecl hD hΓ.len hΓ.args hp (by wf_sub) (by wf_sub))
            (ihc T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)) (ihf T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
      case sResBorrow =>
          intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst he₀; subst he₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ h₁ ⊢
          exact .resBorrow rfl rfl (hΓ.lft.1 hα) (hΓ.lft.1 hβ)
            (ihp T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)) (ihf T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
      case sResLoanActivate =>
          intros; rename_i he₀ he₁ hd hpc hcf T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst he₀; subst he₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          exact .resLoanActivate rfl rfl (hΓ.lft.2 hd)
            (Compat.substDecl hD hΓ.len hΓ.args hpc (by wf_sub) (by wf_sub)) (Compat.substDecl hD hΓ.len hΓ.args hcf (by wf_sub) (by wf_sub))
      case sResBorrowActivate =>
          intros; rename_i he₀ he₁ hd T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst he₀; subst he₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          exact .resBorrowActivate rfl rfl (hΓ.lft.2 hd)
      case sResLoanDeadRight =>
          intros; rename_i he₀ he₁ hd hpc hcf T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst he₀; subst he₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          exact .resLoanDeadRight rfl rfl (hΓ.lft.2 hd)
            (Compat.substDecl hD hΓ.len hΓ.args hpc (by wf_sub) (by wf_sub)) (Compat.substDecl hD hΓ.len hΓ.args hcf (by wf_sub) (by wf_sub))
      case sResBorrowRight =>
          intros; rename_i he₀ he₁ _ _ _ _ _ _ _
          subst he₀; subst he₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          exact .resBorrowRight rfl rfl
      case sRefl =>
          intros; rename_i heq _ _ _ _ _ _ _
          exact .refl (by rw [heq])
      case sTransRule =>
          intro Γ_d w₀ wₘ w₁ hs₀ hs₁ ih₀ ih₁ T_d αs ρs Γ hΓ hw₀ hw₂
          have hwm := (hs₀.wellFormed_iff hD).mp hw₀
          exact .transRule (ih₀ T_d αs ρs Γ hΓ hw₀ hwm) (ih₁ T_d αs ρs Γ hΓ hwm hw₂)
      case sMutBorrow =>
          intros; rename_i hv₀ hv₁ hge _ _ ihp ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ h₁ ⊢
          exact .mutBorrow rfl rfl (hΓ.lft.1 hge) (ihp T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
            (ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
      case sShrBorrow =>
          intros; rename_i hv₀ hv₁ hge _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ h₁ ⊢
          exact .shrBorrow rfl rfl (hΓ.lft.1 hge) (ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
      case sMutLoan =>
          intros; rename_i hv₀ hv₁ hle _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ h₁ ⊢
          exact .mutLoan rfl rfl (hΓ.lft.1 hle) (ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
      case sShrLoan =>
          intros; rename_i hv₀ hv₁ _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ h₁ ⊢
          exact .shrLoan rfl rfl (ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
      case sBox =>
          intros; rename_i hv₀ hv₁ _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ h₁ ⊢
          exact .box rfl rfl (ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
      case sTuple =>
          intros; rename_i hv₀ hv₁ hlen _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ h₁ ⊢
          refine .tuple rfl rfl (by simpa using hlen) (fun i hi => ?_)
          simp only [List.length_map] at hi
          simp only [List.getElem_map]
          exact ih i hi T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
      case sBot =>
          intros; rename_i hv₀ hv₁ hcp T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          exact .bot rfl rfl (Compat.substDecl hD hΓ.len hΓ.args hcp (by wf_sub) (by wf_sub))
      case sMutLoanDeadLeft =>
          intros; rename_i hv₀ hv₁ hdead _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ ⊢
          exact .mutLoanDeadLeft rfl rfl (hΓ.lft.2 hdead) (ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
      case sShrLoanLeft =>
          intros; rename_i hv₀ hv₁ _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ ⊢
          exact .shrLoanLeft rfl rfl (ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
      case sMutLoanRight =>
          intros; rename_i hv₀ hv₁ _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₁ ⊢
          exact .mutLoanRight rfl rfl (ih T_d αs ρs _ (hΓ.kill _) (by wf_sub) (by wf_sub))
      case sShrLoanRight =>
          intros; rename_i hv₀ hv₁ _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₁ ⊢
          exact .shrLoanRight rfl rfl (ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
      case sAdt =>
          intros; rename_i hv₀ hv₁ hd hlenα hcomp hlenτ _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ h₁ ⊢
          obtain ⟨_, _, _, h₀⟩ := h₀
          obtain ⟨_, _, _, h₁⟩ := h₁
          refine .adt rfl rfl hd (by simpa using hlenα) (fun i hi => ?_)
            (by simpa using hlenτ) (fun j hj => ?_)
          · simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact LftComp.substDecl hΓ.lft (hcomp i hi)
          · simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact ih j hj T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
      case sCons =>
          intros; rename_i hv₀ hv₁ hlenτ hcompat hlenυ _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ h₁ ⊢
          obtain ⟨T_d₀, hd₀, hlen₀, hτ₀, hυ₀⟩ := h₀
          obtain ⟨T_d₁, hd₁, hlen₁, hτ₁, hυ₁⟩ := h₁
          refine .cons rfl rfl (by simpa using hlenτ) ?_
            (by simpa using hlenυ) (fun k hk => ?_)
          · intro j hj
            simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact Compat.substDecl hD hΓ.len hΓ.args (hcompat j hj) (by wf_sub) (by wf_sub)
          · simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact ih k hk T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
      case sConsAdt =>
          intros; rename_i τf hv₀ hv₁ hd hlenα hlenτ hcompat hn hτf hlenυ _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ h₁ ⊢
          obtain ⟨T_d₀, hd₀, hlen₀, hτ₀, hυ₀⟩ := h₀
          obtain ⟨T_d₁, hd₁, hlen₁, hτ₁⟩ := h₁
          obtain rfl := hd₁.unique hd
          have harity : Values.ArityOk D τf := by
            rw [← hτf]; exact TypeDecl.fieldTypes_arityOk hD hd hτ₁
          have hwτf : ∀ k (hk : k < τf.length), τf[k].WellFormed D Δ_d := by
            subst hτf; exact TypeDecl.fieldTypes_wellFormed hD hd hw₁
          have hsub := le_of_eq hlen₁
          refine .consAdt rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ)
            ?_ hn rfl ?_ ?_
          · intro j hj
            simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact Compat.substDecl hD hΓ.len hΓ.args (hcompat j hj) (by wf_sub) (by wf_sub)
          · rw [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf]
            simpa using hlenυ
          · intro k hk
            simp only [List.length_map] at hk
            simp only [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf, List.getElem_map]
            exact ih k hk T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
      case sAdtStruct =>
          intros; rename_i τf hv₀ hv₁ hd hlenα hone hlenτ hcompat hτf hlenυ _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Value.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Value.ArityOk] at h₀ h₁ ⊢
          obtain ⟨T_d₀, hd₀, hlen₀, hτ₀⟩ := h₀
          obtain ⟨T_d₁, hd₁, hlen₁, hτ₁, hυ₁⟩ := h₁
          obtain rfl := hd₀.unique hd
          have harity : Values.ArityOk D τf := by
            rw [← hτf]; exact TypeDecl.fieldTypes_arityOk hD hd hτ₀
          have hwτf : ∀ k (hk : k < τf.length), τf[k].WellFormed D Δ_d := by
            subst hτf; exact TypeDecl.fieldTypes_wellFormed hD hd hw₀
          have hsub := le_of_eq hlen₀
          refine .adtStruct rfl rfl hd (by simpa using hlenα) hone
            (by simpa using hlenτ) ?_ rfl ?_ ?_
          · intro j hj
            simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact Compat.substDecl hD hΓ.len hΓ.args (hcompat j hj) (by wf_sub) (by wf_sub)
          · rw [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf]
            simpa using hlenυ
          · intro k hk
            simp only [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf,
              List.length_map] at hk
            simp only [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf, List.getElem_map]
            exact ih k hk T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
      case sCovariant =>
          intros; rename_i _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          exact .covariant (ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
      case sContravariant =>
          intros; rename_i _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          exact .contravariant (ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
      case sInvariant =>
          intros; rename_i _ _ ih₀ ih₁ T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          exact .invariant (ih₀ T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)) (ih₁ T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
      case sFnPtr =>
          intros; rename_i he₀ he₁ hlen hfr _ hΓ' _ hsat _ _ ihargs ihret T_d αs ρs Γ hΓ h₀ h₁
          subst he₀ he₁ hΓ'
          exact SharedSubtype.substDecl_fnPtr hD hlen hfr hsat ihargs ihret hΓ h₀ h₁))
end

/-- **Shared subtyping is preserved by instantiating a declaration's binders.**

    The proof shares its case analysis (`substDeclCases`) with the regular
    theorem below, so it takes the same simulation `SubstOk`, and the
    conclusion lives at the target context `Δ`. -/
theorem SharedSubtype.substDecl {D : DeclCtx} {Δ Δ_d : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ρs : List Value}
    (hD : D.WellFormed)
    {Γ_d : LftCtx} {v₀ v₁ : Value}
    (h : SharedSubtype D Δ_d Γ_d v₀ v₁) :
    ∀ Γ : LftCtx, SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
      v₀.WellFormed D Δ_d → v₁.WellFormed D Δ_d →
      SharedSubtype D Δ Γ (v₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (v₁.substDecl T_d (αs.map LftVar.ofOpt) ρs) := by
  revert T_d αs ρs
  refine @SharedSubtype.rec D Δ_d
    (fun Γ_d w₀ w₁ _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LftCtx),
        SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.WellFormed D Δ_d → w₁.WellFormed D Δ_d →
        SharedSubtype D Δ Γ (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (fun Γ_d var w₀ w₁ _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LftCtx),
        SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.WellFormed D Δ_d → w₁.WellFormed D Δ_d →
        SharedSubtypeV D Δ Γ var (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (fun Γ_d Α_d w₀ w₁ _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LftCtx),
        SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.WellFormed D Δ_d → w₁.WellFormed D Δ_d →
        Subtype D Δ Γ (Α_d.image (·.bind (T_d.lftArg αs)))
          (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (fun Γ_d p w₀ w₁ _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LftCtx),
        SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.WellFormed D Δ_d → w₁.WellFormed D Δ_d →
        SubtypeV D Δ Γ p (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (fun Γ_d Α_d ins w _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LftCtx),
        SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ → w.WellFormed D Δ_d →
        Forgettable D Δ Γ (Α_d.image (·.bind (T_d.lftArg αs))) ins
          (w.substDecl T_d (αs.map LftVar.ofOpt) ρs))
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
    {αs : List (Option Lifetime)} {ρs : List Value} {Γ_d Γ : LftCtx}
    {v₀ v₁ : Value} (hD : D.WellFormed) (h : SharedSubtype D Δ_d Γ_d v₀ v₁)
    (hΓ : SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ) (h₀ : v₀.WellFormed D Δ_d) (h₁ : v₁.WellFormed D Δ_d) :
    SharedSubtype D Δ Γ (v₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (v₁.substDecl T_d (αs.map LftVar.ofOpt) ρs) :=
  SharedSubtype.substDecl hD h Γ hΓ h₀ h₁

/-- **Subtyping is preserved by instantiating a declaration's binders.**

    This is `motive_1` of the shared case analysis; `Forgettable.substDecl`
    below is `motive_3` of the very same one. -/
theorem Subtype.substDecl {D : DeclCtx} {Δ Δ_d : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ρs : List Value}
    (hD : D.WellFormed)
    {Γ_d : LftCtx} {Α_d : LftSet} {w₀ w₁ : Value}
    (h : Subtype D Δ_d Γ_d Α_d w₀ w₁) :
    ∀ Γ : LftCtx, SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
      w₀.WellFormed D Δ_d → w₁.WellFormed D Δ_d →
      Subtype D Δ Γ (Α_d.image (·.bind (T_d.lftArg αs)))
        (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs) := by
  revert T_d αs ρs
  refine @Subtype.rec D Δ_d
    (fun Γ_d w₀ w₁ _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LftCtx),
        SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.WellFormed D Δ_d → w₁.WellFormed D Δ_d →
        SharedSubtype D Δ Γ (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (fun Γ_d var w₀ w₁ _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LftCtx),
        SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.WellFormed D Δ_d → w₁.WellFormed D Δ_d →
        SharedSubtypeV D Δ Γ var (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (fun Γ_d Α_d w₀ w₁ _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LftCtx),
        SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.WellFormed D Δ_d → w₁.WellFormed D Δ_d →
        Subtype D Δ Γ (Α_d.image (·.bind (T_d.lftArg αs)))
          (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (fun Γ_d p w₀ w₁ _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LftCtx),
        SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.WellFormed D Δ_d → w₁.WellFormed D Δ_d →
        SubtypeV D Δ Γ p (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (fun Γ_d Α_d ins w _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LftCtx),
        SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ → w.WellFormed D Δ_d →
        Forgettable D Δ Γ (Α_d.image (·.bind (T_d.lftArg αs))) ins
          (w.substDecl T_d (αs.map LftVar.ofOpt) ρs))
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
    {αs : List (Option Lifetime)} {ρs : List Value}
    (hD : D.WellFormed)
    {Γ_d : LftCtx} {w₀ w₁ : Value}
    (h : Subtype D Δ_d Γ_d ∅ w₀ w₁) :
    ∀ Γ : LftCtx, SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
      w₀.WellFormed D Δ_d → w₁.WellFormed D Δ_d →
      Subtype D Δ Γ ∅ (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs) := by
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
    ∀ Γ : LftCtx, SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ → v.WellFormed D Δ_d →
      Forgettable D Δ Γ (Α_d.image (·.bind (T_d.lftArg αs))) inside
        (v.substDecl T_d (αs.map LftVar.ofOpt) ρs) := by
  revert T_d αs ρs
  refine @Forgettable.rec D Δ_d
    (fun Γ_d w₀ w₁ _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LftCtx),
        SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.WellFormed D Δ_d → w₁.WellFormed D Δ_d →
        SharedSubtype D Δ Γ (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (fun Γ_d var w₀ w₁ _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LftCtx),
        SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.WellFormed D Δ_d → w₁.WellFormed D Δ_d →
        SharedSubtypeV D Δ Γ var (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (fun Γ_d Α_d w₀ w₁ _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LftCtx),
        SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.WellFormed D Δ_d → w₁.WellFormed D Δ_d →
        Subtype D Δ Γ (Α_d.image (·.bind (T_d.lftArg αs)))
          (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (fun Γ_d p w₀ w₁ _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LftCtx),
        SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.WellFormed D Δ_d → w₁.WellFormed D Δ_d →
        SubtypeV D Δ Γ p (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (fun Γ_d Α_d ins w _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Value) (Γ : LftCtx),
        SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ → w.WellFormed D Δ_d →
        Forgettable D Δ Γ (Α_d.image (·.bind (T_d.lftArg αs))) ins
          (w.substDecl T_d (αs.map LftVar.ofOpt) ρs))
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
    {αs : List (Option Lifetime)} {ρs : List Value}
    (hD : D.WellFormed)
    {Γ_d : LftCtx} {inside : Bool} {v : Value}
    (h : Forgettable D Δ_d Γ_d ∅ inside v) :
    ∀ Γ : LftCtx, SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ → v.WellFormed D Δ_d →
      Forgettable D Δ Γ ∅ inside (v.substDecl T_d (αs.map LftVar.ofOpt) ρs) := by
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
    (lftDecl F).lftArg (F.toList.map (fun β => some (σ β))) α = some (σ α) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr ha)
  have hn : ((lftDecl F).lifetimes.map LftBinder.name).Nodup := by
    simpa [lftDecl, Function.comp_def] using Finset.nodup_toList F
  have hi' : i < (lftDecl F).lifetimes.length := by simpa [lftDecl] using hi
  have hl := TypeDecl.lftArg_getElem
    (αs := F.toList.map (fun β => some (σ β))) hn hi'
  simpa [lftDecl, List.getElem?_eq_getElem hi] using hl

theorem lftDecl_lftArg_none {L : Type} {F : Finset Lifetime}
    {αs : List (Option L)} {α : Lifetime} (ha : α ∉ F) :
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
    {αs : List (Option Lifetime)} {τs : List Value}
    (hd : D.HasTypeDecl T T_d)
    (hlen : τs.length = T_d.typeVars.length)
    (hargs : ∀ v ∈ τs, v.WellFormedL D Δ)
    (hτlc : ∀ v ∈ τs, v.ClosedIn [])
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
    (hD.1 T T_d hd).2.2.2.2.2.1 _ hctor f hf
  /- `AdtLftForgettable` only entails the declared constraints at a witness `αs'`
     the arguments may be weakened to, so forgettability is obtained there first
     and pulled back along the resulting subtyping. -/
  obtain ⟨T_dl, hdl, αs', hlenα, hcompα, hcons⟩ := hlft
  rw [hdl.unique hd] at hcompα hcons
  refine (Forgettable.substDeclTrans (Δ := Δ) hD
    (SubstHdrT.ofLft (τs := τs)
      ⟨hD, hlen.symm, hlen.symm, hargs, hargs, rfl,
        fun v hv => hτlc v hv, fun v hv => hτlc v hv⟩
      (TypeDecl.lftArg_bridge (hD.1 T T_d hd).1.2.2.2.1 hlenα hcompα))
    (Γ₀ := Γ) (Α₀ := ∅) (ins₀ := false) (g₀ := f.substDecl T_d (αs'.map LftVar.ofOpt) τs) ?_
    (Ctx.Le.refl Γ)
    ⟨(hD.1 T T_d hd).2.2.1 _ hctor f hf,
      (by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
        exact hD.wellFormedCtors hd _ hctor i hi),
      hD.ctor_noEmptyLifetime hd n hf,
      fun _ ha => ((hD.consistent hd).1 _ hctor f hf).1 ha⟩).1 Variance.le_refl rfl
  have hfw : f.WellFormed D T_d.tyVarCtx := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    exact Value.WellFormed.names_mono (Δ := T_d.boundTyVarCtx) (Δ' := T_d.tyVarCtx) (fun _ h => h) _
      (hD.wellFormedCtors hd _ hctor i hi)
  refine Forgettable.substDecl_empty (Δ := Δ) hD hdecl Γ
    ⟨LftSubstOk.of_entailed hcons, ?_, le_of_eq hlen.symm,
      fun v hv => (hargs v hv).toWF (hτlc v hv)⟩ hfw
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
