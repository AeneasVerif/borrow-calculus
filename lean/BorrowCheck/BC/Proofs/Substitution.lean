module

public import Mathlib.Data.Finset.Image
public import BorrowCheck.BC.FunDeclWellFormed
public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.HR.OpenPrelude
public import BorrowCheck.BC.Proofs.HR.DeclExtend
public import BorrowCheck.BC.Proofs.HR.DeclPrepend
public import BorrowCheck.BC.Proofs.Variance
public import BorrowCheck.BC.Proofs.SubtypeTransport
public import BorrowCheck.BC.Proofs.SubstDeclOpen
public import BorrowCheck.BC.Proofs.CompatClosed
public import BorrowCheck.BC.Proofs.Basic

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
    (h : TyVarMove T_d.tyVarCtxMove a) :
    ∃ i, ∃ _ : i < T_d.typeVars.length, (T_d.typeVars[i]).name = a := by
  simp only [TyVarMove, TypeDecl.tyVarCtxMove, TypeDecl.tyVarCtx, Set.mem_union,
    Set.mem_ofPred_eq] at h
  rcases h with ⟨i, hi, _, heq⟩ | ⟨i, hi, C, _, _, heq⟩
  · exact absurd heq (by simp)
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
  | refl heq => exact .reflOld (congrArg (·.bind (T_d.lftArg αs)) heq)
  | @assum a b hmem =>
      exact hlft ⟨a, b⟩ (List.mem_toFinset.mp hmem)
  | trans h₁ h₂ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd =>
      apply LftLe.deadLe
      cases hd with
      | @dead x hdeq hnot =>
          subst hdeq
          have hx : x ∉ T_d.boundLifetimes := hnot
          simp only [Option.bind_some, TypeDecl.lftArg_eq_none_of_not_bound (αs := αs) hx]
          exact (.emptyDead rfl)
      | emptyDead hdeq =>
          subst hdeq
          exact (.emptyDead rfl)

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
  | @dead x hdeq hlive =>
      subst hdeq
      have hx : x ∉ T_d.boundLifetimes := hlive
      simp only [Option.bind_some, TypeDecl.lftArg_eq_none_of_not_bound (αs := αs) hx]
      exact (LftDead.emptyDead rfl)
  | emptyDead hdeq =>
      subst hdeq
      exact (LftDead.emptyDead rfl)

/-- Killing a lifetime on both sides preserves the simulation. -/
theorem LftSubstOk.kill {T_d : TypeDecl} {αs : List (Option Lifetime)}
    {Γ_d Γ : LftCtx} (h : LftSubstOk T_d αs Γ_d Γ) (β : Option Lifetime) :
    LftSubstOk T_d αs (Γ_d.killOpt β) (Γ.killOpt (β.bind (T_d.lftArg αs))) := by
  have hdead : ∀ {α}, LftDead (Γ_d.killOpt β) α →
      LftDead (Γ.killOpt (β.bind (T_d.lftArg αs))) (α.bind (T_d.lftArg αs)) := by
    intro α hd
    cases hd with
    | @dead x hdeq hlive =>
        subst hdeq
        by_cases hx : LftLive Γ_d x
        · have hkilled : LftDead (Γ.killOpt (β.bind (T_d.lftArg αs)))
              (β.bind (T_d.lftArg αs)) := by
            rcases β with _ | y
            · exact (.emptyDead rfl)
            · cases hy : T_d.lftArg αs y with
              | none => simpa only [Option.bind_some, hy] using LftDead.emptyDead rfl
              | some z =>
                  simp only [Option.bind_some, hy]
                  exact LftDead.killed Γ (some z)
          exact .leDead hkilled
            ((h.1 (LftLive.le_of_not_live_kill hx hlive)).kill_mono _)
        · exact (h.2 (LftDead.dead rfl hx)).kill_mono _
    | emptyDead hdeq =>
        subst hdeq
        exact (.emptyDead rfl)
  refine ⟨?_, hdead⟩
  intro α γ hle
  induction hle with
  | refl heq => exact .reflOld (congrArg (·.bind (T_d.lftArg αs)) heq)
  | assum hmem =>
      exact (h.1 (.assum (Γ_d.kill_constraints_subset β hmem))).kill_mono _
  | trans h₁ h₂ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd => exact .deadLe (hdead hd)

/-- A type argument selected by a declaration is one of the arguments. -/
theorem TypeDecl.tyArg_mem {T_d : TypeDecl} {ρs : List Ty} {a : String} {ρ : Ty}
    (h : T_d.tyArg ρs a = some ρ) : ρ ∈ ρs := by
  unfold TypeDecl.tyArg at h
  split at h
  · exact List.mem_of_getElem? h
  · cases h

/-- Moveability transfers from a declared field type to its instantiation, provided every
type argument selected as `move` by the declaration is itself moveable.

This is the substitution counterpart of `TypeDecl.WfMoveable`, whose conclusion is stated
under `T_d.tyVarCtxMove`. -/
theorem Ty.isMoveable_substDecl {D : DeclCtx} {Δ : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Ty}
    (hlen : τs.length = T_d.typeVars.length)
    (hargs : ∀ j (hj : j < T_d.typeVars.length),
      TyVarMove T_d.tyVarCtxMove (T_d.typeVars[j]).name →
      ∀ (hj' : j < τs.length), τs[j].Moveable D Δ) :
    ∀ τ : Ty, τ.Moveable D T_d.tyVarCtxMove →
      (τ.substDecl T_d (αs.map LftVar.ofOpt) τs).Moveable D Δ := by
  intro τ h
  induction h with
  | lit hv => subst hv; simp only [Ty.substDecl]; exact .lit rfl
  | var hv h =>
      subst hv
      obtain ⟨i, hi, hname⟩ := TyVarMove.tyVarCtx_index h
      obtain ⟨j, hj, hfind, hjname⟩ := TypeDecl.findIdx?_isSome_of_mem hi hname
      have hjτ : j < τs.length := by omega
      simp only [Ty.substDecl, TypeDecl.tyArg, hfind,
        List.getElem?_eq_getElem hjτ, Option.getD_some]
      exact hargs j hj (hjname ▸ h) hjτ
  | mutBorrow hv =>
      subst hv
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.substLftVar_bind]
      exact .mutBorrow rfl
  | shrBorrow hv =>
      subst hv
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.substLftVar_bind]
      exact .shrBorrow rfl
  | resBorrow hv =>
      subst hv
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.substLftVar_bind]
      exact .resBorrow rfl
  | box hv => subst hv; simp only [Ty.substDecl]; exact .box rfl
  | bot hv => subst hv; simp only [Ty.substDecl]; exact .bot rfl
  | fnPtr hv => subst hv; simp only [Ty.substDecl]; exact .fnPtr rfl
  | symbolic hv => subst hv; simp only [Ty.substDecl]; exact .symbolic rfl
  | tuple hv _ ih =>
      subst hv
      simp only [Ty.substDecl]
      refine .tuple rfl fun i hi => ?_
      simp only [List.getElem_map]
      exact ih i (by simpa using hi)
  | cons hv _ ih =>
      subst hv
      simp only [Ty.substDecl]
      refine .cons rfl fun k hk => ?_
      simp only [List.getElem_map]
      exact ih k (by simpa using hk)
  | adt hv hd hmove harity _ ih =>
      subst hv
      simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt, TypeDecl.map_substLftVar_ofOpt]
      refine .adt rfl hd hmove (by simpa using harity) fun j hj hc => ?_
      simp only [List.getElem_map]
      exact ih j (by simpa using hj) hc
  | mutLoan hv hα _ ih =>
      subst hv
      rw [LftVar.ofOpt_eq_none] at hα
      subst hα
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.substLftVar_bind, Option.bind_none]
      exact .mutLoan rfl rfl ih
  | shrLoan hv hα _ ih =>
      subst hv
      rw [LftVar.ofOpt_eq_none] at hα
      subst hα
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.substLftVar_bind, Option.bind_none]
      exact .shrLoan rfl rfl ih
  | resLoan hv hα hβ _ ih =>
      subst hv
      rw [LftVar.ofOpt_eq_none] at hα hβ
      subst hα hβ
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.substLftVar_bind, Option.bind_none]
      exact .resLoan rfl rfl rfl ih
  | variants hv _ ih =>
      subst hv
      rw [Ty.substDecl_variants]
      refine .variants rfl fun n υs h k hk => ?_
      obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
      rw [List.getElem_map]
      exact ih n υs₀ h₀ k (by simpa using hk)
  | ifThenElse hv _ _ ih₀ ih₁ =>
      subst hv
      simp only [Ty.substDecl]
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
    (αs : List (Option Lifetime)) (ρs : List Ty) (Γ_d Γ : LftCtx) : Prop where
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
  /-- every type variable of `Δ_d` is a binder of `T_d` or a type variable of `Δ` -/
  names : ∀ a ∈ Δ_d.names, a ∈ T_d.boundTypeVars ∨ a ∈ Δ.names

/-- The arguments of a `SubstOk` are well-formed layouts. -/
theorem SubstOk.argsL {D : DeclCtx} {Δ Δ_d : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ρs : List Ty} {Γ_d Γ : LftCtx}
    (h : SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ) : ∀ v ∈ ρs, v.WellFormedLayout D Δ :=
  fun v hv => (h.args v hv).toLayout

/-- Instantiating a type well formed at `Δ_d` along a `SubstOk` gives a type well
    formed at `Δ`. -/
theorem SubstOk.wellFormed {D : DeclCtx} (hD : D.WellFormed) {Δ Δ_d : TyVarCtx}
    {T_d : TypeDecl} {αs : List (Option Lifetime)} {ρs : List Ty} {Γ_d Γ : LftCtx}
    (h : SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ) {τ : Ty} (hτ : τ.WellFormed D Δ_d) :
    (τ.substDecl T_d (αs.map LftVar.ofOpt) ρs).WellFormed D Δ :=
  (Ty.WellFormed.substTy_of hD h.len h.args h.names τ hτ).of_eraseFree hD
    (Ty.eraseFree_substDecl (fun v hv => (h.args v hv).closed) τ _
      (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα))

/-- Killing a lifetime on both sides preserves the simulation. -/
private theorem SubstOk.kill {D : DeclCtx} {Δ Δ_d : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ρs : List Ty} {Γ_d Γ : LftCtx}
    (h : SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ) (β : Option Lifetime) :
    SubstOk D Δ Δ_d T_d αs ρs (Γ_d.killOpt β) (Γ.killOpt (β.bind (T_d.lftArg αs))) :=
  ⟨h.lft.kill β, fun a hb => (h.var a hb).mono (Ctx.Le.kill_self _ _), h.len, h.args, h.names⟩

/-- `SubstOk` without its `var` (forgettability) field: all that the shared-subtyping
    cases of the `substDecl` induction use. -/
structure SubstOkS (D : DeclCtx) (Δ Δ_d : TyVarCtx) (T_d : TypeDecl)
    (αs : List (Option Lifetime)) (ρs : List Ty) (Γ_d Γ : LftCtx) : Prop where
  lft : LftSubstOk T_d αs Γ_d Γ
  len : T_d.typeVars.length ≤ ρs.length
  args : ∀ v ∈ ρs, v.WellFormed D Δ
  names : ∀ a ∈ Δ_d.names, a ∈ T_d.boundTypeVars ∨ a ∈ Δ.names

theorem SubstOk.toS {D : DeclCtx} {Δ Δ_d : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ρs : List Ty} {Γ_d Γ : LftCtx}
    (h : SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ) : SubstOkS D Δ Δ_d T_d αs ρs Γ_d Γ :=
  ⟨h.lft, h.len, h.args, h.names⟩

theorem SubstOkS.argsL {D : DeclCtx} {Δ Δ_d : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ρs : List Ty} {Γ_d Γ : LftCtx}
    (h : SubstOkS D Δ Δ_d T_d αs ρs Γ_d Γ) : ∀ v ∈ ρs, v.WellFormedLayout D Δ :=
  fun v hv => (h.args v hv).toLayout

theorem SubstOkS.wellFormed {D : DeclCtx} (hD : D.WellFormed) {Δ Δ_d : TyVarCtx}
    {T_d : TypeDecl} {αs : List (Option Lifetime)} {ρs : List Ty} {Γ_d Γ : LftCtx}
    (h : SubstOkS D Δ Δ_d T_d αs ρs Γ_d Γ) {τ : Ty} (hτ : τ.WellFormed D Δ_d) :
    (τ.substDecl T_d (αs.map LftVar.ofOpt) ρs).WellFormed D Δ :=
  (Ty.WellFormed.substTy_of hD h.len h.args h.names τ hτ).of_eraseFree hD
    (Ty.eraseFree_substDecl (fun v hv => (h.args v hv).closed) τ _
      (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα))

/-- `SubstOkS.wellFormed` for well-formed layouts. -/
theorem SubstOkS.wellFormedLayout {D : DeclCtx} (hD : D.WellFormed) {Δ Δ_d : TyVarCtx}
    {T_d : TypeDecl} {αs : List (Option Lifetime)} {ρs : List Ty} {Γ_d Γ : LftCtx}
    (h : SubstOkS D Δ Δ_d T_d αs ρs Γ_d Γ) {τ : Ty} (hτ : τ.WellFormedLayout D Δ_d) :
    (τ.substDecl T_d (αs.map LftVar.ofOpt) ρs).WellFormedLayout D Δ :=
  (Ty.WellFormedLayout.substTy_of hD h.len h.argsL h.names τ hτ).of_eraseFree hD
    (Ty.eraseFree_substDecl (fun v hv => (h.args v hv).closed) τ _
      (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα))

private theorem SubstOkS.kill {D : DeclCtx} {Δ Δ_d : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ρs : List Ty} {Γ_d Γ : LftCtx}
    (h : SubstOkS D Δ Δ_d T_d αs ρs Γ_d Γ) (β : Option Lifetime) :
    SubstOkS D Δ Δ_d T_d αs ρs (Γ_d.killOpt β) (Γ.killOpt (β.bind (T_d.lftArg αs))) :=
  ⟨h.lft.kill β, h.len, h.args, h.names⟩

/-- The simulation along the binder of a function pointer: the lifetimes `β⃗`
    opening the source binder (fresh for the source context) are prepended to the
    declaration and instantiated by the lifetimes `γ⃗` opening the target binder
    (fresh for the target context, the arguments and the type arguments). -/
private theorem SubstOk.prepend {D : DeclCtx} {Δ Δ_d : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ρs : List Ty} {Γ_d Γ : LftCtx}
    (h : SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ) {βs γs : List Lifetime} (hnd : βs.Nodup)
    (hlen : γs.length = βs.length) (hβ : ∀ β ∈ βs, β ∉ Γ_d.live)
    (hγΓ : ∀ γ ∈ γs, γ ∉ Γ.live) (hγα : ∀ γ ∈ γs, some γ ∉ αs)
    (hγρ : ∀ γ ∈ γs, ∀ v ∈ ρs, γ ∉ v.fullLifetimes) (C : List LftOptConstraint) :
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
    · exact (.emptyDead rfl)
    · by_cases hx : x ∈ βs
      · obtain ⟨γ, hγ, he⟩ := hf_mem x hx
        simp only [Option.bind_some, he]
        exact .dead rfl (hγΓ γ hγ)
      · simp only [Option.bind_some, hf_not x hx]
        exact h.lft.2 hd
  have hlef : ∀ {a b : Option Lifetime}, LftLe Γ_d a b →
      LftLe Γ (a.bind ((T_d.prependLfts βs).lftArg (γs.map some ++ αs)))
        (b.bind ((T_d.prependLfts βs).lftArg (γs.map some ++ αs))) := by
    intro a b hab
    by_cases hd : LftDead Γ_d a
    · exact .deadLe (hdeadf hd)
    · rcases a with _ | x
      · exact absurd (.emptyDead rfl) hd
      · rcases b with _ | y
        · exact absurd (LftDead.leDead (.emptyDead rfl) hab) hd
        · have hx : x ∉ βs := fun hm => hd (.dead rfl (hβ x hm))
          have hy : y ∉ βs := fun hm => hd (LftDead.leDead (.dead rfl (hβ y hm)) hab)
          simp only [Option.bind_some, hf_not x hx, hf_not y hy]
          exact h.lft.1 hab
  have hfav : ∀ x, x ∉ βs →
      LftAvoids γs.toFinset ((T_d.prependLfts βs).lftArg (γs.map some ++ αs) x) := by
    intro x hx z hz heq
    rw [hf_not x hx] at heq
    exact hγα z (List.mem_toFinset.mp hz) (TypeDecl.lftArg_some_mem heq)
  have hext := LftCtx.extend_simulation hlef hdeadf hβ hfav C
  refine ⟨⟨hext.1, hext.2⟩, fun a hb => ?_, h.len, h.args, h.names⟩
  refine (h.var a hb).weaken_extend (fun β hβ' => ⟨hγΓ β hβ', ?_, by simp⟩) _
  show β ∉ ((T_d.tyArg ρs a).getD (.var a)).fullLifetimes
  cases ht : T_d.tyArg ρs a with
  | none => simp [Ty.fullLifetimes]
  | some v => simpa using hγρ β hβ' v (TypeDecl.tyArg_mem ht)

/-- The algebra of the function-pointer cases: opening an instantiated component
    at `γ⃗` is instantiating the component opened at `β⃗` at the prepended
    declaration. -/
private theorem Ty.substDecl_openBody_prepend {T_d : TypeDecl} {βs γs : List Lifetime}
    (hnd : βs.Nodup) (hlen : γs.length = βs.length) {x : Ty}
    (hx : ∀ β ∈ βs, β ∉ x.fullLifetimes) (αs : List (Option Lifetime)) {ρs : List Ty}
    (hρ : ρs.map (Ty.shiftLft 0) = ρs) :
    (x.substDecl T_d ((αs.map LftVar.ofOpt).map (·.map (LftVar.shift 0)))
        (ρs.map (Ty.shiftLft 0))).open (γs.map some) =
      (x.open (βs.map some)).substDecl (T_d.prependLfts βs)
        ((γs.map some ++ αs).map LftVar.ofOpt) ρs := by
  have h := Ty.substDecl_openLft_prepend (T_d := T_d) hnd hlen x 0 (αs.map LftVar.ofOpt) ρs hx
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
    LftVarConstraint.open (γs.map some) 0
        (T_d.substConstraints ((αs.map LftVar.ofOpt).map (·.map (LftVar.shift 0))) C) =
      (T_d.prependLfts βs).substConstraints ((γs.map some ++ αs).map LftVar.ofOpt)
        (LftVarConstraint.open (βs.map some) 0 C) := by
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
    (hcl : LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0 C))
    (αs : List (Option Lifetime)) :
    LftVarConstraint.Closed (LftVarConstraint.open (γs.map some) 0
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
    (hcl : LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0 C))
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
    {αs : List (Option Lifetime)} {ρs : List Ty} {Γ_d Γ : LftCtx} {n : Nat}
    (_hΓ : SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ) (X : Finset Lifetime) :
    ∃ γs : List Lifetime, Fresh n γs (Γ.lifetimes ∪ X) ∧ (∀ γ ∈ γs, γ ∉ Γ.live) ∧
      (∀ γ ∈ γs, some γ ∉ αs) ∧ (∀ γ ∈ γs, ∀ v ∈ ρs, γ ∉ v.fullLifetimes) := by
  obtain ⟨γs, hγ⟩ := Fresh.exists (Γ.lifetimes ∪ X ∪ (αs.filterMap id).toFinset ∪
    (ρs.flatMap (fun v => v.fullLifetimes.toList)).toFinset) n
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
      have : γ ∈ (ρs.flatMap (fun v => v.fullLifetimes.toList)).toFinset :=
        List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨v, hv, Finset.mem_toList.mpr hm⟩)
      simp only [Finset.mem_union]; tauto)

theorem TypeDecl.substLftVar_ofOpt_eq_mapFree (T : TypeDecl) (As : List (Option Lifetime))
    (u : Option LftVar) :
    T.substLftVar (As.map LftVar.ofOpt) u = LftVar.mapFree (·.bind (T.lftArg As)) u := by
  rcases u with _ | (a | b)
  · rfl
  · simp only [TypeDecl.substLftVar, LftVar.mapFree, Option.bind_some]
    exact (TypeDecl.lftArg_map (f := LftVar.ofOpt) rfl).symm
  · rfl

theorem TypeDecl.substLftVar_ofOpt_fun (T : TypeDecl) (As : List (Option Lifetime)) :
    T.substLftVar (As.map LftVar.ofOpt) = LftVar.mapFree (·.bind (T.lftArg As)) :=
  funext (TypeDecl.substLftVar_ofOpt_eq_mapFree T As)

theorem TypeDecl.substConstraints_ofOpt_eq_mapFree (T : TypeDecl) (As : List (Option Lifetime))
    (C : List LftVarConstraint) :
    T.substConstraints (As.map LftVar.ofOpt) C =
      LftVarConstraint.mapFree (·.bind (T.lftArg As)) C := by
  simp only [TypeDecl.substConstraints, LftVarConstraint.mapFree,
    TypeDecl.substLftVar_ofOpt_eq_mapFree]

/-- Instantiating at free lifetime arguments is mapping the lifetimes, then substituting the
    types. -/
theorem Ty.substDecl_eq_substTy_mapOpt {T T' : TypeDecl} (hty : T'.typeVars = T.typeVars)
    (As : List (Option Lifetime)) {ρs : List Ty} (hρ : ρs.map (Ty.shiftLft 0) = ρs) :
    ∀ v : Ty, v.substDecl T' (As.map LftVar.ofOpt) ρs =
      (v.mapOptLifetimes (·.bind (T'.lftArg As))).substTy T ρs := by
  have htyArg : ∀ a, T'.tyArg ρs a = T.tyArg ρs a := by
    intro a; simp only [TypeDecl.tyArg, hty]
  intro v
  induction v using Ty.induct with
  | lit => simp only [Ty.substDecl, Ty.mapOptLifetimes, Ty.substTy]
  | symbolic => simp only [Ty.substDecl, Ty.mapOptLifetimes, Ty.substTy]
  | var a => simp only [Ty.substDecl, Ty.mapOptLifetimes, Ty.substTy, htyArg]
  | tuple τs ih =>
      simp only [Ty.substDecl, Ty.mapOptLifetimes, Ty.substTy, List.map_map]
      exact congrArg _ (List.map_congr_left ih)
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [Ty.substDecl, Ty.mapOptLifetimes, Ty.substTy, ihp, ihc,
        TypeDecl.substLftVar_ofOpt_eq_mapFree]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      simp only [Ty.substDecl, Ty.mapOptLifetimes, Ty.substTy, ih,
        TypeDecl.substLftVar_ofOpt_eq_mapFree]
  | box τ ih | bot τ ih => simp only [Ty.substDecl, Ty.mapOptLifetimes, Ty.substTy, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Ty.substDecl, Ty.mapOptLifetimes, Ty.substTy, ihp, ihc, ihf,
        TypeDecl.substLftVar_ofOpt_eq_mapFree]
  | resBorrow α p β f ihp ihf =>
      simp only [Ty.substDecl, Ty.mapOptLifetimes, Ty.substTy, ihp, ihf,
        TypeDecl.substLftVar_ofOpt_eq_mapFree]
  | adt U βs τs ih =>
      simp only [Ty.substDecl, Ty.mapOptLifetimes, Ty.substTy, List.map_map,
        Function.comp_def, TypeDecl.substLftVar_ofOpt_fun]
      rw [List.map_congr_left ih]
  | cons U n τs υs ihτ ihυ =>
      simp only [Ty.substDecl, Ty.mapOptLifetimes, Ty.substTy, List.map_map,
        Function.comp_def]
      rw [List.map_congr_left ihτ, List.map_congr_left ihυ]
  | fnPtr n C τs τ ihs ih =>
      simp only [Ty.substDecl, LftVar.map_map_ofOpt_shift, hρ]
      simp only [Ty.mapOptLifetimes, Ty.substTy, List.map_map, Function.comp_def, ih,
        TypeDecl.substConstraints_ofOpt_eq_mapFree]
      rw [List.map_congr_left ihs]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Ty.substDecl, Ty.mapOptLifetimes, Ty.substTy, ih₀, ih₁]
  | variants U τs V ihτ ihV =>
      rw [Ty.substDecl_variants, Ty.mapOptLifetimes_variants, Ty.substTy_variants,
        Variants.map_optMap_map, List.map_map]
      congr 1
      · exact List.map_congr_left ihτ
      · exact Variants.map_optMap_congr fun υs h => List.map_congr_left fun υ hυ => ihV υs h υ hυ

theorem TypeDecl.tyArg_map_mapOpt {T : TypeDecl} {ρs : List Ty} {e : Ty → Ty}
    {a : String} : T.tyArg (ρs.map e) a = (T.tyArg ρs a).map e := by
  cases h : T.typeVars.findIdx? (fun b => b.name = a) with
  | none => simp [TypeDecl.tyArg, h]
  | some j => simp [TypeDecl.tyArg, h, List.getElem?_map]

/-- Mapping the lifetimes after a type-only substitution maps the substituted types too. -/
theorem Ty.mapOpt_substTy (T : TypeDecl) (ρs : List Ty)
    (g : Option Lifetime → Option Lifetime) :
    ∀ w : Ty, (w.substTy T ρs).mapOptLifetimes g =
      (w.mapOptLifetimes g).substTy T (ρs.map (Ty.mapOptLifetimes g)) := by
  intro w
  induction w using Ty.induct with
  | lit => simp only [Ty.substTy, Ty.mapOptLifetimes]
  | symbolic => simp only [Ty.substTy, Ty.mapOptLifetimes]
  | var a =>
      simp only [Ty.substTy, Ty.mapOptLifetimes, TypeDecl.tyArg_map_mapOpt]
      cases T.tyArg ρs a with
      | none => simp [Ty.mapOptLifetimes]
      | some v => rfl
  | tuple τs ih =>
      simp only [Ty.substTy, Ty.mapOptLifetimes, List.map_map]
      exact congrArg _ (List.map_congr_left ih)
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [Ty.substTy, Ty.mapOptLifetimes, ihp, ihc]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      simp only [Ty.substTy, Ty.mapOptLifetimes, ih]
  | box τ ih | bot τ ih => simp only [Ty.substTy, Ty.mapOptLifetimes, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Ty.substTy, Ty.mapOptLifetimes, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf =>
      simp only [Ty.substTy, Ty.mapOptLifetimes, ihp, ihf]
  | adt U βs τs ih =>
      simp only [Ty.substTy, Ty.mapOptLifetimes, List.map_map, Function.comp_def]
      rw [List.map_congr_left ih]
  | cons U n τs υs ihτ ihυ =>
      simp only [Ty.substTy, Ty.mapOptLifetimes, List.map_map, Function.comp_def]
      rw [List.map_congr_left ihτ, List.map_congr_left ihυ]
  | fnPtr n C τs τ ihs ih =>
      simp only [Ty.substTy, Ty.mapOptLifetimes, List.map_map, Function.comp_def, ih]
      rw [List.map_congr_left ihs]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Ty.substTy, Ty.mapOptLifetimes, ih₀, ih₁]
  | variants U τs V ihτ ihV =>
      rw [Ty.substTy_variants, Ty.mapOptLifetimes_variants, Ty.mapOptLifetimes_variants,
        Ty.substTy_variants, Variants.map_optMap_map, Variants.map_optMap_map, List.map_map,
        List.map_map]
      congr 1
      · exact List.map_congr_left ihτ
      · exact Variants.map_optMap_congr fun υs h => List.map_congr_left fun υ hυ => ihV υs h υ hυ

theorem Tys.closed_mapOpt {ρs : List Ty} (hρ : ∀ v ∈ ρs, v.Closed)
    (g : Option Lifetime → Option Lifetime) : ∀ v ∈ ρs.map (Ty.mapOptLifetimes g), v.Closed := by
  intro v hv
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
  exact (Ty.closedIn_mapOptLifetimes_iff g w).mpr (hρ w hw)

/-- **The component equation of the γ-replacement substitution.** The source component,
    replaced at the source (`g_d`), opened at `β⃗` and instantiated at `T'`, is the target
    component, instantiated at `T_d`, replaced at the target (`g`) and opened at `γ⃗`, when the
    two lifetime maps agree on the lifetimes of the component. -/
theorem Ty.substDecl_replace_comm {T_d T' : TypeDecl} (hty : T'.typeVars = T_d.typeVars)
    (αs As : List (Option Lifetime)) {ρs : List Ty} (hρc : ∀ v ∈ ρs, v.Closed)
    (g_d g : Option Lifetime → Option Lifetime) {βs γs : List Lifetime}
    (hβ : (βs.map some).map (·.bind (T'.lftArg As)) = γs.map some) (y₀ : Ty)
    (hnone : (g_d none).bind (T'.lftArg As) = g (none.bind (T_d.lftArg αs)))
    (hsome : ∀ x ∈ y₀.fullLifetimes,
      (g_d (some x)).bind (T'.lftArg As) = g ((some x).bind (T_d.lftArg αs))) :
    ((y₀.mapOptLifetimes g_d).open (βs.map some)).substDecl T' (As.map LftVar.ofOpt)
        (ρs.map (Ty.mapOptLifetimes g)) =
      ((y₀.substDecl T_d (αs.map LftVar.ofOpt) ρs).mapOptLifetimes g).open (γs.map some) := by
  have hρ' := Tys.closed_mapOpt hρc g
  rw [Ty.substDecl_eq_substTy_mapOpt hty As (Tys.shiftLft_of_closed hρ' 0), Ty.mapOptLifetimes_openLft, Ty.mapOptLifetimes_comp, hβ,
    Ty.substDecl_eq_substTy_mapOpt rfl αs (Tys.shiftLft_of_closed hρc 0),
    Ty.mapOpt_substTy, Ty.mapOptLifetimes_comp,
    ← Ty.substTy_openLft hρ']
  congr 2
  exact Ty.mapOptLifetimes_congr hnone y₀ hsome

/-- Opening, then instantiating, the constraints along a binding lifetime map. -/
theorem LftVarConstraint.openFree_bindMap (f : Lifetime → Option Lifetime)
    (B : List (Option Lifetime)) (C : List LftVarConstraint) :
    (LftVarConstraint.openFree B C).map (LftOptConstraint.bindMap f) =
      LftVarConstraint.openFree (B.map (·.bind f))
        (LftVarConstraint.mapFree (·.bind f) C) := by
  simp only [LftVarConstraint.openFree, LftVarConstraint.open,
    LftVarConstraint.mapFree, List.map_map]
  refine List.map_congr_left fun c _ => ?_
  simp only [Function.comp_apply, LftVarConstraint.toFree, LftOptConstraint.bindMap,
    ← LftVar.mapFree_openLft, LftMorph.toFree_mapFree (g := (·.bind f)) rfl]

/-- **The constraint equation of the γ-replacement substitution.** -/
theorem LftVarConstraint.openFree_replace_comm {T_d T' : TypeDecl}
    (αs As : List (Option Lifetime)) (g_d g : Option Lifetime → Option Lifetime)
    {βs γs : List Lifetime}
    (hβ : (βs.map some).map (·.bind (T'.lftArg As)) = γs.map some) (C₀ : List LftVarConstraint)
    (hnone : (g_d none).bind (T'.lftArg As) = g (none.bind (T_d.lftArg αs)))
    (hsome : ∀ x ∈ LftVarConstraint.lifetimes C₀,
      (g_d (some x)).bind (T'.lftArg As) = g ((some x).bind (T_d.lftArg αs))) :
    (LftVarConstraint.openFree (βs.map some) (LftVarConstraint.mapFree g_d C₀)).map
        (LftOptConstraint.bindMap (T'.lftArg As)) =
      LftVarConstraint.openFree (γs.map some)
        (LftVarConstraint.mapFree g (T_d.substConstraints (αs.map LftVar.ofOpt) C₀)) := by
  rw [LftVarConstraint.openFree_bindMap, hβ, LftVarConstraint.mapFree_comp,
    TypeDecl.substConstraints_ofOpt_eq_mapFree, LftVarConstraint.mapFree_comp]
  congr 1
  exact LftVarConstraint.mapFree_congr hnone C₀ hsome

theorem LftVarConstraint.mapFree_openBody_gen (h : Option Lifetime → Option Lifetime)
    (B : List (Option Lifetime)) (X : List LftVarConstraint) :
    LftVarConstraint.mapFree h (LftVarConstraint.open B 0 X) =
      LftVarConstraint.open (B.map h) 0 (LftVarConstraint.mapFree h X) := by
  simp only [LftVarConstraint.mapFree, LftVarConstraint.open,
    List.map_map, Function.comp_def, LftVar.mapFree_openLft]

/-- `T_d` with its lifetime binders replaced by `L`. -/
def TypeDecl.withLfts (T : TypeDecl) (L : List Lifetime) : TypeDecl :=
  { T with lifetimes := L.map (fun α => (⟨α, .invariant⟩ : LftBinder)) }

theorem TypeDecl.withLfts_lftArg {T : TypeDecl} {F : Finset Lifetime}
    (f : Lifetime → Option Lifetime) (x : Lifetime) :
    (T.withLfts F.toList).lftArg (F.toList.map f) x = if x ∈ F then f x else none := by
  have hn : ((T.withLfts F.toList).lifetimes.map LftBinder.name).Nodup := by
    simpa [TypeDecl.withLfts, Function.comp_def] using Finset.nodup_toList F
  split_ifs with hx
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hx)
    have hi' : i < (T.withLfts F.toList).lifetimes.length := by simpa [TypeDecl.withLfts] using hi
    have hl := TypeDecl.lftArg_getElem (αs := F.toList.map f) hn hi'
    simpa [TypeDecl.withLfts, List.getElem?_eq_getElem hi] using hl
  · cases hfind : (T.withLfts F.toList).lifetimes.findIdx? (fun b => b.name = x) with
    | none => simp [TypeDecl.lftArg, hfind]
    | some i =>
        obtain ⟨hi, hn, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hfind
        have he : ((T.withLfts F.toList).lifetimes[i]).name = x := by simpa using hn
        obtain ⟨β, hb, hβ⟩ := List.mem_map.mp
          (show (T.withLfts F.toList).lifetimes[i] ∈
            F.toList.map (fun β => (⟨β, .invariant⟩ : LftBinder)) from List.getElem_mem hi)
        have hβα : β = x := (congrArg LftBinder.name hβ).trans he
        exact (hx (hβα ▸ Finset.mem_toList.mp hb)).elim

/-- The lifetime map of the γ-replacement substitution: `β⃗ ↦ γ⃗`, `γ_d ↦ γ`, a live `x` of
    `Γ_d` to the replacement in `Γ` of its instantiation, every other lifetime to `∅`. -/
noncomputable def replaceArg (T_d : TypeDecl) (αs : List (Option Lifetime)) (Γ_d Γ : LftCtx)
    (γ_d γ : Lifetime) (βs γs : List Lifetime) : Lifetime → Option Lifetime := fun x =>
  if x ∈ βs then γs[βs.idxOf x]? else if x = γ_d then some γ
  else if x ∈ Γ_d.live then Γ.replaceDead γ (T_d.lftArg αs x) else none

theorem le_substDead_of_freshBelow (Γ : LftCtx) (γ : Lifetime) (q : Option Lifetime) :
    LftLe (Γ.freshBelow γ) (some γ) (Γ.replaceDead γ q) := by
  by_cases hq : LftDead Γ q
  · rw [LftCtx.replaceDead, ite_eq_left hq]; exact .refl
  · rw [LftCtx.replaceDead, ite_eq_right hq]
    rcases q with _ | y
    · exact absurd (.emptyDead rfl) hq
    · have hy : y ∈ Γ.live := by by_contra hn; exact hq (.dead rfl hn)
      exact .assum (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩))

/-- **The base simulation** of the γ-replacement substitution, before the binder. -/
theorem replaceArg_base {T_d : TypeDecl} {αs : List (Option Lifetime)} {Γ_d Γ : LftCtx}
    (hlft : LftSubstOk T_d αs Γ_d Γ) {γ_d γ : Lifetime} {βs γs : List Lifetime}
    (hγd : γ_d ∉ Γ_d.live) (hβd : ∀ β ∈ βs, β ∉ (Γ_d.freshBelow γ_d).live)
    (hnd : βs.Nodup) (hlen : γs.length = βs.length)
    (hγs : ∀ z ∈ γs, z ∉ (Γ.freshBelow γ).live) :
    (∀ {a b : Option Lifetime}, LftLe (Γ_d.freshBelow γ_d) a b →
      LftLe (Γ.freshBelow γ) (a.bind (replaceArg T_d αs Γ_d Γ γ_d γ βs γs))
        (b.bind (replaceArg T_d αs Γ_d Γ γ_d γ βs γs))) ∧
    (∀ {a : Option Lifetime}, LftDead (Γ_d.freshBelow γ_d) a →
      LftDead (Γ.freshBelow γ) (a.bind (replaceArg T_d αs Γ_d Γ γ_d γ βs γs))) := by
  set f := replaceArg T_d αs Γ_d Γ γ_d γ βs γs with hf
  have hlive : ∀ x ∈ Γ_d.live, f x = Γ.replaceDead γ (T_d.lftArg αs x) := by
    intro x hx
    have hxβ : x ∉ βs := fun hm => hβd x hm (Finset.mem_insert_of_mem hx)
    have hxγ : x ≠ γ_d := fun he => hγd (he ▸ hx)
    simp only [hf, replaceArg, ite_eq_right hxβ, ite_eq_right hxγ, ite_eq_left hx]
  have hγd' : f γ_d = some γ := by
    have hxβ : γ_d ∉ βs := fun hm => hβd γ_d hm (Finset.mem_insert_self _ _)
    simp [hf, replaceArg, hxβ]
  have hdead : ∀ {a : Option Lifetime}, LftDead (Γ_d.freshBelow γ_d) a →
      LftDead (Γ.freshBelow γ) (a.bind f) := by
    intro a ha
    cases ha with
    | emptyDead hdeq =>
        subst hdeq
        exact (.emptyDead rfl)
    | @dead x hdeq hx =>
        subst hdeq
        show LftDead (Γ.freshBelow γ) (f x)
        by_cases hxβ : x ∈ βs
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxβ
          have hiγ : i < γs.length := by omega
          have : f βs[i] = some γs[i] := by
            simp only [hf, replaceArg, ite_eq_left hxβ, hnd.idxOf_getElem, List.getElem?_eq_getElem hiγ]
          rw [this]
          exact .dead rfl (hγs _ (List.getElem_mem hiγ))
        · have hxγ : x ≠ γ_d := fun he => hx (he ▸ Finset.mem_insert_self _ _)
          have hxl : x ∉ Γ_d.live := fun hm => hx (Finset.mem_insert_of_mem hm)
          simp only [hf, replaceArg, ite_eq_right hxβ, ite_eq_right hxγ, ite_eq_right hxl]
          exact (.emptyDead rfl)
  refine ⟨fun {a b} hab => ?_, hdead⟩
  induction hab with
  | refl he => exact .reflOld (congrArg (·.bind f) he)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd => exact .deadLe (hdead hd)
  | @assum s l hk =>
      show LftLe (Γ.freshBelow γ) (f s) (f l)
      rcases Finset.mem_union.mp hk with hk | hk
      · rw [hlive s (Γ_d.liveValid _ hk).1, hlive l (Γ_d.liveValid _ hk).2]
        exact LftMorph.lftLe_substDead (Ξ' := Γ) (subset_refl _) (hlft.1 (.assum hk))
      · obtain ⟨l', hl', he⟩ := Finset.mem_image.mp hk
        injection he with h1 h2
        rw [← h1, ← h2, hγd', hlive l' hl']
        exact le_substDead_of_freshBelow Γ γ _

theorem replaceArg_lftArg {T_d : TypeDecl} {αs : List (Option Lifetime)} {Γ_d Γ : LftCtx}
    {γ_d γ : Lifetime} {βs γs : List Lifetime} :
    (T_d.withLfts (βs.toFinset ∪ insert γ_d Γ_d.live).toList).lftArg
      ((βs.toFinset ∪ insert γ_d Γ_d.live).toList.map (replaceArg T_d αs Γ_d Γ γ_d γ βs γs)) =
      replaceArg T_d αs Γ_d Γ γ_d γ βs γs := by
  funext x
  rw [TypeDecl.withLfts_lftArg]
  split_ifs with hx
  · rfl
  · have hxβ : x ∉ βs := fun hm => hx (Finset.mem_union_left _ (List.mem_toFinset.mpr hm))
    have hxγ : x ≠ γ_d := fun he => hx (Finset.mem_union_right _ (he ▸ Finset.mem_insert_self _ _))
    have hxl : x ∉ Γ_d.live := fun hm => hx (Finset.mem_union_right _ (Finset.mem_insert_of_mem hm))
    simp only [replaceArg, ite_eq_right hxβ, ite_eq_right hxγ, ite_eq_right hxl]

/-- The replacement map agrees with replacing after instantiating, on `∅`. -/
theorem replaceArg_none {T_d : TypeDecl} {αs : List (Option Lifetime)} {Γ_d Γ : LftCtx}
    {γ_d γ : Lifetime} {βs γs : List Lifetime} (hγdβ : γ_d ∉ βs) :
    (Γ_d.replaceDead γ_d none).bind (replaceArg T_d αs Γ_d Γ γ_d γ βs γs) =
      Γ.replaceDead γ (none.bind (T_d.lftArg αs)) := by
  simp [LftCtx.replaceDead, LftDead.emptyDead, replaceArg, hγdβ]

/-- The replacement map agrees with replacing after instantiating, on every lifetime of the
    source: a live one is neither in `β⃗` nor `γ_d`, a dead one is replaced on both sides. -/
theorem replaceArg_some {T_d : TypeDecl} {αs : List (Option Lifetime)} {Γ_d Γ : LftCtx}
    (hlft : LftSubstOk T_d αs Γ_d Γ) {γ_d γ : Lifetime} {βs γs : List Lifetime}
    (hγdβ : γ_d ∉ βs) (hβl : ∀ β ∈ βs, β ∉ Γ_d.live) (hγl : γ_d ∉ Γ_d.live) (x : Lifetime) :
    (Γ_d.replaceDead γ_d (some x)).bind (replaceArg T_d αs Γ_d Γ γ_d γ βs γs) =
      Γ.replaceDead γ ((some x).bind (T_d.lftArg αs)) := by
  by_cases hx : x ∈ Γ_d.live
  · have hnd : ¬ LftDead Γ_d (some x) := fun hd => by exact LftDead.not_live hd hx
    have hxβ : x ∉ βs := fun hm => hβl x hm hx
    have hxγ : x ≠ γ_d := fun he => hγl (he ▸ hx)
    simp only [LftCtx.replaceDead, ite_eq_right hnd, Option.bind_some, replaceArg, ite_eq_right hxβ,
      ite_eq_right hxγ, ite_eq_left hx]
  · have hd : LftDead Γ_d (some x) := .dead rfl hx
    have hd' := hlft.2 hd
    simp only [Option.bind_some] at hd'
    simp only [LftCtx.replaceDead, ite_eq_left hd, Option.bind_some, ite_eq_left hd', replaceArg,
      ite_eq_right hγdβ]
    simp

theorem Ty.WellFormed.mapOpt {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {v : Ty}
    (h : v.WellFormed D Δ) (g : Option Lifetime → Option Lifetime) :
    (v.mapOptLifetimes g).WellFormed D Δ := by
  obtain ⟨hc, hl⟩ := Ty.WellFormed.iff_closed_L.mp h
  exact Ty.WellFormed.iff_closed_L.mpr ⟨(Ty.closedIn_mapOptLifetimes_iff g v).mpr hc,
    (Ty.WellFormedL.mapOptLifetimes_iff hD v g hc).mpr hl⟩

/-- **A simulation through a fresh lifetime below the live ones.** A simulation `f` of
    `Ξ_d` in `Ξ` sending the live lifetimes of `Ξ_d` to live ones extends, by `δ ↦ δ'`, to a
    simulation of `Ξ_d.freshBelow δ` in `Ξ.freshBelow δ'`. -/
theorem LftCtx.freshBelow_simulation {Ξ_d Ξ : LftCtx} {f : Lifetime → Option Lifetime}
    (hle : ∀ {a b : Option Lifetime}, LftLe Ξ_d a b → LftLe Ξ (a.bind f) (b.bind f))
    (hdead : ∀ {a : Option Lifetime}, LftDead Ξ_d a → LftDead Ξ (a.bind f))
    {δ δ' : Lifetime} (hδ : δ ∉ Ξ_d.live)
    (hlive : ∀ x ∈ Ξ_d.live, ∃ y, f x = some y ∧ y ∈ Ξ.live)
    (hfδ : ∀ x, f x ≠ some δ') :
    (∀ {a b : Option Lifetime}, LftLe (Ξ_d.freshBelow δ) a b →
      LftLe (Ξ.freshBelow δ') (a.bind (fun x => if x = δ then some δ' else f x))
        (b.bind (fun x => if x = δ then some δ' else f x))) ∧
    (∀ {a : Option Lifetime}, LftDead (Ξ_d.freshBelow δ) a →
      LftDead (Ξ.freshBelow δ') (a.bind (fun x => if x = δ then some δ' else f x))) := by
  have hdead' : ∀ {a : Option Lifetime}, LftDead (Ξ_d.freshBelow δ) a →
      LftDead (Ξ.freshBelow δ') (a.bind (fun x => if x = δ then some δ' else f x)) := by
    intro a ha
    cases ha with
    | emptyDead hdeq =>
        cases hdeq
        exact (.emptyDead rfl)
    | dead hdeq hn =>
        cases hdeq
        rename_i x
        have hxδ : x ≠ δ := fun he => hn (he ▸ Finset.mem_insert_self _ _)
        have hxl : ¬ LftLive Ξ_d x := fun hl => hn (Finset.mem_insert_of_mem hl)
        have hd := hdead (.dead rfl hxl)
        rw [Option.bind_some] at hd ⊢
        rw [ite_eq_right hxδ]
        rcases hfx : f x with _ | y
        · exact (.emptyDead rfl)
        · rw [hfx] at hd
          refine .dead rfl (fun hm => ?_)
          rcases Finset.mem_insert.mp hm with he | hm
          · exact hfδ x (he ▸ hfx)
          · exact LftDead.some_iff.mp hd hm
  refine ⟨fun {a b} hab => ?_, hdead'⟩
  induction hab with
  | refl heq => exact .reflOld (by rw [heq])
  | assum hk =>
      rename_i u v
      rcases Finset.mem_union.mp hk with hk | hk
      · have hu := (Ξ_d.liveValid _ hk).1
        have hv := (Ξ_d.liveValid _ hk).2
        obtain ⟨yu, hyu, hyul⟩ := hlive u hu
        obtain ⟨yv, hyv, hyvl⟩ := hlive v hv
        have h1 := hle (LftLe.assum hk)
        rw [Option.bind_some, Option.bind_some, hyu, hyv] at h1
        rw [Option.bind_some, Option.bind_some, ite_eq_right (fun (he : u = δ) => hδ (he ▸ hu)),
          ite_eq_right (fun (he : v = δ) => hδ (he ▸ hv)), hyu, hyv]
        have h2 := LftMorph.lftLe_substDead (Ξ' := Ξ) (γ := δ') (subset_refl _) h1
        rwa [LftCtx.substDead_of_not_dead (fun hd => LftDead.some_iff.mp hd hyul),
          LftCtx.substDead_of_not_dead (fun hd => LftDead.some_iff.mp hd hyvl)] at h2
      · obtain ⟨l, hl, he⟩ := Finset.mem_image.mp hk
        simp only [LftConstraint.mk.injEq] at he
        obtain ⟨hu, hv⟩ := he
        rw [← hu, ← hv]
        obtain ⟨y, hy, hyl⟩ := hlive l hl
        rw [Option.bind_some, Option.bind_some, ite_eq_right (fun (he : l = δ) => hδ (he ▸ hl)), hy,
          ite_eq_left rfl]
        exact .assum (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hyl, rfl⟩))
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd => exact .deadLe (hdead' hd)

/-- **The γ-replacement simulation.** From a simulation of `Γ_d` in `Γ`, the replaced
    instantiation (`replaceArg`, type arguments replaced by `g = replace_dead(Γ, γ, ·)`)
    simulates the premise context `(Γ_d.freshBelow γ_d).extend β⃗ C` of a source pointer in
    `(Γ.freshBelow γ).extend γ⃗ …`. -/
theorem SubstOkS.replace {D : DeclCtx} (hD : D.WellFormed) {Δ Δ_d : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ρs : List Ty} {Γ_d Γ : LftCtx}
    (hΓ : SubstOkS D Δ Δ_d T_d αs ρs Γ_d Γ) {γ_d γ : Lifetime} {βs γs : List Lifetime}
    (hγd : γ_d ∉ Γ_d.live) (hβd : ∀ β ∈ βs, β ∉ (Γ_d.freshBelow γ_d).live)
    (hnd : βs.Nodup) (hlen : γs.length = βs.length)
    (hγs : ∀ z ∈ γs, z ∉ (Γ.freshBelow γ).live) (hγα : ∀ z ∈ γs, some z ∉ αs)
    (C : List LftOptConstraint) :
    SubstOkS D Δ Δ_d
      (T_d.withLfts (βs.toFinset ∪ insert γ_d Γ_d.live).toList)
      ((βs.toFinset ∪ insert γ_d Γ_d.live).toList.map (replaceArg T_d αs Γ_d Γ γ_d γ βs γs))
      (ρs.map (Ty.mapOptLifetimes (Γ.replaceDead γ)))
      ((Γ_d.freshBelow γ_d).extend βs C)
      ((Γ.freshBelow γ).extend γs
        (C.map (LftOptConstraint.bindMap (replaceArg T_d αs Γ_d Γ γ_d γ βs γs)))) := by
  set F := βs.toFinset ∪ insert γ_d Γ_d.live with hF
  set f := replaceArg T_d αs Γ_d Γ γ_d γ βs γs with hf
  have hfun : (T_d.withLfts F.toList).lftArg (F.toList.map f) = f := replaceArg_lftArg
  have hbase := replaceArg_base hΓ.lft hγd hβd hnd hlen hγs
  have hγγ : γ ∉ γs := fun hm => hγs γ hm (Finset.mem_insert_self _ _)
  have hfav : ∀ x, x ∉ βs → LftAvoids γs.toFinset (f x) := by
    intro x hxβ z hz he
    have hz' : z ∈ γs := List.mem_toFinset.mp hz
    simp only [hf, replaceArg, ite_eq_right hxβ] at he
    split_ifs at he with h1 h2
    · cases he; exact hγγ hz'
    · rw [LftCtx.replaceDead] at he
      split_ifs at he
      · cases he; exact hγγ hz'
      · exact hγα z hz' (TypeDecl.lftArg_some_mem he)
  have hext := LftCtx.extend_simulation hbase.1 hbase.2 hβd hfav C
  have htyArg : ∀ a, (T_d.withLfts F.toList).tyArg (ρs.map (Ty.mapOptLifetimes (Γ.replaceDead γ))) a =
      (T_d.tyArg ρs a).map (Ty.mapOptLifetimes (Γ.replaceDead γ)) := by
    intro a
    rw [← TypeDecl.tyArg_map_mapOpt]
    rfl
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a b hab
    rw [hfun]
    exact hext.1 hab
  · intro a ha
    rw [hfun]
    exact hext.2 ha
  · simpa [TypeDecl.withLfts] using hΓ.len
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    exact (hΓ.args w hw).mapOpt hD _
  · intro a ha
    simpa [TypeDecl.boundTypeVars, TypeDecl.withLfts] using hΓ.names a ha

/-- **The γ-replacement simulation below a fresh `δ`.** `SubstOkS.replace`, through the
    fresh lifetime `δ` of the premise context `Γ''' = Γ''.freshBelow δ` of the instantiated
    function-pointer rules, mapped to a fresh `δ'`. -/
theorem SubstOkS.replaceδ {D : DeclCtx} (hD : D.WellFormed) {Δ Δ_d : TyVarCtx}
    {T_d : TypeDecl} {αs : List (Option Lifetime)} {ρs : List Ty} {Γ_d Γ : LftCtx}
    (hΓ : SubstOkS D Δ Δ_d T_d αs ρs Γ_d Γ) {γ_d γ δ δ' : Lifetime} {βs γs : List Lifetime}
    (hγd : γ_d ∉ Γ_d.live) (hβd : ∀ β ∈ βs, β ∉ (Γ_d.freshBelow γ_d).live)
    (hnd : βs.Nodup) (hlen : γs.length = βs.length)
    (hγs : ∀ z ∈ γs, z ∉ (Γ.freshBelow γ).live) (hγα : ∀ z ∈ γs, some z ∉ αs)
    (C : List LftOptConstraint)
    (hδ : δ ∉ ((Γ_d.freshBelow γ_d).extend βs C).live)
    (hlive : ∀ x ∈ ((Γ_d.freshBelow γ_d).extend βs C).live, ∃ y,
      replaceArg T_d αs Γ_d Γ γ_d γ βs γs x = some y ∧
      y ∈ ((Γ.freshBelow γ).extend γs
        (C.map (LftOptConstraint.bindMap (replaceArg T_d αs Γ_d Γ γ_d γ βs γs)))).live)
    (hfδ : ∀ x, replaceArg T_d αs Γ_d Γ γ_d γ βs γs x ≠ some δ') :
    SubstOkS D Δ Δ_d
      (T_d.withLfts (insert δ (βs.toFinset ∪ insert γ_d Γ_d.live)).toList)
      ((insert δ (βs.toFinset ∪ insert γ_d Γ_d.live)).toList.map
        (fun x => if x = δ then some δ' else replaceArg T_d αs Γ_d Γ γ_d γ βs γs x))
      (ρs.map (Ty.mapOptLifetimes (Γ.replaceDead γ)))
      (((Γ_d.freshBelow γ_d).extend βs C).freshBelow δ)
      (((Γ.freshBelow γ).extend γs
        (C.map (LftOptConstraint.bindMap (replaceArg T_d αs Γ_d Γ γ_d γ βs γs)))).freshBelow δ') := by
  set F := βs.toFinset ∪ insert γ_d Γ_d.live with hF
  set f := replaceArg T_d αs Γ_d Γ γ_d γ βs γs with hf
  have hR := hΓ.replace hD hγd hβd hnd hlen hγs hγα C
  have hfun : (T_d.withLfts F.toList).lftArg (F.toList.map f) = f := replaceArg_lftArg
  have hle : ∀ {a b : Option Lifetime}, LftLe ((Γ_d.freshBelow γ_d).extend βs C) a b →
      LftLe ((Γ.freshBelow γ).extend γs (C.map (LftOptConstraint.bindMap f)))
        (a.bind f) (b.bind f) := fun h => by
    have := hR.lft.1 h; rwa [hfun] at this
  have hdead : ∀ {a : Option Lifetime}, LftDead ((Γ_d.freshBelow γ_d).extend βs C) a →
      LftDead ((Γ.freshBelow γ).extend γs (C.map (LftOptConstraint.bindMap f))) (a.bind f) :=
    fun h => by have := hR.lft.2 h; rwa [hfun] at this
  have hsim := LftCtx.freshBelow_simulation hle hdead hδ hlive hfδ
  have hfun' : (T_d.withLfts (insert δ F).toList).lftArg
      ((insert δ F).toList.map (fun x => if x = δ then some δ' else f x)) =
      (fun x => if x = δ then some δ' else f x) := by
    funext x
    rw [TypeDecl.withLfts_lftArg]
    split_ifs with hx hxδ
    · rfl
    · rfl
    · exact absurd (Finset.mem_insert_self _ _) (by rw [← ‹x = δ›] at *; exact hx)
    · have hxF : x ∉ F := fun hm => hx (Finset.mem_insert_of_mem hm)
      have := congrFun hfun x
      rw [TypeDecl.withLfts_lftArg, ite_eq_right hxF] at this
      exact this
  refine ⟨⟨?_, ?_⟩, ?_, hR.args, ?_⟩
  · intro a b hab
    rw [hfun']
    exact hsim.1 hab
  · intro a ha
    rw [hfun']
    exact hsim.2 ha
  · simpa [TypeDecl.withLfts] using hΓ.len
  · intro a ha
    simpa [TypeDecl.boundTypeVars, TypeDecl.withLfts] using hΓ.names a ha

theorem Ty.WellFormedLayout.mapOpt {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {v : Ty} (h : v.WellFormedLayout D Δ) (g : Option Lifetime → Option Lifetime) :
    (v.mapOptLifetimes g).WellFormedLayout D Δ :=
  ((Ty.WellFormedL.mapOptLifetimes_iff hD v g (Ty.WellFormedLayout.closed v h)).mpr
    h.toL).toLayout ((Ty.closedIn_mapOptLifetimes_iff g v).mpr (Ty.WellFormedLayout.closed v h))

/-- A replaced component, opened at lifetimes it does not mention, keeps a well-formed
    layout. -/
theorem Ty.WellFormedLayout.openBody_mapOpt {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {βs : List Lifetime} {y : Ty} (hy : (y.open (βs.map some)).WellFormedLayout D Δ)
    (hβy : ∀ β ∈ βs, β ∉ y.fullLifetimes) (g : Option Lifetime → Option Lifetime) :
    ((y.mapOptLifetimes g).open (βs.map some)).WellFormedLayout D Δ := by
  let g' : Option Lifetime → Option Lifetime := fun a => if a ∈ βs.map some then a else g a
  have e1 : y.mapOptLifetimes g = y.mapOptLifetimes g' := by
    refine Ty.mapOptLifetimes_congr (by simp [g']) y (fun x hx => ?_)
    have hxβ : some x ∉ βs.map some := by
      simp only [List.mem_map, Option.some.injEq, not_exists, not_and]
      intro β hβ he; exact hβy β hβ (he ▸ hx)
    simp only [g', ite_eq_right hxβ]
  have e2 : (βs.map some).map g' = βs.map some := by
    conv_rhs => rw [← List.map_id (βs.map some)]
    exact List.map_congr_left fun a ha => by simp only [g', ite_eq_left ha, id]
  rw [e1, ← e2, ← Ty.mapOptLifetimes_openLft]
  exact hy.mapOpt hD g'

set_option maxHeartbeats 800000 in
/-- The `Subtype-FnPtr` case of the `substDecl` inductions, in every mode, at a `SubstOkS` (the
    premises are in the `fnptr` mode, which never uses the forgettability field `var`, which the
    replaced type arguments may lose).
    The premises are at `(Γ_d.freshBelow γ_d).extend β⃗ …` on the components of
    `τ_fn.mapOptLifetimes (Γ_d.substDead γ_d)`; the conclusion's, for fresh `γ`, `γ⃗`, at
    `(Γ.freshBelow γ).extend γ⃗ …` on the components of
    `(τ_fn.substDecl …).mapOptLifetimes (Γ.substDead γ)`. The IH is used at the declaration
    `T_d.withLfts (β⃗ ∪ {γ_d} ∪ live(Γ_d))` instantiated by `replaceArg` (`β⃗ ↦ γ⃗`, `γ_d ↦ γ`, a live
    `x` to `replace_dead(Γ, γ, θ x)`), at the replaced type arguments (`SubstOkS.replace`); the
    two sides agree by `Ty.substDecl_replace_comm` and
    `LftVarConstraint.openFree_replace_comm`. In the source premises every lifetime is live, so
    the replacement revives no dead lifetime of the derivation. -/
private theorem SubtypeM.substDecl_fnPtr {D : DeclCtx} {Δ Δ_d : TyVarCtx} (hD : D.WellFormed)
    {m : SubtypeMode}
    {Γ_d : LftCtx} {τ_fn τ'_fn : Ty} {γ_d δ : Lifetime} {n n' : Nat}
    {C C' : List LftVarConstraint} {τs τs' : List Ty} {τ τ' : Ty} {βs ιs : List Lifetime}
    (hγ : γ_d ∉ Γ_d.lifetimes ∪ τ_fn.lifetimes ∪ τ'_fn.lifetimes)
    (hv₀ : τ_fn.mapOptLifetimes (Γ_d.replaceDead γ_d) = .fnPtr n C τs τ)
    (hv₁ : τ'_fn.mapOptLifetimes (Γ_d.replaceDead γ_d) = .fnPtr n' C' τs' τ')
    (hlen : τs.length = τs'.length)
    (hfr : Fresh n' βs ((Γ_d.freshBelow γ_d).lifetimes ∪ τ_fn.lifetimes ∪ τ'_fn.lifetimes))
    (hδ : δ ∉ ((Γ_d.freshBelow γ_d).extend βs (LftVarConstraint.openFree (βs.map some) C')).lifetimes ∪
      τ_fn.lifetimes ∪ τ'_fn.lifetimes)
    (hιlen : ιs.length = n) (hιlive : ∀ ι ∈ ιs, LftLive (((Γ_d.freshBelow γ_d).extend βs (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ) ι)
    (hsat : (((Γ_d.freshBelow γ_d).extend βs (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ).SatisfiesList
      (LftVarConstraint.openFree (ιs.map some) C))
    (ihargs : ∀ k (hk : k < τs.length) (T_d : TypeDecl) (αs : List (Option Lifetime))
      (ρs : List Ty) (Γ : LftCtx),
      SubstOkS D Δ Δ_d T_d αs ρs
        (((Γ_d.freshBelow γ_d).extend βs (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ) Γ →
      (τs'[k].open (βs.map some)).WellFormedLayout D Δ_d →
      (τs[k].open (ιs.map some)).WellFormedLayout D Δ_d →
      SubtypeM D Δ Γ ∅ .fnptr
        ((τs'[k].open (βs.map some)).substDecl T_d (αs.map LftVar.ofOpt) ρs)
        ((τs[k].open (ιs.map some)).substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (ihret : ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Ty) (Γ : LftCtx),
      SubstOkS D Δ Δ_d T_d αs ρs
        (((Γ_d.freshBelow γ_d).extend βs (LftVarConstraint.openFree (βs.map some) C')).freshBelow δ) Γ →
      (τ.open (ιs.map some)).WellFormedLayout D Δ_d →
      (τ'.open (βs.map some)).WellFormedLayout D Δ_d →
      SubtypeM D Δ Γ ∅ .fnptr
        ((τ.open (ιs.map some)).substDecl T_d (αs.map LftVar.ofOpt) ρs)
        ((τ'.open (βs.map some)).substDecl T_d (αs.map LftVar.ofOpt) ρs))
    {T_d : TypeDecl} {αs : List (Option Lifetime)} {ρs : List Ty} {Γ : LftCtx}
    (hΓ : SubstOkS D Δ Δ_d T_d αs ρs Γ_d Γ)
    (h₀ : τ_fn.WellFormedLayout D Δ_d)
    (h₁ : τ'_fn.WellFormedLayout D Δ_d) :
    SubtypeM D Δ Γ ∅ m
      (τ_fn.substDecl T_d (αs.map LftVar.ofOpt) ρs)
      (τ'_fn.substDecl T_d (αs.map LftVar.ofOpt) ρs) := by
  obtain ⟨C₀, τs₀, τ₀, rfl⟩ := Ty.eq_fnPtr_of_mapOptLifetimes hv₀
  obtain ⟨C₀', τs₀', τ₀', rfl⟩ := Ty.eq_fnPtr_of_mapOptLifetimes hv₁
  simp only [Ty.mapOptLifetimes, Ty.fnPtr.injEq] at hv₀ hv₁
  obtain ⟨-, rfl, rfl, rfl⟩ := hv₀
  obtain ⟨-, rfl, rfl, rfl⟩ := hv₁
  have hρc : ∀ v ∈ ρs, v.Closed := fun v hv => Ty.WellFormed.closed v (hΓ.args v hv)
  have hρ0 : ρs.map (Ty.shiftLft 0) = ρs := Tys.shiftLft_of_closed hρc 0
  have hsd : ∀ (m : Nat) (X : List LftVarConstraint) (ys : List Ty) (y : Ty),
      (Ty.fnPtr m X ys y).substDecl T_d (αs.map LftVar.ofOpt) ρs =
        .fnPtr m (T_d.substConstraints (αs.map LftVar.ofOpt) X)
          (ys.map (Ty.substDecl T_d (αs.map LftVar.ofOpt) ρs))
          (y.substDecl T_d (αs.map LftVar.ofOpt) ρs) := by
    intro m X ys y
    simp only [Ty.substDecl, LftVar.map_map_ofOpt_shift, hρ0]
  rw [hsd, hsd]
  set S₀ : Ty := .fnPtr n (T_d.substConstraints (αs.map LftVar.ofOpt) C₀)
    (τs₀.map (Ty.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (τ₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) with hS₀
  set S₁ : Ty := .fnPtr n' (T_d.substConstraints (αs.map LftVar.ofOpt) C₀')
    (τs₀'.map (Ty.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (τ₀'.substDecl T_d (αs.map LftVar.ofOpt) ρs) with hS₁
  obtain ⟨γ, hγΓ⟩ := Infinite.exists_notMem_finset (Γ.lifetimes ∪ S₀.fullLifetimes ∪ S₁.fullLifetimes)
  obtain ⟨γs, hγs⟩ := Fresh.exists ((Γ.freshBelow γ).lifetimes ∪ S₀.fullLifetimes ∪
    S₁.fullLifetimes ∪ (αs.filterMap id).toFinset) n'
  have hlenγ : γs.length = βs.length := hγs.1.trans hfr.1.symm
  have hnd : βs.Nodup := hfr.2.1
  have hγd_live : γ_d ∉ Γ_d.live := fun hm =>
    hγ (by simp only [Finset.mem_union]; exact Or.inl (Or.inl (LftCtx.live_sub_lifetimes Γ_d _ hm)))
  have hβd : ∀ β ∈ βs, β ∉ (Γ_d.freshBelow γ_d).live := fun β hb hm =>
    hfr.not_mem hb (by
      have := LftCtx.live_sub_lifetimes _ β hm
      simp only [Finset.mem_union]; tauto)
  have hγdβ : γ_d ∉ βs := fun hm =>
    hfr.not_mem hm (by
      have := LftCtx.mem_lifetimes_freshBelow Γ_d γ_d
      simp only [Finset.mem_union]; tauto)
  have hγs_live : ∀ z ∈ γs, z ∉ (Γ.freshBelow γ).live := fun z hz hm =>
    hγs.not_mem hz (by
      have := LftCtx.live_sub_lifetimes _ z hm
      simp only [Finset.mem_union]; tauto)
  have hγα : ∀ z ∈ γs, some z ∉ αs := fun z hz hm =>
    hγs.not_mem hz (by
      have : z ∈ (αs.filterMap id).toFinset :=
        List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_, hm, rfl⟩)
      simp only [Finset.mem_union]; tauto)
  have hβl : ∀ β ∈ βs, β ∉ Γ_d.live := fun β hb hm => hβd β hb (Finset.mem_insert_of_mem hm)
  set g_d := Γ_d.replaceDead γ_d with hg_d
  set g := Γ.replaceDead γ with hg
  set F := βs.toFinset ∪ insert γ_d Γ_d.live with hF
  set f := replaceArg T_d αs Γ_d Γ γ_d γ βs γs with hf
  set T' := T_d.withLfts F.toList with hT'
  set As := F.toList.map f with hAs
  have hfun : T'.lftArg As = f := replaceArg_lftArg
  have hβmap : (βs.map some).map (·.bind (T'.lftArg As)) = γs.map some := by
    rw [hfun]
    refine List.ext_getElem (by simp [hlenγ]) (fun i h₁ h₂ => ?_)
    have hi : i < βs.length := by simpa using h₁
    have hiγ : i < γs.length := by omega
    simp only [List.getElem_map, Option.bind_some, hf, replaceArg, ite_eq_left (List.getElem_mem hi),
      hnd.idxOf_getElem, List.getElem?_eq_getElem hiγ]
  have hnone : (g_d none).bind (T'.lftArg As) = g (none.bind (T_d.lftArg αs)) := by
    rw [hfun]; exact replaceArg_none hγdβ
  have hsome : ∀ x,
      (g_d (some x)).bind (T'.lftArg As) = g ((some x).bind (T_d.lftArg αs)) := by
    intro x
    rw [hfun]
    exact replaceArg_some hΓ.lft hγdβ hβl hγd_live x
  have hC₁eq := LftVarConstraint.openFree_replace_comm αs As g_d g hβmap C₀' hnone
    (fun x _ => hsome x)
  have hS := hΓ.replace hD hγd_live hβd hnd hlenγ hγs_live hγα
    (LftVarConstraint.openFree (βs.map some) (LftVarConstraint.mapFree g_d C₀'))
  have hctx : (LftVarConstraint.openFree (βs.map some) (LftVarConstraint.mapFree g_d C₀')).map
      (LftOptConstraint.bindMap f) = LftVarConstraint.openFree (γs.map some)
        (LftVarConstraint.mapFree g (T_d.substConstraints (αs.map LftVar.ofOpt) C₀')) := by
    rw [← hC₁eq, hfun]
  rw [hctx] at hS
  have hW₀ : (Ty.fnPtr n (LftVarConstraint.mapFree g_d C₀) (τs₀.map (Ty.mapOptLifetimes g_d))
      (τ₀.mapOptLifetimes g_d)).WellFormedLayout D Δ_d := by
    simpa only [Ty.mapOptLifetimes] using h₀.mapOpt hD g_d
  have hW₁ : (Ty.fnPtr n' (LftVarConstraint.mapFree g_d C₀')
      (τs₀'.map (Ty.mapOptLifetimes g_d)) (τ₀'.mapOptLifetimes g_d)).WellFormedLayout D Δ_d := by
    simpa only [Ty.mapOptLifetimes] using h₁.mapOpt hD g_d
  obtain ⟨-, hw₀s, hw₀⟩ := Ty.WellFormedLayout.fnPtr_at hD hW₀ hιlen
  obtain ⟨hclr₁, hW₁s, hW₁τ⟩ := Ty.WellFormedLayout.fnPtr_at hD hW₁ hfr.1
  obtain ⟨hcl₁', -, -⟩ := Ty.WellFormedLayout.fnPtr_at hD h₁ hγs.1
  have hcl : ∀ (l : List Lifetime) (X : List LftVarConstraint),
      LftVarConstraint.Closed (LftVarConstraint.open (l.map some) 0 X) →
      LftVarConstraint.Closed (LftVarConstraint.open (l.map some) 0
        (LftVarConstraint.mapFree g (T_d.substConstraints (αs.map LftVar.ofOpt) X))) := by
    intro l X hX
    rw [TypeDecl.substConstraints_ofOpt_eq_mapFree, LftVarConstraint.mapFree_comp]
    have h1 := (LftVarConstraint.closed_mapFree_iff
      (fun α => g (α.bind (T_d.lftArg αs))) _).mpr hX
    rw [LftVarConstraint.mapFree_openBody_gen] at h1
    exact (LftVarConstraint.closed_openLft_congr (k := 0) (by simp) _).mp h1
  -- `δ` is fresh for the source premise context, which kills nothing
  have hlv : ∀ (Θ : LftCtx) x, x ∈ Θ.live → x ∈ Θ.lifetimes := fun Θ x hx =>
    LftCtx.live_sub_lifetimes Θ x hx
  simp only [Finset.mem_union, not_or] at hδ
  obtain ⟨⟨hδΓd, -⟩, -⟩ := hδ
  have hδl : δ ∉ ((Γ_d.freshBelow γ_d).extend βs (LftVarConstraint.openFree (βs.map some)
      (LftVarConstraint.mapFree g_d C₀'))).live := fun hm => hδΓd (hlv _ _ hm)
  have hδγd : δ ≠ γ_d := fun he => hδl (by
    rw [he]; exact LftCtx.mem_extend_replaced_live hclr₁ (Or.inl (Finset.mem_insert_self _ _)))
  have hδβ : δ ∉ βs := fun hm => hδl (LftCtx.mem_extend_replaced_live hclr₁ (Or.inr hm))
  -- the target `δ'`
  set Γ₂ := (Γ.freshBelow γ).extend γs (LftVarConstraint.openFree (γs.map some)
    (LftVarConstraint.mapFree g (T_d.substConstraints (αs.map LftVar.ofOpt) C₀'))) with hΓ₂
  obtain ⟨δ', hδ'⟩ := Infinite.exists_notMem_finset (Γ₂.lifetimes ∪ S₀.fullLifetimes ∪
    S₁.fullLifetimes ∪ (Γ.freshBelow γ).lifetimes ∪ γs.toFinset ∪ (αs.filterMap id).toFinset)
  simp only [Finset.mem_union, List.mem_toFinset, not_or] at hδ'
  obtain ⟨⟨⟨⟨⟨hδ'Γ₂, hδ'S₀⟩, hδ'S₁⟩, hδ'Γ⟩, hδ'γs⟩, hδ'α⟩ := hδ'
  have hsubl : ∀ o, ∃ y, g o = some y ∧ y ∈ (Γ.freshBelow γ).live := by
    intro o
    by_cases hd : LftDead Γ o
    · exact ⟨γ, by rw [hg, LftCtx.replaceDead, ite_eq_left hd], Finset.mem_insert_self _ _⟩
    · rcases o with _ | x
      · exact absurd (.emptyDead rfl) hd
      · refine ⟨x, by rw [hg, LftCtx.replaceDead, ite_eq_right hd], Finset.mem_insert_of_mem ?_⟩
        by_contra hn
        exact hd (.dead rfl hn)
  have hclt := hcl γs C₀' hcl₁'
  have hΓ₂live : ∀ y, y ∈ (Γ.freshBelow γ).live ∨ y ∈ γs → y ∈ Γ₂.live := fun y hy =>
    LftCtx.mem_extend_replaced_live (C := T_d.substConstraints (αs.map LftVar.ofOpt) C₀') hclt hy
  have hfδ : ∀ x, f x ≠ some δ' := by
    intro x hx
    simp only [hf, replaceArg] at hx
    split_ifs at hx with h1 h2 h3
    · exact hδ'γs (List.mem_of_getElem? hx)
    · cases hx; exact hδ'Γ (LftCtx.mem_lifetimes_freshBelow Γ _)
    · rw [LftCtx.replaceDead] at hx
      split_ifs at hx
      · cases hx; exact hδ'Γ (LftCtx.mem_lifetimes_freshBelow Γ _)
      · exact hδ'α (List.mem_filterMap.mpr ⟨_, TypeDecl.lftArg_some_mem hx, rfl⟩)
  have hflive : ∀ x ∈ ((Γ_d.freshBelow γ_d).extend βs (LftVarConstraint.openFree (βs.map some)
      (LftVarConstraint.mapFree g_d C₀'))).live, ∃ y, f x = some y ∧ y ∈ Γ₂.live := by
    intro x hx
    rcases LftCtx.mem_extend_live hx with hx | hx
    · rcases Finset.mem_insert.mp hx with hxe | hx
      · refine ⟨γ, ?_, hΓ₂live _ (Or.inl (Finset.mem_insert_self _ _))⟩
        rw [hxe]
        simp [hf, replaceArg, hγdβ]
      · have hxβ : x ∉ βs := fun hm => hβd x hm (Finset.mem_insert_of_mem hx)
        have hxγ : x ≠ γ_d := fun he => hγd_live (he ▸ hx)
        obtain ⟨y, hy, hyl⟩ := hsubl (T_d.lftArg αs x)
        refine ⟨y, ?_, hΓ₂live _ (Or.inl hyl)⟩
        simp only [hf, replaceArg, ite_eq_right hxβ, ite_eq_right hxγ, ite_eq_left hx, ← hg, hy]
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      have hiγ : i < γs.length := by omega
      refine ⟨γs[i], ?_, hΓ₂live _ (Or.inr (List.getElem_mem hiγ))⟩
      simp only [hf, replaceArg, List.getElem_mem, ite_true, hnd.idxOf_getElem,
        List.getElem?_eq_getElem hiγ]
  have hS₃ := hΓ.replaceδ hD hγd_live hβd hnd hlenγ hγs_live hγα
    (LftVarConstraint.openFree (βs.map some) (LftVarConstraint.mapFree g_d C₀')) hδl
    (by rw [hctx]; exact hflive) hfδ
  rw [hctx] at hS₃
  -- the δ-extended declaration
  set f' : Lifetime → Option Lifetime := fun x => if x = δ then some δ' else f x with hf'
  set T'' := T_d.withLfts (insert δ F).toList with hT''
  set As'' := (insert δ F).toList.map f' with hAs''
  have hfun'' : T''.lftArg As'' = f' := by
    funext x
    rw [hT'', hAs'', TypeDecl.withLfts_lftArg]
    split_ifs with hx
    · rfl
    · have hxδ : x ≠ δ := fun he => hx (he ▸ Finset.mem_insert_self _ _)
      have hxF : x ∉ F := fun hm => hx (Finset.mem_insert_of_mem hm)
      have := congrFun hfun x
      rw [hT', hAs, TypeDecl.withLfts_lftArg, ite_eq_right hxF] at this
      simp only [hf', ite_eq_right hxδ]
      exact this
  have hbind : ∀ o : Option Lifetime, o ≠ some δ → o.bind (T''.lftArg As'') = o.bind f := by
    intro o ho
    rw [hfun'']
    rcases o with _ | x
    · rfl
    · simp only [Option.bind_some, hf']
      exact ite_eq_right (fun (he : x = δ) => ho (by rw [he]))
  have hgd : ∀ x, g_d (some x) ≠ some δ := fun x he => by
    rw [hg_d, LftCtx.replaceDead] at he
    split_ifs at he with hd
    · exact hδγd (Option.some.inj he).symm
    · have hx : x ∈ Γ_d.live := by
        by_contra hn
        exact hd (.dead rfl hn)
      rw [Option.some.inj he] at hx
      exact hδl (LftCtx.mem_extend_replaced_live hclr₁
        (Or.inl (Finset.mem_insert_of_mem hx)))
  have hgdn : g_d none ≠ some δ := fun he => by
    rw [hg_d, LftCtx.replaceDead, ite_eq_left (.emptyDead rfl)] at he
    exact hδγd (Option.some.inj he).symm
  have hnone'' : (g_d none).bind (T''.lftArg As'') = g (none.bind (T_d.lftArg αs)) := by
    rw [hbind _ hgdn, ← hfun]; exact hnone
  have hsome'' : ∀ x,
      (g_d (some x)).bind (T''.lftArg As'') = g ((some x).bind (T_d.lftArg αs)) := by
    intro x
    rw [hbind _ (hgd x), ← hfun]; exact hsome x
  have hβmap'' : (βs.map some).map (·.bind (T''.lftArg As'')) = γs.map some := by
    rw [← hβmap]
    refine List.map_congr_left fun a ha => ?_
    obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp ha
    rw [hbind _ (fun (he : some β = some δ) => hδβ ((Option.some.inj he) ▸ hβ)), hfun]
  set ιs' := ιs.map (fun x => (f' x).getD x) with hιs'
  have hιlive' : ∀ ι ∈ ιs, ∃ y, f' ι = some y ∧ y ∈ (Γ₂.freshBelow δ').live := by
    intro ι hι
    by_cases hιδ : ι = δ
    · exact ⟨δ', by simp only [hf', ite_eq_left hιδ], Finset.mem_insert_self _ _⟩
    · rcases Finset.mem_insert.mp (hιlive ι hι) with h | h
      · exact absurd h hιδ
      · obtain ⟨y, hy, hyl⟩ := hflive ι h
        exact ⟨y, by simp only [hf', ite_eq_right hιδ, hy], Finset.mem_insert_of_mem hyl⟩
  have hιmap : (ιs.map some).map (·.bind (T''.lftArg As'')) = ιs'.map some := by
    rw [hfun'', hιs', List.map_map, List.map_map]
    refine List.map_congr_left fun ι hι => ?_
    obtain ⟨y, hy, -⟩ := hιlive' ι hι
    simp only [Function.comp_apply, Option.bind_some, hy, Option.getD_some]
  have hιs'len : ιs'.length = n := by simp [hιs', hιlen]
  have hlive_rule : ∀ ι ∈ ιs', LftLive (Γ₂.freshBelow δ') ι := by
    intro ι hι
    obtain ⟨ι₀, hι₀, rfl⟩ := List.mem_map.mp hι
    obtain ⟨y, hy, hyl⟩ := hιlive' ι₀ hι₀
    simp only [hy, Option.getD_some]
    exact hyl
  obtain ⟨hcl₀', -, -⟩ := Ty.WellFormedLayout.fnPtr_at hD h₀ hιs'len
  have hC₀eq'' := LftVarConstraint.openFree_replace_comm αs As'' g_d g hιmap C₀ hnone''
    (fun x _ => hsome'' x)
  have hcomp'' : ∀ (l l' : List Lifetime),
      (l.map some).map (·.bind (T''.lftArg As'')) = l'.map some → ∀ y₀ : Ty,
      (∀ x ∈ y₀.fullLifetimes,
        (g_d (some x)).bind (T''.lftArg As'') = g ((some x).bind (T_d.lftArg αs))) →
      ((y₀.mapOptLifetimes g_d).open (l.map some)).substDecl T'' (As''.map LftVar.ofOpt)
        (ρs.map (Ty.mapOptLifetimes g)) =
      ((y₀.substDecl T_d (αs.map LftVar.ofOpt) ρs).mapOptLifetimes g).open (l'.map some) :=
    fun l l' hl y₀ hy => Ty.substDecl_replace_comm (T_d := T_d) (T' := T'') rfl αs As'' hρc
      g_d g hl y₀ hnone'' hy
  have hr₀ : Ty.replaceDead Γ γ S₀ = .fnPtr n
      (LftVarConstraint.mapFree g (T_d.substConstraints (αs.map LftVar.ofOpt) C₀))
      ((τs₀.map (Ty.substDecl T_d (αs.map LftVar.ofOpt) ρs)).map (Ty.mapOptLifetimes g))
      ((τ₀.substDecl T_d (αs.map LftVar.ofOpt) ρs).mapOptLifetimes g) := by
    simp only [hS₀, hg, Ty.replaceDead, Ty.mapOptLifetimes]
  have hr₁ : Ty.replaceDead Γ γ S₁ = .fnPtr n'
      (LftVarConstraint.mapFree g (T_d.substConstraints (αs.map LftVar.ofOpt) C₀'))
      ((τs₀'.map (Ty.substDecl T_d (αs.map LftVar.ofOpt) ρs)).map (Ty.mapOptLifetimes g))
      ((τ₀'.substDecl T_d (αs.map LftVar.ofOpt) ρs).mapOptLifetimes g) := by
    simp only [hS₁, hg, Ty.replaceDead, Ty.mapOptLifetimes]
  refine SubtypeM.fnPtrOld (γ := γ) (βs := γs) (δ := δ') (ιs := ιs')
    (Ty.not_mem_union_lifetimes_of_full hγΓ) rfl hr₀ hr₁ (by simpa using hlen)
    (hγs.mono ((Ty.union_lifetimes_subset_fullLifetimes _ _ _).trans
      Finset.subset_union_left))
    hclt rfl (by
      simp only [Finset.mem_union, not_or]
      exact ⟨⟨hδ'Γ₂, fun hm => hδ'S₀ (Ty.lifetimes_subset_fullLifetimes _ hm)⟩,
        fun hm => hδ'S₁ (Ty.lifetimes_subset_fullLifetimes _ hm)⟩) rfl
    hιs'len hlive_rule (hcl ιs' C₀ hcl₀') ?_ (fun k hk => ?_) ?_
  · rw [← hC₀eq'']
    intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    exact hS₃.lft.1 (hsat c₀ hc₀)
  · have hk₀ : k < τs₀.length := by simpa using hk
    have hk₁ : k < τs₀'.length := by simp at hlen; omega
    simp only [List.getElem_map]
    rw [← hcomp'' βs γs hβmap'' τs₀'[k] (fun x _ => hsome'' x),
      ← hcomp'' ιs ιs' hιmap τs₀[k] (fun x _ => hsome'' x)]
    have hk₀' : k < (τs₀.map (Ty.mapOptLifetimes g_d)).length := by simpa using hk₀
    have := ihargs k (by simpa using hk₀) T'' As'' (ρs.map (Ty.mapOptLifetimes g)) _ hS₃
      (by
        have hk₁' : k < (τs₀'.map (Ty.mapOptLifetimes g_d)).length := by simpa using hk₁
        simpa only [List.getElem_map] using hW₁s _ (List.getElem_mem hk₁'))
      (by simpa only [List.getElem_map] using hw₀s _ (List.getElem_mem hk₀'))
    simpa only [List.getElem_map] using this
  · rw [← hcomp'' ιs ιs' hιmap τ₀ (fun x _ => hsome'' x),
      ← hcomp'' βs γs hβmap'' τ₀' (fun x _ => hsome'' x)]
    exact ihret T'' As'' _ _ hS₃ hw₀ hW₁τ

/-- The regular and forgettability cases of the `substDecl` induction.

    `Subtype`, `SubtypeV` and `Forgettable` form one mutual family, so their
    recursors take the *same* minor premises but each returns only its own
    motive. Transporting a `Subtype` and transporting a `Forgettable` through a
    declaration's instantiation therefore need identical case analyses; this
    macro holds them once so the two theorems below can each apply their own
    recursor, at well-formed endpoints (`Ty.WellFormedLayout`), without duplicating ~250
    lines of proof. The shared
    premise of `Subtype-SharedBorrow` goes through `SharedSubtype.substDeclS`, so the
    shared motives of these recursions are trivial. -/
local syntax "substDeclCasesR" : tactic

/-- Well-formedness of a component of the endpoints `hw₀`/`hw₁` of the current case. -/
local syntax "wf_sub" : tactic

set_option hygiene false in
public meta section
macro_rules
  | `(tactic| wf_sub) => `(tactic| (
      try simp only [Ty.WellFormedLayout.tuple_iff, Ty.WellFormedLayout.mutBorrow_iff,
        Ty.WellFormedLayout.shrBorrow_iff, Ty.WellFormedLayout.mutLoan_iff,
        Ty.WellFormedLayout.shrLoan_iff, Ty.WellFormedLayout.resLoan_iff,
        Ty.WellFormedLayout.resBorrow_iff, Ty.WellFormedLayout.box_iff,
        Ty.WellFormedLayout.bot_iff, Ty.WellFormedLayout.ifThenElse_iff,
        Ty.WellFormedLayout.adt_iff, Ty.WellFormedLayout.cons_iff] at *
      try casesm* _ ∧ _
      try and_intros
      all_goals (first
        | solve_by_elim [List.getElem_mem, Compat.symm]
        | fail "wf_sub: could not prove the well-formedness of a component")))
end

set_option hygiene false in
public meta section
macro_rules
  | `(tactic| substDeclCasesR) => `(tactic| (
      case literalValue =>
          intros; rename_i he₀ he₁ T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst he₀; subst he₁
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Literal.Val.toType]
          exact .literalValue rfl rfl
      case symbolicElim =>
          intros; subst_vars
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          exact .symbolicElim rfl rfl (by decide)
      case symbolicSubtype =>
          intros; rename_i he₀ he₁ hs ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst he₀; subst he₁
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          exact .symbolicSubtype rfl rfl (by decide)
            (by simpa only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt] using ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
      case ifThenElse =>
          intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst he₀; subst he₁
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          exact .ifThenElse rfl rfl (ih₀ T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)) (ih₁ T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
      case fSymbolic =>
          intros; subst_vars
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          exact .symbolic rfl
      case fIfThenElse =>
          intros; rename_i he hs₀ hs₁ ih₀ ih₁ T_d αs ρs Γ hΓ h₀
          have hw₀ := h₀
          replace h₀ := hw₀.arityOk
          subst he
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          exact .ifThenElse rfl (ih₀ T_d αs ρs Γ hΓ (by wf_sub)) (ih₁ T_d αs ρs Γ hΓ (by wf_sub))
      case resLoan =>
          intros; rename_i he₀ he₁ hα hβ _ _ _ ihp ihc ihf T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst he₀; subst he₁
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Ty.ArityOk] at h₀ h₁ ⊢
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
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Ty.ArityOk] at h₀ h₁ ⊢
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
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          apply SubtypeM.resLoanActivate rfl rfl (by decide) (hΓ.lft.2 hd)
            (Compat.substDeclL hD hΓ.len hΓ.argsL hcf (by wf_sub) (by wf_sub))
          simpa only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Finset.image_empty] using
            ih T_d αs ρs Γ hΓ (by wf_sub)
      case resBorrowActivate =>
          intros; rename_i he₀ he₁ hd T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst he₀; subst he₁
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          exact .resBorrowActivate rfl rfl (by decide) (hΓ.lft.2 hd)
      case resLoanDeadRight =>
          intros; rename_i he₀ he₁ hd hpc hcf T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst he₀; subst he₁
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          exact .resLoanDeadRight rfl rfl (by decide) (hΓ.lft.2 hd)
            (Compat.substDeclL hD hΓ.len hΓ.argsL hpc (by wf_sub) (by wf_sub))
            (Compat.substDeclL hD hΓ.len hΓ.argsL hcf (by wf_sub) (by wf_sub))
      case resBorrowRight =>
          intros; rename_i he₀ he₁ _ _ _ _ _ _ _
          subst he₀; subst he₁
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          exact .resBorrowRight rfl rfl
      case fResLoan =>
          intros; rename_i hv _ _ ihc ihf T_d αs ρs Γ hΓ h₀
          have hw₀ := h₀
          replace h₀ := hw₀.arityOk
          subst hv
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          apply Forgettable.resLoan rfl
          · simpa only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt] using ihc T_d αs ρs Γ hΓ (by wf_sub)
          · simpa only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt] using ihf T_d αs ρs Γ hΓ (by wf_sub)
      case fResBorrow =>
          intros; rename_i hv _ ih T_d αs ρs Γ hΓ h₀
          have hw₀ := h₀
          replace h₀ := hw₀.arityOk
          subst hv
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          apply Forgettable.resBorrow rfl
          simpa only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt] using ih T_d αs ρs Γ hΓ (by wf_sub)
      case refl =>
          intros; rename_i he₀ _ _ _ _ _ _ _
          exact .reflOld (by rw [he₀])
      case transRule =>
          /- The middle value's arity invariant comes from the first premise. -/
          intros; rename_i hs₀ _ ih₀ ih₁ T_d αs ρs Γ hΓ h₀ h₂
          have hw₀ := h₀; have hw₁ := h₂
          replace h₀ := hw₀.arityOk; replace h₂ := hw₁.arityOk
          have hwm := (hs₀.wellFormedLayout_iff hD).mp hw₀
          exact SubtypeM.trans (ih₀ T_d αs ρs Γ hΓ hw₀ hwm) (ih₁ T_d αs ρs Γ hΓ hwm hw₁)
      case mutBorrow =>
          intros; rename_i hv₀ hv₁ hge _ _ ihp ihc T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Ty.ArityOk] at h₀ h₁ ⊢
          /- The promise sits at `∅`, which is fixed by the renaming; the
             current value's filtered index travels along it. -/
          have hsp := ihp T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
          have hsc := ihc T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
          rw [Finset.image_empty] at hsp
          exact .mutBorrow rfl rfl (hΓ.lft.1 hge) hsp
            (hsc.change_alpha (LftSet.filterLe_image hΓ.lft.1))
      case shrBorrow =>
          intros; rename_i hv₀ hv₁ hge hs T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Ty.ArityOk] at h₀ h₁ ⊢
          exact .shrBorrow rfl rfl (hΓ.lft.1 hge) (SharedSubtype.substDeclS hD hs Γ hΓ.toS (by wf_sub) (by wf_sub))
      case mutLoan =>
          intros; rename_i hv₀ hv₁ hle _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Ty.ArityOk] at h₀ h₁ ⊢
          exact .mutLoan rfl rfl (hΓ.lft.1 hle) (ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
      case shrLoan =>
          intros; rename_i hv₀ hv₁ hle _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Ty.ArityOk] at h₀ h₁ ⊢
          /- The premise sits at `insert β Α`, and the renaming distributes over
             `insert`, which is exactly the index the rebuilt rule needs. -/
          have hin := ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
          rw [Finset.image_insert] at hin
          exact .shrLoanOld rfl rfl (hΓ.lft.1 hle) hin
      case shrLoanSubsumed =>
          intros; rename_i hv₀ hv₁ hmem hle _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Ty.ArityOk] at h₀ ⊢
          exact .shrLoanSubsumedOld rfl rfl (by decide) (Finset.mem_image_of_mem _ hmem)
            (hΓ.lft.1 hle) (ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
      case box =>
          intros; rename_i hv₀ hv₁ _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Ty.ArityOk] at h₀ h₁ ⊢
          exact .box rfl rfl (ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
      case tuple =>
          intros; rename_i hv₀ hv₁ hlen _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Ty.ArityOk] at h₀ h₁ ⊢
          refine .tuple rfl rfl (by simpa using hlen) (fun i hi => ?_)
          simp only [List.length_map] at hi
          simp only [List.getElem_map]
          exact ih i hi T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
      case bot =>
          intros; rename_i hv₀ hv₁ _ hcp ihf T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          exact .botOld rfl rfl (ihf T_d αs ρs Γ hΓ (by wf_sub))
            (Compat.substDeclL hD hΓ.len hΓ.argsL hcp (by wf_sub) (by wf_sub)) nofun
      case mutLoanDeadLeft =>
          intros; rename_i hv₀ hv₁ hdead _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Ty.ArityOk] at h₀ ⊢
          exact .mutLoanDeadLeftOld rfl rfl (by decide) (hΓ.lft.2 hdead) (ih T_d αs ρs Γ hΓ (by wf_sub)
              (by wf_sub))
      case shrLoanDeadLeft =>
          intros; rename_i hv₀ hv₁ hdead _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Ty.ArityOk] at h₀ ⊢
          exact .shrLoanDeadLeftOld rfl rfl (by decide) (hΓ.lft.2 hdead) (ih T_d αs ρs Γ hΓ (by wf_sub)
              (by wf_sub))
      case mutLoanRightForget =>
          intros; rename_i hv₀ hv₁ _ _ ihsub ihf T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Ty.ArityOk] at h₁ ⊢
          exact .mutLoanRightForgetOld rfl rfl (by decide) (ihsub T_d αs ρs _ (hΓ.kill _) (by wf_sub) (by
              wf_sub)) (ihf T_d αs ρs Γ hΓ (by wf_sub))
      case mutLoanRight =>
          intros; rename_i hv₀ hv₁ _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Ty.ArityOk] at h₁ ⊢
          exact .mutLoanRightOld rfl rfl (ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
      case shrLoanRight =>
          intros; rename_i hv₀ hv₁ _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Ty.ArityOk] at h₁ ⊢
          have hin := ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
          rw [Finset.image_insert] at hin
          exact .shrLoanRightOld rfl rfl hin
      case mutBorrowDeadRight =>
          intros; rename_i hv₀ hv₁ hdead _ hpc hc ihf T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          have hc' := Compat.substDeclL hD hΓ.len hΓ.argsL hc (αs := αs) (by wf_sub) (by wf_sub)
          have hpc' := Compat.substDeclL hD hΓ.len hΓ.argsL hpc (αs := αs) (by wf_sub) (by wf_sub)
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
            at hc' ⊢
          exact .mutBorrowDeadRightOld rfl rfl (by decide) (hΓ.lft.2 hdead)
            (ihf T_d αs ρs Γ hΓ (by wf_sub)) hpc' hc'
      case shrBorrowDeadRight =>
          intros; rename_i hv₀ hv₁ hdead _ hc ihf T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          have hc' := Compat.substDeclL hD hΓ.len hΓ.argsL hc (αs := αs) (by wf_sub) (by wf_sub)
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
            at hc' ⊢
          exact .shrBorrowDeadRightOld rfl rfl (by decide) (hΓ.lft.2 hdead)
            (ihf T_d αs ρs Γ hΓ (by wf_sub)) hc'
      case adt =>
          intros
          rename_i T_a T_da αsa αs'a τsa τs'a hv₀ hv₁ hd hlenα hcomp hlenτ hargs ih T_d αs ρs Γ hΓ
            h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          subst hv₀; subst hv₁
          simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt]
          refine .adtOld rfl rfl hd (by simpa using hlenα) (fun i hi => ?_)
            (by simpa using hlenτ) (fun j hj => ?_)
          · simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact LftComp.substDecl hΓ.lft (hcomp i hi)
          · simp only [List.length_map] at hj
            simp only [List.getElem_map]
            by_cases hcj : T_da.varIsCall j = true
            · have hM : T_da.adtMode j .regular = .fnptr := by
                unfold TypeDecl.adtMode; rw [ite_eq_left hcj]
              have haj := hargs j hj
              rw [hM] at haj ⊢
              exact haj.substDeclFn hD hΓ.toS (by wf_sub) (by wf_sub)
            · have hM : T_da.adtMode j .regular = .regular := by
                unfold TypeDecl.adtMode; rw [ite_eq_right hcj]
              rw [hM]
              exact SubtypeMode.casesOn_of_eq_regular
                (Q := fun a => SubtypeMV D Δ_d _ a (T_da.tyVarVariance j) τsa[j] τs'a[j]) (ih j hj)
                hM T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
      case cons =>
          intros; rename_i hv₀ hv₁ hlenτ hcompat hlenυ _ ih T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Ty.ArityOk] at h₀ h₁ ⊢
          obtain ⟨T_d₀, hd₀, hlen₀, hτ₀, hυ₀⟩ := h₀
          obtain ⟨T_d₁, hd₁, hlen₁, hτ₁, hυ₁⟩ := h₁
          refine .cons rfl rfl (by simpa using hlenτ) ?_ (by simpa using hlenυ) (fun k hk => ?_)
          · intro j hj
            simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact Compat.substDeclL hD hΓ.len hΓ.argsL (hcompat j hj) (by wf_sub) (by wf_sub)
          · simp only [List.length_map] at hk
            simp only [List.getElem_map]
            exact ih k hk T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
      case consAdt =>
          intros
          rename_i τf hv₀ hv₁ hd hlenα hlenτ hcompat hn hτf hlenυ _ ih hcarity hex T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Ty.ArityOk] at h₀ h₁ ⊢
          obtain ⟨T_d₀, hd₀, hlen₀, hτ₀, hυ₀⟩ := h₀
          obtain ⟨T_d₁, hd₁, hlen₁, hτ₁⟩ := h₁
          obtain rfl := hd₁.unique hd
          have harity : Tys.ArityOk D τf := by
            rw [← hτf]; exact TypeDecl.fieldTypes_arityOk hD hd hτ₁
          have hwτf : ∀ k (hk : k < τf.length), τf[k].WellFormedLayout D Δ_d := by
            subst hτf; exact TypeDecl.fieldTypes_wellFormedLayout hD hd hw₁
          have hsub := le_of_eq hlen₁
          refine .consAdtOld rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ) ?_ hn rfl ?_ ?_
              (by simpa using hcarity) hex
          · intro j hj
            simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact Compat.substDeclL hD hΓ.len hΓ.argsL (hcompat j hj) (by wf_sub) (by wf_sub)
          · rw [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf]
            simpa using hlenυ
          · intro k hk
            simp only [List.length_map] at hk
            simp only [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf, List.getElem_map]
            exact ih k hk T_d αs ρs Γ hΓ (by wf_sub)
              (hwτf k _)
      case adtStruct =>
          intros
          rename_i τf hv₀ hv₁ hd hlenα hone hlenτ hcompat hτf hlenυ _ ih hcarity hex T_d αs ρs Γ hΓ h₀ h₁
          have hw₀ := h₀; have hw₁ := h₁
          replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
          subst hv₀; subst hv₁
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Ty.ArityOk] at h₀ h₁ ⊢
          obtain ⟨T_d₀, hd₀, hlen₀, hτ₀⟩ := h₀
          obtain ⟨T_d₁, hd₁, hlen₁, hτ₁, hυ₁⟩ := h₁
          obtain rfl := hd₀.unique hd
          have harity : Tys.ArityOk D τf := by
            rw [← hτf]; exact TypeDecl.fieldTypes_arityOk hD hd hτ₀
          have hwτf : ∀ k (hk : k < τf.length), τf[k].WellFormedLayout D Δ_d := by
            subst hτf; exact TypeDecl.fieldTypes_wellFormedLayout hD hd hw₀
          have hsub := le_of_eq hlen₀
          refine .adtStructOld rfl rfl hd (by simpa using hlenα) hone (by simpa using hlenτ) ?_ rfl
            ?_ ?_ (by simpa using hcarity) hex
          · intro j hj
            simp only [List.length_map] at hj
            simp only [List.getElem_map]
            exact Compat.substDeclL hD hΓ.len hΓ.argsL (hcompat j hj) (by wf_sub) (by wf_sub)
          · rw [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf]
            simpa using hlenυ
          · intro k hk
            simp only [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf,
              List.length_map] at hk
            simp only [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf, List.getElem_map]
            exact ih k hk T_d αs ρs Γ hΓ
              (hwτf k _)
              (by wf_sub)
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
      case fSubtype =>
          intros; rename_i hsub _ ihs ihf T_d αs ρs Γ hΓ h₀
          have h₁ := (Subtype.wellFormedLayout_iff hD hsub).mp h₀
          exact .subtype (ihs T_d αs ρs Γ hΓ h₀ h₁) (ihf T_d αs ρs Γ hΓ h₁)
      case fVar =>
          intros; rename_i _ ins _ nm hv htv T_d αs ρs Γ hΓ h₀
          have hw₀ := h₀
          replace h₀ := hw₀.arityOk
          subst hv
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          /- The simulation supplies the type argument at `∅`; forgettability is
             monotone in the index, so it reads at the image index too. -/
          exact (hΓ.var nm htv).change_indices.of_empty_alpha
      case fBox =>
          intros; rename_i hv _ ih T_d αs ρs Γ hΓ h₀
          have hw₀ := h₀
          replace h₀ := hw₀.arityOk
          subst hv
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Ty.ArityOk] at h₀ ⊢
          exact .box rfl (ih T_d αs ρs Γ hΓ (by wf_sub))
      case fTuple =>
          intros; rename_i hv _ ih T_d αs ρs Γ hΓ h₀
          have hw₀ := h₀
          replace h₀ := hw₀.arityOk
          subst hv
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Ty.ArityOk] at h₀ ⊢
          refine .tuple rfl (fun i hi => ?_)
          simp only [List.length_map] at hi
          simp only [List.getElem_map]
          exact ih i hi T_d αs ρs Γ hΓ (by wf_sub)
      case fLit =>
          intros; rename_i hv T_d αs ρs Γ hΓ h₀
          have hw₀ := h₀
          replace h₀ := hw₀.arityOk
          subst hv
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          exact .lit rfl
      case fMutBorrow =>
          intros; rename_i hv _ _ ihsub ihf T_d αs ρs Γ hΓ h₀
          have hw₀ := h₀
          replace h₀ := hw₀.arityOk
          subst hv
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Ty.ArityOk] at h₀ ⊢
          /- The subtyping premise sits at `∅`, which the renaming fixes. -/
          have hsub := ihsub T_d αs ρs _ (hΓ.kill _) (by wf_sub) (by wf_sub)
          have hfc := ihf T_d αs ρs Γ hΓ (by wf_sub)
          rw [Finset.image_empty] at hsub
          exact .mutBorrow rfl hsub
            (hfc.change_alpha (LftSet.Retarget.of_mem_or_dead (LftSet.filterLe_image hΓ.lft.1)))
      case fShrBorrow =>
          intros; rename_i hv T_d αs ρs Γ hΓ h₀
          have hw₀ := h₀
          replace h₀ := hw₀.arityOk
          subst hv
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          exact .shrBorrow rfl
      case fMutLoan =>
          intros; rename_i hv _ hcond ih T_d αs ρs Γ hΓ h₀
          have hw₀ := h₀
          replace h₀ := hw₀.arityOk
          subst hv
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Ty.ArityOk] at h₀ ⊢
          exact .mutLoan rfl (ih T_d αs ρs Γ hΓ (by wf_sub)) (hcond.imp id (fun hd => hΓ.lft.2 hd))
      case fShrLoan =>
          intros; rename_i hv _ hcond ih T_d αs ρs Γ hΓ h₀
          have hw₀ := h₀
          replace h₀ := hw₀.arityOk
          subst hv
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Ty.ArityOk] at h₀ ⊢
          /- The subsuming loan of the third disjunct is renamed along with the
             index, so `Finset.mem_image_of_mem` names its instantiation. -/
          have hin := ih T_d αs ρs Γ hΓ (by wf_sub)
          rw [Finset.image_insert] at hin
          exact .shrLoanOld rfl hin (hcond.imp id (fun hc => hc.imp
            (fun hd => hΓ.lft.2 hd)
            (fun ⟨γ, hγ, hle⟩ => ⟨_, Finset.mem_image_of_mem _ hγ, hΓ.lft.1 hle⟩)))
      case fAdt =>
          intros; rename_i hv hd hlenα hlenτ hlftE _ ih T_d αs ρs Γ hΓ h₀
          have hw₀ := h₀
          replace h₀ := hw₀.arityOk
          subst hv
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Ty.ArityOk] at h₀ ⊢
          obtain ⟨_, _, _, h₀⟩ := h₀
          refine .adt rfl hd (by simpa only [List.length_map] using hlenα)
            (by simpa only [List.length_map] using hlenτ) ?_
            (fun j hj hcj => ?_)
          · obtain ⟨T_dβ, hdβ, hconsβ⟩ := AdtLftForgettable.iff.mp hlftE
            refine AdtLftForgettable.iff.mpr ⟨T_dβ, hdβ, fun c hc => ?_⟩
            have hle := hΓ.lft.1 (hconsβ c hc)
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
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Ty.ArityOk] at h₀ ⊢
          obtain ⟨_, _, _, _, h₀⟩ := h₀
          refine .cons rfl hd (by simpa only [List.length_map] using hlenτ) hn
            (by simpa only [List.length_map] using hlenυ) (fun k hk => ?_)
          simp only [List.length_map] at hk
          simp only [List.getElem_map]
          exact ih k hk T_d αs ρs Γ hΓ (by wf_sub)
      case fStruct =>
          intros; rename_i τf hv hd hlenα hlenτ hone hτf _ ih hex T_d αs ρs Γ hΓ h₀
          have hw₀ := h₀
          replace h₀ := hw₀.arityOk
          subst hv; subst hτf
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt, Ty.ArityOk] at h₀ ⊢
          obtain ⟨T_d₀, hd₀, hlen₀, hτ₀⟩ := h₀
          obtain rfl := hd₀.unique hd
          refine .structOld rfl hd (by simpa only [List.length_map] using hlenα)
            (by simpa only [List.length_map] using hlenτ) hone
            (TypeDecl.fieldTypes_substDecl hD hd (le_of_eq hlen₀)).symm
            (fun k hk => ?_) hex
          simp only [List.length_map] at hk
          simp only [List.getElem_map]
          exact ih k hk T_d αs ρs Γ hΓ
            (TypeDecl.fieldTypes_wellFormedLayout_of_args hD hd hlen₀
              (Ty.WellFormedLayout.adt_iff.mp hw₀).2.1 k hk)
      case fBot =>
          intros; rename_i hv T_d αs ρs Γ hΓ h₀
          have hw₀ := h₀
          replace h₀ := hw₀.arityOk
          subst hv
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          exact .bot rfl
      case fnPtr =>
          intros
          rename_i hγ hΓ_fb hv₀ hv₁ hlen hfr _ hΓ' hδ hΓ₃ hιlen hιlive _ hsat hpa hpr
            T_d αs ρs Γ hΓ h₀ h₁
          subst hΓ_fb hΓ' hΓ₃
          exact (SubtypeM.substDecl_fnPtr (m := .regular) hD hγ hv₀ hv₁
            hlen hfr hδ hιlen hιlive hsat
            (fun k hk T_d αs ρs Γ hΓ h₀ h₁ => (hpa k hk).substDeclFn hD rfl T_d αs ρs Γ hΓ h₀ h₁)
            (fun T_d αs ρs Γ hΓ h₀ h₁ => hpr.substDeclFn hD rfl T_d αs ρs Γ hΓ h₀ h₁) hΓ.toS h₀
            h₁).of_empty_alpha
      case fFnPtr =>
          intros; rename_i hv T_d αs ρs Γ hΓ h₀
          have hw₀ := h₀
          replace h₀ := hw₀.arityOk
          subst hv
          simp only [Ty.substDecl, TypeDecl.substLftVar_bind, TypeDecl.map_substLftVar_ofOpt]
          exact .fnPtr rfl
      case variants =>
          intros
          rename_i U U_d τs τs' V V' σ hv₀ hv₁ hd hlenτ harity hargs hV hV' hnone hlenυ _ hσ
            hlen' _ ih
            T_d αs ρs Γ hΓ h₀ h₁
          subst hv₀ hv₁ hσ
          obtain ⟨hwτ, -, hwυ⟩ := Ty.WellFormedLayout.variants_iff.mp h₀
          obtain ⟨hwτ', -, hwυ'⟩ := Ty.WellFormedLayout.variants_iff.mp h₁
          have hW₁ := SubstOkS.wellFormedLayout hD hΓ.toS h₁
          rw [Ty.substDecl_variants] at hW₁
          obtain ⟨-, ⟨U_d', hd', -, -, -, hcW⟩, -⟩ := Ty.WellFormedLayout.variants_iff.mp hW₁
          obtain rfl := hd.unique hd'
          rw [Ty.substDecl_variants, Ty.substDecl_variants]
          refine .variants rfl rfl hd (by simpa using hlenτ) (by simpa using harity)
            (fun j hj => ?_) (by simpa using hV) (by simpa using hV')
            (fun n hn => ?_)
            (fun n υs υs' h => ?_) (fun n υs υs' h k hk hk' => ?_) rfl (fun n υs' h => ?_)
            (fun n υs' h k hk hk' => hcW n υs' h.2 k hk hk')
          · rw [List.length_map] at hj
            simp only [List.getElem_map]
            exact Compat.substDeclL hD hΓ.len hΓ.argsL (hargs j hj) (hwτ _ (List.getElem_mem hj))
              (hwτ' _ (List.getElem_mem (hlenτ ▸ hj)))
          · rw [Ne, Variants.lookup_map_optMap_eq_none] at hn ⊢
            exact hnone n hn
          · obtain ⟨hl, hl'⟩ := h
            obtain ⟨υs₀, h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl
            obtain ⟨υs₀', h₁', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
            simpa using hlenυ n υs₀ υs₀' ⟨h₀', h₁'⟩
          · obtain ⟨hl, hl'⟩ := h
            obtain ⟨υs₀, h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl
            obtain ⟨υs₀', h₁', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
            rw [List.length_map] at hk hk'
            simp only [List.getElem_map]
            exact ih n υs₀ υs₀' ⟨h₀', h₁'⟩ k hk hk' T_d αs ρs Γ hΓ
              (hwυ _ (Variants.lookup_mem h₀') _ (List.getElem_mem hk))
              (hwυ' _ (Variants.lookup_mem h₁') _ (List.getElem_mem hk'))
          · obtain ⟨hl, hl'⟩ := h
            obtain ⟨υs₀', h₁', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
            simpa using hlen' n υs₀' ⟨Variants.lookup_map_optMap_eq_none.mp hl, h₁'⟩
      case consVariants =>
          intros
          rename_i hv₀ hv₁ hd hV hn hnone T_d αs ρs Γ hΓ h₀ h₁
          subst hv₀ hv₁
          rw [Ty.substDecl_variants]
          simp only [Ty.substDecl]
          refine .consVariants rfl rfl hd (by simpa using hV) ?_ (fun n' hn' => ?_)
          · rw [Variants.lookup_map_optMap, hn]
            rfl
          · rw [Variants.lookup_map_optMap, hnone n' hn']
            rfl
      case variantsCons =>
          intros
          rename_i U U_d n τs τs' υs υs' V hv₀ hv₁ hd hV hlenτ hargs hn hnone hlenυ _ ih
            T_d αs ρs Γ hΓ h₀ h₁
          subst hv₀ hv₁
          obtain ⟨hwτ, -, hwυ⟩ := Ty.WellFormedLayout.variants_iff.mp h₀
          obtain ⟨hwτ', -, hwυ'⟩ := Ty.WellFormedLayout.cons_iff.mp h₁
          rw [Ty.substDecl_variants]
          simp only [Ty.substDecl]
          refine .variantsCons rfl rfl hd (by simpa using hV) (by simpa using hlenτ)
            (fun j hj => ?_)
            ((Variants.lookup_map_optMap _ V n).trans (congrArg (Option.map (List.map _)) hn))
            (fun n' hn' => ?_) (by simpa using hlenυ) (fun k hk => ?_)
          · rw [List.length_map] at hj
            simp only [List.getElem_map]
            exact Compat.substDeclL hD hΓ.len hΓ.argsL (hargs j hj) (hwτ _ (List.getElem_mem hj))
              (hwτ' _ (List.getElem_mem (hlenτ ▸ hj)))
          · rw [Variants.lookup_map_optMap, hnone n' hn']
            rfl
          · rw [List.length_map] at hk
            simp only [List.getElem_map]
            exact ih k hk T_d αs ρs Γ hΓ (hwυ _ (Variants.lookup_mem hn) _ (List.getElem_mem hk))
              (hwυ' _ (List.getElem_mem (hlenυ ▸ hk)))
      case variantsAdt =>
          intros
          rename_i U U_d αs' τs τs' V σ hv₀ hv₁ hd hα hlenτ harity hargs hV hex hσ hlen _ ih
            T_d αs ρs Γ hΓ h₀ h₁
          subst hv₀ hv₁ hσ
          obtain ⟨hwτ, -, hwυ⟩ := Ty.WellFormedLayout.variants_iff.mp h₀
          have hwτ' := (Ty.WellFormedLayout.adt_iff.mp h₁).2.1
          have hsub : U_d.typeVars.length ≤ τs'.length := le_of_eq harity.symm
          rw [Ty.substDecl_variants]
          simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt]
          refine .variantsAdt rfl rfl hd (by simpa using hα) (by simpa using hlenτ)
            (by simpa using harity) (fun j hj => ?_) (by simpa using hV) (fun n υs h => ?_)
            rfl (fun n υs h => ?_)
            (fun n υs h k hk hk' => ?_)
          · rw [List.length_map] at hj
            simp only [List.getElem_map]
            exact Compat.substDeclL hD hΓ.len hΓ.argsL (hargs j hj) (hwτ _ (List.getElem_mem hj))
              (hwτ' _ (List.getElem_mem (hlenτ ▸ hj)))
          · obtain ⟨υs₀, h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
            exact hex n υs₀ h₀'
          · obtain ⟨υs₀, h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
            simpa using hlen n υs₀ h₀'
          · obtain ⟨υs₀, h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
            rw [List.length_map] at hk
            have hkf : k < (U_d.fieldTypes n αs' τs').length := by
              simpa [TypeDecl.fieldTypes, Constructor.types] using hk'
            have hwf := TypeDecl.fieldTypes_wellFormedLayout hD hd h₁ k hkf
            rw [TypeDecl.getElem_fieldTypes hkf hk'] at hwf
            have hih := ih n υs₀ h₀' k hk hk' T_d αs ρs Γ hΓ
              (hwυ _ (Variants.lookup_mem h₀') _ (List.getElem_mem hk)) hwf
            have hkg : k < (U_d.fieldTypes n (αs'.map fun b => b.bind (T_d.lftArg αs))
                (τs'.map (Ty.substDecl T_d (αs.map LftVar.ofOpt) ρs))).length := by
              simpa [TypeDecl.fieldTypes, Constructor.types] using hk'
            rw [← TypeDecl.getElem_fieldTypes hkg hk']
            simp only [← TypeDecl.fieldTypes_substDecl hD hd hsub, List.getElem_map]
            rw [TypeDecl.getElem_fieldTypes hkf hk']
            exact hih
      case fVariants =>
          intros
          rename_i U U_d τs V he hd hτ hV hlen _ ih T_d αs ρs Γ hΓ h₀
          subst he
          obtain ⟨-, -, hwυ⟩ := Ty.WellFormedLayout.variants_iff.mp h₀
          rw [Ty.substDecl_variants]
          refine .variants rfl hd (by simpa using hτ) (by simpa using hV) (fun n υs h => ?_)
            (fun n υs h k hk => ?_)
          · obtain ⟨υs₀, h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
            simpa using hlen n υs₀ h₀'
          · obtain ⟨υs₀, h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
            rw [List.length_map] at hk
            simp only [List.getElem_map]
            exact ih n υs₀ h₀' k hk T_d αs ρs Γ hΓ
              (hwυ _ (Variants.lookup_mem h₀') _ (List.getElem_mem hk))))
end


/-- **Subtyping in the `fnptr` mode is preserved by instantiating a declaration's binders**,
    at a `SubstOkS`: the `fnptr` mode has no rule reading forgettability, and the index `Α`
    is irrelevant there (`SubtypeM.fnptr_alpha`). The conclusion is at `Α = ∅`. -/
theorem SubtypeM.substDeclFn {D : DeclCtx} {Δ Δ_d : TyVarCtx} (hD : D.WellFormed)
    {Γ_d : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty}
    (h : SubtypeM D Δ_d Γ_d Α m v₀ v₁) (hm : m = .fnptr) :
    ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Ty) (Γ : LftCtx),
      SubstOkS D Δ Δ_d T_d αs ρs Γ_d Γ →
      v₀.WellFormedLayout D Δ_d → v₁.WellFormedLayout D Δ_d →
      SubtypeM D Δ Γ ∅ .fnptr (v₀.substDecl T_d (αs.map LftVar.ofOpt) ρs)
        (v₁.substDecl T_d (αs.map LftVar.ofOpt) ρs) := by
  refine SubtypeM.recAll
    (motive_1 := fun Γ_d _ m w₀ w₁ _ => m = .fnptr →
      ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Ty) (Γ : LftCtx),
        SubstOkS D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.WellFormedLayout D Δ_d → w₁.WellFormedLayout D Δ_d →
        SubtypeM D Δ Γ ∅ .fnptr (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs)
          (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (motive_2 := fun Γ_d m var w₀ w₁ _ => m = .fnptr →
      ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Ty) (Γ : LftCtx),
        SubstOkS D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.WellFormedLayout D Δ_d → w₁.WellFormedLayout D Δ_d →
        SubtypeMV D Δ Γ .fnptr var (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs)
          (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (motive_3 := fun _ _ _ _ _ => True)
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight
    ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed
    ?box ?tuple ?bot
    ?mutLoanDeadLeft ?shrLoanDeadLeft
    ?mutLoanRightForget ?mutLoanRight ?shrLoanRight
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons ?consAdt ?adtStruct ?fnPtr
    ?symbolicElim ?symbolicSubtype ?ifThenElse ?variants ?consVariants ?variantsCons ?variantsAdt
    ?sharedShrLoanLeft ?sharedBot
    ?sharedMutBorrowDeadRight ?sharedShrBorrowDeadRight
    ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
    ?covariant ?contravariant ?invariant
    ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse ?fVariants h hm
  case refl =>
      intros; rename_i heq _ _ _ _ _ _ _ _
      exact .reflOld (by rw [heq])
  case transRule =>
      intro Γ_d _ _ w₀ wₘ w₁ hs₀ _ ih₀ ih₁ hm T_d αs ρs Γ hΓ hw₀ hw₂
      have hwm := (hs₀.wellFormedLayout_iff hD).mp hw₀
      exact SubtypeM.trans (ih₀ hm T_d αs ρs Γ hΓ hw₀ hwm) (ih₁ hm T_d αs ρs Γ hΓ hwm hw₂)
  case literalValue =>
      intros; rename_i he₀ he₁ _ _ _ _ _ _ _ _
      subst he₀; subst he₁
      simp only [Ty.substDecl, Literal.Val.toType]
      exact .literalValue rfl rfl
  case mutBorrow =>
      intros; rename_i hv₀ hv₁ hge _ _ ihp ih hm T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      subst hv₀; subst hv₁
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
      exact .mutBorrow rfl rfl (hΓ.lft.1 hge) (ihp hm T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
        ((ih hm T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)).fnptr_alpha _)
  case shrBorrow =>
      intros; rename_i hv₀ hv₁ hge _ ih hm T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      subst hv₀; subst hv₁ hm
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
      exact .shrBorrow rfl rfl (hΓ.lft.1 hge) (ih rfl T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
  case mutLoan =>
      intros; rename_i hv₀ hv₁ hle _ ih hm T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      subst hv₀; subst hv₁
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
      exact .mutLoan rfl rfl (hΓ.lft.1 hle)
        ((ih hm T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)).fnptr_alpha _)
  case shrLoan =>
      intros; rename_i hv₀ hv₁ hle _ ih hm T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      subst hv₀; subst hv₁
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
      exact .shrLoanOld rfl rfl (hΓ.lft.1 hle)
        ((ih hm T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)).fnptr_alpha _)
  case resBorrow =>
      intros; rename_i hv₀ hv₁ hα hβ _ _ ihp ihf hm T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      subst hv₀; subst hv₁
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
      exact .resBorrow rfl rfl (hΓ.lft.1 hα) (hΓ.lft.1 hβ)
        ((ihp hm T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)).fnptr_alpha _)
        (ihf hm T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
  case resBorrowActivate =>
      intros; rename_i hne _ hm _ _ _ _ _ _ _
      exact absurd hm hne
  case resBorrowRight =>
      intros; rename_i he₀ he₁ _ _ _ _ _ _ _ _
      subst he₀; subst he₁
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
      exact .resBorrowRight rfl rfl
  case resLoan =>
      intros; rename_i hv₀ hv₁ hα hβ _ _ _ ihp ihc ihf hm T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      subst hv₀; subst hv₁
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
      exact .resLoan rfl rfl (hΓ.lft.1 hα) (hΓ.lft.1 hβ)
        (ihp hm T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
        ((ihc hm T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)).fnptr_alpha _)
        (ihf hm T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
  case resLoanActivate =>
      intros; rename_i hne _ _ _ _ hm _ _ _ _ _ _ _
      exact absurd hm hne
  case resLoanDeadRight =>
      intros; rename_i hne _ _ _ hm _ _ _ _ _ _ _
      exact absurd hm hne
  case shrLoanSubsumed =>
      intros; rename_i hne _ _ _ _ hm _ _ _ _ _ _ _
      exact absurd hm hne
  case box =>
      intros; rename_i hv₀ hv₁ _ ih hm T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      subst hv₀; subst hv₁
      simp only [Ty.substDecl]
      exact .box rfl rfl (ih hm T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
  case tuple =>
      intros; rename_i hv₀ hv₁ hlen _ ih hm T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      subst hv₀; subst hv₁
      simp only [Ty.substDecl]
      refine .tuple rfl rfl (by simpa using hlen) (fun i hi => ?_)
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact ih i hi hm T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
  case bot =>
      intros; rename_i hv₀ hv₁ _ hcp hbot _ hm T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      obtain ⟨τ'', hτ⟩ := hbot hm
      subst hv₀; subst hv₁; subst hτ
      simp only [Ty.substDecl]
      have hc := Compat.substDeclL hD hΓ.len hΓ.argsL hcp (αs := αs) (by wf_sub) (by wf_sub)
      simp only [Ty.substDecl] at hc
      exact .botOld rfl rfl (.bot rfl) hc (fun _ => ⟨_, rfl⟩)
  case mutLoanDeadLeft =>
      intros; rename_i hne _ _ _ hm _ _ _ _ _ _ _
      exact absurd hm hne
  case shrLoanDeadLeft =>
      intros; rename_i hne _ _ _ hm _ _ _ _ _ _ _
      exact absurd hm hne
  case mutLoanRightForget =>
      intros; rename_i hne _ _ _ _ hm _ _ _ _ _ _ _
      exact absurd hm hne
  case mutLoanRight =>
      intros; rename_i hv₀ hv₁ _ ih hm T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      subst hv₀; subst hv₁
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
      exact .mutLoanRightOld rfl rfl
        ((ih hm T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)).fnptr_alpha _)
  case shrLoanRight =>
      intros; rename_i hv₀ hv₁ _ ih hm T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      subst hv₀; subst hv₁
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
      exact .shrLoanRightOld rfl rfl
        ((ih hm T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)).fnptr_alpha _)
  case mutBorrowDeadRight =>
      intros; rename_i hne _ _ _ _ _ hm _ _ _ _ _ _ _
      exact absurd hm hne
  case shrBorrowDeadRight =>
      intros; rename_i hne _ _ _ _ hm _ _ _ _ _ _ _
      exact absurd hm hne
  case adt =>
      intros; rename_i hv₀ hv₁ hd hlenα hcomp hlenτ _ ih hm T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      subst hv₀; subst hv₁ hm
      simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt]
      refine .adtOld rfl rfl hd (by simpa using hlenα) (fun i hi => ?_)
        (by simpa using hlenτ) (fun j hj => ?_)
      · simp only [List.length_map] at hi
        simp only [List.getElem_map]
        exact LftComp.substDecl hΓ.lft (hcomp i hi)
      · simp only [List.length_map] at hj
        simp only [List.getElem_map, TypeDecl.adtMode_fnptr]
        exact ih j hj (TypeDecl.adtMode_fnptr _ _) T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
  case cons =>
      intros; rename_i hv₀ hv₁ hlenτ hcompat hlenυ _ ih hm T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      subst hv₀; subst hv₁
      simp only [Ty.substDecl]
      refine .cons rfl rfl (by simpa using hlenτ) ?_ (by simpa using hlenυ) (fun k hk => ?_)
      · intro j hj
        simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact Compat.substDeclL hD hΓ.len hΓ.argsL (hcompat j hj) (by wf_sub) (by wf_sub)
      · simp only [List.length_map] at hk
        simp only [List.getElem_map]
        exact (ih k hk hm T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)).fnptr_alpha _
  case consAdt =>
      intros; rename_i τf hv₀ hv₁ hd hlenα hlenτ hcompat hn hτf hlenυ _ ih harity hex hm T_d αs ρs Γ hΓ
        h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      have h₁' := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Ty.ArityOk] at h₁'
      obtain ⟨T_d₁, hd₁, hlen₁, hτ₁⟩ := h₁'
      obtain rfl := hd₁.unique hd
      have hwτf : ∀ k (hk : k < τf.length), τf[k].WellFormedLayout D Δ_d := by
        subst hτf; exact TypeDecl.fieldTypes_wellFormedLayout hD hd hw₁
      have hsub := le_of_eq hlen₁
      simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt]
      refine .consAdtOld rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ) ?_ hn rfl ?_ ?_
          (by simpa using harity) hex
      · intro j hj
        simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact Compat.substDeclL hD hΓ.len hΓ.argsL (hcompat j hj) (by wf_sub) (by wf_sub)
      · rw [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf]
        simpa using hlenυ
      · intro k hk
        simp only [List.length_map] at hk
        simp only [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf, List.getElem_map]
        exact (ih k hk hm T_d αs ρs Γ hΓ (by wf_sub) (hwτf k _)).fnptr_alpha _
  case adtStruct =>
      intros; rename_i τf hv₀ hv₁ hd hlenα hone hlenτ hcompat hτf hlenυ _ ih harity hex hm T_d αs ρs Γ hΓ
        h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      have h₀' := hw₀.arityOk
      subst hv₀; subst hv₁
      simp only [Ty.ArityOk] at h₀'
      obtain ⟨T_d₀, hd₀, hlen₀, hτ₀⟩ := h₀'
      obtain rfl := hd₀.unique hd
      have hwτf : ∀ k (hk : k < τf.length), τf[k].WellFormedLayout D Δ_d := by
        subst hτf; exact TypeDecl.fieldTypes_wellFormedLayout hD hd hw₀
      have hsub := le_of_eq hlen₀
      simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt]
      refine .adtStructOld rfl rfl hd (by simpa using hlenα) hone (by simpa using hlenτ) ?_ rfl
        ?_ ?_ (by simpa using harity) hex
      · intro j hj
        simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact Compat.substDeclL hD hΓ.len hΓ.argsL (hcompat j hj) (by wf_sub) (by wf_sub)
      · rw [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf]
        simpa using hlenυ
      · intro k hk
        simp only [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf, List.length_map] at hk
        simp only [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf, List.getElem_map]
        exact (ih k hk hm T_d αs ρs Γ hΓ (hwτf k _) (by wf_sub)).fnptr_alpha _
  case fnPtr =>
      intros
      rename_i hγ hΓ_fb hv₀ hv₁ hlen hfr _ hΓ' hδ hΓ₃ hιlen hιlive _ hsat _ _ ihargs ihret hm
        T_d αs ρs Γ hΓ h₀ h₁
      subst hΓ_fb hΓ' hΓ₃ hm
      exact SubtypeM.substDecl_fnPtr hD hγ hv₀ hv₁ hlen hfr hδ hιlen hιlive hsat
        (fun k hk => ihargs k hk rfl) (ihret rfl) hΓ h₀ h₁
  case symbolicElim =>
      intros; rename_i hne hm _ _ _ _ _ _ _
      exact absurd hm hne
  case symbolicSubtype =>
      intros; rename_i hne _ _ hm _ _ _ _ _ _ _
      exact absurd hm hne
  case ifThenElse =>
      intros; rename_i he₀ he₁ _ _ ih₀ ih₁ hm T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      subst he₀; subst he₁
      simp only [Ty.substDecl]
      exact .ifThenElse rfl rfl (ih₀ hm T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
        (ih₁ hm T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
  case sharedShrLoanLeft =>
      intros; rename_i hsh _ _ _ _ hm _ _ _ _ _ _ _
      exact absurd (hsh.symm.trans hm) (by decide)
  case sharedBot =>
      intros; rename_i hsh _ _ _ hm _ _ _ _ _ _ _
      exact absurd (hsh.symm.trans hm) (by decide)
  case sharedMutBorrowDeadRight | sharedShrBorrowDeadRight =>
      intros; rename_i hsh _ _ _ _ hm _ _ _ _ _ _ _
      exact absurd (hsh.symm.trans hm) (by decide)
  case sharedMutLoanRight =>
      intros; rename_i hsh _ _ _ _ hm _ _ _ _ _ _ _
      exact absurd (hsh.symm.trans hm) (by decide)
  case sharedResLoan =>
      intros; rename_i hsh _ _ _ _ _ _ _ _ _ hm _ _ _ _ _ _ _
      exact absurd (hsh.symm.trans hm) (by decide)
  case sharedResLoanActivate =>
      intros; rename_i hsh _ _ _ _ _ hm _ _ _ _ _ _ _
      exact absurd (hsh.symm.trans hm) (by decide)
  case covariant =>
      intros; rename_i _ ih hm T_d αs ρs Γ hΓ h₀ h₁
      exact .covariant (ih hm T_d αs ρs Γ hΓ h₀ h₁)
  case contravariant =>
      intros; rename_i _ ih hm T_d αs ρs Γ hΓ h₀ h₁
      exact .contravariant (ih hm T_d αs ρs Γ hΓ h₁ h₀)
  case invariant =>
      intros; rename_i _ _ ih₀ ih₁ hm T_d αs ρs Γ hΓ h₀ h₁
      exact .invariant (ih₀ hm T_d αs ρs Γ hΓ h₀ h₁) (ih₁ hm T_d αs ρs Γ hΓ h₁ h₀)
  case fSubtype => intros; trivial
  case fVar => intros; trivial
  case fBox => intros; trivial
  case fTuple => intros; trivial
  case fLit => intros; trivial
  case fMutBorrow => intros; trivial
  case fShrBorrow => intros; trivial
  case fMutLoan => intros; trivial
  case fShrLoan => intros; trivial
  case fResBorrow => intros; trivial
  case fResLoan => intros; trivial
  case fAdt => intros; trivial
  case fCons => intros; trivial
  case fStruct => intros; trivial
  case fBot => intros; trivial
  case fFnPtr => intros; trivial
  case fSymbolic => intros; trivial
  case fIfThenElse => intros; trivial
  case fVariants => intros; trivial
  case variants =>
      intros
      rename_i U U_d τs τs' V V' σ hv₀ hv₁ hd hlenτ harity hargs hV hV' hnone hlenυ _ hσ hlen'
        _ ih
        hm T_d αs ρs Γ hΓ h₀ h₁
      subst hv₀ hv₁ hσ
      obtain ⟨hwτ, -, hwυ⟩ := Ty.WellFormedLayout.variants_iff.mp h₀
      obtain ⟨hwτ', -, hwυ'⟩ := Ty.WellFormedLayout.variants_iff.mp h₁
      have hW₁ := SubstOkS.wellFormedLayout hD hΓ h₁
      rw [Ty.substDecl_variants] at hW₁
      obtain ⟨-, ⟨U_d', hd', -, -, -, hcW⟩, -⟩ := Ty.WellFormedLayout.variants_iff.mp hW₁
      obtain rfl := hd.unique hd'
      rw [Ty.substDecl_variants, Ty.substDecl_variants]
      refine .variants rfl rfl hd (by simpa using hlenτ) (by simpa using harity)
        (fun j hj => ?_) (by simpa using hV) (by simpa using hV')
        (fun n hn => ?_)
        (fun n υs υs' h => ?_) (fun n υs υs' h k hk hk' => ?_) rfl (fun n υs' h => ?_)
        (fun n υs' h k hk hk' => hcW n υs' h.2 k hk hk')
      · rw [List.length_map] at hj
        simp only [List.getElem_map]
        exact Compat.substDeclL hD hΓ.len hΓ.argsL (hargs j hj) (hwτ _ (List.getElem_mem hj))
          (hwτ' _ (List.getElem_mem (hlenτ ▸ hj)))
      · rw [Ne, Variants.lookup_map_optMap_eq_none] at hn ⊢
        exact hnone n hn
      · obtain ⟨hl, hl'⟩ := h
        obtain ⟨υs₀, h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl
        obtain ⟨υs₀', h₁', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
        simpa using hlenυ n υs₀ υs₀' ⟨h₀', h₁'⟩
      · obtain ⟨hl, hl'⟩ := h
        obtain ⟨υs₀, h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl
        obtain ⟨υs₀', h₁', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
        rw [List.length_map] at hk hk'
        simp only [List.getElem_map]
        exact ih n υs₀ υs₀' ⟨h₀', h₁'⟩ k hk hk' hm T_d αs ρs Γ hΓ
          (hwυ _ (Variants.lookup_mem h₀') _ (List.getElem_mem hk))
          (hwυ' _ (Variants.lookup_mem h₁') _ (List.getElem_mem hk'))
      · obtain ⟨hl, hl'⟩ := h
        obtain ⟨υs₀', h₁', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
        simpa using hlen' n υs₀' ⟨Variants.lookup_map_optMap_eq_none.mp hl, h₁'⟩
  case consVariants =>
      intros
      rename_i hv₀ hv₁ hd hV hn hnone hm T_d αs ρs Γ hΓ h₀ h₁
      subst hv₀ hv₁
      rw [Ty.substDecl_variants]
      simp only [Ty.substDecl]
      refine .consVariants rfl rfl hd (by simpa using hV) ?_ (fun n' hn' => ?_)
      · rw [Variants.lookup_map_optMap, hn]
        rfl
      · rw [Variants.lookup_map_optMap, hnone n' hn']
        rfl
  case variantsCons =>
      intros
      rename_i U U_d n τs τs' υs υs' V hv₀ hv₁ hd hV hlenτ hargs hn hnone hlenυ _ ih
        hm T_d αs ρs Γ hΓ h₀ h₁
      subst hv₀ hv₁
      obtain ⟨hwτ, -, hwυ⟩ := Ty.WellFormedLayout.variants_iff.mp h₀
      obtain ⟨hwτ', -, hwυ'⟩ := Ty.WellFormedLayout.cons_iff.mp h₁
      rw [Ty.substDecl_variants]
      simp only [Ty.substDecl]
      refine .variantsCons rfl rfl hd (by simpa using hV) (by simpa using hlenτ)
        (fun j hj => ?_)
        ((Variants.lookup_map_optMap _ V n).trans (congrArg (Option.map (List.map _)) hn))
        (fun n' hn' => ?_) (by simpa using hlenυ) (fun k hk => ?_)
      · rw [List.length_map] at hj
        simp only [List.getElem_map]
        exact Compat.substDeclL hD hΓ.len hΓ.argsL (hargs j hj) (hwτ _ (List.getElem_mem hj))
          (hwτ' _ (List.getElem_mem (hlenτ ▸ hj)))
      · rw [Variants.lookup_map_optMap, hnone n' hn']
        rfl
      · rw [List.length_map] at hk
        simp only [List.getElem_map]
        exact ih k hk hm T_d αs ρs Γ hΓ (hwυ _ (Variants.lookup_mem hn) _ (List.getElem_mem hk))
          (hwυ' _ (List.getElem_mem (hlenυ ▸ hk)))
  case variantsAdt =>
      intros
      rename_i U U_d αs' τs τs' V σ hv₀ hv₁ hd hα hlenτ harity hargs hV hex hσ hlen _ ih
        hm T_d αs ρs Γ hΓ h₀ h₁
      subst hv₀ hv₁ hσ
      obtain ⟨hwτ, -, hwυ⟩ := Ty.WellFormedLayout.variants_iff.mp h₀
      have hwτ' := (Ty.WellFormedLayout.adt_iff.mp h₁).2.1
      have hsub : U_d.typeVars.length ≤ τs'.length := le_of_eq harity.symm
      rw [Ty.substDecl_variants]
      simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt]
      refine .variantsAdt rfl rfl hd (by simpa using hα) (by simpa using hlenτ)
        (by simpa using harity) (fun j hj => ?_) (by simpa using hV) (fun n υs h => ?_)
        rfl (fun n υs h => ?_)
        (fun n υs h k hk hk' => ?_)
      · rw [List.length_map] at hj
        simp only [List.getElem_map]
        exact Compat.substDeclL hD hΓ.len hΓ.argsL (hargs j hj) (hwτ _ (List.getElem_mem hj))
          (hwτ' _ (List.getElem_mem (hlenτ ▸ hj)))
      · obtain ⟨υs₀, h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        exact hex n υs₀ h₀'
      · obtain ⟨υs₀, h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        simpa using hlen n υs₀ h₀'
      · obtain ⟨υs₀, h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        rw [List.length_map] at hk
        have hkf : k < (U_d.fieldTypes n αs' τs').length := by
          simpa [TypeDecl.fieldTypes, Constructor.types] using hk'
        have hwf := TypeDecl.fieldTypes_wellFormedLayout hD hd h₁ k hkf
        rw [TypeDecl.getElem_fieldTypes hkf hk'] at hwf
        have hih := ih n υs₀ h₀' k hk hk' hm T_d αs ρs Γ hΓ
          (hwυ _ (Variants.lookup_mem h₀') _ (List.getElem_mem hk)) hwf
        have hkg : k < (U_d.fieldTypes n (αs'.map fun b => b.bind (T_d.lftArg αs))
            (τs'.map (Ty.substDecl T_d (αs.map LftVar.ofOpt) ρs))).length := by
          simpa [TypeDecl.fieldTypes, Constructor.types] using hk'
        rw [← TypeDecl.getElem_fieldTypes hkg hk']
        simp only [← TypeDecl.fieldTypes_substDecl hD hd hsub, List.getElem_map]
        rw [TypeDecl.getElem_fieldTypes hkf hk']
        exact hih

/-- `SubtypeM.substDeclFn` for the variance-indexed comparisons of Subtype-Adt. -/
theorem SubtypeMV.substDeclFn {D : DeclCtx} {Δ Δ_d : TyVarCtx} (hD : D.WellFormed)
    {Γ_d : LftCtx} {var : Variance} {v₀ v₁ : Ty}
    (h : SubtypeMV D Δ_d Γ_d .fnptr var v₀ v₁) {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ρs : List Ty} {Γ : LftCtx}
    (hΓ : SubstOkS D Δ Δ_d T_d αs ρs Γ_d Γ)
    (h₀ : v₀.WellFormedLayout D Δ_d) (h₁ : v₁.WellFormedLayout D Δ_d) :
    SubtypeMV D Δ Γ .fnptr var (v₀.substDecl T_d (αs.map LftVar.ofOpt) ρs)
      (v₁.substDecl T_d (αs.map LftVar.ofOpt) ρs) := by
  cases h with
  | covariant h => exact .covariant (h.substDeclFn hD rfl T_d αs ρs Γ hΓ h₀ h₁)
  | contravariant h => exact .contravariant (h.substDeclFn hD rfl T_d αs ρs Γ hΓ h₁ h₀)
  | invariant h h' =>
      exact .invariant (h.substDeclFn hD rfl T_d αs ρs Γ hΓ h₀ h₁)
        (h'.substDeclFn hD rfl T_d αs ρs Γ hΓ h₁ h₀)

/-- **Shared subtyping is preserved by instantiating a declaration's binders.**

    The induction is on the shared-mode derivation (`SharedSubtype.recShared`); the rules
    with a forgettability premise (Subtype-Bot, -MutableLoan-RightForget, -ReservedLoan-Activate)
    and the `Α`-dependent ones are rebuilt with the shared-only rules, so no forgettability
    of the instantiated arguments is needed. The conclusion lives at the target context
    `Δ`, at `Α = ∅` (`Α` is irrelevant in shared mode). -/
theorem SharedSubtype.substDeclS {D : DeclCtx} {Δ Δ_d : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ρs : List Ty}
    (hD : D.WellFormed)
    {Γ_d : LftCtx} {v₀ v₁ : Ty}
    (h : SharedSubtype D Δ_d Γ_d v₀ v₁) :
    ∀ Γ : LftCtx, SubstOkS D Δ Δ_d T_d αs ρs Γ_d Γ →
      v₀.WellFormedLayout D Δ_d → v₁.WellFormedLayout D Δ_d →
      SharedSubtype D Δ Γ (v₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (v₁.substDecl T_d (αs.map LftVar.ofOpt) ρs) := by
  revert T_d αs ρs
  refine @SharedSubtype.recShared D Δ_d
    (fun Γ_d _ w₀ w₁ _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Ty) (Γ : LftCtx),
        SubstOkS D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.WellFormedLayout D Δ_d → w₁.WellFormedLayout D Δ_d →
        SharedSubtype D Δ Γ (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (fun Γ_d var w₀ w₁ _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Ty) (Γ : LftCtx),
        SubstOkS D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.WellFormedLayout D Δ_d → w₁.WellFormedLayout D Δ_d →
        SharedSubtypeV D Δ Γ var (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
    ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
    ?shrLoanDeadLeft ?mutLoanRightForget ?mutLoanRight ?shrLoanRight
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?variants ?consVariants
        ?variantsCons
    ?variantsAdt
    ?sharedShrLoanLeft ?sharedBot
    ?sharedMutBorrowDeadRight ?sharedShrBorrowDeadRight
    ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
    ?covariant ?contravariant ?invariant (t := h)
  case literalValue =>
      intros; rename_i he₀ he₁ T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst he₀; subst he₁
      simp only [Ty.substDecl, Literal.Val.toType]
      exact .literalValue rfl rfl
  case symbolicElim =>
      intros; subst_vars
      simp only [Ty.substDecl]
      exact .symbolicElim rfl rfl (by decide)
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ hs ih T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst he₀; subst he₁
      simp only [Ty.substDecl]
      exact .symbolicSubtype rfl rfl (by decide)
        (by simpa only [Ty.substDecl, TypeDecl.substLftVar_bind,
            TypeDecl.map_substLftVar_ofOpt] using ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
  case ifThenElse =>
      intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst he₀; subst he₁
      simp only [Ty.substDecl]
      exact .ifThenElse rfl rfl
        (ih₀ T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)) (ih₁ T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
  case sharedResLoan =>
      intros; rename_i he₀ he₁ hα hβ hp _ _ ihc ihf T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst he₀; subst he₁
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind, Ty.ArityOk] at h₀ h₁ ⊢
      exact .sharedResLoan rfl rfl rfl (hΓ.lft.1 hα) (hΓ.lft.1 hβ) (Compat.substDeclL hD hΓ.len
          hΓ.argsL hp (by wf_sub) (by wf_sub))
        (ihc T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)).of_empty_alpha (ihf T_d αs ρs Γ hΓ
            (by wf_sub) (by wf_sub))
  case resBorrow =>
      intros; rename_i he₀ he₁ hα hβ _ _ ihp ihf T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst he₀; subst he₁
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind, Ty.ArityOk] at h₀ h₁ ⊢
      exact .resBorrow rfl rfl (hΓ.lft.1 hα) (hΓ.lft.1 hβ)
        (ihp T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)).of_empty_alpha (ihf T_d αs ρs Γ hΓ
            (by wf_sub) (by wf_sub))
  case sharedResLoanActivate =>
      intros; rename_i he₀ he₁ hd hpc hcf T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst he₀; subst he₁
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
      exact .sharedResLoanActivate rfl rfl rfl (hΓ.lft.2 hd)
        (Compat.substDeclL hD hΓ.len hΓ.argsL hpc (by wf_sub) (by wf_sub)) (Compat.substDeclL hD
            hΓ.len hΓ.argsL hcf (by wf_sub) (by wf_sub))
  case resBorrowActivate =>
      intros; rename_i he₀ he₁ hd T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst he₀; subst he₁
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
      exact .resBorrowActivate rfl rfl (by decide) (hΓ.lft.2 hd)
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ hd hpc hcf T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst he₀; subst he₁
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
      exact .resLoanDeadRight rfl rfl (by decide) (hΓ.lft.2 hd)
        (Compat.substDeclL hD hΓ.len hΓ.argsL hpc (by wf_sub) (by wf_sub)) (Compat.substDeclL hD
            hΓ.len hΓ.argsL hcf (by wf_sub) (by wf_sub))
  case resBorrowRight =>
      intros; rename_i he₀ he₁ _ _ _ _ _ _ _
      subst he₀; subst he₁
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
      exact .resBorrowRight rfl rfl
  case refl =>
      intros; rename_i heq _ _ _ _ _ _ _
      exact .reflOld (by rw [heq])
  case transRule =>
      intro Γ_d _ w₀ wₘ w₁ hs₀ hs₁ ih₀ ih₁ T_d αs ρs Γ hΓ hw₀ hw₂
      have hwm := (hs₀.wellFormedLayout_iff hD).mp hw₀
      exact SubtypeM.trans (ih₀ T_d αs ρs Γ hΓ hw₀ hwm) (ih₁ T_d αs ρs Γ hΓ hwm hw₂)
  case mutBorrow =>
      intros; rename_i hv₀ hv₁ hge _ _ ihp ih T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind, Ty.ArityOk] at h₀ h₁ ⊢
      exact .mutBorrow rfl rfl (hΓ.lft.1 hge) (ihp T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
        (ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)).of_empty_alpha
  case shrBorrow =>
      intros; rename_i hv₀ hv₁ hge _ ih T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind, Ty.ArityOk] at h₀ h₁ ⊢
      exact .shrBorrow rfl rfl (hΓ.lft.1 hge) (ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
  case mutLoan =>
      intros; rename_i hv₀ hv₁ hle _ ih T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind, Ty.ArityOk] at h₀ h₁ ⊢
      exact .mutLoan rfl rfl (hΓ.lft.1 hle) (ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
  case shrLoan =>
      intros; rename_i hv₀ hv₁ _ _ ih T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind, Ty.ArityOk] at h₀ h₁ ⊢
      exact SubtypeM.shrLoan_shared (ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
  case box =>
      intros; rename_i hv₀ hv₁ _ ih T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Ty.substDecl, Ty.ArityOk] at h₀ h₁ ⊢
      exact .box rfl rfl (ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
  case tuple =>
      intros; rename_i hv₀ hv₁ hlen _ ih T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Ty.substDecl, Ty.ArityOk] at h₀ h₁ ⊢
      refine .tuple rfl rfl (by simpa using hlen) (fun i hi => ?_)
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact ih i hi T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
  case sharedBot =>
      intros; rename_i hv₀ hv₁ hcp T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Ty.substDecl]
      exact .sharedBotOld rfl rfl rfl (Compat.substDeclL hD hΓ.len hΓ.argsL hcp (by wf_sub)
          (by wf_sub))
  case sharedMutBorrowDeadRight =>
      intros; rename_i hv₀ hv₁ hdead hc T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      subst hv₀; subst hv₁
      have hc' := Compat.substDeclL hD hΓ.len hΓ.argsL hc (αs := αs) (by wf_sub) (by wf_sub)
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind] at hc' ⊢
      exact .sharedMutBorrowDeadRightOld rfl rfl rfl (hΓ.lft.2 hdead) hc'
  case sharedShrBorrowDeadRight =>
      intros; rename_i hv₀ hv₁ hdead hc T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      subst hv₀; subst hv₁
      have hc' := Compat.substDeclL hD hΓ.len hΓ.argsL hc (αs := αs) (by wf_sub) (by wf_sub)
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind] at hc' ⊢
      exact .sharedShrBorrowDeadRightOld rfl rfl rfl (hΓ.lft.2 hdead) hc'
  case mutBorrowDeadRight =>
      intros; rename_i hv₀ hv₁ hdead _ _ hc T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      subst hv₀; subst hv₁
      have hc' := Compat.substDeclL hD hΓ.len hΓ.argsL hc (αs := αs) (by wf_sub) (by wf_sub)
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind] at hc' ⊢
      exact .sharedMutBorrowDeadRightOld rfl rfl rfl (hΓ.lft.2 hdead) hc'
  case shrBorrowDeadRight =>
      intros; rename_i hv₀ hv₁ hdead _ hc T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      subst hv₀; subst hv₁
      have hc' := Compat.substDeclL hD hΓ.len hΓ.argsL hc (αs := αs) (by wf_sub) (by wf_sub)
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind] at hc' ⊢
      exact .sharedShrBorrowDeadRightOld rfl rfl rfl (hΓ.lft.2 hdead) hc'
  case mutLoanDeadLeft =>
      intros; rename_i hv₀ hv₁ hdead _ ih T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind, Ty.ArityOk] at h₀ ⊢
      exact .mutLoanDeadLeftOld rfl rfl (by decide) (hΓ.lft.2 hdead) (ih T_d αs ρs Γ hΓ (by wf_sub) (by
          wf_sub))
  case sharedShrLoanLeft =>
      intros; rename_i hv₀ hv₁ _ ih T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind, Ty.ArityOk] at h₀ ⊢
      exact .sharedShrLoanLeftOld rfl rfl rfl (ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
  case sharedMutLoanRight =>
      intros; rename_i hv₀ hv₁ _ ih T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind, Ty.ArityOk] at h₁ ⊢
      exact .sharedMutLoanRightOld rfl rfl rfl (ih T_d αs ρs _ (hΓ.kill _) (by wf_sub) (by wf_sub))
  case shrLoanRight =>
      intros; rename_i hv₀ hv₁ _ ih T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind, Ty.ArityOk] at h₁ ⊢
      exact .shrLoanRightOld rfl rfl (ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)).of_empty_alpha
  case adt =>
      intros
      rename_i T_a T_da αsa αs'a τsa τs'a hv₀ hv₁ hd hlenα hcomp hlenτ hargs ih T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      subst hv₀; subst hv₁
      simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt]
      refine .adtOld rfl rfl hd (by simpa using hlenα) (fun i hi => ?_)
        (by simpa using hlenτ) (fun j hj => ?_)
      · simp only [List.length_map] at hi
        simp only [List.getElem_map]
        exact LftComp.substDecl hΓ.lft (hcomp i hi)
      · simp only [List.length_map] at hj
        simp only [List.getElem_map]
        by_cases hcj : T_da.varIsCall j = true
        · have hM : T_da.adtMode j .shared = .fnptr := by
            unfold TypeDecl.adtMode; rw [ite_eq_left hcj]
          have haj := hargs j hj
          rw [hM] at haj ⊢
          exact haj.substDeclFn hD hΓ (by wf_sub) (by wf_sub)
        · have hM : T_da.adtMode j .shared = .shared := by
            unfold TypeDecl.adtMode; rw [ite_eq_right hcj]
          rw [hM]
          exact SubtypeMode.casesOn_of_eq_shared
            (Q := fun a => SubtypeMV D Δ_d _ a (T_da.tyVarVariance j) τsa[j] τs'a[j]) (ih j hj) hM
            T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
  case cons =>
      intros; rename_i hv₀ hv₁ hlenτ hcompat hlenυ _ ih T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Ty.substDecl, Ty.ArityOk] at h₀ h₁ ⊢
      obtain ⟨T_d₀, hd₀, hlen₀, hτ₀, hυ₀⟩ := h₀
      obtain ⟨T_d₁, hd₁, hlen₁, hτ₁, hυ₁⟩ := h₁
      refine .cons rfl rfl (by simpa using hlenτ) ?_ (by simpa using hlenυ) (fun k hk => ?_)
      · intro j hj
        simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact Compat.substDeclL hD hΓ.len hΓ.argsL (hcompat j hj) (by wf_sub) (by wf_sub)
      · simp only [List.length_map] at hk
        simp only [List.getElem_map]
        exact ih k hk T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
  case consAdt =>
      intros; rename_i τf hv₀ hv₁ hd hlenα hlenτ hcompat hn hτf hlenυ _ ih hcarity hex T_d αs ρs Γ hΓ
          h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt, Ty.ArityOk] at h₀ h₁ ⊢
      obtain ⟨T_d₀, hd₀, hlen₀, hτ₀, hυ₀⟩ := h₀
      obtain ⟨T_d₁, hd₁, hlen₁, hτ₁⟩ := h₁
      obtain rfl := hd₁.unique hd
      have harity : Tys.ArityOk D τf := by
        rw [← hτf]; exact TypeDecl.fieldTypes_arityOk hD hd hτ₁
      have hwτf : ∀ k (hk : k < τf.length), τf[k].WellFormedLayout D Δ_d := by
        subst hτf; exact TypeDecl.fieldTypes_wellFormedLayout hD hd hw₁
      have hsub := le_of_eq hlen₁
      refine .consAdtOld rfl rfl hd (by simpa using hlenα) (by simpa using hlenτ) ?_ hn rfl ?_ ?_
          (by simpa using hcarity) hex
      · intro j hj
        simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact Compat.substDeclL hD hΓ.len hΓ.argsL (hcompat j hj) (by wf_sub) (by wf_sub)
      · rw [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf]
        simpa using hlenυ
      · intro k hk
        simp only [List.length_map] at hk
        simp only [← TypeDecl.fieldTypes_substDecl hD hd hsub, hτf, List.getElem_map]
        exact ih k hk T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)
  case adtStruct =>
      intros; rename_i τf hv₀ hv₁ hd hlenα hone hlenτ hcompat hτf hlenυ _ ih hcarity hex T_d
          αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt, Ty.ArityOk] at h₀ h₁ ⊢
      obtain ⟨T_d₀, hd₀, hlen₀, hτ₀⟩ := h₀
      obtain ⟨T_d₁, hd₁, hlen₁, hτ₁, hυ₁⟩ := h₁
      obtain rfl := hd₀.unique hd
      have harity : Tys.ArityOk D τf := by
        rw [← hτf]; exact TypeDecl.fieldTypes_arityOk hD hd hτ₀
      have hwτf : ∀ k (hk : k < τf.length), τf[k].WellFormedLayout D Δ_d := by
        subst hτf; exact TypeDecl.fieldTypes_wellFormedLayout hD hd hw₀
      have hsub := le_of_eq hlen₀
      refine .adtStructOld rfl rfl hd (by simpa using hlenα) hone (by simpa using hlenτ) ?_ rfl
        ?_ ?_ (by simpa using hcarity) hex
      · intro j hj
        simp only [List.length_map] at hj
        simp only [List.getElem_map]
        exact Compat.substDeclL hD hΓ.len hΓ.argsL (hcompat j hj) (by wf_sub) (by wf_sub)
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
      exact .covariant (ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
  case contravariant =>
      intros; rename_i _ ih T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      exact .contravariant (ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
  case invariant =>
      intros; rename_i _ _ ih₀ ih₁ T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      exact .invariant (ih₀ T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)) (ih₁ T_d αs ρs Γ hΓ
          (by wf_sub) (by wf_sub))
  case fnPtr =>
      intros
      rename_i hγ hΓ_fb hv₀ hv₁ hlen hfr _ hΓ' hδ hΓ₃ hιlen hιlive _ hsat hargs hret
        T_d αs ρs Γ hΓ h₀ h₁
      subst hΓ_fb hΓ' hΓ₃
      exact SubtypeM.substDecl_fnPtr hD hγ hv₀ hv₁ hlen hfr hδ hιlen hιlive hsat
        (fun k hk T_d αs ρs Γ hΓ h₀ h₁ => (hargs k hk).substDeclFn hD rfl T_d αs ρs Γ hΓ h₀ h₁)
        (fun T_d αs ρs Γ hΓ h₀ h₁ => hret.substDeclFn hD rfl T_d αs ρs Γ hΓ h₀ h₁) hΓ h₀ h₁
  case bot =>
      intros; rename_i hv₀ hv₁ _ hcp T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Ty.substDecl]
      exact .sharedBotOld rfl rfl rfl
        (Compat.substDeclL hD hΓ.len hΓ.argsL hcp.symm (by wf_sub) (by wf_sub))
  case mutLoanRightForget =>
      intros; rename_i hv₀ hv₁ _ _ ih T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind, Ty.ArityOk] at h₁ ⊢
      exact .sharedMutLoanRightOld rfl rfl rfl (ih T_d αs ρs _ (hΓ.kill _) (by wf_sub) (by wf_sub))
  case mutLoanRight =>
      intros; rename_i hv₀ hv₁ _ ih T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind, Ty.ArityOk] at h₁ ⊢
      exact .mutLoanRightOld rfl rfl (ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
  case shrLoanSubsumed =>
      intros; rename_i hv₀ hv₁ _ _ _ ih T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind, Ty.ArityOk] at h₀ ⊢
      exact .sharedShrLoanLeftOld rfl rfl rfl (ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
  case shrLoanDeadLeft =>
      intros; rename_i hv₀ hv₁ _ _ ih T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind, Ty.ArityOk] at h₀ ⊢
      exact .sharedShrLoanLeftOld rfl rfl rfl (ih T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
  case resLoanActivate =>
      intros; rename_i hv₀ hv₁ hd hcf _ T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      have hpc := (Ty.WellFormedLayout.resLoan_iff.mp hw₀).1
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind]
      exact .sharedResLoanActivate rfl rfl rfl (hΓ.lft.2 hd)
        (Compat.substDeclL hD hΓ.len hΓ.argsL hpc (by wf_sub) (by wf_sub))
        (Compat.substDeclL hD hΓ.len hΓ.argsL hcf (by wf_sub) (by wf_sub))
  case resLoan =>
      intros; rename_i hv₀ hv₁ hα hβ _ _ _ ihp ihc ihf T_d αs ρs Γ hΓ h₀ h₁
      have hw₀ := h₀; have hw₁ := h₁
      replace h₀ := hw₀.arityOk; replace h₁ := hw₁.arityOk
      subst hv₀; subst hv₁
      simp only [Ty.substDecl, TypeDecl.substLftVar_bind, Ty.ArityOk] at h₀ h₁ ⊢
      exact .resLoan rfl rfl (hΓ.lft.1 hα) (hΓ.lft.1 hβ)
        (ihp T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub))
        (ihc T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)).of_empty_alpha
        (ihf T_d αs ρs Γ hΓ (by wf_sub) (by wf_sub)).of_empty_alpha
  case variants =>
      intros
      rename_i U U_d τs τs' V V' σ hv₀ hv₁ hd hlenτ harity hargs hV hV' hnone hlenυ _ hσ hlen'
        _ ih
        T_d αs ρs Γ hΓ h₀ h₁
      subst hv₀ hv₁ hσ
      obtain ⟨hwτ, -, hwυ⟩ := Ty.WellFormedLayout.variants_iff.mp h₀
      obtain ⟨hwτ', -, hwυ'⟩ := Ty.WellFormedLayout.variants_iff.mp h₁
      have hW₁ := SubstOkS.wellFormedLayout hD hΓ h₁
      rw [Ty.substDecl_variants] at hW₁
      obtain ⟨-, ⟨U_d', hd', -, -, -, hcW⟩, -⟩ := Ty.WellFormedLayout.variants_iff.mp hW₁
      obtain rfl := hd.unique hd'
      rw [Ty.substDecl_variants, Ty.substDecl_variants]
      refine .variants rfl rfl hd (by simpa using hlenτ) (by simpa using harity)
        (fun j hj => ?_) (by simpa using hV) (by simpa using hV')
        (fun n hn => ?_)
        (fun n υs υs' h => ?_) (fun n υs υs' h k hk hk' => ?_) rfl (fun n υs' h => ?_)
        (fun n υs' h k hk hk' => hcW n υs' h.2 k hk hk')
      · rw [List.length_map] at hj
        simp only [List.getElem_map]
        exact Compat.substDeclL hD hΓ.len hΓ.argsL (hargs j hj) (hwτ _ (List.getElem_mem hj))
          (hwτ' _ (List.getElem_mem (hlenτ ▸ hj)))
      · rw [Ne, Variants.lookup_map_optMap_eq_none] at hn ⊢
        exact hnone n hn
      · obtain ⟨hl, hl'⟩ := h
        obtain ⟨υs₀, h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl
        obtain ⟨υs₀', h₁', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
        simpa using hlenυ n υs₀ υs₀' ⟨h₀', h₁'⟩
      · obtain ⟨hl, hl'⟩ := h
        obtain ⟨υs₀, h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl
        obtain ⟨υs₀', h₁', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
        rw [List.length_map] at hk hk'
        simp only [List.getElem_map]
        exact ih n υs₀ υs₀' ⟨h₀', h₁'⟩ k hk hk' T_d αs ρs Γ hΓ
          (hwυ _ (Variants.lookup_mem h₀') _ (List.getElem_mem hk))
          (hwυ' _ (Variants.lookup_mem h₁') _ (List.getElem_mem hk'))
      · obtain ⟨hl, hl'⟩ := h
        obtain ⟨υs₀', h₁', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hl'
        simpa using hlen' n υs₀' ⟨Variants.lookup_map_optMap_eq_none.mp hl, h₁'⟩
  case consVariants =>
      intros
      rename_i hv₀ hv₁ hd hV hn hnone T_d αs ρs Γ hΓ h₀ h₁
      subst hv₀ hv₁
      rw [Ty.substDecl_variants]
      simp only [Ty.substDecl]
      refine .consVariants rfl rfl hd (by simpa using hV) ?_ (fun n' hn' => ?_)
      · rw [Variants.lookup_map_optMap, hn]
        rfl
      · rw [Variants.lookup_map_optMap, hnone n' hn']
        rfl
  case variantsCons =>
      intros
      rename_i U U_d n τs τs' υs υs' V hv₀ hv₁ hd hV hlenτ hargs hn hnone hlenυ _ ih
        T_d αs ρs Γ hΓ h₀ h₁
      subst hv₀ hv₁
      obtain ⟨hwτ, -, hwυ⟩ := Ty.WellFormedLayout.variants_iff.mp h₀
      obtain ⟨hwτ', -, hwυ'⟩ := Ty.WellFormedLayout.cons_iff.mp h₁
      rw [Ty.substDecl_variants]
      simp only [Ty.substDecl]
      refine .variantsCons rfl rfl hd (by simpa using hV) (by simpa using hlenτ)
        (fun j hj => ?_)
        ((Variants.lookup_map_optMap _ V n).trans (congrArg (Option.map (List.map _)) hn))
        (fun n' hn' => ?_) (by simpa using hlenυ) (fun k hk => ?_)
      · rw [List.length_map] at hj
        simp only [List.getElem_map]
        exact Compat.substDeclL hD hΓ.len hΓ.argsL (hargs j hj) (hwτ _ (List.getElem_mem hj))
          (hwτ' _ (List.getElem_mem (hlenτ ▸ hj)))
      · rw [Variants.lookup_map_optMap, hnone n' hn']
        rfl
      · rw [List.length_map] at hk
        simp only [List.getElem_map]
        exact ih k hk T_d αs ρs Γ hΓ (hwυ _ (Variants.lookup_mem hn) _ (List.getElem_mem hk))
          (hwυ' _ (List.getElem_mem (hlenυ ▸ hk)))
  case variantsAdt =>
      intros
      rename_i U U_d αs' τs τs' V σ hv₀ hv₁ hd hα hlenτ harity hargs hV hex hσ hlen _ ih
        T_d αs ρs Γ hΓ h₀ h₁
      subst hv₀ hv₁ hσ
      obtain ⟨hwτ, -, hwυ⟩ := Ty.WellFormedLayout.variants_iff.mp h₀
      have hwτ' := (Ty.WellFormedLayout.adt_iff.mp h₁).2.1
      have hsub : U_d.typeVars.length ≤ τs'.length := le_of_eq harity.symm
      rw [Ty.substDecl_variants]
      simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt]
      refine .variantsAdt rfl rfl hd (by simpa using hα) (by simpa using hlenτ)
        (by simpa using harity) (fun j hj => ?_) (by simpa using hV) (fun n υs h => ?_)
        rfl (fun n υs h => ?_)
        (fun n υs h k hk hk' => ?_)
      · rw [List.length_map] at hj
        simp only [List.getElem_map]
        exact Compat.substDeclL hD hΓ.len hΓ.argsL (hargs j hj) (hwτ _ (List.getElem_mem hj))
          (hwτ' _ (List.getElem_mem (hlenτ ▸ hj)))
      · obtain ⟨υs₀, h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        exact hex n υs₀ h₀'
      · obtain ⟨υs₀, h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        simpa using hlen n υs₀ h₀'
      · obtain ⟨υs₀, h₀', rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        rw [List.length_map] at hk
        have hkf : k < (U_d.fieldTypes n αs' τs').length := by
          simpa [TypeDecl.fieldTypes, Constructor.types] using hk'
        have hwf := TypeDecl.fieldTypes_wellFormedLayout hD hd h₁ k hkf
        rw [TypeDecl.getElem_fieldTypes hkf hk'] at hwf
        have hih := ih n υs₀ h₀' k hk hk' T_d αs ρs Γ hΓ
          (hwυ _ (Variants.lookup_mem h₀') _ (List.getElem_mem hk)) hwf
        have hkg : k < (U_d.fieldTypes n (αs'.map fun b => b.bind (T_d.lftArg αs))
            (τs'.map (Ty.substDecl T_d (αs.map LftVar.ofOpt) ρs))).length := by
          simpa [TypeDecl.fieldTypes, Constructor.types] using hk'
        rw [← TypeDecl.getElem_fieldTypes hkg hk']
        simp only [← TypeDecl.fieldTypes_substDecl hD hd hsub, List.getElem_map]
        rw [TypeDecl.getElem_fieldTypes hkf hk']
        exact hih

/-- `SharedSubtype.substDeclS` at a full `SubstOk`. -/
theorem SharedSubtype.substDecl {D : DeclCtx} {Δ Δ_d : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ρs : List Ty}
    (hD : D.WellFormed)
    {Γ_d : LftCtx} {v₀ v₁ : Ty}
    (h : SharedSubtype D Δ_d Γ_d v₀ v₁) :
    ∀ Γ : LftCtx, SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
      v₀.WellFormedLayout D Δ_d → v₁.WellFormedLayout D Δ_d →
      SharedSubtype D Δ Γ (v₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (v₁.substDecl T_d (αs.map LftVar.ofOpt) ρs) :=
  fun Γ hΓ h₀ h₁ => SharedSubtype.substDeclS hD h Γ hΓ.toS h₀ h₁

/-- Public access to the declaration-substitution induction. -/
theorem SharedSubtype.substituteDecl {D : DeclCtx} {Δ_d Δ : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ρs : List Ty} {Γ_d Γ : LftCtx}
    {v₀ v₁ : Ty} (hD : D.WellFormed) (h : SharedSubtype D Δ_d Γ_d v₀ v₁)
    (hΓ : SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ) (h₀ : v₀.WellFormedLayout D Δ_d) (h₁ : v₁.WellFormedLayout D Δ_d) :
    SharedSubtype D Δ Γ (v₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (v₁.substDecl T_d (αs.map LftVar.ofOpt) ρs) :=
  SharedSubtype.substDecl hD h Γ hΓ h₀ h₁

private theorem Subtype.substDeclAux {D : DeclCtx} {Δ Δ_d : TyVarCtx} (hD : D.WellFormed)
    {Γ_d : LftCtx} {Α_d : LftSet} {w₀ w₁ : Ty} (h : Subtype D Δ_d Γ_d Α_d w₀ w₁) :
    ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Ty) (Γ : LftCtx),
      SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
      w₀.WellFormedLayout D Δ_d → w₁.WellFormedLayout D Δ_d →
      Subtype D Δ Γ (Α_d.image (·.bind (T_d.lftArg αs)))
        (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs) := by
  refine @Subtype.recSub D Δ_d
    (fun Γ_d Α_d w₀ w₁ _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Ty) (Γ : LftCtx),
        SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.WellFormedLayout D Δ_d → w₁.WellFormedLayout D Δ_d →
        Subtype D Δ Γ (Α_d.image (·.bind (T_d.lftArg αs)))
          (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (fun Γ_d p w₀ w₁ _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Ty) (Γ : LftCtx),
        SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.WellFormedLayout D Δ_d → w₁.WellFormedLayout D Δ_d →
        SubtypeV D Δ Γ p (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (fun Γ_d Α_d ins w _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Ty) (Γ : LftCtx),
        SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ → w.WellFormedLayout D Δ_d →
        Forgettable D Δ Γ (Α_d.image (·.bind (T_d.lftArg αs))) ins
          (w.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
    ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
    ?shrLoanDeadLeft ?mutLoanRightForget ?mutLoanRight ?shrLoanRight
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?variants ?consVariants
        ?variantsCons
    ?variantsAdt ?covariant
    ?contravariant ?invariant ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse ?fVariants (t := h)
  substDeclCasesR

/-- **Subtyping between well-formed types is preserved by instantiating a declaration's
    binders.** -/
theorem Subtype.substDeclCS {D : DeclCtx} {Δ Δ_d : TyVarCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ρs : List Ty}
    (hD : D.WellFormed)
    {Γ_d : LftCtx} {Α_d : LftSet} {w₀ w₁ : Ty}
    (h : Subtype D Δ_d Γ_d Α_d w₀ w₁) :
    ∀ Γ : LftCtx, SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
      w₀.WellFormed D Δ_d → w₁.WellFormed D Δ_d →
      Subtype D Δ Γ (Α_d.image (·.bind (T_d.lftArg αs)))
        (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs) := by
  intro Γ hΓ h₀ h₁
  exact Subtype.substDeclAux hD h T_d αs ρs Γ hΓ h₀.toLayout h₁.toLayout

private theorem Forgettable.substDeclAux {D : DeclCtx} {Δ Δ_d : TyVarCtx} (hD : D.WellFormed)
    {Γ_d : LftCtx} {Α_d : LftSet} {inside : Bool} {v : Ty}
    (h : Forgettable D Δ_d Γ_d Α_d inside v) :
    ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Ty) (Γ : LftCtx),
      SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ → v.WellFormedLayout D Δ_d →
      Forgettable D Δ Γ (Α_d.image (·.bind (T_d.lftArg αs))) inside
        (v.substDecl T_d (αs.map LftVar.ofOpt) ρs) := by
  refine @Forgettable.recSub D Δ_d
    (fun Γ_d Α_d w₀ w₁ _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Ty) (Γ : LftCtx),
        SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.WellFormedLayout D Δ_d → w₁.WellFormedLayout D Δ_d →
        Subtype D Δ Γ (Α_d.image (·.bind (T_d.lftArg αs)))
          (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (fun Γ_d p w₀ w₁ _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Ty) (Γ : LftCtx),
        SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ →
        w₀.WellFormedLayout D Δ_d → w₁.WellFormedLayout D Δ_d →
        SubtypeV D Δ Γ p (w₀.substDecl T_d (αs.map LftVar.ofOpt) ρs) (w₁.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    (fun Γ_d Α_d ins w _ =>
      ∀ (T_d : TypeDecl) (αs : List (Option Lifetime)) (ρs : List Ty) (Γ : LftCtx),
        SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ → w.WellFormedLayout D Δ_d →
        Forgettable D Δ Γ (Α_d.image (·.bind (T_d.lftArg αs))) ins
          (w.substDecl T_d (αs.map LftVar.ofOpt) ρs))
    ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan
    ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
    ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
    ?shrLoanDeadLeft ?mutLoanRightForget ?mutLoanRight ?shrLoanRight
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons ?consAdt
    ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?variants ?consVariants
        ?variantsCons
    ?variantsAdt ?covariant
    ?contravariant ?invariant ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
    ?fSymbolic ?fIfThenElse ?fVariants (t := h)
  substDeclCasesR

/-- **Forgettability of a well-formed type is preserved by instantiating a declaration's
    binders.** -/
theorem Forgettable.substDeclCS {D : DeclCtx} {Δ Δ_d : TyVarCtx}
    {T_d : TypeDecl} {αs : List (Option Lifetime)} {ρs : List Ty}
    (hD : D.WellFormed)
    {Γ_d : LftCtx} {Α_d : LftSet} {inside : Bool} {v : Ty}
    (h : Forgettable D Δ_d Γ_d Α_d inside v) :
    ∀ Γ : LftCtx, SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ → v.WellFormed D Δ_d →
      Forgettable D Δ Γ (Α_d.image (·.bind (T_d.lftArg αs))) inside
        (v.substDecl T_d (αs.map LftVar.ofOpt) ρs) := by
  intro Γ hΓ h₀
  exact Forgettable.substDeclAux hD h T_d αs ρs Γ hΓ h₀.toLayout

/-- `Forgettable.substDeclCS` read at the empty index, a fixed point of the declaration's
    lifetime renaming. -/
theorem Forgettable.substDeclCS_empty {D : DeclCtx} {Δ Δ_d : TyVarCtx}
    {T_d : TypeDecl} {αs : List (Option Lifetime)} {ρs : List Ty}
    (hD : D.WellFormed)
    {Γ_d : LftCtx} {inside : Bool} {v : Ty}
    (h : Forgettable D Δ_d Γ_d ∅ inside v) :
    ∀ Γ : LftCtx, SubstOk D Δ Δ_d T_d αs ρs Γ_d Γ → v.WellFormed D Δ_d →
      Forgettable D Δ Γ ∅ inside (v.substDecl T_d (αs.map LftVar.ofOpt) ρs) := by
  intro Γ hΓ h₀
  have hf := Forgettable.substDeclCS (Δ := Δ) (ρs := ρs) hD h Γ hΓ h₀
  rwa [Finset.image_empty] at hf

/-! ### Opening a binder in a forgettability derivation -/

/-- A type declaration binding exactly the lifetimes of `F` (and no type
    variable), used to express a lifetime map as a declaration
    instantiation. -/
noncomputable def lftDecl (F : Finset Lifetime) : TypeDecl :=
  { name := ""
    lifetimes := F.toList.map (fun α => ⟨α, .invariant⟩)
    typeVars := []
    constructors := []
    move := none
    copy := none
    forget := []
    call := []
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

theorem lftDecl_tyArg {F : Finset Lifetime} {τs : List Ty} {a : String} :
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
    {αs : List (Option Lifetime)} {τs : List Ty}
    (hd : D.HasTypeDecl T T_d)
    (hlen : τs.length = T_d.typeVars.length)
    (hargs : ∀ v ∈ τs, v.WellFormedL D Δ)
    (hτlc : ∀ v ∈ τs, v.ClosedIn [])
    (hlft : AdtLftForgettable D Γ T αs)
    (hvars : ∀ j (hj : j < τs.length),
      T_d.varIsForget j = true → Forgettable D Δ Γ ∅ false τs[j])
    (n : Nat) {τ : Ty} (hτ : τ ∈ T_d.fieldTypes n αs τs) :
    Forgettable D Δ Γ ∅ false τ := by
  rw [TypeDecl.fieldTypes_eq_substDecl] at hτ
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hτ
  -- the constructor at index `n` is either a real one or the empty default
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor] at hf ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hf; simp at hf
    | some Ctor => simpa using List.mem_of_getElem? hn
  have hn : n < T_d.constructors.length := by
    by_contra hn
    simp [TypeDecl.ctor, List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega),
      Constructor.types] at hf
  -- the existential lifetimes of `T_d.C_n`, live in the context `Γ_n` of the
  -- well-formed forgettability conditions, are instantiated by `∅`
  have hcon := (hD.typeDecl hd).1
  have hdecl : Forgettable D T_d.tyVarCtx (T_d.ctorLftCtx n hcon) ∅ false f :=
    (hD.typeDecl hd).2.2.2.2.2.1.types hn hf
  have hle : Ctx.Le (T_d.ctorLftCtx n hcon) (T_d.lftCtx hcon) :=
    Ctx.Le.of_subset (fun _ hc => hc)
      (fun _ hx => LftDead.dead rfl (fun hl => hx (Finset.mem_union_left _ hl)))
  obtain ⟨T_dl, hdl, hcons⟩ := AdtLftForgettable.iff.mp hlft
  rw [hdl.unique hd] at hcons
  have hok := LftSubstOk.of_entailed (hconsistent := hcon) (αs := αs) hcons
  have hwτ : ∀ v ∈ τs, v.WellFormed D Δ := fun v hv =>
    Ty.WellFormed.iff_closed_L.mpr ⟨hτlc v hv, hargs v hv⟩
  have hfw : f.WellFormed D T_d.tyVarCtx := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    exact (hD.wellFormedCtors hd).types hctor i hi
  refine Forgettable.substDeclCS_empty (Δ := Δ) hD hdecl Γ
    ⟨⟨fun h => hok.1 (hle.lftLe h), fun h => hok.2 (hle.lftDead h)⟩, ?_, le_of_eq hlen.symm,
      hwτ,
      fun a ha => Or.inl (by simpa [TypeDecl.tyVarCtx] using ha)⟩ hfw
  intro a hb
  simp only [TyVarForget, TypeDecl.tyVarCtx, Set.mem_ofPred_eq] at hb
  obtain ⟨i, hi, hvi, heq⟩ := hb
  injection heq with hname hcap
  subst hname
  have hiρ : i < τs.length := by omega
  rw [TypeDecl.tyArg_getElem (hD.typeDecl hd).1.2.2.2.2.2.1 hi,
    List.getElem?_eq_getElem hiρ, Option.getD_some]
  exact hvars i hiρ hvi

end BorrowCheck.BC

end
