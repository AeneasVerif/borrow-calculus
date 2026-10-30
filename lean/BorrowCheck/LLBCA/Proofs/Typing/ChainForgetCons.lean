module

public import BorrowCheck.LLBCA.Proofs.Typing.ChainForgetTuple
public import BorrowCheck.BC.Proofs.ExtFieldForgettable
public import BorrowCheck.BC.Proofs.ExtDeadNorm

@[expose] public section

/-!
# The `chain_forget` head decomposition at a constructor application (D-CONS)

As at a tuple (`ChainForgetTuple.lean`), a chain from `cons T n τ⃗ σ⃗` may wrap it in loans, step
under them, remove them, step the fields (ExtSubtype-Cons), compose in the sealed context, or
forget the whole wrapped value (a *stop*). In addition it may fold the constructor
(ExtSubtype-Cons-Adt, binding its existential lifetimes to `γ⃗`): the fields then follow the
instantiated field types `T_d.fieldTypes n α⃗ τ⃗ γ⃗` of the folded `T<α⃗, τ⃗>`, which move with
the arguments of `T` (ExtSubtype-Adt, `TypeDecl.fieldTypes_extSubtype_regular`), until the folded
value is forgotten (ExtForgettable-Adt hands the forgettability of its arguments down to every
instantiated field type, `BC.ExtForgettable.adt_fieldTypes`), or unfolded again
(ExtSubtype-Adt-Struct) at the same instantiation `γ⃗`. `ConsSpine T n a ρ⃗` relates such a
wrapped constructor application or folded ADT to its fields, each under the shared-loan wrappers
of `a`.

When the final forgettability is ExtForgettable-Cons-Exists binding `γ⃗` at a live `μ^?`, the
fields are forgotten assuming `μ^? ≤ γ⃗`; the decomposition returns the binders, which
Forgettable-Adt (`cons = true`) binds in turn (`ConsSpine.xf`, `chainForget.cons_inv_mu`).

One case is not covered (documented at the corresponding case): an unfold at an instantiation
`γ⃗'` different from the one `γ⃗` of the preceding fold (the fields are then related to `τf(γ⃗)`
while the chain continues from `τf(γ⃗')`).

Proof-only. -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : BC.TyVarCtx}

/-- `a` is a constructor application `cons T n τ⃗ ρ⃗` or a folded `T<α⃗, τ⃗>` whose `n`-th
    constructor, its existential lifetimes instantiated by `γ⃗`, has the field types `ρ⃗`,
    wrapped in loans; `ρ⃗` are the fields under the shared-loan wrappers of `a` (the mutable and
    reserved loan wrappers are dropped). Proof-only. -/
inductive ConsSpine (D : BC.DeclCtx) (T : String) (n : Nat) : BC.Value → List BC.Value → Prop where
  | cons {a : BC.Value} {τs ρs : List BC.Value} : a = .cons T n τs ρs → ConsSpine D T n a ρs
  | adt {a : BC.Value} {T_d : BC.TypeDecl} {αs γs : List (Option Lifetime)}
      {τs ρs : List BC.Value} :
      a = .adt T (αs.map BC.LftVar.ofOpt) τs → D.HasTypeDecl T T_d →
      n < T_d.constructors.length → γs.length = (T_d.ctorExists n).length →
      ρs = T_d.fieldTypes n αs τs γs → ConsSpine D T n a ρs
  | mutLoan {a a' : BC.Value} {ρs : List BC.Value} {α : Option Lifetime} :
      a = .mutLoan α a' → ConsSpine D T n a' ρs → ConsSpine D T n a ρs
  | resLoan {a a' τ_p τ_c : BC.Value} {ρs : List BC.Value} {α β : Option Lifetime} :
      a = .resLoan α τ_p τ_c β a' → ConsSpine D T n a' ρs → ConsSpine D T n a ρs
  | shrLoan {a a' : BC.Value} {ρs ρs' : List BC.Value} {α : Option Lifetime} :
      a = .shrLoan α a' → ρs = ρs'.map (.shrLoan α) → ConsSpine D T n a' ρs' →
      ConsSpine D T n a ρs

/-- The heads a `ConsSpine` source may have. -/
def ConsSpineHead : BC.Value → Prop
  | .cons _ _ _ _ => True
  | .adt _ _ _ => True
  | .mutLoan _ _ => True
  | .shrLoan _ _ => True
  | .resLoan _ _ _ _ _ => True
  | _ => False

namespace ConsSpine

variable {T : String} {n : Nat}

theorem head_ok {a : BC.Value} {ρs : List BC.Value} (h : ConsSpine D T n a ρs) :
    ConsSpineHead a := by
  cases h with
  | cons he => subst he; trivial
  | adt he => subst he; trivial
  | mutLoan he _ => subst he; trivial
  | resLoan he _ => subst he; trivial
  | shrLoan he _ _ => subst he; trivial

theorem cons_inv {T' : String} {n' : Nat} {τs υs ρs : List BC.Value}
    (h : ConsSpine D T n (.cons T' n' τs υs) ρs) : T' = T ∧ n' = n ∧ ρs = υs := by
  cases h with
  | cons he => cases he; exact ⟨rfl, rfl, rfl⟩
  | adt he => cases he
  | mutLoan he _ => cases he
  | resLoan he _ => cases he
  | shrLoan he _ _ => cases he

theorem adt_inv {T' : String} {αs : List (Option Lifetime)} {τs ρs : List BC.Value}
    (h : ConsSpine D T n (.adt T' (αs.map BC.LftVar.ofOpt) τs) ρs) :
    T' = T ∧ ∃ T_d γs, D.HasTypeDecl T T_d ∧ n < T_d.constructors.length ∧
      γs.length = (T_d.ctorExists n).length ∧ ρs = T_d.fieldTypes n αs τs γs := by
  cases h with
  | adt he hd hn hγ hρ =>
    injection he with hT hα hτ
    rw [BC.LftVar.map_ofOpt_inj] at hα
    subst hT hα hτ
    exact ⟨rfl, _, _, hd, hn, hγ, hρ⟩
  | cons he => cases he
  | mutLoan he _ => cases he
  | resLoan he _ => cases he
  | shrLoan he _ _ => cases he

theorem mutLoan_inv {α : Option BC.LftVar} {τ : BC.Value} {ρs : List BC.Value}
    (h : ConsSpine D T n (.mutLoan α τ) ρs) : ConsSpine D T n τ ρs := by
  cases h with
  | mutLoan he hi =>
    injection he with _ hτ
    subst hτ
    exact hi
  | cons he => cases he
  | adt he => cases he
  | resLoan he _ => cases he
  | shrLoan he _ _ => cases he

theorem resLoan_inv {α β : Option BC.LftVar} {τ_p τ_c τ_f : BC.Value} {ρs : List BC.Value}
    (h : ConsSpine D T n (.resLoan α τ_p τ_c β τ_f) ρs) : ConsSpine D T n τ_f ρs := by
  cases h with
  | resLoan he hi =>
    injection he with _ _ _ _ hτ
    subst hτ
    exact hi
  | cons he => cases he
  | adt he => cases he
  | mutLoan he _ => cases he
  | shrLoan he _ _ => cases he

theorem shrLoan_inv {α : Option Lifetime} {τ : BC.Value} {ρs : List BC.Value}
    (h : ConsSpine D T n (.shrLoan α τ) ρs) :
    ∃ ρs', ρs = ρs'.map (.shrLoan α) ∧ ConsSpine D T n τ ρs' := by
  cases h with
  | shrLoan he hρ hi =>
    injection he with hα hτ
    rw [BC.LftVar.monadLift_inj] at hα
    subst hα hτ
    exact ⟨_, hρ, hi⟩
  | cons he => cases he
  | adt he => cases he
  | mutLoan he _ => cases he
  | resLoan he _ => cases he

end ConsSpine

/-- Replacing dead lifetimes keeps a `ConsSpine` head. -/
theorem ConsSpineHead.replaceDead_ne_fnPtr {τ : BC.Value} (h : ConsSpineHead τ)
    {Γ : BC.LftCtx} {γ : Lifetime} {n : Nat} {C : List BC.LftVarConstraint}
    {τs : List BC.Value} {τ' : BC.Value} :
    BC.Value.replaceDead Γ γ τ ≠ .fnPtr n C τs τ' := by
  cases τ with
  | cons _ _ _ _ => simp [BC.Value.replaceDead, BC.Value.mapOptLifetimes]
  | adt _ _ _ => simp [BC.Value.replaceDead, BC.Value.mapOptLifetimes]
  | mutLoan _ _ => simp [BC.Value.replaceDead, BC.Value.mapOptLifetimes]
  | shrLoan _ _ => simp [BC.Value.replaceDead, BC.Value.mapOptLifetimes]
  | resLoan _ _ _ _ _ => simp [BC.Value.replaceDead, BC.Value.mapOptLifetimes]
  | lit _ | var _ | ifThenElse _ _ _ | mutBorrow _ _ _ | shrBorrow _ _ | resBorrow _ _ _ _
  | bot _ | fnPtr _ _ _ _ | tuple _ | symbolic _ _ | box _ =>
    simp [ConsSpineHead] at h

/-! ### Forgetting a wrapped constructor application or folded ADT -/

section Forget

/-- The premises of ExtForgettable-Adt in any context give ExtForgettable-Adt in `ext(Γ.ctx)`:
    they bind nothing, and the type arguments are forgotten in the sealed context. -/
theorem _root_.BorrowCheck.BC.ExtForgettable.adt_toExt {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool} {T : String} {T_d : BC.TypeDecl}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (hd : D.HasTypeDecl T T_d) (hlenα : T_d.lifetimes.length = αs.length)
    (hlenτ : T_d.typeVars.length = τs.length) (hent : BC.ExtAdtLftForgettable D Γ T αs)
    (hvars : ∀ j (hj : j < τs.length),
      T_d.forget[j]? = some true → BC.ExtForgettable D Δ Γ.seal none ∅ false τs[j]) :
    BC.ExtForgettable D Δ (.ext Γ.ctx) μ Α inside (.adt T (αs.map BC.LftVar.ofOpt) τs) := by
  obtain ⟨T_d', hd', αs', hlen, hcomp, _, hcons⟩ := hent
  refine .adt rfl hd hlenα hlenτ (fun _ _ _ _ hm => by simp [BC.ExtLftCtx.forbidden,
      BC.ExtLftCtx.ext] at hm) (fun _ _ => by simp [BC.ExtLftCtx.NoForbidden,
      BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext])
    ⟨T_d', hd', αs', hlen, hcomp, fun _ _ _ _ hm => by
      simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext] at hm, hcons⟩ (fun j hj hf => ?_)
  simpa only [BC.ExtLftCtx.seal, BC.ExtLftCtx.ext, BC.ExtLftCtx.forbidden,
    Finset.union_empty] using xf_dropConsumed (hvars j hj hf)

end Forget

/-- **Forgetting a wrapped constructor application or folded ADT forgets its fields**, at the
    same `μ^?` and `inside`, in contexts binding pairwise disjoint parts of the bindable
    lifetimes, over the lifetime context extended by `μ^? ≤ γ⃗` for the existential lifetimes
    `γ⃗` that the constructor application binds by ExtForgettable-Cons-Exists at a live `μ^?`
    (`γ⃗ = []` otherwise): bindable, pairwise distinct, disjoint from the parts, and of the
    existential arity of the constructor. -/
theorem ConsSpine.xf (hD : D.WellFormed) {T : String} {n : Nat} {Γ₀ : BC.LftCtx} :
    ∀ {a : BC.Value} {ρs : List BC.Value}, ConsSpine D T n a ρs → ∀ {Γ : BC.ExtLftCtx}
      {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool}, Γ.ctx = Γ₀ →
      a.WellFormed D Δ → BC.ExtForgettable D Δ Γ μ Α inside a →
      ∃ (γs : List Lifetime) (Xs : Nat → Finset Lifetime), XsOk Γ.exists Xs ∧
        (∀ γ ∈ γs, γ ∈ Γ.exists) ∧ γs.Nodup ∧ (∀ i, ∀ γ ∈ γs, γ ∉ Xs i) ∧
        (γs ≠ [] → ¬ BC.LftDead Γ₀ μ ∧
          ∃ T_d, D.HasTypeDecl T T_d ∧ γs.length = (T_d.ctorExists n).length) ∧
        ∀ i (hi : i < ρs.length), BC.ExtForgettable D Δ
          ⟨Γ₀.extend [] (BC.LftOptConstraint.leEach μ γs), Xs i, ∅⟩ μ Α inside ρs[i] := by
  intro a ρs h
  induction h with
  | cons he =>
    intro Γ μ Α inside hΓ _ hf
    subst he hΓ
    cases hf with
    | @cons _ _ _ _ _ _ _ _ _ _ Γs hv _ _ _ _ hsplit hlenΓ hfields =>
      injection hv with _ _ _ hυ
      subst hυ
      refine ⟨[], _, hsplit.xsOk, by simp, List.nodup_nil, by simp, by simp, fun i hi => ?_⟩
      have hi' : i < Γs.length := by omega
      have hx := (BC.ExtSubtype.equiv_all.2 (hfields i hi) _ (extCtx_equiv_plain _))
      rw [hsplit.ctx_eq i hi'] at hx
      rw [BC.LftCtx.extend_leEach_nil]
      simp only [hi', dif_pos]
      exact hx
    | @consExists _ Γ' _ _ _ _ _ _ _ _ _ γs Γs hv hd _ _ _ hlenγ hγsub hnodup hΓ' hsplit hlenΓ
        hfields =>
      injection hv with hT hn' _ hυ
      subst hT hn' hυ hΓ'
      have hsub : ((Γ.withExists (Γ.exists \ γs.toFinset)).extendC
          (BC.LftOptConstraint.leEach μ γs)).exists ⊆ Γ.exists \ γs.toFinset := by
        intro x hx
        simp only [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, BC.ExtLftCtx.withExists,
          Finset.mem_inter] at hx
        exact hx.1
      by_cases hγ : γs = [] ∨ BC.LftDead Γ.ctx μ
      case pos =>
        have hctx : Γ.ctx.extend [] (BC.LftOptConstraint.leEach μ γs) = Γ.ctx := by
          rcases hγ with hγ | hγ
          case inl =>
            subst hγ
            exact BC.LftCtx.extend_leEach_nil Γ.ctx μ
          case inr => exact BC.LftCtx.extend_nil_leEach_dead hγ γs
        refine ⟨[], _, hsplit.xsOk.mono (hsub.trans Finset.sdiff_subset), by simp,
          List.nodup_nil, by simp, by simp, fun i hi => ?_⟩
        rw [BC.LftCtx.extend_leEach_nil]
        have hi' : i < Γs.length := by omega
        have hx := (BC.ExtSubtype.equiv_all.2 (hfields i hi) _ (extCtx_equiv_plain _))
        rw [hsplit.ctx_eq i hi'] at hx
        simp only [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, BC.ExtLftCtx.withExists,
          hctx] at hx
        simp only [hi', dif_pos]
        exact hx
      case neg =>
        have hne : γs ≠ [] := fun h => hγ (Or.inl h)
        have hlive : ¬ BC.LftDead Γ.ctx μ := fun h => hγ (Or.inr h)
        refine ⟨γs, _, hsplit.xsOk.mono (hsub.trans Finset.sdiff_subset),
          fun γ hγ' => hγsub (List.mem_toFinset.mpr hγ'), hnodup, fun i γ hγ' hx => ?_,
          fun _ => ⟨hlive, _, hd, hlenγ⟩, fun i hi => ?_⟩
        · have hx' := hsub ((hsplit.xsOk).1 i hx)
          exact (Finset.mem_sdiff.mp hx').2 (List.mem_toFinset.mpr hγ')
        · have hi' : i < Γs.length := by omega
          have hx := (BC.ExtSubtype.equiv_all.2 (hfields i hi) _ (extCtx_equiv_plain _))
          rw [hsplit.ctx_eq i hi'] at hx
          simp only [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, BC.ExtLftCtx.withExists] at hx
          simp only [hi', dif_pos]
          exact hx
    | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | mutLoan hv
    | shrLoan hv | mutBorrow hv | resBorrow hv | resLoan hv | adt hv | struct hv
    | symbolic hv | ifThenElse hv => cases hv
  | @adt a T_d αs γs τs ρs he hd hn hγ hρ =>
    intro Γ μ Α inside hΓ hw hf
    subst he hρ hΓ
    cases hf with
    | adt hv hd₁ hlenα hlenτ _ _ hent hvars =>
      injection hv with hT hα hτs
      rw [BC.LftVar.map_ofOpt_inj] at hα
      subst hT hα hτs
      obtain rfl := hd.unique hd₁
      have hx := BC.ExtForgettable.adt_toExt (μ := μ) (Α := Α) (inside := inside) hd hlenα
        hlenτ hent hvars
      refine ⟨[], fun _ => ∅, XsOk.empty _, by simp, List.nodup_nil, by simp, by simp,
        fun i hi => ?_⟩
      rw [BC.LftCtx.extend_leEach_nil]
      exact BC.ExtForgettable.adt_fieldTypes hD hd hw hx n μ (List.getElem_mem hi)
    | @struct _ _ _ _ _ _ _ _ _ _ Γs hv hd₂ _ _ hone hex _ _ hτf hsplit hlenΓ hfields =>
      injection hv with hT hα hτs
      rw [BC.LftVar.map_ofOpt_inj] at hα
      subst hT hα hτs
      obtain rfl := hd.unique hd₂
      subst hτf
      have hn0 : n = 0 := by omega
      subst hn0
      have hγ0 : γs = [] := List.eq_nil_of_length_eq_zero (by rw [hγ, hex]; rfl)
      subst hγ0
      refine ⟨[], _, hsplit.xsOk, by simp, List.nodup_nil, by simp, by simp, fun i hi => ?_⟩
      have hi' : i < Γs.length := by
        simp only [BC.TypeDecl.fieldTypes, List.length_map] at hi
        omega
      have hx := (BC.ExtSubtype.equiv_all.2 (hfields i hi' hi) _ (extCtx_equiv_plain _))
      rw [hsplit.ctx_eq i hi'] at hx
      rw [BC.LftCtx.extend_leEach_nil]
      simp only [hi', dif_pos]
      exact hx
    | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | mutLoan hv
    | shrLoan hv | mutBorrow hv | resBorrow hv | resLoan hv | cons hv | consExists hv
    | symbolic hv | ifThenElse hv => cases hv
  | mutLoan he _ ih =>
    intro Γ μ Α inside hΓ hw hf
    subst he
    obtain ⟨γs, Xs, hXs, hγE, hnd, hγX, hγT, hx⟩ := ih (Γ := Γ.seal) hΓ
      (BC.Value.WellFormed.mutLoan_iff.mp hw).1 hf.mutLoan_inv'
    exact ⟨γs, Xs, hXs.mono (by simp), fun γ hγ' => absurd (hγE γ hγ') (by simp), hnd, hγX,
      hγT, hx⟩
  | resLoan he _ ih =>
    intro Γ μ Α inside hΓ hw hf
    subst he
    obtain ⟨γs, Xs, hXs, hγE, hnd, hγX, hγT, hx⟩ := ih (Γ := Γ.seal) hΓ
      (BC.Value.WellFormed.resLoan_iff.mp hw).2.2.2.2.1 hf.resLoan_inv'.mutLoan_inv'
    exact ⟨γs, Xs, hXs.mono (by simp), fun γ hγ' => absurd (hγE γ hγ') (by simp), hnd, hγX,
      hγT, hx⟩
  | @shrLoan a a' ρs ρs' α he hρ _ ih =>
    intro Γ μ Α inside hΓ hw hf
    subst he hρ hΓ
    obtain ⟨hnf, hin, hor⟩ := hf.shrLoan_inv_full
    obtain ⟨γs, Xs, hXs, hγE, hnd, hγX, hγT, hx⟩ := ih (Γ := Γ.restrict α) rfl
      (BC.Value.WellFormed.shrLoan_iff.mp hw).1 hin
    have hle := BC.Ctx.Le.self_extend_nil Γ.ctx (BC.LftOptConstraint.leEach μ γs)
    let Γp : BC.ExtLftCtx := ⟨Γ.ctx.extend [] (BC.LftOptConstraint.leEach μ γs), Γ.exists,
      Γ.consumed⟩
    refine ⟨γs, Xs, hXs.mono (restrict_exists_subset Γ α),
      fun γ hγ' => restrict_exists_subset Γ α (hγE γ hγ'), hnd, hγX, hγT, fun i hi => ?_⟩
    have hi' : i < ρs'.length := by simpa using hi
    have hXp : Xs i ⊆ (Γp.restrict α).exists := by
      intro x hx'
      have hxr := hXs.1 i hx'
      simp only [BC.ExtLftCtx.restrict, Finset.mem_filter] at hxr ⊢
      exact ⟨hxr.1, hle.lftLe hxr.2⟩
    have hor' : inside = true ∨ BC.LftDead Γp.ctx α ∨
        ∃ γ ∈ Α, Γp.NotForbidden γ ∧ BC.LftLe Γp.ctx α γ := by
      rcases hor with h | h | ⟨γ, hγ', hnfγ, hαγ⟩
      case inl => exact Or.inl h
      case inr.inl => exact Or.inr (Or.inl (hle.lftDead h))
      case inr.inr => exact Or.inr (Or.inr ⟨γ, hγ', hnfγ, hle.lftLe hαγ⟩)
    simp only [List.getElem_map]
    exact xf_shrLoan_rewrap (Γ := Γp) (fun a ha hmem => hnf a ha
      (Finset.mem_union_left _ (restrict_exists_subset Γ α (hXs.1 i hmem)))) hXp
      (hx i hi') hor'

/-! ### One step -/

/-- The outcome of one step from a wrapped constructor application or folded ADT, binding a part
    of `E`: every field follows by at most one step (`BoxSeg`), or every field stops (`IteStop`),
    the fields binding pairwise disjoint parts of `E`. Proof-only. -/
def ConsStepResult (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (T : String) (n : Nat) (Γ₀ : BC.LftCtx)
    (E : Finset Lifetime) (Α : BC.LftSet) (b : BC.Value) (ρs : List BC.Value) : Prop :=
  ∃ Xs, XsOk E Xs ∧
    ((∃ ρs', ConsSpine D T n b ρs' ∧ ρs'.length = ρs.length ∧
        ∀ i (hi : i < ρs.length) (hi' : i < ρs'.length),
          BoxSeg D Δ Γ₀ ⟨Γ₀, Xs i, ∅⟩ Α ρs[i] ρs'[i]) ∨
      ∀ i (hi : i < ρs.length), IteStop D Δ Γ₀ ⟨Γ₀, Xs i, ∅⟩ Α b ρs[i])

/-- Transforming a step result componentwise (a wrapper rule around the step). -/
theorem ConsStepResult.map {T : String} {n : Nat} {Γ₀ : BC.LftCtx} {E E' : Finset Lifetime}
    {Α Α' : BC.LftSet}
    {b b' : BC.Value} {ρs : List BC.Value} (g g' : BC.Value → BC.Value)
    (h : ConsStepResult D Δ T n Γ₀ E Α b ρs) (hE : E ⊆ E')
    (hsp : ∀ ρs', ConsSpine D T n b ρs' → ConsSpine D T n b' (ρs'.map g'))
    (hseg : ∀ X ⊆ E, ∀ ρ ρ', BoxSeg D Δ Γ₀ ⟨Γ₀, X, ∅⟩ Α ρ ρ' →
      BoxSeg D Δ Γ₀ ⟨Γ₀, X, ∅⟩ Α' (g ρ) (g' ρ'))
    (hstop : ∀ X ⊆ E, ∀ ρ, IteStop D Δ Γ₀ ⟨Γ₀, X, ∅⟩ Α b ρ →
      IteStop D Δ Γ₀ ⟨Γ₀, X, ∅⟩ Α' b' (g ρ)) :
    ConsStepResult D Δ T n Γ₀ E' Α' b' (ρs.map g) := by
  obtain ⟨Xs, hXs, h⟩ := h
  refine ⟨Xs, hXs.mono hE, ?_⟩
  rcases h with ⟨ρs', hR, hlen, hs⟩ | hst
  case inl =>
    refine Or.inl ⟨ρs'.map g', hsp ρs' hR, by simp [hlen], fun i hi hi' => ?_⟩
    simp only [List.getElem_map]
    exact hseg (Xs i) (hXs.1 i) _ _ (hs i (by simpa using hi) (by simpa using hi'))
  case inr =>
    refine Or.inr fun i hi => ?_
    simp only [List.getElem_map]
    exact hstop (Xs i) (hXs.1 i) _ (hst i (by simpa using hi))

/-- `ConsStepResult.map` with the identity on the components. -/
theorem ConsStepResult.mapId {T : String} {n : Nat} {Γ₀ : BC.LftCtx} {E E' : Finset Lifetime}
    {Α Α' : BC.LftSet}
    {b b' : BC.Value} {ρs : List BC.Value}
    (h : ConsStepResult D Δ T n Γ₀ E Α b ρs) (hE : E ⊆ E')
    (hsp : ∀ ρs', ConsSpine D T n b ρs' → ConsSpine D T n b' ρs')
    (hseg : ∀ X ⊆ E, ∀ ρ ρ', BoxSeg D Δ Γ₀ ⟨Γ₀, X, ∅⟩ Α ρ ρ' → BoxSeg D Δ Γ₀ ⟨Γ₀, X, ∅⟩ Α' ρ ρ')
    (hstop : ∀ X ⊆ E, ∀ ρ, IteStop D Δ Γ₀ ⟨Γ₀, X, ∅⟩ Α b ρ → IteStop D Δ Γ₀ ⟨Γ₀, X, ∅⟩ Α' b' ρ) :
    ConsStepResult D Δ T n Γ₀ E' Α' b' ρs := by
  have h' := h.map id id hE (fun ρs' hR => by rw [List.map_id]; exact hsp ρs' hR) hseg hstop
  rwa [List.map_id] at h'

/-- The variance-indexed premises of ExtSubtype-Adt, read in a sealed context, hold in
    `ext(Γ.ctx)`. -/
theorem _root_.BorrowCheck.BC.ExtSubtypeV.unseal {Γ : BC.ExtLftCtx} {m : BC.ExtSubtypeMode}
    {p : BC.Variance} {τ τ' : BC.Value} (h : BC.ExtSubtypeV D Δ Γ.seal m p τ τ') :
    BC.ExtSubtypeV D Δ (.ext Γ.ctx) m p τ τ' := by
  cases h with
  | covariant h => exact .covariant h.unseal
  | contravariant h => exact .contravariant h.unseal
  | invariant h₀ h₁ => exact .invariant h₀.unseal h₁.unseal

/-- **One step from a wrapped constructor application or folded ADT** in a regular-mode chain
    context: the step is simulated on every field by at most one step, the fields binding
    pairwise disjoint parts of the step's bindable lifetimes, or is a stop. The bindable
    lifetimes are not dead, and the enclosing shared-loan lifetimes are not forbidden. -/
theorem ConsSpine.step (hD : D.WellFormed) {T : String} {n : Nat} {Γ₀ : BC.LftCtx}
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : BC.ExtSubtype D Δ Γ Α m a b)
    (hm : m = .regular) (hΓ : Γ.ctx = Γ₀) (hlive : ∀ γ ∈ Γ.exists, ¬ BC.LftDead Γ₀ (some γ))
    (hnfΑ : ∀ γ ∈ Α, Γ.NotForbidden γ) (hw : a.WellFormed D Δ)
    {ρs : List BC.Value} (hR : ConsSpine D T n a ρs) :
    ConsStepResult D Δ T n Γ₀ Γ.exists Α b ρs := by
  subst hΓ
  revert hR
  revert ρs
  revert hw
  revert hnfΑ
  revert hlive
  revert hm
  apply BC.ExtSubtype.recAll
    (motive_1 := fun Γ Α m a b _ => m = .regular →
      (∀ γ ∈ Γ.exists, ¬ BC.LftDead Γ.ctx (some γ)) → (∀ γ ∈ Α, Γ.NotForbidden γ) →
      a.WellFormed D Δ →
      ∀ ρs : List BC.Value, ConsSpine D T n a ρs → ConsStepResult D Δ T n Γ.ctx Γ.exists Α b ρs)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ => True) (t := h)
  case covariant | contravariant | invariant | fVar | fBox | fLit | fShrBorrow | fBot | fFnPtr
    | fTuple | fMutLoan | fShrLoan | fMutBorrow | fResBorrow | fResLoan | fAdt | fCons
    | fConsExists | fStruct | fSymbolic | fIfThenElse =>
    intros
    trivial
  case literalValue | mutBorrow | shrBorrow | resBorrow | resBorrowActivate | resBorrowRight
    | ifThenElse | tuple | symbolicElim | symbolicSubtype | box =>
    intros
    subst_vars
    exact absurd ‹ConsSpine _ _ _ _ _›.head_ok (by simp [ConsSpineHead])
  case sharedShrLoanLeft | sharedBot | sharedMutLoanRight | sharedResLoan
    | sharedResLoanActivate =>
    intros
    subst_vars
    exact absurd ‹BC.ExtSubtypeMode.IsShared _› (by simp [BC.ExtSubtypeMode.IsShared])
  case mutBorrowExists | sharedMutLoanExists | sharedResLoanExists | sharedResBorrowExists
    | sharedAdtStructView | sharedConsAdtView =>
    intros
    subst_vars
    contradiction
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrep
    intros
    exact absurd hrep ‹ConsSpine _ _ _ _ _›.head_ok.replaceDead_ne_fnPtr
  case refl =>
    intro Γ Α m v₀ v₁ τ he₀ he₁ _ _ _ _ _ ρs hR
    subst he₀ he₁
    exact ⟨fun _ => ∅, XsOk.empty _, Or.inl ⟨ρs, hR, rfl, fun _ _ _ => Or.inl rfl⟩⟩
  case transRule =>
    intro Γ Α m v₀ v₁ v₂ s₀ s₁ ih₀ ih₁ hm hlive hnfΑ hw ρs hR
    subst hm
    have hnfS := nfA_seal hnfΑ
    have hE : Γ.seal.exists ⊆ Γ.exists := by simp
    obtain ⟨Xs₀, hXs₀, h₀⟩ := ih₀ rfl live_seal hnfS hw ρs hR
    have hE₀ : ∀ i, Xs₀ i ⊆ ∅ := fun i => hXs₀.1 i
    rcases h₀ with ⟨ρs₁, hR₁, hlen₁, hs₁⟩ | hst
    case inl =>
      obtain ⟨Xs₁, hXs₁, h₁⟩ := ih₁ rfl live_seal hnfS (s₀.wf_fwd hD hw) ρs₁ hR₁
      have hE₁ : ∀ i, Xs₁ i ⊆ ∅ := fun i => hXs₁.1 i
      refine ⟨Xs₁, hXs₁.mono hE, ?_⟩
      rcases h₁ with ⟨ρs₂, hR₂, hlen₂, hs₂⟩ | hst
      case inl =>
        refine Or.inl ⟨ρs₂, hR₂, hlen₂.trans hlen₁, fun i hi hi' => ?_⟩
        have hi₁ : i < ρs₁.length := by omega
        exact (((hs₁ i hi hi₁).ofEmpty (hE₀ i)).trans ((hs₂ i hi₁ hi').ofEmpty (hE₁ i))).toSeg
      case inr =>
        refine Or.inr fun i hi => ?_
        have hi₁ : i < ρs₁.length := by omega
        exact IteStop.after_base (hE₁ i) ((hs₁ i hi hi₁).ofEmpty (hE₀ i)) (hst i hi₁)
    case inr =>
      exact ⟨Xs₀, hXs₀.mono hE, Or.inr fun i hi => (hst i hi).mapB (fun hB =>
        s₁.falseBlock (by simp [BC.ExtSubtypeMode.IsShared]) hB)⟩
  case cons =>
    intro Γ Α m v₀ v₁ T' n' τs τs' υs υs' Γs he₀ he₁ _ _ hlen hsplit hlenΓ hsteps _ hm _ _ _
      ρs hR
    subst he₀ he₁ hm
    obtain ⟨rfl, rfl, rfl⟩ := hR.cons_inv
    refine ⟨_, hsplit.xsOk, Or.inl ⟨υs', .cons rfl, hlen.symm, fun i hi hi' => ?_⟩⟩
    have hi'' : i < Γs.length := by omega
    have hs := BC.ExtSubtype.equiv_all.1 (hsteps i hi) _ (extCtx_equiv_plain _)
    rw [hsplit.ctx_eq i hi''] at hs
    simp only [hi'', dif_pos]
    exact Or.inr (Or.inl hs)
  case consAdt =>
    intro Γ Α m v₀ v₁ T' T_d n' αs' τs τs' υs τf γs Γs he₀ he₁ hd _ _ _ hn hγ _ _ _ _ hτf
      hlenυ hsplit hlenΓ hsteps _ hm _ _ _ ρs hR
    subst he₀ he₁ hm
    obtain ⟨rfl, rfl, rfl⟩ := hR.cons_inv
    have hlenf : τf.length = ρs.length := by
      subst hτf
      simp only [BC.TypeDecl.fieldTypes, List.length_map]
      omega
    have hsub : (Γ.withExists (Γ.exists \ γs.toFinset)).exists ⊆ Γ.exists := by
      intro x hx
      simp only [BC.ExtLftCtx.withExists, Finset.mem_sdiff] at hx
      exact hx.1
    refine ⟨_, hsplit.xsOk.mono hsub, Or.inl ⟨τf, .adt rfl hd hn (by simpa using hγ) hτf.symm,
      hlenf, fun i hi hi' => ?_⟩⟩
    have hi'' : i < Γs.length := by omega
    have hs := BC.ExtSubtype.equiv_all.1 (hsteps i hi hi') _ (extCtx_equiv_plain _)
    rw [hsplit.ctx_eq i hi''] at hs
    simp only [hi'', dif_pos]
    exact Or.inr (Or.inl hs)
  case adt =>
    intro Γ Α m v₀ v₁ T' T_d αs αs' τs τs' he₀ he₁ hd hlenα hlenτ hα hnfα hnfτ hτ _ hm _ _ hw ρs
      hR
    subst he₀ he₁ hm
    obtain ⟨rfl, T_d', γs, hd', hn, hγ, rfl⟩ := hR.adt_inv
    obtain rfl := hd.unique hd'
    obtain ⟨⟨T_d'', hd'', _, hlen⟩, hargs, _⟩ := BC.Value.WellFormed.adt_iff.mp hw
    obtain rfl := hd.unique hd''
    have hw' := (BC.ExtSubtype.adt (Γ := Γ) (Α := Α) (m := .regular) rfl rfl hd hlenα hlenτ hα
      hnfα hnfτ hτ).wf_fwd hD hw
    obtain ⟨-, hargs', -⟩ := BC.Value.WellFormed.adt_iff.mp hw'
    have hfs := BC.TypeDecl.fieldTypes_extSubtype_regular hD hd (n := n) (Α := Α) γs hlenα hα
      hlen hlenτ (fun j hj => (hτ j hj).unseal) hargs hargs'
    refine ⟨fun _ => ∅, XsOk.empty _, Or.inl ⟨_, .adt rfl hd hn hγ rfl,
      by simp [BC.TypeDecl.fieldTypes], fun i hi _ => ?_⟩⟩
    exact Or.inr (Or.inr (hfs i hi))
  case adtStruct =>
    intro Γ Α m v₀ v₁ T' T_d αs τs τs' υs τf γs' Γs he₀ he₁ hd _ hone _ _ hγ' _ _ _ _ hτf hlenυ
      hsplit hlenΓ hsteps _ hm _ _ _ ρs hR
    subst he₀ he₁ hm
    obtain ⟨rfl, T_d', γs, hd', hn, hγ, rfl⟩ := hR.adt_inv
    obtain rfl := hd.unique hd'
    have hn0 : n = 0 := by omega
    subst hn0
    by_cases hγγ : γs = γs'.map some
    case pos =>
      subst hγγ hτf
      have hsub : (Γ.withExists (Γ.exists \ γs'.toFinset)).exists ⊆ Γ.exists := by
        intro x hx
        simp only [BC.ExtLftCtx.withExists, Finset.mem_sdiff] at hx
        exact hx.1
      refine ⟨_, hsplit.xsOk.mono hsub, Or.inl ⟨υs, .cons rfl, ?_, fun i hi hi' => ?_⟩⟩
      · simp only [BC.TypeDecl.fieldTypes, List.length_map]
        omega
      · have hi'' : i < Γs.length := by omega
        have hs := BC.ExtSubtype.equiv_all.1 (hsteps i hi' hi) _ (extCtx_equiv_plain _)
        rw [hsplit.ctx_eq i hi''] at hs
        simp only [hi'', dif_pos]
        exact Or.inr (Or.inl hs)
    case neg =>
      -- an unfold binding nothing (`γ⃗' = []`) is at existential arity `0`, where `γ⃗ = []`
      -- too: only an unfold binding a lifetime of the step's context (`Γ.exists ≠ ∅`, a chain
      -- with a non-empty budget) is left, so a binding-free chain (D-PROV P1) never gets here
      by_cases hγe : γs' = []
      case pos =>
        subst hγe
        have hlen0 : γs.length = 0 := by
          simp only [List.length_nil] at hγ'
          omega
        exact absurd (by rw [List.eq_nil_of_length_eq_zero hlen0]; rfl) hγγ
      case neg =>
        -- TODO(exadt-w4): fold-then-unfold at a binding unfold (`γ⃗' ≠ []`, reached only by a
        -- chain whose budget is not empty: P2 binders of an enclosing activated-reserved-loan
        -- Tail, or a P3 reserved-borrow chain; since D-PROV P2(a) the cyclic-mutable-borrow
        -- typing chain no longer reaches a `chain_forget`). The fields follow
        -- the field types `τf(γ⃗)` of the
        -- preceding fold (ExtSubtype-Cons-Adt binding `γ⃗`), the chain continues from the field
        -- types `τf(γ⃗')` of this unfold (ExtSubtype-Adt-Struct binding `γ⃗' ≠ γ⃗`), and nothing
        -- relates `τf(γ⃗)` to `τf(γ⃗')` (the binders are hidden lifetimes with their own
        -- constraints). This decomposition is FALSE there. Counterexample (exadt/w4, Session 38;
        -- the Session 37 one put `'e` as an ADT lifetime argument, which SharedVariance-Adt
        -- forbids): `struct S<∃'e, U> { f: &'e mut U }`, `struct C<'b, ∃'e2> { h: &'b mut &'e2
        -- int }` (both `exists_shared_covariant`); `b, c` live non-hidden, `η, γ', x` live hidden,
        -- `c ≤ γ'`, `x ≤ γ'`; the type `cons S 0 [T] [&η mut (T | T)]` with
        -- `T = cons C 0 [] [&b mut (&c int | &x int)]` has a `chain_forget` at `{η, γ', x}`
        -- (fold binding `η`, unfold binding `γ'`, then the content `T` of `&γ' mut (T | T)` by
        -- ExtForgettable-Cons-Exists binding `x` at `μ^? = γ'`: `c ≤ γ' ≤ x`), while the field
        -- `&η mut (T | T)` has none (`T` is reached at `μ^? ≤ η`, and `c ≤ x` is not derivable).
        -- The folded type argument `T` is not the stored one (Cons-Adt relates them by `Compat`
        -- only): it is pinned by the field type. Reachability (Session 38): `'e` changes the
        -- forgettability of `τf` only as a mutable-borrow lifetime on the unsealed forget path,
        -- where the fold needs the field typed at `&b mut …` with `η ≤ b ≤ b₀`, `b₀` the lifetime
        -- of the backing value: excluded for a mutable borrow (`TransportSide`,
        -- `LftCtx.not_le_of_hidden`), a dead or cyclic mutable borrow (dead lifetime, live
        -- binder); NOT excluded for reserved borrows (`β`, stored promise / future types), on
        -- which no invariant forbids live hidden lifetimes. Missing: a lemma relating the fold
        -- binders to the backing lifetimes and a re-instantiation lemma for `τf` along a chain,
        -- plus an owner decision for the reserved-borrow positions.
        sorry
  case bot =>
    intro Γ Α m v₀ v₁ τ τ_b he₀ _ hxf _ _ _ _ _ _ hw ρs hR
    subst he₀
    obtain ⟨_, Xs, hXs, -, -, -, -, hx⟩ := hR.xf hD rfl hw hxf
    simp only [BC.LftCtx.extend_nil_leEach_none] at hx
    exact ⟨Xs, hXs, Or.inr fun i hi => Or.inl ⟨Xs i, subset_rfl, false, hx i hi, Or.inl rfl⟩⟩
  case mutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ hxf ih _ hm _ hnfΑ hw ρs hR
    subst he₀ he₁ hm
    by_cases hd : BC.LftDead Γ.ctx α
    case pos =>
      have hk : Γ.seal.kill α = Γ.seal := by
        simp [BC.ExtLftCtx.kill, BC.ExtLftCtx.seal, BC.LftCtx.kill_eq_of_dead hd]
      have ih' := ih rfl (by rw [hk]; exact live_seal) (by rw [hk]; exact nfA_seal hnfΑ) hw ρs hR
      rw [hk] at ih'
      exact ih'.mapId (by simp) (fun ρs' hR' => .mutLoan rfl hR') (fun _ _ _ _ hs => hs)
        (fun _ _ _ hst => hst.mapB (fun hB => .mutLoanInner rfl hB))
    case neg =>
      obtain ⟨_, Xs, hXs, -, -, -, -, hx⟩ := hR.xf hD rfl hw hxf
      simp only [BC.LftCtx.extend_nil_leEach_none] at hx
      exact ⟨Xs, hXs, Or.inr fun i hi =>
        Or.inl ⟨Xs i, subset_rfl, true, hx i hi, Or.inr (.mutLoanLive rfl hd)⟩⟩
  case mutLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ ih hm _ hnfΑ hw ρs hR
    subst he₀ he₁ hm
    exact (ih rfl live_seal (nfA_seal hnfΑ) (BC.Value.WellFormed.mutLoan_iff.mp hw).1 ρs
      hR.mutLoan_inv).mapId (by simp)
      (fun ρs' hR' => .mutLoan rfl hR') (fun _ _ _ _ hs => hs)
      (fun _ _ _ hst => hst.mapB (fun hB => .mutLoanInner rfl hB))
  case mutLoanSame =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hm _ hnfΑ hw ρs hR
    subst he₀ he₁ hm
    exact (ih rfl live_seal (nfA_seal hnfΑ) hw ρs hR).mapId (by simp)
      (fun ρs' hR' => .mutLoan rfl hR') (fun _ _ _ _ hs => hs)
      (fun _ _ _ hst => hst.mapB (fun hB => .mutLoanInner rfl hB))
  case resLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ _ _ _ _ _ _ _ _ ihf hm
      _ hnfΑ hw ρs hR
    subst he₀ he₁ hm
    exact (ihf rfl live_seal (nfA_seal hnfΑ) (BC.Value.WellFormed.resLoan_iff.mp hw).2.2.2.2.1
      ρs hR.resLoan_inv).mapId (by simp)
      (fun ρs' hR' => .resLoan rfl hR') (fun _ _ _ _ hs => hs)
      (fun _ _ _ hst => hst.mapB (fun hB => .resLoanInner rfl hB))
  case resLoanActivate =>
    intro Γ Α m v₀ v₁ α β β' τ_p τ_c τ_f τ'_f he₀ he₁ _ _ _ _ _ _ _ _ ihf hm _ hnfΑ hw ρs hR
    subst he₀ he₁ hm
    exact (ihf rfl live_seal (nfA_seal hnfΑ) (BC.Value.WellFormed.resLoan_iff.mp hw).2.2.2.2.1
      ρs hR.resLoan_inv).mapId (by simp)
      (fun ρs' hR' => .mutLoan rfl hR') (fun _ _ _ _ hs => hs)
      (fun _ _ _ hst => hst.mapB (fun hB => .mutLoanInner rfl hB))
  case resLoanDeadRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁ _ _ _ _ _ _ _ _ _ _ _ ρs hR
    subst he₀ he₁
    exact ⟨fun _ => ∅, XsOk.empty _,
      Or.inl ⟨ρs, .resLoan rfl hR.mutLoan_inv, rfl, fun _ _ _ => Or.inl rfl⟩⟩
  case mutLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hm hlive hnfΑ hw ρs hR
    subst he₀ he₁ hm
    exact ih rfl hlive hnfΑ (BC.Value.WellFormed.mutLoan_iff.mp hw).1 ρs hR.mutLoan_inv
  case shrLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hle hnf _ ih hm hlive hnfΑ hw ρs hR
    subst he₀ he₁ hm
    obtain ⟨ρs_in, rfl, hR'⟩ := hR.shrLoan_inv
    have hlR : ∀ γ ∈ (Γ.restrict α).exists, ¬ BC.LftDead (Γ.restrict α).ctx (some γ) :=
      fun γ hγ => hlive γ (restrict_exists_subset Γ α hγ)
    have hnfR : ∀ γ ∈ insert β Α, (Γ.restrict α).NotForbidden γ :=
      nfA_restrict α (nfA_insert hnfΑ hnf.2)
    exact (ih rfl hlR hnfR (BC.Value.WellFormed.shrLoan_iff.mp hw).1 ρs_in hR').map _ _
      (restrict_exists_subset Γ α)
      (fun ρs' hR'' => .shrLoan rfl rfl hR'')
      (fun _ hX _ _ hs => BoxSeg.wrap_shrLoan hX hle hnf hs)
      (fun _ hX _ hst => IteStop.wrap_shrLoan hX hle hnf hnfΑ hst)
  case shrLoanSubsumed =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hfn hβ hle hnf _ ih hm hlive hnfΑ hw ρs hR
    subst he₀ he₁ hm
    obtain ⟨ρs_in, rfl, hR'⟩ := hR.shrLoan_inv
    have hlR : ∀ γ ∈ (Γ.restrict α).exists, ¬ BC.LftDead (Γ.restrict α).ctx (some γ) :=
      fun γ hγ => hlive γ (restrict_exists_subset Γ α hγ)
    exact (ih rfl hlR (nfA_restrict α hnfΑ) (BC.Value.WellFormed.shrLoan_iff.mp hw).1 ρs_in
      hR').map _ id (restrict_exists_subset Γ α)
      (fun ρs' hR'' => by rw [List.map_id]; exact hR'')
      (fun _ hX _ _ hs => BoxSeg.wrap_subsumed hX hβ hle hnf hs)
      (fun _ hX _ hst => IteStop.wrap_subsumed hX hβ hle hnf hst)
  case shrLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hfn hdead _ ih hm hlive hnfΑ hw ρs hR
    subst he₀ he₁ hm
    obtain ⟨ρs_in, rfl, hR'⟩ := hR.shrLoan_inv
    have hlR : ∀ γ ∈ (Γ.restrict α).exists, ¬ BC.LftDead (Γ.restrict α).ctx (some γ) :=
      fun γ hγ => hlive γ (restrict_exists_subset Γ α hγ)
    exact (ih rfl hlR (nfA_restrict α hnfΑ) (BC.Value.WellFormed.shrLoan_iff.mp hw).1 ρs_in
      hR').map _ id (restrict_exists_subset Γ α)
      (fun ρs' hR'' => by rw [List.map_id]; exact hR'')
      (fun _ hX _ _ hs => BoxSeg.wrap_deadLeft hX hdead hs)
      (fun _ hX _ hst => IteStop.wrap_deadLeft hX hdead hlive hst)
  case shrLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hnf _ ih hm hlive hnfΑ hw ρs hR
    subst he₀ he₁ hm
    have hlR : ∀ γ ∈ (Γ.restrict α).exists, ¬ BC.LftDead (Γ.restrict α).ctx (some γ) :=
      fun γ hγ => hlive γ (restrict_exists_subset Γ α hγ)
    have hnfR : ∀ γ ∈ insert α Α, (Γ.restrict α).NotForbidden γ :=
      nfA_restrict α (nfA_insert hnfΑ hnf)
    have h' := (ih rfl hlR hnfR hw ρs hR).map id _ (restrict_exists_subset Γ α)
      (fun ρs' hR'' => .shrLoan rfl rfl hR'')
      (fun _ hX _ _ hs => BoxSeg.wrap_right hX hnf hs)
      (fun _ hX _ hst => IteStop.wrap_right hX hnfΑ hst)
    rwa [List.map_id] at h'

/-! ### Along a chain -/

section ChainLevel

variable {Δ : TyVarCtx}

private theorem cons_count_finset_val (X : Finset Lifetime) (γ : Lifetime) :
    X.val.count γ = if γ ∈ X then 1 else 0 := by
  by_cases hγ : γ ∈ X
  case pos =>
    rw [if_pos hγ]
    exact Multiset.count_eq_one_of_mem X.nodup hγ
  case neg =>
    rw [if_neg hγ]
    exact Multiset.count_eq_zero.mpr hγ

/-- The outcome of a chain from a wrapped constructor application or folded ADT: every field
    follows the chain, or every field stops (forgotten at `μ^? = ∅`, at `inside = false` or
    while the chain's end holds a blocking loan), the fields' budgets (and stop parts) summing to
    at most the chain's budget. Proof-only. -/
def ConsChainResult (D : BC.DeclCtx) (Δ : TyVarCtx) (T : String) (c : Nat) (Γ₀ : BC.LftCtx)
    (Α : BC.LftSet) (Y : LftMultiset) (b : BC.Value) (ρs : List BC.Value) : Prop :=
  ∃ Ys : Nat → Multiset Lifetime,
    (∃ ρs', ConsSpine D T c b ρs' ∧ ρs'.length = ρs.length ∧
        (∀ γ, ∑ i ∈ Finset.range ρs.length, (Ys i).count γ ≤ Y.count γ) ∧
        ∀ i (hi : i < ρs.length) (hi' : i < ρs'.length),
          Chain D Δ (.ext Γ₀) (Ys i) Α .regular ρs[i] ρs'[i]) ∨
      ∃ Xs : Nat → Finset Lifetime,
        (∀ γ, ∑ i ∈ Finset.range ρs.length, ((Ys i).count γ + if γ ∈ Xs i then 1 else 0) ≤
          Y.count γ) ∧
        ∀ i (hi : i < ρs.length), ∃ ρ', Chain D Δ (.ext Γ₀) (Ys i) Α .regular ρs[i] ρ' ∧
          ∃ X ⊆ Xs i, ∃ j : Bool, BC.ExtForgettable D Δ.toBC ⟨Γ₀, X, ∅⟩ none Α j ρ' ∧
            (j = false ∨ FalseBlock Γ₀ Α b)

/-- Every type of a chain from a well-formed type is well formed. -/
private theorem cons_steps_wf (hD : D.WellFormed) {Γ₀ : BC.LftCtx} {Α : BC.LftSet} {n : Nat}
    {τs : Fin (n + 1) → BC.Value} {Xs : Fin n → Finset Lifetime}
    (h0 : (τs 0).WellFormed D Δ.toBC)
    (hsteps : ∀ i, BC.ExtSubtype D Δ.toBC
      ((BC.ExtLftCtx.ext Γ₀).withExists ((BC.ExtLftCtx.ext Γ₀).exists ∪ Xs i)) Α .regular
      (τs i.castSucc) (τs i.succ)) :
    ∀ i, (τs i).WellFormed D Δ.toBC := by
  intro ⟨k, hk⟩
  induction k with
  | zero => exact h0
  | succ k ih => exact (hsteps ⟨k, by omega⟩).wf_fwd hD (ih (by omega))

private theorem ConsSpine.chain_aux (hD : D.WellFormed) {T : String} {c : Nat} {Γ₀ : BC.LftCtx}
    {Α : BC.LftSet} {a : BC.Value} {ρs : List BC.Value} (hR : ConsSpine D T c a ρs) :
    ∀ (n : Nat) (τs : Fin (n + 1) → BC.Value) (Xs : Fin n → Finset Lifetime) (Y : LftMultiset),
      τs 0 = a → (∀ i, (τs i).WellFormed D Δ.toBC) →
      (∀ γ, (Finset.univ.filter (fun i => γ ∈ Xs i)).card ≤ Y.count γ) →
      (∀ i, ∀ γ ∈ Xs i, ¬ BC.LftDead Γ₀ (some γ)) →
      (∀ i, ∀ γ ∈ Α, ∀ a, γ = some a → a ∉ Xs i) →
      (∀ i, BC.ExtSubtype D Δ.toBC
        ((BC.ExtLftCtx.ext Γ₀).withExists ((BC.ExtLftCtx.ext Γ₀).exists ∪ Xs i)) Α .regular
        (τs i.castSucc) (τs i.succ)) →
      ConsChainResult D Δ T c Γ₀ Α Y (τs (Fin.last n)) ρs := by
  intro n
  induction n with
  | zero =>
    intro τs Xs Y h0 _ _ _ _ _
    have e : τs (Fin.last 0) = τs 0 := rfl
    rw [e, h0]
    exact ⟨fun _ => 0, Or.inl ⟨ρs, hR, rfl, fun γ => by simp, fun i _ _ => Chain.refl _⟩⟩
  | succ n ih =>
    intro τs Xs Y h0 hws hY hlive hnfΑ hsteps
    let Ypre : LftMultiset :=
      ⟨fun γ => (Finset.univ.filter (fun i : Fin n => γ ∈ Xs i.castSucc)).card⟩
    have hYpre : ∀ γ, Ypre.count γ + (if γ ∈ Xs (Fin.last n) then 1 else 0) ≤ Y.count γ := by
      intro γ
      have h := hY γ
      rw [LftMultiset.card_filter_castSucc] at h
      exact h
    have hpre := ih (fun i => τs i.castSucc) (fun i => Xs i.castSucc) Ypre h0
      (fun i => hws i.castSucc) (fun _ => le_rfl)
      (fun i => hlive i.castSucc) (fun i => hnfΑ i.castSucc) (fun i => hsteps i.castSucc)
    have hlast := hsteps (Fin.last n)
    rw [extCtx_withExists] at hlast
    have elast : τs (Fin.last (n + 1)) = τs (Fin.last n).succ := by rw [Fin.succ_last]
    rw [elast]
    have hnfL : ∀ γ ∈ Α, (⟨Γ₀, Xs (Fin.last n), ∅⟩ : BC.ExtLftCtx).NotForbidden γ := by
      intro γ hγ a ha hmem
      simp only [BC.ExtLftCtx.forbidden, Finset.union_empty] at hmem
      exact hnfΑ (Fin.last n) γ hγ a ha hmem
    obtain ⟨Ys, hpre⟩ := hpre
    rcases hpre with ⟨ρs₁, hR₁, hlen₁, hb, hc⟩ | ⟨Xs', hb, hst⟩
    case inr =>
      refine ⟨Ys, Or.inr ⟨Xs', fun γ => (hb γ).trans ?_, fun i hi => ?_⟩⟩
      · have h₂ := hYpre γ
        change Ypre.count γ ≤ Y.count γ
        omega
      · obtain ⟨ρ', hc', X, hX, j, hx, hB⟩ := hst i hi
        exact ⟨ρ', hc', X, hX, j, hx,
          hB.imp_right fun hB => hlast.falseBlock (by simp [BC.ExtSubtypeMode.IsShared]) hB⟩
    case inl =>
      obtain ⟨Zs, hZs, hstep⟩ :=
        ConsSpine.step hD hlast rfl rfl (hlive (Fin.last n)) hnfL (hws _) hR₁
      have hsum : ∀ γ, ∑ i ∈ Finset.range ρs.length,
          ((Ys i).count γ + if γ ∈ Zs i then 1 else 0) ≤ Y.count γ := by
        intro γ
        rw [Finset.sum_add_distrib]
        have h₁ := hb γ
        have h₂ : ∑ i ∈ Finset.range ρs.length, (if γ ∈ Zs i then 1 else 0) ≤
            if γ ∈ Xs (Fin.last n) then 1 else 0 := hZs.sum_le γ ρs.length
        have h₃ := hYpre γ
        change _ ≤ Ypre.count γ at h₁
        omega
      rcases hstep with ⟨ρs₂, hR₂, hlen₂, hs⟩ | hst
      case inl =>
        refine ⟨fun i => Ys i + (Zs i).val, Or.inl ⟨ρs₂, hR₂, hlen₂.trans hlen₁, fun γ => ?_,
          fun i hi hi' => ?_⟩⟩
        · simp only [Multiset.count_add, cons_count_finset_val]
          exact hsum γ
        · have hi₁ : i < ρs₁.length := by omega
          have hle : ∀ γ, (LftMultiset.ofMultiset (Ys i)).count γ ≤
              (LftMultiset.ofMultiset (Ys i + (Zs i).val)).count γ := by
            intro γ
            change (Ys i).count γ ≤ (Ys i + (Zs i).val).count γ
            rw [Multiset.count_add]
            exact Nat.le_add_right _ _
          rcases hs i hi₁ hi' with he | hs | hs
          case inl =>
            rw [← he]
            exact (hc i hi hi₁).mono_budget hle
          case inr.inl =>
            refine (hc i hi hi₁).snoc_bind (X := Zs i) ?_ (fun γ => ?_)
            · rw [extCtx_withExists]
              exact hs
            · change (Ys i).count γ + _ ≤ (Ys i + (Zs i).val).count γ
              rw [Multiset.count_add, cons_count_finset_val]
          case inr.inr =>
            exact ((hc i hi hi₁).snoc hs).mono_budget hle
      case inr =>
        refine ⟨Ys, Or.inr ⟨Zs, hsum, fun i hi => ?_⟩⟩
        have hi₁ : i < ρs₁.length := by omega
        rcases hst i hi₁ with ⟨X, hX, j, hx, hB⟩ | ⟨ρ₂, hs, j, hx, hB⟩
        case inl => exact ⟨ρs₁[i], hc i hi hi₁, X, hX, j, hx, hB⟩
        case inr =>
          exact ⟨ρ₂, (hc i hi hi₁).snoc hs, ∅, Finset.empty_subset _, j, hx, hB⟩

/-- **A chain from a wrapped constructor application or folded ADT**, whose bindable lifetimes
    are not dead and avoid the enclosing shared-loan lifetimes. -/
theorem ConsSpine.chain (hD : D.WellFormed) {T : String} {c : Nat} {Γ₀ : BC.LftCtx}
    {Α : BC.LftSet} {Y : LftMultiset}
    {a b : BC.Value} {ρs : List BC.Value} (h : Chain D Δ (.ext Γ₀) Y Α .regular a b)
    (hw : a.WellFormed D Δ.toBC)
    (hlive : ∀ γ, 0 < Y.count γ → ¬ BC.LftDead Γ₀ (some γ))
    (hΑY : ∀ γ ∈ Α, ∀ a, γ = some a → ¬ 0 < Y.count a) (hR : ConsSpine D T c a ρs) :
    ConsChainResult D Δ T c Γ₀ Α Y b ρs := by
  obtain ⟨n, τs, Xs, h0, hn, hX, hsteps⟩ := h
  rw [← hn]
  exact ConsSpine.chain_aux hD hR n τs Xs Y h0
    (cons_steps_wf hD (by rw [h0]; exact hw) hsteps) hX
    (fun i γ hγ => hlive γ (LftMultiset.Covers.bounds hX i γ hγ))
    (fun i γ hγ a ha hmem => hΑY γ hγ a ha (LftMultiset.Covers.bounds hX i a hmem)) hsteps

private theorem cons_le_sum : ∀ {l : List (Multiset Lifetime)} {x : Multiset Lifetime},
    x ∈ l → x ≤ l.sum
  | [], _, h => absurd h List.not_mem_nil
  | a :: l, x, h => by
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    case inl => exact Multiset.le_add_right _ _
    case inr => exact le_trans (cons_le_sum h) (Multiset.le_add_left _ _)

/-- The components' budgets, listed. -/
private theorem cons_budget {n : Nat} {Ys : Nat → Multiset Lifetime} {Xs : Nat → Finset Lifetime}
    {Y Y₁ : Multiset Lifetime} {X : Finset Lifetime}
    (hb : ∀ γ, ∑ i ∈ Finset.range n, ((Ys i).count γ + if γ ∈ Xs i then 1 else 0) ≤
      Y₁.count γ + if γ ∈ X then 1 else 0) (hle : Y₁ + X.val ≤ Y) :
    lftBudgetSum (List.ofFn (fun i : Fin n => Ys i + (Xs i).val)) ≤ Y := by
  unfold lftBudgetSum
  rw [List.sum_ofFn, Multiset.le_iff_count]
  intro γ
  rw [Multiset.count_sum',
    Fin.sum_univ_eq_sum_range (fun i => Multiset.count γ (Ys i + (Xs i).val)) n]
  simp only [Multiset.count_add, cons_count_finset_val]
  have h₁ := hb γ
  have h₂ := Multiset.le_iff_count.mp hle γ
  rw [Multiset.count_add, cons_count_finset_val] at h₂
  omega

/-- A `chain_forget` whose chain is in `ext(Γ₀)` and whose final forgettability is in a
    context over `Γ₁` (the lifetime context extended by the constraints a constructor
    application assumes when it binds its existential lifetimes, ExtForgettable-Cons-Exists).
    Proof-only. -/
def chainForgetExt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ Γ₁ : BC.LftCtx) (μ : Option Lifetime)
    (Α : BC.LftSet) (Y : Multiset Lifetime) (inside : Bool) (τ : BC.Value) : Prop :=
  ∃ (Y₁ : Multiset Lifetime) (X : Finset Lifetime) (τ' : BC.Value), Y₁ + X.val ≤ Y ∧
    Chain D Δ (.ext Γ₀) Y₁ Α .regular τ τ' ∧
    BC.ExtForgettable D Δ.toBC ⟨Γ₁, X, ∅⟩ μ Α inside τ'

/-- A `chain_forget` in `ext(Γ₀)` is a `chainForgetExt` with the same context. -/
theorem chainForget.toExt' {Γ₀ : BC.LftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
    {Y : Multiset Lifetime} {inside : Bool} {τ : BC.Value}
    (h : chainForget D Δ (.ext Γ₀) μ Α Y inside τ) : chainForgetExt D Δ Γ₀ Γ₀ μ Α Y inside τ := by
  obtain ⟨Y₁, X, τ', hle, _, hc, hxf⟩ := h
  rw [extCtx_withExists] at hxf
  exact ⟨Y₁, X, τ', hle, hc, hxf⟩

/-- The binders of a constructor application and the components' budgets, listed. -/
private theorem cons_budget_binders {n : Nat} {Ys : Nat → Multiset Lifetime}
    {Xs : Nat → Finset Lifetime} {Y Y₁ : Multiset Lifetime} {X : Finset Lifetime}
    {γs : List Lifetime} (hnd : γs.Nodup)
    (hb : ∀ γ, (∑ i ∈ Finset.range n, ((Ys i).count γ + if γ ∈ Xs i then 1 else 0)) +
      (if γ ∈ γs then 1 else 0) ≤ Y₁.count γ + if γ ∈ X then 1 else 0)
    (hle : Y₁ + X.val ≤ Y) :
    (γs : Multiset Lifetime) + lftBudgetSum (List.ofFn (fun i : Fin n => Ys i + (Xs i).val)) ≤
      Y := by
  unfold lftBudgetSum
  rw [List.sum_ofFn, Multiset.le_iff_count]
  intro γ
  rw [Multiset.count_add, Multiset.count_sum',
    Fin.sum_univ_eq_sum_range (fun i => Multiset.count γ (Ys i + (Xs i).val)) n,
    Multiset.coe_count, List.Nodup.count hnd]
  simp only [Multiset.count_add, cons_count_finset_val]
  have h₁ := hb γ
  have h₂ := Multiset.le_iff_count.mp hle γ
  rw [Multiset.count_add, cons_count_finset_val] at h₂
  omega

/-- **The `chain_forget` decomposition at a wrapped constructor application or folded ADT
    (budget split)**: a `chain_forget` of `a` in `ext(Γ₀)`, where `a` relates to the fields
    `ρ⃗` by `ConsSpine`, gives one of each field, as `chainForget.cons_inv`. -/
theorem chainForget.spine_inv (hD : D.WellFormed) {T : String} {c : Nat} {a : BC.Value}
    {ρs : List BC.Value} (hR : ConsSpine D T c a ρs)
    {Γ₀ : BC.LftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
    {Y : Multiset Lifetime} {inside : Bool}
    (h : chainForget D Δ (.ext Γ₀) μ Α Y inside a)
    (hw : a.WellFormed D Δ.toBC)
    (hlive : ∀ γ ∈ Y, ¬ BC.LftDead Γ₀ (some γ))
    (hΑY : ∀ γ ∈ Α, ∀ a, γ = some a → a ∉ Y) :
    ∃ (γs : List Lifetime) (Ys : List (Multiset Lifetime)), Ys.length = ρs.length ∧
      (γs : Multiset Lifetime) + lftBudgetSum Ys ≤ Y ∧ γs.Nodup ∧
      (γs ≠ [] → ¬ BC.LftDead Γ₀ μ ∧
        ∃ T_d, D.HasTypeDecl T T_d ∧ γs.length = (T_d.ctorExists c).length) ∧
      ((∀ i (hi : i < ρs.length) (hi' : i < Ys.length),
          chainForgetExt D Δ Γ₀ (Γ₀.extend [] (BC.LftOptConstraint.leEach μ γs)) μ Α Ys[i]
            inside ρs[i]) ∨
        γs = [] ∧ ∀ i (hi : i < ρs.length) (hi' : i < Ys.length),
          chainForget D Δ (.ext Γ₀) none Α Ys[i] inside ρs[i]) := by
  obtain ⟨Y₁, X, τ', hle, _, hc, hxf⟩ := h
  have hY₁ : Y₁ ≤ Y := le_trans (Multiset.le_add_right _ _) hle
  have hlive₁ : ∀ γ, 0 < (LftMultiset.ofMultiset Y₁).count γ → ¬ BC.LftDead Γ₀ (some γ) :=
    fun γ hγ => hlive γ (Multiset.mem_of_le hY₁ (Multiset.count_pos.mp hγ))
  have hΑY₁ : ∀ γ ∈ Α, ∀ a, γ = some a → ¬ 0 < (LftMultiset.ofMultiset Y₁).count a :=
    fun γ hγ a ha hpos => hΑY γ hγ a ha (Multiset.mem_of_le hY₁ (Multiset.count_pos.mp hpos))
  rw [extCtx_withExists] at hxf
  obtain ⟨Ys, hres⟩ := ConsSpine.chain hD hc hw hlive₁ hΑY₁ hR
  rcases hres with ⟨ρs', hR', hlen, hb, hcs⟩ | ⟨Xs, hb, hst⟩
  case inl =>
    obtain ⟨γs, Zs, hZs, hγX, hnd, hγZ, hγT, hx⟩ := hR'.xf hD rfl (hc.wf_fwd hD hw) hxf
    refine ⟨γs, List.ofFn (fun i : Fin ρs.length => Ys i + (Zs i).val), by simp,
      cons_budget_binders hnd (fun γ => ?_) hle, hnd, hγT, Or.inl fun i hi hi' => ?_⟩
    · rw [Finset.sum_add_distrib]
      have h₁ := hb γ
      have h₂ : ∑ i ∈ Finset.range ρs.length, (if γ ∈ Zs i then 1 else 0) ≤
          if γ ∈ X then 1 else 0 := hZs.sum_le γ ρs.length
      change _ ≤ Y₁.count γ at h₁
      by_cases hγ : γ ∈ γs
      case pos =>
        have h₀ : ∑ i ∈ Finset.range ρs.length, (if γ ∈ Zs i then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => if_neg (hγZ i γ hγ)
        rw [if_pos hγ, if_pos (hγX γ hγ)]
        omega
      case neg =>
        rw [if_neg hγ]
        omega
    · have hi'' : i < ρs'.length := by omega
      simp only [List.getElem_ofFn]
      exact ⟨Ys i, Zs i, ρs'[i], le_rfl, hcs i hi hi'', hx i hi''⟩
  case inr =>
    refine ⟨[], List.ofFn (fun i : Fin ρs.length => Ys i + (Xs i).val), by simp, ?_,
      List.nodup_nil, by simp, Or.inr ⟨rfl, fun i hi hi' => ?_⟩⟩
    · rw [Multiset.coe_nil, zero_add]
      exact cons_budget (fun γ => (hb γ).trans (Nat.le_add_right _ _)) hle
    obtain ⟨ρ', hc', X', hX', j, hx, hB⟩ := hst i hi
    have hx' : BC.ExtForgettable D Δ.toBC ⟨Γ₀, X', ∅⟩ none Α inside ρ' := by
      cases inside with
      | true => exact xf_true_of hx
      | false =>
        rcases hB with rfl | hB
        case inl => exact hx
        case inr => exact absurd hB (hxf.not_falseBlock rfl)
    simp only [List.getElem_ofFn]
    refine ⟨Ys i, X', ρ', Multiset.add_le_add_left (Finset.val_le_iff.mpr hX'),
      by simp [BC.ExtLftCtx.ext], hc', ?_⟩
    rw [extCtx_withExists]
    exact hx'

/-- **The `chain_forget` decomposition at a constructor application (budget split)**: a
    `chain_forget` of `cons T c τ⃗₀ σ⃗` in `ext(Γ₀)` gives one of each field, at the same
    `inside`, with budgets `Y⃗` summing, with the existential lifetimes `γ⃗` the constructor
    application binds (pairwise distinct, of its existential arity), to at most `Y`: either at
    the same `μ^?`, each chain in `ext(Γ₀)` and its forgettability over `Γ₀ ∪ {μ^? ≤ γ⃗}`
    (ExtForgettable-Cons-Exists), or, when the chain stops, at `μ^? = ∅` in `ext(Γ₀)` with
    `γ⃗ = []`. Each component's budget is exactly what its own chain and forgettability bind.
    The budget binds no dead lifetime and no enclosing shared-loan lifetime. -/
theorem chainForget.cons_inv (hD : D.WellFormed) {T : String} {c : Nat} {τs₀ : List BC.Value}
    {Γ₀ : BC.LftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
    {Y : Multiset Lifetime} {inside : Bool} {τs : List BC.Value}
    (h : chainForget D Δ (.ext Γ₀) μ Α Y inside (.cons T c τs₀ τs))
    (hw : (BC.Value.cons T c τs₀ τs).WellFormed D Δ.toBC)
    (hlive : ∀ γ ∈ Y, ¬ BC.LftDead Γ₀ (some γ))
    (hΑY : ∀ γ ∈ Α, ∀ a, γ = some a → a ∉ Y) :
    ∃ (γs : List Lifetime) (Ys : List (Multiset Lifetime)), Ys.length = τs.length ∧
      (γs : Multiset Lifetime) + lftBudgetSum Ys ≤ Y ∧ γs.Nodup ∧
      (γs ≠ [] → ¬ BC.LftDead Γ₀ μ ∧
        ∃ T_d, D.HasTypeDecl T T_d ∧ γs.length = (T_d.ctorExists c).length) ∧
      ((∀ i (hi : i < τs.length) (hi' : i < Ys.length),
          chainForgetExt D Δ Γ₀ (Γ₀.extend [] (BC.LftOptConstraint.leEach μ γs)) μ Α Ys[i]
            inside τs[i]) ∨
        γs = [] ∧ ∀ i (hi : i < τs.length) (hi' : i < Ys.length),
          chainForget D Δ (.ext Γ₀) none Α Ys[i] inside τs[i]) := by
  exact chainForget.spine_inv hD (.cons rfl) h hw hlive hΑY

/-- `chainForget.spine_inv` without residual: the stop branch moved from `μ^? = ∅` to `μ^?` by
    `chainForget.none_mu` (no lifetime of the budget below `μ^?`), binding no existential
    lifetime of the constructor. -/
theorem chainForget.spine_inv_mu (hD : D.WellFormed) {T : String} {c : Nat} {a : BC.Value}
    {ρs : List BC.Value} (hR : ConsSpine D T c a ρs)
    {Γ₀ : BC.LftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime}
    {inside : Bool}
    (h : chainForget D Δ (.ext Γ₀) μ Α Y inside a)
    (hwa : a.WellFormed D Δ.toBC)
    (hlive : ∀ γ ∈ Y, ¬ BC.LftDead Γ₀ (some γ))
    (hΑY : ∀ γ ∈ Α, ∀ a, γ = some a → a ∉ Y)
    (hw : ∀ τ ∈ ρs, τ.WellFormed D Δ.toBC) (hnb : ∀ x ∈ Y, ¬ BC.LftLe Γ₀ (some x) μ) :
    ∃ (γs : List Lifetime) (Ys : List (Multiset Lifetime)), Ys.length = ρs.length ∧
      (γs : Multiset Lifetime) + lftBudgetSum Ys ≤ Y ∧ γs.Nodup ∧
      (γs ≠ [] → ¬ BC.LftDead Γ₀ μ ∧
        ∃ T_d, D.HasTypeDecl T T_d ∧ γs.length = (T_d.ctorExists c).length) ∧
      ∀ i (hi : i < ρs.length) (hi' : i < Ys.length),
        chainForgetExt D Δ Γ₀ (Γ₀.extend [] (BC.LftOptConstraint.leEach μ γs)) μ Α Ys[i]
          inside ρs[i] := by
  obtain ⟨γs, Ys, hlen, hsum, hnd, hγT, hres⟩ := h.spine_inv hD hR hwa hlive hΑY
  refine ⟨γs, Ys, hlen, hsum, hnd, hγT, ?_⟩
  rcases hres with hres | ⟨rfl, hres⟩
  case inl => exact hres
  case inr =>
    intro i hi hi'
    have hYi : Ys[i] ≤ Y := by
      refine le_trans ?_ hsum
      refine le_trans ?_ (Multiset.le_add_left _ _)
      unfold lftBudgetSum
      exact cons_le_sum (List.getElem_mem hi')
    rw [BC.LftCtx.extend_leEach_nil]
    exact ((hres i hi hi').none_mu hD (hw _ (List.getElem_mem hi))
      (fun x hx => hnb x (Multiset.mem_of_le hYi hx))).toExt'

/-- `chainForget.cons_inv` without residual: the stop branch moved from `μ^? = ∅` to `μ^?` by
    `chainForget.none_mu` (no lifetime of the budget below `μ^?`), binding no existential
    lifetime of the constructor. -/
theorem chainForget.cons_inv_mu (hD : D.WellFormed) {T : String} {c : Nat}
    {τs₀ : List BC.Value} {Γ₀ : BC.LftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {τs : List BC.Value}
    (h : chainForget D Δ (.ext Γ₀) μ Α Y inside (.cons T c τs₀ τs))
    (hwc : (BC.Value.cons T c τs₀ τs).WellFormed D Δ.toBC)
    (hlive : ∀ γ ∈ Y, ¬ BC.LftDead Γ₀ (some γ))
    (hΑY : ∀ γ ∈ Α, ∀ a, γ = some a → a ∉ Y)
    (hw : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC) (hnb : ∀ x ∈ Y, ¬ BC.LftLe Γ₀ (some x) μ) :
    ∃ (γs : List Lifetime) (Ys : List (Multiset Lifetime)), Ys.length = τs.length ∧
      (γs : Multiset Lifetime) + lftBudgetSum Ys ≤ Y ∧ γs.Nodup ∧
      (γs ≠ [] → ¬ BC.LftDead Γ₀ μ ∧
        ∃ T_d, D.HasTypeDecl T T_d ∧ γs.length = (T_d.ctorExists c).length) ∧
      ∀ i (hi : i < τs.length) (hi' : i < Ys.length),
        chainForgetExt D Δ Γ₀ (Γ₀.extend [] (BC.LftOptConstraint.leEach μ γs)) μ Α Ys[i]
          inside τs[i] :=
  h.spine_inv_mu hD (.cons rfl) hwc hlive hΑY hw hnb

end ChainLevel

end BorrowCheck.LLBCA

end
