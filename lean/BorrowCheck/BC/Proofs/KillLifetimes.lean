/-
  BorrowCheck.BC.Proofs.KillLifetimes — nullifying the lifetimes that a context
  does not keep live.

  `Subtype-Trans` introduces an intermediate type out of thin air. Anything the
  LLBCα transport builds from that intermediate inherits its lifetimes, and no
  caller can be asked to vouch for them: a caller only ever knows about the two
  *endpoints* of the derivation.

  The way out is to replace the intermediate by one that mentions no
  questionable lifetime at all. `Ty.killOutside Γ'` rewrites every lifetime
  semantically inspected annotation that is not live in `Γ'` to `none`, which is
  always live (`LftLiveOpt Γ' none = True`) and is the bottom of the lifetime
  order (`Lft-Empty-Dead` plus `Lft-Dead-Le`). This file defines the rewriting
  and its relational form `KillRel`, and proves that shape, local closure,
  well-formedness and the lifetime judgements (`LftLe`, `LftComp`,
  `AdtLftForgettable`) survive it, given that `Γ'`'s live set is upward closed
  along `Γ`'s lifetime order (`LftCtx.UpClosed`): if the smaller lifetime of a
  constraint is kept, the larger one must be kept too, or the constraint would
  be rewritten to `α ≤ ∅`, which only holds for dead `α`.

  An earlier version also transported whole subtyping derivations along
  `KillRel`. That is false on function pointers (ending inside an opened
  binder context does not commute with nullifying at the outer context) and
  had no users, so it was removed.
-/
module

public import Mathlib.Data.Finset.Image
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

namespace BorrowCheck.BC

open scoped Classical

/-! ### Nullifying lifetimes -/

/-- `Γ'.killOpt α?` keeps `α?` when it is live in `Γ'` (or bound) and returns
    the empty lifetime otherwise: it is `LftCtx.endLft Γ'` on the free part, so
    that `KillRel` mirrors `Ty.EndLifetimes` (see
    `LLBCA/Proofs/Sim/Environment/KillRelEnding`). -/
noncomputable def LftCtx.killOptV (Γ' : LftCtx) (α : Option LftVar) : Option LftVar :=
  LftVar.mapFree (LftCtx.endLft Γ') α

@[simp] theorem LftCtx.killOptV_none (Γ' : LftCtx) : Γ'.killOptV none = none := by
  simp only [LftCtx.killOptV, LftVar.mapFree, LftCtx.endLft_none, LftVar.ofOpt_none]

@[simp] theorem LftCtx.killOptV_bound (Γ' : LftCtx) (b : BoundLft) :
    Γ'.killOptV (some (.bound b)) = some (.bound b) := rfl

@[simp] theorem LftCtx.killOptV_ofOpt (Γ' : LftCtx) (a : Option Lifetime) :
    Γ'.killOptV (LftVar.ofOpt a) = LftVar.ofOpt (Γ'.endLft a) := by
  rcases a with _ | a
  · simp only [LftVar.ofOpt_none, LftCtx.killOptV_none, LftCtx.endLft_none]
  · rfl

private theorem LftCtx.killOptV_some_of_live {Γ' : LftCtx} {α : Lifetime}
    (h : LftLive Γ' α) : Γ'.killOptV (some (.free α)) = some (.free α) := by
  simp only [LftCtx.killOptV, LftVar.mapFree,
    LftCtx.endLft_eq_self (α := some α) (LftValid_some.mpr h)]
  rfl

private theorem LftCtx.killOptV_some_of_not_live {Γ' : LftCtx} {α : Lifetime}
    (h : ¬ LftLive Γ' α) : Γ'.killOptV (some (.free α)) = none := by
  simp only [LftCtx.killOptV, LftVar.mapFree, LftCtx.endLft, ite_eq_left (LftDead.dead rfl h),
    LftVar.ofOpt_none]

/-- `killOpt` is the identity on a valid lifetime. -/
private theorem LftCtx.killOptV_eq_self {Γ' : LftCtx} {α : Option LftVar}
    (h : LftValidV Γ' α) : Γ'.killOptV α = α := by
  rcases α with _ | (a | b)
  · simp only [LftCtx.killOptV, LftVar.mapFree, LftCtx.endLft_none, LftVar.ofOpt_none]
  · exact LftCtx.killOptV_some_of_live (LftValidV_free.mp h)
  · rfl

/-- `killOpt` is the identity on a list of valid lifetimes. -/
private theorem LftCtx.map_killOpt_eq_self {Γ' : LftCtx} {αs : List (Option LftVar)}
    (h : ∀ α ∈ αs, LftValidV Γ' α) : αs.map Γ'.killOptV = αs := by
  induction αs with
  | nil => rfl
  | cons α αs ih =>
      rw [List.map_cons, LftCtx.killOptV_eq_self (h α (by simp)),
        ih (fun a ha => h a (by simp [ha]))]

/-- Nullify nonlive semantic lifetimes; constructor layout arguments and bottom
    payloads remain opaque, matching `AllValidLifetimes`. -/
noncomputable def Ty.killOutside (Γ' : LftCtx) : Ty → Ty
  | .lit l => .lit l
  | .var a => .var a
  | .tuple τs => .tuple (τs.map (Ty.killOutside Γ'))
  | .mutBorrow α τ_p τ_c =>
      .mutBorrow (Γ'.killOptV α) (τ_p.killOutside Γ') (τ_c.killOutside Γ')
  | .shrBorrow α τ => .shrBorrow (Γ'.killOptV α) (τ.killOutside Γ')
  | .mutLoan α τ => .mutLoan (Γ'.killOptV α) (τ.killOutside Γ')
  | .shrLoan α τ => .shrLoan (Γ'.killOptV α) (τ.killOutside Γ')
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan (Γ'.killOptV α) (τ_p.killOutside Γ') (τ_c.killOutside Γ')
        (Γ'.killOptV β) (τ_f.killOutside Γ')
  | .resBorrow α τ_p β τ_f =>
      .resBorrow (Γ'.killOptV α) (τ_p.killOutside Γ')
        (Γ'.killOptV β) (τ_f.killOutside Γ')
  | .box τ => .box (τ.killOutside Γ')
  | .adt T αs τs =>
      .adt T (αs.map Γ'.killOptV) (τs.map (Ty.killOutside Γ'))
  | .cons T n τs υs => .cons T n τs (υs.map (Ty.killOutside Γ'))
  /- A bottom is opaque: `Ty.ValidLifetimes` imposes nothing on the type it
     records, so recursing into it would break `killOutside_eq_self`. -/
  | .bot τ => .bot τ
  | .fnPtr n C τs τ =>
      .fnPtr n (LftVarConstraint.mapFree (LftCtx.endLft Γ') C) (τs.map (Ty.killOutside Γ'))
        (τ.killOutside Γ')
  | .symbolic s l => .symbolic s l
  | .ifThenElse s τ₀ τ₁ => .ifThenElse s (τ₀.killOutside Γ') (τ₁.killOutside Γ')
  | .variants T τs V => .variants T τs (V.map fun υs? => match _ : υs? with
      | none => none
      | some υs => some (υs.map (Ty.killOutside Γ')))

theorem Ty.killOutside_variants (Γ' : LftCtx) (T : String) (τs : List Ty)
    (V : List (Option (List Ty))) :
    Ty.killOutside Γ' (.variants T τs V) =
      .variants T τs (V.map (Option.map (List.map (Ty.killOutside Γ')))) := by
  simp only [Ty.killOutside, Ty.variants.injEq, true_and]
  congr 1
  funext υs?
  cases υs? <;> rfl

/-- The pointwise action of `killOutside` on a list. -/
noncomputable abbrev Tys.killOutside (Γ' : LftCtx) (τs : List Ty) :
    List Ty :=
  τs.map (Ty.killOutside Γ')

/-- `killOpt` is the identity on a lifetime whose free part is live. -/
private theorem LftCtx.killOptV_eq_self_of_free {Γ' : LftCtx} {α : Option LftVar}
    (h : ∀ x ∈ LftVar.freeLifetimes α, LftLive Γ' x) : Γ'.killOptV α = α := by
  rcases α with _ | (a | b)
  · exact LftCtx.killOptV_none Γ'
  · exact LftCtx.killOptV_some_of_live (h a (by simp [LftVar.freeLifetimes, LftVar.toFree?]))
  · exact LftCtx.killOptV_bound Γ' b

/-- Ending the free lifetimes of constraints whose free lifetimes are live is the
    identity. -/
theorem LftVarConstraint.mapFree_endLft_eq_self {Γ' : LftCtx} {C : List LftVarConstraint}
    (h : ∀ x ∈ LftVarConstraint.lifetimes C, LftLive Γ' x) :
    LftVarConstraint.mapFree (LftCtx.endLft Γ') C = C := by
  refine (List.map_congr_left (fun c hc => ?_)).trans (List.map_id C)
  rw [← LftCtx.killOptV, ← LftCtx.killOptV,
    LftCtx.killOptV_eq_self_of_free (fun x hx => h x
      (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inl hx⟩)),
    LftCtx.killOptV_eq_self_of_free (fun x hx => h x
      (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inr hx⟩))]
  rfl

/-- `killOutside` is the identity on a type all of whose free lifetimes are live. -/
private theorem Ty.killOutside_eq_self_of_lifetimes {Γ' : LftCtx} :
    ∀ (τ : Ty), (∀ x ∈ τ.lifetimes, LftLive Γ' x) → τ.killOutside Γ' = τ := by
  have hlist : ∀ (τs : List Ty), (∀ τ ∈ τs, (∀ x ∈ τ.lifetimes, LftLive Γ' x) →
      τ.killOutside Γ' = τ) → (∀ x ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅, LftLive Γ' x) →
      τs.map (Ty.killOutside Γ') = τs := fun τs ih h =>
    (List.map_congr_left fun τ hτ => ih τ hτ fun x hx =>
      h x (Tys.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨τ, hτ, hx⟩))).trans (List.map_id _)
  intro τ
  induction τ using Ty.induct with
  | lit _ => intro _; simp only [Ty.killOutside]
  | var _ => intro _; simp only [Ty.killOutside]
  | bot _ _ => intro _; simp only [Ty.killOutside]
  | symbolic _ _ => intro _; simp only [Ty.killOutside]
  | tuple τs ih =>
      intro h
      simp only [Ty.lifetimes] at h
      simp only [Ty.killOutside, hlist τs ih h]
  | mutBorrow _ _ _ ihp ihc =>
      intro h
      simp only [Ty.lifetimes, Finset.mem_union] at h
      simp only [Ty.killOutside, LftCtx.killOptV_eq_self_of_free (fun x hx => h x (Or.inl (Or.inl hx))),
        ihp (fun x hx => h x (Or.inl (Or.inr hx))), ihc (fun x hx => h x (Or.inr hx))]
  | shrBorrow _ _ ih =>
      intro h
      simp only [Ty.lifetimes, Finset.mem_union] at h
      simp only [Ty.killOutside, LftCtx.killOptV_eq_self_of_free (fun x hx => h x (Or.inl hx)),
        ih (fun x hx => h x (Or.inr hx))]
  | mutLoan _ _ ih =>
      intro h
      simp only [Ty.lifetimes, Finset.mem_union] at h
      simp only [Ty.killOutside, LftCtx.killOptV_eq_self_of_free (fun x hx => h x (Or.inl hx)),
        ih (fun x hx => h x (Or.inr hx))]
  | shrLoan _ _ ih =>
      intro h
      simp only [Ty.lifetimes, Finset.mem_union] at h
      simp only [Ty.killOutside, LftCtx.killOptV_eq_self_of_free (fun x hx => h x (Or.inl hx)),
        ih (fun x hx => h x (Or.inr hx))]
  | resLoan _ _ _ _ _ ihp ihc ihf =>
      intro h
      simp only [Ty.lifetimes, Finset.mem_union] at h
      simp only [Ty.killOutside, LftCtx.killOptV_eq_self_of_free (fun x hx => h x (Or.inl (Or.inl (Or.inl (Or.inl hx))))),
        LftCtx.killOptV_eq_self_of_free (fun x hx => h x (Or.inl (Or.inr hx))),
        ihp (fun x hx => h x (Or.inl (Or.inl (Or.inl (Or.inr hx))))),
        ihc (fun x hx => h x (Or.inl (Or.inl (Or.inr hx)))),
        ihf (fun x hx => h x (Or.inr hx))]
  | resBorrow _ _ _ _ ihp ihf =>
      intro h
      simp only [Ty.lifetimes, Finset.mem_union] at h
      simp only [Ty.killOutside, LftCtx.killOptV_eq_self_of_free (fun x hx => h x (Or.inl (Or.inl (Or.inl hx)))),
        LftCtx.killOptV_eq_self_of_free (fun x hx => h x (Or.inl (Or.inr hx))),
        ihp (fun x hx => h x (Or.inl (Or.inl (Or.inr hx)))),
        ihf (fun x hx => h x (Or.inr hx))]
  | box _ ih =>
      intro h
      simp only [Ty.lifetimes] at h
      simp only [Ty.killOutside, ih h]
  | adt _ αs τs ih =>
      intro h
      simp only [Ty.lifetimes, Finset.mem_union] at h
      simp only [Ty.killOutside, hlist τs ih (fun x hx => h x (Or.inr hx))]
      congr 1
      refine (List.map_congr_left (fun β hβ => ?_)).trans (List.map_id αs)
      refine LftCtx.killOptV_eq_self_of_free (fun x hx => h x (Or.inl ?_))
      simp only [List.mem_toFinset, List.mem_flatMap]
      exact ⟨β, hβ, by simpa [LftVar.freeLifetimes] using hx⟩
  | cons _ _ _ υs _ ihυ =>
      intro h
      simp only [Ty.lifetimes] at h
      simp only [Ty.killOutside, hlist υs ihυ h]
  | fnPtr _ C τs τ ihs ih =>
      intro h
      simp only [Ty.lifetimes, Finset.mem_union] at h
      simp only [Ty.killOutside, LftVarConstraint.mapFree_endLft_eq_self
          (fun x hx => h x (Or.inl (Or.inl hx))),
        hlist τs ihs (fun x hx => h x (Or.inl (Or.inr hx))), ih (fun x hx => h x (Or.inr hx))]
  | ifThenElse _ _ _ ih₀ ih₁ =>
      intro h
      simp only [Ty.lifetimes, Finset.mem_union] at h
      simp only [Ty.killOutside, ih₀ (fun x hx => h x (Or.inl hx)),
        ih₁ (fun x hx => h x (Or.inr hx))]
  | variants _ _ V _ ihV =>
      intro h
      rw [Ty.killOutside_variants]
      congr 1
      exact Variants.map_optMap_id fun υs hυs => hlist υs (ihV υs hυs) fun x hx => by
        obtain ⟨υ, hυ, hx'⟩ := (Tys.mem_foldl_lifetimes_iff.mp hx).resolve_left
          (Finset.notMem_empty x)
        exact h x (Ty.mem_lifetimes_variants.mpr ⟨υs, hυs, υ, hυ, hx'⟩)

/-- `killOutside` is the identity on a type all of whose lifetimes are live. -/
private theorem Ty.killOutside_eq_self {Γ' : LftCtx} {τ : Ty}
    (h : Ty.ValidLifetimes Γ' τ) :
    τ.killOutside Γ' = τ :=
  Ty.killOutside_eq_self_of_lifetimes τ (Ty.lifetimes_allLive h)


/-! ### The lifetime judgements survive -/

/-- `killOutside Γ'` is the identity on a type whose lifetimes are valid in `Γ'`. -/
theorem Ty.killOutside_eq_of_valid {Γ' : LftCtx} {τ : Ty}
    (h : Ty.ValidLifetimes Γ' τ) :
    τ.killOutside Γ' = τ :=
  Ty.killOutside_eq_self h

/-- `Γ'` keeps a lifetime alive whenever it keeps alive one that `Γ` *declares*
    to be below it.

    The quantification is over raw constraint membership, **not** over derived
    `LftLe Γ`. Stating it over `LftLe` would be strictly stronger and false in
    the intended instance: `Lft-Dead-Le` puts every `Γ`-dead lifetime below
    everything, so an upward-closure over derived `LftLe` would force `Γ'` to
    keep every lifetime alive as soon as `Γ` has killed one. Only the
    `Lft-Assum` case of `LftLe.killOutside` needs this, and it has a constraint
    in hand. -/
def LftCtx.UpClosed (Γ Γ' : LftCtx) : Prop :=
  ∀ α β : Lifetime, LftLive Γ' α → ⟨α, β⟩ ∈ Γ.constraints → LftLive Γ' β

/-- Every surviving constraint was stored in the source context. -/
theorem LftCtx.UpClosed.killSet {Γ : LftCtx} (Alpha : Finset Lifetime)
    (hwf : ∀ α β : Lifetime, LftLive Γ α → LftLe Γ (some α) (some β) →
      LftLive Γ β) :
    LftCtx.UpClosed (Γ.kill Alpha) Γ :=
  fun α β hα hmem => hwf α β hα (.assum (Finset.mem_filter.mp hmem).1)

private theorem LftCtx.endLft_some_of_live {Γ' : LftCtx} {α : Lifetime}
    (h : LftLive Γ' α) : Γ'.endLft (some α) = some α :=
  LftCtx.endLft_eq_self (α := some α) (LftValid_some.mpr h)

private theorem LftCtx.endLft_some_of_not_live {Γ' : LftCtx} {α : Lifetime}
    (h : ¬ LftLive Γ' α) : Γ'.endLft (some α) = none := by
  simp only [LftCtx.endLft, ite_eq_left (LftDead.dead rfl h)]

private theorem LftLe.killOutside {Γ Γ' : LftCtx} (hclosed : LftCtx.UpClosed Γ Γ')
    {a b : Option Lifetime} (h : LftLe Γ a b) :
    LftLe Γ (Γ'.endLft a) (Γ'.endLft b) := by
  induction h with
  | refl he => exact .reflOld (he ▸ rfl)
  | @assum α β hmem =>
      by_cases hα : LftLive Γ' α
      · have hβ : LftLive Γ' β := hclosed α β hα hmem
        rw [LftCtx.endLft_some_of_live hα, LftCtx.endLft_some_of_live hβ]
        exact .assum hmem
      · rw [LftCtx.endLft_some_of_not_live hα]
        exact .deadLe (.emptyDead rfl)
  | trans h₁ h₂ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd =>
      apply LftLe.deadLe
      cases hd with
      | @dead α hdeq hnot =>
          subst hdeq
          by_cases hα : LftLive Γ' α
          · rw [LftCtx.endLft_some_of_live hα]; exact .dead rfl hnot
          · rw [LftCtx.endLft_some_of_not_live hα]; exact (.emptyDead rfl)
      | emptyDead hdeq =>
          subst hdeq
          rw [LftCtx.endLft_none]; exact (.emptyDead rfl)

private theorem LftDead.killOutside {Γ Γ' : LftCtx} (hclosed : LftCtx.UpClosed Γ Γ')
    {a : Option Lifetime} (h : LftDead Γ a) : LftDead Γ (Γ'.endLft a) :=
  .leDead (.emptyDead rfl) (LftCtx.endLft_none (Γ := Γ') ▸
    LftLe.killOutside hclosed (.deadLe h : LftLe Γ a none))

private theorem LftComp.killOutside {Γ Γ' : LftCtx} (hclosed : LftCtx.UpClosed Γ Γ')
    {q : Variance} {a b : Option Lifetime} (h : LftComp Γ q a b) :
    LftComp Γ q (Γ'.endLft a) (Γ'.endLft b) := by
  cases q with
  | covariant => exact LftLe.killOutside hclosed h
  | contravariant => exact LftLe.killOutside hclosed h
  | invariant =>
      exact ⟨LftLe.killOutside hclosed h.1, LftLe.killOutside hclosed h.2⟩


/-! ### Shape, instantiation and well-formedness survive

`killOutside` only rewrites lifetime annotations, so it leaves the *shape* of a
type — and hence its compatibility class — untouched. That is the cheapest
route to `Compat`: `Compat` has no rule relating two constructor applications
directly, so a head-on induction gets stuck at `.cons`, whereas `Compat.ofShape`
needs only shape equality plus well-formedness on both sides. -/

private theorem Ty.shape_killOutside (Γ' : LftCtx) :
    ∀ τ : Ty, (τ.killOutside Γ').shape = τ.shape := by
  intro τ
  induction τ using Ty.induct with
  | resLoan _ _ _ _ _ _ ihc _ => simp only [Ty.killOutside, Ty.shape, ihc]
  | resBorrow _ _ _ _ ihp ihf => simp only [Ty.killOutside, Ty.shape, ihp, ihf]
  | lit _ => simp only [Ty.killOutside, Ty.shape]
  | var _ => simp only [Ty.killOutside, Ty.shape]
  | tuple τs ih =>
      simp only [Ty.killOutside, Ty.shape, List.map_map]
      congr 1
      exact List.map_congr_left (fun τ hτ => ih τ hτ)
  | mutBorrow _ _ _ ihp ihc =>
      simp only [Ty.killOutside, Ty.shape, ihp, ihc]
  | shrBorrow _ _ ih => simp only [Ty.killOutside, Ty.shape, ih]
  | mutLoan _ _ ih => simp only [Ty.killOutside, Ty.shape, ih]
  | shrLoan _ _ ih => simp only [Ty.killOutside, Ty.shape, ih]
  | box _ ih => simp only [Ty.killOutside, Ty.shape, ih]
  | adt _ _ τs ih =>
      simp only [Ty.killOutside, Ty.shape, List.map_map]
      congr 1
      exact List.map_congr_left (fun τ hτ => ih τ hτ)
  | cons _ _ τs υs ihτ ihυ => simp only [Ty.killOutside, Ty.shape]
  | bot _ _ => simp only [Ty.killOutside, Ty.shape]
  | fnPtr _ _ τs τ ihs ih =>
      simp only [Ty.killOutside, Ty.shape, List.map_map, ih]
      congr 1
      exact List.map_congr_left (fun τ hτ => ihs τ hτ)
  | symbolic s l => simp only [Ty.killOutside]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [Ty.killOutside, Ty.shape, ih₀]
  | variants _ _ _ _ _ =>
      rw [Ty.killOutside_variants]
      simp only [Ty.shape]


/-- The lifetime map applied by `killOutside`. Proof-only. -/
noncomputable def LftCtx.killFree (Γ' : LftCtx) (a : Option Lifetime) : Option Lifetime :=
  Γ'.endLft a

private theorem LftCtx.killOptV_eq_mapFree (Γ' : LftCtx) (x : Option LftVar) :
    Γ'.killOptV x = LftVar.mapFree Γ'.killFree x := rfl

/-- `killOutside` is a lifetime map outside the layout annotations. -/
theorem Ty.killOutside_eq_mapOptLifetimesNoLayout (Γ' : LftCtx) (τ : Ty) :
    τ.killOutside Γ' = τ.mapOptLifetimesNoLayout Γ'.killFree := by
  have hk := LftCtx.killOptV_eq_mapFree Γ'
  have hlist : ∀ (τs : List Ty), (∀ τ ∈ τs, τ.killOutside Γ' =
      τ.mapOptLifetimesNoLayout Γ'.killFree) →
      τs.map (Ty.killOutside Γ') = τs.map (Ty.mapOptLifetimesNoLayout Γ'.killFree) :=
    fun τs ih => List.map_congr_left ih
  induction τ using Ty.induct with
  | lit _ | var _ | symbolic _ _ => simp only [Ty.killOutside, Ty.mapOptLifetimesNoLayout]
  | bot _ _ => simp only [Ty.killOutside, Ty.mapOptLifetimesNoLayout]
  | tuple τs ih =>
      simp only [Ty.killOutside, Ty.mapOptLifetimesNoLayout, hlist τs ih]
  | mutBorrow α p c ihp ihc =>
      simp only [Ty.killOutside, Ty.mapOptLifetimesNoLayout, hk, ihp, ihc]
  | shrBorrow α τ ih => simp only [Ty.killOutside, Ty.mapOptLifetimesNoLayout, hk, ih]
  | mutLoan α τ ih => simp only [Ty.killOutside, Ty.mapOptLifetimesNoLayout, hk, ih]
  | shrLoan α τ ih => simp only [Ty.killOutside, Ty.mapOptLifetimesNoLayout, hk, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Ty.killOutside, Ty.mapOptLifetimesNoLayout, hk, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf =>
      simp only [Ty.killOutside, Ty.mapOptLifetimesNoLayout, hk, ihp, ihf]
  | box τ ih => simp only [Ty.killOutside, Ty.mapOptLifetimesNoLayout, ih]
  | adt T αs τs ih =>
      simp only [Ty.killOutside, Ty.mapOptLifetimesNoLayout, hlist τs ih]
      rfl
  | cons T n τs υs _ ihυ =>
      simp only [Ty.killOutside, Ty.mapOptLifetimesNoLayout, hlist υs ihυ]
  | fnPtr n C τs τ ihs ih =>
      simp only [Ty.killOutside, Ty.mapOptLifetimesNoLayout, hlist τs ihs, ih]
      rfl
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Ty.killOutside, Ty.mapOptLifetimesNoLayout, ih₀, ih₁]
  | variants T τs V _ ihV =>
      rw [Ty.killOutside_variants, Ty.mapOptLifetimesNoLayout_variants]
      congr 1
      exact Variants.map_optMap_congr fun υs hυs => hlist υs (ihV υs hυs)

/-- Well-formedness survives `killOutside`: the only lifetime-sensitive parts of
    `Ty.WellFormed` are its `Compat` premises, and those are shape-based. -/
theorem Ty.wellFormedL_killOutside {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ' : LftCtx} :
    ∀ {τ : Ty}, τ.WellFormedL D Δ → τ.Closed → (τ.killOutside Γ').WellFormedL D Δ := by
  intro τ h hc
  rw [Ty.killOutside_eq_mapOptLifetimesNoLayout]
  exact (Ty.WellFormedL.mapOptLifetimesNoLayout_iff hD _ τ hc).mpr h

/-! ### `KillRel`: semantic nullification with shape-only layout metadata

`killOutside` is opaque on `.bot` and constructor layout arguments while
`substDecl` descends into them, so the two commute only up to metadata shapes.
That is enough, because
subtyping cannot see a bottom's payload except through `Compat`, which is
shape-based.

Core reflexivity is handled by the diagonal lemmas: two related images of the
same value need not be equal. The sized mirror expands reflexivity and treats
bottom payloads and constructor layout annotations through compatibility,
without adding to the counted field derivations.

`KillRel Γ'` is that slack built into `killOutside` itself: `b` is `a` with
every semantic lifetime `Γ'` does not keep live nullified, and with bottom
payloads and constructor layout arguments allowed to change at equal shape.
Carrying the slack inside the
relation — rather than composing `killOutside` with a separate bottom-payload
congruence — means the whole development is a *single* induction per judgement.
-/

mutual
/-- `KillRel Γ' a b`: `b` is `a` with every semantic lifetime not live in `Γ'` nullified,
    up to bottom payloads and constructor layout arguments, which need only
    have equal shapes.

    The bottom case asks only for equal *shapes*. That keeps the relation, and
    everything that pushes it through substitution, free of well-formedness
    side conditions; the places that need to turn a shape equality back into a
    `Compat` have the well-formedness of both payloads available anyway. -/
def KillRel (Γ' : LftCtx) : Ty → Ty → Prop
  | .lit a, .lit b => a = b
  | .var a, .var b => a = b
  | .tuple as, .tuple bs => KillRels Γ' as bs
  | .mutBorrow α a b, .mutBorrow β c d =>
      β = Γ'.killOptV α ∧ KillRel Γ' a c ∧ KillRel Γ' b d
  | .shrBorrow α a, .shrBorrow β b => β = Γ'.killOptV α ∧ KillRel Γ' a b
  | .mutLoan α a, .mutLoan β b => β = Γ'.killOptV α ∧ KillRel Γ' a b
  | .shrLoan α a, .shrLoan β b => β = Γ'.killOptV α ∧ KillRel Γ' a b
  | .resLoan α p c β f, .resLoan α' p' c' β' f' =>
      α' = Γ'.killOptV α ∧ β' = Γ'.killOptV β ∧
        KillRel Γ' p p' ∧ KillRel Γ' c c' ∧ KillRel Γ' f f'
  | .resBorrow α p β f, .resBorrow α' p' β' f' =>
      α' = Γ'.killOptV α ∧ β' = Γ'.killOptV β ∧ KillRel Γ' p p' ∧ KillRel Γ' f f'
  | .box a, .box b => KillRel Γ' a b
  | .adt T αs as, .adt U βs bs =>
      T = U ∧ βs = αs.map Γ'.killOptV ∧ KillRels Γ' as bs
  | .cons T n as us, .cons U m bs vs =>
      T = U ∧ n = m ∧ as.map Ty.shape = bs.map Ty.shape ∧
        KillRels Γ' us vs
  | .variants T as V, .variants U bs W =>
      T = U ∧ as.map Ty.shape = bs.map Ty.shape ∧ KillRelVs Γ' V W
  | .bot a, .bot b => a.shape = b.shape
  | .fnPtr n C as a, .fnPtr m C' bs b =>
      n = m ∧ C' = LftVarConstraint.mapFree (LftCtx.endLft Γ') C ∧ KillRels Γ' as bs ∧
        KillRel Γ' a b
  | .symbolic s l, .symbolic s' l' => s = s' ∧ l = l'
  | .ifThenElse s a b, .ifThenElse s' c d =>
      s = s' ∧ KillRel Γ' a c ∧ KillRel Γ' b d
  | _, _ => False
termination_by structural a _ => a

/-- The pointwise extension of `KillRel` to lists. -/
def KillRels (Γ' : LftCtx) : List Ty → List Ty → Prop
  | [], [] => True
  | a :: as, b :: bs => KillRel Γ' a b ∧ KillRels Γ' as bs
  | _, _ => False
termination_by structural as _ => as

/-- The pointwise extension of `KillRel` to sets of variants. -/
def KillRelVs (Γ' : LftCtx) : List (Option (List Ty)) → List (Option (List Ty)) → Prop
  | [], [] => True
  | o :: V, p :: W => KillRelOpt Γ' o p ∧ KillRelVs Γ' V W
  | _, _ => False
termination_by structural V _ => V

/-- The extension of `KillRel` to optional field types. -/
def KillRelOpt (Γ' : LftCtx) : Option (List Ty) → Option (List Ty) → Prop
  | none, none => True
  | some us, some vs => KillRels Γ' us vs
  | _, _ => False
termination_by structural o _ => o
end

mutual
/-- `killOutside` produces a related type. -/
theorem KillRel.killOutside (Γ' : LftCtx) :
    ∀ a : Ty, KillRel Γ' a (a.killOutside Γ')
  | .resLoan _ p c _ f => by
      simp only [Ty.killOutside]
      exact ⟨rfl, rfl, KillRel.killOutside Γ' p, KillRel.killOutside Γ' c,
        KillRel.killOutside Γ' f⟩
  | .resBorrow _ p _ f => by
      simp only [Ty.killOutside]
      exact ⟨rfl, rfl, KillRel.killOutside Γ' p, KillRel.killOutside Γ' f⟩
  | .lit _ => by simp only [Ty.killOutside]; show _ = _; rfl
  | .var _ => by simp only [Ty.killOutside]; show _ = _; rfl
  | .tuple as => by
      simp only [Ty.killOutside]
      show KillRels Γ' as _
      exact KillRels.killOutside Γ' as
  | .mutBorrow _ a b => by
      simp only [Ty.killOutside]
      exact ⟨rfl, KillRel.killOutside Γ' a, KillRel.killOutside Γ' b⟩
  | .shrBorrow _ a => by
      simp only [Ty.killOutside]; exact ⟨rfl, KillRel.killOutside Γ' a⟩
  | .mutLoan _ a => by
      simp only [Ty.killOutside]; exact ⟨rfl, KillRel.killOutside Γ' a⟩
  | .shrLoan _ a => by
      simp only [Ty.killOutside]; exact ⟨rfl, KillRel.killOutside Γ' a⟩
  | .box a => by
      simp only [Ty.killOutside]
      show KillRel Γ' a _
      exact KillRel.killOutside Γ' a
  | .adt _ _ as => by
      simp only [Ty.killOutside]
      exact ⟨rfl, rfl, KillRels.killOutside Γ' as⟩
  | .cons _ _ as us => by
      simp only [Ty.killOutside]
      exact ⟨rfl, rfl, rfl, KillRels.killOutside Γ' us⟩
  | .bot _ => by simp only [Ty.killOutside]; show _ = _; rfl
  | .fnPtr _ _ as a => by
      simp only [Ty.killOutside]
      exact ⟨rfl, rfl, KillRels.killOutside Γ' as, KillRel.killOutside Γ' a⟩
  | .symbolic _ _ => by simp [Ty.killOutside, KillRel]
  | .ifThenElse s a b => by
      simp only [Ty.killOutside]
      exact ⟨rfl, KillRel.killOutside Γ' a, KillRel.killOutside Γ' b⟩
  | .variants _ _ V => by
      rw [Ty.killOutside_variants]
      exact ⟨rfl, rfl, KillRelVs.killOutside Γ' V⟩

private theorem KillRels.killOutside (Γ' : LftCtx) :
    ∀ as : List Ty, KillRels Γ' as (Tys.killOutside Γ' as)
  | [] => trivial
  | a :: as => by
      simp only [Tys.killOutside, List.map_cons]
      exact ⟨KillRel.killOutside Γ' a, KillRels.killOutside Γ' as⟩

private theorem KillRelVs.killOutside (Γ' : LftCtx) :
    ∀ V : List (Option (List Ty)),
      KillRelVs Γ' V (V.map (Option.map (List.map (Ty.killOutside Γ'))))
  | [] => trivial
  | o :: V => ⟨KillRelOpt.killOutside Γ' o, KillRelVs.killOutside Γ' V⟩

private theorem KillRelOpt.killOutside (Γ' : LftCtx) :
    ∀ o : Option (List Ty), KillRelOpt Γ' o (o.map (List.map (Ty.killOutside Γ')))
  | none => trivial
  | some us => KillRels.killOutside Γ' us
end




private theorem KillRels.of_forall {Γ' : LftCtx} :
    ∀ {as : List Ty}, (∀ a ∈ as, KillRel Γ' a a) → KillRels Γ' as as
  | [], _ => trivial
  | a :: as, h => ⟨h a (by simp), KillRels.of_forall (fun b hb => h b (by simp [hb]))⟩

private theorem KillRelVs.of_forall {Γ' : LftCtx} :
    ∀ {V : List (Option (List Ty))}, (∀ υs, some υs ∈ V → ∀ υ ∈ υs, KillRel Γ' υ υ) →
      KillRelVs Γ' V V
  | [], _ => trivial
  | none :: _, h =>
      ⟨trivial, KillRelVs.of_forall fun υs hυs => h υs (List.mem_cons_of_mem _ hυs)⟩
  | some us :: _, h =>
      ⟨KillRels.of_forall (h us List.mem_cons_self),
        KillRelVs.of_forall fun υs hυs => h υs (List.mem_cons_of_mem _ hυs)⟩

/-- A type all of whose free lifetimes are live is related to itself. Unlike `KillRel.of_allLive`,
    this needs no local closure: `killOpt` never touches a bound lifetime. -/
theorem KillRel.of_lifetimes_live {Γ' : LftCtx} :
    ∀ (a : Ty), (∀ x ∈ a.lifetimes, LftLive Γ' x) →
      KillRel Γ' a a := by
  have hopt : ∀ {α : Option LftVar} {S : Finset Lifetime},
      (∀ x ∈ S, LftLive Γ' x) → LftVar.freeLifetimes α ⊆ S → α = Γ'.killOptV α :=
    fun h hs => (LftCtx.killOptV_eq_self_of_free (fun x hx => h x (hs hx))).symm
  intro a
  induction a using Ty.induct with
  | lit _ => intro _; show _ = _; rfl
  | var _ => intro _; show _ = _; rfl
  | bot _ _ => intro _; show _ = _; rfl
  | symbolic _ _ => intro _; exact ⟨rfl, rfl⟩
  | tuple τs ih =>
      intro h
      show KillRels Γ' τs τs
      refine KillRels.of_forall (fun w hw => ih w hw (fun x hx => h x ?_))
      simpa only [Ty.lifetimes] using Tys.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨_, hw, hx⟩)
  | mutBorrow _ _ _ ihp ihc =>
      intro h
      refine ⟨hopt h (fun x hx => ?_), ihp (fun x hx => h x ?_),
        ihc (fun x hx => h x ?_)⟩
      · simp [Ty.lifetimes, hx]
      · simp [Ty.lifetimes, hx]
      · simp [Ty.lifetimes, hx]
  | shrBorrow _ _ ih =>
      intro h
      exact ⟨hopt h (fun x hx => by simp [Ty.lifetimes, hx]),
        ih (fun x hx => h x (by simp [Ty.lifetimes, hx]))⟩
  | mutLoan _ _ ih =>
      intro h
      exact ⟨hopt h (fun x hx => by simp [Ty.lifetimes, hx]),
        ih (fun x hx => h x (by simp [Ty.lifetimes, hx]))⟩
  | shrLoan _ _ ih =>
      intro h
      exact ⟨hopt h (fun x hx => by simp [Ty.lifetimes, hx]),
        ih (fun x hx => h x (by simp [Ty.lifetimes, hx]))⟩
  | resLoan _ _ _ _ _ ihp ihc ihf =>
      intro h
      exact ⟨hopt h (fun x hx => by simp [Ty.lifetimes, hx]),
        hopt h (fun x hx => by simp [Ty.lifetimes, hx]),
        ihp (fun x hx => h x (by simp [Ty.lifetimes, hx])),
        ihc (fun x hx => h x (by simp [Ty.lifetimes, hx])),
        ihf (fun x hx => h x (by simp [Ty.lifetimes, hx]))⟩
  | resBorrow _ _ _ _ ihp ihf =>
      intro h
      exact ⟨hopt h (fun x hx => by simp [Ty.lifetimes, hx]),
        hopt h (fun x hx => by simp [Ty.lifetimes, hx]),
        ihp (fun x hx => h x (by simp [Ty.lifetimes, hx])),
        ihf (fun x hx => h x (by simp [Ty.lifetimes, hx]))⟩
  | box _ ih =>
      intro h
      show KillRel Γ' _ _
      exact ih (fun x hx => h x (by simpa [Ty.lifetimes] using hx))
  | adt _ αs τs ih =>
      intro h
      refine ⟨rfl, ?_, KillRels.of_forall (fun w hw => ih w hw (fun x hx => h x ?_))⟩
      · refine (List.map_congr_left (fun β hβ => ?_)).trans (List.map_id αs) |>.symm
        refine LftCtx.killOptV_eq_self_of_free (fun x hx => h x ?_)
        simp only [Ty.lifetimes]
        refine Finset.mem_union_left _ ?_
        simp only [List.mem_toFinset, List.mem_flatMap]
        exact ⟨β, hβ, by simpa [LftVar.freeLifetimes] using hx⟩
      · simp only [Ty.lifetimes]
        exact Finset.mem_union_right _
          (Tys.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨_, hw, hx⟩))
  | cons _ _ _ υs _ ihυ =>
      intro h
      refine ⟨rfl, rfl, rfl,
        KillRels.of_forall (fun w hw => ihυ w hw (fun x hx => h x ?_))⟩
      simpa only [Ty.lifetimes] using Tys.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨_, hw, hx⟩)
  | fnPtr _ C τs τ ihs ih =>
      intro h
      refine ⟨rfl, (LftVarConstraint.mapFree_endLft_eq_self (fun x hx => h x ?_)).symm,
        KillRels.of_forall (fun w hw => ihs w hw (fun x hx => h x ?_)),
        ih (fun x hx => h x ?_)⟩
      · simp only [Ty.lifetimes]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
      · simp only [Ty.lifetimes]
        exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Tys.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨_, hw, hx⟩)))
      · simp only [Ty.lifetimes]
        exact Finset.mem_union_right _ hx
  | ifThenElse _ _ _ ih₀ ih₁ =>
      intro h
      exact ⟨rfl, ih₀ (fun x hx => h x (by simp [Ty.lifetimes, hx])),
        ih₁ (fun x hx => h x (by simp [Ty.lifetimes, hx]))⟩
  | variants _ _ V _ ihV =>
      intro h
      exact ⟨rfl, rfl, KillRelVs.of_forall fun υs hυs υ hυ =>
        ihV υs hυs υ hυ fun x hx => h x (Ty.mem_lifetimes_variants.mpr ⟨υs, hυs, υ, hυ, hx⟩)⟩

/-- A type all of whose lifetimes are already live is related to itself. -/
theorem KillRel.of_allLive {Γ' : LftCtx} :
    ∀ {a : Ty}, Ty.ValidLifetimes Γ' a →
      KillRel Γ' a a := fun h =>
  KillRel.of_lifetimes_live _ (Ty.lifetimes_allLive h)

private theorem KillRels.of_allLive {Γ' : LftCtx} :
    ∀ {as : List Ty}, Tys.ValidLifetimes Γ' as →
      KillRels Γ' as as := fun h =>
  KillRels.of_forall fun a ha => KillRel.of_allLive (Tys.allValidLifetimes_iff.mp h a ha)

mutual
/-- Related types have the same shape. -/
private theorem KillRel.shape {Γ' : LftCtx} :
    ∀ {a b : Ty}, KillRel Γ' a b → a.shape = b.shape := by
  intro a b h
  match a, b with
  | .resLoan _ _ _ _ _, .resLoan _ _ _ _ _ =>
      simp only [Ty.shape, KillRel.shape h.2.2.2.1]
  | .resBorrow _ _ _ _, .resBorrow _ _ _ _ =>
      simp only [Ty.shape, KillRel.shape h.2.2.1, KillRel.shape h.2.2.2]
  | .lit _, .lit _ => simp only [KillRel] at h; subst h; rfl
  | .symbolic _ _, .symbolic _ _ =>
      obtain ⟨hs, hl⟩ := h
      subst hs; subst hl
      rfl
  | .ifThenElse _ _ _, .ifThenElse _ _ _ =>
      simpa only [Ty.shape] using KillRel.shape h.2.1
  | .var _, .var _ => simp only [KillRel] at h; subst h; rfl
  | .tuple _, .tuple _ =>
      simp only [KillRel] at h
      simp only [Ty.shape]
      exact congrArg Shape.tuple (KillRels.shape h)
  | .mutBorrow _ _ _, .mutBorrow _ _ _ =>
      simp only [KillRel] at h
      simp only [Ty.shape, KillRel.shape h.2.1, KillRel.shape h.2.2]
  | .shrBorrow _ _, .shrBorrow _ _ =>
      simp only [KillRel] at h
      simp only [Ty.shape, KillRel.shape h.2]
  | .mutLoan _ _, .mutLoan _ _ =>
      simp only [KillRel] at h
      simp only [Ty.shape, KillRel.shape h.2]
  | .shrLoan _ _, .shrLoan _ _ =>
      simp only [KillRel] at h
      simp only [Ty.shape, KillRel.shape h.2]
  | .box _, .box _ =>
      simp only [KillRel] at h
      simp only [Ty.shape, KillRel.shape h]
  | .adt _ _ _, .adt _ _ _ =>
      simp only [KillRel] at h
      obtain ⟨hT, _, h₀⟩ := h
      subst hT
      simp only [Ty.shape]
      exact congrArg _ (KillRels.shape h₀)
  | .cons _ _ _ _, .cons _ _ _ _ =>
      simp only [KillRel] at h
      obtain ⟨hT, _, h₀, _⟩ := h
      subst hT
      simp only [Ty.shape]
      exact congrArg _ h₀
  | .bot _, .bot _ =>
      simp only [KillRel] at h
      simpa only [Ty.shape] using h
  | .fnPtr _ _ _ _, .fnPtr _ _ _ _ =>
      simp only [KillRel] at h
      simp only [Ty.shape, KillRels.shape h.2.2.1, KillRel.shape h.2.2.2]
  | .variants _ _ _, .variants _ _ _ =>
      simp only [KillRel] at h
      obtain ⟨hT, h₀, _⟩ := h
      subst hT
      simp only [Ty.shape]
      exact congrArg _ h₀

private theorem KillRels.shape {Γ' : LftCtx} : ∀ {as bs : List Ty},
    KillRels Γ' as bs → as.map Ty.shape = bs.map Ty.shape := by
  intro as bs h
  match as, bs with
  | [], [] => rfl
  | _ :: _, _ :: _ =>
      simp only [KillRels] at h
      simp only [List.map_cons, KillRel.shape h.1, KillRels.shape h.2]
end

theorem KillRels.length {Γ' : LftCtx} {as bs : List Ty}
    (h : KillRels Γ' as bs) : as.length = bs.length :=
  Tys.shape_map_length (KillRels.shape h)

theorem KillRels.get {Γ' : LftCtx} {as bs : List Ty} (h : KillRels Γ' as bs)
    (i : Nat) (hi : i < as.length) (hi' : i < bs.length) :
    KillRel Γ' as[i] bs[i] := by
  induction as generalizing bs i with
  | nil => simp at hi
  | cons a as ih =>
      match bs with
      | [] => simp at hi'
      | b :: bs =>
          simp only [KillRels] at h
          cases i with
          | zero => exact h.1
          | succ j => exact ih h.2 j (by simpa using hi) (by simpa using hi')

theorem KillRelOpt.iff {Γ' : LftCtx} {o p : Option (List Ty)} :
    KillRelOpt Γ' o p ↔ Option.Rel (KillRels Γ') o p := by
  cases o with
  | none =>
      cases p with
      | none => simp only [KillRelOpt, true_iff]; exact .none
      | some vs => simp only [KillRelOpt, false_iff]; exact fun h => nomatch h
  | some us =>
      cases p with
      | none => simp only [KillRelOpt, false_iff]; exact fun h => nomatch h
      | some vs => simp only [KillRelOpt, Option.rel_some_some]

/-- `KillRelVs` relates two sets of variants of the same length whose lookups are
    pointwise related. -/
theorem KillRelVs.iff {Γ' : LftCtx} : ∀ {V W : List (Option (List Ty))},
    KillRelVs Γ' V W ↔ V.length = W.length ∧
      ∀ n, Option.Rel (KillRels Γ') (Variants.lookup V n) (Variants.lookup W n)
  | [], [] => by
      simp only [KillRelVs, List.length_nil, true_and, true_iff]
      intro n
      simp only [Variants.lookup, List.getElem?_nil, Option.join_none]
      exact .none
  | [], _ :: _ => by simp [KillRelVs]
  | _ :: _, [] => by simp [KillRelVs]
  | o :: V, p :: W => by
      rw [KillRelVs, KillRelVs.iff, KillRelOpt.iff]
      constructor
      · rintro ⟨ho, hl, h⟩
        refine ⟨by simp only [List.length_cons, hl], fun n => ?_⟩
        cases n with
        | zero => simpa only [Variants.lookup, List.getElem?_cons_zero, Option.join_some] using ho
        | succ n => simpa only [Variants.lookup, List.getElem?_cons_succ] using h n
      · rintro ⟨hl, h⟩
        refine ⟨?_, by simpa only [List.length_cons, Nat.add_right_cancel_iff] using hl,
          fun n => by simpa only [Variants.lookup, List.getElem?_cons_succ] using h (n + 1)⟩
        simpa only [Variants.lookup, List.getElem?_cons_zero, Option.join_some] using h 0

/-- Related types are compatible.

    Stated with well-formedness because `Compat` has no congruence rule relating
    two constructor applications directly (only `Compat-Cons-Adt`, which needs
    the constructor index and the field arities); `Compat.ofShape` covers every
    head uniformly instead, and `KillRel` preserves shapes. -/
theorem KillRel.toCompat {D : DeclCtx} {Δ : TyVarCtx} {Γ' : LftCtx}
    {a b : Ty} (hwa : a.WellFormedL D Δ) (hwb : b.WellFormedL D Δ)
    (hca : a.Closed) (hcb : b.Closed)
    (h : KillRel Γ' a b) : Compat D a b :=
  Compat.ofShapeRec hwa hwb hca hcb h.shape

/-- Transport a `Compat` along `KillRel` on both sides. -/
theorem Compat.killRel {D : DeclCtx} {Δ : TyVarCtx} {Γ' : LftCtx}
    {a b a' b' : Ty} (hwa : a.WellFormedL D Δ) (hwb : b.WellFormedL D Δ)
    (hwa' : a'.WellFormedL D Δ) (hwb' : b'.WellFormedL D Δ)
    (hca : a.Closed) (hcb : b.Closed) (hca' : a'.Closed) (hcb' : b'.Closed)
    (hra : KillRel Γ' a a') (hrb : KillRel Γ' b b') (h : Compat D a b) :
    Compat D a' b' :=
  Compat.trans (Compat.symm (KillRel.toCompat hwa hwa' hca hca' hra))
    (Compat.trans h (KillRel.toCompat hwb hwb' hcb hcb' hrb))

/-! ### Nullified ADT lifetime arguments -/

/-- `AdtLftForgettable` survives nullifying the lifetime arguments. -/
theorem AdtLftForgettable.killOutside {D : DeclCtx} {Γ Γ' : LftCtx} {T : String}
    (hclosed : LftCtx.UpClosed Γ Γ') {αs : List (Option Lifetime)}
    (h : AdtLftForgettable D Γ T αs) :
    AdtLftForgettable D Γ T (αs.map Γ'.endLft) := by
  obtain ⟨T_d, hd, hcons⟩ := h
  refine ⟨T_d, hd, fun c hc => ?_⟩
  have hle := hcons c hc
  simp only [TypeDecl.substParams_lft] at hle ⊢
  rw [← TypeDecl.lftArg_map (LftCtx.endLft_none Γ'),
    ← TypeDecl.lftArg_map (LftCtx.endLft_none Γ')]
  exact LftLe.killOutside hclosed hle

end BorrowCheck.BC

end
