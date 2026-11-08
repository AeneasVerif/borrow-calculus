/-
  BorrowCheck.BC.Proofs.KillLifetimes — nullifying the lifetimes that a context
  does not keep live.

  `Subtype-Trans` introduces an intermediate type out of thin air. Anything the
  LLBCα transport builds from that intermediate inherits its lifetimes, and no
  caller can be asked to vouch for them: a caller only ever knows about the two
  *endpoints* of the derivation.

  The way out is to replace the intermediate by one that mentions no
  questionable lifetime at all. `Value.killOutside Γ'` rewrites every lifetime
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
    that `KillRel` mirrors `Value.EndLifetimes` (see
    `LLBCA/Proofs/Sim/Environment/KillRelEnding`). -/
noncomputable def LftCtx.killOpt (Γ' : LftCtx) (α : Option LftVar) : Option LftVar :=
  LftVar.mapFree (LftCtx.endLft Γ') α

@[simp] theorem LftCtx.killOpt_none (Γ' : LftCtx) : Γ'.killOpt none = none := by
  simp only [LftCtx.killOpt, LftVar.mapFree, LftCtx.endLft_none, LftVar.ofOpt_none]

@[simp] theorem LftCtx.killOpt_bound (Γ' : LftCtx) (b : BoundLft) :
    Γ'.killOpt (some (.bound b)) = some (.bound b) := rfl

@[simp] theorem LftCtx.killOpt_ofOpt (Γ' : LftCtx) (a : Option Lifetime) :
    Γ'.killOpt (LftVar.ofOpt a) = LftVar.ofOpt (Γ'.endLft a) := by
  rcases a with _ | a
  · simp only [LftVar.ofOpt_none, LftCtx.killOpt_none, LftCtx.endLft_none]
  · rfl

private theorem LftCtx.killOpt_some_of_live {Γ' : LftCtx} {α : Lifetime}
    (h : LftLive Γ' α) : Γ'.killOpt (some (.free α)) = some (.free α) := by
  simp only [LftCtx.killOpt, LftVar.mapFree,
    LftCtx.endLft_eq_self (α := some α) (LftLiveOpt_some.mpr h)]
  rfl

private theorem LftCtx.killOpt_some_of_not_live {Γ' : LftCtx} {α : Lifetime}
    (h : ¬ LftLive Γ' α) : Γ'.killOpt (some (.free α)) = none := by
  simp only [LftCtx.killOpt, LftVar.mapFree, LftCtx.endLft, if_pos (LftDead.mem rfl h),
    LftVar.ofOpt_none]

/-- `killOpt` is the identity on a valid lifetime. -/
private theorem LftCtx.killOpt_eq_self {Γ' : LftCtx} {α : Option LftVar}
    (h : LftLiveOptV Γ' α) : Γ'.killOpt α = α := by
  rcases α with _ | (a | b)
  · simp only [LftCtx.killOpt, LftVar.mapFree, LftCtx.endLft_none, LftVar.ofOpt_none]
  · exact LftCtx.killOpt_some_of_live (LftLiveOptV_free.mp h)
  · rfl

/-- `killOpt` is the identity on a list of valid lifetimes. -/
private theorem LftCtx.map_killOpt_eq_self {Γ' : LftCtx} {αs : List (Option LftVar)}
    (h : ∀ α ∈ αs, LftLiveOptV Γ' α) : αs.map Γ'.killOpt = αs := by
  induction αs with
  | nil => rfl
  | cons α αs ih =>
      rw [List.map_cons, LftCtx.killOpt_eq_self (h α (by simp)),
        ih (fun a ha => h a (by simp [ha]))]

/-- Nullify nonlive semantic lifetimes; constructor layout arguments and bottom
    payloads remain opaque, matching `AllValidLifetimes`. -/
noncomputable def Value.killOutside (Γ' : LftCtx) : Value → Value
  | .lit l => .lit l
  | .var a => .var a
  | .tuple τs => .tuple (τs.map (Value.killOutside Γ'))
  | .mutBorrow α τ_p τ_c =>
      .mutBorrow (Γ'.killOpt α) (τ_p.killOutside Γ') (τ_c.killOutside Γ')
  | .shrBorrow α τ => .shrBorrow (Γ'.killOpt α) (τ.killOutside Γ')
  | .mutLoan α τ => .mutLoan (Γ'.killOpt α) (τ.killOutside Γ')
  | .shrLoan α τ => .shrLoan (Γ'.killOpt α) (τ.killOutside Γ')
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan (Γ'.killOpt α) (τ_p.killOutside Γ') (τ_c.killOutside Γ')
        (Γ'.killOpt β) (τ_f.killOutside Γ')
  | .resBorrow α τ_p β τ_f =>
      .resBorrow (Γ'.killOpt α) (τ_p.killOutside Γ')
        (Γ'.killOpt β) (τ_f.killOutside Γ')
  | .box τ => .box (τ.killOutside Γ')
  | .adt T αs τs =>
      .adt T (αs.map Γ'.killOpt) (τs.map (Value.killOutside Γ'))
  | .cons T n τs υs => .cons T n τs (υs.map (Value.killOutside Γ'))
  /- A bottom is opaque: `Value.AllValidLifetimes` imposes nothing on the type it
     records, so recursing into it would break `killOutside_eq_self`. -/
  | .bot τ => .bot τ
  | .fnPtr n C τs τ =>
      .fnPtr n (LftVarConstraint.mapFree (LftCtx.endLft Γ') C) (τs.map (Value.killOutside Γ'))
        (τ.killOutside Γ')
  | .symbolic s l => .symbolic s l
  | .ifThenElse s τ₀ τ₁ => .ifThenElse s (τ₀.killOutside Γ') (τ₁.killOutside Γ')

/-- The pointwise action of `killOutside` on a list. -/
noncomputable abbrev Values.killOutside (Γ' : LftCtx) (τs : List Value) :
    List Value :=
  τs.map (Value.killOutside Γ')

/-- `killOpt` is the identity on a lifetime whose free part is live. -/
private theorem LftCtx.killOpt_eq_self_of_free {Γ' : LftCtx} {α : Option LftVar}
    (h : ∀ x ∈ LftVar.freeLifetimes α, LftLive Γ' x) : Γ'.killOpt α = α := by
  rcases α with _ | (a | b)
  · exact LftCtx.killOpt_none Γ'
  · exact LftCtx.killOpt_some_of_live (h a (by simp [LftVar.freeLifetimes, LftVar.toFree?]))
  · exact LftCtx.killOpt_bound Γ' b

/-- Ending the free lifetimes of constraints whose free lifetimes are live is the
    identity. -/
theorem LftVarConstraint.mapFree_endLft_eq_self {Γ' : LftCtx} {C : List LftVarConstraint}
    (h : ∀ x ∈ LftVarConstraint.lifetimes C, LftLive Γ' x) :
    LftVarConstraint.mapFree (LftCtx.endLft Γ') C = C := by
  refine (List.map_congr_left (fun c hc => ?_)).trans (List.map_id C)
  rw [← LftCtx.killOpt, ← LftCtx.killOpt,
    LftCtx.killOpt_eq_self_of_free (fun x hx => h x
      (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inl hx⟩)),
    LftCtx.killOpt_eq_self_of_free (fun x hx => h x
      (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inr hx⟩))]
  rfl

/-- `killOutside` is the identity on a type all of whose free lifetimes are live. -/
private theorem Value.killOutside_eq_self_of_lifetimes {Γ' : LftCtx} :
    ∀ (τ : Value), (∀ x ∈ τ.lifetimes, LftLive Γ' x) → τ.killOutside Γ' = τ := by
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, (∀ x ∈ τ.lifetimes, LftLive Γ' x) →
      τ.killOutside Γ' = τ) → (∀ x ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅, LftLive Γ' x) →
      τs.map (Value.killOutside Γ') = τs := fun τs ih h =>
    (List.map_congr_left fun τ hτ => ih τ hτ fun x hx =>
      h x (Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨τ, hτ, hx⟩))).trans (List.map_id _)
  intro τ
  induction τ using Value.induct with
  | lit _ => intro _; simp only [Value.killOutside]
  | var _ => intro _; simp only [Value.killOutside]
  | bot _ _ => intro _; simp only [Value.killOutside]
  | symbolic _ _ => intro _; simp only [Value.killOutside]
  | tuple τs ih =>
      intro h
      simp only [Value.lifetimes] at h
      simp only [Value.killOutside, hlist τs ih h]
  | mutBorrow _ _ _ ihp ihc =>
      intro h
      simp only [Value.lifetimes, Finset.mem_union] at h
      simp only [Value.killOutside, LftCtx.killOpt_eq_self_of_free (fun x hx => h x (Or.inl (Or.inl hx))),
        ihp (fun x hx => h x (Or.inl (Or.inr hx))), ihc (fun x hx => h x (Or.inr hx))]
  | shrBorrow _ _ ih =>
      intro h
      simp only [Value.lifetimes, Finset.mem_union] at h
      simp only [Value.killOutside, LftCtx.killOpt_eq_self_of_free (fun x hx => h x (Or.inl hx)),
        ih (fun x hx => h x (Or.inr hx))]
  | mutLoan _ _ ih =>
      intro h
      simp only [Value.lifetimes, Finset.mem_union] at h
      simp only [Value.killOutside, LftCtx.killOpt_eq_self_of_free (fun x hx => h x (Or.inl hx)),
        ih (fun x hx => h x (Or.inr hx))]
  | shrLoan _ _ ih =>
      intro h
      simp only [Value.lifetimes, Finset.mem_union] at h
      simp only [Value.killOutside, LftCtx.killOpt_eq_self_of_free (fun x hx => h x (Or.inl hx)),
        ih (fun x hx => h x (Or.inr hx))]
  | resLoan _ _ _ _ _ ihp ihc ihf =>
      intro h
      simp only [Value.lifetimes, Finset.mem_union] at h
      simp only [Value.killOutside, LftCtx.killOpt_eq_self_of_free (fun x hx => h x (Or.inl (Or.inl (Or.inl (Or.inl hx))))),
        LftCtx.killOpt_eq_self_of_free (fun x hx => h x (Or.inl (Or.inr hx))),
        ihp (fun x hx => h x (Or.inl (Or.inl (Or.inl (Or.inr hx))))),
        ihc (fun x hx => h x (Or.inl (Or.inl (Or.inr hx)))),
        ihf (fun x hx => h x (Or.inr hx))]
  | resBorrow _ _ _ _ ihp ihf =>
      intro h
      simp only [Value.lifetimes, Finset.mem_union] at h
      simp only [Value.killOutside, LftCtx.killOpt_eq_self_of_free (fun x hx => h x (Or.inl (Or.inl (Or.inl hx)))),
        LftCtx.killOpt_eq_self_of_free (fun x hx => h x (Or.inl (Or.inr hx))),
        ihp (fun x hx => h x (Or.inl (Or.inl (Or.inr hx)))),
        ihf (fun x hx => h x (Or.inr hx))]
  | box _ ih =>
      intro h
      simp only [Value.lifetimes] at h
      simp only [Value.killOutside, ih h]
  | adt _ αs τs ih =>
      intro h
      simp only [Value.lifetimes, Finset.mem_union] at h
      simp only [Value.killOutside, hlist τs ih (fun x hx => h x (Or.inr hx))]
      congr 1
      refine (List.map_congr_left (fun β hβ => ?_)).trans (List.map_id αs)
      refine LftCtx.killOpt_eq_self_of_free (fun x hx => h x (Or.inl ?_))
      simp only [List.mem_toFinset, List.mem_flatMap]
      exact ⟨β, hβ, by simpa [LftVar.freeLifetimes] using hx⟩
  | cons _ _ _ υs _ ihυ =>
      intro h
      simp only [Value.lifetimes] at h
      simp only [Value.killOutside, hlist υs ihυ h]
  | fnPtr _ C τs τ ihs ih =>
      intro h
      simp only [Value.lifetimes, Finset.mem_union] at h
      simp only [Value.killOutside, LftVarConstraint.mapFree_endLft_eq_self
          (fun x hx => h x (Or.inl (Or.inl hx))),
        hlist τs ihs (fun x hx => h x (Or.inl (Or.inr hx))), ih (fun x hx => h x (Or.inr hx))]
  | ifThenElse _ _ _ ih₀ ih₁ =>
      intro h
      simp only [Value.lifetimes, Finset.mem_union] at h
      simp only [Value.killOutside, ih₀ (fun x hx => h x (Or.inl hx)),
        ih₁ (fun x hx => h x (Or.inr hx))]

/-- `killOutside` is the identity on a type all of whose lifetimes are live. -/
private theorem Value.killOutside_eq_self {Γ' : LftCtx} {τ : Value}
    (h : Value.AllValidLifetimes Γ' τ) :
    τ.killOutside Γ' = τ :=
  Value.killOutside_eq_self_of_lifetimes τ (Value.lifetimes_allLive h)


/-! ### The lifetime judgements survive -/

/-- `killOutside Γ'` is the identity on a type whose lifetimes are valid in `Γ'`. -/
theorem Value.killOutside_eq_of_valid {Γ' : LftCtx} {τ : Value}
    (h : Value.AllValidLifetimes Γ' τ) :
    τ.killOutside Γ' = τ :=
  Value.killOutside_eq_self h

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
    LftCtx.UpClosed (Γ.killSet Alpha) Γ :=
  fun α β hα hmem => hwf α β hα (.assum (Finset.mem_filter.mp hmem).1)

private theorem LftCtx.endLft_some_of_live {Γ' : LftCtx} {α : Lifetime}
    (h : LftLive Γ' α) : Γ'.endLft (some α) = some α :=
  LftCtx.endLft_eq_self (α := some α) (LftLiveOpt_some.mpr h)

private theorem LftCtx.endLft_some_of_not_live {Γ' : LftCtx} {α : Lifetime}
    (h : ¬ LftLive Γ' α) : Γ'.endLft (some α) = none := by
  simp only [LftCtx.endLft, if_pos (LftDead.mem rfl h)]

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
        exact .deadLe (.empty rfl)
  | trans h₁ h₂ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd =>
      apply LftLe.deadLe
      cases hd with
      | @mem α hdeq hnot =>
          subst hdeq
          by_cases hα : LftLive Γ' α
          · rw [LftCtx.endLft_some_of_live hα]; exact .mem rfl hnot
          · rw [LftCtx.endLft_some_of_not_live hα]; exact (.empty rfl)
      | empty hdeq =>
          subst hdeq
          rw [LftCtx.endLft_none]; exact (.empty rfl)

private theorem LftDead.killOutside {Γ Γ' : LftCtx} (hclosed : LftCtx.UpClosed Γ Γ')
    {a : Option Lifetime} (h : LftDead Γ a) : LftDead Γ (Γ'.endLft a) :=
  .leDead (.empty rfl) (LftCtx.endLft_none (Γ := Γ') ▸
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

private theorem Value.shape_killOutside (Γ' : LftCtx) :
    ∀ τ : Value, (τ.killOutside Γ').shape = τ.shape := by
  intro τ
  induction τ using Value.induct with
  | resLoan _ _ _ _ _ _ ihc _ => simp only [Value.killOutside, Value.shape, ihc]
  | resBorrow _ _ _ _ ihp ihf => simp only [Value.killOutside, Value.shape, ihp, ihf]
  | lit _ => simp only [Value.killOutside, Value.shape]
  | var _ => simp only [Value.killOutside, Value.shape]
  | tuple τs ih =>
      simp only [Value.killOutside, Value.shape, List.map_map]
      congr 1
      exact List.map_congr_left (fun τ hτ => ih τ hτ)
  | mutBorrow _ _ _ ihp ihc =>
      simp only [Value.killOutside, Value.shape, ihp, ihc]
  | shrBorrow _ _ ih => simp only [Value.killOutside, Value.shape, ih]
  | mutLoan _ _ ih => simp only [Value.killOutside, Value.shape, ih]
  | shrLoan _ _ ih => simp only [Value.killOutside, Value.shape, ih]
  | box _ ih => simp only [Value.killOutside, Value.shape, ih]
  | adt _ _ τs ih =>
      simp only [Value.killOutside, Value.shape, List.map_map]
      congr 1
      exact List.map_congr_left (fun τ hτ => ih τ hτ)
  | cons _ _ τs υs ihτ ihυ => simp only [Value.killOutside, Value.shape]
  | bot _ _ => simp only [Value.killOutside, Value.shape]
  | fnPtr _ _ τs τ ihs ih =>
      simp only [Value.killOutside, Value.shape, List.map_map, ih]
      congr 1
      exact List.map_congr_left (fun τ hτ => ihs τ hτ)
  | symbolic s l => simp only [Value.killOutside]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [Value.killOutside, Value.shape, ih₀]



/-- The lifetime map applied by `killOutside`. Proof-only. -/
noncomputable def LftCtx.killFree (Γ' : LftCtx) (a : Option Lifetime) : Option Lifetime :=
  Γ'.endLft a

private theorem LftCtx.killOpt_eq_mapFree (Γ' : LftCtx) (x : Option LftVar) :
    Γ'.killOpt x = LftVar.mapFree Γ'.killFree x := rfl

/-- `killOutside` is a lifetime map outside the layout annotations. -/
theorem Value.killOutside_eq_mapOptLifetimesNoLayout (Γ' : LftCtx) (τ : Value) :
    τ.killOutside Γ' = τ.mapOptLifetimesNoLayout Γ'.killFree := by
  have hk := LftCtx.killOpt_eq_mapFree Γ'
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, τ.killOutside Γ' =
      τ.mapOptLifetimesNoLayout Γ'.killFree) →
      τs.map (Value.killOutside Γ') = τs.map (Value.mapOptLifetimesNoLayout Γ'.killFree) :=
    fun τs ih => List.map_congr_left ih
  induction τ using Value.induct with
  | lit _ | var _ | symbolic _ _ => simp only [Value.killOutside, Value.mapOptLifetimesNoLayout]
  | bot _ _ => simp only [Value.killOutside, Value.mapOptLifetimesNoLayout]
  | tuple τs ih =>
      simp only [Value.killOutside, Value.mapOptLifetimesNoLayout, hlist τs ih]
  | mutBorrow α p c ihp ihc =>
      simp only [Value.killOutside, Value.mapOptLifetimesNoLayout, hk, ihp, ihc]
  | shrBorrow α τ ih => simp only [Value.killOutside, Value.mapOptLifetimesNoLayout, hk, ih]
  | mutLoan α τ ih => simp only [Value.killOutside, Value.mapOptLifetimesNoLayout, hk, ih]
  | shrLoan α τ ih => simp only [Value.killOutside, Value.mapOptLifetimesNoLayout, hk, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.killOutside, Value.mapOptLifetimesNoLayout, hk, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf =>
      simp only [Value.killOutside, Value.mapOptLifetimesNoLayout, hk, ihp, ihf]
  | box τ ih => simp only [Value.killOutside, Value.mapOptLifetimesNoLayout, ih]
  | adt T αs τs ih =>
      simp only [Value.killOutside, Value.mapOptLifetimesNoLayout, hlist τs ih]
      rfl
  | cons T n τs υs _ ihυ =>
      simp only [Value.killOutside, Value.mapOptLifetimesNoLayout, hlist υs ihυ]
  | fnPtr n C τs τ ihs ih =>
      simp only [Value.killOutside, Value.mapOptLifetimesNoLayout, hlist τs ihs, ih]
      rfl
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.killOutside, Value.mapOptLifetimesNoLayout, ih₀, ih₁]

/-- Well-formedness survives `killOutside`: the only lifetime-sensitive parts of
    `Value.WellFormed` are its `Compat` premises, and those are shape-based. -/
theorem Value.wellFormedL_killOutside {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ' : LftCtx} :
    ∀ {τ : Value}, τ.WellFormedL D Δ → τ.Closed → (τ.killOutside Γ').WellFormedL D Δ := by
  intro τ h hc
  rw [Value.killOutside_eq_mapOptLifetimesNoLayout]
  exact (Value.WellFormedL.mapOptLifetimesNoLayout_iff hD _ τ hc).mpr h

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
def KillRel (Γ' : LftCtx) : Value → Value → Prop
  | .lit a, .lit b => a = b
  | .var a, .var b => a = b
  | .tuple as, .tuple bs => KillRels Γ' as bs
  | .mutBorrow α a b, .mutBorrow β c d =>
      β = Γ'.killOpt α ∧ KillRel Γ' a c ∧ KillRel Γ' b d
  | .shrBorrow α a, .shrBorrow β b => β = Γ'.killOpt α ∧ KillRel Γ' a b
  | .mutLoan α a, .mutLoan β b => β = Γ'.killOpt α ∧ KillRel Γ' a b
  | .shrLoan α a, .shrLoan β b => β = Γ'.killOpt α ∧ KillRel Γ' a b
  | .resLoan α p c β f, .resLoan α' p' c' β' f' =>
      α' = Γ'.killOpt α ∧ β' = Γ'.killOpt β ∧
        KillRel Γ' p p' ∧ KillRel Γ' c c' ∧ KillRel Γ' f f'
  | .resBorrow α p β f, .resBorrow α' p' β' f' =>
      α' = Γ'.killOpt α ∧ β' = Γ'.killOpt β ∧ KillRel Γ' p p' ∧ KillRel Γ' f f'
  | .box a, .box b => KillRel Γ' a b
  | .adt T αs as, .adt U βs bs =>
      T = U ∧ βs = αs.map Γ'.killOpt ∧ KillRels Γ' as bs
  | .cons T n as us, .cons U m bs vs =>
      T = U ∧ n = m ∧ as.map Value.shape = bs.map Value.shape ∧
        KillRels Γ' us vs
  | .bot a, .bot b => a.shape = b.shape
  | .fnPtr n C as a, .fnPtr m C' bs b =>
      n = m ∧ C' = LftVarConstraint.mapFree (LftCtx.endLft Γ') C ∧ KillRels Γ' as bs ∧
        KillRel Γ' a b
  | .symbolic s l, .symbolic s' l' => s = s' ∧ l = l'
  | .ifThenElse s a b, .ifThenElse s' c d =>
      s = s' ∧ KillRel Γ' a c ∧ KillRel Γ' b d
  | _, _ => False

/-- The pointwise extension of `KillRel` to lists. -/
def KillRels (Γ' : LftCtx) : List Value → List Value → Prop
  | [], [] => True
  | a :: as, b :: bs => KillRel Γ' a b ∧ KillRels Γ' as bs
  | _, _ => False
end

mutual
/-- `killOutside` produces a related type. -/
theorem KillRel.killOutside (Γ' : LftCtx) :
    ∀ a : Value, KillRel Γ' a (a.killOutside Γ')
  | .resLoan _ p c _ f => by
      simp only [Value.killOutside]
      exact ⟨rfl, rfl, KillRel.killOutside Γ' p, KillRel.killOutside Γ' c,
        KillRel.killOutside Γ' f⟩
  | .resBorrow _ p _ f => by
      simp only [Value.killOutside]
      exact ⟨rfl, rfl, KillRel.killOutside Γ' p, KillRel.killOutside Γ' f⟩
  | .lit _ => by simp only [Value.killOutside]; show _ = _; rfl
  | .var _ => by simp only [Value.killOutside]; show _ = _; rfl
  | .tuple as => by
      simp only [Value.killOutside]
      show KillRels Γ' as _
      exact KillRels.killOutside Γ' as
  | .mutBorrow _ a b => by
      simp only [Value.killOutside]
      exact ⟨rfl, KillRel.killOutside Γ' a, KillRel.killOutside Γ' b⟩
  | .shrBorrow _ a => by
      simp only [Value.killOutside]; exact ⟨rfl, KillRel.killOutside Γ' a⟩
  | .mutLoan _ a => by
      simp only [Value.killOutside]; exact ⟨rfl, KillRel.killOutside Γ' a⟩
  | .shrLoan _ a => by
      simp only [Value.killOutside]; exact ⟨rfl, KillRel.killOutside Γ' a⟩
  | .box a => by
      simp only [Value.killOutside]
      show KillRel Γ' a _
      exact KillRel.killOutside Γ' a
  | .adt _ _ as => by
      simp only [Value.killOutside]
      exact ⟨rfl, rfl, KillRels.killOutside Γ' as⟩
  | .cons _ _ as us => by
      simp only [Value.killOutside]
      exact ⟨rfl, rfl, rfl, KillRels.killOutside Γ' us⟩
  | .bot _ => by simp only [Value.killOutside]; show _ = _; rfl
  | .fnPtr _ _ as a => by
      simp only [Value.killOutside]
      exact ⟨rfl, rfl, KillRels.killOutside Γ' as, KillRel.killOutside Γ' a⟩
  | .symbolic _ _ => by simp [Value.killOutside, KillRel]
  | .ifThenElse s a b => by
      simp only [Value.killOutside]
      exact ⟨rfl, KillRel.killOutside Γ' a, KillRel.killOutside Γ' b⟩

private theorem KillRels.killOutside (Γ' : LftCtx) :
    ∀ as : List Value, KillRels Γ' as (Values.killOutside Γ' as)
  | [] => trivial
  | a :: as => by
      simp only [Values.killOutside, List.map_cons]
      exact ⟨KillRel.killOutside Γ' a, KillRels.killOutside Γ' as⟩
end




private theorem KillRels.of_forall {Γ' : LftCtx} :
    ∀ {as : List Value}, (∀ a ∈ as, KillRel Γ' a a) → KillRels Γ' as as
  | [], _ => trivial
  | a :: as, h => ⟨h a (by simp), KillRels.of_forall (fun b hb => h b (by simp [hb]))⟩

/-- A type all of whose free lifetimes are live is related to itself. Unlike `KillRel.of_allLive`,
    this needs no local closure: `killOpt` never touches a bound lifetime. -/
theorem KillRel.of_lifetimes_live {Γ' : LftCtx} :
    ∀ (a : Value), (∀ x ∈ a.lifetimes, LftLive Γ' x) →
      KillRel Γ' a a := by
  have hopt : ∀ {α : Option LftVar} {S : Finset Lifetime},
      (∀ x ∈ S, LftLive Γ' x) → LftVar.freeLifetimes α ⊆ S → α = Γ'.killOpt α :=
    fun h hs => (LftCtx.killOpt_eq_self_of_free (fun x hx => h x (hs hx))).symm
  intro a
  induction a using Value.induct with
  | lit _ => intro _; show _ = _; rfl
  | var _ => intro _; show _ = _; rfl
  | bot _ _ => intro _; show _ = _; rfl
  | symbolic _ _ => intro _; exact ⟨rfl, rfl⟩
  | tuple τs ih =>
      intro h
      show KillRels Γ' τs τs
      refine KillRels.of_forall (fun w hw => ih w hw (fun x hx => h x ?_))
      simpa only [Value.lifetimes] using Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨_, hw, hx⟩)
  | mutBorrow _ _ _ ihp ihc =>
      intro h
      refine ⟨hopt h (fun x hx => ?_), ihp (fun x hx => h x ?_),
        ihc (fun x hx => h x ?_)⟩
      · simp [Value.lifetimes, hx]
      · simp [Value.lifetimes, hx]
      · simp [Value.lifetimes, hx]
  | shrBorrow _ _ ih =>
      intro h
      exact ⟨hopt h (fun x hx => by simp [Value.lifetimes, hx]),
        ih (fun x hx => h x (by simp [Value.lifetimes, hx]))⟩
  | mutLoan _ _ ih =>
      intro h
      exact ⟨hopt h (fun x hx => by simp [Value.lifetimes, hx]),
        ih (fun x hx => h x (by simp [Value.lifetimes, hx]))⟩
  | shrLoan _ _ ih =>
      intro h
      exact ⟨hopt h (fun x hx => by simp [Value.lifetimes, hx]),
        ih (fun x hx => h x (by simp [Value.lifetimes, hx]))⟩
  | resLoan _ _ _ _ _ ihp ihc ihf =>
      intro h
      exact ⟨hopt h (fun x hx => by simp [Value.lifetimes, hx]),
        hopt h (fun x hx => by simp [Value.lifetimes, hx]),
        ihp (fun x hx => h x (by simp [Value.lifetimes, hx])),
        ihc (fun x hx => h x (by simp [Value.lifetimes, hx])),
        ihf (fun x hx => h x (by simp [Value.lifetimes, hx]))⟩
  | resBorrow _ _ _ _ ihp ihf =>
      intro h
      exact ⟨hopt h (fun x hx => by simp [Value.lifetimes, hx]),
        hopt h (fun x hx => by simp [Value.lifetimes, hx]),
        ihp (fun x hx => h x (by simp [Value.lifetimes, hx])),
        ihf (fun x hx => h x (by simp [Value.lifetimes, hx]))⟩
  | box _ ih =>
      intro h
      show KillRel Γ' _ _
      exact ih (fun x hx => h x (by simpa [Value.lifetimes] using hx))
  | adt _ αs τs ih =>
      intro h
      refine ⟨rfl, ?_, KillRels.of_forall (fun w hw => ih w hw (fun x hx => h x ?_))⟩
      · refine (List.map_congr_left (fun β hβ => ?_)).trans (List.map_id αs) |>.symm
        refine LftCtx.killOpt_eq_self_of_free (fun x hx => h x ?_)
        simp only [Value.lifetimes]
        refine Finset.mem_union_left _ ?_
        simp only [List.mem_toFinset, List.mem_flatMap]
        exact ⟨β, hβ, by simpa [LftVar.freeLifetimes] using hx⟩
      · simp only [Value.lifetimes]
        exact Finset.mem_union_right _
          (Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨_, hw, hx⟩))
  | cons _ _ _ υs _ ihυ =>
      intro h
      refine ⟨rfl, rfl, rfl,
        KillRels.of_forall (fun w hw => ihυ w hw (fun x hx => h x ?_))⟩
      simpa only [Value.lifetimes] using Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨_, hw, hx⟩)
  | fnPtr _ C τs τ ihs ih =>
      intro h
      refine ⟨rfl, (LftVarConstraint.mapFree_endLft_eq_self (fun x hx => h x ?_)).symm,
        KillRels.of_forall (fun w hw => ihs w hw (fun x hx => h x ?_)),
        ih (fun x hx => h x ?_)⟩
      · simp only [Value.lifetimes]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
      · simp only [Value.lifetimes]
        exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨_, hw, hx⟩)))
      · simp only [Value.lifetimes]
        exact Finset.mem_union_right _ hx
  | ifThenElse _ _ _ ih₀ ih₁ =>
      intro h
      exact ⟨rfl, ih₀ (fun x hx => h x (by simp [Value.lifetimes, hx])),
        ih₁ (fun x hx => h x (by simp [Value.lifetimes, hx]))⟩

/-- A type all of whose lifetimes are already live is related to itself. -/
theorem KillRel.of_allLive {Γ' : LftCtx} :
    ∀ {a : Value}, Value.AllValidLifetimes Γ' a →
      KillRel Γ' a a := fun h =>
  KillRel.of_lifetimes_live _ (Value.lifetimes_allLive h)

private theorem KillRels.of_allLive {Γ' : LftCtx} :
    ∀ {as : List Value}, Values.AllValidLifetimes Γ' as →
      KillRels Γ' as as := fun h =>
  KillRels.of_forall fun a ha => KillRel.of_allLive (Values.allValidLifetimes_iff.mp h a ha)

mutual
/-- Related types have the same shape. -/
private theorem KillRel.shape {Γ' : LftCtx} :
    ∀ {a b : Value}, KillRel Γ' a b → a.shape = b.shape := by
  intro a b h
  match a, b with
  | .resLoan _ _ _ _ _, .resLoan _ _ _ _ _ =>
      simp only [Value.shape, KillRel.shape h.2.2.2.1]
  | .resBorrow _ _ _ _, .resBorrow _ _ _ _ =>
      simp only [Value.shape, KillRel.shape h.2.2.1, KillRel.shape h.2.2.2]
  | .lit _, .lit _ => simp only [KillRel] at h; subst h; rfl
  | .symbolic _ _, .symbolic _ _ =>
      obtain ⟨hs, hl⟩ := h
      subst hs; subst hl
      rfl
  | .ifThenElse _ _ _, .ifThenElse _ _ _ =>
      simpa only [Value.shape] using KillRel.shape h.2.1
  | .var _, .var _ => simp only [KillRel] at h; subst h; rfl
  | .tuple _, .tuple _ =>
      simp only [KillRel] at h
      simp only [Value.shape]
      exact congrArg Shape.tuple (KillRels.shape h)
  | .mutBorrow _ _ _, .mutBorrow _ _ _ =>
      simp only [KillRel] at h
      simp only [Value.shape, KillRel.shape h.2.1, KillRel.shape h.2.2]
  | .shrBorrow _ _, .shrBorrow _ _ =>
      simp only [KillRel] at h
      simp only [Value.shape, KillRel.shape h.2]
  | .mutLoan _ _, .mutLoan _ _ =>
      simp only [KillRel] at h
      simp only [Value.shape, KillRel.shape h.2]
  | .shrLoan _ _, .shrLoan _ _ =>
      simp only [KillRel] at h
      simp only [Value.shape, KillRel.shape h.2]
  | .box _, .box _ =>
      simp only [KillRel] at h
      simp only [Value.shape, KillRel.shape h]
  | .adt _ _ _, .adt _ _ _ =>
      simp only [KillRel] at h
      obtain ⟨hT, _, h₀⟩ := h
      subst hT
      simp only [Value.shape]
      exact congrArg _ (KillRels.shape h₀)
  | .cons _ _ _ _, .cons _ _ _ _ =>
      simp only [KillRel] at h
      obtain ⟨hT, _, h₀, _⟩ := h
      subst hT
      simp only [Value.shape]
      exact congrArg _ h₀
  | .bot _, .bot _ =>
      simp only [KillRel] at h
      simpa only [Value.shape] using h
  | .fnPtr _ _ _ _, .fnPtr _ _ _ _ =>
      simp only [KillRel] at h
      simp only [Value.shape, KillRels.shape h.2.2.1, KillRel.shape h.2.2.2]

private theorem KillRels.shape {Γ' : LftCtx} : ∀ {as bs : List Value},
    KillRels Γ' as bs → as.map Value.shape = bs.map Value.shape := by
  intro as bs h
  match as, bs with
  | [], [] => rfl
  | _ :: _, _ :: _ =>
      simp only [KillRels] at h
      simp only [List.map_cons, KillRel.shape h.1, KillRels.shape h.2]
end

theorem KillRels.length {Γ' : LftCtx} {as bs : List Value}
    (h : KillRels Γ' as bs) : as.length = bs.length :=
  Values.shape_map_length (KillRels.shape h)

theorem KillRels.get {Γ' : LftCtx} {as bs : List Value} (h : KillRels Γ' as bs)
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

/-- Related types are compatible.

    Stated with well-formedness because `Compat` has no congruence rule relating
    two constructor applications directly (only `Compat-Cons-Adt`, which needs
    the constructor index and the field arities); `Compat.ofShape` covers every
    head uniformly instead, and `KillRel` preserves shapes. -/
theorem KillRel.toCompat {D : DeclCtx} {Δ : TyVarCtx} {Γ' : LftCtx}
    {a b : Value} (hwa : a.WellFormedL D Δ) (hwb : b.WellFormedL D Δ)
    (hca : a.Closed) (hcb : b.Closed)
    (h : KillRel Γ' a b) : Compat D a b :=
  Compat.ofShapeRec hwa hwb hca hcb h.shape

/-- Transport a `Compat` along `KillRel` on both sides. -/
theorem Compat.killRel {D : DeclCtx} {Δ : TyVarCtx} {Γ' : LftCtx}
    {a b a' b' : Value} (hwa : a.WellFormedL D Δ) (hwb : b.WellFormedL D Δ)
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
