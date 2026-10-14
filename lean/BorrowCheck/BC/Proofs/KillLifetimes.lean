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
public import BorrowCheck.BC.Proofs.SubtypeH

@[expose] public section

namespace BorrowCheck.BC

open scoped Classical

/-! ### Nullifying lifetimes -/

/-- `Γ'.killOpt α?` keeps `α?` when it is live in `Γ'` (or bound) and returns
    the empty lifetime otherwise: it is `endLifetime Γ'`, so that `KillRel`
    mirrors `Value.EndLifetimes` (see `LLBCA/Proofs/Sim/Environment/KillRelEnding`). -/
noncomputable def LftCtx.killOpt (Γ' : LftCtx) (α : Option LftVar) : Option LftVar :=
  endLifetime Γ' α

@[simp] theorem LftCtx.killOpt_none (Γ' : LftCtx) : Γ'.killOpt none = none :=
  endLifetime_none Γ'

@[simp] theorem LftCtx.killOpt_bound (Γ' : LftCtx) (b : BoundLft) :
    Γ'.killOpt (some (.bound b)) = some (.bound b) :=
  endLifetime_bound Γ' b

private theorem LftCtx.killOpt_some_of_live {Γ' : LftCtx} {α : Lifetime}
    (h : LftLive Γ' α) : Γ'.killOpt (some (.free α)) = some (.free α) :=
  endLifetime_eq_self h

private theorem LftCtx.killOpt_some_of_not_live {Γ' : LftCtx} {α : Lifetime}
    (h : ¬ LftLive Γ' α) : Γ'.killOpt (some (.free α)) = none := by
  simp only [LftCtx.killOpt, endLifetime, if_pos (LftDead.mem h)]

/-- `killOpt` is the identity on a valid lifetime. -/
private theorem LftCtx.killOpt_eq_self {Γ' : LftCtx} {α : Option LftVar} {A : List Nat}
    (h : LftValidOrBound Γ' α A) : Γ'.killOpt α = α :=
  endLifetime_eq_self_of_validOrBound h

/-- `killOpt` is the identity on a list of valid lifetimes. -/
private theorem LftCtx.map_killOpt_eq_self {Γ' : LftCtx} {αs : List (Option LftVar)}
    {A : List Nat} (h : ∀ α ∈ αs, LftValidOrBound Γ' α A) : αs.map Γ'.killOpt = αs := by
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
      .fnPtr n (endConstraints Γ' C) (τs.map (Value.killOutside Γ')) (τ.killOutside Γ')
  | .symbolic s l => .symbolic s l
  | .ifThenElse s τ₀ τ₁ => .ifThenElse s (τ₀.killOutside Γ') (τ₁.killOutside Γ')

/-- The pointwise action of `killOutside` on a list. -/
noncomputable abbrev Values.killOutside (Γ' : LftCtx) (τs : List Value) :
    List Value :=
  τs.map (Value.killOutside Γ')

mutual
/-- `killOutside` is the identity on a type all of whose lifetimes are live. -/
private theorem Value.killOutside_eq_self {Γ' : LftCtx} {τ : Value} {A : List Nat}
    (h : Value.AllValidLifetimes Γ' τ A) :
    τ.killOutside Γ' = τ := by
  match τ with
  | .resLoan α τ_p τ_c β τ_f =>
      simp only [Value.AllValidLifetimes] at h
      simp only [Value.killOutside, LftCtx.killOpt_eq_self h.1,
        LftCtx.killOpt_eq_self h.2.1, Value.killOutside_eq_self h.2.2.1,
        Value.killOutside_eq_self h.2.2.2.1,
        Value.killOutside_eq_self h.2.2.2.2]
  | .resBorrow α τ_p β τ_f =>
      simp only [Value.AllValidLifetimes] at h
      simp only [Value.killOutside, LftCtx.killOpt_eq_self h.1,
        LftCtx.killOpt_eq_self h.2.1, Value.killOutside_eq_self h.2.2.1,
        Value.killOutside_eq_self h.2.2.2]
  | .lit _ => simp only [Value.killOutside]
  | .var _ => simp only [Value.killOutside]
  | .tuple τs =>
      simp only [Value.AllValidLifetimes] at h
      simp only [Value.killOutside, Values.killOutside_eq_self h]
  | .mutBorrow α τ_p τ_c =>
      simp only [Value.AllValidLifetimes] at h
      simp only [Value.killOutside, LftCtx.killOpt_eq_self h.1,
        Value.killOutside_eq_self h.2.1, Value.killOutside_eq_self h.2.2]
  | .shrBorrow α τ =>
      simp only [Value.AllValidLifetimes] at h
      simp only [Value.killOutside, LftCtx.killOpt_eq_self h.1,
        Value.killOutside_eq_self h.2]
  | .mutLoan α τ =>
      simp only [Value.AllValidLifetimes] at h
      simp only [Value.killOutside, LftCtx.killOpt_eq_self h.1,
        Value.killOutside_eq_self h.2]
  | .shrLoan α τ =>
      simp only [Value.AllValidLifetimes] at h
      simp only [Value.killOutside, LftCtx.killOpt_eq_self h.1,
        Value.killOutside_eq_self h.2]
  | .box τ =>
      simp only [Value.AllValidLifetimes] at h
      simp only [Value.killOutside, Value.killOutside_eq_self h]
  | .adt T αs τs =>
      simp only [Value.AllValidLifetimes] at h
      simp only [Value.killOutside, Values.killOutside_eq_self h.2,
        LftCtx.map_killOpt_eq_self h.1]
  | .cons T n τs υs =>
      simp only [Value.AllValidLifetimes] at h
      simp only [Value.killOutside, Values.killOutside_eq_self h]
  | .bot _ => simp only [Value.killOutside]
  | .fnPtr n C τs τ =>
      simp only [Value.AllValidLifetimes] at h
      simp only [Value.killOutside, endConstraints_eq_self h.1,
        Values.killOutside_eq_self h.2.2.1, Value.killOutside_eq_self h.2.2.2]
  | .symbolic _ _ => simp only [Value.killOutside]
  | .ifThenElse s τ₀ τ₁ =>
      simp only [Value.AllValidLifetimes] at h
      simp only [Value.killOutside, Value.killOutside_eq_self h.1,
        Value.killOutside_eq_self h.2]

private theorem Values.killOutside_eq_self {Γ' : LftCtx} {τs : List Value} {A : List Nat}
    (h : Values.AllValidLifetimes Γ' τs A) :
    Values.killOutside Γ' τs = τs := by
  match τs with
  | [] => rfl
  | τ :: τs =>
      simp only [Values.AllValidLifetimes] at h
      simp only [Values.killOutside, List.map_cons] at *
      rw [Value.killOutside_eq_self h.1]
      congr 1
      exact Values.killOutside_eq_self h.2
end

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

private theorem LftLe.killOutside {Γ Γ' : LftCtx} (hclosed : LftCtx.UpClosed Γ Γ')
    {a b : Option LftVar} (h : LftLe Γ a b) :
    LftLe Γ (Γ'.killOpt a) (Γ'.killOpt b) := by
  induction h with
  | refl he => exact .refl (he ▸ rfl)
  | @assum α β hmem =>
      by_cases hα : LftLive Γ' α
      · have hβ : LftLive Γ' β := hclosed α β hα hmem
        rw [LftCtx.killOpt_some_of_live hα, LftCtx.killOpt_some_of_live hβ]
        exact .assum hmem
      · rw [LftCtx.killOpt_some_of_not_live hα]
        exact .deadLe .empty
  | trans h₁ h₂ ih₁ ih₂ => exact .trans ih₁ ih₂
  | deadLe hd =>
      apply LftLe.deadLe
      cases hd with
      | @mem α hnot =>
          by_cases hα : LftLive Γ' α
          · rw [LftCtx.killOpt_some_of_live hα]; exact .mem hnot
          · rw [LftCtx.killOpt_some_of_not_live hα]; exact .empty
      | empty => rw [LftCtx.killOpt_none]; exact .empty

private theorem LftDead.killOutside {Γ Γ' : LftCtx} (hclosed : LftCtx.UpClosed Γ Γ')
    {a : Option LftVar} (h : LftDead Γ a) : LftDead Γ (Γ'.killOpt a) :=
  .leDead .empty (LftCtx.killOpt_none (Γ' := Γ') ▸
    LftLe.killOutside hclosed (.deadLe h : LftLe Γ a none))

private theorem LftComp.killOutside {Γ Γ' : LftCtx} (hclosed : LftCtx.UpClosed Γ Γ')
    {q : Variance} {a b : Option LftVar} (h : LftComp Γ q a b) :
    LftComp Γ q (Γ'.killOpt a) (Γ'.killOpt b) := by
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

/-- Nullifying keeps a lifetime locally closed: it is kept or becomes `∅`. -/
private theorem LftVar.LC_killOpt {Γ' : LftCtx} {A : List Nat} {α : Option LftVar}
    (h : LftVar.LC A α) : LftVar.LC A (Γ'.killOpt α) := by
  simp only [LftCtx.killOpt, endLifetime]
  split
  · exact LftVar.LC_none A
  · exact h

/-- Local closure survives `killOutside`. -/
theorem Value.LC_killOutside (Γ' : LftCtx) :
    ∀ (τ : Value) {A : List Nat}, τ.LC A → (τ.killOutside Γ').LC A := by
  intro τ
  induction τ using Value.induct with
  | lit _ => intro A h; simpa only [Value.killOutside] using h
  | var _ => intro A h; simpa only [Value.killOutside] using h
  | tuple τs ih =>
      intro A h
      simp only [Value.LC, Value.killOutside, Values.LC_iff, List.mem_map] at h ⊢
      rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ (h τ hτ)
  | mutBorrow _ _ _ ihp ihc =>
      intro A h
      simp only [Value.LC, Value.killOutside] at h ⊢
      exact ⟨LftVar.LC_killOpt h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow _ _ ih =>
      intro A h
      simp only [Value.LC, Value.killOutside] at h ⊢
      exact ⟨LftVar.LC_killOpt h.1, ih h.2⟩
  | mutLoan _ _ ih =>
      intro A h
      simp only [Value.LC, Value.killOutside] at h ⊢
      exact ⟨LftVar.LC_killOpt h.1, ih h.2⟩
  | shrLoan _ _ ih =>
      intro A h
      simp only [Value.LC, Value.killOutside] at h ⊢
      exact ⟨LftVar.LC_killOpt h.1, ih h.2⟩
  | resLoan _ _ _ _ _ ihp ihc ihf =>
      intro A h
      simp only [Value.LC, Value.killOutside] at h ⊢
      exact ⟨LftVar.LC_killOpt h.1, ihp h.2.1, ihc h.2.2.1, LftVar.LC_killOpt h.2.2.2.1,
        ihf h.2.2.2.2⟩
  | resBorrow _ _ _ _ ihp ihf =>
      intro A h
      simp only [Value.LC, Value.killOutside] at h ⊢
      exact ⟨LftVar.LC_killOpt h.1, ihp h.2.1, LftVar.LC_killOpt h.2.2.1, ihf h.2.2.2⟩
  | box _ ih =>
      intro A h
      simp only [Value.LC, Value.killOutside] at h ⊢
      exact ih h
  | adt _ αs τs ih =>
      intro A h
      simp only [Value.LC, Value.killOutside, Values.LC_iff, List.mem_map] at h ⊢
      refine ⟨?_, ?_⟩
      · rintro _ ⟨α, hα, rfl⟩
        exact LftVar.LC_killOpt (h.1 α hα)
      · rintro _ ⟨τ, hτ, rfl⟩
        exact ih τ hτ (h.2 τ hτ)
  | cons _ _ τs υs _ ihυ =>
      intro A h
      simp only [Value.LC, Value.killOutside, Values.LC_iff, List.mem_map] at h ⊢
      refine ⟨h.1, ?_⟩
      rintro _ ⟨υ, hυ, rfl⟩
      exact ihυ υ hυ (h.2 υ hυ)
  | bot _ _ => intro A h; simpa only [Value.killOutside] using h
  | fnPtr _ C τs τ ihs ih =>
      intro A h
      simp only [Value.LC, Value.killOutside, Values.LC_iff, List.mem_map] at h ⊢
      refine ⟨endConstraints_LC h.1, ?_, ih h.2.2⟩
      rintro _ ⟨τ', hτ', rfl⟩
      exact ihs τ' hτ' (h.2.1 τ' hτ')
  | symbolic _ _ => intro A h; simpa only [Value.killOutside] using h
  | ifThenElse _ _ _ ih₀ ih₁ =>
      intro A h
      simp only [Value.LC, Value.killOutside] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩

/-- Well-formedness survives `killOutside`: the only lifetime-sensitive parts of
    `Value.WellFormed` are its `Compat` premises, and those are shape-based. -/
theorem Value.wellFormedRec_killOutside {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ' : LftCtx} :
    ∀ {τ : Value}, τ.WellFormedRec D Δ → (τ.killOutside Γ').WellFormedRec D Δ := by
  intro τ
  induction τ using Value.induct with
  | resLoan _ _ _ _ _ ihp ihc ihf =>
      intro h
      rw [Value.WellFormedRec.resLoan_iff] at h
      simp only [Value.killOutside, Value.WellFormedRec.resLoan_iff]
      refine ⟨?_, ?_, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
      · apply Compat.ofShapeRec (ihp h.2.2.1) (ihc h.2.2.2.1)
        rw [Value.shape_killOutside, Value.shape_killOutside]
        exact h.1.toShape
      · apply Compat.ofShapeRec (ihp h.2.2.1) (ihf h.2.2.2.2)
        rw [Value.shape_killOutside, Value.shape_killOutside]
        exact h.2.1.toShape
  | resBorrow _ _ _ _ ihp ihf =>
      intro h
      rw [Value.WellFormedRec.resBorrow_iff] at h
      simp only [Value.killOutside, Value.WellFormedRec.resBorrow_iff]
      refine ⟨?_, ihp h.2.1, ihf h.2.2⟩
      apply Compat.ofShapeRec (ihp h.2.1) (ihf h.2.2)
      rw [Value.shape_killOutside, Value.shape_killOutside]
      exact h.1.toShape
  | lit _ => intro h; simpa only [Value.killOutside] using h
  | symbolic s l => intro h; simp [Value.killOutside]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      rw [Value.WellFormedRec.ifThenElse_iff] at h
      simp only [Value.killOutside, Value.WellFormedRec.ifThenElse_iff]
      refine ⟨?_, ih₀ h.2.1, ih₁ h.2.2⟩
      apply Compat.ofShapeRec (ih₀ h.2.1) (ih₁ h.2.2)
      rw [Value.shape_killOutside, Value.shape_killOutside]
      exact h.1.toShape
  | var a =>
      intro h
      simpa only [Value.killOutside, Value.WellFormedRec.var_iff] using h
  | tuple τs ih =>
      intro h
      rw [Value.WellFormedRec.tuple_iff] at h
      simp only [Value.killOutside, Value.WellFormedRec.tuple_iff]
      intro w hw
      obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hw
      exact ih τ' hτ' (h τ' hτ')
  | fnPtr _ _ τs τ ihs ih =>
      intro h
      rw [Value.WellFormedRec.fnPtr_iff] at h
      simp only [Value.killOutside, Value.WellFormedRec.fnPtr_iff]
      refine ⟨fun w hw => ?_, ih h.2⟩
      obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hw
      exact ihs τ' hτ' (h.1 τ' hτ')
  | mutBorrow _ τ_p τ_c ihp ihc =>
      intro h
      rw [Value.WellFormedRec.mutBorrow_iff] at h
      simp only [Value.killOutside, Value.WellFormedRec.mutBorrow_iff]
      refine ⟨?_, ihp h.2.1, ihc h.2.2⟩
      refine Compat.ofShapeRec (ihp h.2.1) (ihc h.2.2) ?_
      rw [Value.shape_killOutside, Value.shape_killOutside]
      exact h.1.toShape
  | shrBorrow _ _ ih =>
      intro h
      rw [Value.WellFormedRec.shrBorrow_iff] at h
      simpa only [Value.killOutside, Value.WellFormedRec.shrBorrow_iff] using ih h
  | mutLoan _ _ ih =>
      intro h
      rw [Value.WellFormedRec.mutLoan_iff] at h
      simpa only [Value.killOutside, Value.WellFormedRec.mutLoan_iff] using ih h
  | shrLoan _ _ ih =>
      intro h
      rw [Value.WellFormedRec.shrLoan_iff] at h
      simpa only [Value.killOutside, Value.WellFormedRec.shrLoan_iff] using ih h
  | box _ ih =>
      intro h
      rw [Value.WellFormedRec.box_iff] at h
      simpa only [Value.killOutside, Value.WellFormedRec.box_iff] using ih h
  | adt T αs τs ih =>
      intro h
      rw [Value.WellFormedRec.adt_iff] at h
      simp only [Value.killOutside, Value.WellFormedRec.adt_iff]
      obtain ⟨T_d, hd, hlenα, hlenτ⟩ := h.1
      refine ⟨⟨T_d, hd, by simpa using hlenα, by simpa using hlenτ⟩, ?_⟩
      intro w hw
      obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hw
      exact ih τ' hτ' (h.2 τ' hτ')
  | cons T n τs υs ihτ ihυ =>
      intro h
      rw [Value.WellFormedRec.cons_iff] at h
      obtain ⟨hargs, ⟨T_d, hd, hlenτ, hn, hlen, hfields⟩, hυ⟩ := h
      have hadt : (Value.adt T (List.replicate T_d.lifetimes.length none) τs).WellFormedRec D Δ :=
        Value.WellFormedRec.adt_iff.mpr ⟨⟨T_d, hd, by simp, hlenτ⟩, hargs⟩
      simp only [Value.killOutside, Value.WellFormedRec.cons_iff]
      refine ⟨hargs, ⟨_, hd, hlenτ, hn, ?_, ?_⟩, ?_⟩
      · simpa only [List.length_map] using hlen
      · intro k hk hk'
        simp only [List.length_map] at hk'
        simp only [List.getElem_map]
        refine Compat.ofShapeRec
          (TypeDecl.fieldTypes_wellFormedRec hD hd hadt k hk)
          (ihυ _ (List.getElem_mem hk') (hυ _ (List.getElem_mem hk'))) ?_
        rw [Value.shape_killOutside]
        exact (hfields k hk (by omega)).toShape
      · intro w hw
        obtain ⟨υ, hυ', rfl⟩ := List.mem_map.mp hw
        exact ihυ υ hυ' (hυ υ hυ')
  | bot _ _ =>
      intro _
      simp only [Value.killOutside]
      assumption

/-- Well-formedness survives `killOutside`. -/
theorem Value.wellFormed_killOutside {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ' : LftCtx} {τ : Value} (h : τ.WellFormed D Δ) :
    (τ.killOutside Γ').WellFormed D Δ :=
  ⟨Value.LC_killOutside Γ' τ h.1, Value.wellFormedRec_killOutside hD h.2⟩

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
      n = m ∧ C' = endConstraints Γ' C ∧ KillRels Γ' as bs ∧ KillRel Γ' a b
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

mutual
/-- A type all of whose lifetimes are already live is related to itself. -/
theorem KillRel.of_allLive {Γ' : LftCtx} :
    ∀ {a : Value} {A : List Nat}, Value.AllValidLifetimes Γ' a A →
      KillRel Γ' a a := by
  intro a A h
  match a with
  | .resLoan α p c β f =>
      simp only [Value.AllValidLifetimes] at h
      exact ⟨(LftCtx.killOpt_eq_self h.1).symm, (LftCtx.killOpt_eq_self h.2.1).symm,
        KillRel.of_allLive h.2.2.1, KillRel.of_allLive h.2.2.2.1,
        KillRel.of_allLive h.2.2.2.2⟩
  | .resBorrow α p β f =>
      simp only [Value.AllValidLifetimes] at h
      exact ⟨(LftCtx.killOpt_eq_self h.1).symm, (LftCtx.killOpt_eq_self h.2.1).symm,
        KillRel.of_allLive h.2.2.1, KillRel.of_allLive h.2.2.2⟩
  | .lit _ => show _ = _; rfl
  | .var _ => show _ = _; rfl
  | .tuple as =>
      simp only [Value.AllValidLifetimes] at h
      show KillRels Γ' as as
      exact KillRels.of_allLive h
  | .mutBorrow α a b =>
      simp only [Value.AllValidLifetimes] at h
      exact ⟨(LftCtx.killOpt_eq_self h.1).symm, KillRel.of_allLive h.2.1,
        KillRel.of_allLive h.2.2⟩
  | .shrBorrow α a =>
      simp only [Value.AllValidLifetimes] at h
      exact ⟨(LftCtx.killOpt_eq_self h.1).symm, KillRel.of_allLive h.2⟩
  | .mutLoan α a =>
      simp only [Value.AllValidLifetimes] at h
      exact ⟨(LftCtx.killOpt_eq_self h.1).symm, KillRel.of_allLive h.2⟩
  | .shrLoan α a =>
      simp only [Value.AllValidLifetimes] at h
      exact ⟨(LftCtx.killOpt_eq_self h.1).symm, KillRel.of_allLive h.2⟩
  | .box a =>
      simp only [Value.AllValidLifetimes] at h
      show KillRel Γ' a a
      exact KillRel.of_allLive h
  | .adt _ αs as =>
      simp only [Value.AllValidLifetimes] at h
      exact ⟨rfl, (LftCtx.map_killOpt_eq_self h.1).symm,
        KillRels.of_allLive h.2⟩
  | .cons _ _ as us =>
      simp only [Value.AllValidLifetimes] at h
      exact ⟨rfl, rfl, rfl, KillRels.of_allLive h⟩
  | .bot _ => show _ = _; rfl
  | .fnPtr _ C as a =>
      simp only [Value.AllValidLifetimes] at h
      exact ⟨rfl, (endConstraints_eq_self h.1).symm, KillRels.of_allLive h.2.2.1,
        KillRel.of_allLive h.2.2.2⟩
  | .symbolic _ _ => exact ⟨rfl, rfl⟩
  | .ifThenElse s a b =>
      exact ⟨rfl, KillRel.of_allLive h.1, KillRel.of_allLive h.2⟩

private theorem KillRels.of_allLive {Γ' : LftCtx} :
    ∀ {as : List Value} {A : List Nat}, Values.AllValidLifetimes Γ' as A →
      KillRels Γ' as as := by
  intro as A h
  match as with
  | [] => trivial
  | a :: as =>
      simp only [Values.AllValidLifetimes] at h
      exact ⟨KillRel.of_allLive h.1,
        KillRels.of_allLive h.2⟩
end

mutual
/-- Everything in the image of `KillRel Γ'` of a locally closed type is `Γ'`-valid:
    free lifetimes are kept only when live, bound ones are closed by the stack. -/
theorem KillRel.allLive {Γ' : LftCtx} :
    ∀ {a b : Value} {A : List Nat}, KillRel Γ' a b → a.LC A →
      Value.AllValidLifetimes Γ' b A := by
  intro a b A h hlc
  match a, b with
  | .resLoan _ _ _ _ _, .resLoan _ _ _ _ _ =>
      obtain ⟨hα, hβ, hp, hc, hf⟩ := h
      subst hα; subst hβ
      exact ⟨endLifetime_valid Γ' _ hlc.1, endLifetime_valid Γ' _ hlc.2.2.2.1,
        KillRel.allLive hp hlc.2.1, KillRel.allLive hc hlc.2.2.1,
        KillRel.allLive hf hlc.2.2.2.2⟩
  | .resBorrow _ _ _ _, .resBorrow _ _ _ _ =>
      obtain ⟨hα, hβ, hp, hf⟩ := h
      subst hα; subst hβ
      exact ⟨endLifetime_valid Γ' _ hlc.1, endLifetime_valid Γ' _ hlc.2.2.1,
        KillRel.allLive hp hlc.2.1, KillRel.allLive hf hlc.2.2.2⟩
  | .lit _, .lit _ => simp only [Value.AllValidLifetimes]
  | .var _, .var _ => simp only [Value.AllValidLifetimes]
  | .tuple _, .tuple _ =>
      simp only [KillRel] at h
      simp only [Value.AllValidLifetimes]
      exact KillRels.allLive h hlc
  | .mutBorrow _ _ _, .mutBorrow _ _ _ =>
      simp only [KillRel] at h
      obtain ⟨hlft, h₀, h₁⟩ := h
      subst hlft
      exact ⟨endLifetime_valid Γ' _ hlc.1, KillRel.allLive h₀ hlc.2.1,
        KillRel.allLive h₁ hlc.2.2⟩
  | .shrBorrow _ _, .shrBorrow _ _ =>
      simp only [KillRel] at h
      obtain ⟨hlft, h₀⟩ := h
      subst hlft
      exact ⟨endLifetime_valid Γ' _ hlc.1, KillRel.allLive h₀ hlc.2⟩
  | .mutLoan _ _, .mutLoan _ _ =>
      simp only [KillRel] at h
      obtain ⟨hlft, h₀⟩ := h
      subst hlft
      exact ⟨endLifetime_valid Γ' _ hlc.1, KillRel.allLive h₀ hlc.2⟩
  | .shrLoan _ _, .shrLoan _ _ =>
      simp only [KillRel] at h
      obtain ⟨hlft, h₀⟩ := h
      subst hlft
      exact ⟨endLifetime_valid Γ' _ hlc.1, KillRel.allLive h₀ hlc.2⟩
  | .box _, .box _ =>
      simp only [KillRel] at h
      simp only [Value.AllValidLifetimes]
      exact KillRel.allLive h hlc
  | .adt _ _ _, .adt _ _ _ =>
      simp only [KillRel] at h
      obtain ⟨_, hlft, h₀⟩ := h
      subst hlft
      refine ⟨?_, KillRels.allLive h₀ hlc.2⟩
      intro α hα
      obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
      exact endLifetime_valid Γ' β (hlc.1 β hβ)
  | .cons _ _ _ _, .cons _ _ _ _ =>
      simp only [KillRel] at h
      exact KillRels.allLive h.2.2.2 hlc.2
  | .bot _, .bot _ => simp only [Value.AllValidLifetimes]
  | .fnPtr _ _ _ _, .fnPtr _ _ _ _ =>
      simp only [KillRel] at h
      obtain ⟨hn, hC, hs, h₀⟩ := h
      subst hn; subst hC
      exact ⟨endConstraints_live, endConstraints_LC hlc.1, KillRels.allLive hs hlc.2.1,
        KillRel.allLive h₀ hlc.2.2⟩
  | .symbolic _ _, .symbolic _ _ => trivial
  | .ifThenElse _ _ _, .ifThenElse _ _ _ =>
      exact ⟨KillRel.allLive h.2.1 hlc.1, KillRel.allLive h.2.2 hlc.2⟩

theorem KillRels.allLive {Γ' : LftCtx} :
    ∀ {as bs : List Value} {A : List Nat}, KillRels Γ' as bs → Values.LC A as →
      Values.AllValidLifetimes Γ' bs A := by
  intro as bs A h hlc
  match as, bs with
  | [], [] => trivial
  | _ :: _, _ :: _ =>
      simp only [KillRels] at h
      exact ⟨KillRel.allLive h.1 hlc.1, KillRels.allLive h.2 hlc.2⟩
end

mutual
/-- Variant of `KillRel.allLive` assuming validity (in any context) rather than
    local closure: validity at `A` closes every bound lifetime that the image
    inspects. -/
theorem KillRel.allLive_of_valid {Γ Γ' : LftCtx} :
    ∀ {a b : Value} {A : List Nat}, KillRel Γ' a b → a.AllValidLifetimes Γ A →
      Value.AllValidLifetimes Γ' b A := by
  intro a b A h hv
  match a, b with
  | .resLoan _ _ _ _ _, .resLoan _ _ _ _ _ =>
      obtain ⟨hα, hβ, hp, hc, hf⟩ := h
      subst hα; subst hβ
      exact ⟨endLifetime_valid Γ' _ hv.1.lc, endLifetime_valid Γ' _ hv.2.1.lc,
        KillRel.allLive_of_valid hp hv.2.2.1, KillRel.allLive_of_valid hc hv.2.2.2.1,
        KillRel.allLive_of_valid hf hv.2.2.2.2⟩
  | .resBorrow _ _ _ _, .resBorrow _ _ _ _ =>
      obtain ⟨hα, hβ, hp, hf⟩ := h
      subst hα; subst hβ
      exact ⟨endLifetime_valid Γ' _ hv.1.lc, endLifetime_valid Γ' _ hv.2.1.lc,
        KillRel.allLive_of_valid hp hv.2.2.1, KillRel.allLive_of_valid hf hv.2.2.2⟩
  | .lit _, .lit _ => simp only [Value.AllValidLifetimes]
  | .var _, .var _ => simp only [Value.AllValidLifetimes]
  | .tuple _, .tuple _ =>
      simp only [KillRel] at h
      simp only [Value.AllValidLifetimes]
      exact KillRels.allLive_of_valid h hv
  | .mutBorrow _ _ _, .mutBorrow _ _ _ =>
      simp only [KillRel] at h
      obtain ⟨hlft, h₀, h₁⟩ := h
      subst hlft
      exact ⟨endLifetime_valid Γ' _ hv.1.lc, KillRel.allLive_of_valid h₀ hv.2.1,
        KillRel.allLive_of_valid h₁ hv.2.2⟩
  | .shrBorrow _ _, .shrBorrow _ _ =>
      simp only [KillRel] at h
      obtain ⟨hlft, h₀⟩ := h
      subst hlft
      exact ⟨endLifetime_valid Γ' _ hv.1.lc, KillRel.allLive_of_valid h₀ hv.2⟩
  | .mutLoan _ _, .mutLoan _ _ =>
      simp only [KillRel] at h
      obtain ⟨hlft, h₀⟩ := h
      subst hlft
      exact ⟨endLifetime_valid Γ' _ hv.1.lc, KillRel.allLive_of_valid h₀ hv.2⟩
  | .shrLoan _ _, .shrLoan _ _ =>
      simp only [KillRel] at h
      obtain ⟨hlft, h₀⟩ := h
      subst hlft
      exact ⟨endLifetime_valid Γ' _ hv.1.lc, KillRel.allLive_of_valid h₀ hv.2⟩
  | .box _, .box _ =>
      simp only [KillRel] at h
      simp only [Value.AllValidLifetimes]
      exact KillRel.allLive_of_valid h hv
  | .adt _ _ _, .adt _ _ _ =>
      simp only [KillRel] at h
      obtain ⟨_, hlft, h₀⟩ := h
      subst hlft
      refine ⟨?_, KillRels.allLive_of_valid h₀ hv.2⟩
      intro α hα
      obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
      exact endLifetime_valid Γ' β (hv.1 β hβ).lc
  | .cons _ _ _ _, .cons _ _ _ _ =>
      simp only [KillRel] at h
      exact KillRels.allLive_of_valid h.2.2.2 hv
  | .bot _, .bot _ => simp only [Value.AllValidLifetimes]
  | .fnPtr _ _ _ _, .fnPtr _ _ _ _ =>
      simp only [KillRel] at h
      obtain ⟨hn, hC, hs, h₀⟩ := h
      subst hn; subst hC
      exact ⟨endConstraints_live, endConstraints_LC hv.2.1, KillRels.allLive_of_valid hs hv.2.2.1,
        KillRel.allLive_of_valid h₀ hv.2.2.2⟩
  | .symbolic _ _, .symbolic _ _ => trivial
  | .ifThenElse _ _ _, .ifThenElse _ _ _ =>
      exact ⟨KillRel.allLive_of_valid h.2.1 hv.1, KillRel.allLive_of_valid h.2.2 hv.2⟩

theorem KillRels.allLive_of_valid {Γ Γ' : LftCtx} :
    ∀ {as bs : List Value} {A : List Nat}, KillRels Γ' as bs →
      Values.AllValidLifetimes Γ as A → Values.AllValidLifetimes Γ' bs A := by
  intro as bs A h hv
  match as, bs with
  | [], [] => trivial
  | _ :: _, _ :: _ =>
      simp only [KillRels] at h
      exact ⟨KillRel.allLive_of_valid h.1 hv.1, KillRels.allLive_of_valid h.2 hv.2⟩
end

/-- `killOpt` is the identity on a lifetime whose free part is live. -/
private theorem LftCtx.killOpt_eq_self_of_free {Γ' : LftCtx} {α : Option LftVar}
    (h : ∀ x ∈ LftVar.freeLifetimes α, LftLive Γ' x) : Γ'.killOpt α = α := by
  rcases α with _ | (a | b)
  · exact LftCtx.killOpt_none Γ'
  · exact LftCtx.killOpt_some_of_live (h a (by simp [LftVar.freeLifetimes, LftVar.toFree?]))
  · exact LftCtx.killOpt_bound Γ' b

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
      refine ⟨rfl, (endConstraints_eq_self (fun x hx => h x ?_)).symm,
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
    {a b : Value} (hwa : a.WellFormedRec D Δ) (hwb : b.WellFormedRec D Δ)
    (h : KillRel Γ' a b) : Compat D a b :=
  Compat.ofShapeRec hwa hwb h.shape

/-- Transport a `Compat` along `KillRel` on both sides. -/
theorem Compat.killRel {D : DeclCtx} {Δ : TyVarCtx} {Γ' : LftCtx}
    {a b a' b' : Value} (hwa : a.WellFormedRec D Δ) (hwb : b.WellFormedRec D Δ)
    (hwa' : a'.WellFormedRec D Δ) (hwb' : b'.WellFormedRec D Δ)
    (hra : KillRel Γ' a a') (hrb : KillRel Γ' b b') (h : Compat D a b) :
    Compat D a' b' :=
  Compat.trans (Compat.symm (KillRel.toCompat hwa hwa' hra))
    (Compat.trans h (KillRel.toCompat hwb hwb' hrb))

/-! ### Nullified ADT lifetime arguments -/

/-- Nullifying a declaration's lifetime arguments commutes with looking one up. -/
private theorem TypeDecl.lftArg_killOpt {T_d : TypeDecl} {Γ' : LftCtx}
    {αs : List (Option LftVar)} (α : Lifetime) :
    T_d.lftArg (αs.map Γ'.killOpt) α = Γ'.killOpt (T_d.lftArg αs α) := by
  simp only [TypeDecl.lftArg]
  cases T_d.lifetimes.findIdx? (fun b => b.name = α) with
  | none => simp only [LftCtx.killOpt_none]
  | some i =>
      simp only [List.getElem?_map]
      cases hg : αs[i]? with
      | none => simp only [Option.map_none, Option.getD_none, LftCtx.killOpt_none]
      | some a => simp only [Option.map_some, Option.getD_some]

/-- `AdtLftForgettable` survives nullifying the lifetime arguments. -/
theorem AdtLftForgettable.killOutside {D : DeclCtx} {Γ Γ' : LftCtx} {T : String}
    (hclosed : LftCtx.UpClosed Γ Γ') {αs : List (Option LftVar)}
    (h : AdtLftForgettable D Γ T αs) :
    AdtLftForgettable D Γ T (αs.map Γ'.killOpt) := by
  obtain ⟨T_d, hd, αs', hlen, hcomp, hcons⟩ := h
  refine ⟨T_d, hd, αs'.map Γ'.killOpt,
    by simp only [List.length_map]; exact hlen, ?_, ?_⟩
  · intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    exact LftComp.killOutside hclosed (hcomp i hi)
  · intro c hc
    simp only [TypeDecl.lftArg_killOpt]
    exact LftLe.killOutside hclosed (hcons c hc)

end BorrowCheck.BC

end
