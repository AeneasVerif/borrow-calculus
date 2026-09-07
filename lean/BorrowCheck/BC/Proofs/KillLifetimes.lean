/-
  BorrowCheck.BC.Proofs.KillLifetimes — nullifying the lifetimes that a context
  does not keep live.

  `Subtype-Trans` introduces an intermediate type out of thin air. Anything the
  LLBCα transport builds from that intermediate inherits its lifetimes, and no
  caller can be asked to vouch for them: a caller only ever knows about the two
  *endpoints* of the derivation.

  The way out is to replace the intermediate by one that mentions no
  questionable lifetime at all. `Value.killOutside Γ'` rewrites every lifetime
  annotation that is not live in `Γ'` to the empty lifetime `none`, which is
  always live (`LftLiveOpt Γ' none = True`) and is the bottom of the lifetime
  order (`Lft-Empty-Dead` plus `Lft-Dead-Le`). The main results here are that
  every judgement BC subtyping depends on survives that rewriting, and that
  `SubtypeH` survives it *at the same size* — so a proof recursing on derivation
  size may substitute freely.

  Two side conditions are needed, both discharged trivially when `Γ'` keeps
  everything live:

  * `hclosed`: `Γ'`'s live set is upward closed along `Γ`'s lifetime order.
    This is what makes `Lft-Assum` survive — if the smaller lifetime is kept,
    the larger one must be kept too, or the constraint would be rewritten to
    `α ≤ ∅`, which only holds for dead `α`.
  * `hlive`: `Γ'` keeps every `Γ`-live lifetime. This is what makes the rules
    whose premise sits at `Γ.kill α` survive: when `α` is nullified,
    `Γ.kill none = Γ`, and re-entering the premise at the ambient context is
    legitimate exactly because `α` was already dead in `Γ`.
-/
module

public import Mathlib.Data.Finset.Image
public import BorrowCheck.BC.Proofs.SubtypeH
public import BorrowCheck.BC.Proofs.SubstDecl

@[expose] public section

namespace BorrowCheck.BC

open scoped Classical

/-! ### Nullifying lifetimes -/

/-- `Γ'.killOpt α?` keeps `α?` when it is live in `Γ'` and returns the empty
    lifetime otherwise. -/
noncomputable def LftCtx.killOpt (Γ' : LftCtx) : Option Lifetime → Option Lifetime
  | none => none
  | some α => if LftLive Γ' α then some α else none

@[simp] theorem LftCtx.killOpt_none (Γ' : LftCtx) : Γ'.killOpt none = none := rfl

private theorem LftCtx.killOpt_some_of_live {Γ' : LftCtx} {α : Lifetime}
    (h : LftLive Γ' α) : Γ'.killOpt (some α) = some α := by
  simp only [LftCtx.killOpt, if_pos h]

private theorem LftCtx.killOpt_some_of_not_live {Γ' : LftCtx} {α : Lifetime}
    (h : ¬ LftLive Γ' α) : Γ'.killOpt (some α) = none := by
  simp only [LftCtx.killOpt, if_neg h]

/-- The result of `killOpt` is always live. -/
private theorem LftCtx.killOpt_live (Γ' : LftCtx) (α : Option Lifetime) :
    LftLiveOpt Γ' (Γ'.killOpt α) := by
  cases α with
  | none => trivial
  | some a =>
      by_cases h : LftLive Γ' a
      · rw [LftCtx.killOpt_some_of_live h]; exact h
      · rw [LftCtx.killOpt_some_of_not_live h]; trivial

/-- `killOpt` is the identity on a live lifetime. -/
private theorem LftCtx.killOpt_eq_self {Γ' : LftCtx} {α : Option Lifetime}
    (h : LftLiveOpt Γ' α) : Γ'.killOpt α = α := by
  cases α with
  | none => rfl
  | some a => exact LftCtx.killOpt_some_of_live h

/-- `killOpt` is the identity on a list of live lifetimes. -/
private theorem LftCtx.map_killOpt_eq_self {Γ' : LftCtx} {αs : List (Option Lifetime)}
    (h : ∀ α ∈ αs, LftLiveOpt Γ' α) : αs.map Γ'.killOpt = αs := by
  induction αs with
  | nil => rfl
  | cons α αs ih =>
      rw [List.map_cons, LftCtx.killOpt_eq_self (h α (by simp)),
        ih (fun a ha => h a (by simp [ha]))]

/-- `σ_{Γ'}(τ)`: nullify every lifetime of `τ` that `Γ'` does not keep live. -/
noncomputable def Value.killOutside (Γ' : LftCtx) : Value → Value
  | .lit l => .lit l
  | .var a => .var a
  | .tuple τs => .tuple (τs.map (Value.killOutside Γ'))
  | .mutBorrow α τ_p τ_c =>
      .mutBorrow (Γ'.killOpt α) (τ_p.killOutside Γ') (τ_c.killOutside Γ')
  | .shrBorrow α τ => .shrBorrow (Γ'.killOpt α) (τ.killOutside Γ')
  | .mutLoan α τ => .mutLoan (Γ'.killOpt α) (τ.killOutside Γ')
  | .shrLoan α τ => .shrLoan (Γ'.killOpt α) (τ.killOutside Γ')
  | .box τ => .box (τ.killOutside Γ')
  | .adt T αs τs =>
      .adt T (αs.map Γ'.killOpt) (τs.map (Value.killOutside Γ'))
  | .cons T n αs τs υs =>
      .cons T n (αs.map Γ'.killOpt) (τs.map (Value.killOutside Γ'))
        (υs.map (Value.killOutside Γ'))
  /- A bottom is opaque: `Value.AllValidLifetimes` imposes nothing on the type it
     records, so recursing into it would break `killOutside_eq_self`. -/
  | .bot τ => .bot τ

/-- The pointwise action of `killOutside` on a list. -/
noncomputable abbrev Values.killOutside (Γ' : LftCtx) (τs : List Value) :
    List Value :=
  τs.map (Value.killOutside Γ')

mutual
/-- Everything `killOutside` produces is live. -/
private theorem Value.allLive_killOutside (Γ' : LftCtx) (τ : Value) :
    Value.AllValidLifetimes Γ' (τ.killOutside Γ') := by
  match τ with
  | .lit _ => simp only [Value.killOutside, Value.AllValidLifetimes]
  | .var _ => simp only [Value.killOutside, Value.AllValidLifetimes]
  | .tuple τs =>
      simp only [Value.killOutside, Value.AllValidLifetimes]
      exact Values.allLive_killOutside Γ' τs
  | .mutBorrow α τ_p τ_c =>
      simp only [Value.killOutside, Value.AllValidLifetimes]
      exact ⟨Γ'.killOpt_live α, Value.allLive_killOutside Γ' τ_p,
        Value.allLive_killOutside Γ' τ_c⟩
  | .shrBorrow α τ =>
      simp only [Value.killOutside, Value.AllValidLifetimes]
      exact ⟨Γ'.killOpt_live α, Value.allLive_killOutside Γ' τ⟩
  | .mutLoan α τ =>
      simp only [Value.killOutside, Value.AllValidLifetimes]
      exact ⟨Γ'.killOpt_live α, Value.allLive_killOutside Γ' τ⟩
  | .shrLoan α τ =>
      simp only [Value.killOutside, Value.AllValidLifetimes]
      exact ⟨Γ'.killOpt_live α, Value.allLive_killOutside Γ' τ⟩
  | .box τ =>
      simp only [Value.killOutside, Value.AllValidLifetimes]
      exact Value.allLive_killOutside Γ' τ
  | .adt T αs τs =>
      simp only [Value.killOutside, Value.AllValidLifetimes]
      refine ⟨?_, Values.allLive_killOutside Γ' τs⟩
      intro β hβ
      obtain ⟨α, _, rfl⟩ := List.mem_map.mp hβ
      exact Γ'.killOpt_live α
  | .cons T n αs τs υs =>
      simp only [Value.killOutside, Value.AllValidLifetimes]
      refine ⟨?_, Values.allLive_killOutside Γ' τs,
        Values.allLive_killOutside Γ' υs⟩
      intro β hβ
      obtain ⟨α, _, rfl⟩ := List.mem_map.mp hβ
      exact Γ'.killOpt_live α
  | .bot _ => simp only [Value.killOutside, Value.AllValidLifetimes]

private theorem Values.allLive_killOutside (Γ' : LftCtx) (τs : List Value) :
    Values.AllValidLifetimes Γ' (Values.killOutside Γ' τs) := by
  match τs with
  | [] => simp only [Values.killOutside, List.map_nil, Values.AllValidLifetimes]
  | τ :: τs =>
      simp only [Values.killOutside, List.map_cons, Values.AllValidLifetimes]
      exact ⟨Value.allLive_killOutside Γ' τ, Values.allLive_killOutside Γ' τs⟩
end

mutual
/-- `killOutside` is the identity on a type all of whose lifetimes are live. -/
private theorem Value.killOutside_eq_self {Γ' : LftCtx} {τ : Value}
    (h : Value.AllValidLifetimes Γ' τ) : τ.killOutside Γ' = τ := by
  match τ with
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
  | .cons T n αs τs υs =>
      simp only [Value.AllValidLifetimes] at h
      simp only [Value.killOutside, Values.killOutside_eq_self h.2.1,
        Values.killOutside_eq_self h.2.2,
        LftCtx.map_killOpt_eq_self h.1]
  | .bot _ => simp only [Value.killOutside]

private theorem Values.killOutside_eq_self {Γ' : LftCtx} {τs : List Value}
    (h : Values.AllValidLifetimes Γ' τs) : Values.killOutside Γ' τs = τs := by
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

/-- The intended instance: a well-formed context is constraint-upward-closed
    over any context it kills lifetimes from, since killing preserves
    constraints. -/
theorem LftCtx.UpClosed.killSet {Γ : LftCtx} (Alpha : Finset Lifetime)
    (hwf : ∀ α β : Lifetime, LftLive Γ α → LftLe Γ (some α) (some β) →
      LftLive Γ β) :
    LftCtx.UpClosed (Γ.killSet Alpha) Γ :=
  fun α β hα hmem => hwf α β hα (.assum hmem)

private theorem LftLe.killOutside {Γ Γ' : LftCtx} (hclosed : LftCtx.UpClosed Γ Γ')
    {a b : Option Lifetime} (h : LftLe Γ a b) :
    LftLe Γ (Γ'.killOpt a) (Γ'.killOpt b) := by
  refine LftLe.rec
    (motive_1 := fun a b _ => LftLe Γ (Γ'.killOpt a) (Γ'.killOpt b))
    (motive_2 := fun a _ => LftDead Γ (Γ'.killOpt a))
    ?refl ?assum ?trans ?deadLe ?mem ?empty ?leDead h
  case refl => intro _ _ he; exact .refl (he ▸ rfl)
  case assum =>
      intro α β hmem
      by_cases hα : LftLive Γ' α
      · have hβ : LftLive Γ' β := hclosed α β hα hmem
        rw [LftCtx.killOpt_some_of_live hα, LftCtx.killOpt_some_of_live hβ]
        exact .assum hmem
      · rw [LftCtx.killOpt_some_of_not_live hα]
        exact .deadLe .empty
  case trans => intro _ _ _ _ _ ih₀ ih₁; exact .trans ih₀ ih₁
  case deadLe => intro _ _ _ ih; exact .deadLe ih
  case mem =>
      intro α hnot
      by_cases hα : LftLive Γ' α
      · rw [LftCtx.killOpt_some_of_live hα]; exact .mem hnot
      · rw [LftCtx.killOpt_some_of_not_live hα]; exact .empty
  case empty => exact .empty
  case leDead => intro _ _ _ _ ih ihle; exact .leDead ih ihle

private theorem LftDead.killOutside {Γ Γ' : LftCtx} (hclosed : LftCtx.UpClosed Γ Γ')
    {a : Option Lifetime} (h : LftDead Γ a) : LftDead Γ (Γ'.killOpt a) := by
  refine LftDead.rec
    (motive_1 := fun a b _ => LftLe Γ (Γ'.killOpt a) (Γ'.killOpt b))
    (motive_2 := fun a _ => LftDead Γ (Γ'.killOpt a))
    ?refl ?assum ?trans ?deadLe ?mem ?empty ?leDead h
  case refl => intro _ _ he; exact .refl (he ▸ rfl)
  case assum =>
      intro α β hmem
      by_cases hα : LftLive Γ' α
      · have hβ : LftLive Γ' β := hclosed α β hα hmem
        rw [LftCtx.killOpt_some_of_live hα, LftCtx.killOpt_some_of_live hβ]
        exact .assum hmem
      · rw [LftCtx.killOpt_some_of_not_live hα]
        exact .deadLe .empty
  case trans => intro _ _ _ _ _ ih₀ ih₁; exact .trans ih₀ ih₁
  case deadLe => intro _ _ _ ih; exact .deadLe ih
  case mem =>
      intro α hnot
      by_cases hα : LftLive Γ' α
      · rw [LftCtx.killOpt_some_of_live hα]; exact .mem hnot
      · rw [LftCtx.killOpt_some_of_not_live hα]; exact .empty
  case empty => exact .empty
  case leDead => intro _ _ _ _ ih ihle; exact .leDead ih ihle

private theorem LftComp.killOutside {Γ Γ' : LftCtx} (hclosed : LftCtx.UpClosed Γ Γ')
    {q : Variance} {a b : Option Lifetime} (h : LftComp Γ q a b) :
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
  | cons _ _ _ τs _ ihτ _ =>
      simp only [Value.killOutside, Value.shape, List.map_map]
      congr 1
      exact List.map_congr_left (fun τ hτ => ihτ τ hτ)
  | bot _ _ => simp only [Value.killOutside, Value.shape]

/-- `killOutside` commutes with instantiating a declaration's binders **up to
    shape**.

    Not on the nose: `substDecl` descends into a `.bot` payload and `killOutside`
    deliberately does not, so the two disagree there. Shape is exactly the right
    granularity — it is what `Compat` sees, and it is blind to lifetimes while
    still descending into `.bot`. -/
private theorem Value.shape_substDecl_killOutside {Γ' : LftCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Value} :
    ∀ τ : Value,
      (τ.substDecl T_d (αs.map Γ'.killOpt)
        (τs.map (Value.killOutside Γ'))).shape =
        (τ.substDecl T_d αs τs).shape := by
  intro τ
  induction τ using Value.induct with
  | lit _ => simp only [Value.substDecl]
  | var a =>
      simp only [Value.substDecl, TypeDecl.tyArg, List.getElem?_map]
      cases T_d.typeVars.findIdx? (fun b => b.name = a) with
      | none => rfl
      | some j =>
          cases hg : τs[j]? with
          | none => simp only [hg, Option.map_none, Option.getD_none]
          | some t =>
              simp only [hg, Option.map_some, Option.getD_some]
              exact Value.shape_killOutside Γ' t
  | tuple τs' ih =>
      simp only [Value.substDecl, Value.shape, List.map_map]
      congr 1
      exact List.map_congr_left (fun τ hτ => ih τ hτ)
  | mutBorrow _ _ _ ihp ihc =>
      simp only [Value.substDecl, Value.shape, ihp, ihc]
  | shrBorrow _ _ ih => simp only [Value.substDecl, Value.shape, ih]
  | mutLoan _ _ ih => simp only [Value.substDecl, Value.shape, ih]
  | shrLoan _ _ ih => simp only [Value.substDecl, Value.shape, ih]
  | box _ ih => simp only [Value.substDecl, Value.shape, ih]
  | adt _ _ _ ih =>
      simp only [Value.substDecl, Value.shape, List.map_map]
      congr 1
      exact List.map_congr_left (fun τ hτ => ih τ hτ)
  | cons _ _ _ _ _ ihτ _ =>
      simp only [Value.substDecl, Value.shape, List.map_map]
      congr 1
      exact List.map_congr_left (fun τ hτ => ihτ τ hτ)
  | bot _ ih => simp only [Value.substDecl, Value.shape, ih]

/-- The declared field types commute with `killOutside` up to shape. -/
private theorem TypeDecl.fieldTypes_shape_killOutside {Γ' : LftCtx}
    {U_d : TypeDecl} {n : Nat} {βs : List (Option Lifetime)} {υs : List Value} :
    (U_d.fieldTypes n (βs.map Γ'.killOpt)
        (υs.map (Value.killOutside Γ'))).map Value.shape =
      (U_d.fieldTypes n βs υs).map Value.shape := by
  simp only [TypeDecl.fieldTypes, List.map_map]
  exact List.map_congr_left (fun τ _ => Value.shape_substDecl_killOutside τ)

/-- Well-formedness survives `killOutside`: the only lifetime-sensitive parts of
    `Value.WellFormed` are its `Compat` premises, and those are shape-based. -/
theorem Value.wellFormed_killOutside {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ' : LftCtx} :
    ∀ {τ : Value}, τ.WellFormed D Δ → (τ.killOutside Γ').WellFormed D Δ := by
  intro τ
  induction τ using Value.induct with
  | lit _ => intro _; simp only [Value.killOutside, Value.WellFormed]
  | var a =>
      intro h
      simpa only [Value.killOutside, Value.WellFormed.var_iff] using h
  | tuple τs ih =>
      intro h
      rw [Value.WellFormed.tuple_iff] at h
      simp only [Value.killOutside, Value.WellFormed.tuple_iff]
      intro w hw
      obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hw
      exact ih τ' hτ' (h τ' hτ')
  | mutBorrow _ τ_p τ_c ihp ihc =>
      intro h
      rw [Value.WellFormed.mutBorrow_iff] at h
      simp only [Value.killOutside, Value.WellFormed.mutBorrow_iff]
      refine ⟨?_, ihp h.2.1, ihc h.2.2⟩
      refine Compat.ofShape (ihp h.2.1) (ihc h.2.2) ?_
      rw [Value.shape_killOutside, Value.shape_killOutside]
      exact h.1.toShape
  | shrBorrow _ _ ih =>
      intro h
      rw [Value.WellFormed.shrBorrow_iff] at h
      simpa only [Value.killOutside, Value.WellFormed.shrBorrow_iff] using ih h
  | mutLoan _ _ ih =>
      intro h
      rw [Value.WellFormed.mutLoan_iff] at h
      simpa only [Value.killOutside, Value.WellFormed.mutLoan_iff] using ih h
  | shrLoan _ _ ih =>
      intro h
      rw [Value.WellFormed.shrLoan_iff] at h
      simpa only [Value.killOutside, Value.WellFormed.shrLoan_iff] using ih h
  | box _ ih =>
      intro h
      rw [Value.WellFormed.box_iff] at h
      simpa only [Value.killOutside, Value.WellFormed.box_iff] using ih h
  | adt T αs τs ih =>
      intro h
      rw [Value.WellFormed.adt_iff] at h
      simp only [Value.killOutside, Value.WellFormed.adt_iff]
      obtain ⟨T_d, hd, hlenα, hlenτ⟩ := h.1
      refine ⟨⟨T_d, hd, by simpa using hlenα, by simpa using hlenτ⟩, ?_⟩
      intro w hw
      obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hw
      exact ih τ' hτ' (h.2 τ' hτ')
  | cons T n αs τs υs ihτ ihυ =>
      intro h
      rw [Value.WellFormed.cons_iff] at h
      obtain ⟨hadt, ⟨T_d, hd, hn, hlen, hfields⟩, hυ⟩ := h
      have hadtIff := hadt
      rw [Value.WellFormed.adt_iff] at hadtIff
      obtain ⟨T_da, hda, hlenα, hlenτ⟩ := hadtIff.1
      obtain rfl := hda.unique hd
      /- The killed ADT header, needed both as the first component and to get
         well-formedness of the killed field types out of
         `TypeDecl.fieldTypes_wellFormed`. -/
      have hadtNew : (Value.adt T (αs.map Γ'.killOpt)
          (τs.map (Value.killOutside Γ'))).WellFormed D Δ := by
        rw [Value.WellFormed.adt_iff]
        refine ⟨⟨_, hd, by simpa using hlenα, by simpa using hlenτ⟩, ?_⟩
        intro w hw
        obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hw
        exact ihτ τ' hτ' (hadtIff.2 τ' hτ')
      have hlenf : (T_da.fieldTypes n (αs.map Γ'.killOpt)
          (τs.map (Value.killOutside Γ'))).length =
            (T_da.fieldTypes n αs τs).length := by
        simp only [TypeDecl.fieldTypes, List.length_map]
      simp only [Value.killOutside, Value.WellFormed.cons_iff]
      refine ⟨hadtNew, ⟨_, hd, hn, ?_, ?_⟩, ?_⟩
      · rw [hlenf, hlen, List.length_map]
      · intro k hk hk'
        rw [hlenf] at hk
        simp only [List.length_map] at hk'
        simp only [List.getElem_map]
        refine Compat.ofShape
          (TypeDecl.fieldTypes_wellFormed hD hd hadtNew k (by rw [hlenf]; exact hk))
          (ihυ _ (List.getElem_mem hk') (hυ _ (List.getElem_mem hk'))) ?_
        rw [Value.shape_killOutside]
        have hsh := Values.shape_map_getElem
          (TypeDecl.fieldTypes_shape_killOutside
            (Γ' := Γ') (U_d := T_da) (n := n) (βs := αs) (υs := τs))
          k (by rw [hlenf]; exact hk) hk
        rw [hsh]
        exact (hfields k hk (by omega)).toShape
      · intro w hw
        obtain ⟨υ, hυ', rfl⟩ := List.mem_map.mp hw
        exact ihυ υ hυ' (hυ υ hυ')
  | bot _ _ =>
      intro _
      simp only [Value.killOutside]
      assumption

/-- A type is compatible with its `killOutside` image. -/
private theorem Compat.killOutside_self {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ' : LftCtx} {τ : Value} (h : τ.WellFormed D Δ) :
    Compat D τ (τ.killOutside Γ') :=
  Compat.ofShape h (Value.wellFormed_killOutside hD h)
    (Value.shape_killOutside Γ' τ).symm

/-! ### `KillRel`: what `killOutside` does, up to bottom payloads

`killOutside` is opaque on `.bot` (§ above) while `substDecl` descends into it,
so the two commute only *up to bottom payloads*. That is enough, because
subtyping cannot see a bottom's payload except through `Compat`, which is
shape-based.

This is exactly where confining reflexivity to the leaves pays off. With a
general `Subtype-Refl`, `⊥⟨X⟩ ≤ ⊥⟨X⟩` was a one-node derivation while
`⊥⟨X⟩ ≤ ⊥⟨Y⟩` needs `Subtype-Bot`, so replacing a payload could change the size
of a derivation. With `Subtype-Literal`/`Subtype-Var` as the only axioms, the
*only* rule whose target is a bottom is `Subtype-Bot`, whose payload premise is
`Compat` — so swapping payloads of equal shape leaves the derivation, and its
size, untouched.

`KillRel Γ'` is that slack built into `killOutside` itself: `b` is `a` with
every lifetime `Γ'` does not keep live nullified, and with the payload of every
bottom replaced by anything of the same shape. Carrying the slack inside the
relation — rather than composing `killOutside` with a separate bottom-payload
congruence — means the whole development is a *single* induction per judgement.
-/

mutual
/-- `KillRel Γ' a b`: `b` is `a` with every lifetime not live in `Γ'` nullified,
    up to bottom payloads, which need only have equal shapes.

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
  | .box a, .box b => KillRel Γ' a b
  | .adt T αs as, .adt U βs bs =>
      T = U ∧ βs = αs.map Γ'.killOpt ∧ KillRels Γ' as bs
  | .cons T n αs as us, .cons U m βs bs vs =>
      T = U ∧ n = m ∧ βs = αs.map Γ'.killOpt ∧ KillRels Γ' as bs ∧
        KillRels Γ' us vs
  | .bot a, .bot b => a.shape = b.shape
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
  | .cons _ _ _ as us => by
      simp only [Value.killOutside]
      exact ⟨rfl, rfl, rfl, KillRels.killOutside Γ' as,
        KillRels.killOutside Γ' us⟩
  | .bot _ => by simp only [Value.killOutside]; show _ = _; rfl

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
    ∀ {a : Value}, Value.AllValidLifetimes Γ' a → KillRel Γ' a a := by
  intro a h
  match a with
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
  | .cons _ _ αs as us =>
      simp only [Value.AllValidLifetimes] at h
      exact ⟨rfl, rfl, (LftCtx.map_killOpt_eq_self h.1).symm,
        KillRels.of_allLive h.2.1, KillRels.of_allLive h.2.2⟩
  | .bot _ => show _ = _; rfl

private theorem KillRels.of_allLive {Γ' : LftCtx} :
    ∀ {as : List Value}, Values.AllValidLifetimes Γ' as → KillRels Γ' as as := by
  intro as h
  match as with
  | [] => trivial
  | a :: as =>
      simp only [Values.AllValidLifetimes] at h
      exact ⟨KillRel.of_allLive h.1, KillRels.of_allLive h.2⟩
end

mutual
/-- Everything in the image of `KillRel Γ'` is `Γ'`-live. -/
theorem KillRel.allLive {Γ' : LftCtx} :
    ∀ {a b : Value}, KillRel Γ' a b → Value.AllValidLifetimes Γ' b := by
  intro a b h
  match a, b with
  | .lit _, .lit _ => simp only [Value.AllValidLifetimes]
  | .var _, .var _ => simp only [Value.AllValidLifetimes]
  | .tuple _, .tuple _ =>
      simp only [KillRel] at h
      simp only [Value.AllValidLifetimes]
      exact KillRels.allLive h
  | .mutBorrow _ _ _, .mutBorrow _ _ _ =>
      simp only [KillRel] at h
      obtain ⟨hlft, h₀, h₁⟩ := h
      subst hlft
      exact ⟨Γ'.killOpt_live _, KillRel.allLive h₀, KillRel.allLive h₁⟩
  | .shrBorrow _ _, .shrBorrow _ _ =>
      simp only [KillRel] at h
      obtain ⟨hlft, h₀⟩ := h
      subst hlft
      exact ⟨Γ'.killOpt_live _, KillRel.allLive h₀⟩
  | .mutLoan _ _, .mutLoan _ _ =>
      simp only [KillRel] at h
      obtain ⟨hlft, h₀⟩ := h
      subst hlft
      exact ⟨Γ'.killOpt_live _, KillRel.allLive h₀⟩
  | .shrLoan _ _, .shrLoan _ _ =>
      simp only [KillRel] at h
      obtain ⟨hlft, h₀⟩ := h
      subst hlft
      exact ⟨Γ'.killOpt_live _, KillRel.allLive h₀⟩
  | .box _, .box _ =>
      simp only [KillRel] at h
      simp only [Value.AllValidLifetimes]
      exact KillRel.allLive h
  | .adt _ _ _, .adt _ _ _ =>
      simp only [KillRel] at h
      obtain ⟨_, hlft, h₀⟩ := h
      subst hlft
      refine ⟨?_, KillRels.allLive h₀⟩
      intro α hα
      obtain ⟨β, _, rfl⟩ := List.mem_map.mp hα
      exact Γ'.killOpt_live β
  | .cons _ _ _ _ _, .cons _ _ _ _ _ =>
      simp only [KillRel] at h
      obtain ⟨_, _, hlft, h₀, h₁⟩ := h
      subst hlft
      refine ⟨?_, KillRels.allLive h₀, KillRels.allLive h₁⟩
      intro α hα
      obtain ⟨β, _, rfl⟩ := List.mem_map.mp hα
      exact Γ'.killOpt_live β
  | .bot _, .bot _ => simp only [Value.AllValidLifetimes]

private theorem KillRels.allLive {Γ' : LftCtx} :
    ∀ {as bs : List Value}, KillRels Γ' as bs → Values.AllValidLifetimes Γ' bs := by
  intro as bs h
  match as, bs with
  | [], [] => trivial
  | _ :: _, _ :: _ =>
      simp only [KillRels] at h
      exact ⟨KillRel.allLive h.1, KillRels.allLive h.2⟩
end

mutual
/-- Related types have the same shape. -/
private theorem KillRel.shape {Γ' : LftCtx} :
    ∀ {a b : Value}, KillRel Γ' a b → a.shape = b.shape := by
  intro a b h
  match a, b with
  | .lit _, .lit _ => simp only [KillRel] at h; subst h; rfl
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
  | .cons _ _ _ _ _, .cons _ _ _ _ _ =>
      simp only [KillRel] at h
      obtain ⟨hT, _, _, h₀, _⟩ := h
      subst hT
      simp only [Value.shape]
      exact congrArg _ (KillRels.shape h₀)
  | .bot _, .bot _ =>
      simp only [KillRel] at h
      simpa only [Value.shape] using h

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
    {a b : Value} (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (h : KillRel Γ' a b) : Compat D a b :=
  Compat.ofShape hwa hwb h.shape

/-- Transport a `Compat` along `KillRel` on both sides. -/
theorem Compat.killRel {D : DeclCtx} {Δ : TyVarCtx} {Γ' : LftCtx}
    {a b a' b' : Value} (hwa : a.WellFormed D Δ) (hwb : b.WellFormed D Δ)
    (hwa' : a'.WellFormed D Δ) (hwb' : b'.WellFormed D Δ)
    (hra : KillRel Γ' a a') (hrb : KillRel Γ' b b') (h : Compat D a b) :
    Compat D a' b' :=
  Compat.trans (Compat.symm (KillRel.toCompat hwa hwa' hra))
    (Compat.trans h (KillRel.toCompat hwb hwb' hrb))

/-! ### `KillRel` is preserved by instantiating a declaration's binders

This is the lemma the five `fieldTypes` premises need. `substDecl` rewrites a
declaration's lifetime binders through `Option.bind (T_d.lftArg αs)`, and every
lifetime it produces is either `none` or an entry of `αs` — so nullifying the
entries of `αs` beforehand is the same as nullifying the result afterwards.
Inside a bottom the two disagree, and `KillRel`'s bottom case absorbs exactly
that. -/

/-- Nullifying a declaration's lifetime arguments commutes with looking one up. -/
private theorem TypeDecl.lftArg_killOpt {T_d : TypeDecl} {Γ' : LftCtx}
    {αs : List (Option Lifetime)} (α : Lifetime) :
    T_d.lftArg (αs.map Γ'.killOpt) α = Γ'.killOpt (T_d.lftArg αs α) := by
  simp only [TypeDecl.lftArg]
  cases T_d.lifetimes.findIdx? (fun b => b.name = α) with
  | none => simp only [LftCtx.killOpt_none]
  | some i =>
      simp only [List.getElem?_map]
      cases hg : αs[i]? with
      | none => simp only [Option.map_none, Option.getD_none, LftCtx.killOpt_none]
      | some a => simp only [Option.map_some, Option.getD_some]

/-- The same, on an optional lifetime. -/
private theorem TypeDecl.bind_lftArg_killOpt {T_d : TypeDecl} {Γ' : LftCtx}
    {αs : List (Option Lifetime)} (α : Option Lifetime) :
    α.bind (T_d.lftArg (αs.map Γ'.killOpt)) =
      Γ'.killOpt (α.bind (T_d.lftArg αs)) := by
  cases α with
  | none => simp only [Option.bind, LftCtx.killOpt_none]
  | some a => simpa only [Option.bind] using TypeDecl.lftArg_killOpt a

mutual
/-- **`KillRel` is preserved by instantiating a declaration's binders.**

    `Subtype-Cons-Adt`, `Subtype-Adt-Struct` and `Forgettable-Struct` state their
    premises at `T_d.fieldTypes n αs τs`, so relating the arguments must
    relate the instantiated field types. No well-formedness is required — that
    is the point of phrasing the bottom case with shapes. -/
private theorem KillRel.substDecl {Γ' : LftCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {as bs : List Value}
    (h : KillRels Γ' as bs) :
    ∀ τ : Value,
      KillRel Γ' (τ.substDecl T_d αs as)
        (τ.substDecl T_d (αs.map Γ'.killOpt) bs) := by
  intro τ
  match τ with
  | .lit _ => simp only [Value.substDecl]; show _ = _; rfl
  | .var a =>
      simp only [Value.substDecl, TypeDecl.tyArg]
      cases hf : T_d.typeVars.findIdx? (fun b => b.name = a) with
      | none => simp only; show _ = _; rfl
      | some j =>
          simp only
          by_cases hj : j < as.length
          · have hj' : j < bs.length := by rw [← h.length]; exact hj
            rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj']
            exact h.get j hj hj'
          · have hj' : ¬ j < bs.length := by rw [← h.length]; exact hj
            rw [List.getElem?_eq_none (by omega),
              List.getElem?_eq_none (by omega)]
            show _ = _; rfl
  | .tuple τs =>
      simp only [Value.substDecl]
      show KillRels Γ' _ _
      exact KillRels.substDecl h τs
  | .mutBorrow α τ_p τ_c =>
      simp only [Value.substDecl]
      exact ⟨TypeDecl.bind_lftArg_killOpt α, KillRel.substDecl h τ_p,
        KillRel.substDecl h τ_c⟩
  | .shrBorrow α τ =>
      simp only [Value.substDecl]
      exact ⟨TypeDecl.bind_lftArg_killOpt α, KillRel.substDecl h τ⟩
  | .mutLoan α τ =>
      simp only [Value.substDecl]
      exact ⟨TypeDecl.bind_lftArg_killOpt α, KillRel.substDecl h τ⟩
  | .shrLoan α τ =>
      simp only [Value.substDecl]
      exact ⟨TypeDecl.bind_lftArg_killOpt α, KillRel.substDecl h τ⟩
  | .box τ =>
      simp only [Value.substDecl]
      show KillRel Γ' _ _
      exact KillRel.substDecl h τ
  | .adt _ βs τs =>
      simp only [Value.substDecl]
      refine ⟨rfl, ?_, KillRels.substDecl h τs⟩
      simp only [List.map_map]
      exact List.map_congr_left (fun β _ => TypeDecl.bind_lftArg_killOpt β)
  | .cons _ _ βs τs υs =>
      simp only [Value.substDecl]
      refine ⟨rfl, rfl, ?_, KillRels.substDecl h τs, KillRels.substDecl h υs⟩
      simp only [List.map_map]
      exact List.map_congr_left (fun β _ => TypeDecl.bind_lftArg_killOpt β)
  | .bot τ =>
      simp only [Value.substDecl]
      show _ = _
      exact Value.shape_substDecl h.shape τ

private theorem KillRels.substDecl {Γ' : LftCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {as bs : List Value}
    (h : KillRels Γ' as bs) :
    ∀ τs : List Value,
      KillRels Γ' (τs.map (Value.substDecl T_d αs as))
        (τs.map (Value.substDecl T_d (αs.map Γ'.killOpt) bs)) := by
  intro τs
  match τs with
  | [] => trivial
  | τ :: τs =>
      simp only [List.map_cons]
      exact ⟨KillRel.substDecl h τ, KillRels.substDecl h τs⟩
end

/-- The instantiated field types of a declaration are related whenever the
    arguments are. -/
theorem KillRels.fieldTypes {Γ' : LftCtx} {T_d : TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {as bs : List Value}
    (h : KillRels Γ' as bs) :
    KillRels Γ' (T_d.fieldTypes n αs as)
      (T_d.fieldTypes n (αs.map Γ'.killOpt) bs) := by
  simp only [TypeDecl.fieldTypes]
  exact KillRels.substDecl h _

/-! ### Side conditions and small lifetime facts -/

/-- Killing a lifetime can only shrink the live set. -/
private theorem LftLive.of_kill {Γ : LftCtx} {α : Option Lifetime} {x : Lifetime}
    (h : LftLive (Γ.kill α) x) : LftLive Γ x := by
  cases α with
  | none => exact h
  | some _ => exact h.1

/-- Upward closure only mentions the constraints, which killing leaves alone. -/
private theorem LftCtx.UpClosed.kill {Γ Γ' : LftCtx} (h : LftCtx.UpClosed Γ Γ')
    (α : Option Lifetime) : LftCtx.UpClosed (Γ.kill α) Γ' := by
  cases α with
  | none => exact h
  | some _ => exact h

/-- Reflexivity of the variance-indexed lifetime comparison. -/
private theorem LftComp.rfl' {Γ : LftCtx} {q : Variance} {α : Option Lifetime} :
    LftComp Γ q α α := by
  cases q with
  | covariant => exact LftLe.refl rfl
  | contravariant => exact LftLe.refl rfl
  | invariant => exact ⟨LftLe.refl rfl, LftLe.refl rfl⟩

/-- The context a rule's `Γ.kill α` premise must be re-entered at after `α` has
    been nullified. When `Γ'` keeps every `Γ`-live lifetime, a lifetime that
    `killOpt` erases was already dead in `Γ`, so killing it was a no-op. -/
private theorem Ctx.Le.kill_killOpt {Γ Γ' : LftCtx} {α : Option Lifetime}
    (hlive : ∀ x : Lifetime, LftLive Γ x → LftLive Γ' x) :
    Ctx.Le (Γ.kill α) (Γ.kill (Γ'.killOpt α)) := by
  cases α with
  | none => exact Ctx.Le.refl _
  | some a =>
      by_cases ha : LftLive Γ' a
      · rw [LftCtx.killOpt_some_of_live ha]; exact Ctx.Le.refl _
      · rw [LftCtx.killOpt_some_of_not_live ha]
        exact Ctx.Le.kill_dead (LftDead.mem (fun h => ha (hlive a h)))

/-- `AdtLftForgettable` survives nullifying the lifetime arguments. -/
theorem AdtLftForgettable.killOutside {D : DeclCtx} {Γ Γ' : LftCtx} {T : String}
    (hclosed : LftCtx.UpClosed Γ Γ') {αs : List (Option Lifetime)}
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

/-! ### `SharedSubtype-Refl` needs a diagonal lemma

`SharedSubtype-Refl` is the one rule whose two sides are literally the same
value. Their `KillRel` images need not be: a bottom payload may be replaced
independently on each side. `SharedSubtype-Bot` puts the two back in relation.
-/

/-- Two `KillRel Γ'`-images of the *same* type are shared subtypes. -/
private theorem KillRel.sharedSubtypeDiag {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} :
    ∀ a : Value, ∀ {a' b' : Value},
      a'.WellFormed D Δ → b'.WellFormed D Δ →
      KillRel Γ' a a' → KillRel Γ' a b' → SharedSubtype D Δ Γ a' b' := by
  intro a
  induction a using Value.induct with
  | lit _ =>
      intro a' b' _ _ hra hrb
      match a', b' with
      | .lit _, .lit _ =>
          simp only [KillRel] at hra hrb
          subst hra; subst hrb; exact .refl rfl
  | var _ =>
      intro a' b' _ _ hra hrb
      match a', b' with
      | .var _, .var _ =>
          simp only [KillRel] at hra hrb
          subst hra; subst hrb; exact .refl rfl
  | tuple τs ih =>
      intro a' b' hwa hwb hra hrb
      match a', b' with
      | .tuple σs, .tuple σs' =>
          simp only [KillRel] at hra hrb
          rw [Value.WellFormed.tuple_iff] at hwa hwb
          have hl₁ := hra.length
          have hl₂ := hrb.length
          refine .tuple rfl rfl (by omega) ?_
          intro i hi
          have hi₀ : i < τs.length := by omega
          have hi' : i < σs'.length := by omega
          exact ih τs[i] (List.getElem_mem hi₀)
            (hwa _ (List.getElem_mem hi)) (hwb _ (List.getElem_mem hi'))
            (hra.get i hi₀ hi) (hrb.get i hi₀ hi')
  | mutBorrow _ _ _ _ ihc =>
      intro a' b' hwa hwb hra hrb
      match a', b' with
      | .mutBorrow _ _ _, .mutBorrow _ _ _ =>
          simp only [KillRel] at hra hrb
          obtain ⟨hl₁, hp₁, hc₁⟩ := hra
          obtain ⟨hl₂, hp₂, hc₂⟩ := hrb
          subst hl₁; subst hl₂
          rw [Value.WellFormed.mutBorrow_iff] at hwa hwb
          exact .mutBorrow rfl rfl (LftLe.refl rfl)
            (Compat.ofShape hwa.2.1 hwb.2.1 (hp₁.shape.symm.trans hp₂.shape))
            (ihc hwa.2.2 hwb.2.2 hc₁ hc₂)
  | shrBorrow _ _ ih =>
      intro a' b' hwa hwb hra hrb
      match a', b' with
      | .shrBorrow _ _, .shrBorrow _ _ =>
          simp only [KillRel] at hra hrb
          obtain ⟨hl₁, h₁⟩ := hra
          obtain ⟨hl₂, h₂⟩ := hrb
          subst hl₁; subst hl₂
          rw [Value.WellFormed.shrBorrow_iff] at hwa hwb
          exact .shrBorrow rfl rfl (LftLe.refl rfl) (ih hwa hwb h₁ h₂)
  | mutLoan _ _ ih =>
      intro a' b' hwa hwb hra hrb
      match a', b' with
      | .mutLoan _ _, .mutLoan _ _ =>
          simp only [KillRel] at hra hrb
          obtain ⟨hl₁, h₁⟩ := hra
          obtain ⟨hl₂, h₂⟩ := hrb
          subst hl₁; subst hl₂
          rw [Value.WellFormed.mutLoan_iff] at hwa hwb
          exact .mutLoan rfl rfl (LftLe.refl rfl) (ih hwa hwb h₁ h₂)
  | shrLoan _ _ ih =>
      intro a' b' hwa hwb hra hrb
      match a', b' with
      | .shrLoan _ _, .shrLoan _ _ =>
          simp only [KillRel] at hra hrb
          obtain ⟨_, h₁⟩ := hra
          obtain ⟨_, h₂⟩ := hrb
          rw [Value.WellFormed.shrLoan_iff] at hwa hwb
          exact .shrLoan rfl rfl (ih hwa hwb h₁ h₂)
  | box _ ih =>
      intro a' b' hwa hwb hra hrb
      match a', b' with
      | .box _, .box _ =>
          simp only [KillRel] at hra hrb
          rw [Value.WellFormed.box_iff] at hwa hwb
          exact .box rfl rfl (ih hwa hwb hra hrb)
  | adt T _ τs ih =>
      intro a' b' hwa hwb hra hrb
      match a', b' with
      | .adt _ _ σs, .adt _ _ σs' =>
          simp only [KillRel] at hra hrb
          obtain ⟨hT₁, hα₁, hs₁⟩ := hra
          obtain ⟨hT₂, hα₂, hs₂⟩ := hrb
          subst hT₁; subst hT₂; subst hα₁; subst hα₂
          rw [Value.WellFormed.adt_iff] at hwa hwb
          obtain ⟨_, hd, _, _⟩ := hwa.1
          have hl₁ := hs₁.length
          have hl₂ := hs₂.length
          refine .adt rfl rfl hd rfl (fun _ _ => LftComp.rfl') (by omega) ?_
          intro j hj
          have hj₀ : j < τs.length := by omega
          have hj' : j < σs'.length := by omega
          exact SharedSubtypeV.of_both
            (ih τs[j] (List.getElem_mem hj₀)
              (hwa.2 _ (List.getElem_mem hj)) (hwb.2 _ (List.getElem_mem hj'))
              (hs₁.get j hj₀ hj) (hs₂.get j hj₀ hj'))
            (ih τs[j] (List.getElem_mem hj₀)
              (hwb.2 _ (List.getElem_mem hj')) (hwa.2 _ (List.getElem_mem hj))
              (hs₂.get j hj₀ hj') (hs₁.get j hj₀ hj))
  | cons T _ _ τs υs ihτ ihυ =>
      intro a' b' hwa hwb hra hrb
      match a', b' with
      | .cons _ _ _ σs ωs, .cons _ _ _ σs' ωs' =>
          simp only [KillRel] at hra hrb
          obtain ⟨hT₁, hn₁, hα₁, hs₁, hu₁⟩ := hra
          obtain ⟨hT₂, hn₂, hα₂, hs₂, hu₂⟩ := hrb
          subst hT₁; subst hT₂; subst hn₁; subst hn₂; subst hα₁; subst hα₂
          rw [Value.WellFormed.cons_iff] at hwa hwb
          have hwadt := hwa.1
          have hwbdt := hwb.1
          rw [Value.WellFormed.adt_iff] at hwadt hwbdt
          obtain ⟨_, hd, _, _⟩ := hwadt.1
          have hl₁ := hs₁.length
          have hl₂ := hs₂.length
          have hm₁ := hu₁.length
          have hm₂ := hu₂.length
          refine .cons rfl rfl ?_ (by omega) ?_
          · refine .adt rfl rfl hd rfl (fun _ _ => LftComp.rfl') (by omega) ?_
            intro j hj
            have hj₀ : j < τs.length := by omega
            have hj' : j < σs'.length := by omega
            exact SharedSubtypeV.of_both
              (ihτ τs[j] (List.getElem_mem hj₀)
                (hwadt.2 _ (List.getElem_mem hj))
                (hwbdt.2 _ (List.getElem_mem hj'))
                (hs₁.get j hj₀ hj) (hs₂.get j hj₀ hj'))
              (ihτ τs[j] (List.getElem_mem hj₀)
                (hwbdt.2 _ (List.getElem_mem hj'))
                (hwadt.2 _ (List.getElem_mem hj))
                (hs₂.get j hj₀ hj') (hs₁.get j hj₀ hj))
          · intro k hk
            have hk₀ : k < υs.length := by omega
            have hk' : k < ωs'.length := by omega
            exact ihυ υs[k] (List.getElem_mem hk₀)
              (hwa.2.2 _ (List.getElem_mem hk)) (hwb.2.2 _ (List.getElem_mem hk'))
              (hu₁.get k hk₀ hk) (hu₂.get k hk₀ hk')
  | bot _ _ =>
      intro a' b' hwa hwb hra hrb
      match a', b' with
      | .bot _, .bot _ =>
          simp only [KillRel] at hra hrb
          rw [Value.WellFormed.bot_iff] at hwa hwb
          exact .bot rfl rfl
            (Compat.bot rfl (Compat.ofShape hwa hwb (hra.symm.trans hrb)))

/-! ### The diagonal, for `Subtype-Refl`

`Subtype-Refl` is the one rule whose two sides are literally the same value.
Their `KillRel Γ'` images need not be: a bottom payload may be replaced
independently on each side. `Subtype-Bot` puts the two back in relation, and
every other head is a congruence.

This mirrors `KillRel.sharedSubtypeDiag`; the type-argument premises of an ADT
need both directions, which is what `SubtypeV.ofDiag` packages. -/

/-- A two-sided subtyping is a variance-indexed subtyping at *any* variance. -/
private theorem SubtypeV.ofDiag {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value}
    (hab : Subtype D Δ Γ ∅ a b) (hba : Subtype D Δ Γ ∅ b a) :
    SubtypeV D Δ Γ p a b := by
  cases p with
  | covariant => exact .covariant hab
  | contravariant => exact .contravariant hba
  | invariant => exact .invariant hab hba

theorem KillRel.subtypeDiag {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} :
    ∀ a : Value, ∀ {a' b' : Value},
      a'.WellFormed D Δ → b'.WellFormed D Δ →
      KillRel Γ' a a' → KillRel Γ' a b' → Subtype D Δ Γ ∅ a' b' := by
  intro a
  induction a using Value.induct with
  | lit _ =>
      intro a' b' _ _ hra hrb
      match a', b' with
      | .lit _, .lit _ =>
          simp only [KillRel] at hra hrb
          subst hra; subst hrb; exact .refl rfl
  | var _ =>
      intro a' b' _ _ hra hrb
      match a', b' with
      | .var _, .var _ =>
          simp only [KillRel] at hra hrb
          subst hra; subst hrb; exact .refl rfl
  | tuple τs ih =>
      intro a' b' hwa hwb hra hrb
      match a', b' with
      | .tuple σs, .tuple σs' =>
          simp only [KillRel] at hra hrb
          rw [Value.WellFormed.tuple_iff] at hwa hwb
          have hl₁ := hra.length
          have hl₂ := hrb.length
          refine .tuple rfl rfl (by omega) ?_
          intro i hi
          have hi₀ : i < τs.length := by omega
          have hi' : i < σs'.length := by omega
          exact ih τs[i] (List.getElem_mem hi₀)
            (hwa _ (List.getElem_mem hi)) (hwb _ (List.getElem_mem hi'))
            (hra.get i hi₀ hi) (hrb.get i hi₀ hi')
  | mutBorrow _ _ _ ihp ihc =>
      intro a' b' hwa hwb hra hrb
      match a', b' with
      | .mutBorrow _ _ _, .mutBorrow _ _ _ =>
          simp only [KillRel] at hra hrb
          obtain ⟨hl₁, hp₁, hc₁⟩ := hra
          obtain ⟨hl₂, hp₂, hc₂⟩ := hrb
          subst hl₁; subst hl₂
          rw [Value.WellFormed.mutBorrow_iff] at hwa hwb
          exact .mutBorrow rfl rfl (LftLe.refl rfl)
            (ihp hwb.2.1 hwa.2.1 hp₂ hp₁)
            (ihc hwa.2.2 hwb.2.2 hc₁ hc₂)
  | shrBorrow _ _ ih =>
      intro a' b' hwa hwb hra hrb
      match a', b' with
      | .shrBorrow _ _, .shrBorrow _ _ =>
          simp only [KillRel] at hra hrb
          obtain ⟨hl₁, h₁⟩ := hra
          obtain ⟨hl₂, h₂⟩ := hrb
          subst hl₁; subst hl₂
          rw [Value.WellFormed.shrBorrow_iff] at hwa hwb
          exact .shrBorrow rfl rfl (LftLe.refl rfl)
            (KillRel.sharedSubtypeDiag _ hwa hwb h₁ h₂)
  | mutLoan _ _ ih =>
      intro a' b' hwa hwb hra hrb
      match a', b' with
      | .mutLoan _ _, .mutLoan _ _ =>
          simp only [KillRel] at hra hrb
          obtain ⟨hl₁, h₁⟩ := hra
          obtain ⟨hl₂, h₂⟩ := hrb
          subst hl₁; subst hl₂
          rw [Value.WellFormed.mutLoan_iff] at hwa hwb
          exact .mutLoan rfl rfl (LftLe.refl rfl) (ih hwa hwb h₁ h₂)
  | shrLoan _ _ ih =>
      intro a' b' hwa hwb hra hrb
      match a', b' with
      | .shrLoan _ _, .shrLoan _ _ =>
          simp only [KillRel] at hra hrb
          obtain ⟨hl₁, h₁⟩ := hra
          obtain ⟨hl₂, h₂⟩ := hrb
          subst hl₁; subst hl₂
          rw [Value.WellFormed.shrLoan_iff] at hwa hwb
          exact .shrLoan rfl rfl (LftLe.refl rfl)
            (ih hwa hwb h₁ h₂).of_empty_alpha
  | box _ ih =>
      intro a' b' hwa hwb hra hrb
      match a', b' with
      | .box _, .box _ =>
          simp only [KillRel] at hra hrb
          rw [Value.WellFormed.box_iff] at hwa hwb
          exact .box rfl rfl (ih hwa hwb hra hrb)
  | adt T _ τs ih =>
      intro a' b' hwa hwb hra hrb
      match a', b' with
      | .adt _ _ σs, .adt _ _ σs' =>
          simp only [KillRel] at hra hrb
          obtain ⟨hT₁, hα₁, hs₁⟩ := hra
          obtain ⟨hT₂, hα₂, hs₂⟩ := hrb
          subst hT₁; subst hT₂; subst hα₁; subst hα₂
          rw [Value.WellFormed.adt_iff] at hwa hwb
          obtain ⟨_, hd, _, _⟩ := hwa.1
          have hl₁ := hs₁.length
          have hl₂ := hs₂.length
          refine .adt rfl rfl hd rfl (fun _ _ => LftComp.rfl') (by omega) ?_
          intro j hj
          have hj₀ : j < τs.length := by omega
          have hj' : j < σs'.length := by omega
          exact SubtypeV.ofDiag
            (ih τs[j] (List.getElem_mem hj₀)
              (hwa.2 _ (List.getElem_mem hj)) (hwb.2 _ (List.getElem_mem hj'))
              (hs₁.get j hj₀ hj) (hs₂.get j hj₀ hj'))
            (ih τs[j] (List.getElem_mem hj₀)
              (hwb.2 _ (List.getElem_mem hj')) (hwa.2 _ (List.getElem_mem hj))
              (hs₂.get j hj₀ hj') (hs₁.get j hj₀ hj))
  | cons T _ _ τs υs ihτ ihυ =>
      intro a' b' hwa hwb hra hrb
      match a', b' with
      | .cons _ _ _ σs ωs, .cons _ _ _ σs' ωs' =>
          simp only [KillRel] at hra hrb
          obtain ⟨hT₁, hn₁, hα₁, hs₁, hu₁⟩ := hra
          obtain ⟨hT₂, hn₂, hα₂, hs₂, hu₂⟩ := hrb
          subst hT₁; subst hT₂; subst hn₁; subst hn₂; subst hα₁; subst hα₂
          rw [Value.WellFormed.cons_iff] at hwa hwb
          have hwadt := hwa.1
          have hwbdt := hwb.1
          rw [Value.WellFormed.adt_iff] at hwadt hwbdt
          obtain ⟨_, hd, _, _⟩ := hwadt.1
          have hl₁ := hs₁.length
          have hl₂ := hs₂.length
          have hm₁ := hu₁.length
          have hm₂ := hu₂.length
          refine .cons rfl rfl ?_ (by omega) ?_
          · refine .adt rfl rfl hd rfl (fun _ _ => LftComp.rfl') (by omega) ?_
            intro j hj
            have hj₀ : j < τs.length := by omega
            have hj' : j < σs'.length := by omega
            exact SubtypeV.ofDiag
              (ihτ τs[j] (List.getElem_mem hj₀)
                (hwadt.2 _ (List.getElem_mem hj))
                (hwbdt.2 _ (List.getElem_mem hj'))
                (hs₁.get j hj₀ hj) (hs₂.get j hj₀ hj'))
              (ihτ τs[j] (List.getElem_mem hj₀)
                (hwbdt.2 _ (List.getElem_mem hj'))
                (hwadt.2 _ (List.getElem_mem hj))
                (hs₂.get j hj₀ hj') (hs₁.get j hj₀ hj))
          · intro k hk
            have hk₀ : k < υs.length := by omega
            have hk' : k < ωs'.length := by omega
            exact ihυ υs[k] (List.getElem_mem hk₀)
              (hwa.2.2 _ (List.getElem_mem hk)) (hwb.2.2 _ (List.getElem_mem hk'))
              (hu₁.get k hk₀ hk) (hu₂.get k hk₀ hk')
  | bot _ _ =>
      intro a' b' hwa hwb hra hrb
      match a', b' with
      | .bot _, .bot _ =>
          simp only [KillRel] at hra hrb
          rw [Value.WellFormed.bot_iff] at hwa hwb
          exact .bot rfl rfl (.bot rfl)
            (Compat.symm (Compat.bot rfl
              (Compat.ofShape hwa hwb (hra.symm.trans hrb))))

/-- Building a `KillRel` between two folded ADTs out of one between their type
    arguments; used by every rule with an ADT-header premise. -/
theorem KillRel.adtHeader {Γ' : LftCtx} {T : String} {αs : List (Option Lifetime)}
    {as bs : List Value} (h : KillRels Γ' as bs) :
    KillRel Γ' (.adt T αs as) (.adt T (αs.map Γ'.killOpt) bs) := ⟨rfl, rfl, h⟩

/-! ### Shared subtyping survives `KillRel` -/

set_option maxHeartbeats 1000000 in
/-- **Shared subtyping is preserved by nullifying the lifetimes `Γ'` does not
    keep live** (and, with them, by replacing bottom payloads at equal shape).

    `hclosed` is what makes `Lft-Assum` survive, `hlive` what makes the premise
    of `SharedSubtype-MutableLoan-Right` — which sits at `Γ.kill α` — survive
    when `α` is nullified: `α` was then already dead in `Γ`, so killing it was a
    no-op. -/
theorem SharedSubtype.killRel {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ' Γ : LftCtx} {a b : Value} (h : SharedSubtype D Δ Γ a b) :
    LftCtx.UpClosed Γ Γ' → (∀ x : Lifetime, LftLive Γ x → LftLive Γ' x) →
    ∀ {a' b' : Value}, a.WellFormed D Δ → b.WellFormed D Δ →
      a'.WellFormed D Δ → b'.WellFormed D Δ →
      KillRel Γ' a a' → KillRel Γ' b b' → SharedSubtype D Δ Γ a' b' := by
  refine SharedSubtype.rec
    (motive_1 := fun Γ a b _ =>
      LftCtx.UpClosed Γ Γ' → (∀ x : Lifetime, LftLive Γ x → LftLive Γ' x) →
      ∀ {a' b' : Value}, a.WellFormed D Δ → b.WellFormed D Δ →
        a'.WellFormed D Δ → b'.WellFormed D Δ →
        KillRel Γ' a a' → KillRel Γ' b b' → SharedSubtype D Δ Γ a' b')
    (motive_2 := fun Γ q τ τ' _ =>
      LftCtx.UpClosed Γ Γ' → (∀ x : Lifetime, LftLive Γ x → LftLive Γ' x) →
      ∀ {σ σ' : Value}, τ.WellFormed D Δ → τ'.WellFormed D Δ →
        σ.WellFormed D Δ → σ'.WellFormed D Δ →
        KillRel Γ' τ σ → KillRel Γ' τ' σ' → SharedSubtypeV D Δ Γ q σ σ')
    ?refl ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?box ?tuple ?bot
    ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft ?shrLoanLeft
    ?mutLoanRight ?shrLoanRight ?adt ?cons ?consAdt ?adtStruct
    ?covariant ?contravariant ?invariant h
  case refl =>
      intro _ _ _ he _ _ a' b' _ _ hwa' hwb' hra hrb
      subst he
      exact KillRel.sharedSubtypeDiag _ hwa' hwb' hra hrb
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ he₀ he₁ hlft hcp _ ih hclosed hlive a' b'
        hwa hwb hwa' hwb' hra hrb
      subst he₀; subst he₁
      match a', b' with
      | .mutBorrow _ _ _, .mutBorrow _ _ _ =>
          simp only [KillRel] at hra hrb
          obtain ⟨hl₁, hp₁, hc₁⟩ := hra
          obtain ⟨hl₂, hp₂, hc₂⟩ := hrb
          subst hl₁; subst hl₂
          rw [Value.WellFormed.mutBorrow_iff] at hwa hwb hwa' hwb'
          exact .mutBorrow rfl rfl (LftLe.killOutside hclosed hlft)
            (Compat.killRel hwa.2.1 hwb.2.1 hwa'.2.1 hwb'.2.1 hp₁ hp₂ hcp)
            (ih hclosed hlive hwa.2.2 hwb.2.2 hwa'.2.2 hwb'.2.2 hc₁ hc₂)
  case shrBorrow =>
      intro _ _ _ _ _ _ _ he₀ he₁ hlft _ ih hclosed hlive a' b'
        hwa hwb hwa' hwb' hra hrb
      subst he₀; subst he₁
      match a', b' with
      | .shrBorrow _ _, .shrBorrow _ _ =>
          simp only [KillRel] at hra hrb
          obtain ⟨hl₁, h₁⟩ := hra
          obtain ⟨hl₂, h₂⟩ := hrb
          subst hl₁; subst hl₂
          rw [Value.WellFormed.shrBorrow_iff] at hwa hwb hwa' hwb'
          exact .shrBorrow rfl rfl (LftLe.killOutside hclosed hlft)
            (ih hclosed hlive hwa hwb hwa' hwb' h₁ h₂)
  case mutLoan =>
      intro _ _ _ _ _ _ _ he₀ he₁ hlft _ ih hclosed hlive a' b'
        hwa hwb hwa' hwb' hra hrb
      subst he₀; subst he₁
      match a', b' with
      | .mutLoan _ _, .mutLoan _ _ =>
          simp only [KillRel] at hra hrb
          obtain ⟨hl₁, h₁⟩ := hra
          obtain ⟨hl₂, h₂⟩ := hrb
          subst hl₁; subst hl₂
          rw [Value.WellFormed.mutLoan_iff] at hwa hwb hwa' hwb'
          exact .mutLoan rfl rfl (LftLe.killOutside hclosed hlft)
            (ih hclosed hlive hwa hwb hwa' hwb' h₁ h₂)
  case shrLoan =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih hclosed hlive a' b'
        hwa hwb hwa' hwb' hra hrb
      subst he₀; subst he₁
      match a', b' with
      | .shrLoan _ _, .shrLoan _ _ =>
          simp only [KillRel] at hra hrb
          obtain ⟨_, h₁⟩ := hra
          obtain ⟨_, h₂⟩ := hrb
          rw [Value.WellFormed.shrLoan_iff] at hwa hwb hwa' hwb'
          exact .shrLoan rfl rfl (ih hclosed hlive hwa hwb hwa' hwb' h₁ h₂)
  case box =>
      intro _ _ _ _ _ he₀ he₁ _ ih hclosed hlive a' b'
        hwa hwb hwa' hwb' hra hrb
      subst he₀; subst he₁
      match a', b' with
      | .box _, .box _ =>
          simp only [KillRel] at hra hrb
          rw [Value.WellFormed.box_iff] at hwa hwb hwa' hwb'
          exact .box rfl rfl (ih hclosed hlive hwa hwb hwa' hwb' hra hrb)
  case tuple =>
      intro _ _ _ τs τs' he₀ he₁ hlen _ ih hclosed hlive a' b'
        hwa hwb hwa' hwb' hra hrb
      subst he₀; subst he₁
      match a', b' with
      | .tuple σs, .tuple σs' =>
          simp only [KillRel] at hra hrb
          rw [Value.WellFormed.tuple_iff] at hwa hwb hwa' hwb'
          have hl₁ := hra.length
          have hl₂ := hrb.length
          refine .tuple rfl rfl (by omega) ?_
          intro i hi
          have hi₀ : i < τs.length := by omega
          have hi₁ : i < τs'.length := by omega
          have hi' : i < σs'.length := by omega
          exact ih i hi₀ hclosed hlive
            (hwa _ (List.getElem_mem hi₀)) (hwb _ (List.getElem_mem hi₁))
            (hwa' _ (List.getElem_mem hi)) (hwb' _ (List.getElem_mem hi'))
            (hra.get i hi₀ hi) (hrb.get i hi₁ hi')
  case bot =>
      intro _ _ _ _ _ he₀ he₁ hcp _ _ a' b' hwa hwb hwa' hwb' hra hrb
      subst he₀; subst he₁
      match b' with
      | .bot _ =>
          simp only [KillRel] at hrb
          rw [Value.WellFormed.bot_iff] at hwb hwb'
          exact .bot rfl rfl
            (Compat.trans (Compat.symm (KillRel.toCompat hwa hwa' hra))
              (Compat.trans hcp (Compat.ofShape hwb hwb' hrb)))
  case mutBorrowDeadRight =>
      intro _ _ _ _ _ _ he₁ hdead hcp hclosed _ a' b' hwa hwb hwa' hwb' hra hrb
      subst he₁
      match b' with
      | .mutBorrow _ _ _ =>
          have hrb' := hrb
          simp only [KillRel] at hrb'
          obtain ⟨hl, _, _⟩ := hrb'
          subst hl
          exact .mutBorrowDeadRight rfl (LftDead.killOutside hclosed hdead)
            (Compat.killRel hwa hwb hwa' hwb' hra hrb hcp)
  case shrBorrowDeadRight =>
      intro _ _ _ _ _ he₁ hdead hcp hclosed _ a' b' hwa hwb hwa' hwb' hra hrb
      subst he₁
      match b' with
      | .shrBorrow _ _ =>
          have hrb' := hrb
          simp only [KillRel] at hrb'
          obtain ⟨hl, _⟩ := hrb'
          subst hl
          exact .shrBorrowDeadRight rfl (LftDead.killOutside hclosed hdead)
            (Compat.killRel hwa hwb hwa' hwb' hra hrb hcp)
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ he₀ he₁ hdead _ ih hclosed hlive a' b'
        hwa hwb hwa' hwb' hra hrb
      subst he₀; subst he₁
      match a' with
      | .mutLoan _ _ =>
          simp only [KillRel] at hra
          obtain ⟨hl, h₁⟩ := hra
          subst hl
          rw [Value.WellFormed.mutLoan_iff] at hwa hwa'
          exact .mutLoanDeadLeft rfl rfl (LftDead.killOutside hclosed hdead)
            (ih hclosed hlive hwa hwb hwa' hwb' h₁ hrb)
  case shrLoanLeft =>
      intro _ _ _ _ _ _ he₀ he₁ _ ih hclosed hlive a' b'
        hwa hwb hwa' hwb' hra hrb
      subst he₀; subst he₁
      match a' with
      | .shrLoan _ _ =>
          simp only [KillRel] at hra
          obtain ⟨_, h₁⟩ := hra
          rw [Value.WellFormed.shrLoan_iff] at hwa hwa'
          exact .shrLoanLeft rfl rfl (ih hclosed hlive hwa hwb hwa' hwb' h₁ hrb)
  case mutLoanRight =>
      intro _ _ _ α _ _ he₀ he₁ _ ih hclosed hlive a' b'
        hwa hwb hwa' hwb' hra hrb
      subst he₀; subst he₁
      match b' with
      | .mutLoan _ _ =>
          simp only [KillRel] at hrb
          obtain ⟨hl, h₁⟩ := hrb
          subst hl
          rw [Value.WellFormed.mutLoan_iff] at hwb hwb'
          exact .mutLoanRight rfl rfl
            ((ih (hclosed.kill α) (fun x hx => hlive x (LftLive.of_kill hx))
              hwa hwb hwa' hwb' hra h₁).mono (Ctx.Le.kill_killOpt hlive))
  case shrLoanRight =>
      intro _ _ _ _ _ _ he₀ he₁ _ ih hclosed hlive a' b'
        hwa hwb hwa' hwb' hra hrb
      subst he₀; subst he₁
      match b' with
      | .shrLoan _ _ =>
          simp only [KillRel] at hrb
          obtain ⟨_, h₁⟩ := hrb
          rw [Value.WellFormed.shrLoan_iff] at hwb hwb'
          exact .shrLoanRight rfl rfl (ih hclosed hlive hwa hwb hwa' hwb' hra h₁)
  case adt =>
      intro _ _ _ _ _ αs αs' τs τs' he₀ he₁ hd hlenα hα _ _ ih hclosed hlive a' b'
        hwa hwb hwa' hwb' hra hrb
      subst he₀; subst he₁
      match a', b' with
      | .adt _ _ σs, .adt _ _ σs' =>
          simp only [KillRel] at hra hrb
          obtain ⟨hT₁, hα₁, hs₁⟩ := hra
          obtain ⟨hT₂, hα₂, hs₂⟩ := hrb
          subst hT₁; subst hT₂; subst hα₁; subst hα₂
          rw [Value.WellFormed.adt_iff] at hwa hwb hwa' hwb'
          have hl₁ := hs₁.length
          have hl₂ := hs₂.length
          refine .adt rfl rfl hd (by simp only [List.length_map]; exact hlenα) ?_
            (by omega) ?_
          · intro i hi
            simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact LftComp.killOutside hclosed (hα i hi)
          · intro j hj
            have hj₀ : j < τs.length := by omega
            have hj₁ : j < τs'.length := by omega
            have hj' : j < σs'.length := by omega
            exact ih j hj₀ hclosed hlive
              (hwa.2 _ (List.getElem_mem hj₀)) (hwb.2 _ (List.getElem_mem hj₁))
              (hwa'.2 _ (List.getElem_mem hj)) (hwb'.2 _ (List.getElem_mem hj'))
              (hs₁.get j hj₀ hj) (hs₂.get j hj₁ hj')
  case cons =>
      intro _ _ _ _ _ _ _ τs τs' υs υs' he₀ he₁ _ _ _ ihadt ihυ hclosed hlive
        a' b' hwa hwb hwa' hwb' hra hrb
      subst he₀; subst he₁
      match a', b' with
      | .cons _ _ _ σs ωs, .cons _ _ _ σs' ωs' =>
          simp only [KillRel] at hra hrb
          obtain ⟨hT₁, hn₁, hα₁, hs₁, hu₁⟩ := hra
          obtain ⟨hT₂, hn₂, hα₂, hs₂, hu₂⟩ := hrb
          subst hT₁; subst hT₂; subst hn₁; subst hn₂; subst hα₁; subst hα₂
          rw [Value.WellFormed.cons_iff] at hwa hwb hwa' hwb'
          have hm₁ := hu₁.length
          have hm₂ := hu₂.length
          refine .cons rfl rfl
            (ihadt hclosed hlive hwa.1 hwb.1 hwa'.1 hwb'.1
              (KillRel.adtHeader hs₁) (KillRel.adtHeader hs₂))
            (by omega) ?_
          intro k hk
          have hk₀ : k < υs.length := by omega
          have hk₁ : k < υs'.length := by omega
          have hk' : k < ωs'.length := by omega
          exact ihυ k hk₀ hclosed hlive
            (hwa.2.2 _ (List.getElem_mem hk₀)) (hwb.2.2 _ (List.getElem_mem hk₁))
            (hwa'.2.2 _ (List.getElem_mem hk)) (hwb'.2.2 _ (List.getElem_mem hk'))
            (hu₁.get k hk₀ hk) (hu₂.get k hk₁ hk')
  case consAdt =>
      intro _ _ _ T T_d n αs αs' τs τs' υs _ he₀ he₁ hd _ hn hf hlenυ _ ihadt ihυ
        hclosed hlive a' b' hwa hwb hwa' hwb' hra hrb
      subst he₀; subst he₁; subst hf
      match a', b' with
      | .cons _ _ _ σs ωs, .adt _ _ σs' =>
          simp only [KillRel] at hra hrb
          obtain ⟨hT₁, hn₁, hα₁, hs₁, hu₁⟩ := hra
          obtain ⟨hT₂, hα₂, hs₂⟩ := hrb
          subst hT₁; subst hT₂; subst hn₁; subst hα₁; subst hα₂
          rw [Value.WellFormed.cons_iff] at hwa hwa'
          have hfr : KillRels Γ' (T_d.fieldTypes n αs' τs')
              (T_d.fieldTypes n (αs'.map Γ'.killOpt) σs') :=
            KillRels.fieldTypes hs₂
          have hm₁ := hu₁.length
          have hmf := hfr.length
          refine .consAdt rfl rfl hd
            (ihadt hclosed hlive hwa.1 hwb hwa'.1 hwb'
              (KillRel.adtHeader hs₁) (KillRel.adtHeader hs₂))
            hn rfl (by omega) ?_
          intro k hk
          have hk₀ : k < υs.length := by omega
          have hkf : k < (T_d.fieldTypes n αs' τs').length := by omega
          have hkf' : k < (T_d.fieldTypes n
              (αs'.map Γ'.killOpt) σs').length := by omega
          exact ihυ k hk₀ hclosed hlive
            (hwa.2.2 _ (List.getElem_mem hk₀))
            (TypeDecl.fieldTypes_wellFormed hD hd hwb k hkf)
            (hwa'.2.2 _ (List.getElem_mem hk))
            (TypeDecl.fieldTypes_wellFormed hD hd hwb' k hkf')
            (hu₁.get k hk₀ hk) (hfr.get k hkf hkf')
  case adtStruct =>
      intro _ _ _ T T_d αs _ τs _ υs _ he₀ he₁ hd hone _ hf hlenυ _ ihadt ihυ
        hclosed hlive a' b' hwa hwb hwa' hwb' hra hrb
      subst he₀; subst he₁; subst hf
      match a', b' with
      | .adt _ _ σs, .cons _ _ _ σs' ωs =>
          simp only [KillRel] at hra hrb
          obtain ⟨hT₁, hα₁, hs₁⟩ := hra
          obtain ⟨hT₂, hn₂, hα₂, hs₂, hu₂⟩ := hrb
          subst hT₁; subst hT₂; subst hn₂; subst hα₁; subst hα₂
          rw [Value.WellFormed.cons_iff] at hwb hwb'
          have hfr : KillRels Γ' (T_d.fieldTypes 0 αs τs)
              (T_d.fieldTypes 0 (αs.map Γ'.killOpt) σs) :=
            KillRels.fieldTypes hs₁
          have hm₂ := hu₂.length
          have hmf := hfr.length
          refine .adtStruct rfl rfl hd hone
            (ihadt hclosed hlive hwa hwb.1 hwa' hwb'.1
              (KillRel.adtHeader hs₁) (KillRel.adtHeader hs₂))
            rfl (by omega) ?_
          intro k hk
          have hkf : k < (T_d.fieldTypes 0 αs τs).length := by omega
          have hk₀ : k < υs.length := by omega
          have hk' : k < ωs.length := by omega
          exact ihυ k hkf hclosed hlive
            (TypeDecl.fieldTypes_wellFormed hD hd hwa k hkf)
            (hwb.2.2 _ (List.getElem_mem hk₀))
            (TypeDecl.fieldTypes_wellFormed hD hd hwa' k hk)
            (hwb'.2.2 _ (List.getElem_mem hk'))
            (hfr.get k hkf hk) (hu₂.get k hk₀ hk')
  case covariant =>
      intro _ _ _ _ ih hclosed hlive σ σ' hwa hwb hwa' hwb' hra hrb
      exact .covariant (ih hclosed hlive hwa hwb hwa' hwb' hra hrb)
  case contravariant =>
      intro _ _ _ _ ih hclosed hlive σ σ' hwa hwb hwa' hwb' hra hrb
      exact .contravariant (ih hclosed hlive hwb hwa hwb' hwa' hrb hra)
  case invariant =>
      intro _ _ _ _ _ ih₀ ih₁ hclosed hlive σ σ' hwa hwb hwa' hwb' hra hrb
      exact .invariant (ih₀ hclosed hlive hwa hwb hwa' hwb' hra hrb)
        (ih₁ hclosed hlive hwb hwa hwb' hwa' hrb hra)

/-! ### Subtyping and forgettability survive `KillRel`

The unsized statement. It is proved first because `Forgettable`'s
`Forgettable-MutableBorrow` premise is a `Subtype`, so the two judgements must
be handled in one induction; the sized mirror below then reuses the
`Forgettable` half unchanged. -/

/-! ### Subtyping and forgettability survive `KillRel`

The unsized statement. `Forgettable`'s `Forgettable-MutableBorrow` premise is a
`Subtype`, so the two judgements have to be handled in one induction; the sized
mirror below then reuses the `Forgettable` half unchanged.

Both theorems run the *same* case analysis under different recursors, so the
cases are held once in a macro, as for `substDeclCases`. -/

local syntax "killRelCases" : tactic

set_option hygiene false in
public meta section
macro_rules
  | `(tactic| killRelCases) => `(tactic| (
      case transRule =>
          intro _ _ _ _ _ h₀ _ ih₀ ih₁ hclosed hlive a' b' hwa hwb hwa' hwb' hra hrb
          have hwm : _ := (Subtype.wellFormed_compat hD h₀).1.mp hwa
          exact .transRule
            (ih₀ hclosed hlive hwa hwm hwa'
              (Value.wellFormed_killOutside hD hwm) hra (KillRel.killOutside Γ' _))
            (ih₁ hclosed hlive hwm hwb
              (Value.wellFormed_killOutside hD hwm) hwb'
              (KillRel.killOutside Γ' _) hrb)
      case mutBorrow =>
          intro _ _ _ _ _ _ _ _ _ _ he₀ he₁ hlft _ _ ihp ihc hclosed hlive a' b'
            hwa hwb hwa' hwb' hra hrb
          subst he₀; subst he₁
          match a', b' with
          | .mutBorrow _ _ _, .mutBorrow _ _ _ =>
              simp only [KillRel] at hra hrb
              obtain ⟨hl₁, hp₁, hc₁⟩ := hra
              obtain ⟨hl₂, hp₂, hc₂⟩ := hrb
              subst hl₁; subst hl₂
              rw [Value.WellFormed.mutBorrow_iff] at hwa hwb hwa' hwb'
              have hsp : _ :=
                ihp hclosed hlive hwb.2.1 hwa.2.1 hwb'.2.1 hwa'.2.1 hp₂ hp₁
              have hsc : _ :=
                ihc hclosed hlive hwa.2.2 hwb.2.2 hwa'.2.2 hwb'.2.2 hc₁ hc₂
              rw [Finset.image_empty] at hsp hsc
              exact .mutBorrow rfl rfl (LftLe.killOutside hclosed hlft) hsp hsc
      case shrBorrow =>
          intro _ _ _ _ _ _ _ _ he₀ he₁ hlft hss hclosed hlive a' b'
            hwa hwb hwa' hwb' hra hrb
          subst he₀; subst he₁
          match a', b' with
          | .shrBorrow _ _, .shrBorrow _ _ =>
              simp only [KillRel] at hra hrb
              obtain ⟨hl₁, h₁⟩ := hra
              obtain ⟨hl₂, h₂⟩ := hrb
              subst hl₁; subst hl₂
              rw [Value.WellFormed.shrBorrow_iff] at hwa hwb hwa' hwb'
              exact .shrBorrow rfl rfl (LftLe.killOutside hclosed hlft)
                (SharedSubtype.killRel hD hss hclosed hlive hwa hwb hwa' hwb' h₁ h₂)
      case mutLoan =>
          intro _ _ _ _ _ _ _ _ he₀ he₁ hlft _ ih hclosed hlive a' b'
            hwa hwb hwa' hwb' hra hrb
          subst he₀; subst he₁
          match a', b' with
          | .mutLoan _ _, .mutLoan _ _ =>
              simp only [KillRel] at hra hrb
              obtain ⟨hl₁, h₁⟩ := hra
              obtain ⟨hl₂, h₂⟩ := hrb
              subst hl₁; subst hl₂
              rw [Value.WellFormed.mutLoan_iff] at hwa hwb hwa' hwb'
              exact .mutLoan rfl rfl (LftLe.killOutside hclosed hlft)
                (ih hclosed hlive hwa hwb hwa' hwb' h₁ h₂)
      case shrLoan =>
          intro _ _ _ _ _ _ _ _ he₀ he₁ hlft _ ih hclosed hlive a' b'
            hwa hwb hwa' hwb' hra hrb
          subst he₀; subst he₁
          match a', b' with
          | .shrLoan _ _, .shrLoan _ _ =>
              simp only [KillRel] at hra hrb
              obtain ⟨hl₁, h₁⟩ := hra
              obtain ⟨hl₂, h₂⟩ := hrb
              subst hl₁; subst hl₂
              rw [Value.WellFormed.shrLoan_iff] at hwa hwb hwa' hwb'
              have hin : _ := ih hclosed hlive hwa hwb hwa' hwb' h₁ h₂
              rw [Finset.image_insert] at hin
              exact .shrLoan rfl rfl (LftLe.killOutside hclosed hlft) hin
      case shrLoanSubsumed =>
          intro _ _ _ _ _ _ _ _ he₀ he₁ hmem hlft _ ih hclosed hlive a' b'
            hwa hwb hwa' hwb' hra hrb
          subst he₀; subst he₁
          match a' with
          | .shrLoan _ _ =>
              simp only [KillRel] at hra
              obtain ⟨hl, h₁⟩ := hra
              subst hl
              rw [Value.WellFormed.shrLoan_iff] at hwa hwa'
              exact .shrLoanSubsumed rfl rfl (Finset.mem_image_of_mem _ hmem)
                (LftLe.killOutside hclosed hlft)
                (ih hclosed hlive hwa hwb hwa' hwb' h₁ hrb)
      case box =>
          intro _ _ _ _ _ _ he₀ he₁ _ ih hclosed hlive a' b'
            hwa hwb hwa' hwb' hra hrb
          subst he₀; subst he₁
          match a', b' with
          | .box _, .box _ =>
              simp only [KillRel] at hra hrb
              rw [Value.WellFormed.box_iff] at hwa hwb hwa' hwb'
              exact .box rfl rfl (ih hclosed hlive hwa hwb hwa' hwb' hra hrb)
      case tuple =>
          intro _ _ _ _ τs τs' he₀ he₁ hlen _ ih hclosed hlive a' b'
            hwa hwb hwa' hwb' hra hrb
          subst he₀; subst he₁
          match a', b' with
          | .tuple σs, .tuple σs' =>
              simp only [KillRel] at hra hrb
              rw [Value.WellFormed.tuple_iff] at hwa hwb hwa' hwb'
              have hl₁ := hra.length
              have hl₂ := hrb.length
              refine .tuple rfl rfl (by omega) ?_
              intro i hi
              have hi₀ : i < τs.length := by omega
              have hi₁ : i < τs'.length := by omega
              have hi' : i < σs'.length := by omega
              exact ih i hi₀ hclosed hlive
                (hwa _ (List.getElem_mem hi₀)) (hwb _ (List.getElem_mem hi₁))
                (hwa' _ (List.getElem_mem hi)) (hwb' _ (List.getElem_mem hi'))
                (hra.get i hi₀ hi) (hrb.get i hi₁ hi')
      case bot =>
          intro _ _ _ _ _ _ he₀ he₁ _ hcp ihf hclosed hlive a' b'
            hwa hwb hwa' hwb' hra hrb
          subst he₀; subst he₁
          match b' with
          | .bot _ =>
              simp only [KillRel] at hrb
              rw [Value.WellFormed.bot_iff] at hwb hwb'
              exact .bot rfl rfl (ihf hclosed hlive hwa hwa' hra)
                (Compat.trans (Compat.ofShape hwb' hwb hrb.symm)
                  (Compat.trans hcp (KillRel.toCompat hwa hwa' hra)))
      case mutBorrowDeadRight =>
          intro _ _ _ _ _ _ _ he₁ hdead _ hpc hc ihf hclosed hlive a' b'
            hwa hwb hwa' hwb' hra hrb
          subst he₁
          match b' with
          | .mutBorrow _ _ _ =>
              have hrb' := hrb
              simp only [KillRel] at hrb'
              obtain ⟨hl, hp, hc'⟩ := hrb'
              subst hl
              have hwbi := hwb
              have hwbi' := hwb'
              rw [Value.WellFormed.mutBorrow_iff] at hwbi hwbi'
              exact .mutBorrowDeadRight rfl (LftDead.killOutside hclosed hdead)
                (ihf hclosed hlive hwa hwa' hra)
                (Compat.killRel hwbi.2.1 hwbi.2.2 hwbi'.2.1 hwbi'.2.2 hp hc' hpc)
                (Compat.killRel hwa hwb hwa' hwb' hra hrb hc)
      case shrBorrowDeadRight =>
          intro _ _ _ _ _ _ he₁ hdead _ hc ihf hclosed hlive a' b'
            hwa hwb hwa' hwb' hra hrb
          subst he₁
          match b' with
          | .shrBorrow _ _ =>
              have hrb' := hrb
              simp only [KillRel] at hrb'
              obtain ⟨hl, _⟩ := hrb'
              subst hl
              exact .shrBorrowDeadRight rfl (LftDead.killOutside hclosed hdead)
                (ihf hclosed hlive hwa hwa' hra)
                (Compat.killRel hwa hwb hwa' hwb' hra hrb hc)
      case mutLoanDeadLeft =>
          intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih hclosed hlive a' b'
            hwa hwb hwa' hwb' hra hrb
          subst he₀; subst he₁
          match a' with
          | .mutLoan _ _ =>
              simp only [KillRel] at hra
              obtain ⟨hl, h₁⟩ := hra
              subst hl
              rw [Value.WellFormed.mutLoan_iff] at hwa hwa'
              exact .mutLoanDeadLeft rfl rfl (LftDead.killOutside hclosed hdead)
                (ih hclosed hlive hwa hwb hwa' hwb' h₁ hrb)
      case shrLoanDeadLeft =>
          intro _ _ _ _ _ _ _ he₀ he₁ hdead _ ih hclosed hlive a' b'
            hwa hwb hwa' hwb' hra hrb
          subst he₀; subst he₁
          match a' with
          | .shrLoan _ _ =>
              simp only [KillRel] at hra
              obtain ⟨hl, h₁⟩ := hra
              subst hl
              rw [Value.WellFormed.shrLoan_iff] at hwa hwa'
              exact .shrLoanDeadLeft rfl rfl (LftDead.killOutside hclosed hdead)
                (ih hclosed hlive hwa hwb hwa' hwb' h₁ hrb)
      case mutLoanRight =>
          intro _ _ _ _ α _ _ he₀ he₁ _ _ ih ihf hclosed hlive a' b'
            hwa hwb hwa' hwb' hra hrb
          subst he₀; subst he₁
          match b' with
          | .mutLoan _ _ =>
              simp only [KillRel] at hrb
              obtain ⟨hl, h₁⟩ := hrb
              subst hl
              rw [Value.WellFormed.mutLoan_iff] at hwb hwb'
              exact .mutLoanRight rfl rfl
                ((ih (hclosed.kill α) (fun x hx => hlive x (LftLive.of_kill hx))
                  hwa hwb hwa' hwb' hra h₁).mono (Ctx.Le.kill_killOpt hlive))
                (ihf hclosed hlive hwa hwa' hra)
      case mutLoanSame =>
          intro _ _ _ _ _ _ _ he₀ he₁ _ ih hclosed hlive a' b'
            hwa hwb hwa' hwb' hra hrb
          subst he₀; subst he₁
          match b' with
          | .mutLoan _ _ =>
              simp only [KillRel] at hrb
              obtain ⟨_, h₁⟩ := hrb
              rw [Value.WellFormed.mutLoan_iff] at hwb hwb'
              exact .mutLoanSame rfl rfl (ih hclosed hlive hwa hwb hwa' hwb' hra h₁)
      case shrLoanRight =>
          intro _ _ _ _ _ _ _ he₀ he₁ _ ih hclosed hlive a' b'
            hwa hwb hwa' hwb' hra hrb
          subst he₀; subst he₁
          match b' with
          | .shrLoan _ _ =>
              simp only [KillRel] at hrb
              obtain ⟨hl, h₁⟩ := hrb
              subst hl
              rw [Value.WellFormed.shrLoan_iff] at hwb hwb'
              have hin : _ := ih hclosed hlive hwa hwb hwa' hwb' hra h₁
              rw [Finset.image_insert] at hin
              exact .shrLoanRight rfl rfl hin
      case adt =>
          intro _ _ _ _ _ _ αs αs' τs τs' he₀ he₁ hd hlenα hα _ _ ih hclosed hlive a' b'
            hwa hwb hwa' hwb' hra hrb
          subst he₀; subst he₁
          match a', b' with
          | .adt _ _ σs, .adt _ _ σs' =>
              simp only [KillRel] at hra hrb
              obtain ⟨hT₁, hα₁, hs₁⟩ := hra
              obtain ⟨hT₂, hα₂, hs₂⟩ := hrb
              subst hT₁; subst hT₂; subst hα₁; subst hα₂
              rw [Value.WellFormed.adt_iff] at hwa hwb hwa' hwb'
              have hl₁ := hs₁.length
              have hl₂ := hs₂.length
              refine .adt rfl rfl hd (by simp only [List.length_map]; exact hlenα) ?_
                (by omega) ?_
              · intro i hi
                simp only [List.length_map] at hi
                simp only [List.getElem_map]
                exact LftComp.killOutside hclosed (hα i hi)
              · intro j hj
                have hj₀ : j < τs.length := by omega
                have hj₁ : j < τs'.length := by omega
                have hj' : j < σs'.length := by omega
                exact ih j hj₀ hclosed hlive
                  (hwa.2 _ (List.getElem_mem hj₀)) (hwb.2 _ (List.getElem_mem hj₁))
                  (hwa'.2 _ (List.getElem_mem hj)) (hwb'.2 _ (List.getElem_mem hj'))
                  (hs₁.get j hj₀ hj) (hs₂.get j hj₁ hj')
      case cons =>
          intro _ _ _ _ _ _ _ _ _ _ υs υs' he₀ he₁ _ _ _ ihadt ihυ hclosed hlive
            a' b' hwa hwb hwa' hwb' hra hrb
          subst he₀; subst he₁
          match a', b' with
          | .cons _ _ _ σs ωs, .cons _ _ _ σs' ωs' =>
              simp only [KillRel] at hra hrb
              obtain ⟨hT₁, hn₁, hα₁, hs₁, hu₁⟩ := hra
              obtain ⟨hT₂, hn₂, hα₂, hs₂, hu₂⟩ := hrb
              subst hT₁; subst hT₂; subst hn₁; subst hn₂; subst hα₁; subst hα₂
              rw [Value.WellFormed.cons_iff] at hwa hwb hwa' hwb'
              have hm₁ := hu₁.length
              have hm₂ := hu₂.length
              refine .cons rfl rfl
                (ihadt hclosed hlive hwa.1 hwb.1 hwa'.1 hwb'.1
                  (KillRel.adtHeader hs₁) (KillRel.adtHeader hs₂))
                (by omega) ?_
              intro k hk
              have hk₀ : k < υs.length := by omega
              have hk₁ : k < υs'.length := by omega
              have hk' : k < ωs'.length := by omega
              exact ihυ k hk₀ hclosed hlive
                (hwa.2.2 _ (List.getElem_mem hk₀)) (hwb.2.2 _ (List.getElem_mem hk₁))
                (hwa'.2.2 _ (List.getElem_mem hk)) (hwb'.2.2 _ (List.getElem_mem hk'))
                (hu₁.get k hk₀ hk) (hu₂.get k hk₁ hk')
      case consAdt =>
          intro _ _ _ _ T T_d n _ αs' _ τs' υs _ he₀ he₁ hd _ hn hf _ _ ihadt ihυ
            hclosed hlive a' b' hwa hwb hwa' hwb' hra hrb
          subst he₀; subst he₁; subst hf
          match a', b' with
          | .cons _ _ _ σs ωs, .adt _ _ σs' =>
              simp only [KillRel] at hra hrb
              obtain ⟨hT₁, hn₁, hα₁, hs₁, hu₁⟩ := hra
              obtain ⟨hT₂, hα₂, hs₂⟩ := hrb
              subst hT₁; subst hT₂; subst hn₁; subst hα₁; subst hα₂
              rw [Value.WellFormed.cons_iff] at hwa hwa'
              have hfr : KillRels Γ' (T_d.fieldTypes n αs' τs')
                  (T_d.fieldTypes n (αs'.map Γ'.killOpt) σs') :=
                KillRels.fieldTypes hs₂
              have hm₁ := hu₁.length
              have hmf := hfr.length
              refine .consAdt rfl rfl hd
                (ihadt hclosed hlive hwa.1 hwb hwa'.1 hwb'
                  (KillRel.adtHeader hs₁) (KillRel.adtHeader hs₂))
                hn rfl (by omega) ?_
              intro k hk
              have hk₀ : k < υs.length := by omega
              have hkf : k < (T_d.fieldTypes n αs' τs').length := by omega
              have hkf' : k < (T_d.fieldTypes n
                  (αs'.map Γ'.killOpt) σs').length := by omega
              exact ihυ k hk₀ hclosed hlive
                (hwa.2.2 _ (List.getElem_mem hk₀))
                (TypeDecl.fieldTypes_wellFormed hD hd hwb k hkf)
                (hwa'.2.2 _ (List.getElem_mem hk))
                (TypeDecl.fieldTypes_wellFormed hD hd hwb' k hkf')
                (hu₁.get k hk₀ hk) (hfr.get k hkf hkf')
      case adtStruct =>
          intro _ _ _ _ T T_d αs _ τs _ υs _ he₀ he₁ hd hone _ hf hlenυ _ ihadt ihυ
            hclosed hlive a' b' hwa hwb hwa' hwb' hra hrb
          subst he₀; subst he₁; subst hf
          match a', b' with
          | .adt _ _ σs, .cons _ _ _ σs' ωs =>
              simp only [KillRel] at hra hrb
              obtain ⟨hT₁, hα₁, hs₁⟩ := hra
              obtain ⟨hT₂, hn₂, hα₂, hs₂, hu₂⟩ := hrb
              subst hT₁; subst hT₂; subst hn₂; subst hα₁; subst hα₂
              rw [Value.WellFormed.cons_iff] at hwb hwb'
              have hfr : KillRels Γ' (T_d.fieldTypes 0 αs τs)
                  (T_d.fieldTypes 0 (αs.map Γ'.killOpt) σs) :=
                KillRels.fieldTypes hs₁
              have hm₂ := hu₂.length
              have hmf := hfr.length
              refine .adtStruct rfl rfl hd hone
                (ihadt hclosed hlive hwa hwb.1 hwa' hwb'.1
                  (KillRel.adtHeader hs₁) (KillRel.adtHeader hs₂))
                rfl (by omega) ?_
              intro k hk
              have hkf : k < (T_d.fieldTypes 0 αs τs).length := by omega
              have hk₀ : k < υs.length := by omega
              have hk' : k < ωs.length := by omega
              exact ihυ k hkf hclosed hlive
                (TypeDecl.fieldTypes_wellFormed hD hd hwa k hkf)
                (hwb.2.2 _ (List.getElem_mem hk₀))
                (TypeDecl.fieldTypes_wellFormed hD hd hwa' k hk)
                (hwb'.2.2 _ (List.getElem_mem hk'))
                (hfr.get k hkf hk) (hu₂.get k hk₀ hk')
      case covariant =>
          intro _ _ _ _ ih hclosed hlive σ σ' hwa hwb hwa' hwb' hra hrb
          exact .covariant (ih hclosed hlive hwa hwb hwa' hwb' hra hrb)
      case contravariant =>
          intro _ _ _ _ ih hclosed hlive σ σ' hwa hwb hwa' hwb' hra hrb
          exact .contravariant (ih hclosed hlive hwb hwa hwb' hwa' hrb hra)
      case invariant =>
          intro _ _ _ _ _ ih₀ ih₁ hclosed hlive σ σ' hwa hwb hwa' hwb' hra hrb
          exact .invariant (ih₀ hclosed hlive hwa hwb hwa' hwb' hra hrb)
            (ih₁ hclosed hlive hwb hwa hwb' hwa' hrb hra)
      case fVar =>
          intro _ _ _ _ _ _ he hforget himp _ _ σ _ _ hr
          subst he
          match σ with
          | .var _ =>
              simp only [KillRel] at hr
              subst hr
              exact .var rfl hforget himp
      case fBox =>
          intro _ _ _ _ _ he _ ih hclosed hlive σ hw hw' hr
          subst he
          match σ with
          | .box _ =>
              simp only [KillRel] at hr
              rw [Value.WellFormed.box_iff] at hw hw'
              exact .box rfl (ih hclosed hlive hw hw' hr)
      case fTuple =>
          intro _ _ _ _ τs he _ ih hclosed hlive σ hw hw' hr
          subst he
          match σ with
          | .tuple σs =>
              simp only [KillRel] at hr
              rw [Value.WellFormed.tuple_iff] at hw hw'
              have hl := hr.length
              refine .tuple rfl ?_
              intro i hi
              have hi₀ : i < τs.length := by omega
              exact ih i hi₀ hclosed hlive
                (hw _ (List.getElem_mem hi₀)) (hw' _ (List.getElem_mem hi))
                (hr.get i hi₀ hi)
      case fLit =>
          intro _ _ _ _ _ he _ _ σ _ _ hr
          subst he
          match σ with
          | .lit _ =>
              simp only [KillRel] at hr
              subst hr
              exact .lit rfl
      case fMutBorrow =>
          intro _ _ _ _ β _ _ he _ _ ihs ihf hclosed hlive σ hw hw' hr
          subst he
          match σ with
          | .mutBorrow _ _ _ =>
              simp only [KillRel] at hr
              obtain ⟨hl, hp, hc⟩ := hr
              subst hl
              rw [Value.WellFormed.mutBorrow_iff] at hw hw'
              have hs : _ :=
                (ihs (hclosed.kill β) (fun x hx => hlive x (LftLive.of_kill hx))
                  hw.2.2 hw.2.1 hw'.2.2 hw'.2.1 hc hp).mono
                  (Ctx.Le.kill_killOpt hlive)
              have hf : _ := ihf hclosed hlive hw.2.2 hw'.2.2 hc
              rw [Finset.image_empty] at hs hf
              exact .mutBorrow rfl hs hf
      case fShrBorrow =>
          intro _ _ _ _ _ _ he _ _ σ _ _ hr
          subst he
          match σ with
          | .shrBorrow _ _ => exact .shrBorrow rfl
      case fMutLoan =>
          intro _ _ _ _ _ _ he _ hor ih hclosed hlive σ hw hw' hr
          subst he
          match σ with
          | .mutLoan _ _ =>
              simp only [KillRel] at hr
              obtain ⟨hl, h₁⟩ := hr
              subst hl
              rw [Value.WellFormed.mutLoan_iff] at hw hw'
              exact .mutLoan rfl (ih hclosed hlive hw hw' h₁)
                (hor.imp id (LftDead.killOutside hclosed))
      case fShrLoan =>
          intro _ _ _ _ _ _ he _ hor ih hclosed hlive σ hw hw' hr
          subst he
          match σ with
          | .shrLoan _ _ =>
              simp only [KillRel] at hr
              obtain ⟨hl, h₁⟩ := hr
              subst hl
              rw [Value.WellFormed.shrLoan_iff] at hw hw'
              refine .shrLoan rfl (ih hclosed hlive hw hw' h₁) ?_
              rcases hor with hins | hdead | ⟨γ, hγ, hle⟩
              · exact Or.inl hins
              · exact Or.inr (Or.inl (LftDead.killOutside hclosed hdead))
              · exact Or.inr (Or.inr ⟨Γ'.killOpt γ, Finset.mem_image_of_mem _ hγ,
                  LftLe.killOutside hclosed hle⟩)
      case fAdt =>
          intro _ _ _ _ _ _ _ _ τs he hd hlenα hlenτ hforget himp hlft _ ih
            hclosed hlive σ hw hw' hr
          subst he
          match σ with
          | .adt _ _ σs =>
              simp only [KillRel] at hr
              obtain ⟨hT, hα, hs⟩ := hr
              subst hT; subst hα
              rw [Value.WellFormed.adt_iff] at hw hw'
              have hl := hs.length
              refine .adt rfl hd (by simp only [List.length_map]; exact hlenα)
                (by omega) hforget himp
                (AdtLftForgettable.killOutside hclosed hlft) ?_
              intro j hj inside_j hcv
              have hj₀ : j < τs.length := by omega
              have hfj : _ := ih j hj₀ inside_j hcv hclosed hlive
                (hw.2 _ (List.getElem_mem hj₀)) (hw'.2 _ (List.getElem_mem hj))
                (hs.get j hj₀ hj)
              rwa [Finset.image_empty] at hfj
      case fCons =>
          intro _ _ _ _ _ _ _ _ _ υs he hd hlenα hlenτ hn _ _ ih hclosed hlive σ hw hw' hr
          subst he
          match σ with
          | .cons _ _ _ σs ωs =>
              simp only [KillRel] at hr
              obtain ⟨hT, hnn, hα, hs, hu⟩ := hr
              subst hT; subst hnn; subst hα
              rw [Value.WellFormed.cons_iff] at hw hw'
              have hl := hs.length
              have hm := hu.length
              refine .cons rfl hd (by simp only [List.length_map]; exact hlenα)
                (by omega) hn (by omega) ?_
              intro k hk
              have hk₀ : k < υs.length := by omega
              exact ih k hk₀ hclosed hlive
                (hw.2.2 _ (List.getElem_mem hk₀)) (hw'.2.2 _ (List.getElem_mem hk))
                (hu.get k hk₀ hk)
      case fStruct =>
          intro _ _ _ _ T T_d αs τs _ he hd hlenα hlenτ hone hf _ ih hclosed hlive σ hw hw' hr
          subst he; subst hf
          match σ with
          | .adt _ _ σs =>
              simp only [KillRel] at hr
              obtain ⟨hT, hα, hs⟩ := hr
              subst hT; subst hα
              have hfr : KillRels Γ' (T_d.fieldTypes 0 αs τs)
                  (T_d.fieldTypes 0 (αs.map Γ'.killOpt) σs) :=
                KillRels.fieldTypes hs
              have hl := hs.length
              have hmf := hfr.length
              refine .struct rfl hd (by simp only [List.length_map]; exact hlenα)
                (by omega) hone rfl ?_
              intro k hk
              have hkf : k < (T_d.fieldTypes 0 αs τs).length := by omega
              exact ih k hkf hclosed hlive
                (TypeDecl.fieldTypes_wellFormed hD hd hw k hkf)
                (TypeDecl.fieldTypes_wellFormed hD hd hw' k hk)
                (hfr.get k hkf hk)
      case fBot =>
          intro _ _ _ _ _ he _ _ σ _ _ hr
          subst he
          match σ with
          | .bot _ => exact .bot rfl))

end

set_option maxHeartbeats 1000000 in
/-- **Subtyping is preserved by nullifying the lifetimes `Γ'` does not keep
    live** (and by replacing bottom payloads at equal shape).

    `hclosed` is what makes `Lft-Assum` survive, `hlive` what makes the premises
    that sit at `Γ.kill α` survive when `α` is nullified: `α` was then already
    dead in `Γ`, so killing it was a no-op. -/
private theorem Subtype.killRel {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ' Γ : LftCtx} {Α : LftSet} {a b : Value} (h : Subtype D Δ Γ Α a b) :
    LftCtx.UpClosed Γ Γ' → (∀ x : Lifetime, LftLive Γ x → LftLive Γ' x) →
    ∀ {a' b' : Value}, a.WellFormed D Δ → b.WellFormed D Δ →
      a'.WellFormed D Δ → b'.WellFormed D Δ →
      KillRel Γ' a a' → KillRel Γ' b b' →
      Subtype D Δ Γ (Α.image Γ'.killOpt) a' b' := by
  refine Subtype.rec (t := h)
    (motive_1 := fun Γ Α a b _ =>
      LftCtx.UpClosed Γ Γ' → (∀ x : Lifetime, LftLive Γ x → LftLive Γ' x) →
      ∀ {a' b' : Value}, a.WellFormed D Δ → b.WellFormed D Δ →
        a'.WellFormed D Δ → b'.WellFormed D Δ →
        KillRel Γ' a a' → KillRel Γ' b b' →
        Subtype D Δ Γ (Α.image Γ'.killOpt) a' b')
    (motive_2 := fun Γ q τ τ' _ =>
      LftCtx.UpClosed Γ Γ' → (∀ x : Lifetime, LftLive Γ x → LftLive Γ' x) →
      ∀ {σ σ' : Value}, τ.WellFormed D Δ → τ'.WellFormed D Δ →
        σ.WellFormed D Δ → σ'.WellFormed D Δ →
        KillRel Γ' τ σ → KillRel Γ' τ' σ' → SubtypeV D Δ Γ q σ σ')
    (motive_3 := fun Γ Α inside τ _ =>
      LftCtx.UpClosed Γ Γ' → (∀ x : Lifetime, LftLive Γ x → LftLive Γ' x) →
      ∀ {σ : Value}, τ.WellFormed D Δ → σ.WellFormed D Δ →
        KillRel Γ' τ σ → Forgettable D Δ Γ (Α.image Γ'.killOpt) inside σ)
    ?refl ?transRule ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?shrLoanSubsumed
    ?box ?tuple ?bot ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft
    ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons
    ?consAdt ?adtStruct ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fAdt ?fCons ?fStruct ?fBot

  /- `Subtype-Refl` relates a value to itself, but its two `KillRel` images need
     not be equal — a bottom payload may be replaced independently on each
     side — so this is the diagonal, not a reflexivity step. -/
  case refl =>
      intro _ _ _ _ he₀ _ _ a' b' _ _ hwa' hwb' hra hrb
      subst he₀
      exact (KillRel.subtypeDiag _ hwa' hwb' hra hrb).of_empty_alpha

  killRelCases

set_option maxHeartbeats 1000000 in
/-- **Forgettability is preserved by nullifying the lifetimes `Γ'` does not keep
    live.**  Same induction as `Subtype.killRel`, read off the third motive. -/
private theorem Forgettable.killRel {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ' Γ : LftCtx} {Α : LftSet} {inside : Bool} {τ : Value}
    (h : Forgettable D Δ Γ Α inside τ) :
    LftCtx.UpClosed Γ Γ' → (∀ x : Lifetime, LftLive Γ x → LftLive Γ' x) →
    ∀ {σ : Value}, τ.WellFormed D Δ → σ.WellFormed D Δ →
      KillRel Γ' τ σ → Forgettable D Δ Γ (Α.image Γ'.killOpt) inside σ := by
  refine Forgettable.rec (t := h)
    (motive_1 := fun Γ Α a b _ =>
      LftCtx.UpClosed Γ Γ' → (∀ x : Lifetime, LftLive Γ x → LftLive Γ' x) →
      ∀ {a' b' : Value}, a.WellFormed D Δ → b.WellFormed D Δ →
        a'.WellFormed D Δ → b'.WellFormed D Δ →
        KillRel Γ' a a' → KillRel Γ' b b' →
        Subtype D Δ Γ (Α.image Γ'.killOpt) a' b')
    (motive_2 := fun Γ q τ τ' _ =>
      LftCtx.UpClosed Γ Γ' → (∀ x : Lifetime, LftLive Γ x → LftLive Γ' x) →
      ∀ {σ σ' : Value}, τ.WellFormed D Δ → τ'.WellFormed D Δ →
        σ.WellFormed D Δ → σ'.WellFormed D Δ →
        KillRel Γ' τ σ → KillRel Γ' τ' σ' → SubtypeV D Δ Γ q σ σ')
    (motive_3 := fun Γ Α inside τ _ =>
      LftCtx.UpClosed Γ Γ' → (∀ x : Lifetime, LftLive Γ x → LftLive Γ' x) →
      ∀ {σ : Value}, τ.WellFormed D Δ → σ.WellFormed D Δ →
        KillRel Γ' τ σ → Forgettable D Δ Γ (Α.image Γ'.killOpt) inside σ)
    ?refl ?transRule ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?shrLoanSubsumed
    ?box ?tuple ?bot ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft
    ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons
    ?consAdt ?adtStruct ?covariant ?contravariant ?invariant
    ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
    ?fMutLoan ?fShrLoan ?fAdt ?fCons ?fStruct ?fBot

  /- `Subtype-Refl` relates a value to itself, but its two `KillRel` images need
     not be equal — a bottom payload may be replaced independently on each
     side — so this is the diagonal, not a reflexivity step. -/
  case refl =>
      intro _ _ _ _ he₀ _ _ a' b' _ _ hwa' hwb' hra hrb
      subst he₀
      exact (KillRel.subtypeDiag _ hwa' hwb' hra hrb).of_empty_alpha

  killRelCases

/-! ### The sized mirror

The whole point: the derivation moves onto the nullified types **at the same
index**, so a proof recursing on derivation size may substitute freely. This is
what leaf-only reflexivity buys — with a general `Subtype-Refl`, replacing a
bottom payload could inflate a derivation by `O(sizeOf τ)`. -/

set_option maxHeartbeats 1000000 in
/-- **Sized subtyping is preserved by `KillRel`, at the same size.** -/
private theorem SubtypeH.killRel {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ' Γ : LftCtx} {n : Nat} {Α : LftSet} {a b : Value} (h : SubtypeH D Δ n Γ Α a b) :
    LftCtx.UpClosed Γ Γ' → (∀ x : Lifetime, LftLive Γ x → LftLive Γ' x) →
    ∀ {a' b' : Value}, a.WellFormed D Δ → b.WellFormed D Δ →
      a'.WellFormed D Δ → b'.WellFormed D Δ →
      KillRel Γ' a a' → KillRel Γ' b b' →
      SubtypeH D Δ n Γ (Α.image Γ'.killOpt) a' b' := by
  refine SubtypeH.rec (t := h)
    (motive_1 := fun n Γ Α a b _ =>
      LftCtx.UpClosed Γ Γ' → (∀ x : Lifetime, LftLive Γ x → LftLive Γ' x) →
      ∀ {a' b' : Value}, a.WellFormed D Δ → b.WellFormed D Δ →
        a'.WellFormed D Δ → b'.WellFormed D Δ →
        KillRel Γ' a a' → KillRel Γ' b b' →
        SubtypeH D Δ n Γ (Α.image Γ'.killOpt) a' b')
    (motive_2 := fun n Γ q τ τ' _ =>
      LftCtx.UpClosed Γ Γ' → (∀ x : Lifetime, LftLive Γ x → LftLive Γ' x) →
      ∀ {σ σ' : Value}, τ.WellFormed D Δ → τ'.WellFormed D Δ →
        σ.WellFormed D Δ → σ'.WellFormed D Δ →
        KillRel Γ' τ σ → KillRel Γ' τ' σ' → SubtypeVH D Δ n Γ q σ σ')
    ?lit ?var ?transRule ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?shrLoanSubsumed
    ?box ?tuple ?bot ?mutBorrowDeadRight ?shrBorrowDeadRight ?mutLoanDeadLeft
    ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?adtRefl ?cons
    ?consAdt ?adtStruct ?covariant ?contravariant ?invariant
  case lit =>
      intro _ _ _ _ _ he₀ he₁ _ _ a' b' _ _ _ _ hra hrb
      subst he₀; subst he₁
      match a', b' with
      | .lit _, .lit _ =>
          simp only [KillRel] at hra hrb
          subst hra; subst hrb; exact .lit rfl rfl
  case var =>
      intro _ _ _ _ _ he₀ he₁ _ _ a' b' _ _ _ _ hra hrb
      subst he₀; subst he₁
      match a', b' with
      | .var _, .var _ =>
          simp only [KillRel] at hra hrb
          subst hra; subst hrb; exact .var rfl rfl
  case transRule =>
      intro _ _ _ _ _ _ _ h₀ _ ih₀ ih₁ hclosed hlive a' b' hwa hwb hwa' hwb' hra hrb
      have hwm : _ := (Subtype.wellFormed_compat hD h₀.toSubtype).1.mp hwa
      exact .transRule
        (ih₀ hclosed hlive hwa hwm hwa'
          (Value.wellFormed_killOutside hD hwm) hra (KillRel.killOutside Γ' _))
        (ih₁ hclosed hlive hwm hwb
          (Value.wellFormed_killOutside hD hwm) hwb'
          (KillRel.killOutside Γ' _) hrb)
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ he₀ he₁ hlft _ _ ihp ihc hclosed hlive a' b'
        hwa hwb hwa' hwb' hra hrb
      subst he₀; subst he₁
      match a', b' with
      | .mutBorrow _ _ _, .mutBorrow _ _ _ =>
          simp only [KillRel] at hra hrb
          obtain ⟨hl₁, hp₁, hc₁⟩ := hra
          obtain ⟨hl₂, hp₂, hc₂⟩ := hrb
          subst hl₁; subst hl₂
          rw [Value.WellFormed.mutBorrow_iff] at hwa hwb hwa' hwb'
          have hsp : _ :=
            ihp hclosed hlive hwb.2.1 hwa.2.1 hwb'.2.1 hwa'.2.1 hp₂ hp₁
          have hsc : _ :=
            ihc hclosed hlive hwa.2.2 hwb.2.2 hwa'.2.2 hwb'.2.2 hc₁ hc₂
          rw [Finset.image_empty] at hsp hsc
          exact .mutBorrow rfl rfl (LftLe.killOutside hclosed hlft) hsp hsc
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hlft hss hclosed hlive a' b'
        hwa hwb hwa' hwb' hra hrb
      subst he₀; subst he₁
      match a', b' with
      | .shrBorrow _ _, .shrBorrow _ _ =>
          simp only [KillRel] at hra hrb
          obtain ⟨hl₁, h₁⟩ := hra
          obtain ⟨hl₂, h₂⟩ := hrb
          subst hl₁; subst hl₂
          rw [Value.WellFormed.shrBorrow_iff] at hwa hwb hwa' hwb'
          exact .shrBorrow rfl rfl (LftLe.killOutside hclosed hlft)
            (SharedSubtype.killRel hD hss hclosed hlive hwa hwb hwa' hwb' h₁ h₂)
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ _ he₀ he₁ hlft _ ih hclosed hlive a' b'
        hwa hwb hwa' hwb' hra hrb
      subst he₀; subst he₁
      match a', b' with
      | .mutLoan _ _, .mutLoan _ _ =>
          simp only [KillRel] at hra hrb
          obtain ⟨hl₁, h₁⟩ := hra
          obtain ⟨hl₂, h₂⟩ := hrb
          subst hl₁; subst hl₂
          rw [Value.WellFormed.mutLoan_iff] at hwa hwb hwa' hwb'
          exact .mutLoan rfl rfl (LftLe.killOutside hclosed hlft)
            (ih hclosed hlive hwa hwb hwa' hwb' h₁ h₂)
  case shrLoan =>
      intro _ _ _ _ _ _ _ _ _ he₀ he₁ hlft _ ih hclosed hlive a' b'
        hwa hwb hwa' hwb' hra hrb
      subst he₀; subst he₁
      match a', b' with
      | .shrLoan _ _, .shrLoan _ _ =>
          simp only [KillRel] at hra hrb
          obtain ⟨hl₁, h₁⟩ := hra
          obtain ⟨hl₂, h₂⟩ := hrb
          subst hl₁; subst hl₂
          rw [Value.WellFormed.shrLoan_iff] at hwa hwb hwa' hwb'
          have hin : _ := ih hclosed hlive hwa hwb hwa' hwb' h₁ h₂
          rw [Finset.image_insert] at hin
          exact .shrLoan rfl rfl (LftLe.killOutside hclosed hlft) hin
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ _ he₀ he₁ hmem hlft _ ih hclosed hlive a' b'
        hwa hwb hwa' hwb' hra hrb
      subst he₀; subst he₁
      match a' with
      | .shrLoan _ _ =>
          simp only [KillRel] at hra
          obtain ⟨hl, h₁⟩ := hra
          subst hl
          rw [Value.WellFormed.shrLoan_iff] at hwa hwa'
          exact .shrLoanSubsumed rfl rfl (Finset.mem_image_of_mem _ hmem)
            (LftLe.killOutside hclosed hlft)
            (ih hclosed hlive hwa hwb hwa' hwb' h₁ hrb)
  case box =>
      intro _ _ _ _ _ _ _ he₀ he₁ _ ih hclosed hlive a' b'
        hwa hwb hwa' hwb' hra hrb
      subst he₀; subst he₁
      match a', b' with
      | .box _, .box _ =>
          simp only [KillRel] at hra hrb
          rw [Value.WellFormed.box_iff] at hwa hwb hwa' hwb'
          exact .box rfl rfl (ih hclosed hlive hwa hwb hwa' hwb' hra hrb)
  case tuple =>
      intro _ _ _ _ τs τs' _ he₀ he₁ hlen hlenn _ ih hclosed hlive a' b'
        hwa hwb hwa' hwb' hra hrb
      subst he₀; subst he₁
      match a', b' with
      | .tuple σs, .tuple σs' =>
          simp only [KillRel] at hra hrb
          rw [Value.WellFormed.tuple_iff] at hwa hwb hwa' hwb'
          have hl₁ := hra.length
          have hl₂ := hrb.length
          refine .tuple rfl rfl (by omega) (hlenn.trans hl₁) ?_
          intro i hi
          have hi₀ : i < τs.length := by omega
          have hi₁ : i < τs'.length := by omega
          have hi' : i < σs'.length := by omega
          exact ih i hi₀ hclosed hlive
            (hwa _ (List.getElem_mem hi₀)) (hwb _ (List.getElem_mem hi₁))
            (hwa' _ (List.getElem_mem hi)) (hwb' _ (List.getElem_mem hi'))
            (hra.get i hi₀ hi) (hrb.get i hi₁ hi')
  case bot =>
      intro _ _ _ _ _ _ he₀ he₁ hf hcp hclosed hlive a' b'
        hwa hwb hwa' hwb' hra hrb
      subst he₀; subst he₁
      match b' with
      | .bot _ =>
          simp only [KillRel] at hrb
          rw [Value.WellFormed.bot_iff] at hwb hwb'
          exact .bot rfl rfl (Forgettable.killRel hD hf hclosed hlive hwa hwa' hra)
            (Compat.trans (Compat.ofShape hwb' hwb hrb.symm)
              (Compat.trans hcp (KillRel.toCompat hwa hwa' hra)))
  case mutBorrowDeadRight =>
      intro _ _ _ _ _ _ _ he₁ hdead hf hpc hc hclosed hlive a' b'
        hwa hwb hwa' hwb' hra hrb
      subst he₁
      match b' with
      | .mutBorrow _ _ _ =>
          have hrb' := hrb
          simp only [KillRel] at hrb'
          obtain ⟨hl, hp, hc'⟩ := hrb'
          subst hl
          have hwbi := hwb
          have hwbi' := hwb'
          rw [Value.WellFormed.mutBorrow_iff] at hwbi hwbi'
          exact .mutBorrowDeadRight rfl (LftDead.killOutside hclosed hdead)
            (Forgettable.killRel hD hf hclosed hlive hwa hwa' hra)
            (Compat.killRel hwbi.2.1 hwbi.2.2 hwbi'.2.1 hwbi'.2.2 hp hc' hpc)
            (Compat.killRel hwa hwb hwa' hwb' hra hrb hc)
  case shrBorrowDeadRight =>
      intro _ _ _ _ _ _ he₁ hdead hf hc hclosed hlive a' b'
        hwa hwb hwa' hwb' hra hrb
      subst he₁
      match b' with
      | .shrBorrow _ _ =>
          have hrb' := hrb
          simp only [KillRel] at hrb'
          obtain ⟨hl, _⟩ := hrb'
          subst hl
          exact .shrBorrowDeadRight rfl (LftDead.killOutside hclosed hdead)
            (Forgettable.killRel hD hf hclosed hlive hwa hwa' hra)
            (Compat.killRel hwa hwb hwa' hwb' hra hrb hc)
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hdead _ ih hclosed hlive a' b'
        hwa hwb hwa' hwb' hra hrb
      subst he₀; subst he₁
      match a' with
      | .mutLoan _ _ =>
          simp only [KillRel] at hra
          obtain ⟨hl, h₁⟩ := hra
          subst hl
          rw [Value.WellFormed.mutLoan_iff] at hwa hwa'
          exact .mutLoanDeadLeft rfl rfl (LftDead.killOutside hclosed hdead)
            (ih hclosed hlive hwa hwb hwa' hwb' h₁ hrb)
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ hdead _ ih hclosed hlive a' b'
        hwa hwb hwa' hwb' hra hrb
      subst he₀; subst he₁
      match a' with
      | .shrLoan _ _ =>
          simp only [KillRel] at hra
          obtain ⟨hl, h₁⟩ := hra
          subst hl
          rw [Value.WellFormed.shrLoan_iff] at hwa hwa'
          exact .shrLoanDeadLeft rfl rfl (LftDead.killOutside hclosed hdead)
            (ih hclosed hlive hwa hwb hwa' hwb' h₁ hrb)
  case mutLoanRight =>
      intro _ _ _ _ α _ _ _ he₀ he₁ _ hf ih hclosed hlive a' b'
        hwa hwb hwa' hwb' hra hrb
      subst he₀; subst he₁
      match b' with
      | .mutLoan _ _ =>
          simp only [KillRel] at hrb
          obtain ⟨hl, h₁⟩ := hrb
          subst hl
          rw [Value.WellFormed.mutLoan_iff] at hwb hwb'
          exact .mutLoanRight rfl rfl
            ((ih (hclosed.kill α) (fun x hx => hlive x (LftLive.of_kill hx))
              hwa hwb hwa' hwb' hra h₁).mono (Ctx.Le.kill_killOpt hlive))
            (Forgettable.killRel hD hf hclosed hlive hwa hwa' hra)
  case mutLoanSame =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ _ ih hclosed hlive a' b'
        hwa hwb hwa' hwb' hra hrb
      subst he₀; subst he₁
      match b' with
      | .mutLoan _ _ =>
          simp only [KillRel] at hrb
          obtain ⟨_, h₁⟩ := hrb
          rw [Value.WellFormed.mutLoan_iff] at hwb hwb'
          exact .mutLoanSame rfl rfl (ih hclosed hlive hwa hwb hwa' hwb' hra h₁)
  case shrLoanRight =>
      intro _ _ _ _ _ _ _ _ he₀ he₁ _ ih hclosed hlive a' b'
        hwa hwb hwa' hwb' hra hrb
      subst he₀; subst he₁
      match b' with
      | .shrLoan _ _ =>
          simp only [KillRel] at hrb
          obtain ⟨hl, h₁⟩ := hrb
          subst hl
          rw [Value.WellFormed.shrLoan_iff] at hwb hwb'
          have hin : _ := ih hclosed hlive hwa hwb hwa' hwb' hra h₁
          rw [Finset.image_insert] at hin
          exact .shrLoanRight rfl rfl hin
  case adt =>
      intro _ _ _ _ _ _ αs αs' τs τs' _ he₀ he₁ hd hlenα hα _ hlenn _ ih
        hclosed hlive a' b' hwa hwb hwa' hwb' hra hrb
      subst he₀; subst he₁
      match a', b' with
      | .adt _ _ σs, .adt _ _ σs' =>
          simp only [KillRel] at hra hrb
          obtain ⟨hT₁, hα₁, hs₁⟩ := hra
          obtain ⟨hT₂, hα₂, hs₂⟩ := hrb
          subst hT₁; subst hT₂; subst hα₁; subst hα₂
          rw [Value.WellFormed.adt_iff] at hwa hwb hwa' hwb'
          have hl₁ := hs₁.length
          have hl₂ := hs₂.length
          refine .adt rfl rfl hd (by simp only [List.length_map]; exact hlenα) ?_
            (by omega) (hlenn.trans hl₁) ?_
          · intro i hi
            simp only [List.length_map] at hi
            simp only [List.getElem_map]
            exact LftComp.killOutside hclosed (hα i hi)
          · intro j hj
            have hj₀ : j < τs.length := by omega
            have hj₁ : j < τs'.length := by omega
            have hj' : j < σs'.length := by omega
            exact ih j hj₀ hclosed hlive
              (hwa.2 _ (List.getElem_mem hj₀)) (hwb.2 _ (List.getElem_mem hj₁))
              (hwa'.2 _ (List.getElem_mem hj)) (hwb'.2 _ (List.getElem_mem hj'))
              (hs₁.get j hj₀ hj) (hs₂.get j hj₁ hj')
  /- `SubtypeH-Adt-Refl` relates a value to itself, but its two `KillRel` images
     need not be equal — a bottom payload may be replaced independently on each
     side — so the node has to be re-emitted as a genuine `SubtypeH.adt`. The
     declaration comes from the well-formedness of the source, and the argument
     premises, being invariant, move to the declared variances at the *same*
     index through `SubtypeVH.of_invariant`. -/
  case adtRefl =>
      intro _ _ _ _ _ αs τs ns he₀ he₁ hlenn _ ih
        hclosed hlive a' b' hwa _ hwa' hwb' hra hrb
      subst he₀; subst he₁
      match a', b' with
      | .adt _ _ σs, .adt _ _ σs' =>
          simp only [KillRel] at hra hrb
          obtain ⟨hT₁, hα₁, hs₁⟩ := hra
          obtain ⟨hT₂, hα₂, hs₂⟩ := hrb
          subst hT₁; subst hT₂; subst hα₁; subst hα₂
          rw [Value.WellFormed.adt_iff] at hwa hwa' hwb'
          obtain ⟨_, hd, _, _⟩ := hwa.1
          have hl₁ := hs₁.length
          have hl₂ := hs₂.length
          refine .adt rfl rfl hd rfl (fun _ _ => LftComp.rfl') (by omega)
            (hlenn.trans hl₁) ?_
          intro j hj
          have hj₀ : j < τs.length := by omega
          have hj' : j < σs'.length := by omega
          exact SubtypeVH.of_invariant
            (ih j hj₀ hclosed hlive
              (hwa.2 _ (List.getElem_mem hj₀)) (hwa.2 _ (List.getElem_mem hj₀))
              (hwa'.2 _ (List.getElem_mem hj)) (hwb'.2 _ (List.getElem_mem hj'))
              (hs₁.get j hj₀ hj) (hs₂.get j hj₀ hj'))
  case cons =>
      intro _ _ _ _ _ _ _ _ _ _ υs υs' _ _ he₀ he₁ _ _ hlenn _ ihadt ihυ
        hclosed hlive a' b' hwa hwb hwa' hwb' hra hrb
      subst he₀; subst he₁
      match a', b' with
      | .cons _ _ _ σs ωs, .cons _ _ _ σs' ωs' =>
          simp only [KillRel] at hra hrb
          obtain ⟨hT₁, hn₁, hα₁, hs₁, hu₁⟩ := hra
          obtain ⟨hT₂, hn₂, hα₂, hs₂, hu₂⟩ := hrb
          subst hT₁; subst hT₂; subst hn₁; subst hn₂; subst hα₁; subst hα₂
          rw [Value.WellFormed.cons_iff] at hwa hwb hwa' hwb'
          have hm₁ := hu₁.length
          have hm₂ := hu₂.length
          refine .cons rfl rfl
            (ihadt hclosed hlive hwa.1 hwb.1 hwa'.1 hwb'.1
              (KillRel.adtHeader hs₁) (KillRel.adtHeader hs₂))
            (by omega) (hlenn.trans hm₁) ?_
          intro k hk
          have hk₀ : k < υs.length := by omega
          have hk₁ : k < υs'.length := by omega
          have hk' : k < ωs'.length := by omega
          exact ihυ k hk₀ hclosed hlive
            (hwa.2.2 _ (List.getElem_mem hk₀)) (hwb.2.2 _ (List.getElem_mem hk₁))
            (hwa'.2.2 _ (List.getElem_mem hk)) (hwb'.2.2 _ (List.getElem_mem hk'))
            (hu₁.get k hk₀ hk) (hu₂.get k hk₁ hk')
  case consAdt =>
      intro _ _ _ _ T T_d n _ αs' _ τs' υs _ _ _ he₀ he₁ hd _ hn hf _ hlenn _ ihadt ihυ
        hclosed hlive a' b' hwa hwb hwa' hwb' hra hrb
      subst he₀; subst he₁; subst hf
      match a', b' with
      | .cons _ _ _ σs ωs, .adt _ _ σs' =>
          simp only [KillRel] at hra hrb
          obtain ⟨hT₁, hn₁, hα₁, hs₁, hu₁⟩ := hra
          obtain ⟨hT₂, hα₂, hs₂⟩ := hrb
          subst hT₁; subst hT₂; subst hn₁; subst hα₁; subst hα₂
          rw [Value.WellFormed.cons_iff] at hwa hwa'
          have hfr : KillRels Γ' (T_d.fieldTypes n αs' τs')
              (T_d.fieldTypes n (αs'.map Γ'.killOpt) σs') :=
            KillRels.fieldTypes hs₂
          have hm₁ := hu₁.length
          have hmf := hfr.length
          refine .consAdt rfl rfl hd
            (ihadt hclosed hlive hwa.1 hwb hwa'.1 hwb'
              (KillRel.adtHeader hs₁) (KillRel.adtHeader hs₂))
            hn rfl (by omega) (hlenn.trans hm₁) ?_
          intro k hk
          have hk₀ : k < υs.length := by omega
          have hkf : k < (T_d.fieldTypes n αs' τs').length := by omega
          have hkf' : k < (T_d.fieldTypes n
              (αs'.map Γ'.killOpt) σs').length := by omega
          exact ihυ k hk₀ hclosed hlive
            (hwa.2.2 _ (List.getElem_mem hk₀))
            (TypeDecl.fieldTypes_wellFormed hD hd hwb k hkf)
            (hwa'.2.2 _ (List.getElem_mem hk))
            (TypeDecl.fieldTypes_wellFormed hD hd hwb' k hkf')
            (hu₁.get k hk₀ hk) (hfr.get k hkf hkf')
  case adtStruct =>
      intro _ _ _ _ T T_d αs _ τs _ υs _ _ _ he₀ he₁ hd hone _ hf hlenυ hlenn _ ihadt ihυ
        hclosed hlive a' b' hwa hwb hwa' hwb' hra hrb
      subst he₀; subst he₁; subst hf
      match a', b' with
      | .adt _ _ σs, .cons _ _ _ σs' ωs =>
          simp only [KillRel] at hra hrb
          obtain ⟨hT₁, hα₁, hs₁⟩ := hra
          obtain ⟨hT₂, hn₂, hα₂, hs₂, hu₂⟩ := hrb
          subst hT₁; subst hT₂; subst hn₂; subst hα₁; subst hα₂
          rw [Value.WellFormed.cons_iff] at hwb hwb'
          have hfr : KillRels Γ' (T_d.fieldTypes 0 αs τs)
              (T_d.fieldTypes 0 (αs.map Γ'.killOpt) σs) :=
            KillRels.fieldTypes hs₁
          have hm₂ := hu₂.length
          have hmf := hfr.length
          refine .adtStruct rfl rfl hd hone
            (ihadt hclosed hlive hwa hwb.1 hwa' hwb'.1
              (KillRel.adtHeader hs₁) (KillRel.adtHeader hs₂))
            rfl (by omega) (hlenn.trans hmf) ?_
          intro k hk
          have hkf : k < (T_d.fieldTypes 0 αs τs).length := by omega
          have hk₀ : k < υs.length := by omega
          have hk' : k < ωs.length := by omega
          exact ihυ k hkf hclosed hlive
            (TypeDecl.fieldTypes_wellFormed hD hd hwa k hkf)
            (hwb.2.2 _ (List.getElem_mem hk₀))
            (TypeDecl.fieldTypes_wellFormed hD hd hwa' k hk)
            (hwb'.2.2 _ (List.getElem_mem hk'))
            (hfr.get k hkf hk) (hu₂.get k hk₀ hk')
  case covariant =>
      intro _ _ _ _ _ ih hclosed hlive σ σ' hwa hwb hwa' hwb' hra hrb
      exact .covariant (ih hclosed hlive hwa hwb hwa' hwb' hra hrb)
  case contravariant =>
      intro _ _ _ _ _ ih hclosed hlive σ σ' hwa hwb hwa' hwb' hra hrb
      exact .contravariant (ih hclosed hlive hwb hwa hwb' hwa' hrb hra)
  case invariant =>
      intro _ _ _ _ _ _ _ _ ih₀ ih₁ hclosed hlive σ σ' hwa hwb hwa' hwb' hra hrb
      exact .invariant (ih₀ hclosed hlive hwa hwb hwa' hwb' hra hrb)
        (ih₁ hclosed hlive hwb hwa hwb' hwa' hrb hra)


end BorrowCheck.BC

end
