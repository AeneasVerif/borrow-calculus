module

public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Place
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC
public import BorrowCheck.BC.Proofs.MoveTransport
public import BorrowCheck.BC.Proofs.Basic

@[expose] public section

/-! # Moveability of LLBC^α values

LLBC^α moveability is the *environment-carrying* judgement `Moveable D Δ Ω v`
(`LLBCA/EvalRvalue.lean`). Shared loans additionally check borrower absence in
the environment. `Moveable-CyclicMutableLoan` jumps to the matching cyclic mutable
borrow after replacing the loan by a bottom, because a cyclic mutable loan stores no value.

The proofs here are therefore organized in two layers:

* a purely structural predicate `Value.StructMoveable`: structural moveability
  extended with the certificate a cyclic mutable loan needs (its lifetime is
  empty and its *base future type* sits below a moveable BC type).
  `Forgettable.structMoveable` and `hasType_structMoveable` establish it;
* the bridge `Value.StructMoveable.moveable`, which turns the structural
  predicate into the inductive judgement inside a well-formed environment. Its
  cyclic-mutable-loan case is a well-founded recursion on
  `Env.cyclicMutLoanCount`, the measure `Moveable-CyclicMutableLoan` was
  designed around: the ⊥-substitution it prescribes strictly decreases the
  number of cyclic mutable loans in the environment. Borrower absence for
  empty-lifetime shared loans is supplied separately and preserved by these cuts.

The legacy transport route uses `Forgettable.moveable` (the pending-RL case is
excluded by the actual WF and liveness premises; the analogous implication fails in BC, where
`Forgettable-Adt` only consults the declaration's forget clause while
`Value.isMoveable` consults its (possibly absent) move clause) and
`hasType_moveable` (subtyping reflects moveability at the LLBC^α level).

The `hasType_structMoveable` route uses the proved `BC.Subtype.toTransFree`
for source-shape inversions. Its enriched normal form accounts for
metadata-erasing structure unfold/refold.
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftValid LftDead)

/-- The two ways `BC.Subtype.isMoveable_inv_*` certifies a loan's lifetime — it
    is empty, or it is dead — are both deadness, `∅` being dead. -/
private theorem lftDead_of_none_or_dead {Γ : LftCtx} {α : Option Lifetime}
    (h : α = none ∨ LftDead Γ α) : LftDead Γ α := by
  rcases h with rfl | hdead
  · exact (.emptyDead rfl)
  · exact hdead

/-- An optional lifetime that is both dead and valid is the empty lifetime. -/
private theorem lft_eq_none_of_dead {Γ : LftCtx}
    {α : Option Lifetime} (hdead : LftDead Γ α) (hlive : LftValid Γ α) :
    α = none := by
  cases α with
  | none => rfl
  | some a => exact absurd (BC.LftValid_some.mp hlive) hdead.not_live

/-- Killing a lifetime that is already dead is a no-op: it is not live, and by
    intrinsic validity not frozen either. -/
theorem LftCtxWellFormed.kill_eq_self {Γ : LftCtx}
    {α : Option Lifetime}
    (hdead : LftDead Γ α) : Γ.killOpt α = Γ :=
  BC.LftCtx.kill_eq_of_dead hdead

/-! ### The structural core of moveability

`Value.StructMoveable` is the structural reading of `Moveable`: it holds exactly
when every loan reachable *inside the value* sits behind a borrow or a box, or
carries the empty lifetime. It is the structural analogue of BC's
`Value.isMoveable`; a cyclic mutable loan only needs its lifetime to be empty, since
under `Env.ClosedCycles` it never occurs outside a cycle content. The predicate does
not depend on the lifetime context, so it holds of the fields of a folded value
whatever context they are checked in. -/

def Value.StructMoveable (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) : Value → Prop
  | .lit _ _ => True
  | .ifThenElse _ _ v _ _ => v.StructMoveable D Δ Γ
  | .resLoan .. | .cyclicResLoan .. => False
  | .resBorrow .. | .cyclicResBorrow .. => True
  | .activatedResLoan _ _ _ _ _ v | .activatedResBorrow _ _ _ _ v =>
      v.StructMoveable D Δ Γ
  -- An LLBCα type variable value carries the concrete value it stands for, so
  -- moveability looks at that value rather than at the `Move` constraint.
  | .var _ v => v.StructMoveable D Δ Γ
  | .tuple vs => ∀ v ∈ vs, v.StructMoveable D Δ Γ
  | .mutBorrow .. => True
  | .deadMutBorrow _ _ _ _ _ none => True
  | .deadMutBorrow _ _ _ _ _ (some v) => v.StructMoveable D Δ Γ
  -- A cyclic mutable borrow remains an opaque borrow boundary.
  | .cyclicMutBorrow .. => True
  | .pinnedMutBorrow .. => True
  | .fnPtr .. => True
  | .shrBorrow .. => True
  | .deadShrBorrow _ _ _ none => True
  | .deadShrBorrow _ _ _ (some v) => v.StructMoveable D Δ Γ
  | .box _ => True
  -- The shape certificate tracks empty loan lifetimes. Runtime shared-loan
  -- moveability additionally checks borrower absence in the environment.
  | .mutLoan .. => False
  | .virtualMutLoan .. => False
  -- A cyclic mutable loan stores no value. Under `Env.ClosedCycles` such a loan
  -- never occurs outside a cycle content, where the bridge applies.
  | .cyclicMutLoan _ _ _ α _ _ => α = none
  | .fakeMutLoan α v => α = none ∧ v.StructMoveable D Δ Γ
  | .shrLoan _ _ α v => α = none ∧ v.StructMoveable D Δ Γ
  -- An LLBCα ADT is moveable when all its field values are.
  | .adt _ _ _ _ _ vs _ _ _ => ∀ v ∈ vs, v.StructMoveable D Δ Γ
  -- A set of variants is moveable when the fields of its actual constructor are.
  | .variants _ _ _ vs _ => ∀ v ∈ vs, v.StructMoveable D Δ Γ
  | .bot none _ => True
  | .bot (some v) _ => v.StructMoveable D Δ Γ

private theorem adt_fieldsLive {Γ : LftCtx} {T : String} {n : Nat} {cons : Bool}
    {αs? : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    (h : (Value.adt T n cons αs? τs vs ηs ζ φ).AllValidLifetimes Γ) :
    Values.AllValidLifetimes Γ vs := by
  cases αs? with
  | none => exact h.2
  | some αs => exact h.2.2.2.2

/-- **In LLBC^α, forgettability implies structural moveability.**

    Outside a mutable borrow or box, a forgettable value has no reachable loan with a
    non-empty lifetime: `Forgettable-MutableLoan` and its siblings force the
    lifetime dead, and `Value.AllValidLifetimes` forces it live, so it must be
    the empty lifetime. Unlike its BC counterpart the LLBC^α judgement recurses
    into the field values of an ADT and, through `Value.WellFormed`, into the
    concrete value carried by a type variable, which is exactly what
    `Value.StructMoveable` inspects. Pending reserved loans are impossible here:
    their future mutable-loan lifetime would be both dead and live in Γ. -/
private theorem Forgettable.structMoveable {Δ : TyVarCtx} {Γ : LftCtx}
    {allowDead : Bool} {v : Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ ∅ allowDead)
    (hal : Value.AllValidLifetimes Γ v) (hHL : v.HiddenLive Γ)
    (h : Forgettable D Δ Γ ∅ false v) :
    v.StructMoveable D Δ Γ := by
  /- The recursion runs in the permissive mode: a *visible* shared loan of a
     dead lifetime has to give its payload's index back to `∅`, and
     `Value.WellFormed.to_empty_alpha` only holds there. The mode of the
     hypothesis is irrelevant, since the permissive one is implied by both.
     The forgettability is stated in a context `Γc` with more live lifetimes than `Γ`:
     the fields of a folded value are forgettable in `Γc ∪ {η⃗, ζ ≤ η⃗}`, while their
     well-formedness and validity stay in `Γ`. A lifetime dead in `Γc` is dead in `Γ`. -/
  have hwf : v.WellFormed D Δ Γ ∅ true := hwf.to_allowDead
  have key : ∀ n, ∀ {v : Value} {Γc : LftCtx}, sizeOf v < n →
      (∀ x ∈ Γ.live, x ∈ Γc.live) → v.HiddenLive Γ →
      v.WellFormed D Δ Γ ∅ true → Value.AllValidLifetimes Γ v →
      Forgettable D Δ Γc ∅ false v → v.StructMoveable D Δ Γ := by
    intro n
    induction n with
    | zero => intro v Γc hsize; omega
    | succ n ih =>
        intro v Γc hsize hΓc hHL hwf hal h
        have hdeadΓ : ∀ {α : Option Lifetime}, LftDead Γc α → LftDead Γ α := by
          intro α hd
          cases hd with
          | emptyDead hdeq => cases hdeq; exact .emptyDead rfl
          | dead hdeq hx => cases hdeq; exact .dead rfl fun hl => hx (hΓc _ hl)
        cases h with
        | fnPtr hv =>
            subst hv
            simp only [Value.StructMoveable]
        | ifThenElse hv hi ht =>
            subst hv
            simp only [Value.StructMoveable]
            exact ih (by simp at hsize ⊢; omega) hΓc hHL hwf.1 hal.1 hi
        | resLoan hv hf ht hc =>
            subst hv
            exact absurd hal.2.2.1 ((hdeadΓ (bcForgettable_mutLoanLatest_inv hD
              hwf.2.2.2.2.2.2.2.2.2.2.1 hwf.2.2.2.2.2.2.2.2.2.2.2 hc).1).leDead
              hwf.2.1).not_live
        | resBorrow hv hf | cyclicResBorrow hv hf =>
            subst hv
            simp only [Value.StructMoveable]
        | cyclicResLoan hv hf =>
            subst hv
            exact absurd hal.2.1 (hdeadΓ (bcForgettable_mutLoanLatest_inv hD
              hwf.2.2.2.2.2.1 hwf.2.2.2.2.2.2 hf).1).not_live
        | activatedResLoan hv hf hi =>
            subst hv
            simp only [Value.StructMoveable]
            exact ih (by simp at hsize ⊢; omega) hΓc hHL hwf.2.2.1 hal.2.2.1 hi
        | activatedResBorrow hv hf hi =>
            subst hv
            simp only [Value.StructMoveable]
            exact ih (by simp at hsize ⊢; omega) hΓc hHL hwf.2.1 hal.2.2.1 hi
        | var hv htyvar =>
            rename_i v_inner name
            subst hv
            obtain ⟨_, _, hwfInner, _, _, _, hforget, -⟩ := hwf
            simp only [Value.StructMoveable]
            simp only [Value.var.sizeOf_spec] at hsize
            exact ih (by omega) (fun _ hx => hx) hHL hwfInner hal (hforget htyvar)
        | lit hv =>
            subst hv
            simp only [Value.StructMoveable]
        | tuple hv hfields =>
            subst hv
            simp only [Value.StructMoveable]
            intro w hw
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
            have hmem := List.sizeOf_lt_of_mem hw
            simp only [Value.tuple.sizeOf_spec] at hsize
            exact ih (by omega) hΓc (fun η hη => hHL η (Values.mem_hidden_of_getElem hi hη))
              (Values.WellFormed.get hwf i hi)
              (Values.AllValidLifetimes.get hal i hi) (hfields i hi)
        | mutBorrow hv _ _ =>
            subst hv
            simp only [Value.StructMoveable]
        | deadMutBorrow hv hbc =>
            subst hv
            cases ‹Option Value› with
            | none => simp only [Value.StructMoveable]
            | some w =>
                simp only [Value.StructMoveable]
                exact ih (v := w) (by
                    simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec] at hsize
                    omega)
                  (fun _ hx => hx) hHL hwf.2.2.2.2.2.2.2.2.2 hal.2.2.2.2.2 hwf.2.2.2.2.2.2.2.1
        | shrBorrow hv =>
            subst hv
            simp only [Value.StructMoveable]
        | deadShrBorrow hv =>
            subst hv
            cases ‹Option Value› with
            | none => simp only [Value.StructMoveable]
            | some w =>
                simp only [Value.StructMoveable]
                exact ih (v := w) (by
                    simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec] at hsize
                    omega)
                  (fun _ hx => hx) hHL hwf.2.2.2.2.2.2 hal.2.2.2 hwf.2.2.2.2.1
        | box hv _ =>
            subst hv
            simp only [Value.StructMoveable]
        | bot hv =>
            rename_i ov τ
            subst hv
            cases ov with
            | none => simp only [Value.StructMoveable]
            | some w =>
                simp only [Value.StructMoveable]
                exact ih (v := w) (by
                    simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec] at hsize
                    omega)
                  (fun _ hx => hx) hHL hwf.2.2.1 hal hwf.1
        | mutLoan hv hbc =>
            subst hv
            exact absurd hal.2.1 (hdeadΓ
              (bcForgettable_mutLoanLatest_inv hD hwf.2.2.2.1 hwf.2.2.2.2 hbc).1).not_live
        | virtualMutLoan hv hbc _ =>
            subst hv
            exact absurd hal.2.1 (hdeadΓ (bcForgettable_mutLoanLatest_inv hD
              hwf.2.2.2.2.2.1 hwf.2.2.2.2.2.2 hbc).1).not_live
        | cyclicMutBorrow hv _ =>
            subst hv
            simp only [Value.StructMoveable]
        | pinnedMutBorrow hv _ =>
            subst hv
            simp only [Value.StructMoveable]
        | cyclicMutLoan hv hbc =>
            /- `Forgettable-CyclicMutableLoan` mirrors `Forgettable-MutableLoan`,
               but a cyclic loan's lifetime is *optional*, so it cannot be
               refuted: it is dead and valid, hence empty. -/
            subst hv
            simp only [Value.StructMoveable]
            exact lft_eq_none_of_dead (hdeadΓ
              (bcForgettable_mutLoanLatest_inv hD hwf.2.2.2.1 hwf.2.2.2.2 hbc).1) hal.1
        | fakeMutLoan hv hd hinner =>
            subst hv
            simp only [Value.StructMoveable]
            simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
            refine ⟨?_, ih (by omega) hΓc hHL hwf hal.2 hinner⟩
            rcases hd with hin | hdead
            · simp at hin
            · exact lft_eq_none_of_dead (hdeadΓ hdead) hal.1
        | shrLoan hv hd hinner =>
            rename_i v_inner vis ℓ β
            subst hv
            simp only [Value.StructMoveable]
            simp only [Value.shrLoan.sizeOf_spec] at hsize
            /- Either the loan is visible, and `Forgettable-SharedLoan`'s side
               condition at `inside = false` and `Α = ∅` leaves only deadness,
               or it is hidden and `Value.WellFormed`'s own side condition does.
               Either way `β` is dead, which both makes it `∅` and lets the
               payload's index be brought back down to `∅`. -/
            have hdeadc : vis = true → LftDead Γc β := by
              intro hvis
              rcases hd hvis with hin | hdead | ⟨γ, hγ, -⟩
              · simp at hin
              · exact hdead
              · simp at hγ
            have hdead : LftDead Γ β := by
              cases vis with
              | true => exact hdeadΓ (hdeadc rfl)
              | false =>
                  rcases hwf.1 rfl with hdead | ⟨γ, hγ, -⟩
                  · exact hdead.2
                  · simp at hγ
            have hwfInner : v_inner.WellFormed D Δ Γ ∅ true := by
              refine hwf.2.to_empty_alpha (fun γ hγ => ?_) hHL
              cases vis with
              | true =>
                  rcases Finset.mem_insert.mp hγ with rfl | hγ
                  · simpa only [BC.LftVar.monadLift_eq_ofOpt] using hdead
                  · simp at hγ
              | false => simp at hγ
            have hinner' : Forgettable D Δ Γc ∅ false v_inner := by
              refine hinner.retarget_alpha (fun γ hγ => Or.inl ?_) (fun η hη => hΓc η (hHL η hη))
              cases vis with
              | true =>
                  rcases Finset.mem_insert.mp hγ with rfl | hγ
                  · exact hdeadc rfl
                  · simp at hγ
              | false => simp at hγ
            exact ⟨lft_eq_none_of_dead hdead hal.1,
              ih (by omega) hΓc hHL hwfInner hal.2 hinner'⟩
        | adt hv hd hcons hlenτ hn hlenvs hfold hΓh hfields =>
            subst hv
            rename_i ηs ζ φ Γ_h
            subst hΓh
            simp only [Value.StructMoveable]
            intro w hw
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
            have hmem := List.sizeOf_lt_of_mem hw
            simp only [Value.adt.sizeOf_spec] at hsize
            exact ih (by omega)
              (fun x hx => (BC.LftCtx.mem_extend_live_iff_of_longer
                (BC.anchorConstraints_longer ζ ηs)).mpr (Or.inl (hΓc x hx)))
              (fun η hη => hHL η (List.mem_append_right _ (Values.mem_hidden_of_getElem hi hη)))
              (Values.WellFormed.get hwf.adt_values i hi)
              (Values.AllValidLifetimes.get (adt_fieldsLive hal) i hi) (hfields i hi)
        | variants hv hfields _ =>
            subst hv
            simp only [Value.StructMoveable]
            intro w hw
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
            have hmem := List.sizeOf_lt_of_mem hw
            simp only [Value.variants.sizeOf_spec] at hsize
            exact ih (by omega) hΓc
              (fun η hη => hHL η (Values.mem_hidden_of_getElem hi hη))
              (Values.WellFormed.get hwf.2.2 i hi)
              (Values.AllValidLifetimes.get hal.1 i hi) (hfields i hi)
  exact key (sizeOf v + 1) (Nat.lt_succ_self _) (fun _ hx => hx) hHL hwf hal h

/-- The declared field types and the field typing recorded by `Value.WellFormed` for a
    folded ADT value. -/
private theorem foldedAdt_fields {Δ : TyVarCtx} {Γ : LftCtx}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value}
    {Α : BC.LftSet} {allowDead : Bool}
    (hwf : Value.WellFormed D Δ Γ Α (.adt T n false (some (αs, θ₀)) τs vs [] none φ)
      allowDead) :
    ∃ T_d, D.HasTypeDecl T T_d ∧ τs.length = T_d.typeVars.length ∧
      n < T_d.constructors.length ∧
      vs.length = (T_d.fieldTypes n αs τs).length ∧
      ∀ k (hk : k < vs.length)
        (hk' : k < (T_d.fieldTypes n αs τs).length),
        HasType D Δ Γ Α vs[k] (T_d.fieldTypes n αs τs)[k] := by
  obtain ⟨T_d, hd, _, _, hlenτ, hn, _, _, hlen, _, hty, _, _⟩ := hwf
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some, List.map_nil]
    at hlen hty
  have e : T_d.fieldTypesExists n αs τs [] = T_d.fieldTypes n αs τs :=
    BC.TypeDecl.fieldTypesExists_replicate_none T_d n αs τs 0
  simp only [e] at hlen hty
  exact ⟨T_d, hd, hlenτ, hn, hlen, fun k hk hk' => hty trivial k hk hk'⟩

/-- BC moveability only ever *uses* a `Move` constraint, so it is monotone in the
    type variable context. -/
private theorem bcIsMoveable_mono {Δ Δ' : BC.TyVarCtx}
    (hsub : Δ.constraints ⊆ Δ'.constraints) :
    ∀ {τ : BC.Ty}, τ.Moveable D Δ → τ.Moveable D Δ' := by
  intro τ h
  induction h with
  | lit hv => exact .lit hv
  | var hv hm => exact .var hv (hsub hm)
  | mutBorrow hv => exact .mutBorrow hv
  | shrBorrow hv => exact .shrBorrow hv
  | resBorrow hv => exact .resBorrow hv
  | box hv => exact .box hv
  | bot hv => exact .bot hv
  | fnPtr hv => exact .fnPtr hv
  | tuple hv _ ih => exact .tuple hv ih
  | adt hv hd hmove hlen _ ih => exact .adt hv hd hmove hlen ih
  | variants hv _ ih => exact .variants hv ih
  | cons hv _ ih => exact .cons hv ih
  | mutLoan hv hα _ ih => exact .mutLoan hv hα ih
  | shrLoan hv hα _ ih => exact .shrLoan hv hα ih
  | resLoan hv hα hβ _ ih => exact .resLoan hv hα hβ ih
  | symbolic hv => exact .symbolic hv
  | ifThenElse hv _ _ ih₀ ih₁ => exact .ifThenElse hv ih₀ ih₁

/-- The `Move` constraints of `Δ` agree with the concretizations: this is the
    `tyVarsWf.move` field of `Env.WellFormed`, which is where the moveability lemmas
    below read the concrete meaning of `Δ ⊢ a : Move`. -/
abbrev TyVarsMoveAgree (D : BC.DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {name : String}, TyVarMove Δ name →
    ∃ τ, Δ.types name = some τ ∧ τ.Moveable D BC.TyVarCtx.empty

/-- Forgettable values have the structural moveability certificate, independently
    of where their cyclic partners are stored. -/
theorem Forgettable.structMoveable_of_wellFormed {Δ : TyVarCtx} {Γ : LftCtx}
    {allowDead : Bool} {v : Value} (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ ∅ allowDead)
    (hal : Value.AllValidLifetimes Γ v)
    (h : Forgettable D Δ Γ ∅ false v)
    (hHL : v.HiddenLive Γ) : v.StructMoveable D Δ Γ :=
  h.structMoveable hD hwf hal hHL

private theorem option_sizeOf_pos {β : Type} [SizeOf β] (o : Option β) : 0 < sizeOf o := by
  cases o with
  | none => simp only [Option.none.sizeOf_spec]; omega
  | some a => simp only [Option.some.sizeOf_spec]; omega

/-- Conditional source inversion retains a genuine moveable target for each
    branch unless the whole source is forgettable. -/
private theorem bcMoveable_ifThenElse_inv {Δ : BC.TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {s : SymbolicId} {τ₀ τ₁ target : BC.Ty}
    (h : BC.SubtypeTF D Δ Γ Α (.ifThenElse s τ₀ τ₁) target)
    (hm : target.Moveable D Δ) :
    BC.Forgettable D Δ Γ Α false (.ifThenElse s τ₀ τ₁) ∨
      (∃ ρ, BC.Subtype D Δ Γ Α τ₀ ρ ∧ ρ.Moveable D Δ) ∧
      (∃ ρ, BC.Subtype D Δ Γ Α τ₁ ρ ∧ ρ.Moveable D Δ) := by
  have key : ∀ n, ∀ {target : BC.Ty}, sizeOf target < n →
      BC.SubtypeTF D Δ Γ Α (.ifThenElse s τ₀ τ₁) target → target.Moveable D Δ →
      BC.Forgettable D Δ Γ Α false (.ifThenElse s τ₀ τ₁) ∨
        (∃ ρ, BC.Subtype D Δ Γ Α τ₀ ρ ∧ ρ.Moveable D Δ) ∧
        (∃ ρ, BC.Subtype D Δ Γ Α τ₁ ρ ∧ ρ.Moveable D Δ) := by
    intro n
    induction n with
    | zero => intro target hs; omega
    | succ n ih =>
        intro target hs h hm
        cases h with
        | fnPtr hv => cases hv
        | refl he =>
            cases he
            rw [BC.Ty.isMoveable_ifThenElse] at hm
            exact Or.inr ⟨⟨τ₀, .refl, hm.1⟩, ⟨τ₁, .refl, hm.2⟩⟩
        | ifThenElse hv ht h₀ h₁ =>
            cases hv; subst ht
            rw [BC.Ty.isMoveable_ifThenElse] at hm
            exact Or.inr ⟨⟨_, h₀.toSubtype, hm.1⟩, ⟨_, h₁.toSubtype, hm.2⟩⟩
        | bot hv ht hf hc => cases hv; exact Or.inl hf
        | mutBorrowDeadRight ht hd hf => exact Or.inl hf
        | shrBorrowDeadRight ht hd hf => exact Or.inl hf
        | mutLoanRightForget hv ht hi hf =>
            cases hv; subst ht
            simp only [BC.Ty.isMoveable_mutLoan, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.ofOpt_eq_none] at hm
            obtain ⟨rfl, hmove⟩ := hm
            simp only [BC.LftCtx.killOpt] at hi
            exact ih (by simp only [BC.Ty.mutLoan.sizeOf_spec] at hs; omega) hi hmove
        | mutLoanRight hv ht hi =>
            cases hv; subst ht
            exact ih (by simp only [BC.Ty.mutLoan.sizeOf_spec] at hs; omega) hi
              (BC.Ty.isMoveable_mutLoan.mp hm).2
        | shrLoanRight hv ht hi =>
            cases hv; subst ht
            simp only [BC.Ty.isMoveable_shrLoan, BC.LftVar.monadLift_eq_ofOpt,
              BC.LftVar.ofOpt_eq_none] at hm
            obtain ⟨rfl, hmove⟩ := hm
            exact ih (by simp only [BC.Ty.shrLoan.sizeOf_spec] at hs; omega)
              (hi.retarget_alpha (BC.AlphaRetarget.same.insert_dead (BC.LftDead.emptyDead rfl))) hmove
        | @resLoanRight Γ Α v w α β p c f ht hd hpc hcf hi =>
            subst ht
            have hsmall : sizeOf (BC.Ty.mutLoan β f) < n := by
              have := option_sizeOf_pos (α >>= fun a => pure (BC.LftVar.free a))
              simp only [BC.Ty.mutLoan.sizeOf_spec, BC.Ty.resLoan.sizeOf_spec] at hs ⊢
              omega
            rw [BC.Ty.isMoveable_resLoan] at hm
            exact ih hsmall hi (BC.Ty.isMoveable_mutLoan.mpr ⟨hm.2.1, hm.2.2⟩)
        | @resBorrowRight Γ Α v w α β p f ht hi =>
            subst ht
            have hsmall : sizeOf (BC.Ty.mutBorrow β f p) < n := by
              have := option_sizeOf_pos (α >>= fun a => pure (BC.LftVar.free a))
              simp only [BC.Ty.mutBorrow.sizeOf_spec, BC.Ty.resBorrow.sizeOf_spec] at hs ⊢
              omega
            exact ih hsmall hi (.mutBorrow rfl)
        | literalValue hv | symbolicElim hv | symbolicSubtype hv | symbolicLeft hv
        | mutBorrow hv | shrBorrow hv | mutLoan hv | shrLoan hv | box hv | tuple hv
        | resLoan hv | resBorrow hv | resLoanLeft hv | resBorrowLeft hv
        | mutLoanDeadLeft hv | shrLoanDeadLeft hv | shrLoanSubsumed hv
        | adt hv | cons hv | consAdt _ hv | adtStruct _ hv | adtStructAdt _ hv
        | variants hv | consVariants hv | variantsAdt hv | adtVariants hv | variantsStruct hv
        | variantsCons hv => cases hv
  exact key (sizeOf target + 1) (Nat.lt_succ_self _) h hm

/-- **Subtyping reflects moveability in LLBC^α.**

    If an LLBC^α value converts to a BC type below a moveable type, then the value
    itself is moveable. The *type-level* BC statement is false — `Subtype-Bot`
    places every forgettable type below `⊥⟨τ_b⟩`, which is moveable;
    `Subtype-MutableLoan` only makes the loan lifetime *dead*, not empty; and
    `Subtype-Adt-Struct` unfolds a folded ADT (move-clause based moveability) into
    a constructor application (field based moveability). So the subtyping is
    inverted per source head by the `SubtypeTF` inversions in
    `BC/Proofs/MoveTransport.lean`, each returning either `Forgettable false μ` or
    a field/loan certificate, and the value carries its fields, closing every gap
    at the LLBC^α level: `Forgettable.structMoveable` for `Subtype-Bot`,
    `lft_eq_none_of_dead` for `Subtype-MutableLoan`, and — for `Subtype-Adt-Struct`
    — folding the folded-ADT value to a constructor application
    (`Subtype-Cons-Adt`) and consuming `Subtype.isMoveable_inv_cons`, whose fields
    are then genuinely field based on both sides of the unfold. -/
private theorem hasType_structMoveable {Δ : TyVarCtx} {Γ : LftCtx}
    {allowDead : Bool} {v : Value} {μ τ : BC.Ty}
    (hD : D.WellFormed) (htyMove : TyVarsMoveAgree D Δ)
    (hwf : v.WellFormed D Δ Γ ∅ allowDead) (hal : Value.AllValidLifetimes Γ v)
    (hanc : v.AnchorsHidden) (hHL : v.HiddenLive Γ)
    (hto : (v.toBC = μ)) (hsub : BC.Subtype D Δ.toBC Γ ∅ μ τ)
    (hmv : τ.Moveable D Δ.toBC) :
    v.StructMoveable D Δ Γ := by
  -- Permissive mode, for the same reason as in `Forgettable.structMoveable`.
  have hwf : v.WellFormed D Δ Γ ∅ true := hwf.to_allowDead
  have key : ∀ nv, ∀ {v : Value} {μ τ : BC.Ty},
      sizeOf v < nv →
      v.WellFormed D Δ Γ ∅ true → Value.AllValidLifetimes Γ v → v.AnchorsHidden →
      v.HiddenLive Γ →
      (v.toBC = μ) → BC.Subtype D Δ.toBC Γ ∅ μ τ → τ.Moveable D Δ.toBC →
      v.StructMoveable D Δ Γ := by
    intro nv
    induction nv with
    | zero => intro v μ τ hsv; omega
    | succ nv ihv =>
        intro v μ τ hsv hwf hal hanc hHL hto hsub₀ hmv₀
        have hμwf : μ.WellFormedL D Δ.toBC := hto ▸ hwf.toBC
        have hμc : μ.Closed := hto ▸ (hwf.weak hD).toBC_closed
        have hτlc : τ.ClosedIn [] := (hsub₀.closed_iff hD).mp hμc
        have hstf : BC.SubtypeTF D Δ.toBC Γ ∅ μ τ :=
          hsub₀.toTransFreeRec hD (hto ▸ (hwf.weak hD).toBCWF) hμc hτlc
        have hmv := hmv₀
        clear hsub₀ hmv₀
        have hsub := hstf.toSubtype
        have hescape : BC.Forgettable D Δ.toBC Γ ∅ false μ → v.StructMoveable D Δ Γ :=
          fun hf => Forgettable.structMoveable hD hwf hal hHL
            (Forgettable.of_toBC hD hwf hal hto hf hHL hanc.anchorsDead)
        apply Value.toBC_cases hto
        case fnPtr =>
            intros
            rename_i hv he
            subst hv
            simp only [Value.StructMoveable]
        case litVisible =>
            intros
            rename_i hv he
            subst hv
            simp only [Value.StructMoveable]
        case ifThenElseTrue =>
            intro s inner τinner τ_i_0 τother hv hi he
            subst hv; subst he
            simp only [Value.StructMoveable]
            rcases bcMoveable_ifThenElse_inv hstf hmv with hf | ⟨⟨ρ, hs, hm⟩, hother⟩
            · simpa only [Value.StructMoveable] using hescape hf
            · exact ihv (by simp at hsv ⊢; omega) hwf.1 hal.1 hanc hHL hi hs hm
        case ifThenElseFalse =>
            intro s inner τinner τ_i_0 τother hv hi he
            subst hv; subst he
            simp only [Value.StructMoveable]
            rcases bcMoveable_ifThenElse_inv hstf hmv with hf | ⟨hother, ⟨ρ, hs, hm⟩⟩
            · simpa only [Value.StructMoveable] using hescape hf
            · exact ihv (by simp at hsv ⊢; omega) hwf.1 hal.1 hanc hHL hi hs hm
        case resLoanReserved =>
            intro ℓ α₀ α p c vis β₀ β f ts hv he
            subst hv; subst he
            rcases BC.Subtype.isMoveable_inv_resLoan hstf hmv with hf | ⟨hd, hm⟩
            · exact hescape hf
            · exact ((hd.leDead hwf.2.1).not_live hal.2.2.1).elim
        case resLoanVisible =>
            intro ℓ α₀ α p c β₀ β f ts hv he
            subst hv; subst he
            rcases BC.Subtype.isMoveable_inv_mutLoan hstf hmv with hf | ⟨hd, hm⟩
            · exact hescape hf
            · rcases hd with he | hd
              · subst he
                exact (((BC.LftDead.emptyDead rfl).leDead hwf.2.1).not_live hal.2.2.1).elim
              · exact ((hd.leDead hwf.2.1).not_live hal.2.2.1).elim
        case resLoanHidden =>
            intros
            subst_vars
            exact (((hwf.2.2.2.2.2.2.2.2.1 rfl).leDead hwf.2.1).not_live hal.2.2.1).elim
        case resBorrowReserved | resBorrowMutable | cyclicResBorrow =>
            intros
            subst_vars
            simp only [Value.StructMoveable]
        case activatedResLoan =>
            intro α p c β f inner hv he
            subst hv; subst he
            rcases BC.Subtype.isMoveable_inv_resLoan hstf hmv with hf | ⟨hd, ρ, hs, hm⟩
            · exact hescape hf
            · simp only [Value.StructMoveable]
              exact ihv (v := inner) (by simp at hsv ⊢; omega) hwf.2.2.1 hal.2.2.1 hanc hHL rfl
                (BC.SubtypeM.trans hwf.2.2.2 hs) hm
        case activatedResBorrow =>
            intro α p β f inner hv he
            subst hv; subst he
            simp only [Value.StructMoveable]
            exact ihv (v := inner) (by simp at hsv ⊢; omega) hwf.2.1 hal.2.2.1 hanc hHL rfl
              hwf.2.2 (.mutBorrow rfl)
        case cyclicResLoanVisible =>
            intro ℓ Α_c β₀ β f ts inner hv he
            subst hv; subst he
            rcases BC.Subtype.isMoveable_inv_mutLoan (α := some _) hstf hmv with hf | ⟨hd, hm⟩
            · exact hescape hf
            · rcases hd with he | hd
              · cases he
              · exact (hd.not_live hal.2.1).elim
        case cyclicResLoanHidden =>
            intro ℓ Α_c β₀ β f ts inner hv he
            subst hv
            exact ((hwf.2.1 rfl).not_live hal.2.1).elim
        case litUntagged | litHidden =>
            intros
            rename_i hv _
            subst hv; simp only [Value.StructMoveable]
        case mutBorrow =>
            intros
            rename_i hv _ _
            subst hv; simp only [Value.StructMoveable]
        case deadMutBorrow =>
            intros
            rename_i α τ_p τ_c ov hv hτ
            subst hv
            cases ov with
            | none => simp only [Value.StructMoveable]
            | some w =>
                simp only [Value.StructMoveable]
                exact Forgettable.structMoveable hD hwf.2.2.2.2.2.2.2.2.2 hal.2.2.2.2.2
                  hHL hwf.2.2.2.2.2.2.2.1
        case shrBorrow =>
            intros
            rename_i hv _
            subst hv; simp only [Value.StructMoveable]
        case deadShrBorrow =>
            intros
            rename_i α τ_inner ov hv hτ
            subst hv
            cases ov with
            | none => simp only [Value.StructMoveable]
            | some w =>
                simp only [Value.StructMoveable]
                exact Forgettable.structMoveable hD hwf.2.2.2.2.2.2 hal.2.2.2 hHL hwf.2.2.2.2.1
        case box =>
            intros
            rename_i hv _ _
            subst hv; simp only [Value.StructMoveable]
        case bot =>
            intros
            rename_i ov τ_inner hv hτ
            subst hv
            cases ov with
            | none => simp only [Value.StructMoveable]
            | some w =>
                simp only [Value.StructMoveable]
                exact Forgettable.structMoveable hD hwf.2.2.1 hal hHL hwf.1
        case mutLoanVisible =>
            intros
            rename_i hv hτ
            /- `toBC`'s visible-ML case: BC sees the loan wrapper, so the BC
               moveability inversion for a mutable loan applies. -/
            subst hv; subst hτ
            rcases BC.Subtype.isMoveable_inv_mutLoan (α := some _) hstf hmv with hf | ⟨hβ, _⟩
            · exact hescape hf
            · rcases hβ with hnone | hdead
              · simp at hnone
              · exact absurd hal.2.1 hdead.not_live
        case mutLoanHidden =>
            intros
            rename_i hv hτ
            /- `toBC`'s hidden-ML case: a hidden loan's current lifetime is dead by
               well-formedness while `Value.AllValidLifetimes` makes it live in the
               same `Γ`, so this source cannot occur here. -/
            subst hv; subst hτ
            exact absurd hal.2.1 (hwf.2.1 rfl).not_live
        case virtualMutLoan =>
            intros
            rename_i hv hτ
            subst hv; subst hτ
            rcases BC.Subtype.isMoveable_inv_mutLoan (α := some _) hstf hmv with hf | ⟨hβ, _⟩
            · exact hescape hf
            · rcases hβ with hnone | hdead
              · simp at hnone
              · exact absurd hal.2.1 hdead.not_live
        case cyclicMutBorrow =>
            intros
            rename_i hv hτ
            subst hv; subst hτ
            simp only [Value.StructMoveable]
        case pinnedMutBorrow =>
            intros
            rename_i hv hτ
            subst hv; subst hτ
            simp only [Value.StructMoveable]
        case cyclicMutLoanVisible =>
            intros
            rename_i hv hτ
            /- `toBC`'s visible-CML case: as for a concrete mutable loan the BC
               inversion applies, but a cyclic loan's lifetime is optional, so
               instead of a contradiction it yields the empty lifetime, and the
               inversion's own certificate is not needed. -/
            subst hv; subst hτ
            rcases BC.Subtype.isMoveable_inv_mutLoan hstf hmv with hf | ⟨hβ, -⟩
            · exact hescape hf
            · simp only [Value.StructMoveable]
              rcases hβ with hnone | hdead
              · exact hnone
              · exact lft_eq_none_of_dead hdead hal.1
        case cyclicMutLoanHidden =>
            intros
            rename_i hv hτ
            /- `toBC`'s hidden-CML case: unlike a hidden concrete mutable loan
               this cannot be refuted — a cyclic loan's lifetime is optional and
               `LftLiveOpt Γ none` is vacuous — so hiding merely forces the
               lifetime to be empty. -/
            subst hv; subst hτ
            simp only [Value.StructMoveable]
            exact lft_eq_none_of_dead (hwf.1 rfl) hal.1
        case var =>
            intros
            rename_i hv hτ
            subst hv; subst hτ
            rcases BC.Subtype.isMoveable_inv_var hstf hmv with hmvvar | hf
            · obtain ⟨τ_c, hlookup, hwfInner, htype, _, _, _⟩ := hwf
              obtain ⟨τ_c', hlookup', hmvτ⟩ := htyMove hmvvar
              have hτeq : τ_c' = τ_c :=
                Option.some.inj (hlookup'.symm.trans hlookup)
              subst hτeq
              simp only [Value.StructMoveable]
              simp only [Value.var.sizeOf_spec] at hsv
              exact ihv (by omega) hwfInner hal hanc hHL rfl htype
                (bcIsMoveable_mono (Δ := BC.TyVarCtx.empty)
                  (by
                    intro c hc
                    simp only [BC.TyVarCtx.empty] at hc
                    exact absurd hc (by simp))
                  hmvτ)
            · exact hescape hf
        case fakeMutLoan =>
            intros
            rename_i hv htoi hτ
            subst hv; subst hτ
            rcases BC.Subtype.isMoveable_inv_mutLoan hstf hmv with hf | ⟨hβ, ρcert⟩
            · exact hescape hf
            · obtain ⟨ρ, hsubρ, hmvρ⟩ := ρcert
              simp only [Value.StructMoveable]
              simp only [Value.fakeMutLoan.sizeOf_spec] at hsv
              refine ⟨?_, ihv (by omega) hwf hal.2 hanc hHL htoi hsubρ hmvρ⟩
              rcases hβ with hnone | hdead
              · exact hnone
              · exact lft_eq_none_of_dead hdead hal.1
        case shrLoanVisible =>
            intros
            rename_i hv htoi hτ
            /- `toBC`'s visible-SL case: BC sees the loan, so the BC inversion
               applies. Its certificate makes the loan's lifetime dead, which is
               also what brings the payload's well-formedness index — grown to
               `insert β ∅` by the visible loan — back down to `∅`. -/
            subst hv; subst hτ
            rcases BC.Subtype.isMoveable_inv_shrLoan hstf hmv with hf | ⟨hβ, ρcert⟩
            · exact hescape hf
            · obtain ⟨ρ, hsubρ, hmvρ⟩ := ρcert
              have hdead := lftDead_of_none_or_dead hβ
              simp only [Value.StructMoveable]
              simp only [Value.shrLoan.sizeOf_spec] at hsv
              refine ⟨lft_eq_none_of_dead hdead hal.1,
                ihv (by omega) (hwf.2.to_empty_alpha (fun γ hγ => ?_) hHL)
                  hal.2 hanc hHL htoi hsubρ hmvρ⟩
              simp only [reduceIte, Finset.mem_insert] at hγ
              rcases hγ with rfl | hγ
              · exact hdead
              · simp at hγ
        case shrLoanHidden =>
            intros
            rename_i hv htoi hτ
            /- `toBC`'s hidden-SL case: BC sees no wrapper at all, so the ambient
               subtyping applies verbatim to the payload; the loan's own
               justification at `Α = ∅` is that its lifetime is dead. -/
            subst hv; subst hτ
            have hdead := lftDead_of_none_or_dead
              (Or.inr (by
                rcases hwf.1 rfl with hd | ⟨γ, hγ, -⟩
                · exact hd.2
                · simp at hγ))
            simp only [Value.StructMoveable]
            simp only [Value.shrLoan.sizeOf_spec] at hsv
            exact ⟨lft_eq_none_of_dead hdead hal.1,
              ihv (by omega) hwf.2 hal.2 hanc hHL htoi hsub hmv⟩
        case tuple =>
            intros
            rename_i hv hτ hlen htos
            subst hv; subst hτ
            rcases BC.Subtype.isMoveable_inv_tuple hstf hmv with hf | hcert
            · exact hescape hf
            · simp only [Value.StructMoveable]
              intro w hw
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
              have hmemsz := List.sizeOf_lt_of_mem hw
              simp only [Value.tuple.sizeOf_spec] at hsv
              obtain ⟨ρ, hsubρ, hmvρ⟩ := hcert i (by omega)
              exact ihv (by omega) (Values.WellFormed.get hwf i hi)
                (Values.AllValidLifetimes.get hal i hi) (Values.AnchorsHidden.get hanc i hi)
                (fun η hη => hHL η (Values.mem_hidden_of_getElem hi hη))
                (htos i hi) hsubρ hmvρ
        case cons =>
            intros
            rename_i hv hlen htos hτ
            subst hv; subst hτ
            simp only [Value.StructMoveable]
            intro w hw
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
            have hmemsz := List.sizeOf_lt_of_mem hw
            simp only [Value.adt.sizeOf_spec] at hsv
            have hvs := hwf.adt_values
            obtain ⟨T_d, hd, _, _, hlenτ, _⟩ := hwf
            rcases BC.Subtype.isMoveable_inv_cons hD hd hlenτ hstf hmv
              k (by omega) with ⟨ρ, hsubρ, hmvρ⟩ | hforg
            · exact ihv (by omega) (Values.WellFormed.get hvs k hk)
                (Values.AllValidLifetimes.get (adt_fieldsLive hal) k hk)
                (Values.AnchorsHidden.get hanc.2 k hk)
                  (fun η hη => hHL η (List.mem_append_right _ (Values.mem_hidden_of_getElem hk hη))) (htos k hk) hsubρ hmvρ
            · exact Forgettable.structMoveable hD (Values.WellFormed.get hvs k hk)
                (Values.AllValidLifetimes.get (adt_fieldsLive hal) k hk) (fun η hη => hHL η (List.mem_append_right _ (Values.mem_hidden_of_getElem hk hη)))
                (Forgettable.of_toBC hD (Values.WellFormed.get hvs k hk)
                  (Values.AllValidLifetimes.get (adt_fieldsLive hal) k hk) (htos k hk) hforg
                  (fun η hη => hHL η (List.mem_append_right _ (Values.mem_hidden_of_getElem hk hη)))
                  (Values.AnchorsHidden.get hanc.2 k hk).anchorsDead)
        case adt =>
            intros
            rename_i T n αs τs vs ηs ζ φ hv hτ
            subst hv
            have hsome : ∃ lfts, αs = some lfts := by
              cases αs with
              | none =>
                  obtain ⟨Td, hd, hshape, _⟩ := hwf
                  simp at hshape
              | some lfts => exact ⟨lfts, rfl⟩
            obtain ⟨⟨lfts, θ₀⟩, rfl⟩ := hsome
            simp only [Option.map_some, Option.getD_some] at hτ
            subst hτ
            by_cases hplain : ηs = [] ∧ ζ = none
            swap
            · /- Outside bottoms the fold anchor is empty (`anchors_hidden`), so by `W` this
                 case is `η⃗ ≠ []` with the fields typed in `Γ` at the hidden instantiation, and
                 BC's moveability of the folded type gives moveable supertypes of the field
                 types at every instantiation (`Subtype.isMoveable_inv_adt`). -/
              have hζ : ζ = none := hanc.1
              subst hζ
              have hηne : ηs ≠ [] := fun h => hplain ⟨h, rfl⟩
              have hwf₀ := hwf
              obtain ⟨T_d, hd, _, _, hlenτ, hn, _, hnc, hlen, _, hty, _, _⟩ := hwf₀
              simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
                at hlen hty
              have hex : T_d.ctorExists n ≠ [] := by
                intro he
                apply hηne
                have hl := (hnc rfl).1
                rw [he] at hl
                exact List.length_eq_zero_iff.mp hl
              rw [coeLft_eq_map] at hstf
              rcases BC.Subtype.isMoveable_inv_adt hD hd hlenτ hn hex hstf hmv with hf | hcert
              · exact hescape (by rwa [coeLft_eq_map])
              · simp only [Value.StructMoveable]
                intro w hw
                obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
                have hmemsz := List.sizeOf_lt_of_mem hw
                simp only [Value.adt.sizeOf_spec] at hsv
                have hk' : k < (T_d.fieldTypesExists n lfts τs (ηs.map some)).length := hlen ▸ hk
                obtain ⟨ρ, hsubρ, hmvρ⟩ := hcert (ηs.map some) k hk'
                have htyk : BC.Subtype D Δ.toBC Γ ∅ vs[k].toBC
                    (T_d.fieldTypesExists n lfts τs (ηs.map some))[k] := hty trivial k hk hk'
                exact ihv (by omega) (Values.WellFormed.get hwf.adt_values k hk)
                  (Values.AllValidLifetimes.get hal.2.2.2.2 k hk)
                  (Values.AnchorsHidden.get hanc.2 k hk)
                  (fun η hη => hHL η (List.mem_append_right _ (Values.mem_hidden_of_getElem hk hη))) rfl (.trans htyk hsubρ) hmvρ
            obtain ⟨rfl, rfl⟩ := hplain
            obtain ⟨T_d, hd, hlenτ, hn, hlenvs, hty⟩ := foldedAdt_fields hwf
            have hlenα : lfts.length = T_d.lifetimes.length := by
              obtain ⟨Td, hd', _, hα, _⟩ := hwf
              obtain rfl := hd.unique hd'
              exact (hα lfts θ₀ rfl).1
            have hfold : BC.Subtype D Δ.toBC Γ ∅
                (.cons T n τs (vs.map Value.toBC)) (.adt T (lfts.map BC.LftVar.ofOpt) τs) := by
              refine .consAdtOld rfl rfl hd (by simpa using hlenα) rfl (fun _ _ => .refl) hn
                rfl (by simp only [List.length_map, hlenvs]) ?_ hlenτ (hwf.adt_ctorExists_nil hd)
              intro k hk
              rw [List.length_map] at hk
              rw [List.getElem_map]
              exact hty k hk (by omega)
            have hadtC : (BC.Ty.adt T (lfts.map BC.LftVar.ofOpt) τs).Closed := by
              simpa only [Value.toBC, coeLft_eq_map] using (hwf.weak hD).toBC_closed
            have hconsC := (hfold.closed_iff hD).mpr hadtC
            have hconswf :
                (BC.Ty.cons T n τs (vs.map Value.toBC)).WellFormedL D Δ.toBC :=
              (BC.Subtype.wellFormedL_iff hD hfold hconsC).mpr
                (by simpa only [Value.toBC, coeLft_eq_map] using hwf.toBC)
            have hconsWF : (BC.Ty.cons T n τs (vs.map Value.toBC)).WellFormed D Δ.toBC :=
              hconswf.toWF hconsC
            have hstfcons : BC.SubtypeTF D Δ.toBC Γ ∅
                (.cons T n τs (vs.map Value.toBC)) τ :=
              BC.Subtype.toTransFreeRec hD hconsWF hconsC hτlc
                (BC.SubtypeM.trans hfold (by rwa [coeLft_eq_map] at hsub))
            simp only [Value.StructMoveable]
            intro w hw
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
            have hmemsz := List.sizeOf_lt_of_mem hw
            simp only [Value.adt.sizeOf_spec] at hsv
            have hkmap : k < (vs.map Value.toBC).length := by
              rw [List.length_map]; exact hk
            rcases BC.Subtype.isMoveable_inv_cons hD hd hlenτ hstfcons hmv k hkmap with
              ⟨ρ, hsubρ, hmvρ⟩ | hforg
            · rw [List.getElem_map] at hsubρ
              exact ihv (by omega) (Values.WellFormed.get hwf.adt_values k hk)
                (Values.AllValidLifetimes.get hal.2.2.2.2 k hk) (Values.AnchorsHidden.get hanc.2 k hk)
                  (fun η hη => hHL η (List.mem_append_right _ (Values.mem_hidden_of_getElem hk hη)))
                rfl hsubρ hmvρ
            · rw [List.getElem_map] at hforg
              exact Forgettable.structMoveable hD (Values.WellFormed.get hwf.adt_values k hk)
                (Values.AllValidLifetimes.get hal.2.2.2.2 k hk) (fun η hη => hHL η (List.mem_append_right _ (Values.mem_hidden_of_getElem hk hη)))
                (Forgettable.of_toBC hD (Values.WellFormed.get hwf.adt_values k hk)
                  (Values.AllValidLifetimes.get hal.2.2.2.2 k hk) rfl hforg
                  (fun η hη => hHL η (List.mem_append_right _ (Values.mem_hidden_of_getElem hk hη)))
                  (Values.AnchorsHidden.get hanc.2 k hk).anchorsDead)
        case variants =>
            intros
            rename_i T n τs vs V hv hτ
            subst hv; subst hτ
            have hμWF := hμwf.toWF hμc
            obtain ⟨T_d, hd, hn, hV, -⟩ := hwf.2.1
            obtain ⟨-, ⟨T_d', hd', -, hlenV, -⟩, -⟩ :=
              BC.Ty.WellFormedL.variants_iff.mp hV.toL
            obtain rfl := hd.unique hd'
            rw [List.length_set] at hlenV
            have hlk : BC.Variants.lookup (V.set n (some (vs.map Value.toBC))) n =
                some (vs.map Value.toBC) := BC.Variants.lookup_set_self (by
                  omega)
            simp only [Value.StructMoveable]
            intro w hw
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
            have hmemsz := List.sizeOf_lt_of_mem hw
            simp only [Value.variants.sizeOf_spec] at hsv
            have hkmap : k < (vs.map Value.toBC).length := by
              rw [List.length_map]; exact hk
            rcases BC.Subtype.isMoveable_inv_variants hD hμWF hstf hmv n _ hlk k hkmap with
              ⟨ρ, hsubρ, hmvρ⟩ | hforg
            · rw [List.getElem_map] at hsubρ
              exact ihv (by omega) (Values.WellFormed.get hwf.2.2 k hk)
                (Values.AllValidLifetimes.get hal.1 k hk) (Values.AnchorsHidden.get hanc k hk)
                  (fun η hη => hHL η (Values.mem_hidden_of_getElem hk hη))
                rfl hsubρ hmvρ
            · rw [List.getElem_map] at hforg
              exact Forgettable.structMoveable hD (Values.WellFormed.get hwf.2.2 k hk)
                (Values.AllValidLifetimes.get hal.1 k hk)
                (fun η hη => hHL η (Values.mem_hidden_of_getElem hk hη))
                (Forgettable.of_toBC hD (Values.WellFormed.get hwf.2.2 k hk)
                  (Values.AllValidLifetimes.get hal.1 k hk) rfl hforg
                  (fun η hη => hHL η (Values.mem_hidden_of_getElem hk hη))
                  (Values.AnchorsHidden.get hanc k hk).anchorsDead)
  exact key (sizeOf v + 1) (Nat.lt_succ_self _) hwf hal hanc hHL hto hsub hmv

/-- A BC-moveable type has a structurally moveable LLBC^α value behind it.

    This is `hasType_structMoveable` at `Subtype-Refl`. Only this direction is
    needed (by `opMove_sim_held`); the converse fails on a folded ADT, whose
    LLBC^α moveability is the pointwise reading of the fields while
    `BC.Ty.Moveable` additionally requires the declaration to carry a move
    clause. -/
private theorem toBC_structMoveable {Δ : TyVarCtx} {Γ : LftCtx}
    {allowDead : Bool} {v : Value} {τ_v : BC.Ty}
    (hD : D.WellFormed) (htyMove : TyVarsMoveAgree D Δ)
    (hwf : v.WellFormed D Δ Γ ∅ allowDead) (hal : Value.AllValidLifetimes Γ v)
    (hanc : v.AnchorsHidden) (hHL : v.HiddenLive Γ)
    (h : (v.toBC = τ_v)) (hmv : τ_v.Moveable D Δ.toBC) :
    v.StructMoveable D Δ Γ :=
  hasType_structMoveable hD htyMove hwf hal hanc hHL h (.refl) hmv

/-! ### The cyclic-mutable-loan measure

`Moveable-CyclicMutableLoan` replaces the loan by a bottom *before* recursing
into the matching cyclic mutable borrow, precisely so that the recursion is well
founded when the borrow transitively contains the loan again: each such step
strictly decreases the number of cyclic mutable loans in the environment. The
counting apparatus below mirrors `Value.pendingCount` /
`Write.pendingCount_balance` in `Sim/Reorg/EndLifetimes/Core/Pending.lean`. -/

mutual
def Value.cyclicMutLoanCount : Value → Nat
  | .lit _ _ => 0
  | .ifThenElse _ _ v _ _ => v.cyclicMutLoanCount
  | .resLoan _ _ _ _ _ v _ _ _ _ _ | .activatedResLoan _ _ _ _ _ v
  | .activatedResBorrow _ _ _ _ v | .cyclicResLoan _ _ _ _ _ _ _ v => v.cyclicMutLoanCount
  | .resBorrow .. | .cyclicResBorrow .. => 0
  | .var _ v => v.cyclicMutLoanCount
  | .tuple vs => Values.cyclicMutLoanCount vs
  | .mutLoan _ _ _ _ _ _ => 0
  | .mutBorrow _ _ _ _ _ v => v.cyclicMutLoanCount
  | .pinnedMutBorrow _ _ _ _ _ _ v => v.cyclicMutLoanCount
  | .deadMutBorrow _ _ _ _ _ none => 0
  | .deadMutBorrow _ _ _ _ _ (some v) => v.cyclicMutLoanCount
  | .fnPtr .. => 0
  | .cyclicMutLoan _ _ _ _ _ _ => 1
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => v.cyclicMutLoanCount
  | .virtualMutLoan _ _ v _ _ => v.cyclicMutLoanCount
  | .fakeMutLoan _ v => v.cyclicMutLoanCount
  | .shrLoan _ _ _ v => v.cyclicMutLoanCount
  | .shrBorrow _ _ _ _ _ => 0
  | .deadShrBorrow _ _ _ none => 0
  | .deadShrBorrow _ _ _ (some v) => v.cyclicMutLoanCount
  | .box v => v.cyclicMutLoanCount
  | .adt _ _ _ _ _ vs _ _ _ => Values.cyclicMutLoanCount vs
  | .variants _ _ _ vs _ => Values.cyclicMutLoanCount vs
  | .bot none _ => 0
  | .bot (some v) _ => v.cyclicMutLoanCount

def Values.cyclicMutLoanCount : List Value → Nat
  | [] => 0
  | v :: vs => v.cyclicMutLoanCount + Values.cyclicMutLoanCount vs
end

def Env.cyclicMutLoanCount (Ω : Env) : Nat :=
  (Ω.bindings.map fun p => p.2.cyclicMutLoanCount).sum

private def Value.cyclicMutLoanCountAt : Value → PathElems → Option Nat
  | v, [] => some v.cyclicMutLoanCount
  | v, e :: P =>
      match v, e with
      | .var _ v, .var => v.cyclicMutLoanCountAt P
      | .ifThenElse _ _ v _ _, .ifThenElse => v.cyclicMutLoanCountAt P
      | .box v, .deref => v.cyclicMutLoanCountAt P
      | .mutBorrow _ _ _ _ _ v, .deref => v.cyclicMutLoanCountAt P
      | .pinnedMutBorrow _ _ _ _ _ _ v, .deref => v.cyclicMutLoanCountAt P
      | .cyclicMutBorrow _ _ _ _ _ _ _ v, .cycle => v.cyclicMutLoanCountAt P
      | .virtualMutLoan _ _ v _ _, .loan => v.cyclicMutLoanCountAt P
      | .fakeMutLoan _ v, .loan => v.cyclicMutLoanCountAt P
      | .resLoan _ _ _ _ _ v _ _ _ _ _, .loan => v.cyclicMutLoanCountAt P
      | .activatedResLoan _ _ _ _ _ v, .loan => v.cyclicMutLoanCountAt P
      | .activatedResBorrow _ _ _ _ v, .loan => v.cyclicMutLoanCountAt P
      | .cyclicResLoan _ _ _ _ _ _ _ v, .loan => v.cyclicMutLoanCountAt P
      | .bot (some v) _, .bot => v.cyclicMutLoanCountAt P
      | .deadMutBorrow _ _ _ _ _ (some v), .bot => v.cyclicMutLoanCountAt P
      | .deadShrBorrow _ _ _ (some v), .bot => v.cyclicMutLoanCountAt P
      | .shrLoan _ _ _ v, .loan => v.cyclicMutLoanCountAt P
      | .tuple vs, .field i =>
          match vs[i]? with
          | none => none
          | some v => v.cyclicMutLoanCountAt P
      | .adt _ _ _ _ _ vs _ _ _, .field i =>
          match vs[i]? with
          | none => none
          | some v => v.cyclicMutLoanCountAt P
      | .variants _ _ _ vs _, .field i =>
          match vs[i]? with
          | none => none
          | some v => v.cyclicMutLoanCountAt P
      | _, _ => none

private theorem Read.cyclicMutLoanCountAt {v old : Value} {P : PathElems}
    (h : Read v P old) :
    v.cyclicMutLoanCountAt P = some old.cyclicMutLoanCount := by
  induction h with
  | resLoan hv hp hi ih | activatedResLoan hv hp hi ih
  | activatedResBorrow hv hp hi ih | cyclicResLoan hv hp hi ih | ifThenElse hv hp hi ih =>
      subst hv; subst hp
      exact ih
  | base hP hv =>
      subst hP
      subst hv
      simp [Value.cyclicMutLoanCountAt]
  | var hv hP hinner ih =>
      subst hv
      subst hP
      exact ih
  | derefBox hv hP hinner ih
  | derefMutBorrow hv hP hinner ih | pinnedMutBorrow hv hP hinner ih
  | cyclicMutBorrow hv hP hinner ih
  | virtualMutLoan hv hP hinner ih
  | fakeMutLoan hv hP hinner ih
  | bot hv hP hinner ih
  | deadMutBorrow hv hP hinner ih
  | deadShrBorrow hv hP hinner ih
  | shrLoan hv hP hinner ih =>
      subst hv
      subst hP
      exact ih
  | fieldTuple hv hlookup hP hinner ih =>
      subst hv
      subst hP
      simp only [Value.cyclicMutLoanCountAt, hlookup]
      exact ih
  | fieldAdt hv hlookup hP hinner ih =>
      subst hv
      subst hP
      simp only [Value.cyclicMutLoanCountAt, hlookup]
      exact ih
  | fieldVariants hv hlookup hP hinner ih =>
      subst hv
      subst hP
      simp only [Value.cyclicMutLoanCountAt, hlookup]
      exact ih

private theorem Values.cyclicMutLoanCount_set_balance :
    ∀ {vs : List Value} {i : Nat} {old new : Value},
      vs[i]? = some old →
      Values.cyclicMutLoanCount (vs.set i new) + old.cyclicMutLoanCount =
        Values.cyclicMutLoanCount vs + new.cyclicMutLoanCount := by
  intro vs
  induction vs with
  | nil => intro i; simp
  | cons v vs ih =>
      intro i old new hget
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst v
          simp only [List.set_cons_zero, Values.cyclicMutLoanCount]
          ac_rfl
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          simp only [List.set_cons_succ, Values.cyclicMutLoanCount]
          have hbalance := ih (new := new) hget
          omega

private theorem Write.cyclicMutLoanCount_balance {v new out : Value} {P : PathElems}
    (h : Write v P new out) :
    out.cyclicMutLoanCount + (v.cyclicMutLoanCountAt P).getD 0 =
      v.cyclicMutLoanCount + new.cyclicMutLoanCount := by
  induction h with
  | resLoan hv hp ho hi ih | activatedResLoan hv hp ho hi ih
  | activatedResBorrow hv hp ho hi ih | cyclicResLoan hv hp ho hi ih | ifThenElse hv hp ho hi ih =>
      subst hv; subst hp; subst ho
      exact ih
  | base hP hout =>
      subst hP
      subst hout
      simp [Value.cyclicMutLoanCountAt, Nat.add_comm]
  | var hv hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp only [Value.cyclicMutLoanCount, Value.cyclicMutLoanCountAt]
      omega
  | derefBox hv hP hout hinner ih
  | derefMutBorrow hv hP hout hinner ih | pinnedMutBorrow hv hP hout hinner ih
  | cyclicMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih
  | fakeMutLoan hv hP hout hinner ih
  | bot hv hP hout hinner ih
  | deadMutBorrow hv hP hout hinner ih
  | deadShrBorrow hv hP hout hinner ih
  | shrLoan hv hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp only [Value.cyclicMutLoanCount, Value.cyclicMutLoanCountAt]
      omega
  | @fieldTuple _ _ _ old replacement vs i projs Pi hv hlookup hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp only [Value.cyclicMutLoanCount, Value.cyclicMutLoanCountAt, hlookup]
      have hlist := Values.cyclicMutLoanCount_set_balance (new := replacement) hlookup
      omega
  | @fieldAdt _ _ _ old replacement T n? cns αs τs vs _ _ _ i projs Pi
      hv hlookup hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp only [Value.cyclicMutLoanCount, Value.cyclicMutLoanCountAt, hlookup]
      have hlist := Values.cyclicMutLoanCount_set_balance (new := replacement) hlookup
      omega
  | @fieldVariants _ _ _ old replacement T n? τs vs V i projs Pi
      hv hlookup hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp only [Value.cyclicMutLoanCount, Value.cyclicMutLoanCountAt, hlookup]
      have hlist := Values.cyclicMutLoanCount_set_balance (new := replacement) hlookup
      omega

private theorem cyclicMutLoanCountSum_set_balance :
    ∀ {bindings : List (Binder × Value)} {i : Nat} {b : Binder}
      {old new : Value},
      bindings[i]? = some (b, old) →
      ((bindings.set i (b, new)).map fun p => p.2.cyclicMutLoanCount).sum +
          old.cyclicMutLoanCount =
        (bindings.map fun p => p.2.cyclicMutLoanCount).sum + new.cyclicMutLoanCount := by
  intro bindings
  induction bindings with
  | nil => intro i; simp
  | cons p ps ih =>
      intro i b old new hget
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst p
          simp
          omega
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
          have hbalance := ih (new := new) hget
          omega

private theorem Env.cyclicMutLoanCount_write_balance {Ω Ω' : Env} {π : Path} {old new : Value}
    (hread : EnvRead Ω π old) (hwrite : EnvWrite Ω π new Ω') :
    Ω'.cyclicMutLoanCount + old.cyclicMutLoanCount =
      Ω.cyclicMutLoanCount + new.cyclicMutLoanCount := by
  cases hread with
  | base hlook hread =>
      cases hwrite with
      | @base root root' hlook' hwrite hΩ =>
          have hroot := Option.some.inj (hlook.symm.trans hlook')
          subst hroot
          subst Ω'
          obtain ⟨b, hget, hvalue⟩ := Option.map_eq_some_iff.mp hlook
          subst hvalue
          have hbind : Ω.bindings[π.pos]? = some (b.1, b.2) := hget
          have henv := cyclicMutLoanCountSum_set_balance (new := root') hbind
          have hvalue := hwrite.cyclicMutLoanCount_balance
          have hAt := hread.cyclicMutLoanCountAt
          rw [hAt] at hvalue
          simp only [Option.getD_some] at hvalue
          unfold Env.cyclicMutLoanCount
          rw [Env.bindings_update Ω π.pos root' hbind]
          omega

private theorem Env.cyclicMutLoanCount_write_lt {Ω Ω' : Env} {π : Path} {old new : Value}
    (hread : EnvRead Ω π old) (hwrite : EnvWrite Ω π new Ω')
    (hlt : new.cyclicMutLoanCount < old.cyclicMutLoanCount) :
    Ω'.cyclicMutLoanCount < Ω.cyclicMutLoanCount := by
  have hbalance := Env.cyclicMutLoanCount_write_balance hread hwrite
  omega

/-! ### Transporting reads across the ⊥-substitution

Both a cyclic mutable loan and `⊥⟨τ⟩` (without a virtual value) are *leaves*: no
path descends into them. That is what makes the two transport lemmas below go
through without any disjointness assumption. -/

private theorem Read.nil_of_cyclicMutLoan {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    {Q : PathElems} {r : Value}
    (h : Read (.cyclicMutLoan vis ℓ Α_c α τ_f τs) Q r) : Q = [] := by
  cases h with
  | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv => cases hv
  | ifThenElse hv => cases hv
  | base hp he => exact hp
  | var | derefBox | derefMutBorrow | pinnedMutBorrow | cyclicMutBorrow
      | virtualMutLoan | fakeMutLoan | bot | deadMutBorrow | deadShrBorrow | shrLoan | fieldTuple | fieldAdt | fieldVariants => simp_all

private theorem Read.nil_of_botNone {τ : BC.Ty} {Q : PathElems} {r : Value}
    (h : Read (.bot none τ) Q r) : Q = [] := by
  cases h with
  | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv => cases hv
  | ifThenElse hv => cases hv
  | base hp he => exact hp
  | var | derefBox | derefMutBorrow | pinnedMutBorrow | cyclicMutBorrow
      | virtualMutLoan | fakeMutLoan | bot | deadMutBorrow | deadShrBorrow | shrLoan | fieldTuple | fieldAdt | fieldVariants => simp_all

private theorem path_trichotomy (p q : Path) :
    p.IsPrefix q ∨ q.IsPrefix p ∨ Path.Disjoint p q := by
  by_cases h1 : p.IsPrefix q
  · exact Or.inl h1
  · by_cases h2 : q.IsPrefix p
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)

/-- **Forward transport.**  A read that succeeds before a write at a leaf still
    succeeds after it, at a value that is either unchanged or the result of that
    same write performed inside it. -/
private theorem envRead_after_write_leaf {Ω Ω' : Env} {π_l π_b : Path}
    {old nv w : Value}
    (hleafOld : ∀ {Q : PathElems} {r : Value}, Read old Q r → Q = [])
    (hreadOld : EnvRead Ω π_l old)
    (hw : EnvWrite Ω π_l nv Ω')
    (hr : EnvRead Ω π_b w) :
    ∃ w', EnvRead Ω' π_b w' ∧
      (w' = w ∨ ∃ Q, Read w Q old ∧ Write w Q nv w') := by
  obtain ⟨posl, Pl⟩ := π_l
  obtain ⟨posb, Pb⟩ := π_b
  rcases path_trichotomy ⟨posb, Pb⟩ ⟨posl, Pl⟩ with hpre | hpre | hdisj
  · obtain ⟨hpos, Q, hQ⟩ := hpre
    simp only at hpos hQ
    subst hpos
    subst hQ
    obtain ⟨v₁, v₁', hread₁, hwrite₁, henvwrite₁⟩ := EnvWrite.split hw
    have hv₁ : v₁ = w := EnvRead.det hread₁ hr
    subst hv₁
    obtain ⟨w₀, hread₀, hreadQ⟩ := EnvRead.split hreadOld
    have hw₀ : w₀ = v₁ := EnvRead.det hread₀ hread₁
    subst hw₀
    refine ⟨v₁', ?_, Or.inr ⟨Q, hreadQ, hwrite₁⟩⟩
    have := (EnvWrite.read_append (π' := []) henvwrite₁).mpr (Read.base rfl rfl)
    simpa using this
  · obtain ⟨hpos, Q, hQ⟩ := hpre
    simp only at hpos hQ
    subst hpos
    subst hQ
    obtain ⟨w₀, hread₀, hreadQ⟩ := EnvRead.split hr
    have hw₀ : w₀ = old := EnvRead.det hread₀ hreadOld
    rw [hw₀] at hreadQ
    have hQnil : Q = [] := hleafOld hreadQ
    subst hQnil
    have hwold : w = old := Read.det hreadQ (Read.base rfl rfl)
    subst hwold
    refine ⟨nv, ?_, Or.inr ⟨[], Read.base rfl rfl, Write.base rfl rfl⟩⟩
    have := (EnvWrite.read_append (π' := []) hw).mpr (Read.base rfl rfl)
    simpa using this
  · exact ⟨w, (hw.read_disjoint ⟨hdisj.2, hdisj.1⟩).mpr hr, Or.inl rfl⟩

/-- **Backward transport.**  A leaf other than the written value that is readable
    after a write at a leaf was already readable before it. -/
private theorem envRead_before_write_leaf {Ω Ω' : Env} {π_l π_b : Path}
    {nv r : Value}
    (hleafNew : ∀ {Q : PathElems} {s : Value}, Read nv Q s → Q = [])
    (hleafR : ∀ {Q : PathElems} {s : Value}, Read r Q s → Q = [])
    (hne : r ≠ nv)
    (hw : EnvWrite Ω π_l nv Ω')
    (hr : EnvRead Ω' π_b r) :
    EnvRead Ω π_b r := by
  obtain ⟨posl, Pl⟩ := π_l
  obtain ⟨posb, Pb⟩ := π_b
  rcases path_trichotomy ⟨posb, Pb⟩ ⟨posl, Pl⟩ with hpre | hpre | hdisj
  · obtain ⟨hpos, Q, hQ⟩ := hpre
    simp only at hpos hQ
    subst hpos
    subst hQ
    obtain ⟨v₁, v₁', hread₁, hwrite₁, henvwrite₁⟩ := EnvWrite.split hw
    have hbase : EnvRead Ω' ⟨posb, Pb⟩ v₁' := by
      have := (EnvWrite.read_append (π' := []) henvwrite₁).mpr (Read.base rfl rfl)
      simpa using this
    have hrv : r = v₁' := EnvRead.det hr hbase
    subst hrv
    have hback : Read r Q nv := hwrite₁.readback
    have hQnil := hleafR hback
    subst hQnil
    exact hne (hback.det (.base rfl rfl)).symm |>.elim
  · obtain ⟨hpos, Q, hQ⟩ := hpre
    simp only at hpos hQ
    subst hpos
    subst hQ
    have hreadnv : Read nv Q r := (EnvWrite.read_append hw).mp (by simpa using hr)
    have hQnil := hleafNew hreadnv
    subst hQnil
    exact (hne (hreadnv.det (.base rfl rfl))).elim
  · exact (hw.read_disjoint ⟨hdisj.2, hdisj.1⟩).mp hr

private theorem Read.nil_of_shrBorrow {ℓ : LoanId}
    {α₀ : Lifetime} {τ₀ : BC.Ty} {α : Option Lifetime} {τ : BC.Ty}
    {Q : PathElems} {v : Value} (h : Read (.shrBorrow ℓ α₀ τ₀ α τ) Q v) :
    Q = [] := by
  cases h with
  | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv => cases hv
  | ifThenElse hv => cases hv
  | base hQ hv => exact hQ
  | var hv | derefBox hv | derefMutBorrow hv | pinnedMutBorrow hv
  | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | bot hv | deadMutBorrow hv | deadShrBorrow hv | shrLoan hv 
  | fieldTuple hv | fieldAdt hv | fieldVariants hv => cases hv

private theorem envRead_before_write_bot {Ω Ω' : Env} {π_l π_b : Path}
    {τ : BC.Ty} {r : Value}
    (hw : EnvWrite Ω π_l (.bot none τ) Ω') (hr : EnvRead Ω' π_b r)
    (hne : r ≠ .bot none τ) :
    ∃ r₀, EnvRead Ω π_b r₀ ∧
      (r₀ = r ∨ ∃ Q, Write r₀ Q (.bot none τ) r) := by
  obtain ⟨posl, Pl⟩ := π_l
  obtain ⟨posb, Pb⟩ := π_b
  rcases path_trichotomy ⟨posb, Pb⟩ ⟨posl, Pl⟩ with hpre | hpre | hdisj
  · obtain ⟨hpos, Q, hQ⟩ := hpre
    simp only at hpos hQ
    subst hpos
    subst hQ
    obtain ⟨v₁, v₁', hread₁, hwrite₁, henvwrite₁⟩ := EnvWrite.split hw
    have hbase : EnvRead Ω' ⟨posb, Pb⟩ v₁' := by
      have := (EnvWrite.read_append (π' := []) henvwrite₁).mpr (Read.base rfl rfl)
      simpa using this
    have heq := EnvRead.det hr hbase
    subst r
    exact ⟨v₁, hread₁, Or.inr ⟨Q, hwrite₁⟩⟩
  · obtain ⟨hpos, Q, hQ⟩ := hpre
    simp only at hpos hQ
    subst hpos
    subst hQ
    have hread : Read (.bot none τ) Q r :=
      (EnvWrite.read_append hw).mp (by simpa using hr)
    have hQnil := Read.nil_of_botNone hread
    subst hQnil
    exact (hne (Read.det hread (Read.base rfl rfl))).elim
  · exact ⟨r, (hw.read_disjoint ⟨hdisj.2, hdisj.1⟩).mp hr, Or.inl rfl⟩

private theorem Write.shrLoan_origin_bot {v w : Value} {P : PathElems}
    {τ : BC.Ty} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    (h : Write v P (.bot none τ) (.shrLoan vis ℓ α w)) :
    ∃ w₀, v = .shrLoan vis ℓ α w₀ := by
  cases h with
  | resLoan hv hp ho hi | activatedResLoan hv hp ho hi
  | activatedResBorrow hv hp ho hi | cyclicResLoan hv hp ho hi | ifThenElse hv hp ho hi => cases ho
  | shrLoan hv hP hout hinner =>
      cases hout
      exact ⟨_, hv⟩
  | base hP hout => cases hout
  | var hv hP hout hinner | derefBox hv hP hout hinner
  | derefMutBorrow hv hP hout hinner | pinnedMutBorrow hv hP hout hinner
  | cyclicMutBorrow hv hP hout hinner
  | virtualMutLoan hv hP hout hinner | fakeMutLoan hv hP hout hinner
  | bot hv hP hout hinner => cases hout
  | deadMutBorrow hv hP hout hinner => cases hout
  | deadShrBorrow hv hP hout hinner => cases hout
  | fieldTuple hv hg hP hout hinner | fieldAdt hv hg hP hout hinner
  | fieldVariants hv hg hP hout hinner => cases hout

private theorem emptySharedLoansUnclaimed_writeBot {Ω Ω' : Env} {π : Path}
    {τ : BC.Ty}
    (hno : ∀ {π_l vis ℓ v}, EnvRead Ω π_l (.shrLoan vis ℓ none v) →
      Ω.NoSharedBorrowFor ℓ)
    (hw : EnvWrite Ω π (.bot none τ) Ω') :
    ∀ {π_l vis ℓ v}, EnvRead Ω' π_l (.shrLoan vis ℓ none v) →
      Ω'.NoSharedBorrowFor ℓ := by
  intro π_l vis ℓ v hl π_b α₀ τ₀ α τ_b hb
  have hb₀ := envRead_before_write_leaf Read.nil_of_botNone Read.nil_of_shrBorrow
    (by intro he; cases he) hw hb
  obtain ⟨v₀, hl₀, he | ⟨Q, hwrite⟩⟩ :=
    envRead_before_write_bot hw hl (by intro he; cases he)
  · subst v₀
    exact hno hl₀ π_b α₀ τ₀ α τ_b hb₀
  · obtain ⟨w, he⟩ := hwrite.shrLoan_origin_bot
    subst v₀
    exact hno hl₀ π_b α₀ τ₀ α τ_b hb₀

/-- Structural moveability survives writing a structurally moveable value. -/
private theorem Write.structMoveable {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ {w w' nv : Value} {Q : PathElems}, Write w Q nv w' →
      nv.StructMoveable D Δ Γ → w.StructMoveable D Δ Γ → w'.StructMoveable D Δ Γ := by
  intro w w' nv Q h
  induction h with
  | resLoan hv hp ho hi ih | cyclicResLoan hv hp ho hi ih =>
      intro hn hs
      subst hv
      simp only [Value.StructMoveable] at hs
  | activatedResLoan hv hp ho hi ih | activatedResBorrow hv hp ho hi ih
  | ifThenElse hv hp ho hi ih =>
      intro hn hs
      subst hv; subst ho
      simp only [Value.StructMoveable] at hs ⊢
      exact ih hn hs
  | base _ hout => intro hnv _; subst hout; exact hnv
  | var hv _ hout _ ih =>
      intro hnv hsm; subst hv; subst hout
      simp only [Value.StructMoveable] at hsm ⊢
      exact ih hnv hsm
  | derefBox _ _ hout _ _ =>
      intro _ _; subst hout; simp only [Value.StructMoveable]
  | derefMutBorrow _ _ hout _ _ =>
      intro _ _; subst hout; simp only [Value.StructMoveable]
  | pinnedMutBorrow _ _ hout _ _ =>
      intro _ _; subst hout; simp only [Value.StructMoveable]
  | cyclicMutBorrow _ _ hout _ _ =>
      intro _ _; subst hout; simp only [Value.StructMoveable]
  | virtualMutLoan hv _ _ _ _ =>
      intro _ hsm; subst hv
      simp only [Value.StructMoveable] at hsm
  | fakeMutLoan hv _ hout _ ih =>
      intro hnv hsm; subst hv; subst hout
      simp only [Value.StructMoveable] at hsm ⊢
      exact ⟨hsm.1, ih hnv hsm.2⟩
  | bot hv _ hout _ ih =>
      intro hnv hsm
      subst hv; subst hout
      simp only [Value.StructMoveable] at hsm ⊢
      exact ih hnv hsm
  | deadMutBorrow hv _ hout _ ih =>
      intro hnv hsm
      subst hv; subst hout
      simp only [Value.StructMoveable] at hsm ⊢
      exact ih hnv hsm
  | deadShrBorrow hv _ hout _ ih =>
      intro hnv hsm
      subst hv; subst hout
      simp only [Value.StructMoveable] at hsm ⊢
      exact ih hnv hsm
  | shrLoan hv _ hout _ ih =>
      intro hnv hsm; subst hv; subst hout
      simp only [Value.StructMoveable] at hsm ⊢
      exact ⟨hsm.1, ih hnv hsm.2⟩
  | fieldTuple hv hlookup _ hout _ ih =>
      intro hnv hsm; subst hv; subst hout
      simp only [Value.StructMoveable] at hsm ⊢
      intro x hx
      rcases List.mem_or_eq_of_mem_set hx with hmem | rfl
      · exact hsm x hmem
      · exact ih hnv (hsm _ (List.mem_of_getElem? hlookup))
  | fieldAdt hv hlookup _ hout _ ih =>
      intro hnv hsm; subst hv; subst hout
      simp only [Value.StructMoveable] at hsm ⊢
      intro x hx
      rcases List.mem_or_eq_of_mem_set hx with hmem | rfl
      · exact hsm x hmem
      · exact ih hnv (hsm _ (List.mem_of_getElem? hlookup))
  | fieldVariants hv hlookup _ hout _ ih =>
      intro hnv hsm; subst hv; subst hout
      simp only [Value.StructMoveable] at hsm ⊢
      intro x hx
      rcases List.mem_or_eq_of_mem_set hx with hmem | rfl
      · exact hsm x hmem
      · exact ih hnv (hsm _ (List.mem_of_getElem? hlookup))

/-! ### The environment certificate -/

/-- A path lies outside the retained content of every cyclic mutable borrow and
    of every cyclic reserved loan of the environment. Under `Env.ClosedCycles`,
    no cyclic mutable loan and no cyclic reserved borrow sits at such a path. -/
def Env.OutsideCycleContent (Ω : Env) (π : Path) : Prop :=
  (∀ {π_b : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v_c : Value},
      EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) →
      ¬ Path.IsPrefix (π_b ++ [PathElem.cycle]) π) ∧
  (∀ {π_l : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime}
      {τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value},
      EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c) →
      ¬ Path.IsPrefix (π_l ++ [PathElem.loan]) π)

theorem Env.OutsideCycleContent.root (Ω : Env) (i : Nat) :
    Env.OutsideCycleContent Ω ⟨i, []⟩ := by
  constructor
  · intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c _ hpre
    have hlen := hpre.2.length_le
    change (π_b.projs ++ [PathElem.cycle]).length ≤ ([] : PathElems).length at hlen
    simp at hlen
  · intro π_l vis ℓ Α_c β₀ β τ_f τs v_c _ hpre
    have hlen := hpre.2.length_le
    change (π_l.projs ++ [PathElem.loan]).length ≤ ([] : PathElems).length at hlen
    simp at hlen

/-- Stepping below a value along a projection other than `cycle`, and other than
    `loan` below a cyclic reserved loan, stays outside the cycle contents. -/
theorem Env.OutsideCycleContent.append {Ω : Env} {π : Path} {v : Value} {e : PathElem}
    (h : Env.OutsideCycleContent Ω π) (hv : EnvRead Ω π v) (hc : e ≠ .cycle)
    (hl : e = .loan → ∀ {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime}
      {τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value},
      v ≠ .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c) :
    Env.OutsideCycleContent Ω (π ++ [e]) := by
  obtain ⟨pos, projs⟩ := π
  constructor
  · intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c hb hpre
    obtain ⟨posb, projsb⟩ := π_b
    obtain ⟨hpos, hpre⟩ := hpre
    change projsb ++ [PathElem.cycle] <+: projs ++ [e] at hpre
    change posb = pos at hpos
    rcases List.prefix_concat_iff.mp hpre with heq | hpre'
    · have he := (List.append_inj' heq rfl).2
      simp only [List.cons.injEq, and_true] at he
      exact hc he.symm
    · exact h.1 hb ⟨hpos, hpre'⟩
  · intro π_l vis ℓ Α_c β₀ β τ_f τs v_c hb hpre
    obtain ⟨posl, projsl⟩ := π_l
    obtain ⟨hpos, hpre⟩ := hpre
    change projsl ++ [PathElem.loan] <+: projs ++ [e] at hpre
    change posl = pos at hpos
    rcases List.prefix_concat_iff.mp hpre with heq | hpre'
    · obtain ⟨hp, he⟩ := List.append_inj' heq rfl
      simp only [List.cons.injEq, and_true] at he
      subst hp
      subst hpos
      exact hl he.symm (hv.det hb)
    · exact h.2 hb ⟨hpos, hpre'⟩

/-- Under `Env.ClosedCycles`, a mutable place evaluation started outside the
    cycle contents never takes a cyclic jump (the cyclic mutable loan or cyclic
    reserved borrow it would jump from lies inside a cycle content), so it ends
    outside the cycle contents too. -/
theorem placeEval_mut_outside {Γ : LftCtx} {Ω : Env}
    {π π' : Path} {v v' : Value} {P : BC.Projs} {k : Capa}
    (hclosed : Env.ClosedCycles Ω)
    (h : PlaceEval Γ Ω π v P k v' π') :
    k = .mut → EnvRead Ω π v → Env.OutsideCycleContent Ω π →
      Env.OutsideCycleContent Ω π' := by
  induction h with
  | base _ hv =>
      intro _ _ hout
      exact hout
  | ifThenElse hv _ ih =>
      intro hk hr hout
      subst hv
      exact ih hk (hr.append (.ifThenElse rfl rfl (.base rfl rfl)))
        (hout.append hr (by simp) (by intros; simp))
  | derefBox hv hP _ ih =>
      intro hk hr hout
      subst hv
      exact ih hk (hr.append (.derefBox rfl rfl (.base rfl rfl)))
        (hout.append hr (by simp) (by intros; simp))
  | derefMutBorrow hv _ _ _ ih =>
      intro hk hr hout
      subst hv
      exact ih hk (hr.append (.derefMutBorrow rfl rfl (.base rfl rfl)))
        (hout.append hr (by simp) (by intros; simp))
  | derefPinnedMutBorrow hv _ _ _ ih =>
      intro hk hr hout
      subst hv
      exact ih hk (hr.append (.pinnedMutBorrow rfl rfl (.base rfl rfl)))
        (hout.append hr (by simp) (by intros; simp))
  | derefMutBorrowDerefCapa _ _ hcapa _ _ =>
      intro hk
      rw [hk] at hcapa
      cases hcapa
  | derefShrBorrow _ _ hcapa _ _ =>
      intro hk
      subst hk
      rcases hcapa with hc | ⟨γ, hc, _⟩
      · cases hc
      · cases hc
  | enterSharedLoan _ hkne _ _ =>
      intro hk
      exact absurd hk hkne
  | enterVirtualMutLoan _ hcapa _ _ =>
      intro hk
      subst hk
      rcases hcapa with hc | ⟨γ, hc⟩
      · cases hc
      · cases hc
  | enterFakeMutLoan hv _ ih =>
      intro hk hr hout
      subst hv
      exact ih hk (hr.append (.fakeMutLoan rfl rfl (.base rfl rfl)))
        (hout.append hr (by simp) (by intros; simp))
  | cyclicMutLoan hv _ _ _ =>
      intro _ hr hout
      subst hv
      obtain ⟨_, _, _, _, _, _, _, hb, hpre⟩ := hclosed.1 hr
      exact absurd hpre (hout.1 hb)
  | enterVirtualBottom hv _ ih =>
      intro hk hr hout
      subst hv
      exact ih hk (hr.append (.bot rfl rfl (.base rfl rfl)))
        (hout.append hr (by simp) (by intros; simp))
  | enterDeadMutBorrow hv _ ih =>
      intro hk hr hout
      subst hv
      exact ih hk (hr.append (.deadMutBorrow rfl rfl (.base rfl rfl)))
        (hout.append hr (by simp) (by intros; simp))
  | enterDeadShrBorrow hv _ ih =>
      intro hk hr hout
      subst hv
      exact ih hk (hr.append (.deadShrBorrow rfl rfl (.base rfl rfl)))
        (hout.append hr (by simp) (by intros; simp))
  | enterActivatedResBorrow hv _ ih =>
      intro hk hr hout
      subst hv
      exact ih hk (hr.append (.activatedResBorrow rfl rfl (.base rfl rfl)))
        (hout.append hr (by simp) (by intros; simp))
  | cyclicResBorrow hv _ _ _ _ _ =>
      intro _ hr hout
      subst hv
      obtain ⟨_, _, _, _, _, _, hl, hpre⟩ := hclosed.2 hr
      exact absurd hpre (hout.2 hl)
  | enterReservedLoan hv _ _ ih =>
      intro hk hr hout
      subst hv
      exact ih hk (hr.append (.resLoan rfl rfl (.base rfl rfl)))
        (hout.append hr (by simp) (by intros; simp))
  | enterActivatedResLoan hv _ ih =>
      intro hk hr hout
      subst hv
      exact ih hk (hr.append (.activatedResLoan rfl rfl (.base rfl rfl)))
        (hout.append hr (by simp) (by intros; simp))
  | fieldTuple hv hlookup _ _ ih =>
      intro hk hr hout
      subst hv
      exact ih hk (hr.append (.fieldTuple rfl hlookup rfl (.base rfl rfl)))
        (hout.append hr (by simp) (by intros; simp))
  | fieldAdt hv hlookup _ _ ih =>
      intro hk hr hout
      subst hv
      exact ih hk (hr.append (.fieldAdt rfl hlookup rfl (.base rfl rfl)))
        (hout.append hr (by simp) (by intros; simp))
  | fieldVariants hv hlookup _ _ ih =>
      intro hk hr hout
      subst hv
      exact ih hk (hr.append (.fieldVariants rfl hlookup rfl (.base rfl rfl)))
        (hout.append hr (by simp) (by intros; simp))

/-! ### From the structural predicate to the judgement -/

/-- **The bridge.**  A structurally moveable value that sits outside the cycle
    contents of an environment with closed cycles satisfies the `Moveable`
    judgement. The recursion is on the size of the value, which every structural
    rule decreases; the `Moveable-CyclicMutableLoan` case cannot arise, since a
    cyclic mutable loan always lies inside the content of its cyclic borrow. -/
private theorem Value.StructMoveable.moveable {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {π : Path} {v : Value}
    (hclosed : Env.ClosedCycles Ω)
    (hno : ∀ {π_l vis ℓ w}, EnvRead Ω π_l (.shrLoan vis ℓ none w) →
      Ω.NoSharedBorrowFor ℓ)
    (hout : Env.OutsideCycleContent Ω π)
    (hread : EnvRead Ω π v) (hsm : v.StructMoveable D Δ Γ) :
    Moveable D Δ Ω v := by
  have key : ∀ (m : Nat) (v : Value), sizeOf v < m → ∀ (π : Path),
      Env.OutsideCycleContent Ω π → EnvRead Ω π v →
      v.StructMoveable D Δ Γ → Moveable D Δ Ω v := by
    intro m
    induction m with
    | zero => intro v hv; omega
    | succ m ihm =>
        intro v hsz π hout hread hsm
        obtain ⟨pos, projs⟩ := π
        match v with
        | .resLoan .. | .cyclicResLoan .. =>
            simp only [Value.StructMoveable] at hsm
        | .resBorrow .. => exact .resBorrow rfl
        | .fnPtr .. => exact .fnPtr rfl
        | .cyclicResBorrow .. => exact .cyclicResBorrow rfl
        | .activatedResLoan α p c β f w =>
            simp only [Value.StructMoveable] at hsm
            exact .activatedResLoan rfl (ihm w (by simp at hsz; omega)
              ⟨pos, projs ++ [PathElem.loan]⟩
              (hout.append hread (by simp) (by intros; simp))
              (hread.append (.activatedResLoan rfl rfl (.base rfl rfl))) hsm)
        | .activatedResBorrow α p β f w =>
            simp only [Value.StructMoveable] at hsm
            exact .activatedResBorrow rfl (ihm w (by simp at hsz; omega)
              ⟨pos, projs ++ [PathElem.loan]⟩
              (hout.append hread (by simp) (by intros; simp))
              (hread.append (.activatedResBorrow rfl rfl (.base rfl rfl))) hsm)
        | .lit _ _ => exact .lit rfl
        | .ifThenElse s b w τ_i_0 τ =>
            simp only [Value.StructMoveable] at hsm
            exact .ifThenElse rfl (ihm w (by simp at hsz; omega)
              ⟨pos, projs ++ [PathElem.ifThenElse]⟩
              (hout.append hread (by simp) (by intros; simp))
              (hread.append (.ifThenElse rfl rfl (.base rfl rfl))) hsm)
        | .var name w =>
            simp only [Value.StructMoveable] at hsm
            simp only [Value.var.sizeOf_spec] at hsz
            exact .var rfl (ihm w (by omega) ⟨pos, projs ++ [PathElem.var]⟩
              (hout.append hread (by simp) (by intros; simp))
              (hread.append (Read.var rfl rfl (.base rfl rfl))) hsm)
        | .tuple vs =>
            simp only [Value.StructMoveable] at hsm
            simp only [Value.tuple.sizeOf_spec] at hsz
            refine .tuple rfl (fun w hw => ?_)
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
            have hmem := List.sizeOf_lt_of_mem hw
            exact ihm _ (by omega) ⟨pos, projs ++ [PathElem.field i]⟩
              (hout.append hread (by simp) (by intros; simp))
              (hread.append (Read.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl
                (.base rfl rfl))) (hsm _ hw)
        | .adt T n? cns αs τs vs _ _ _ =>
            simp only [Value.StructMoveable] at hsm
            simp only [Value.adt.sizeOf_spec] at hsz
            refine .adt rfl (fun w hw => ?_)
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
            have hmem := List.sizeOf_lt_of_mem hw
            exact ihm _ (by omega) ⟨pos, projs ++ [PathElem.field i]⟩
              (hout.append hread (by simp) (by intros; simp))
              (hread.append (Read.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl
                (.base rfl rfl))) (hsm _ hw)
        | .variants T n? τs vs V =>
            simp only [Value.StructMoveable] at hsm
            simp only [Value.variants.sizeOf_spec] at hsz
            refine .variants rfl (fun w hw => ?_)
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
            have hmem := List.sizeOf_lt_of_mem hw
            exact ihm _ (by omega) ⟨pos, projs ++ [PathElem.field i]⟩
              (hout.append hread (by simp) (by intros; simp))
              (hread.append (Read.fieldVariants rfl (List.getElem?_eq_getElem hi) rfl
                (.base rfl rfl))) (hsm _ hw)
        | .mutLoan _ _ _ _ _ _ =>
            simp only [Value.StructMoveable] at hsm
        | .virtualMutLoan _ _ _ _ _ =>
            simp only [Value.StructMoveable] at hsm
        | .mutBorrow _ _ _ _ _ _ => exact .mutBorrow rfl
        | .deadMutBorrow _ _ _ _ _ none => exact .deadMutBorrow rfl (by intro w hw; cases hw)
        | .deadMutBorrow _ _ _ _ _ (some w) =>
            refine .deadMutBorrow rfl ?_
            intro w' he
            cases he
            simp only [Value.StructMoveable] at hsm
            simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec] at hsz
            exact ihm w (by omega) ⟨pos, projs ++ [PathElem.bot]⟩
              (hout.append hread (by simp) (by intros; simp))
              (hread.append (.deadMutBorrow rfl rfl (.base rfl rfl))) hsm
        | .cyclicMutBorrow _ _ _ _ _ _ _ _ => exact .cyclicMutBorrow rfl
        | .pinnedMutBorrow _ _ _ _ _ _ _ => exact .pinnedMutBorrow rfl
        | .shrBorrow _ _ _ _ _ => exact .shrBorrow rfl
        | .deadShrBorrow _ _ _ none => exact .deadShrBorrow rfl (by intro w hw; cases hw)
        | .deadShrBorrow _ _ _ (some w) =>
            refine .deadShrBorrow rfl ?_
            intro w' he
            cases he
            simp only [Value.StructMoveable] at hsm
            simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec] at hsz
            exact ihm w (by omega) ⟨pos, projs ++ [PathElem.bot]⟩
              (hout.append hread (by simp) (by intros; simp))
              (hread.append (.deadShrBorrow rfl rfl (.base rfl rfl))) hsm
        | .box _ => exact .box rfl
        | .bot none _ => exact .bot rfl (by intro w hw; cases hw)
        | .bot (some w) τ =>
            refine .bot rfl ?_
            intro w' he
            cases he
            simp only [Value.StructMoveable] at hsm
            simp only [Value.bot.sizeOf_spec, Option.some.sizeOf_spec] at hsz
            exact ihm w (by omega) ⟨pos, projs ++ [PathElem.bot]⟩
              (hout.append hread (by simp) (by intros; simp))
              (hread.append (.bot rfl rfl (.base rfl rfl))) hsm
        | .fakeMutLoan α w =>
            simp only [Value.StructMoveable] at hsm
            simp only [Value.fakeMutLoan.sizeOf_spec] at hsz
            exact .fakeMutLoan rfl hsm.1
              (ihm w (by omega) ⟨pos, projs ++ [PathElem.loan]⟩
                (hout.append hread (by simp) (by intros; simp))
                (hread.append (Read.fakeMutLoan rfl rfl (.base rfl rfl))) hsm.2)
        | .shrLoan vis ℓ α w =>
            simp only [Value.StructMoveable] at hsm
            simp only [Value.shrLoan.sizeOf_spec] at hsz
            have hreadEmpty : EnvRead Ω ⟨pos, projs⟩ (.shrLoan vis ℓ none w) := by
              simpa only [hsm.1] using hread
            exact .shrLoan rfl hsm.1 (hno hreadEmpty)
              (ihm w (by omega) ⟨pos, projs ++ [PathElem.loan]⟩
                (hout.append hread (by simp) (by intros; simp))
                (hread.append (Read.shrLoan rfl rfl (.base rfl rfl))) hsm.2)
        | .cyclicMutLoan .. =>
            obtain ⟨_, _, _, _, _, _, _, hb, hpre⟩ := hclosed.1 hread
            exact absurd hpre (hout.1 hb)
  exact key (sizeOf v + 1) v (Nat.lt_succ_self _) π hout hread hsm

theorem place_envRead {Γ : LftCtx} {Ω : Env} {p : BC.Place} {v : Value} {π : Path}
    (h : Place Γ Ω p .mut v π) : EnvRead Ω π v := by
  cases h with
  | @base i₀ v₀ _ hlook hpe =>
      exact placeEval_mut_envRead (EnvRead.base hlook (.base rfl rfl)) hpe rfl

/-- **A mutable place evaluation never enters a shared loan**, so — unlike the
    general `Value.WellFormed.read`, which can only claim that *some* enclosing
    shared-loan set works — it preserves the empty one. Every rule available at
    `k = .mut` either keeps the index (`.box`, `.fakeMutLoan`, `.bot (some _)`,
    a field) or resets it to `∅` (`.mutBorrow`); the rules that would grow it are
    exactly the ones whose capability side condition excludes `.mut`, and the
    cyclic jumps (into a content well formed at its stored set) cannot fire from
    outside the cycle contents of an environment with closed cycles. -/
private theorem placeEval_mut_wellFormed {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {π π' : Path} {v v' : Value} {P : BC.Projs} {k : Capa}
    (hclosed : Env.ClosedCycles Ω)
    (h : PlaceEval Γ Ω π v P k v' π') :
    k = .mut → EnvRead Ω π v → Env.OutsideCycleContent Ω π →
      v.WellFormed D Δ Γ ∅ true → v'.WellFormed D Δ Γ ∅ true := by
  induction h with
  | enterReservedLoan hv _ _ ih =>
      intro hk hr hout hw
      subst hv
      exact ih hk (hr.append (.resLoan rfl rfl (.base rfl rfl)))
        (hout.append hr (by simp) (by intros; simp)) (by simpa using hw.2.2.2.1)
  | enterActivatedResLoan hv _ ih =>
      intro hk hr hout hw
      subst hv
      exact ih hk (hr.append (.activatedResLoan rfl rfl (.base rfl rfl)))
        (hout.append hr (by simp) (by intros; simp)) hw.2.2.1
  | enterActivatedResBorrow hv _ ih =>
      intro hk hr hout hw
      subst hv
      exact ih hk (hr.append (.activatedResBorrow rfl rfl (.base rfl rfl)))
        (hout.append hr (by simp) (by intros; simp)) hw.2.1
  | cyclicResBorrow hv _ _ _ _ _ =>
      intro _ hr hout
      subst hv
      obtain ⟨_, _, _, _, _, _, hl, hpre⟩ := hclosed.2 hr
      exact absurd hpre (hout.2 hl)
  | base _ hv =>
      intro _ _ _ hwf
      subst hv
      exact hwf
  | ifThenElse hv _ ih =>
      intro hk hr hout hwf
      subst hv
      exact ih hk (hr.append (.ifThenElse rfl rfl (.base rfl rfl)))
        (hout.append hr (by simp) (by intros; simp)) hwf.1
  | derefBox hv _ _ ih =>
      intro hk hr hout hwf
      subst hv
      exact ih hk (hr.append (.derefBox rfl rfl (.base rfl rfl)))
        (hout.append hr (by simp) (by intros; simp)) hwf
  | derefMutBorrow hv _ _ _ ih =>
      intro hk hr hout hwf
      subst hv
      simp only [Value.WellFormed] at hwf
      exact ih hk (hr.append (.derefMutBorrow rfl rfl (.base rfl rfl)))
        (hout.append hr (by simp) (by intros; simp)) (by simpa using hwf.2.2.2.1)
  | derefPinnedMutBorrow hv _ _ _ ih =>
      intro hk hr hout hwf
      subst hv
      simp only [Value.WellFormed] at hwf
      exact ih hk (hr.append (.pinnedMutBorrow rfl rfl (.base rfl rfl)))
        (hout.append hr (by simp) (by intros; simp)) (by simpa using hwf.2.2.2.1)
  | derefMutBorrowDerefCapa _ _ hcapa _ _ =>
      intro hk
      rw [hk] at hcapa
      simp at hcapa
  | derefShrBorrow _ _ hcapa _ _ =>
      intro hk
      subst hk
      rcases hcapa with hc | ⟨γ, hc, _⟩
      · cases hc
      · cases hc
  | enterSharedLoan _ hkne _ _ =>
      intro hk
      exact absurd hk hkne
  | enterVirtualMutLoan _ hcapa _ _ =>
      intro hk
      subst hk
      rcases hcapa with hc | ⟨γ, hc⟩
      · cases hc
      · cases hc
  | enterFakeMutLoan hv _ ih =>
      intro hk hr hout hwf
      subst hv
      exact ih hk (hr.append (.fakeMutLoan rfl rfl (.base rfl rfl)))
        (hout.append hr (by simp) (by intros; simp)) hwf
  | cyclicMutLoan hv _ _ _ =>
      intro _ hr hout
      subst hv
      obtain ⟨_, _, _, _, _, _, _, hb, hpre⟩ := hclosed.1 hr
      exact absurd hpre (hout.1 hb)
  | enterVirtualBottom hv _ ih =>
      intro hk hr hout hwf
      subst hv
      simp only [Value.WellFormed] at hwf
      exact ih hk (hr.append (.bot rfl rfl (.base rfl rfl)))
        (hout.append hr (by simp) (by intros; simp)) hwf.2.2.1
  | enterDeadMutBorrow hv _ ih =>
      intro hk hr hout hwf
      subst hv
      exact ih hk (hr.append (.deadMutBorrow rfl rfl (.base rfl rfl)))
        (hout.append hr (by simp) (by intros; simp)) hwf.2.2.2.2.2.2.2.2.2
  | enterDeadShrBorrow hv _ ih =>
      intro hk hr hout hwf
      subst hv
      exact ih hk (hr.append (.deadShrBorrow rfl rfl (.base rfl rfl)))
        (hout.append hr (by simp) (by intros; simp)) hwf.2.2.2.2.2.2
  | fieldTuple hv hlookup _ _ ih =>
      intro hk hr hout hwf
      subst hv
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      exact ih hk (hr.append (.fieldTuple rfl hlookup rfl (.base rfl rfl)))
        (hout.append hr (by simp) (by intros; simp))
        (hget ▸ Values.WellFormed.get hwf _ hi)
  | fieldAdt hv hlookup _ _ ih =>
      intro hk hr hout hwf
      subst hv
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      exact ih hk (hr.append (.fieldAdt rfl hlookup rfl (.base rfl rfl)))
        (hout.append hr (by simp) (by intros; simp))
        (hget ▸ Values.WellFormed.get hwf.adt_values _ hi)
  | fieldVariants hv hlookup _ _ ih =>
      intro hk hr hout hwf
      subst hv
      simp only [Value.WellFormed] at hwf
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      exact ih hk (hr.append (.fieldVariants rfl hlookup rfl (.base rfl rfl)))
        (hout.append hr (by simp) (by intros; simp))
        (hget ▸ Values.WellFormed.get hwf.2.2 _ hi)

/-- The path reached by a mutable place lies outside the cycle contents. -/
theorem place_outsideCycleContent {Γ : LftCtx} {Ω : Env} {p : BC.Place} {v : Value}
    {π : Path} (hclosed : Env.ClosedCycles Ω) (h : Place Γ Ω p .mut v π) :
    Env.OutsideCycleContent Ω π := by
  cases h with
  | @base i₀ v₀ _ hlook hpe =>
      exact placeEval_mut_outside hclosed hpe rfl (EnvRead.base hlook (.base rfl rfl))
        (Env.OutsideCycleContent.root Ω i₀)

/-- Every value reached by a mutable place evaluation in a well-formed environment is
    itself well formed. -/
theorem place_wellFormed_hctx {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {v : Value} {π : Path}
    (hwf : ∀ q ∈ Ω.bindings, q.2.WellFormed D Δ (Env.hctx Γ Ω) ∅)
    (hclosed : Env.ClosedCycles Ω)
    (h : Place Γ Ω p .mut v π) (hD : D.WellFormed := by assumption) :
    v.WellFormed D Δ (Env.hctx Γ Ω) ∅ true := by
  cases h with
  | @base i₀ v₀ hfind hlook hpe =>
      obtain ⟨b_mem, h_mem⟩ := Env.mem_bindings_of_lookup hlook
      have hroot := hwf (b_mem, _) h_mem
      exact placeEval_mut_wellFormed hclosed
        (hpe.changeCtx_of_ne_deref (Γ' := Env.hctx Γ Ω) (fun _ h => by cases h))
        rfl (EnvRead.base hlook (.base rfl rfl)) (Env.OutsideCycleContent.root Ω i₀)
        hroot.to_allowDead

/-- Mutable operational provenance supplies the empty local index, including
    cyclic redirection through a well-formed retained current value. -/
theorem Env.WellFormedAndLive.mutable_place_wf {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {p : BC.Place} {v : Value} {π : Path}
    (hinv : Env.WellFormedAndLive D Δ Γ Ω) (hclosed : Env.ClosedCycles Ω)
    (hp : Place Γ Ω p .mut v π) :
    v.WellFormed D Δ (Env.hctx Γ Ω) ∅ true ∧
      v.AllValidLifetimes (Γ.extend Ω.hidden []) :=
  ⟨place_wellFormed_hctx hinv.bindingsWf hclosed hp hinv.declsWf,
    hinv.allLive.read (place_envRead hp)⟩

/-- **In LLBC^α, forgettability implies moveability.** -/
private theorem Forgettable.moveable {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω : Env} {π : Path}
    {v : Value}
    (hwfΩ : Env.WellFormedAndLive D Δ Γ Ω) (_htyMove : TyVarsMoveAgree D Δ)
    (hclosed : Env.ClosedCycles Ω) (hout : Env.OutsideCycleContent Ω π)
    (hread : EnvRead Ω π v)
    (hwf : v.WellFormed D Δ Γ' ∅) (hal : Value.AllValidLifetimes Γ' v)
    (hHL : v.HiddenLive Γ')
    (h : Forgettable D Δ Γ' ∅ false v) :
    Moveable D Δ Ω v :=
  Value.StructMoveable.moveable hclosed
    (fun hl π_b α₀ τ₀ α τ hb =>
      hwfΩ.no_sharedBorrow_for_emptyLoan hl
        (π_b := π_b) (α₀ := α₀) (τ₀ := τ₀) (α := α) (τ := τ) hb) hout hread
    (Forgettable.structMoveable hwfΩ.declsWf hwf hal hHL h)

/-- **Subtyping reflects moveability in LLBC^α.** -/
private theorem hasType_moveable {Δ : TyVarCtx} {Γ Γv : LftCtx} {Ω : Env} {π : Path}
    {v : Value} {μ τ : BC.Ty} {allowDead : Bool}
    (hwfΩ : Env.WellFormedAndLive D Δ Γ Ω) (htyMove : TyVarsMoveAgree D Δ)
    (hclosed : Env.ClosedCycles Ω) (hout : Env.OutsideCycleContent Ω π)
    (hread : EnvRead Ω π v)
    (hwf : v.WellFormed D Δ Γv ∅ allowDead) (hal : Value.AllValidLifetimes Γv v)
    (hanc : v.AnchorsHidden) (hHL : v.HiddenLive Γv)
    (hto : (v.toBC = μ)) (hsub : BC.Subtype D Δ.toBC Γv ∅ μ τ)
    (hmv : τ.Moveable D Δ.toBC) :
    Moveable D Δ Ω v :=
  Value.StructMoveable.moveable hclosed
    (fun hl π_b α₀ τ₀ α τ hb =>
      hwfΩ.no_sharedBorrow_for_emptyLoan hl
        (π_b := π_b) (α₀ := α₀) (τ₀ := τ₀) (α := α) (τ := τ) hb) hout hread
    (hasType_structMoveable hwfΩ.declsWf htyMove hwf hal hanc hHL hto hsub hmv)

/-- A BC-moveable type has an LLBC^α-moveable value behind it. -/
theorem toBC_moveable {Δ : TyVarCtx} {Γ Γv : LftCtx} {Ω : Env} {π : Path}
    {v : Value} {τ_v : BC.Ty} {allowDead : Bool}
    (hwfΩ : Env.WellFormedAndLive D Δ Γ Ω) (htyMove : TyVarsMoveAgree D Δ)
    (hclosed : Env.ClosedCycles Ω) (hout : Env.OutsideCycleContent Ω π)
    (hread : EnvRead Ω π v)
    (hwf : v.WellFormed D Δ Γv ∅ allowDead) (hal : Value.AllValidLifetimes Γv v)
    (hanc : v.AnchorsHidden)
    (h : (v.toBC = τ_v)) (hmv : τ_v.Moveable D Δ.toBC)
    (hHL : v.HiddenLive Γv) :
    Moveable D Δ Ω v :=
  hasType_moveable hwfΩ htyMove hclosed hout hread hwf hal hanc hHL h (.refl) hmv

end BorrowCheck.LLBCA

end
