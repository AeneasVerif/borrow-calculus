module

public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Place
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC
public import BorrowCheck.BC.Proofs.MoveTransport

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

open BorrowCheck.BC (LftCtx LftLive LftLiveOpt LftDead)

/-- A BC mutable loan that is forgettable outside a mutable borrow or box has a dead
    lifetime, and its inner type is itself forgettable. -/
private theorem bcForgettable_mutLoan_inv {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {α : Option Lifetime} {τ : BC.Value}
    (h : BC.Forgettable D Δ.toBC Γ Α false (.mutLoan α τ)) :
    LftDead Γ α ∧ BC.Forgettable D Δ.toBC Γ Α false τ := by
  cases h with
  | symbolic hv | ifThenElse hv => cases hv
  | resLoan hv | resBorrow hv => cases hv
  | mutLoan hv hinner hd =>
      injection hv with hα hτ
      subst hα
      subst hτ
      rcases hd with hin | hdead
      · simp at hin
      · exact ⟨hdead, hinner⟩
  | var hv _ => simp at hv
  | box hv _ => simp at hv
  | tuple hv _ => simp at hv
  | lit hv => simp at hv
  | mutBorrow hv _ _ => simp at hv
  | shrBorrow hv => simp at hv
  | shrLoan hv _ _ => simp at hv
  | adt hv _ _ _ _ _ => simp at hv
  | cons hv _ _ _ _ _ => simp at hv
  | struct hv _ _ _ _ _ => simp at hv
  | bot hv => simp at hv

/-- A BC shared loan forgettable outside a mutable borrow or box has a dead lifetime. -/
private theorem bcForgettable_shrLoan_dead {Δ : TyVarCtx} {Γ : LftCtx}
    {α : Option Lifetime} {τ : BC.Value}
    (h : BC.Forgettable D Δ.toBC Γ ∅ false (.shrLoan α τ)) :
    LftDead Γ α := by
  cases h with
  | symbolic hv | ifThenElse hv => cases hv
  | resLoan hv | resBorrow hv => cases hv
  | shrLoan hv _ hd =>
      injection hv with hα _
      subst hα
      rcases hd with hin | hdead | ⟨γ, hγ, -⟩
      · simp at hin
      · exact hdead
      · simp at hγ
  | var hv _ => simp at hv
  | box hv _ => simp at hv
  | tuple hv _ => simp at hv
  | lit hv => simp at hv
  | mutBorrow hv _ _ => simp at hv
  | shrBorrow hv => simp at hv
  | mutLoan hv _ _ => simp at hv
  | adt hv _ _ _ _ _ => simp at hv
  | cons hv _ _ _ _ _ => simp at hv
  | struct hv _ _ _ _ _ => simp at hv
  | bot hv => simp at hv

/-- The two ways `BC.Subtype.isMoveable_inv_*` certifies a loan's lifetime — it
    is empty, or it is dead — are both deadness, `∅` being dead. -/
private theorem lftDead_of_none_or_dead {Γ : LftCtx} {α : Option Lifetime}
    (h : α = none ∨ LftDead Γ α) : LftDead Γ α := by
  rcases h with rfl | hdead
  · exact .empty
  · exact hdead

/-- An optional lifetime that is both dead and valid is the empty lifetime. -/
private theorem lft_eq_none_of_dead {Γ : LftCtx}
    {α : Option Lifetime} (hdead : LftDead Γ α) (hlive : LftLiveOpt Γ α) :
    α = none := by
  cases α with
  | none => rfl
  | some a => exact absurd hlive hdead.not_live

/-- Killing a lifetime that is already dead is a no-op: it is not live, and by
    intrinsic validity not frozen either. -/
theorem LftCtxWellFormed.kill_eq_self {Γ : LftCtx}
    {α : Option Lifetime}
    (hdead : LftDead Γ α) : Γ.kill α = Γ :=
  BC.LftCtx.kill_eq_of_dead hdead

/-! ### The structural core of moveability

`Value.StructMoveable` is the structural reading of `Moveable`: it holds exactly
when every loan reachable *inside the value* sits behind a borrow or a box, or
carries the empty lifetime. It is the structural analogue of BC's
`Value.isMoveable`, plus the
certificate a cyclic mutable loan needs to justify the environment jump of
`Moveable-CyclicMutableLoan`: its lifetime is empty, and its base future type —
the type at which `Env.WellFormed.cmlToCmb` types the value parked in the
matching cyclic mutable borrow — sits below a moveable BC type. -/

/-- The certificate a cyclic mutable loan's base future type must carry: it is
    below some moveable BC type. `BC.Forgettable D Δ.toBC Γ false τ` implies it,
    at `ρ = ⊥⟨τ⟩`. -/
def BC.Value.SubMoveable (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : LftCtx)
    (τ : BC.Value) : Prop :=
  ∃ ρ, BC.Subtype D Δ Γ ∅ τ ρ ∧ ρ.isMoveable D Δ

private theorem BC.Value.SubMoveable.of_forgettable {Δ : BC.TyVarCtx} {Γ : LftCtx}
    {τ : BC.Value} (h : BC.Forgettable D Δ Γ ∅ false τ) :
    BC.Value.SubMoveable D Δ Γ τ :=
  ⟨.bot τ, .bot rfl rfl h (BC.Compat.refl rfl), by simp only [BC.Value.isMoveable]⟩

def Value.StructMoveable (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) : Value → Prop
  | .lit _ _ => True
  | .ifThenElse _ _ v _ => v.StructMoveable D Δ Γ
  | .resLoan .. | .cyclicResLoan .. => False
  | .resBorrow .. | .cyclicResBorrow .. => True
  | .activatedResLoan _ _ _ _ _ v | .activatedResBorrow _ _ _ _ v =>
      v.StructMoveable D Δ Γ
  -- An LLBCα type variable value carries the concrete value it stands for, so
  -- moveability looks at that value rather than at the `Move` constraint.
  | .var _ v => v.StructMoveable D Δ Γ
  | .tuple vs => ∀ v ∈ vs, v.StructMoveable D Δ Γ
  | .mutBorrow .. => True
  | .deadMutBorrow _ _ _ none => True
  | .deadMutBorrow _ _ _ (some v) => v.StructMoveable D Δ Γ
  -- A cyclic mutable borrow remains an opaque borrow boundary.
  | .cyclicMutBorrow .. => True
  | .shrBorrow .. => True
  | .deadShrBorrow _ _ none => True
  | .deadShrBorrow _ _ (some v) => v.StructMoveable D Δ Γ
  | .box _ => True
  -- The shape certificate tracks empty loan lifetimes. Runtime shared-loan
  -- moveability additionally checks borrower absence in the environment.
  | .mutLoan .. => False
  | .virtualMutLoan .. => False
  -- A cyclic mutable loan stores no value, so beyond its lifetime being empty the
  -- structural predicate can only record what the *type* of the value parked in
  -- the matching borrow has to satisfy; `Env.CmlCertified` turns that into a
  -- structurally moveable value.
  | .cyclicMutLoan _ _ _ α τ_f _ =>
      α = none ∧ BC.Value.SubMoveable D Δ.toBC Γ τ_f
  | .fakeMutLoan α v => α = none ∧ v.StructMoveable D Δ Γ
  | .shrLoan _ _ α v => α = none ∧ v.StructMoveable D Δ Γ
  -- An LLBCα ADT is moveable when all its field values are.
  | .adt _ _ _ _ _ vs => ∀ v ∈ vs, v.StructMoveable D Δ Γ
  | .bot none _ => True
  | .bot (some v) _ => v.StructMoveable D Δ Γ

private theorem adt_fieldsLive {Γ : LftCtx} {T : String} {n : Nat} {cons : Bool}
    {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    (h : (Value.adt T n cons αs? τs vs).AllValidLifetimes Γ) :
    Values.AllValidLifetimes Γ vs := by
  cases αs? with
  | none => exact h
  | some αs => exact h.2.2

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
    (hal : Value.AllValidLifetimes Γ v)
    (h : Forgettable D Δ Γ ∅ false v) :
    v.StructMoveable D Δ Γ := by
  /- The recursion runs in the permissive mode: a *visible* shared loan of a
     dead lifetime has to give its payload's index back to `∅`, and
     `Value.WellFormed.to_empty_alpha` only holds there. The mode of the
     hypothesis is irrelevant, since the permissive one is implied by both. -/
  have hwf : v.WellFormed D Δ Γ ∅ true := hwf.to_allowDead
  have key : ∀ n, ∀ {v : Value}, sizeOf v < n →
      v.WellFormed D Δ Γ ∅ true → Value.AllValidLifetimes Γ v →
      Forgettable D Δ Γ ∅ false v → v.StructMoveable D Δ Γ := by
    intro n
    induction n with
    | zero => intro v hsize; omega
    | succ n ih =>
        intro v hsize hwf hal h
        cases h with
        | ifThenElse hv hi ht =>
            subst hv
            simp only [Value.StructMoveable]
            exact ih (by simp at hsize ⊢; omega) hwf.1 hal.1 hi
        | resLoan hv hf ht hc =>
            subst hv
            exact absurd hal.2.2.1 ((bcForgettable_mutLoan_inv hc).1.leDead hwf.2.1).not_live
        | resBorrow hv hf | cyclicResBorrow hv hf =>
            subst hv
            simp only [Value.StructMoveable]
        | cyclicResLoan hv hf =>
            subst hv
            exact absurd hal.2.1 (bcForgettable_mutLoan_inv hf).1.not_live
        | activatedResLoan hv hf hi =>
            subst hv
            simp only [Value.StructMoveable]
            exact ih (by simp at hsize ⊢; omega) hwf.2.2.1 hal.2.2.1 hi
        | activatedResBorrow hv hf hi =>
            subst hv
            simp only [Value.StructMoveable]
            exact ih (by simp at hsize ⊢; omega) hwf.2.1 hal.2.2.1 hi
        | var hv htyvar =>
            rename_i v_inner name
            subst hv
            obtain ⟨_, _, hwfInner, _, _, _, hforget⟩ := hwf
            simp only [Value.StructMoveable]
            simp only [Value.var.sizeOf_spec] at hsize
            exact ih (by omega) hwfInner hal (hforget htyvar)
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
            exact ih (by omega) (Values.WellFormed.get hwf i hi)
              (Values.AllValidLifetimes.get hal i hi) (hfields i hi)
        | mutBorrow hv _ _ =>
            subst hv
            simp only [Value.StructMoveable]
        | deadMutBorrow hv hbc =>
            rename_i α τ_p τ_c ov
            subst hv
            cases ov with
            | none => simp only [Value.StructMoveable]
            | some w =>
                simp only [Value.StructMoveable]
                exact ih (v := w) (by
                    simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec] at hsize
                    omega)
                  hwf.2.2.2.2.1 hal.2.2.2 hwf.2.2.2.1
        | shrBorrow hv =>
            subst hv
            simp only [Value.StructMoveable]
        | deadShrBorrow hv =>
            rename_i α τ ov
            subst hv
            cases ov with
            | none => simp only [Value.StructMoveable]
            | some w =>
                simp only [Value.StructMoveable]
                exact ih (v := w) (by
                    simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec] at hsize
                    omega)
                  hwf.2.2.2.1 hal.2.2 hwf.2.2.1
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
                  hwf.2.2.1 hal hwf.1
        | mutLoan hv hbc =>
            subst hv
            exact absurd hal.2.1
              (bcForgettable_mutLoan_inv hbc).1.not_live
        | virtualMutLoan hv hbc _ =>
            subst hv
            exact absurd hal.2.1
              (bcForgettable_mutLoan_inv hbc).1.not_live
        | cyclicMutBorrow hv _ =>
            subst hv
            simp only [Value.StructMoveable]
        | cyclicMutLoan hv hbc =>
            /- `Forgettable-CyclicMutableLoan` mirrors `Forgettable-MutableLoan`,
               but a cyclic loan's lifetime is *optional*, so it cannot be
               refuted: it is dead and valid, hence empty. The certificate on
               the base future type comes from the loan's subtype sequence:
               `τ_f` is below the latest future, which the BC premise makes
               forgettable. -/
            subst hv
            obtain ⟨hdead, hforgetLatest⟩ := bcForgettable_mutLoan_inv hbc
            simp only [Value.StructMoveable]
            refine ⟨lft_eq_none_of_dead hdead hal.1,
              BC.Value.SubMoveable.of_forgettable
                (BC.Subtype.forgettable_left hD hwf.2.2.1
                  (subtypeSequence.baseToLatest hD hwf.2.2.1 hwf.2.1) hforgetLatest)⟩
        | fakeMutLoan hv hd hinner =>
            subst hv
            simp only [Value.StructMoveable]
            simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
            refine ⟨?_, ih (by omega) hwf hal.2 hinner⟩
            rcases hd with hin | hdead
            · simp at hin
            · exact lft_eq_none_of_dead hdead hal.1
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
            have hdead : LftDead Γ β := by
              cases vis with
              | true =>
                  rcases hd rfl with hin | hdead | ⟨γ, hγ, -⟩
                  · simp at hin
                  · exact hdead
                  · simp at hγ
              | false =>
                  rcases hwf.1 rfl with hdead | ⟨γ, hγ, -⟩
                  · exact hdead.2
                  · simp at hγ
            have hwfInner : v_inner.WellFormed D Δ Γ ∅ true := by
              refine hwf.2.to_empty_alpha (fun γ hγ => ?_)
              cases vis with
              | true =>
                  rcases Finset.mem_insert.mp hγ with rfl | hγ
                  · exact hdead
                  · simp at hγ
              | false => simp at hγ
            exact ⟨lft_eq_none_of_dead hdead hal.1,
              ih (by omega) hwfInner hal.2 hinner⟩
        | adt hv _ _ _ _ _ _ hfields =>
            subst hv
            simp only [Value.StructMoveable]
            intro w hw
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
            have hmem := List.sizeOf_lt_of_mem hw
            simp only [Value.adt.sizeOf_spec] at hsize
            exact ih (by omega) (Values.WellFormed.get hwf.2.1 i hi)
              (Values.AllValidLifetimes.get (adt_fieldsLive hal) i hi) (hfields i hi)
  exact key (sizeOf v + 1) (Nat.lt_succ_self _) hwf hal h

/-- The declared field types and the field typing recorded by `Value.WellFormed` for a
    folded ADT value. -/
private theorem foldedAdt_fields {Δ : TyVarCtx} {Γ : LftCtx}
    {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {τs : List BC.Value} {vs : List Value}
    {Α : BC.LftSet} {allowDead : Bool}
    (hwf : Value.WellFormed D Δ Γ Α (.adt T n false αs τs vs) allowDead) :
    ∃ T_d, D.HasTypeDecl T T_d ∧ τs.length = T_d.typeVars.length ∧
      n < T_d.constructors.length ∧
      vs.length = (T_d.fieldTypes n αs τs).length ∧
      ∀ k (hk : k < vs.length)
        (hk' : k < (T_d.fieldTypes n αs τs).length),
        HasType D Δ Γ Α vs[k] (T_d.fieldTypes n αs τs)[k] := by
  obtain ⟨⟨T_d, hd, _, _, hlenτ, hn, hfields⟩, _⟩ := hwf
  simp only [Option.getD_some] at hfields
  obtain ⟨hlen, _, hty⟩ := hfields _ rfl
  exact ⟨T_d, hd, hlenτ, hn, hlen, fun k hk hk' => hty trivial k hk hk'⟩

/-- BC moveability only ever *uses* a `Move` constraint, so it is monotone in the
    type variable context. -/
private theorem bcIsMoveable_mono {Δ Δ' : BC.TyVarCtx}
    (hsub : Δ.constraints ⊆ Δ'.constraints) :
    ∀ {τ : BC.Value}, τ.isMoveable D Δ → τ.isMoveable D Δ' := by
  have key : ∀ n, ∀ {τ : BC.Value}, sizeOf τ < n →
      τ.isMoveable D Δ → τ.isMoveable D Δ' := by
    intro n
    induction n with
    | zero => intro τ hs; omega
    | succ n ih =>
        intro τ hs h
        have listKey : ∀ (τs : List BC.Value), sizeOf τs < n →
            BC.Values.isMoveable D Δ τs → BC.Values.isMoveable D Δ' τs := by
          intro τs
          induction τs with
          | nil => intro _ _; trivial
          | cons σ σs ihTail =>
              intro hsz hσs
              exact ⟨ih (by simp at hsz; omega) hσs.1,
                ihTail (by simp at hsz; omega) hσs.2⟩
        have selKey : ∀ (τs : List BC.Value) (C : List Bool), sizeOf τs < n →
            BC.Values.isMoveableSel D Δ τs C →
            BC.Values.isMoveableSel D Δ' τs C := by
          intro τs
          induction τs with
          | nil => intro C _ _; trivial
          | cons σ σs ihTail =>
              intro C hsz hσs
              cases C with
              | nil => trivial
              | cons b bs =>
                  exact ⟨fun hb => ih (by simp at hsz; omega) (hσs.1 hb),
                    ihTail bs (by simp at hsz; omega) hσs.2⟩
        cases τ with
        | symbolic => simp only [BC.Value.isMoveable]
        | ifThenElse s τ₀ τ₁ =>
            simp only [BC.Value.isMoveable] at h ⊢
            exact ⟨ih (by simp only [BC.Value.ifThenElse.sizeOf_spec] at hs; omega) h.1,
              ih (by simp only [BC.Value.ifThenElse.sizeOf_spec] at hs; omega) h.2⟩
        | resLoan α p c β f =>
            simp only [BC.Value.isMoveable] at h ⊢
            exact ⟨h.1, h.2.1, ih (by simp only [BC.Value.resLoan.sizeOf_spec] at hs; omega) h.2.2⟩
        | resBorrow => simp only [BC.Value.isMoveable]
        | lit _ => simp only [BC.Value.isMoveable]
        | var a =>
            simp only [BC.Value.isMoveable, BC.TyVarMove] at h ⊢
            exact hsub h
        | tuple τs =>
            simp only [BC.Value.isMoveable] at h ⊢
            exact listKey τs (by simp only [BC.Value.tuple.sizeOf_spec] at hs; omega) h
        | mutBorrow _ _ _ => simp only [BC.Value.isMoveable]
        | shrBorrow _ _ => simp only [BC.Value.isMoveable]
        | box _ => simp only [BC.Value.isMoveable]
        | mutLoan α σ =>
            simp only [BC.Value.isMoveable] at h ⊢
            exact ⟨h.1, ih (by simp only [BC.Value.mutLoan.sizeOf_spec] at hs; omega) h.2⟩
        | shrLoan α σ =>
            simp only [BC.Value.isMoveable] at h ⊢
            exact ⟨h.1, ih (by simp only [BC.Value.shrLoan.sizeOf_spec] at hs; omega) h.2⟩
        | adt T αs τs =>
            simp only [BC.Value.isMoveable] at h ⊢
            obtain ⟨T_d, C, hd, hmove, hsel⟩ := h
            exact ⟨T_d, C, hd, hmove,
              selKey τs C (by simp only [BC.Value.adt.sizeOf_spec] at hs; omega) hsel⟩
        | cons T n τs υs =>
            simp only [BC.Value.isMoveable] at h ⊢
            exact listKey υs (by simp only [BC.Value.cons.sizeOf_spec] at hs; omega) h
        | bot _ => simp only [BC.Value.isMoveable]
  intro τ h
  exact key (sizeOf τ + 1) (Nat.lt_succ_self _) h

/-- The `Move` constraints of `Δ` agree with the concretizations: this is the
    `tyVarsWf.move` field of `Env.WellFormed`, which is where the moveability lemmas
    below read the concrete meaning of `Δ ⊢ a : Move`. -/
abbrev TyVarsMoveAgree (D : BC.DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {name : String}, TyVarMove Δ name →
    ∃ τ, Δ.types name = some τ ∧ τ.isMoveable D BC.TyVarCtx.empty

/-- Forgettable values have the structural moveability certificate, independently
    of where their cyclic partners are stored. -/
theorem Forgettable.structMoveable_of_wellFormed {Δ : TyVarCtx} {Γ : LftCtx}
    {allowDead : Bool} {v : Value} (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ ∅ allowDead)
    (hal : Value.AllValidLifetimes Γ v)
    (h : Forgettable D Δ Γ ∅ false v) : v.StructMoveable D Δ Γ :=
  h.structMoveable hD hwf hal

/-- Conditional source inversion retains a genuine moveable target for each
    branch unless the whole source is forgettable. -/
private theorem bcMoveable_ifThenElse_inv {Δ : BC.TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {s : SymbolId} {τ₀ τ₁ target : BC.Value}
    (h : BC.SubtypeTF D Δ Γ Α (.ifThenElse s τ₀ τ₁) target)
    (hm : target.isMoveable D Δ) :
    BC.Forgettable D Δ Γ Α false (.ifThenElse s τ₀ τ₁) ∨
      (∃ ρ, BC.Subtype D Δ Γ Α τ₀ ρ ∧ ρ.isMoveable D Δ) ∧
      (∃ ρ, BC.Subtype D Δ Γ Α τ₁ ρ ∧ ρ.isMoveable D Δ) := by
  have key : ∀ n, ∀ {target : BC.Value}, sizeOf target < n →
      BC.SubtypeTF D Δ Γ Α (.ifThenElse s τ₀ τ₁) target → target.isMoveable D Δ →
      BC.Forgettable D Δ Γ Α false (.ifThenElse s τ₀ τ₁) ∨
        (∃ ρ, BC.Subtype D Δ Γ Α τ₀ ρ ∧ ρ.isMoveable D Δ) ∧
        (∃ ρ, BC.Subtype D Δ Γ Α τ₁ ρ ∧ ρ.isMoveable D Δ) := by
    intro n
    induction n with
    | zero => intro target hs; omega
    | succ n ih =>
        intro target hs h hm
        cases h with
        | refl he =>
            cases he
            exact Or.inr ⟨⟨τ₀, .refl rfl, hm.1⟩, ⟨τ₁, .refl rfl, hm.2⟩⟩
        | ifThenElse hv ht h₀ h₁ =>
            cases hv; subst ht
            exact Or.inr ⟨⟨_, h₀.toSubtype, hm.1⟩, ⟨_, h₁.toSubtype, hm.2⟩⟩
        | bot hv ht hf hc => cases hv; exact Or.inl hf
        | mutBorrowDeadRight ht hd hf hpc hc | shrBorrowDeadRight ht hd hf hc =>
            exact Or.inl hf
        | mutLoanRight hv ht hi hf =>
            cases hv; subst ht
            simp only [BC.Value.isMoveable] at hm
            obtain ⟨rfl, hmove⟩ := hm
            simp only [BC.LftCtx.kill] at hi
            exact ih (by simp only [BC.Value.mutLoan.sizeOf_spec] at hs; omega) hi hmove
        | mutLoanSame hv ht hi =>
            cases hv; subst ht
            exact ih (by simp only [BC.Value.mutLoan.sizeOf_spec] at hs; omega) hi hm.2
        | shrLoanRight hv ht hi =>
            cases hv; subst ht
            simp only [BC.Value.isMoveable] at hm
            obtain ⟨rfl, hmove⟩ := hm
            exact ih (by simp only [BC.Value.shrLoan.sizeOf_spec] at hs; omega)
              (hi.retarget_alpha (BC.AlphaRetarget.same.insert_dead BC.LftDead.empty)) hmove
        | @resLoanRight Γ Α v w α β p c f ht hd hpc hcf hi =>
            subst ht
            have hsmall : sizeOf (BC.Value.mutLoan β f) < n := by
              simp only [BC.Value.mutLoan.sizeOf_spec, BC.Value.resLoan.sizeOf_spec] at hs ⊢
              cases α with
              | none => simp only [Option.none.sizeOf_spec] at hs; omega
              | some α => simp only [Option.some.sizeOf_spec] at hs; omega
            exact ih hsmall hi ⟨hm.2.1, hm.2.2⟩
        | @resBorrowRight Γ Α v w α β p f ht hi =>
            subst ht
            have hsmall : sizeOf (BC.Value.mutBorrow β f p) < n := by
              simp only [BC.Value.mutBorrow.sizeOf_spec, BC.Value.resBorrow.sizeOf_spec] at hs ⊢
              cases α with
              | none => simp only [Option.none.sizeOf_spec] at hs; omega
              | some α => simp only [Option.some.sizeOf_spec] at hs; omega
            exact ih hsmall hi (by simp only [BC.Value.isMoveable])
        | literalValue hv | symbolicElim hv | symbolicSubtype hv | symbolicLeft hv
        | mutBorrow hv | shrBorrow hv | mutLoan hv | shrLoan hv | box hv | tuple hv
        | resLoan hv | resBorrow hv | resLoanLeft hv | resBorrowLeft hv
        | mutLoanDeadLeft hv | shrLoanDeadLeft hv | shrLoanSubsumed hv
        | adt hv | cons hv | consAdt hv | adtStruct hv | adtStructAdt hv => cases hv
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
    {allowDead : Bool} {v : Value} {μ τ : BC.Value}
    (hD : D.WellFormed) (htyMove : TyVarsMoveAgree D Δ)
    (hwf : v.WellFormed D Δ Γ ∅ allowDead) (hal : Value.AllValidLifetimes Γ v)
    (hto : (v.toBC = μ)) (hsub : BC.Subtype D Δ.toBC Γ ∅ μ τ)
    (hmv : τ.isMoveable D Δ.toBC) :
    v.StructMoveable D Δ Γ := by
  -- Permissive mode, for the same reason as in `Forgettable.structMoveable`.
  have hwf : v.WellFormed D Δ Γ ∅ true := hwf.to_allowDead
  have key : ∀ nv, ∀ {v : Value} {μ τ : BC.Value},
      sizeOf v < nv →
      v.WellFormed D Δ Γ ∅ true → Value.AllValidLifetimes Γ v →
      (v.toBC = μ) → BC.Subtype D Δ.toBC Γ ∅ μ τ → τ.isMoveable D Δ.toBC →
      v.StructMoveable D Δ Γ := by
    intro nv
    induction nv with
    | zero => intro v μ τ hsv; omega
    | succ nv ihv =>
        intro v μ τ hsv hwf hal hto hsub hmv
        have hμwf : μ.WellFormed D Δ.toBC := hto ▸ hwf.toBC
        have hstf : BC.SubtypeTF D Δ.toBC Γ ∅ μ τ := BC.Subtype.toTransFree hD hμwf hsub
        have hescape : BC.Forgettable D Δ.toBC Γ ∅ false μ → v.StructMoveable D Δ Γ :=
          fun hf => Forgettable.structMoveable hD hwf hal (Forgettable.of_toBC hD hwf hto hf)
        apply Value.toBC_cases hto
        case litVisible =>
            intros
            rename_i hv he
            subst hv
            simp only [Value.StructMoveable]
        case ifThenElseTrue =>
            intro s inner τinner τother hv hi he
            subst hv; subst he
            simp only [Value.StructMoveable]
            rcases bcMoveable_ifThenElse_inv hstf hmv with hf | ⟨⟨ρ, hs, hm⟩, hother⟩
            · simpa only [Value.StructMoveable] using hescape hf
            · exact ihv (by simp at hsv ⊢; omega) hwf.1 hal.1 hi hs hm
        case ifThenElseFalse =>
            intro s inner τinner τother hv hi he
            subst hv; subst he
            simp only [Value.StructMoveable]
            rcases bcMoveable_ifThenElse_inv hstf hmv with hf | ⟨hother, ⟨ρ, hs, hm⟩⟩
            · simpa only [Value.StructMoveable] using hescape hf
            · exact ihv (by simp at hsv ⊢; omega) hwf.1 hal.1 hi hs hm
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
              · cases he
                exact ((BC.LftDead.empty.leDead hwf.2.1).not_live hal.2.2.1).elim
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
              exact ihv (v := inner) (by simp at hsv ⊢; omega) hwf.2.2.1 hal.2.2.1 rfl
                (.transRule hwf.2.2.2 hs) hm
        case activatedResBorrow =>
            intro α p β f inner hv he
            subst hv; subst he
            simp only [Value.StructMoveable]
            exact ihv (v := inner) (by simp at hsv ⊢; omega) hwf.2.1 hal.2.2.1 rfl
              hwf.2.2 (by simp only [BC.Value.isMoveable])
        case cyclicResLoanVisible =>
            intro ℓ Α_c β₀ β f ts inner hv he
            subst hv; subst he
            rcases BC.Subtype.isMoveable_inv_mutLoan hstf hmv with hf | ⟨hd, hm⟩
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
                exact Forgettable.structMoveable hD hwf.2.2.2.2.1 hal.2.2.2 hwf.2.2.2.1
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
                exact Forgettable.structMoveable hD hwf.2.2.2.1 hal.2.2 hwf.2.2.1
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
                exact Forgettable.structMoveable hD hwf.2.2.1 hal hwf.1
        case mutLoanVisible =>
            intros
            rename_i hv hτ
            /- `toBC`'s visible-ML case: BC sees the loan wrapper, so the BC
               moveability inversion for a mutable loan applies. -/
            subst hv; subst hτ
            rcases BC.Subtype.isMoveable_inv_mutLoan hstf hmv with hf | ⟨hβ, _⟩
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
            rcases BC.Subtype.isMoveable_inv_mutLoan hstf hmv with hf | ⟨hβ, _⟩
            · exact hescape hf
            · rcases hβ with hnone | hdead
              · simp at hnone
              · exact absurd hal.2.1 hdead.not_live
        case cyclicMutBorrow =>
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
               inversion's own certificate — transported from the latest future
               to the base future type — is exactly what the loan must carry. -/
            subst hv; subst hτ
            rcases BC.Subtype.isMoveable_inv_mutLoan hstf hmv with hf | ⟨hβ, ρcert⟩
            · exact hescape hf
            · obtain ⟨ρ, hsubρ, hmvρ⟩ := ρcert
              simp only [Value.StructMoveable]
              refine ⟨?_, ρ, BC.Subtype.transRule
                (subtypeSequence.baseToLatest hD hwf.2.2.1 hwf.2.1) hsubρ, hmvρ⟩
              rcases hβ with hnone | hdead
              · exact hnone
              · exact lft_eq_none_of_dead hdead hal.1
        case cyclicMutLoanHidden =>
            intros
            rename_i hv hτ
            /- `toBC`'s hidden-CML case: unlike a hidden concrete mutable loan
               this cannot be refuted — a cyclic loan's lifetime is optional and
               `LftLiveOpt Γ none` is vacuous — so hiding merely forces the
               lifetime to be empty, and the target type serves as certificate. -/
            subst hv; subst hτ
            simp only [Value.StructMoveable]
            exact ⟨lft_eq_none_of_dead (hwf.1 rfl) hal.1,
              τ, BC.Subtype.transRule (subtypeSequence.baseToLatest hD hwf.2.2.1 hwf.2.1) hsub, hmv⟩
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
              exact ihv (by omega) hwfInner hal rfl htype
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
              refine ⟨?_, ihv (by omega) hwf hal.2 htoi hsubρ hmvρ⟩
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
                ihv (by omega) (hwf.2.to_empty_alpha (fun γ hγ => ?_))
                  hal.2 htoi hsubρ hmvρ⟩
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
              ihv (by omega) hwf.2 hal.2 htoi hsub hmv⟩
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
                (Values.AllValidLifetimes.get hal i hi) (htos i hi) hsubρ hmvρ
        case cons =>
            intros
            rename_i hv hlen htos hτ
            subst hv; subst hτ
            simp only [Value.StructMoveable]
            intro w hw
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
            have hmemsz := List.sizeOf_lt_of_mem hw
            simp only [Value.adt.sizeOf_spec] at hsv
            obtain ⟨T_d, hd, _, _, hlenτ, _⟩ := hwf.1
            rcases BC.Subtype.isMoveable_inv_cons hD hd hlenτ hstf hmv
              k (by omega) with ⟨ρ, hsubρ, hmvρ⟩ | hforg
            · exact ihv (by omega) (Values.WellFormed.get hwf.2.1 k hk)
                (Values.AllValidLifetimes.get (adt_fieldsLive hal) k hk) (htos k hk) hsubρ hmvρ
            · exact Forgettable.structMoveable hD (Values.WellFormed.get hwf.2.1 k hk)
                (Values.AllValidLifetimes.get (adt_fieldsLive hal) k hk)
                (Forgettable.of_toBC hD (Values.WellFormed.get hwf.2.1 k hk)
                  (htos k hk) hforg)
        case adt =>
            intros
            rename_i T n αs τs vs hv hτ
            subst hv
            have hsome : ∃ lfts, αs = some lfts := by
              cases αs with
              | none =>
                  obtain ⟨Td, hd, hshape, _⟩ := hwf.1
                  simp at hshape
              | some lfts => exact ⟨lfts, rfl⟩
            obtain ⟨lfts, rfl⟩ := hsome
            simp only [Option.getD_some] at hτ
            subst hτ
            obtain ⟨T_d, hd, hlenτ, hn, hlenvs, hty⟩ := foldedAdt_fields hwf
            have hlenα : lfts.length = T_d.lifetimes.length := by
              obtain ⟨Td, hd', _, hα, _⟩ := hwf.1
              obtain rfl := hd.unique hd'
              exact hα lfts rfl
            have hfold : BC.Subtype D Δ.toBC Γ ∅
                (.cons T n τs (vs.map Value.toBC)) (.adt T lfts τs) := by
              refine .consAdt rfl rfl hd hlenα rfl (fun _ _ => .refl rfl) hn rfl
                (by simp only [List.length_map, hlenvs]) ?_
              intro k hk
              rw [List.length_map] at hk
              rw [List.getElem_map]
              exact hty k hk (by omega)
            have hconswf : (BC.Value.cons T n τs (vs.map Value.toBC)).WellFormed D Δ.toBC :=
              (BC.Subtype.wellFormed_iff hD hfold).mpr
                (by simpa only [Value.toBC] using hwf.toBC)
            have hstfcons : BC.SubtypeTF D Δ.toBC Γ ∅
                (.cons T n τs (vs.map Value.toBC)) τ :=
              BC.Subtype.toTransFree hD hconswf (BC.Subtype.transRule hfold hsub)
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
              exact ihv (by omega) (Values.WellFormed.get hwf.2.1 k hk)
                (Values.AllValidLifetimes.get hal.2.2 k hk) rfl hsubρ hmvρ
            · rw [List.getElem_map] at hforg
              exact Forgettable.structMoveable hD (Values.WellFormed.get hwf.2.1 k hk)
                (Values.AllValidLifetimes.get hal.2.2 k hk)
                (Forgettable.of_toBC hD (Values.WellFormed.get hwf.2.1 k hk) rfl hforg)
  exact key (sizeOf v + 1) (Nat.lt_succ_self _) hwf hal hto hsub hmv

/-- A BC-moveable type has a structurally moveable LLBC^α value behind it.

    This is `hasType_structMoveable` at `Subtype-Refl`. Only this direction is
    needed (by `opMove_sim_held`); the converse fails on a folded ADT, whose
    LLBC^α moveability is the pointwise reading of the fields while
    `BC.Value.isMoveable` additionally requires the declaration to carry a move
    clause. -/
private theorem toBC_structMoveable {Δ : TyVarCtx} {Γ : LftCtx}
    {allowDead : Bool} {v : Value} {τ_v : BC.Value}
    (hD : D.WellFormed) (htyMove : TyVarsMoveAgree D Δ)
    (hwf : v.WellFormed D Δ Γ ∅ allowDead) (hal : Value.AllValidLifetimes Γ v)
    (h : (v.toBC = τ_v)) (hmv : τ_v.isMoveable D Δ.toBC) :
    v.StructMoveable D Δ Γ :=
  hasType_structMoveable hD htyMove hwf hal h (.refl rfl) hmv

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
  | .ifThenElse _ _ v _ => v.cyclicMutLoanCount
  | .resLoan _ _ _ _ _ v _ _ _ _ _ | .activatedResLoan _ _ _ _ _ v
  | .activatedResBorrow _ _ _ _ v | .cyclicResLoan _ _ _ _ _ _ _ v => v.cyclicMutLoanCount
  | .resBorrow .. | .cyclicResBorrow .. => 0
  | .var _ v => v.cyclicMutLoanCount
  | .tuple vs => Values.cyclicMutLoanCount vs
  | .mutLoan _ _ _ _ _ _ => 0
  | .mutBorrow _ _ _ _ v => v.cyclicMutLoanCount
  | .deadMutBorrow _ _ _ none => 0
  | .deadMutBorrow _ _ _ (some v) => v.cyclicMutLoanCount
  | .cyclicMutLoan _ _ _ _ _ _ => 1
  | .cyclicMutBorrow _ _ _ _ _ v => v.cyclicMutLoanCount
  | .virtualMutLoan _ _ v _ _ => v.cyclicMutLoanCount
  | .fakeMutLoan _ v => v.cyclicMutLoanCount
  | .shrLoan _ _ _ v => v.cyclicMutLoanCount
  | .shrBorrow _ _ _ _ _ => 0
  | .deadShrBorrow _ _ none => 0
  | .deadShrBorrow _ _ (some v) => v.cyclicMutLoanCount
  | .box v => v.cyclicMutLoanCount
  | .adt _ _ _ _ _ vs => Values.cyclicMutLoanCount vs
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
      | .ifThenElse _ _ v _, .ifThenElse => v.cyclicMutLoanCountAt P
      | .box v, .deref => v.cyclicMutLoanCountAt P
      | .mutBorrow _ _ _ _ v, .deref => v.cyclicMutLoanCountAt P
      | .deadMutBorrow _ _ _ (some v), .bot => v.cyclicMutLoanCountAt P
      | .deadShrBorrow _ _ (some v), .bot => v.cyclicMutLoanCountAt P
      | .cyclicMutBorrow _ _ _ _ _ v, .cycle => v.cyclicMutLoanCountAt P
      | .virtualMutLoan _ _ v _ _, .loan => v.cyclicMutLoanCountAt P
      | .fakeMutLoan _ v, .loan => v.cyclicMutLoanCountAt P
      | .resLoan _ _ _ _ _ v _ _ _ _ _, .loan => v.cyclicMutLoanCountAt P
      | .activatedResLoan _ _ _ _ _ v, .loan => v.cyclicMutLoanCountAt P
      | .activatedResBorrow _ _ _ _ v, .loan => v.cyclicMutLoanCountAt P
      | .cyclicResLoan _ _ _ _ _ _ _ v, .loan => v.cyclicMutLoanCountAt P
      | .bot (some v) _, .bot => v.cyclicMutLoanCountAt P
      | .shrLoan _ _ _ v, .loan => v.cyclicMutLoanCountAt P
      | .tuple vs, .field i =>
          match vs[i]? with
          | none => none
          | some v => v.cyclicMutLoanCountAt P
      | .adt _ _ _ _ _ vs, .field i =>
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
  | derefMutBorrow hv hP hinner ih
  | deadMutBorrow hv hP hinner ih
  | deadShrBorrow hv hP hinner ih
  | cyclicMutBorrow hv hP hinner ih
  | virtualMutLoan hv hP hinner ih
  | fakeMutLoan hv hP hinner ih
  | bot hv hP hinner ih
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
  | derefMutBorrow hv hP hout hinner ih
  | deadMutBorrow hv hP hout hinner ih
  | deadShrBorrow hv hP hout hinner ih
  | cyclicMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih
  | fakeMutLoan hv hP hout hinner ih
  | bot hv hP hout hinner ih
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
  | @fieldAdt _ _ _ old replacement T n? cns αs τs vs i projs Pi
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
    {α : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    {Q : PathElems} {r : Value}
    (h : Read (.cyclicMutLoan vis ℓ Α_c α τ_f τs) Q r) : Q = [] := by
  cases h with
  | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv => cases hv
  | ifThenElse hv => cases hv
  | base hp he => exact hp
  | var | derefBox | derefMutBorrow | deadMutBorrow | deadShrBorrow | cyclicMutBorrow
      | virtualMutLoan | fakeMutLoan | bot | shrLoan | fieldTuple | fieldAdt => simp_all

private theorem Read.nil_of_botNone {τ : BC.Value} {Q : PathElems} {r : Value}
    (h : Read (.bot none τ) Q r) : Q = [] := by
  cases h with
  | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv => cases hv
  | ifThenElse hv => cases hv
  | base hp he => exact hp
  | var | derefBox | derefMutBorrow | deadMutBorrow | deadShrBorrow | cyclicMutBorrow
      | virtualMutLoan | fakeMutLoan | bot | shrLoan | fieldTuple | fieldAdt => simp_all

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
    {α₀ : Lifetime} {τ₀ : BC.Value} {α : Option Lifetime} {τ : BC.Value}
    {Q : PathElems} {v : Value} (h : Read (.shrBorrow ℓ α₀ τ₀ α τ) Q v) :
    Q = [] := by
  cases h with
  | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv => cases hv
  | ifThenElse hv => cases hv
  | base hQ hv => exact hQ
  | var hv | derefBox hv | derefMutBorrow hv | deadMutBorrow hv | deadShrBorrow hv
  | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | bot hv | shrLoan hv
  | fieldTuple hv | fieldAdt hv => cases hv

private theorem envRead_before_write_bot {Ω Ω' : Env} {π_l π_b : Path}
    {τ : BC.Value} {r : Value}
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
    {τ : BC.Value} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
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
  | derefMutBorrow hv hP hout hinner | deadMutBorrow hv hP hout hinner
  | deadShrBorrow hv hP hout hinner | cyclicMutBorrow hv hP hout hinner
  | virtualMutLoan hv hP hout hinner | fakeMutLoan hv hP hout hinner
  | bot hv hP hout hinner => cases hout
  | fieldTuple hv hg hP hout hinner | fieldAdt hv hg hP hout hinner => cases hout

private theorem emptySharedLoansUnclaimed_writeBot {Ω Ω' : Env} {π : Path}
    {τ : BC.Value}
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
  | deadMutBorrow hv _ hout _ ih | deadShrBorrow hv _ hout _ ih =>
      intro hnv hsm
      subst hv; subst hout
      simp only [Value.StructMoveable] at hsm ⊢
      exact ih hnv hsm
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

/-! ### The environment certificate -/

/-- Every cyclic mutable loan at the empty lifetime whose base future type is
    below a moveable BC type has a matching cyclic mutable borrow whose retained
    value is structurally moveable.

    This is the environment-level fact `Moveable-CyclicMutableLoan` consumes. It
    is *not* an invariant of an arbitrary well-formed environment on its own —
    a cyclic mutable borrow may perfectly well retain an outstanding mutable loan
    — which is why the certificate on `τ_f` is a hypothesis: through
    `Env.WellFormed.cmlToCmb` the retained value is typed at `τ_f`, so the
    certificate transfers to it. -/
def Env.CmlCertified (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ {π_l : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {τ_f : BC.Value} {τs : List BC.Value},
    EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c none τ_f τs) →
    BC.Value.SubMoveable D Δ.toBC Γ τ_f →
    ∃ (π_b : Path) (β : Option Lifetime) (τ_p τ_c : BC.Value) (v_c : Value),
      EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p τ_c v_c) ∧ v_c.StructMoveable D Δ Γ

private theorem Env.WellFormedAndLive.cmlCertified {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (htyMove : TyVarsMoveAgree D Δ) :
    Env.CmlCertified D Δ Γ Ω := by
  intro π_l vis ℓ Α_c τ_f τs hread hcert
  obtain ⟨π_b, β, τ_p, τ_c, v_c, hEb, htype⟩ := hwf.cmlToCmb hread
  refine ⟨π_b, β, τ_p, τ_c, v_c, hEb, ?_⟩
  obtain ⟨ρ, hsubρ, hmvρ⟩ := hcert
  have hwfc : v_c.WellFormed D Δ Γ ∅ true := by
    /- TODO(sb-change): the retained value is well formed at the stored set
       `Α_c`, and `Α_c` may contain live lifetimes (`AllValidLifetimes` even
       requires its members to be live), so it cannot be lowered to `∅`. The
       structural moveability certificate below is only available at `∅`: a
       hidden shared loan of a live lifetime `≤ γ ∈ Α_c` inside the retained
       value is well formed at `Α_c`, invisible to `toBC`, and not structurally
       moveable (`Moveable-SharedLoan` needs an empty lifetime).
       COUNTER-EXAMPLE (shape): `y ↦ CMB ℓ {γ} none τ τ (SL hidden ℓ' (some γ) 0)`
       with γ live and its loan `CML ℓ {γ} none τ []` inside a visible shared
       loan of lifetime γ; the retained value is not `Moveable`, yet `τ = int`
       is BC-moveable. Whether such a loan can be the subject of a move depends
       on `Moveable-CyclicMutableLoan`, which does not look at `Α_c`. -/
    sorry
  have halc : Value.AllValidLifetimes Γ v_c := by
    have hb := hwf.allLive.read hEb
    exact hb.2.2.2.2
  exact hasType_structMoveable hwf.declsWf htyMove hwfc halc rfl
    (BC.Subtype.transRule htype hsubρ) hmvρ

private theorem Env.CmlCertified.writeBot {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {π_l : Path} {vis : Bool} {ℓ : LoanId} {τ_f : BC.Value} {τs : List BC.Value}
    (hcert : Env.CmlCertified D Δ Γ Ω)
    (hread : EnvRead Ω π_l (.cyclicMutLoan vis ℓ Α_c none τ_f τs))
    (hw : EnvWrite Ω π_l (.bot none τ_f) Ω') :
    Env.CmlCertified D Δ Γ Ω' := by
  intro π₂ vis₂ ℓ₂ Α_c₂ τ_f₂ τs₂ hread₂ hcert₂
  have hread₂Ω : EnvRead Ω π₂ (.cyclicMutLoan vis₂ ℓ₂ Α_c₂ none τ_f₂ τs₂) :=
    envRead_before_write_leaf Read.nil_of_botNone Read.nil_of_cyclicMutLoan
      (by simp) hw hread₂
  obtain ⟨π_b, β, τ_p, τ_c, v_c, hEb, hsm⟩ := hcert hread₂Ω hcert₂
  obtain ⟨w', hEb', hcase⟩ :=
    envRead_after_write_leaf Read.nil_of_cyclicMutLoan hread hw hEb
  rcases hcase with rfl | ⟨Q, hrQ, hwQ⟩
  · exact ⟨π_b, β, τ_p, τ_c, v_c, hEb', hsm⟩
  · cases hwQ with
    | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv => cases hv
    | ifThenElse hv => cases hv
    | base hP hout =>
        subst hP
        have he := hrQ.det (.base rfl rfl)
        cases he
    | cyclicMutBorrow hv hP hout hinner =>
        injection hv with hℓ hΑ hβ hτp hτc hvc
        subst hℓ; subst hΑ; subst hβ; subst hτp; subst hτc; subst hvc
        subst hout
        exact ⟨π_b, β, τ_p, τ_c, _, hEb',
          Write.structMoveable hinner (by simp only [Value.StructMoveable]) hsm⟩
    | var hv _ _ _ => simp at hv
    | derefBox hv _ _ _ => simp at hv
    | derefMutBorrow hv _ _ _ => simp at hv
    | deadMutBorrow hv _ _ _ => simp at hv
    | deadShrBorrow hv _ _ _ => simp at hv
    | virtualMutLoan hv _ _ _ => simp at hv
    | fakeMutLoan hv _ _ _ => simp at hv
    | bot hv _ _ _ => simp at hv
    | shrLoan hv _ _ _ => simp at hv
    | fieldTuple hv _ _ _ _ => simp at hv
    | fieldAdt hv _ _ _ _ => simp at hv

/-! ### From the structural predicate to the judgement -/

/-- **The bridge.**  A structurally moveable value that sits in a certified
    environment satisfies the `Moveable` judgement.

    The recursion is lexicographic: the outer measure is the number of cyclic
    mutable loans in the environment, which `Moveable-CyclicMutableLoan` strictly
    decreases by replacing the loan it fires on with a bottom; the inner measure
    is the size of the value, which every structural rule decreases. -/
private theorem Value.StructMoveable.moveable {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {π : Path} {v : Value}
    (hcert : Env.CmlCertified D Δ Γ Ω)
    (hno : ∀ {π_l vis ℓ w}, EnvRead Ω π_l (.shrLoan vis ℓ none w) →
      Ω.NoSharedBorrowFor ℓ)
    (hread : EnvRead Ω π v) (hsm : v.StructMoveable D Δ Γ) :
    Moveable D Δ Ω v := by
  have key : ∀ (n : Nat) (Ω : Env), Ω.cyclicMutLoanCount < n →
      Env.CmlCertified D Δ Γ Ω →
      (∀ {π_l vis ℓ w}, EnvRead Ω π_l (.shrLoan vis ℓ none w) →
        Ω.NoSharedBorrowFor ℓ) →
      ∀ (m : Nat) (v : Value), sizeOf v < m → ∀ (π : Path), EnvRead Ω π v →
        v.StructMoveable D Δ Γ → Moveable D Δ Ω v := by
    intro n
    induction n with
    | zero => intro Ω hΩ; omega
    | succ n ihn =>
        intro Ω hΩ hcert hno m
        induction m with
        | zero => intro v hv; omega
        | succ m ihm =>
            intro v hsz π hread hsm
            obtain ⟨pos, projs⟩ := π
            match v with
            | .resLoan .. | .cyclicResLoan .. =>
                simp only [Value.StructMoveable] at hsm
            | .resBorrow .. => exact .resBorrow rfl
            | .cyclicResBorrow .. => exact .cyclicResBorrow rfl
            | .activatedResLoan α p c β f w =>
                simp only [Value.StructMoveable] at hsm
                exact .activatedResLoan rfl (ihm w (by simp at hsz; omega)
                  ⟨pos, projs ++ [PathElem.loan]⟩
                  (hread.append (.activatedResLoan rfl rfl (.base rfl rfl))) hsm)
            | .activatedResBorrow α p β f w =>
                simp only [Value.StructMoveable] at hsm
                exact .activatedResBorrow rfl (ihm w (by simp at hsz; omega)
                  ⟨pos, projs ++ [PathElem.loan]⟩
                  (hread.append (.activatedResBorrow rfl rfl (.base rfl rfl))) hsm)
            | .lit _ _ => exact .lit rfl
            | .ifThenElse s b w τ =>
                simp only [Value.StructMoveable] at hsm
                exact .ifThenElse rfl (ihm w (by simp at hsz; omega)
                  ⟨pos, projs ++ [PathElem.ifThenElse]⟩
                  (hread.append (.ifThenElse rfl rfl (.base rfl rfl))) hsm)
            | .var name w =>
                simp only [Value.StructMoveable] at hsm
                simp only [Value.var.sizeOf_spec] at hsz
                exact .var rfl (ihm w (by omega) ⟨pos, projs ++ [PathElem.var]⟩
                  (hread.append (Read.var rfl rfl (.base rfl rfl))) hsm)
            | .tuple vs =>
                simp only [Value.StructMoveable] at hsm
                simp only [Value.tuple.sizeOf_spec] at hsz
                refine .tuple rfl (fun w hw => ?_)
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
                have hmem := List.sizeOf_lt_of_mem hw
                exact ihm _ (by omega) ⟨pos, projs ++ [PathElem.field i]⟩
                  (hread.append (Read.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl
                    (.base rfl rfl))) (hsm _ hw)
            | .adt T n? cns αs τs vs =>
                simp only [Value.StructMoveable] at hsm
                simp only [Value.adt.sizeOf_spec] at hsz
                refine .adt rfl (fun w hw => ?_)
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
                have hmem := List.sizeOf_lt_of_mem hw
                exact ihm _ (by omega) ⟨pos, projs ++ [PathElem.field i]⟩
                  (hread.append (Read.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl
                    (.base rfl rfl))) (hsm _ hw)
            | .mutLoan _ _ _ _ _ _ =>
                simp only [Value.StructMoveable] at hsm
            | .virtualMutLoan _ _ _ _ _ =>
                simp only [Value.StructMoveable] at hsm
            | .mutBorrow _ _ _ _ _ => exact .mutBorrow rfl
            | .deadMutBorrow _ _ _ none =>
                exact .deadMutBorrow rfl (by intro w hw; cases hw)
            | .deadMutBorrow α τ_p τ_c (some w) =>
                refine .deadMutBorrow rfl ?_
                intro w' he
                cases he
                simp only [Value.StructMoveable] at hsm
                simp only [Value.deadMutBorrow.sizeOf_spec, Option.some.sizeOf_spec] at hsz
                exact ihm w (by omega) ⟨pos, projs ++ [PathElem.bot]⟩
                  (hread.append (.deadMutBorrow rfl rfl (.base rfl rfl))) hsm
            | .cyclicMutBorrow _ _ _ _ _ _ => exact .cyclicMutBorrow rfl
            | .shrBorrow _ _ _ _ _ => exact .shrBorrow rfl
            | .deadShrBorrow _ _ none =>
                exact .deadShrBorrow rfl (by intro w hw; cases hw)
            | .deadShrBorrow α τ (some w) =>
                refine .deadShrBorrow rfl ?_
                intro w' he
                cases he
                simp only [Value.StructMoveable] at hsm
                simp only [Value.deadShrBorrow.sizeOf_spec, Option.some.sizeOf_spec] at hsz
                exact ihm w (by omega) ⟨pos, projs ++ [PathElem.bot]⟩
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
                  (hread.append (.bot rfl rfl (.base rfl rfl))) hsm
            | .fakeMutLoan α w =>
                simp only [Value.StructMoveable] at hsm
                simp only [Value.fakeMutLoan.sizeOf_spec] at hsz
                exact .fakeMutLoan rfl hsm.1
                  (ihm w (by omega) ⟨pos, projs ++ [PathElem.loan]⟩
                    (hread.append (Read.fakeMutLoan rfl rfl (.base rfl rfl))) hsm.2)
            | .shrLoan vis ℓ α w =>
                simp only [Value.StructMoveable] at hsm
                simp only [Value.shrLoan.sizeOf_spec] at hsz
                have hreadEmpty : EnvRead Ω ⟨pos, projs⟩ (.shrLoan vis ℓ none w) := by
                  simpa only [hsm.1] using hread
                exact .shrLoan rfl hsm.1 (hno hreadEmpty)
                  (ihm w (by omega) ⟨pos, projs ++ [PathElem.loan]⟩
                    (hread.append (Read.shrLoan rfl rfl (.base rfl rfl))) hsm.2)
            | .cyclicMutLoan vis ℓ Α_c α τ_f τs =>
                simp only [Value.StructMoveable] at hsm
                obtain ⟨hα, hcertτ⟩ := hsm
                subst hα
                -- Replace the loan by a bottom; this strictly decreases the count.
                obtain ⟨Ω', hwrite⟩ :
                    ∃ Ω', EnvWrite Ω ⟨pos, projs⟩ (.bot none τ_f) Ω' := by
                  cases hread with
                  | base hlook hr =>
                      obtain ⟨out, hwv⟩ := read_write_exists hr (.bot none τ_f)
                      exact ⟨_, .base hlook hwv rfl⟩
                have hlt : Ω'.cyclicMutLoanCount < Ω.cyclicMutLoanCount :=
                  Env.cyclicMutLoanCount_write_lt hread hwrite
                    (by simp [Value.cyclicMutLoanCount])
                obtain ⟨π_b, β, τ_p, τ_c, v_c, hEb, hsmc⟩ := hcert hread hcertτ
                obtain ⟨w', hEb', hcase⟩ :=
                  envRead_after_write_leaf Read.nil_of_cyclicMutLoan hread hwrite hEb
                have hcert' : Env.CmlCertified D Δ Γ Ω' := hcert.writeBot hread hwrite
                have hno' : ∀ {π_l vis ℓ w}, EnvRead Ω' π_l (.shrLoan vis ℓ none w) →
                    Ω'.NoSharedBorrowFor ℓ :=
                  emptySharedLoansUnclaimed_writeBot hno hwrite
                obtain ⟨v_c', hEb'', hsmc'⟩ :
                    ∃ v_c', EnvRead Ω' π_b (.cyclicMutBorrow ℓ Α_c β τ_p τ_c v_c') ∧
                      v_c'.StructMoveable D Δ Γ := by
                  rcases hcase with rfl | ⟨Q, hrQ, hwQ⟩
                  · exact ⟨v_c, hEb', hsmc⟩
                  · cases hwQ with
                    | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv => cases hv
                    | ifThenElse hv => cases hv
                    | base hP hout =>
                        subst hP
                        have he := hrQ.det (.base rfl rfl)
                        cases he
                    | cyclicMutBorrow hv hP hout hinner =>
                        injection hv with hℓ hΑ hβ hτp hτc hvc
                        subst hℓ; subst hΑ; subst hβ; subst hτp; subst hτc; subst hvc
                        subst hout
                        exact ⟨_, hEb',
                          Write.structMoveable hinner
                            (by simp only [Value.StructMoveable]) hsmc⟩
                    | var hv _ _ _ => simp at hv
                    | derefBox hv _ _ _ => simp at hv
                    | derefMutBorrow hv _ _ _ => simp at hv
                    | deadMutBorrow hv _ _ _ => simp at hv
                    | deadShrBorrow hv _ _ _ => simp at hv
                    | virtualMutLoan hv _ _ _ => simp at hv
                    | fakeMutLoan hv _ _ _ => simp at hv
                    | bot hv _ _ _ => simp at hv
                    | shrLoan hv _ _ _ => simp at hv
                    | fieldTuple hv _ _ _ _ => simp at hv
                    | fieldAdt hv _ _ _ _ => simp at hv
                obtain ⟨posb, projsb⟩ := π_b
                exact .cyclicMutLoan rfl rfl hread hwrite hEb''
                  (ihn Ω' (by omega) hcert' hno' (sizeOf v_c' + 1) v_c'
                    (Nat.lt_succ_self _) ⟨posb, projsb ++ [PathElem.cycle]⟩
                    (hEb''.append (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))) hsmc')
  exact key (Ω.cyclicMutLoanCount + 1) Ω (Nat.lt_succ_self _) hcert hno
    (sizeOf v + 1) v (Nat.lt_succ_self _) π hread hsm

/-! ### The two headline theorems, in an environment -/

/-- Every value reached by a mutable place evaluation in a well-formed environment
    is environment-reachable at the place it evaluates to. -/
theorem place_envRead {Γ : LftCtx} {Ω : Env} {p : BC.Place} {v : Value} {π : Path}
    (h : Place Γ Ω p .mut v π) : EnvRead Ω π v := by
  cases h with
  | @base i₀ v₀ _ hlook hpe =>
      exact placeEval_mut_envRead (EnvRead.base hlook (.base rfl rfl)) hpe rfl

/-- **A mutable place evaluation never enters a shared loan**, so — unlike the
    general `Value.WellFormed.read`, which can only claim that *some* enclosing
    shared-loan set works — it preserves the empty one. Every rule available at
    `k = .mut` either keeps the index (`.box`, `.fakeMutLoan`, `.bot (some _)`,
    a field) or resets it to `∅` (`.mutBorrow`, and the jump into the matching
    `.cyclicMutBorrow`); the rules that would grow it are exactly the ones whose
    capability side condition excludes `.mut`. -/
private theorem placeEval_mut_wellFormed {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {π π' : Path} {v v' : Value} {P : BC.Projs} {k : Capa}
    (hwfΩ : ∀ q ∈ Ω.bindings, q.2.WellFormed D Δ Γ ∅)
    (h : PlaceEval Γ Ω π v P k v' π') :
    k = .mut → v.WellFormed D Δ Γ ∅ true → v'.WellFormed D Δ Γ ∅ true := by
  induction h with
  | enterReservedLoan hv hne hi ih =>
      intro hk hw
      subst hv
      exact ih hk (by simpa using hw.2.2.2.1)
  | enterActivatedResLoan hv hi ih =>
      intro hk hw
      subst hv
      exact ih hk hw.2.2.1
  | enterActivatedResBorrow hv hi ih =>
      intro hk hw
      subst hv
      exact ih hk hw.2.1
  | cyclicResBorrow hv hp hc hr hi ih =>
      intro hk hw
      apply ih hk
      /- TODO(sb-change): the content of a cyclic borrow is now well formed at
             its stored set `Α_c`, not at `∅`, and a mutable place evaluation
             may jump into it. Lowering the index to `∅` needs every member of
             `Α_c` to be dead whenever the cycle is reachable by a mutable
             evaluation; `Env.WellFormed.cyclicSetJustified` only provides, for a
             live member `γ`, a visible shared loan from which the loan is
             reachable at `deref γ`, which does not exclude a second, mutable
             route through other cyclic jumps.
             COUNTER-EXAMPLE (for this lemma's hypotheses, which only assume
             binding well-formedness): `x ↦ CML ℓ {γ} none τ τs`,
             `y ↦ CMB ℓ {γ} none τ τ (SL hidden ℓ' (some γ) 0)`, γ live; the
             evaluation of `*x` at `.mut` reaches the hidden shared loan, which is
             well formed at `{γ}` but not at `∅`. -/
      sorry
  | base _ hv =>
      intro _ hwf
      subst hv
      exact hwf
  | ifThenElse hv hi ih =>
      intro hk hwf
      subst hv
      exact ih hk hwf.1
  | derefBox hv _ _ ih =>
      intro hk hwf
      subst hv
      exact ih hk hwf
  | derefMutBorrow hv _ _ _ ih =>
      intro hk hwf
      subst hv
      simp only [Value.WellFormed] at hwf
      exact ih hk (by simpa using hwf.2.2.1)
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
  | enterDeadMutBorrow _ hcapa _ _ =>
      intro hk
      subst hk
      rcases hcapa with hc | ⟨γ, hc⟩
      · cases hc
      · cases hc
  | enterDeadShrBorrow _ hcapa _ _ =>
      intro hk
      subst hk
      rcases hcapa with hc | ⟨γ, hc⟩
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
      intro hk hwf
      subst hv
      exact ih hk hwf
  | cyclicMutLoan _ hborrow _ ih =>
      intro hk _
      refine ih hk ?_
      -- See the `TODO(sb-change)` in the `cyclicResBorrow` case above.
      -- TODO(sb-change): CMB content is well formed at `Α_c`, not at `∅`.
      sorry
  | enterVirtualBottom hv _ ih =>
      intro hk hwf
      subst hv
      simp only [Value.WellFormed] at hwf
      exact ih hk hwf.2.2.1
  | fieldTuple hv hlookup _ _ ih =>
      intro hk hwf
      subst hv
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      exact ih hk (hget ▸ Values.WellFormed.get hwf _ hi)
  | fieldAdt hv hlookup _ _ ih =>
      intro hk hwf
      subst hv
      simp only [Value.WellFormed] at hwf
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      exact ih hk (hget ▸ Values.WellFormed.get hwf.2.1 _ hi)

/-- Every value reached by a mutable place evaluation in a well-formed environment is
    itself well formed. -/
theorem place_wellFormed {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {v : Value} {π : Path}
    (hwf : ∀ q ∈ Ω.bindings, q.2.WellFormed D Δ Γ ∅)
    (h : Place Γ Ω p .mut v π) :
    v.WellFormed D Δ Γ ∅ true := by
  cases h with
  | @base i₀ v₀ hfind hlook hpe =>
      obtain ⟨b_mem, h_mem⟩ := Env.mem_bindings_of_lookup hlook
      have hroot := hwf (b_mem, _) h_mem
      exact placeEval_mut_wellFormed hwf hpe rfl hroot.to_allowDead

/-- Mutable operational provenance supplies the empty local index, including
    cyclic redirection through a well-formed retained current value. -/
theorem Env.WellFormedAndLive.mutable_place_wf {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {p : BC.Place} {v : Value} {π : Path}
    (hinv : Env.WellFormedAndLive D Δ Γ Ω) (hp : Place Γ Ω p .mut v π) :
    v.WellFormed D Δ Γ ∅ true ∧ v.AllValidLifetimes Γ :=
  ⟨place_wellFormed hinv.bindingsWf hp, hinv.allLive.read (place_envRead hp)⟩

/-- **In LLBC^α, forgettability implies moveability.** -/
private theorem Forgettable.moveable {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {π : Path}
    {v : Value}
    (hwfΩ : Env.WellFormedAndLive D Δ Γ Ω) (htyMove : TyVarsMoveAgree D Δ)
    (hread : EnvRead Ω π v)
    (hwf : v.WellFormed D Δ Γ ∅) (hal : Value.AllValidLifetimes Γ v)
    (h : Forgettable D Δ Γ ∅ false v) :
    Moveable D Δ Ω v :=
  Value.StructMoveable.moveable (hwfΩ.cmlCertified htyMove)
    (fun hl π_b α₀ τ₀ α τ hb =>
      hwfΩ.no_sharedBorrow_for_emptyLoan hl
        (π_b := π_b) (α₀ := α₀) (τ₀ := τ₀) (α := α) (τ := τ) hb) hread
    (Forgettable.structMoveable hwfΩ.declsWf hwf hal h)

/-- **Subtyping reflects moveability in LLBC^α.** -/
private theorem hasType_moveable {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {π : Path}
    {v : Value} {μ τ : BC.Value} {allowDead : Bool}
    (hwfΩ : Env.WellFormedAndLive D Δ Γ Ω) (htyMove : TyVarsMoveAgree D Δ)
    (hread : EnvRead Ω π v)
    (hwf : v.WellFormed D Δ Γ ∅ allowDead) (hal : Value.AllValidLifetimes Γ v)
    (hto : (v.toBC = μ)) (hsub : BC.Subtype D Δ.toBC Γ ∅ μ τ)
    (hmv : τ.isMoveable D Δ.toBC) :
    Moveable D Δ Ω v :=
  Value.StructMoveable.moveable (hwfΩ.cmlCertified htyMove)
    (fun hl π_b α₀ τ₀ α τ hb =>
      hwfΩ.no_sharedBorrow_for_emptyLoan hl
        (π_b := π_b) (α₀ := α₀) (τ₀ := τ₀) (α := α) (τ := τ) hb) hread
    (hasType_structMoveable hwfΩ.declsWf htyMove hwf hal hto hsub hmv)

/-- A BC-moveable type has an LLBC^α-moveable value behind it. -/
theorem toBC_moveable {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {π : Path}
    {v : Value} {τ_v : BC.Value} {allowDead : Bool}
    (hwfΩ : Env.WellFormedAndLive D Δ Γ Ω) (htyMove : TyVarsMoveAgree D Δ)
    (hread : EnvRead Ω π v)
    (hwf : v.WellFormed D Δ Γ ∅ allowDead) (hal : Value.AllValidLifetimes Γ v)
    (h : (v.toBC = τ_v)) (hmv : τ_v.isMoveable D Δ.toBC) :
    Moveable D Δ Ω v :=
  hasType_moveable hwfΩ htyMove hread hwf hal h (.refl rfl) hmv

end BorrowCheck.LLBCA

end
