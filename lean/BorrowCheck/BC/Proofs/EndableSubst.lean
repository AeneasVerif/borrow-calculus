/-
  BorrowCheck.BC.Proofs.EndableSubst — endability of instantiated field types.

  The unfolding property for endability: if a folded ADT is endable, so is each
  of its instantiated declared field types. This is what the LLBCα simulation
  proof needs for `Subtype-Cons-Adt`, where an unfolded constructor application
  is related to a folded ADT.

  The declaration-level input is `WfEndable` (through
  `TypeDecl.WfLftConstraints`), and the transport across the instantiation is
  `Subtype.substDecl` / `SubstOk` from `BC.Proofs.Substitution`.

  The main result is `WfEndable.substDecl`,

      `WfEndable D T_d.tyVarCtx T_d.lftCtx T_d f →`
      `  Value.Endable D Δ Γ Alpha (f.substDecl T_d αs ρs)`

  proved by induction on the declared field type `f`, and its corollary
  `TypeDecl.fieldTypes_endable`. The three non-trivial premises are exactly the
  three conjuncts of `Value.Endable`'s ADT case, so a use site that knows the
  folded ADT is endable supplies all of them:

  * `hcons` — the instantiated lifetime-constraint entailment, i.e. `AdtLftOk`;
  * `hvars` — `SubstOk`'s `var` obligation, that the type arguments at the
    positions the declaration's *forget* clause selects are forgettable. This
    is the forgettability conjunct of `Value.Endable`'s ADT case, read by name
    through `TyVarForget.tyArg`. It is vacuous whenever `T_d.forget = none`,
    since `T_d.tyVarCtx` then carries no `TyVarForget` constraint at all;
  * `hsel` — `Values.EndableSel D Δ Γ Alpha ρs T_d.end`, read by name through
    `Values.EndableSel.tyArg`.

  `hcons` and `hvars` both carry `AdtLftPending`'s guard, exactly as
  `Value.Endable` states them. The guard is discharged inside the induction at
  the two places those premises are used: the pending mutable-borrow case, where
  the borrow's own substituted lifetime witnesses it (`guard_of_bind`), and the
  nested-ADT case, where the nested guard transports back across the
  substitution (`pending_of_map`). Discharging it needs the declared field type
  to mention only bound, non-empty lifetimes, which `TypeDecl.Consistent`
  provides and which the induction therefore threads.

  The `.mutBorrow` case instantiates the declaration's `τ_c ≤ τ_p` premise with
  `Subtype.substDecl`, using `LftCtx.killSet_kill_of_pending` below to see the
  target context `(Γ.killSet Alpha).kill (σ α)` as `Γ.killSet Alpha`.

  This module also proves the corresponding liveness statement,
  `TypeDecl.fieldTypes_allLive`, which the same use sites need.
-/
module

public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.BC.Proofs.Substitution

@[expose] public section

namespace BorrowCheck.BC

/-- Killing a lifetime that is already pending for `Alpha` does nothing: both
    `kill` and `killSet` only shrink `live` and `frozen`. -/
private theorem LftCtx.killSet_kill_of_pending (Γ : LftCtx) {Alpha : Finset Lifetime}
    {α : Option Lifetime} (hα : α = none ∨ LftMem α Alpha) :
    (Γ.killSet Alpha).kill α = Γ.killSet Alpha := by
  cases α with
  | none => rfl
  | some a =>
      have ha : a ∈ Alpha := by
        rcases hα with h | h
        · exact absurd h (by simp)
        · exact h
      simp only [LftCtx.kill, LftCtx.killSet, LftCtx.mk.injEq, and_true]
      have key : ∀ S : Set Lifetime,
          { b | (b ∈ S ∧ b ∉ Alpha) ∧ ¬ b = a } = { b | b ∈ S ∧ b ∉ Alpha } := by
        intro S
        ext b
        constructor
        · rintro ⟨⟨hb, hbA⟩, -⟩
          exact ⟨hb, hbA⟩
        · rintro ⟨hb, hbA⟩
          refine ⟨⟨hb, hbA⟩, ?_⟩
          rintro rfl
          exact hbA ha
      exact ⟨key Γ.live, key Γ.frozen⟩

/-- `LftSubstOk` transports along a weakening of the target context. -/
private theorem LftSubstOk.mono {T_d : TypeDecl} {αs : List (Option Lifetime)}
    {Γ_d Γ Γ' : LftCtx} (h : LftSubstOk T_d αs Γ_d Γ) (hΓ : Ctx.Le Γ Γ') :
    LftSubstOk T_d αs Γ_d Γ' :=
  ⟨fun hle => hΓ.lftLe (h.1 hle), fun hdead => hΓ.lftDead (h.2 hdead)⟩

/-- Membership form of `WfEndables`. -/
private theorem WfEndables.mem {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {τs : List Value}
    (h : WfEndables D Δ Γ T_d τs) {τ : Value} (hτ : τ ∈ τs) :
    WfEndable D Δ Γ T_d τ := by
  induction τs with
  | nil => simp at hτ
  | cons σ σs ih =>
      rcases List.mem_cons.mp hτ with rfl | hmem
      · exact h.1
      · exact ih h.2 hmem

/-- Discharging `AdtLftOk`'s guard. If a *substituted* lifetime is pending,
    then so is one of the lifetime arguments actually supplied to `T_d` --
    provided the pre-substitution lifetime is a non-empty bound lifetime. -/
private theorem guard_of_bind {T_d : TypeDecl} {αs : List (Option Lifetime)}
    {Alpha : Finset Lifetime} {β : Option Lifetime}
    (hlenα : T_d.lifetimes.length = αs.length)
    (hne : β ≠ none) (hb : ∀ a, β = some a → a ∈ T_d.boundLifetimes)
    (h : β.bind (T_d.lftArg αs) = none ∨ LftMem (β.bind (T_d.lftArg αs)) Alpha) :
    AdtLftPending Alpha αs := by
  cases hβ : β with
  | none => exact absurd hβ hne
  | some a =>
      subst hβ
      obtain ⟨i, hi, heq⟩ :=
        List.mem_iff_getElem.mp (TypeDecl.lftArg_mem (hb a rfl) hlenα)
      exact ⟨i, hi, heq ▸ (by simpa using h)⟩

/-- Transporting `adt_lft_pending` back across substitution: if a *substituted*
    argument list has something to end, so does the argument list supplied to
    `T_d`. -/
private theorem pending_of_map {T_d : TypeDecl} {αs βs : List (Option Lifetime)}
    {Alpha : Finset Lifetime}
    (hlenα : T_d.lifetimes.length = αs.length)
    (hne : ∀ β ∈ βs, β ≠ none)
    (hb : ∀ a : Lifetime, some a ∈ βs → a ∈ T_d.boundLifetimes)
    (h : AdtLftPending Alpha (βs.map (fun β => β.bind (T_d.lftArg αs)))) :
    AdtLftPending Alpha αs := by
  obtain ⟨i, hi, hpend⟩ := h
  rw [List.getElem_map] at hpend
  have hmem : βs[i]'(by simpa using hi) ∈ βs := List.getElem_mem _
  exact guard_of_bind hlenα (hne _ hmem) (fun a ha => hb a (ha ▸ hmem)) hpend

/-- The `adt_lft_ok` half of the ADT case: the declaration's own entailment of a
    nested ADT's constraints transports to the use site. -/
private theorem adtCase {D : DeclCtx} {Γ : LftCtx} {Alpha : Finset Lifetime}
    {T_d : TypeDecl} {αs : List (Option Lifetime)} {U : String} {U_d : TypeDecl}
    {βs : List (Option Lifetime)} {υs : List Value}
    (hlenα : T_d.lifetimes.length = αs.length)
    (hne : ∀ β ∈ βs, β ≠ none)
    (hb : ∀ a : Lifetime, some a ∈ βs → a ∈ T_d.boundLifetimes)
    (hsubst : AdtLftPending Alpha αs → LftSubstOk T_d αs T_d.lftCtx Γ)
    (hd : D.HasTypeDecl U U_d)
    (h : ∀ c ∈ U_d.lifetimeConstraints,
      LftLe T_d.lftCtx (U_d.lftArg βs c.shorter)
        (U_d.lftArg βs c.longer)) :
    AdtLftOk D Γ Alpha U (βs.map (fun β => β.bind (T_d.lftArg αs))) υs := by
  refine ⟨U_d, hd, ?_⟩
  intro hguard c hc
  replace hsubst := hsubst (pending_of_map hlenα hne hb hguard)
  have hbind : ∀ a : Lifetime,
      (U_d.lftArg βs a).bind (T_d.lftArg αs) =
        U_d.lftArg (βs.map (fun β => β.bind (T_d.lftArg αs))) a :=
    fun a => TypeDecl.lftArg_map (f := fun β => β.bind (T_d.lftArg αs)) rfl
  rw [← hbind, ← hbind]
  exact hsubst.1 (h c hc)

/-- The forgettability half of the ADT case: the declaration's own promise that
    a nested ADT's forget-constrained arguments are forgettable transports to the
    use site, in the killed context. -/
private theorem forgetCase {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Alpha : Finset Lifetime}
    {T_d : TypeDecl} {αs : List (Option Lifetime)} {ρs : List Value}
    {U_d : TypeDecl}
    {βs : List (Option Lifetime)} {υs : List Value}
    (hlenα : T_d.lifetimes.length = αs.length)
    (hne : ∀ β ∈ βs, β ≠ none)
    (hb : ∀ a : Lifetime, some a ∈ βs → a ∈ T_d.boundLifetimes)
    (hsubst : AdtLftPending Alpha αs →
      LftSubstOk T_d αs T_d.lftCtx (Γ.killSet Alpha))
    (hvars : AdtLftPending Alpha αs →
      ∀ (a : String) (b : Bool), TyVarForget T_d.tyVarCtx a b →
        Forgettable D Δ (Γ.killSet Alpha) ∅ b ((T_d.tyArg ρs a).getD (.var a)))
    (hok : ∀ {w : Value}, w ∈ υs → w.ArityOk D)
    (h : ∀ C, U_d.forget = some C →
      ∀ j (hj : j < υs.length) (inside_j : Bool),
        C.vars[j]? = some (some inside_j) →
        Forgettable D T_d.tyVarCtx T_d.lftCtx ∅ inside_j υs[j]) :
    AdtLftPending Alpha (βs.map (fun β => β.bind (T_d.lftArg αs))) →
      ∀ C, U_d.forget = some C →
        ∀ j (hj : j < (υs.map (Value.substDecl T_d αs ρs)).length) (inside_j : Bool),
          C.vars[j]? = some (some inside_j) →
          Forgettable D Δ (Γ.killSet Alpha) ∅ inside_j
            (υs.map (Value.substDecl T_d αs ρs))[j] := by
  intro hguard C hC j hj inside_j hvar
  have hj' : j < υs.length := by simpa using hj
  have hpending : AdtLftPending Alpha αs := pending_of_map hlenα hne hb hguard
  rw [List.getElem_map]
  exact Forgettable.substDecl_empty hD (h C hC j hj' inside_j hvar) _
    ⟨hsubst hpending, hvars hpending⟩ (hok (List.getElem_mem hj'))

/-- The selected-arguments half of the ADT case. -/
private theorem selCase {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ρs : List Value}
    {Δ_d : TyVarCtx} {Γ_d : LftCtx}
    {υs : List Value} {bs : List Bool}
    (ih : ∀ w ∈ υs, WfEndable D Δ_d Γ_d T_d w → w.ArityOk D →
      Value.Endable D Δ Γ Alpha (w.substDecl T_d αs ρs))
    (hsel : WfEndablesSel D Δ_d Γ_d T_d υs bs)
    (hok : ∀ {w : Value}, w ∈ υs → w.ArityOk D) :
    Values.EndableSel D Δ Γ Alpha (υs.map (Value.substDecl T_d αs ρs)) bs := by
  induction υs generalizing bs with
  | nil => trivial
  | cons w ws ihTail =>
      cases bs with
      | nil => trivial
      | cons b bs =>
          refine ⟨fun hb => ih w (by simp) (hsel.1 hb) (hok (by simp)), ?_⟩
          exact ihTail (fun σ hσ => ih σ (by simp [hσ])) hsel.2
            (fun hσ => hok (by simp [hσ]))

/-- **Endability is preserved by instantiating a declaration's binders.**

    The declaration-level input is `WfEndable` at `T_d`'s own contexts; the
    conclusion is `Value.Endable` at the use site. The premises mirror
    `TypeDecl.fieldTypes_forgettable`: `hcons` is the instantiated entailment
    that `AdtLftOk` provides, `hvars` is `SubstOk`'s forgettability obligation,
    and `hsel` is what the folded ADT's own endability gives for the type
    arguments its `end` clause selects.

    `hcons` and `hvars` both carry `AdtLftPending`'s guard, exactly as they are
    stated in `Value.Endable`'s ADT case. The guard is discharged inside the
    induction, at the two places these premises are used: the pending
    mutable-borrow case, where the borrow's own substituted lifetime witnesses
    it (`guard_of_bind`), and the nested-ADT case, where the nested guard
    transports back across the substitution (`pending_of_map`). -/
private theorem WfEndable.substDecl {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Alpha : Finset Lifetime} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {ρs : List Value}
    (hlenα : T_d.lifetimes.length = αs.length)
    (hcons : AdtLftPending Alpha αs →
      ∀ c ∈ T_d.lifetimeConstraints,
        LftLe Γ (T_d.lftArg αs c.shorter) (T_d.lftArg αs c.longer))
    (hvars : AdtLftPending Alpha αs →
      ∀ (a : String) (b : Bool), TyVarForget T_d.tyVarCtx a b →
        Forgettable D Δ (Γ.killSet Alpha) ∅ b ((T_d.tyArg ρs a).getD (.var a)))
    (hsel : ∀ a : String, T_d.tyVarEndable a →
      Value.Endable D Δ Γ Alpha ((T_d.tyArg ρs a).getD (.var a))) :
    ∀ {f : Value}, WfEndable D T_d.tyVarCtx T_d.lftCtx T_d f → f.ArityOk D →
      (∀ a ∈ f.allLifetimes, a ∈ T_d.boundLifetimes) → f.noEmptyLifetime →
      Value.Endable D Δ Γ Alpha (f.substDecl T_d αs ρs) := by
  intro f
  induction f using Value.induct with
  | lit => intro _ _ _ _; simp [Value.substDecl, Value.Endable]
  | var a =>
      intro hwf _ _ _
      simpa only [Value.substDecl] using hsel a hwf
  | tuple τs ih =>
      intro hwf hok hb hne
      simp only [Value.noEmptyLifetime] at hne
      simp only [Value.substDecl, Value.Endable]
      refine Values.EndableAll.of_mem (fun σ hmem => ?_)
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hmem
      refine ih w hw (WfEndables.mem hwf hw) (Values.ArityOk.mem hok hw) ?_ (hne w hw)
      exact fun a ha => hb a (by
        simpa only [Value.allLifetimes] using
          Values.mem_foldl_allLifetimes hw ha)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro hwf hok hb hne
      simp only [Value.noEmptyLifetime] at hne
      simp only [Value.substDecl, Value.Endable]
      have hbp : ∀ a ∈ τ_p.allLifetimes, a ∈ T_d.boundLifetimes := fun a ha =>
        hb a (by
          simp only [Value.allLifetimes]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ ha))
      have hbc : ∀ a ∈ τ_c.allLifetimes, a ∈ T_d.boundLifetimes := fun a ha =>
        hb a (by
          simp only [Value.allLifetimes]
          exact Finset.mem_union_right _ ha)
      refine ⟨fun hpending => ?_, ihc hwf.2 hok.2 hbc hne.2.2⟩
      -- the borrow is pending: replay the declared `τ_c ≤ τ_p`
      -- the borrow's own lifetime is one of the arguments, so the guard fires
      have hguard := guard_of_bind (Alpha := Alpha) hlenα hne.1
        (fun a ha => hb a (by
          simp only [Value.allLifetimes, ha]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))))
        hpending
      have hsubst : LftSubstOk T_d αs T_d.lftCtx Γ :=
        LftSubstOk.of_entailed (hcons hguard)
      refine Subtype.substDecl_empty (Δ := Δ) hD hwf.1 _
        ⟨?_, hvars hguard⟩
        hok.2 hok.1
      have hk := (hsubst.mono (Ctx.Le.killSet_self Γ Alpha)).kill α
      rwa [LftCtx.killSet_kill_of_pending Γ hpending] at hk
  | shrBorrow => intro _ _ _ _; simp [Value.substDecl, Value.Endable]
  | mutLoan α τ ih =>
      intro hwf hok hb hne
      simp only [Value.noEmptyLifetime] at hne
      simp only [Value.substDecl, Value.Endable]
      exact ih hwf hok (fun a ha => hb a (by
        simp only [Value.allLifetimes]
        exact Finset.mem_union_right _ ha)) hne.2
  | shrLoan α τ ih =>
      intro hwf hok hb hne
      simp only [Value.noEmptyLifetime] at hne
      simp only [Value.substDecl, Value.Endable]
      exact ih hwf hok (fun a ha => hb a (by
        simp only [Value.allLifetimes]
        exact Finset.mem_union_right _ ha)) hne.2
  | box τ ih =>
      intro hwf hok hb hne
      simp only [Value.noEmptyLifetime] at hne
      simp only [Value.substDecl, Value.Endable]
      exact ih hwf hok (fun a ha => hb a (by simpa [Value.allLifetimes] using ha)) hne
  | bot => intro _ _ _ _; simp [Value.substDecl, Value.Endable]
  | adt U βs υs ih =>
      intro hwf hok hb hne
      simp only [Value.noEmptyLifetime] at hne
      simp only [Value.substDecl, Value.Endable]
      have hbβ : ∀ a : Lifetime, some a ∈ βs → a ∈ T_d.boundLifetimes :=
        fun a ha => hb a (by
          simp only [Value.allLifetimes]
          exact Finset.mem_union_left _ (by
            simp only [List.mem_toFinset, List.mem_flatMap]
            exact ⟨some a, ha, by simp⟩))
      obtain ⟨U_d, hdU, hselW, hconsW, hforgetW⟩ := hwf
      obtain ⟨_, _, _, hokυ⟩ := hok
      refine ⟨adtCase hlenα hne.1 hbβ
          (fun hg => LftSubstOk.of_entailed (hcons hg)) hdU hconsW,
        U_d, hdU,
        selCase (fun w hw hwfw hokw =>
          ih w hw hwfw hokw (fun a ha => hb a (by
            simp only [Value.allLifetimes]
            exact Finset.mem_union_right _ (Values.mem_foldl_allLifetimes hw ha)))
            (hne.2 w hw))
          hselW (Values.ArityOk.mem hokυ),
        forgetCase hD hlenα hne.1 hbβ
          (fun hg => (LftSubstOk.of_entailed (hcons hg)).mono
            (Ctx.Le.killSet_self Γ Alpha))
          hvars (Values.ArityOk.mem hokυ) hforgetW⟩
  | cons U n βs υs ws ihυ ihw =>
      intro hwf hok hb hne
      simp only [Value.noEmptyLifetime] at hne
      simp only [Value.substDecl, Value.Endable]
      obtain ⟨_, _, _, _, hokws⟩ := hok
      refine Values.EndableAll.of_mem (fun σ hmem => ?_)
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hmem
      refine ihw w hw (WfEndables.mem hwf.2 hw) (Values.ArityOk.mem hokws hw) ?_
        (hne.2.2 w hw)
      exact fun a ha => hb a (by
        simp only [Value.allLifetimes]
        exact Finset.mem_union_right _ (Values.mem_foldl_allLifetimes hw ha))

/-- **Every instantiated field type of an endable folded ADT is endable.**

    This is the unfolding property the LLBCα simulation needs for
    `Subtype-Cons-Adt`: a constructor application related to a folded ADT gets
    its fields' endability from the ADT's.

    Its three non-trivial premises are exactly the three conjuncts of
    `Value.Endable`'s ADT case, so a use site that knows the folded ADT is
    endable supplies all of them: `hcons` is `AdtLftOk`, `hsel` is the
    `Values.EndableSel` conjunct read by name (`Values.EndableSel.tyArg`), and
    `hvars` is the forgettability conjunct read by name
    (`TyVarForget.tyArg`). `hcons` and `hvars` keep `AdtLftPending`'s guard,
    which is discharged inside the induction. -/
theorem TypeDecl.fieldTypes_endable {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Alpha : Finset Lifetime} {T : String}
    {T_d : TypeDecl} {αs : List (Option Lifetime)} {τs : List Value}
    (hd : D.HasTypeDecl T T_d)
    (hlenα : T_d.lifetimes.length = αs.length)
    (hcons : AdtLftOk D Γ Alpha T αs τs)
    (hvars : AdtLftPending Alpha αs →
      ∀ (a : String) (b : Bool), TyVarForget T_d.tyVarCtx a b →
        Forgettable D Δ (Γ.killSet Alpha) ∅ b
          ((T_d.tyArg τs a).getD (.var a)))
    (hsel : ∀ a : String, T_d.tyVarEndable a →
      Value.Endable D Δ Γ Alpha ((T_d.tyArg τs a).getD (.var a)))
    (n : Nat) {τ : Value} (hτ : τ ∈ T_d.fieldTypes n αs τs) :
    Value.Endable D Δ Γ Alpha τ := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hτ
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor] at hf ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hf; simp at hf
    | some Ctor => simpa using List.mem_of_getElem? hn
  have hcon := (hD.1 T T_d hd).1
  obtain ⟨T_dc, hdc, hcons'⟩ := hcons
  rw [hdc.unique hd] at hcons'
  exact WfEndable.substDecl hD hlenα hcons' hvars hsel
    ((hD.1 T T_d hd).2.2.2.2.2 _ hctor f hf)
    (hD.ctor_arityOk hd n hf)
    (fun a ha => (hcon.1 _ hctor f hf).1 ha)
    (hcon.2.1 _ hctor f hf)

/-- The positional forget-clause condition of `Value.Endable`'s ADT case in the
    named form `WfEndable.substDecl`'s `hvars` premise expects. -/
theorem TyVarForget.tyArg {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {T_d : TypeDecl} {τs : List Value}
    (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    (hlenτ : T_d.typeVars.length = τs.length)
    (h : ∀ C, T_d.forget = some C →
      ∀ j (hj : j < τs.length) (inside_j : Bool),
        C.vars[j]? = some (some inside_j) → Forgettable D Δ Γ Α inside_j τs[j])
    {a : String} {b : Bool} (hb : TyVarForget T_d.tyVarCtx a b) :
    Forgettable D Δ Γ Α b ((T_d.tyArg τs a).getD (.var a)) := by
  simp only [TyVarForget, TypeDecl.tyVarCtx, Set.mem_ofPred_eq] at hb
  rcases hb with ⟨i, hi, C, _, hmove⟩ | ⟨i, hi, C, inside, hforget, hvar, heq⟩
  · exact absurd hmove.2 (by simp)
  · simp only [TyVarConstraint.mk.injEq, TyVarCapability.forget.injEq] at heq
    obtain ⟨hname, hinside⟩ := heq
    subst hname
    subst hinside
    rw [TypeDecl.tyArg_getElem hnd hi,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact h C hforget i (by omega) b hvar

/-- Positional `Values.EndableSel` in the named form `WfEndable.substDecl`'s
    `hsel` premise expects. -/
theorem Values.EndableSel.tyArg {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime} {T_d : TypeDecl} {τs : List Value}
    (h : Values.EndableSel D Δ Γ Alpha τs T_d.«end») {a : String}
    (ha : T_d.tyVarEndable a) :
    Value.Endable D Δ Γ Alpha ((T_d.tyArg τs a).getD (.var a)) := by
  simp only [TypeDecl.tyVarEndable, TypeDecl.tyArg] at ha ⊢
  split at ha
  · rename_i i _
    by_cases hi : i < τs.length
    · rw [List.getElem?_eq_getElem hi]
      exact h.get i hi ha
    · rw [List.getElem?_eq_none (by omega)]
      trivial
  · exact ha.elim

/-! ### Liveness of instantiated field types -/

private theorem Values.AllValidLifetimes.of_mem {Γ : LftCtx} {τs : List Value}
    (h : ∀ τ ∈ τs, Value.AllValidLifetimes Γ τ) : Values.AllValidLifetimes Γ τs := by
  induction τs with
  | nil => trivial
  | cons τ τs ih => exact ⟨h τ (by simp), ih (fun w hw => h w (by simp [hw]))⟩

private theorem Values.AllValidLifetimes.mem {Γ : LftCtx} {τs : List Value}
    (h : Values.AllValidLifetimes Γ τs) {τ : Value} (hτ : τ ∈ τs) : Value.AllValidLifetimes Γ τ := by
  induction τs with
  | nil => simp at hτ
  | cons w ws ih =>
      rcases List.mem_cons.mp hτ with rfl | hmem
      · exact h.1
      · exact ih h.2 hmem

/-- `Value.AllValidLifetimes` implies liveness of every lifetime the value mentions. -/
private theorem Value.lifetimes_allLive {Γ : LftCtx} :
    ∀ {τ : Value}, Value.AllValidLifetimes Γ τ → ∀ α ∈ τ.lifetimes, LftLive Γ α := by
  have hopt : ∀ {a : Option Lifetime}, LftLiveOpt Γ a →
      ∀ α ∈ a.toList.toFinset, LftLive Γ α := by
    rintro (_ | a) h α hα
    · simp at hα
    · rw [show α = a by simpa using hα]; exact h
  have hlist : ∀ {a : List (Option Lifetime)}, (∀ β ∈ a, LftLiveOpt Γ β) →
      ∀ α ∈ (a.flatMap Option.toList).toFinset, LftLive Γ α := by
    intro a h α hα
    simp only [List.mem_toFinset, List.mem_flatMap] at hα
    obtain ⟨β, hβ, hαβ⟩ := hα
    exact hopt (h β hβ) α (by simpa using hαβ)
  intro τ
  induction τ using Value.induct with
  | lit | var | bot => intro _ α hα; simp [Value.lifetimes] at hα
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      intro h a ha
      simp only [Value.lifetimes, Finset.mem_union] at ha
      exact ha.elim (hopt h.1 a) (ih h.2 a)
  | box τ ih => intro h a ha; exact ih h a (by simpa [Value.lifetimes] using ha)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h a ha
      simp only [Value.lifetimes, Finset.mem_union] at ha
      rcases ha with (ha | ha) | ha
      · exact hopt h.1 a ha
      · exact ihp h.2.1 a ha
      · exact ihc h.2.2 a ha
  | tuple τs ih =>
      intro h a ha
      simp only [Value.lifetimes] at ha
      rcases Values.mem_foldl_lifetimes_iff.mp ha with ha | ⟨w, hw, haw⟩
      · simp at ha
      · exact ih w hw (Values.AllValidLifetimes.mem h hw) a haw
  | adt U βs τs ih =>
      intro h a ha
      simp only [Value.lifetimes, Finset.mem_union] at ha
      rcases ha with ha | ha
      · exact hlist h.1 a ha
      · rcases Values.mem_foldl_lifetimes_iff.mp ha with ha | ⟨w, hw, haw⟩
        · simp at ha
        · exact ih w hw (Values.AllValidLifetimes.mem h.2 hw) a haw
  | cons U n βs τs υs ihτ ihυ =>
      intro h a ha
      simp only [Value.lifetimes, Finset.mem_union] at ha
      rcases ha with (ha | ha) | ha
      · exact hlist h.1 a ha
      · rcases Values.mem_foldl_lifetimes_iff.mp ha with ha | ⟨w, hw, haw⟩
        · simp at ha
        · exact ihτ w hw (Values.AllValidLifetimes.mem h.2.1 hw) a haw
      · rcases Values.mem_foldl_lifetimes_iff.mp ha with ha | ⟨w, hw, haw⟩
        · simp at ha
        · exact ihυ w hw (Values.AllValidLifetimes.mem h.2.2 hw) a haw

/-- `Value.AllValidLifetimes` is exactly liveness of every lifetime the value mentions. -/
private theorem Value.allLive_of_lifetimes {Γ : LftCtx} :
    ∀ τ : Value, (∀ α ∈ τ.lifetimes, LftLive Γ α) → Value.AllValidLifetimes Γ τ := by
  have hopt : ∀ {a : Option Lifetime},
      (∀ α ∈ a.toList.toFinset, LftLive Γ α) → LftLiveOpt Γ a := by
    rintro (_ | a) h
    · trivial
    · exact h a (by simp)
  have hlist : ∀ {a : List (Option Lifetime)},
      (∀ α ∈ (a.flatMap Option.toList).toFinset, LftLive Γ α) →
        ∀ β ∈ a, LftLiveOpt Γ β := by
    intro a h β hβ
    refine hopt (fun α hα => h α ?_)
    simp only [List.mem_toFinset, List.mem_flatMap]
    exact ⟨β, hβ, by simpa using hα⟩
  intro τ
  induction τ using Value.induct with
  | lit => intro _; trivial
  | var => intro _; trivial
  | bot => intro _; trivial
  | shrBorrow α τ ih =>
      intro h
      exact ⟨hopt (fun a ha => h a (by
              simp only [Value.lifetimes]; exact Finset.mem_union_left _ ha)),
        ih (fun a ha => h a (by
              simp only [Value.lifetimes]; exact Finset.mem_union_right _ ha))⟩
  | mutLoan α τ ih =>
      intro h
      exact ⟨hopt (fun a ha => h a (by
              simp only [Value.lifetimes]; exact Finset.mem_union_left _ ha)),
        ih (fun a ha => h a (by
              simp only [Value.lifetimes]; exact Finset.mem_union_right _ ha))⟩
  | shrLoan α τ ih =>
      intro h
      exact ⟨hopt (fun a ha => h a (by
              simp only [Value.lifetimes]; exact Finset.mem_union_left _ ha)),
        ih (fun a ha => h a (by
              simp only [Value.lifetimes]; exact Finset.mem_union_right _ ha))⟩
  | box τ ih => intro h; exact ih (fun a ha => h a (by simpa [Value.lifetimes] using ha))
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h
      refine ⟨hopt (fun a ha => h a (by
          simp only [Value.lifetimes]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ ha))), ?_, ?_⟩
      · exact ihp (fun a ha => h a (by
          simp only [Value.lifetimes]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ ha)))
      · exact ihc (fun a ha => h a (by
          simp only [Value.lifetimes]; exact Finset.mem_union_right _ ha))
  | tuple τs ih =>
      intro h
      refine Values.AllValidLifetimes.of_mem (fun w hw => ih w hw (fun a ha => h a ?_))
      simpa only [Value.lifetimes] using Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨_, hw, ha⟩)
  | adt U βs τs ih =>
      intro h
      refine ⟨hlist (fun a ha => h a (by
          simp only [Value.lifetimes]; exact Finset.mem_union_left _ ha)), ?_⟩
      refine Values.AllValidLifetimes.of_mem (fun w hw => ih w hw (fun a ha => h a ?_))
      simp only [Value.lifetimes]
      exact Finset.mem_union_right _ (Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨_, hw, ha⟩))
  | cons U n βs τs υs ihτ ihυ =>
      intro h
      refine ⟨hlist (fun a ha => h a (by
          simp only [Value.lifetimes]
          exact Finset.mem_union_left _ (Finset.mem_union_left _ ha))), ?_, ?_⟩
      · refine Values.AllValidLifetimes.of_mem (fun w hw => ihτ w hw (fun a ha => h a ?_))
        simp only [Value.lifetimes]
        exact Finset.mem_union_left _
          (Finset.mem_union_right _ (Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨_, hw, ha⟩)))
      · refine Values.AllValidLifetimes.of_mem (fun w hw => ihυ w hw (fun a ha => h a ?_))
        simp only [Value.lifetimes]
        exact Finset.mem_union_right _ (Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨_, hw, ha⟩))

/-- **Every instantiated field type of a live folded ADT is live.**

    A declared field type mentions only the declaration's own binders, so after
    substitution it can only mention lifetimes coming from the ADT's lifetime
    arguments or from its type arguments -- all of which are live. -/
theorem TypeDecl.fieldTypes_allLive {Γ : LftCtx} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hαs : ∀ α ∈ αs, LftLiveOpt Γ α) (hτs : Values.AllValidLifetimes Γ τs)
    (n : Nat) {τ : Value} (hτ : τ ∈ T_d.fieldTypes n αs τs) :
    Value.AllValidLifetimes Γ τ := by
  obtain ⟨f, _, rfl⟩ := List.mem_map.mp hτ
  refine Value.allLive_of_lifetimes _ (fun α hα => ?_)
  rcases Value.mem_substDecl_lifetimes _ hα with hmem | ⟨v, hv, hvα⟩
  · exact hαs _ hmem
  · exact Value.lifetimes_allLive (Values.AllValidLifetimes.mem hτs hv) α hvα

end BorrowCheck.BC

end
