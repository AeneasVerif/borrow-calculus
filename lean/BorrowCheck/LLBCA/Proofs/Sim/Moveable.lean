import BorrowCheck.LLBCA.Proofs.Sim.Place
import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC

/-! # Moveability of LLBC^α values

Since `Value.isMoveable` reads a type variable value through the concrete value it
carries, LLBC^α moveability is a purely structural property: it holds exactly when
every loan sits behind a borrow or a box, or carries the empty lifetime.  Two
consequences of that reading are proved here:

* `Forgettable.isMoveable` — in LLBC^α, forgettability implies moveability.  This
  fails in BC, where `Forgettable-Adt` only consults the declaration's forget
  clause while `Value.isMoveable` consults its (possibly absent) move clause;
  `Forgettable-Adt` in LLBC^α recurses into the field *values* instead.
* `hasType_isMoveable` — subtyping reflects moveability at the LLBC^α level.
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftLiveOpt LftDead)

/-- A BC mutable loan that is forgettable outside a mutable borrow has a dead lifetime. -/
private theorem bcForgettable_mutLoan_dead {Δ : TyVarCtx} {Γ : LftCtx}
    {α : Option Lifetime} {τ : BC.Value}
    (h : BC.Forgettable D Δ.toBC Γ false (.mutLoan α τ)) :
    LftDead Γ α := by
  cases h with
  | mutLoan hv _ hd =>
      injection hv with hα _
      subst hα
      rcases hd with hin | hdead
      · simp at hin
      · exact hdead
  | var hv _ _ => simp at hv
  | box hv _ => simp at hv
  | tuple hv _ => simp at hv
  | lit hv => simp at hv
  | mutBorrow hv _ _ => simp at hv
  | mutBorrowEndable hv _ => simp at hv
  | shrBorrow hv => simp at hv
  | shrLoan hv _ _ => simp at hv
  | adt hv _ _ _ _ _ _ => simp at hv
  | cons hv _ _ _ _ _ => simp at hv
  | struct hv _ _ _ _ _ => simp at hv
  | bot hv => simp at hv

/-- A BC shared loan that is forgettable outside a mutable borrow has a dead lifetime. -/
private theorem bcForgettable_shrLoan_dead {Δ : TyVarCtx} {Γ : LftCtx}
    {α : Option Lifetime} {τ : BC.Value}
    (h : BC.Forgettable D Δ.toBC Γ false (.shrLoan α τ)) :
    LftDead Γ α := by
  cases h with
  | shrLoan hv _ hd =>
      injection hv with hα _
      subst hα
      rcases hd with hin | hdead
      · simp at hin
      · exact hdead
  | var hv _ _ => simp at hv
  | box hv _ => simp at hv
  | tuple hv _ => simp at hv
  | lit hv => simp at hv
  | mutBorrow hv _ _ => simp at hv
  | mutBorrowEndable hv _ => simp at hv
  | shrBorrow hv => simp at hv
  | mutLoan hv _ _ => simp at hv
  | adt hv _ _ _ _ _ _ => simp at hv
  | cons hv _ _ _ _ _ => simp at hv
  | struct hv _ _ _ _ _ => simp at hv
  | bot hv => simp at hv

/-- An optional lifetime that is both dead and valid is the empty lifetime. -/
private theorem lft_eq_none_of_dead {Γ : LftCtx} (hΓ : LftCtxWellFormed Γ)
    {α : Option Lifetime} (hdead : LftDead Γ α) (hlive : LftLiveOpt Γ α) :
    α = none := by
  cases α with
  | none => rfl
  | some a => exact absurd hlive (hΓ.not_live_of_dead hdead)

/-- **In LLBC^α, forgettability implies moveability.**

    Outside a mutable borrow, a forgettable value has no reachable loan with a
    non-empty lifetime: `Forgettable-MutableLoan` and its siblings force the
    lifetime dead, and `Value.AllValidLifetimes` forces it live, so it must be
    the empty lifetime.  Unlike its BC counterpart the LLBC^α judgement recurses
    into the field values of an ADT and, through `Value.WellFormed`, into the
    concrete value carried by a type variable, which is exactly what
    `Value.isMoveable` inspects. -/
theorem Forgettable.isMoveable {Δ : TyVarCtx} {Γ : LftCtx} {v : Value}
    (hΓ : LftCtxWellFormed Γ)
    (hwf : v.WellFormed D Δ Γ)
    (hal : Value.AllValidLifetimes Γ v)
    (h : Forgettable D Δ Γ false v) :
    v.isMoveable Δ := by
  have key : ∀ n, ∀ {v : Value}, sizeOf v < n →
      v.WellFormed D Δ Γ → Value.AllValidLifetimes Γ v →
      Forgettable D Δ Γ false v → v.isMoveable Δ := by
    intro n
    induction n with
    | zero => intro v hsize; omega
    | succ n ih =>
        intro v hsize hwf hal h
        cases h with
        | var hv htyvar himp =>
            rename_i inside' v_inner name
            subst hv
            have hinside' : inside' = false := by
              cases inside' with
              | false => rfl
              | true => exact absurd (himp rfl) (by simp)
            subst hinside'
            obtain ⟨_, _, hwfInner, _, _, _, hforget⟩ := hwf
            simp only [Value.isMoveable]
            simp only [Value.var.sizeOf_spec] at hsize
            exact ih (by omega) hwfInner hal (hforget false htyvar)
        | lit hv =>
            subst hv
            simp only [Value.isMoveable]
        | tuple hv hfields =>
            subst hv
            simp only [Value.isMoveable]
            intro w hw
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
            have hmem := List.sizeOf_lt_of_mem hw
            simp only [Value.tuple.sizeOf_spec] at hsize
            exact ih (by omega) (Values.WellFormed.get hwf i hi)
              (Values.AllValidLifetimes.get hal i hi) (hfields i hi)
        | mutBorrow hv _ _ _ =>
            subst hv
            simp only [Value.isMoveable]
        | mutBorrowEndable hv _ _ =>
            subst hv
            simp only [Value.isMoveable]
        | deadMutBorrow hv _ =>
            subst hv
            simp only [Value.isMoveable]
        | shrBorrow hv =>
            subst hv
            simp only [Value.isMoveable]
        | deadShrBorrow hv =>
            subst hv
            simp only [Value.isMoveable]
        | box hv _ =>
            subst hv
            simp only [Value.isMoveable]
        | bot hv =>
            subst hv
            simp only [Value.isMoveable]
        | mutLoan hv hbc =>
            subst hv
            exact absurd hal.2.1
              (hΓ.not_live_of_dead (bcForgettable_mutLoan_dead hbc))
        | virtualMutLoan hv hbc _ =>
            subst hv
            exact absurd hal.2.1
              (hΓ.not_live_of_dead (bcForgettable_mutLoan_dead hbc))
        | fakeMutLoan hv hd hinner =>
            subst hv
            simp only [Value.isMoveable]
            simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
            refine ⟨?_, ih (by omega) hwf hal.2 hinner⟩
            rcases hd with hin | hdead
            · simp at hin
            · exact lft_eq_none_of_dead hΓ hdead hal.1
        | shrLoan hv hd hinner =>
            subst hv
            simp only [Value.isMoveable]
            simp only [Value.shrLoan.sizeOf_spec] at hsize
            refine ⟨?_, ih (by omega) hwf hal.2 hinner⟩
            rcases hd with hin | hdead
            · simp at hin
            · exact lft_eq_none_of_dead hΓ hdead hal.1
        | adt hv _ _ _ _ _ _ hfields =>
            subst hv
            simp only [Value.isMoveable]
            intro w hw
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
            have hmem := List.sizeOf_lt_of_mem hw
            simp only [Value.adt.sizeOf_spec] at hsize
            exact ih (by omega) (Values.WellFormed.get hwf.2.1 i hi)
              (Values.AllValidLifetimes.get hal.2.2.2.2 i hi) (hfields i hi)
  exact key (sizeOf v + 1) (Nat.lt_succ_self _) hwf hal h

/-! ### Inversion of `ToBC` at a folded ADT -/

theorem toBC_adt_inv {v : Value} {T : String} {βs : List (Option Lifetime)}
    {τs' : List BC.Value} (h : ToBC v (.adt T βs τs')) :
    ∃ (n? : Option Nat) (αs : List (Option Lifetime)) (τs : List BC.Value)
      (vs : List Value),
      v = .adt T n? false αs τs βs τs' vs := by
  cases h with
  | adt hv hτ =>
      injection hτ with hT hβ hτ'
      subst hT
      subst hβ
      subst hτ'
      exact ⟨_, _, _, _, hv⟩
  | var _ hτ => simp at hτ
  | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
  | tuple _ hτ _ _ => simp at hτ
  | box _ _ hτ => simp at hτ
  | mutLoan _ hτ => simp at hτ
  | mutBorrow _ _ hτ => simp at hτ
  | deadMutBorrow _ hτ => simp at hτ
  | virtualMutLoan _ hτ => simp at hτ
  | fakeMutLoan _ _ hτ => simp at hτ
  | shrLoan _ _ hτ => simp at hτ
  | shrBorrow _ hτ => simp at hτ
  | deadShrBorrow _ hτ => simp at hτ
  | bot _ hτ => simp at hτ
  | cons _ _ _ hτ => simp at hτ

/-! ### Moveability of the declared field types of a moveable folded ADT -/

private theorem isMoveableSel_get {Δ : BC.TyVarCtx} :
    ∀ {τs : List BC.Value} {C : List Bool} {j : Nat},
      BC.Values.isMoveableSel D Δ τs C → C[j]? = some true →
      ∀ (hj : j < τs.length), τs[j].isMoveable D Δ := by
  intro τs
  induction τs with
  | nil => intro C j _ _ hj; simp at hj
  | cons τ τs ih =>
      intro C j hsel hC hj
      cases C with
      | nil => simp at hC
      | cons b bs =>
          cases j with
          | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hC
              subst hC
              simpa using hsel.1 rfl
          | succ j =>
              simp only [List.getElem?_cons_succ] at hC
              simpa using ih hsel.2 hC (by simpa using hj)

private theorem getElem_name_inj {T_d : BC.TypeDecl}
    (hnodup : (T_d.typeVars.map BC.TyVarBinder.name).Nodup)
    {i j : Nat} (hi : i < T_d.typeVars.length) (hj : j < T_d.typeVars.length)
    (hname : (T_d.typeVars[i]).name = (T_d.typeVars[j]).name) : i = j := by
  have hi' : i < (T_d.typeVars.map BC.TyVarBinder.name).length := by simpa using hi
  have hj' : j < (T_d.typeVars.map BC.TyVarBinder.name).length := by simpa using hj
  have hmap : (T_d.typeVars.map BC.TyVarBinder.name)[i] =
      (T_d.typeVars.map BC.TyVarBinder.name)[j] := by
    simpa using hname
  exact hnodup.getElem_inj_iff.mp hmap

/-- Every declared field type of a moveable folded ADT is moveable.

    This is the value-level counterpart of `TypeDecl.WfMoveable`: the declaration's
    move clause makes each declared field moveable under the declaration's own type
    variable context, and the clause-selected arguments are moveable by assumption,
    so `Value.isMoveable_substDecl` transports the property to the instantiation. -/
private theorem fieldTypes_isMoveable (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {T : String} {αs : List (Option Lifetime)} {τs : List BC.Value}
    (hmem : D.Mem T)
    (hlen : τs.length = (D.lookup T).typeVars.length)
    (hmv : BC.Value.isMoveable D Δ (.adt T αs τs))
    (n : Nat) {σ : BC.Value} (hσ : σ ∈ (D.lookup T).fieldTypes n αs τs) :
    σ.isMoveable D Δ := by
  obtain ⟨C, hmove, hsel⟩ := hmv
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hσ
  have hwfT := hD T hmem
  have hctor : (D.lookup T).ctor n ∈ (D.lookup T).constructors := by
    simp only [BC.TypeDecl.ctor] at hf ⊢
    cases hn : (D.lookup T).constructors[n]? with
    | none => rw [hn] at hf; simp at hf
    | some Ctor => simpa using List.mem_of_getElem? hn
  have hdecl : f.isMoveable D (D.lookup T).tyVarCtx :=
    hwfT.2.2.2.1 C hmove _ hctor f hf
  refine BC.Value.isMoveable_substDecl hlen ?_ f hdecl
  intro j hj hjmove hj'
  simp only [BC.TyVarMove, BC.TypeDecl.tyVarCtx, Set.mem_setOf_eq] at hjmove
  rcases hjmove with ⟨i, hi, C', hmove', hC', heq⟩ | ⟨_, _, _, _, _, _, heq⟩
  · injection heq with hname _
    rw [hmove] at hmove'
    injection hmove' with hCC
    subst hCC
    have hij : i = j := getElem_name_inj hwfT.1.2.2.2.2.1 hi hj hname.symm
    subst hij
    exact isMoveableSel_get hsel hC' hj'
  · injection heq with _ hc
    simp at hc

private theorem values_isMoveable_get {Δ : BC.TyVarCtx} :
    ∀ {τs : List BC.Value} {i : Nat}, BC.Values.isMoveable D Δ τs →
      ∀ (hi : i < τs.length), τs[i].isMoveable D Δ := by
  intro τs
  induction τs with
  | nil => intro i _ hi; simp at hi
  | cons τ τs ih =>
      intro i h hi
      cases i with
      | zero => simpa using h.1
      | succ i => simpa using ih h.2 (by simpa using hi)

/-- The declared field types and the field typing recorded by `Value.WellFormed` for a
    folded ADT value. -/
private theorem foldedAdt_fields {Δ : TyVarCtx} {Γ : LftCtx}
    {T : String} {n? : Option Nat} {αs βs : List (Option Lifetime)}
    {τs τs' : List BC.Value} {vs : List Value}
    (hwf : Value.WellFormed D Δ Γ (.adt T n? false αs τs βs τs' vs)) :
    ∃ n, D.Mem T ∧ τs'.length = (D.lookup T).typeVars.length ∧
      n < (D.lookup T).constructors.length ∧
      vs.length = ((D.lookup T).fieldTypes n βs τs').length ∧
      ∀ k (hk : k < vs.length)
        (hk' : k < ((D.lookup T).fieldTypes n βs τs').length),
        HasType D Δ Γ vs[k] ((D.lookup T).fieldTypes n βs τs')[k] := by
  obtain ⟨⟨hmem, _, hlenτ, _, n, _, hn, hfields⟩, _⟩ := hwf
  obtain ⟨hlen, _, hty⟩ := hfields _ rfl
  exact ⟨n, hmem, hlenτ, hn, hlen, fun k hk hk' => hty rfl k hk hk'⟩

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
            obtain ⟨C, hmove, hsel⟩ := h
            exact ⟨C, hmove,
              selKey τs C (by simp only [BC.Value.adt.sizeOf_spec] at hs; omega) hsel⟩
        | cons T n αs τs υs =>
            simp only [BC.Value.isMoveable] at h ⊢
            exact listKey υs (by simp only [BC.Value.cons.sizeOf_spec] at hs; omega) h
        | bot _ => simp only [BC.Value.isMoveable]
  intro τ h
  exact key (sizeOf τ + 1) (Nat.lt_succ_self _) h

/-- The `Move` constraints of `Δ` agree with the concretizations: this is the
    `tyVarsMove` field of `Env.WellFormed`, which is where the moveability lemmas
    below read the concrete meaning of `Δ ⊢ a : Move`. -/
abbrev TyVarsMoveAgree (D : BC.DeclCtx) (Δ : TyVarCtx) : Prop :=
  ∀ {name : String}, TyVarMove Δ name →
    ∃ τ, Δ.types name = some τ ∧ τ.isMoveable D BC.TyVarCtx.empty

/-- **Subtyping reflects moveability in LLBC^α.**

    If an LLBC^α value converts to a BC type below a moveable type, then the value
    itself is moveable.  The BC statement is false — `Subtype-Bot` places every
    forgettable type below `⊥⟨τ_b⟩`, which is moveable — but in LLBC^α
    `Forgettable.isMoveable` closes exactly that gap. -/
theorem hasType_isMoveable {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {μ τ : BC.Value}
    (hD : D.WellFormed) (hΓ : LftCtxWellFormed Γ) (htyMove : TyVarsMoveAgree D Δ)
    (hwf : v.WellFormed D Δ Γ) (hal : Value.AllValidLifetimes Γ v)
    (hto : ToBC v μ) (hsub : BC.Subtype D Δ.toBC Γ μ τ)
    (hmv : τ.isMoveable D Δ.toBC) :
    v.isMoveable Δ := by
  have key : ∀ nv nτ, ∀ {v : Value} {μ τ : BC.Value},
      sizeOf v < nv → sizeOf τ < nτ →
      v.WellFormed D Δ Γ → Value.AllValidLifetimes Γ v →
      ToBC v μ → BC.Subtype D Δ.toBC Γ μ τ → τ.isMoveable D Δ.toBC →
      v.isMoveable Δ := by
    intro nv
    induction nv with
    | zero => intro _ v _ _ hsv; omega
    | succ nv ihv =>
        intro nτ
        induction nτ with
        | zero => intro v _ _ _ hsτ; omega
        | succ nτ ihτ =>
            intro v μ τ hsv hsτ hwf hal hto hsub hmv
            cases hsub with
            | refl he =>
                subst he
                cases hto with
                | lit hv _ =>
                    subst hv
                    simp only [Value.isMoveable]
                | mutBorrow hv _ _ =>
                    subst hv
                    simp only [Value.isMoveable]
                | deadMutBorrow hv _ =>
                    subst hv
                    simp only [Value.isMoveable]
                | shrBorrow hv _ =>
                    subst hv
                    simp only [Value.isMoveable]
                | deadShrBorrow hv _ =>
                    subst hv
                    simp only [Value.isMoveable]
                | box hv _ _ =>
                    subst hv
                    simp only [Value.isMoveable]
                | bot hv _ =>
                    subst hv
                    simp only [Value.isMoveable]
                | mutLoan hv hτ =>
                    subst hv
                    subst hτ
                    simp only [BC.Value.isMoveable] at hmv
                    exact absurd hmv.1 (by simp)
                | virtualMutLoan hv hτ =>
                    subst hv
                    subst hτ
                    simp only [BC.Value.isMoveable] at hmv
                    exact absurd hmv.1 (by simp)
                | var hv hτ =>
                    subst hv
                    subst hτ
                    simp only [BC.Value.isMoveable] at hmv
                    obtain ⟨τ_c, hlookup, hwfInner, htype, _, _, _⟩ := hwf
                    obtain ⟨τ_c', hlookup', hmvτ⟩ := htyMove hmv
                    have hτeq : τ_c' = τ_c :=
                      Option.some.inj (hlookup'.symm.trans hlookup)
                    subst hτeq
                    obtain ⟨μk, htok, hsubk⟩ := htype
                    simp only [Value.isMoveable]
                    simp only [Value.var.sizeOf_spec] at hsv
                    exact ihv (sizeOf _ + 1) (by omega) (Nat.lt_succ_self _)
                      hwfInner hal htok hsubk
                      (bcIsMoveable_mono
                        (Δ := BC.TyVarCtx.empty) (by
                          intro c hc
                          simp only [BC.TyVarCtx.empty] at hc
                          exact absurd hc (by simp)) hmvτ)
                | fakeMutLoan hv htoi hτ =>
                    subst hv
                    subst hτ
                    simp only [BC.Value.isMoveable] at hmv
                    simp only [Value.isMoveable]
                    simp only [Value.fakeMutLoan.sizeOf_spec] at hsv
                    exact ⟨hmv.1, ihv (sizeOf _ + 1) (by omega) (Nat.lt_succ_self _)
                      hwf hal.2 htoi (.refl rfl) hmv.2⟩
                | shrLoan hv htoi hτ =>
                    subst hv
                    subst hτ
                    simp only [BC.Value.isMoveable] at hmv
                    simp only [Value.isMoveable]
                    simp only [Value.shrLoan.sizeOf_spec] at hsv
                    exact ⟨hmv.1, ihv (sizeOf _ + 1) (by omega) (Nat.lt_succ_self _)
                      hwf hal.2 htoi (.refl rfl) hmv.2⟩
                | tuple hv hτ hlen htos =>
                    subst hv
                    subst hτ
                    simp only [BC.Value.isMoveable] at hmv
                    simp only [Value.isMoveable]
                    intro w hw
                    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
                    have hmem := List.sizeOf_lt_of_mem hw
                    simp only [Value.tuple.sizeOf_spec] at hsv
                    exact ihv (sizeOf _ + 1) (by omega) (Nat.lt_succ_self _)
                      (Values.WellFormed.get hwf i hi)
                      (Values.AllValidLifetimes.get hal i hi)
                      (htos i hi) (.refl rfl)
                      (values_isMoveable_get hmv (by omega))
                | cons hv hlen htos hτ =>
                    subst hv
                    subst hτ
                    simp only [BC.Value.isMoveable] at hmv
                    simp only [Value.isMoveable]
                    intro w hw
                    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
                    have hmem := List.sizeOf_lt_of_mem hw
                    simp only [Value.adt.sizeOf_spec] at hsv
                    exact ihv (sizeOf _ + 1) (by omega) (Nat.lt_succ_self _)
                      (Values.WellFormed.get hwf.2.1 k hk)
                      (Values.AllValidLifetimes.get hal.2.2.2.2 k hk)
                      (htos k hk) (.refl rfl)
                      (values_isMoveable_get hmv (by omega))
                | adt hv hτ =>
                    subst hv
                    subst hτ
                    obtain ⟨n, hmem, hlenτ, _, hlenvs, hty⟩ := foldedAdt_fields hwf
                    simp only [Value.isMoveable]
                    intro w hw
                    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
                    have hmemsize := List.sizeOf_lt_of_mem hw
                    simp only [Value.adt.sizeOf_spec] at hsv
                    obtain ⟨μk, htok, hsubk⟩ := hty k hk (by omega)
                    exact ihv (sizeOf _ + 1) (by omega) (Nat.lt_succ_self _)
                      (Values.WellFormed.get hwf.2.1 k hk)
                      (Values.AllValidLifetimes.get hal.2.2.2.2 k hk)
                      htok hsubk
                      (fieldTypes_isMoveable hD hmem hlenτ hmv n
                        (List.getElem_mem (by omega)))
            | mutBorrow hv0 _ _ _ _ =>
                subst hv0
                rcases toBC_mutBorrow_inv hto with
                  ⟨_, _, _, rfl, _⟩ | ⟨_, rfl⟩
                · simp only [Value.isMoveable]
                · simp only [Value.isMoveable]
            | shrBorrow hv0 _ _ _ =>
                subst hv0
                rcases toBC_shrBorrow_inv hto with ⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩
                · simp only [Value.isMoveable]
                · simp only [Value.isMoveable]
            | box hv0 _ _ =>
                subst hv0
                obtain ⟨_, rfl, _⟩ := toBC_box_inv hto
                simp only [Value.isMoveable]
            | bot hv0 _ hforget _ =>
                subst hv0
                exact Forgettable.isMoveable hΓ hwf hal
                  (Forgettable.of_toBC hD hwf hto hforget)
            | mutBorrowDeadRight _ _ hforget _ _ =>
                exact Forgettable.isMoveable hΓ hwf hal
                  (Forgettable.of_toBC hD hwf hto hforget)
            | shrBorrowDeadRight _ _ hforget _ =>
                exact Forgettable.isMoveable hΓ hwf hal
                  (Forgettable.of_toBC hD hwf hto hforget)
            | tuple hv0 hv1 hlen hsubs =>
                subst hv0
                subst hv1
                obtain ⟨vs, rfl, hlenvs, htos⟩ := toBC_tuple_inv hto
                simp only [BC.Value.isMoveable] at hmv
                simp only [Value.isMoveable]
                intro w hw
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
                have hmem := List.sizeOf_lt_of_mem hw
                simp only [Value.tuple.sizeOf_spec] at hsv
                exact ihv (sizeOf _ + 1) (by omega) (Nat.lt_succ_self _)
                  (Values.WellFormed.get hwf i hi)
                  (Values.AllValidLifetimes.get hal i hi)
                  (htos i hi (by omega))
                  (hsubs i (by omega))
                  (values_isMoveable_get hmv (by omega))
            | mutLoan hv0 hv1 hle hs =>
                subst hv0
                subst hv1
                simp only [BC.Value.isMoveable] at hmv
                obtain ⟨hnone, hmv'⟩ := hmv
                subst hnone
                have hdead : ∀ {a : Option Lifetime},
                    BC.LftLe Γ a none → BC.LftDead Γ a :=
                  fun hle => .leDead .empty hle
                rcases toBC_mutLoan_inv hto with
                  ⟨_, _, a, _, _, rfl, hα, _⟩ | ⟨_, a, _, _, _, rfl, hα, _⟩ |
                  ⟨v_inner, rfl, htoi⟩
                · subst hα
                  exact absurd hal.2.1 (hΓ.not_live_of_dead (hdead hle))
                · subst hα
                  exact absurd hal.2.1 (hΓ.not_live_of_dead (hdead hle))
                · simp only [Value.isMoveable]
                  simp only [Value.fakeMutLoan.sizeOf_spec] at hsv
                  exact ⟨lft_eq_none_of_dead hΓ (hdead hle) hal.1,
                    ihv (sizeOf _ + 1) (by omega) (Nat.lt_succ_self _)
                      hwf hal.2 htoi hs hmv'⟩
            | shrLoan hv0 hv1 hle hs =>
                subst hv0
                subst hv1
                simp only [BC.Value.isMoveable] at hmv
                obtain ⟨hnone, hmv'⟩ := hmv
                subst hnone
                obtain ⟨_, v_inner, rfl, htoi⟩ := toBC_shrLoan_inv hto
                simp only [Value.isMoveable]
                simp only [Value.shrLoan.sizeOf_spec] at hsv
                exact ⟨lft_eq_none_of_dead hΓ (.leDead .empty hle) hal.1,
                  ihv (sizeOf _ + 1) (by omega) (Nat.lt_succ_self _)
                    hwf hal.2 htoi hs hmv'⟩
            | mutLoanDeadLeft hv0 hv1 hdead hs =>
                subst hv0
                subst hv1
                rcases toBC_mutLoan_inv hto with
                  ⟨_, _, a, _, _, rfl, hα, _⟩ | ⟨_, a, _, _, _, rfl, hα, _⟩ |
                  ⟨v_inner, rfl, htoi⟩
                · subst hα
                  exact absurd hal.2.1 (hΓ.not_live_of_dead hdead)
                · subst hα
                  exact absurd hal.2.1 (hΓ.not_live_of_dead hdead)
                · simp only [Value.isMoveable]
                  simp only [Value.fakeMutLoan.sizeOf_spec] at hsv
                  exact ⟨lft_eq_none_of_dead hΓ hdead hal.1,
                    ihv (sizeOf _ + 1) (by omega) (Nat.lt_succ_self _)
                      hwf hal.2 htoi hs hmv⟩
            | shrLoanDeadLeft hv0 hv1 hdead hs =>
                subst hv0
                subst hv1
                obtain ⟨_, v_inner, rfl, htoi⟩ := toBC_shrLoan_inv hto
                simp only [Value.isMoveable]
                simp only [Value.shrLoan.sizeOf_spec] at hsv
                exact ⟨lft_eq_none_of_dead hΓ hdead hal.1,
                  ihv (sizeOf _ + 1) (by omega) (Nat.lt_succ_self _)
                    hwf hal.2 htoi hs hmv⟩
            | mutLoanRight hv0 hv1 hs _ =>
                subst hv0
                subst hv1
                simp only [BC.Value.isMoveable] at hmv
                obtain ⟨hnone, hmv'⟩ := hmv
                subst hnone
                simp only [BC.Value.mutLoan.sizeOf_spec] at hsτ
                exact ihτ hsv (by omega) hwf hal hto hs hmv'
            | mutLoanSame hv0 hv1 hs =>
                subst hv0
                subst hv1
                simp only [BC.Value.isMoveable] at hmv
                obtain ⟨hnone, hmv'⟩ := hmv
                subst hnone
                simp only [BC.Value.mutLoan.sizeOf_spec] at hsτ
                exact ihτ hsv (by omega) hwf hal hto hs hmv'
            | shrLoanRight hv0 hv1 hs =>
                subst hv0
                subst hv1
                simp only [BC.Value.isMoveable] at hmv
                obtain ⟨hnone, hmv'⟩ := hmv
                subst hnone
                simp only [BC.Value.shrLoan.sizeOf_spec] at hsτ
                exact ihτ hsv (by omega) hwf hal hto hs hmv'
            | cons hv0 hv1 _ hlenυ hsubs =>
                subst hv0
                subst hv1
                obtain ⟨_, _, vs, rfl, hlenvs, htos⟩ := toBC_cons_inv hto
                simp only [BC.Value.isMoveable] at hmv
                simp only [Value.isMoveable]
                intro w hw
                obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
                have hmem := List.sizeOf_lt_of_mem hw
                simp only [Value.adt.sizeOf_spec] at hsv
                exact ihv (sizeOf _ + 1) (by omega) (Nat.lt_succ_self _)
                  (Values.WellFormed.get hwf.2.1 k hk)
                  (Values.AllValidLifetimes.get hal.2.2.2.2 k hk)
                  (htos k hk (by omega))
                  (hsubs k (by omega))
                  (values_isMoveable_get hmv (by omega))
            | adt hv0 hv1 hlenα hα hlenτ hτ =>
                subst hv0
                subst hv1
                obtain ⟨_, _, _, vs, rfl⟩ := toBC_adt_inv hto
                obtain ⟨n, hmem, hlenτs, _, hlenvs, hty⟩ := foldedAdt_fields hwf
                have hwfSrc : BC.Value.WellFormed D Δ.toBC _ := hwf.2.2.2
                have hwfTgt := (BC.Subtype.wellFormed_compat (v₁ := BC.Value.adt _ _ _)
                  hD (.adt rfl rfl hlenα hα hlenτ hτ)).1.mp hwfSrc
                rw [BC.Value.WellFormed.adt_iff] at hwfSrc hwfTgt
                have hwfT := hD _ hmem
                have hok : BC.SubstWfOk D (D.lookup _) Δ.toBC _ _ :=
                  { decls := hD
                    len := hwfSrc.1.2.2
                    len' := hwfTgt.1.2.2
                    args := hwfSrc.2
                    args' := hwfTgt.2
                    shape := by
                      refine List.ext_getElem (by simpa using hlenτ) fun j hj _ => ?_
                      simp only [List.getElem_map]
                      exact (hτ j (by simpa using hj)).toShape }
                simp only [Value.isMoveable]
                intro w hw
                obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
                have hmemsize := List.sizeOf_lt_of_mem hw
                simp only [Value.adt.sizeOf_spec] at hsv
                obtain ⟨μk, htok, hsubk⟩ := hty k hk (by omega)
                have hstep := BC.TypeDecl.fieldTypes_subtype (n := n)
                  hwfT.1 hwfT.2.2.1 hwfT.2.1 hok hlenα hα hlenτ hτ k (by omega)
                have hwfμk : BC.Value.WellFormed D Δ.toBC μk :=
                  htok.toBC_eq ▸ (Values.WellFormed.get hwf.2.1 k hk).toBC
                refine ihv (sizeOf _ + 1) (by omega) (Nat.lt_succ_self _)
                  (Values.WellFormed.get hwf.2.1 k hk)
                  (Values.AllValidLifetimes.get hal.2.2.2.2 k hk)
                  htok (BC.Subtype.trans hD hwfμk hsubk hstep) ?_
                exact fieldTypes_isMoveable hD hwfTgt.1.1 hwfTgt.1.2.2.symm hmv n
                  (List.getElem_mem _)
            | consAdt hv0 hv1 hsubAdt hn hτf hlenυ hsubs =>
                subst hv0
                subst hv1
                subst hτf
                obtain ⟨_, _, vs, rfl, hlenvs, htos⟩ := toBC_cons_inv hto
                have hwfSrc : BC.Value.WellFormed D Δ.toBC _ := hwf.2.2.2
                have hwfTgt := (hsubAdt.wellFormed_compat hD).1.mp hwfSrc
                rw [BC.Value.WellFormed.adt_iff] at hwfTgt
                simp only [Value.isMoveable]
                intro w hw
                obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
                have hmemsize := List.sizeOf_lt_of_mem hw
                simp only [Value.adt.sizeOf_spec] at hsv
                refine ihv (sizeOf _ + 1) (by omega) (Nat.lt_succ_self _)
                  (Values.WellFormed.get hwf.2.1 k hk)
                  (Values.AllValidLifetimes.get hal.2.2.2.2 k hk)
                  (htos k hk (by omega)) (hsubs k (by omega)) ?_
                exact fieldTypes_isMoveable hD hwfTgt.1.1 hwfTgt.1.2.2.symm hmv _
                  (List.getElem_mem _)
            | adtStruct hv0 hv1 hone hsubAdt hτf hlenυ hsubs =>
                subst hv0
                subst hv1
                subst hτf
                obtain ⟨_, _, _, vs, rfl⟩ := toBC_adt_inv hto
                obtain ⟨n, hmem, hlenτs, hn, hlenvs, hty⟩ := foldedAdt_fields hwf
                have hn0 : n = 0 := by omega
                subst hn0
                simp only [BC.Value.isMoveable] at hmv
                simp only [Value.isMoveable]
                intro w hw
                obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
                have hmemsize := List.sizeOf_lt_of_mem hw
                simp only [Value.adt.sizeOf_spec] at hsv
                obtain ⟨μk, htok, hsubk⟩ := hty k hk (by omega)
                have hwfμk : BC.Value.WellFormed D Δ.toBC μk :=
                  htok.toBC_eq ▸ (Values.WellFormed.get hwf.2.1 k hk).toBC
                exact ihv (sizeOf _ + 1) (by omega) (Nat.lt_succ_self _)
                  (Values.WellFormed.get hwf.2.1 k hk)
                  (Values.AllValidLifetimes.get hal.2.2.2.2 k hk)
                  htok
                  (BC.Subtype.trans hD hwfμk hsubk (hsubs k (by omega)))
                  (values_isMoveable_get hmv (by omega))
  exact key (sizeOf v + 1) (sizeOf τ + 1) (Nat.lt_succ_self _) (Nat.lt_succ_self _)
    hwf hal hto hsub hmv

/-- Every value reached by a mutable place evaluation in a well-formed environment is
    itself well formed. -/
theorem place_wellFormed {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {v : Value} {π : BC.Path}
    (hwf : ∀ q ∈ Ω.bindings, q.2.WellFormed D Δ Γ)
    (h : Place Γ Ω p .mut v π) :
    v.WellFormed D Δ Γ := by
  cases h with
  | base _ hlook hpe =>
      obtain ⟨Pi, _, hread⟩ := placeEval_mut_read hpe rfl
      obtain ⟨q, hq, hv⟩ := Option.map_eq_some_iff.mp hlook
      have hroot := hwf q (List.mem_of_getElem? hq)
      rw [hv] at hroot
      exact hroot.read hread

/-- A BC-moveable type has an LLBC^α-moveable value behind it.

    This is `hasType_isMoveable` at `Subtype-Refl`.  Only this direction is needed
    (by `opMove_sim_held`); the converse fails on a folded ADT, whose LLBC^α
    moveability is the pointwise reading of the fields while `BC.Value.isMoveable`
    additionally requires the declaration to carry a move clause. -/
theorem toBC_isMoveable {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {τ_v : BC.Value}
    (hD : D.WellFormed) (hΓ : LftCtxWellFormed Γ) (htyMove : TyVarsMoveAgree D Δ)
    (hwf : v.WellFormed D Δ Γ) (hal : Value.AllValidLifetimes Γ v)
    (h : ToBC v τ_v) (hmv : τ_v.isMoveable D Δ.toBC) :
    v.isMoveable Δ :=
  hasType_isMoveable hD hΓ htyMove hwf hal h (.refl rfl) hmv

end BorrowCheck.LLBCA
