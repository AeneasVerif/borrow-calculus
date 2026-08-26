import BorrowCheck.LLBCA.Proofs.Sim.Place
import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC
import BorrowCheck.BC.Proofs.MoveTransport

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

/-- Killing a lifetime that is already dead is a no-op: it is not live, and by
    well-formedness not frozen either. -/
theorem LftCtxWellFormed.kill_eq_self {Γ : LftCtx}
    (hΓ : LftCtxWellFormed Γ) {α : Option Lifetime}
    (hdead : LftDead Γ α) : Γ.kill α = Γ := by
  cases α with
  | none => rfl
  | some a =>
      have hnl : ¬ BC.LftLive Γ a := hΓ.not_live_of_dead hdead
      cases Γ with
      | mk live frozen constraints =>
          simp only [BC.LftCtx.kill, BC.LftCtx.mk.injEq]
          exact ⟨Set.sdiff_singleton_eq_self hnl,
            Set.sdiff_singleton_eq_self (fun hm => hnl (hΓ.1 hm)), trivial⟩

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
              (Values.AllValidLifetimes.get hal.2.2 i hi) (hfields i hi)
  exact key (sizeOf v + 1) (Nat.lt_succ_self _) hwf hal h

/-! ### Inversion of `ToBC` at a folded ADT -/

theorem toBC_adt_inv {v : Value} {T : String} {αs : List (Option Lifetime)}
    {τs : List BC.Value} (h : ToBC v (.adt T αs τs)) :
    (∃ (n? : Option Nat) (vs : List Value),
      v = .adt T n? false αs τs vs) ∨
    v.HiddenMutLoan (.adt T αs τs) := by
  cases h with
  | adt hv hτ =>
      injection hτ with hT hα hτ'
      subst hT
      subst hα
      subst hτ'
      exact Or.inl ⟨_, _, hv⟩
  | mutLoanHidden hv hτ =>
      /- ToBc-MutLoan-Hidden: the loan vanishes from the BC view, so the image is
         the latest future view, which may itself be a folded ADT. -/
      exact Or.inr ⟨_, _, _, _, _, hv, hτ.symm⟩
  | var _ hτ => simp at hτ
  | lit _ hτ => simp [BC.Literal.Val.toType] at hτ
  | tuple _ hτ _ _ => simp at hτ
  | box _ _ hτ => simp at hτ
  | mutLoanVisible _ hτ => simp at hτ
  | mutBorrow _ _ hτ => simp at hτ
  | deadMutBorrow _ hτ => simp at hτ
  | virtualMutLoan _ hτ => simp at hτ
  | fakeMutLoan _ _ hτ => simp at hτ
  | shrLoan _ _ hτ => simp at hτ
  | shrBorrow _ hτ => simp at hτ
  | deadShrBorrow _ hτ => simp at hτ
  | bot _ hτ => simp at hτ
  | cons _ _ _ hτ => simp at hτ

/-- The declared field types and the field typing recorded by `Value.WellFormed` for a
    folded ADT value. -/
private theorem foldedAdt_fields {Δ : TyVarCtx} {Γ : LftCtx}
    {T : String} {n? : Option Nat} {αs : List (Option Lifetime)}
    {τs : List BC.Value} {vs : List Value}
    (hwf : Value.WellFormed D Δ Γ (.adt T n? false αs τs vs)) :
    ∃ n, D.Mem T ∧ τs.length = (D.lookup T).typeVars.length ∧
      n < (D.lookup T).constructors.length ∧
      vs.length = ((D.lookup T).fieldTypes n αs τs).length ∧
      ∀ k (hk : k < vs.length)
        (hk' : k < ((D.lookup T).fieldTypes n αs τs).length),
        HasType D Δ Γ vs[k] ((D.lookup T).fieldTypes n αs τs)[k] := by
  obtain ⟨⟨hmem, _, hlenτ, n, _, hn, hfields⟩, _⟩ := hwf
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
    itself is moveable.  The *type-level* BC statement is false — `Subtype-Bot`
    places every forgettable type below `⊥⟨τ_b⟩`, which is moveable;
    `Subtype-MutableLoan` only makes the loan lifetime *dead*, not empty; and
    `Subtype-Adt-Struct` unfolds a folded ADT (move-clause based moveability) into
    a constructor application (field based moveability).  So the subtyping is
    inverted per source head by the `SubtypeTF` inversions in
    `BC/Proofs/MoveTransport.lean`, each returning either `Forgettable false μ` or
    a field/loan certificate, and the value carries its fields, closing every gap
    at the LLBC^α level: `Forgettable.isMoveable` for `Subtype-Bot`,
    `lft_eq_none_of_dead` for `Subtype-MutableLoan`, and — for `Subtype-Adt-Struct`
    — folding the folded-ADT value to a constructor application
    (`Subtype-Cons-Adt`) and consuming `Subtype.isMoveable_inv_cons`, whose fields
    are then genuinely field based on both sides of the unfold. -/
theorem hasType_isMoveable {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {μ τ : BC.Value}
    (hD : D.WellFormed) (hΓ : LftCtxWellFormed Γ) (htyMove : TyVarsMoveAgree D Δ)
    (hwf : v.WellFormed D Δ Γ) (hal : Value.AllValidLifetimes Γ v)
    (hto : ToBC v μ) (hsub : BC.Subtype D Δ.toBC Γ μ τ)
    (hmv : τ.isMoveable D Δ.toBC) :
    v.isMoveable Δ := by
  have key : ∀ nv, ∀ {v : Value} {μ τ : BC.Value},
      sizeOf v < nv →
      v.WellFormed D Δ Γ → Value.AllValidLifetimes Γ v →
      ToBC v μ → BC.Subtype D Δ.toBC Γ μ τ → τ.isMoveable D Δ.toBC →
      v.isMoveable Δ := by
    intro nv
    induction nv with
    | zero => intro v μ τ hsv; omega
    | succ nv ihv =>
        intro v μ τ hsv hwf hal hto hsub hmv
        have hμwf : μ.WellFormed D Δ.toBC := hto.toBC_eq ▸ hwf.toBC
        have hstf : BC.SubtypeTF D Δ.toBC Γ μ τ := BC.Subtype.toTransFree hD hμwf hsub
        have hescape : BC.Forgettable D Δ.toBC Γ false μ → v.isMoveable Δ :=
          fun hf => Forgettable.isMoveable hΓ hwf hal (Forgettable.of_toBC hD hwf hto hf)
        cases hto with
        | lit hv _ => subst hv; simp only [Value.isMoveable]
        | mutBorrow hv _ _ => subst hv; simp only [Value.isMoveable]
        | deadMutBorrow hv _ => subst hv; simp only [Value.isMoveable]
        | shrBorrow hv _ => subst hv; simp only [Value.isMoveable]
        | deadShrBorrow hv _ => subst hv; simp only [Value.isMoveable]
        | box hv _ _ => subst hv; simp only [Value.isMoveable]
        | bot hv _ => subst hv; simp only [Value.isMoveable]
        | mutLoanVisible hv hτ =>
            /- ToBc-MutLoan-Visible: BC sees the loan wrapper, so the BC
               moveability inversion for a mutable loan applies. -/
            subst hv; subst hτ
            rcases BC.Subtype.isMoveable_inv_mutLoan hstf hmv with hf | ⟨hβ, _⟩
            · exact hescape hf
            · rcases hβ with hnone | hdead
              · simp at hnone
              · exact absurd hal.2.1 (hΓ.not_live_of_dead hdead)
        | mutLoanHidden hv hτ =>
            /- ToBc-MutLoan-Hidden: a hidden loan's current lifetime is dead by
               well-formedness while `Value.AllValidLifetimes` makes it live in the
               same `Γ`, so this source cannot occur here. -/
            subst hv; subst hτ
            exact absurd hal.2.1 (hΓ.not_live_of_dead (hwf.2.1 rfl))
        | virtualMutLoan hv hτ =>
            subst hv; subst hτ
            rcases BC.Subtype.isMoveable_inv_mutLoan hstf hmv with hf | ⟨hβ, _⟩
            · exact hescape hf
            · rcases hβ with hnone | hdead
              · simp at hnone
              · exact absurd hal.2.1 (hΓ.not_live_of_dead hdead)
        | var hv hτ =>
            subst hv; subst hτ
            rcases BC.Subtype.isMoveable_inv_var hstf hmv with hmvvar | hf
            · obtain ⟨τ_c, hlookup, hwfInner, htype, _, _, _⟩ := hwf
              obtain ⟨τ_c', hlookup', hmvτ⟩ := htyMove hmvvar
              have hτeq : τ_c' = τ_c :=
                Option.some.inj (hlookup'.symm.trans hlookup)
              subst hτeq
              obtain ⟨μk, htok, hsubk⟩ := htype
              simp only [Value.isMoveable]
              simp only [Value.var.sizeOf_spec] at hsv
              exact ihv (by omega) hwfInner hal htok hsubk
                (bcIsMoveable_mono (Δ := BC.TyVarCtx.empty)
                  (by
                    intro c hc
                    simp only [BC.TyVarCtx.empty] at hc
                    exact absurd hc (by simp))
                  hmvτ)
            · exact hescape hf
        | fakeMutLoan hv htoi hτ =>
            subst hv; subst hτ
            rcases BC.Subtype.isMoveable_inv_mutLoan hstf hmv with hf | ⟨hβ, ρcert⟩
            · exact hescape hf
            · obtain ⟨ρ, hsubρ, hmvρ⟩ := ρcert
              simp only [Value.isMoveable]
              simp only [Value.fakeMutLoan.sizeOf_spec] at hsv
              refine ⟨?_, ihv (by omega) hwf hal.2 htoi hsubρ hmvρ⟩
              rcases hβ with hnone | hdead
              · exact hnone
              · exact lft_eq_none_of_dead hΓ hdead hal.1
        | shrLoan hv htoi hτ =>
            subst hv; subst hτ
            rcases BC.Subtype.isMoveable_inv_shrLoan hstf hmv with hf | ⟨hβ, ρcert⟩
            · exact hescape hf
            · obtain ⟨ρ, hsubρ, hmvρ⟩ := ρcert
              simp only [Value.isMoveable]
              simp only [Value.shrLoan.sizeOf_spec] at hsv
              refine ⟨?_, ihv (by omega) hwf hal.2 htoi hsubρ hmvρ⟩
              rcases hβ with hnone | hdead
              · exact hnone
              · exact lft_eq_none_of_dead hΓ hdead hal.1
        | tuple hv hτ hlen htos =>
            subst hv; subst hτ
            rcases BC.Subtype.isMoveable_inv_tuple hstf hmv with hf | hcert
            · exact hescape hf
            · simp only [Value.isMoveable]
              intro w hw
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
              have hmemsz := List.sizeOf_lt_of_mem hw
              simp only [Value.tuple.sizeOf_spec] at hsv
              obtain ⟨ρ, hsubρ, hmvρ⟩ := hcert i (by omega)
              exact ihv (by omega) (Values.WellFormed.get hwf i hi)
                (Values.AllValidLifetimes.get hal i hi) (htos i hi) hsubρ hmvρ
        | cons hv hlen htos hτ =>
            subst hv; subst hτ
            simp only [Value.isMoveable]
            intro w hw
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
            have hmemsz := List.sizeOf_lt_of_mem hw
            simp only [Value.adt.sizeOf_spec] at hsv
            rcases BC.Subtype.isMoveable_inv_cons hD hwf.1.1 hwf.1.2.2.1 hstf hmv
              k (by omega) with ⟨ρ, hsubρ, hmvρ⟩ | hforg
            · exact ihv (by omega) (Values.WellFormed.get hwf.2.1 k hk)
                (Values.AllValidLifetimes.get hal.2.2 k hk) (htos k hk) hsubρ hmvρ
            · exact Forgettable.isMoveable hΓ (Values.WellFormed.get hwf.2.1 k hk)
                (Values.AllValidLifetimes.get hal.2.2 k hk)
                (Forgettable.of_toBC hD (Values.WellFormed.get hwf.2.1 k hk)
                  (htos k hk) hforg)
        | @adt _ _ T n? αs τs vs hv hτ =>
            subst hv; subst hτ
            obtain ⟨n, hmem, hlenτ, hn, hlenvs, hty⟩ := foldedAdt_fields hwf
            have hfold : BC.Subtype D Δ.toBC Γ
                (.cons T n αs τs (vs.map Value.toBC)) (.adt T αs τs) := by
              refine .consAdt rfl rfl (.refl rfl) hn rfl (by simp only [List.length_map, hlenvs]) ?_
              intro k hk
              rw [List.length_map] at hk
              obtain ⟨μk, htok, hsubk⟩ := hty k hk (by omega)
              rw [List.getElem_map, htok.toBC_eq]
              exact hsubk
            have hconswf : (BC.Value.cons T n αs τs (vs.map Value.toBC)).WellFormed D Δ.toBC :=
              (BC.Subtype.wellFormed_iff hD hfold).mpr hwf.2.2
            have hstfcons : BC.SubtypeTF D Δ.toBC Γ
                (.cons T n αs τs (vs.map Value.toBC)) τ :=
              BC.Subtype.toTransFree hD hconswf (BC.Subtype.transRule hfold hsub)
            simp only [Value.isMoveable]
            intro w hw
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
            have hmemsz := List.sizeOf_lt_of_mem hw
            simp only [Value.adt.sizeOf_spec] at hsv
            have hkmap : k < (vs.map Value.toBC).length := by
              rw [List.length_map]; exact hk
            obtain ⟨μk, htok, hsubk⟩ := hty k hk (by omega)
            rcases BC.Subtype.isMoveable_inv_cons hD hmem hlenτ hstfcons hmv k hkmap with
              ⟨ρ, hsubρ, hmvρ⟩ | hforg
            · rw [List.getElem_map, htok.toBC_eq] at hsubρ
              exact ihv (by omega) (Values.WellFormed.get hwf.2.1 k hk)
                (Values.AllValidLifetimes.get hal.2.2 k hk) htok hsubρ hmvρ
            · rw [List.getElem_map, htok.toBC_eq] at hforg
              exact Forgettable.isMoveable hΓ (Values.WellFormed.get hwf.2.1 k hk)
                (Values.AllValidLifetimes.get hal.2.2 k hk)
                (Forgettable.of_toBC hD (Values.WellFormed.get hwf.2.1 k hk) htok hforg)
  exact key (sizeOf v + 1) (Nat.lt_succ_self _) hwf hal hto hsub hmv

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
