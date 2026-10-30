module

public import BorrowCheck.LLBCA.Proofs.Typing.ChainForgetResBorrow
public import BorrowCheck.Tactics.RestrictRec

@[expose] public section

/-!
# Raising the lifetime `∅` of a loan to a dead lifetime along a chain

A mutable loan `&∅ mut L` whose lifetime is `∅` may be given any dead lifetime `β₀`
(`&β₀ mut L`), which is not forbidden: Lft-Dead-Le makes `β₀` below every lifetime, as `∅`
is. Along an extended subtyping step, the raised loan either rejoins the target directly, or
the step carries the loan to a position of the target (ExtSubtype-ReservedLoan-Dead-Right
turns it into the future `∅` of a reserved loan, ExtSubtype-Shared-ReservedLoan-Activate back
into a mutable loan, the `-Right` rules wrap it), whose lifetime is raised in turn
(`BC.DeadLoanRaise`). Following that position along a chain gives the `chain_forget` of the
raised loan from that of the original one (`chainForget.deadLoanRaise_mutLoan`), as
ReorgEnd-ReservedBorrow-Activate needs for the loan it creates at a reserved loan of lifetime
`∅` (`β₀ ≤ ∅`).
-/

namespace BorrowCheck.BC

-- The recursor of extended subtyping alone.
derive_restricted_rec ExtSubtype.recDeadRaise from ExtSubtype.rec keeping [1]

/-- Lean-only: `τ_r` is `τ` in which the lifetime `∅` of one loan is raised to `β₀`. The loan
    is a mutable loan `&∅ mut L` or the future `∅` of a reserved loan, possibly under mutable
    loans, shared loans and the futures of reserved loans. Proof-only. -/
inductive DeadLoanRaise (β₀ : Lifetime) : Value → Value → Prop where
  | mutLoan (L : Value) :
      DeadLoanRaise β₀ (.mutLoan ((none : Option Lifetime) : Option LftVar) L)
        (.mutLoan ((some β₀ : Option Lifetime) : Option LftVar) L)
  | resLoan (α : Option Lifetime) (τ_p τ_c L : Value) :
      DeadLoanRaise β₀
        (.resLoan (α : Option LftVar) τ_p τ_c ((none : Option Lifetime) : Option LftVar) L)
        (.resLoan (α : Option LftVar) τ_p τ_c ((some β₀ : Option Lifetime) : Option LftVar) L)
  | underMutLoan (γ : Option Lifetime) {T T' : Value} :
      DeadLoanRaise β₀ T T' →
      DeadLoanRaise β₀ (.mutLoan (γ : Option LftVar) T) (.mutLoan (γ : Option LftVar) T')
  | underShrLoan (γ : Option Lifetime) {T T' : Value} :
      DeadLoanRaise β₀ T T' →
      DeadLoanRaise β₀ (.shrLoan (γ : Option LftVar) T) (.shrLoan (γ : Option LftVar) T')
  | underResLoan (α γ : Option Lifetime) (τ_p τ_c : Value) {T T' : Value} :
      DeadLoanRaise β₀ T T' →
      DeadLoanRaise β₀ (.resLoan (α : Option LftVar) τ_p τ_c (γ : Option LftVar) T)
        (.resLoan (α : Option LftVar) τ_p τ_c (γ : Option LftVar) T')

/-- Lean-only: the contexts in which a loan lifetime is raised to `β₀`: `β₀` is dead and not
    forbidden. Proof-only. -/
def DeadRaiseCtx (β₀ : Lifetime) (Γ : ExtLftCtx) : Prop :=
  LftDead Γ.ctx (some β₀) ∧ β₀ ∉ Γ.forbidden

namespace DeadRaiseCtx

variable {β₀ : Lifetime} {Γ : ExtLftCtx}

theorem toSeal (h : DeadRaiseCtx β₀ Γ) : DeadRaiseCtx β₀ Γ.seal :=
  ⟨h.1, by rw [ExtLftCtx.forbidden_seal]; exact h.2⟩

theorem toRestrict (h : DeadRaiseCtx β₀ Γ) (α : Option Lifetime) :
    DeadRaiseCtx β₀ (Γ.restrict α) :=
  ⟨h.1, by rw [ExtLftCtx.forbidden_restrict]; exact h.2⟩

theorem toKill (h : DeadRaiseCtx β₀ Γ) (α : Option Lifetime) : DeadRaiseCtx β₀ (Γ.kill α) :=
  ⟨(Ctx.Le.kill_self Γ.ctx α).lftDead h.1, fun hm => h.2 (ExtLftCtx.forbidden_kill Γ α hm)⟩

theorem notForbidden (h : DeadRaiseCtx β₀ Γ) : Γ.NotForbidden (some β₀) := by
  intro a ha
  cases ha
  exact h.2

theorem le (h : DeadRaiseCtx β₀ Γ) (b : Option Lifetime) : LftLe Γ.ctx (some β₀) b :=
  .deadLe h.1

end DeadRaiseCtx

namespace DeadLoanRaise

variable {β₀ : Lifetime}

theorem inv_mutLoan {a : Option LftVar} {τ τ_r : Value}
    (h : DeadLoanRaise β₀ (.mutLoan a τ) τ_r) :
    (a = ((none : Option Lifetime) : Option LftVar) ∧
      τ_r = .mutLoan ((some β₀ : Option Lifetime) : Option LftVar) τ) ∨
    ∃ T', DeadLoanRaise β₀ τ T' ∧ τ_r = .mutLoan a T' := by
  generalize hv : Value.mutLoan a τ = v at h
  cases h with
  | mutLoan L =>
      injection hv with ha hτ
      subst ha hτ
      exact .inl ⟨rfl, rfl⟩
  | resLoan => cases hv
  | underMutLoan γ hT =>
      injection hv with ha hτ
      subst ha hτ
      exact .inr ⟨_, hT, rfl⟩
  | underShrLoan => cases hv
  | underResLoan => cases hv

theorem inv_shrLoan {a : Option LftVar} {τ τ_r : Value}
    (h : DeadLoanRaise β₀ (.shrLoan a τ) τ_r) :
    ∃ T', DeadLoanRaise β₀ τ T' ∧ τ_r = .shrLoan a T' := by
  generalize hv : Value.shrLoan a τ = v at h
  cases h with
  | mutLoan => cases hv
  | resLoan => cases hv
  | underMutLoan => cases hv
  | underShrLoan γ hT =>
      injection hv with ha hτ
      subst ha hτ
      exact ⟨_, hT, rfl⟩
  | underResLoan => cases hv

theorem inv_resLoan {a b : Option LftVar} {τ_p τ_c τ_f τ_r : Value}
    (h : DeadLoanRaise β₀ (.resLoan a τ_p τ_c b τ_f) τ_r) :
    (b = ((none : Option Lifetime) : Option LftVar) ∧
      τ_r = .resLoan a τ_p τ_c ((some β₀ : Option Lifetime) : Option LftVar) τ_f) ∨
    ∃ T', DeadLoanRaise β₀ τ_f T' ∧ τ_r = .resLoan a τ_p τ_c b T' := by
  generalize hv : Value.resLoan a τ_p τ_c b τ_f = v at h
  cases h with
  | mutLoan => cases hv
  | resLoan α τ_p' τ_c' L =>
      injection hv with ha hp hc hb hf
      subst ha hp hc hb hf
      exact .inl ⟨rfl, rfl⟩
  | underMutLoan => cases hv
  | underShrLoan => cases hv
  | underResLoan α γ τ_p' τ_c' hT =>
      injection hv with ha hp hc hb hf
      subst ha hp hc hb hf
      exact .inr ⟨_, hT, rfl⟩

/-- A raised type is not a bottom. -/
theorem not_bot {τ τ_r : Value} (h : DeadLoanRaise β₀ τ τ_r) : ¬ ∃ τ'', τ = .bot τ'' := by
  rintro ⟨τ'', rfl⟩
  cases h

/-- Replacing the dead lifetimes of a raised type (a loan) does not give a function pointer. -/
theorem replaceDead_ne_fnPtr {Γ : LftCtx} {γ : Lifetime} {τ τ_r : Value}
    (h : DeadLoanRaise β₀ τ τ_r) {n : Nat} {C : List LftVarConstraint} {τs : List Value}
    {τ' : Value} (he : Value.replaceDead Γ γ τ = .fnPtr n C τs τ') : False := by
  cases h with
  | mutLoan L => simp [Value.replaceDead, Value.mapOptLifetimes] at he
  | resLoan α τ_p τ_c L => simp [Value.replaceDead, Value.mapOptLifetimes] at he
  | underMutLoan γ hT => simp [Value.replaceDead, Value.mapOptLifetimes] at he
  | underShrLoan γ hT => simp [Value.replaceDead, Value.mapOptLifetimes] at he
  | underResLoan α γ τ_p τ_c hT => simp [Value.replaceDead, Value.mapOptLifetimes] at he

/-- The raise adds at most `β₀` to the lifetimes. -/
theorem lifetimes_subset {τ τ_r : Value} (h : DeadLoanRaise β₀ τ τ_r) :
    τ_r.lifetimes ⊆ insert β₀ τ.lifetimes := by
  induction h with
  | mutLoan L =>
      intro x hx
      simp only [Value.lifetimes, LftVar.monadLift_eq_ofOpt, LftVar.freeLifetimes_ofOpt,
        Finset.mem_union, Finset.mem_insert] at hx ⊢
      simp at hx ⊢
      exact hx
  | resLoan α τ_p τ_c L =>
      intro x hx
      simp only [Value.lifetimes, LftVar.monadLift_eq_ofOpt, LftVar.freeLifetimes_ofOpt,
        Finset.mem_union, Finset.mem_insert] at hx ⊢
      simp at hx ⊢
      tauto
  | underMutLoan γ hT ih =>
      intro x hx
      simp only [Value.lifetimes, Finset.mem_union, Finset.mem_insert] at hx ⊢
      rcases hx with hx | hx
      · exact .inr (.inl hx)
      · rcases Finset.mem_insert.mp (ih hx) with h | h
        · exact .inl h
        · exact .inr (.inr h)
  | underShrLoan γ hT ih =>
      intro x hx
      simp only [Value.lifetimes, Finset.mem_union, Finset.mem_insert] at hx ⊢
      rcases hx with hx | hx
      · exact .inr (.inl hx)
      · rcases Finset.mem_insert.mp (ih hx) with h | h
        · exact .inl h
        · exact .inr (.inr h)
  | underResLoan α γ τ_p τ_c hT ih =>
      intro x hx
      simp only [Value.lifetimes, Finset.mem_union, Finset.mem_insert] at hx ⊢
      rcases hx with hx | hx
      · exact .inr (.inl hx)
      · rcases Finset.mem_insert.mp (ih hx) with h | h
        · exact .inl h
        · exact .inr (.inr h)

/-- The raise keeps `no_forbidden` in a context where `β₀` is not forbidden. -/
theorem noForbidden {Γ : ExtLftCtx} {τ τ_r : Value} (h : DeadLoanRaise β₀ τ τ_r)
    (hΓ : DeadRaiseCtx β₀ Γ) (hnf : Γ.NoForbidden τ) : Γ.NoForbidden τ_r := by
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
  rcases Finset.mem_insert.mp (h.lifetimes_subset hx₁) with rfl | hx₁
  · exact hΓ.2 hx₂
  · have hm := Finset.mem_inter.mpr ⟨hx₁, hx₂⟩
    rw [hnf] at hm
    exact Finset.notMem_empty x hm

/-- A raised type is compatible with the original one (well-formed original). -/
theorem compat {D : DeclCtx} {Δ : TyVarCtx} {τ τ_r : Value} (h : DeadLoanRaise β₀ τ τ_r)
    (hw : τ.WellFormed D Δ) : Compat D τ τ_r := by
  induction h with
  | mutLoan L =>
      exact .mutLoan rfl (.symm (.mutLoan rfl (.refl rfl)))
  | resLoan α τ_p τ_c L =>
      have hw' := Value.WellFormed.resLoan_iff.mp hw
      have hcf : Compat D τ_c L := hw'.1.symm.trans hw'.2.1
      exact .resLoan rfl hw'.1 hcf (.symm (.resLoan rfl hw'.1 hcf (.refl rfl)))
  | underMutLoan γ hT ih =>
      have hw' := Value.WellFormed.mutLoan_iff.mp hw
      exact .mutLoan rfl ((ih hw'.1).trans (.symm (.mutLoan rfl (.refl rfl))))
  | underShrLoan γ hT ih =>
      have hw' := Value.WellFormed.shrLoan_iff.mp hw
      exact .shrLoan rfl ((ih hw'.1).trans (.symm (.shrLoan rfl (.refl rfl))))
  | underResLoan α γ τ_p τ_c hT ih =>
      have hw' := Value.WellFormed.resLoan_iff.mp hw
      have hcf : Compat D τ_c _ := hw'.1.symm.trans hw'.2.1
      exact .resLoan rfl hw'.1 hcf
        (.symm (.resLoan rfl hw'.1 (hcf.trans (ih hw'.2.2.2.2.1)) (.refl rfl)))

/-- The raise keeps well-formedness. -/
theorem wellFormed {D : DeclCtx} {Δ : TyVarCtx} {τ τ_r : Value} (h : DeadLoanRaise β₀ τ τ_r)
    (hw : τ.WellFormed D Δ) : τ_r.WellFormed D Δ := by
  induction h with
  | mutLoan L =>
      have hw' := Value.WellFormed.mutLoan_iff.mp hw
      exact Value.WellFormed.mutLoan_iff.mpr ⟨hw'.1, by simp [LftVar.ClosedIn]⟩
  | resLoan α τ_p τ_c L =>
      have hw' := Value.WellFormed.resLoan_iff.mp hw
      exact Value.WellFormed.resLoan_iff.mpr
        ⟨hw'.1, hw'.2.1, hw'.2.2.1, hw'.2.2.2.1, hw'.2.2.2.2.1, hw'.2.2.2.2.2.1,
          by simp [LftVar.ClosedIn]⟩
  | underMutLoan γ hT ih =>
      have hw' := Value.WellFormed.mutLoan_iff.mp hw
      exact Value.WellFormed.mutLoan_iff.mpr ⟨ih hw'.1, hw'.2⟩
  | underShrLoan γ hT ih =>
      have hw' := Value.WellFormed.shrLoan_iff.mp hw
      exact Value.WellFormed.shrLoan_iff.mpr ⟨ih hw'.1, hw'.2⟩
  | underResLoan α γ τ_p τ_c hT ih =>
      have hw' := Value.WellFormed.resLoan_iff.mp hw
      exact Value.WellFormed.resLoan_iff.mpr
        ⟨hw'.1, hw'.2.1.trans (hT.compat hw'.2.2.2.2.1), hw'.2.2.1, hw'.2.2.2.1,
          ih hw'.2.2.2.2.1, hw'.2.2.2.2.2.1, hw'.2.2.2.2.2.2⟩

end DeadLoanRaise

/-- Extended forgettability of a mutable loan `&∅ mut L` gives that of `&β₀ mut L`. -/
theorem ExtForgettable.deadLoanRaise_mutLoan {D : DeclCtx} {Δ : TyVarCtx} {β₀ : Lifetime}
    {Γ : ExtLftCtx} {μ : Option Lifetime} {Α : LftSet} {inside : Bool} {L : Value}
    (hΓ : DeadRaiseCtx β₀ Γ)
    (hf : ExtForgettable D Δ Γ μ Α inside (.mutLoan ((none : Option Lifetime) : Option LftVar) L)) :
    ExtForgettable D Δ Γ μ Α inside (.mutLoan ((some β₀ : Option Lifetime) : Option LftVar) L) := by
  cases hf with
  | mutLoan hv _ hs _ =>
      injection hv with _ hτ
      subst hτ
      exact .mutLoan rfl hΓ.notForbidden hs (.inr hΓ.1)
  | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | shrLoan hv
  | mutBorrow hv | resBorrow hv | resLoan hv | adt hv | cons hv | consExists hv | struct hv
  | symbolic hv | ifThenElse hv => cases hv

/-- **Raising the lifetime of a loan keeps extended forgettability**, in a context where the
    raised lifetime `β₀` is dead and not forbidden. -/
theorem ExtForgettable.deadLoanRaise {D : DeclCtx} {Δ : TyVarCtx} {β₀ : Lifetime}
    {τ τ_r : Value} (hr : DeadLoanRaise β₀ τ τ_r) :
    ∀ {Γ : ExtLftCtx} {μ : Option Lifetime} {Α : LftSet} {inside : Bool},
      DeadRaiseCtx β₀ Γ → ExtForgettable D Δ Γ μ Α inside τ →
      ExtForgettable D Δ Γ μ Α inside τ_r := by
  induction hr with
  | mutLoan L =>
      intro Γ μ Α inside hΓ hf
      exact ExtForgettable.deadLoanRaise_mutLoan hΓ hf
  | resLoan α τ_p τ_c L =>
      intro Γ μ Α inside hΓ hf
      cases hf with
      | resLoan hv hmb hml =>
          injection hv with ha hp hc hb hτ
          subst hp hc hτ
          rw [ha]
          rw [← hb] at hml
          exact .resLoan rfl hmb (ExtForgettable.deadLoanRaise_mutLoan hΓ hml)
      | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | shrLoan hv
      | mutBorrow hv | resBorrow hv | mutLoan hv | adt hv | cons hv | consExists hv | struct hv
      | symbolic hv | ifThenElse hv => cases hv
  | underMutLoan γ hT ih =>
      intro Γ μ Α inside hΓ hf
      cases hf with
      | mutLoan hv hnf hs hin =>
          injection hv with hγ hτ
          subst hτ
          rw [hγ]
          exact .mutLoan rfl hnf (ih hΓ.toSeal hs) hin
      | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | shrLoan hv
      | mutBorrow hv | resBorrow hv | resLoan hv | adt hv | cons hv | consExists hv | struct hv
      | symbolic hv | ifThenElse hv => cases hv
  | underShrLoan γ hT ih =>
      intro Γ μ Α inside hΓ hf
      cases hf with
      | shrLoan hv hnf hs hin =>
          injection hv with hγ hτ
          subst hτ
          rw [hγ]
          exact .shrLoan rfl hnf (ih (hΓ.toRestrict _) hs) hin
      | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | mutLoan hv
      | mutBorrow hv | resBorrow hv | resLoan hv | adt hv | cons hv | consExists hv | struct hv
      | symbolic hv | ifThenElse hv => cases hv
  | underResLoan α γ τ_p τ_c hT ih =>
      intro Γ μ Α inside hΓ hf
      cases hf with
      | resLoan hv hmb hml =>
          injection hv with ha hp hc hb hτ
          subst hp hc hτ
          rw [ha]
          rw [← hb] at hml
          cases hml with
          | mutLoan hv' hnf hs hin =>
              injection hv' with hγ hτ'
              subst hτ'
              refine .resLoan rfl hmb ?_
              rw [hγ]
              exact .mutLoan rfl hnf (ih hΓ.toSeal hs) hin
          | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | shrLoan hv
          | mutBorrow hv | resBorrow hv | resLoan hv | adt hv | cons hv | consExists hv
          | struct hv | symbolic hv | ifThenElse hv => cases hv
      | var hv | box hv | lit hv | shrBorrow hv | bot hv | fnPtr hv | tuple hv | shrLoan hv
      | mutBorrow hv | resBorrow hv | mutLoan hv | adt hv | cons hv | consExists hv | struct hv
      | symbolic hv | ifThenElse hv => cases hv

/-- The result of raising the source of an extended subtyping step: the raised source is
    below the target, or below the target raised at the position the step carries the loan to. -/
def DeadRaiseResult (D : DeclCtx) (Δ : TyVarCtx) (β₀ : Lifetime) (Γ : ExtLftCtx) (Α : LftSet)
    (m : ExtSubtypeMode) (τ_r τ' : Value) : Prop :=
  ExtSubtype D Δ Γ Α m τ_r τ' ∨ ∃ τ'_r, DeadLoanRaise β₀ τ' τ'_r ∧ ExtSubtype D Δ Γ Α m τ_r τ'_r

/-- **Raising the lifetime `∅` of a loan of the source of an extended subtyping step** to a
    dead lifetime `β₀` that is not forbidden: the step is replayed from the raised source, to
    the target or to the target raised at the position of the loan. The tracked loan lifetime
    plays the role of `∅` in every rule (Lft-Dead-Le gives `β₀ ≤ β` for the rules comparing it,
    ExtSubtype-MutableLoan-Dead-Left only needs it dead); the rules keeping the loan
    (ExtSubtype-ReservedLoan-Dead-Right, -Shared-ReservedLoan-Activate, the `-Right` rules,
    Refl) carry the raise to the target. -/
theorem ExtSubtype.deadLoanRaise {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {β₀ : Lifetime} {Γ : ExtLftCtx} {Α : LftSet} {m : ExtSubtypeMode} {τ τ' : Value}
    (h : ExtSubtype D Δ Γ Α m τ τ') :
    DeadRaiseCtx β₀ Γ → τ.WellFormed D Δ → ∀ {τ_r : Value}, DeadLoanRaise β₀ τ τ_r →
      DeadRaiseResult D Δ β₀ Γ Α m τ_r τ' := by
  induction h using ExtSubtype.recDeadRaise with
  | refl h₀ h₁ hnf =>
      intro hΓ _ τ_r hr
      subst h₀ h₁
      exact .inr ⟨τ_r, hr, .refl rfl rfl (hr.noForbidden hΓ hnf)⟩
  | literalValue h₀ _ =>
      intro _ _ τ_r hr
      subst h₀
      cases hr
  | transRule h₁ h₂ ih₁ ih₂ =>
      intro hΓ hw τ_r hr
      rcases ih₁ hΓ.toSeal hw hr with h | ⟨τ₁r, hr₁, h⟩
      · exact .inl (.transRule h h₂)
      · rcases ih₂ hΓ.toSeal (h₁.wf_fwd hD hw) hr₁ with h' | ⟨τ'r, hr', h'⟩
        · exact .inl (.transRule h h')
        · exact .inr ⟨τ'r, hr', .transRule h h'⟩
  | mutBorrow h₀ =>
      intro _ _ τ_r hr
      subst h₀
      cases hr
  | shrBorrow h₀ =>
      intro _ _ τ_r hr
      subst h₀
      cases hr
  | mutLoan h₀ h₁ hle hnf hs ih =>
      intro hΓ hw τ_r hr
      subst h₀ h₁
      have hwτ := (Value.WellFormed.mutLoan_iff.mp hw).1
      rcases hr.inv_mutLoan with ⟨_, rfl⟩ | ⟨T', hT, rfl⟩
      · exact .inl (.mutLoan rfl rfl (hΓ.le _) ⟨hΓ.notForbidden, hnf.2⟩ hs)
      · rcases ih hΓ.toSeal hwτ hT with h | ⟨τ'r, hr', h⟩
        · exact .inl (.mutLoan rfl rfl hle hnf h)
        · exact .inr ⟨_, .underMutLoan _ hr', .mutLoan rfl rfl hle hnf h⟩
  | resBorrow h₀ =>
      intro _ _ τ_r hr
      subst h₀
      cases hr
  | resBorrowActivate h₀ =>
      intro _ _ τ_r hr
      subst h₀
      cases hr
  | resBorrowRight h₀ =>
      intro _ _ τ_r hr
      subst h₀
      cases hr
  | resLoan h₀ h₁ ha hb hnf hp hc hf _ _ ihf =>
      intro hΓ hw τ_r hr
      subst h₀ h₁
      have hwf := (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2.1
      rcases hr.inv_resLoan with ⟨_, rfl⟩ | ⟨T', hT, rfl⟩
      · exact .inl (.resLoan rfl rfl ha (hΓ.le _)
          ⟨hnf.1, hnf.2.1, hΓ.notForbidden, hnf.2.2.2⟩ hp hc hf)
      · rcases ihf hΓ.toSeal hwf hT with h | ⟨τ'r, hr', h⟩
        · exact .inl (.resLoan rfl rfl ha hb hnf hp hc h)
        · exact .inr ⟨_, .underResLoan _ _ _ _ hr', .resLoan rfl rfl ha hb hnf hp hc h⟩
  | resLoanActivate h₀ h₁ hne hdead hle hnf hcomp hfg hf ihf =>
      intro hΓ hw τ_r hr
      subst h₀ h₁
      have hwf := (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2.1
      rcases hr.inv_resLoan with ⟨_, rfl⟩ | ⟨T', hT, rfl⟩
      · exact .inl (.resLoanActivate rfl rfl hne hdead (hΓ.le _) ⟨hΓ.notForbidden, hnf.2⟩
          hcomp hfg hf)
      · have hcomp' := hcomp.trans (hT.compat hwf)
        rcases ihf hΓ.toSeal hwf hT with h | ⟨τ'r, hr', h⟩
        · exact .inl (.resLoanActivate rfl rfl hne hdead hle hnf hcomp' hfg h)
        · exact .inr ⟨_, .underMutLoan _ hr',
            .resLoanActivate rfl rfl hne hdead hle hnf hcomp' hfg h⟩
  | resLoanDeadRight h₀ h₁ hne hdead hnfβ hnfp hnfc hpc hcf =>
      intro hΓ hw τ_r hr
      subst h₀ h₁
      have hwf := (Value.WellFormed.mutLoan_iff.mp hw).1
      rcases hr.inv_mutLoan with ⟨hβ, rfl⟩ | ⟨T', hT, rfl⟩
      · rw [LftVar.monadLift_inj] at hβ
        subst hβ
        exact .inr ⟨_, .resLoan _ _ _ _,
          .resLoanDeadRight rfl rfl hne hdead hΓ.notForbidden hnfp hnfc hpc hcf⟩
      · exact .inr ⟨_, .underResLoan _ _ _ _ hT,
          .resLoanDeadRight rfl rfl hne hdead hnfβ hnfp hnfc hpc (hcf.trans (hT.compat hwf))⟩
  | shrLoan h₀ h₁ hle hnf hs ih =>
      intro hΓ hw τ_r hr
      subst h₀ h₁
      have hwτ := (Value.WellFormed.shrLoan_iff.mp hw).1
      obtain ⟨T', hT, rfl⟩ := hr.inv_shrLoan
      rcases ih (hΓ.toRestrict _) hwτ hT with h | ⟨τ'r, hr', h⟩
      · exact .inl (.shrLoan rfl rfl hle hnf h)
      · exact .inr ⟨_, .underShrLoan _ hr', .shrLoan rfl rfl hle hnf h⟩
  | shrLoanSubsumed h₀ h₁ hne hβ hle hnf hs ih =>
      intro hΓ hw τ_r hr
      subst h₀ h₁
      have hwτ := (Value.WellFormed.shrLoan_iff.mp hw).1
      obtain ⟨T', hT, rfl⟩ := hr.inv_shrLoan
      rcases ih (hΓ.toRestrict _) hwτ hT with h | ⟨τ'r, hr', h⟩
      · exact .inl (.shrLoanSubsumed rfl rfl hne hβ hle hnf h)
      · exact .inr ⟨τ'r, hr', .shrLoanSubsumed rfl rfl hne hβ hle hnf h⟩
  | box h₀ =>
      intro _ _ τ_r hr
      subst h₀
      cases hr
  | bot h₀ h₁ hfg hcomp hfn =>
      intro hΓ hw τ_r hr
      subst h₀ h₁
      exact .inl (.bot rfl rfl (ExtForgettable.deadLoanRaise hr hΓ hfg)
        (hcomp.trans (hr.compat hw)) (fun hm => (hr.not_bot (hfn hm)).elim))
  | mutLoanDeadLeft h₀ h₁ hne hdead hs ih =>
      intro hΓ hw τ_r hr
      subst h₀ h₁
      have hwτ := (Value.WellFormed.mutLoan_iff.mp hw).1
      rcases hr.inv_mutLoan with ⟨_, rfl⟩ | ⟨T', hT, rfl⟩
      · exact .inl (.mutLoanDeadLeft rfl rfl hne hΓ.1 hs)
      · rcases ih hΓ hwτ hT with h | ⟨τ'r, hr', h⟩
        · exact .inl (.mutLoanDeadLeft rfl rfl hne hdead h)
        · exact .inr ⟨τ'r, hr', .mutLoanDeadLeft rfl rfl hne hdead h⟩
  | shrLoanDeadLeft h₀ h₁ hne hdead hs ih =>
      intro hΓ hw τ_r hr
      subst h₀ h₁
      have hwτ := (Value.WellFormed.shrLoan_iff.mp hw).1
      obtain ⟨T', hT, rfl⟩ := hr.inv_shrLoan
      rcases ih (hΓ.toRestrict _) hwτ hT with h | ⟨τ'r, hr', h⟩
      · exact .inl (.shrLoanDeadLeft rfl rfl hne hdead h)
      · exact .inr ⟨τ'r, hr', .shrLoanDeadLeft rfl rfl hne hdead h⟩
  | mutLoanRight h₀ h₁ hne hnf hs hfg ih =>
      intro hΓ hw τ_r hr
      subst h₀ h₁
      have hfg' := ExtForgettable.deadLoanRaise hr hΓ hfg
      rcases ih (hΓ.toSeal.toKill _) hw hr with h | ⟨τ'r, hr', h⟩
      · exact .inl (.mutLoanRight rfl rfl hne hnf h hfg')
      · exact .inr ⟨_, .underMutLoan _ hr', .mutLoanRight rfl rfl hne hnf h hfg'⟩
  | mutLoanSame h₀ h₁ hnf hs ih =>
      intro hΓ hw τ_r hr
      subst h₀ h₁
      rcases ih hΓ.toSeal hw hr with h | ⟨τ'r, hr', h⟩
      · exact .inl (.mutLoanSame rfl rfl hnf h)
      · exact .inr ⟨_, .underMutLoan _ hr', .mutLoanSame rfl rfl hnf h⟩
  | shrLoanRight h₀ h₁ hnf hs ih =>
      intro hΓ hw τ_r hr
      subst h₀ h₁
      rcases ih (hΓ.toRestrict _) hw hr with h | ⟨τ'r, hr', h⟩
      · exact .inl (.shrLoanRight rfl rfl hnf h)
      · exact .inr ⟨_, .underShrLoan _ hr', .shrLoanRight rfl rfl hnf h⟩
  | tuple h₀ =>
      intro _ _ τ_r hr
      subst h₀
      cases hr
  | adt h₀ =>
      intro _ _ τ_r hr
      subst h₀
      cases hr
  | cons h₀ =>
      intro _ _ τ_r hr
      subst h₀
      cases hr
  | consAdt h₀ =>
      intro _ _ τ_r hr
      subst h₀
      cases hr
  | adtStruct h₀ =>
      intro _ _ τ_r hr
      subst h₀
      cases hr
  | fnPtr _ _ _ _ hrd =>
      intro _ _ τ_r hr
      exact (hr.replaceDead_ne_fnPtr hrd).elim
  | symbolicElim h₀ =>
      intro _ _ τ_r hr
      subst h₀
      cases hr
  | symbolicSubtype h₀ =>
      intro _ _ τ_r hr
      subst h₀
      cases hr
  | ifThenElse h₀ =>
      intro _ _ τ_r hr
      subst h₀
      cases hr
  | sharedShrLoanLeft h₀ h₁ hm hs ih =>
      intro hΓ hw τ_r hr
      subst h₀ h₁
      have hwτ := (Value.WellFormed.shrLoan_iff.mp hw).1
      obtain ⟨T', hT, rfl⟩ := hr.inv_shrLoan
      rcases ih (hΓ.toRestrict _) hwτ hT with h | ⟨τ'r, hr', h⟩
      · exact .inl (.sharedShrLoanLeft rfl rfl hm h)
      · exact .inr ⟨τ'r, hr', .sharedShrLoanLeft rfl rfl hm h⟩
  | sharedBot h₀ h₁ hm hcomp =>
      intro _ hw τ_r hr
      subst h₀ h₁
      exact .inl (.sharedBot rfl rfl hm ((hr.compat hw).symm.trans hcomp))
  | sharedMutLoanRight h₀ h₁ hm hnf hs ih =>
      intro hΓ hw τ_r hr
      subst h₀ h₁
      rcases ih (hΓ.toSeal.toKill _) hw hr with h | ⟨τ'r, hr', h⟩
      · exact .inl (.sharedMutLoanRight rfl rfl hm hnf h)
      · exact .inr ⟨_, .underMutLoan _ hr', .sharedMutLoanRight rfl rfl hm hnf h⟩
  | sharedResLoan h₀ h₁ hm ha hb hnf hcp hc hf _ ihf =>
      intro hΓ hw τ_r hr
      subst h₀ h₁
      have hwf := (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2.1
      rcases hr.inv_resLoan with ⟨_, rfl⟩ | ⟨T', hT, rfl⟩
      · exact .inl (.sharedResLoan rfl rfl hm ha (hΓ.le _)
          ⟨hnf.1, hnf.2.1, hΓ.notForbidden, hnf.2.2.2⟩ hcp hc hf)
      · rcases ihf hΓ.toSeal hwf hT with h | ⟨τ'r, hr', h⟩
        · exact .inl (.sharedResLoan rfl rfl hm ha hb hnf hcp hc h)
        · exact .inr ⟨_, .underResLoan _ _ _ _ hr', .sharedResLoan rfl rfl hm ha hb hnf hcp hc h⟩
  | sharedResLoanActivate h₀ h₁ hm hdead hnfβ hpc hcf =>
      intro hΓ hw τ_r hr
      subst h₀ h₁
      have hwf := (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2.1
      rcases hr.inv_resLoan with ⟨hβ, rfl⟩ | ⟨T', hT, rfl⟩
      · rw [LftVar.monadLift_inj] at hβ
        subst hβ
        exact .inr ⟨_, .mutLoan _,
          .sharedResLoanActivate rfl rfl hm hdead hΓ.notForbidden hpc hcf⟩
      · exact .inr ⟨_, .underMutLoan _ hT,
          .sharedResLoanActivate rfl rfl hm hdead hnfβ hpc (hcf.trans (hT.compat hwf))⟩
  | mutBorrowExists h₀ =>
      intro _ _ τ_r hr
      subst h₀
      cases hr
  | sharedMutLoanExists h₀ h₁ hm hle hnf hs ih =>
      intro hΓ hw τ_r hr
      subst h₀ h₁
      have hwτ := (Value.WellFormed.mutLoan_iff.mp hw).1
      rcases hr.inv_mutLoan with ⟨_, rfl⟩ | ⟨T', hT, rfl⟩
      · exact .inl (.sharedMutLoanExists rfl rfl hm hle ⟨hΓ.notForbidden, hnf.2⟩ hs)
      · rcases ih hΓ.toSeal hwτ hT with h | ⟨τ'r, hr', h⟩
        · exact .inl (.sharedMutLoanExists rfl rfl hm hle hnf h)
        · exact .inr ⟨_, .underMutLoan _ hr', .sharedMutLoanExists rfl rfl hm hle hnf h⟩
  | sharedResLoanExists h₀ h₁ hm ha hle hnf hcp hc hf _ ihf =>
      intro hΓ hw τ_r hr
      subst h₀ h₁
      have hwf := (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2.1
      rcases hr.inv_resLoan with ⟨_, rfl⟩ | ⟨T', hT, rfl⟩
      · exact .inl (.sharedResLoanExists rfl rfl hm ha hle
          ⟨hnf.1, hnf.2.1, hnf.2.2.1, hΓ.notForbidden, hnf.2.2.2.2⟩ hcp hc hf)
      · rcases ihf hΓ.toSeal hwf hT with h | ⟨τ'r, hr', h⟩
        · exact .inl (.sharedResLoanExists rfl rfl hm ha hle hnf hcp hc h)
        · exact .inr ⟨_, .underResLoan _ _ _ _ hr',
            .sharedResLoanExists rfl rfl hm ha hle hnf hcp hc h⟩
  | sharedResBorrowExists h₀ =>
      intro _ _ τ_r hr
      subst h₀
      cases hr
  | sharedAdtStructView h₀ =>
      intro _ _ τ_r hr
      subst h₀
      cases hr
  | sharedConsAdtView h₀ =>
      intro _ _ τ_r hr
      subst h₀
      cases hr

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- `BC.ExtSubtype.deadLoanRaise` along the steps of a chain (given as its sequence of types
    and of bound sets): the raised source reaches the target or the raised target, through the
    same bound sets. -/
private theorem chainSteps_deadLoanRaise (hD : D.WellFormed) {Δ : TyVarCtx} {β₀ : Lifetime}
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {m : BC.ExtSubtypeMode} :
    ∀ (n : Nat) (τs : Fin (n + 1) → BC.Value) (Xs : Fin n → Finset Lifetime),
      (∀ i, BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ Xs i)) Α m
        (τs i.castSucc) (τs i.succ)) →
      (∀ i, BC.DeadRaiseCtx β₀ (Γ.withExists (Γ.exists ∪ Xs i))) →
      (τs 0).WellFormed D Δ.toBC → ∀ {τ_r : BC.Value}, BC.DeadLoanRaise β₀ (τs 0) τ_r →
      ∃ x, (x = τs (Fin.last n) ∨ BC.DeadLoanRaise β₀ (τs (Fin.last n)) x) ∧
        ∃ σ : Fin (n + 1) → BC.Value, σ 0 = τ_r ∧ σ (Fin.last n) = x ∧
          ∀ i, BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ Xs i)) Α m
            (σ i.castSucc) (σ i.succ)
  | 0, _, _, _, _, _, τ_r, hr => ⟨τ_r, .inr hr, fun _ => τ_r, rfl, rfl, fun i => i.elim0⟩
  | n + 1, τs, Xs, hsteps, hΓ, hw, τ_r, hr => by
      have hstep₀ : BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ Xs 0)) Α m
          (τs 0) (τs (0 : Fin (n + 1)).succ) := hsteps 0
      have hrest : ∀ i : Fin n, BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ Xs i.succ)) Α m
          ((fun j : Fin (n + 1) => τs j.succ) i.castSucc)
          ((fun j : Fin (n + 1) => τs j.succ) i.succ) := fun i => hsteps i.succ
      rcases hstep₀.deadLoanRaise hD (hΓ 0) hw hr with h | ⟨τ₁r, hr₁, h⟩
      case inl =>
        refine ⟨τs (Fin.last (n + 1)), .inl rfl,
          Fin.cons τ_r (fun j : Fin (n + 1) => τs j.succ), rfl, ?_, ?_⟩
        · rw [← Fin.succ_last]
          exact Fin.cons_succ (α := fun _ => BC.Value) τ_r _ (Fin.last n)
        · intro i
          induction i using Fin.cases with
          | zero =>
            have e : (0 : Fin (n + 1)).castSucc = 0 := rfl
            rw [e, Fin.cons_zero, Fin.cons_succ]
            exact h
          | succ i =>
            have e : i.succ.castSucc = i.castSucc.succ := rfl
            rw [e, Fin.cons_succ, Fin.cons_succ]
            exact hsteps i.succ
      case inr =>
        obtain ⟨x, hx, σ, hσ0, hσn, hσ⟩ := chainSteps_deadLoanRaise hD n
          (fun j : Fin (n + 1) => τs j.succ) (fun i => Xs i.succ) hrest (fun i => hΓ i.succ)
          (hstep₀.wf_fwd hD hw) hr₁
        refine ⟨x, ?_, Fin.cons τ_r σ, rfl, ?_, ?_⟩
        · rw [← Fin.succ_last]
          exact hx
        · rw [← Fin.succ_last, Fin.cons_succ]
          exact hσn
        · intro i
          induction i using Fin.cases with
          | zero =>
            have e : (0 : Fin (n + 1)).castSucc = 0 := rfl
            rw [e, Fin.cons_zero, Fin.cons_succ, hσ0]
            exact h
          | succ i =>
            have e : i.succ.castSucc = i.castSucc.succ := rfl
            rw [e, Fin.cons_succ, Fin.cons_succ]
            exact hσ i

/-- **Raising the lifetime `∅` of a loan along a chain**, in contexts where the raised lifetime
    `β₀` is dead and is neither forbidden nor bound: the raised source has a chain, through the
    same bound sets, to the target or to the target raised at the position the chain carries
    the loan to. -/
theorem Chain.deadLoanRaise (hD : D.WellFormed) {Δ : TyVarCtx} {β₀ : Lifetime}
    {Γ : BC.ExtLftCtx} {Y : LftMultiset} {Α : BC.LftSet} {m : BC.ExtSubtypeMode}
    {τ τ' τ_r : BC.Value} (h : Chain D Δ Γ Y Α m τ τ')
    (hd : BC.LftDead Γ.ctx (some β₀)) (hnf : β₀ ∉ Γ.forbidden) (hY : Y.count β₀ = 0)
    (hw : τ.WellFormed D Δ.toBC) (hr : BC.DeadLoanRaise β₀ τ τ_r) :
    ∃ x, (x = τ' ∨ BC.DeadLoanRaise β₀ τ' x) ∧ Chain D Δ Γ Y Α m τ_r x := by
  obtain ⟨n, τs, Xs, h0, hn, hX, hsteps⟩ := h
  subst h0 hn
  have hΓ : ∀ i, BC.DeadRaiseCtx β₀ (Γ.withExists (Γ.exists ∪ Xs i)) := by
    intro i
    refine ⟨hd, fun hm => ?_⟩
    simp only [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.withExists, Finset.mem_union] at hm
    rcases hm with (hm | hm) | hm
    · exact hnf (Finset.mem_union_left _ hm)
    · have hb := LftMultiset.Covers.bounds hX i β₀ hm
      rw [hY] at hb
      exact Nat.lt_irrefl 0 hb
    · exact hnf (Finset.mem_union_right _ hm)
  obtain ⟨x, hx, σ, hσ0, hσn, hσ⟩ := chainSteps_deadLoanRaise hD n τs Xs hsteps hΓ hw hr
  exact ⟨x, hx, n, σ, Xs, hσ0, hσn, hX, hσ⟩

/-- **Raising the lifetime `∅` of a loan in a `chain_forget`**, in a context where the raised
    lifetime `β₀` is dead, is not forbidden and is not in the binding budget `U`. -/
theorem chainForget.deadLoanRaise (hD : D.WellFormed) {Δ : TyVarCtx} {β₀ : Lifetime}
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {U : Multiset Lifetime}
    {inside : Bool} {τ τ_r : BC.Value} (h : chainForget D Δ Γ μ Α U inside τ)
    (hd : BC.LftDead Γ.ctx (some β₀)) (hnf : β₀ ∉ Γ.forbidden) (hU : β₀ ∉ U)
    (hw : τ.WellFormed D Δ.toBC) (hr : BC.DeadLoanRaise β₀ τ τ_r) :
    chainForget D Δ Γ μ Α U inside τ_r := by
  obtain ⟨Y₁, X, τ', hY, hc, hch, hf⟩ := h
  have hY₁ : (LftMultiset.ofMultiset Y₁).count β₀ = 0 := by
    rw [LftMultiset.count_ofMultiset, Multiset.count_eq_zero]
    exact fun hm => hU (Multiset.mem_of_le ((Multiset.le_add_right _ _).trans hY) hm)
  obtain ⟨x, hx, hch'⟩ := hch.deadLoanRaise hD hd hnf hY₁ hw hr
  refine ⟨Y₁, X, x, hY, hc, hch', ?_⟩
  rcases hx with rfl | hx
  case inl => exact hf
  case inr =>
    refine BC.ExtForgettable.deadLoanRaise hx ⟨hd, fun hm => ?_⟩ hf
    simp only [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.withExists, Finset.mem_union] at hm
    rcases hm with (hm | hm) | hm
    · exact hnf (Finset.mem_union_left _ hm)
    · exact hU (Multiset.mem_of_le ((Multiset.le_add_left _ _).trans hY) hm)
    · exact hnf (Finset.mem_union_right _ hm)

/-- `chainForget.deadLoanRaise` at a mutable loan: the `chain_forget` of `&∅ mut L` gives that
    of `&β₀ mut L`. -/
theorem chainForget.deadLoanRaise_mutLoan (hD : D.WellFormed) {Δ : TyVarCtx} {β₀ : Lifetime}
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {U : Multiset Lifetime}
    {inside : Bool} {L : BC.Value}
    (h : chainForget D Δ Γ μ Α U inside (.mutLoan (none : Option Lifetime) L))
    (hd : BC.LftDead Γ.ctx (some β₀)) (hnf : β₀ ∉ Γ.forbidden) (hU : β₀ ∉ U)
    (hw : L.WellFormed D Δ.toBC) :
    chainForget D Δ Γ μ Α U inside (.mutLoan (some β₀) L) :=
  h.deadLoanRaise hD hd hnf hU
    (BC.Value.WellFormed.mutLoan_iff.mpr ⟨hw, by simp [BC.LftVar.ClosedIn]⟩) (.mutLoan L)

end BorrowCheck.LLBCA

end
