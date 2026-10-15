/-
  BorrowCheck.LLBCA.Proofs.Sim.Call.CallPtrNoHard — the output of a call
  through a function pointer has no hard head at the fresh lifetime `γ`.

  After `Eval-CallPtr`, the output `v` of the simulated `Eval-Call` is written
  at the destination. Its BC view is below the visible output type, which is
  callable in the caller's context `Γ`: every lifetime of the target is live in
  `Γ`. Then no hard head of `v` has lifetime `γ`: a borrow's initial lifetime is
  above its current one, which is above a lifetime of `Γ`, and nothing of `Γ` is
  below `γ` in `Γ.freshBelow γ`; loans, `⊥` and conditional values cannot be
  below a callable type; folded fields are typed by field types below the
  callable fields of the target; type-variable payloads are frozen.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.CallPtrReduction
public import BorrowCheck.BC.Proofs.ToShared

@[expose] public section

namespace BorrowCheck.LLBCA.Call

open BorrowCheck.BC (LftCtx)

/-! ### Inverting a trans-free derivation towards a callable target -/

/-- Every type of `ts` is below a type that is callable at `P`. -/
private def FieldsBelowCallable (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (P : Option BC.LftVar → Prop)
    (Γ : LftCtx) (Α : BC.LftSet) (ts : List BC.Value) : Prop :=
  ∀ t ∈ ts, ∃ t', BC.Subtype D Δ Γ Α t t' ∧ BC.CallWF D Δ P t'

/-- What a deep trans-free derivation `a ≤ U` towards a type `U` callable at `P`
    reveals about its source `a`, by shape of `a`. -/
private def CallInv (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (P : Option BC.LftVar → Prop) (Γ : LftCtx)
    (Α : BC.LftSet) : BC.Value → BC.Value → Prop
  | .mutBorrow α _ c, _ => ∃ β c', BC.LftLe Γ β α ∧ P β ∧
      BC.Subtype D Δ Γ (BC.LftSet.filterLe Γ α Α) c c' ∧ BC.CallWF D Δ P c'
  | .shrBorrow α _, _ => ∃ β, BC.LftLe Γ β α ∧ P β
  | .mutLoan α t, U => BC.LftDead Γ α ∧ BC.SubtypeDTF D Δ Γ Α t U
  | .shrLoan _ t, U => BC.Subtype D Δ Γ Α t U
  | .resBorrow α p β f, U => BC.LftDead Γ α ∧ BC.Subtype D Δ Γ Α (.mutBorrow β f p) U
  | .resLoan _ _ _ β f, U => BC.SubtypeDTF D Δ Γ Α (.mutLoan β f) U
  | .box t, _ => ∃ t', BC.Subtype D Δ Γ Α t t' ∧ BC.CallWF D Δ P t'
  | .tuple ts, _ => FieldsBelowCallable D Δ P Γ Α ts
  | .cons _ _ _ us, _ => FieldsBelowCallable D Δ P Γ Α us
  | .adt T αs τs, _ => ∀ T_d n, D.HasTypeDecl T T_d → n < T_d.constructors.length →
      FieldsBelowCallable D Δ P Γ Α (T_d.fieldTypes n αs τs)
  | .bot _, _ => False
  | .ifThenElse .., _ => False
  | _, _ => True

/-- A callable well-formed type satisfies `CallInv` towards itself. -/
private theorem CallInv.refl {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {P : Option BC.LftVar → Prop} {Γ : LftCtx} {Α : BC.LftSet} {a : BC.Value}
    (h : BC.CallWF D Δ P a) : CallInv D Δ P Γ Α a a := by
  obtain ⟨hc, hw⟩ := h
  cases a with
  | lit | var | symbolic | fnPtr => trivial
  | mutBorrow α p c =>
      simp only [BC.Value.CallableAt] at hc
      have hw' := BC.Value.WellFormed.mutBorrow_iff.mp hw
      exact ⟨α, c, .refl rfl, BC.LftVar.orBound_of_LC hc.1, .refl rfl,
        hc.2.2, hw'.2.2.1⟩
  | shrBorrow α t =>
      simp only [BC.Value.CallableAt] at hc
      exact ⟨α, .refl rfl,
        BC.LftVar.orBound_of_LC hc.1⟩
  | mutLoan | shrLoan | resBorrow | resLoan | bot | ifThenElse =>
      simp only [BC.Value.CallableAt] at hc
  | box t =>
      simp only [BC.Value.CallableAt] at hc
      exact ⟨t, .refl rfl, hc, BC.Value.WellFormed.box_iff.mp hw⟩
  | tuple ts =>
      simp only [BC.Value.CallableAt] at hc
      exact fun t ht => ⟨t, .refl rfl, hc t ht, BC.Value.WellFormed.tuple_iff.mp hw t ht⟩
  | cons T n ms us =>
      simp only [BC.Value.CallableAt] at hc
      exact fun u hu => ⟨u, .refl rfl, hc u hu, (BC.Value.WellFormed.cons_iff.mp hw).2.2 u hu⟩
  | adt T αs τs =>
      intro T_d n hd _ t ht
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
      exact ⟨_, .refl rfl, BC.CallWF.fields hD hd ⟨hc, hw⟩ k hk⟩

/-- **Inversion towards a callable target.** -/
private theorem SubtypeDTF.callInv {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {P : Option BC.LftVar → Prop} {Γ : LftCtx} {Α : BC.LftSet} {a U : BC.Value} :
    BC.SubtypeDTF D Δ Γ Α a U → a.WellFormedRec D Δ → BC.CallWF D Δ P U →
      CallInv D Δ P Γ Α a U
  | .refl he, _, hU => by
      subst he
      exact CallInv.refl hD hU
  | .literalValue he₀ _, _, _ | .symbolicElim he₀ _, _, _
  | .symbolicLeft he₀ _, _, _ | .fnPtr he₀ .., _, _ => by
      subst he₀
      trivial
  | .symbolicSubtype _ he₁ _, _, hU | .ifThenElse _ he₁ _ _, _, hU
  | .mutLoan _ he₁ _ _, _, hU | .shrLoan _ he₁ _ _, _, hU
  | .resLoan _ he₁ .., _, hU | .resBorrow _ he₁ .., _, hU
  | .resLoanRight he₁ .., _, hU | .resBorrowRight he₁ _, _, hU
  | .bot _ he₁ _ _, _, hU | .mutLoanRight _ he₁ _ _, _, hU
  | .mutLoanSame _ he₁ _, _, hU | .shrLoanRight _ he₁ _, _, hU => by
      subst he₁
      have hc := hU.1
      simp only [BC.Value.CallableAt] at hc
  | .mutBorrow he₀ he₁ hl _ hc, _, hU => by
      subst he₀ he₁
      obtain ⟨hU, hwU⟩ := hU
      simp only [BC.Value.CallableAt] at hU
      have hw' := BC.Value.WellFormed.mutBorrow_iff.mp hwU
      exact ⟨_, _, hl, BC.LftVar.orBound_of_LC hU.1, hc.toSubtype, hU.2.2,
        hw'.2.2.1⟩
  | .shrBorrow he₀ he₁ hl _, _, hU => by
      subst he₀ he₁
      obtain ⟨hU, hwU⟩ := hU
      simp only [BC.Value.CallableAt] at hU
      exact ⟨_, hl,
        BC.LftVar.orBound_of_LC hU.1⟩
  | .mutLoanDeadLeft he₀ he₁ hd h, _, _ => by
      subst he₀ he₁
      exact ⟨hd, h⟩
  | .shrLoanSubsumed he₀ he₁ _ _ h, _, _ | .shrLoanDeadLeft he₀ he₁ _ h, _, _ => by
      subst he₀ he₁
      exact h.toSubtype
  | .resBorrowLeft he₀ hd h, _, _ => by
      subst he₀
      exact ⟨hd, h.toSubtype⟩
  | .resLoanLeft he₀ _ _ _ _ _ h, _, _ => by
      subst he₀
      exact h
  | .box he₀ he₁ h, _, hU => by
      subst he₀ he₁
      obtain ⟨hU, hwU⟩ := hU
      simp only [BC.Value.CallableAt] at hU
      exact ⟨_, h.toSubtype, hU, BC.Value.WellFormed.box_iff.mp hwU⟩
  | .tuple he₀ he₁ hlen h, _, hU => by
      subst he₀ he₁
      obtain ⟨hU, hwU⟩ := hU
      simp only [BC.Value.CallableAt] at hU
      intro t ht
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      exact ⟨_, (h i hi).toSubtype, hU _ (List.getElem_mem (hlen ▸ hi)),
        BC.Value.WellFormed.tuple_iff.mp hwU _ (List.getElem_mem (hlen ▸ hi))⟩
  | .cons he₀ he₁ _ _ hlen h, _, hU => by
      subst he₀ he₁
      obtain ⟨hU, hwU⟩ := hU
      simp only [BC.Value.CallableAt] at hU
      intro t ht
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      exact ⟨_, (h i hi).toSubtype, hU _ (List.getElem_mem (hlen ▸ hi)),
        (BC.Value.WellFormed.cons_iff.mp hwU).2.2 _ (List.getElem_mem (hlen ▸ hi))⟩
  | .consAdt he₀ he₁ hd _ _ _ _ hτf hlen h, _, hU => by
      subst he₀ he₁ hτf
      intro t ht
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      exact ⟨_, (h i hi).toSubtype, BC.CallWF.fields hD hd hU i (hlen ▸ hi)⟩
  | .adt he₀ he₁ hd hlenα hα hlenτ h, hw, hU => by
      subst he₀ he₁
      intro T_d' n hd' _ t ht
      obtain rfl := hd.unique hd'
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
      exact ⟨_, (BC.SubtypeDTF.adt_fields hD hd hw hlenα hα hlenτ h
        (.inr (BC.Value.WellFormed.adt_iff.mp hU.2).2.2) n k hk).toSubtype,
        BC.CallWF.fields hD hd hU k _⟩
  | .adtStruct he₀ he₁ hd _ hone _ _ hτf hlen h, _, hU => by
      subst he₀ he₁
      intro T_d' n hd' hn t ht
      obtain rfl := hd.unique hd'
      obtain rfl : n = 0 := by omega
      rw [hτf] at ht
      obtain ⟨hU, hwU⟩ := hU
      simp only [BC.Value.CallableAt] at hU
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
      exact ⟨_, (h k hk).toSubtype, hU _ (List.getElem_mem (hlen ▸ hk)),
        (BC.Value.WellFormed.cons_iff.mp hwU).2.2 _ (List.getElem_mem (hlen ▸ hk))⟩
  | .adtStructAdt he₀ he₁ hd hone _ _ _ _ h, _, hU => by
      subst he₀ he₁
      intro T_d' n hd' hn t ht
      obtain rfl := hd.unique hd'
      obtain rfl : n = 0 := by omega
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
      exact ⟨_, (h k hk).toSubtype, BC.CallWF.fields hD hd hU k _⟩

/-- The inversion at a mutable loan, from a well-formed callable target. -/
private theorem SubtypeDTF.mutLoan_callable {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {P : Option BC.LftVar → Prop} {Γ : LftCtx} {Α : BC.LftSet} {β : Option BC.LftVar}
    {f U : BC.Value} (h : BC.SubtypeDTF D Δ Γ Α (.mutLoan β f) U)
    (hU : BC.CallWF D Δ P U) : BC.LftDead Γ β ∧ BC.SubtypeDTF D Δ Γ Α f U :=
  SubtypeDTF.callInv hD h ((h.wellFormedRec_iff hD).mpr hU.2.toRec) hU

/-! ### Lifetimes of `Γ.freshBelow γ` -/

/-- A lifetime of `Γ.freshBelow γ` above a live lifetime of `Γ` is live in `Γ`. -/
private theorem LftLive.of_freshBelow_le {Γ : LftCtx} {γ : Lifetime} (hγ : γ ∉ Γ.live)
    {β : Option BC.LftVar} {a : Lifetime} (hβ : BC.LftLiveNonempty Γ β)
    (hle : BC.LftLe (Γ.freshBelow γ) β (some a)) (ha : BC.LftLive (Γ.freshBelow γ) a) :
    BC.LftLive Γ a := by
  rcases β with _ | (l | b)
  · exact hβ.elim
  · have hl : l ∈ Γ.live := hβ
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · rcases BC.LftLe.freshBelow_to_fresh hγ hle rfl with he | hd
      · cases he
        exact absurd hl hγ
      · cases hd with
        | mem hn => exact absurd (Finset.mem_insert_of_mem hl) hn
    · exact ha'
  · exact hβ.elim

/-- A live lifetime of `Γ` is not dead in `Γ.freshBelow γ`. -/
private theorem LftLiveNonempty.not_dead_freshBelow {Γ : LftCtx} {γ : Lifetime}
    {β : Option BC.LftVar} (hβ : BC.LftLiveNonempty Γ β) :
    ¬ BC.LftDead (Γ.freshBelow γ) β := by
  intro hd
  cases hd with
  | empty => exact hβ
  | mem hn => exact hn (Finset.mem_insert_of_mem hβ)

/-- A live lifetime is not dead. -/
private theorem LftLive.not_dead {Γ : LftCtx} {a : Lifetime} (ha : BC.LftLive Γ a) :
    ¬ BC.LftDead Γ (some a) := by
  intro hd
  cases hd with
  | mem hn => exact hn ha

/-! ### Frozen values -/

private theorem Values.NoHardPendingIn.of_get {Γ : LftCtx} {vs : List Value}
    (h : ∀ i (hi : i < vs.length), vs[i].NoHardPendingIn Γ) : Values.NoHardPendingIn Γ vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp), ih (fun i hi => h (i + 1) (by simpa using hi))⟩

/-- A value frozen in `Ξ` has its hard lifetimes among the frozen lifetimes of `Ξ`. -/
private theorem Value.Frozen.noHardPendingIn {Γ Ξ : LftCtx} (hfr : ∀ a ∈ Ξ.frozen, BC.LftLive Γ a)
    (v : Value) (hv : v.Frozen Ξ) : v.NoHardPendingIn Γ := by
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      subst hsize
      cases v with
      | lit | fnPtr | deadMutBorrow | deadShrBorrow => trivial
      | var _ w =>
          exact ih _ (by simp; omega) w hv rfl
      | box w =>
          exact ih _ (by simp) w hv rfl
      | fakeMutLoan _ w =>
          exact ih _ (by simp; omega) w hv.2 rfl
      | shrLoan _ _ _ w =>
          exact ih _ (by simp; omega) w hv.2 rfl
      | activatedResBorrow _ _ _ _ w =>
          exact ih _ (by simp; omega) w hv.2.2.1 rfl
      | activatedResLoan _ _ _ _ _ w =>
          exact ih _ (by simp; omega) w hv.2.2.1 rfl
      | cyclicMutBorrow _ _ _ _ _ _ _ w =>
          exact ih _ (by simp; omega) w hv.2.2.2.2.2 rfl
      | ifThenElse _ _ w _ _ =>
          exact ih _ (by simp; omega) w hv.1 rfl
      | bot o _ =>
          cases o with
          | none => trivial
          | some w => exact ih _ (by simp; omega) w hv rfl
      | mutLoan => exact ⟨hfr _ hv.1, hfr _ hv.2.1⟩
      | mutBorrow _ _ _ _ _ w =>
          exact ⟨hfr _ hv.1, ih _ (by simp; omega) w hv.2.2.2.2 rfl⟩
      | cyclicMutLoan => exact hv.elim
      | virtualMutLoan _ _ w =>
          exact ⟨hfr _ hv.1, hfr _ hv.2.1, ih _ (by simp; omega) w hv.2.2.1 rfl⟩
      | shrBorrow => exact hfr _ hv.1
      | resBorrow => exact ⟨hfr _ hv.1, hfr _ hv.2.1, hfr _ hv.2.2.1⟩
      | cyclicResBorrow => exact hfr _ hv.1
      | resLoan _ _ _ _ _ w =>
          exact ⟨hfr _ hv.1, hfr _ hv.2.2.1, hfr _ hv.2.2.1, ih _ (by simp; omega) w hv.2.2.2.2.1 rfl⟩
      | cyclicResLoan _ _ _ _ _ _ _ w =>
          exact ⟨hfr _ hv.1, hfr _ hv.2.1, ih _ (by simp; omega) w hv.2.2.1 rfl⟩
      | tuple vs =>
          refine Values.NoHardPendingIn.of_get fun i hi => ih _ ?_ _ (Values.Frozen.get hv i hi) rfl
          have := List.sizeOf_lt_of_mem (List.getElem_mem hi)
          simp only [Value.tuple.sizeOf_spec]
          omega
      | adt _ _ _ _ _ vs =>
          refine Values.NoHardPendingIn.of_get fun i hi =>
            ih _ ?_ _ (Values.Frozen.get hv.1 i hi) rfl
          have := List.sizeOf_lt_of_mem (List.getElem_mem hi)
          simp only [Value.adt.sizeOf_spec]
          omega

/-- Composition of two derivations at different sets `Α`. -/
private theorem Subtype.trans_union {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : LftCtx}
    {Α₁ Α₂ : BC.LftSet} {a b c : BC.Value} (h₁ : BC.Subtype D Δ Γ Α₁ a b)
    (h₂ : BC.Subtype D Δ Γ Α₂ b c) : BC.Subtype D Δ Γ (Α₁ ∪ Α₂) a c :=
  .transRule (h₁.mono_alpha Finset.subset_union_left) (h₂.mono_alpha Finset.subset_union_right)

/-- **No hard `γ` in a value below a callable type.** -/
theorem Value.noHard_of_callable_bound {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {γ : Lifetime} (hD : D.WellFormed) (hγ : γ ∉ Γ.live)
    {v : Value} {Α Α' : BC.LftSet} {allowDead : Bool} {T : BC.Value}
    (hw : v.WellFormed D Δ (Γ.freshBelow γ) Α allowDead)
    (hl : v.AllValidLifetimes (Γ.freshBelow γ))
    (hs : BC.Subtype D Δ.toBC (Γ.freshBelow γ) Α' v.toBC T)
    (hT : BC.CallWF D Δ.toBC (BC.LftLiveNonempty Γ) T) :
    v.NoHardPendingIn Γ := by
  induction hsize : sizeOf v using Nat.strong_induction_on
    generalizing v Α Α' allowDead T with
  | h n ih =>
      subst hsize
      have hwb := hw.toBC
      have hdtf := hs.toDeepTFRec hD hwb (Value.toBC_LCv hD hw hl) hT.2.1.toLCv
      have hinv := SubtypeDTF.callInv hD hdtf hwb hT
      have IH : ∀ w : Value, sizeOf w < sizeOf v →
          ∀ {Α Α' : BC.LftSet} {allowDead : Bool} {T : BC.Value},
            w.WellFormed D Δ (Γ.freshBelow γ) Α allowDead →
            w.AllValidLifetimes (Γ.freshBelow γ) →
            BC.Subtype D Δ.toBC (Γ.freshBelow γ) Α' w.toBC T →
            BC.CallWF D Δ.toBC (BC.LftLiveNonempty Γ) T → w.NoHardPendingIn Γ :=
        fun w hlt _ _ _ _ hw hl hs hT => ih _ hlt hw hl hs hT rfl
      clear ih
      cases v with
      | lit | fnPtr | deadMutBorrow | deadShrBorrow => trivial
      | var _ w =>
          obtain ⟨_, _, _, _, hfr, -⟩ := hw
          exact Value.Frozen.noHardPendingIn (Ξ := Γ.freshBelow γ) (fun _ ha => Γ.frozenLive ha) w hfr
      | tuple vs =>
          simp only [Value.toBC, CallInv] at hinv
          refine Values.NoHardPendingIn.of_get fun i hi => ?_
          obtain ⟨t', hsub, hc⟩ := hinv _ (List.mem_map_of_mem (List.getElem_mem hi))
          have hlt : sizeOf vs[i] < sizeOf (Value.tuple vs) := by
            have := List.sizeOf_lt_of_mem (List.getElem_mem hi)
            simp only [Value.tuple.sizeOf_spec]
            omega
          exact IH _ hlt (Values.WellFormed.get hw i hi) (Values.AllValidLifetimes.get hl i hi)
            hsub hc
      | mutLoan vis ℓ α₀ α τ_f τs =>
          cases vis with
          | false => exact (LftLive.not_dead hl.2.1 (hw.2.1 rfl)).elim
          | true =>
              simp only [Value.toBC, CallInv] at hinv
              exact (LftLive.not_dead hl.2.1 hinv.1).elim
      | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
          simp only [Value.toBC, CallInv] at hinv
          obtain ⟨β, c', hβle, hβ, hsub, hc⟩ := hinv
          obtain ⟨hle, -, -, hww, -⟩ := hw
          obtain ⟨hα₀, -, -, -, hlw⟩ := hl
          exact ⟨LftLive.of_freshBelow_le hγ hβ (hβle.trans hle) hα₀,
            IH w (by simp; omega) hww hlw hsub hc⟩
      | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
          have hd : BC.LftDead (Γ.freshBelow γ) α := by
            cases vis with
            | false => exact hw.1 rfl
            | true =>
                simp only [Value.toBC, CallInv] at hinv
                exact hinv.1
          cases α with
          | none => trivial
          | some a => exact (LftLive.not_dead hl.1 hd).elim
      | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c w =>
          simp only [Value.toBC, CallInv] at hinv
          obtain ⟨β', c', hβle, hβ', -, -⟩ := hinv
          exact (LftLiveNonempty.not_dead_freshBelow hβ' (hw.2.1.leDead hβle)).elim
      | virtualMutLoan α₀ α w τ_f τs =>
          simp only [Value.toBC, CallInv] at hinv
          exact (LftLive.not_dead hl.2.1 hinv.1).elim
      | fakeMutLoan α w =>
          simp only [Value.toBC, CallInv] at hinv
          exact IH w (by simp; omega) hw hl.2 hinv.2.toSubtype hT
      | shrLoan vis ℓ α w =>
          cases vis with
          | false =>
              simp only [Value.toBC] at hs
              exact IH w (by simp; omega) hw.2 hl.2 hs hT
          | true =>
              simp only [Value.toBC, CallInv] at hinv
              exact IH w (by simp; omega) hw.2 hl.2 hinv hT
      | shrBorrow ℓ α₀ τ₀ α τ =>
          simp only [Value.toBC, CallInv] at hinv
          obtain ⟨β, hβle, hβ⟩ := hinv
          exact LftLive.of_freshBelow_le hγ hβ (hβle.trans hw.1) hl.1
      | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
          cases res with
          | false => exact (LftLive.not_dead hl.2.1 (hw.2.2.2.1 rfl)).elim
          | true =>
              simp only [Value.toBC, CallInv] at hinv
              exact (LftLive.not_dead hl.2.1 hinv.1).elim
      | activatedResBorrow α τ_p β τ_f w =>
          simp only [Value.toBC, CallInv] at hinv
          obtain ⟨-, hww, hty⟩ := hw
          exact IH w (by simp; omega) hww hl.2.2.1 (Subtype.trans_union hty hinv.2) hT
      | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
          simp only [Value.toBC, CallInv] at hinv
          obtain ⟨β', c', hβle, hβ', -, -⟩ := hinv
          exact LftLive.of_freshBelow_le hγ hβ' (hβle.trans hw.1) hl.1
      | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
          obtain ⟨-, hβ₀β, -, -, -, -, -, -, hvis, -⟩ := hw
          obtain ⟨-, -, hβ₀, -⟩ := hl
          have hnd : ¬ BC.LftDead (Γ.freshBelow γ) β := fun hd =>
            LftLive.not_dead hβ₀ (hd.leDead hβ₀β)
          cases res with
          | true =>
              simp only [Value.toBC, CallInv] at hinv
              exact (hnd (SubtypeDTF.mutLoan_callable hD hinv hT).1).elim
          | false =>
              cases vis with
              | false => exact (hnd (hvis rfl)).elim
              | true =>
                  simp only [Value.toBC, CallInv] at hinv
                  exact (hnd hinv.1).elim
      | activatedResLoan α τ_p τ_c β τ_f w =>
          simp only [Value.toBC, CallInv] at hinv
          obtain ⟨-, -, hww, hty⟩ := hw
          exact IH w (by simp; omega) hww hl.2.2.1 (Subtype.trans_union hty hinv.toSubtype) hT
      | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
          cases vis with
          | false => exact (LftLive.not_dead hl.2.1 (hw.2.1 rfl)).elim
          | true =>
              simp only [Value.toBC, CallInv] at hinv
              exact (LftLive.not_dead hl.2.1 hinv.1).elim
      | box w =>
          simp only [Value.toBC, CallInv] at hinv
          obtain ⟨t', hsub, hc⟩ := hinv
          exact IH w (by simp) hw hl hsub hc
      | adt T n cons αs? τs vs =>
          obtain ⟨⟨T_d, hd, hcons, -, -, hn, hfields⟩, hwvs, -⟩ := hw
          have hlvs : Values.AllValidLifetimes (Γ.freshBelow γ) vs := by
            cases αs? with
            | none => exact hl
            | some αs => exact hl.2.2
          have hlt : ∀ i (hi : i < vs.length),
              sizeOf vs[i] < sizeOf (Value.adt T n cons αs? τs vs) := by
            intro i hi
            have := List.sizeOf_lt_of_mem (List.getElem_mem hi)
            simp only [Value.adt.sizeOf_spec]
            omega
          refine Values.NoHardPendingIn.of_get fun i hi => ?_
          cases cons with
          | true =>
              -- a constructor application: BC sees the fields
              simp only [Value.toBC, CallInv] at hinv
              obtain ⟨t', hsub, hc⟩ := hinv _ (List.mem_map_of_mem (List.getElem_mem hi))
              exact IH _ (hlt i hi) (Values.WellFormed.get hwvs i hi)
                (Values.AllValidLifetimes.get hlvs i hi) hsub hc
          | false =>
              /- a folded ADT: the fields have the declared field types, which are below
                 callable types -/
              cases αs? with
              | none => exact absurd (hcons.mpr rfl) Bool.false_ne_true
              | some αs =>
                  simp only [Value.toBC, CallInv] at hinv
                  obtain ⟨hlen, -, htyped⟩ := hfields _ rfl
                  have hi' : i < (T_d.fieldTypes n αs τs).length := by
                    have h := hlen ▸ hi
                    exact h
                  obtain ⟨t', hsub, hc⟩ := hinv T_d n hd hn _ (List.getElem_mem hi')
                  exact IH _ (hlt i hi) (Values.WellFormed.get hwvs i hi)
                    (Values.AllValidLifetimes.get hlvs i hi)
                    (Subtype.trans_union (htyped rfl i hi hi') hsub) hc
      | bot o τ =>
          cases o with
          | none => trivial
          | some w =>
              simp only [Value.toBC, CallInv] at hinv
      | ifThenElse s b w τ_i_0 τ =>
          cases b with
          | false =>
              simp only [Value.toBC, CallInv, Bool.false_eq_true, ↓reduceIte] at hinv
          | true =>
              simp only [Value.toBC, CallInv, ↓reduceIte] at hinv

end BorrowCheck.LLBCA.Call

end
