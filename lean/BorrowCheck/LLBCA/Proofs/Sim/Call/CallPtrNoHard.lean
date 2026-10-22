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
public import BorrowCheck.LLBCA.Proofs.Sim.Call.FieldLive
public import BorrowCheck.LLBCA.Proofs.StrongToWeak
public import BorrowCheck.LLBCA.Proofs.WeakWellFormed

@[expose] public section

namespace BorrowCheck.LLBCA.Call

open BorrowCheck.BC (LftCtx)

/-! ### Inverting a trans-free derivation towards a callable target -/

/-- Every type of `ts` is below a callable well-formed type with live lifetimes in `Γl`. -/
private def FieldsBelowCallable (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γl Γ : LftCtx)
    (Α : BC.LftSet) (ts : List BC.Value) : Prop :=
  ∀ t ∈ ts, ∃ t', BC.Subtype D Δ Γ Α t t' ∧ BC.CallWF D Δ Γl t'

/-- What a trans-free derivation `a ≤ U` in `Γ` towards a type `U` callable, well formed
    and live in `Γl` reveals about its source `a`, by shape of `a`. -/
private def CallInv (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γl Γ : LftCtx) (Α : BC.LftSet) :
    BC.Value → BC.Value → Prop
  | .mutBorrow α _ c, _ => ∃ (a b : Option Lifetime) (c' : BC.Value),
      α = BC.LftVar.ofOpt a ∧ BC.LftLe Γ b a ∧ BC.LftLiveNonempty Γl b ∧
      BC.Subtype D Δ Γ (BC.LftSet.filterLe Γ a Α) c c' ∧ BC.CallWF D Δ Γl c'
  | .shrBorrow α _, _ => ∃ (a b : Option Lifetime),
      α = BC.LftVar.ofOpt a ∧ BC.LftLe Γ b a ∧ BC.LftLiveNonempty Γl b
  | .mutLoan α t, U => ∃ a : Option Lifetime, α = BC.LftVar.ofOpt a ∧ BC.LftDead Γ a ∧
      BC.SubtypeTF D Δ Γ Α t U
  | .shrLoan _ t, U => BC.Subtype D Δ Γ Α t U
  | .resBorrow α p β f, U => ∃ a : Option Lifetime, α = BC.LftVar.ofOpt a ∧ BC.LftDead Γ a ∧
      BC.Subtype D Δ Γ Α (.mutBorrow β f p) U
  | .resLoan _ _ _ β f, U => BC.SubtypeTF D Δ Γ Α (.mutLoan β f) U
  | .box t, _ => ∃ t', BC.Subtype D Δ Γ Α t t' ∧ BC.CallWF D Δ Γl t'
  | .tuple ts, _ => FieldsBelowCallable D Δ Γl Γ Α ts
  | .cons _ _ _ us, _ => FieldsBelowCallable D Δ Γl Γ Α us
  | .adt T αs τs, _ => ∀ (T_d : BC.TypeDecl) (n : Nat) (as : List (Option Lifetime)),
      αs = as.map BC.LftVar.ofOpt → D.HasTypeDecl T T_d → n < T_d.constructors.length →
      FieldsBelowCallable D Δ Γl Γ Α (T_d.fieldTypes n as τs)
  | .bot _, _ => False
  | .ifThenElse .., _ => False
  | _, _ => True

/-- The heads that a callable type cannot have. -/
private theorem callable_head {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {v : BC.Value}
    (h : v.Callable D Δ) :
    match v with
    | .mutLoan .. | .shrLoan .. | .resLoan .. | .resBorrow .. | .bot .. | .ifThenElse ..
    | .symbolic .. => False
    | _ => True := by
  cases h with
  | lit he => subst he; trivial
  | var he _ => subst he; trivial
  | tuple he _ => subst he; trivial
  | mutBorrow he _ _ => subst he; trivial
  | shrBorrow he _ => subst he; trivial
  | box he _ => subst he; trivial
  | adt he _ _ _ => subst he; trivial
  | cons he _ => subst he; trivial
  | fnPtr he _ _ _ => subst he; trivial

/-- The instantiated field types of a callable, well-formed ADT with live lifetimes are. -/
private theorem CallWF.fields {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Γl : LftCtx} {T : String} {T_d : BC.TypeDecl} {n : Nat}
    {as : List (Option Lifetime)} {ts : List BC.Value} (hT : D.HasTypeDecl T T_d)
    (h : BC.CallWF D Δ Γl (.adt T (as.map BC.LftVar.ofOpt) ts)) :
    ∀ k (hk : k < (T_d.fieldTypes n as ts).length),
      BC.CallWF D Δ Γl (T_d.fieldTypes n as ts)[k] := by
  obtain ⟨hc, hl, hw⟩ := h
  obtain ⟨⟨T_d', hT', hlα, hlτ, -⟩, hargs, -⟩ := BC.Value.WellFormed.adt_iff.mp hw
  cases hT.unique hT'
  obtain ⟨hαs, hτs⟩ := BC.Value.AllLiveLifetimes_adt.mp hl
  intro k hk
  refine ⟨BC.Value.Callable.fieldTypes hD hT hc hw n _ (List.getElem_mem hk),
    TypeDecl.fieldTypes_allLiveLifetimes hD hT (by simpa using hlα.symm) hlτ.symm
      (fun a ha => by simpa using hαs _ (List.mem_map_of_mem ha)) hτs
      (fun τ hτ => (hargs τ hτ).closed) n _ (List.getElem_mem hk),
    BC.TypeDecl.fieldTypes_wellFormed hD hT hw k hk⟩

/-- A callable well-formed type with live lifetimes satisfies `CallInv` towards itself. -/
private theorem CallInv.refl {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Γl Γ : LftCtx} {Α : BC.LftSet} {a : BC.Value}
    (h : BC.CallWF D Δ Γl a) : CallInv D Δ Γl Γ Α a a := by
  obtain ⟨hc, hl, hw⟩ := h
  have hh := callable_head hc
  have hinv := hc.inv
  cases a with
  | lit | var | fnPtr => trivial
  | symbolic | mutLoan | shrLoan | resBorrow | resLoan | bot | ifThenElse => exact hh.elim
  | mutBorrow α p c =>
      obtain ⟨⟨a, he, hlive⟩, -, hlc⟩ := BC.Value.AllLiveLifetimes_mutBorrow.mp hl
      exact ⟨a, a, c, he, .refl rfl, hlive, .refl rfl, hinv.2, hlc,
        (BC.Value.WellFormed.mutBorrow_iff.mp hw).2.2.1⟩
  | shrBorrow α t =>
      obtain ⟨⟨a, he, hlive⟩, -⟩ := BC.Value.AllLiveLifetimes_shrBorrow.mp hl
      exact ⟨a, a, he, .refl rfl, hlive⟩
  | box t =>
      exact ⟨t, .refl rfl, hinv, BC.Value.AllLiveLifetimes_box.mp hl,
        BC.Value.WellFormed.box_iff.mp hw⟩
  | tuple ts =>
      exact fun t ht => ⟨t, .refl rfl, hinv t ht, BC.Value.AllLiveLifetimes_tuple.mp hl t ht,
        BC.Value.WellFormed.tuple_iff.mp hw t ht⟩
  | cons T n ms us =>
      exact fun u hu => ⟨u, .refl rfl, hinv u hu, BC.Value.AllLiveLifetimes_cons.mp hl u hu,
        (BC.Value.WellFormed.cons_iff.mp hw).2.2 u hu⟩
  | adt T αs τs =>
      intro T_d n as has hd _ t ht
      subst has
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
      exact ⟨_, .refl rfl, CallWF.fields hD hd ⟨hc, hl, hw⟩ k hk⟩

private theorem liveV_of_coe {Γ : LftCtx} {β : Option Lifetime}
    (h : BC.LftLiveNonemptyV Γ (β : Option BC.LftVar)) : BC.LftLiveNonempty Γ β := by
  obtain ⟨b, hb, hl⟩ := h
  rw [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_inj] at hb
  subst hb
  exact hl

/-- **Inversion towards a callable target.** -/
private theorem SubtypeTF.callInv {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Γl Γ : LftCtx} {Α : BC.LftSet} {a U : BC.Value} :
    BC.SubtypeTF D Δ Γ Α a U → BC.CallWF D Δ Γl U → CallInv D Δ Γl Γ Α a U
  | .refl he, hU => by
      subst he
      exact CallInv.refl hD hU
  | .literalValue he₀ _, _ | .symbolicElim he₀ _, _ | .symbolicLeft he₀ _, _
  | .fnPtr he₀ _ _, _ => by
      subst he₀
      trivial
  | .symbolicSubtype _ he₁ _, hU | .ifThenElse _ he₁ _ _, hU
  | .mutLoan _ he₁ _ _, hU | .shrLoan _ he₁ _ _, hU
  | .resLoan _ he₁ .., hU | .resBorrow _ he₁ .., hU
  | .resLoanRight he₁ .., hU | .resBorrowRight he₁ _ _, hU
  | .bot _ he₁ _ _ _, hU | .mutLoanRight _ he₁ _ _, hU
  | .mutLoanSame _ he₁ _, hU | .shrLoanRight _ he₁ _, hU => by
      subst he₁
      exact (callable_head hU.1).elim
  | .mutBorrow he₀ he₁ hge _ hc _, hU => by
      subst he₀ he₁
      obtain ⟨hcU, hlU, hwU⟩ := hU
      obtain ⟨hlβ, -, hlc⟩ := BC.Value.AllLiveLifetimes_mutBorrow.mp hlU
      exact ⟨_, _, _, BC.LftVar.monadLift_eq_ofOpt _, hge, liveV_of_coe hlβ, hc.toSubtype,
        hcU.inv.2, hlc, (BC.Value.WellFormed.mutBorrow_iff.mp hwU).2.2.1⟩
  | .shrBorrow he₀ he₁ hge _, hU => by
      subst he₀ he₁
      obtain ⟨hlβ, -⟩ := BC.Value.AllLiveLifetimes_shrBorrow.mp hU.2.1
      exact ⟨_, _, BC.LftVar.monadLift_eq_ofOpt _, hge, liveV_of_coe hlβ⟩
  | .mutLoanDeadLeft he₀ he₁ hd h, _ => by
      subst he₀ he₁
      exact ⟨_, BC.LftVar.monadLift_eq_ofOpt _, hd, h⟩
  | .shrLoanSubsumed he₀ he₁ _ _ h, _ | .shrLoanDeadLeft he₀ he₁ _ h, _ => by
      subst he₀ he₁
      exact h.toSubtype
  | .resBorrowLeft he₀ hd h, _ => by
      subst he₀
      exact ⟨_, BC.LftVar.monadLift_eq_ofOpt _, hd, h.toSubtype⟩
  | .resLoanLeft he₀ _ _ _ _ _ h _, _ => by
      subst he₀
      exact h
  | .box he₀ he₁ h, hU => by
      subst he₀ he₁
      obtain ⟨hcU, hlU, hwU⟩ := hU
      exact ⟨_, h.toSubtype, hcU.inv, BC.Value.AllLiveLifetimes_box.mp hlU,
        BC.Value.WellFormed.box_iff.mp hwU⟩
  | .tuple he₀ he₁ hlen h, hU => by
      subst he₀ he₁
      obtain ⟨hcU, hlU, hwU⟩ := hU
      intro t ht
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      have hm := List.getElem_mem (hlen ▸ hi)
      exact ⟨_, (h i hi).toSubtype, hcU.inv _ hm, BC.Value.AllLiveLifetimes_tuple.mp hlU _ hm,
        BC.Value.WellFormed.tuple_iff.mp hwU _ hm⟩
  | .cons he₀ he₁ _ _ hlen h _, hU => by
      subst he₀ he₁
      obtain ⟨hcU, hlU, hwU⟩ := hU
      intro t ht
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      have hm := List.getElem_mem (hlen ▸ hi)
      exact ⟨_, (h i hi).toSubtype, hcU.inv _ hm, BC.Value.AllLiveLifetimes_cons.mp hlU _ hm,
        (BC.Value.WellFormed.cons_iff.mp hwU).2.2 _ hm⟩
  | .consAdt he₀ he₁ hd _ _ _ _ _ _ hτf hlen h, hU => by
      subst he₀ he₁ hτf
      intro t ht
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      exact ⟨_, (h i hi).toSubtype, CallWF.fields hD hd hU i (hlen ▸ hi)⟩
  | .adt he₀ he₁ hd hlenα hα hlenτ h hcall hw' hw, hU => by
      subst he₀ he₁
      intro T_d' n as has hd' _ t ht
      obtain rfl := hd.unique hd'
      rw [BC.LftVar.map_ofOpt_inj] at has
      subst has
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
      obtain ⟨⟨T_dU, hdU, -, hlτU, -⟩, -, -⟩ := BC.Value.WellFormed.adt_iff.mp hU.2.2
      obtain rfl := hd.unique hdU
      have hok : BC.SubstWfOk D _ Δ _ _ :=
        ⟨hD, hlτU.trans hlenτ.symm, hlτU, fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
            exact (hw j hj).toL,
          fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
            exact (hw' j hj).toL,
          List.ext_getElem (by simp [hlenτ]) (fun i h₀ h₁ => by
            simp only [List.length_map] at h₀ h₁
            simp only [List.getElem_map]
            exact (h i h₀).toSubtypeV.toShape),
          fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
            exact (hw j hj).closed,
          fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
            exact (hw' j hj).closed⟩
      exact ⟨_, BC.TypeDecl.fieldTypes_subtype (hD.consistent hd) (hD.wfVarianceCond hd)
        (hD.wellFormedCtors hd) hok hlenα hα hlenτ (fun j hj => (h j hj).toSubtypeV) hcall
        (fun v hv => by obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv; exact hw j hj)
        (fun v hv => by obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv; exact hw' j hj) k hk,
        CallWF.fields hD hd hU k _⟩
  | .adtStruct he₀ he₁ hd _ hone _ _ hτf hlen h _ _ _, hU => by
      subst he₀ he₁
      intro T_d' n as has hd' hn t ht
      obtain rfl := hd.unique hd'
      rw [BC.LftVar.map_ofOpt_inj] at has
      subst has
      obtain rfl : n = 0 := by omega
      rw [hτf] at ht
      obtain ⟨hcU, hlU, hwU⟩ := hU
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
      have hm := List.getElem_mem (hlen ▸ hk)
      exact ⟨_, (h k hk).toSubtype, hcU.inv _ hm, BC.Value.AllLiveLifetimes_cons.mp hlU _ hm,
        (BC.Value.WellFormed.cons_iff.mp hwU).2.2 _ hm⟩
  | .adtStructAdt he₀ he₁ hd hone _ _ _ _ _ _ h _ _, hU => by
      subst he₀ he₁
      intro T_d' n as has hd' hn t ht
      obtain rfl := hd.unique hd'
      rw [BC.LftVar.map_ofOpt_inj] at has
      subst has
      obtain rfl : n = 0 := by omega
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
      exact ⟨_, (h k hk).toSubtype, CallWF.fields hD hd hU k _⟩

/-- The inversion at a mutable loan, from a well-formed callable target. -/
private theorem SubtypeTF.mutLoan_callable {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Γl Γ : LftCtx} {Α : BC.LftSet} {β : Option BC.LftVar}
    {f U : BC.Value} (h : BC.SubtypeTF D Δ Γ Α (.mutLoan β f) U)
    (hU : BC.CallWF D Δ Γl U) :
    ∃ a : Option Lifetime, β = BC.LftVar.ofOpt a ∧ BC.LftDead Γ a ∧ BC.SubtypeTF D Δ Γ Α f U :=
  SubtypeTF.callInv hD h hU

/-! ### Lifetimes of `Γ.freshBelow γ` -/

/-- A lifetime of `Γ.freshBelow γ` above a live lifetime of `Γ` is live in `Γ`. -/
private theorem LftLive.of_freshBelow_le {Γ : LftCtx} {γ : Lifetime} (hγ : γ ∉ Γ.live)
    {β : Option Lifetime} {a : Lifetime} (hβ : BC.LftLiveNonempty Γ β)
    (hle : BC.LftLe (Γ.freshBelow γ) β (some a)) (ha : BC.LftLive (Γ.freshBelow γ) a) :
    BC.LftLive Γ a := by
  rcases β with _ | l
  · exact hβ.elim
  · have hl : l ∈ Γ.live := hβ
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · rcases BC.LftLe.freshBelow_to_fresh hγ hle rfl with he | hd
      · cases he
        exact absurd hl hγ
      · cases hd with
        | mem hn => exact absurd (Finset.mem_insert_of_mem hl) hn
    · exact ha'

/-- A live lifetime of `Γ` is not dead in `Γ.freshBelow γ`. -/
private theorem LftLiveNonempty.not_dead_freshBelow {Γ : LftCtx} {γ : Lifetime}
    {β : Option Lifetime} (hβ : BC.LftLiveNonempty Γ β) :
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

private theorem coe_eq_ofOpt {α a : Option Lifetime}
    (h : (α : Option BC.LftVar) = BC.LftVar.ofOpt a) : α = a := by
  rw [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.ofOpt_inj] at h
  exact h

private theorem eq_some_of_coe {α : Lifetime} {a : Option Lifetime}
    (h : (some (BC.LftVar.free α) : Option BC.LftVar) = BC.LftVar.ofOpt a) : a = some α := by
  rcases a with _ | a
  · cases h
  · simp only [BC.LftVar.ofOpt, Option.map_some, Option.some.injEq, BC.LftVar.free.injEq] at h
    rw [h]

private theorem bind_coe_eq (αs : List (Option Lifetime)) :
    (αs >>= fun a => pure (BC.LftVar.ofOpt a)) = αs.map BC.LftVar.ofOpt := by
  induction αs with
  | nil => rfl
  | cons a l ih =>
      simp only [List.map_cons] at ih ⊢
      rw [← ih]
      simp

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
    (hT : BC.CallWF D Δ.toBC Γ T) :
    v.NoHardPendingIn Γ := by
  induction hsize : sizeOf v using Nat.strong_induction_on
    generalizing v Α Α' allowDead T with
  | h n ih =>
      subst hsize
      have hwb : BC.Value.WellFormed D Δ.toBC v.toBC :=
        BC.Value.WellFormed.iff_closed_L.mpr ⟨hw.toBC_closed, hw.toBC, (hw.weak hD).toBC_CS⟩
      have hdtf := BC.Subtype.toTransFreeRec hD hwb hw.toBC_closed hT.2.2.closed hs
      have hinv := SubtypeTF.callInv hD hdtf hT
      have IH : ∀ w : Value, sizeOf w < sizeOf v →
          ∀ {Α Α' : BC.LftSet} {allowDead : Bool} {T : BC.Value},
            w.WellFormed D Δ (Γ.freshBelow γ) Α allowDead →
            w.AllValidLifetimes (Γ.freshBelow γ) →
            BC.Subtype D Δ.toBC (Γ.freshBelow γ) Α' w.toBC T →
            BC.CallWF D Δ.toBC Γ T → w.NoHardPendingIn Γ :=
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
              simp only [Value.toBC] at hinv
              obtain ⟨a, hae, hd, -⟩ := hinv
              obtain rfl := eq_some_of_coe hae
              exact (LftLive.not_dead hl.2.1 hd).elim
      | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
          simp only [Value.toBC] at hinv
          obtain ⟨a, β, c', hae, hβle, hβ, hsub, hc⟩ := hinv
          obtain rfl := coe_eq_ofOpt hae
          obtain ⟨hle, -, -, hww, -⟩ := hw
          obtain ⟨hα₀, -, -, -, hlw⟩ := hl
          exact ⟨LftLive.of_freshBelow_le hγ hβ (hβle.trans hle) hα₀,
            IH w (by simp; omega) hww hlw hsub hc⟩
      | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
          have hd : BC.LftDead (Γ.freshBelow γ) α := by
            cases vis with
            | false => exact hw.1 rfl
            | true =>
                simp only [Value.toBC] at hinv
                obtain ⟨a, hae, hd, -⟩ := hinv
                obtain rfl := coe_eq_ofOpt hae
                exact hd
          cases α with
          | none => trivial
          | some a => exact (LftLive.not_dead hl.1 hd).elim
      | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c w =>
          simp only [Value.toBC] at hinv
          obtain ⟨a, β', c', hae, hβle, hβ', -, -⟩ := hinv
          obtain rfl := coe_eq_ofOpt hae
          exact (LftLiveNonempty.not_dead_freshBelow hβ' (hw.2.1.leDead hβle)).elim
      | virtualMutLoan α₀ α w τ_f τs =>
          simp only [Value.toBC] at hinv
          obtain ⟨a, hae, hd, -⟩ := hinv
          obtain rfl := eq_some_of_coe hae
          exact (LftLive.not_dead hl.2.1 hd).elim
      | fakeMutLoan α w =>
          simp only [Value.toBC] at hinv
          obtain ⟨a, -, -, hsub⟩ := hinv
          exact IH w (by simp; omega) hw hl.2 hsub.toSubtype hT
      | shrLoan vis ℓ α w =>
          cases vis with
          | false =>
              simp only [Value.toBC] at hs
              exact IH w (by simp; omega) hw.2 hl.2 hs hT
          | true =>
              simp only [Value.toBC, CallInv] at hinv
              exact IH w (by simp; omega) hw.2 hl.2 hinv hT
      | shrBorrow ℓ α₀ τ₀ α τ =>
          simp only [Value.toBC] at hinv
          obtain ⟨a, β, hae, hβle, hβ⟩ := hinv
          obtain rfl := coe_eq_ofOpt hae
          exact LftLive.of_freshBelow_le hγ hβ (hβle.trans hw.1) hl.1
      | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
          cases res with
          | false => exact (LftLive.not_dead hl.2.1 (hw.2.2.2.1 rfl)).elim
          | true =>
              simp only [Value.toBC] at hinv
              obtain ⟨a, hae, hd, -⟩ := hinv
              obtain rfl := eq_some_of_coe hae
              exact (LftLive.not_dead hl.2.1 hd).elim
      | activatedResBorrow α τ_p β τ_f w =>
          simp only [Value.toBC] at hinv
          obtain ⟨a, -, -, hsub⟩ := hinv
          obtain ⟨-, hww, hty⟩ := hw
          exact IH w (by simp; omega) hww hl.2.2.1 (Subtype.trans_union hty hsub) hT
      | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
          simp only [Value.toBC] at hinv
          obtain ⟨a, β', c', hae, hβle, hβ', -, -⟩ := hinv
          obtain rfl := coe_eq_ofOpt hae
          exact LftLive.of_freshBelow_le hγ hβ' (hβle.trans hw.1) hl.1
      | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
          obtain ⟨-, hβ₀β, -, -, -, -, -, -, hvis, -⟩ := hw
          obtain ⟨-, -, hβ₀, -⟩ := hl
          have hnd : ¬ BC.LftDead (Γ.freshBelow γ) β := fun hd =>
            LftLive.not_dead hβ₀ (hd.leDead hβ₀β)
          cases res with
          | true =>
              simp only [Value.toBC] at hinv
              obtain ⟨a, hae, hd, -⟩ := SubtypeTF.mutLoan_callable hD hinv hT
              obtain rfl := coe_eq_ofOpt hae
              exact (hnd hd).elim
          | false =>
              cases vis with
              | false => exact (hnd (hvis rfl)).elim
              | true =>
                  simp only [Value.toBC] at hinv
                  obtain ⟨a, hae, hd, -⟩ := hinv
                  obtain rfl := coe_eq_ofOpt hae
                  exact (hnd hd).elim
      | activatedResLoan α τ_p τ_c β τ_f w =>
          simp only [Value.toBC, CallInv] at hinv
          obtain ⟨-, -, hww, hty⟩ := hw
          exact IH w (by simp; omega) hww hl.2.2.1 (Subtype.trans_union hty hinv.toSubtype) hT
      | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
          cases vis with
          | false => exact (LftLive.not_dead hl.2.1 (hw.2.1 rfl)).elim
          | true =>
              simp only [Value.toBC] at hinv
              obtain ⟨a, hae, hd, -⟩ := hinv
              obtain rfl := eq_some_of_coe hae
              exact (LftLive.not_dead hl.2.1 hd).elim
      | box w =>
          simp only [Value.toBC, CallInv] at hinv
          obtain ⟨t', hsub, hc⟩ := hinv
          exact IH w (by simp) hw hl hsub hc
      | adt T n cons αs? τs vs =>
          obtain ⟨⟨T_d, hd, hcons, -, -, -, hn, hfields⟩, hwvs, -⟩ := hw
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
                  obtain ⟨t', hsub, hc⟩ := hinv T_d n αs
                    (bind_coe_eq αs) hd hn _
                    (List.getElem_mem hi')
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
