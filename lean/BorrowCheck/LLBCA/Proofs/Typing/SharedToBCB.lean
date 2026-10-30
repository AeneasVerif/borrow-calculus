/-
  BorrowCheck.LLBCA.Proofs.Typing.SharedToBCB — the conversion of a well-formed value into its
  shared view (`Value.WellFormed.shared_toBC`) and the compositions along a typing chain, built on
  the bounded shared view `SharedSubtypeVTB` with the bound `∅` (Lean-only proof device, see
  `SharedSubtypeBounded.lean`): a bound `∅` makes the SharedSubtype-Lower nodes that a
  composition may create sit in dead modes, where `SharedSubtypeVTB.trans_or` needs neither the
  liveness of the lifetimes of the value nor the saturation at the bounds. Proof-only.
-/
module

public import BorrowCheck.LLBCA.Proofs.Typing.SharedSubtypeTransB

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftDead LftGe LftLe)

/-- Bounds containing `∅` are below every list of bounds. -/
theorem BoundsLe.of_none {Γ : BC.LftCtx} {U₁ : List (Option Lifetime)} (hnone : none ∈ U₁)
    (U₂ : List (Option Lifetime)) : BoundsLe Γ U₁ U₂ :=
  fun _ hρ _ _ => .deadLe (BC.LftDead.empty.leDead (hρ none hnone))

/-- `SharedSubtypeVTB.trans_or` for bounds containing `∅`: no further hypothesis on the value. -/
theorem SharedSubtypeVTB.trans_none {U : List (Option Lifetime)} {Δ : TyVarCtx}
    {Γ Γwf : LftCtx} {Αwf Α : BC.LftSet} {m : BC.ExtSubtypeMode} {allowDead : Bool} {v : Value}
    {τ τ' : BC.Value} (hnone : none ∈ U) (hm : m.IsShared) (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γwf Αwf allowDead) (hsat : Value.SatBelowMode Γ ∅ m v)
    (h : SharedSubtypeVTB D Δ U Γ m v τ)
    (h' : BC.ExtSubtype D Δ.toBC (.ext Γ) Α m τ τ') :
    SharedSubtypeVTB D Δ U Γ m v τ' :=
  SharedSubtypeVTB.trans_or hm hD hwf hsat (Value.SatBelowModes.of_none hnone)
    (fun _ _ => Or.inr hnone) h h'

/-- `SharedSubtypeVT.trans` in `shared-strict` (through the bounded view with the bound `∅`). -/
theorem SharedSubtypeVT.trans_strict {Δ : TyVarCtx} {Γ Γwf : LftCtx} {Αwf Α : BC.LftSet}
    {allowDead : Bool} {v : Value} {τ τ' : BC.Value} (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γwf Αwf allowDead)
    (h : SharedSubtypeVT D Δ Γ .sharedStrict v τ)
    (h' : BC.ExtSubtype D Δ.toBC (.ext Γ) Α .sharedStrict τ τ') :
    SharedSubtypeVT D Δ Γ .sharedStrict v τ' :=
  (SharedSubtypeVTB.trans_none (List.mem_singleton_self none)
    BC.ExtSubtypeMode.isShared_sharedStrict hD hwf Value.SatBelowMode.sharedStrict
    (h.toVTB_strict rfl [none]) h').toVT

/-- `Value.WellFormed.fnPtr_selfView` for the bounded view. -/
theorem Value.WellFormed.fnPtr_selfViewB {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {f : String} {U : List (Option Lifetime)}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value} {m : BC.ExtSubtypeMode} (hm : m.IsShared)
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    SharedSubtypeVTB D Δ U Γ m (.fnPtr f τs τ_fn τ_fn_0) τ_fn := by
  have hpin := h.fnPtr_pin.1
  obtain ⟨n, C, τs', τ', hτ⟩ := h.fnPtr_shape
  exact .fnPtr (n := n) (C' := C) (τs' := τs') (τ'_out := τ') rfl hτ
    (BC.ExtSubtype.strict_to_shared hm hpin)

/-- `SharedSubtypeVT.resLoan_hidden_future` for the bounded view. -/
theorem SharedSubtypeVTB.resLoan_hidden_future
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {m : BC.ExtSubtypeMode}
    {U : List (Option Lifetime)}
    {res vis allowDead : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {β : Option Lifetime}
    {α : Option Lifetime} {τ_p τ_f τ_view τ : BC.Value} {τs : List BC.Value}
    {v_c : Value}
    (hD : D.WellFormed) (hm : m.IsShared)
    (hw : (Value.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).WellFormed
      D Δ Γ Α allowDead)
    (hdead : BC.LftDead Γ β)
    (hmem : τ_view ∈ τ_f :: τs)
    (hshared : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ_view τ) :
    SharedSubtypeVTB D Δ U Γ m (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) τ := by
  obtain ⟨ha, hb, hab, hc, hcp, hpf, hs, hres, hvis, hp, hf, hts⟩ := hw
  have hsub : BC.ExtSubtype D Δ.toBC (.ext Γ) Α .regular τ_f τ_view := by
    clear hpf hf hts
    induction τs generalizing τ_f with
    | nil =>
        obtain rfl := List.mem_singleton.mp hmem
        exact BC.ExtSubtype.refl_ext _
    | cons τ_next τs ih =>
        rcases List.mem_cons.mp hmem with he | hm'
        · subst τ_view
          exact BC.ExtSubtype.refl_ext _
        · have h₁ := hs.1
          rw [BC.ExtLftCtx.seal_ext] at h₁
          exact BC.ExtSubtype.trans_ext h₁ (ih hm' hs.2)
  have hcompat := hpf.trans (BC.ExtSubtype.toCompatRec hD hsub hf.toL)
  have hcurrent : SharedSubtypeVTB D Δ U Γ m.strict v_c (.bot τ_p) := .bot rfl hcp
  have hactivate : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m
      (.resLoan (none : Option Lifetime) τ_p (.bot τ_p) β τ_view)
      (.mutLoan β τ_view) :=
    .sharedResLoanActivate rfl rfl hm .empty (BC.ExtLftCtx.notForbidden_ext _ _)
      (BC.Compat.bot rfl (.refl rfl)).symm (BC.Compat.bot rfl hcompat)
  have hhide : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m (.mutLoan β τ_view) τ :=
    .mutLoanDeadLeft rfl rfl hm.ne_fnptr hdead hshared
  exact .resLoan rfl (.deadLe .empty) hb (.refl rfl) hcurrent hmem
    (BC.ExtSubtype.trans_ext hactivate hhide)

/-- `SharedSubtypeVT.resBorrow_mutable_view` for the bounded view. -/
theorem SharedSubtypeVTB.resBorrow_mutable_view
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {m : BC.ExtSubtypeMode}
    {U : List (Option Lifetime)}
    {allowDead : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime}
    {β : Option Lifetime} {τ_p τ_f_0 τ_f : BC.Value} {τs : List BC.Value}
    (hm : m.IsShared)
    (hw : (Value.resBorrow false ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f).WellFormed
      D Δ Γ Α allowDead) :
    SharedSubtypeVTB D Δ U Γ m (.resBorrow false ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f)
      (.mutBorrow β τ_f (latestFuture τ_p τs)) := by
  have hpin : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m.strict τ_f τ_f_0 := by
    rw [hm.strict_eq]
    exact BC.ExtSubtype.regular_to_shared (Or.inl rfl) hw.2.2.2.2.2.2.1
  have hdead : BC.LftDead Γ (some α) := hw.2.2.2.1 rfl
  exact .resBorrow rfl hw.1 hw.2.1 (latestFuture_mem τ_p τs) hpin
    (.resBorrowActivate rfl rfl hm.ne_fnptr hdead (BC.ExtLftCtx.notForbidden_ext _ _))

/-- **A bounded view through SharedSubtype-MutableLoan-Right composed with a BC step**: a
    well-formed value `w` seen in `shared-strict` at `τ_view` in the killed context is seen at
    `&mut_loan β τ_view`, hence, composing with a BC step in the mode `m`, at every `τ` above it. -/
theorem SharedSubtypeVTB.trans_mutLoanRight {U : List (Option Lifetime)} {Δ : TyVarCtx}
    {Γ' Γwf : LftCtx} {Αw : BC.LftSet} {ad : Bool} {m : BC.ExtSubtypeMode} {w : Value}
    {β : Option Lifetime} {τ_view τ : BC.Value} (hD : D.WellFormed) (hm : m.IsShared)
    (hwf : w.WellFormed D Δ Γwf Αw ad) (hsat : Value.SatBelowMode Γ' ∅ m w)
    (hv : SharedSubtypeVT D Δ (Γ'.kill β) .sharedStrict w τ_view)
    (hbc : BC.ExtSubtype D Δ.toBC (.ext Γ') ∅ m (.mutLoan β τ_view) τ) :
    SharedSubtypeVTB D Δ U Γ' m w τ := by
  rcases hm with hms | ⟨ρ, hmρ⟩
  case inl =>
    subst hms
    exact (SharedSubtypeVT.trans_strict hD hwf (.mutLoanRight rfl hv) hbc).toVTB_strict rfl U
  case inr =>
    /- The composition is taken with the extra bound `∅`: the SharedSubtype-Lower nodes it may
       create are then in dead modes, where the loan rules lower without the liveness of the
       lifetimes of `w` (`SharedSubtypeVTB.trans_or`); the extra bound is then dropped. -/
    subst hmρ
    have hv0 : SharedSubtypeVTB D Δ (none :: U) Γ' (.sharedExists ρ) w (.mutLoan β τ_view) :=
      .mutLoanRight rfl (hv.toVTB_strict rfl _)
    have hc := SharedSubtypeVTB.trans_or (BC.ExtSubtypeMode.isShared_sharedExists _) hD hwf hsat
      (Value.SatBelowModes.of_none List.mem_cons_self)
      (fun _ _ => Or.inr List.mem_cons_self) hv0 hbc
    exact hc.mapBounds U (fun _ hρ u hu => hρ u (List.mem_cons_of_mem _ hu))

/-! ### Dead mutable borrows absorb binding steps (HasType-Tail at `bindable(v)`) -/

/-- **Appending a regular step binding any lifetimes to a pinned relation in `shared-strict`**,
    the step being in a context whose lifetime context `Γ₀` has `Γ₀'` as a one-way weakening
    (the single-step case of `Pin.append_chain_mono`, for any enclosing set: in `shared-strict`
    the step does not depend on it, `ExtSubtype.shared_change_alpha`). -/
private theorem Pin.snoc_bind (hD : D.WellFormed) {Δ : TyVarCtx} {Γ₀ Γ₀' : BC.LftCtx}
    (hle : BC.Ctx.Le Γ₀ Γ₀') {X Y : Finset Lifetime} {Α : BC.LftSet} {a b c : BC.Value}
    (hwb : BC.Value.WellFormed D Δ.toBC b)
    (h₁ : Pin D Δ (.ext Γ₀') ∅ .sharedStrict a b)
    (h₂ : BC.ExtSubtype D Δ.toBC ⟨Γ₀, X, Y⟩ Α .regular b c) :
    Pin D Δ (.ext Γ₀') ∅ .sharedStrict a c := by
  have hsh : BC.ExtSubtype D Δ.toBC ⟨Γ₀, X, ∅⟩ ∅ .sharedStrict b c :=
    BC.ExtSubtype.drop_consumed (Finset.empty_subset _)
      ((BC.ExtSubtype.regular_to_shared BC.ExtSubtypeMode.isShared_sharedStrict h₂).shared_change_alpha
        BC.ExtSubtypeMode.isShared_sharedStrict ∅)
  obtain ⟨fs, κs, hA, hS, hc⟩ := Pin.rename_away h₁ (c.allLifetimes ∪ X)
  have hfs : ∀ f ∈ fs, f ∉ Γ₀'.lifetimes ∧ f ∉ a.allLifetimes ∧ f ∉ b.allLifetimes := by
    intro f hf
    have := hA.2.2.1 f hf
    rw [BC.ExtLftCtx.lifetimes_ext] at this
    simp only [Finset.mem_union, not_or] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hwc := hsh.wf_fwd hD hwb
  have hmono := Pin.step_mono hD hle (Or.inl BC.ExtSubtypeMode.isShared_sharedStrict)
    (fun _ hm => by cases hm) hwb hwc hsh
  have hlift := Pin.lift_ext hD fs κs (Or.inl BC.ExtSubtypeMode.isShared_sharedStrict)
    (fun _ hm => by cases hm) hwb (fun f hf => ⟨(hfs f hf).1,
      fun hm => hS f hf (Finset.mem_union_right _ hm), (hfs f hf).2.2,
      fun hm => hS f hf (Finset.mem_union_left _ hm), fun _ hm => (by cases hm),
      fun _ h => absurd h (Finset.notMem_empty _)⟩) hmono
  refine Pin.intro ⟨hA.1, hA.2.1, fun f hf => ?_, hA.2.2.2⟩
    (hc.tail ⟨X, .sharedStrict, Or.inl rfl, by rw [Pin.ext_ctx]; exact hlift⟩)
  simp only [BC.ExtLftCtx.lifetimes_ext, Finset.mem_union, not_or]
  exact ⟨⟨(hfs f hf).1, (hfs f hf).2.1⟩, fun hm => hS f hf (Finset.mem_union_left _ hm)⟩

/-- Lean-only: the bounded views of a dead mutable borrow in `shared-strict`, by the shape of
    the type: SharedSubtype-DeadMutableBorrow at a mutable-borrow type, and otherwise one of the
    rules applying to every value (SharedSubtype-Bot, -MutableLoan-Right, -SharedLoan-Right,
    -ReservedLoan-Dead-Right, -ReservedBorrow-Right). Proof-only. -/
private theorem SharedSubtypeVTB.dmb_inv {U : List (Option Lifetime)} {Δ : TyVarCtx}
    {Γ : LftCtx} {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {ηs : List Lifetime}
    {τ : BC.Value}
    (h : SharedSubtypeVTB D Δ U Γ .sharedStrict (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs) τ) :
    (∃ (β : Option Lifetime) (p c : BC.Value), τ = .mutBorrow β p c ∧ LftGe Γ α β ∧
        BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .sharedStrict p τ_p_0 ∧
        Pin D Δ (.ext Γ) ∅ .sharedStrict τ_c_0 c) ∨
      (∃ τ_b, τ = .bot τ_b ∧ CompatType D (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs) τ_b) ∨
      (∃ (β : Option Lifetime) (f : BC.Value), τ = .mutLoan β f ∧
        SharedSubtypeVTB D Δ U (Γ.kill β) .sharedStrict
          (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs) f) ∨
      (∃ (β : Option Lifetime) (t : BC.Value), τ = .shrLoan β t ∧
        SharedSubtypeVTB D Δ U Γ .sharedStrict (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs) t) ∨
      (∃ (a b : Option Lifetime) (p c f : BC.Value), τ = .resLoan a p c b f ∧ LftDead Γ a ∧
        SharedSubtypeVTB D Δ U Γ .sharedStrict (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs)
          (.mutLoan b f)) ∨
      (∃ (a b : Option Lifetime) (p f : BC.Value), τ = .resBorrow a p b f ∧
        SharedSubtypeVTB D Δ U Γ .sharedStrict (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs)
          (.mutBorrow b f p)) := by
  cases h with
  | lit hv => cases hv
  | var hv => cases hv
  | mutBorrow hv => cases hv
  | mutBorrowExists hv => cases hv
  | cyclicMutBorrow hv => cases hv
  | cyclicMutBorrowExists hv => cases hv
  | deadMutBorrow hv ht hα hp hpin =>
      cases hv
      exact Or.inl ⟨_, _, _, ht, hα, hp, hpin⟩
  | deadMutBorrowExists _ _ hm => cases hm
  | shrBorrow hv => cases hv
  | deadShrBorrow hv => cases hv
  | mutLoan hv => cases hv
  | mutLoanExists hv => cases hv
  | virtualMutLoan hv => cases hv
  | virtualMutLoanExists hv => cases hv
  | cyclicMutLoan hv => cases hv
  | fakeMutLoan hv => cases hv
  | fakeMutLoanExists hv => cases hv
  | virtualMutLoanSkip hv => cases hv
  | fakeMutLoanSkip hv => cases hv
  | shrLoan hv => cases hv
  | resBorrow hv => cases hv
  | resBorrowExists hv => cases hv
  | cyclicResBorrow hv => cases hv
  | cyclicResBorrowExists hv => cases hv
  | activatedResBorrow hv => cases hv
  | activatedResBorrowSkip hv => cases hv
  | resBorrowRight ht hi =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, _, ht, hi⟩))))
  | resLoan hv => cases hv
  | resLoanExists hv => cases hv
  | cyclicResLoan hv => cases hv
  | cyclicResLoanExists hv => cases hv
  | activatedResLoan hv => cases hv
  | activatedResLoanSkip hv => cases hv
  | ghost hv => cases hv
  | resLoanDeadRight ht hd _ _ hi =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, ht, hd, hi⟩))))
  | box hv => cases hv
  | tuple hv => cases hv
  | fnPtr hv => cases hv
  | botBot hv => cases hv
  | botEnter hv => cases hv
  | bot ht hc => exact Or.inr (Or.inl ⟨_, ht, hc⟩)
  | shrLoanLeft hv => cases hv
  | mutLoanRight ht hi => exact Or.inr (Or.inr (Or.inl ⟨_, _, ht, hi⟩))
  | shrLoanRight ht hi => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, ht, hi⟩)))
  | existsSubsume hm => cases hm
  | lower hm => cases hm
  | adt hv => cases hv
  | adtView hv => cases hv
  | cons hv => cases hv
  | symbolicElim hv => cases hv
  | symbolicSubtype hv => cases hv
  | ifThenElseTrue hv => cases hv
  | ifThenElseFalse hv => cases hv

/-- Lean-only: the head shapes of the types at which a dead mutable borrow has a bounded view
    in `shared-strict` (`SharedSubtypeVTB.dmb_inv`). Proof-only. -/
private def DmbShape : BC.Value → Prop
  | .mutBorrow _ _ _ => True
  | .bot _ => True
  | .mutLoan _ _ => True
  | .shrLoan _ _ => True
  | .resLoan _ _ _ _ _ => True
  | .resBorrow _ _ _ _ => True
  | _ => False

private theorem SharedSubtypeVTB.dmb_shape {U : List (Option Lifetime)} {Δ : TyVarCtx}
    {Γ : LftCtx} {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {ηs : List Lifetime}
    {τ : BC.Value}
    (h : SharedSubtypeVTB D Δ U Γ .sharedStrict (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs) τ) :
    DmbShape τ := by
  rcases h.dmb_inv with ⟨_, _, _, rfl, -⟩ | ⟨_, rfl, -⟩ | ⟨_, _, rfl, -⟩ | ⟨_, _, rfl, -⟩ |
    ⟨_, _, _, _, _, rfl, -⟩ | ⟨_, _, _, _, rfl, -⟩
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial

private theorem dmbRegularNotShared : ¬ BC.ExtSubtypeMode.regular.IsShared := by
  intro h
  rcases h with h | ⟨_, h⟩
  · cases h
  · cases h

private theorem dmbKillSelf (Γ : LftCtx) (α : Option Lifetime) :
    BC.Ctx.Le Γ (Γ.kill α) := by
  rw [LftCtx.kill_toLftCtx]
  exact BC.Ctx.Le.kill_self _ α

private theorem dmbKillLe {Γ : LftCtx} {α β : Option Lifetime} (h : LftLe Γ α β) :
    BC.Ctx.Le (Γ.kill α) (Γ.kill β) := by
  rw [LftCtx.kill_toLftCtx, LftCtx.kill_toLftCtx]
  exact BC.Ctx.Le.kill_le h

private theorem dmbKillDead {Γ : LftCtx} {α : Option Lifetime} (h : LftDead Γ α) :
    BC.Ctx.Le (Γ.kill α) Γ := by
  rw [LftCtx.kill_toLftCtx]
  exact BC.Ctx.Le.kill_dead h

private theorem dmbKillMono {Γ₀ : BC.LftCtx} {Γ : LftCtx} (h : BC.Ctx.Le Γ₀ Γ)
    (α : Option Lifetime) : BC.Ctx.Le (Γ₀.kill α) (Γ.kill α) := by
  rw [LftCtx.kill_toLftCtx]
  exact h.kill α

/-- Lean-only: **a bounded view of a dead mutable borrow in `shared-strict` absorbs a regular
    step binding any lifetimes**, taken in a context whose lifetime context is weaker than the
    one of the view: the content steps are appended to the pinned chain of
    SharedSubtype-DeadMutableBorrow (pinned steps bind freely, `Pin.snoc_bind`), the promise
    steps compose with its promise premise, and the loan wrappers are crossed through the
    rules applying to every value (the view moves into `kill(Γ, α)` for
    SharedSubtype-MutableLoan-Right). Induction on the step. Proof-only. -/
private theorem SharedSubtypeVTB.dmb_step {U : List (Option Lifetime)} {Δ : TyVarCtx}
    {Γwf : LftCtx} {Αwf : BC.LftSet} {ad : Bool} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {ηs : List Lifetime} (hD : D.WellFormed)
    (hwf : (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs).WellFormed D Δ Γwf Αwf ad)
    {Γx : BC.ExtLftCtx} {Α : BC.LftSet} {mx : BC.ExtSubtypeMode} {τ τ' : BC.Value}
    (h' : BC.ExtSubtype D Δ.toBC Γx Α mx τ τ') :
    mx = .regular → ∀ {Γ : LftCtx}, BC.Ctx.Le Γx.ctx Γ →
    SharedSubtypeVTB D Δ U Γ .sharedStrict (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs) τ →
    SharedSubtypeVTB D Δ U Γ .sharedStrict (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs) τ' := by
  have hτwf : ∀ {Γ : LftCtx} {τ : BC.Value},
      SharedSubtypeVTB D Δ U Γ .sharedStrict (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs) τ →
      BC.Value.WellFormed D Δ.toBC τ :=
    fun hv => (hv.toVT.wellFormed hD hwf).toWF (hv.toVT.closed hD hwf)
  generalize hΔx : Δ.toBC = Δx at h'
  induction h' using BC.ExtSubtype.recExt with
  | refl h₀ h₁ _ =>
      intro _ Γ _ hv
      subst h₀ h₁
      exact hv
  | literalValue h₀ =>
      intro _ Γ _ hv
      subst h₀
      exact (hv.dmb_shape : False).elim
  | transRule _ _ ih₁ ih₂ =>
      intro hmx Γ hΓ hv
      exact ih₂ hmx hΓ (ih₁ hmx hΓ hv)
  | mutBorrow h₀ h₁ hge _ hp hc _ _ =>
      intro hmx Γ hΓ hv
      subst hΔx hmx h₀ h₁
      rcases hv.dmb_inv with ⟨β₀, p, c, he, hα, hp₀, hpin⟩ | ⟨_, he, -⟩ | ⟨_, _, he, -⟩ |
        ⟨_, _, he, -⟩ | ⟨_, _, _, _, _, he, -⟩ | ⟨_, _, _, _, he, -⟩
      · injection he with hβ hpe hce
        rw [BC.LftVar.monadLift_inj] at hβ
        subst hβ hpe hce
        have hw0 := BC.Value.WellFormed.mutBorrow_iff.mp (hτwf hv)
        have hp' : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .sharedStrict _ _ :=
          BC.ExtSubtype.regular_to_shared BC.ExtSubtypeMode.isShared_sharedStrict
            ((BC.ExtSubtype.unseal hp).mono_ext hD hΓ (hp.wf_bwd hD hw0.2.1))
        exact .deadMutBorrow rfl rfl (BC.LftLe.trans (hΓ.lftLe hge) hα)
          (BC.ExtSubtype.trans_ext hp' hp₀) (Pin.snoc_bind hD hΓ hw0.2.2.1 hpin hc)
      · cases he
      · cases he
      · cases he
      · cases he
      · cases he
  | shrBorrow h₀ =>
      intro _ Γ _ hv
      subst h₀
      exact (hv.dmb_shape : False).elim
  | mutLoan h₀ h₁ hle _ _ ih =>
      intro hmx Γ hΓ hv
      subst hmx h₀ h₁
      rcases hv.dmb_inv with ⟨_, _, _, he, -⟩ | ⟨_, he, -⟩ | ⟨β₀, f, he, hk⟩ |
        ⟨_, _, he, -⟩ | ⟨_, _, _, _, _, he, -⟩ | ⟨_, _, _, _, he, -⟩
      · cases he
      · cases he
      · injection he with hβ hfe
        rw [BC.LftVar.monadLift_inj] at hβ
        subst hβ hfe
        have hle' := hΓ.lftLe hle
        exact .mutLoanRight rfl (ih rfl ((hΓ.trans (dmbKillSelf Γ _)).trans (dmbKillLe hle'))
          ((hk.toVT.mono_strict hD (dmbKillLe hle') (hτwf hk)).toVTB_strict rfl U))
      · cases he
      · cases he
      · cases he
  | resBorrow h₀ h₁ _ hb _ hp hf _ _ =>
      intro hmx Γ hΓ hv
      subst hΔx hmx h₀ h₁
      rcases hv.dmb_inv with ⟨_, _, _, he, -⟩ | ⟨_, he, -⟩ | ⟨_, _, he, -⟩ |
        ⟨_, _, he, -⟩ | ⟨_, _, _, _, _, he, -⟩ | ⟨a₀, b₀, p₀, f₀, he, hi⟩
      · cases he
      · cases he
      · cases he
      · cases he
      · cases he
      · injection he with hae hpe hbe hfe
        rw [BC.LftVar.monadLift_inj] at hbe
        subst hbe hpe hfe
        rcases hi.dmb_inv with ⟨β₀, p, c, he', hα, hp₀, hpin⟩ | ⟨_, he', -⟩ | ⟨_, _, he', -⟩ |
          ⟨_, _, he', -⟩ | ⟨_, _, _, _, _, he', -⟩ | ⟨_, _, _, _, he', -⟩
        · injection he' with hβ hpe' hce'
          rw [BC.LftVar.monadLift_inj] at hβ
          subst hβ hpe' hce'
          have hw0 := BC.Value.WellFormed.mutBorrow_iff.mp (hτwf hi)
          have hf' : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .sharedStrict _ _ :=
            BC.ExtSubtype.regular_to_shared BC.ExtSubtypeMode.isShared_sharedStrict
              ((BC.ExtSubtype.unseal hf).mono_ext hD hΓ (hf.wf_bwd hD hw0.2.1))
          exact .resBorrowRight rfl (.deadMutBorrow rfl rfl (BC.LftLe.trans (hΓ.lftLe hb) hα)
            (BC.ExtSubtype.trans_ext hf' hp₀) (Pin.snoc_bind hD hΓ hw0.2.2.1 hpin hp))
        · cases he'
        · cases he'
        · cases he'
        · cases he'
        · cases he'
  | resBorrowActivate h₀ h₁ =>
      intro _ Γ _ hv
      subst h₀ h₁
      rcases hv.dmb_inv with ⟨_, _, _, he, -⟩ | ⟨_, he, -⟩ | ⟨_, _, he, -⟩ |
        ⟨_, _, he, -⟩ | ⟨_, _, _, _, _, he, -⟩ | ⟨a₀, b₀, p₀, f₀, he, hi⟩
      · cases he
      · cases he
      · cases he
      · cases he
      · cases he
      · injection he with hae hpe hbe hfe
        rw [BC.LftVar.monadLift_inj] at hbe
        subst hbe hpe hfe
        exact hi
  | resBorrowRight h₀ h₁ _ =>
      intro _ Γ _ hv
      subst h₀ h₁
      exact .resBorrowRight rfl hv
  | resLoan h₀ h₁ hge hle _ _ _ hf _ _ ihf =>
      intro hmx Γ hΓ hv
      subst hmx h₀ h₁
      have hwt := BC.Value.WellFormed.resLoan_iff.mp
        ((BC.ExtSubtype.resLoan (D := D) (Δ := Δx) rfl rfl hge hle ‹_› ‹_› ‹_› hf).wf_fwd hD
          (hΔx ▸ hτwf hv))
      rcases hv.dmb_inv with ⟨_, _, _, he, -⟩ | ⟨_, he, -⟩ | ⟨_, _, he, -⟩ |
        ⟨_, _, he, -⟩ | ⟨a₀, b₀, p₀, c₀, f₀, he, hd, hi⟩ | ⟨_, _, _, _, he, -⟩
      · cases he
      · cases he
      · cases he
      · cases he
      · injection he with hae hpe hce hbe hfe
        rw [BC.LftVar.monadLift_inj] at hae hbe
        subst hae hbe hpe hce hfe
        rcases hi.dmb_inv with ⟨_, _, _, he', -⟩ | ⟨_, he', -⟩ | ⟨β₁, f₁, he', hk⟩ |
          ⟨_, _, he', -⟩ | ⟨_, _, _, _, _, he', -⟩ | ⟨_, _, _, _, he', -⟩
        · cases he'
        · cases he'
        · injection he' with hβ hfe'
          rw [BC.LftVar.monadLift_inj] at hβ
          subst hβ hfe'
          have hle' := hΓ.lftLe hle
          refine .resLoanDeadRight rfl (hd.leDead (hΓ.lftLe hge)) hwt.1
            (hwt.1.symm.trans hwt.2.1) (.mutLoanRight rfl ?_)
          exact ihf rfl ((hΓ.trans (dmbKillSelf Γ _)).trans (dmbKillLe hle'))
            ((hk.toVT.mono_strict hD (dmbKillLe hle') (hτwf hk)).toVTB_strict rfl U)
        · cases he'
        · cases he'
        · cases he'
      · cases he
  | resLoanActivate h₀ h₁ _ _ hle _ _ _ _ ihf =>
      intro hmx Γ hΓ hv
      subst hmx h₀ h₁
      rcases hv.dmb_inv with ⟨_, _, _, he, -⟩ | ⟨_, he, -⟩ | ⟨_, _, he, -⟩ |
        ⟨_, _, he, -⟩ | ⟨a₀, b₀, p₀, c₀, f₀, he, -, hi⟩ | ⟨_, _, _, _, he, -⟩
      · cases he
      · cases he
      · cases he
      · cases he
      · injection he with hae hpe hce hbe hfe
        rw [BC.LftVar.monadLift_inj] at hbe
        subst hbe hfe
        rcases hi.dmb_inv with ⟨_, _, _, he', -⟩ | ⟨_, he', -⟩ | ⟨β₁, f₁, he', hk⟩ |
          ⟨_, _, he', -⟩ | ⟨_, _, _, _, _, he', -⟩ | ⟨_, _, _, _, he', -⟩
        · cases he'
        · cases he'
        · injection he' with hβ hfe'
          rw [BC.LftVar.monadLift_inj] at hβ
          subst hβ hfe'
          have hle' := hΓ.lftLe hle
          exact .mutLoanRight rfl (ihf rfl ((hΓ.trans (dmbKillSelf Γ _)).trans (dmbKillLe hle'))
            ((hk.toVT.mono_strict hD (dmbKillLe hle') (hτwf hk)).toVTB_strict rfl U))
        · cases he'
        · cases he'
        · cases he'
      · cases he
  | resLoanDeadRight h₀ h₁ _ hdead _ _ _ hpc hcf =>
      intro _ Γ hΓ hv
      subst h₀ h₁
      exact .resLoanDeadRight rfl (hΓ.lftDead hdead) hpc hcf hv
  | shrLoan h₀ h₁ _ _ _ ih =>
      intro hmx Γ hΓ hv
      subst h₀ h₁
      rcases hv.dmb_inv with ⟨_, _, _, he, -⟩ | ⟨_, he, -⟩ | ⟨_, _, he, -⟩ |
        ⟨β₀, t, he, hi⟩ | ⟨_, _, _, _, _, he, -⟩ | ⟨_, _, _, _, he, -⟩
      · cases he
      · cases he
      · cases he
      · injection he with hβ hte
        subst hte
        exact .shrLoanRight rfl (ih hmx hΓ hi)
      · cases he
      · cases he
  | shrLoanSubsumed h₀ h₁ _ _ _ _ _ ih =>
      intro hmx Γ hΓ hv
      subst h₀ h₁
      rcases hv.dmb_inv with ⟨_, _, _, he, -⟩ | ⟨_, he, -⟩ | ⟨_, _, he, -⟩ |
        ⟨β₀, t, he, hi⟩ | ⟨_, _, _, _, _, he, -⟩ | ⟨_, _, _, _, he, -⟩
      · cases he
      · cases he
      · cases he
      · injection he with hβ hte
        subst hte
        exact ih hmx hΓ hi
      · cases he
      · cases he
  | box h₀ =>
      intro _ Γ _ hv
      subst h₀
      exact (hv.dmb_shape : False).elim
  | bot h₀ h₁ _ hcompat _ =>
      intro _ Γ _ hv
      subst hΔx h₀ h₁
      exact .bot rfl (CompatType.compat (hv.toVT.toCompat hD hwf) hcompat.symm)
  | mutLoanDeadLeft h₀ h₁ _ hdead _ ih =>
      intro hmx Γ hΓ hv
      subst hmx h₀ h₁
      rcases hv.dmb_inv with ⟨_, _, _, he, -⟩ | ⟨_, he, -⟩ | ⟨β₀, f, he, hk⟩ |
        ⟨_, _, he, -⟩ | ⟨_, _, _, _, _, he, -⟩ | ⟨_, _, _, _, he, -⟩
      · cases he
      · cases he
      · injection he with hβ hfe
        rw [BC.LftVar.monadLift_inj] at hβ
        subst hβ hfe
        exact ih rfl hΓ
          ((hk.toVT.mono_strict hD (dmbKillDead (hΓ.lftDead hdead)) (hτwf hk)).toVTB_strict rfl U)
      · cases he
      · cases he
      · cases he
  | shrLoanDeadLeft h₀ h₁ _ _ _ ih =>
      intro hmx Γ hΓ hv
      subst hmx h₀ h₁
      rcases hv.dmb_inv with ⟨_, _, _, he, -⟩ | ⟨_, he, -⟩ | ⟨_, _, he, -⟩ |
        ⟨β₀, t, he, hi⟩ | ⟨_, _, _, _, _, he, -⟩ | ⟨_, _, _, _, he, -⟩
      · cases he
      · cases he
      · cases he
      · injection he with hβ hte
        subst hte
        exact ih rfl hΓ hi
      · cases he
      · cases he
  | mutLoanRight h₀ h₁ _ _ _ _ ih =>
      intro hmx Γ hΓ hv
      subst hmx h₀ h₁
      exact .mutLoanRight rfl (ih rfl (dmbKillMono hΓ _)
        ((hv.toVT.mono_strict hD (dmbKillSelf Γ _) (hτwf hv)).toVTB_strict rfl U))
  | mutLoanSame h₀ h₁ _ _ ih =>
      intro hmx Γ hΓ hv
      subst hmx h₀ h₁
      have hi := ih rfl hΓ hv
      exact .mutLoanRight rfl
        ((hi.toVT.mono_strict hD (dmbKillSelf Γ _) (hτwf hi)).toVTB_strict rfl U)
  | shrLoanRight h₀ h₁ _ _ ih =>
      intro hmx Γ hΓ hv
      subst h₀ h₁
      exact .shrLoanRight rfl (ih hmx hΓ hv)
  | tuple h₀ =>
      intro _ Γ _ hv
      subst h₀
      exact (hv.dmb_shape : False).elim
  | adt h₀ =>
      intro _ Γ _ hv
      subst h₀
      exact (hv.dmb_shape : False).elim
  | cons h₀ =>
      intro _ Γ _ hv
      subst h₀
      exact (hv.dmb_shape : False).elim
  | consAdt h₀ =>
      intro _ Γ _ hv
      subst h₀
      exact (hv.dmb_shape : False).elim
  | adtStruct h₀ =>
      intro _ Γ _ hv
      subst h₀
      exact (hv.dmb_shape : False).elim
  | fnPtr _ _ _ _ hsrc =>
      intro _ Γ _ hv
      obtain ⟨_, _, _, rfl⟩ := BC.Value.eq_fnPtr_of_mapOptLifetimes hsrc
      exact (hv.dmb_shape : False).elim
  | symbolicElim h₀ =>
      intro _ Γ _ hv
      subst h₀
      exact (hv.dmb_shape : False).elim
  | symbolicSubtype h₀ =>
      intro _ Γ _ hv
      subst h₀
      exact (hv.dmb_shape : False).elim
  | ifThenElse h₀ =>
      intro _ Γ _ hv
      subst h₀
      exact (hv.dmb_shape : False).elim
  | sharedShrLoanLeft _ _ hm =>
      intro hmx
      subst hmx
      exact absurd hm dmbRegularNotShared
  | sharedBot _ _ hm =>
      intro hmx
      subst hmx
      exact absurd hm dmbRegularNotShared
  | sharedMutLoanRight _ _ hm =>
      intro hmx
      subst hmx
      exact absurd hm dmbRegularNotShared
  | sharedResLoan _ _ hm =>
      intro hmx
      subst hmx
      exact absurd hm dmbRegularNotShared
  | sharedResLoanActivate _ _ hm =>
      intro hmx
      subst hmx
      exact absurd hm dmbRegularNotShared
  | mutBorrowExists _ _ hm =>
      intro hmx
      subst hmx
      cases hm
  | sharedMutLoanExists _ _ hm =>
      intro hmx
      subst hmx
      cases hm
  | sharedResLoanExists _ _ hm =>
      intro hmx
      subst hmx
      cases hm
  | sharedResBorrowExists _ _ hm =>
      intro hmx
      subst hmx
      cases hm
  | sharedAdtStructView _ _ hm =>
      intro hmx
      subst hmx
      cases hm
  | sharedConsAdtView _ _ hm =>
      intro hmx
      subst hmx
      cases hm

/-- Lean-only: **every positional typing of a well-formed dead mutable borrow is a bounded view
    in `shared-strict`**, in a context over `Γ`: HasType-Exact is SharedSubtype-DeadMutableBorrow
    with the stored promise and pinned view, HasType-Tail absorbs its chain step by step
    (`SharedSubtypeVTB.dmb_step`, whatever the steps bind), and HasType-Bot is SharedSubtype-Bot.
    Proof-only. -/
private theorem SharedSubtypeVTB.dmb_hasType {U : List (Option Lifetime)} {Δ : TyVarCtx}
    {Γ : LftCtx} {Αwf : BC.LftSet} {ad : Bool} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {ηs : List Lifetime} (hD : D.WellFormed)
    (hwf : (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs).WellFormed D Δ Γ Αwf ad) :
    ∀ {Γe : BC.ExtLftCtx} {Α' : BC.LftSet} {Y Y' : Multiset Lifetime} {w : Value}
      {τ : BC.Value}, HasTypeY D Δ Γe Α' Y Y' w τ →
      Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs = w → Γe.ctx = Γ.toLftCtx →
      SharedSubtypeVTB D Δ U Γ .sharedStrict (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηs) τ := by
  intro Γe Α' Y Y' w τ hty
  induction hty with
  | exact ht _ _ =>
      intro hw _
      subst hw ht
      exact .deadMutBorrow rfl (by simp only [Value.toBC]) (BC.LftLe.refl rfl)
        (BC.ExtSubtype.regular_to_shared (Or.inl rfl) hwf.2.2.2.2.1) hwf.2.2.2.2.2.1
  | tail _ hchain _ _ _ _ _ _ ih =>
      intro hw hctx
      refine Chain.induction _ hchain (ih hw hctx) ?_
      intro X _ a b hab ha
      exact SharedSubtypeVTB.dmb_step hD hwf hab rfl
        (by rw [← hctx]; exact BC.Ctx.Le.refl _)
        ha
  | tuple hs =>
      intro hw _
      subst hw
      cases hs
  | cons hs =>
      intro hw _
      subst hw
      cases hs
  | fold hs =>
      intro hw _
      subst hw
      cases hs
  | mutBorrow hs =>
      intro hw _
      subst hw
      cases hs
  | cyclicMutBorrow hs =>
      intro hw _
      subst hw
      cases hs
  | resLoan hs =>
      intro hw _
      subst hw
      cases hs
  | shrLoanHidden hs =>
      intro hw _
      subst hw
      cases hs
  | ghost hs =>
      intro hw _
      subst hw
      cases hs
  | box hs =>
      intro hw _
      subst hw
      cases hs
  | bot ht _ _ _ _ _ _ _ hct _ =>
      intro hw _
      subst hw ht
      exact .bot rfl hct
  | ifThenElseTrue hs =>
      intro hw _
      subst hw
      cases hs
  | ifThenElseFalse hs =>
      intro hw _
      subst hw
      cases hs

/-- Lean-only joint induction behind `Value.WellFormed.shared_toBCB` and
    `SharedSubtypeVTB.trans_hasType`: a well-formed value admits its BC conversion as a bounded
    shared view, and every positional typing of the value (`HasTypeY`, in a context `Γ` binding
    nothing) is a bounded shared view. The folded-ADT case of the first composes the views of
    the fields with their typings (the second, for smaller values); the second follows the
    positional rules, HasType-Fold instantiating the existential lifetimes with the hidden list
    of the value as SharedSubtype-Adt does. Proof-only. -/
theorem Value.WellFormed.shared_toBCB_hasType {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {allowDead : Bool} {U : List (Option Lifetime)} (hnone : none ∈ U) (hD : D.WellFormed) :
    ∀ n, ∀ {m : BC.ExtSubtypeMode}, m.IsShared → ∀ {Α : BC.LftSet} {v : Value},
      v.WellFormed D Δ Γ Α allowDead →
      Value.SatBelowMode Γ ∅ m v →
      sizeOf v < n → SharedSubtypeVTB D Δ U Γ m v v.toBC ∧
        ∀ {Γe : BC.ExtLftCtx} {Α' : BC.LftSet} {Y Y' : Multiset Lifetime} {τ : BC.Value},
          HasTypeY D Δ Γe Α' Y Y' v τ → Γe.ctx = Γ.toLftCtx → Γe.exists = ∅ →
          SharedSubtypeVTB D Δ U Γ m v τ := by
    intro n
    induction n with
    | zero =>
        intro m hm Α v hwf hshc hsize
        omega
    | succ n ih =>
        intro m hm Α v hwf hshc hsize
        have hnil : ∀ (w : Value), Value.SatBelowMode Γ ∅ m.strict w :=
          fun _ => Value.SatBelowMode.modeStrict
        have hsub : ∀ {w : Value},
            (∀ m' : BC.ExtSubtypeMode, m' ≠ .sharedStrict →
              Value.sharedHiddenConstraints Γ m' v = Value.sharedHiddenConstraints Γ m' w) →
            Value.SatBelowMode Γ ∅ m w :=
          fun h => Value.SatBelowMode.child (fun _ => h _ (fun h => by cases h)) hshc
        have hne : m ≠ .fnptr := hm.ne_fnptr
        have hstrict : m.strict.IsShared := by
          rw [hm.strict_eq]
          exact Or.inl rfl
        have ihA : ∀ {m : BC.ExtSubtypeMode}, m.IsShared → ∀ {Α : BC.LftSet} {v : Value},
            v.WellFormed D Δ Γ Α allowDead → Value.SatBelowMode Γ ∅ m v → sizeOf v < n →
            SharedSubtypeVTB D Δ U Γ m v v.toBC :=
          fun {_} hm {_ _} hwf hshc hsize => (ih hm hwf hshc hsize).1
        have ihB : ∀ {m : BC.ExtSubtypeMode}, m.IsShared → ∀ {Α : BC.LftSet} {v : Value},
            v.WellFormed D Δ Γ Α allowDead → Value.SatBelowMode Γ ∅ m v → sizeOf v < n →
            ∀ {Γe : BC.ExtLftCtx} {Α' : BC.LftSet} {Y Y' : Multiset Lifetime} {τ : BC.Value},
              HasTypeY D Δ Γe Α' Y Y' v τ → Γe.ctx = Γ.toLftCtx → Γe.exists = ∅ →
              SharedSubtypeVTB D Δ U Γ m v τ :=
          fun {_} hm {_ _} hwf hshc hsize => (ih hm hwf hshc hsize).2
        clear ih
        have hA : SharedSubtypeVTB D Δ U Γ m v v.toBC := by
          cases v with
          | fnPtr f τs τ_fn =>
              simpa only [Value.toBC] using hwf.fnPtr_selfViewB (U := U) hm
          | lit q lv =>
              have hscalar : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m
                  (.lit (.val lv.lit)) (.lit lv.toBC) := by
                obtain ⟨transparent, lit⟩ := lv
                cases transparent with
                | false => exact .literalValue rfl rfl
                | true => exact BC.ExtSubtype.refl_ext _
              cases q with
              | none => exact .lit rfl (by simp only [Value.toBC]) hscalar
              | some tag =>
                  obtain ⟨s, visible⟩ := tag
                  cases visible with
                  | false =>
                      exact .symbolicElim rfl (by simp only [Value.toBC]) (.lit rfl rfl hscalar)
                  | true =>
                      exact .symbolicSubtype rfl (by simp only [Value.toBC]) (.lit rfl rfl hscalar)
          | ifThenElse s b v τ_i_0 τ =>
              have hinner := ihA hm hwf.1
                (hsub (fun _ _ => by simp [Value.sharedHiddenConstraints]))
                (by simp only [Value.ifThenElse.sizeOf_spec] at hsize; omega)
              have hview : PinB U D Δ (.ext Γ) ∅ m τ_i_0 τ :=
                PinB.strict_to_shared hm (hwf.2.2.2.1.toPinB_of_ne (fun _ h => by cases h) U)
              cases b with
              | false =>
                  exact .ifThenElseFalse rfl (by simp [Value.toBC]) hview hinner
              | true =>
                  exact .ifThenElseTrue rfl (by simp [Value.toBC]) hinner hview
          | var name v =>
              obtain ⟨τ, hlookup, _⟩ := hwf
              exact .var rfl (by simp only [Value.toBC]) ⟨τ, hlookup⟩
          | tuple vs =>
              exact .tuple (τs := vs.map Value.toBC)
                rfl (by simp only [Value.toBC])
                (by simp) (fun i hi => by
                  simpa only [List.getElem_map] using
                    ihA hm (Values.WellFormed.get hwf i hi)
                      (Value.SatBelowMode.sub (fun _ => Value.sharedHiddenConstraints_tuple_subset i hi) hshc)
                      (by
                        have hcomponent := Value.getElem_size_lt vs i hi
                        omega))
          | mutLoan vis ℓ α₀ α τ_f τs =>
              /- `toBC`'s visible-ML case keeps the BC mutable-loan wrapper, so the shared
                 view is reflexive; `toBC`'s hidden-ML case drops it, and
                 ExtSubtype-MutableLoan-Dead-Left bridges the gap using the
                 deadness that well-formedness forces on a hidden loan. -/
              cases vis with
              | false =>
                  exact .mutLoan rfl hwf.1 (latestFuture_mem τ_f τs)
                    (.mutLoanDeadLeft rfl (by simp only [Value.toBC]) hne
                      (hwf.2.1 rfl) (BC.ExtSubtype.refl_ext _))
              | true =>
                  exact .mutLoan rfl hwf.1 (latestFuture_mem τ_f τs)
                    (.refl rfl (by simp only [Value.toBC]; rfl) (BC.ExtLftCtx.noForbidden_ext _ _))
          | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
              exact .mutBorrow rfl (by simp only [Value.toBC])
                hwf.1 (BC.ExtSubtype.regular_to_shared hstrict hwf.2.2.1)
                (ihA hstrict hwf.2.2.2.1 (hnil _) (by simp_all; omega))
          | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
              have hpin := hwf.2.2.2.2.2.1
              rw [← hm.strict_eq] at hpin
              exact .deadMutBorrow rfl (by simp only [Value.toBC]) (BC.LftLe.refl rfl)
                (BC.ExtSubtype.regular_to_shared hstrict hwf.2.2.2.2.1) hpin
          | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
              have hpin := hwf.2.2.2.2.2.2.2.1
              rw [← hm.strict_eq] at hpin
              exact .cyclicMutBorrow rfl (by simp only [Value.toBC]) (BC.LftLe.refl rfl)
                (BC.ExtSubtype.regular_to_shared hstrict hwf.2.2.2.2.2.2.1) hpin
          | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
              cases vis with
              | false =>
                  exact .cyclicMutLoan rfl
                    (latestFuture_mem τ_f τs)
                    (.of_ext (.mutLoanDeadLeft rfl (by simp only [Value.toBC]) hne
                      (hwf.1 rfl) (BC.ExtSubtype.refl_ext _)))
              | true =>
                  exact .cyclicMutLoan (β := α) rfl
                    (latestFuture_mem τ_f τs)
                    (.of_ext (.refl rfl (by simp only [Value.toBC])
                      (BC.ExtLftCtx.noForbidden_ext _ _)))
          | virtualMutLoan α₀ α v τ_f τs =>
              exact .virtualMutLoan rfl hwf.2.1
                (latestFuture_mem τ_f τs)
                (.refl rfl (by simp only [Value.toBC]; rfl) (BC.ExtLftCtx.noForbidden_ext _ _))
          | fakeMutLoan α v =>
              exact .fakeMutLoan rfl (by simp only [Value.toBC])
                (BC.LftLe.refl rfl)
                (ihA hstrict hwf (hnil _) (by
                  simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
                  omega))
          | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
              have hsource := hwf
              obtain ⟨hα, hβ, hab, hc, hcp, hpf, hs, hh, hvis, hwp, hwf, hts⟩ := hwf
              have hview := ihA hstrict hc (hnil _) (by
                simp only [Value.resLoan.sizeOf_spec] at hsize
                omega)
              have hwlatest : (latestFuture τ_f τs).WellFormedL D Δ.toBC := by
                rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with he | hm
                · rw [he]
                  exact (hwf).toL
                · exact (hts _ hm).toL
              cases res with
              | true =>
                  exact .resLoan rfl hα hβ (.refl rfl) hview
                    (latestFuture_mem τ_f τs)
                    (.refl rfl (by simp only [Value.toBC]) (BC.ExtLftCtx.noForbidden_ext _ _))
              | false =>
                  cases vis with
                  | false =>
                      simpa only [Value.toBC] using
                        SharedSubtypeVTB.resLoan_hidden_future hD hm hsource (hvis rfl)
                          (latestFuture_mem τ_f τs) (BC.ExtSubtype.refl_ext _)
                  | true =>
                      have hwlatestC : (latestFuture τ_f τs).Closed := by
                        rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with he | hm
                        · rw [he]
                          exact BC.Value.WellFormed.closed _ hwf
                        · exact BC.Value.WellFormed.closed _ (hts _ hm)
                      have hcf := BC.Compat.ofShapeRec hc.toBC hwlatest (hc.weak hD).toBC_closed
                        hwlatestC
                        (hcp.toShape.trans (hpf.toShape.trans hs.latestFuture_shape.symm))
                      exact .resLoan rfl hα hβ (.refl rfl) hview
                        (latestFuture_mem τ_f τs)
                        (.sharedResLoanActivate rfl (by simp only [Value.toBC]) hm
                          (hh rfl).1 (BC.ExtLftCtx.notForbidden_ext _ _) hcp.symm hcf)
          | resBorrow res_b ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
              cases res_b with
              | false =>
                  simpa only [Value.toBC] using SharedSubtypeVTB.resBorrow_mutable_view hm hwf
              | true =>
                  exact .resBorrow rfl hwf.1 hwf.2.1 (latestFuture_mem τ_p τs)
                    (BC.ExtSubtype.regular_to_shared hstrict hwf.2.2.2.2.2.2.1)
                    (.refl rfl (by simp only [Value.toBC]; rfl) (BC.ExtLftCtx.noForbidden_ext _ _))
          | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
              cases vis with
              | true =>
                  exact .cyclicResLoan rfl hwf.1 (latestFuture_mem τ_f τs)
                    (.refl rfl (by simp only [Value.toBC]; rfl) (BC.ExtLftCtx.noForbidden_ext _ _))
              | false =>
                  exact .cyclicResLoan rfl hwf.1 (latestFuture_mem τ_f τs)
                    (.mutLoanDeadLeft rfl (by simp only [Value.toBC]) hne
                      (hwf.2.1 rfl) (BC.ExtSubtype.refl_ext _))
          | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
              exact .cyclicResBorrow rfl (by simp only [Value.toBC]) hwf.1
                (latestFuture_mem τ_p τs)
                (BC.ExtSubtype.regular_to_shared hstrict hwf.2.2.2.1)
                (BC.ExtSubtype.refl_ext _)
          | activatedResLoan α τ_p τ_c β τ_f v_l =>
              have hi := ihA hm hwf.2.2.1
                (hsub (fun _ _ => by simp [Value.sharedHiddenConstraints])) (by
                simp only [Value.activatedResLoan.sizeOf_spec] at hsize
                omega)
              exact .activatedResLoan rfl (by simp only [Value.toBC]) hwf.1
                (.refl rfl) (BC.ExtSubtype.refl_ext _)
                (ihB hm hwf.2.2.1 (hsub (fun _ _ => by simp [Value.sharedHiddenConstraints])) (by
                simp only [Value.activatedResLoan.sizeOf_spec] at hsize
                omega) hwf.2.2.2 rfl rfl)
          | ghost v_l =>
              have hi := ihA hm (v := v_l) hwf
                (hsub (fun _ _ => by simp [Value.sharedHiddenConstraints])) (by
                simp only [Value.ghost.sizeOf_spec] at hsize
                omega)
              simp only [Value.toBC]
              exact .ghost rfl hi
          | activatedResBorrow α τ_p β τ_f v_b =>
              have hi := ihA hm hwf.2.1
                (hsub (fun _ _ => by simp [Value.sharedHiddenConstraints])) (by
                simp only [Value.activatedResBorrow.sizeOf_spec] at hsize
                omega)
              exact .activatedResBorrow (α' := α) rfl (by simp only [Value.toBC])
                (ihB hm hwf.2.1 (hsub (fun _ _ => by simp [Value.sharedHiddenConstraints])) (by
                simp only [Value.activatedResBorrow.sizeOf_spec] at hsize
                omega) hwf.2.2 rfl rfl)
          | shrLoan vis ℓ α v =>
              /- `toBC`'s visible-SL case keeps the BC shared-loan wrapper, so the
                 shared view is `SharedSubtype-SharedLoan`; `toBC`'s hidden-SL case
                 drops it, and `SharedSubtype-SharedLoan-Left`, which carries no
                 side condition, bridges the gap. -/
              cases vis with
              | true =>
                  exact .shrLoan (β := α) rfl (by simp only [Value.toBC])
                    (ihA hm hwf.2 (hsub (fun _ _ => by simp [Value.sharedHiddenConstraints])) (by
                      simp only [Value.shrLoan.sizeOf_spec] at hsize
                      omega))
              | false =>
                  exact .shrLoanLeft rfl
                    (by
                      simp only [Value.toBC]
                      exact ihA hm hwf.2 (hsub (fun _ _ => by simp [Value.sharedHiddenConstraints])) (by
                        simp only [Value.shrLoan.sizeOf_spec] at hsize
                        omega))
          | shrBorrow ℓ α₀ τ₀ α τ =>
              exact .shrBorrow (τ' := τ) rfl (by simp only [Value.toBC]) hwf.2.1
                (BC.ExtSubtype.regular_to_shared hm hwf.1)
          | deadShrBorrow α τ₀ τ =>
              exact .deadShrBorrow (τ' := τ) rfl (by simp only [Value.toBC])
                (BC.LftLe.refl rfl) (BC.ExtSubtype.regular_to_shared hm hwf.1)
          | box v =>
              exact .box rfl (by simp only [Value.toBC]) (ihA hm hwf (hsub (fun _ _ => by simp [Value.sharedHiddenConstraints])) (by
                simp only [Value.box.sizeOf_spec] at hsize
                omega))
          | bot v τ =>
              cases v with
              | none => exact .botBot rfl (by simp only [Value.toBC]) (BC.Compat.refl rfl)
              | some v =>
                  exact .botBot rfl (by simp only [Value.toBC]) (BC.Compat.refl rfl)
          | adt T n cons αs τs vs ηs =>
              obtain ⟨⟨T_d, hd, hshape, hlenα, _, hnlt, -, hfield_clause⟩, hvs, hwfa⟩ := hwf
              have hfields : ∀ k (hk : k < vs.length),
                  SharedSubtypeVTB D Δ U Γ m vs[k] vs[k].toBC := by
                intro k hk
                refine ihA hm (Values.WellFormed.get hvs k hk)
                  (Value.SatBelowMode.sub (fun _ => Value.sharedHiddenConstraints_adt_subset k hk) hshc) ?_
                have hcomponent := Values.getElem_sizeOf_lt vs k hk
                simp only [Value.adt.sizeOf_spec] at hsize
                omega
              cases cons with
              | true =>
                  refine .cons (μs := vs.map Value.toBC)
                    rfl (by simp only [Value.toBC]) rfl (fun _ _ => BC.Compat.refl rfl)
                    (by simp) (fun k hk => ?_)
                  simpa only [List.getElem_map] using hfields k hk
              | false =>
                  have hsome : ∃ lfts, αs = some lfts := by
                    cases αs with
                    | none => simp at hshape
                    | some lfts => exact ⟨lfts, rfl⟩
                  obtain ⟨lfts, rfl⟩ := hsome
                  simp only [Option.getD_some] at hfield_clause
                  obtain ⟨hlen, _, hhas⟩ := hfield_clause _ rfl
                  obtain ⟨_, hη, hty⟩ := hhas trivial
                  refine .adt rfl (by simp only [Value.toBC, coeLft_eq_map]) hd
                    (by simpa using hlenα lfts rfl) rfl (fun _ _ => BC.Compat.refl rfl)
                    hnlt hη ?_ rfl hlen (fun k hk hk' => ?_)
                  · /- In `shared-exists(ρ)` the S-ADT premise `Γ ⊢ η_l ≥ ρ` is the recorded
                       constraint `ρ ≤ η_l` of `shared_hidden_constraints` (`hshc`). -/
                    intro ρ hmρ l hl
                    subst hmρ
                    cases ρ with
                    | none => exact BC.LftLe.deadLe BC.LftDead.empty
                    | some ρ => exact Value.SatBelowMode.shc hshc _ (Value.sharedHiddenConstraints_adt_mem l hl)
                  /- `SharedSubtype-Adt`'s field premise follows by `SharedSubtypeVTB.trans_hasType`:
                     `ih` gives `vs[k] ≤ˢ vs[k].toBC`, and `Value.WellFormed`'s `HasType`
                     (`¬cons`) clause gives `vs[k].toBC ≤ (fieldTypes n ᾱ τ̄ η⃗)[k]`
                     (`has_type`), an extended step in the shared mode `m`. -/
                  have hwfk := Values.WellFormed.get hvs k hk
                  exact ihB hm hwfk
                    (Value.SatBelowMode.sub (fun _ => Value.sharedHiddenConstraints_adt_subset k hk)
                      hshc)
                    (by
                      have hcomponent := Values.getElem_sizeOf_lt vs k hk
                      simp only [Value.adt.sizeOf_spec] at hsize
                      omega) (hty k hk hk') rfl rfl
        have hB : ∀ {Γe : BC.ExtLftCtx} {Α' : BC.LftSet} {Y Y' : Multiset Lifetime}
            {w : Value} {τ : BC.Value}, HasTypeY D Δ Γe Α' Y Y' w τ → v = w →
            Γe.ctx = Γ.toLftCtx → Γe.exists = ∅ → SharedSubtypeVTB D Δ U Γ m v τ := by
          intro Γe Α' Y Y' w τ hty
          induction hty with
          | exact ht _ _ =>
              intro hvw _ _
              subst hvw ht
              exact hA
          | @tail Γe _ _ _ _ _ Y₂ _ τ₁ τ₂ hty₁ hchain _ _ _ hbind _ _ ih =>
              intro hvw hctx hex
              have hv₁ := ih hvw hctx hex
              by_cases hY : Y₂ = ∅
              · subst hY
                refine Chain.induction (fun a => SharedSubtypeVTB D Δ U Γ m v a) hchain hv₁ ?_
                intro X hX a b hab ha
                have hX0 : X = ∅ := by
                  refine Finset.eq_empty_of_forall_notMem fun γ hγ => ?_
                  have := hX γ hγ
                  simp at this
                subst hX0
                have h₁ := BC.ExtSubtype.drop_consumed (Y' := ∅) (Finset.empty_subset _)
                  (Γ₀ := Γe.ctx) (X := Γe.exists ∪ ∅) (Y := Γe.consumed) hab
                rw [hex, hctx, Finset.empty_union] at h₁
                exact SharedSubtypeVTB.trans_none hnone hm hD hwf hshc ha
                  (BC.ExtSubtype.regular_to_shared hm h₁)
              · /- HasType-Tail binding lifetimes: `v` is a dead mutable borrow or an activated
                   reserved loan (`bindable(v)`). -/
                obtain ⟨ηs, hbv, -⟩ := hbind hY
                cases hbv with
                | deadMutBorrow hd =>
                    /- The typing is built in `shared-strict`, where the chain steps are absorbed
                       whatever they bind (`SharedSubtypeVTB.dmb_step`), then lifted to `m`. -/
                    subst hd
                    subst hvw
                    refine SharedSubtypeVTB.liftStrict (U := U) Γ hm hshc.shc ?_
                    refine Chain.induction _ hchain
                      (SharedSubtypeVTB.dmb_hasType hD hwf hty₁ rfl hctx) ?_
                    intro X _ a b hab ha
                    exact SharedSubtypeVTB.dmb_step hD hwf hab rfl
                      (by rw [← hctx]; exact BC.Ctx.Le.refl _) ha
                | activatedResLoan hd =>
                    /- TODO(exadt-w1): HasType-Tail binding retained lifetimes `η⃗` of an
                       activated reserved loan `v = act_res_loan(α, τ_p, τ_c, β, τ_f, v_l, η⃗)`.
                       Steps on the current type are absorbed by SharedSubtype-ReservedLoan-Dead-Right
                       (only `Compat`), and the steps on the future type of the view of `v_l` at
                       `&mut_loan β τ_f` (SharedSubtype-ActivatedReservedLoan-Skip) bind nothing
                       (ExtSubtype-MutableLoan seals). Missing: a chain may activate, then cross a
                       dead `β` by ExtSubtype-MutableLoan-Dead-Left and bind `η⃗` in the future type
                       itself (e.g. fold a constructor with existential lifetimes in `η⃗`); the view
                       must then be a view of the loan `v_l` at a type binding lifetimes it does not
                       hold, which the views of `v_l` (in `ext(Γ)`, binding nothing) do not give in
                       `shared-strict`. Either the step lemma for the views of `v_l` with
                       bindings in `shared-exists` modes, or a counterexample. -/
                    sorry
          | @tuple _ _ _ _ _ _ vs τs _ _ hs ht hlen _ _ _ _ _ _ hcomp =>
              intro hvw hctx hex
              subst hvw ht
              subst hs
              exact .tuple rfl rfl hlen.symm fun i hi => ihB hm (Values.WellFormed.get hwf i hi)
                (Value.SatBelowMode.sub (fun _ => Value.sharedHiddenConstraints_tuple_subset i hi)
                  hshc)
                (by
                  have hcomponent := Value.getElem_size_lt vs i hi
                  omega)
                (hcomp i hi (by omega) (by omega) (by omega)) hctx hex
          | @cons _ _ _ _ _ _ T n αs? τs υs ηs τs' _ _ hs ht hlen _ _ _ _ _ _ hcomp =>
              intro hvw hctx hex
              subst hvw ht
              subst hs
              obtain ⟨⟨T_d, hd, hshape, hlenα, _, hnlt, -, -⟩, hvs, -⟩ := hwf
              exact .cons rfl rfl rfl (fun _ _ => BC.Compat.refl rfl) hlen.symm fun k hk =>
                ihB hm (Values.WellFormed.get hvs k hk)
                  (Value.SatBelowMode.sub (fun _ => Value.sharedHiddenConstraints_adt_subset k hk)
                    hshc)
                  (by
                    have hcomponent := Values.getElem_sizeOf_lt υs k hk
                    simp only [Value.adt.sizeOf_spec] at hsize
                    omega)
                  (hcomp k hk (by omega) (by omega) (by omega)) hctx hex
          | @fold _ _ _ _ _ _ T T_d n αs? αs' τs τs' υs ηs τf _ _ hs ht hd hn hlenα hlenτ hcompat
              hη _ _ _ _ _ hτf hlenf _ _ _ _ _ _ _ hcomp =>
              intro hvw hctx hex
              subst hvw ht
              subst hs
              obtain ⟨-, hvs, -⟩ := hwf
              have hlen : υs.length = τf.length := by
                rw [← hτf]
                simp only [BC.TypeDecl.fieldTypes, List.length_map]
                exact hlenf
              refine .adt rfl rfl hd hlenα hlenτ hcompat hn hη ?_ hτf hlen
                (fun k hk hk' => ?_)
              · intro ρ hmρ l hl
                subst hmρ
                cases ρ with
                | none => exact BC.LftLe.deadLe BC.LftDead.empty
                | some ρ =>
                    exact Value.SatBelowMode.shc hshc _ (Value.sharedHiddenConstraints_adt_mem l hl)
              · exact ihB hm (Values.WellFormed.get hvs k hk)
                  (Value.SatBelowMode.sub (fun _ => Value.sharedHiddenConstraints_adt_subset k hk)
                    hshc)
                  (by
                    have hcomponent := Values.getElem_sizeOf_lt υs k hk
                    simp only [Value.adt.sizeOf_spec] at hsize
                    omega)
                  (hcomp k hk hk' (by omega) (by omega)) hctx hex
          | mutBorrow hs ht hge _ hprom _ _ _ _ _ _ hcont =>
              intro hvw hctx hex
              subst hvw ht
              subst hs
              rw [hctx] at hge
              have hprom' := BC.ExtSubtype.unseal hprom
              rw [hctx] at hprom'
              exact .mutBorrow rfl rfl (BC.LftLe.trans hge hwf.1)
                (BC.ExtSubtype.regular_to_shared hstrict (hprom'.trans_ext hwf.2.2.1))
                (ihB hstrict hwf.2.2.2.1 (hnil _) (by simp_all; omega) hcont hctx hex)
          | cyclicMutBorrow hs ht hge _ hprom _ _ _ _ _ _ hchain _ _ _ =>
              intro hvw hctx hex
              subst hvw ht
              subst hs
              rw [hctx] at hge
              have hprom' := BC.ExtSubtype.unseal hprom
              rw [hctx] at hprom'
              have hchain' :=
                Chain.mapGen (Γ' := .ext Γ.toLftCtx) (Α' := ∅) (m' := .regular) id hchain
                  (fun _ => le_rfl) (fun X _ a b hab => by
                  have h₁ := BC.ExtSubtype.drop_consumed (Y' := ∅) (Finset.empty_subset _) hab
                  simp only [BC.ExtLftCtx.withExists] at h₁ ⊢
                  rw [hex, hctx] at h₁
                  exact h₁)
              have hpin := Pin.append_chain_mono hD (BC.Ctx.Le.refl _) hwf.2.2.2.2.2.1
                hwf.2.2.2.2.2.2.2.1 hchain'
              rw [← hm.strict_eq] at hpin
              exact .cyclicMutBorrow rfl rfl hge
                (BC.ExtSubtype.regular_to_shared hstrict (hprom'.trans_ext hwf.2.2.2.2.2.2.1))
                hpin
          | resLoan hs ht hge hle _ hprom hfut _ _ _ _ _ _ _ _ hcont =>
              intro hvw hctx hex
              subst hvw ht
              subst hs
              rw [hctx] at hge hle
              obtain ⟨hα, hβ, _, hc, _, _, _, _, _, hwp, _, _⟩ := hwf
              have hprom' := BC.ExtSubtype.unseal hprom
              rw [hctx] at hprom'
              have hfut' := BC.ExtSubtype.unseal hfut
              rw [hctx] at hfut'
              have hcompat := (hprom'.toCompatRec_target hD hwp.toL).symm
              refine .resLoan rfl (BC.LftLe.trans hge hα) (BC.LftLe.trans hβ hle) hcompat
                (ihB hstrict hc (hnil _) (by
                  simp only [Value.resLoan.sizeOf_spec] at hsize
                  omega) hcont hctx hex)
                (latestFuture_mem _ _) ?_
              refine .resLoan rfl rfl (BC.LftLe.refl rfl) (BC.LftLe.refl rfl)
                ⟨BC.ExtLftCtx.notForbidden_ext _ _, BC.ExtLftCtx.notForbidden_ext _ _,
                  BC.ExtLftCtx.notForbidden_ext _ _, BC.ExtLftCtx.notForbidden_ext _ _⟩
                (by rw [BC.ExtLftCtx.seal_ext]; exact BC.ExtSubtype.refl_ext _)
                (BC.ExtSubtype.refl_ext _) ?_
              rw [BC.ExtLftCtx.seal_ext]
              exact (BC.ExtSubtype.regular_to_shared hstrict hfut').shared_change_alpha hstrict ∅
          | shrLoanHidden hs hinner _ =>
              intro hvw hctx hex
              subst hvw
              subst hs
              exact .shrLoanLeft rfl (ihB hm hwf.2 (hsub (fun _ _ => by
                  simp [Value.sharedHiddenConstraints])) (by
                  simp only [Value.shrLoan.sizeOf_spec] at hsize
                  omega) hinner hctx hex)
          | @ghost _ _ _ _ _ inner _ _ hs hinner _ =>
              intro hvw hctx hex
              subst hvw
              subst hs
              exact .ghost rfl (ihB hm (v := inner) hwf (hsub (fun _ _ => by
                  simp [Value.sharedHiddenConstraints])) (by
                  simp only [Value.ghost.sizeOf_spec] at hsize
                  omega) hinner hctx hex)
          | @box _ _ _ _ _ inner _ _ hs ht hinner _ =>
              intro hvw hctx hex
              subst hvw ht
              subst hs
              exact .box rfl rfl (ihB hm (v := inner) hwf (hsub (fun _ _ => by
                  simp [Value.sharedHiddenConstraints])) (by
                  simp only [Value.box.sizeOf_spec] at hsize
                  omega) hinner hctx hex)
          | bot ht _ _ _ _ _ _ _ hct _ =>
              intro hvw _ _
              subst hvw ht
              exact .bot rfl hct
          | ifThenElseTrue hs ht _ _ _ _ _ hinner _ =>
              intro hvw hctx hex
              subst hvw ht
              subst hs
              have hview := PinB.strict_to_shared hm (hwf.2.2.2.1.toPinB_of_ne
                (fun _ h => by cases h) U)
              exact .ifThenElseTrue rfl rfl (ihB hm hwf.1
                (hsub (fun _ _ => by simp [Value.sharedHiddenConstraints]))
                (by simp only [Value.ifThenElse.sizeOf_spec] at hsize; omega) hinner hctx hex)
                hview
          | ifThenElseFalse hs ht _ _ _ _ _ hinner _ =>
              intro hvw hctx hex
              subst hvw ht
              subst hs
              have hview := PinB.strict_to_shared hm (hwf.2.2.2.1.toPinB_of_ne
                (fun _ h => by cases h) U)
              exact .ifThenElseFalse rfl rfl hview (ihB hm hwf.1
                (hsub (fun _ _ => by simp [Value.sharedHiddenConstraints]))
                (by simp only [Value.ifThenElse.sizeOf_spec] at hsize; omega) hinner hctx hex)
        exact ⟨hA, fun hty hctx hex => hB hty rfl hctx hex⟩

/-- A well-formed value admits its deterministic BC conversion as a bounded shared view, for
    bounds `U` containing `∅` (the view has no SharedSubtype-Lower node; the bound `∅` only serves
    the compositions with `SharedSubtypeVTB.trans_hasType` inside, see `SharedSubtypeVTB.trans_none`).
    Its folded-ADT case composes a field's view with the `has_type` chain of the field
    (`SharedSubtypeVTB.trans_hasType`). -/
theorem Value.WellFormed.shared_toBCB {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {allowDead : Bool} {v : Value}
    {U : List (Option Lifetime)} (hnone : none ∈ U)
    (hm : m.IsShared) (hD : D.WellFormed)
    (hshc : Value.SatBelowMode Γ ∅ m v)
    (hwf : v.WellFormed D Δ Γ Α allowDead) :
    SharedSubtypeVTB D Δ U Γ m v v.toBC := by
  exact (Value.WellFormed.shared_toBCB_hasType hnone hD _ hm hwf hshc (Nat.lt_succ_self _)).1

/-- A typing of a well-formed value is a bounded shared view, for bounds `U` containing `∅`
    (`Value.WellFormed.shared_toBCB_hasType`, by the positional rules of `has_type`). -/
theorem SharedSubtypeVTB.trans_hasType {U : List (Option Lifetime)} {Δ : TyVarCtx}
    {Γ : LftCtx} {Αwf Α : BC.LftSet} {m : BC.ExtSubtypeMode} {allowDead : Bool} {v : Value}
    {τ' : BC.Value} (hnone : none ∈ U) (hm : m.IsShared) (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Αwf allowDead)
    (hsat : Value.SatBelowMode Γ ∅ m v)
    (h' : HasType D Δ Γ.toLftCtx Α v τ') :
    SharedSubtypeVTB D Δ U Γ m v τ' :=
  (Value.WellFormed.shared_toBCB_hasType hnone hD _ hm hwf hsat (Nat.lt_succ_self _)).2 h' rfl rfl

/-- A well-formed value admits its deterministic BC conversion as a bounded shared view, for
    any bounds (`Value.WellFormed.shared_toBCB` at the bound `∅`, whose view has no
    SharedSubtype-Lower node in a live mode). -/
theorem Value.WellFormed.shared_toBCB_any {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {allowDead : Bool} {v : Value}
    (U : List (Option Lifetime)) (hm : m.IsShared) (hD : D.WellFormed)
    (hshc : Value.SatBelowMode Γ ∅ m v)
    (hwf : v.WellFormed D Δ Γ Α allowDead) :
    SharedSubtypeVTB D Δ U Γ m v v.toBC :=
  (hwf.shared_toBCB (List.mem_singleton_self none) hm hD hshc).mapBounds U
    (BoundsLe.of_none (List.mem_singleton_self none) U)

/-- A well-formed value admits its deterministic BC conversion as a shared view. -/
theorem Value.WellFormed.shared_toBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {allowDead : Bool} {v : Value}
    (hm : m.IsShared) (hD : D.WellFormed)
    (hshc : Value.SatBelowMode Γ ∅ m v)
    (hwf : v.WellFormed D Δ Γ Α allowDead) :
    SharedSubtypeVT D Δ Γ m v v.toBC :=
  (hwf.shared_toBCB (List.mem_singleton_self none) hm hD hshc).toVT

end BorrowCheck.LLBCA

end
