module

public import BorrowCheck.LLBCA.Proofs.Subtyping
public import BorrowCheck.LLBCA.Path
public import BorrowCheck.LLBCA.Proofs.Lifetime
public import BorrowCheck.BC.Proofs.Transitivity
public import BorrowCheck.LLBCA.Proofs.Frozen
public import BorrowCheck.BC.Proofs.Callable
public import BorrowCheck.LLBCA.WellFormed
public import BorrowCheck.LLBCA.Proofs.FnPtrFresh
public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.BC.Proofs.SigRename
public import BorrowCheck.BC.Proofs.LftDrop
public import BorrowCheck.BC.Proofs.SigWellFormed

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem Values.WellFormed.get {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool} {vs : List Value}
    (h : Values.WellFormed D Δ Γ Α vs allowDead) (i : Nat) (hi : i < vs.length) :
    vs[i].WellFormed D Δ Γ Α allowDead := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

/-- **A subsumed hidden shared loan is justified without a liveness check.**

    The shared-loan clause of `Value.WellFormed` demands a *live* justifier, but
    that demand costs nothing: a dead justifier `γ` above `α` makes `α` itself
    dead (`Lft-Le-Dead`), which is the clause's other disjunct. So the plain
    subsumption `∃ γ ∈ Α, α ⊑ γ` — the form every LLBCα subtyping rule and every
    `Α`-retargeting hypothesis carries — always yields the clause's shape. -/
theorem hiddenJustifyLive {Γ : LftCtx} {Α : BC.LftSet} {α : Option Lifetime}
    (h : ∃ γ ∈ Α, BC.LftLe Γ α γ) :
    BC.LftDead Γ α ∨ ∃ γ ∈ Α, BC.LftLe Γ α γ ∧ ¬ BC.LftDead Γ γ := by
  obtain ⟨γ, hγ, hle⟩ := h
  by_cases hdγ : BC.LftDead Γ γ
  · exact Or.inl (BC.LftDead.leDead hdγ hle)
  · exact Or.inr ⟨γ, hγ, hle, hdγ⟩

/-- The permissive-mode packaging of `hiddenJustifyLive`: at `allowDead = true`
    the shared-loan clause is *equivalent* to the liveness-free
    `LftDead Γ α ∨ ∃ γ ∈ Α, α ⊑ γ`, since the deadness disjunct absorbs a dead
    justifier. -/
theorem hiddenJustify {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool}
    {α : Option Lifetime} (hmode : allowDead = true)
    (h : BC.LftDead Γ α ∨ ∃ γ ∈ Α, BC.LftLe Γ α γ) :
    (allowDead = true ∧ BC.LftDead Γ α) ∨
      ∃ γ ∈ Α, BC.LftLe Γ α γ ∧ ¬ BC.LftDead Γ γ := by
  rcases h with hd | hex
  · exact Or.inl ⟨hmode, hd⟩
  · exact (hiddenJustifyLive hex).imp (fun hd => ⟨hmode, hd⟩) id

theorem Values.AllValidLifetimes.get {Γ : LftCtx} {vs : List Value}
    (h : Values.AllValidLifetimes Γ vs) (i : Nat)
    (hi : i < vs.length) :
    Value.AllValidLifetimes Γ vs[i] := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

private theorem Values.MutLoansLive.get {Γ : LftCtx} {vs : List Value}
    (h : Values.MutLoansLive Γ vs) (i : Nat) (hi : i < vs.length) :
    vs[i].MutLoansLive Γ := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

theorem Value.WellFormed.deadMutBorrow_lifetime_eq_none {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool}
    {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value}
    (hwf : (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c).WellFormed D Δ Γ Α allowDead)
    (hal : Value.AllValidLifetimes Γ
      (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c)) :
    α = none := by
  cases α with
  | none => rfl
  | some α => exact (hwf.2.1.not_live hal.1).elim

theorem Value.WellFormed.deadShrBorrow_lifetime_eq_none {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool}
    {α : Option Lifetime} {τ₀ τ : BC.Value}
    (hwf : (Value.deadShrBorrow α τ₀ τ).WellFormed D Δ Γ Α allowDead)
    (hal : Value.AllValidLifetimes Γ (.deadShrBorrow α τ₀ τ)) :
    α = none := by
  cases α with
  | none => rfl
  | some α => exact (hwf.1.not_live hal.1).elim

/-- The enclosing-shared-loan index the well-formedness descent reaches at the
    end of the path `P`, started from the ambient index `Α` at `v`.

    This mirrors, clause by clause, the way `Value.WellFormed` threads `Α` into
    its sub-values: the filter below `α₀` behind a mutable borrow and in a
    reserved loan's current value, the stored set `Α_c` behind a cyclic mutable
    borrow and in a cyclic reserved loan's current value,
    `insert α Α` under a *visible* shared
    loan, and `Α` unchanged through every wrapper (`.var`, `.fakeMutLoan`,
    `.bot`, `.deadMutBorrow`, `.deadShrBorrow`, a *hidden* shared loan) and
    through ADT and tuple fields. Off-shape steps (a path element that selects
    no child) are irrelevant — nothing is ever read along them — and answer the
    ambient index.

    It exists only to *state* `Value.WellFormed.read_at`, the deterministic
    companion of `Value.WellFormed.read`: a caller that reads at a path and a
    caller that writes at the same path then agree on the index syntactically,
    which an existentially quantified index can never provide. -/
noncomputable def Value.alphaAt (Γ : LftCtx) : BC.LftSet → Value → PathElems → BC.LftSet
  | Α, _, [] => Α
  | Α, .var _ v, .var :: P => Value.alphaAt Γ Α v P
  | Α, .box v, .deref :: P => Value.alphaAt Γ Α v P
  | Α, .ifThenElse _ _ v _ _, .ifThenElse :: P => Value.alphaAt Γ Α v P
  | Α, .mutBorrow _ α₀ _ _ _ v, .deref :: P =>
      Value.alphaAt Γ (BC.LftSet.filterLe Γ (some α₀) Α) v P
  | _, .cyclicMutBorrow _ Α_c _ _ _ _ _ v, .cycle :: P => Value.alphaAt Γ Α_c v P
  | Α, .bot (some v) _, .bot :: P => Value.alphaAt Γ Α v P
  | Α, .virtualMutLoan _ _ v _ _, .loan :: P => Value.alphaAt Γ Α v P
  | Α, .fakeMutLoan _ v, .loan :: P => Value.alphaAt Γ Α v P
  | Α, .resLoan _ _ α₀ _ _ v _ _ _ _ _, .loan :: P =>
      Value.alphaAt Γ (BC.LftSet.filterLe Γ (some α₀) Α) v P
  | Α, .activatedResLoan _ _ _ _ _ v, .loan :: P => Value.alphaAt Γ Α v P
  | Α, .activatedResBorrow _ _ _ _ v, .loan :: P => Value.alphaAt Γ Α v P
  | _, .cyclicResLoan _ _ Α_c _ _ _ _ v, .loan :: P => Value.alphaAt Γ Α_c v P
  | Α, .shrLoan vis _ α v, .loan :: P =>
      Value.alphaAt Γ (if vis then insert α Α else Α) v P
  | Α, .tuple vs, .field i :: P =>
      match vs[i]? with
      | some v => Value.alphaAt Γ Α v P
      | none => Α
  | Α, .adt _ _ _ _ _ vs, .field i :: P =>
      match vs[i]? with
      | some v => Value.alphaAt Γ Α v P
      | none => Α
  | Α, _, _ => Α

/-- The coverage conjunct of the cyclic clauses of `Value.WellFormed` (cyclic mutable
    loan, cyclic reserved borrow): every member of the stored set `Α_c` is dead (in
    the permissive mode) or below a live member of the index `Α`. It has exactly the
    shape of the hidden shared loan's justification, pointwise. -/
def CyclicCover (Γ : LftCtx) (Α Α_c : BC.LftSet) (allowDead : Bool) : Prop :=
  ∀ γ, some γ ∈ Α_c →
    (allowDead ∧ BC.LftDead Γ (some γ)) ∨
    ∃ x ∈ Α, BC.LftLe Γ (some γ) x ∧ ¬ BC.LftDead Γ x

theorem CyclicCover.mono_allowDead {Γ : LftCtx} {Α Α_c : BC.LftSet}
    {allowDead allowDead' : Bool} (h : CyclicCover Γ Α Α_c allowDead)
    (hAD : allowDead = true → allowDead' = true) :
    CyclicCover Γ Α Α_c allowDead' := by
  intro γ hγ
  rcases h γ hγ with hdead | hex
  · exact Or.inl ⟨hAD hdead.1, hdead.2⟩
  · exact Or.inr hex

/-- A nonempty lifetime that is live is not dead. -/
theorem liveOpt_some_not_dead {Γ : LftCtx} {α : Lifetime}
    (h : BC.LftLiveOpt Γ (some α)) : ¬ BC.LftDead Γ (some α) :=
  fun hd => hd.not_live h

/-- With all members of the stored set live, the deadness disjunct is never used, so
    the mode is irrelevant. -/
theorem CyclicCover.of_live {Γ : LftCtx} {Α Α_c : BC.LftSet}
    {allowDead allowDead' : Bool} (h : CyclicCover Γ Α Α_c allowDead)
    (hl : ∀ γ ∈ Α_c, BC.LftLiveOpt Γ γ) :
    CyclicCover Γ Α Α_c allowDead' := by
  intro γ hγ
  rcases h γ hγ with hdead | hex
  · exact absurd hdead.2 (liveOpt_some_not_dead (hl _ hγ))
  · exact Or.inr hex

/-- Retargeting the index of a coverage conjunct, as for the hidden shared loan in
    `Value.WellFormed.change_alpha`. -/
theorem CyclicCover.retarget {Γ : LftCtx} {Α Α' Α_c : BC.LftSet} {allowDead : Bool}
    (h : CyclicCover Γ Α Α_c allowDead)
    (hΑ : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ) :
    CyclicCover Γ Α' Α_c allowDead := by
  intro g hg
  rcases h g hg with hdead | ⟨γ, hγ, hle, hnd⟩
  · exact Or.inl hdead
  · rcases hΑ γ hγ with hdeadγ | ⟨δ, hδ, hle'⟩
    · exact absurd hdeadγ hnd
    · exact Or.inr ⟨δ, hδ, BC.LftLe.trans hle hle',
        fun hdδ => hnd (BC.LftDead.leDead hdδ hle')⟩

/-- Shrinking the stored set of a coverage conjunct. -/
theorem CyclicCover.subset {Γ : LftCtx} {Α Α_c Α'_c : BC.LftSet} {allowDead : Bool}
    (h : CyclicCover Γ Α Α_c allowDead) (hsub : Α'_c ⊆ Α_c) :
    CyclicCover Γ Α Α'_c allowDead :=
  fun γ hγ => h γ (hsub hγ)

/-- Lifetime-context weakening of a coverage conjunct, as for the hidden shared loan
    in `Value.WellFormed.mono`. -/
theorem CyclicCover.mono {Γ Γ' : LftCtx} {Α Α_c : BC.LftSet} {allowDead : Bool}
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hDeadBack : allowDead = false →
      ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α)
    (h : CyclicCover Γ Α Α_c allowDead) :
    CyclicCover Γ' Α Α_c allowDead := by
  intro g hg
  rcases h g hg with hdead | ⟨γ, hγ, hle, hnd⟩
  · exact Or.inl ⟨hdead.1, hΓΓ'.lftDead hdead.2⟩
  · by_cases hdγ : BC.LftDead Γ' γ
    · by_cases hAD : allowDead = true
      · exact Or.inl ⟨hAD, BC.LftDead.leDead hdγ (hΓΓ'.lftLe hle)⟩
      · exact absurd (hDeadBack (by simpa using hAD) γ hdγ) hnd
    · exact Or.inr ⟨γ, hγ, hΓΓ'.lftLe hle, hdγ⟩

/-- The visible type of a well-formed function pointer is a well-formed BC
    type. -/
theorem Value.WellFormed.fnPtr_visible {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    BC.Value.WellFormedL D Δ.toBC τ_fn := by
  obtain ⟨f_d, hf, hlen, n, C₀, τs_fn, τ', heq, hsig, hwfn, hwτ, hsym, hval, hmove, hforget,
    hcall, hγ, hss, hw₀, hshape⟩ := h
  exact hwfn.toL

/-- The pinned initial visible type of a well-formed function pointer is a
    well-formed shared subtype of its visible type. -/
theorem Value.WellFormed.fnPtr_pin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    BC.SharedSubtype D Δ.toBC Γ τ_fn_0 τ_fn ∧ BC.Value.WellFormedL D Δ.toBC τ_fn_0 ∧
      ∃ n C τs_0 τ'_0, τ_fn_0 = .fnPtr n C τs_0 τ'_0 := by
  obtain ⟨f_d, hf, hlen, n, C₀, τs_fn, τ', heq, hsig, hwfn, hwτ, hsym, hval, hmove, hforget,
    hcall, hγ, hss, hw₀, hshape⟩ := h
  exact ⟨hss, hw₀.toL, n, C₀, τs_fn, τ', heq⟩

/-- The pinned initial visible type of a well-formed function pointer is a
    well-formed (closed) BC type. -/
theorem Value.WellFormed.fnPtr_pin_wf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    BC.Value.WellFormed D Δ.toBC τ_fn_0 := by
  obtain ⟨f_d, hf, hlen, n, C₀, τs_fn, τ', heq, hsig, hwfn, hwτ, hsym, hval, hmove, hforget,
    hcall, hγ, hss, hw₀, hshape⟩ := h
  exact hw₀

/-- The visible type of a well-formed function pointer is a function-pointer
    type. -/
theorem Value.WellFormed.fnPtr_shape {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    ∃ n C τs' τ', τ_fn = .fnPtr n C τs' τ' := by
  obtain ⟨f_d, hf, hlen, n, C₀, τs_fn, τ', heq, hsig, hwfn, hwτ, hsym, hval, hmove, hforget,
    hcall, hγ, hss, hw₀, hshape⟩ := h
  exact hshape

/-- The heads a function-pointer visible type cannot have: everything but a
    function-pointer type, a bottom, or a type variable. -/
def fnPtrForeignHead : BC.Value → Bool
  | .fnPtr .. | .bot _ | .var _ => false
  | _ => true

/-- A well-formed function pointer is never seen by BC through a structural,
    borrow, loan, literal, symbolic or conditional type: its visible type is a
    function-pointer type. -/
theorem Value.WellFormed.fnPtr_visible_absurd {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead)
    (hhead : fnPtrForeignHead τ_fn = true) : False := by
  obtain ⟨n, C, τs', τ', rfl⟩ := h.fnPtr_shape
  simp [fnPtrForeignHead] at hhead

/-- Ending the dead lifetimes of a type whose lifetimes are valid changes
    nothing (layout annotations are left alone). -/
theorem endDead_self_of_valid {Γ : LftCtx} {τ : BC.Value}
    (h : τ.AllValidLifetimes Γ) : τ.endDeadLifetimes Γ = τ := by
  have hg : ∀ α : Option Lifetime, BC.LftLiveOpt Γ α →
      (if BC.LftDead Γ α then none else α) = α := by
    intro α hα
    by_cases hd : BC.LftDead Γ α
    · cases α with
      | none => simp
      | some a => exact (hd.not_live hα).elim
    · rw [if_neg hd]
  exact BC.Value.mapOptLifetimesNoLayout_eq_self hg τ h

/-- Ending the dead lifetimes of the type arguments of a function pointer whose
    lifetimes are valid changes nothing (layout annotations are left alone). -/
theorem fnPtrArgs_endDead_self {Γ : LftCtx} {τs : List BC.Value}
    (h : ∀ τ ∈ τs, τ.AllValidLifetimes Γ) :
    τs.map (BC.Value.endDeadLifetimes Γ) = τs :=
  (List.map_congr_left (fun τ hτ => endDead_self_of_valid (h τ hτ))).trans (List.map_id _)

/-- The signature condition of the function-pointer well-formedness
    (`doc/Proofs/llbca.typ`, "Function pointers"): the visible type `τ_fn` binds
    `n` lifetimes and is a shared supertype of the signature of `f_d` at some
    lifetime arguments `κ^?⃗`, the fresh lifetimes `β⃗` being bound by `τ_fn`, and
    the signature is callable — in the permissive mode, once the dead lifetimes of
    its arguments are replaced by `∅`. -/
def FnPtrSig (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (allowDead : Bool)
    (f_d : BC.FunDecl) (τs : List BC.Value) (τ_fn : BC.Value) : Prop :=
  ∃ n C₀ τs_fn τ', τ_fn = .fnPtr n C₀ τs_fn τ' ∧
    ∃ (βs : List BC.Lifetime) (κs : List (Option BC.Lifetime)),
      BC.Fresh n βs (Γ.lifetimes ∪ BC.Values.allLifetimes τs) ∧
      κs.length = f_d.lifetimes.length ∧
      BC.SharedSubtype D Δ.toBC Γ (f_d.sig βs κs τs) τ_fn ∧
      (f_d.sig βs (if allowDead then κs.map Γ.endLft else κs)
        (if allowDead then τs.map (BC.Value.endDeadLifetimes Γ) else τs)).CallableAt
        (live := BC.LftLiveOpt) D Δ.toBC Γ

/-- In the strict mode no lifetime dies, so a lifetime live in `Γ` is live in `Γ'`. -/
theorem live_of_deadBack {Γ Γ' : LftCtx}
    (hDeadBack : ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α) :
    ∀ a, BC.LftLive Γ a → BC.LftLive Γ' a := by
  intro a ha
  by_contra hn
  exact BC.LftDead.some_iff.mp (hDeadBack _ (BC.LftDead.some_iff.mpr hn)) ha

/-- Ending the dead lifetimes keeps live lifetimes and drops the others. -/
theorem endLft_lftOptDrop (Γ : LftCtx) (o : Option Lifetime) :
    BC.LftOptDrop (BC.LftLive Γ) o (Γ.endLft o) := by
  by_cases hd : BC.LftDead Γ o
  · exact Or.inl (if_pos hd)
  · refine Or.inr ⟨if_neg hd, fun x hx => ?_⟩
    rw [show Γ.endLft o = o from if_neg hd] at hx
    subst hx
    exact by_contra fun hn => hd (BC.LftDead.some_iff.mpr hn)

/-- Ending once more in a weaker context drops lifetimes. -/
theorem endLft_lftOptDrop_of_le {Γ Γ' : LftCtx} (hle : BC.Ctx.Le Γ Γ') (o : Option Lifetime) :
    BC.LftOptDrop (BC.LftLive Γ') (Γ.endLft o) (Γ'.endLft o) := by
  by_cases hd : BC.LftDead Γ o
  · exact Or.inl (if_pos (hle.lftDead hd))
  · rw [show Γ.endLft o = o from if_neg hd]
    exact endLft_lftOptDrop Γ' o

/-- Ending the dead lifetimes of a type, then those dead in a weaker context,
    drops lifetimes. -/
theorem endDead_lftDrop_of_le {Γ Γ' : LftCtx} (hle : BC.Ctx.Le Γ Γ') (τ : BC.Value) :
    BC.Value.LftDrop (BC.LftLive Γ') (τ.endDeadLifetimes Γ) (τ.endDeadLifetimes Γ') :=
  BC.Value.lftDrop_mapOptNoLayout (fun o => endLft_lftOptDrop_of_le hle o) τ

/-- Ending the dead lifetimes of a type keeps only live lifetimes. -/
theorem endDead_lftDrop_self (Γ : LftCtx) (τ : BC.Value) :
    BC.Value.LftDrop (BC.LftLive Γ) (τ.endDeadLifetimes Γ) (τ.endDeadLifetimes Γ) :=
  endDead_lftDrop_of_le (BC.Ctx.Le.refl Γ) τ

/-- Ending introduces no lifetime. -/
theorem not_mem_allLifetimes_endDead {Γ : LftCtx} {x : Lifetime} {τ : BC.Value}
    (h : x ∉ τ.allLifetimes) : x ∉ (τ.endDeadLifetimes Γ).allLifetimes :=
  BC.Value.not_mem_allLifetimes_mapOptNoLayout (fun o ho => by
    by_cases hd : BC.LftDead Γ o
    · rw [if_pos hd] at ho; cases ho
    · rwa [if_neg hd] at ho) τ h

/-- The signature condition of the strict mode gives that of the permissive mode,
    for valid type arguments: ending the lifetime arguments drops lifetimes of the
    callable signature (`BC.Value.CallableAt.ofLftDrop`). -/
theorem FnPtrSig.toPermissive {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {f_d : BC.FunDecl} {τs : List BC.Value} {τ_fn : BC.Value}
    (hτs : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (h : FnPtrSig D Δ Γ false f_d τs τ_fn) : FnPtrSig D Δ Γ true f_d τs τ_fn := by
  obtain ⟨n, C, τs_fn, τ', hτ, βs, κs, hfr, hlen, hs, hc⟩ := h
  refine ⟨n, C, τs_fn, τ', hτ, βs, κs, hfr, hlen, hs, ?_⟩
  simp only [Bool.false_eq_true, if_false, if_true] at hc ⊢
  have hc' : (f_d.sig βs κs (τs.map (BC.Value.endDeadLifetimes Γ))).CallableAt
      (live := BC.LftLiveOpt) D Δ.toBC Γ := by
    rw [fnPtrArgs_endDead_self hτs]; exact hc
  refine BC.Value.CallableAt.ofLftDrop _ (fun _ ha => ha) hc'
    (BC.FunDecl.sig_lftDrop f_d βs (by simp) (fun i hi hi' => ?_) rfl
      (fun i hi hi' => by
        simp only [List.getElem_map]
        exact endDead_lftDrop_self Γ _))
  simp only [List.getElem_map]
  exact endLft_lftOptDrop Γ _

/-- The signature condition is monotone in the context; in the strict mode no
    lifetime may die (`hDeadBack`). The lifetimes bound by the signature are
    chosen afresh for the weaker context (`FunDecl.sig_rename_fresh`). -/
theorem FnPtrSig.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {allowDead : Bool} {f_d : BC.FunDecl} {τs : List BC.Value} {τ_fn : BC.Value}
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hDeadBack : allowDead = false →
      ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α)
    (h : FnPtrSig D Δ Γ allowDead f_d τs τ_fn) : FnPtrSig D Δ Γ' allowDead f_d τs τ_fn := by
  obtain ⟨n, C, τs_fn, τ', hτ, βs, κs, hfr, hlen, hs, hc⟩ := h
  let K : Finset BC.Lifetime := κs.toFinset.biUnion (fun κ => κ.toList.toFinset)
  obtain ⟨βs', ρ, hfr', hmap, -, -, hfix⟩ :=
    BC.Fresh.exists_swap (Y := Γ'.lifetimes ∪ BC.Values.allLifetimes τs ∪ K) hfr
  have hτβ : ∀ x ∈ βs, ∀ v ∈ τs, x ∉ v.allLifetimes := by
    intro x hx v hv hxv
    exact hfr.not_mem hx (Finset.mem_union_right _
      (BC.Values.mem_foldl_allLifetimes_iff.mpr (Or.inr ⟨v, hv, hxv⟩)))
  have hτβ' : ∀ x ∈ βs', ∀ v ∈ τs, x ∉ v.allLifetimes := by
    intro x hx v hv hxv
    exact hfr'.not_mem hx (Finset.mem_union_left _ (Finset.mem_union_right _
      (BC.Values.mem_foldl_allLifetimes_iff.mpr (Or.inr ⟨v, hv, hxv⟩))))
  have hκβ' : ∀ x ∈ βs', some x ∉ κs := by
    intro x hx hκ
    exact hfr'.not_mem hx (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨some x, List.mem_toFinset.mpr hκ, by simp⟩))
  have hsig := BC.FunDecl.sig_rename_fresh f_d ρ hmap hfix hκβ' hτβ' hτβ
  refine ⟨n, C, τs_fn, τ', hτ, βs', κs.map (Option.map ρ),
    hfr'.mono (fun x hx => Finset.mem_union_left _ hx), by simpa using hlen,
    by rw [hsig]; exact hs.mono hΓΓ', ?_⟩
  cases allowDead with
  | false =>
      simp only [Bool.false_eq_true, if_false] at hc ⊢
      rw [hsig]
      exact BC.Value.CallableAt.ctxMono (live_of_deadBack (hDeadBack rfl)) hc
  | true =>
      simp only [if_true] at hc ⊢
      have hdropκ : ∀ κ ∈ κs, ∀ x, some x ∈ [Γ.endLft κ] → κ = some x := by
        intro κ _ x hx
        simp only [List.mem_singleton] at hx
        by_cases hd : BC.LftDead Γ κ
        · rw [show Γ.endLft κ = none from if_pos hd] at hx; cases hx
        · rw [show Γ.endLft κ = κ from if_neg hd] at hx; exact hx.symm
      have hsig' := BC.FunDecl.sig_rename_fresh f_d (αs := κs.map Γ.endLft)
        (τs := τs.map (BC.Value.endDeadLifetimes Γ)) ρ hmap hfix
        (fun x hx hm => by
          obtain ⟨κ, hκ, he⟩ := List.mem_map.mp hm
          exact hκβ' x hx (hdropκ κ hκ x (by simp [he]) ▸ hκ))
        (fun x hx v hv => by
          obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hv
          exact not_mem_allLifetimes_endDead (hτβ' x hx τ hτ))
        (fun x hx v hv => by
          obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hv
          exact not_mem_allLifetimes_endDead (hτβ x hx τ hτ))
      rw [← hsig'] at hc
      refine BC.Value.CallableAt.ofLftDrop _ (fun _ ha => ha) hc
        (BC.FunDecl.sig_lftDrop f_d βs' (by simp) (fun i hi hi' => ?_) (by simp)
          (fun i hi hi' => by
            simp only [List.getElem_map]
            exact endDead_lftDrop_of_le hΓΓ' _))
      simp only [List.getElem_map]
      have hi₀ : i < κs.length := by simpa using hi
      have hκi : κs[i] ∈ κs := List.getElem_mem hi₀
      rcases hκ : κs[i] with _ | a
      · simp [BC.LftOptDrop]
      · by_cases haβ : a ∈ βs
        · have hdead : BC.LftDead Γ (some a) := BC.LftDead.some_iff.mpr (fun hl =>
            hfr.not_mem haβ (Finset.mem_union_left _ (by
              simp only [BC.LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hl))))
          have hρa : ρ a ∈ βs' := hmap ▸ List.mem_map_of_mem haβ
          have hdead' : BC.LftDead Γ' (some (ρ a)) := BC.LftDead.some_iff.mpr (fun hl =>
            hfr'.not_mem hρa (Finset.mem_union_left _ (Finset.mem_union_left _ (by
              simp only [BC.LftCtx.lifetimes, Finset.mem_union]; exact Or.inl (Or.inl hl)))))
          left
          simp only [Option.map_some]
          exact if_pos hdead'
        · have haβ' : a ∉ βs' := fun h => hκβ' a h (hκ ▸ hκi)
          have hρa : ρ a = a := hfix a haβ haβ'
          simp only [Option.map_some, hρa]
          have := endLft_lftOptDrop_of_le hΓΓ' (some a)
          rcases this with h₁ | ⟨h₁, h₂⟩
          · exact Or.inl h₁
          · refine Or.inr ⟨?_, h₂⟩
            rw [h₁]
            by_cases hd : BC.LftDead Γ (some a)
            · rw [show Γ.endLft (some a) = none from if_pos hd]; rfl
            · rw [show Γ.endLft (some a) = some a from if_neg hd]; simp [hρa]

/-- The forget clause of a type argument of a function pointer: it is forgettable
    assuming the constraints `C₀` of the pointer, opened at lifetimes fresh for
    `Γ` and for the lifetimes `X`. -/
def FnPtrForget (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (n : Nat)
    (C₀ : List BC.LftVarConstraint) (X : Finset BC.Lifetime) (τ : BC.Value) : Prop :=
  ∃ βs' : List BC.Lifetime, BC.Fresh n βs' (Γ.lifetimes ∪ X) ∧
    BC.Forgettable D Δ.toBC (Γ.extend βs' (BC.LftVarConstraint.openFree (βs'.map some) C₀))
      ∅ false τ

/-- The forget clause survives context weakening. -/
theorem FnPtrForget.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {n : Nat}
    {C₀ : List BC.LftVarConstraint} {X : Finset BC.Lifetime} {τ : BC.Value}
    (hle : BC.Ctx.Le Γ Γ') (hτX : ∀ x ∈ τ.allLifetimes, x ∈ X)
    (hCX : ∀ x ∈ BC.LftVarConstraint.lifetimes C₀, x ∈ X)
    (h : FnPtrForget D Δ Γ n C₀ X τ) : FnPtrForget D Δ Γ' n C₀ X τ := by
  obtain ⟨βs, hfr, hF⟩ := h
  exact BC.Forgettable.extend_ctxLe hle hτX hCX hfr hF

/-- The conditions marked (*) of the function-pointer well-formedness on the
    type arguments `τs`, for a given type instantiation, the pinned initial
    visible type being `τ_fn_0`. -/
def FnPtrStar (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (f_d : BC.FunDecl)
    (τ_fn_0 : BC.Value) (τs : List BC.Value) : Prop :=
  (∀ τ_j ∈ τs, τ_j.AllValidLifetimes Γ) ∧
  (∀ τ_j ∈ τs, τ_j.CallableAt (live := BC.LftLiveOpt) D Δ.toBC Γ) ∧
  ∀ n C₀ τs_fn τ', τ_fn_0 = .fnPtr n C₀ τs_fn τ' →
    ∀ γ, Γ.fresh γ → ∀ j τ_j, τs[j]? = some τ_j → ∃ τ'_j,
      EmptyInst γ τ_j τ'_j ∧ BC.Value.WellFormed D Δ.toBC τ'_j ∧
      (f_d.moveClause j = true → τ'_j.isMoveable D Δ.toBC) ∧
      (f_d.forgetClause j = true →
        ∃ βs' : List BC.Lifetime,
          BC.Fresh n βs'
            ((Γ.freshBelow γ).lifetimes ∪ τ_fn_0.allLifetimes ∪ τ'_j.allLifetimes) ∧
          BC.Forgettable D Δ.toBC
            ((Γ.freshBelow γ).extend βs' (BC.LftVarConstraint.openFree (βs'.map some) C₀))
            ∅ false τ'_j)

/-- For valid instantiations the mode of the (*) conditions is irrelevant. -/
theorem FnPtrStar.ofValid {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {allowDead : Bool}
    {f_d : BC.FunDecl} {τ_fn_0 : BC.Value} {τs : List BC.Value}
    (hτs : ∀ τ ∈ τs, τ.AllValidLifetimes Γ) :
    FnPtrStar D Δ Γ f_d τ_fn_0
        (if allowDead then τs.map (BC.Value.endDeadLifetimes Γ) else τs) =
      FnPtrStar D Δ Γ f_d τ_fn_0 τs := by
  cases allowDead with
  | false => rfl
  | true => simp only [if_true, fnPtrArgs_endDead_self hτs]

/-- The signature condition on the pinned initial visible type, read off a
    well-formed function pointer. -/
theorem Value.WellFormed.fnPtr_sig0 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value} {f_d : BC.FunDecl} (hf : D.HasFunDecl f f_d)
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    FnPtrSig D Δ Γ allowDead f_d τs τ_fn_0 := by
  obtain ⟨f_d', hf', -, n, C₀, τs_fn, τ', heq, hsig, -⟩ := h
  have he : f_d' = f_d := Option.some.inj (hf'.symm.trans hf)
  subst he
  exact ⟨n, C₀, τs_fn, τ', heq, hsig⟩

/-- The (*) conditions read off a well-formed function pointer, for the
    instantiation of its mode. -/
theorem Value.WellFormed.fnPtr_star {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value} {f_d : BC.FunDecl} (hf : D.HasFunDecl f f_d)
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    FnPtrStar D Δ Γ f_d τ_fn_0
      (if allowDead then τs.map (BC.Value.endDeadLifetimes Γ) else τs) := by
  obtain ⟨f_d', hf', -, n, C₀, τs_fn, τ', heq, -, -, -, -, hvalid, -, -, hcall, hfresh, -⟩ := h
  have he : f_d' = f_d := Option.some.inj (hf'.symm.trans hf)
  subst he
  refine ⟨hvalid, hcall, fun n' C' τs' τ'' heq' => ?_⟩
  rw [heq] at heq'
  injection heq' with hn hC
  subst hn; subst hC
  exact hfresh

/-- The forget clauses read off a well-formed function pointer. -/
theorem Value.WellFormed.fnPtr_forget {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value} {f_d : BC.FunDecl} (hf : D.HasFunDecl f f_d)
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead)
    {n : Nat} {C₀ : List BC.LftVarConstraint} {τs_fn : List BC.Value} {τ' : BC.Value}
    (heq : τ_fn_0 = .fnPtr n C₀ τs_fn τ') :
    ∀ j τ_j, τs[j]? = some τ_j → f_d.forgetClause j = true →
      FnPtrForget D Δ Γ n C₀ (τ_fn_0.allLifetimes ∪ BC.Values.allLifetimes τs) τ_j := by
  obtain ⟨f_d', hf', -, n', C', τs', τ'', heq', -, -, -, -, -, -, hforget, -⟩ := h
  have he : f_d' = f_d := Option.some.inj (hf'.symm.trans hf)
  subst he
  rw [heq] at heq'
  injection heq' with hn hC
  subst hn; subst hC
  intro j τ_j hj hc
  obtain ⟨βs, hfr, hF⟩ := hforget j τ_j hj hc
  exact ⟨βs, by rwa [← Finset.union_assoc], hF⟩

/-- Rebuild a function-pointer well-formedness from its components that do not
    depend on the context, the signature condition, the forget clauses and the (*)
    conditions of the instantiation of the target mode. -/
theorem Value.WellFormed.fnPtr_of_star {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Α Α' : BC.LftSet} {allowDead allowDead' : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value} {f_d : BC.FunDecl}
    (hf : D.HasFunDecl f f_d)
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead)
    (hsig : FnPtrSig D Δ Γ' allowDead' f_d τs τ_fn_0)
    (hforget : ∀ n C₀ τs_fn τ', τ_fn_0 = .fnPtr n C₀ τs_fn τ' →
      ∀ (j : Nat) (τ_j : BC.Value), τs[j]? = some τ_j →
      FnPtrForget D Δ Γ n C₀ (τ_fn_0.allLifetimes ∪ BC.Values.allLifetimes τs) τ_j →
      FnPtrForget D Δ Γ' n C₀ (τ_fn_0.allLifetimes ∪ BC.Values.allLifetimes τs) τ_j)
    (hstar : FnPtrStar D Δ Γ' f_d τ_fn_0
      (if allowDead' then τs.map (BC.Value.endDeadLifetimes Γ') else τs))
    (hpin : BC.SharedSubtype D Δ.toBC Γ' τ_fn_0 τ_fn) :
    (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ' Α' allowDead' := by
  have hforget₀ := @Value.WellFormed.fnPtr_forget _ _ _ _ _ _ _ _ _ _ hf h
  obtain ⟨f_d', hf', hlτ, n, C₀, τs_fn, τ', heq, -, hwτ, hwfs, hsym, -, hmove, -, -, -, -, hw₀,
    hshape⟩ := h
  have he : f_d' = f_d := Option.some.inj (hf'.symm.trans hf)
  subst he
  obtain ⟨n', C', τs', τ'', heq', hsigP⟩ := hsig
  rw [heq] at heq'
  injection heq' with hn hC
  subst hn; subst hC
  obtain ⟨hvalid, hcall, hfresh⟩ := hstar
  refine ⟨f_d', hf', hlτ, n, C₀, τs_fn, τ', heq, hsigP, hwτ, hwfs, hsym, hvalid, hmove,
    fun j τ_j hj hc => ?_, hcall, hfresh n C₀ τs_fn τ' heq, hpin, hw₀, hshape⟩
  obtain ⟨βs, hfr, hF⟩ := hforget n C₀ τs_fn τ' heq j τ_j hj (hforget₀ heq j τ_j hj hc)
  exact ⟨βs, by rwa [Finset.union_assoc], hF⟩

/-- **Valid signature arguments.** For type arguments and a pinned type with valid
    lifetimes, the signature condition (of either mode) has a strict witness whose
    lifetime arguments are valid, the bound lifetimes `β⃗` being live: it keeps `β⃗` and
    ends the other dead arguments. It is the ending of the original instantiation
    (hence still a shared subtype of `τ_fn,0`, whose lifetimes are valid), and it
    raises the instantiation whose dead lifetimes are all ended back at `β⃗` (hence it
    is still callable). -/
theorem FnPtrSig.validArgs {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {allowDead : Bool} {f : String} {f_d : BC.FunDecl} {τs : List BC.Value}
    {τ_fn_0 : BC.Value} (hf : D.HasFunDecl f f_d)
    (h : FnPtrSig D Δ Γ allowDead f_d τs τ_fn_0)
    (hlτ : τs.length = f_d.typeVars.length)
    (hwfs : ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ)
    (hτs : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (hw₀ : BC.Value.WellFormed D Δ.toBC τ_fn_0) (hv₀ : τ_fn_0.AllValidLifetimes Γ) :
    ∃ n C₀ τs_fn τ', τ_fn_0 = .fnPtr n C₀ τs_fn τ' ∧
      ∃ (βs : List BC.Lifetime) (κs : List (Option BC.Lifetime)),
        BC.Fresh n βs (Γ.lifetimes ∪ BC.Values.allLifetimes τs) ∧
        κs.length = f_d.lifetimes.length ∧
        BC.SharedSubtype D Δ.toBC Γ (f_d.sig βs κs τs) τ_fn_0 ∧
        (f_d.sig βs κs τs).CallableAt (live := BC.LftLiveOpt) D Δ.toBC Γ ∧
        ∀ κ ∈ κs, BC.LftLiveOpt (Γ.addLives βs) κ := by
  obtain ⟨n, C₀, τs_fn, τ', heq, βs, κs, hfr, hlenκ, hsub, hcall⟩ := h
  -- the instantiation whose dead arguments are all ended is callable
  have hcall' : (f_d.sig βs (κs.map Γ.endLft) τs).CallableAt
      (live := BC.LftLiveOpt) D Δ.toBC Γ := by
    cases allowDead with
    | true => simpa only [↓reduceIte, fnPtrArgs_endDead_self hτs] using hcall
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hcall
        refine BC.Value.CallableAt.ofLftDrop _ (fun _ ha => ha) hcall
          (BC.FunDecl.sig_lftDrop f_d βs (by simp) (fun i hi hi' => ?_) rfl
            (fun i hi _ => ?_))
        · simp only [List.getElem_map]
          exact endLft_lftOptDrop Γ _
        · have := endDead_lftDrop_self Γ τs[i]
          rwa [endDead_self_of_valid (hτs _ (List.getElem_mem hi))] at this
  have hτc : ∀ τ ∈ τs, τ.Closed := fun τ hτ => (hwfs τ hτ).closed
  have hβ : BC.Fresh βs.length βs Γ.lifetimes :=
    (hfr.mono Finset.subset_union_left).1 ▸ hfr.mono Finset.subset_union_left
  have hwsig := BC.FunDecl.sig_wellFormed hD hf (Δ := Δ.toBC) βs κs hlτ hwfs
  have hlτ' : f_d.binders.typeVars.length = τs.length := by
    simp [BC.FunDecl.binders, hlτ]
  have hend := BC.FunDecl.sig_endLifetimes hD hf hβ (κs := κs)
    (hok := ⟨hD, hlτ', hlτ', fun v hv => (hwfs v hv).toL,
      fun v hv => (hwfs v hv).toL, rfl, hτc, hτc⟩) rfl
    (fun j hj => BC.Value.EndLifetimes.refl_of_noLifetime
      (((hτs _ (List.getElem_mem hj)).mono fun a ha =>
        BC.LftLive.addLives_iff.mpr (Or.inl ha)).noLifetimeFor))
  have hκ' : ∀ κ ∈ BC.endLftArgs (Γ.addLives βs) κs, BC.LftLiveOpt (Γ.addLives βs) κ := by
    intro κ hκ
    obtain ⟨κ₀, -, rfl⟩ := List.mem_map.mp hκ
    exact BC.LftCtx.liveOpt_endLft _ _
  refine ⟨n, C₀, τs_fn, τ', heq, βs, BC.endLftArgs (Γ.addLives βs) κs, hfr,
    by simp [BC.endLftArgs, hlenκ], ?_, ?_, hκ'⟩
  · exact BC.SharedSubtype.endLifetimesRec hD (BC.EndCtx.refl Γ) hsub hwsig.toL hend
      (BC.Value.EndLifetimes.refl_of_noLifetime hv₀.noLifetimeFor)
      hwsig.closed hw₀.closed
  · refine BC.Value.CallableAt.ofLftRaise _ (BC.FunDecl.sig_wellFormed hD hf βs _ hlτ hwfs).closed
      (BC.FunDecl.sig_allValid hD hf hβ hκ' hτs hτc) hcall'
      (BC.FunDecl.sig_lftDrop f_d βs (by simp [BC.endLftArgs]) (fun i hi hi' => ?_) rfl
        (fun i hi _ => BC.Value.LftDrop.refl_true _))
    have hi₀ : i < κs.length := by simpa [BC.endLftArgs] using hi
    simp only [BC.endLftArgs, List.getElem_map]
    by_cases hd : BC.LftDead Γ κs[i]
    · exact Or.inl (if_pos hd)
    · refine Or.inr ⟨?_, fun _ _ => trivial⟩
      rw [show Γ.endLft κs[i] = κs[i] from if_neg hd]
      refine (if_neg fun hd' => hd ?_).symm
      generalize κs[i] = κ at hd' ⊢
      rcases hd' with ⟨hn⟩ | _
      · exact .mem fun hm => hn (BC.LftLive.addLives_iff.mpr (Or.inl hm))
      · exact .empty

/-- A well-formed function pointer whose lifetimes are valid is strictly well
    formed: the conditions (*) of the permissive mode are stated for the
    instantiation whose dead lifetimes are replaced by `∅`, which is the
    instantiation itself when its lifetimes are valid; the signature condition has
    a strict witness (`FnPtrSig.validArgs`). -/
theorem Value.WellFormed.fnPtr_toStrict {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α Α' : BC.LftSet} {allowDead : Bool} {f : String} {τs : List BC.Value}
    {τ_fn τ_fn_0 : BC.Value}
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead)
    (hall : (Value.fnPtr f τs τ_fn τ_fn_0).AllValidLifetimes Γ) :
    (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α' false := by
  have hτs : ∀ τ ∈ τs, τ.AllValidLifetimes Γ := hall.1
  obtain ⟨f_d, hf, -⟩ := id h
  have hstar := Value.WellFormed.fnPtr_star hf h
  rw [FnPtrStar.ofValid hτs] at hstar
  refine Value.WellFormed.fnPtr_of_star hf h ?_ (fun _ _ _ _ _ _ _ _ hF => hF)
    (by rw [FnPtrStar.ofValid hτs]; exact hstar) h.fnPtr_pin.1
  obtain ⟨f_d', hf', hlτ, -, -, -, -, -, -, -, hwfs, -, -, -, -, -, -, -, hwτ, -⟩ := id h
  obtain rfl : f_d' = f_d := Option.some.inj (hf'.symm.trans hf)
  obtain ⟨n, C₀, τs_fn, τ', heq, βs, κs, hfr, hlenκ, hsub, hcall, -⟩ :=
    (h.fnPtr_sig0 hf).validArgs hD hf hlτ hwfs hτs hwτ hall.2.2
  exact ⟨n, C₀, τs_fn, τ', heq, βs, κs, hfr, hlenκ, hsub, hcall⟩

/-- A well-formed function pointer may be re-annotated with any well-formed
    type satisfying the signature condition. -/
theorem Value.WellFormed.fnPtr_retype {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ'_fn τ_fn_0 : BC.Value} {f_d : BC.FunDecl}
    (_hf : D.HasFunDecl f f_d)
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead)
    (hwτ : BC.Value.WellFormed D Δ.toBC τ'_fn)
    (hpin : BC.SharedSubtype D Δ.toBC Γ τ_fn_0 τ'_fn)
    (hshape : ∃ n C τs' τ', τ'_fn = .fnPtr n C τs' τ') :
    (Value.fnPtr f τs τ'_fn τ_fn_0).WellFormed D Δ Γ Α allowDead := by
  obtain ⟨f_d', hf', hlτ, n, C₀, τs_fn, τ', heq, hsig, -, hwfs, hsym, hvalid, hmove, hforget,
    hcall, hfresh, -, hw₀, -⟩ := h
  exact ⟨f_d', hf', hlτ, n, C₀, τs_fn, τ', heq, hsig, hwτ, hwfs, hsym, hvalid, hmove, hforget,
    hcall, hfresh, hpin, hw₀, hshape⟩

/-- The visible type of a well-formed function pointer is one of its shared
    views (`SharedSubtype-FnPtr` at the witness of the invariant). -/
theorem Value.WellFormed.fnPtr_selfView {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    SharedSubtypeVT D Δ Γ (.fnPtr f τs τ_fn τ_fn_0) τ_fn := by
  have hpin := h.fnPtr_pin.1
  obtain ⟨n, C, τs', τ', hτ⟩ := h.fnPtr_shape
  exact .fnPtr (n := n) (C' := C) (τs' := τs') (τ'_out := τ') rfl hτ hpin


/-- A function pointer that is well formed in either mode is well formed in the
    permissive mode. -/
theorem Value.WellFormed.fnPtr_toPermissive {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α true := by
  cases allowDead with
  | true => exact h
  | false =>
      obtain ⟨f_d, hf, -⟩ := id h
      have hstar := Value.WellFormed.fnPtr_star hf h
      simp only [Bool.false_eq_true, if_false] at hstar
      refine Value.WellFormed.fnPtr_of_star hf h ?_ (fun _ _ _ _ _ _ _ _ hF => hF)
        (by rw [FnPtrStar.ofValid hstar.1]; exact hstar) h.fnPtr_pin.1
      exact (h.fnPtr_sig0 hf).toPermissive hstar.1

/-- **The permissive mode is weaker.** `allowDead` occurs only positively — it
    guards the deadness disjunct of the hidden shared loan's justification, and
    nowhere else — so strict well-formedness implies permissive
    well-formedness. This is the step `Reorg-EndLifetimes` takes on entry, when
    it moves from the simulation invariant to `Env.ReorgInvariant`. -/
theorem Value.WellFormed.mono_allowDead {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {v : Value} (h : v.WellFormed D Δ Γ Α false) :
    v.WellFormed D Δ Γ Α true := by
  have key : ∀ n, ∀ {v : Value} {Α : BC.LftSet},
      v.WellFormed D Δ Γ Α false → sizeOf v < n → v.WellFormed D Δ Γ Α true := by
    intro n
    induction n with
    | zero =>
        intro v Α hwf hsize
        omega
    | succ n ih =>
        intro v Α hwf hsize
        cases v with
        | lit q lv => trivial
        | ifThenElse s b v τ_i_0 τ =>
            exact ⟨ih hwf.1 (by simp at hsize; omega), hwf.2⟩
        | var name w =>
            obtain ⟨τ, hlookup, hwfInner, htype, hfrozen, hwfτ, hforget⟩ := hwf
            exact ⟨τ, hlookup, hwfInner,
              htype, hfrozen, hwfτ, hforget⟩
        | tuple vs =>
            have listKey : ∀ vs : List Value,
                Values.WellFormed D Δ Γ Α vs false →
                sizeOf vs < n + 1 →
                Values.WellFormed D Δ Γ Α vs true := by
              intro vs
              induction vs with
              | nil => intro _ _; trivial
              | cons w ws ihTail =>
                  intro hws hsz
                  exact ⟨ih hws.1 (by simp at hsz; omega),
                    ihTail hws.2 (by simp at hsz ⊢; omega)⟩
            exact listKey vs hwf (by
              simp only [Value.tuple.sizeOf_spec] at hsize; omega)
        | mutLoan _ _ _ _ _ _ => exact hwf
        | fnPtr _ _ _ _ => exact hwf.fnPtr_toPermissive
        | mutBorrow _ _ _ _ _ w =>
            exact ⟨hwf.1, hwf.2.1, hwf.2.2.1, ih hwf.2.2.2.1 (by simp_all; omega),
              hwf.2.2.2.2⟩
        | deadMutBorrow _ _ _ _ _ => exact hwf
        | cyclicMutLoan _ _ _ _ _ _ =>
            exact ⟨hwf.1, CyclicCover.mono_allowDead hwf.2.1 (fun _ => rfl), hwf.2.2⟩
        | cyclicMutBorrow _ _ _ _ _ _ _ w =>
            exact ⟨hwf.1, hwf.2.1, hwf.2.2.1,
              hwf.2.2.2.1,
              hwf.2.2.2.2.1, hwf.2.2.2.2.2⟩
        | virtualMutLoan α₀ α w τ_f τs =>
            exact ⟨ih hwf.1 (by simp_all; omega), hwf.2.1, hwf.2.2.1,
              hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2⟩
        | fakeMutLoan α w =>
            change w.WellFormed D Δ Γ Α false at hwf
            have hwSize : sizeOf w < n := by
              have hwBound :
                  sizeOf w + 1 ≤ sizeOf (Value.fakeMutLoan α w) := by
                simp only [Value.fakeMutLoan.sizeOf_spec]
                omega
              omega
            exact ih (v := w) hwf hwSize
        | shrLoan vis ℓ α w =>
            have hwSize : sizeOf w < n := by
              have hwBound :
                  sizeOf w + 1 ≤ sizeOf (Value.shrLoan vis ℓ α w) := by
                simp only [Value.shrLoan.sizeOf_spec]
                omega
              omega
            refine ⟨fun hvis => ?_, ih hwf.2 hwSize⟩
            rcases hwf.1 hvis with hdead | hex
            · exact Or.inl ⟨rfl, hdead.2⟩
            · exact Or.inr hex
        | shrBorrow _ _ _ _ _ => exact hwf
        | resLoan =>
            obtain ⟨ha, hb, hab, hc, hcp, hpf, hs, hh, hvis, hp, hf, hts⟩ := hwf
            exact ⟨ha, hb, hab, ih hc (by simp at hsize; omega),
              hcp, hpf, hs, hh, hvis, hp, hf, hts⟩
        | resBorrow => exact hwf
        | activatedResLoan =>
            exact ⟨hwf.1, hwf.2.1, ih hwf.2.2.1 (by simp at hsize; omega), hwf.2.2.2⟩
        | activatedResBorrow =>
            exact ⟨hwf.1, ih hwf.2.1 (by simp at hsize; omega), hwf.2.2⟩
        | cyclicResLoan =>
            exact hwf
        | cyclicResBorrow =>
            exact ⟨hwf.1, CyclicCover.mono_allowDead hwf.2.1 (fun _ => rfl), hwf.2.2⟩
        | deadShrBorrow _ _ _ => exact hwf
        | box w =>
            change w.WellFormed D Δ Γ Α false at hwf
            have hwSize : sizeOf w < n := by
              have hwBound : sizeOf w + 1 ≤ sizeOf (Value.box w) := by
                simp only [Value.box.sizeOf_spec]
                omega
              omega
            exact ih (v := w) hwf hwSize
        | bot wopt τ =>
            cases wopt with
            | none => exact hwf
            | some w =>
                exact ⟨hwf.1, hwf.2.1, ih hwf.2.2.1 (by simp_all; omega),
                  hwf.2.2.2⟩
        | adt T index cons αs τs vs =>
            simp only [Value.WellFormed] at hwf ⊢
            obtain ⟨hshape, hvs, hwfa⟩ := hwf
            have listKey : ∀ vs : List Value,
                Values.WellFormed D Δ Γ Α vs false →
                sizeOf vs < n + 1 →
                Values.WellFormed D Δ Γ Α vs true := by
              intro vs
              induction vs with
              | nil => intro _ _; trivial
              | cons w ws ihTail =>
                  intro hws hsz
                  exact ⟨ih hws.1 (by simp at hsz; omega),
                    ihTail hws.2 (by simp at hsz ⊢; omega)⟩
            have hvsSize : sizeOf vs < n + 1 := by
              simp only [Value.adt.sizeOf_spec] at hsize
              omega
            exact ⟨hshape, listKey vs hvs hvsSize, hwfa⟩
  exact key (sizeOf v + 1) h (Nat.lt_succ_self _)

/-- The list counterpart of `Value.WellFormed.mono_allowDead`. -/
theorem Values.WellFormed.mono_allowDead {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {vs : List Value}
    (h : Values.WellFormed D Δ Γ Α vs false) :
    Values.WellFormed D Δ Γ Α vs true := by
  induction vs with
  | nil => trivial
  | cons w ws ih => exact ⟨h.1.mono_allowDead, ih h.2⟩

/-- `Value.WellFormed.mono_allowDead` with the source mode left open: the
    permissive mode is implied by *either* mode. -/
theorem Value.WellFormed.to_allowDead {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ Α allowDead) :
    v.WellFormed D Δ Γ Α true := by
  cases allowDead with
  | false => exact h.mono_allowDead
  | true => exact h

/-- The list counterpart of `Value.WellFormed.to_allowDead`. -/
theorem Values.WellFormed.to_allowDead {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (h : Values.WellFormed D Δ Γ Α vs allowDead) :
    Values.WellFormed D Δ Γ Α vs true := by
  cases allowDead with
  | false => exact h.mono_allowDead
  | true => exact h

/-- Every value reachable inside a well-formed value is well-formed, at the
    index the descent reaches — `Value.alphaAt`.

    The enclosing shared-loan set of the reached value is *not* the ambient one:
    descending through a visible shared loan grows it, descending through a
    borrow resets it to `∅`. -/
private theorem Value.WellFormed.read_at_true {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet}
    {v r : Value} {P : PathElems} (hwf : v.WellFormed D Δ Γ Α true)
    (hread : Read v P r) :
    r.WellFormed D Δ Γ (Value.alphaAt Γ Α v P) true := by
  induction hread generalizing Α with
  | ifThenElse hv hP hr ih =>
      subst hv; subst hP
      simpa only [Value.alphaAt] using ih hwf.1
  | base hP hv =>
      subst hv
      subst hP
      exact hwf
  | var hv hP _ ih =>
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      obtain ⟨_, _, hwfInner, _, _⟩ := hwf
      simpa only [Value.alphaAt] using ih hwfInner
  | derefBox hv hP _ ih =>
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      simpa only [Value.alphaAt] using ih hwf
  | derefMutBorrow hv hP _ ih =>
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      simpa only [Value.alphaAt] using ih hwf.2.2.2.1
  | cyclicMutBorrow hv hP _ ih =>
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      simpa only [Value.alphaAt] using ih hwf.2.2.2.1
  | virtualMutLoan hv hP _ ih =>
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      simpa only [Value.alphaAt] using ih hwf.1
  | fakeMutLoan hv hP _ ih =>
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      simpa only [Value.alphaAt] using ih hwf
  | resLoan hv hP _ ih | cyclicResLoan hv hP _ ih =>
      subst hv; subst hP
      simpa only [Value.alphaAt] using ih hwf.2.2.2.1
  | activatedResLoan hv hP _ ih =>
      subst hv; subst hP
      simpa only [Value.alphaAt] using ih hwf.2.2.1
  | activatedResBorrow hv hP _ ih =>
      subst hv; subst hP
      simpa only [Value.alphaAt] using ih hwf.2.1
  | bot hv hP _ ih =>
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      simpa only [Value.alphaAt] using ih hwf.2.2.1
  | shrLoan hv hP _ ih =>
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      simpa only [Value.alphaAt] using ih hwf.2
  | fieldTuple hv hlookup hP _ ih =>
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      subst hget
      simpa only [Value.alphaAt, hlookup] using
        ih (Values.WellFormed.get hwf _ hi)
  | fieldAdt hv hlookup hP _ ih =>
      subst hv
      subst hP
      simp only [Value.WellFormed] at hwf
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      subst hget
      simpa only [Value.alphaAt, hlookup] using
        ih (Values.WellFormed.get hwf.2.1 _ hi)

/-- Every value reachable inside a well-formed value is well-formed, at the
    *permissive* mode.

    The mode cannot be `allowDead`: a read may descend into the retained value
    of a dead mutable borrow, of a dead shared borrow or of a cyclic mutable
    borrow, and `Value.WellFormed` checks those at the permissive mode
    unconditionally — no subtyping rule can repair them, so nothing stronger is
    preserved there (see the clause comments). -/
theorem Value.WellFormed.read_at {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool}
    {v r : Value} {P : PathElems} (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hread : Read v P r) :
    r.WellFormed D Δ Γ (Value.alphaAt Γ Α v P) true :=
  Value.WellFormed.read_at_true hwf.to_allowDead hread

/-- Every value reachable inside a well-formed value is well-formed.

    Only the existence of a set is claimed, which is everything the
    index-insensitive consequences of well-formedness need; consumers that must
    *name* the index use `Value.WellFormed.read_at` instead. -/
theorem Value.WellFormed.read {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool}
    {v r : Value} {P : PathElems} (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hread : Read v P r) :
    ∃ Α', r.WellFormed D Δ Γ Α' true :=
  ⟨_, hwf.read_at hread⟩

/-- `Value.alphaAt` composes along a read: descending to `r` along `P` and then
    continuing along `Q` reaches the same index as descending `P ++ Q` in one
    go.

    Only the *reached* value is fixed by the read; the continuation `Q` is
    arbitrary, and an off-shape `Q` answers the index reached at `r`, on both
    sides. -/
theorem Value.alphaAt_append {Γ : LftCtx} {v r : Value} {P : PathElems}
    (hread : Read v P r) :
    ∀ {Α : BC.LftSet} {Q : PathElems},
      Value.alphaAt Γ Α v (P ++ Q) = Value.alphaAt Γ (Value.alphaAt Γ Α v P) r Q := by
  induction hread with
  | ifThenElse hv hP hr ih =>
      intro Α Q
      subst hv; subst hP
      exact ih
  | base hP hv =>
      intro Α Q
      subst hv
      subst hP
      rfl
  | var hv hP _ ih =>
      intro Α Q
      subst hv
      subst hP
      exact ih
  | derefBox hv hP _ ih =>
      intro Α Q
      subst hv
      subst hP
      exact ih
  | derefMutBorrow hv hP _ ih =>
      intro Α Q
      subst hv
      subst hP
      exact ih
  | cyclicMutBorrow hv hP _ ih =>
      intro Α Q
      subst hv
      subst hP
      exact ih
  | virtualMutLoan hv hP _ ih =>
      intro Α Q
      subst hv
      subst hP
      exact ih
  | fakeMutLoan hv hP _ ih =>
      intro Α Q
      subst hv
      subst hP
      exact ih
  | resLoan hv hP _ ih | activatedResLoan hv hP _ ih
  | activatedResBorrow hv hP _ ih | cyclicResLoan hv hP _ ih =>
      intro Α Q
      subst hv; subst hP
      exact ih
  | bot hv hP _ ih =>
      intro Α Q
      subst hv
      subst hP
      exact ih
  | shrLoan hv hP _ ih =>
      intro Α Q
      subst hv
      subst hP
      exact ih
  | fieldTuple hv hlookup hP _ ih =>
      intro Α Q
      subst hv
      subst hP
      simp only [Value.alphaAt, List.cons_append, hlookup]
      exact ih
  | fieldAdt hv hlookup hP _ ih =>
      intro Α Q
      subst hv
      subst hP
      simp only [Value.alphaAt, List.cons_append, hlookup]
      exact ih

/-- Every component of a frozen list of values is frozen. -/
theorem Values.Frozen.get {Γ : LftCtx} {vs : List Value}
    (h : Values.Frozen Γ vs) (i : Nat) (hi : i < vs.length) :
    (vs[i]'hi).Frozen Γ := by
  induction vs generalizing i with
  | nil => exact absurd hi (by simp)
  | cons w ws ih =>
      cases i with
      | zero => exact h.1
      | succ n => exact ih h.2 n (by simpa using hi)

/-- Frozenness is inherited by every value a read reaches: `Value.Frozen`
    descends into every child a path element can select. -/
theorem Value.Frozen.read {Γ : LftCtx} {v r : Value} {P : PathElems}
    (hfrozen : v.Frozen Γ) (hread : Read v P r) : r.Frozen Γ := by
  induction hread with
  | ifThenElse hv hp hr ih =>
      subst hv
      exact ih hfrozen.1
  | base _ hv =>
      subst hv
      exact hfrozen
  | var hv _ _ ih =>
      subst hv
      exact ih (by simpa only [Value.Frozen] using hfrozen)
  | derefBox hv _ _ ih =>
      subst hv
      exact ih (by simpa only [Value.Frozen] using hfrozen)
  | derefMutBorrow hv _ _ ih =>
      subst hv
      exact ih (by simpa only [Value.Frozen] using hfrozen.2.2.2.2)
  | cyclicMutBorrow hv _ _ ih =>
      subst hv
      exact ih (by simpa only [Value.Frozen] using hfrozen.2.2.2.2.2)
  | virtualMutLoan hv _ _ ih =>
      subst hv
      exact ih (by simpa only [Value.Frozen] using hfrozen.2.2.1)
  | fakeMutLoan hv _ _ ih =>
      subst hv
      exact ih (by simpa only [Value.Frozen] using hfrozen.2)
  | resLoan hv _ _ ih =>
      subst hv
      exact ih hfrozen.2.2.2.2.1
  | activatedResLoan hv _ _ ih | activatedResBorrow hv _ _ ih | cyclicResLoan hv _ _ ih =>
      subst hv
      exact ih hfrozen.2.2.1
  | bot hv _ _ ih =>
      subst hv
      exact ih (by simpa only [Value.Frozen] using hfrozen)
  | shrLoan hv _ _ ih =>
      subst hv
      exact ih (by simpa only [Value.Frozen] using hfrozen.2)
  | fieldTuple hv hlookup _ _ ih =>
      subst hv
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      subst hget
      exact ih
        (Values.Frozen.get (by simpa only [Value.Frozen] using hfrozen) _ hi)
  | fieldAdt hv hlookup _ _ ih =>
      subst hv
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      subst hget
      exact ih
        (Values.Frozen.get (by simpa only [Value.Frozen] using hfrozen.1) _ hi)

/-- The environment-level descent index: the index `Value.alphaAt` reaches at
    `π.projs` inside the binding `π.pos` names, started from `∅` — the index at
    which `Env.WellFormed.bindingsWf` states a root's well-formedness. -/
noncomputable def Env.alphaAt (Ω : Env) (Γ : LftCtx) (π : Path) : BC.LftSet :=
  match Ω.lookup π.pos with
  | some v => Value.alphaAt Γ ∅ v π.projs
  | none => ∅

/-- The deterministic companion of `Env.wellFormed_read_of_bindings`. -/
theorem Env.wellFormed_read_at {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {allowDead : Bool}
    (hwf : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ Γ ∅ allowDead)
    {π : Path} {v : Value} (hread : EnvRead Ω π v) :
    v.WellFormed D Δ Γ (Ω.alphaAt Γ π) true := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨b, hmem⟩ := Env.mem_bindings_of_lookup hlook
      have hroot := hwf (b, _) hmem
      simpa only [Env.alphaAt, hlook] using hroot.read_at hinner

/-- `Env.alphaAt` composes with a further descent, exactly as `Value.alphaAt`
    does. -/
theorem Env.alphaAt_append {Γ : LftCtx} {Ω : Env} {π : Path} {v : Value} {Q : PathElems}
    (hread : EnvRead Ω π v) :
    Ω.alphaAt Γ (π ++ Q) = Value.alphaAt Γ (Ω.alphaAt Γ π) v Q := by
  cases hread with
  | base hlook hroot =>
      have hpos : (π ++ Q).pos = π.pos := rfl
      have hprojs : (π ++ Q).projs = π.projs ++ Q := rfl
      simp only [Env.alphaAt, hpos, hprojs, hlook]
      exact Value.alphaAt_append hroot


theorem Value.AllValidLifetimes.read {Γ : LftCtx} {w r : Value}
    {P : PathElems} (hal : Value.AllValidLifetimes Γ w)
    (hr : Read w P r) : Value.AllValidLifetimes Γ r := by
  induction hr with
  | ifThenElse he hp hr ih =>
      subst he
      exact ih hal.1
  | base _ hv =>
      subst hv
      exact hal
  | var he0 _ _ ih =>
      subst he0
      simp only [Value.AllValidLifetimes] at hal
      exact ih hal
  | derefBox he0 _ _ ih =>
      subst he0
      simp only [Value.AllValidLifetimes] at hal
      exact ih hal
  | derefMutBorrow he0 _ _ ih =>
      subst he0
      simp only [Value.AllValidLifetimes] at hal
      exact ih hal.2.2.2.2
  | cyclicMutBorrow he0 _ _ ih =>
      subst he0
      simp only [Value.AllValidLifetimes] at hal
      exact ih hal.2.2.2.2.2.2
  | virtualMutLoan he0 _ _ ih =>
      subst he0
      simp only [Value.AllValidLifetimes] at hal
      exact ih hal.2.2.1
  | fakeMutLoan he0 _ _ ih =>
      subst he0
      simp only [Value.AllValidLifetimes] at hal
      exact ih hal.2
  | resLoan hv _ _ ih =>
      subst hv
      exact ih hal.2.2.2.2.1
  | activatedResLoan hv _ _ ih | activatedResBorrow hv _ _ ih =>
      subst hv
      exact ih hal.2.2.1
  | cyclicResLoan hv _ _ ih =>
      subst hv
      exact ih hal.2.2.2.1
  | bot he0 _ _ ih =>
      subst he0
      simp only [Value.AllValidLifetimes] at hal
      exact ih hal
  | shrLoan he0 _ _ ih =>
      subst he0
      simp only [Value.AllValidLifetimes] at hal
      exact ih hal.2
  | fieldTuple he0 hlookup _ _ ih =>
      subst he0
      simp only [Value.AllValidLifetimes] at hal
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      subst hget
      exact ih (Values.AllValidLifetimes.get hal _ hi)
  | @fieldAdt v v' child T n cons αs? τs vs i projs tail he0 hlookup hprojs hread ih =>
      subst he0
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      subst hget
      cases αs? with
      | none => exact ih (Values.AllValidLifetimes.get hal _ hi)
      | some αs => exact ih (Values.AllValidLifetimes.get hal.2.2 _ hi)

/-- Future-view sequences are preserved by lifetime-context weakening. -/
theorem subtypeSequence.mono {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : BC.LftSet}
    {τ_f : BC.Value}
    {τs : List BC.Value} (hΓΓ' : BC.Ctx.Le Γ Γ')
    (h : subtypeSequence D Δ Γ Α τ_f τs) :
    subtypeSequence D Δ Γ' Α τ_f τs := by
  induction τs generalizing τ_f with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨h.1.mono hΓΓ', ih h.2⟩

/-- Every future view in a well-formed sequence is a well-formed BC type:
    subtyping preserves BC well-formedness along the chain. -/
theorem subtypeSequence.wellFormedL {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    (hD : D.WellFormed) {τ_f : BC.Value} {τs : List BC.Value}
    (hseq : subtypeSequence D Δ Γ Α τ_f τs)
    (hwf : BC.Value.WellFormedL D Δ.toBC τ_f) (hc : τ_f.Closed := by lcv_close) :
    ∀ τ ∈ τs, BC.Value.WellFormedL D Δ.toBC τ := by
  induction τs generalizing τ_f with
  | nil => intro τ hτ; simp at hτ
  | cons τ₀ τs ih =>
      intro τ hτ
      have hwf₀ : BC.Value.WellFormedL D Δ.toBC τ₀ := (hseq.1.wellFormedL_iff hD hc).mp hwf
      have hc₀ : τ₀.Closed := (hseq.1.closed_iff hD).mp hc
      rcases List.mem_cons.mp hτ with rfl | hmem
      · exact hwf₀
      · exact ih hseq.2 hwf₀ hc₀ τ hmem

/-- **Retargeting the enclosing shared-loan set of a future-view sequence.**
    Each step of the chain is a BC subtyping derivation at the ambient `Α`, so
    the sequence retargets exactly as a BC derivation does. -/
theorem subtypeSequence.retarget_alpha {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {τ_f : BC.Value} {τs : List BC.Value}
    (h : subtypeSequence D Δ Γ Α τ_f τs)
    (hΑ : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ) :
    subtypeSequence D Δ Γ Α' τ_f τs := by
  induction τs generalizing τ_f with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨BC.Subtype.retarget_alpha h.1 hΑ, ih h.2⟩

/-- **Relaxing the enclosing shared-loan set of a future-view sequence upwards.**
    The special case of `subtypeSequence.retarget_alpha` in which no lifetime is
    dropped. -/
theorem subtypeSequence.relax_alpha {Δ : TyVarCtx} {Γ : LftCtx} {Α Α' : BC.LftSet}
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : subtypeSequence D Δ Γ Α τ_f τs)
    (hΑ : ∀ β ∈ Α, ∃ γ ∈ Α', BC.LftLe Γ β γ) :
    subtypeSequence D Δ Γ Α' τ_f τs :=
  h.retarget_alpha (fun β hβ => Or.inr (hΑ β hβ))

/-- LLBCα typing is preserved by lifetime-context weakening. -/
theorem HasType.mono {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : BC.LftSet} {v : Value}
    {τ : BC.Value}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (h : HasType D Δ Γ Α v τ) :
    HasType D Δ Γ' Α v τ := by
  exact BC.Subtype.mono hΓΓ' h

/-- **Retargeting the enclosing shared-loan set of a typing.** `HasType` is a
    single BC subtyping derivation at `Α`, so it retargets with it. -/
theorem HasType.retarget_alpha {Δ : TyVarCtx} {Γ : LftCtx} {Α Α' : BC.LftSet}
    {v : Value} {τ : BC.Value}
    (h : HasType D Δ Γ Α v τ)
    (hΑ : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ) :
    HasType D Δ Γ Α' v τ := by
  exact BC.Subtype.retarget_alpha h hΑ

/-- **Relaxing the enclosing shared-loan set of a typing upwards.** The special
    case of `HasType.retarget_alpha` in which no lifetime is dropped. -/
theorem HasType.relax_alpha {Δ : TyVarCtx} {Γ : LftCtx} {Α Α' : BC.LftSet}
    {v : Value} {τ : BC.Value}
    (h : HasType D Δ Γ Α v τ)
    (hΑ : ∀ β ∈ Α, ∃ γ ∈ Α', BC.LftLe Γ β γ) :
    HasType D Δ Γ Α' v τ :=
  h.retarget_alpha (fun β hβ => Or.inr (hΑ β hβ))

/-- Typing descends along a BC subtyping step into the *source*: if `target`'s
    BC image is below `source`'s and `source` is typed at `τ`, then so is
    `target`. This is the shape every end-transform takes — the rewritten value
    is a BC subtype of the value it replaces — so it is what carries
    `Value.WellFormed`'s `HasType` conjuncts through a write. -/
theorem HasType.ofSubtypeBack {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {source target : Value} {τ : BC.Value}
    (hback : BC.Subtype D Δ.toBC Γ ∅ target.toBC source.toBC)
    (h : HasType D Δ Γ Α source τ) :
    HasType D Δ Γ Α target τ :=
  BC.Subtype.trans hback.of_empty_alpha h

/-- **Retargeting the enclosing shared-loan set** for LLBCα forgettability: the
    exact counterpart of `BC.Forgettable.change_alpha`, and the primitive from
    which both weakening in `Α` and collapsing to `∅` follow.

    The only LLBCα rule that reads `Α` is `Forgettable-SharedLoan`, and its side
    condition composes: a lifetime subsumed by some `β ∈ Α` is itself dead as
    soon as `β` is, and otherwise subsumed by whatever subsumes `β` in `Α'`.
    Every other rule either threads `Α` into a BC premise -- retargeted by
    `BC.Forgettable.change_alpha` under the very same hypothesis -- or resets it
    to `∅`. -/
theorem Forgettable.change_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ Α inside v)
    (hΑ : ∀ β ∈ Α, inside = true ∨ BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ) :
    Forgettable D Δ Γ Α' inside v := by
  revert Α'
  apply Forgettable.rec (t := h)
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun Α inside v _ =>
      ∀ Α' : BC.LftSet,
        (∀ β ∈ Α, inside = true ∨ BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ) →
        Forgettable D Δ Γ Α' inside v)
  case literalValue => intros; trivial
  case symbolicElim => intros; trivial
  case symbolicSubtype => intros; trivial
  case ifThenElse => intros; trivial
  case fnPtr => intros; trivial
  case fnPtr => intros; exact .fnPtr (by assumption)
  case ifThenElse =>
      intros; rename_i he hv ht ih Α' hΑ
      exact .ifThenElse he (ih Α' hΑ) (ht.change_alpha hΑ)
  case refl => intros; trivial
  case transRule => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case mutLoan => intros; trivial
  case cyclicMutLoan => intros; trivial
  case cyclicMutBorrow => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case virtualMutLoanDeadLeft => intros; trivial
  case fakeMutLoanDeadLeft => intros; trivial
  case shrLoan => intros; trivial
  case shrLoanDeadLeft => intros; trivial
  case box => intros; trivial
  case tuple => intros; trivial
  case bot => intros; trivial
  case botBotEmpty => intros; trivial
  case botBotValue => intros; trivial
  case virtualMutLoanRight => intros; trivial
  case fakeMutLoanRight => intros; trivial
  case shrLoanRight => intros; trivial
  case adt => intros; trivial
  case resLoan => intros; trivial
  case resBorrow => intros; trivial
  case activatedResLoan => intros; trivial
  case activatedResBorrow => intros; trivial
  case cyclicResLoan => intros; trivial
  case cyclicResBorrow => intros; trivial
  case activatedResLoanLeft => intros; trivial
  case activatedResBorrowLeft => intros; trivial
  case activatedResLoanRight => intros; trivial
  case activatedResBorrowRight => intros; trivial
  case lit =>
    intros
    rename_i hv _ _
    exact .lit hv
  case var =>
    intros
    rename_i hv hconstraint _ _
    exact .var hv hconstraint
  case tuple =>
    intros
    rename_i hv _ ih Α'' hΑ''
    exact .tuple hv (fun i hi => ih i hi Α'' hΑ'')
  case mutBorrow =>
    -- `Forgettable-MutableBorrow` resets the index, so its premises are reused
    intros
    rename_i hv hsub hinner _ _ _
    exact .mutBorrow hv hsub hinner
  case deadMutBorrow =>
    intros
    rename_i hv hbc _ hΑ''
    exact .deadMutBorrow hv (hbc.change_alpha hΑ'')
  case mutLoan =>
    intros
    rename_i hv hbc _ hΑ''
    exact .mutLoan hv (hbc.change_alpha hΑ'')
  case cyclicMutLoan =>
    intros
    rename_i hv hbc _ hΑ''
    exact .cyclicMutLoan hv (hbc.change_alpha hΑ'')
  case cyclicMutBorrow =>
    -- the BC premise sits at `inside = true`, where the index is inert
    intros
    rename_i hv hsub hbc _ _
    exact .cyclicMutBorrow hv hsub hbc.change_alpha_inside
  case virtualMutLoan =>
    intros
    rename_i hv hbc _ ih Α'' hΑ''
    exact .virtualMutLoan hv (hbc.change_alpha hΑ'') (ih Α'' hΑ'')
  case fakeMutLoan =>
    intros
    rename_i hv hallow _ ih Α'' hΑ''
    exact .fakeMutLoan hv hallow (ih Α'' hΑ'')
  case shrLoan =>
    intros
    rename_i hv hvis _ ih Α'' hΑ''
    refine .shrLoan hv (fun hvistrue => ?_) (ih Α'' hΑ'')
    rcases hvis hvistrue with hin | hdead | ⟨γ, hγ, hle⟩
    · exact Or.inl hin
    · exact Or.inr (Or.inl hdead)
    · rcases hΑ'' γ hγ with hin | hdead | ⟨δ, hδ, hle'⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl (BC.LftDead.leDead hdead hle))
      · exact Or.inr (Or.inr ⟨δ, hδ, BC.LftLe.trans hle hle'⟩)
  case shrBorrow =>
    intros
    rename_i hv _ _
    exact .shrBorrow hv
  case deadShrBorrow =>
    intros
    rename_i hv _ _
    exact .deadShrBorrow hv
  case resLoan =>
    intros
    rename_i hv ht hf hbc ih Α'' hΑ''
    exact .resLoan hv ht hf (hbc.change_alpha hΑ'')
  case resBorrow =>
    intros
    rename_i hv hf Α'' hΑ''
    exact .resBorrow hv (hf.change_alpha hΑ'')
  case activatedResLoan =>
    intros
    rename_i hv hf hi ih Α'' hΑ''
    exact .activatedResLoan hv (hf.change_alpha hΑ'') (ih Α'' hΑ'')
  case activatedResBorrow =>
    intros
    rename_i hv hf hi ih Α'' hΑ''
    exact .activatedResBorrow hv (hf.change_alpha hΑ'') (ih Α'' hΑ'')
  case cyclicResLoan =>
    intros
    rename_i hv hf Α'' hΑ''
    exact .cyclicResLoan hv (hf.change_alpha hΑ'')
  case cyclicResBorrow =>
    intros
    rename_i hv hf Α'' hΑ''
    exact .cyclicResBorrow hv (hf.change_alpha hΑ'')
  case box =>
    intros
    rename_i hv _ ih Α'' _
    exact .box hv (ih Α'' (fun _ _ => Or.inl rfl))
  case adt =>
    intros
    rename_i hv hd hshape hlenτ hm hlenvs hclause _ ih Α'' hΑ''
    exact .adt hv hd hshape hlenτ hm hlenvs
      (fun hc => by
        obtain ⟨αs, hsome, hlenα, hforget⟩ := hclause hc
        exact ⟨αs, hsome, hlenα, hforget.change_alpha hΑ''⟩)
      (fun k hk => ih k hk Α'' hΑ'')
  case bot =>
    intros
    rename_i hv _ _
    exact .bot hv

/-- A forgettability derivation with no enclosing shared loan is a derivation at
    any `Α`. -/
theorem Forgettable.of_empty_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ ∅ inside v) :
    Forgettable D Δ Γ Α inside v :=
  h.change_alpha (fun β hβ => absurd hβ (Finset.notMem_empty β))

/-- The `BC.AlphaRetarget`-shaped special case of `Forgettable.change_alpha`:
    every lifetime of `Α` is either dead or subsumed by one of `Α'`, whatever
    `inside` is. -/
theorem Forgettable.retarget_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ Α inside v)
    (hΑ : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ) :
    Forgettable D Δ Γ Α' inside v :=
  h.change_alpha (fun β hβ => Or.inr (hΑ β hβ))

/-- Retargeting `Α` retargets its filter below `μ`. -/
theorem BC.LftSet.filterLe_retarget {Γ : LftCtx} {μ : Option Lifetime} {Α Α' : BC.LftSet}
    (h : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ) :
    ∀ β ∈ BC.LftSet.filterLe Γ μ Α,
      BC.LftDead Γ β ∨ ∃ γ ∈ BC.LftSet.filterLe Γ μ Α', BC.LftLe Γ β γ := by
  intro β hβ
  obtain ⟨hv, hle, γ, hγ, hβγ⟩ := BC.LftSet.mem_filterLe.mp hβ
  rcases h γ hγ with hdead | ⟨δ, hδ, hγδ⟩
  · exact Or.inl (hdead.leDead hβγ)
  · exact Or.inr ⟨β, BC.LftSet.mem_filterLe.mpr ⟨hv, hle, δ, hδ, .trans hβγ hγδ⟩,
      BC.LftLe.refl rfl⟩

/-- Weakening the context retargets the filter. -/
theorem BC.LftSet.filterLe_ctxLe_retarget {Γ Γ' : LftCtx} (hΓ : BC.Ctx.Le Γ Γ')
    {μ : Option Lifetime} {Α : BC.LftSet} :
    ∀ β ∈ BC.LftSet.filterLe Γ μ Α,
      BC.LftDead Γ' β ∨ ∃ γ ∈ BC.LftSet.filterLe Γ' μ Α, BC.LftLe Γ' β γ := by
  intro β hβ
  rcases BC.LftSet.filterLe_ctxLe hΓ β hβ with hmem | hdead
  · exact Or.inr ⟨β, hmem, BC.LftLe.refl rfl⟩
  · exact Or.inl hdead

/-- The filter below `μ` retargets to the set it filters. -/
theorem BC.LftSet.filterLe_retarget_self {Γ : LftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} :
    ∀ β ∈ BC.LftSet.filterLe Γ μ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Α, BC.LftLe Γ β γ := by
  intro β hβ
  obtain ⟨-, -, γ, hγ, hβγ⟩ := BC.LftSet.mem_filterLe.mp hβ
  exact Or.inr ⟨γ, hγ, hβγ⟩

/-- **Retargeting the enclosing shared-loan set** for LLBCα well-formedness: the
    counterpart of `BC.Subtype.change_alpha` and `BC.Subtype.relax_alpha` taken
    together, and the primitive from which weakening in `Α`, lifting from `∅`
    and collapsing to `∅` all follow.

    `Α` occurs only *positively* in `Value.WellFormed`. The sole clause that
    reads it is the hidden shared loan's
    `dead(α?) ∨ ∃ γ ∈ Α, α? ≤ γ?`, whose two disjuncts compose with `hΑ` —
    the first is already the conclusion, and the second either inherits `hΑ`'s
    deadness downwards (`BC.LftDead.leDead`) or its subsumption by
    transitivity. Every other occurrence is either `insert α? Α` — which
    retargets pointwise, the head by reflexivity — or a `HasType` /
    `subtypeSequence` / `Forgettable` premise at `Α`, retargeted under the very
    same hypothesis.

    The `LftDead Γ β` disjunct is exactly what
    `Subtype-SharedLoan-Dead-Left` needs: dropping an enclosing shared loan of a
    dead lifetime moves the payload from `insert α Α` back to `Α`. It carries
    **no** `allowDead` condition, and that is the point of the clause's liveness
    requirement on the justifier: a *dead* `β` is never anybody's justifier, so
    removing it from `Α` cannot strand a hidden loan, whatever the mode. -/
theorem Value.WellFormed.change_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ Α allowDead)
    (hΑ : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ) :
    v.WellFormed D Δ Γ Α' allowDead := by
  have key : ∀ n, ∀ {v : Value} {Α Α' : BC.LftSet} {allowDead : Bool},
      v.WellFormed D Δ Γ Α allowDead →
      (∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ) →
      sizeOf v < n → v.WellFormed D Δ Γ Α' allowDead := by
    intro n
    induction n with
    | zero =>
        intro v Α Α' allowDead hwf hΑ hsize
        omega
    | succ n ih =>
        intro v Α Α' allowDead hwf hΑ hsize
        have hΑ' : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ := hΑ
        cases v with
        | lit q lv => trivial
        | fnPtr _ _ _ _ => exact hwf
        | ifThenElse s b v τ_i_0 τ =>
            exact ⟨ih hwf.1 hΑ (by simp at hsize; omega), hwf.2⟩
        | var name w =>
            obtain ⟨τ, hlookup, hwfInner, htype, hfrozen, hwfτ, hforget⟩ := hwf
            exact ⟨τ, hlookup,
              ih hwfInner hΑ (by simp_all; omega),
              htype.retarget_alpha hΑ', hfrozen, hwfτ, hforget⟩
        | tuple vs =>
            have listKey : ∀ vs : List Value,
                Values.WellFormed D Δ Γ Α vs allowDead →
                sizeOf vs < n + 1 →
                Values.WellFormed D Δ Γ Α' vs allowDead := by
              intro vs
              induction vs with
              | nil => intro _ _; trivial
              | cons w ws ihTail =>
                  intro hws hsz
                  exact ⟨ih hws.1 hΑ (by simp at hsz; omega),
                    ihTail hws.2 (by simp at hsz ⊢; omega)⟩
            exact listKey vs hwf (by
              simp only [Value.tuple.sizeOf_spec] at hsize; omega)
        | mutLoan _ _ _ _ _ _ =>
            exact ⟨hwf.1, hwf.2.1, hwf.2.2.1.retarget_alpha hΑ',
              hwf.2.2.2.1, hwf.2.2.2.2⟩
        | mutBorrow _ _ _ _ _ w =>
            exact ⟨hwf.1, hwf.2.1, hwf.2.2.1,
              ih hwf.2.2.2.1 (BC.LftSet.filterLe_retarget hΑ) (by simp at hsize; omega),
              hwf.2.2.2.2⟩
        | resLoan =>
            obtain ⟨ha, hb, hab, hc, hcp, hpf, hs, hh, hvis, hp, hf, hts⟩ := hwf
            exact ⟨ha, hb, hab,
              ih hc (BC.LftSet.filterLe_retarget hΑ) (by simp at hsize; omega),
              hcp, hpf, hs.retarget_alpha hΑ',
              hh, hvis, hp, hf, hts⟩
        | resBorrow =>
            obtain ⟨ha, hb, hab, hres, hs, hc, hpin, hp, hf, hts⟩ := hwf
            exact ⟨ha, hb, hab, hres,
              hs.retarget_alpha (BC.LftSet.filterLe_retarget hΑ), hc, hpin, hp, hf, hts⟩
        | activatedResLoan =>
            exact ⟨hwf.1, hwf.2.1,
              ih hwf.2.2.1 hΑ (by simp at hsize; omega), hwf.2.2.2.retarget_alpha hΑ'⟩
        | activatedResBorrow =>
            exact ⟨hwf.1, ih hwf.2.1 hΑ (by simp at hsize; omega),
              hwf.2.2.retarget_alpha hΑ'⟩
        | cyclicResLoan =>
            exact ⟨hwf.1, hwf.2.1, hwf.2.2.1.retarget_alpha hΑ', hwf.2.2.2⟩
        | cyclicResBorrow =>
            exact ⟨hwf.1,
              CyclicCover.retarget hwf.2.1 (BC.LftSet.filterLe_retarget hΑ), hwf.2.2.1,
              hwf.2.2.2.1,
              hwf.2.2.2.2.1.retarget_alpha (BC.LftSet.filterLe_retarget hΑ),
              hwf.2.2.2.2.2⟩
        | deadMutBorrow _ _ _ _ _ => exact hwf
        | cyclicMutLoan _ _ _ _ _ _ =>
            exact ⟨hwf.1, CyclicCover.retarget hwf.2.1 hΑ,
              hwf.2.2.1.retarget_alpha hΑ', hwf.2.2.2.1, hwf.2.2.2.2⟩
        | cyclicMutBorrow _ _ _ _ _ _ _ w => exact hwf
        | virtualMutLoan α₀ α w τ_f τs =>
            refine ⟨ih hwf.1 hΑ (by simp_all; omega), hwf.2.1,
              hwf.2.2.1.retarget_alpha ?_, hwf.2.2.2.1.retarget_alpha hΑ',
              hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2⟩
            intro β hβ
            rcases hΑ β hβ with hdead | ⟨γ, hγ, hle⟩
            · exact Or.inl ((BC.Ctx.Le.kill_self Γ (some α₀)).lftDead hdead)
            · exact Or.inr ⟨γ, hγ, (BC.Ctx.Le.kill_self Γ (some α₀)).lftLe hle⟩
        | fakeMutLoan α w =>
            change w.WellFormed D Δ Γ Α allowDead at hwf
            have hwSize : sizeOf w < n := by
              have hwBound :
                  sizeOf w + 1 ≤ sizeOf (Value.fakeMutLoan α w) := by
                simp only [Value.fakeMutLoan.sizeOf_spec]
                omega
              omega
            exact ih (v := w) hwf hΑ hwSize
        | shrLoan vis ℓ α w =>
            have hwSize : sizeOf w < n := by
              have hwBound :
                  sizeOf w + 1 ≤ sizeOf (Value.shrLoan vis ℓ α w) := by
                simp only [Value.shrLoan.sizeOf_spec]
                omega
              omega
            refine ⟨fun hvis => ?_, ih hwf.2 ?_ hwSize⟩
            · rcases hwf.1 hvis with hdead | ⟨γ, hγ, hle, hnd⟩
              · exact Or.inl hdead
              · rcases hΑ γ hγ with hdeadγ | ⟨δ, hδ, hle'⟩
                · exact absurd hdeadγ hnd
                · exact Or.inr ⟨δ, hδ, BC.LftLe.trans hle hle',
                    fun hdδ => hnd (BC.LftDead.leDead hdδ hle')⟩
            · cases vis with
              | false => exact hΑ
              | true =>
                  intro β hβ
                  rcases Finset.mem_insert.mp hβ with rfl | hβ
                  · exact Or.inr ⟨_, Finset.mem_insert_self _ _, BC.LftLe.refl rfl⟩
                  · rcases hΑ β hβ with hdead | ⟨γ, hγ, hle⟩
                    · exact Or.inl hdead
                    · exact Or.inr ⟨γ, Finset.mem_insert_of_mem hγ, hle⟩
        | shrBorrow _ _ _ _ _ => exact hwf
        | deadShrBorrow _ _ _ => exact hwf
        | box w =>
            change w.WellFormed D Δ Γ Α allowDead at hwf
            have hwSize : sizeOf w < n := by
              have hwBound : sizeOf w + 1 ≤ sizeOf (Value.box w) := by
                simp only [Value.box.sizeOf_spec]
                omega
              omega
            exact ih (v := w) hwf hΑ hwSize
        | bot wopt τ =>
            cases wopt with
            | none => exact hwf
            | some w =>
                exact ⟨hwf.1.retarget_alpha hΑ', hwf.2.1,
                  ih hwf.2.2.1 hΑ (by simp_all; omega), hwf.2.2.2⟩
        | adt T n? cons αs τs vs =>
            simp only [Value.WellFormed] at hwf ⊢
            obtain ⟨⟨T_d, hd, hshape, hα, hτ, hmatch⟩, hvs, hwfa⟩ := hwf
            have listKey : ∀ vs : List Value,
                Values.WellFormed D Δ Γ Α vs allowDead →
                sizeOf vs < n + 1 →
                Values.WellFormed D Δ Γ Α' vs allowDead := by
              intro vs
              induction vs with
              | nil => intro _ _; trivial
              | cons w ws ihTail =>
                  intro hws hsz
                  exact ⟨ih hws.1 hΑ (by simp at hsz; omega),
                    ihTail hws.2 (by simp at hsz ⊢; omega)⟩
            have hvsSize : sizeOf vs < n + 1 := by
              simp only [Value.adt.sizeOf_spec] at hsize
              omega
            refine ⟨⟨T_d, hd, hshape, hα, hτ, ?_⟩, listKey vs hvs hvsSize, hwfa⟩
            obtain ⟨hmlt, hrest⟩ := hmatch
            refine ⟨hmlt, fun τf hτf => ?_⟩
            obtain ⟨hlen, hcompat, htype⟩ := hrest τf hτf
            exact ⟨hlen, hcompat,
              fun hc k hk hk' => (htype hc k hk hk').retarget_alpha hΑ'⟩
  exact key (sizeOf v + 1) h hΑ (Nat.lt_succ_self _)

/-- **Relaxing the enclosing shared-loan set upwards.** The special case of
    `Value.WellFormed.change_alpha` in which no lifetime is dropped: every
    lifetime of `Α` is replaced by one above it in `Α'`. -/
theorem Value.WellFormed.relax_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ Α allowDead)
    (hΑ : ∀ β ∈ Α, ∃ γ ∈ Α', BC.LftLe Γ β γ) :
    v.WellFormed D Δ Γ Α' allowDead :=
  h.change_alpha (fun β hβ => Or.inr (hΑ β hβ))

/-- Well-formedness only ever *weakens* as the enclosing shared-loan set grows:
    the set is tested positively, by the hidden shared loan's subsumption side
    condition. -/
theorem Value.WellFormed.mono_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ Α allowDead) (hsub : Α ⊆ Α') :
    v.WellFormed D Δ Γ Α' allowDead :=
  h.change_alpha (fun β hβ => Or.inr ⟨β, hsub hβ, BC.LftLe.refl rfl⟩)

/-- A value well formed with no enclosing shared loan is well formed at any
    `Α`. -/
theorem Value.WellFormed.of_empty_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ ∅ allowDead) :
    v.WellFormed D Δ Γ Α allowDead :=
  h.mono_alpha (Finset.empty_subset Α)

/-- A value all of whose enclosing shared loans are dead is well formed at `∅`,
    **at either mode**: since the clause demands a *live* justifier, a dead
    enclosing loan justifies nothing, so deleting it costs nothing. -/
theorem Value.WellFormed.to_empty_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ Α allowDead)
    (hdead : ∀ β ∈ Α, BC.LftDead Γ β) :
    v.WellFormed D Δ Γ ∅ allowDead :=
  h.change_alpha (fun β hβ => Or.inl (hdead β hβ))

/-- The list counterpart of `Value.WellFormed.change_alpha`. -/
theorem Values.WellFormed.change_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (h : Values.WellFormed D Δ Γ Α vs allowDead)
    (hΑ : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ) :
    Values.WellFormed D Δ Γ Α' vs allowDead := by
  induction vs with
  | nil => trivial
  | cons w ws ih => exact ⟨h.1.change_alpha hΑ, ih h.2⟩

/-- The list counterpart of `Value.WellFormed.relax_alpha`. -/
theorem Values.WellFormed.relax_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (h : Values.WellFormed D Δ Γ Α vs allowDead)
    (hΑ : ∀ β ∈ Α, ∃ γ ∈ Α', BC.LftLe Γ β γ) :
    Values.WellFormed D Δ Γ Α' vs allowDead :=
  h.change_alpha (fun β hβ => Or.inr (hΑ β hβ))

/-- The list counterpart of `Value.WellFormed.mono_alpha`. -/
theorem Values.WellFormed.mono_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (h : Values.WellFormed D Δ Γ Α vs allowDead) (hsub : Α ⊆ Α') :
    Values.WellFormed D Δ Γ Α' vs allowDead :=
  h.change_alpha (fun β hβ => Or.inr ⟨β, hsub hβ, BC.LftLe.refl rfl⟩)

/-- The list counterpart of `Value.WellFormed.of_empty_alpha`. -/
theorem Values.WellFormed.of_empty_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (h : Values.WellFormed D Δ Γ ∅ vs allowDead) :
    Values.WellFormed D Δ Γ Α vs allowDead :=
  h.mono_alpha (Finset.empty_subset Α)

/-- The list counterpart of `Value.WellFormed.to_empty_alpha`. -/
theorem Values.WellFormed.to_empty_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (h : Values.WellFormed D Δ Γ Α vs allowDead)
    (hdead : ∀ β ∈ Α, BC.LftDead Γ β) :
    Values.WellFormed D Δ Γ ∅ vs allowDead :=
  h.change_alpha (fun β hβ => Or.inl (hdead β hβ))


/-- LLBCα forgettability is preserved by lifetime-context weakening. -/
theorem Forgettable.mono {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : BC.LftSet}
    {inside : Bool} {v : Value}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (h : Forgettable D Δ Γ Α inside v) :
    Forgettable D Δ Γ' Α inside v := by
  apply Forgettable.rec (t := h)
    (motive_1 := fun _ _ _ _ _ => True)
    (motive_2 := fun Α inside v _ => Forgettable D Δ Γ' Α inside v)
  case literalValue => intros; trivial
  case symbolicElim => intros; trivial
  case symbolicSubtype => intros; trivial
  case ifThenElse => intros; trivial
  case fnPtr => intros; trivial
  case fnPtr => intros; exact .fnPtr (by assumption)
  case ifThenElse =>
      intros; rename_i he hv ht ih
      exact .ifThenElse he ih (ht.mono hΓΓ')
  case refl => intros; trivial
  case transRule => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case mutLoan => intros; trivial
  case cyclicMutLoan => intros; trivial
  case cyclicMutBorrow => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case virtualMutLoanDeadLeft => intros; trivial
  case fakeMutLoanDeadLeft => intros; trivial
  case shrLoan => intros; trivial
  case shrLoanDeadLeft => intros; trivial
  case box => intros; trivial
  case tuple => intros; trivial
  case bot => intros; trivial
  case botBotEmpty => intros; trivial
  case botBotValue => intros; trivial
  case virtualMutLoanRight => intros; trivial
  case fakeMutLoanRight => intros; trivial
  case shrLoanRight => intros; trivial
  case adt => intros; trivial
  case resLoan => intros; trivial
  case resBorrow => intros; trivial
  case activatedResLoan => intros; trivial
  case activatedResBorrow => intros; trivial
  case cyclicResLoan => intros; trivial
  case cyclicResBorrow => intros; trivial
  case activatedResLoanLeft => intros; trivial
  case activatedResBorrowLeft => intros; trivial
  case activatedResLoanRight => intros; trivial
  case activatedResBorrowRight => intros; trivial
  case lit =>
    intros
    exact .lit (by assumption)
  case var =>
    intros
    exact .var (by assumption) (by assumption)
  case tuple =>
    intros
    exact .tuple (by assumption) (by aesop)
  case mutBorrow =>
    intros
    exact .mutBorrow (by assumption)
      ((by assumption : BC.Subtype _ _ _ _ _ _).mono (hΓΓ'.kill _))
      (by assumption)
  case deadMutBorrow =>
    intros
    exact .deadMutBorrow (by assumption)
      ((by assumption : BC.Forgettable _ _ _ _ _ _).mono hΓΓ')
  case mutLoan =>
    intros
    exact .mutLoan (by assumption)
      ((by assumption : BC.Forgettable _ _ _ _ _ _).mono hΓΓ')
  case cyclicMutLoan =>
    intros
    exact .cyclicMutLoan (by assumption)
      ((by assumption : BC.Forgettable _ _ _ _ _ _).mono hΓΓ')
  case cyclicMutBorrow =>
    intros
    exact .cyclicMutBorrow (by assumption)
      ((by assumption : BC.Subtype _ _ _ _ _ _).mono hΓΓ')
      ((by assumption : BC.Forgettable _ _ _ _ _ _).mono hΓΓ')
  case virtualMutLoan =>
    intros
    exact .virtualMutLoan (by assumption)
      ((by assumption : BC.Forgettable _ _ _ _ _ _).mono hΓΓ')
      (by assumption)
  case fakeMutLoan =>
    intros
    exact .fakeMutLoan (by assumption)
      ((by assumption : _ ∨ _).imp_right hΓΓ'.lftDead)
      (by assumption)
  case shrLoan =>
    intros
    rename_i he hvis _ ih
    refine .shrLoan he (fun hv => ?_) ih
    rcases hvis hv with hin | hdead | ⟨γ, hγ, hle⟩
    · exact Or.inl hin
    · exact Or.inr (Or.inl (hΓΓ'.lftDead hdead))
    · exact Or.inr (Or.inr ⟨γ, hγ, hΓΓ'.lftLe hle⟩)
  case shrBorrow =>
    intros
    exact .shrBorrow (by assumption)
  case deadShrBorrow =>
    intros
    exact .deadShrBorrow (by assumption)
  case box =>
    intros
    exact .box (by assumption) (by assumption)
  case adt =>
    intros
    rename_i he hd hshape hlenτ' hm hlenvs hclause _ ih
    exact .adt he hd hshape hlenτ' hm hlenvs
      (fun hc => by
        obtain ⟨αs, hsome, hlenα, hforget⟩ := hclause hc
        exact ⟨αs, hsome, hlenα, hforget.mono hΓΓ'⟩) ih
  case bot =>
    intros
    exact .bot (by assumption)
  case resLoan =>
    intros
    rename_i hv ht hi hf ih
    exact .resLoan hv (ht.mono (hΓΓ'.kill _)) ih (hf.mono hΓΓ')
  case resBorrow =>
    intros
    rename_i hv hf
    exact .resBorrow hv (hf.mono hΓΓ')
  case activatedResLoan =>
    intros
    rename_i hv hf hi ih
    exact .activatedResLoan hv (hf.mono hΓΓ') ih
  case activatedResBorrow =>
    intros
    rename_i hv hf hi ih
    exact .activatedResBorrow hv (hf.mono hΓΓ') ih
  case cyclicResLoan =>
    intros
    rename_i hv hf
    exact .cyclicResLoan hv (hf.mono hΓΓ')
  case cyclicResBorrow =>
    intros
    rename_i hv hf
    exact .cyclicResBorrow hv (hf.mono hΓΓ')

/-- Context weakening preserves the well-formedness of a function pointer.

    In the strict mode (`allowDead = false`) no lifetime dies (`hDeadBack`),
    and every conjunct of the `fnPtr` case is monotone. In the permissive mode
    the conditions marked (*) are stated for the instantiation whose dead
    lifetimes are replaced by `∅`; the lifetimes dead in `Γ` are dead in `Γ'`,
    so the weaker instantiation of `Γ'` is obtained by ending once more. -/
theorem Value.WellFormed.fnPtr_mono {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value} (hD : D.WellFormed)
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hDeadBack : allowDead = false →
      ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α)
    (hwf : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ' Α allowDead := by
  obtain ⟨f_d, hf, -⟩ := id hwf
  have hstar := Value.WellFormed.fnPtr_star hf hwf
  refine Value.WellFormed.fnPtr_of_star hf hwf ((hwf.fnPtr_sig0 hf).mono hΓΓ' hDeadBack)
    (fun n C₀ τs_fn τ' heq j τ_j hj hF => hF.mono hΓΓ' (fun x hx => ?_) (fun x hx => ?_)) ?_
    (hwf.fnPtr_pin.1.mono hΓΓ')
  · exact Finset.mem_union_right _ (BC.Values.mem_foldl_allLifetimes_iff.mpr
      (Or.inr ⟨τ_j, List.mem_of_getElem? hj, hx⟩))
  · subst heq
    simp only [BC.Value.allLifetimes, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl hx))
  cases allowDead with
  | false =>
      simp only [Bool.false_eq_true, if_false] at hstar ⊢
      obtain ⟨hval, hcall, hfresh⟩ := hstar
      have hlive := live_of_deadBack (hDeadBack rfl)
      have hlive' : ∀ a, BC.LftLive Γ' a → BC.LftLive Γ a := by
        intro a ha
        by_contra hn
        exact BC.LftDead.some_iff.mp (hΓΓ'.2 a hn) ha
      refine ⟨fun τ hτ => (hval τ hτ).mono hlive,
        fun τ hτ => BC.Value.CallableAt.ctxMono hlive (hcall τ hτ), ?_⟩
      intro n C₀ τs_fn τ' heq γ hγ j τ_j hj
      have hγ₀ : Γ.fresh γ := BC.LftCtx.fresh_iff.mpr
        (fun h => BC.LftCtx.fresh_iff.mp hγ (hlive γ h))
      obtain ⟨τ'_j, hinst, hw, hmove, hforget⟩ := hfresh n C₀ τs_fn τ' heq γ hγ₀ j τ_j hj
      refine ⟨τ'_j, hinst, hw, hmove, fun hc => ?_⟩
      obtain ⟨βs, hfr, hF⟩ := hforget hc
      have hle : BC.Ctx.Le (Γ.freshBelow γ) (Γ'.freshBelow γ) := by
        refine ⟨fun c hc => ?_, fun x hx => BC.LftDead.mem (fun hx' => hx ?_)⟩
        · rcases Finset.mem_union.mp hc with hc | hc
          · exact BC.LftLe.freshBelow_of_live (hΓΓ'.1 c hc) (hlive _ (Γ.liveValid c hc).1)
          · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
            exact BC.LftLe.freshBelow_fresh (hlive l hl)
        · change x ∈ insert γ Γ'.live at hx'
          change x ∈ insert γ Γ.live
          rcases Finset.mem_insert.mp hx' with rfl | hx'
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hlive' x hx')
      obtain ⟨βs', hfr', hF'⟩ := BC.Forgettable.extend_ctxLe
        (X := τ_fn_0.allLifetimes ∪ τ'_j.allLifetimes) hle
        (fun x hx => Finset.mem_union_right _ hx)
        (fun x hx => Finset.mem_union_left _ (by
          subst heq
          simp only [BC.Value.allLifetimes, Finset.mem_union]
          exact Or.inl (Or.inl hx)))
        (by rwa [← Finset.union_assoc]) hF
      exact ⟨βs', by rwa [Finset.union_assoc], hF'⟩
  | true =>
      /- TODO(fnptr-fresh-ending): in the permissive mode the context change may end
         lifetimes; the `γ`-instances of the ended type arguments have to be obtained
         by transporting those of `Γ` along the ending map (the lifetimes killed by
         the change being sent to the fresh `γ`), for the move clauses and for the
         forget clauses checked under the opened constraints `C₀`.
         Missing fact: the forget clause of the (*) `γ`-clause at `Γ'`, i.e.
         `Forgettable` of `{∅ ↦ γ}^?(end_Γ'(τ_j))` under `(Γ'.freshBelow γ) ∪ {β⃗', C₀}`.
         As stated (arbitrary `Ctx.Le`, permissive source) it is false
         (reports/investigation-uncertain-sorries.md §5, counterexample through a loan in
         a type argument, now excluded by `callable(τ_j)`). For the only caller with
         deaths (`Reorg-EndLifetimes` entry: strict all-valid source, `Γ' = kill(Γ, Alpha)`)
         the transport along "killed ↦ γ, γ₀ ↦ γ, β⃗ ↦ β⃗'" is not a simulation of the
         contexts: a source fact `l ≤ β` (from `C₀`) with `l` killed becomes `γ ≤ β'`,
         underivable at `Γ'` (γ is only below `Γ'`-live lifetimes), and a lifetime
         killed at `Γ'` only through `C₀` stays in the instance while dead. Closing it
         needs a forgettability transport along a *restricted* simulation (facts between
         the instance's lifetimes only) on trans-free derivations (`TransFree.lean`),
         i.e. a new substitution induction, or an owner decision on the γ-clause. -/
      sorry

/-- Frozen LLBCα values remain frozen when the frozen set grows. -/
theorem Value.Frozen.mono {Γ Γ' : LftCtx} {v : Value}
    (hΓΓ' : Γ.frozen ⊆ Γ'.frozen) (h : v.Frozen Γ) :
    v.Frozen Γ' := by
  have hopt : ∀ {α : Option Lifetime},
      BC.LftFrozenOpt Γ α → BC.LftFrozenOpt Γ' α := by
    intro α hα
    cases α with
    | none => exact hα.elim
    | some α => exact hΓΓ' hα
  have key : ∀ n, ∀ {v : Value}, v.Frozen Γ →
      sizeOf v < n → v.Frozen Γ' := by
    intro n
    induction n with
    | zero =>
        intro v h hsize
        omega
    | succ n ih =>
        intro v h hsize
        cases v with
        | lit q lv => trivial
        | fnPtr f τs τ_fn τ_fn_0 =>
            exact ⟨fun τ hτ => BCValueAllFrozenDeep.mono hΓΓ' (h.1 τ hτ),
              BCValueAllFrozenDeep.mono hΓΓ' h.2.1, BCValueAllFrozenDeep.mono hΓΓ' h.2.2⟩
        | ifThenElse s b v τ_i_0 τ =>
            exact ⟨ih h.1 (by simp at hsize; omega), BCValueAllFrozenDeep.mono hΓΓ' h.2.1,
              BCValueAllFrozenDeep.mono hΓΓ' h.2.2⟩
        | var name v =>
            change v.Frozen Γ at h
            apply ih h
            have hvBound :
                sizeOf v + 1 ≤ sizeOf (Value.var name v) := by
              simp only [Value.var.sizeOf_spec]
              omega
            omega
        | tuple vs =>
            have listKey : ∀ vs : List Value,
                Values.Frozen Γ vs →
                sizeOf (Value.tuple vs) < n + 1 →
                Values.Frozen Γ' vs := by
              intro vs
              induction vs with
              | nil =>
                  intro h hsize
                  trivial
              | cons v vs ihTail =>
                  intro h hsize
                  exact ⟨ih h.1 (by simp at hsize; omega),
                    ihTail h.2 (by simp at hsize ⊢; omega)⟩
            exact listKey vs h hsize
        | mutLoan _ _ _ _ _ _ =>
            exact ⟨hΓΓ' h.1, hΓΓ' h.2.1,
              BCValueAllFrozenDeep.mono hΓΓ' h.2.2.1,
              fun τ hmem =>
                BCValueAllFrozenDeep.mono hΓΓ' (h.2.2.2 τ hmem)⟩
        | mutBorrow _ _ _ _ _ v =>
            exact ⟨hΓΓ' h.1, hopt h.2.1,
              BCValueAllFrozenDeep.mono hΓΓ' h.2.2.1,
              BCValueAllFrozenDeep.mono hΓΓ' h.2.2.2.1,
              ih h.2.2.2.2 (by simp_all; omega)⟩
        | deadMutBorrow _ _ _ _ _ =>
            exact ⟨hopt h.1,
              BCValueAllFrozenDeep.mono hΓΓ' h.2.1,
              BCValueAllFrozenDeep.mono hΓΓ' h.2.2.1,
              BCValueAllFrozenDeep.mono hΓΓ' h.2.2.2.1,
              BCValueAllFrozenDeep.mono hΓΓ' h.2.2.2.2⟩
        | cyclicMutLoan _ _ _ _ _ _ =>
            -- `Value.Frozen` of a cyclic mutable loan is `False`, so there is
            -- nothing to transport.
            exact h.elim
        | cyclicMutBorrow _ _ _ _ _ _ _ v =>
            exact ⟨hopt h.1,
              BCValueAllFrozenDeep.mono hΓΓ' h.2.1,
              BCValueAllFrozenDeep.mono hΓΓ' h.2.2.1,
              BCValueAllFrozenDeep.mono hΓΓ' h.2.2.2.1,
              BCValueAllFrozenDeep.mono hΓΓ' h.2.2.2.2.1,
              ih h.2.2.2.2.2 (by simp_all; omega)⟩
        | virtualMutLoan _ _ v _ _ =>
            exact ⟨hΓΓ' h.1, hΓΓ' h.2.1,
              ih h.2.2.1 (by simp_all; omega),
              BCValueAllFrozenDeep.mono hΓΓ' h.2.2.2.1,
              fun τ hmem =>
                BCValueAllFrozenDeep.mono hΓΓ' (h.2.2.2.2 τ hmem)⟩
        | fakeMutLoan _ v =>
            exact ⟨hopt h.1, ih h.2 (by simp_all; omega)⟩
        | shrLoan _ _ v =>
            exact ⟨h.1.imp id hopt, ih h.2 (by simp_all; omega)⟩
        | resLoan =>
            obtain ⟨ha₀, ha, hb₀, hb, hc, hp, hf, hs⟩ := h
            exact ⟨hΓΓ' ha₀, hopt ha, hΓΓ' hb₀, hopt hb,
              ih hc (by simp at hsize; omega),
              BCValueAllFrozenDeep.mono hΓΓ' hp, BCValueAllFrozenDeep.mono hΓΓ' hf,
              fun τ hτ => BCValueAllFrozenDeep.mono hΓΓ' (hs τ hτ)⟩
        | resBorrow =>
            obtain ⟨ha₀, ha, hb₀, hb, hp, hf₀, hf, hs⟩ := h
            exact ⟨hΓΓ' ha₀, hΓΓ' ha, hΓΓ' hb₀, hopt hb,
              BCValueAllFrozenDeep.mono hΓΓ' hp, BCValueAllFrozenDeep.mono hΓΓ' hf₀,
              BCValueAllFrozenDeep.mono hΓΓ' hf,
              fun τ hτ => BCValueAllFrozenDeep.mono hΓΓ' (hs τ hτ)⟩
        | activatedResLoan =>
            obtain ⟨ha, hb, hv, hp, hc, hf⟩ := h
            exact ⟨hopt ha, hopt hb, ih hv (by simp at hsize; omega),
              BCValueAllFrozenDeep.mono hΓΓ' hp, BCValueAllFrozenDeep.mono hΓΓ' hc,
              BCValueAllFrozenDeep.mono hΓΓ' hf⟩
        | activatedResBorrow =>
            obtain ⟨ha, hb, hv, hp, hf⟩ := h
            exact ⟨hopt ha, hopt hb, ih hv (by simp at hsize; omega),
              BCValueAllFrozenDeep.mono hΓΓ' hp, BCValueAllFrozenDeep.mono hΓΓ' hf⟩
        | cyclicResLoan =>
            obtain ⟨hb₀, hb, hc, hf, hs⟩ := h
            exact ⟨hΓΓ' hb₀, hΓΓ' hb, ih hc (by simp at hsize; omega),
              BCValueAllFrozenDeep.mono hΓΓ' hf,
              fun τ hτ => BCValueAllFrozenDeep.mono hΓΓ' (hs τ hτ)⟩
        | cyclicResBorrow =>
            obtain ⟨hb₀, hb, hf₀, hf, hp, hs⟩ := h
            exact ⟨hΓΓ' hb₀, hopt hb, BCValueAllFrozenDeep.mono hΓΓ' hf₀,
              BCValueAllFrozenDeep.mono hΓΓ' hf, BCValueAllFrozenDeep.mono hΓΓ' hp,
              fun τ hτ => BCValueAllFrozenDeep.mono hΓΓ' (hs τ hτ)⟩
        | shrBorrow _ _ _ _ _ =>
            exact ⟨hΓΓ' h.1,
              BCValueAllFrozenDeep.mono hΓΓ' h.2.1,
              hopt h.2.2.1,
              BCValueAllFrozenDeep.mono hΓΓ' h.2.2.2⟩
        | deadShrBorrow _ _ _ =>
            exact ⟨hopt h.1,
              BCValueAllFrozenDeep.mono hΓΓ' h.2.1,
              BCValueAllFrozenDeep.mono hΓΓ' h.2.2⟩
        | box v =>
            change v.Frozen Γ at h
            apply ih h
            have hvBound : sizeOf v + 1 ≤ sizeOf (Value.box v) := by
              simp only [Value.box.sizeOf_spec]
              omega
            omega
        | bot vopt τ =>
            cases vopt with
            | none => trivial
            | some v =>
                change v.Frozen Γ at h
                apply ih h
                have hvBound :
                    sizeOf v + 1 ≤ sizeOf (Value.bot (some v) τ) := by
                  simp only [Value.bot.sizeOf_spec,
                    Option.some.sizeOf_spec]
                  omega
                omega
        | adt _ _ _ αs τs vs =>
            have listKey : ∀ vs : List Value,
                Values.Frozen Γ vs →
                sizeOf vs < n + 1 →
                Values.Frozen Γ' vs := by
              intro vs
              induction vs with
              | nil =>
                  intro h hsize
                  trivial
              | cons v vs ihTail =>
                  intro h hsize
                  exact ⟨ih h.1 (by simp at hsize; omega),
                    ihTail h.2 (by simp at hsize ⊢; omega)⟩
            refine ⟨listKey vs h.1 ?_, ?_⟩
            · simp only [Value.adt.sizeOf_spec] at hsize
              omega
            · intro hc
              obtain ⟨αs, hsome, hlfts, htypes⟩ := h.2 hc
              exact ⟨αs, hsome, fun α hα => hopt (hlfts α hα),
                fun τ hτ => BCValueAllFrozenDeep.mono hΓΓ' (htypes τ hτ)⟩
  exact key (sizeOf v + 1) h (Nat.lt_succ_self _)

/-- Value well-formedness is preserved by lifetime-context weakening.

    The shared-loan clause requires a hidden loan's justifier to be *live*, and
    that is an *anti*-monotone condition: a weakening may kill lifetimes,
    turning a legal live justifier into a dead one. At the permissive mode the
    loan then falls back on the deadness disjunct — killing the justifier kills
    the loan's own lifetime too, by `Lft-Le-Dead` — so the extra premise
    `hDeadBack`, which says the weakening kills nothing, is only needed at the
    strict mode. -/
theorem Value.WellFormed.mono {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool} {v : Value} (hD : D.WellFormed)
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hFrozenSubset : Γ.frozen ⊆ Γ'.frozen)
    (hDeadBack : allowDead = false →
      ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α)
    (hwf : v.WellFormed D Δ Γ Α allowDead) :
    v.WellFormed D Δ Γ' Α allowDead := by
  have key : ∀ n, ∀ {v : Value} {Α : BC.LftSet} {allowDead : Bool},
      (allowDead = false →
        ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α) →
      v.WellFormed D Δ Γ Α allowDead →
      sizeOf v < n → v.WellFormed D Δ Γ' Α allowDead := by
    intro n
    induction n with
    | zero =>
        intro v Α allowDead hDeadBack hwf hsize
        omega
    | succ n ih =>
        intro v Α allowDead hDeadBack hwf hsize
        cases v with
        | lit q lv => trivial
        | fnPtr f τs τ_fn => exact Value.WellFormed.fnPtr_mono hD hΓΓ' hDeadBack hwf
        | ifThenElse s b v τ_i_0 τ =>
            exact ⟨ih hDeadBack hwf.1 (by simp at hsize; omega), hwf.2.1, hwf.2.2.1,
              hwf.2.2.2.1.mono hΓΓ', hwf.2.2.2.2⟩
        | var name v =>
            obtain ⟨τ, hlookup, hwfInner, htype, hvalueFrozen, hwfτ,
              hforget⟩ := hwf
            exact ⟨τ, hlookup,
              ih (fun h => absurd h (by simp)) hwfInner (by simp_all; omega),
              htype.mono hΓΓ', hvalueFrozen.mono hFrozenSubset, hwfτ,
              fun hconstraint => (hforget hconstraint).mono hΓΓ'⟩
        | tuple vs =>
            have listKey : ∀ vs : List Value,
                Values.WellFormed D Δ Γ Α vs allowDead →
                sizeOf (Value.tuple vs) < n + 1 →
                Values.WellFormed D Δ Γ' Α vs allowDead := by
              intro vs
              induction vs with
              | nil =>
                  intro hwf hsize
                  trivial
              | cons v vs ihTail =>
                  intro hwf hsize
                  exact ⟨ih hDeadBack hwf.1 (by simp at hsize; omega),
                    ihTail hwf.2 (by simp at hsize ⊢; omega)⟩
            exact listKey vs hwf hsize
        | mutLoan _ _ _ _ _ _ =>
            exact ⟨hΓΓ'.lftLe hwf.1,
              fun hvis => hΓΓ'.lftDead (hwf.2.1 hvis),
              hwf.2.2.1.mono hΓΓ',
              hwf.2.2.2.1, hwf.2.2.2.2⟩
        | mutBorrow _ _ _ _ _ v =>
            exact ⟨hΓΓ'.lftLe hwf.1, hwf.2.1, hwf.2.2.1.mono hΓΓ',
              (ih hDeadBack hwf.2.2.2.1 (by simp_all; omega)).change_alpha
                (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'), hwf.2.2.2.2⟩
        | resLoan =>
            obtain ⟨ha, hb, hab, hc, hcp, hpf, hs, hh, hvis, hp, hf, hts⟩ := hwf
            exact ⟨hΓΓ'.lftLe ha, hΓΓ'.lftLe hb, hΓΓ'.lftLe hab,
              (ih hDeadBack hc (by simp at hsize; omega)).change_alpha
                (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'), hcp, hpf, hs.mono hΓΓ',
              fun hv => ⟨hΓΓ'.lftDead (hh hv).1, (hh hv).2.1.mono hΓΓ',
                (hh hv).2.2.mono hΓΓ'⟩, fun hv => hΓΓ'.lftDead (hvis hv), hp, hf, hts⟩
        | resBorrow =>
            obtain ⟨ha, hb, hab, hres, hs, hc, hpin, hp, hf, hts⟩ := hwf
            exact ⟨hΓΓ'.lftLe ha, hΓΓ'.lftLe hb, hΓΓ'.lftLe hab,
              fun hr => hΓΓ'.lftDead (hres hr),
              (hs.mono hΓΓ').retarget_alpha (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'),
              hc, hpin.mono hΓΓ', hp, hf, hts⟩
        | activatedResLoan =>
            exact ⟨hΓΓ'.lftDead hwf.1, hwf.2.1,
              ih hDeadBack hwf.2.2.1 (by simp at hsize; omega), hwf.2.2.2.mono hΓΓ'⟩
        | activatedResBorrow =>
            exact ⟨hwf.1, ih hDeadBack hwf.2.1 (by simp at hsize; omega),
              hwf.2.2.mono hΓΓ'⟩
        | cyclicResLoan =>
            exact ⟨hΓΓ'.lftLe hwf.1, fun hv => hΓΓ'.lftDead (hwf.2.1 hv),
              hwf.2.2.1.mono hΓΓ',
              ih (fun h => absurd h (by simp)) hwf.2.2.2.1 (by simp at hsize; omega),
              hwf.2.2.2.2.1.mono hΓΓ', hwf.2.2.2.2.2⟩
        | cyclicResBorrow =>
            exact ⟨hΓΓ'.lftLe hwf.1,
              (CyclicCover.mono hΓΓ' hDeadBack hwf.2.1).retarget
                (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'),
              hwf.2.2.1, hwf.2.2.2.1.mono hΓΓ',
              (hwf.2.2.2.2.1.mono hΓΓ').retarget_alpha
                (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'),
              hwf.2.2.2.2.2⟩
        | deadMutBorrow _ _ _ _ _ =>
            exact ⟨hwf.1, hΓΓ'.lftDead hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
              hwf.2.2.2.2.1.mono hΓΓ', hwf.2.2.2.2.2.1.mono hΓΓ', hwf.2.2.2.2.2.2⟩
        | cyclicMutLoan _ _ _ _ _ _ =>
            exact ⟨fun hvis => hΓΓ'.lftDead (hwf.1 hvis),
              CyclicCover.mono hΓΓ' hDeadBack hwf.2.1,
              hwf.2.2.1.mono hΓΓ',
              hwf.2.2.2.1, hwf.2.2.2.2⟩
        | cyclicMutBorrow _ _ _ _ _ _ _ v =>
            exact ⟨hwf.1, hΓΓ'.lftDead hwf.2.1,
              hwf.2.2.1.mono hΓΓ',
              ih (fun h => absurd h (by simp)) hwf.2.2.2.1 (by simp_all; omega),
              hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1.mono hΓΓ',
              hwf.2.2.2.2.2.2.2.1.mono hΓΓ', hwf.2.2.2.2.2.2.2.2⟩
        | virtualMutLoan _ _ v _ _ =>
            exact ⟨ih hDeadBack hwf.1 (by simp_all; omega),
              hΓΓ'.lftLe hwf.2.1,
              hwf.2.2.1.mono (hΓΓ'.kill _),
              hwf.2.2.2.1.mono hΓΓ',
              hwf.2.2.2.2.1.mono hΓΓ',
              hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2⟩
        | fakeMutLoan α v =>
            change v.WellFormed D Δ Γ Α allowDead at hwf
            apply ih hDeadBack hwf
            have hvBound :
                sizeOf v + 1 ≤ sizeOf (Value.fakeMutLoan α v) := by
              simp only [Value.fakeMutLoan.sizeOf_spec]
              omega
            have hvSucc := lt_of_le_of_lt hvBound hsize
            omega
        | shrLoan vis ℓ α v =>
            have hvSize : sizeOf v < n := by
              have hvBound :
                  sizeOf v + 1 ≤ sizeOf (Value.shrLoan vis ℓ α v) := by
                simp only [Value.shrLoan.sizeOf_spec]
                omega
              have hvSucc := lt_of_le_of_lt hvBound hsize
              omega
            refine ⟨fun hvis => ?_, ih hDeadBack hwf.2 hvSize⟩
            rcases hwf.1 hvis with hdead | ⟨γ, hγ, hle, hnd⟩
            · exact Or.inl ⟨hdead.1, hΓΓ'.lftDead hdead.2⟩
            · by_cases hdγ : BC.LftDead Γ' γ
              · by_cases hAD : allowDead = true
                · exact Or.inl ⟨hAD, BC.LftDead.leDead hdγ (hΓΓ'.lftLe hle)⟩
                · exact absurd (hDeadBack (by simpa using hAD) γ hdγ) hnd
              · exact Or.inr ⟨γ, hγ, hΓΓ'.lftLe hle, hdγ⟩
        | shrBorrow _ _ _ _ _ =>
            exact ⟨hΓΓ'.lftLe hwf.1, hwf.2.1.mono hΓΓ',
              hwf.2.2.1, hwf.2.2.2⟩
        | deadShrBorrow _ _ _ =>
            exact ⟨hΓΓ'.lftDead hwf.1, hwf.2.1, hwf.2.2.1.mono hΓΓ', hwf.2.2.2⟩
        | box v =>
            change v.WellFormed D Δ Γ Α allowDead at hwf
            apply ih hDeadBack hwf
            have hvBound : sizeOf v + 1 ≤ sizeOf (Value.box v) := by
              simp only [Value.box.sizeOf_spec]
              omega
            have hvSucc := lt_of_le_of_lt hvBound hsize
            omega
        | bot vopt _ =>
            cases vopt with
            | none => exact hwf
            | some v =>
                exact ⟨hwf.1.mono hΓΓ', hwf.2.1,
                  ih hDeadBack hwf.2.2.1 (by simp_all; omega), hwf.2.2.2⟩
        | adt T n? cons αs τs vs =>
            simp only [Value.WellFormed] at hwf ⊢
            obtain ⟨⟨T_d, hd, hshape, hα, hτ, hmatch⟩, hvs, hwfa⟩ := hwf
            have listKey : ∀ vs : List Value,
                Values.WellFormed D Δ Γ Α vs allowDead →
                sizeOf vs < n + 1 →
                Values.WellFormed D Δ Γ' Α vs allowDead := by
              intro vs
              induction vs with
              | nil =>
                  intro hwf hsize
                  trivial
              | cons v vs ihTail =>
                  intro hwf hsize
                  exact ⟨ih hDeadBack hwf.1 (by simp at hsize; omega),
                    ihTail hwf.2 (by simp at hsize ⊢; omega)⟩
            have hvsSize : sizeOf vs < n + 1 := by
              simp only [Value.adt.sizeOf_spec] at hsize
              omega
            refine ⟨⟨T_d, hd, hshape, hα, hτ, ?_⟩,
              listKey vs hvs hvsSize, hwfa⟩
            obtain ⟨hmlt, hrest⟩ := hmatch
            refine ⟨hmlt, fun τf hτf => ?_⟩
            obtain ⟨hlen, hcompat, htype⟩ := hrest τf hτf
            exact ⟨hlen, hcompat,
              fun hc k hk hk' => (htype hc k hk hk').mono hΓΓ'⟩
  exact key (sizeOf v + 1) hDeadBack hwf (Nat.lt_succ_self _)
theorem subtypeSequence.baseToLatest {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : subtypeSequence D Δ Γ Α τ_f τs) :
    BC.Subtype D Δ.toBC Γ Α τ_f (latestFuture τ_f τs) := by
  induction τs generalizing τ_f with
  | nil => exact .refl rfl
  | cons τ τs ih => exact BC.Subtype.trans h.1 (ih h.2)

private theorem subtypeSequence.ofAppend {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {τ_f : BC.Value}
    {τs τs' : List BC.Value}
    (h : subtypeSequence D Δ Γ Α τ_f (τs ++ τs')) :
    subtypeSequence D Δ Γ Α (latestFuture τ_f τs) τs' := by
  induction τs generalizing τ_f with
  | nil => exact h
  | cons τ τs ih => exact ih h.2

theorem subtypeSequence.prefixLatest {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {τ_f : BC.Value}
    {τs τs' : List BC.Value} (hp : List.IsPrefix τs τs')
    (h : subtypeSequence D Δ Γ Α τ_f τs') :
    BC.Subtype D Δ.toBC Γ Α (latestFuture τ_f τs) (latestFuture τ_f τs') := by
  obtain ⟨suffix, rfl⟩ := hp
  induction τs generalizing τ_f with
  | nil => exact subtypeSequence.baseToLatest h
  | cons τ τs ih => exact ih h.2

/-- The shape of the latest future is the shape of the base type. Unlike
`subtypeSequence.baseToLatest` this needs no well-formedness, because shapes are
`𝒟`-free. -/
theorem subtypeSequence.latestFuture_shape {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {τ_f : BC.Value}
    {τs : List BC.Value} (h : subtypeSequence D Δ Γ Α τ_f τs) :
    (latestFuture τ_f τs).shape = τ_f.shape := by
  induction τs generalizing τ_f with
  | nil => rfl
  | cons τ τs ih =>
      simp only [latestFuture]
      exact (ih h.2).trans (BC.Subtype.toShape h.1).symm

/-- Shape-only counterpart of `subtypeSequence.prefixLatest`. -/
theorem subtypeSequence.prefixLatest_shape {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {τ_f : BC.Value}
    {τs τs' : List BC.Value} (hp : List.IsPrefix τs τs')
    (h : subtypeSequence D Δ Γ Α τ_f τs') :
    (latestFuture τ_f τs).shape = (latestFuture τ_f τs').shape := by
  obtain ⟨suffix, rfl⟩ := hp
  induction τs generalizing τ_f with
  | nil => exact (subtypeSequence.latestFuture_shape h).symm
  | cons τ τs ih =>
      simp only [latestFuture]
      exact ih h.2

/-- LLBC^α shared subtyping is preserved by context weakening. -/
theorem SharedSubtypeVT.mono {Δ : TyVarCtx} {Γ Γ' : LftCtx} {v : Value} {τ : BC.Value}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (h : SharedSubtypeVT D Δ Γ v τ) :
    SharedSubtypeVT D Δ Γ' v τ := by
  induction h generalizing Γ' with
  | lit hv hτ hs => exact .lit hv hτ (hs.mono hΓΓ')
  | symbolicElim hv hτ hs ih => exact .symbolicElim hv hτ (ih hΓΓ')
  | symbolicSubtype hv hτ hs ih => exact .symbolicSubtype hv hτ (ih hΓΓ')
  | ifThenElseTrue hv hτ hs hc ih => exact .ifThenElseTrue hv hτ (ih hΓΓ') (hc.mono hΓΓ')
  | ifThenElseFalse hv hτ hc hs ih => exact .ifThenElseFalse hv hτ (hc.mono hΓΓ') (ih hΓΓ')
  | var hv hτ hcontains => exact .var hv hτ hcontains
  | fnPtr hv hτ hs => exact .fnPtr hv hτ (hs.mono hΓΓ')
  | tuple hv hτ hlen _ ih =>
      exact .tuple hv hτ hlen (fun i hi => ih i hi hΓΓ')
  | mutBorrow hv hτ hα hcompat _ ih =>
      exact .mutBorrow hv hτ (hΓΓ'.lftLe hα) (hcompat.mono hΓΓ') (ih hΓΓ')
  | cyclicMutBorrow hv hτ hα hpromise hcurrent =>
      exact .cyclicMutBorrow hv hτ (hΓΓ'.lftLe hα)
        (hpromise.mono hΓΓ') (hcurrent.mono hΓΓ')
  | deadMutBorrow hv hτ hα hpromise hcurrent =>
      exact .deadMutBorrow hv hτ (hΓΓ'.lftLe hα)
        (hpromise.mono hΓΓ') (hcurrent.mono hΓΓ')
  | shrBorrow hv hτ hα hshared =>
      exact .shrBorrow hv hτ (hΓΓ'.lftLe hα) (hshared.mono hΓΓ')
  | deadShrBorrow hv hτ hα hshared =>
      exact .deadShrBorrow hv hτ (hΓΓ'.lftLe hα)
        (hshared.mono hΓΓ')
  | mutLoan hv hα hmem hshared =>
      exact .mutLoan hv (hΓΓ'.lftLe hα) hmem (hshared.mono hΓΓ')
  | cyclicMutLoan hv hmem hshared =>
      exact .cyclicMutLoan hv hmem (hshared.mono hΓΓ')
  | resLoan hv ha hb hp hi hmem hs ih =>
      exact .resLoan hv (hΓΓ'.lftLe ha) (hΓΓ'.lftLe hb) hp
        (ih hΓΓ') hmem (hs.mono hΓΓ')
  | resBorrow hv ha hb hmem hf hs =>
      exact .resBorrow hv (hΓΓ'.lftLe ha) (hΓΓ'.lftLe hb) hmem (hf.mono hΓΓ') (hs.mono hΓΓ')
  | cyclicResLoan hv hb hmem hs =>
      exact .cyclicResLoan hv (hΓΓ'.lftLe hb) hmem (hs.mono hΓΓ')
  | cyclicResBorrow hv ht hb hmem hf hc =>
      exact .cyclicResBorrow hv ht (hΓΓ'.lftLe hb) hmem (hf.mono hΓΓ') (hc.mono hΓΓ')
  | activatedResLoan hv ht hd hp hc hi ih =>
      exact .activatedResLoan hv ht (hΓΓ'.lftDead hd) hp (hc.mono hΓΓ') (ih hΓΓ')
  | activatedResBorrow hv ht hi ih =>
      exact .activatedResBorrow hv ht (ih hΓΓ')
  | activatedResLoanSkip hv hi ih => exact .activatedResLoanSkip hv (ih hΓΓ')
  | activatedResBorrowSkip hv hi ih => exact .activatedResBorrowSkip hv (ih hΓΓ')
  | virtualMutLoan hv hα hmem hshared =>
      exact .virtualMutLoan hv (hΓΓ'.lftLe hα) hmem (hshared.mono hΓΓ')
  | fakeMutLoan hv hτ hα _ ih =>
      exact .fakeMutLoan hv hτ (hΓΓ'.lftLe hα) (ih hΓΓ')
  | virtualMutLoanSkip hv _ ih =>
      exact .virtualMutLoanSkip hv (ih hΓΓ')
  | fakeMutLoanSkip hv _ ih =>
      exact .fakeMutLoanSkip hv (ih hΓΓ')
  | shrLoan hv hτ _ ih =>
      exact .shrLoan hv hτ (ih hΓΓ')
  | box hv hτ _ ih => exact .box hv hτ (ih hΓΓ')
  | botBot hv hτ hcompat => exact .botBot hv hτ hcompat
  | botEnter hv _ ih => exact .botEnter hv (ih hΓΓ')
  | bot hτ hcompat => exact .bot hτ hcompat
  | shrLoanLeft hv _ ih => exact .shrLoanLeft hv (ih hΓΓ')
  | mutLoanRight hτ _ ih =>
      exact .mutLoanRight hτ (ih (hΓΓ'.kill _))
  | shrLoanRight hτ _ ih =>
      exact .shrLoanRight hτ (ih hΓΓ')
  | resLoanDeadRight hτ hdead hpc hcf hinner ih =>
      exact .resLoanDeadRight hτ (hΓΓ'.lftDead hdead) hpc hcf (ih hΓΓ')
  | resBorrowRight hτ hinner ih =>
      exact .resBorrowRight hτ (ih hΓΓ')
  | adt hv hτ hd hlenα hlenτ hcompat hm hfield hlen _ ih =>
      exact .adt hv hτ hd hlenα hlenτ hcompat hm hfield hlen
        (fun k hk hk' => ih k hk hk' hΓΓ')
  | cons hv hτ hlenτ hcompat hlen _ ih =>
      exact .cons hv hτ hlenτ hcompat hlen (fun k hk => ih k hk hΓΓ')

/-- LLBCα subtyping preserves liveness of every concrete mutable loan. -/
private theorem Values.MutLoansLive.pointwise {Γ : LftCtx} :
    ∀ (vs vs' : List Value) (hlen : vs.length = vs'.length),
      (∀ i (hi : i < vs.length),
        vs[i].MutLoansLive Γ → vs'[i].MutLoansLive Γ) →
      Values.MutLoansLive Γ vs → Values.MutLoansLive Γ vs' := by
  intro vs
  induction vs with
  | nil =>
      intro vs' hlen _ _
      cases vs' with
      | nil => trivial
      | cons v vs => simp at hlen
  | cons v vs ihTail =>
      intro vs' hlen hpoint h
      cases vs' with
      | nil => simp at hlen
      | cons v' vs' =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          exact ⟨hpoint 0 (by simp) h.1,
            ihTail vs' hlen
              (fun i hi hlive => hpoint (Nat.succ i) (by simp; omega) hlive)
              h.2⟩

/-- LLBCα subtyping preserves liveness of every concrete mutable loan. -/
private theorem Value.MutLoansLive.subtype {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (h : v.MutLoansLive Γ) (hsub : Subtype D Δ Γ Α Λ v v') :
    v'.MutLoansLive Γ := by
  revert h
  apply Subtype.rec (t := hsub)
    (motive_1 := fun _ _ v v' _ =>
      v.MutLoansLive Γ → v'.MutLoansLive Γ)
    (motive_2 := fun _ _ _ _ => True)
  case fnPtr => intros; subst_vars; trivial
  case fnPtr => intros; trivial
  case literalValue => intros; subst_vars; trivial
  case symbolicElim => intros; subst_vars; trivial
  case symbolicSubtype => intros; subst_vars; trivial
  case ifThenElse =>
      intros; rename_i he₀ he₁ hs ht ih h
      subst he₀; subst he₁
      exact ih h
  case ifThenElse => intros; trivial
  case refl =>
    intro _ Λ v v' hv h
    subst v'
    exact h
  case transRule =>
    intro _ Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂ h
    exact ih₁₂ (ih₀₁ h)
  case mutBorrow =>
    intro _ Λ v v' ℓ α₀ α β τ_p_0 τ_p τ'_p v_c v'_c
      hv hv' hα hpromise hinner ih h
    subst v
    subst v'
    exact ih h
  case cyclicMutBorrow =>
    intros
    subst_vars
    assumption
  case deadMutBorrow | shrBorrow | deadShrBorrow =>
    intros
    subst_vars
    trivial
  case mutLoan =>
    intro _ Λ v v' vis vis' ℓ α₀ α β τ_f τs τs'
      hv hv' hα hprefix hseq hdead h
    subst v
    subst v'
    exact hα.live h
  case cyclicMutLoan =>
    intros
    subst_vars
    trivial
  case virtualMutLoan =>
    intro _ Λ v v' v_inner v'_inner α₀ α β τ_f
      τs τs' hv hv' hα hprefix hinner hseq hbase
      hforget ih _ h
    subst v
    subst v'
    change v_inner.MutLoansLive Γ at h
    exact ih h
  case fakeMutLoan =>
    intro _ Λ v v' v_inner v'_inner α β
      hv hv' hα hinner ih h
    subst v
    subst v'
    exact ih h
  case virtualMutLoanDeadLeft =>
    intro _ Λ v v' v_inner α₀ α τ_f τs vl
      hv hdead hlen hfirst hlast hsubs htos ih h
    subst v
    change v_inner.MutLoansLive Γ at h
    have hmll : ∀ i (hi : i ≤ (τ_f :: τs).length),
        vl[i].MutLoansLive Γ := by
      intro i hi
      induction i with
      | zero =>
          rw [hfirst]
          exact h
      | succ i ihIndex =>
          exact ih i (Nat.lt_of_succ_le hi)
            (ihIndex (Nat.le_of_succ_le hi))
    have hlastMll :=
      hmll (τ_f :: τs).length (Nat.le_refl _)
    rw [hlast] at hlastMll
    exact hlastMll
  case fakeMutLoanDeadLeft =>
    intro _ Λ v v' v_inner α hv hdead hinner ih h
    subst v
    exact ih h
  case shrLoan =>
    intro _ Λ v v' v_inner v'_inner _ _ ℓ α β
      hv hv' hα _ hinner ih h
    subst v
    subst v'
    exact ih h
  case shrLoanDeadLeft =>
    intro _ Λ v v' v_inner _ ℓ α hv hdead hinner ih h
    subst v
    exact ih h
  case box =>
    intro _ Λ v v' v_inner v'_inner hv hv' hinner ih h
    subst v
    subst v'
    exact ih h
  case tuple =>
    intro _ Λ v v' vs vs' hv hv' hlen hsubs ih h
    subst v
    subst v'
    exact Values.MutLoansLive.pointwise vs vs' hlen (fun i hi => ih i hi) h
  case adt =>
    intros
    rename_i hv hv' _ _ _ _ _ hlen _ _ ih h
    subst hv
    subst hv'
    exact Values.MutLoansLive.pointwise _ _ hlen (fun i hi => ih i hi) h
  case bot =>
    intro _ Λ v v' v_inner v'_inner τ hv hv' hinner
      hforget hcompat ih _ h
    subst v
    subst v'
    exact ih h
  case botBotEmpty =>
    intros
    subst_vars
    trivial
  case botBotValue =>
    intro _ Λ v v' v_inner w_inner τ τ' hv hv' hcompat
      hinner hforget hinnerCompat ih _ h
    subst v
    subst v'
    exact ih h
  case virtualMutLoanRight =>
    intro _ Λ v v' v_inner v'_inner α τ_f τs
      hv hv' hlive hinner hforget hbase hseq ih _ h
    subst v
    subst v'
    exact ih h
  case fakeMutLoanRight =>
    intro _ Λ v v' v_inner v'_inner α hv hv' hinner ih h
    subst v
    subst v'
    exact ih h
  case shrLoanRight =>
    intro _ Λ v v' v_inner v'_inner _ ℓ α hv hv' hfresh
      _ _ hinner ih h
    subst v
    subst v'
    exact ih h
  case lit => intros; trivial
  case resLoan =>
    intros
    subst_vars
    apply_assumption
    assumption
  case resBorrow => intros; subst_vars; trivial
  case cyclicResLoan =>
    intros
    subst_vars
    assumption
  case cyclicResBorrow => intros; subst_vars; trivial
  case activatedResLoan =>
    intros
    subst_vars
    apply_assumption
    assumption
  case activatedResBorrow =>
    intros
    subst_vars
    apply_assumption
    assumption
  case activatedResLoanLeft =>
    intros
    subst_vars
    apply_assumption
    assumption
  case activatedResBorrowLeft =>
    intros
    subst_vars
    apply_assumption
    assumption
  case activatedResLoanRight =>
    intros
    subst_vars
    assumption
  case activatedResBorrowRight =>
    intros
    subst_vars
    assumption
  case resLoan => intros; trivial
  case resBorrow => intros; trivial
  case cyclicResLoan => intros; trivial
  case cyclicResBorrow => intros; trivial
  case activatedResLoan => intros; trivial
  case activatedResBorrow => intros; trivial
  case var => intros; trivial
  case tuple => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case cyclicMutLoan => intros; trivial
  case cyclicMutBorrow => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial
  case adt => intros; trivial

theorem latestFuture_mem (τ_f : BC.Value) (τs : List BC.Value) :
    latestFuture τ_f τs ∈ τ_f :: τs := by
  induction τs generalizing τ_f with
  | nil => simp [latestFuture]
  | cons τ τs ih =>
      simp only [latestFuture]
      exact List.mem_cons_of_mem τ_f (ih τ)

/-- **The BC conversion of a well-formed LLBCα value is a well-formed BC type.**
This is exactly what the `BC.Value.WellFormed` conjuncts of `Value.WellFormed`
are for: every BC type an LLBCα value carries is well formed, and the remaining
obligations of the converted type are the LLBCα-specific ones the definition
already records. -/
theorem Value.WellFormed.toBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (hwf : v.WellFormed D Δ Γ Α allowDead) :
    BC.Value.WellFormedL D Δ.toBC v.toBC := by
  have key : ∀ n, ∀ {v : Value} {Α : BC.LftSet},
      v.WellFormed D Δ Γ Α allowDead →
      sizeOf v < n → BC.Value.WellFormedL D Δ.toBC v.toBC := by
    intro n
    induction n with
    | zero =>
        intro v Α hwf hsize
        omega
    | succ n ih =>
        intro v Α hwf hsize
        cases v with
        | fnPtr f τs τ_fn => simpa only [Value.toBC] using Value.WellFormed.fnPtr_visible hwf
        | lit q lv =>
            cases q with
            | none => simp [Value.toBC]
            | some tag =>
                rcases tag with ⟨s, vis⟩
                cases vis with
                | false => simp [Value.toBC]
                | true => simp [Value.toBC]
        | ifThenElse s b v τ_i_0 τ =>
            have hv := ih hwf.1 (by simp at hsize; omega)
            cases b with
            | false =>
                simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Value.WellFormedL.ifThenElse_iff]
                exact ⟨hwf.2.2.1.symm, hwf.2.1.toL, hv⟩
            | true =>
                simp only [Value.toBC, ↓reduceIte, BC.Value.WellFormedL.ifThenElse_iff]
                exact ⟨hwf.2.2.1, hv, hwf.2.1.toL⟩
        | var name v =>
            obtain ⟨τ, hlookup, _⟩ := hwf
            simpa only [Value.toBC, BC.Value.WellFormedL.var_iff,
              TyVarCtx.toBC] using ⟨τ, hlookup⟩
        | tuple vs =>
            have listKey : ∀ vs : List Value,
                Values.WellFormed D Δ Γ Α vs allowDead →
                sizeOf vs < n + 1 →
                ∀ w ∈ vs, BC.Value.WellFormedL D Δ.toBC w.toBC := by
              intro vs
              induction vs with
              | nil => intro _ _ w hw; simp at hw
              | cons v vs ihTail =>
                  intro hwf hsize w hw
                  rcases List.mem_cons.mp hw with rfl | hmem
                  · exact ih hwf.1 (by simp at hsize; omega)
                  · exact ihTail hwf.2 (by simp at hsize; omega) w hmem
            simp only [Value.toBC, BC.Value.WellFormedL.tuple_iff]
            intro τ hτ
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hτ
            exact listKey vs hwf (by
              simp only [Value.tuple.sizeOf_spec] at hsize
              omega) w hw
        | mutLoan vis ℓ α₀ α τ_f τs =>
            /- `toBC`'s visible-ML case wraps the loan's latest future view in a BC
               mutable loan; `toBC`'s hidden-ML case exposes that view directly. Both
               images are well formed for the same reason. -/
            have hlatest : BC.Value.WellFormedL D Δ.toBC (latestFuture τ_f τs) := by
              rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with heq | hmem
              · rw [heq]; exact (hwf.2.2.2.1).toL
              · exact (hwf.2.2.2.2 _ hmem).toL
            cases vis with
            | false =>
                simp only [Value.toBC]
                exact hlatest
            | true =>
                simp only [Value.toBC, BC.Value.WellFormedL.mutLoan_iff]
                exact hlatest
        | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
            have hcompat := hwf.2.1
            simp only [Value.toBC, BC.Value.WellFormedL.mutBorrow_iff]
            refine ⟨?_, hwf.2.2.2.2.toL, ih hwf.2.2.2.1 (by simp_all; omega)⟩
            exact hcompat.symm
        | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
            simp only [Value.toBC, BC.Value.WellFormedL.mutBorrow_iff]
            exact ⟨hwf.1, hwf.2.2.1.toL, hwf.2.2.2.1.toL⟩
        | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
            /- Exactly as for `mutLoan`: the visible image is the BC mutable
               loan over the latest future view, the hidden image is that view
               itself. -/
            have hlatest : BC.Value.WellFormedL D Δ.toBC (latestFuture τ_f τs) := by
              rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with heq | hmem
              · rw [heq]; exact (hwf.2.2.2.1).toL
              · exact (hwf.2.2.2.2 _ hmem).toL
            cases vis with
            | false =>
                simp only [Value.toBC]
                exact hlatest
            | true =>
                simp only [Value.toBC, BC.Value.WellFormedL.mutLoan_iff]
                exact hlatest
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
            /- A cyclic mutable borrow converts like a dead one: BC sees the
               stored promise/current pair only. -/
            simp only [Value.toBC, BC.Value.WellFormedL.mutBorrow_iff]
            exact ⟨hwf.1, hwf.2.2.2.2.1.toL, hwf.2.2.2.2.2.1.toL⟩
        | virtualMutLoan α₀ α v τ_f τs =>
            simp only [Value.toBC, BC.Value.WellFormedL.mutLoan_iff]
            rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with heq | hmem
            · rw [heq]; exact (hwf.2.2.2.2.2.1).toL
            · exact (hwf.2.2.2.2.2.2 _ hmem).toL
        | fakeMutLoan α v =>
            change v.WellFormed D Δ Γ Α allowDead at hwf
            simp only [Value.toBC, BC.Value.WellFormedL.mutLoan_iff]
            exact ih hwf (by
              simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
              omega)
        | shrLoan vis ℓ α v =>
            /- `toBC`'s visible-SL case wraps the converted content in a BC shared
               loan; `toBC`'s hidden-SL case exposes that content directly. Both
               images are well formed for the same reason. -/
            have hinner : BC.Value.WellFormedL D Δ.toBC v.toBC :=
              ih hwf.2 (by
                simp only [Value.shrLoan.sizeOf_spec] at hsize
                omega)
            cases vis with
            | false =>
                simp only [Value.toBC]
                exact hinner
            | true =>
                simp only [Value.toBC, BC.Value.WellFormedL.shrLoan_iff]
                exact hinner
        | shrBorrow ℓ α₀ τ₀ α τ =>
            simp only [Value.toBC, BC.Value.WellFormedL.shrBorrow_iff]
            exact (hwf.2.2.2).toL
        | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
            obtain ⟨ha, hb, hab, hc, hcp, hpf, hs, hh, hvis, hp, hf, hts⟩ := hwf
            have hlatest : (latestFuture τ_f τs).WellFormedL D Δ.toBC := by
              rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with heq | hmem
              · rw [heq]; exact (hf).toL
              · exact (hts _ hmem).toL
            have hlatestC : (latestFuture τ_f τs).Closed := by
              rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with heq | hmem
              · rw [heq]; exact BC.Value.WellFormed.closed _ hf
              · exact BC.Value.WellFormed.closed _ (hts _ hmem)
            cases res with
            | false =>
                cases vis with
                | false => simpa only [Value.toBC] using hlatest
                | true => simpa only [Value.toBC, BC.Value.WellFormedL.mutLoan_iff] using hlatest
            | true =>
                simp only [Value.toBC, BC.Value.WellFormedL.resLoan_iff]
                have hfl := BC.Compat.ofShapeRec hf.toL hlatest (BC.Value.WellFormed.closed _ hf)
                  hlatestC hs.latestFuture_shape.symm
                exact ⟨hcp.symm, hpf.trans hfl, hp.toL, ih hc (by simp at hsize; omega), hlatest⟩
        | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
            obtain ⟨ha, hb, hab, hres, hs, hc, hpin, hp, hf, hts⟩ := hwf
            have hlatest : (latestFuture τ_p τs).WellFormedL D Δ.toBC := by
              rcases List.mem_cons.mp (latestFuture_mem τ_p τs) with heq | hmem
              · rw [heq]; exact (hp).toL
              · exact (hts _ hmem).toL
            cases res with
            | false =>
                simp only [Value.toBC,
              BC.Value.WellFormedL.mutBorrow_iff]
                exact ⟨hc.symm, hf.toL, hlatest⟩
            | true =>
                simp only [Value.toBC, BC.Value.WellFormedL.resBorrow_iff]
                exact ⟨hc, hlatest, hf.toL⟩
        | activatedResLoan =>
            simpa only [Value.toBC] using hwf.2.1.toL
        | activatedResBorrow =>
            simpa only [Value.toBC] using hwf.1.toL
        | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
            have hlatest : (latestFuture τ_f τs).WellFormedL D Δ.toBC := by
              rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with heq | hmem
              · rw [heq]; exact (hwf.2.2.2.2.2.1).toL
              · exact (hwf.2.2.2.2.2.2 _ hmem).toL
            cases vis with
            | false => simpa only [Value.toBC] using hlatest
            | true => simpa only [Value.toBC, BC.Value.WellFormedL.mutLoan_iff] using hlatest
        | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
            simp only [Value.toBC,
              BC.Value.WellFormedL.mutBorrow_iff]
            refine ⟨hwf.2.2.1, hwf.2.2.2.2.2.1.toL, ?_⟩
            rcases List.mem_cons.mp (latestFuture_mem τ_p τs) with heq | hmem
            · rw [heq]; exact (hwf.2.2.2.2.2.2.1).toL
            · exact (hwf.2.2.2.2.2.2.2 _ hmem).toL
        | deadShrBorrow α τ₀ τ =>
            simp only [Value.toBC, BC.Value.WellFormedL.shrBorrow_iff]
            exact (hwf.2.1).toL
        | box v =>
            change v.WellFormed D Δ Γ Α allowDead at hwf
            simp only [Value.toBC, BC.Value.WellFormedL.box_iff]
            exact ih hwf (by
              simp only [Value.box.sizeOf_spec] at hsize
              omega)
        | bot v_inner τ =>
            cases v_inner with
            | none =>
                simp only [Value.toBC, BC.Value.WellFormedL.bot_iff]
                exact (show BC.Value.WellFormed D Δ.toBC τ from hwf).toL
            | some v =>
                simp only [Value.toBC, BC.Value.WellFormedL.bot_iff]
                exact (hwf.2.2.2).toL
        | adt T n? cons αs τs vs =>
            obtain ⟨⟨T_d, hd, hshape, hlenα, hlenτ, hmatch⟩, hvs, hwfa⟩ := hwf
            have hfields : ∀ k (hk : k < vs.length),
                BC.Value.WellFormedL D Δ.toBC vs[k].toBC := by
              intro k hk
              refine ih (Values.WellFormed.get hvs k hk) ?_
              have hcomponent := Values.getElem_sizeOf_lt vs k hk
              simp only [Value.adt.sizeOf_spec] at hsize
              omega
            cases cons with
            | true =>
                have hnone := hshape.mp rfl
                subst αs
                simp only [Option.getD_none] at hmatch
                obtain ⟨hmlt, hrest⟩ := hmatch
                obtain ⟨hlenf, hcompat, _⟩ := hrest _ rfl
                simp only [Value.toBC]
                refine BC.Value.WellFormedL.cons_iff.mpr
                  ⟨fun τ hτ => (hwfa τ hτ).toL, ⟨T_d, hd, hlenτ.symm, hmlt, ?_, ?_⟩, ?_⟩
                · simpa [List.length_map] using hlenf.symm
                · intro k hk hk'
                  simp only [List.length_map] at hk'
                  have hc := hcompat k hk' (by omega)
                  simpa only [List.getElem_map] using hc.symm
                · intro υ hυ
                  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hυ
                  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
                  exact hfields k hk
            | false =>
                cases αs with
                | none => simp at hshape
                | some αs =>
                    simp only [Value.toBC, BC.Value.WellFormedL.adt_iff]
                    exact ⟨⟨T_d, hd, (length_coe αs).trans (hlenα αs rfl) |>.symm, hlenτ.symm⟩,
                      fun τ hτ => (hwfa τ hτ).toL⟩
  exact key (sizeOf v + 1) hwf (Nat.lt_succ_self _)

/-! ### Inversion of `Value.WellFormed` at the value shapes carrying an optional
hidden value, where the predicate branches on that option. -/

theorem deadMutBorrow_wf_inv {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool}
    {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value}
    (h : (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c).WellFormed D Δ Γ Α allowDead) :
    BC.Compat D τ_p τ_c ∧ BC.Value.WellFormedL D Δ.toBC τ_p ∧
      BC.Value.WellFormedL D Δ.toBC τ_c :=
  ⟨h.1, h.2.2.1.toL, h.2.2.2.1.toL⟩

theorem deadShrBorrow_wf_inv {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool}
    {α : Option Lifetime} {τ_b_0 τ_b : BC.Value}
    (h : (Value.deadShrBorrow α τ_b_0 τ_b).WellFormed D Δ Γ Α allowDead) :
    BC.Value.WellFormedL D Δ.toBC τ_b :=
  h.2.1.toL

theorem bot_wf_inv {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool} {τ₀ : BC.Value} {v? : Option Value}
    (h : (Value.bot v? τ₀).WellFormed D Δ Γ Α allowDead) :
    BC.Value.WellFormedL D Δ.toBC τ₀ := by
  cases v? with
  | none => exact (show BC.Value.WellFormed D Δ.toBC τ₀ from h).toL
  | some _ => exact (h.2.2.2).toL


/-- Every stored future view of a well-formed concrete mutable loan is a well
    formed BC type. -/
theorem mutLoan_wf_view {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet} {vis : Bool}
    {allowDead : Bool}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_f τ_view : BC.Value} {τs : List BC.Value}
    (h : (Value.mutLoan vis ℓ α₀ α τ_f τs).WellFormed D Δ Γ Α allowDead)
    (hmem : τ_view ∈ τ_f :: τs) :
    BC.Value.WellFormedL D Δ.toBC τ_view := by
  rcases List.mem_cons.mp hmem with heq | hmem'
  · rw [heq]; exact (h.2.2.2.1).toL
  · exact (h.2.2.2.2 _ hmem').toL

/-- Every stored future view of a well-formed cyclic mutable loan is a well
    formed BC type. -/
theorem cyclicMutLoan_wf_view {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {vis : Bool} {allowDead : Bool}
    {ℓ : LoanId} {α : Option Lifetime} {τ_f τ_view : BC.Value}
    {τs : List BC.Value}
    (h : (Value.cyclicMutLoan vis ℓ Α_c α τ_f τs).WellFormed D Δ Γ Α allowDead)
    (hmem : τ_view ∈ τ_f :: τs) :
    BC.Value.WellFormedL D Δ.toBC τ_view := by
  rcases List.mem_cons.mp hmem with heq | hmem'
  · rw [heq]; exact (h.2.2.2.1).toL
  · exact (h.2.2.2.2 _ hmem').toL

/-- Every stored future view of a well-formed virtual mutable loan is a well
    formed BC type. -/
theorem virtualMutLoan_wf_view {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool}
    {α₀ α : Lifetime} {v : Value} {τ_f τ_view : BC.Value} {τs : List BC.Value}
    (h : (Value.virtualMutLoan α₀ α v τ_f τs).WellFormed D Δ Γ Α allowDead)
    (hmem : τ_view ∈ τ_f :: τs) :
    BC.Value.WellFormedL D Δ.toBC τ_view := by
  rcases List.mem_cons.mp hmem with heq | hmem'
  · rw [heq]; exact (h.2.2.2.2.2.1).toL
  · exact (h.2.2.2.2.2.2 _ hmem').toL

/-! ### The lifetime-context-independent part of `Value.WellFormed`

`Value.WellFormed` records, at every node, that the BC types the value carries
are well formed in BC. Those conjuncts do not mention the lifetime context,
whereas the surrounding definition does (through `BC.LftLe`, `BC.LftDead`,
`HasType` and `Frozen`). The `EndLifetimes` transport lemmas recurse
through rules such as `SharedSubtype-MutableLoan-Right` that *shrink* the
lifetime context, so they cannot carry `Value.WellFormed` itself; they carry
this projection instead. -/

mutual

/-- Lifetime-context-independent structural information from value WF:
    embedded BC types are well formed, and ADTs retain their cons/list shape,
    declared arities, and layout compatibility. -/
def Value.BCWellFormed (D : BC.DeclCtx) (Δ : TyVarCtx) : Value → Prop
  | .lit _ _ => True
  | .var name v =>
      (∃ τ, Δ.types name = some τ ∧ BC.Value.WellFormed D Δ.toBC τ) ∧
      v.BCWellFormed D Δ
  | .tuple vs => Values.BCWellFormed D Δ vs
  | .mutLoan _ _ _ _ τ_f τs =>
      BC.Value.WellFormed D Δ.toBC τ_f ∧
      ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ
  | .mutBorrow _ _ _ _ τ_p v =>
      CompatType D v τ_p ∧
      BC.Value.WellFormed D Δ.toBC τ_p ∧ v.BCWellFormed D Δ
  | .deadMutBorrow _ _ τ_p τ_c_0 τ_c =>
      BC.Compat D τ_p τ_c ∧
      BC.Value.WellFormed D Δ.toBC τ_p ∧ BC.Value.WellFormed D Δ.toBC τ_c ∧
      BC.Value.WellFormed D Δ.toBC τ_c_0
  | .cyclicMutLoan _ _ _ _ τ_f τs =>
      BC.Value.WellFormed D Δ.toBC τ_f ∧
      ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ
  | .cyclicMutBorrow _ _ _ _ τ_p τ_c_0 τ_c v =>
      BC.Compat D τ_p τ_c ∧
      BC.Value.WellFormed D Δ.toBC τ_p ∧ BC.Value.WellFormed D Δ.toBC τ_c ∧
      v.BCWellFormed D Δ ∧ BC.Value.WellFormed D Δ.toBC τ_c_0
  | .virtualMutLoan _ _ v τ_f τs =>
      v.BCWellFormed D Δ ∧
      BC.Value.WellFormed D Δ.toBC τ_f ∧
      ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ
  | .fakeMutLoan _ v => v.BCWellFormed D Δ
  | .fnPtr _ τs τ_fn _ =>
      BC.Value.WellFormed D Δ.toBC τ_fn ∧ ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ
  | .shrLoan _ _ _ v => v.BCWellFormed D Δ
  | .shrBorrow _ _ τ₀ _ τ =>
      BC.Value.WellFormed D Δ.toBC τ₀ ∧ BC.Value.WellFormed D Δ.toBC τ
  | .deadShrBorrow _ τ₀ τ => BC.Value.WellFormed D Δ.toBC τ ∧ BC.Value.WellFormed D Δ.toBC τ₀
  | v@(.resLoan _ _ _ _ τ_p v_c _ _ _ τ_f τs) =>
      v.toBC.WellFormed D Δ.toBC ∧ v_c.BCWellFormed D Δ ∧
      CompatType D v_c τ_p ∧ BC.Compat D τ_p τ_f ∧
      τ_p.WellFormed D Δ.toBC ∧ τ_f.WellFormed D Δ.toBC ∧
      ∀ τ ∈ τs, τ.WellFormed D Δ.toBC
  | v@(.resBorrow _ _ _ _ τ_p τs _ _ _ τ_f) =>
      v.toBC.WellFormed D Δ.toBC ∧
      τ_p.WellFormed D Δ.toBC ∧ τ_f.WellFormed D Δ.toBC ∧
      ∀ τ ∈ τs, τ.WellFormed D Δ.toBC
  | v@(.activatedResLoan _ _ _ _ _ v_l) =>
      v.toBC.WellFormed D Δ.toBC ∧ v_l.BCWellFormed D Δ
  | v@(.activatedResBorrow _ _ _ _ v_b) =>
      v.toBC.WellFormed D Δ.toBC ∧ v_b.BCWellFormed D Δ
  | v@(.cyclicResLoan _ _ _ _ _ τ_f τs v_c) =>
      v.toBC.WellFormed D Δ.toBC ∧ v_c.BCWellFormed D Δ ∧
      τ_f.WellFormed D Δ.toBC ∧ ∀ τ ∈ τs, τ.WellFormed D Δ.toBC
  | v@(.cyclicResBorrow _ _ _ _ _ τ_f τ_p τs) =>
      v.toBC.WellFormed D Δ.toBC ∧
      τ_f.WellFormed D Δ.toBC ∧ τ_p.WellFormed D Δ.toBC ∧
      ∀ τ ∈ τs, τ.WellFormed D Δ.toBC
  | .box v => v.BCWellFormed D Δ
  | .adt T n cons αs? τs vs =>
      (∃ T_d, D.HasTypeDecl T T_d ∧
        (cons = true ↔ αs? = none) ∧
        (∀ αs, αs? = some αs → αs.length = T_d.lifetimes.length) ∧
        τs.length = T_d.typeVars.length ∧
        n < T_d.constructors.length ∧
        ∀ τf, T_d.fieldTypes n (αs?.getD (List.replicate T_d.lifetimes.length none)) τs = τf →
          vs.length = τf.length ∧
          ∀ k (hk : k < vs.length) (hk' : k < τf.length),
            CompatType D vs[k] τf[k]) ∧
      (∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ) ∧
      Values.BCWellFormed D Δ vs
  | .bot none τ => BC.Value.WellFormed D Δ.toBC τ
  | .bot (some v) τ =>
      BC.Value.WellFormed D Δ.toBC τ ∧ v.BCWellFormed D Δ
  | .ifThenElse _ _ v τ_i_0 τ =>
      v.BCWellFormed D Δ ∧ τ.WellFormed D Δ.toBC ∧ CompatType D v τ ∧
        τ_i_0.WellFormed D Δ.toBC

def Values.BCWellFormed (D : BC.DeclCtx) (Δ : TyVarCtx) : List Value → Prop
  | [] => True
  | v :: vs => v.BCWellFormed D Δ ∧ Values.BCWellFormed D Δ vs
end

theorem Values.BCWellFormed.get {D : BC.DeclCtx} {Δ : TyVarCtx} {vs : List Value}
    (h : Values.BCWellFormed D Δ vs) (i : Nat) (hi : i < vs.length) :
    vs[i].BCWellFormed D Δ := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons w ws ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

mutual

/-- The BC type of a value whose embedded BC types are well formed is closed. -/
theorem Value.BCWellFormed.toBC_closed {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value}
    (h : v.BCWellFormed D Δ) : v.toBC.Closed := by
  cases v with
  | lit q lv =>
      cases q with
      | none => simp [Value.toBC, BC.Value.Closed, BC.Value.ClosedIn]
      | some tag =>
          rcases tag with ⟨s, vis⟩
          cases vis with
          | false => simp [Value.toBC, BC.Value.Closed, BC.Value.ClosedIn]
          | true => simp [Value.toBC, BC.Value.Closed, BC.Value.ClosedIn]
  | ifThenElse s b v τ_i_0 τ =>
      have hw := Value.BCWellFormed.toBC_closed h.1
      cases b with
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]
          dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
          exact ⟨h.2.1.closed, hw⟩
      | true =>
          simp only [Value.toBC, ↓reduceIte]
          dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
          exact ⟨hw, h.2.1.closed⟩
  | var name v => simp [Value.toBC, BC.Value.Closed, BC.Value.ClosedIn]
  | tuple vs =>
      simp only [Value.BCWellFormed] at h
      simp only [Value.toBC, BC.Value.Closed, BC.Value.ClosedIn]
      exact values_closedIn_of_mem (fun τ ht => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
        exact Values.BCWellFormed.toBC_closed h v hv)
  | mutLoan vis ℓ α₀ α τ ts =>
      obtain ⟨ht, hs⟩ := h
      have hf := latestFuture_closed ht.closed (fun τ hτ => (hs τ hτ).closed)
      cases vis with
      | false => simpa only [Value.toBC] using hf
      | true =>
          simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
          exact ⟨lftClosed_coe α, hf⟩
  | cyclicMutLoan vis ℓ Α_c α τ ts =>
      obtain ⟨ht, hs⟩ := h
      have hf := latestFuture_closed ht.closed (fun τ hτ => (hs τ hτ).closed)
      cases vis with
      | false => simpa only [Value.toBC] using hf
      | true =>
          simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
          exact ⟨lftClosed_coe α, hf⟩
  | mutBorrow ℓ α₀ α τ₀ τ v =>
      obtain ⟨_, ht, hv⟩ := h
      simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
      exact ⟨lftClosed_coe α, ht.closed, Value.BCWellFormed.toBC_closed hv⟩
  | deadMutBorrow α τ_p_0 tp τ_c_0 tc =>
      obtain ⟨_, hp, hcur, _⟩ := h
      simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
      exact ⟨lftClosed_coe α, hp.closed, hcur.closed⟩
  | cyclicMutBorrow ℓ Α_c α τ_p_0 tp τ_c_0 tc v =>
      obtain ⟨_, hp, hcur, _⟩ := h
      simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
      exact ⟨lftClosed_coe α, hp.closed, hcur.closed⟩
  | virtualMutLoan α₀ α v τ ts =>
      obtain ⟨_, ht, hs⟩ := h
      simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
      exact ⟨trivial, latestFuture_closed ht.closed (fun τ hτ => (hs τ hτ).closed)⟩
  | fakeMutLoan α v =>
      simp only [Value.BCWellFormed] at h
      simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
      exact ⟨lftClosed_coe α, Value.BCWellFormed.toBC_closed h⟩
  | shrLoan vis ℓ α v =>
      simp only [Value.BCWellFormed] at h
      cases vis with
      | false => simpa only [Value.toBC] using Value.BCWellFormed.toBC_closed h
      | true =>
          simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
          exact ⟨lftClosed_coe α, Value.BCWellFormed.toBC_closed h⟩
  | shrBorrow ℓ α₀ τ₀ α τ =>
      obtain ⟨_, hτ⟩ := h
      simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
      exact ⟨lftClosed_coe α, hτ.closed⟩
  | deadShrBorrow α τ₀ τ =>
      simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
      exact ⟨lftClosed_coe α, h.1.closed⟩
  | resLoan => exact h.1.closed
  | resBorrow => exact h.1.closed
  | activatedResLoan => exact h.1.closed
  | activatedResBorrow => exact h.1.closed
  | cyclicResLoan => exact h.1.closed
  | cyclicResBorrow => exact h.1.closed
  | box v =>
      simp only [Value.BCWellFormed] at h
      simpa only [Value.toBC, BC.Value.Closed, BC.Value.ClosedIn] using
        Value.BCWellFormed.toBC_closed h
  | adt T tag cons αs ts vs =>
      obtain ⟨_, hargs, hvs⟩ := h
      cases cons with
      | false =>
          cases αs with
          | none =>
              simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
              exact ⟨fun _ h => (List.not_mem_nil h).elim,
                values_closedIn_of_mem (fun τ hτ => (hargs τ hτ).closed)⟩
          | some αs =>
              simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
              exact ⟨lftClosed_coes αs,
                values_closedIn_of_mem (fun τ hτ => (hargs τ hτ).closed)⟩
      | true =>
          simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
          refine ⟨values_closedIn_of_mem (fun τ hτ => (hargs τ hτ).closed),
            values_closedIn_of_mem ?_⟩
          intro τ hτ
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hτ
          exact Values.BCWellFormed.toBC_closed hvs v hv
  | bot ov τ =>
      cases ov with
      | none =>
          simp only [Value.BCWellFormed] at h
          simpa only [Value.toBC, BC.Value.Closed, BC.Value.ClosedIn] using h.closed
      | some v =>
          obtain ⟨hτ, _⟩ := h
          simpa only [Value.toBC, BC.Value.Closed, BC.Value.ClosedIn] using hτ.closed
  | fnPtr f τs τ_fn =>
      simpa only [Value.toBC] using h.1.closed
termination_by sizeOf v

theorem Values.BCWellFormed.toBC_closed {D : BC.DeclCtx} {Δ : TyVarCtx} {vs : List Value}
    (h : Values.BCWellFormed D Δ vs) : ∀ v ∈ vs, v.toBC.Closed := by
  cases vs with
  | nil => simp
  | cons v vs =>
      simp only [Values.BCWellFormed] at h
      intro u hu
      simp only [List.mem_cons] at hu
      rcases hu with hu | hu
      · rw [hu]
        exact Value.BCWellFormed.toBC_closed h.1
      · exact Values.BCWellFormed.toBC_closed h.2 u hu
termination_by sizeOf vs

end

/-- `Value.WellFormed` implies its lifetime-context-independent part. -/
theorem Value.WellFormed.bcWellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (hwf : v.WellFormed D Δ Γ Α allowDead) :
    v.BCWellFormed D Δ := by
  have key : ∀ n, ∀ {v : Value} {Α : BC.LftSet} {allowDead : Bool},
      v.WellFormed D Δ Γ Α allowDead →
      sizeOf v < n → v.BCWellFormed D Δ := by
    intro n
    induction n with
    | zero => intro v _ _ _ hsize; omega
    | succ n ih =>
        intro v Α allowDead hwf hsize
        have listKey : ∀ vs : List Value,
            Values.WellFormed D Δ Γ Α vs allowDead →
            sizeOf vs < n + 1 →
            Values.BCWellFormed D Δ vs := by
          intro vs
          induction vs with
          | nil => intro _ _; trivial
          | cons w ws ihTail =>
              intro hws hsz
              exact ⟨ih hws.1 (by simp at hsz; omega),
                ihTail hws.2 (by simp at hsz; omega)⟩
        cases v with
        | fnPtr f τs τ_fn =>
            obtain ⟨_, _, _, _, _, _, _, _, _, hvis, hwfτ, _⟩ := hwf
            exact ⟨hvis, hwfτ⟩
        | lit q lv => simp only [Value.BCWellFormed]
        | ifThenElse s b v τ_i_0 τ =>
            exact ⟨ih hwf.1 (by simp at hsize; omega), hwf.2.1, hwf.2.2.1, hwf.2.2.2.2⟩
        | var name w =>
            obtain ⟨τ, hlookup, hw, _, _, hwfτ, _⟩ := hwf
            simp only [Value.BCWellFormed]
            exact ⟨⟨τ, hlookup, hwfτ⟩, ih hw (by
              simp only [Value.var.sizeOf_spec] at hsize; omega)⟩
        | tuple vs =>
            simp only [Value.BCWellFormed]
            exact listKey vs hwf (by
              simp only [Value.tuple.sizeOf_spec] at hsize; omega)
        | mutLoan vis ℓ α₀ α τ_f τs =>
            simp only [Value.BCWellFormed]
            exact ⟨hwf.2.2.2.1, fun τ hτ => (hwf.2.2.2.2 τ hτ)⟩
        | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
            simp only [Value.BCWellFormed]
            exact ⟨hwf.2.1, hwf.2.2.2.2, ih hwf.2.2.2.1 (by
              simp only [Value.mutBorrow.sizeOf_spec] at hsize; omega)⟩
        | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
            simp only [Value.BCWellFormed]
            exact ⟨hwf.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.2.2⟩
        | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
            simp only [Value.BCWellFormed]
            exact ⟨hwf.2.2.2.1, fun τ hτ => (hwf.2.2.2.2 τ hτ)⟩
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c w =>
            simp only [Value.BCWellFormed]
            exact ⟨hwf.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
              ih hwf.2.2.2.1 (by
                simp only [Value.cyclicMutBorrow.sizeOf_spec] at hsize
                omega), hwf.2.2.2.2.2.2.2.2⟩
        | virtualMutLoan α₀ α w τ_f τs =>
            simp only [Value.BCWellFormed]
            exact ⟨ih hwf.1 (by
                simp only [Value.virtualMutLoan.sizeOf_spec] at hsize; omega),
              hwf.2.2.2.2.2.1, fun τ hτ => (hwf.2.2.2.2.2.2 τ hτ)⟩
        | fakeMutLoan α w =>
            change w.WellFormed D Δ Γ Α allowDead at hwf
            simp only [Value.BCWellFormed]
            exact ih hwf (by
              simp only [Value.fakeMutLoan.sizeOf_spec] at hsize; omega)
        | shrLoan vis ℓ α w =>
            simp only [Value.BCWellFormed]
            exact ih hwf.2 (by
              simp only [Value.shrLoan.sizeOf_spec] at hsize; omega)
        | shrBorrow ℓ α₀ τ₀ α τ =>
            simp only [Value.BCWellFormed]
            exact ⟨hwf.2.2.1, hwf.2.2.2⟩
        | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
            have hbc := hwf.toBC
            obtain ⟨ha, hb, hab, hc, hcp, hpf, hs, hh, hvis, hp, hf, hts⟩ := hwf
            have hvc := ih hc (by simp at hsize; omega)
            have hfut := latestFuture_closed hf.closed (fun τ hτ => (hts τ hτ).closed)
            have hcl : (Value.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).toBC.Closed := by
              cases res with
              | false =>
                  cases vis with
                  | false => simpa only [Value.toBC] using hfut
                  | true =>
                      simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
                      exact ⟨lftClosed_coe β, hfut⟩
              | true =>
                  simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
                  exact ⟨lftClosed_coe α, hp.closed, hvc.toBC_closed, lftClosed_coe β, hfut⟩
            simp only [Value.BCWellFormed]
            exact ⟨BC.Value.WellFormedL.toWF hbc hcl, hvc, hcp, hpf, hp, hf,
              fun τ hτ => (hts τ hτ)⟩
        | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
            have hcur := latestFuture_closed hwf.2.2.2.2.2.2.2.1.closed
              (fun τ hτ => (hwf.2.2.2.2.2.2.2.2.2 τ hτ).closed)
            have hcl : (Value.resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f).toBC.Closed := by
              cases res with
              | false =>
                  simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
                  exact ⟨lftClosed_coe β, hwf.2.2.2.2.2.2.2.2.1.closed, hcur⟩
              | true =>
                  simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
                  exact ⟨trivial, hcur, lftClosed_coe β, hwf.2.2.2.2.2.2.2.2.1.closed⟩
            exact ⟨BC.Value.WellFormedL.toWF hwf.toBC hcl, hwf.2.2.2.2.2.2.2.1,
              hwf.2.2.2.2.2.2.2.2.1, fun τ hτ => (hwf.2.2.2.2.2.2.2.2.2 τ hτ)⟩
        | activatedResLoan =>
            exact ⟨by simpa [Value.toBC] using hwf.2.1, ih hwf.2.2.1 (by simp at hsize; omega)⟩
        | activatedResBorrow =>
            exact ⟨by simpa [Value.toBC] using hwf.1, ih hwf.2.1 (by simp at hsize; omega)⟩
        | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
            have hfut := latestFuture_closed hwf.2.2.2.2.2.1.closed
              (fun τ hτ => (hwf.2.2.2.2.2.2 τ hτ).closed)
            have hcl : (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c).toBC.Closed := by
              cases vis with
              | false => simpa only [Value.toBC] using hfut
              | true =>
                  simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
                  exact ⟨trivial, hfut⟩
            exact ⟨BC.Value.WellFormedL.toWF hwf.toBC hcl, ih hwf.2.2.2.1 (by simp at hsize; omega),
              hwf.2.2.2.2.2.1, fun τ hτ => (hwf.2.2.2.2.2.2 τ hτ)⟩
        | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
            have hcl : (Value.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs).toBC.Closed := by
              simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
              exact ⟨lftClosed_coe β, hwf.2.2.2.2.2.1.closed,
                latestFuture_closed hwf.2.2.2.2.2.2.1.closed
                  (fun τ hτ => (hwf.2.2.2.2.2.2.2 τ hτ).closed)⟩
            exact ⟨BC.Value.WellFormedL.toWF hwf.toBC hcl, hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1,
              fun τ hτ => (hwf.2.2.2.2.2.2.2 τ hτ)⟩
        | deadShrBorrow α τ₀ τ => simp only [Value.BCWellFormed]; exact ⟨hwf.2.1, hwf.2.2.2⟩
        | box w =>
            change w.WellFormed D Δ Γ Α allowDead at hwf
            simp only [Value.BCWellFormed]
            exact ih hwf (by
              simp only [Value.box.sizeOf_spec] at hsize; omega)
        | adt T n cns αs τs vs =>
            obtain ⟨⟨T_d, hd, hshape, hlenα, hlenτ, hnlt, hrest⟩, hvs, hwfa⟩ := hwf
            simp only [Value.BCWellFormed]
            refine ⟨⟨T_d, hd, hshape, hlenα, hlenτ, hnlt, fun τf hτf =>
                ⟨(hrest τf hτf).1, (hrest τf hτf).2.1⟩⟩, fun τ hτ => (hwfa τ hτ),
              listKey vs hvs (by
                simp only [Value.adt.sizeOf_spec] at hsize; omega)⟩
        | bot inner τ =>
            cases inner with
            | none =>
                simp only [Value.BCWellFormed]
                exact (show BC.Value.WellFormed D Δ.toBC τ from hwf)
            | some w =>
                simp only [Value.BCWellFormed]
                exact ⟨hwf.2.2.2, ih hwf.2.2.1 (by
                  simp only [Value.bot.sizeOf_spec,
                    Option.some.sizeOf_spec] at hsize
                  omega)⟩
  exact key (sizeOf v + 1) hwf (Nat.lt_succ_self _)


/-- The BC views of well-formed LLBCα values are closed; used by `lcv_close`. -/
theorem Values.WellFormed.toBC_closed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (hwf : Values.WellFormed D Δ Γ Α vs allowDead) : ∀ v ∈ vs, v.toBC.Closed := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  exact (hwf.get i hi).bcWellFormed.toBC_closed

/-- The BC view of a well-formed LLBCα value is closed; used by `lcv_close`. -/
theorem Value.WellFormed.toBC_closed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (hwf : v.WellFormed D Δ Γ Α allowDead) : v.toBC.Closed :=
  hwf.bcWellFormed.toBC_closed

/-- The BC type a well-formed LLBCα value is compatible with satisfies the
    recursive well-formedness conditions: the value's conversion does and
    `Compat` preserves them. -/
theorem CompatType.wellFormedL_target {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value} {τ : BC.Value}
    (hD : D.WellFormed)
    (hwf : v.WellFormed D Δ Γ Α allowDead) (hcompat : CompatType D v τ) :
    BC.Value.WellFormedL D Δ.toBC τ :=
  (BC.Compat.wellFormedL_iff hD hcompat hwf.toBC_closed).mp hwf.toBC

/-- **The BC conversion of a value whose embedded BC types are well formed is a
well-formed BC type.**  This is `Value.WellFormed.toBC` weakened to the
lifetime-context-independent hypothesis: the conversion never looks at the
lifetime context, so the proof only ever consults the conjuncts recorded by
`Value.BCWellFormed`. -/
theorem Value.BCWellFormed.toBC {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v : Value} (hwf : v.BCWellFormed D Δ) :
    BC.Value.WellFormedL D Δ.toBC v.toBC := by
  have key : ∀ n, ∀ {v : Value}, v.BCWellFormed D Δ →
      sizeOf v < n → BC.Value.WellFormedL D Δ.toBC v.toBC := by
    intro n
    induction n with
    | zero => intro v _ hsize; omega
    | succ n ih =>
        intro v hwf hsize
        cases v with
        | fnPtr f τs τ_fn => simpa only [Value.toBC] using hwf.1.toL
        | lit q lv =>
            cases q with
            | none => simp [Value.toBC]
            | some tag =>
                rcases tag with ⟨s, vis⟩
                cases vis with
                | false => simp [Value.toBC]
                | true => simp [Value.toBC]
        | ifThenElse s b v τ_i_0 τ =>
            have hv := ih hwf.1 (by simp at hsize; omega)
            cases b with
            | false =>
                simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Value.WellFormedL.ifThenElse_iff]
                exact ⟨hwf.2.2.1.symm, hwf.2.1.toL, hv⟩
            | true =>
                simp only [Value.toBC, ↓reduceIte, BC.Value.WellFormedL.ifThenElse_iff]
                exact ⟨hwf.2.2.1, hv, hwf.2.1.toL⟩
        | var name w =>
            obtain ⟨⟨τ, hlookup, _⟩, _⟩ := hwf
            simpa only [Value.toBC, BC.Value.WellFormedL.var_iff,
              TyVarCtx.toBC] using ⟨τ, hlookup⟩
        | tuple vs =>
            have listKey : ∀ vs : List Value,
                Values.BCWellFormed D Δ vs →
                sizeOf vs < n + 1 →
                ∀ w ∈ vs, BC.Value.WellFormedL D Δ.toBC w.toBC := by
              intro vs
              induction vs with
              | nil => intro _ _ w hw; simp at hw
              | cons w ws ihTail =>
                  intro hws hsz u hu
                  rcases List.mem_cons.mp hu with rfl | hmem
                  · exact ih hws.1 (by simp at hsz; omega)
                  · exact ihTail hws.2 (by simp at hsz; omega) u hmem
            simp only [Value.toBC, BC.Value.WellFormedL.tuple_iff]
            intro τ hτ
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hτ
            exact listKey vs hwf (by
              simp only [Value.tuple.sizeOf_spec] at hsize
              omega) w hw
        | mutLoan vis ℓ α₀ α τ_f τs =>
            /- `toBC`'s visible-ML case and `toBC`'s hidden-ML case differ only by the
               BC mutable-loan wrapper, which carries no BC type of its own. -/
            have hlatest : BC.Value.WellFormedL D Δ.toBC (latestFuture τ_f τs) := by
              rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with heq | hmem
              · rw [heq]; exact hwf.1.toL
              · exact (hwf.2 _ hmem).toL
            cases vis with
            | false =>
                simp only [Value.toBC]
                exact hlatest
            | true =>
                simp only [Value.toBC, BC.Value.WellFormedL.mutLoan_iff]
                exact hlatest
        | mutBorrow ℓ α₀ α τ_p w =>
            have hcompat := hwf.1
            simp only [Value.toBC, BC.Value.WellFormedL.mutBorrow_iff]
            refine ⟨?_, hwf.2.1.toL, ih hwf.2.2 (by
              simp only [Value.mutBorrow.sizeOf_spec] at hsize; omega)⟩
            exact hcompat.symm
        | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
            simp only [Value.toBC, BC.Value.WellFormedL.mutBorrow_iff]
            exact ⟨hwf.1, hwf.2.1.toL, hwf.2.2.1.toL⟩
        | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
            have hlatest : BC.Value.WellFormedL D Δ.toBC (latestFuture τ_f τs) := by
              rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with heq | hmem
              · rw [heq]; exact hwf.1.toL
              · exact (hwf.2 _ hmem).toL
            cases vis with
            | false =>
                simp only [Value.toBC]
                exact hlatest
            | true =>
                simp only [Value.toBC, BC.Value.WellFormedL.mutLoan_iff]
                exact hlatest
        | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c w =>
            simp only [Value.toBC, BC.Value.WellFormedL.mutBorrow_iff]
            exact ⟨hwf.1, hwf.2.1.toL, hwf.2.2.1.toL⟩
        | virtualMutLoan α₀ α w τ_f τs =>
            simp only [Value.toBC, BC.Value.WellFormedL.mutLoan_iff]
            rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with heq | hmem
            · rw [heq]; exact hwf.2.1.toL
            · exact (hwf.2.2 _ hmem).toL
        | fakeMutLoan α w =>
            change w.BCWellFormed D Δ at hwf
            simp only [Value.toBC, BC.Value.WellFormedL.mutLoan_iff]
            exact ih hwf (by
              simp only [Value.fakeMutLoan.sizeOf_spec] at hsize; omega)
        | shrLoan vis ℓ α w =>
            /- As in `Value.WellFormed.toBC`: the visible image is the BC shared
               loan over the converted content, the hidden image is that content
               itself. -/
            change w.BCWellFormed D Δ at hwf
            have hinner : BC.Value.WellFormedL D Δ.toBC w.toBC :=
              ih hwf (by
                simp only [Value.shrLoan.sizeOf_spec] at hsize; omega)
            cases vis with
            | false =>
                simp only [Value.toBC]
                exact hinner
            | true =>
                simp only [Value.toBC, BC.Value.WellFormedL.shrLoan_iff]
                exact hinner
        | shrBorrow ℓ α₀ τ₀ α τ =>
            simp only [Value.toBC, BC.Value.WellFormedL.shrBorrow_iff]
            exact hwf.2.toL
        | resLoan | resBorrow | activatedResLoan | activatedResBorrow
        | cyclicResLoan | cyclicResBorrow =>
            exact hwf.1.toL
        | deadShrBorrow α τ₀ τ =>
            simp only [Value.toBC, BC.Value.WellFormedL.shrBorrow_iff]
            exact hwf.1.toL
        | box w =>
            change w.BCWellFormed D Δ at hwf
            simp only [Value.toBC, BC.Value.WellFormedL.box_iff]
            exact ih hwf (by
              simp only [Value.box.sizeOf_spec] at hsize; omega)
        | bot inner τ =>
            cases inner with
            | none =>
                simp only [Value.toBC, BC.Value.WellFormedL.bot_iff]
                exact hwf.toL
            | some w =>
                simp only [Value.toBC, BC.Value.WellFormedL.bot_iff]
                exact hwf.1.toL
        | adt T n cns αs τs vs =>
            obtain ⟨hmatch, hwfa, hvs⟩ := hwf
            obtain ⟨T_d, hd, hshape, hlenα, hlenτ, hmlt, hrest⟩ := hmatch
            have hfields : ∀ k (hk : k < vs.length),
                BC.Value.WellFormedL D Δ.toBC vs[k].toBC := by
              intro k hk
              refine ih (Values.BCWellFormed.get hvs k hk) ?_
              have hcomponent := Values.getElem_sizeOf_lt vs k hk
              simp only [Value.adt.sizeOf_spec] at hsize
              omega
            cases cns with
            | true =>
                have hnone := hshape.mp rfl
                subst αs
                simp only [Option.getD_none] at hrest
                obtain ⟨hlenf, hcompat⟩ := hrest _ rfl
                simp only [Value.toBC]
                refine BC.Value.WellFormedL.cons_iff.mpr
                  ⟨fun τ hτ => (hwfa τ hτ).toL, ⟨T_d, hd, hlenτ.symm, hmlt, ?_, ?_⟩, ?_⟩
                · simpa [List.length_map] using hlenf.symm
                · intro k hk hk'
                  simp only [List.length_map] at hk'
                  have hc := hcompat k hk' (by omega)
                  simpa only [List.getElem_map] using hc.symm
                · intro υ hυ
                  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hυ
                  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
                  exact hfields k hk
            | false =>
                cases αs with
                | none => simp at hshape
                | some αs =>
                    simp only [Value.toBC, BC.Value.WellFormedL.adt_iff]
                    exact ⟨⟨T_d, hd, (length_coe αs).trans (hlenα αs rfl) |>.symm, hlenτ.symm⟩, fun τ hτ => (hwfa τ hτ).toL⟩
  exact key (sizeOf v + 1) hwf (Nat.lt_succ_self _)

/-- The closed form of `Value.BCWellFormed.toBC`. -/
theorem Value.BCWellFormed.toBC_wf {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v : Value} (hwf : v.BCWellFormed D Δ) :
    BC.Value.WellFormed D Δ.toBC v.toBC :=
  BC.Value.WellFormedL.toWF hwf.toBC hwf.toBC_closed

private theorem latestFuture_allFrozenDeep
    {Γ : LftCtx} {τ_f : BC.Value} {τs : List BC.Value}
    (hbase : BCValueAllFrozenDeep Γ τ_f)
    (hrest : ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ) :
    BCValueAllFrozenDeep Γ (latestFuture τ_f τs) := by
  induction τs generalizing τ_f with
  | nil => exact hbase
  | cons τ τs ih =>
      exact ih (hrest τ (by simp))
        (fun τ' hmem => hrest τ' (by simp [hmem]))

theorem Value.Frozen.toBCDeep {Γ : LftCtx} {v : Value}
    (hfrozen : v.Frozen Γ) : BCValueAllFrozenDeep Γ v.toBC := by
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      cases v with
      | fnPtr f τs τ_fn τ_fn_0 => simpa only [Value.toBC] using hfrozen.2.1
      | ifThenElse s b v τ_i_0 τ =>
          have hv := ih (sizeOf v) (by simp at hsize; omega) hfrozen.1 rfl
          cases b with
          | false =>
              simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BCValueAllFrozenDeep]
              exact ⟨hfrozen.2.2, hv⟩
          | true =>
              simp only [Value.toBC, ↓reduceIte, BCValueAllFrozenDeep]
              exact ⟨hv, hfrozen.2.2⟩
      | resLoan res ℓ a₀ α p c vis b₀ β f ts =>
          have hf := latestFuture_allFrozenDeep hfrozen.2.2.2.2.2.2.1 hfrozen.2.2.2.2.2.2.2
          cases res with
          | false =>
              cases vis with
              | false => simpa only [Value.toBC] using hf
              | true =>
                  simpa only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift] using
                    And.intro hfrozen.2.2.2.1 hf
          | true =>
              simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
              exact ⟨hfrozen.2.1, hfrozen.2.2.2.1, hfrozen.2.2.2.2.2.1,
                ih (sizeOf c) (by simp at hsize; omega) hfrozen.2.2.2.2.1 rfl, hf⟩
      | resBorrow res =>
          have hs := latestFuture_allFrozenDeep hfrozen.2.2.2.2.1 hfrozen.2.2.2.2.2.2.2
          cases res with
          | false =>
              simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
              exact ⟨hfrozen.2.2.2.1, hfrozen.2.2.2.2.2.2.1, hs⟩
          | true =>
              simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
              exact ⟨hfrozen.2.1, hfrozen.2.2.2.1, hs, hfrozen.2.2.2.2.2.2.1⟩
      | activatedResLoan =>
          simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
          exact ⟨hfrozen.1, hfrozen.2.1, hfrozen.2.2.2.1, hfrozen.2.2.2.2.1, hfrozen.2.2.2.2.2⟩
      | activatedResBorrow =>
          simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
          exact ⟨hfrozen.1, hfrozen.2.1, hfrozen.2.2.2.1, hfrozen.2.2.2.2⟩
      | cyclicResLoan vis =>
          have hf := latestFuture_allFrozenDeep hfrozen.2.2.2.1 hfrozen.2.2.2.2
          cases vis with
          | false => simpa only [Value.toBC] using hf
          | true =>
              simp only [Value.toBC, BCValueAllFrozenDeep]
              exact ⟨hfrozen.2.1, hf⟩
      | cyclicResBorrow =>
          simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
          exact ⟨hfrozen.2.1, hfrozen.2.2.2.1,
            latestFuture_allFrozenDeep hfrozen.2.2.2.2.1 hfrozen.2.2.2.2.2⟩
      | lit q lv =>
          cases q with
          | none => simp [Value.toBC, BCValueAllFrozenDeep]
          | some tag =>
              rcases tag with ⟨s, vis⟩
              cases vis with
              | false => simp [Value.toBC, BCValueAllFrozenDeep]
              | true => simp [Value.toBC, BCValueAllFrozenDeep]
      | var name inner => simp only [Value.toBC, BCValueAllFrozenDeep]
      | tuple vs =>
          simp only [Value.toBC, BCValueAllFrozenDeep]
          intro image hmem
          obtain ⟨inner, hinnerMem, rfl⟩ := List.mem_map.mp hmem
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hinnerMem
          exact ih (sizeOf vs[i]) (by
            have hlt := Value.getElem_size_lt vs i hi
            omega) (Values.Frozen.get hfrozen i hi) rfl
      | mutLoan vis ℓ α₀ α τ_f τs =>
          have hf := latestFuture_allFrozenDeep hfrozen.2.2.1 hfrozen.2.2.2
          cases vis with
          | false => simpa only [Value.toBC] using hf
          | true =>
              simp only [Value.toBC, BCValueAllFrozenDeep]
              exact ⟨hfrozen.2.1, hf⟩
      | mutBorrow ℓ α₀ α τ_p_0 τ_p inner =>
          simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
          refine ⟨hfrozen.2.1, hfrozen.2.2.2.1, ?_⟩
          exact ih (sizeOf inner) (by
            simp only [Value.mutBorrow.sizeOf_spec] at hsize
            omega) hfrozen.2.2.2.2 rfl
      | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c =>
          simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
          exact ⟨hfrozen.1, hfrozen.2.2.1, hfrozen.2.2.2.2⟩
      | cyclicMutLoan vis ℓ Α_c α τ_f τs => exact hfrozen.elim
      | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c inner =>
          simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
          exact ⟨hfrozen.1, hfrozen.2.2.1, hfrozen.2.2.2.2.1⟩
      | virtualMutLoan α₀ α inner τ_f τs =>
          simp only [Value.toBC, BCValueAllFrozenDeep]
          exact ⟨hfrozen.2.1,
            latestFuture_allFrozenDeep hfrozen.2.2.2.1 hfrozen.2.2.2.2⟩
      | fakeMutLoan α inner =>
          simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
          refine ⟨hfrozen.1, ?_⟩
          exact ih (sizeOf inner) (by
            simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
            omega) hfrozen.2 rfl
      | shrLoan vis ℓ α inner =>
          have hf := ih (sizeOf inner) (by
            simp only [Value.shrLoan.sizeOf_spec] at hsize
            omega) hfrozen.2 rfl
          cases vis with
          | false => simpa only [Value.toBC] using hf
          | true =>
              simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
              exact ⟨hfrozen.1.resolve_left Bool.noConfusion, hf⟩
      | shrBorrow ℓ α₀ τ₀ α τ =>
          simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
          exact ⟨hfrozen.2.2.1, hfrozen.2.2.2⟩
      | deadShrBorrow α τ₀ τ =>
          simp only [Value.toBC, BCValueAllFrozenDeep, BC.LftVar.toFree?_monadLift]
          exact ⟨hfrozen.1, hfrozen.2.2⟩
      | box inner =>
          simp only [Value.toBC, BCValueAllFrozenDeep]
          exact ih (sizeOf inner) (by
            simp only [Value.box.sizeOf_spec] at hsize
            omega) hfrozen rfl
      | adt T index flag αs τs vs =>
          cases flag with
          | false =>
              obtain ⟨lfts, he, hlfts, htypes⟩ := hfrozen.2 rfl
              subst αs
              simp only [Value.toBC, BCValueAllFrozenDeep]
              refine ⟨fun α hα => ?_, htypes⟩
              simp only [List.bind_eq_flatMap, List.mem_flatMap, List.pure_def,
                List.mem_singleton] at hα
              obtain ⟨a, ha, rfl⟩ := hα
              have h := hlfts a ha
              cases a with
              | none => exact h
              | some a => exact h
          | true =>
              simp only [Value.toBC, BCValueAllFrozenDeep]
              intro image hmem
              obtain ⟨inner, hinnerMem, rfl⟩ := List.mem_map.mp hmem
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hinnerMem
              exact ih (sizeOf vs[i]) (by
                have hlt := Values.getElem_sizeOf_lt vs i hi
                simp only [Value.adt.sizeOf_spec] at hsize
                omega) (Values.Frozen.get hfrozen.1 i hi) rfl
      | bot inner τ => simp only [Value.toBC, BCValueAllFrozenDeep]

end BorrowCheck.LLBCA

end
