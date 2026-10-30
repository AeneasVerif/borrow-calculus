module

public import BorrowCheck.LLBCA.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.ExtSubtyping
public import BorrowCheck.BC.Proofs.ExtLiveLoan
public import BorrowCheck.BC.Proofs.ExtModeChange
public import BorrowCheck.BC.Proofs.ExtMonoGen
public import BorrowCheck.LLBCA.Proofs.Typing.HasType
public import BorrowCheck.LLBCA.Proofs.Typing.PinAlias
public import BorrowCheck.LLBCA.Proofs.LftCtx
public import BorrowCheck.LLBCA.Path
public import BorrowCheck.LLBCA.Proofs.Lifetime
public import BorrowCheck.BC.Proofs.Transitivity
public import BorrowCheck.LLBCA.Proofs.Frozen
public import BorrowCheck.BC.Proofs.LifetimeMaps
public import BorrowCheck.LLBCA.WellFormed
public import BorrowCheck.LLBCA.Proofs.FnPtrFresh
public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.BC.Proofs.SigRename
public import BorrowCheck.BC.Proofs.LftDrop
public import BorrowCheck.BC.Proofs.SigWellFormed
public import BorrowCheck.BC.Proofs.FreshBelowExtend
public import BorrowCheck.BC.Proofs.TransFree
public import BorrowCheck.BC.Proofs.FnPtrOpen
public import BorrowCheck.BC.Proofs.WeakenExcept
public import BorrowCheck.BC.Proofs.LftMorph
public import BorrowCheck.BC.Proofs.ReplaceDeadSubst
public import BorrowCheck.BC.Proofs.HR.LayoutMapAgree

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
theorem hiddenJustifyLive {Γ : BC.LftCtx} {Α : BC.LftSet} {α : Option Lifetime}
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
theorem hiddenJustify {Γ : BC.LftCtx} {Α : BC.LftSet} {allowDead : Bool}
    {α : Option Lifetime} (hmode : allowDead = true)
    (h : BC.LftDead Γ α ∨ ∃ γ ∈ Α, BC.LftLe Γ α γ) :
    (allowDead = true ∧ BC.LftDead Γ α) ∨
      ∃ γ ∈ Α, BC.LftLe Γ α γ ∧ ¬ BC.LftDead Γ γ := by
  rcases h with hd | hex
  · exact Or.inl ⟨hmode, hd⟩
  · exact (hiddenJustifyLive hex).imp (fun hd => ⟨hmode, hd⟩) id

theorem Values.AllValidLifetimes.get {Γ : BC.LftCtx} {vs : List Value}
    (h : Values.AllValidLifetimes Γ vs) (i : Nat)
    (hi : i < vs.length) :
    Value.AllValidLifetimes Γ vs[i] := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

private theorem Values.MutLoansLive.get {Γ : BC.LftCtx} {vs : List Value}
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
    (hwf : (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηr₁).WellFormed D Δ Γ Α allowDead)
    (hal : Value.AllValidLifetimes Γ
      (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηr₂)) :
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
  | some α => exact (hwf.2.1.not_live hal.1).elim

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
  | Α, .activatedResLoan _ _ _ _ _ v _, .loan :: P => Value.alphaAt Γ Α v P
  | Α, .ghost v _, .loan :: P => Value.alphaAt Γ Α v P
  | Α, .activatedResBorrow _ _ _ _ v, .loan :: P => Value.alphaAt Γ Α v P
  | _, .cyclicResLoan _ _ Α_c _ _ _ _ v, .loan :: P => Value.alphaAt Γ Α_c v P
  | Α, .shrLoan vis _ α v, .loan :: P =>
      Value.alphaAt Γ (if vis then insert α Α else Α) v P
  | Α, .tuple vs, .field i :: P =>
      match vs[i]? with
      | some v => Value.alphaAt Γ Α v P
      | none => Α
  | Α, .adt _ _ _ _ _ vs _, .field i :: P =>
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
theorem liveOpt_some_not_dead {Γ : BC.LftCtx} {α : Lifetime}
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
    hγ, hss, hw₀, hshape⟩ := h
  exact hwfn.toL

/-- The pinned initial visible type of a well-formed function pointer is a
    well-formed `shared-strict` extended subtype of its visible type. -/
theorem Value.WellFormed.fnPtr_pin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .sharedStrict τ_fn_0 τ_fn ∧
      BC.Value.WellFormedL D Δ.toBC τ_fn_0 ∧
      ∃ n C τs_0 τ'_0, τ_fn_0 = .fnPtr n C τs_0 τ'_0 := by
  obtain ⟨f_d, hf, hlen, n, C₀, τs_fn, τ', heq, hsig, hwfn, hwτ, hsym, hval, hmove, hforget,
    hγ, hss, hw₀, hshape⟩ := h
  exact ⟨hss, hw₀.toL, n, C₀, τs_fn, τ', heq⟩

/-- The pinned initial visible type of a well-formed function pointer is a
    well-formed (closed) BC type. -/
theorem Value.WellFormed.fnPtr_pin_wf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    BC.Value.WellFormed D Δ.toBC τ_fn_0 := by
  obtain ⟨f_d, hf, hlen, n, C₀, τs_fn, τ', heq, hsig, hwfn, hwτ, hsym, hval, hmove, hforget,
    hγ, hss, hw₀, hshape⟩ := h
  exact hw₀

/-- The visible type of a well-formed function pointer is a function-pointer
    type. -/
theorem Value.WellFormed.fnPtr_shape {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    ∃ n C τs' τ', τ_fn = .fnPtr n C τs' τ' := by
  obtain ⟨f_d, hf, hlen, n, C₀, τs_fn, τ', heq, hsig, hwfn, hwτ, hsym, hval, hmove, hforget,
    hγ, hss, hw₀, hshape⟩ := h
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
theorem endDead_self_of_valid {Γ : BC.LftCtx} {τ : BC.Value}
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

/-- Ending the dead lifetimes only depends on the dead lifetimes of the context. -/
theorem endDead_congr {Γ Γ' : BC.LftCtx} (h : ∀ a, BC.LftDead Γ a ↔ BC.LftDead Γ' a)
    (τ : BC.Value) : τ.endDeadLifetimes Γ = τ.endDeadLifetimes Γ' := by
  simp only [BC.Value.endDeadLifetimes, h]

/-- `replace_dead` only depends on the dead lifetimes of the context. -/
theorem replaceDead_congr {Γ Γ' : BC.LftCtx} {γ : Lifetime}
    (h : ∀ a, BC.LftDead Γ a ↔ BC.LftDead Γ' a) (τ : BC.Value) :
    BC.Value.replaceDead Γ γ τ = BC.Value.replaceDead Γ' γ τ := by
  have hs : Γ.substDead γ = Γ'.substDead γ :=
    funext fun a => by simp only [BC.LftCtx.substDead, h a]
  simp only [BC.Value.replaceDead, hs]

/-- `Value.mapOptLifetimesNoLayout` on a list only depends on the non-layout lifetimes. -/
theorem mapOptNoLayouts_congr_lifetimes {f g : Option Lifetime → Option Lifetime}
    {τs : List BC.Value}
    (ih : ∀ τ ∈ τs, (∀ x ∈ τ.lifetimes, f (some x) = g (some x)) →
      τ.mapOptLifetimesNoLayout f = τ.mapOptLifetimesNoLayout g)
    (h : ∀ x ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅, f (some x) = g (some x)) :
    τs.map (BC.Value.mapOptLifetimesNoLayout f) = τs.map (BC.Value.mapOptLifetimesNoLayout g) :=
  List.map_congr_left (fun τ hτ =>
    ih τ hτ (fun x hx => h x (BC.Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨τ, hτ, hx⟩))))

/-- `Value.mapOptLifetimesNoLayout` only depends on the non-layout lifetimes of the
    value (`Value.lifetimes`). -/
theorem mapOptNoLayout_congr_lifetimes {f g : Option Lifetime → Option Lifetime}
    (h0 : f none = g none) :
    ∀ τ : BC.Value, (∀ x ∈ τ.lifetimes, f (some x) = g (some x)) →
      τ.mapOptLifetimesNoLayout f = τ.mapOptLifetimesNoLayout g := by
  intro τ
  induction τ using BC.Value.induct with
  | lit => intro; simp only [BC.Value.mapOptLifetimesNoLayout]
  | var => intro; simp only [BC.Value.mapOptLifetimesNoLayout]
  | symbolic => intro; simp only [BC.Value.mapOptLifetimesNoLayout]
  | tuple τs ih =>
      intro h
      simp only [BC.Value.lifetimes] at h
      simp only [BC.Value.mapOptLifetimesNoLayout, mapOptNoLayouts_congr_lifetimes ih h]
  | mutBorrow α p c ihp ihc =>
      intro h
      simp only [BC.Value.lifetimes, Finset.mem_union] at h
      simp only [BC.Value.mapOptLifetimesNoLayout,
        BC.LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl (Or.inl hx))),
        ihp (fun x hx => h x (Or.inl (Or.inr hx))), ihc (fun x hx => h x (Or.inr hx))]
  | shrBorrow α τ ih =>
      intro h
      simp only [BC.Value.lifetimes, Finset.mem_union] at h
      simp only [BC.Value.mapOptLifetimesNoLayout,
        BC.LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl hx)),
        ih (fun x hx => h x (Or.inr hx))]
  | mutLoan α τ ih =>
      intro h
      simp only [BC.Value.lifetimes, Finset.mem_union] at h
      simp only [BC.Value.mapOptLifetimesNoLayout,
        BC.LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl hx)),
        ih (fun x hx => h x (Or.inr hx))]
  | shrLoan α τ ih =>
      intro h
      simp only [BC.Value.lifetimes, Finset.mem_union] at h
      simp only [BC.Value.mapOptLifetimesNoLayout,
        BC.LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl hx)),
        ih (fun x hx => h x (Or.inr hx))]
  | resLoan α p c β fr ihp ihc ihf =>
      intro h
      simp only [BC.Value.lifetimes, Finset.mem_union] at h
      simp only [BC.Value.mapOptLifetimesNoLayout,
        BC.LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl (Or.inl (Or.inl (Or.inl hx))))),
        ihp (fun x hx => h x (Or.inl (Or.inl (Or.inl (Or.inr hx))))),
        ihc (fun x hx => h x (Or.inl (Or.inl (Or.inr hx)))),
        BC.LftVar.mapFree_congr h0 β (fun x hx => h x (Or.inl (Or.inr hx))),
        ihf (fun x hx => h x (Or.inr hx))]
  | resBorrow α p β fr ihp ihf =>
      intro h
      simp only [BC.Value.lifetimes, Finset.mem_union] at h
      simp only [BC.Value.mapOptLifetimesNoLayout,
        BC.LftVar.mapFree_congr h0 α (fun x hx => h x (Or.inl (Or.inl (Or.inl hx)))),
        ihp (fun x hx => h x (Or.inl (Or.inl (Or.inr hx)))),
        BC.LftVar.mapFree_congr h0 β (fun x hx => h x (Or.inl (Or.inr hx))),
        ihf (fun x hx => h x (Or.inr hx))]
  | box τ ih =>
      intro h
      simp only [BC.Value.lifetimes] at h
      simp only [BC.Value.mapOptLifetimesNoLayout, ih h]
  | bot τ ih =>
      intro _
      simp only [BC.Value.mapOptLifetimesNoLayout]
  | adt T αs τs ih =>
      intro h
      simp only [BC.Value.lifetimes, Finset.mem_union] at h
      have hα : αs.map (BC.LftVar.mapFree f) = αs.map (BC.LftVar.mapFree g) := by
        refine List.map_congr_left (fun α hα => BC.LftVar.mapFree_congr h0 α (fun x hx => ?_))
        refine h x (Or.inl ?_)
        simp only [BC.LftVar.freeLifetimes, List.mem_toFinset] at hx
        simp only [List.mem_toFinset, List.mem_flatMap]
        exact ⟨α, hα, hx⟩
      simp only [BC.Value.mapOptLifetimesNoLayout, hα,
        mapOptNoLayouts_congr_lifetimes ih (fun x hx => h x (Or.inr hx))]
  | cons T n τs υs ihτ ihυ =>
      intro h
      simp only [BC.Value.lifetimes] at h
      simp only [BC.Value.mapOptLifetimesNoLayout, mapOptNoLayouts_congr_lifetimes ihυ h]
  | fnPtr n C τs τ ihs ih =>
      intro h
      simp only [BC.Value.lifetimes, Finset.mem_union] at h
      simp only [BC.Value.mapOptLifetimesNoLayout,
        BC.LftVarConstraint.mapFree_congr h0 C (fun x hx => h x (Or.inl (Or.inl hx))),
        mapOptNoLayouts_congr_lifetimes ihs (fun x hx => h x (Or.inl (Or.inr hx))),
        ih (fun x hx => h x (Or.inr hx))]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [BC.Value.lifetimes, Finset.mem_union] at h
      simp only [BC.Value.mapOptLifetimesNoLayout, ih₀ (fun x hx => h x (Or.inl hx)),
        ih₁ (fun x hx => h x (Or.inr hx))]

/-- Ending the dead lifetimes only depends on the deadness of the non-layout
    lifetimes of the value. -/
theorem endDead_congr_lifetimes {Γ Γ' : BC.LftCtx} {τ : BC.Value}
    (h : ∀ x ∈ τ.lifetimes, BC.LftDead Γ (some x) ↔ BC.LftDead Γ' (some x)) :
    τ.endDeadLifetimes Γ = τ.endDeadLifetimes Γ' := by
  refine mapOptNoLayout_congr_lifetimes (by simp) τ (fun x hx => ?_)
  simp only [h x hx]

/-- `replace_dead` only depends on the deadness of the lifetimes of the type. -/
theorem replaceDead_congr_lifetimes {Γ Γ' : BC.LftCtx} {γ : Lifetime} {τ : BC.Value}
    (h : ∀ x ∈ τ.allLifetimes, BC.LftDead Γ (some x) ↔ BC.LftDead Γ' (some x)) :
    BC.Value.replaceDead Γ γ τ = BC.Value.replaceDead Γ' γ τ := by
  refine BC.Value.mapOptLifetimes_congr ?_ τ (fun x hx => ?_)
  · simp only [BC.LftCtx.substDead, if_pos BC.LftDead.empty]
  · simp only [BC.LftCtx.substDead, h x hx]

/-- **Re-choosing the opened lifetimes of the `γ`-clause** of the function-pointer
    invariant: the `replace_dead` instance of the type argument in the extension and
    its forget clause do not depend on the choice of the opened lifetimes. -/
theorem gammaClause_rechoose {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {γ : Lifetime}
    {n : Nat} {C : List BC.LftVarConstraint} {X : Finset Lifetime} (Z : Finset Lifetime)
    {τ τ' : BC.Value} {βs : List Lifetime} {P : Prop}
    (hτ'X : ∀ x ∈ τ'.allLifetimes, x ∈ X)
    (hCX : ∀ x ∈ BC.LftVarConstraint.lifetimes C, x ∈ X)
    (hfr : BC.Fresh n βs (Γ.lifetimes ∪ {γ} ∪ X))
    (hinst : τ' = BC.Value.replaceDead
      (Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C)) γ τ)
    (hF : P → BC.Forgettable D Δ
      ((Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C)).freshBelow γ) ∅ false τ') :
    ∃ βs', BC.Fresh n βs' (Γ.lifetimes ∪ {γ} ∪ X ∪ Z) ∧
      τ' = BC.Value.replaceDead
        (Γ.extend βs' (BC.LftVarConstraint.openFree (βs'.map some) C)) γ τ ∧
      (P → BC.Forgettable D Δ
        ((Γ.extend βs' (BC.LftVarConstraint.openFree (βs'.map some) C)).freshBelow γ)
          ∅ false τ') := by
  obtain ⟨βs', ρ, hfr', hmap, hfix, -, hfixo⟩ :=
    BC.Fresh.exists_swap (Y := Γ.lifetimes ∪ {γ} ∪ X ∪ Z ∪ τ.allLifetimes) hfr
  have hfixΓ : ∀ x ∈ Γ.lifetimes, ρ x = x := fun x hx =>
    hfix x (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  have hfixγ : ρ γ = γ :=
    hfix γ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self γ)))
  have hfixX : ∀ x ∈ X, ρ x = x := fun x hx => hfix x (Finset.mem_union_right _ hx)
  have hE : BC.LftCtx.substLifetimes ρ
      (Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C)) =
      Γ.extend βs' (BC.LftVarConstraint.openFree (βs'.map some) C) := by
    rw [BC.LftCtx.extend_substLifetimesR, BC.LftVarConstraint.substLifetimes_openFree, hmap,
      BC.LftVarConstraint.substLifetimes_eq_self (fun x hx => hfixX x (hCX x hx)),
      show BC.LftCtx.substLifetimes ρ Γ = Γ from BC.LftCtx.substLifetimes_eq_self ρ hfixΓ]
  have hβ'τ : ∀ x ∈ τ.allLifetimes, x ∉ βs' := fun x hx hm =>
    hfr'.not_mem hm (Finset.mem_union_right _ hx)
  refine ⟨βs', hfr'.mono (fun x hx => Finset.mem_union_left _ hx), ?_, fun hP => ?_⟩
  · rw [hinst]
    refine replaceDead_congr_lifetimes (fun x hx => ?_)
    by_cases hxβ : x ∈ βs
    · -- an opened lifetime of the source is dead on both sides
      have hxΓ : x ∉ Γ.live := fun hl => hfr.not_mem hxβ (Finset.mem_union_left _
        (Finset.mem_union_left _ ((BC.LftCtx.mem_lifetimes_iff_live Γ).mpr hl)))
      have hdE : BC.LftDead (Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C))
          (some x) := by
        by_contra hnd
        exact hfr.not_mem hxβ (Finset.mem_union_right _
          (hτ'X x (hinst ▸ BC.mem_allLifetimes_replaceDead hx hnd)))
      have hdE' : BC.LftDead (Γ.extend βs' (BC.LftVarConstraint.openFree (βs'.map some) C))
          (some x) := BC.LftDead.some_iff.mpr (fun hl =>
            (BC.LftCtx.mem_extend_live hl).elim hxΓ (fun h => hβ'τ x hx h))
      exact ⟨fun _ => hdE', fun _ => hdE⟩
    · have hx : ρ x = x := hfixo x hxβ (hβ'τ x hx)
      rw [← hE]
      simp only [BC.LftDead.some_iff, BC.LftLive, BC.LftCtx.substLifetimes_live',
        Finset.mem_image]
      constructor
      · rintro hn ⟨y, hy, hyx⟩
        rw [← hx] at hyx
        exact hn (ρ.injective hyx ▸ hy)
      · intro hn hl
        exact hn ⟨x, hl, hx⟩
  · have hρ := BC.Forgettable.substLifetimesR ρ (hF hP)
    rw [BC.LftCtx.substLifetimes_freshBelow_comm, hE, hfixγ,
      BC.Value.substLifetimes_eq_self (fun x hx => hfixX x (hτ'X x hx)), Finset.image_empty] at hρ
    exact hρ

/-- Ending the dead lifetimes of the type arguments of a function pointer whose
    lifetimes are valid changes nothing (layout annotations are left alone). -/
theorem fnPtrArgs_endDead_self {Γ : BC.LftCtx} {τs : List BC.Value}
    (h : ∀ τ ∈ τs, τ.AllValidLifetimes Γ) :
    τs.map (BC.Value.endDeadLifetimes Γ) = τs :=
  (List.map_congr_left (fun τ hτ => endDead_self_of_valid (h τ hτ))).trans (List.map_id _)

/-- The signature condition of the function-pointer well-formedness
    (`doc/Proofs/llbca.typ`, "Function pointers"): the visible type `τ_fn` binds
    `n` lifetimes and is a shared supertype of the signature of `f_d` at some
    lifetime arguments `κ^?⃗`, the fresh lifetimes `β⃗` being bound by `τ_fn`, and
    the signature has valid lifetimes — in the permissive mode, once the dead lifetimes
    of its arguments are replaced by `∅`. -/
def FnPtrSig (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (allowDead : Bool)
    (f_d : BC.FunDecl) (τs : List BC.Value) (τ_fn : BC.Value) : Prop :=
  ∃ n C₀ τs_fn τ', τ_fn = .fnPtr n C₀ τs_fn τ' ∧
    ∃ (βs : List BC.Lifetime) (κs : List (Option BC.Lifetime)),
      BC.Fresh n βs (Γ.lifetimes ∪ BC.Values.allLifetimes τs) ∧
      κs.length = f_d.lifetimes.length ∧
      BC.SharedSubtype D Δ.toBC Γ (f_d.sig βs κs τs) τ_fn ∧
      (f_d.sig βs (if allowDead then κs.map Γ.endLft else κs)
        (if allowDead then τs.map (BC.Value.endDeadLifetimes Γ) else τs)).AllValidLifetimes Γ

/-- In the strict mode no lifetime dies, so a lifetime live in `Γ` is live in `Γ'`. -/
theorem live_of_deadBack {Γ Γ' : BC.LftCtx}
    (hDeadBack : ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α) :
    ∀ a, BC.LftLive Γ a → BC.LftLive Γ' a := by
  intro a ha
  by_contra hn
  exact BC.LftDead.some_iff.mp (hDeadBack _ (BC.LftDead.some_iff.mpr hn)) ha

/-- Ending the dead lifetimes keeps live lifetimes and drops the others. -/
theorem endLft_lftOptDrop (Γ : BC.LftCtx) (o : Option Lifetime) :
    BC.LftOptDrop (BC.LftLive Γ) o (Γ.endLft o) := by
  by_cases hd : BC.LftDead Γ o
  · exact Or.inl (if_pos hd)
  · refine Or.inr ⟨if_neg hd, fun x hx => ?_⟩
    rw [show Γ.endLft o = o from if_neg hd] at hx
    subst hx
    exact by_contra fun hn => hd (BC.LftDead.some_iff.mpr hn)

/-- Ending once more in a weaker context drops lifetimes. -/
theorem endLft_lftOptDrop_of_le {Γ Γ' : BC.LftCtx} (hle : BC.Ctx.Le Γ Γ') (o : Option Lifetime) :
    BC.LftOptDrop (BC.LftLive Γ') (Γ.endLft o) (Γ'.endLft o) := by
  by_cases hd : BC.LftDead Γ o
  · exact Or.inl (if_pos (hle.lftDead hd))
  · rw [show Γ.endLft o = o from if_neg hd]
    exact endLft_lftOptDrop Γ' o

/-- Ending the dead lifetimes of a type, then those dead in a weaker context,
    drops lifetimes. -/
theorem endDead_lftDrop_of_le {Γ Γ' : BC.LftCtx} (hle : BC.Ctx.Le Γ Γ') (τ : BC.Value) :
    BC.Value.LftDrop (BC.LftLive Γ') (τ.endDeadLifetimes Γ) (τ.endDeadLifetimes Γ') :=
  BC.Value.lftDrop_mapOptNoLayout (fun o => endLft_lftOptDrop_of_le hle o) τ

/-- Ending the dead lifetimes of a type keeps only live lifetimes. -/
theorem endDead_lftDrop_self (Γ : BC.LftCtx) (τ : BC.Value) :
    BC.Value.LftDrop (BC.LftLive Γ) (τ.endDeadLifetimes Γ) (τ.endDeadLifetimes Γ) :=
  endDead_lftDrop_of_le (BC.Ctx.Le.refl Γ) τ

/-- Ending the dead lifetimes of a type drops lifetimes, keeping live ones. -/
theorem self_lftDrop_endDead (Γ : BC.LftCtx) (τ : BC.Value) :
    BC.Value.LftDrop (BC.LftLive Γ) τ (τ.endDeadLifetimes Γ) := by
  have h := BC.Value.lftDrop_mapOptNoLayout (P := BC.LftLive Γ) (g := fun α => α)
    (g' := Γ.endLft) (fun o => endLft_lftOptDrop Γ o) τ
  rwa [BC.Value.mapOptLifetimesNoLayout_id] at h

/-- Ending introduces no lifetime. -/
theorem not_mem_allLifetimes_endDead {Γ : BC.LftCtx} {x : Lifetime} {τ : BC.Value}
    (h : x ∉ τ.allLifetimes) : x ∉ (τ.endDeadLifetimes Γ).allLifetimes :=
  BC.Value.not_mem_allLifetimes_mapOptNoLayout (fun o ho => by
    by_cases hd : BC.LftDead Γ o
    · rw [if_pos hd] at ho; cases ho
    · rwa [if_neg hd] at ho) τ h

/-- In the permissive mode the validity part of the signature condition holds for
    any lifetime arguments and closed type arguments, the bound lifetimes `β⃗` being
    fresh: ending makes every lifetime argument `∅` or live. -/
theorem FnPtrSig.permissive_allValid {D : BC.DeclCtx} (hD : D.WellFormed) {f : String}
    {f_d : BC.FunDecl} (hf : D.HasFunDecl f f_d) {Γ : BC.LftCtx} {βs : List BC.Lifetime}
    (hβ : BC.Fresh βs.length βs Γ.lifetimes) (κs : List (Option BC.Lifetime))
    {τs : List BC.Value} (hτc : ∀ τ ∈ τs, τ.Closed) :
    (f_d.sig βs (κs.map Γ.endLft) (τs.map (BC.Value.endDeadLifetimes Γ))).AllValidLifetimes
      Γ := by
  refine BC.FunDecl.sig_allValid hD hf hβ (fun κ hκ => ?_) (fun τ hτ => ?_) (fun τ hτ => ?_)
  · obtain ⟨κ₀, -, rfl⟩ := List.mem_map.mp hκ
    by_cases hd : BC.LftDead Γ κ₀
    · rw [show Γ.endLft κ₀ = none from if_pos hd]; trivial
    · rw [show Γ.endLft κ₀ = κ₀ from if_neg hd]
      rcases κ₀ with _ | a
      · trivial
      · exact BC.LftLive.addLives_iff.mpr
          (Or.inl (by_contra fun hn => hd (BC.LftDead.some_iff.mpr hn)))
  · obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact BC.Value.AllValidLifetimes.endDead (fun _ _ h => h)
      (BC.Value.allValid_own (hτc τ₀ hτ₀))
  · obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact BC.Value.LC_mapOptLifetimesNoLayout _ τ₀ (hτc τ₀ hτ₀)

/-- The signature condition of the strict mode gives that of the permissive mode,
    for closed type arguments (`FnPtrSig.permissive_allValid`). -/
theorem FnPtrSig.toPermissive {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {f : String} {f_d : BC.FunDecl} (hf : D.HasFunDecl f f_d)
    {τs : List BC.Value} {τ_fn : BC.Value}
    (hτc : ∀ τ ∈ τs, τ.Closed)
    (h : FnPtrSig D Δ Γ false f_d τs τ_fn) : FnPtrSig D Δ Γ true f_d τs τ_fn := by
  obtain ⟨n, C, τs_fn, τ', hτ, βs, κs, hfr, hlen, hs, -⟩ := h
  have hβ : BC.Fresh βs.length βs Γ.lifetimes :=
    (hfr.mono Finset.subset_union_left).1 ▸ hfr.mono Finset.subset_union_left
  exact ⟨n, C, τs_fn, τ', hτ, βs, κs, hfr, hlen, hs,
    FnPtrSig.permissive_allValid hD hf hβ κs hτc⟩

/-- The signature condition is monotone in the context; in the strict mode no
    lifetime may die (`hDeadBack`). The lifetimes bound by the signature are
    chosen afresh for the weaker context (`FunDecl.sig_rename_fresh`). -/
theorem FnPtrSig.mono {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {allowDead : Bool} {f : String} {f_d : BC.FunDecl} (hf : D.HasFunDecl f f_d)
    {τs : List BC.Value} {τ_fn : BC.Value} (hτc : ∀ τ ∈ τs, τ.Closed)
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hDeadBack : allowDead = false →
      ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α)
    (h : FnPtrSig D Δ Γ allowDead f_d τs τ_fn) : FnPtrSig D Δ Γ' allowDead f_d τs τ_fn := by
  obtain ⟨n, C, τs_fn, τ', hτ, βs, κs, hfr, hlen, hs, hv⟩ := h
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
      simp only [Bool.false_eq_true, if_false] at hv ⊢
      rw [hsig]
      exact hv.mono (live_of_deadBack (hDeadBack rfl))
  | true =>
      simp only [if_true]
      have hfrΓ := hfr'.mono (Finset.subset_union_left.trans Finset.subset_union_left)
      exact FnPtrSig.permissive_allValid hD hf (hfrΓ.1 ▸ hfrΓ) _ hτc

/-- The forget clause of a type argument of a function pointer: it is forgettable
    assuming the constraints `C₀` of the pointer, opened at lifetimes fresh for
    `Γ` and for the lifetimes `X`. -/
def FnPtrForget (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (n : Nat)
    (C₀ : List BC.LftVarConstraint) (X : Finset BC.Lifetime) (τ : BC.Value) : Prop :=
  ∃ βs' : List BC.Lifetime, BC.Fresh n βs' (Γ.lifetimes ∪ X) ∧
    BC.Forgettable D Δ.toBC (Γ.extend βs' (BC.LftVarConstraint.openFree (βs'.map some) C₀))
      ∅ false τ

/-- The forget clause survives context weakening. -/
theorem FnPtrForget.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {n : Nat}
    {C₀ : List BC.LftVarConstraint} {X : Finset BC.Lifetime} {τ : BC.Value}
    (hle : BC.Ctx.Le Γ Γ') (hτX : ∀ x ∈ τ.allLifetimes, x ∈ X)
    (hCX : ∀ x ∈ BC.LftVarConstraint.lifetimes C₀, x ∈ X)
    (h : FnPtrForget D Δ Γ n C₀ X τ) : FnPtrForget D Δ Γ' n C₀ X τ := by
  obtain ⟨βs, hfr, hF⟩ := h
  exact BC.Forgettable.extend_ctxLe hle hτX hCX hfr hF

/-- The conditions marked (*) of the function-pointer well-formedness on the
    type arguments `τs`, for a given type instantiation, the pinned initial
    visible type being `τ_fn_0`. -/
def FnPtrStar (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (f_d : BC.FunDecl)
    (τ_fn_0 : BC.Value) (τs : List BC.Value) : Prop :=
  (∀ τ_j ∈ τs, τ_j.AllValidLifetimes Γ) ∧
  ∀ n C₀ τs_fn τ', τ_fn_0 = .fnPtr n C₀ τs_fn τ' →
    ∀ γ, Γ.fresh γ → ∀ j τ_j, τs[j]? = some τ_j →
      ∃ (βs' : List BC.Lifetime) (τ'_j : BC.Value),
        BC.Fresh n βs'
          (Γ.lifetimes ∪ {γ} ∪ τ_fn_0.allLifetimes ∪ τ'_j.allLifetimes) ∧
        τ'_j = BC.Value.replaceDead
          (Γ.extend βs' (BC.LftVarConstraint.openFree (βs'.map some) C₀)) γ τ_j ∧
        BC.Value.WellFormed D Δ.toBC τ'_j ∧
        (f_d.moveClause j = true → τ'_j.isMoveable D Δ.toBC) ∧
        (f_d.forgetClause j = true →
          BC.Forgettable D Δ.toBC
            ((Γ.extend βs' (BC.LftVarConstraint.openFree (βs'.map some) C₀)).freshBelow γ)
            ∅ false τ'_j)

/-- For valid instantiations the mode of the (*) conditions is irrelevant. -/
theorem FnPtrStar.ofValid {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {allowDead : Bool}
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
  obtain ⟨f_d', hf', -, n, C₀, τs_fn, τ', heq, -, -, -, -, hvalid, -, -, hfresh, -⟩ := h
  have he : f_d' = f_d := Option.some.inj (hf'.symm.trans hf)
  subst he
  refine ⟨hvalid, fun n' C' τs' τ'' heq' => ?_⟩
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
    (hpin : BC.ExtSubtype D Δ.toBC (.ext Γ') ∅ .sharedStrict τ_fn_0 τ_fn) :
    (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ' Α' allowDead' := by
  have hforget₀ := @Value.WellFormed.fnPtr_forget _ _ _ _ _ _ _ _ _ _ hf h
  obtain ⟨f_d', hf', hlτ, n, C₀, τs_fn, τ', heq, -, hwτ, hwfs, hsym, -, hmove, -, -, -, hw₀,
    hshape⟩ := h
  have he : f_d' = f_d := Option.some.inj (hf'.symm.trans hf)
  subst he
  obtain ⟨n', C', τs', τ'', heq', hsigP⟩ := hsig
  rw [heq] at heq'
  injection heq' with hn hC
  subst hn; subst hC
  obtain ⟨hvalid, hfresh⟩ := hstar
  refine ⟨f_d', hf', hlτ, n, C₀, τs_fn, τ', heq, hsigP, hwτ, hwfs, hsym, hvalid, hmove,
    fun j τ_j hj hc => ?_, hfresh n C₀ τs_fn τ' heq, hpin, hw₀, hshape⟩
  obtain ⟨βs, hfr, hF⟩ := hforget n C₀ τs_fn τ' heq j τ_j hj (hforget₀ heq j τ_j hj hc)
  exact ⟨βs, by rwa [Finset.union_assoc], hF⟩

/-- **Valid signature arguments.** For type arguments and a pinned type with valid
    lifetimes, the signature condition (of either mode) has a strict witness whose
    lifetime arguments are valid, the bound lifetimes `β⃗` being live: it keeps `β⃗` and
    ends the other dead arguments. It is the ending of the original instantiation
    (hence still a shared subtype of `τ_fn,0`, whose lifetimes are valid). -/
theorem FnPtrSig.validArgs {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {allowDead : Bool} {f : String} {f_d : BC.FunDecl} {τs : List BC.Value}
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
        (f_d.sig βs κs τs).AllValidLifetimes Γ ∧
        ∀ κ ∈ κs, BC.LftLiveOpt (Γ.addLives βs) κ := by
  obtain ⟨n, C₀, τs_fn, τ', heq, βs, κs, hfr, hlenκ, hsub, -⟩ := h
  have hτc : ∀ τ ∈ τs, τ.Closed := fun τ hτ => (hwfs τ hτ).closed
  have hβ : BC.Fresh βs.length βs Γ.lifetimes :=
    (hfr.mono Finset.subset_union_left).1 ▸ hfr.mono Finset.subset_union_left
  have hwsig := BC.FunDecl.sig_wellFormedLayout hD hf (Δ := Δ.toBC) βs κs hlτ (fun τ hτ => (hwfs τ hτ).toLayout)
  have hlτ' : f_d.binders.typeVars.length = τs.length := by
    simp [BC.FunDecl.binders, hlτ]
  have hend := BC.FunDecl.sig_endLifetimes hD hf hβ (κs := κs)
    (hok := ⟨hD, hlτ', hlτ', fun v hv => (hwfs v hv).toL,
      fun v hv => (hwfs v hv).toL, rfl, hτc, hτc⟩) hwfs rfl
    (fun j hj => BC.Value.EndLifetimes.refl_of_noLifetime hD
      (((hτs _ (List.getElem_mem hj)).mono fun a ha =>
        BC.LftLive.addLives_iff.mpr (Or.inl ha)).noLifetimeFor) (hwfs _ (List.getElem_mem hj)))
  have hκ' : ∀ κ ∈ BC.endLftArgs (Γ.addLives βs) κs, BC.LftLiveOpt (Γ.addLives βs) κ := by
    intro κ hκ
    obtain ⟨κ₀, -, rfl⟩ := List.mem_map.mp hκ
    exact BC.LftCtx.liveOpt_endLft _ _
  refine ⟨n, C₀, τs_fn, τ', heq, βs, BC.endLftArgs (Γ.addLives βs) κs, hfr,
    by simp [BC.endLftArgs, hlenκ], ?_, BC.FunDecl.sig_allValid hD hf hβ hκ' hτs hτc, hκ'⟩
  exact BC.SharedSubtype.endLifetimesRec hD (BC.EndCtx.refl Γ) hsub hwsig.toL hend
    (BC.Value.EndLifetimes.refl_of_noLifetime hD hv₀.noLifetimeFor hw₀)
    (hwsig.closed _) hw₀.closed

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
  obtain ⟨f_d', hf', hlτ, -, -, -, -, -, -, -, hwfs, -, -, -, -, -, -, hwτ, -⟩ := id h
  obtain rfl : f_d' = f_d := Option.some.inj (hf'.symm.trans hf)
  obtain ⟨n, C₀, τs_fn, τ', heq, βs, κs, hfr, hlenκ, hsub, hvs, -⟩ :=
    (h.fnPtr_sig0 hf).validArgs hD hf hlτ hwfs hτs hwτ hall.2.2
  exact ⟨n, C₀, τs_fn, τ', heq, βs, κs, hfr, hlenκ, hsub, hvs⟩

/-- A well-formed function pointer may be re-annotated with any well-formed
    type satisfying the signature condition. -/
theorem Value.WellFormed.fnPtr_retype {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ'_fn τ_fn_0 : BC.Value} {f_d : BC.FunDecl}
    (_hf : D.HasFunDecl f f_d)
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead)
    (hwτ : BC.Value.WellFormed D Δ.toBC τ'_fn)
    (hpin : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .sharedStrict τ_fn_0 τ'_fn)
    (hshape : ∃ n C τs' τ', τ'_fn = .fnPtr n C τs' τ') :
    (Value.fnPtr f τs τ'_fn τ_fn_0).WellFormed D Δ Γ Α allowDead := by
  obtain ⟨f_d', hf', hlτ, n, C₀, τs_fn, τ', heq, hsig, -, hwfs, hsym, hvalid, hmove, hforget,
    hfresh, -, hw₀, -⟩ := h
  exact ⟨f_d', hf', hlτ, n, C₀, τs_fn, τ', heq, hsig, hwτ, hwfs, hsym, hvalid, hmove, hforget,
    hfresh, hpin, hw₀, hshape⟩

/-- The visible type of a well-formed function pointer is one of its shared
    views (`SharedSubtype-FnPtr` at the witness of the invariant). -/
theorem Value.WellFormed.fnPtr_selfView {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value} {m : BC.ExtSubtypeMode} (hm : m.IsShared)
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    SharedSubtypeVT D Δ Γ m (.fnPtr f τs τ_fn τ_fn_0) τ_fn := by
  have hpin := h.fnPtr_pin.1
  obtain ⟨n, C, τs', τ', hτ⟩ := h.fnPtr_shape
  exact .fnPtr (n := n) (C' := C) (τs' := τs') (τ'_out := τ') rfl hτ
    (BC.ExtSubtype.strict_to_shared hm hpin)


/-- A function pointer that is well formed in either mode is well formed in the
    permissive mode. -/
theorem Value.WellFormed.fnPtr_toPermissive {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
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
      obtain ⟨-, -, -, -, -, -, -, -, -, -, hwfs, -⟩ := id h
      exact (h.fnPtr_sig0 hf).toPermissive hD hf fun τ hτ => (hwfs τ hτ).closed

/-- **The permissive mode is weaker.** `allowDead` occurs only positively — it
    guards the deadness disjunct of the hidden shared loan's justification, and
    nowhere else — so strict well-formedness implies permissive
    well-formedness. This is the step `Reorg-EndLifetimes` takes on entry, when
    it moves from the simulation invariant to `Env.ReorgInvariant`. -/
theorem Value.WellFormed.mono_allowDead {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {v : Value} (h : v.WellFormed D Δ Γ Α false)
    (hD : D.WellFormed := by assumption) :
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
        | fnPtr _ _ _ _ => exact hwf.fnPtr_toPermissive hD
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
        | ghost w ηs =>
            exact ih (v := w) hwf (by simp only [Value.ghost.sizeOf_spec] at hsize; omega)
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
theorem Values.WellFormed.mono_allowDead {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx}
    {Α : BC.LftSet} {vs : List Value}
    (h : Values.WellFormed D Δ Γ Α vs false) (hD : D.WellFormed := by assumption) :
    Values.WellFormed D Δ Γ Α vs true := by
  induction vs with
  | nil => trivial
  | cons w ws ih => exact ⟨h.1.mono_allowDead hD, ih h.2⟩

/-- `Value.WellFormed.mono_allowDead` with the source mode left open: the
    permissive mode is implied by *either* mode. -/
theorem Value.WellFormed.to_allowDead {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ Α allowDead) (hD : D.WellFormed := by assumption) :
    v.WellFormed D Δ Γ Α true := by
  cases allowDead with
  | false => exact h.mono_allowDead hD
  | true => exact h

/-- The list counterpart of `Value.WellFormed.to_allowDead`. -/
theorem Values.WellFormed.to_allowDead {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (h : Values.WellFormed D Δ Γ Α vs allowDead) (hD : D.WellFormed := by assumption) :
    Values.WellFormed D Δ Γ Α vs true := by
  cases allowDead with
  | false => exact h.mono_allowDead hD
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
  | ghost hv hP _ ih =>
      subst hv; subst hP
      simpa only [Value.alphaAt] using ih hwf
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
    (hread : Read v P r) (hD : D.WellFormed := by assumption) :
    r.WellFormed D Δ Γ (Value.alphaAt Γ Α v P) true :=
  Value.WellFormed.read_at_true hwf.to_allowDead hread

/-- Every value reachable inside a well-formed value is well-formed.

    Only the existence of a set is claimed, which is everything the
    index-insensitive consequences of well-formedness need; consumers that must
    *name* the index use `Value.WellFormed.read_at` instead. -/
theorem Value.WellFormed.read {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool}
    {v r : Value} {P : PathElems} (hwf : v.WellFormed D Δ Γ Α allowDead)
    (hread : Read v P r) (hD : D.WellFormed := by assumption) :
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
  | resLoan hv hP _ ih | activatedResLoan hv hP _ ih | ghost hv hP _ ih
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
theorem Values.Frozen.get {Γ : BC.LftCtx} {vs : List Value}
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
theorem Value.Frozen.read {Γ : BC.LftCtx} {v r : Value} {P : PathElems}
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
  | ghost hv _ _ ih =>
      subst hv
      exact ih hfrozen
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
    {π : Path} {v : Value} (hread : EnvRead Ω π v) (hD : D.WellFormed := by assumption) :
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


theorem Value.AllValidLifetimes.read {Γ : BC.LftCtx} {w r : Value}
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
  | ghost hv _ _ ih =>
      subst hv
      exact ih hal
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
  | @fieldAdt v v' child T n cons αs? τs vs ηs i projs tail he0 hlookup hprojs hread ih =>
      subst he0
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      subst hget
      cases αs? with
      | none => exact ih (Values.AllValidLifetimes.get hal.1 _ hi)
      | some αs => exact ih (Values.AllValidLifetimes.get hal.2.2.1 _ hi)

/-- Future-view sequences are preserved by lifetime-context weakening. -/
theorem subtypeSequence.mono {Δ : TyVarCtx} {Γ Γ' : BC.ExtLftCtx} {Α : BC.LftSet}
    {τ_f : BC.Value}
    {τs : List BC.Value} (hD : D.WellFormed) (hΓΓ' : BC.Ctx.Le Γ.ctx Γ'.ctx)
    (hF : Γ.forbidden = ∅) (hF' : Γ'.forbidden = ∅) (hw : BC.Value.WellFormed D Δ.toBC τ_f)
    (h : subtypeSequence D Δ Γ Α τ_f τs) :
    subtypeSequence D Δ Γ' Α τ_f τs := by
  induction τs generalizing τ_f with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨BC.ExtSubtype.mono (Γ := Γ.seal) (Γ' := Γ'.seal) hD hΓΓ' ⟨rfl, hF⟩ ⟨rfl, hF'⟩ hw
        h.1, ih (h.1.wf_fwd hD hw) h.2⟩

/-- Future-view sequences in `ext(Γ)` are preserved by lifetime-context weakening. -/
theorem subtypeSequence.mono_ext {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {Α : BC.LftSet}
    {τ_f : BC.Value} {τs : List BC.Value} (hD : D.WellFormed) (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hw : BC.Value.WellFormed D Δ.toBC τ_f)
    (h : subtypeSequence D Δ (.ext Γ) Α τ_f τs) :
    subtypeSequence D Δ (.ext Γ') Α τ_f τs :=
  subtypeSequence.mono (Γ := .ext Γ) (Γ' := .ext Γ') hD hΓΓ'
    (by simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext])
    (by simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext]) hw h

/-- Every future view in a well-formed sequence is a well-formed BC type:
    subtyping preserves BC well-formedness along the chain. -/
theorem subtypeSequence.wellFormedL {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    (hD : D.WellFormed) {τ_f : BC.Value} {τs : List BC.Value}
    (hseq : subtypeSequence D Δ Γ Α τ_f τs)
    (hwf : BC.Value.WellFormedL D Δ.toBC τ_f) (hc : τ_f.Closed := by lcv_close) :
    ∀ τ ∈ τs, BC.Value.WellFormedL D Δ.toBC τ := by
  induction τs generalizing τ_f with
  | nil => intro τ hτ; simp at hτ
  | cons τ₀ τs ih =>
      intro τ hτ
      have hwf₀ : BC.Value.WellFormedL D Δ.toBC τ₀ :=
        (BC.ExtSubtype.wellFormedL_iff hD hseq.1 hc).mp hwf
      have hc₀ : τ₀.Closed := (BC.ExtSubtype.closed_iff hD hseq.1).mp hc
      rcases List.mem_cons.mp hτ with rfl | hmem
      · exact hwf₀
      · exact ih hseq.2 hwf₀ hc₀ τ hmem

/-- **Retargeting the enclosing shared-loan set of a future-view sequence.**
    Each step of the chain is a BC subtyping derivation at the ambient `Α`, so
    the sequence retargets exactly as a BC derivation does. -/
theorem subtypeSequence.retarget_alpha {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α Α' : BC.LftSet} {τ_f : BC.Value} {τs : List BC.Value}
    (h : subtypeSequence D Δ Γ Α τ_f τs)
    (hΑ : ∀ β ∈ Α, BC.LftDead Γ.ctx β ∨ ∃ γ ∈ Α', BC.LftLe Γ.ctx β γ)
    (hnf : ∀ γ ∈ Α', Γ.NotForbidden γ := by
      exact fun γ _ => BC.ExtLftCtx.notForbidden_ext _ γ) :
    subtypeSequence D Δ Γ Α' τ_f τs := by
  induction τs generalizing τ_f with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨BC.ExtSubtype.retarget_alpha_of_notForbidden h.1 hΑ
        (fun γ hγ => (hnf γ hγ).of_subset (by rw [BC.ExtLftCtx.forbidden_seal])), ih h.2⟩

/-- **Relaxing the enclosing shared-loan set of a future-view sequence upwards.**
    The special case of `subtypeSequence.retarget_alpha` in which no lifetime is
    dropped. -/
theorem subtypeSequence.relax_alpha {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α Α' : BC.LftSet}
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : subtypeSequence D Δ Γ Α τ_f τs)
    (hΑ : ∀ β ∈ Α, ∃ γ ∈ Α', BC.LftLe Γ.ctx β γ)
    (hnf : ∀ γ ∈ Α', Γ.NotForbidden γ := by
      exact fun γ _ => BC.ExtLftCtx.notForbidden_ext _ γ) :
    subtypeSequence D Δ Γ Α' τ_f τs :=
  h.retarget_alpha (fun β hβ => Or.inr (hΑ β hβ)) hnf

/-- **Enlarging the enclosing shared-loan set of a future-view sequence.** -/
theorem subtypeSequence.mono_alpha {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α Α' : BC.LftSet}
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : subtypeSequence D Δ Γ Α τ_f τs) (hΑ : Α ⊆ Α') :
    subtypeSequence D Δ Γ Α' τ_f τs := by
  induction τs generalizing τ_f with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨BC.ExtSubtype.retarget_alpha h.1 (fun _ hβ => Or.inr (Or.inl (hΑ hβ))), ih h.2⟩

/-- Changing the consumed set of equivalent contexts by the same set keeps them equivalent. -/
theorem _root_.BorrowCheck.BC.ExtLftCtx.Equiv.withConsumed_union {Γ Γ' : BC.ExtLftCtx}
    (h : Γ.Equiv Γ') (S : Finset Lifetime) :
    (Γ.withConsumed (Γ.consumed ∪ S)).Equiv (Γ'.withConsumed (Γ'.consumed ∪ S)) :=
  ⟨h.1, h.2.1, h.2.2.1, Finset.union_subset_union h.2.2.2 subset_rfl⟩

/-- The field contexts of Forgettable-Adt (consumed set `cs(Γ)` for a constructor
    application, `∅` for a folded value) of equivalent contexts are equivalent. -/
theorem _root_.BorrowCheck.BC.ExtLftCtx.Equiv.withConsumed_cond {Γ Γ' : BC.ExtLftCtx}
    (h : Γ.Equiv Γ') (cons : Bool) :
    (Γ.withConsumed (if cons then Γ.consumed else ∅)).Equiv
      (Γ'.withConsumed (if cons then Γ'.consumed else ∅)) := by
  cases cons with
  | true => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  | false => exact ⟨h.1, h.2.1, h.2.2.1, subset_rfl⟩

/-- `chain_forget(𝒟, Δ, Γ, μ^?, Α, Y, inside, τ)` with the end `τ'` of its chain exposed
    (proof-side): HasType-Bot unfolds `chain_forget` and reads `τ'` (`𝒟 ⊢ τ' ~ τ_b`). -/
def chainForgetAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.ExtLftCtx) (μ : Option Lifetime)
    (Α : BC.LftSet) (Y : Multiset Lifetime) (inside : Bool) (τ τ' : BC.Value) : Prop :=
  ∃ (Y₁ : Multiset Lifetime) (X : Finset Lifetime),
    Y₁ + X.val ≤ Y ∧ (Y₁ + X.val).toFinset ∩ Γ.consumed = ∅ ∧
    Chain D Δ Γ Y₁ Α .regular τ τ' ∧
    BC.ExtForgettable D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) μ Α inside τ'

theorem chainForget.of_at {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {τ τ' : BC.Value}
    (h : chainForgetAt D Δ Γ μ Α Y inside τ τ') : chainForget D Δ Γ μ Α Y inside τ := by
  obtain ⟨Y₁, X, hY, hc, hch, hf⟩ := h
  exact ⟨Y₁, X, τ', hY, hc, hch, hf⟩

theorem chainForget.to_at {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {τ : BC.Value}
    (h : chainForget D Δ Γ μ Α Y inside τ) : ∃ τ', chainForgetAt D Δ Γ μ Α Y inside τ τ' := by
  obtain ⟨Y₁, X, τ', hY, hc, hch, hf⟩ := h
  exact ⟨τ', Y₁, X, hY, hc, hch, hf⟩

/-- HasType-Bot from its BC premises packed as `chainForgetAt`. -/
theorem HasTypeY.bot_of_at {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {Y U : Multiset Lifetime} {v : Value} {target τ_b τ' : BC.Value}
    (htgt : target = .bot τ_b) (h : chainForgetAt D Δ Γ none Α (U ∩ v.hiddenOf) false v.toBC τ')
    (hcompat : BC.Compat D τ' τ_b) (hf : Forgettable₀ D Δ (.ext Γ.ctx) Α false v)
    (hct : CompatType D v τ_b) (hnf : Γ.NoForbidden v.toBC) :
    HasTypeY D Δ Γ Α Y U v target := by
  obtain ⟨Y₁, X, hY, hc, hch, hxf⟩ := h
  exact .bot htgt (hY.trans Multiset.inter_le_left) (hY.trans Multiset.inter_le_right) hc hch hxf
    hcompat hf hct hnf

/-- `chainForgetAt` under an equivalent context: the chain transports by `Chain.equiv`, the
    final BC forgettability by `BC.ExtSubtype.equiv_all`. -/
theorem chainForgetAt.equiv {Δ : TyVarCtx} {Γ Γ' : BC.ExtLftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {τ τ' : BC.Value}
    (h : chainForgetAt D Δ Γ μ Α Y inside τ τ') (hE : Γ.Equiv Γ') :
    chainForgetAt D Δ Γ' μ Α Y inside τ τ' := by
  obtain ⟨Y₁, X, hY, hc, hch, hf⟩ := h
  refine ⟨Y₁, X, hY, BC.ExtLftCtx.Equiv.inter_eq_empty_of_subset hc hE.2.2.2,
    hch.equiv hE, BC.ExtSubtype.equiv_all.2 hf _ ?_⟩
  rw [hE.2.2.1]
  exact hE.withExists _

/-- `chain_forget` under an equivalent context (`chainForgetAt.equiv`). -/
theorem chainForget.equiv {Δ : TyVarCtx} {Γ Γ' : BC.ExtLftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {τ : BC.Value}
    (h : chainForget D Δ Γ μ Α Y inside τ) (hE : Γ.Equiv Γ') :
    chainForget D Δ Γ' μ Α Y inside τ := by
  obtain ⟨τ', h'⟩ := h.to_at
  exact chainForget.of_at (h'.equiv hE)

/-- Enlarging the budget of `chain_forget`. -/
theorem chainForget.mono_budget {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y Y' : Multiset Lifetime} {inside : Bool} {τ : BC.Value}
    (h : chainForget D Δ Γ μ Α Y inside τ) (hY : Y ≤ Y') :
    chainForget D Δ Γ μ Α Y' inside τ := by
  obtain ⟨Y₁, X, τ', hY₁, hc, hch, hf⟩ := h
  exact ⟨Y₁, X, τ', le_trans hY₁ hY, hc, hch, hf⟩

/-- A BC forgettability derivation binding nothing is a `chain_forget` (empty chain). -/
theorem chainForget.of_extForgettable {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {τ : BC.Value}
    (h : BC.ExtForgettable D Δ.toBC Γ μ Α inside τ) :
    chainForget D Δ Γ μ Α Y inside τ := by
  refine ⟨0, ∅, τ, by simp only [Finset.empty_val, add_zero]; exact Multiset.zero_le _,
    by simp, Chain.refl τ, ?_⟩
  rw [Chain.empty_ctx]
  exact h

/-- `chain_forget` outside a mutable borrow implies `chain_forget` inside one (the chain is
    kept, the final BC forgettability by `BC.ExtForgettable.inside_true`). -/
theorem chainForget.inside_true {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {τ : BC.Value}
    (h : chainForget D Δ Γ μ Α Y inside τ) : chainForget D Δ Γ μ Α Y true τ := by
  obtain ⟨Y₁, X, τ', hY, hcs, hch, hf⟩ := h
  refine ⟨Y₁, X, τ', hY, hcs, hch, ?_⟩
  cases inside with
  | false => exact hf.inside_true
  | true => exact hf

/-- A `chain_forget` of a mutable-loan image outside a mutable borrow, in `ext(Γ₀)`, has a dead
    loan lifetime: chains cannot remove a live loan (Re-review 8). -/
theorem chainForget.mutLoan_dead {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y : Multiset Lifetime} {α : Option Lifetime} {τ : BC.Value}
    (h : chainForget D Δ (.ext Γ₀) μ Α Y false
      (.mutLoan (α >>= fun a => pure (BC.LftVar.free a)) τ)) :
    BC.LftDead Γ₀ α := by
  by_contra hlive
  obtain ⟨Y₁, X, τ', -, -, hch, hf⟩ := h
  have hL : BC.LiveLoanSpine Γ₀ τ' :=
    hch.induction (BC.LiveLoanSpine Γ₀) (.mutLoanLive rfl hlive)
      (fun _ _ _ _ hab ha => hab.liveLoanSpine (by simp [BC.ExtSubtypeMode.IsShared]) ha)
  exact hf.not_liveLoanSpine rfl hL

/-- **LLBCα forgettability is invariant under a change to an equivalent context** (mutually
    weakening lifetime contexts, same bindable lifetimes, at most the consumed lifetimes):
    every premise context is built from the conclusion context by an operation preserving the
    equivalence (`kill`, `extendC`), the BC premises transport by `BC.ExtSubtype.equiv_all`
    and the chains by `Chain.equiv`. No well-formedness is needed. -/
theorem ForgettableU.equiv {Δ : TyVarCtx} {Γ Γ' : BC.ExtLftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool} {v : Value}
    (h : ForgettableU D Δ Γ μ Α Y U inside v) (hE : Γ.Equiv Γ') :
    ForgettableU D Δ Γ' μ Α Y U inside v := by
  induction h generalizing Γ' with
  | var hv ht => exact .var hv ht
  | lit hv => exact .lit hv
  | deadMutBorrow hv hnf => exact .deadMutBorrow hv (hE.notForbidden hnf)
  | mutLoan hv hbc => exact .mutLoan hv (hbc.equiv hE)
  | cyclicMutLoan hv hbc => exact .cyclicMutLoan hv (hbc.equiv hE)
  | cyclicMutBorrow hv hY hcs hch _ ih =>
    refine .cyclicMutBorrow hv hY (BC.ExtLftCtx.Equiv.inter_eq_empty_of_subset hcs hE.2.2.2)
      (hch.equiv hE) (ih hE)
  | virtualMutLoan hv hbc _ ih =>
    exact .virtualMutLoan hv (hbc.equiv hE) (ih hE)
  | fakeMutLoan hv hallow _ ih =>
    exact .fakeMutLoan hv (hallow.imp_right hE.lftDead) (ih hE)
  | shrLoan hv hvis _ ih =>
    refine .shrLoan hv (fun hvt => ?_) (ih hE)
    rcases hvis hvt with hin | hdead | ⟨γ, hγ, hβγ⟩
    · exact Or.inl hin
    · exact Or.inr (Or.inl (hE.lftDead hdead))
    · exact Or.inr (Or.inr ⟨γ, hγ, hE.lftLe hβγ⟩)
  | shrBorrow hv => exact .shrBorrow hv
  | deadShrBorrow hv => exact .deadShrBorrow hv
  | resBorrow hv hbcT hbcF =>
    exact .resBorrow hv (fun h => (hbcT h).equiv hE) (fun h => (hbcF h).equiv hE)
  | activatedResBorrow hv hbc _ ih =>
    exact .activatedResBorrow hv (hbc.equiv hE) (ih hE)
  | cyclicResBorrow hv hbc => exact .cyclicResBorrow hv (hbc.equiv hE)
  | resLoan hv hY hcs hch hnf _ hbc ih =>
    refine .resLoan hv hY (BC.ExtLftCtx.Equiv.inter_eq_empty_of_subset hcs hE.2.2.2)
      (hch.equiv (hE.kill _)) ((hE.kill _).noForbidden hnf) ?_ (hbc.equiv hE)
    rw [hE.filterLe_eq]
    exact ih hE
  | activatedResLoan hv hnf hbc _ ih =>
    exact .activatedResLoan hv (hE.notForbidden hnf) (hbc.equiv hE) (ih hE)
  | ghost hv _ ih => exact .ghost hv (ih hE)
  | cyclicResLoan hv hbc => exact .cyclicResLoan hv (hbc.equiv hE)
  | box hv _ ih => exact .box hv (ih hE)
  | bot hv => exact .bot hv
  | fnPtr hv => exact .fnPtr hv
  | tuple hv hlenY hsum hfund hlenU hsumU hUY _ ih =>
    exact .tuple hv hlenY hsum hfund hlenU hsumU hUY (fun i hi hi' hi'' =>
      ih i hi hi' hi'' hE)
  | mutBorrow hv hY hcs hch hnf _ ih =>
    refine .mutBorrow hv hY (BC.ExtLftCtx.Equiv.inter_eq_empty_of_subset hcs hE.2.2.2)
      (hch.equiv (hE.kill _)) ((hE.kill _).noForbidden hnf) ?_
    rw [hE.filterLe_eq]
    exact ih hE
  | adt hv hd hshape hlenτ hm hlenvs hclause hnil hγ hγcs hΓ₁ hlenY hlenU hconsY hnconsY hUY _
      ih =>
    subst hΓ₁
    exact .adt hv hd hshape hlenτ hm hlenvs
      (fun hc => by
        obtain ⟨αs, hsome, hlenα, hforget⟩ := hclause hc
        exact ⟨αs, hsome, hlenα, hforget.equiv hE⟩) hnil hγ
      (BC.ExtLftCtx.Equiv.inter_eq_empty_of_subset hγcs hE.2.2.2) rfl hlenY hlenU hconsY
      hnconsY hUY (fun k hk hk' hk'' =>
        ih k hk hk' hk'' (BC.ExtLftCtx.Equiv.withConsumed_cond (hE.extendC _) _))
  | ifThenElse hv _ hbc ih =>
    exact .ifThenElse hv (ih hE) (hbc.equiv hE)

/-- Forgettability in a context binding nothing holds with nothing consumed (HasType-Bot). -/
theorem ForgettableU.to_ext {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool} {v : Value}
    (h : ForgettableU D Δ Γ μ Α Y U inside v) (hX : Γ.exists = ∅) :
    ForgettableU D Δ (.ext Γ.ctx) μ Α Y U inside v :=
  h.equiv ⟨BC.Ctx.Le.refl _, BC.Ctx.Le.refl _, hX.symm, by simp [BC.ExtLftCtx.ext]⟩

/-- `ext(Γ.ctx)` of equivalent contexts are equivalent. -/
theorem _root_.BorrowCheck.BC.ExtLftCtx.Equiv.ext_ctx {Γ Γ' : BC.ExtLftCtx} (hE : Γ.Equiv Γ') :
    (BC.ExtLftCtx.ext Γ.ctx).Equiv (.ext Γ'.ctx) :=
  ⟨hE.1, hE.2.1, rfl, subset_rfl⟩

/-- **LLBCα positional typing is invariant under a change to an equivalent context**
    (`BC.ExtLftCtx.Equiv`): the chains and the BC premises transport by
    `Chain.equiv` / `BC.ExtSubtype.equiv_all`, the split contexts of HasType-Tuple / -Cons
    stay equivalent, `filter` is unchanged (`BC.ExtLftCtx.Equiv.filterLe_eq`), and the
    forgettability of HasType-Bot transports by `ForgettableU.equiv`. -/
theorem HasTypeY.equiv {Δ : TyVarCtx} {Γ Γ' : BC.ExtLftCtx} {Α : BC.LftSet}
    {Y U : Multiset Lifetime} {v : Value} {τ : BC.Value}
    (h : HasTypeY D Δ Γ Α Y U v τ) (hE : Γ.Equiv Γ') : HasTypeY D Δ Γ' Α Y U v τ := by
  induction h generalizing Γ' with
  | exact htgt hY hnf => exact .exact htgt hY (hE.noForbidden hnf)
  | tail _ hch hY hU hUY hbind hcons hnf ih =>
    exact .tail (ih hE) (hch.equiv hE) hY hU hUY hbind
      (BC.ExtLftCtx.Equiv.inter_eq_empty_of_subset hcons hE.2.2.2) (hE.noForbidden hnf)
  | tuple hsrc htgt hlen hlenY hsum hfund hlenU hsumU hUY _ ih =>
    exact .tuple hsrc htgt hlen hlenY hsum hfund hlenU hsumU hUY (fun i hi hi' hi'' hi''' =>
      ih i hi hi' hi'' hi''' (BC.ExtLftCtx.Equiv.withConsumed_union hE _))
  | @cons _ _ _ _ _ _ _ _ _ _ _ ηs _ _ Us hsrc htgt hlen hlenY hsum hfund hlenU hsumU hUY _ ih =>
    exact .cons hsrc htgt hlen hlenY hsum hfund hlenU hsumU hUY (fun k hk hk' hk'' hk''' =>
      ih k hk hk' hk'' hk''' (by
        simpa only [Finset.union_assoc] using BC.ExtLftCtx.Equiv.withConsumed_union hE
          (ηs.toFinset ∪ (lftBudgetSumExcept Us k).toFinset)))
  | fold hsrc htgt hd hn hlenα hlenτ hcompat hlenη hnodup hcs hnfα hnfτ hηd hσ hlenυ hlenY hsumY
      hfund hlenU hsumU hUY hdisjU _ ih =>
    exact .fold hsrc htgt hd hn hlenα hlenτ hcompat hlenη hnodup
      (BC.ExtLftCtx.Equiv.inter_eq_empty_of_subset hcs hE.2.2.2)
      (fun i hi => hE.notForbidden (hnfα i hi)) (fun j hj => hE.noForbidden (hnfτ j hj)) hηd hσ
      hlenυ hlenY hsumY hfund hlenU hsumU hUY hdisjU (fun k hk hk' hk'' hk''' =>
        ih k hk hk' hk'' hk''' (BC.ExtLftCtx.Equiv.withConsumed_union hE _))
  | cyclicMutBorrow hsrc htgt hge hnf hp hnfp hnfp' hY₂ hY₂U hcs hY₂d hch hnfc_c hnfc _ ih =>
    exact .cyclicMutBorrow hsrc htgt (hE.lftLe hge)
      ⟨hE.notForbidden hnf.1, hE.notForbidden hnf.2⟩
      (BC.ExtSubtype.equiv_all.1 hp _ hE.sealed) (hE.noForbidden hnfp) (hE.noForbidden hnfp')
      hY₂ hY₂U (BC.ExtLftCtx.Equiv.inter_eq_empty_of_subset hcs hE.2.2.2) hY₂d (hch.equiv hE)
      (hE.noForbidden hnfc_c) (hE.noForbidden hnfc) (ih hE.ext_ctx)
  | mutBorrow hsrc htgt hge hnf hp hnfp hnfp' hYc hUc hUcY hdisj _ ih =>
    refine .mutBorrow hsrc htgt (hE.lftLe hge) ⟨hE.notForbidden hnf.1, hE.notForbidden hnf.2⟩
      (BC.ExtSubtype.equiv_all.1 hp _ hE.sealed) (hE.noForbidden hnfp) (hE.noForbidden hnfp')
      hYc hUc hUcY hdisj ?_
    rw [hE.filterLe_eq]
    exact ih hE
  | resLoan hsrc htgt hge hle hnf hp hf hnfp hnfp' hnff hnff' hYc hUc hUcY hdisj _ ih =>
    refine .resLoan hsrc htgt (hE.lftLe hge) (hE.lftLe hle)
      ⟨hE.notForbidden hnf.1, hE.notForbidden hnf.2.1, hE.notForbidden hnf.2.2.1,
        hE.notForbidden hnf.2.2.2⟩
      (BC.ExtSubtype.equiv_all.1 hp _ hE.sealed) (BC.ExtSubtype.equiv_all.1 hf _ hE.sealed)
      (hE.noForbidden hnfp) (hE.noForbidden hnfp') (hE.noForbidden hnff) (hE.noForbidden hnff')
      hYc hUc hUcY hdisj ?_
    rw [hE.filterLe_eq]
    exact ih hE
  | shrLoanHidden hsrc _ ih => exact .shrLoanHidden hsrc (ih hE)
  | ghost hsrc _ ih => exact .ghost hsrc (ih hE)
  | box hsrc htgt _ ih => exact .box hsrc htgt (ih hE)
  | bot htgt hY hYh hc hch hxf hcompat hf hct hnf =>
    have hat : chainForgetAt D Δ _ none _ _ false _ _ :=
      ⟨_, _, Multiset.le_inter hY hYh, hc, hch, hxf⟩
    exact HasTypeY.bot_of_at htgt (hat.equiv hE) hcompat (hf.equiv hE.ext_ctx) hct
      (hE.noForbidden hnf)
  | ifThenElseTrue hsrc htgt hYv hUv hUvY hdisj hnf _ ih =>
    exact .ifThenElseTrue hsrc htgt hYv hUv hUvY hdisj (hE.noForbidden hnf) (ih hE)
  | ifThenElseFalse hsrc htgt hYv hUv hUvY hdisj hnf _ ih =>
    exact .ifThenElseFalse hsrc htgt hYv hUv hUvY hdisj (hE.noForbidden hnf) (ih hE)

/-- LLBCα typing is preserved between equivalent lifetime contexts (each a weakening of the
    other; `BC.ExtSubtype.mono_withExists`). A one-way weakening is not enough: the typing
    may bind hidden lifetimes of the value, and a weaker context may place them above more
    shared-loan lifetimes (see `BC.ExtSubtype.mono_withExists`). -/
theorem HasType.mono {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {Α : BC.LftSet} {v : Value}
    {τ : BC.Value} (hΓΓ' : BC.Ctx.Le Γ Γ') (hΓ'Γ : BC.Ctx.Le Γ' Γ)
    (h : HasType D Δ Γ Α v τ) :
    HasType D Δ Γ' Α v τ :=
  HasTypeY.equiv h ⟨hΓΓ', hΓ'Γ, rfl, subset_rfl⟩

/-- LLBCα typing is preserved between equivalent lifetime contexts (`HasType.mono`). -/
theorem HasType.mono_equiv {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {Α : BC.LftSet} {v : Value}
    {τ : BC.Value} (hΓΓ' : BC.Ctx.Le Γ Γ') (hΓ'Γ : BC.Ctx.Le Γ' Γ)
    (h : HasType D Δ Γ Α v τ) :
    HasType D Δ Γ' Α v τ :=
  h.mono hΓΓ' hΓ'Γ

/-- Typing descends along a BC subtyping step into the *source*: if `target`'s
    BC image is below `source`'s and `source` is typed at `τ`, then so is
    `target`. This is the shape every end-transform takes — the rewritten value
    is a BC subtype of the value it replaces — so it is what carries
    `Value.WellFormed`'s `HasType` conjuncts through a write. The hidden
    lifetimes bound by the typing of `source` must be hidden in `target`. -/
theorem HasType.ofSubtypeBack {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {source target : Value} {τ : BC.Value}
    (hback : BC.Subtype D Δ.toBC Γ ∅ target.toBC source.toBC)
    (hhid : source.hiddenOf ≤ target.hiddenOf)
    (h : HasType D Δ Γ Α source τ) :
    HasType D Δ Γ Α target τ := by
  -- TODO(exadt-w3): FALSE as stated for the positional typing (decision needed): with
  -- `source = (U::0 [γ] int, x)` and `target = (U::0 [] int, GH(x, [γ]))` (same image, same
  -- hidden lifetimes), `source` is typed at `(U, toBC(x))` by folding its first component with
  -- its own `γ`, but in `target` HasType-Tuple must fund the second component with `γ`, so the
  -- first cannot fold. Kept (not deleted) so that its ≈56 end-write callers compile; the
  -- intended replacement is a positional write-back lemma along the write path (the replaced
  -- subvalue `w` becomes `w'` with `toBC(w') ≤ toBC(w)` binding nothing, `hidden(w) ⊆
  -- hidden(w')`, at the same position), which needs the callers to provide the path.
  sorry

/-- `HasType.ofSubtypeBack` with the backward step taken at the typing's own index. -/
theorem HasType.ofSubtypeBack_at {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {source target : Value} {τ : BC.Value}
    (hback : BC.Subtype D Δ.toBC Γ Α target.toBC source.toBC)
    (hhid : source.hiddenOf ≤ target.hiddenOf)
    (h : HasType D Δ Γ Α source τ) :
    HasType D Δ Γ Α target τ := by
  -- TODO(exadt-w3): FALSE as stated for the positional typing, as `HasType.ofSubtypeBack`
  -- (same counterexample; decision needed).
  sorry

/-- The retargeting hypothesis of `Value.WellFormed.change_alpha_core`: every lifetime of
    `Α` is dead, kept in `Α'`, or below a lifetime of `Α'` that is not hidden in `S`. -/
def AlphaRetargetHidden (Γ : BC.LftCtx) (S : Finset Lifetime) (Α Α' : BC.LftSet) : Prop :=
  ∀ β ∈ Α, BC.LftDead Γ β ∨ β ∈ Α' ∨
    ∃ γ ∈ Α', (∀ a, γ = some a → a ∉ S) ∧ BC.LftLe Γ β γ

theorem AlphaRetargetHidden.weak {Γ : BC.LftCtx} {S : Finset Lifetime} {Α Α' : BC.LftSet}
    (h : AlphaRetargetHidden Γ S Α Α') :
    ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ := by
  intro β hβ
  rcases h β hβ with hdead | hmem | ⟨γ, hγ, -, hle⟩
  · exact Or.inl hdead
  · exact Or.inr ⟨β, hmem, BC.LftLe.refl rfl⟩
  · exact Or.inr ⟨γ, hγ, hle⟩

theorem AlphaRetargetHidden.insert {Γ : BC.LftCtx} {S : Finset Lifetime} {Α Α' : BC.LftSet}
    (h : AlphaRetargetHidden Γ S Α Α') (α : Option Lifetime) :
    AlphaRetargetHidden Γ S (insert α Α) (insert α Α') := by
  intro β hβ
  rcases Finset.mem_insert.mp hβ with rfl | hβ
  · exact Or.inr (Or.inl (Finset.mem_insert_self _ _))
  · rcases h β hβ with hdead | hmem | ⟨γ, hγ, hnf, hle⟩
    · exact Or.inl hdead
    · exact Or.inr (Or.inl (Finset.mem_insert_of_mem hmem))
    · exact Or.inr (Or.inr ⟨γ, Finset.mem_insert_of_mem hγ, hnf, hle⟩)

theorem AlphaRetargetHidden.filterLe {Γ : BC.LftCtx} {S : Finset Lifetime} {Α Α' : BC.LftSet}
    (h : AlphaRetargetHidden Γ S Α Α') (μ : Option Lifetime) :
    AlphaRetargetHidden Γ S (BC.LftSet.filterLe Γ μ Α) (BC.LftSet.filterLe Γ μ Α') := by
  intro β hβ
  obtain ⟨hv, hle, γ, hγ, hβγ⟩ := BC.LftSet.mem_filterLe.mp hβ
  rcases h.weak γ hγ with hdead | ⟨δ, hδ, hγδ⟩
  · exact Or.inl (hdead.leDead hβγ)
  · exact Or.inr (Or.inl (BC.LftSet.mem_filterLe.mpr ⟨hv, hle, δ, hδ, .trans hβγ hγδ⟩))

theorem AlphaRetargetHidden.ctxLe {Γ Γ' : BC.LftCtx} (hΓ : BC.Ctx.Le Γ Γ')
    {S : Finset Lifetime} {Α Α' : BC.LftSet}
    (h : AlphaRetargetHidden Γ S Α Α') : AlphaRetargetHidden Γ' S Α Α' := by
  intro β hβ
  rcases h β hβ with hdead | hmem | ⟨γ, hγ, hnf, hle⟩
  · exact Or.inl (hΓ.lftDead hdead)
  · exact Or.inr (Or.inl hmem)
  · exact Or.inr (Or.inr ⟨γ, hγ, hnf, hΓ.lftLe hle⟩)

theorem AlphaRetargetHidden.of_notHidden {Γ : BC.LftCtx} {S : Finset Lifetime}
    {Α Α' : BC.LftSet}
    (hΑ : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ)
    (hnf : ∀ γ ∈ Α', ∀ a, γ = some a → a ∉ S) :
    AlphaRetargetHidden Γ S Α Α' := by
  intro β hβ
  rcases hΑ β hβ with hdead | ⟨γ, hγ, hle⟩
  · exact Or.inl hdead
  · exact Or.inr (Or.inr ⟨γ, hγ, hnf γ hγ, hle⟩)

/-- Every lifetime of `Α` is dead or kept in `Α'`: no witness is needed. -/
theorem AlphaRetargetHidden.of_kept {Γ : BC.LftCtx} {S : Finset Lifetime} {Α Α' : BC.LftSet}
    (h : ∀ β ∈ Α, BC.LftDead Γ β ∨ β ∈ Α') : AlphaRetargetHidden Γ S Α Α' := by
  intro β hβ
  rcases h β hβ with hdead | hmem
  · exact Or.inl hdead
  · exact Or.inr (Or.inl hmem)

/-- Weakening the context retargets the filter, keeping its lifetimes. -/
theorem AlphaRetargetHidden.filterLe_ctxLe {Γ Γ' : BC.LftCtx} (hΓ : BC.Ctx.Le Γ Γ')
    {S : Finset Lifetime} {μ : Option Lifetime} {Α : BC.LftSet} :
    AlphaRetargetHidden Γ' S (BC.LftSet.filterLe Γ μ Α) (BC.LftSet.filterLe Γ' μ Α) :=
  .of_kept fun β hβ => (BC.LftSet.filterLe_ctxLe hΓ β hβ).symm

private theorem subset_foldl_hiddenAdt (vs : List Value) (s : Finset Lifetime) :
    s ⊆ vs.foldl (fun acc v => acc ∪ v.hiddenAdt) s := by
  induction vs generalizing s with
  | nil => exact subset_refl _
  | cons u us ih => exact Finset.subset_union_left.trans (ih _)

private theorem hiddenAdt_subset_foldl {vs : List Value} {w : Value} (hw : w ∈ vs)
    (s : Finset Lifetime) :
    w.hiddenAdt ⊆ vs.foldl (fun acc v => acc ∪ v.hiddenAdt) s := by
  induction vs generalizing s with
  | nil => cases hw
  | cons u us ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Finset.subset_union_right.trans (subset_foldl_hiddenAdt _ _)
      · exact ih hw _

private theorem retained_le_foldl {vs : List Value} {w : Value} (hw : w ∈ vs)
    (acc : Multiset Lifetime) :
    w.retained ≤ vs.foldl (fun acc v => acc + v.retained) acc := by
  have hge : ∀ (us : List Value) (a : Multiset Lifetime),
      a ≤ us.foldl (fun acc v => acc + v.retained) a := by
    intro us
    induction us with
    | nil => intro a; exact le_refl _
    | cons u us ih => intro a; exact (Multiset.le_add_right _ _).trans (ih _)
  induction vs generalizing acc with
  | nil => cases hw
  | cons u us ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hw with rfl | hw
      · exact (Multiset.le_add_left _ _).trans (hge _ _)
      · exact ih hw _

/-- A lifetime hidden in an element of a list of values is hidden in the list. -/
private theorem mem_hiddenOf_foldl {vs : List Value} {w : Value} (hw : w ∈ vs) {γ : Lifetime}
    (hγ : γ ∈ w.hiddenOf) :
    γ ∈ (vs.foldl (fun (acc : Finset Lifetime) (v : Value) => acc ∪ v.hiddenAdt) ∅).val +
      vs.foldl (fun acc v => acc + v.retained) 0 := by
  simp only [Value.hiddenOf, Multiset.mem_add, Finset.mem_val] at hγ ⊢
  rcases hγ with hγ | hγ
  · exact Or.inl (hiddenAdt_subset_foldl hw ∅ hγ)
  · exact Or.inr (Multiset.mem_of_le (retained_le_foldl hw 0) hγ)

/-- Retargeting the enclosing shared-loan set of `chain_forget`: every lifetime of `Α` is dead,
    kept in `Α'`, or below a witness of `Α'` outside `S`, where `S` covers the forbidden
    lifetimes of `Γ` and the budget `Y`. The chain's binders are paid from `Y`, so the witnesses
    are never forbidden in its step contexts (ExtSubtype-SharedLoan-Subsumed and
    ExtForgettable-SharedLoan only accept non-forbidden witnesses). There is no `inside = true`
    exception: the chain reads the index at any `inside` (session 2026-10-27u, D-α). -/
theorem chainForgetAt.change_alpha_core {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α Α' : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool}
    {τ τ' : BC.Value} {S : Finset Lifetime} (h : chainForgetAt D Δ Γ μ Α Y inside τ τ')
    (hΑ : AlphaRetargetHidden Γ.ctx S Α Α') (hS : Γ.forbidden ⊆ S) (hY : ∀ a ∈ Y, a ∈ S) :
    chainForgetAt D Δ Γ μ Α' Y inside τ τ' := by
  obtain ⟨Y₁, X, hYX, hc, hch, hf⟩ := h
  have hY₁ : ∀ a ∈ Y₁, a ∈ S := fun a ha =>
    hY a (Multiset.mem_of_le (le_trans (Multiset.le_add_right _ _) hYX) ha)
  have hXS : ∀ a ∈ X, a ∈ S := fun a ha =>
    hY a (Multiset.mem_of_le (le_trans (Multiset.le_add_left _ _) hYX) (Finset.mem_val.mpr ha))
  have hnf : ∀ {X' : Finset Lifetime}, (∀ a ∈ X', a ∈ S) → ∀ γ : Option Lifetime,
      (∀ a, γ = some a → a ∉ S) → (Γ.withExists (Γ.exists ∪ X')).NotForbidden γ := by
    intro X' hX' γ hγ a ha hfa
    simp only [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.withExists, Finset.mem_union] at hfa
    rcases hfa with (hfa | hfa) | hfa
    · exact hγ a ha (hS (Finset.mem_union_left _ hfa))
    · exact hγ a ha (hX' a hfa)
    · exact hγ a ha (hS (Finset.mem_union_right _ hfa))
  refine ⟨Y₁, X, hYX, hc, hch.map (fun _ => le_rfl) (fun X' hX' a b hab => ?_), ?_⟩
  · refine hab.retarget_alpha (fun β hβ => ?_)
    rcases hΑ β hβ with hd | hm | ⟨γ, hγ, hγS, hle⟩
    · exact Or.inl hd
    · exact Or.inr (Or.inl hm)
    · exact Or.inr (Or.inr ⟨γ, hγ, hnf (fun a ha => hY₁ a (hX'.mem_ofMultiset ha)) γ hγS, hle⟩)
  · refine hf.change_alpha (fun β hβ => ?_)
    rcases hΑ β hβ with hd | hm | ⟨γ, hγ, hγS, hle⟩
    · exact Or.inr (Or.inl hd)
    · exact Or.inr (Or.inr (Or.inl hm))
    · exact Or.inr (Or.inr (Or.inr ⟨γ, hγ, hnf hXS γ hγS, hle⟩))

/-- Retargeting the enclosing shared-loan set of `chain_forget`
    (`chainForgetAt.change_alpha_core`). -/
theorem chainForget.change_alpha_core {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α Α' : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool}
    {τ : BC.Value} {S : Finset Lifetime} (h : chainForget D Δ Γ μ Α Y inside τ)
    (hΑ : AlphaRetargetHidden Γ.ctx S Α Α') (hS : Γ.forbidden ⊆ S) (hY : ∀ a ∈ Y, a ∈ S) :
    chainForget D Δ Γ μ Α' Y inside τ := by
  obtain ⟨τ', h'⟩ := h.to_at
  exact chainForget.of_at (h'.change_alpha_core hΑ hS hY)

/-- A set covering a multiset covers a smaller one. -/
private theorem mem_of_le_cover {S : Finset Lifetime} {m m' : Multiset Lifetime} (h : m ≤ m')
    (hm' : ∀ a ∈ m', a ∈ S) : ∀ a ∈ m, a ∈ S :=
  fun a ha => hm' a (Multiset.mem_of_le h ha)

/-- A set covering two multisets covers their sum. -/
private theorem mem_add_cover {S : Finset Lifetime} {m m' : Multiset Lifetime}
    (hm : ∀ a ∈ m, a ∈ S) (hm' : ∀ a ∈ m', a ∈ S) : ∀ a ∈ m + m', a ∈ S :=
  fun a ha => (Multiset.mem_add.mp ha).elim (hm a) (hm' a)

/-- A lifetime of a sum of budgets is in one of them. -/
private theorem exists_mem_of_mem_lftBudgetSum {Ys : List (Multiset Lifetime)} {a : Lifetime}
    (h : a ∈ lftBudgetSum Ys) : ∃ j, ∃ hj : j < Ys.length, a ∈ Ys[j] := by
  unfold lftBudgetSum at h
  induction Ys with
  | nil => simp at h
  | cons y ys ih =>
    rw [List.sum_cons, Multiset.mem_add] at h
    rcases h with h | h
    · exact ⟨0, by simp, h⟩
    · obtain ⟨j, hj, hj'⟩ := ih h
      exact ⟨j + 1, by simp only [List.length_cons]; omega, by simpa using hj'⟩

/-- **Retargeting the enclosing shared-loan set** for LLBCα forgettability: the counterpart of
    `BC.Forgettable.change_alpha`. Every lifetime of `Α` is dead, kept in `Α'`, or below a
    witness of `Α'` outside `S`, where `S` covers the forbidden lifetimes of `Γ`, the budget `Y`
    and the hidden lifetimes of `v` (they cover every budget of the derivation, including the
    root budgets `hidden(·)` of the fields of a folded ADT value): the leaf premises
    `chain_forget` bind lifetimes of these budgets, and a bound lifetime cannot witness a hidden
    shared loan (`chainForget.change_alpha_core`). There is no `inside = true` exception
    (session 2026-10-27u, D-α: FALSE with it). -/
theorem ForgettableU.change_alpha_core {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α Α' : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool}
    {v : Value} {S : Finset Lifetime} (h : ForgettableU D Δ Γ μ Α Y U inside v)
    (hΑ : AlphaRetargetHidden Γ.ctx S Α Α') (hS : Γ.forbidden ⊆ S) (hY : ∀ a ∈ Y, a ∈ S)
    (hU : ∀ a ∈ U, a ∈ S) (hv : ∀ a ∈ v.hiddenOf, a ∈ S) :
    ForgettableU D Δ Γ μ Α' Y U inside v := by
  suffices H : ∀ Α'' : BC.LftSet, AlphaRetargetHidden Γ.ctx S Α Α'' →
      Γ.forbidden ⊆ S → (∀ a ∈ Y, a ∈ S) → (∀ a ∈ U, a ∈ S) → (∀ a ∈ v.hiddenOf, a ∈ S) →
      ForgettableU D Δ Γ μ Α'' Y U inside v from
    H Α' hΑ hS hY hU hv
  clear hΑ hS hY hU hv
  induction h with
  | var he ht =>
    intro _ _ _ _ _ _
    exact .var he ht
  | lit he =>
    intro _ _ _ _ _ _
    exact .lit he
  | deadMutBorrow he hnf =>
    intro _ _ _ _ _ _
    exact .deadMutBorrow he hnf
  | mutLoan he hbc =>
    intro _ hΑ hS hY hU _
    exact .mutLoan he (hbc.change_alpha_core hΑ hS hU)
  | cyclicMutLoan he hbc =>
    intro _ hΑ hS hY hU _
    exact .cyclicMutLoan he (hbc.change_alpha_core hΑ hS hU)
  | cyclicMutBorrow he hY₁ hcs hch _ ih =>
    intro _ hΑ hS hY hU hv
    exact .cyclicMutBorrow he hY₁ hcs hch (ih _ (.of_kept fun _ hβ => Or.inr hβ) hS
      (mem_add_cover (mem_of_le_cover
        (by rw [he]; simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]) hv) hY)
      (mem_add_cover (mem_of_le_cover
        (by rw [he]; simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]) hv) hU)
      (mem_of_le_cover (by rw [he]; simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]) hv))
  | virtualMutLoan he hbc _ ih =>
    intro _ hΑ hS hY hU hv
    subst he
    exact .virtualMutLoan rfl (hbc.change_alpha_core hΑ hS hU) (ih _ hΑ hS hY hU (mem_of_le_cover
      (by simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]) hv))
  | fakeMutLoan he hallow _ ih =>
    intro _ hΑ hS hY hU hv
    subst he
    exact .fakeMutLoan rfl hallow (ih _ hΑ hS hY hU (mem_of_le_cover
      (by simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]) hv))
  | shrLoan he hvis _ ih =>
    intro _ hΑ hS hY hU hv
    refine .shrLoan he (fun hvt => ?_) (ih _ ?_ hS hY hU (mem_of_le_cover
      (by rw [he]; simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]) hv))
    · rcases hvis hvt with hin | hdead | ⟨γ, hγ, hle⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl hdead)
      · rcases hΑ.weak γ hγ with hd | ⟨δ, hδ, hγδ⟩
        · exact Or.inr (Or.inl (hd.leDead hle))
        · exact Or.inr (Or.inr ⟨δ, hδ, hle.trans hγδ⟩)
    · split_ifs
      · exact hΑ.insert _
      · exact hΑ
  | shrBorrow he =>
    intro _ _ _ _ _ _
    exact .shrBorrow he
  | deadShrBorrow he =>
    intro _ _ _ _ _ _
    exact .deadShrBorrow he
  | resBorrow he hbcT hbcF =>
    intro _ hΑ hS hY hU _
    exact .resBorrow he (fun h => (hbcT h).change_alpha_core hΑ hS hU)
      (fun h => (hbcF h).change_alpha_core hΑ hS hU)
  | activatedResBorrow he hbc _ ih =>
    intro _ hΑ hS hY hU hv
    subst he
    exact .activatedResBorrow rfl (hbc.change_alpha_core hΑ hS hU) (ih _ hΑ hS hY hU
      (mem_of_le_cover (by simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]) hv))
  | cyclicResBorrow he hbc =>
    intro _ hΑ hS hY hU _
    exact .cyclicResBorrow he (hbc.change_alpha_core hΑ hS hU)
  | resLoan he hY₁ hcs hch hnf _ hbc ih =>
    intro _ hΑ hS hY hU hv
    exact .resLoan he hY₁ hcs hch hnf (ih _ (hΑ.filterLe _) hS hY hU (mem_of_le_cover
      (by rw [he]; simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]) hv))
      (hbc.change_alpha_core hΑ hS hU)
  | activatedResLoan he hnf hbc _ ih =>
    intro _ hΑ hS hY hU hv
    subst he
    refine .activatedResLoan rfl hnf (hbc.change_alpha_core hΑ hS hU) (ih _ hΑ hS hY hU
      (mem_of_le_cover ?_ hv))
    simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, ← add_assoc]
    exact Multiset.le_add_right _ _
  | ghost he _ ih =>
    intro _ hΑ hS hY hU hv
    subst he
    refine .ghost rfl (ih _ hΑ hS hY hU (mem_of_le_cover ?_ hv))
    simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, ← add_assoc]
    exact Multiset.le_add_right _ _
  | cyclicResLoan he hbc =>
    intro _ hΑ hS hY hU _
    exact .cyclicResLoan he (hbc.change_alpha_core hΑ hS hU)
  | box he _ ih =>
    intro _ hΑ hS hY hU hv
    subst he
    exact .box rfl (ih _ hΑ hS hY hU (mem_of_le_cover
      (by simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]) hv))
  | bot he =>
    intro _ _ _ _ _ _
    exact .bot he
  | fnPtr he =>
    intro _ _ _ _ _ _
    exact .fnPtr he
  | tuple he hlenY hsum hfund hlenU hsumU hUs _ ih =>
    intro _ hΑ hS hY hU _
    have hsumS := mem_of_le_cover hsum hY
    have hsumUS := mem_of_le_cover hsumU hU
    refine .tuple he hlenY hsum hfund hlenU hsumU hUs (fun i hi hi' hi'' =>
      ih i hi hi' hi'' _ hΑ ?_
      (mem_of_le_cover (lftBudgetSum_ge hi') hsumS)
      (mem_of_le_cover (lftBudgetSum_ge hi'') hsumUS)
      (mem_of_le_cover (hfund i hi hi') (mem_of_le_cover (lftBudgetSum_ge hi') hsumS)))
    exact hS
  | mutBorrow he hY₁ hcs hch hnf _ ih =>
    intro _ hΑ hS hY hU hv
    exact .mutBorrow he hY₁ hcs hch hnf (ih _ (hΑ.filterLe _) hS hY hU (mem_of_le_cover
      (by rw [he]; simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]) hv))
  | @adt Γ μ Α Y U inside v T T_d n cons αs? τs vs ηs γs Γ' Ys Us he hd hshape hlenτ hm hlenvs
      hclause hnil hγ hγcs hΓ' hlenY hlenU hconsY hnconsY hUs _ ih =>
    intro _ hΑ hS hY hU hv
    subst he
    have hle : BC.Ctx.Le Γ.ctx Γ'.ctx := by
      rw [hΓ']
      exact Γ.ctxLe_extendC _
    have hex : Γ'.exists ⊆ Γ.exists := by
      rw [hΓ']
      exact Finset.inter_subset_left
    have hcons : Γ'.consumed = Γ.consumed := by
      rw [hΓ']
      rfl
    have hfield : ∀ k (hk : k < vs.length), ∀ a ∈ vs[k].hiddenOf, a ∈ S := by
      intro k hk a ha
      apply hv a
      have hm := mem_hiddenOf_foldl (List.getElem_mem hk) ha
      simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, Multiset.mem_add,
        Finset.mem_val, Finset.mem_union] at hm ⊢
      rcases hm with hm | hm
      · exact Or.inl (Or.inl hm)
      · exact Or.inr hm
    have hYk : ∀ k (hk : k < vs.length) (hk' : k < Ys.length), ∀ a ∈ Ys[k], a ∈ S := by
      intro k hk hk'
      cases cons with
      | true =>
        exact mem_of_le_cover (lftBudgetSum_ge hk') (mem_of_le_cover (hconsY rfl).1 hY)
      | false =>
        rw [hnconsY rfl k hk hk']
        exact hfield k hk
    have hUk : ∀ k (hk : k < Us.length), ∀ a ∈ Us[k], a ∈ S := by
      intro k hk
      cases cons with
      | true =>
        exact mem_of_le_cover (lftBudgetSum_ge hk)
          (mem_of_le_cover (le_trans (Multiset.le_add_left _ _) (hconsY rfl).2.1) hU)
      | false =>
        exact mem_of_le_cover (hUs k hk (hlenY ▸ hlenU ▸ hk))
          (hYk k (hlenU ▸ hk) (hlenY ▸ hlenU ▸ hk))
    refine .adt rfl hd hshape hlenτ hm hlenvs (fun hc => ?_) hnil hγ hγcs hΓ' hlenY hlenU hconsY
      hnconsY hUs (fun k hk hk' hk'' =>
        ih k hk hk' hk'' _ (hΑ.ctxLe hle) ?_ (hYk k hk hk') (hUk k hk'') (hfield k hk))
    · obtain ⟨αs, hsome, hlenα, hforget⟩ := hclause hc
      exact ⟨αs, hsome, hlenα, hforget.change_alpha_core hΑ hS hU⟩
    · intro a ha
      simp only [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.withConsumed, Finset.mem_union] at ha
      rcases ha with ha | ha
      · exact hS (Finset.mem_union_left _ (hex ha))
      · cases cons with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Finset.notMem_empty] at ha
        | true =>
          simp only [↓reduceIte] at ha
          rw [hcons] at ha
          exact hS (Finset.mem_union_right _ ha)
  | ifThenElse he _ hbc ih =>
    intro _ hΑ hS hY hU hv
    subst he
    exact .ifThenElse rfl (ih _ hΑ hS hY hU (mem_of_le_cover
      (by simp [Value.hiddenOf, Value.hiddenAdt, Value.retained]) hv))
      (hbc.change_alpha_core hΑ hS hU)

/-- `ForgettableU.change_alpha_core` at the root form `U = Y`. -/
theorem Forgettable.change_alpha_core {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α Α' : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {v : Value}
    {S : Finset Lifetime} (h : Forgettable D Δ Γ μ Α Y inside v)
    (hΑ : AlphaRetargetHidden Γ.ctx S Α Α') (hS : Γ.forbidden ⊆ S) (hY : ∀ a ∈ Y, a ∈ S)
    (hv : ∀ a ∈ v.hiddenOf, a ∈ S) :
    Forgettable D Δ Γ μ Α' Y inside v :=
  ForgettableU.change_alpha_core h hΑ hS hY hY hv

/-- **Retargeting the enclosing shared-loan set of a positional typing.** A lifetime of `Α` is
    dead, kept, or below a lifetime of `Α'` outside `S`, where `S` covers the budget and the
    consumed lifetimes (so the witnesses are never forbidden in a step context). -/
theorem HasTypeY.retarget_alpha {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {Y U : Multiset Lifetime} {v : Value} {τ : BC.Value}
    (h : HasTypeY D Δ Γ Α Y U v τ) :
    U ≤ Y → ∀ {Α' : BC.LftSet} {S : Finset Lifetime}, Γ.exists = ∅ → (∀ γ ∈ Y, γ ∈ S) →
      Γ.consumed ⊆ S → (∀ γ ∈ v.hiddenOf, γ ∈ S) →
      (∀ β ∈ Α, BC.LftDead Γ.ctx β ∨ β ∈ Α' ∨
        ∃ γ ∈ Α', (∀ a, γ = some a → a ∉ S) ∧ BC.LftLe Γ.ctx β γ) →
      HasTypeY D Δ Γ Α' Y U v τ := by
  have hnfX : ∀ {Γ : BC.ExtLftCtx} {S X : Finset Lifetime} {γ : Option Lifetime},
      Γ.exists = ∅ → Γ.consumed ⊆ S → X ⊆ S → (∀ a, γ = some a → a ∉ S) →
      (Γ.withExists (Γ.exists ∪ X)).NotForbidden γ := by
    intro Γ S X γ hΓ hC hX hγ a ha hf
    simp only [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.withExists, hΓ, Finset.empty_union,
      Finset.mem_union] at hf
    rcases hf with hf | hf
    · exact hγ a ha (hX hf)
    · exact hγ a ha (hC hf)
  have hfilter : ∀ {Γ₀ : BC.LftCtx} {μ : Option Lifetime} {Α Α' : BC.LftSet}
      {S : Finset Lifetime},
      (∀ β ∈ Α, BC.LftDead Γ₀ β ∨ β ∈ Α' ∨
        ∃ γ ∈ Α', (∀ a, γ = some a → a ∉ S) ∧ BC.LftLe Γ₀ β γ) →
      ∀ β ∈ BC.LftSet.filterLe Γ₀ μ Α, BC.LftDead Γ₀ β ∨ β ∈ BC.LftSet.filterLe Γ₀ μ Α' ∨
        ∃ γ ∈ BC.LftSet.filterLe Γ₀ μ Α', (∀ a, γ = some a → a ∉ S) ∧ BC.LftLe Γ₀ β γ := by
    intro Γ₀ μ Α Α' S hΑ β hβ
    obtain ⟨hv, hle, γ, hγ, hβγ⟩ := BC.LftSet.mem_filterLe.mp hβ
    rcases hΑ γ hγ with hd | hm | ⟨δ, hδ, _, hγδ⟩
    · exact Or.inl (hd.leDead hβγ)
    · exact Or.inr (Or.inl (BC.LftSet.mem_filterLe.mpr ⟨hv, hle, γ, hm, hβγ⟩))
    · exact Or.inr (Or.inl (BC.LftSet.mem_filterLe.mpr ⟨hv, hle, δ, hδ, hβγ.trans hγδ⟩))
  have hstep : ∀ {Γ : BC.ExtLftCtx} {Α Α' : BC.LftSet} {S X : Finset Lifetime} {a b : BC.Value},
      Γ.exists = ∅ → Γ.consumed ⊆ S → X ⊆ S →
      (∀ β ∈ Α, BC.LftDead Γ.ctx β ∨ β ∈ Α' ∨
        ∃ γ ∈ Α', (∀ a, γ = some a → a ∉ S) ∧ BC.LftLe Γ.ctx β γ) →
      BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) Α .regular a b →
      BC.ExtSubtype D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) Α' .regular a b := by
    intro Γ Α Α' S X a b hΓ hC hX hΑ hab
    refine hab.retarget_alpha (fun β hβ => ?_)
    rcases hΑ β hβ with hd | hm | ⟨γ, hγ, hγS, hle⟩
    · exact Or.inl hd
    · exact Or.inr (Or.inl hm)
    · exact Or.inr (Or.inr ⟨γ, hγ, hnfX hΓ hC hX hγS, hle⟩)
  induction h with
  | exact htgt hY hnf =>
    intro _ _ _ _ _ _ _ _
    exact .exact htgt hY hnf
  | @tail Γ _ Y U Y₁ U₁ Y₂ _ _ _ _ hch hY hU hU₁ hbind hcons hnfτ ih =>
    intro _ Α' S hΓ hYS hC hV hΑ
    have hY₁ : ∀ γ ∈ Y₁, γ ∈ S := fun γ hγ =>
      hYS γ (Multiset.mem_of_le (le_trans (Multiset.le_add_right _ _) hY) hγ)
    have hY₂ : ∀ γ ∈ Y₂, γ ∈ S := fun γ hγ =>
      hYS γ (Multiset.mem_of_le (le_trans (Multiset.le_add_left _ _) hY) hγ)
    refine .tail (ih hU₁ hΓ hY₁ hC hV hΑ) (hch.map (fun _ => le_rfl) (fun X hX _ _ hab => ?_)) hY
      hU hU₁ hbind hcons hnfτ
    exact hstep hΓ hC (fun γ hγ => hY₂ γ (hX.mem_ofMultiset hγ)) hΑ hab
  | @tuple Γ _ Y U _ _ vs τs Ys Us hsrc htgt hlen hlenY hsum hfund hlenU hsumU hUs _ ih =>
    intro _ Α' S hΓ hYS hC hV hΑ
    have hsumS : ∀ γ ∈ lftBudgetSum Ys, γ ∈ S := fun γ hγ => hYS γ (Multiset.mem_of_le hsum hγ)
    have hsumUS := mem_of_le_cover (lftBudgetSum_le_of_le (hlenU.trans hlenY.symm) hUs) hsumS
    refine .tuple hsrc htgt hlen hlenY hsum hfund hlenU hsumU hUs (fun i hi hi' hi'' hi''' =>
      ih i hi hi' hi'' hi''' (hUs i hi''' hi'') hΓ
      (fun γ hγ => hsumS γ (Multiset.mem_of_le (lftBudgetSum_ge hi'') hγ)) ?_
      (fun γ hγ => hsumS γ (Multiset.mem_of_le (lftBudgetSum_ge hi'')
        (Multiset.mem_of_le (hfund i hi hi'') hγ))) hΑ)
    exact Finset.union_subset hC (fun γ hγ => hsumUS γ (Multiset.mem_of_le
      (lftBudgetSumExcept_le_sum Us i) (Multiset.mem_toFinset.mp hγ)))
  | @cons Γ _ Y U _ _ _ _ _ _ _ ηs _ Ys Us hsrc htgt hlen hlenY hsum hfund hlenU hsumU hUs _ ih =>
    intro _ Α' S hΓ hYS hC hV hΑ
    have hsumS : ∀ γ ∈ lftBudgetSum Ys, γ ∈ S := fun γ hγ => hYS γ (Multiset.mem_of_le hsum hγ)
    have hsumUS := mem_of_le_cover (lftBudgetSum_le_of_le (hlenU.trans hlenY.symm) hUs) hsumS
    have hηS : ηs.toFinset ⊆ S := fun γ hγ => hV γ (by
      rw [hsrc]
      exact Value.mem_hiddenOf_adt_own (List.mem_toFinset.mp hγ))
    refine .cons hsrc htgt hlen hlenY hsum hfund hlenU hsumU hUs (fun k hk hk' hk'' hk''' =>
      ih k hk hk' hk'' hk''' (hUs k hk''' hk'') hΓ
      (fun γ hγ => hsumS γ (Multiset.mem_of_le (lftBudgetSum_ge hk'') hγ)) ?_
      (fun γ hγ => hsumS γ (Multiset.mem_of_le (lftBudgetSum_ge hk'')
        (Multiset.mem_of_le (hfund k hk hk'') hγ))) hΑ)
    exact Finset.union_subset (Finset.union_subset hC hηS) (fun γ hγ => hsumUS γ
      (Multiset.mem_of_le (lftBudgetSumExcept_le_sum Us k) (Multiset.mem_toFinset.mp hγ)))
  | @fold Γ _ Y U _ _ _ _ _ _ _ _ _ _ _ _ Ys Us hsrc htgt hd hn hlenα hlenτ hcompat hlenη
      hnodup hcs hnfα hnfτ hηd hσ hlenυ hlenY hsum hfund hlenU hsumU hUs hdisjU _ ih =>
    intro _ Α' S hΓ hYS hC hV hΑ
    have hsumS : ∀ γ ∈ lftBudgetSum Ys, γ ∈ S := fun γ hγ =>
      hYS γ (Multiset.mem_of_le hsum (Multiset.mem_add.mpr (Or.inr hγ)))
    have hsumUS := mem_of_le_cover (lftBudgetSum_le_of_le (hlenU.trans hlenY.symm) hUs) hsumS
    refine .fold hsrc htgt hd hn hlenα hlenτ hcompat hlenη hnodup hcs hnfα hnfτ hηd hσ hlenυ hlenY
      hsum hfund hlenU hsumU hUs hdisjU (fun k hk hk' hk'' hk''' =>
      ih k hk hk' hk'' hk''' (hUs k hk''' hk'') hΓ
      (fun γ hγ => hsumS γ (Multiset.mem_of_le (lftBudgetSum_ge hk'') hγ)) ?_
      (fun γ hγ => hsumS γ (Multiset.mem_of_le (lftBudgetSum_ge hk'')
        (Multiset.mem_of_le (hfund k hk hk'') hγ))) hΑ)
    exact Finset.union_subset hC (fun γ hγ => hsumUS γ (Multiset.mem_of_le
      (lftBudgetSumExcept_le_sum Us k) (Multiset.mem_toFinset.mp hγ)))
  | cyclicMutBorrow hsrc htgt hge hnf hp hnfp hnfp' hY₂ hY₂U hcs hY₂d hch hnfc_c hnfc hty _ =>
    intro _ _ _ _ _ _ _ _
    exact .cyclicMutBorrow hsrc htgt hge hnf hp hnfp hnfp' hY₂ hY₂U hcs hY₂d hch hnfc_c hnfc hty
  | mutBorrow hsrc htgt hge hnf hp hnfp hnfp' hYc hUc hUcY hdisj _ ih =>
    intro _ Α' S hΓ hYS hC hV hΑ
    exact .mutBorrow hsrc htgt hge hnf hp hnfp hnfp' hYc hUc hUcY hdisj
      (ih hUcY hΓ (fun γ hγ => hYS γ (Multiset.mem_of_le hYc hγ)) hC
        (fun γ hγ => hV γ (by rw [hsrc]; simpa [Value.hiddenOf, Value.hiddenAdt, Value.retained]
          using hγ)) (hfilter hΑ))
  | resLoan hsrc htgt hge hle hnf hp hf hnfp hnfp' hnff hnff' hYc hUc hUcY hdisj _ ih =>
    intro _ Α' S hΓ hYS hC hV hΑ
    refine .resLoan hsrc htgt hge hle hnf hp ?_ hnfp hnfp' hnff hnff' hYc hUc hUcY hdisj
      (ih hUcY hΓ (fun γ hγ => hYS γ (Multiset.mem_of_le hYc hγ)) hC
        (fun γ hγ => hV γ (by rw [hsrc]; simpa [Value.hiddenOf, Value.hiddenAdt, Value.retained]
          using hγ)) (hfilter hΑ))
    refine hf.retarget_alpha (fun β hβ => ?_)
    rcases hΑ β hβ with hd | hm | ⟨γ, hγ, hγS, hle⟩
    · exact Or.inl hd
    · exact Or.inr (Or.inl hm)
    · refine Or.inr (Or.inr ⟨γ, hγ, fun a ha hfa => ?_, hle⟩)
      simp only [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.seal, Finset.empty_union, hΓ] at hfa
      exact hγS a ha (hC hfa)
  | shrLoanHidden hsrc _ ih =>
    intro hUY Α' S hΓ hYS hC hV hΑ
    exact .shrLoanHidden hsrc (ih hUY hΓ hYS hC (fun γ hγ => hV γ (by
      rw [hsrc]; simpa [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hγ)) hΑ)
  | ghost hsrc _ ih =>
    intro hUY Α' S hΓ hYS hC hV hΑ
    refine .ghost hsrc (ih hUY hΓ hYS hC (fun γ hγ => hV γ ?_) hΑ)
    rw [hsrc]
    simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, ← add_assoc]
    exact Multiset.mem_of_le (Multiset.le_add_right _ _) hγ
  | box hsrc htgt _ ih =>
    intro hUY Α' S hΓ hYS hC hV hΑ
    exact .box hsrc htgt (ih hUY hΓ hYS hC (fun γ hγ => hV γ (by
      rw [hsrc]; simpa [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hγ)) hΑ)
  | @bot Γ _ Y U _ _ _ _ _ _ htgt hY hYh hc hch hxf hcompat hf hct hnfv =>
    intro _ Α' S hΓ _ hC hV hΑ
    have hS : Γ.forbidden ⊆ S := by
      intro a hfa
      simp only [BC.ExtLftCtx.forbidden, hΓ, Finset.empty_union] at hfa
      exact hC hfa
    have hat : chainForgetAt D Δ Γ none _ _ false _ _ :=
      ⟨_, _, Multiset.le_inter hY hYh, hc, hch, hxf⟩
    exact HasTypeY.bot_of_at htgt (hat.change_alpha_core hΑ hS
      (fun a ha => hV a (Multiset.mem_of_le Multiset.inter_le_right ha))) hcompat
      (hf.change_alpha_core hΑ (by simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext]) hV hV)
      hct hnfv
  | ifThenElseTrue hsrc htgt hYv hUv hUvY hdisj hnf _ ih =>
    intro _ Α' S hΓ hYS hC hV hΑ
    exact .ifThenElseTrue hsrc htgt hYv hUv hUvY hdisj hnf
      (ih hUvY hΓ (fun γ hγ => hYS γ (Multiset.mem_of_le hYv hγ)) hC (fun γ hγ => hV γ (by
        rw [hsrc]; simpa [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hγ)) hΑ)
  | ifThenElseFalse hsrc htgt hYv hUv hUvY hdisj hnf _ ih =>
    intro _ Α' S hΓ hYS hC hV hΑ
    exact .ifThenElseFalse hsrc htgt hYv hUv hUvY hdisj hnf
      (ih hUvY hΓ (fun γ hγ => hYS γ (Multiset.mem_of_le hYv hγ)) hC (fun γ hγ => hV γ (by
        rw [hsrc]; simpa [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hγ)) hΑ)

/-- `HasType.retarget_alpha` with the finer hypothesis of
    `BC.ExtSubtype.retarget_alpha`: a lifetime of `Α` may also be kept in `Α'`, and only
    the witnesses actually used must not be hidden in `S ⊇ hidden(v)`. -/
theorem HasType.retarget_alpha_hidden {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α Α' : BC.LftSet}
    {v : Value} {τ : BC.Value} {S : Finset Lifetime}
    (h : HasType D Δ Γ Α v τ) (hS : ∀ γ ∈ v.hiddenOf, γ ∈ S)
    (hΑ : ∀ β ∈ Α, BC.LftDead Γ β ∨ β ∈ Α' ∨
      ∃ γ ∈ Α', (∀ a, γ = some a → a ∉ S) ∧ BC.LftLe Γ β γ) :
    HasType D Δ Γ Α' v τ :=
  HasTypeY.retarget_alpha h le_rfl rfl hS (by simp [BC.ExtLftCtx.ext]) hS hΑ

/-- **Retargeting the enclosing shared-loan set of a typing.** (`HasType.retarget_alpha_hidden`). -/
theorem HasType.retarget_alpha {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α Α' : BC.LftSet}
    {v : Value} {τ : BC.Value}
    (h : HasType D Δ Γ Α v τ)
    (hΑ : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ)
    (hnf : ∀ γ ∈ Α', ∀ a, γ = some a → a ∉ v.hiddenOf) :
    HasType D Δ Γ Α' v τ :=
  h.retarget_alpha_hidden (S := v.hiddenOf.toFinset) (fun _ hγ => Multiset.mem_toFinset.mpr hγ)
    (fun β hβ => (hΑ β hβ).imp_right fun ⟨γ, hγ, hle⟩ =>
      Or.inr ⟨γ, hγ, fun a ha hmem => hnf γ hγ a ha (Multiset.mem_toFinset.mp hmem), hle⟩)

/-- Enlarging the enclosing shared-loan set of a typing. -/
theorem HasType.mono_alpha {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α Α' : BC.LftSet} {v : Value}
    {τ : BC.Value} (h : HasType D Δ Γ Α v τ) (hsub : Α ⊆ Α') : HasType D Δ Γ Α' v τ :=
  h.retarget_alpha_hidden (S := v.hiddenOf.toFinset) (fun _ hγ => Multiset.mem_toFinset.mpr hγ)
    (fun _ hβ => Or.inr (Or.inl (hsub hβ)))

/-- **Relaxing the enclosing shared-loan set of a typing upwards.** The special
    case of `HasType.retarget_alpha` in which no lifetime is dropped. -/
theorem HasType.relax_alpha {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α Α' : BC.LftSet}
    {v : Value} {τ : BC.Value}
    (h : HasType D Δ Γ Α v τ)
    (hΑ : ∀ β ∈ Α, ∃ γ ∈ Α', BC.LftLe Γ β γ)
    (hnf : ∀ γ ∈ Α', ∀ a, γ = some a → a ∉ v.hiddenOf) :
    HasType D Δ Γ Α' v τ :=
  h.retarget_alpha (fun β hβ => Or.inr (hΑ β hβ)) hnf

/-- The set covering everything a witness of `Forgettable.change_alpha_core` must avoid: the
    forbidden lifetimes of `Γ`, the budget and the hidden lifetimes of the value. -/
def Forgettable.witnessCover (Γ : BC.ExtLftCtx) (Y : Multiset Lifetime) (v : Value) :
    Finset Lifetime :=
  Γ.forbidden ∪ Y.toFinset ∪ v.hiddenOf.toFinset

theorem Forgettable.witnessCover_forbidden {Γ : BC.ExtLftCtx} {Y : Multiset Lifetime}
    {v : Value} : Γ.forbidden ⊆ Forgettable.witnessCover Γ Y v :=
  Finset.subset_union_left.trans Finset.subset_union_left

theorem Forgettable.witnessCover_budget {Γ : BC.ExtLftCtx} {Y : Multiset Lifetime}
    {v : Value} : ∀ a ∈ Y, a ∈ Forgettable.witnessCover Γ Y v :=
  fun _ ha => Finset.mem_union_left _ (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha))

theorem Forgettable.witnessCover_hidden {Γ : BC.ExtLftCtx} {Y : Multiset Lifetime}
    {v : Value} : ∀ a ∈ v.hiddenOf, a ∈ Forgettable.witnessCover Γ Y v :=
  fun _ ha => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ha)

/-- `ForgettableU.change_alpha_core` with witnesses outside `Forgettable.witnessCover` of both
    budgets. -/
theorem ForgettableU.change_alpha_wc {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α Α' : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool}
    {v : Value} (h : ForgettableU D Δ Γ μ Α Y U inside v)
    (hΑ : AlphaRetargetHidden Γ.ctx (Forgettable.witnessCover Γ (Y + U) v) Α Α') :
    ForgettableU D Δ Γ μ Α' Y U inside v :=
  h.change_alpha_core hΑ Forgettable.witnessCover_forbidden
    (fun a ha => Forgettable.witnessCover_budget a (Multiset.mem_add.mpr (Or.inl ha)))
    (fun a ha => Forgettable.witnessCover_budget a (Multiset.mem_add.mpr (Or.inr ha)))
    Forgettable.witnessCover_hidden

/-- `Forgettable.change_alpha_core` with witnesses outside `Forgettable.witnessCover`: not
    forbidden, not in the budget, not hidden in the value. -/
theorem Forgettable.change_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α Α' : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ μ Α Y inside v)
    (hΑ : ∀ β ∈ Α, BC.LftDead Γ.ctx β ∨ ∃ γ ∈ Α', BC.LftLe Γ.ctx β γ)
    (hnf : ∀ γ ∈ Α', ∀ a, γ = some a → a ∉ Forgettable.witnessCover Γ Y v) :
    Forgettable D Δ Γ μ Α' Y inside v :=
  h.change_alpha_core (.of_notHidden hΑ hnf) Forgettable.witnessCover_forbidden
    Forgettable.witnessCover_budget Forgettable.witnessCover_hidden

/-- Enlarging the enclosing shared-loan set of a forgettability derivation. -/
theorem Forgettable.mono_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α Α' : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ μ Α Y inside v) (hsub : Α ⊆ Α') :
    Forgettable D Δ Γ μ Α' Y inside v :=
  h.change_alpha_core (.of_kept fun _ hβ => Or.inr (hsub hβ)) Forgettable.witnessCover_forbidden
    Forgettable.witnessCover_budget Forgettable.witnessCover_hidden

/-- The filter below a dead lifetime retargets to any index: its lifetimes are dead. -/
theorem AlphaRetargetHidden.filterLe_dead {Γ : BC.LftCtx} {S : Finset Lifetime}
    {μ : Option Lifetime} {Α Α' : BC.LftSet} (hd : BC.LftDead Γ μ) :
    AlphaRetargetHidden Γ S (BC.LftSet.filterLe Γ μ Α) Α' :=
  .of_kept fun _ hβ => Or.inl (hd.leDead (BC.LftSet.mem_filterLe.mp hβ).2.1)

/-- Forgettability at the filter below a dead lifetime is forgettability at any index. -/
theorem Forgettable.of_filterLe_dead {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ μ' : Option Lifetime} {Α Α' : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool}
    {v : Value} (h : Forgettable D Δ Γ μ (BC.LftSet.filterLe Γ.ctx μ' Α) Y inside v)
    (hd : BC.LftDead Γ.ctx μ') :
    Forgettable D Δ Γ μ Α' Y inside v :=
  h.change_alpha_core (.filterLe_dead hd) Forgettable.witnessCover_forbidden
    Forgettable.witnessCover_budget Forgettable.witnessCover_hidden

/-- The lifetime that `Forgettable-SharedLoan` adds to the enclosing set can be removed again
    when it is dead or below a witness of `Α` outside `Forgettable.witnessCover` (no
    `inside = true` exception, `Forgettable.change_alpha_core`). -/
theorem Forgettable.of_shrLoan_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside vis : Bool}
    {β : Option Lifetime} {v : Value}
    (h : Forgettable D Δ Γ μ (if vis = true then insert β Α else Α) Y inside v)
    (hguard : vis = true → BC.LftDead Γ.ctx β ∨
      ∃ γ ∈ Α, (∀ a, γ = some a → a ∉ Forgettable.witnessCover Γ Y v) ∧ BC.LftLe Γ.ctx β γ) :
    Forgettable D Δ Γ μ Α Y inside v := by
  refine h.change_alpha_core (fun b hb => ?_) Forgettable.witnessCover_forbidden
    Forgettable.witnessCover_budget Forgettable.witnessCover_hidden
  by_cases hvt : vis = true
  case pos =>
    rw [if_pos hvt] at hb
    rcases Finset.mem_insert.mp hb with hbeq | hbΑ
    case inl =>
      subst hbeq
      rcases hguard hvt with hdead | hex
      · exact Or.inl hdead
      · exact Or.inr (Or.inr hex)
    case inr => exact Or.inr (Or.inl hbΑ)
  case neg =>
    rw [if_neg hvt] at hb
    exact Or.inr (Or.inl hb)

/-- A forgettability derivation with no enclosing shared loan is a derivation at
    any `Α`. -/
theorem Forgettable.of_empty_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ μ ∅ Y inside v) :
    Forgettable D Δ Γ μ Α Y inside v :=
  h.mono_alpha (Finset.empty_subset _)

/-- `Forgettable.mono_alpha` for any binding budget. -/
theorem ForgettableU.mono_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α Α' : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool}
    {v : Value} (h : ForgettableU D Δ Γ μ Α Y U inside v) (hsub : Α ⊆ Α') :
    ForgettableU D Δ Γ μ Α' Y U inside v :=
  h.change_alpha_wc (.of_kept fun _ hβ => Or.inr (hsub hβ))

/-- `Forgettable.of_filterLe_dead` for any binding budget. -/
theorem ForgettableU.of_filterLe_dead {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ μ' : Option Lifetime} {Α Α' : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool}
    {v : Value} (h : ForgettableU D Δ Γ μ (BC.LftSet.filterLe Γ.ctx μ' Α) Y U inside v)
    (hd : BC.LftDead Γ.ctx μ') :
    ForgettableU D Δ Γ μ Α' Y U inside v :=
  h.change_alpha_wc (.filterLe_dead hd)

/-- `Forgettable.of_empty_alpha` for any binding budget. -/
theorem ForgettableU.of_empty_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside : Bool} {v : Value}
    (h : ForgettableU D Δ Γ μ ∅ Y U inside v) :
    ForgettableU D Δ Γ μ Α Y U inside v :=
  h.mono_alpha (Finset.empty_subset _)

/-- `Forgettable.of_shrLoan_alpha` for any binding budget (witnesses outside the cover of both
    budgets). -/
theorem ForgettableU.of_shrLoan_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime} {inside vis : Bool}
    {β : Option Lifetime} {v : Value}
    (h : ForgettableU D Δ Γ μ (if vis = true then insert β Α else Α) Y U inside v)
    (hguard : vis = true → BC.LftDead Γ.ctx β ∨
      ∃ γ ∈ Α, (∀ a, γ = some a → a ∉ Forgettable.witnessCover Γ (Y + U) v) ∧
        BC.LftLe Γ.ctx β γ) :
    ForgettableU D Δ Γ μ Α Y U inside v := by
  refine h.change_alpha_wc (fun b hb => ?_)
  by_cases hvt : vis = true
  case pos =>
    rw [if_pos hvt] at hb
    rcases Finset.mem_insert.mp hb with hbeq | hbΑ
    case inl =>
      subst hbeq
      rcases hguard hvt with hdead | hex
      · exact Or.inl hdead
      · exact Or.inr (Or.inr hex)
    case inr => exact Or.inr (Or.inl hbΑ)
  case neg =>
    rw [if_neg hvt] at hb
    exact Or.inr (Or.inl hb)

/-- **Enlarging the budgets** of a forgettability derivation: the budgets of its parts and
    of its chains only grow (the funding and binding budgets independently). -/
theorem ForgettableU.mono_budget {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y Y' U U' : Multiset Lifetime} {inside : Bool}
    {v : Value} (h : ForgettableU D Δ Γ μ Α Y U inside v) (hY : Y ≤ Y') (hU : U ≤ U') :
    ForgettableU D Δ Γ μ Α Y' U' inside v := by
  revert Y' U'
  apply ForgettableU.rec (t := h)
    (motive := fun Γ μ Α Y U inside v _ =>
      ∀ Y' U' : Multiset Lifetime, Y ≤ Y' → U ≤ U' → ForgettableU D Δ Γ μ Α Y' U' inside v)
  case fnPtr =>
    intros
    exact .fnPtr (by assumption)
  case ifThenElse =>
    intros
    rename_i he _ ht ih Y' U' hY' hU'
    exact .ifThenElse he (ih Y' U' hY' hU') (ht.mono_budget hU')
  case lit =>
    intros
    exact .lit (by assumption)
  case var =>
    intros
    exact .var (by assumption) (by assumption)
  case tuple =>
    intros
    rename_i hv hlenY hsumY hfund hlenU hsumU hUs hk _ Y' U' hY' hU'
    exact .tuple hv hlenY (le_trans hsumY hY') hfund hlenU (le_trans hsumU hU') hUs hk
  case mutBorrow =>
    intros
    rename_i hv hY₁ hcs hch hnf _ ih Y' U' hY' hU'
    exact .mutBorrow hv (le_trans hY₁ hU') hcs hch hnf (ih Y' U' hY' hU')
  case deadMutBorrow =>
    intros
    exact .deadMutBorrow (by assumption) (by assumption)
  case mutLoan =>
    intros
    rename_i hv hbc Y' U' hY' hU'
    exact .mutLoan hv (hbc.mono_budget hU')
  case cyclicMutLoan =>
    intros
    rename_i hv hbc Y' U' hY' hU'
    exact .cyclicMutLoan hv (hbc.mono_budget hU')
  case cyclicMutBorrow =>
    intros
    rename_i hv hY₁ hcs hch _ ih Y' U' hY' hU'
    exact .cyclicMutBorrow hv (le_trans hY₁ hU') hcs hch
      (ih _ _ (add_le_add le_rfl hY') (add_le_add le_rfl hU'))
  case virtualMutLoan =>
    intros
    rename_i hv hbc _ ih Y' U' hY' hU'
    exact .virtualMutLoan hv (hbc.mono_budget hU') (ih Y' U' hY' hU')
  case fakeMutLoan =>
    intros
    rename_i hv hallow _ ih Y' U' hY' hU'
    exact .fakeMutLoan hv hallow (ih Y' U' hY' hU')
  case shrLoan =>
    intros
    rename_i hv hvis _ ih Y' U' hY' hU'
    exact .shrLoan hv hvis (ih Y' U' hY' hU')
  case shrBorrow =>
    intros
    exact .shrBorrow (by assumption)
  case deadShrBorrow =>
    intros
    exact .deadShrBorrow (by assumption)
  case resLoan =>
    intros
    rename_i hv hY₁ hcs hch hnf _ hbc ih Y' U' hY' hU'
    exact .resLoan hv (le_trans hY₁ hU') hcs hch hnf (ih Y' U' hY' hU') (hbc.mono_budget hU')
  case resBorrow =>
    intros
    rename_i hv hbcT hbcF Y' U' hY' hU'
    exact .resBorrow hv (fun h => (hbcT h).mono_budget hU') (fun h => (hbcF h).mono_budget hU')
  case activatedResLoan =>
    intros
    rename_i hv hnf hbc _ ih Y' U' hY' hU'
    exact .activatedResLoan hv hnf (hbc.mono_budget hU') (ih Y' U' hY' hU')
  case ghost =>
    intros
    rename_i hv _ ih Y' U' hY' hU'
    exact .ghost hv (ih Y' U' hY' hU')
  case activatedResBorrow =>
    intros
    rename_i hv hbc _ ih Y' U' hY' hU'
    exact .activatedResBorrow hv (hbc.mono_budget hU') (ih Y' U' hY' hU')
  case cyclicResLoan =>
    intros
    rename_i hv hbc Y' U' hY' hU'
    exact .cyclicResLoan hv (hbc.mono_budget hU')
  case cyclicResBorrow =>
    intros
    rename_i hv hbc Y' U' hY' hU'
    exact .cyclicResBorrow hv (hbc.mono_budget hU')
  case box =>
    intros
    rename_i hv _ ih Y' U' hY' hU'
    exact .box hv (ih Y' U' hY' hU')
  case adt =>
    intros
    rename_i hv hd hshape hlenτ hm hlenvs hclause hnil hγ hγcs hΓ' hlenY hlenU hconsY hnconsY hUs
      hk _ Y' U' hY' hU'
    exact .adt hv hd hshape hlenτ hm hlenvs
      (fun hc => by
        obtain ⟨αs, hsome, hlenα, hforget⟩ := hclause hc
        exact ⟨αs, hsome, hlenα, hforget.mono_budget hU'⟩) hnil hγ hγcs hΓ' hlenY hlenU
      (fun hc => ⟨le_trans (hconsY hc).1 hY', le_trans (hconsY hc).2.1 hU', (hconsY hc).2.2⟩)
      hnconsY hUs hk
  case bot =>
    intros
    exact .bot (by assumption)

/-- **Enlarging the budget** of a forgettability derivation at `U = Y`
    (`ForgettableU.mono_budget`). -/
theorem Forgettable.mono_budget {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y Y' : Multiset Lifetime} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ μ Α Y inside v) (hY : Y ≤ Y') :
    Forgettable D Δ Γ μ Α Y' inside v :=
  ForgettableU.mono_budget h hY hY

/-- The root budget of a value is that of another value with the same hidden lifetimes. -/
theorem Forgettable.of_hiddenOf_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool} {v w : Value}
    (h : Forgettable D Δ Γ μ Α w.hiddenOf inside v)
    (heq : v.hiddenOf = w.hiddenOf) :
    Forgettable D Δ Γ μ Α v.hiddenOf inside v :=
  heq ▸ h

/-- The root budget of a value whose hidden lifetimes grew. -/
theorem Forgettable.of_hiddenOf_le {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool} {v w : Value}
    (h : Forgettable D Δ Γ μ Α w.hiddenOf inside v)
    (hle : w.hiddenOf ≤ v.hiddenOf) :
    Forgettable D Δ Γ μ Α v.hiddenOf inside v :=
  h.mono_budget hle

/-- `Forgettable.of_hiddenOf_eq` for a derivation stated with `ForgettableU` (both budgets
    `hidden(w)`). -/
theorem ForgettableU.of_hiddenOf_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool} {v w : Value}
    (h : ForgettableU D Δ Γ μ Α w.hiddenOf w.hiddenOf inside v)
    (heq : v.hiddenOf = w.hiddenOf) :
    Forgettable D Δ Γ μ Α v.hiddenOf inside v :=
  Forgettable.of_hiddenOf_eq h heq

/-- `Forgettable.of_hiddenOf_le` for a derivation stated with `ForgettableU` (both budgets
    `hidden(w)`). -/
theorem ForgettableU.of_hiddenOf_le {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool} {v w : Value}
    (h : ForgettableU D Δ Γ μ Α w.hiddenOf w.hiddenOf inside v)
    (hle : w.hiddenOf ≤ v.hiddenOf) :
    Forgettable D Δ Γ μ Α v.hiddenOf inside v :=
  Forgettable.of_hiddenOf_le h hle

/-- Retargeting `Α` retargets its filter below `μ`. -/
theorem BC.LftSet.filterLe_retarget {Γ : BC.LftCtx} {μ : Option Lifetime} {Α Α' : BC.LftSet}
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
theorem BC.LftSet.filterLe_ctxLe_retarget {Γ Γ' : BC.LftCtx} (hΓ : BC.Ctx.Le Γ Γ')
    {μ : Option Lifetime} {Α : BC.LftSet} :
    ∀ β ∈ BC.LftSet.filterLe Γ μ Α,
      BC.LftDead Γ' β ∨ ∃ γ ∈ BC.LftSet.filterLe Γ' μ Α, BC.LftLe Γ' β γ := by
  intro β hβ
  rcases BC.LftSet.filterLe_ctxLe hΓ β hβ with hmem | hdead
  · exact Or.inr ⟨β, hmem, BC.LftLe.refl rfl⟩
  · exact Or.inl hdead

/-- The filter below `μ` retargets to the set it filters. -/
theorem BC.LftSet.filterLe_retarget_self {Γ : BC.LftCtx} {μ : Option Lifetime}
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
    same hypothesis. A `HasType` premise binds hidden lifetimes of the typed payload
    (forbidden as retargeting witnesses), hence the witnesses must not be hidden in `v`.

    The `LftDead Γ β` disjunct is exactly what
    `Subtype-SharedLoan-Dead-Left` needs: dropping an enclosing shared loan of a
    dead lifetime moves the payload from `insert α Α` back to `Α`. It carries
    **no** `allowDead` condition, and that is the point of the clause's liveness
    requirement on the justifier: a *dead* `β` is never anybody's justifier, so
    removing it from `Α` cannot strand a hidden loan, whatever the mode. -/
theorem Value.WellFormed.change_alpha_core {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ Α allowDead)
    (hΑ : AlphaRetargetHidden Γ v.hiddenOf.toFinset Α Α') :
    v.WellFormed D Δ Γ Α' allowDead := by
  have key : ∀ n, ∀ {v : Value} {Α Α' : BC.LftSet} {allowDead : Bool} {S : Finset Lifetime},
      v.WellFormed D Δ Γ Α allowDead → (∀ γ ∈ v.hiddenOf, γ ∈ S) →
      AlphaRetargetHidden Γ S Α Α' →
      sizeOf v < n → v.WellFormed D Δ Γ Α' allowDead := by
    intro n
    induction n with
    | zero =>
        intro v Α Α' allowDead S hwf hS hΑ hsize
        omega
    | succ n ih =>
        intro v Α Α' allowDead S hwf hS hΑ hsize
        have hΑw := hΑ.weak
        have listKey : ∀ vs : List Value, (∀ w ∈ vs, ∀ γ ∈ w.hiddenOf, γ ∈ S) →
            Values.WellFormed D Δ Γ Α vs allowDead →
            sizeOf vs < n + 1 →
            Values.WellFormed D Δ Γ Α' vs allowDead := by
          intro vs
          induction vs with
          | nil => intro _ _ _; trivial
          | cons w ws ihTail =>
              intro hsub hws hsz
              exact ⟨ih hws.1 (hsub w (List.mem_cons_self ..)) hΑ (by simp at hsz; omega),
                ihTail (fun u hu => hsub u (List.mem_cons_of_mem _ hu)) hws.2
                  (by simp at hsz ⊢; omega)⟩
        cases v with
        | lit q lv => trivial
        | fnPtr _ _ _ _ => exact hwf
        | ifThenElse s b v τ_i_0 τ =>
            simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained] at hS
            exact ⟨ih hwf.1 hS hΑ (by simp at hsize; omega), hwf.2⟩
        | var name w =>
            simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained] at hS
            obtain ⟨τ, hlookup, hwfInner, htype, hfrozen, hwfτ, hforget⟩ := hwf
            exact ⟨τ, hlookup,
              ih hwfInner hS hΑ (by simp_all; omega),
              htype.retarget_alpha_hidden hS hΑ, hfrozen, hwfτ, hforget⟩
        | tuple vs =>
            refine listKey vs (fun w hw γ hγ => ?_) hwf (by
              simp only [Value.tuple.sizeOf_spec] at hsize; omega)
            simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained] at hS
            exact hS γ (mem_hiddenOf_foldl hw hγ)
        | mutLoan _ _ _ _ _ _ =>
            exact ⟨hwf.1, hwf.2.1, hwf.2.2.1.retarget_alpha hΑw,
              hwf.2.2.2.1, hwf.2.2.2.2⟩
        | mutBorrow _ _ _ _ _ w =>
            simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained] at hS
            exact ⟨hwf.1, hwf.2.1, hwf.2.2.1,
              ih hwf.2.2.2.1 hS (hΑ.filterLe _) (by simp at hsize; omega),
              hwf.2.2.2.2⟩
        | resLoan =>
            simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained] at hS
            obtain ⟨ha, hb, hab, hc, hcp, hpf, hs, hh, hvis, hp, hf, hts⟩ := hwf
            exact ⟨ha, hb, hab,
              ih hc hS (hΑ.filterLe _) (by simp at hsize; omega),
              hcp, hpf, hs.retarget_alpha hΑw,
              fun hr => ⟨(hh hr).1, (hh hr).2.1,
                (hh hr).2.2.change_alpha_core (hΑ.filterLe _)
                  (by simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext]) hS hS⟩,
              hvis, hp, hf, hts⟩
        | resBorrow =>
            obtain ⟨ha, hb, hab, hres, hs, hc, hpin, hp, hf, hts⟩ := hwf
            exact ⟨ha, hb, hab, hres,
              hs.retarget_alpha (BC.LftSet.filterLe_retarget hΑw), hc, hpin, hp, hf, hts⟩
        | activatedResLoan a τ_p τ_c b τ_f inner ηs =>
            have hS' : ∀ γ ∈ inner.hiddenOf, γ ∈ S := fun γ hγ => hS γ (by
              simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, Multiset.mem_add] at hγ ⊢
              tauto)
            exact ⟨hwf.1, hwf.2.1,
              ih hwf.2.2.1 hS' hΑ (by simp at hsize; omega),
              hwf.2.2.2.retarget_alpha_hidden hS' hΑ⟩
        | ghost inner ηs =>
            have hS' : ∀ γ ∈ inner.hiddenOf, γ ∈ S := fun γ hγ => hS γ (by
              simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, Multiset.mem_add] at hγ ⊢
              tauto)
            exact ih (v := inner) hwf hS' hΑ (by simp only [Value.ghost.sizeOf_spec] at hsize; omega)
        | activatedResBorrow =>
            simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained] at hS
            exact ⟨hwf.1, ih hwf.2.1 hS hΑ (by simp at hsize; omega),
              hwf.2.2.retarget_alpha_hidden hS hΑ⟩
        | cyclicResLoan =>
            exact ⟨hwf.1, hwf.2.1, hwf.2.2.1.retarget_alpha hΑw, hwf.2.2.2⟩
        | cyclicResBorrow =>
            exact ⟨hwf.1,
              CyclicCover.retarget hwf.2.1 (BC.LftSet.filterLe_retarget hΑw), hwf.2.2.1,
              hwf.2.2.2.1,
              hwf.2.2.2.2.1.retarget_alpha (BC.LftSet.filterLe_retarget hΑw),
              hwf.2.2.2.2.2⟩
        | deadMutBorrow _ _ _ _ _ => exact hwf
        | cyclicMutLoan _ _ _ _ _ _ =>
            exact ⟨hwf.1, CyclicCover.retarget hwf.2.1 hΑw,
              hwf.2.2.1.retarget_alpha hΑw, hwf.2.2.2.1, hwf.2.2.2.2⟩
        | cyclicMutBorrow _ _ _ _ _ _ _ w => exact hwf
        | virtualMutLoan α₀ α w τ_f τs =>
            simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained] at hS
            exact ⟨ih hwf.1 hS hΑ (by simp_all; omega), hwf.2.1,
              hwf.2.2.1.retarget_alpha_hidden hS
                (hΑ.ctxLe (BC.Ctx.Le.kill_self Γ (some α₀))),
              hwf.2.2.2.1.retarget_alpha hΑw,
              hwf.2.2.2.2.1.change_alpha_core hΑ
                (by simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext]) hS hS,
              hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2⟩
        | fakeMutLoan α w =>
            simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained] at hS
            change w.WellFormed D Δ Γ Α allowDead at hwf
            have hwSize : sizeOf w < n := by
              have hwBound :
                  sizeOf w + 1 ≤ sizeOf (Value.fakeMutLoan α w) := by
                simp only [Value.fakeMutLoan.sizeOf_spec]
                omega
              omega
            exact ih (v := w) hwf hS hΑ hwSize
        | shrLoan vis ℓ α w =>
            simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained] at hS
            have hwSize : sizeOf w < n := by
              have hwBound :
                  sizeOf w + 1 ≤ sizeOf (Value.shrLoan vis ℓ α w) := by
                simp only [Value.shrLoan.sizeOf_spec]
                omega
              omega
            refine ⟨fun hvis => ?_, ih hwf.2 hS ?_ hwSize⟩
            · rcases hwf.1 hvis with hdead | ⟨γ, hγ, hle, hnd⟩
              · exact Or.inl hdead
              · rcases hΑw γ hγ with hdeadγ | ⟨δ, hδ, hle'⟩
                · exact absurd hdeadγ hnd
                · exact Or.inr ⟨δ, hδ, BC.LftLe.trans hle hle',
                    fun hdδ => hnd (BC.LftDead.leDead hdδ hle')⟩
            · cases vis with
              | false => exact hΑ
              | true => exact hΑ.insert _
        | shrBorrow _ _ _ _ _ => exact hwf
        | deadShrBorrow _ _ _ => exact hwf
        | box w =>
            simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained] at hS
            change w.WellFormed D Δ Γ Α allowDead at hwf
            have hwSize : sizeOf w < n := by
              have hwBound : sizeOf w + 1 ≤ sizeOf (Value.box w) := by
                simp only [Value.box.sizeOf_spec]
                omega
              omega
            exact ih (v := w) hwf hS hΑ hwSize
        | bot wopt τ =>
            cases wopt with
            | none => exact hwf
            | some w =>
                simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained] at hS
                exact ⟨hwf.1.change_alpha_core hΑ
                  (by simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext]) hS hS, hwf.2.1,
                  ih hwf.2.2.1 hS hΑ (by simp_all; omega), hwf.2.2.2⟩
        | adt T n? cons αs τs vs ηs =>
            simp only [Value.WellFormed] at hwf ⊢
            obtain ⟨⟨T_d, hd, hshape, hα, hτ, hmatch⟩, hvs, hwfa⟩ := hwf
            have hsub : ∀ w ∈ vs, ∀ γ ∈ w.hiddenOf, γ ∈ S := by
              intro w hw γ hγ
              have hm := mem_hiddenOf_foldl hw hγ
              refine hS γ ?_
              simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, Multiset.mem_add,
                Finset.mem_val, Finset.mem_union] at hm ⊢
              tauto
            have hvsSize : sizeOf vs < n + 1 := by
              simp only [Value.adt.sizeOf_spec] at hsize
              omega
            refine ⟨⟨T_d, hd, hshape, hα, hτ, ?_⟩, listKey vs hsub hvs hvsSize, hwfa⟩
            obtain ⟨hmlt, hconsη, hrest⟩ := hmatch
            refine ⟨hmlt, hconsη, fun τf hτf => ?_⟩
            obtain ⟨hlen, hcompat, hcons⟩ := hrest τf hτf
            refine ⟨hlen, hcompat, fun hc => ?_⟩
            obtain ⟨hαs, hη, hhas⟩ := hcons hc
            exact ⟨hαs, hη, fun k hk hk' => (hhas k hk hk').retarget_alpha_hidden
              (hsub _ (List.getElem_mem _)) hΑ⟩
  exact key (sizeOf v + 1) h (fun γ hγ => Multiset.mem_toFinset.mpr hγ) hΑ
    (Nat.lt_succ_self _)

/-- `Value.WellFormed.change_alpha_core` with the usual retargeting hypothesis, provided no
    lifetime of `Α'` is hidden in `v`. -/
theorem Value.WellFormed.change_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ Α allowDead)
    (hΑ : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ)
    (hnf : ∀ γ ∈ Α', ∀ a, γ = some a → a ∉ v.hiddenOf) :
    v.WellFormed D Δ Γ Α' allowDead :=
  h.change_alpha_core (.of_notHidden hΑ fun γ hγ a ha hm => hnf γ hγ a ha
    (Multiset.mem_toFinset.mp hm))

/-- **Relaxing the enclosing shared-loan set upwards.** The special case of
    `Value.WellFormed.change_alpha` in which no lifetime is dropped: every
    lifetime of `Α` is replaced by one above it in `Α'`. -/
theorem Value.WellFormed.relax_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ Α allowDead)
    (hΑ : ∀ β ∈ Α, ∃ γ ∈ Α', BC.LftLe Γ β γ)
    (hnf : ∀ γ ∈ Α', ∀ a, γ = some a → a ∉ v.hiddenOf) :
    v.WellFormed D Δ Γ Α' allowDead :=
  h.change_alpha (fun β hβ => Or.inr (hΑ β hβ)) hnf

/-- Well-formedness only ever *weakens* as the enclosing shared-loan set grows:
    the set is tested positively, by the hidden shared loan's subsumption side
    condition. -/
theorem Value.WellFormed.mono_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {allowDead : Bool} {v : Value}
    (h : v.WellFormed D Δ Γ Α allowDead) (hsub : Α ⊆ Α') :
    v.WellFormed D Δ Γ Α' allowDead :=
  h.change_alpha_core (.of_kept fun _ hβ => Or.inr (hsub hβ))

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
  h.change_alpha_core (fun β hβ => Or.inl (hdead β hβ))

/-- The list counterpart of `Value.WellFormed.change_alpha`. -/
theorem Values.WellFormed.change_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (h : Values.WellFormed D Δ Γ Α vs allowDead)
    (hΑ : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ)
    (hnf : ∀ γ ∈ Α', ∀ a, γ = some a → ∀ w ∈ vs, a ∉ w.hiddenOf) :
    Values.WellFormed D Δ Γ Α' vs allowDead := by
  induction vs with
  | nil => trivial
  | cons w ws ih =>
      exact ⟨h.1.change_alpha hΑ (fun γ hγ a ha => hnf γ hγ a ha w (List.mem_cons_self ..)),
        ih h.2 (fun γ hγ a ha u hu => hnf γ hγ a ha u (List.mem_cons_of_mem _ hu))⟩

/-- The list counterpart of `Value.WellFormed.relax_alpha`. -/
theorem Values.WellFormed.relax_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (h : Values.WellFormed D Δ Γ Α vs allowDead)
    (hΑ : ∀ β ∈ Α, ∃ γ ∈ Α', BC.LftLe Γ β γ)
    (hnf : ∀ γ ∈ Α', ∀ a, γ = some a → ∀ w ∈ vs, a ∉ w.hiddenOf) :
    Values.WellFormed D Δ Γ Α' vs allowDead :=
  h.change_alpha (fun β hβ => Or.inr (hΑ β hβ)) hnf

/-- The list counterpart of `Value.WellFormed.mono_alpha`. -/
theorem Values.WellFormed.mono_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {allowDead : Bool} {vs : List Value}
    (h : Values.WellFormed D Δ Γ Α vs allowDead) (hsub : Α ⊆ Α') :
    Values.WellFormed D Δ Γ Α' vs allowDead := by
  induction vs with
  | nil => trivial
  | cons w ws ih => exact ⟨h.1.mono_alpha hsub, ih h.2⟩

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
    Values.WellFormed D Δ Γ ∅ vs allowDead := by
  induction vs with
  | nil => trivial
  | cons w ws ih => exact ⟨h.1.to_empty_alpha hdead, ih h.2⟩


/-- `latestFuture` of well-formed types is well formed. -/
theorem BC.Value.WellFormed.latestFuture {D : BC.DeclCtx} {Δ : TyVarCtx}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hf : τ_f.WellFormed D Δ.toBC)
    (hs : ∀ τ ∈ τs, τ.WellFormed D Δ.toBC) :
    (latestFuture τ_f τs).WellFormed D Δ.toBC := by
  induction τs generalizing τ_f with
  | nil => exact hf
  | cons τ τs ih =>
      exact ih (hs τ (by simp)) (fun τ' hτ' => hs τ' (by simp [hτ']))

/-- LLBCα forgettability is preserved between mutually weakening lifetime contexts
    (`ForgettableU.equiv`: the contexts `ext(Γ)` and `ext(Γ')` are equivalent). -/
theorem Forgettable.mono {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx} {μ : Option Lifetime}
    {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool} {v : Value}
    (h : Forgettable D Δ (.ext Γ) μ Α Y inside v)
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hΓ'Γ : BC.Ctx.Le Γ' Γ) :
    Forgettable D Δ (.ext Γ') μ Α Y inside v :=
  h.equiv ⟨hΓΓ', hΓ'Γ, rfl, subset_rfl⟩

/-- The (*) conditions survive a change between two contexts deriving the same
    orderings (each a weakening of the other): both contexts have the same live
    lifetimes, and so do their extensions by the opened constraints `C₀`. -/
theorem FnPtrStar.mono_equiv {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {f_d : BC.FunDecl} {τ_fn_0 : BC.Value} {τs : List BC.Value}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hΓ'Γ : BC.Ctx.Le Γ' Γ)
    (h : FnPtrStar D Δ Γ f_d τ_fn_0 τs) : FnPtrStar D Δ Γ' f_d τ_fn_0 τs := by
  obtain ⟨hval, hfresh⟩ := h
  have liveOf : ∀ {A B : BC.LftCtx}, BC.Ctx.Le B A → ∀ a, BC.LftLive A a → BC.LftLive B a := by
    intro A B hBA a ha
    by_contra hn
    cases hBA.2 a hn with
    | mem hd => exact hd ha
  have hlive := liveOf hΓ'Γ
  have hlive' := liveOf hΓΓ'
  have hlfts : Γ'.lifetimes = Γ.lifetimes := by
    ext x
    rw [BC.LftCtx.mem_lifetimes_iff_live, BC.LftCtx.mem_lifetimes_iff_live]
    exact ⟨hlive' x, hlive x⟩
  refine ⟨fun τ hτ => (hval τ hτ).mono hlive, ?_⟩
  intro n C₀ τs_fn τ' heq γ hγ j τ_j hj
  have hγ₀ : Γ.fresh γ := BC.LftCtx.fresh_iff.mpr
    (fun h => BC.LftCtx.fresh_iff.mp hγ (hlive γ h))
  obtain ⟨βs, τ'_j, hfr, hinst, hw, hmove, hforget⟩ := hfresh n C₀ τs_fn τ' heq γ hγ₀ j τ_j hj
  have hβ : ∀ {A : BC.LftCtx}, A.lifetimes = Γ.lifetimes → ∀ β ∈ βs, β ∉ A.live := by
    intro A hA β hβ hl
    refine hfr.not_mem hβ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ ?_)))
    rw [← hA, BC.LftCtx.mem_lifetimes_iff_live]
    exact hl
  have hext := hΓΓ'.extend (hβ rfl) (BC.LftVarConstraint.openFree (βs.map some) C₀)
  have hext' := hΓ'Γ.extend (hβ hlfts) (BC.LftVarConstraint.openFree (βs.map some) C₀)
  have hend := replaceDead_congr (γ := γ) (fun a => ⟨hext'.lftDead, hext.lftDead⟩) τ_j
  exact ⟨βs, τ'_j, by rwa [hlfts], hinst.trans hend.symm, hw, hmove,
    fun hc => (hforget hc).mono (BC.Ctx.Le.freshBelow hext (liveOf hext') γ)⟩

/-- The signature condition survives a change between two contexts deriving the
    same orderings: they have the same lifetimes and the same dead lifetimes. -/
theorem FnPtrSig.mono_equiv {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {allowDead : Bool} {f_d : BC.FunDecl} {τs : List BC.Value} {τ_fn : BC.Value}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hΓ'Γ : BC.Ctx.Le Γ' Γ)
    (h : FnPtrSig D Δ Γ allowDead f_d τs τ_fn) : FnPtrSig D Δ Γ' allowDead f_d τs τ_fn := by
  have liveOf : ∀ {A B : BC.LftCtx}, BC.Ctx.Le B A → ∀ a, BC.LftLive A a → BC.LftLive B a := by
    intro A B hBA a ha
    by_contra hn
    cases hBA.2 a hn with
    | mem hd => exact hd ha
  have hlfts : Γ'.lifetimes = Γ.lifetimes := by
    ext x
    rw [BC.LftCtx.mem_lifetimes_iff_live, BC.LftCtx.mem_lifetimes_iff_live]
    exact ⟨liveOf hΓΓ' x, liveOf hΓ'Γ x⟩
  have hdead : ∀ α : Option Lifetime, BC.LftDead Γ' α ↔ BC.LftDead Γ α := by
    intro α
    constructor
    · intro hd
      cases hd with
      | mem hn => exact hΓ'Γ.2 _ hn
      | empty => exact .empty
    · intro hd
      cases hd with
      | mem hn => exact hΓΓ'.2 _ hn
      | empty => exact .empty
  have hendLft : Γ'.endLft = Γ.endLft := by
    funext α
    simp only [BC.LftCtx.endLft, hdead]
  have hend : BC.Value.endDeadLifetimes Γ' = BC.Value.endDeadLifetimes Γ := by
    funext τ
    simp only [BC.Value.endDeadLifetimes, hdead]
  obtain ⟨n, C, τs_fn, τ', hτ, βs, κs, hfr, hlen, hs, hv⟩ := h
  refine ⟨n, C, τs_fn, τ', hτ, βs, κs, by rwa [hlfts], hlen, hs.mono hΓΓ', ?_⟩
  rw [hendLft, hend]
  exact hv.mono (liveOf hΓ'Γ)

/-- Context change between two contexts deriving the same orderings preserves the
    well-formedness of a function pointer, in both modes. -/
theorem Value.WellFormed.fnPtr_mono_equiv {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hΓ'Γ : BC.Ctx.Le Γ' Γ)
    (hwf : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ' Α allowDead := by
  obtain ⟨f_d, hf, -⟩ := id hwf
  have hstar := Value.WellFormed.fnPtr_star hf hwf
  have hdead : ∀ α : Option Lifetime, BC.LftDead Γ' α ↔ BC.LftDead Γ α := by
    intro α
    constructor
    · intro hd
      cases hd with
      | mem hn => exact hΓ'Γ.2 _ hn
      | empty => exact .empty
    · intro hd
      cases hd with
      | mem hn => exact hΓΓ'.2 _ hn
      | empty => exact .empty
  have hend : BC.Value.endDeadLifetimes Γ' = BC.Value.endDeadLifetimes Γ := by
    funext τ
    simp only [BC.Value.endDeadLifetimes, hdead]
  refine Value.WellFormed.fnPtr_of_star hf hwf
    ((hwf.fnPtr_sig0 hf).mono_equiv hΓΓ' hΓ'Γ)
    (fun n C₀ τs_fn τ' heq j τ_j hj hF => hF.mono hΓΓ' (fun x hx => ?_) (fun x hx => ?_)) ?_
    (hwf.fnPtr_pin.1.equiv_ext hΓΓ' hΓ'Γ)
  · exact Finset.mem_union_right _ (BC.Values.mem_foldl_allLifetimes_iff.mpr
      (Or.inr ⟨τ_j, List.mem_of_getElem? hj, hx⟩))
  · subst heq
    simp only [BC.Value.allLifetimes, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl hx))
  rw [hend]
  exact hstar.mono_equiv hΓΓ' hΓ'Γ

/-- A lifetime `x` reached by a lifetime map only from `x` itself does not occur
    after the map when it does not occur before (layout annotations included). -/
theorem not_mem_allLifetimes_mapOpt {g : Option Lifetime → Option Lifetime}
    {x : Lifetime} (hg : ∀ o, g o = some x → o = some x) (τ : BC.Value)
    (h : x ∉ τ.allLifetimes) : x ∉ (τ.mapOptLifetimes g).allLifetimes := by
  have hv : ∀ a : Option BC.LftVar, x ∉ BC.LftVar.freeLifetimes a →
      x ∉ BC.LftVar.freeLifetimes (BC.LftVar.mapFree g a) := by
    intro a ha hm
    rcases a with _ | (b | b)
    · simp only [BC.LftVar.mapFree] at hm
      cases hgo : g none with
      | none =>
          rw [hgo] at hm
          simp [BC.LftVar.ofOpt, BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hm
      | some y =>
          rw [hgo] at hm
          simp [BC.LftVar.ofOpt, BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hm
          subst hm
          cases hg none hgo
    · simp only [BC.LftVar.mapFree] at hm
      cases hgo : g (some b) with
      | none =>
          rw [hgo] at hm
          simp [BC.LftVar.ofOpt, BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hm
      | some y =>
          rw [hgo] at hm
          simp [BC.LftVar.ofOpt, BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hm
          subst hm
          have := hg _ hgo
          simp only [Option.some.injEq] at this
          subst this
          exact ha (by simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?])
    · simp [BC.LftVar.mapFree, BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hm
  have hC : ∀ C : List BC.LftVarConstraint, x ∉ BC.LftVarConstraint.lifetimes C →
      x ∉ BC.LftVarConstraint.lifetimes (BC.LftVarConstraint.mapFree g C) := by
    intro C hC hm
    obtain ⟨c, hc, hm⟩ := BC.LftVarConstraint.mem_lifetimes_iff.mp hm
    simp only [BC.LftVarConstraint.mapFree, List.mem_map] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := hc
    rcases hm with hm | hm
    · exact hv c₀.shorter (fun h' => hC (BC.LftVarConstraint.mem_lifetimes_iff.mpr
        ⟨c₀, hc₀, Or.inl h'⟩)) hm
    · exact hv c₀.longer (fun h' => hC (BC.LftVarConstraint.mem_lifetimes_iff.mpr
        ⟨c₀, hc₀, Or.inr h'⟩)) hm
  have hlist : ∀ (τs : List BC.Value), (∀ τ ∈ τs, x ∉ τ.allLifetimes →
      x ∉ (τ.mapOptLifetimes g).allLifetimes) →
      x ∉ τs.foldl (fun acc τ => acc ∪ τ.allLifetimes) ∅ →
      x ∉ (τs.map (BC.Value.mapOptLifetimes g)).foldl
        (fun acc τ => acc ∪ τ.allLifetimes) ∅ := by
    intro τs ih h hx
    obtain ⟨τ, hτ, hxτ⟩ := (BC.Values.mem_foldl_allLifetimes_iff.mp hx).resolve_left
      (Finset.notMem_empty x)
    obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
    exact ih τ₀ hτ₀ (fun h' => h (BC.Values.mem_foldl_allLifetimes_iff.mpr
      (Or.inr ⟨τ₀, hτ₀, h'⟩))) hxτ
  induction τ using BC.Value.induct with
  | lit | var | symbolic => simp [BC.Value.mapOptLifetimes, BC.Value.allLifetimes]
  | tuple τs ih =>
      simp only [BC.Value.mapOptLifetimes, BC.Value.allLifetimes] at h ⊢; exact hlist τs ih h
  | mutBorrow α p c ihp ihc =>
      simp only [BC.Value.mapOptLifetimes, BC.Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨⟨hv α h.1.1, ihp h.1.2⟩, ihc h.2⟩
  | shrBorrow α τ ih =>
      simp only [BC.Value.mapOptLifetimes, BC.Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨hv α h.1, ih h.2⟩
  | mutLoan α τ ih =>
      simp only [BC.Value.mapOptLifetimes, BC.Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨hv α h.1, ih h.2⟩
  | shrLoan α τ ih =>
      simp only [BC.Value.mapOptLifetimes, BC.Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨hv α h.1, ih h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      simp only [BC.Value.mapOptLifetimes, BC.Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨⟨⟨⟨hv α h.1.1.1.1, ihp h.1.1.1.2⟩, ihc h.1.1.2⟩, hv β h.1.2⟩, ihf h.2⟩
  | resBorrow α p β f ihp ihf =>
      simp only [BC.Value.mapOptLifetimes, BC.Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨⟨⟨hv α h.1.1.1, ihp h.1.1.2⟩, hv β h.1.2⟩, ihf h.2⟩
  | box τ ih =>
      simp only [BC.Value.mapOptLifetimes, BC.Value.allLifetimes] at h ⊢; exact ih h
  | bot τ ih =>
      simp only [BC.Value.mapOptLifetimes, BC.Value.allLifetimes] at h ⊢; exact ih h
  | adt T αs τs ih =>
      simp only [BC.Value.mapOptLifetimes, BC.Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      refine ⟨fun hm => ?_, hlist τs ih h.2⟩
      simp only [List.mem_toFinset, List.mem_flatMap, List.mem_map] at hm
      obtain ⟨_, ⟨a, ha, rfl⟩, hm⟩ := hm
      refine hv a (fun h' => h.1 ?_) (by simpa [BC.LftVar.freeLifetimes] using hm)
      simp only [List.mem_toFinset, List.mem_flatMap]
      exact ⟨a, ha, by simpa [BC.LftVar.freeLifetimes] using h'⟩
  | cons T n τs υs ihτ ihυ =>
      simp only [BC.Value.mapOptLifetimes, BC.Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨hlist τs ihτ h.1, hlist υs ihυ h.2⟩
  | fnPtr n C τs τ ihs ih =>
      simp only [BC.Value.mapOptLifetimes, BC.Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨⟨hC C h.1.1, hlist τs ihs h.1.2⟩, ih h.2⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [BC.Value.mapOptLifetimes, BC.Value.allLifetimes, Finset.mem_union,
        not_or] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩

/-- **Forgettability along a lifetime map, for any type.** The variant of
    `BC.Forgettable.mapLive` which does not require the lifetimes of the type to be
    live: the derivation is instantiated through the declaration binding the live
    lifetimes of `Ξ` (`BC.lftDecl`), so that the dead lifetimes of `Ξ` are sent to
    `∅` and the live ones along `σ`, which must send the constraints of `Ξ` to valid
    orderings of `Γ`. -/
theorem forgettable_mapKeep {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Ξ Γ : BC.LftCtx} {inside : Bool} {τ : BC.Value} (σ : Lifetime → Lifetime)
    (hc : ∀ c ∈ Ξ.constraints, BC.LftLe Γ (some (σ c.shorter)) (some (σ c.longer)))
    (ha : τ.WellFormed D Δ) (h : BC.Forgettable D Δ Ξ ∅ inside τ) :
    BC.Forgettable D Δ Γ ∅ inside
      (τ.mapOptLifetimes (fun α => (BC.keepIn Ξ.live α).map σ)) := by
  let F := Ξ.live
  let αs : List (Option Lifetime) := F.toList.map (fun β => some (σ β))
  have hdead : ∀ {α : Option Lifetime}, BC.LftDead Ξ α →
      BC.LftDead Γ (α.bind ((BC.lftDecl F).lftArg αs)) := by
    intro α hα
    cases hα with
    | empty => exact .empty
    | @mem a hn =>
        show BC.LftDead Γ ((BC.lftDecl F).lftArg αs a)
        rw [BC.lftDecl_lftArg_none hn]
        exact .empty
  have hlft : BC.LftSubstOk (BC.lftDecl F) αs Ξ Γ := by
    refine ⟨?_, hdead⟩
    intro α β hl
    induction hl with
    | refl he => exact .refl (congrArg (·.bind ((BC.lftDecl F).lftArg αs)) he)
    | @assum a b hcon =>
        show BC.LftLe Γ ((BC.lftDecl F).lftArg αs a) ((BC.lftDecl F).lftArg αs b)
        rw [BC.lftDecl_lftArg (σ := σ) (Ξ.liveValid ⟨a, b⟩ hcon).1,
          BC.lftDecl_lftArg (σ := σ) (Ξ.liveValid ⟨a, b⟩ hcon).2]
        exact hc _ hcon
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    | deadLe hd => exact .deadLe (hdead hd)
  have hok : BC.SubstOk D Δ Δ (BC.lftDecl F) αs [] Ξ Γ :=
    ⟨hlft, fun a hfa => by rw [BC.lftDecl_tyArg]; exact .var rfl hfa, by simp [BC.lftDecl],
      fun v hv => by simp at hv,
      fun a ha => Or.inr ha⟩
  rw [← BC.Value.mapOptLifetimes_id τ] at h ha
  have hs := BC.Forgettable.substDeclCS (T_d := BC.lftDecl F) (αs := αs) (ρs := []) hD h Γ hok ha
  have hαs : (αs.map BC.LftVar.ofOpt).map (·.map (BC.LftVar.shift 0)) =
      αs.map BC.LftVar.ofOpt :=
    BC.LftVar.map_map_ofOpt_shift 0 αs
  have hk : ∀ x, (BC.lftDecl F).substLftVar (αs.map BC.LftVar.ofOpt)
      (BC.LftVar.mapFree (fun α => α) x) =
      BC.LftVar.mapFree (fun α => (BC.keepIn Ξ.live α).map σ) x := by
    have hval : ∀ o : Option Lifetime,
        (BC.lftDecl F).substLftVar (αs.map BC.LftVar.ofOpt) (BC.LftVar.ofOpt o) =
          BC.LftVar.ofOpt ((BC.keepIn Ξ.live o).map σ) := by
      intro o
      cases o with
      | none => rfl
      | some a =>
          by_cases haF : a ∈ F
          · have hk : BC.keepIn Ξ.live (some a) = some a := by
              simp only [BC.keepIn, Option.bind_some]
              exact if_pos haF
            simp only [BC.LftVar.ofOpt, BC.TypeDecl.substLftVar, hk, Option.map_some]
            rw [← BC.TypeDecl.lftArg_map (f := BC.LftVar.ofOpt) rfl, BC.lftDecl_lftArg haF]
            rfl
          · have hk : BC.keepIn Ξ.live (some a) = none := by
              simp only [BC.keepIn, Option.bind_some]
              exact if_neg haF
            simp only [BC.LftVar.ofOpt, BC.TypeDecl.substLftVar, hk, Option.map_none,
              Option.map_some]
            rw [← BC.TypeDecl.lftArg_map (f := BC.LftVar.ofOpt) rfl, BC.lftDecl_lftArg_none haF]
            rfl
    intro x
    rcases x with _ | (a | b)
    · exact hval none
    · exact hval (some a)
    · rfl
  rwa [Finset.image_empty, BC.mapOptLifetimes_substDecl hαs hk] at hs

/-- Ending the dead lifetimes of a weaker context after those of a context whose
    dead lifetimes (among those of the type) are dead in it is ending them at once. -/
theorem endDead_endDead_of {A B : BC.LftCtx} {τ : BC.Value}
    (h : ∀ x ∈ τ.lifetimes, BC.LftDead B (some x) → BC.LftDead A (some x)) :
    (τ.endDeadLifetimes B).endDeadLifetimes A = τ.endDeadLifetimes A := by
  unfold BC.Value.endDeadLifetimes
  rw [BC.Value.mapOptLifetimesNoLayout_comp]
  refine mapOptNoLayout_congr_lifetimes (by simp [BC.LftDead.empty]) τ (fun x hx => ?_)
  by_cases hB : BC.LftDead B (some x)
  · simp [Function.comp, hB, h x hx hB, BC.LftDead.empty]
  · simp only [Function.comp, if_neg hB]

open Classical in
/-- **The (*) conditions survive any context weakening** `Γ ≤ Γ'`, the type arguments
    being ended in `Γ'` (`doc/Proofs/llbca.typ`, § Function pointers). The `γ`-clause at a target `γ` is obtained
    from the source clause at a lifetime `γ₀` fresh for everything, the opened
    lifetimes `β⃗` being re-chosen fresh for `Γ'` and `γ`: with `E = Γ ∪ {β⃗, C₀}` and
    `E' = Γ' ∪ {β⃗, C₀}`, the source instance is mapped along
    `σ = (γ₀ and the lifetimes live in E and dead in E') ↦ γ`, the lifetimes dead in
    `E_γ₀` being sent to `∅` (`forgettable_mapKeep`). Every constraint of `E_γ₀` is
    sent to a fact of `E'_γ`. -/
theorem FnPtrStar.mono {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {f_d : BC.FunDecl} {τ_fn_0 : BC.Value} {τs : List BC.Value}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (h : FnPtrStar D Δ Γ f_d τ_fn_0 τs) :
    FnPtrStar D Δ Γ' f_d τ_fn_0 (τs.map (BC.Value.endDeadLifetimes Γ')) := by
  obtain ⟨hval, hfresh⟩ := h
  refine ⟨?_, ?_⟩
  · -- validity
    intro τ hτ
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hτ
    exact BC.Value.AllValidLifetimes.endDead (fun _ _ h => h) (hval u hu)
  -- the `γ`-clause
  intro n C₀ τs_fn τ' heq γ hγ j τ_j hj
  obtain ⟨u, hu, rfl⟩ : ∃ u, τs[j]? = some u ∧ τ_j = u.endDeadLifetimes Γ' := by
    rw [List.getElem?_map] at hj
    cases hu : τs[j]? with
    | none => simp [hu] at hj
    | some u =>
        simp only [hu, Option.map_some, Option.some.injEq] at hj
        exact ⟨u, rfl, hj.symm⟩
  have hulive := BC.Value.lifetimes_allLive (hval u (List.mem_of_getElem? hu))
  obtain ⟨hCv, -, -⟩ := BC.Value.allLifetimes_fnPtr_components (n := n) (C := C₀)
    (τs := τs_fn) (τ := τ')
  rw [← heq] at hCv
  have hγΓ' : γ ∉ Γ'.live := BC.LftCtx.fresh_iff.mp hγ
  -- the source lifetime `γ₀`
  obtain ⟨γs, hγs⟩ := BC.Fresh.exists (Γ.lifetimes ∪ Γ'.lifetimes ∪ {γ}) 1
  obtain ⟨γ₀, rfl⟩ := List.length_eq_one_iff.mp hγs.1
  have hγ₀X := hγs.not_mem (List.mem_singleton_self γ₀)
  simp only [Finset.mem_union, Finset.mem_singleton, not_or,
    BC.LftCtx.mem_lifetimes_iff_live] at hγ₀X
  obtain ⟨⟨hγ₀Γ, hγ₀Γ'⟩, hγ₀γ⟩ := hγ₀X
  obtain ⟨βs₀, v, hfr₀, hinst₀, hw, hmove, hforget₀⟩ :=
    hfresh n C₀ τs_fn τ' heq γ₀ (BC.LftCtx.fresh_iff.mpr hγ₀Γ) j u hu
  obtain ⟨βs, hfr, hinst, hforget⟩ := gammaClause_rechoose (D := D) (Δ := Δ.toBC) (Γ := Γ)
    (γ := γ₀) (X := τ_fn_0.allLifetimes ∪ v.allLifetimes) (Γ'.lifetimes ∪ {γ})
    (P := f_d.forgetClause j = true)
    (fun x hx => Finset.mem_union_right _ hx) (fun x hx => Finset.mem_union_left _ (hCv x hx))
    (by rwa [← Finset.union_assoc]) hinst₀ hforget₀
  have hβ : ∀ β ∈ βs, β ∉ Γ.live ∧ β ≠ γ₀ ∧ β ∉ τ_fn_0.allLifetimes ∧ β ∉ v.allLifetimes ∧
      β ∉ Γ'.live ∧ β ≠ γ := by
    intro β hβ
    have := hfr.not_mem hβ
    simp only [Finset.mem_union, Finset.mem_singleton, not_or,
      BC.LftCtx.mem_lifetimes_iff_live] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2.1, this.1.2.2, this.2.1, this.2.2⟩
  set E := Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C₀) with hE
  set E' := Γ'.extend βs (BC.LftVarConstraint.openFree (βs.map some) C₀) with hE'
  have hEE' : BC.Ctx.Le E E' := hΓΓ'.extend (fun β hb => (hβ β hb).1) _
  have hEsub : ∀ x ∈ E.live, x ∈ Γ.live ∨ x ∈ βs := fun x hx => BC.LftCtx.mem_extend_live hx
  have hE'sub : ∀ x ∈ E'.live, x ∈ Γ'.live ∨ x ∈ βs :=
    fun x hx => BC.LftCtx.mem_extend_live hx
  have hγ₀E : γ₀ ∉ E.live := fun h' => (hEsub γ₀ h').elim hγ₀Γ (fun hb => (hβ γ₀ hb).2.1 rfl)
  have hγE' : γ ∉ E'.live := fun h' => (hE'sub γ h').elim hγΓ' (fun hb => (hβ γ hb).2.2.2.2.2 rfl)
  -- the map
  let σ : Lifetime → Lifetime := fun x => if x = γ₀ ∨ (x ∈ E.live ∧ x ∉ E'.live) then γ else x
  have hσγ₀ : σ γ₀ = γ := if_pos (Or.inl rfl)
  have hσdead : ∀ x ∈ E.live, x ∉ E'.live → σ x = γ := fun x hx hx' => if_pos (Or.inr ⟨hx, hx'⟩)
  have hσlive : ∀ x ∈ E'.live, σ x = x := fun x hx => if_neg (by
    rintro (rfl | ⟨-, h'⟩)
    · exact (hE'sub _ hx).elim (fun h' => hγ₀Γ' h') (fun hb => (hβ _ hb).2.1 rfl)
    · exact h' hx)
  have hσ : ∀ x ∈ E.live, σ x = if x ∈ E'.live then x else γ := by
    intro x hx
    by_cases hx' : x ∈ E'.live
    · rw [if_pos hx', hσlive x hx']
    · rw [if_neg hx', hσdead x hx hx']
  -- the instance: the source one, mapped along `σ`, the dead lifetimes of `E_γ₀` being ended
  let F := (E.freshBelow γ₀).live
  have hγ₀F : γ₀ ∈ F := Finset.mem_insert_self _ _
  have hEF : ∀ x ∈ E.live, x ∈ F := fun x hx => Finset.mem_insert_of_mem hx
  let φ : Option Lifetime → Option Lifetime := fun α => (BC.keepIn F α).map σ
  have hφ : ∀ a ∈ F, φ (some a) = some (σ a) := fun a ha => by
    simp only [φ, BC.keepIn, Option.bind_some, if_pos ha, Option.map_some]
  have hφγ₀ : φ (some γ₀) = some γ := by rw [hφ γ₀ hγ₀F, hσγ₀]
  have hφE : ∀ a ∈ E.live, φ (some a) = some (if a ∈ E'.live then a else γ) := fun a ha => by
    rw [hφ a (hEF a ha), hσ a ha]
  have h₁ : (u.endDeadLifetimes Γ').endDeadLifetimes E' = u.endDeadLifetimes E' := by
    refine endDead_endDead_of (fun x hx hd => BC.LftDead.some_iff.mpr (fun hl => ?_))
    rcases hE'sub x hl with h' | h'
    · exact BC.LftDead.some_iff.mp hd h'
    · exact (hβ x h').1 (hulive x hx)
  have hinst' : v.mapOptLifetimes φ =
      BC.Value.replaceDead E' γ (u.endDeadLifetimes Γ') := by
    rw [← BC.replaceDead_endDead_of (K := E') (fun _ h => h) (u.endDeadLifetimes Γ'), h₁,
      BC.replaceDead_endDead_of (fun _ h => h) u, hinst]
    refine BC.replaceDead_mapOpt_eq u hφγ₀ (fun x _ => ?_)
    by_cases hxE : x ∈ E.live
    · have hnd : ¬ BC.LftDead E (some x) := fun hd => BC.LftDead.some_iff.mp hd hxE
      simp only [BC.LftCtx.substDead, if_neg hnd]
      rw [hφE x hxE]
      by_cases hx' : x ∈ E'.live
      · have hnd' : ¬ BC.LftDead E' (some x) := fun hd => BC.LftDead.some_iff.mp hd hx'
        simp only [if_pos hx', if_neg hnd']
      · have hd' : BC.LftDead E' (some x) := BC.LftDead.some_iff.mpr hx'
        simp only [if_neg hx', if_pos hd']
    · have hd : BC.LftDead E (some x) := BC.LftDead.some_iff.mpr hxE
      have hd' : BC.LftDead E' (some x) := hEE'.lftDead hd
      simp only [BC.LftCtx.substDead, if_pos hd, if_pos hd', hφγ₀]
  -- every constraint of `E_γ₀` is sent to a fact of `E'_γ`
  have hbelow : ∀ l ∈ E.live, BC.LftLe (E'.freshBelow γ) (some γ) (some (σ l)) := by
    intro l hl
    by_cases hl' : l ∈ E'.live
    · rw [hσlive l hl']
      exact BC.LftLe.freshBelow_fresh hl'
    · rw [hσdead l hl hl']
      exact .refl rfl
  have hc : ∀ c ∈ (E.freshBelow γ₀).constraints,
      BC.LftLe (E'.freshBelow γ) (some (σ c.shorter)) (some (σ c.longer)) := by
    intro c hc
    change c ∈ E.constraints ∪ E.live.image (fun l => (⟨γ₀, l⟩ : BC.LftConstraint)) at hc
    rcases Finset.mem_union.mp hc with hc | hc
    · obtain ⟨hs, hl⟩ := E.liveValid c hc
      by_cases hs' : c.shorter ∈ E'.live
      · have hle := hEE'.1 c hc
        have hl' : c.longer ∈ E'.live := by
          by_contra hn
          exact BC.LftDead.some_iff.mp ((BC.LftDead.some_iff.mpr hn).leDead hle) hs'
        rw [hσlive _ hs', hσlive _ hl']
        exact BC.LftLe.freshBelow_of_live hle hs'
      · rw [hσdead _ hs hs']
        exact hbelow _ hl
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
      rw [hσγ₀]
      exact hbelow l hl
  refine ⟨βs, v.mapOptLifetimes φ, ⟨hfr.1, hfr.2.1, ?_⟩, hinst',
    BC.Value.wellFormed_mapOptLifetimes hD _ hw,
    fun hm => BC.Value.isMoveable.mapOpt rfl _ (hmove hm),
    fun hc' => forgettable_mapKeep hD σ hc hw (hforget hc')⟩
  -- freshness: the opened lifetimes do not occur in the source instance, and `σ` only
  -- produces `γ` or lifetimes of `Γ'`
  ext x
  simp only [Finset.mem_inter, List.mem_toFinset, Finset.notMem_empty, iff_false, not_and]
  intro hx hm
  obtain ⟨-, -, hxF, hxv, hxΓ', hxγ⟩ := hβ x hx
  simp only [Finset.mem_union, Finset.mem_singleton, BC.LftCtx.mem_lifetimes_iff_live] at hm
  rcases hm with ((hm | hm) | hm) | hm
  · exact hxΓ' hm
  · exact hxγ hm
  · exact hxF hm
  · refine not_mem_allLifetimes_mapOpt (fun o ho => ?_) v hxv hm
    rcases o with _ | a
    · simp [φ, BC.keepIn] at ho
    · by_cases ha : a ∈ F
      · rw [hφ a ha] at ho
        injection ho with ho
        by_cases hca : a = γ₀ ∨ (a ∈ E.live ∧ a ∉ E'.live)
        · simp only [σ, if_pos hca] at ho
          exact absurd ho.symm hxγ
        · simp only [σ, if_neg hca] at ho
          rw [ho]
      · simp [φ, BC.keepIn, ha] at ho

/-- **Forgettability ignores the lifetimes of the layout annotations.** Two lifetime
    maps which agree on the lifetimes of `τ` outside its layout annotations (the type
    carried by a bottom, the type arguments of a constructor application), and on `∅`
    unless `τ` has no `∅` there, give images of `τ` which are forgettable together. -/
theorem forgettable_mapOpt_agree {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Ξ : BC.LftCtx} {τ : BC.Value} {k₁ k₂ : Option Lifetime → Option Lifetime}
    (hw : τ.WellFormed D Δ)
    (hlft : ∀ x ∈ τ.lifetimes, k₁ (some x) = k₂ (some x))
    (h0 : k₁ none = k₂ none ∨ ∃ Ξ' : BC.LftCtx, τ.AllLiveLifetimes Ξ')
    (h : BC.Forgettable D Δ Ξ ∅ false (τ.mapOptLifetimes k₁)) :
    BC.Forgettable D Δ Ξ ∅ false (τ.mapOptLifetimes k₂) := by
  have hw₁ := BC.Value.wellFormed_mapOptLifetimes hD k₁ hw
  have hw₂ := BC.Value.wellFormed_mapOptLifetimes hD k₂ hw
  have he : BC.Value.LayoutEquivalent D (τ.mapOptLifetimes k₁) (τ.mapOptLifetimes k₂) := by
    rcases h0 with h0 | ⟨Ξ', hΞ'⟩
    · exact BC.Value.layoutEquivalent_mapOptLifetimes_agree hD τ k₁ k₂ Ξ hw.toL hw.closed hlft
        (Or.inl h0)
    · exact BC.Value.layoutEquivalent_mapOptLifetimes_agree hD τ k₁ k₂ Ξ' hw.toL hw.closed hlft
        (Or.inr hΞ')
  exact BC.Forgettable.of_subtypeRecCS hD hw₂.toL hw₂.closed
    (he.subtype hD Δ Ξ ∅ hw₁ hw₂).2 h

/-- Context weakening preserves the well-formedness of a function pointer, in both
    modes. In the strict mode no lifetime dies (`hDeadBack`), which the signature
    condition needs; the (*) conditions survive any weakening (`FnPtrStar.mono`), the
    type arguments being ended in `Γ'` (in the strict mode they are valid in `Γ'`, so
    ending them changes nothing). -/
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
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hwfs, -⟩ := id hwf
  refine Value.WellFormed.fnPtr_of_star hf hwf
    ((hwf.fnPtr_sig0 hf).mono hD hf (fun τ hτ => (hwfs τ hτ).closed) hΓΓ' hDeadBack)
    (fun n C₀ τs_fn τ' heq j τ_j hj hF => hF.mono hΓΓ' (fun x hx => ?_) (fun x hx => ?_)) ?_
    (hwf.fnPtr_pin.1.mono_ext hD hΓΓ' hwf.fnPtr_pin_wf)
  · exact Finset.mem_union_right _ (BC.Values.mem_foldl_allLifetimes_iff.mpr
      (Or.inr ⟨τ_j, List.mem_of_getElem? hj, hx⟩))
  · subst heq
    simp only [BC.Value.allLifetimes, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl hx))
  have hS : (if allowDead then τs.map (BC.Value.endDeadLifetimes Γ') else τs) =
      (if allowDead then τs.map (BC.Value.endDeadLifetimes Γ) else τs).map
        (BC.Value.endDeadLifetimes Γ') := by
    cases allowDead with
    | false =>
        simp only [Bool.false_eq_true, if_false] at hstar ⊢
        exact (fnPtrArgs_endDead_self fun τ hτ =>
          (hstar.1 τ hτ).mono (live_of_deadBack (hDeadBack rfl))).symm
    | true =>
        simp only [if_true, List.map_map, Function.comp_def]
        exact List.map_congr_left fun τ _ =>
          (endDead_endDead_of fun x _ hd => hΓΓ'.lftDead hd).symm
  rw [hS]
  exact hstar.mono hD hΓΓ'

/-- Frozen LLBCα values remain frozen when the frozen set grows. -/
theorem Value.Frozen.mono {Γ Γ' : BC.LftCtx} {v : Value}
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
        | ghost w ηs =>
            exact ih (v := w) h (by simp only [Value.ghost.sizeOf_spec] at hsize; omega)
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


/-- `frozen_value` is monotone in the frozen and hidden lifetimes. -/
theorem Value.FrozenValue.mono {Γ Γ' : LftCtx} {v : Value}
    (hfrozen : Γ.frozen ⊆ Γ'.frozen) (hhidden : Γ.hidden ⊆ Γ'.hidden)
    (h : v.FrozenValue Γ) : v.FrozenValue Γ' :=
  Value.Frozen.mono (Γ := Γ.hiddenAsFrozen) (Γ' := Γ'.hiddenAsFrozen)
    (Finset.union_subset_union hfrozen hhidden) h

/-- Value well-formedness is preserved between mutually weakening lifetime contexts with
    the same frozen lifetimes.

    A one-way weakening does not suffice: the pinned views and the typings of hidden
    payloads are extended subtyping derivations binding lifetimes, which are only
    invariant under a change to an equivalent context (`BC.ExtSubtype.mono_withExists`).

    The shared-loan clause requires a hidden loan's justifier to be *live*, and
    that is an *anti*-monotone condition: a weakening may kill lifetimes,
    turning a legal live justifier into a dead one. At the permissive mode the
    loan then falls back on the deadness disjunct — killing the justifier kills
    the loan's own lifetime too, by `Lft-Le-Dead` — so the extra premise
    `hDeadBack`, which says the weakening kills nothing, is only needed at the
    strict mode. -/
theorem Value.WellFormed.mono {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool} {v : Value} (hD : D.WellFormed)
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hΓ'Γ : BC.Ctx.Le Γ' Γ)
    (hFrozenSubset : Γ.frozen ⊆ Γ'.frozen)
    (hHiddenSubset : Γ.hidden ⊆ Γ'.hidden)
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
              hwf.2.2.2.1.ext_equiv hΓΓ' hΓ'Γ, hwf.2.2.2.2⟩
        | var name v =>
            obtain ⟨τ, hlookup, hwfInner, htype, hvalueFrozen, hwfτ,
              hforget⟩ := hwf
            exact ⟨τ, hlookup,
              ih (fun h => absurd h (by simp)) hwfInner (by simp_all; omega),
              (htype.mono hΓΓ' hΓ'Γ), hvalueFrozen.mono hFrozenSubset hHiddenSubset, hwfτ,
              fun hconstraint => (hforget hconstraint).mono hΓΓ' hΓ'Γ⟩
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
              hwf.2.2.1.mono_ext hD hΓΓ' hwf.2.2.2.1,
              hwf.2.2.2.1, hwf.2.2.2.2⟩
        | mutBorrow _ _ _ _ _ v =>
            exact ⟨hΓΓ'.lftLe hwf.1, hwf.2.1, hwf.2.2.1.mono_ext hD hΓΓ' hwf.2.2.2.2,
              (ih hDeadBack hwf.2.2.2.1 (by simp_all; omega)).change_alpha_core
                (AlphaRetargetHidden.filterLe_ctxLe hΓΓ'), hwf.2.2.2.2⟩
        | resLoan =>
            obtain ⟨ha, hb, hab, hc, hcp, hpf, hs, hh, hvis, hp, hf, hts⟩ := hwf
            exact ⟨hΓΓ'.lftLe ha, hΓΓ'.lftLe hb, hΓΓ'.lftLe hab,
              (ih hDeadBack hc (by simp at hsize; omega)).change_alpha_core
                (AlphaRetargetHidden.filterLe_ctxLe hΓΓ'), hcp, hpf, hs.mono_ext hD hΓΓ' hf,
              fun hv => ⟨hΓΓ'.lftDead (hh hv).1, ((hh hv).2.1.mono hΓΓ' hΓ'Γ),
                ((hh hv).2.2.mono hΓΓ' hΓ'Γ).change_alpha_core
                  (AlphaRetargetHidden.filterLe_ctxLe hΓΓ')
                  (by simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext])
                  (fun _ ha => Multiset.mem_toFinset.mpr ha)
                  (fun _ ha => Multiset.mem_toFinset.mpr ha)⟩,
              fun hv => hΓΓ'.lftDead (hvis hv), hp, hf,
              hts⟩
        | resBorrow =>
            obtain ⟨ha, hb, hab, hres, hs, hc, hpin, hp, hf, hts⟩ := hwf
            exact ⟨hΓΓ'.lftLe ha, hΓΓ'.lftLe hb, hΓΓ'.lftLe hab,
              fun hr => hΓΓ'.lftDead (hres hr),
              (hs.mono_ext hD hΓΓ' hp).retarget_alpha (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'),
              hc, hpin.mono_ext hD hΓΓ' hf, hp, hf, hts⟩
        | activatedResLoan =>
            exact ⟨hΓΓ'.lftDead hwf.1, hwf.2.1,
              ih hDeadBack hwf.2.2.1 (by simp at hsize; omega), (hwf.2.2.2.mono hΓΓ' hΓ'Γ)⟩
        | ghost w ηs =>
            exact ih (v := w) hDeadBack hwf (by simp only [Value.ghost.sizeOf_spec] at hsize; omega)
        | activatedResBorrow =>
            exact ⟨hwf.1, ih hDeadBack hwf.2.1 (by simp at hsize; omega),
              (hwf.2.2.mono hΓΓ' hΓ'Γ)⟩
        | cyclicResLoan =>
            exact ⟨hΓΓ'.lftLe hwf.1, fun hv => hΓΓ'.lftDead (hwf.2.1 hv),
              hwf.2.2.1.mono_ext hD hΓΓ' hwf.2.2.2.2.2.1,
              ih (fun h => absurd h (by simp)) hwf.2.2.2.1 (by simp at hsize; omega),
              hwf.2.2.2.2.1.mono hΓΓ' hΓ'Γ, hwf.2.2.2.2.2⟩
        | cyclicResBorrow =>
            exact ⟨hΓΓ'.lftLe hwf.1,
              (CyclicCover.mono hΓΓ' hDeadBack hwf.2.1).retarget
                (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'),
              hwf.2.2.1, hwf.2.2.2.1.mono_ext hD hΓΓ' hwf.2.2.2.2.2.1,
              (hwf.2.2.2.2.1.mono_ext hD hΓΓ' hwf.2.2.2.2.2.2.1).retarget_alpha
                (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'),
              hwf.2.2.2.2.2⟩
        | deadMutBorrow _ _ _ _ _ =>
            exact ⟨hwf.1, hΓΓ'.lftDead hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
              hwf.2.2.2.2.1.mono_ext hD hΓΓ' hwf.2.2.1,
              hwf.2.2.2.2.2.1.ext_equiv hΓΓ' hΓ'Γ, hwf.2.2.2.2.2.2⟩
        | cyclicMutLoan _ _ _ _ _ _ =>
            exact ⟨fun hvis => hΓΓ'.lftDead (hwf.1 hvis),
              CyclicCover.mono hΓΓ' hDeadBack hwf.2.1,
              hwf.2.2.1.mono_ext hD hΓΓ' hwf.2.2.2.1,
              hwf.2.2.2.1, hwf.2.2.2.2⟩
        | cyclicMutBorrow _ _ _ _ _ _ _ v =>
            exact ⟨hwf.1, hΓΓ'.lftDead hwf.2.1,
              (hwf.2.2.1.mono hΓΓ' hΓ'Γ),
              ih (fun h => absurd h (by simp)) hwf.2.2.2.1 (by simp_all; omega),
              hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1.mono_ext hD hΓΓ' hwf.2.2.2.2.1,
              hwf.2.2.2.2.2.2.2.1.ext_equiv hΓΓ' hΓ'Γ,
              hwf.2.2.2.2.2.2.2.2⟩
        | virtualMutLoan _ _ v _ _ =>
            exact ⟨ih hDeadBack hwf.1 (by simp_all; omega),
              hΓΓ'.lftLe hwf.2.1,
              (hwf.2.2.1.mono (LftCtx.ctxLe_kill hΓΓ' _) (LftCtx.ctxLe_kill hΓ'Γ _)),
              hwf.2.2.2.1.mono_ext hD hΓΓ' hwf.2.2.2.2.2.1,
              hwf.2.2.2.2.1.mono hΓΓ' hΓ'Γ,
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
            exact ⟨hwf.1.mono_ext hD hΓΓ' (.shrBorrow (α := some _) rfl hwf.2.2.1), hΓΓ'.lftLe hwf.2.1,
              hwf.2.2.1, hwf.2.2.2⟩
        | deadShrBorrow _ _ _ =>
            exact ⟨hwf.1.mono_ext hD hΓΓ' (.shrBorrow rfl hwf.2.2.2), hΓΓ'.lftDead hwf.2.1, hwf.2.2.1,
              hwf.2.2.2⟩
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
                exact ⟨hwf.1.mono hΓΓ' hΓ'Γ, hwf.2.1,
                  ih hDeadBack hwf.2.2.1 (by simp_all; omega), hwf.2.2.2⟩
        | adt T n? cons αs τs vs ηs =>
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
            obtain ⟨hmlt, hconsη, hrest⟩ := hmatch
            refine ⟨hmlt, hconsη, fun τf hτf => ?_⟩
            obtain ⟨hlen, hcompat, htype⟩ := hrest τf hτf
            exact ⟨hlen, hcompat, fun hc =>
              ⟨(htype hc).1, (htype hc).2.1,
                fun k hk hk' => ((htype hc).2.2 k hk hk').mono hΓΓ' hΓ'Γ⟩⟩
  exact key (sizeOf v + 1) hDeadBack hwf (Nat.lt_succ_self _)
theorem subtypeSequence.baseToLatest {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : subtypeSequence D Δ (.ext Γ) Α τ_f τs) :
    BC.ExtSubtype D Δ.toBC (.ext Γ) Α .regular τ_f (latestFuture τ_f τs) := by
  induction τs generalizing τ_f with
  | nil => exact BC.ExtSubtype.refl_ext _
  | cons τ τs ih =>
      have h₁ := h.1
      rw [BC.ExtLftCtx.seal_ext] at h₁
      exact BC.ExtSubtype.trans_ext h₁ (ih h.2)

private theorem subtypeSequence.ofAppend {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {τ_f : BC.Value}
    {τs τs' : List BC.Value}
    (h : subtypeSequence D Δ Γ Α τ_f (τs ++ τs')) :
    subtypeSequence D Δ Γ Α (latestFuture τ_f τs) τs' := by
  induction τs generalizing τ_f with
  | nil => exact h
  | cons τ τs ih => exact ih h.2

theorem subtypeSequence.prefixLatest {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {τ_f : BC.Value}
    {τs τs' : List BC.Value} (hp : List.IsPrefix τs τs')
    (h : subtypeSequence D Δ (.ext Γ) Α τ_f τs') :
    BC.ExtSubtype D Δ.toBC (.ext Γ) Α .regular (latestFuture τ_f τs) (latestFuture τ_f τs') := by
  obtain ⟨suffix, rfl⟩ := hp
  induction τs generalizing τ_f with
  | nil => exact subtypeSequence.baseToLatest h
  | cons τ τs ih => exact ih h.2

/-- The shape of the latest future is the shape of the base type. Unlike
`subtypeSequence.baseToLatest` this needs no well-formedness, because shapes are
`𝒟`-free. -/
theorem subtypeSequence.latestFuture_shape {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
    {τ_f : BC.Value}
    {τs : List BC.Value} (h : subtypeSequence D Δ Γ Α τ_f τs) :
    (latestFuture τ_f τs).shape = τ_f.shape := by
  induction τs generalizing τ_f with
  | nil => rfl
  | cons τ τs ih =>
      simp only [latestFuture]
      exact (ih h.2).trans (BC.ExtSubtype.toShape h.1).symm

/-- Shape-only counterpart of `subtypeSequence.prefixLatest`. -/
theorem subtypeSequence.prefixLatest_shape {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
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

/-- **A pinned relation in `shared-strict` is preserved by a one-way weakening**, for a
    well-formed target: the aliases of the lifetimes that stay live are kept, the others die
    with their aliased lifetime (`Pin.aliasLft_le_prune`), and each step (binding some `X`) is
    carried to the pruned alias context by the shared-mode branch of `BC.ExtSubtype.mono_gen`
    (no cone condition; the mode lifetime condition is vacuous in `shared-strict`). -/
theorem Pin.mono_sharedStrict {Δ : TyVarCtx} (hD : D.WellFormed) {Γ Γ' : BC.LftCtx}
    (hle : BC.Ctx.Le Γ Γ') {Α : BC.LftSet} {a b : BC.Value}
    (hw : BC.Value.WellFormed D Δ.toBC b) (h : Pin D Δ (.ext Γ) Α .sharedStrict a b) :
    Pin D Δ (.ext Γ') Α .sharedStrict a b := by
  obtain ⟨fs, κs, hA, hc⟩ := Pin.iff.1 h
  have hfs : ∀ f ∈ fs, f ∉ Γ.lifetimes := by
    intro f hf hm
    refine hA.2.1 f hf ?_
    rw [BC.ExtLftCtx.lifetimes_ext]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hm)
  by_cases hnd : fs.Nodup
  case neg =>
    -- TODO(exadt-w3): `pin` (doc/Proofs/llbca.typ, § Basic, 91d1d0b1) does not require the
    -- aliases `f_i` to be pairwise distinct; one alias `f` of two unrelated live `κ, κ'`
    -- equates them inside the chain, and the pinned view can then depend on `κ = κ'`. If `κ`
    -- dies in `Γ'` while `κ'` stays live, nothing aliases `κ` any more and the view is lost:
    -- `pin(&κ u32, &κ' u32)` holds in `{κ, κ'}` through `f ≡ κ ≡ κ'`, not in `{κ'}`
    -- (reports/exadt-par-w2.md, Session 41). Needs `pin` to require pairwise distinct `f_i`.
    sorry
  case pos =>
  set P := Pin.prune Γ' fs κs with hP
  have hle' := Pin.aliasLft_le_prune hle hfs hA.2.2 hnd
  have hP_sub : ∀ p ∈ P, p ∈ fs.zip κs := fun p hp => (List.mem_filter.mp hp).1
  have hA' : Pin.Aliases (.ext Γ') (P.map Prod.fst) (P.map Prod.snd) a b := by
    refine ⟨by simp only [List.length_map], fun f hf hm => ?_, fun κ hκ => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
      refine hA.2.1 _ (List.of_mem_zip (hP_sub p hp)).1 ?_
      simp only [BC.ExtLftCtx.lifetimes_ext, Finset.mem_union] at hm ⊢
      rcases hm with (hm | hm) | hm
      · exact Or.inl (Or.inl (Finset.mem_union_left _ (Finset.mem_union_left _
          (hle.live_of (Pin.lifetimes_live _ hm)))))
      · exact Or.inl (Or.inr hm)
      · exact Or.inr hm
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hκ
      exact of_decide_eq_true (List.mem_filter.mp hp).2
  exact Pin.intro hA' (Pin.steps_mono_sharedStrict hD hle' hw hc)

/-- **LLBC^α shared subtyping in `shared-strict` is preserved by a one-way context
    weakening.** In `shared-strict` the `-Exists` rules do not apply and every mode reached
    by the derivation is `shared-strict` (`strict(shared-strict) = shared-strict`), so the
    pinned views are carried by `Pin.mono_sharedStrict`. -/
theorem SharedSubtypeVT.mono_strict {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {v : Value} {τ : BC.Value} (hD : D.WellFormed)
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hw : BC.Value.WellFormed D Δ.toBC τ)
    (h : SharedSubtypeVT D Δ Γ .sharedStrict v τ) :
    SharedSubtypeVT D Δ Γ' .sharedStrict v τ := by
  generalize hms : BC.ExtSubtypeMode.sharedStrict = m at h
  induction h generalizing Γ' with
  | lit hv hτ hs =>
      subst hms
      exact .lit hv hτ (hs.mono_ext hD hΓΓ' (.lit rfl))
  | symbolicElim hv hτ hs ih =>
      subst hms
      exact .symbolicElim hv hτ (ih hΓΓ' (.lit rfl) rfl)
  | symbolicSubtype hv hτ hs ih =>
      subst hms
      exact .symbolicSubtype hv hτ (ih hΓΓ' (.lit rfl) rfl)
  | ifThenElseTrue hv hτ hs hc ih =>
      subst hms
      rw [hτ, BC.Value.WellFormed.ifThenElse_iff] at hw
      exact .ifThenElseTrue hv hτ (ih hΓΓ' hw.2.1 rfl) (Pin.mono_sharedStrict hD hΓΓ' hw.2.2 hc)
  | ifThenElseFalse hv hτ hc hs ih =>
      subst hms
      rw [hτ, BC.Value.WellFormed.ifThenElse_iff] at hw
      exact .ifThenElseFalse hv hτ (Pin.mono_sharedStrict hD hΓΓ' hw.2.1 hc) (ih hΓΓ' hw.2.2 rfl)
  | var hv hτ hcontains =>
      subst hms
      exact .var hv hτ hcontains
  | fnPtr hv hτ hs =>
      subst hms
      exact .fnPtr hv hτ (hs.mono_ext hD hΓΓ' (hs.wf_bwd hD hw))
  | tuple hv hτ hlen _ ih =>
      subst hms
      rw [hτ, BC.Value.WellFormed.tuple_iff] at hw
      exact .tuple hv hτ hlen (fun i hi => ih i hi hΓΓ' (hw _ (List.getElem_mem _)) rfl)
  | mutBorrow hv hτ hα hp _ ih =>
      subst hms
      rw [hτ, BC.Value.WellFormed.mutBorrow_iff] at hw
      exact .mutBorrow hv hτ (hΓΓ'.lftLe hα) (hp.mono_ext hD hΓΓ' hw.2.1)
        (ih hΓΓ' hw.2.2.1 rfl)
  | mutBorrowExists hv hτ hm =>
      subst hms
      cases hm
  | cyclicMutBorrow hv hτ hα hpromise hcurrent =>
      subst hms
      rw [hτ, BC.Value.WellFormed.mutBorrow_iff] at hw
      exact .cyclicMutBorrow hv hτ (hΓΓ'.lftLe hα)
        (hpromise.mono_ext hD hΓΓ' hw.2.1) (Pin.mono_sharedStrict hD hΓΓ' hw.2.2.1 hcurrent)
  | cyclicMutBorrowExists hv hτ hm =>
      subst hms
      cases hm
  | deadMutBorrow hv hτ hα hpromise hcurrent =>
      subst hms
      rw [hτ, BC.Value.WellFormed.mutBorrow_iff] at hw
      exact .deadMutBorrow hv hτ (hΓΓ'.lftLe hα)
        (hpromise.mono_ext hD hΓΓ' hw.2.1) (Pin.mono_sharedStrict hD hΓΓ' hw.2.2.1 hcurrent)
  | deadMutBorrowExists hv hτ hm =>
      subst hms
      cases hm
  | shrBorrow hv hτ hα hshared =>
      subst hms
      rw [hτ] at hw
      exact .shrBorrow hv hτ (hΓΓ'.lftLe hα) (hshared.mono_ext hD hΓΓ' (hshared.wf_bwd hD hw))
  | deadShrBorrow hv hτ hα hshared =>
      subst hms
      rw [hτ] at hw
      exact .deadShrBorrow hv hτ (hΓΓ'.lftLe hα)
        (hshared.mono_ext hD hΓΓ' (hshared.wf_bwd hD hw))
  | mutLoan hv hα hmem hshared =>
      subst hms
      exact .mutLoan hv (hΓΓ'.lftLe hα) hmem (hshared.mono_ext hD hΓΓ' (hshared.wf_bwd hD hw))
  | mutLoanExists hv hm =>
      subst hms
      cases hm
  | virtualMutLoan hv hα hmem hshared =>
      subst hms
      exact .virtualMutLoan hv (hΓΓ'.lftLe hα) hmem
        (hshared.mono_ext hD hΓΓ' (hshared.wf_bwd hD hw))
  | virtualMutLoanExists hv hm =>
      subst hms
      cases hm
  | cyclicMutLoan hv hmem hshared =>
      subst hms
      exact .cyclicMutLoan hv hmem (Pin.mono_sharedStrict hD hΓΓ' hw hshared)
  | fakeMutLoan hv hτ hα _ ih =>
      subst hms
      rw [hτ, BC.Value.WellFormed.mutLoan_iff] at hw
      exact .fakeMutLoan hv hτ (hΓΓ'.lftLe hα) (ih hΓΓ' hw.1 rfl)
  | fakeMutLoanExists hv hτ hm =>
      subst hms
      cases hm
  | virtualMutLoanSkip hv _ ih =>
      subst hms
      exact .virtualMutLoanSkip hv (ih hΓΓ' hw rfl)
  | fakeMutLoanSkip hv _ ih =>
      subst hms
      exact .fakeMutLoanSkip hv (ih hΓΓ' hw rfl)
  | shrLoan hv hτ _ ih =>
      subst hms
      rw [hτ, BC.Value.WellFormed.shrLoan_iff] at hw
      exact .shrLoan hv hτ (ih hΓΓ' hw.1 rfl)
  | resBorrow hv ha hb hmem hf hs =>
      subst hms
      have hrb := BC.Value.WellFormed.resBorrow_iff.mp (hs.wf_bwd hD hw)
      exact .resBorrow hv (hΓΓ'.lftLe ha) (hΓΓ'.lftLe hb) hmem (hf.mono_ext hD hΓΓ' hrb.2.2.1)
        (hs.mono_ext hD hΓΓ' (hs.wf_bwd hD hw))
  | resBorrowExists hv hm =>
      subst hms
      cases hm
  | cyclicResBorrow hv ht hb hmem hf hc =>
      subst hms
      rw [ht, BC.Value.WellFormed.mutBorrow_iff] at hw
      exact .cyclicResBorrow hv ht (hΓΓ'.lftLe hb) hmem (hf.mono_ext hD hΓΓ' hw.2.1)
        (hc.mono_ext hD hΓΓ' (hc.wf_bwd hD hw.2.2.1))
  | cyclicResBorrowExists hv ht hm =>
      subst hms
      cases hm
  | activatedResBorrow hv ht hi ih =>
      subst hms
      rw [ht, BC.Value.WellFormed.resBorrow_iff] at hw
      exact .activatedResBorrow hv ht (ih hΓΓ' (BC.Value.WellFormed.mutBorrow_iff.mpr
        ⟨BC.Compat.symm hw.1, hw.2.2.1, hw.2.1, hw.2.2.2.2⟩) rfl)
  | activatedResBorrowSkip hv hi ih =>
      subst hms
      exact .activatedResBorrowSkip hv (ih hΓΓ' hw rfl)
  | resBorrowRight hτ hinner ih =>
      subst hms
      rw [hτ, BC.Value.WellFormed.resBorrow_iff] at hw
      exact .resBorrowRight hτ (ih hΓΓ' (BC.Value.WellFormed.mutBorrow_iff.mpr
        ⟨BC.Compat.symm hw.1, hw.2.2.1, hw.2.1, hw.2.2.2.2⟩) rfl)
  | resLoan hv ha hb hp hi hmem hs ih =>
      subst hms
      have hrl := BC.Value.WellFormed.resLoan_iff.mp (hs.wf_bwd hD hw)
      exact .resLoan hv (hΓΓ'.lftLe ha) (hΓΓ'.lftLe hb) hp
        (ih hΓΓ' hrl.2.2.2.1 rfl) hmem (hs.mono_ext hD hΓΓ' (hs.wf_bwd hD hw))
  | resLoanExists hv hm =>
      subst hms
      cases hm
  | cyclicResLoan hv hb hmem hs =>
      subst hms
      exact .cyclicResLoan hv (hΓΓ'.lftLe hb) hmem (hs.mono_ext hD hΓΓ' (hs.wf_bwd hD hw))
  | cyclicResLoanExists hv hm =>
      subst hms
      cases hm
  | activatedResLoan hv ht hd hp hc hi ih =>
      subst hms
      rw [ht, BC.Value.WellFormed.resLoan_iff] at hw
      exact .activatedResLoan hv ht (hΓΓ'.lftDead hd) hp
        (hc.mono_ext hD hΓΓ' (hc.wf_bwd hD hw.2.2.2.1))
        (ih hΓΓ' (BC.Value.WellFormed.mutLoan_iff.mpr ⟨hw.2.2.2.2.1, hw.2.2.2.2.2.2⟩) rfl)
  | ghost hv hi ih =>
      subst hms
      exact .ghost hv (ih hΓΓ' hw rfl)
  | activatedResLoanSkip hv hi ih =>
      subst hms
      exact .activatedResLoanSkip hv (ih hΓΓ' hw rfl)
  | resLoanDeadRight hτ hdead hpc hcf hinner ih =>
      subst hms
      rw [hτ, BC.Value.WellFormed.resLoan_iff] at hw
      exact .resLoanDeadRight hτ (hΓΓ'.lftDead hdead) hpc hcf
        (ih hΓΓ' (BC.Value.WellFormed.mutLoan_iff.mpr ⟨hw.2.2.2.2.1, hw.2.2.2.2.2.2⟩) rfl)
  | box hv hτ _ ih =>
      subst hms
      rw [hτ, BC.Value.WellFormed.box_iff] at hw
      exact .box hv hτ (ih hΓΓ' hw rfl)
  | botBot hv hτ hcompat =>
      subst hms
      exact .botBot hv hτ hcompat
  | botEnter hv _ ih =>
      subst hms
      exact .botEnter hv (ih hΓΓ' hw rfl)
  | bot hτ hcompat =>
      subst hms
      exact .bot hτ hcompat
  | shrLoanLeft hv _ ih =>
      subst hms
      exact .shrLoanLeft hv (ih hΓΓ' hw rfl)
  | mutLoanRight hτ _ ih =>
      subst hms
      rw [hτ, BC.Value.WellFormed.mutLoan_iff] at hw
      exact .mutLoanRight hτ (ih (LftCtx.ctxLe_kill hΓΓ' _) hw.1 rfl)
  | shrLoanRight hτ _ ih =>
      subst hms
      rw [hτ, BC.Value.WellFormed.shrLoan_iff] at hw
      exact .shrLoanRight hτ (ih hΓΓ' hw.1 rfl)
  | mutLoanRightExists hτ hm =>
      subst hms
      cases hm
  | resBorrowRightExists hτ hm =>
      subst hms
      cases hm
  | lower hm =>
      subst hms
      cases hm
  | adt hv hτ hd hlenα hlenτ hcompat hm hηs hηρ hfield hlen _ ih =>
      subst hms
      rw [hτ] at hw
      exact .adt hv hτ hd hlenα hlenτ hcompat hm hηs
        (fun ρ hmρ l hl => hΓΓ'.lftLe (hηρ ρ hmρ l hl)) hfield hlen
        (fun k hk hk' => ih k hk hk' hΓΓ' (by
          subst hfield
          exact BC.TypeDecl.fieldTypes_wellFormed hD hd hw k hk') rfl)
  | adtView hv hτ hmρ =>
      subst hms
      cases hmρ
  | cons hv hτ hlenτ hcompat hlen _ ih =>
      subst hms
      rw [hτ, BC.Value.WellFormed.cons_iff] at hw
      exact .cons hv hτ hlenτ hcompat hlen
        (fun k hk => ih k hk hΓΓ' (hw.2.2 _ (List.getElem_mem _)) rfl)

/-- `cross(Γ, m, β^?)` only depends on the entailment of `Γ`: equivalent contexts agree. -/
private theorem cross_eq_of_equiv {Γ Γ' : BC.LftCtx} (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hΓ'Γ : BC.Ctx.Le Γ' Γ) (m : BC.ExtSubtypeMode) (β : Option Lifetime) :
    BC.ExtSubtypeMode.cross Γ m β = BC.ExtSubtypeMode.cross Γ' m β := by
  cases m with
  | sharedExists ρ =>
      simp only [BC.ExtSubtypeMode.cross]
      by_cases h₁ : BC.LftLe Γ ρ β
      · rw [if_pos h₁, if_pos (hΓΓ'.lftLe h₁)]
      · rw [if_neg h₁, if_neg (fun h' => h₁ (hΓ'Γ.lftLe h'))]
        by_cases h₂ : BC.LftLe Γ β ρ
        · rw [if_pos h₂, if_pos (hΓΓ'.lftLe h₂)]
        · rw [if_neg h₂, if_neg (fun h' => h₂ (hΓ'Γ.lftLe h'))]
  | regular => rfl
  | fnptr => rfl
  | sharedStrict => rfl

/-- **LLBC^α shared subtyping is preserved by an equivalent context** (`Γ ≤ Γ'` and
    `Γ' ≤ Γ`), in every mode: the two contexts entail the same orderings, so the modes reached
    by crossing a mutable borrow or a reserved loan (`cross`) agree, and the BC premises and
    pinned views transport by `BC.ExtSubtype.equiv_ext` / `Pin.ext_equiv`. -/
theorem SharedSubtypeVT.equiv {Δ : TyVarCtx} {Γ Γ' : LftCtx} {m : BC.ExtSubtypeMode}
    {v : Value} {τ : BC.Value}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hΓ'Γ : BC.Ctx.Le Γ' Γ)
    (h : SharedSubtypeVT D Δ Γ m v τ) :
    SharedSubtypeVT D Δ Γ' m v τ := by
  induction h generalizing Γ' with
  | lit hv hτ hs => exact .lit hv hτ (BC.ExtSubtype.equiv_ext hΓΓ' hΓ'Γ hs)
  | symbolicElim hv hτ hs ih => exact .symbolicElim hv hτ (ih hΓΓ' hΓ'Γ)
  | symbolicSubtype hv hτ hs ih => exact .symbolicSubtype hv hτ (ih hΓΓ' hΓ'Γ)
  | ifThenElseTrue hv hτ hs hc ih =>
      exact .ifThenElseTrue hv hτ (ih hΓΓ' hΓ'Γ) (Pin.ext_equiv hΓΓ' hΓ'Γ hc)
  | ifThenElseFalse hv hτ hc hs ih =>
      exact .ifThenElseFalse hv hτ (Pin.ext_equiv hΓΓ' hΓ'Γ hc) (ih hΓΓ' hΓ'Γ)
  | var hv hτ hcontains => exact .var hv hτ hcontains
  | fnPtr hv hτ hs => exact .fnPtr hv hτ (BC.ExtSubtype.equiv_ext hΓΓ' hΓ'Γ hs)
  | tuple hv hτ hlen _ ih =>
      exact .tuple hv hτ hlen (fun i hi => ih i hi hΓΓ' hΓ'Γ)
  | mutBorrow hv hτ hα hp _ ih =>
      exact .mutBorrow hv hτ (hΓΓ'.lftLe hα) (BC.ExtSubtype.equiv_ext hΓΓ' hΓ'Γ hp)
        (ih hΓΓ' hΓ'Γ)
  | mutBorrowExists hv hτ hm hγ hβ hc _ hs ih =>
      exact .mutBorrowExists hv hτ hm (hΓΓ'.lftLe hγ) (hΓΓ'.lftLe hβ) hc
        (cross_eq_of_equiv hΓΓ' hΓ'Γ _ _ ▸ ih hΓΓ' hΓ'Γ)
        (BC.ExtSubtype.equiv_ext hΓΓ' hΓ'Γ hs)
  | cyclicMutBorrow hv hτ hα hpromise hcurrent =>
      exact .cyclicMutBorrow hv hτ (hΓΓ'.lftLe hα)
        (BC.ExtSubtype.equiv_ext hΓΓ' hΓ'Γ hpromise) (Pin.ext_equiv hΓΓ' hΓ'Γ hcurrent)
  | cyclicMutBorrowExists hv hτ hm hα hc hcurrent =>
      exact .cyclicMutBorrowExists hv hτ hm (hΓΓ'.lftLe hα) hc
        (Pin.ext_equiv hΓΓ' hΓ'Γ hcurrent)
  | deadMutBorrow hv hτ hα hpromise hcurrent =>
      exact .deadMutBorrow hv hτ (hΓΓ'.lftLe hα)
        (BC.ExtSubtype.equiv_ext hΓΓ' hΓ'Γ hpromise) (Pin.ext_equiv hΓΓ' hΓ'Γ hcurrent)
  | deadMutBorrowExists hv hτ hm hα hc hcurrent =>
      exact .deadMutBorrowExists hv hτ hm (hΓΓ'.lftLe hα) hc
        (Pin.ext_equiv hΓΓ' hΓ'Γ hcurrent)
  | shrBorrow hv hτ hα hshared =>
      exact .shrBorrow hv hτ (hΓΓ'.lftLe hα) (BC.ExtSubtype.equiv_ext hΓΓ' hΓ'Γ hshared)
  | deadShrBorrow hv hτ hα hshared =>
      exact .deadShrBorrow hv hτ (hΓΓ'.lftLe hα) (BC.ExtSubtype.equiv_ext hΓΓ' hΓ'Γ hshared)
  | mutLoan hv hα hmem hshared =>
      exact .mutLoan hv (hΓΓ'.lftLe hα) hmem (BC.ExtSubtype.equiv_ext hΓΓ' hΓ'Γ hshared)
  | mutLoanExists hv hm hα hmem hshared =>
      exact .mutLoanExists hv hm (hΓΓ'.lftLe hα) hmem
        (BC.ExtSubtype.equiv_ext hΓΓ' hΓ'Γ hshared)
  | virtualMutLoan hv hα hmem hshared =>
      exact .virtualMutLoan hv (hΓΓ'.lftLe hα) hmem
        (BC.ExtSubtype.equiv_ext hΓΓ' hΓ'Γ hshared)
  | virtualMutLoanExists hv hm hα hmem hshared =>
      exact .virtualMutLoanExists hv hm (hΓΓ'.lftLe hα) hmem
        (BC.ExtSubtype.equiv_ext hΓΓ' hΓ'Γ hshared)
  | cyclicMutLoan hv hmem hshared =>
      exact .cyclicMutLoan hv hmem (Pin.ext_equiv hΓΓ' hΓ'Γ hshared)
  | fakeMutLoan hv hτ hα _ ih =>
      exact .fakeMutLoan hv hτ (hΓΓ'.lftLe hα) (ih hΓΓ' hΓ'Γ)
  | fakeMutLoanExists hv hτ hm hα _ ih =>
      exact .fakeMutLoanExists hv hτ hm (hΓΓ'.lftLe hα) (ih hΓΓ' hΓ'Γ)
  | virtualMutLoanSkip hv _ ih => exact .virtualMutLoanSkip hv (ih hΓΓ' hΓ'Γ)
  | fakeMutLoanSkip hv _ ih => exact .fakeMutLoanSkip hv (ih hΓΓ' hΓ'Γ)
  | shrLoan hv hτ _ ih => exact .shrLoan hv hτ (ih hΓΓ' hΓ'Γ)
  | resBorrow hv ha hb hmem hf hs =>
      exact .resBorrow hv (hΓΓ'.lftLe ha) (hΓΓ'.lftLe hb) hmem
        (BC.ExtSubtype.equiv_ext hΓΓ' hΓ'Γ hf) (BC.ExtSubtype.equiv_ext hΓΓ' hΓ'Γ hs)
  | resBorrowExists hv hm ha hb hmem hf hs =>
      exact .resBorrowExists hv hm (hΓΓ'.lftLe ha) (hΓΓ'.lftLe hb) hmem hf
        (BC.ExtSubtype.equiv_ext hΓΓ' hΓ'Γ hs)
  | cyclicResBorrow hv ht hb hmem hf hc =>
      exact .cyclicResBorrow hv ht (hΓΓ'.lftLe hb) hmem
        (BC.ExtSubtype.equiv_ext hΓΓ' hΓ'Γ hf) (BC.ExtSubtype.equiv_ext hΓΓ' hΓ'Γ hc)
  | cyclicResBorrowExists hv ht hm hb hmem hf hc =>
      exact .cyclicResBorrowExists hv ht hm (hΓΓ'.lftLe hb) hmem hf
        (hc.ext_equiv hΓΓ' hΓ'Γ)
  | activatedResBorrow hv ht hi ih => exact .activatedResBorrow hv ht (ih hΓΓ' hΓ'Γ)
  | activatedResBorrowSkip hv hi ih => exact .activatedResBorrowSkip hv (ih hΓΓ' hΓ'Γ)
  | resBorrowRight hτ hinner ih => exact .resBorrowRight hτ (ih hΓΓ' hΓ'Γ)
  | resLoan hv ha hb hp hi hmem hs ih =>
      exact .resLoan hv (hΓΓ'.lftLe ha) (hΓΓ'.lftLe hb) hp (ih hΓΓ' hΓ'Γ) hmem
        (BC.ExtSubtype.equiv_ext hΓΓ' hΓ'Γ hs)
  | resLoanExists hv hm hμ ha hb hp hi hmem hs ih =>
      exact .resLoanExists hv hm (hΓΓ'.lftLe hμ) (hΓΓ'.lftLe ha) (hΓΓ'.lftLe hb) hp
        (cross_eq_of_equiv hΓΓ' hΓ'Γ _ _ ▸ ih hΓΓ' hΓ'Γ) hmem
        (BC.ExtSubtype.equiv_ext hΓΓ' hΓ'Γ hs)
  | cyclicResLoan hv hb hmem hs =>
      exact .cyclicResLoan hv (hΓΓ'.lftLe hb) hmem (BC.ExtSubtype.equiv_ext hΓΓ' hΓ'Γ hs)
  | cyclicResLoanExists hv hm hb hmem hs =>
      exact .cyclicResLoanExists hv hm (hΓΓ'.lftLe hb) hmem
        (BC.ExtSubtype.equiv_ext hΓΓ' hΓ'Γ hs)
  | activatedResLoan hv ht hd hp hc hi ih =>
      exact .activatedResLoan hv ht (hΓΓ'.lftDead hd) hp
        (BC.ExtSubtype.equiv_ext hΓΓ' hΓ'Γ hc) (ih hΓΓ' hΓ'Γ)
  | ghost hv hi ih => exact .ghost hv (ih hΓΓ' hΓ'Γ)
  | activatedResLoanSkip hv hi ih => exact .activatedResLoanSkip hv (ih hΓΓ' hΓ'Γ)
  | resLoanDeadRight hτ hdead hpc hcf hinner ih =>
      exact .resLoanDeadRight hτ (hΓΓ'.lftDead hdead) hpc hcf (ih hΓΓ' hΓ'Γ)
  | box hv hτ _ ih => exact .box hv hτ (ih hΓΓ' hΓ'Γ)
  | botBot hv hτ hcompat => exact .botBot hv hτ hcompat
  | botEnter hv _ ih => exact .botEnter hv (ih hΓΓ' hΓ'Γ)
  | bot hτ hcompat => exact .bot hτ hcompat
  | shrLoanLeft hv _ ih => exact .shrLoanLeft hv (ih hΓΓ' hΓ'Γ)
  | mutLoanRight hτ _ ih =>
      exact .mutLoanRight hτ (ih (LftCtx.ctxLe_kill hΓΓ' _) (LftCtx.ctxLe_kill hΓ'Γ _))
  | shrLoanRight hτ _ ih => exact .shrLoanRight hτ (ih hΓΓ' hΓ'Γ)
  | mutLoanRightExists hτ hm _ hs ih =>
      exact .mutLoanRightExists hτ hm (ih hΓΓ' hΓ'Γ) (BC.ExtSubtype.equiv_ext hΓΓ' hΓ'Γ hs)
  | resBorrowRightExists hτ hm _ hs ih =>
      exact .resBorrowRightExists hτ hm (ih hΓΓ' hΓ'Γ) (BC.ExtSubtype.equiv_ext hΓΓ' hΓ'Γ hs)
  | lower hm hle _ ih => exact .lower hm (hΓΓ'.lftLe hle) (ih hΓΓ' hΓ'Γ)
  | adt hv hτ hd hlenα hlenτ hcompat hm hηs hηρ hfield hlen _ ih =>
      exact .adt hv hτ hd hlenα hlenτ hcompat hm hηs
        (fun ρ hmρ l hl => hΓΓ'.lftLe (hηρ ρ hmρ l hl)) hfield hlen
        (fun k hk hk' => ih k hk hk' hΓΓ' hΓ'Γ)
  | adtView hv hτ hmρ hd hlenα hlenτ hcompat hm hfield hlen _ ih =>
      exact .adtView hv hτ hmρ hd hlenα hlenτ hcompat hm hfield hlen
        (fun k hk hk' => ih k hk hk' hΓΓ' hΓ'Γ)
  | cons hv hτ hlenτ hcompat hlen _ ih =>
      exact .cons hv hτ hlenτ hcompat hlen (fun k hk => ih k hk hΓΓ' hΓ'Γ)

/-- LLBCα subtyping preserves liveness of every concrete mutable loan. -/
private theorem Values.MutLoansLive.pointwise {Γ : BC.LftCtx} :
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
private theorem Value.MutLoansLive.subtype {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (h : v.MutLoansLive Γ.ctx) (hsub : Subtype D Δ Γ Α Λ v v') :
    v'.MutLoansLive Γ.ctx := by
  revert h
  apply Subtype.rec (t := hsub)
    (motive := fun _ _ v v' _ =>
      v.MutLoansLive Γ.ctx → v'.MutLoansLive Γ.ctx)
  case fnPtr => intros; subst_vars; trivial
  case literalValue => intros; subst_vars; trivial
  case symbolicElim => intros; subst_vars; trivial
  case symbolicSubtype => intros; subst_vars; trivial
  case ifThenElse =>
      intros; rename_i he₀ he₁ hs ht ih h
      subst he₀; subst he₁
      exact ih h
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
    rename_i ih h
    exact ih h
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
      hforget ih h
    subst v
    subst v'
    change v_inner.MutLoansLive _ at h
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
    change v_inner.MutLoansLive _ at h
    have hmll : ∀ i (hi : i ≤ (τ_f :: τs).length),
        vl[i].MutLoansLive Γ.ctx := by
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
      hv hv' hα _ _ hinner ih h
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
      hforget hcompat ih h
    subst v
    subst v'
    exact ih h
  case botBotEmpty =>
    intros
    subst_vars
    trivial
  case botBotValue =>
    intro _ Λ v v' v_inner w_inner τ τ' hv hv' hcompat
      hinner hforget hinnerCompat ih h
    subst v
    subst v'
    exact ih h
  case virtualMutLoanRight =>
    intro _ Λ v v' v_inner v'_inner α τ_f τs
      hv hv' hlive hinner hforget hbase hseq ih h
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
  case resLoan =>
    intros
    subst_vars
    apply_assumption
    assumption
  case resBorrow => intros; subst_vars; trivial
  case cyclicResLoan =>
    intros
    subst_vars
    rename_i ih h
    exact ih h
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
  case ghost =>
    intros
    subst_vars
    apply_assumption
    assumption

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
    (hwf : v.WellFormed D Δ Γ Α allowDead) (hD : D.WellFormed := by assumption) :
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
        | ghost w ηs =>
            simpa only [Value.toBC] using ih (v := w) hwf (by simp only [Value.ghost.sizeOf_spec] at hsize; omega)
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
            exact (hwf.2.2.1).toL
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
        | adt T n? cons αs τs vs ηs =>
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
                obtain ⟨hmlt, _, hrest⟩ := hmatch
                obtain ⟨hlenf, hcompat, _⟩ := hrest _ rfl
                simp only [Value.toBC]
                refine BC.Value.WellFormedL.cons_iff.mpr
                  ⟨fun τ hτ => (hwfa τ hτ).toL, ⟨T_d, hd, hlenτ.symm, hmlt, ?_, ?_⟩, ?_⟩
                · rw [List.length_map, fieldTypes_length_eq T_d n? _ _
                    (T_d.existsArgs n? none) (List.map some ηs) τs τs]
                  exact hlenf.symm
                · intro k hk hk'
                  simp only [List.length_map] at hk'
                  have hkη : k < (T_d.fieldTypes n? (List.replicate T_d.lifetimes.length none) τs
                      (List.map some ηs)).length := by
                    rw [fieldTypes_length_eq T_d n? _ _ _ (T_d.existsArgs n? none) τs τs]
                    exact hk
                  have hc := hcompat k hk' hkη
                  simpa only [List.getElem_map] using
                    (hc.trans (fieldTypes_compat_lfts hD hd hlenτ.symm hwfa k hkη hk)).symm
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
    (h : (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ηr₄).WellFormed D Δ Γ Α allowDead) :
    BC.Compat D τ_p τ_c ∧ BC.Value.WellFormedL D Δ.toBC τ_p ∧
      BC.Value.WellFormedL D Δ.toBC τ_c :=
  ⟨h.1, h.2.2.1.toL, h.2.2.2.1.toL⟩

theorem deadShrBorrow_wf_inv {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool}
    {α : Option Lifetime} {τ_b_0 τ_b : BC.Value}
    (h : (Value.deadShrBorrow α τ_b_0 τ_b).WellFormed D Δ Γ Α allowDead) :
    BC.Value.WellFormedL D Δ.toBC τ_b :=
  h.2.2.1.toL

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
  | .deadMutBorrow _ _ τ_p τ_c_0 τ_c ηs =>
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
      v.toBC.WellFormedLayout D Δ.toBC ∧ v_c.BCWellFormed D Δ ∧
      CompatType D v_c τ_p ∧ BC.Compat D τ_p τ_f ∧
      τ_p.WellFormed D Δ.toBC ∧ τ_f.WellFormed D Δ.toBC ∧
      ∀ τ ∈ τs, τ.WellFormed D Δ.toBC
  | v@(.resBorrow _ _ _ _ τ_p τs _ _ _ τ_f) =>
      v.toBC.WellFormedLayout D Δ.toBC ∧
      τ_p.WellFormed D Δ.toBC ∧ τ_f.WellFormed D Δ.toBC ∧
      ∀ τ ∈ τs, τ.WellFormed D Δ.toBC
  | v@(.activatedResLoan _ _ _ _ _ v_l ηr₆) =>
      v.toBC.WellFormedLayout D Δ.toBC ∧ v_l.BCWellFormed D Δ
  | v@(.activatedResBorrow _ _ _ _ v_b) =>
      v.toBC.WellFormedLayout D Δ.toBC ∧ v_b.BCWellFormed D Δ
  | v@(.cyclicResLoan _ _ _ _ _ τ_f τs v_c) =>
      v.toBC.WellFormedLayout D Δ.toBC ∧ v_c.BCWellFormed D Δ ∧
      τ_f.WellFormed D Δ.toBC ∧ ∀ τ ∈ τs, τ.WellFormed D Δ.toBC
  | v@(.cyclicResBorrow _ _ _ _ _ τ_f τ_p τs) =>
      v.toBC.WellFormedLayout D Δ.toBC ∧
      τ_f.WellFormed D Δ.toBC ∧ τ_p.WellFormed D Δ.toBC ∧
      ∀ τ ∈ τs, τ.WellFormed D Δ.toBC
  | .box v => v.BCWellFormed D Δ
  | .ghost v _ => v.BCWellFormed D Δ
  | .adt T n cons αs? τs vs ηs =>
      (∃ T_d, D.HasTypeDecl T T_d ∧
        (cons = true ↔ αs? = none) ∧
        (∀ αs, αs? = some αs → αs.length = T_d.lifetimes.length) ∧
        τs.length = T_d.typeVars.length ∧
        n < T_d.constructors.length ∧
        ∀ τf, T_d.fieldTypes n (αs?.getD (List.replicate T_d.lifetimes.length none)) τs
            (ηs.map some) = τf →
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
  | ghost w ηs => simpa only [Value.toBC] using Value.BCWellFormed.toBC_closed (v := w) h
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
    (hwf : v.WellFormed D Δ Γ Α allowDead) (hD : D.WellFormed := by assumption) :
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
            exact ⟨BC.Value.WellFormedL.toLayout hbc hcl, hvc, hcp, hpf, hp, hf,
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
            exact ⟨BC.Value.WellFormedL.toLayout hwf.toBC hcl, hwf.2.2.2.2.2.2.2.1,
              hwf.2.2.2.2.2.2.2.2.1, fun τ hτ => (hwf.2.2.2.2.2.2.2.2.2 τ hτ)⟩
        | activatedResLoan =>
            exact ⟨by simpa [Value.toBC] using hwf.2.1.toLayout, ih hwf.2.2.1 (by simp at hsize; omega)⟩
        | ghost w ηs =>
            exact ih (v := w) hwf (by simp only [Value.ghost.sizeOf_spec] at hsize; omega)
        | activatedResBorrow =>
            exact ⟨by simpa [Value.toBC] using hwf.1.toLayout, ih hwf.2.1 (by simp at hsize; omega)⟩
        | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
            have hfut := latestFuture_closed hwf.2.2.2.2.2.1.closed
              (fun τ hτ => (hwf.2.2.2.2.2.2 τ hτ).closed)
            have hcl : (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c).toBC.Closed := by
              cases vis with
              | false => simpa only [Value.toBC] using hfut
              | true =>
                  simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
                  exact ⟨trivial, hfut⟩
            exact ⟨BC.Value.WellFormedL.toLayout hwf.toBC hcl, ih hwf.2.2.2.1 (by simp at hsize; omega),
              hwf.2.2.2.2.2.1, fun τ hτ => (hwf.2.2.2.2.2.2 τ hτ)⟩
        | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
            have hcl : (Value.cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs).toBC.Closed := by
              simp only [Value.toBC]; dsimp only [BC.Value.Closed, BC.Value.ClosedIn]
              exact ⟨lftClosed_coe β, hwf.2.2.2.2.2.1.closed,
                latestFuture_closed hwf.2.2.2.2.2.2.1.closed
                  (fun τ hτ => (hwf.2.2.2.2.2.2.2 τ hτ).closed)⟩
            exact ⟨BC.Value.WellFormedL.toLayout hwf.toBC hcl, hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1,
              fun τ hτ => (hwf.2.2.2.2.2.2.2 τ hτ)⟩
        | deadShrBorrow α τ₀ τ => simp only [Value.BCWellFormed]; exact ⟨hwf.2.2.1, hwf.2.2.2⟩
        | box w =>
            change w.WellFormed D Δ Γ Α allowDead at hwf
            simp only [Value.BCWellFormed]
            exact ih hwf (by
              simp only [Value.box.sizeOf_spec] at hsize; omega)
        | adt T n cns αs τs vs ηs =>
            obtain ⟨⟨T_d, hd, hshape, hlenα, hlenτ, hnlt, _, hrest⟩, hvs, hwfa⟩ := hwf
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
    (hwf : Values.WellFormed D Δ Γ Α vs allowDead) (hD : D.WellFormed := by assumption) :
    ∀ v ∈ vs, v.toBC.Closed := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  exact (hwf.get i hi).bcWellFormed.toBC_closed

/-- The BC view of a well-formed LLBCα value is closed; used by `lcv_close`. -/
theorem Value.WellFormed.toBC_closed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value}
    (hwf : v.WellFormed D Δ Γ Α allowDead) (hD : D.WellFormed := by assumption) :
    v.toBC.Closed :=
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
    {v : Value} (hwf : v.BCWellFormed D Δ) (hD : D.WellFormed := by assumption) :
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
        | ghost w ηs =>
            simpa only [Value.toBC] using ih (v := w) hwf (by simp only [Value.ghost.sizeOf_spec] at hsize; omega)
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
        | adt T n cns αs τs vs ηs =>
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
                · rw [List.length_map, fieldTypes_length_eq T_d n _ _
                    (T_d.existsArgs n none) (List.map some ηs) τs τs]
                  exact hlenf.symm
                · intro k hk hk'
                  simp only [List.length_map] at hk'
                  have hkη : k < (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs
                      (List.map some ηs)).length := by
                    rw [fieldTypes_length_eq T_d n _ _ _ (T_d.existsArgs n none) τs τs]
                    exact hk
                  have hc := hcompat k hk' hkη
                  simpa only [List.getElem_map] using
                    (hc.trans (fieldTypes_compat_lfts hD hd hlenτ.symm hwfa k hkη hk)).symm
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
theorem Value.BCWellFormed.toBC_layout {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v : Value} (hwf : v.BCWellFormed D Δ) (hD : D.WellFormed := by assumption) :
    BC.Value.WellFormedLayout D Δ.toBC v.toBC :=
  BC.Value.WellFormedL.toLayout hwf.toBC hwf.toBC_closed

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
      | ghost w ηs =>
          simpa only [Value.toBC] using
            ih (sizeOf w) (by rw [← hsize]; simp only [Value.ghost.sizeOf_spec]; omega)
              (v := w) hfrozen rfl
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

/-- A lifetime map that never produces `∅` never produces `∅` on lifetime variables. -/
theorem mapFree_ne_none {g : Option BC.Lifetime → Option BC.Lifetime}
    (hg : ∀ a, g a ≠ none) (α : Option BC.LftVar) : BC.LftVar.mapFree g α ≠ none := by
  cases α with
  | none =>
      simp only [BC.LftVar.mapFree, BC.LftVar.ofOpt, ne_eq, Option.map_eq_none_iff]
      exact hg none
  | some a =>
      cases a with
      | bound b => simp only [BC.LftVar.mapFree, ne_eq, reduceCtorEq, not_false_eq_true]
      | free x =>
          simp only [BC.LftVar.mapFree, BC.LftVar.ofOpt, ne_eq, Option.map_eq_none_iff]
          exact hg (some x)

/-- Once a lifetime image of `τ` that never produces `∅` is moveable, every lifetime image
    of `τ` is moveable: a loan outside the borrows, boxes, pointers and layout annotations
    would carry a non-empty lifetime. -/
theorem isMoveable_mapOpt_of_nonEmpty {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {g₁ g₂ : Option BC.Lifetime → Option BC.Lifetime} (hg₁ : ∀ a, g₁ a ≠ none) :
    ∀ τ : BC.Value, (τ.mapOptLifetimes g₁).isMoveable D Δ →
      (τ.mapOptLifetimes g₂).isMoveable D Δ := by
  intro τ
  induction τ using BC.Value.induct with
  | lit => intro _; simp only [BC.Value.mapOptLifetimes, BC.Value.isMoveable_lit]
  | var => intro h; simpa only [BC.Value.mapOptLifetimes, BC.Value.isMoveable_var] using h
  | tuple τs ih =>
      intro h
      simp only [BC.Value.mapOptLifetimes, BC.Value.isMoveable_tuple, List.forall_mem_map]
        at h ⊢
      exact fun τ hτ => ih τ hτ (h τ hτ)
  | mutBorrow α =>
      intro h
      simp only [BC.Value.mapOptLifetimes, BC.Value.isMoveable_mutBorrow] at h ⊢
      exact BC.LftVar.LC_mapFree g₂ (BC.LftVar.LC_of_mapFree g₁ h)
  | shrBorrow α =>
      intro h
      simp only [BC.Value.mapOptLifetimes, BC.Value.isMoveable_shrBorrow] at h ⊢
      exact BC.LftVar.LC_mapFree g₂ (BC.LftVar.LC_of_mapFree g₁ h)
  | mutLoan α τ _ =>
      intro h
      simp only [BC.Value.mapOptLifetimes, BC.Value.isMoveable_mutLoan] at h
      exact (mapFree_ne_none hg₁ α h.1).elim
  | shrLoan α τ _ =>
      intro h
      simp only [BC.Value.mapOptLifetimes, BC.Value.isMoveable_shrLoan] at h
      exact (mapFree_ne_none hg₁ α h.1).elim
  | resLoan α p c β f _ _ _ =>
      intro h
      simp only [BC.Value.mapOptLifetimes, BC.Value.isMoveable_resLoan] at h
      exact (mapFree_ne_none hg₁ α h.1).elim
  | resBorrow α p β f =>
      intro h
      simp only [BC.Value.mapOptLifetimes, BC.Value.isMoveable_resBorrow] at h ⊢
      exact ⟨BC.LftVar.LC_mapFree g₂ (BC.LftVar.LC_of_mapFree g₁ h.1),
        BC.LftVar.LC_mapFree g₂ (BC.LftVar.LC_of_mapFree g₁ h.2)⟩
  | box => intro _; simp only [BC.Value.mapOptLifetimes, BC.Value.isMoveable_box]
  | adt T αs τs ih =>
      intro h
      simp only [BC.Value.mapOptLifetimes, BC.Value.isMoveable_adt, List.forall_mem_map,
        List.length_map, List.getElem_map] at h ⊢
      obtain ⟨hαs, T_d, C, hd, hC, hs⟩ := h
      exact ⟨fun α hα => BC.LftVar.LC_mapFree g₂ (BC.LftVar.LC_of_mapFree g₁ (hαs α hα)),
        T_d, C, hd, hC, fun j hj hcj => ih _ (List.getElem_mem hj) (hs j hj hcj)⟩
  | cons T n τs υs _ ihυ =>
      intro h
      simp only [BC.Value.mapOptLifetimes, BC.Value.isMoveable_cons, List.forall_mem_map]
        at h ⊢
      exact fun υ hυ => ihυ υ hυ (h υ hυ)
  | bot => intro _; simp only [BC.Value.mapOptLifetimes, BC.Value.isMoveable_bot]
  | fnPtr => intro _; simp only [BC.Value.mapOptLifetimes, BC.Value.isMoveable_fnPtr]
  | symbolic => intro _; simp only [BC.Value.mapOptLifetimes, BC.Value.isMoveable_symbolic]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [BC.Value.mapOptLifetimes, BC.Value.isMoveable_ifThenElse] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩

/-- A live non-empty optional lifetime is not `∅` as a lifetime variable. -/
theorem ofOpt_ne_none {Γ : BC.LftCtx} {α : Option BC.Lifetime} (h : BC.LftLiveNonempty Γ α) :
    BC.LftVar.ofOpt α ≠ none := by
  cases α with
  | none => exact h.elim
  | some x => simp only [BC.LftVar.ofOpt, Option.map_some, ne_eq, reduceCtorEq, not_false_eq_true]

/-- A moveable type whose lifetimes are all live has moveable lifetime images: a moveable
    loan carries `∅`, which is not live. -/
theorem isMoveable_mapOpt_of_allLive {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {τ : BC.Value} (hl : BC.Value.AllLiveLifetimes Γ τ) :
    τ.isMoveable D Δ → ∀ g : Option BC.Lifetime → Option BC.Lifetime,
      (τ.mapOptLifetimes g).isMoveable D Δ := by
  induction hl with
  | lit heq => intro _ g; subst heq; simp only [BC.Value.mapOptLifetimes, BC.Value.isMoveable_lit]
  | var heq =>
      intro h g; subst heq
      simpa only [BC.Value.mapOptLifetimes, BC.Value.isMoveable_var] using h
  | tuple heq _ ih =>
      intro h g; subst heq
      simp only [BC.Value.mapOptLifetimes, BC.Value.isMoveable_tuple, List.forall_mem_map]
        at h ⊢
      intro τ hτ
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
      exact ih i hi (h _ hτ) g
  | mutBorrow heq _ _ _ =>
      intro h g; subst heq
      simp only [BC.Value.mapOptLifetimes, BC.Value.isMoveable_mutBorrow] at h ⊢
      exact BC.LftVar.LC_mapFree g h
  | shrBorrow heq _ _ =>
      intro h g; subst heq
      simp only [BC.Value.mapOptLifetimes, BC.Value.isMoveable_shrBorrow] at h ⊢
      exact BC.LftVar.LC_mapFree g h
  | mutLoan heq hα _ =>
      intro h _; subst heq
      simp only [BC.Value.isMoveable_mutLoan, BC.LftVar.monadLift_eq_ofOpt] at h
      exact (ofOpt_ne_none hα h.1).elim
  | shrLoan heq hα _ =>
      intro h _; subst heq
      simp only [BC.Value.isMoveable_shrLoan, BC.LftVar.monadLift_eq_ofOpt] at h
      exact (ofOpt_ne_none hα h.1).elim
  | resBorrow heq _ _ _ _ =>
      intro h g; subst heq
      simp only [BC.Value.mapOptLifetimes, BC.Value.isMoveable_resBorrow] at h ⊢
      exact ⟨BC.LftVar.LC_mapFree g h.1, BC.LftVar.LC_mapFree g h.2⟩
  | resLoan heq hα _ _ _ _ =>
      intro h _; subst heq
      simp only [BC.Value.isMoveable_resLoan, BC.LftVar.monadLift_eq_ofOpt] at h
      exact (ofOpt_ne_none hα h.1).elim
  | box heq _ => intro _ g; subst heq; simp only [BC.Value.mapOptLifetimes, BC.Value.isMoveable_box]
  | adt heq _ _ ih =>
      intro h g; subst heq
      simp only [BC.Value.mapOptLifetimes, BC.Value.isMoveable_adt, List.forall_mem_map,
        List.length_map, List.getElem_map] at h ⊢
      obtain ⟨hαs, T_d, C, hd, hC, hs⟩ := h
      exact ⟨fun α hα => BC.LftVar.LC_mapFree g (hαs α hα), T_d, C, hd, hC,
        fun j hj hcj => ih j hj (hs j hj hcj) g⟩
  | cons heq _ ih =>
      intro h g; subst heq
      simp only [BC.Value.mapOptLifetimes, BC.Value.isMoveable_cons, List.forall_mem_map]
        at h ⊢
      intro υ hυ
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
      exact ih k hk (h _ hυ) g
  | bot heq => intro _ g; subst heq; simp only [BC.Value.mapOptLifetimes, BC.Value.isMoveable_bot]
  | symbolic heq =>
      intro _ g; subst heq; simp only [BC.Value.mapOptLifetimes, BC.Value.isMoveable_symbolic]
  | ifThenElse heq _ _ ih₀ ih₁ =>
      intro h g; subst heq
      simp only [BC.Value.mapOptLifetimes, BC.Value.isMoveable_ifThenElse] at h ⊢
      exact ⟨ih₀ h.1 g, ih₁ h.2 g⟩
  | fnPtr heq _ _ _ _ =>
      intro _ g; subst heq; simp only [BC.Value.mapOptLifetimes, BC.Value.isMoveable_fnPtr]

/-- The replacement of the dead lifetimes never produces `∅`. -/
theorem substDead_ne_none (K : BC.LftCtx) (γ : BC.Lifetime) (a : Option BC.Lifetime) :
    K.substDead γ a ≠ none := by
  by_cases hd : BC.LftDead K a
  · simp only [BC.LftCtx.substDead, if_pos hd, ne_eq, reduceCtorEq, not_false_eq_true]
  · simp only [BC.LftCtx.substDead, if_neg hd]
    intro ha
    subst ha
    exact hd .empty

/-- M1 at `replace_dead`: the move part of the forget/move clause does not depend on the
    context nor on the fresh lifetime of the instance. -/
theorem isMoveable_replaceDead_transfer {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {K₁ K₂ : BC.LftCtx} {γ₁ γ₂ : BC.Lifetime} {τ : BC.Value}
    (h : (BC.Value.replaceDead K₁ γ₁ τ).isMoveable D Δ) :
    (BC.Value.replaceDead K₂ γ₂ τ).isMoveable D Δ :=
  isMoveable_mapOpt_of_nonEmpty (substDead_ne_none K₁ γ₁) τ h

end BorrowCheck.LLBCA

end
