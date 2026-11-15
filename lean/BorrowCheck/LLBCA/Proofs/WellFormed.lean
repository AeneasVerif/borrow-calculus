module

public import BorrowCheck.LLBCA.Proofs.Subtyping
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
public import BorrowCheck.LLBCA.Proofs.ExtSubtypeTransport
public import BorrowCheck.LLBCA.Proofs.KillStepRechoose

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- The field count recorded by a well-formed ADT value is the length of every
    instantiation of its declared fields. -/
theorem length_eq_fieldTypes {T_d : BC.TypeDecl} {n : Nat} {vs : List Value}
    (h : vs.length = (T_d.ctor n).fields.length) (αs : List (Option Lifetime))
    (τs : List BC.Value) (γs : List (Option Lifetime)) :
    vs.length = (T_d.fieldTypes n αs τs γs).length := by
  rw [BC.TypeDecl.length_fieldTypes, BC.Constructor.types, List.length_map]
  exact h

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
noncomputable def Value.alphaAt (Γ : BC.LftCtx) : BC.LftSet → Value → PathElems → BC.LftSet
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
  | Α, .adt _ _ _ _ _ vs _ _, .field i :: P =>
      match vs[i]? with
      | some v => Value.alphaAt Γ Α v P
      | none => Α
  | Α, _, _ => Α

/-- The coverage conjunct of the cyclic clauses of `Value.WellFormed` (cyclic mutable
    loan, cyclic reserved borrow): every member of the stored set `Α_c` is dead (in
    the permissive mode) or below a live member of the index `Α`. It has exactly the
    shape of the hidden shared loan's justification, pointwise. -/
def CyclicCover (Γ : BC.LftCtx) (Α Α_c : BC.LftSet) (allowDead : Bool) : Prop :=
  ∀ γ, some γ ∈ Α_c →
    (allowDead ∧ BC.LftDead Γ (some γ)) ∨
    ∃ x ∈ Α, BC.LftLe Γ (some γ) x ∧ ¬ BC.LftDead Γ x

theorem CyclicCover.mono_allowDead {Γ : BC.LftCtx} {Α Α_c : BC.LftSet}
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
theorem CyclicCover.of_live {Γ : BC.LftCtx} {Α Α_c : BC.LftSet}
    {allowDead allowDead' : Bool} (h : CyclicCover Γ Α Α_c allowDead)
    (hl : ∀ γ ∈ Α_c, BC.LftLiveOpt Γ γ) :
    CyclicCover Γ Α Α_c allowDead' := by
  intro γ hγ
  rcases h γ hγ with hdead | hex
  · exact absurd hdead.2 (liveOpt_some_not_dead (hl _ hγ))
  · exact Or.inr hex

/-- Retargeting the index of a coverage conjunct, as for the hidden shared loan in
    `Value.WellFormed.change_alpha`. -/
theorem CyclicCover.retarget {Γ : BC.LftCtx} {Α Α' Α_c : BC.LftSet} {allowDead : Bool}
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
theorem CyclicCover.subset {Γ : BC.LftCtx} {Α Α_c Α'_c : BC.LftSet} {allowDead : Bool}
    (h : CyclicCover Γ Α Α_c allowDead) (hsub : Α'_c ⊆ Α_c) :
    CyclicCover Γ Α Α'_c allowDead :=
  fun γ hγ => h γ (hsub hγ)

/-- Lifetime-context weakening of a coverage conjunct, as for the hidden shared loan
    in `Value.WellFormed.mono`. -/
theorem CyclicCover.mono {Γ Γ' : BC.LftCtx} {Α Α_c : BC.LftSet} {allowDead : Bool}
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
    well-formed shared subtype of its visible type. -/
theorem Value.WellFormed.fnPtr_pin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    BC.SharedSubtype D Δ.toBC Γ τ_fn_0 τ_fn ∧ BC.Value.WellFormedL D Δ.toBC τ_fn_0 ∧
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
        (f_d.copyClause j = true → BC.Copyable D Δ.toBC τ'_j) ∧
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
    (hpin : BC.SharedSubtype D Δ.toBC Γ' τ_fn_0 τ_fn) :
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
    (hpin : BC.SharedSubtype D Δ.toBC Γ τ_fn_0 τ'_fn)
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
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    SharedSubtypeVT D Δ Γ (.fnPtr f τs τ_fn τ_fn_0) τ_fn := by
  have hpin := h.fnPtr_pin.1
  obtain ⟨n, C, τs', τ', hτ⟩ := h.fnPtr_shape
  exact .fnPtr (n := n) (C' := C) (τs' := τs') (τ'_out := τ') rfl hτ hpin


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
            obtain ⟨hvs, hwfa, hshape⟩ := hwf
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
            exact ⟨listKey vs hvs hvsSize, hwfa, hshape⟩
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
        ih (Values.WellFormed.get hwf.1 _ hi)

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
theorem Value.alphaAt_append {Γ : BC.LftCtx} {v r : Value} {P : PathElems}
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
theorem Values.FrozenIn.get {Γ : BC.LftCtx} {vs : List Value}
    (h : Values.FrozenIn Γ vs) (i : Nat) (hi : i < vs.length) :
    (vs[i]'hi).FrozenIn Γ := by
  induction vs generalizing i with
  | nil => exact absurd hi (by simp)
  | cons w ws ih =>
      cases i with
      | zero => exact h.1
      | succ n => exact ih h.2 n (by simpa using hi)

/-- Frozenness is inherited by every value a read reaches: `Value.Frozen`
    descends into every child a path element can select. -/
theorem Value.FrozenIn.read {Γ : BC.LftCtx} {v r : Value} {P : PathElems}
    (hfrozen : v.FrozenIn Γ) (hread : Read v P r) : r.FrozenIn Γ := by
  induction hread with
  | ifThenElse hv hp hr ih =>
      subst hv
      exact ih hfrozen.1
  | base _ hv =>
      subst hv
      exact hfrozen
  | var hv _ _ ih =>
      subst hv
      exact ih (by simpa only [Value.FrozenIn] using hfrozen)
  | derefBox hv _ _ ih =>
      subst hv
      exact ih (by simpa only [Value.FrozenIn] using hfrozen)
  | derefMutBorrow hv _ _ ih =>
      subst hv
      exact ih (by simpa only [Value.FrozenIn] using hfrozen.2.2.2.2)
  | cyclicMutBorrow hv _ _ ih =>
      subst hv
      exact ih (by simpa only [Value.FrozenIn] using hfrozen.2.2.2.2.2)
  | virtualMutLoan hv _ _ ih =>
      subst hv
      exact ih (by simpa only [Value.FrozenIn] using hfrozen.2.2.1)
  | fakeMutLoan hv _ _ ih =>
      subst hv
      exact ih (by simpa only [Value.FrozenIn] using hfrozen.2)
  | resLoan hv _ _ ih =>
      subst hv
      exact ih hfrozen.2.2.2.2.1
  | activatedResLoan hv _ _ ih | activatedResBorrow hv _ _ ih | cyclicResLoan hv _ _ ih =>
      subst hv
      exact ih hfrozen.2.2.1
  | bot hv _ _ ih =>
      subst hv
      exact ih (by simpa only [Value.FrozenIn] using hfrozen)
  | shrLoan hv _ _ ih =>
      subst hv
      exact ih (by simpa only [Value.FrozenIn] using hfrozen.2)
  | fieldTuple hv hlookup _ _ ih =>
      subst hv
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      subst hget
      exact ih
        (Values.FrozenIn.get (by simpa only [Value.FrozenIn] using hfrozen) _ hi)
  | fieldAdt hv hlookup _ _ ih =>
      subst hv
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      subst hget
      exact ih
        (Values.FrozenIn.get (by simpa only [Value.FrozenIn] using hfrozen.1) _ hi)

/-- `Value.FrozenIn.read` for `valuefrozen`. -/
theorem Value.Frozen.read {Γ : LftCtx} {v r : Value} {P : PathElems}
    (hfrozen : v.Frozen Γ) (hread : Read v P r) : r.Frozen Γ :=
  Value.FrozenIn.read hfrozen hread

/-- The environment-level descent index: the index `Value.alphaAt` reaches at
    `π.projs` inside the binding `π.pos` names, started from `∅` — the index at
    which `Env.WellFormed.bindingsWf` states a root's well-formedness. -/
noncomputable def Env.alphaAt (Ω : Env) (Γ : BC.LftCtx) (π : Path) : BC.LftSet :=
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
theorem Env.alphaAt_append {Γ : BC.LftCtx} {Ω : Env} {π : Path} {v : Value} {Q : PathElems}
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
  | @fieldAdt v v' child T n cons αs? τs vs ηs _ i projs tail he0 hlookup hprojs hread ih =>
      subst he0
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      subst hget
      cases αs? with
      | none => exact ih (Values.AllValidLifetimes.get hal.1 _ hi)
      | some αs => exact ih (Values.AllValidLifetimes.get hal.2.2.1 _ hi)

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
    (motive_1 := fun _ _ _ _ _ _ => True)
    (motive_2 := fun Γ Α inside v _ =>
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
      intros; rename_i he hv ih Α' hΑ
      exact .ifThenElse he (ih Α' hΑ)
  case refl => intros; trivial
  case ghost => intros; trivial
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
    -- the inner premise sits at `inside = true`, where the index is inert
    intros
    rename_i hv hnl hV hHl hloc hgv hpre hsub _ ih _ _
    exact .mutBorrow hv hnl hV hHl hloc hgv hpre hsub (ih _ (fun _ _ => Or.inl rfl))
  case deadMutBorrow =>
    intros
    rename_i hv _ _
    exact .deadMutBorrow hv
  case mutLoan =>
    intros
    rename_i hv hbc _ hΑ''
    exact .mutLoan hv (hbc.change_alpha_of_inside hΑ'')
  case cyclicMutLoan =>
    intros
    rename_i hv hbc _ hΑ''
    exact .cyclicMutLoan hv (hbc.change_alpha_of_inside hΑ'')
  case cyclicMutBorrow =>
    intros
    rename_i hv _ _
    exact .cyclicMutBorrow hv
  case virtualMutLoan =>
    intros
    rename_i hv hbc _ ih Α'' hΑ''
    exact .virtualMutLoan hv (hbc.change_alpha_of_inside hΑ'') (ih Α'' hΑ'')
  case fakeMutLoan =>
    intros
    rename_i hv hallow _ ih Α'' hΑ''
    exact .fakeMutLoan hv hallow (ih Α'' hΑ'')
  case shrLoan =>
    intro Γ
    intros
    rename_i vis _ β hv hvis _ ih Α'' hΑ''
    have hallow : vis = true →
        _ ∨ BC.LftDead Γ β ∨ ∃ γ ∈ Α'', BC.LftLe Γ β γ := fun hvistrue => by
      rcases hvis hvistrue with hin | hdead | ⟨γ, hγ, hle⟩
      · exact Or.inl hin
      · exact Or.inr (Or.inl hdead)
      · rcases hΑ'' γ hγ with hin | hdead | ⟨δ, hδ, hle'⟩
        · exact Or.inl hin
        · exact Or.inr (Or.inl (BC.LftDead.leDead hdead hle))
        · exact Or.inr (Or.inr ⟨δ, hδ, BC.LftLe.trans hle hle'⟩)
    refine .shrLoan hv hallow (ih _ (fun b hb => ?_))
    by_cases hvt : vis = true
    case pos =>
      rw [if_pos hvt] at hb ⊢
      rcases Finset.mem_insert.mp hb with hbeq | hbΑ
      case inl =>
        subst hbeq
        exact Or.inr (Or.inr ⟨_, Finset.mem_insert_self _ _, BC.LftLe.refl rfl⟩)
      case inr => exact BC.LftSet.allowed_insert (hΑ'' b hbΑ)
    case neg =>
      rw [if_neg hvt] at hb ⊢
      exact hΑ'' b hb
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
    rename_i hv hnl hV hHl hloc hgv hpre ht _ hbc ih Α'' hΑ''
    exact .resLoan hv hnl hV hHl hloc hgv hpre ht (ih _ (fun _ _ => Or.inl rfl))
      (hbc.change_alpha_of_inside hΑ'')
  case resBorrow =>
    intros
    rename_i hv hf Α'' hΑ''
    exact .resBorrow hv (hf.change_alpha_of_inside hΑ'')
  case activatedResLoan =>
    intros
    rename_i hv hf hi ih Α'' hΑ''
    exact .activatedResLoan hv (hf.change_alpha_of_inside hΑ'') (ih Α'' hΑ'')
  case activatedResBorrow =>
    intros
    rename_i hv hf hi ih Α'' hΑ''
    exact .activatedResBorrow hv (hf.change_alpha_of_inside hΑ'') (ih Α'' hΑ'')
  case cyclicResLoan =>
    intros
    rename_i hv hf Α'' hΑ''
    exact .cyclicResLoan hv (hf.change_alpha_of_inside hΑ'')
  case cyclicResBorrow =>
    intros
    rename_i hv hf Α'' hΑ''
    exact .cyclicResBorrow hv (hf.change_alpha_of_inside hΑ'')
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
        exact ⟨αs, hsome, hlenα, hforget.change_alpha_of_inside hΑ''⟩)
      (fun k hk => ih k hk Α'' hΑ'')
  case bot =>
    intros
    rename_i hv _ _
    exact .bot hv

/-- Inside a mutable borrow the index is **inert**: the first disjunct of
    `Forgettable-SharedLoan` always fires, so `Α` may be replaced by anything. -/
theorem Forgettable.change_alpha_inside {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {v : Value}
    (h : Forgettable D Δ Γ Α true v) :
    Forgettable D Δ Γ Α' true v :=
  h.change_alpha (fun _ _ => Or.inl rfl)

/-- The lifetime that `Forgettable-SharedLoan` adds to the enclosing set can be
    removed again when the loan's own side condition holds. -/
theorem Forgettable.of_shrLoan_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {inside vis : Bool} {β : Option Lifetime} {v : Value}
    (h : Forgettable D Δ Γ (if vis = true then insert β Α else Α) inside v)
    (hguard : vis = true → inside = true ∨ BC.LftDead Γ β ∨ ∃ γ ∈ Α, BC.LftLe Γ β γ) :
    Forgettable D Δ Γ Α inside v :=
  h.change_alpha (fun b hb => by
    by_cases hvt : vis = true
    case pos =>
      rw [if_pos hvt] at hb
      rcases Finset.mem_insert.mp hb with hbeq | hbΑ
      case inl =>
        subst hbeq
        exact hguard hvt
      case inr => exact Or.inr (Or.inr ⟨b, hbΑ, BC.LftLe.refl rfl⟩)
    case neg =>
      rw [if_neg hvt] at hb
      exact Or.inr (Or.inr ⟨b, hb, BC.LftLe.refl rfl⟩))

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
        | adt T n? cons αs τs vs ηs =>
            simp only [Value.WellFormed] at hwf ⊢
            obtain ⟨hvs, hwfa, T_d, hd, hshape, hn, hτ, hα, hηs, hfold, hlenf, hcompat,
              htype, hpin⟩ := hwf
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
            exact ⟨listKey vs hvs hvsSize, hwfa, T_d, hd, hshape, hn, hτ, hα, hηs, hfold, hlenf,
              hcompat, fun αs' hc k hk hk' => (htype αs' hc k hk hk').retarget_alpha hΑ', hpin⟩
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


/-- The side condition of `Forgettable.mono_aux`: the two contexts have the same BC
    lifetime context, or the lists of the value are unconstrained in the target (the
    kill-steps of Forgettable-MutableBorrow / -ReservedLoan hide them). Proof-only. -/
def ForgetMonoHyp (Γ Γ' : LftCtx) (v : Value) : Prop :=
  Γ.toLftCtx = Γ'.toLftCtx ∨ v.ListsUnconstrained Γ'.toLftCtx

theorem ForgetMonoHyp.of_subset {Γ Γ' : LftCtx} {v w : Value}
    (h : ForgetMonoHyp Γ Γ' v) (hs : w.hiddenLists ⊆ v.hiddenLists) : ForgetMonoHyp Γ Γ' w :=
  h.imp_right (fun hU => hU.of_subset hs)

theorem ForgetMonoHyp.read {Γ Γ' : LftCtx} {v w : Value} {P : PathElems}
    (h : ForgetMonoHyp Γ Γ' v) (hr : Read v P w) : ForgetMonoHyp Γ Γ' w :=
  h.imp_right (fun hU => hU.read hr)

/-- `ForgetMonoHyp` for the contents of a kill-step: the contexts extended by
    `{β^? ≤ η | η ∈ S}`. -/
theorem ForgetMonoHyp.extendC {Γ Γ' : LftCtx} {v : Value} {β : Option Lifetime}
    {S : Finset Lifetime} (h : ForgetMonoHyp Γ Γ' v) (hnl : S ≠ ∅ → Value.NotInHiddenLists β v) :
    ForgetMonoHyp (Γ.extendC (LftOptConstraint.leSet β S))
      (Γ'.extendC (LftOptConstraint.leSet β S)) v := by
  rcases h with heq | hU
  · left
    rw [LftCtx.toLftCtx_extendC, LftCtx.toLftCtx_extendC, heq]
  · right
    rw [LftCtx.toLftCtx_extendC]
    exact hU.extendLeSet hnl

/-- `ForgetMonoHyp` transports the extended step of a kill-step. -/
theorem ForgetMonoHyp.killStep {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {v : Value}
    {β : Option Lifetime} {H : Finset Lifetime} {τ τ' : BC.Value} (hΓΓ' : BC.Ctx.Le Γ Γ')
    (h : ForgetMonoHyp Γ Γ' v) (hnl : Value.NotInHiddenLists β v) (hHl : H ⊆ v.hiddenLists)
    (hs : ExtSubtype .permissive D Δ.toBC (BC.ExtLftCtx.mk (Γ.kill β) H ∅ ∅) ∅ .regular τ τ') :
    ExtSubtype .permissive D Δ.toBC (BC.ExtLftCtx.mk (Γ'.kill β) H ∅ ∅) ∅ .regular τ τ' := by
  rw [LftCtx.toLftCtx_kill] at hs ⊢
  rcases h with heq | hU
  · rw [← heq]
    exact hs
  · exact hU.extSubtype_kill_mono hΓΓ' hnl hHl hs

/-- The kill-step of Forgettable-MutableBorrow / -ReservedLoan transported along
    lifetime-context weakening: the fresh set `V` is re-chosen for the target context,
    keeping the content binders `H ∖ V`. -/
theorem Forgettable.killStep_mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {v_c : Value} {β : Option Lifetime} {τ_p κ_c τ_c : BC.Value} {H V : Finset Lifetime}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hM : ForgetMonoHyp Γ Γ' v_c)
    (hnl : H \ V ≠ ∅ → Value.NotInHiddenLists β v_c)
    (hV : V ∩ (Γ.toLftCtx.lifetimes ∪ v_c.allLifetimes ∪ τ_p.allLifetimes ∪
      optionalLifetimeSet β) = ∅)
    (hHl : H ⊆ v_c.hiddenLists ∪ V) (hloc : Value.LocalVis H v_c)
    (hgv : GhostView D v_c κ_c)
    (hpre : BC.Subtype D Δ.toBC (((Γ.dropConstraints v_c.hiddenLists).addLiveSet V).kill β) ∅
      κ_c τ_c)
    (hsub : ExtSubtype .permissive D Δ.toBC
      (BC.ExtLftCtx.mk (((Γ.dropConstraints v_c.hiddenLists).addLiveSet V).kill β) H ∅ ∅)
      ∅ .regular τ_c τ_p) :
    ∃ V' H' κ'_c τ'_c,
      V' ∩ (Γ'.toLftCtx.lifetimes ∪ v_c.allLifetimes ∪ τ_p.allLifetimes ∪
        optionalLifetimeSet β) = ∅ ∧
      H' ⊆ v_c.hiddenLists ∪ V' ∧ H' \ V' = H \ V ∧ Value.LocalVis H' v_c ∧
      GhostView D v_c κ'_c ∧
      BC.Subtype D Δ.toBC (((Γ'.dropConstraints v_c.hiddenLists).addLiveSet V').kill β) ∅
        κ'_c τ'_c ∧
      ExtSubtype .permissive D Δ.toBC
        (BC.ExtLftCtx.mk (((Γ'.dropConstraints v_c.hiddenLists).addLiveSet V').kill β) H' ∅ ∅)
        ∅ .regular τ'_c τ_p := by
  have hk : KillStep D Δ Γ β v_c τ_p H V := ⟨hV, hHl, hloc, κ_c, τ_c, hgv, hpre, hsub⟩
  obtain ⟨V', H', hHV, hk'⟩ : ∃ V' H', H' \ V' = H \ V ∧ KillStep D Δ Γ' β v_c τ_p H' V' := by
    rcases hM with heq | hU
    · exact ⟨V, H, rfl, hk.congr_ctx heq⟩
    · exact hk.mono hΓΓ' hU hnl
  obtain ⟨hV', hHl', hloc', κ'_c, τ'_c, hgv', hpre', hsub'⟩ := hk'
  exact ⟨V', H', κ'_c, τ'_c, hV', hHl', hHV, hloc', hgv', hpre', hsub'⟩

/-- LLBCα forgettability is preserved by lifetime-context weakening, under
    `ForgetMonoHyp`. -/
theorem Forgettable.mono_aux {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : BC.LftSet}
    {inside : Bool} {v : Value}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hH : ForgetMonoHyp Γ Γ' v) (h : Forgettable D Δ Γ Α inside v) :
    Forgettable D Δ Γ' Α inside v := by
  revert Γ'
  apply Forgettable.rec (t := h)
    (motive_1 := fun _ _ _ _ _ _ => True)
    (motive_2 := fun Γ Α inside v _ =>
      ∀ Γ' : LftCtx, BC.Ctx.Le Γ Γ' → ForgetMonoHyp Γ Γ' v → Forgettable D Δ Γ' Α inside v)
  case ghost => intros; trivial
  case literalValue => intros; trivial
  case symbolicElim => intros; trivial
  case symbolicSubtype => intros; trivial
  case ifThenElse => intros; trivial
  case fnPtr => intros; trivial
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
    rename_i hv _ _ _
    exact .lit hv
  case var =>
    intros
    rename_i hv hc _ _ _
    exact .var hv hc
  case fnPtr =>
    intros
    rename_i hv _ _ _
    exact .fnPtr hv
  case ifThenElse =>
    intros
    rename_i he hv ih Γ' hΓΓ' hH
    subst he
    exact .ifThenElse rfl (ih _ hΓΓ' (hH.read (.ifThenElse rfl rfl (.base rfl rfl))))
  case tuple =>
    intros
    rename_i hv _ ih Γ' hΓΓ' hH
    subst hv
    exact .tuple rfl (fun i hi => ih i hi _ hΓΓ'
      (hH.read (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))))
  case mutBorrow =>
    intros
    rename_i hv hnl hV hHl hloc hgv hpre hsub _ ih Γ' hΓΓ' hH
    subst hv
    have hHc := hH.read (.derefMutBorrow rfl rfl (.base rfl rfl))
    obtain ⟨V', H', κ'_c, τ'_c, hV', hHl', hHV, hloc', hgv', hpre', hsub'⟩ :=
      Forgettable.killStep_mono hΓΓ' hHc hnl hV hHl hloc hgv hpre hsub
    refine .mutBorrow rfl (hHV ▸ hnl) hV' hHl' hloc' hgv' hpre' hsub' ?_
    rw [hHV]
    exact (ih _ (LftCtx.ctxLe_extendC hΓΓ' _) (hHc.extendC hnl)).change_alpha_inside
  case deadMutBorrow =>
    intros
    rename_i hv _ _ _
    exact .deadMutBorrow hv
  case mutLoan =>
    intros
    rename_i hv hbc Γ' hΓΓ' _
    exact .mutLoan hv (hbc.mono hΓΓ')
  case cyclicMutLoan =>
    intros
    rename_i hv hbc Γ' hΓΓ' _
    exact .cyclicMutLoan hv (hbc.mono hΓΓ')
  case cyclicMutBorrow =>
    intros
    rename_i hv _ _ _
    exact .cyclicMutBorrow hv
  case virtualMutLoan =>
    intros
    rename_i hv hbc _ ih Γ' hΓΓ' hH
    subst hv
    exact .virtualMutLoan rfl (hbc.mono hΓΓ')
      (ih _ hΓΓ' (hH.read (.virtualMutLoan rfl rfl (.base rfl rfl))))
  case fakeMutLoan =>
    intros
    rename_i hv hallow _ ih Γ' hΓΓ' hH
    subst hv
    exact .fakeMutLoan rfl (hallow.imp_right hΓΓ'.lftDead)
      (ih _ hΓΓ' (hH.read (.fakeMutLoan rfl rfl (.base rfl rfl))))
  case shrLoan =>
    intros
    rename_i he hvis _ ih Γ' hΓΓ' hH
    subst he
    refine .shrLoan rfl (fun hv => ?_) (ih _ hΓΓ' (hH.read (.shrLoan rfl rfl (.base rfl rfl))))
    rcases hvis hv with hin | hdead | ⟨γ, hγ, hle⟩
    · exact Or.inl hin
    · exact Or.inr (Or.inl (hΓΓ'.lftDead hdead))
    · exact Or.inr (Or.inr ⟨γ, hγ, hΓΓ'.lftLe hle⟩)
  case shrBorrow =>
    intros
    rename_i hv _ _ _
    exact .shrBorrow hv
  case deadShrBorrow =>
    intros
    rename_i hv _ _ _
    exact .deadShrBorrow hv
  case box =>
    intros
    rename_i hv _ ih Γ' hΓΓ' hH
    subst hv
    exact .box rfl (ih _ hΓΓ' (hH.read (.derefBox rfl rfl (.base rfl rfl))))
  case adt =>
    intros
    rename_i he hd hshape hlenτ' hm hlenvs hclause _ ih Γ' hΓΓ' hH
    subst he
    exact .adt rfl hd hshape hlenτ' hm hlenvs
      (fun hc => by
        obtain ⟨αs, hsome, hlenα, hforget⟩ := hclause hc
        exact ⟨αs, hsome, hlenα, hforget.mono hΓΓ'⟩)
      (fun k hk => ih k hk _ hΓΓ'
        (hH.read (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl))))
  case bot =>
    intros
    rename_i hv _ _ _
    exact .bot hv
  case resLoan =>
    intros
    rename_i hv hnl hV hHl hloc hgv hpre ht hi hf ih Γ' hΓΓ' hH
    subst hv
    have hHc := hH.read (.resLoan rfl rfl (.base rfl rfl))
    obtain ⟨V', H', κ'_c, τ'_c, hV', hHl', hHV, hloc', hgv', hpre', ht'⟩ :=
      Forgettable.killStep_mono hΓΓ' hHc hnl hV hHl hloc hgv hpre ht
    refine .resLoan rfl (hHV ▸ hnl) hV' hHl' hloc' hgv' hpre' ht' ?_ (hf.mono hΓΓ')
    rw [hHV]
    exact (ih _ (LftCtx.ctxLe_extendC hΓΓ' _) (hHc.extendC hnl)).change_alpha_inside
  case resBorrow =>
    intros
    rename_i hv hf Γ' hΓΓ' _
    exact .resBorrow hv (hf.mono hΓΓ')
  case activatedResLoan =>
    intros
    rename_i hv hf hi ih Γ' hΓΓ' hH
    subst hv
    exact .activatedResLoan rfl (hf.mono hΓΓ')
      (ih _ hΓΓ' (hH.read (.activatedResLoan rfl rfl (.base rfl rfl))))
  case activatedResBorrow =>
    intros
    rename_i hv hf hi ih Γ' hΓΓ' hH
    subst hv
    exact .activatedResBorrow rfl (hf.mono hΓΓ')
      (ih _ hΓΓ' (hH.read (.activatedResBorrow rfl rfl (.base rfl rfl))))
  case cyclicResLoan =>
    intros
    rename_i hv hf Γ' hΓΓ' _
    exact .cyclicResLoan hv (hf.mono hΓΓ')
  case cyclicResBorrow =>
    intros
    rename_i hv hf Γ' hΓΓ' _
    exact .cyclicResBorrow hv (hf.mono hΓΓ')

/-- LLBCα forgettability is preserved by lifetime-context weakening, when the lists
    of the value are unconstrained in the target context. -/
theorem Forgettable.mono_lists {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : BC.LftSet}
    {inside : Bool} {v : Value}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hU : v.ListsUnconstrained Γ'.toLftCtx)
    (h : Forgettable D Δ Γ Α inside v) :
    Forgettable D Δ Γ' Α inside v :=
  Forgettable.mono_aux hΓΓ' (Or.inr hU) h

/-- LLBCα forgettability only depends on the BC lifetime context. -/
theorem Forgettable.of_toLftCtx_eq {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : BC.LftSet}
    {inside : Bool} {v : Value}
    (heq : Γ.toLftCtx = Γ'.toLftCtx) (h : Forgettable D Δ Γ Α inside v) :
    Forgettable D Δ Γ' Α inside v :=
  Forgettable.mono_aux (by rw [← heq]; exact BC.Ctx.Le.refl _) (Or.inl heq) h

/-- Extending a context by constraints `∅ ≤ η` changes nothing. -/
theorem LftOptConstraint.extend_leSet_none (Γ₀ : BC.LftCtx) (S : Finset Lifetime) :
    Γ₀.extend [] (LftOptConstraint.leSet none S) = Γ₀ := by
  cases Γ₀
  simp [BC.LftCtx.extend, BC.LftCtx.killSet, LftOptConstraint.leSet]

/-- Extending a context by no constraint `{β^? ≤ η | η ∈ ∅}` leaves its BC part unchanged. -/
theorem LftCtx.toLftCtx_extendC_leSet_empty (Γ : LftCtx) (β : Option Lifetime) :
    (Γ.extendC (LftOptConstraint.leSet β ∅)).toLftCtx = Γ.toLftCtx := by
  have he : ∀ Γ₀ : BC.LftCtx, Γ₀.extend [] [] = Γ₀ := by
    intro Γ₀
    cases Γ₀
    simp [BC.LftCtx.extend, BC.LftCtx.killSet]
  rw [LftCtx.toLftCtx_extendC]
  simp only [LftOptConstraint.leSet, Finset.toList_empty, List.map_nil, he]

/-- Forgettability in `Γ` is forgettability in `Γ ∪ {β^? ≤ η | η ∈ ∅}`. -/
theorem Forgettable.extendC_leSet_empty {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {inside : Bool} {v : Value} (β : Option Lifetime) (h : Forgettable D Δ Γ Α inside v) :
    Forgettable D Δ (Γ.extendC (LftOptConstraint.leSet β ∅)) Α inside v :=
  Forgettable.of_toLftCtx_eq (LftCtx.toLftCtx_extendC_leSet_empty Γ β).symm h

/-- Forgettability assumed under the constraints `{β^? ≤ η | η ∈ H}` of
    Forgettable-MutableBorrow / -ReservedLoan holds without them. -/
theorem Forgettable.of_extendC {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {inside : Bool} {β : Option Lifetime} {v : Value} {H : Finset Lifetime}
    (h : Forgettable D Δ (Γ.extendC (LftOptConstraint.leSet β H)) Α inside v) :
    Forgettable D Δ Γ Α inside v := by
  by_cases hl : H = ∅
  · have he : ∀ Γ₀ : BC.LftCtx, Γ₀.extend [] [] = Γ₀ := by
      intro Γ₀
      cases Γ₀
      simp [BC.LftCtx.extend, BC.LftCtx.killSet]
    refine Forgettable.of_toLftCtx_eq ?_ h
    rw [hl, LftCtx.toLftCtx_extendC]
    simp only [LftOptConstraint.leSet, Finset.toList_empty, List.map_nil, he]
  · -- TODO(selfref): O7 LLBCα forgettability of a value `v` with hidden lists, assumed in `Γ ∪ {β^? ≤ η | η ∈ H}` for some `H ⊆ lists(v)` (Forgettable-MutableBorrow/-ReservedLoan), in `Γ` itself.
    sorry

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
  obtain ⟨βs, τ'_j, hfr, hinst, hw, hmove, hcopy, hforget⟩ :=
    hfresh n C₀ τs_fn τ' heq γ hγ₀ j τ_j hj
  have hβ : ∀ {A : BC.LftCtx}, A.lifetimes = Γ.lifetimes → ∀ β ∈ βs, β ∉ A.live := by
    intro A hA β hβ hl
    refine hfr.not_mem hβ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ ?_)))
    rw [← hA, BC.LftCtx.mem_lifetimes_iff_live]
    exact hl
  have hext := hΓΓ'.extend (hβ rfl) (BC.LftVarConstraint.openFree (βs.map some) C₀)
  have hext' := hΓ'Γ.extend (hβ hlfts) (BC.LftVarConstraint.openFree (βs.map some) C₀)
  have hend := replaceDead_congr (γ := γ) (fun a => ⟨hext'.lftDead, hext.lftDead⟩) τ_j
  exact ⟨βs, τ'_j, by rwa [hlfts], hinst.trans hend.symm, hw, hmove, hcopy,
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
    (hwf.fnPtr_pin.1.mono hΓΓ')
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
  obtain ⟨βs₀, v, hfr₀, hinst₀, hw, hmove, hcopy, hforget₀⟩ :=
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
  -- every lifetime of the source instance is `γ₀` or live in `E`
  have hφv : ∀ α ∈ v.allLifetimes, ∃ β, φ (some α) = some β := by
    intro α hα
    rw [hinst] at hα
    rcases BC.allLifetimes_replaceDead hα with rfl | ⟨-, hnd⟩
    · exact ⟨σ α, hφ α hγ₀F⟩
    · refine ⟨σ α, hφ α (hEF α ?_)⟩
      by_contra hn
      exact hnd (BC.LftDead.some_iff.mpr hn)
  refine ⟨βs, v.mapOptLifetimes φ, ⟨hfr.1, hfr.2.1, ?_⟩, hinst',
    BC.Value.wellFormed_mapOptLifetimes hD _ hw,
    fun hm => BC.Value.isMoveable.mapOpt rfl _ (hmove hm),
    fun hc' => BC.Copyable.mapOpt (hcopy hc') hφv,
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
  exact BC.Forgettable.of_subtypeRecCS (he.subtype hD Δ Ξ ∅ hw₁ hw₂).2 h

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
    (hwf.fnPtr_pin.1.mono hΓΓ')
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

/-- `hidden_step` in a sealed context implies `hidden_step` in the unsealed one. -/
theorem LftCtx.HiddenStep.unseal {Γ : LftCtx} {cons cons' : Bool} {ηs ηs' : List Lifetime}
    (h : Γ.seal.HiddenStep cons ηs cons' ηs') : Γ.HiddenStep cons ηs cons' ηs' := by
  rcases h with ⟨h1, h2, h3 | h3 | ⟨-, -, -, h6⟩⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ | h |
    ⟨h1, h2, h3, h4, h5⟩
  · exact Or.inl ⟨h1, h2, Or.inl h3⟩
  · exact Or.inl ⟨h1, h2, Or.inr (Or.inl h3)⟩
  · exact absurd h6 (by simp [LftCtx.seal])
  · exact Or.inr (Or.inl ⟨h1, h2, h3, h4, h5,
      fun hne => absurd (h6 hne) (by simp [LftCtx.seal])⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4,
      fun hne => absurd (h5 hne) (by simp [LftCtx.seal])⟩))

theorem subtypeSequence.unseal {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {τ : BC.Value} {τs : List BC.Value} (h : subtypeSequence D Δ Γ.seal Α τ τs) :
    subtypeSequence D Δ Γ Α τ τs := by
  induction τs generalizing τ with
  | nil => trivial
  | cons τ' τs ih => exact ⟨h.1, ih h.2⟩

private theorem Subtype.unseal_aux {Δ : TyVarCtx} {Γ' : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γ' Α Λ v v') :
    ∀ Γ₀ : LftCtx, Γ' = Γ₀.seal → Subtype D Δ Γ₀ Α Λ v v' := by
  apply Subtype.rec (t := hsub)
    (motive_1 := fun Γ Α Λ source target _ =>
      ∀ Γ₀ : LftCtx, Γ = Γ₀.seal → Subtype D Δ Γ₀ Α Λ source target)
    (motive_2 := fun Γ _ _ _ _ => True)
  case ghost =>
    intro Γ Α Λ v v' hseal hstep Γ₀ hΓ
    subst hΓ
    simp [LftCtx.seal] at hseal
  case fnPtr =>
    intro Γ Α Λ source target f τs τ_fn τ'_fn τ_fn_0 n' C' τs' τ' hs ht hshape hsub Γ₀ hΓ
    subst hΓ
    exact .fnPtr hs ht hshape hsub
  case fnPtr => intros; trivial
  case literalValue =>
    intro Γ Α Λ source target lit hs ht Γ₀ hΓ
    subst hΓ
    exact .literalValue hs ht
  case symbolicElim =>
    intro Γ Α Λ source target s lv hs ht Γ₀ hΓ
    subst hΓ
    exact .symbolicElim hs ht
  case symbolicSubtype =>
    intro Γ Α Λ source target s vis lv lv' hs ht hi ih Γ₀ hΓ
    subst hΓ
    exact .symbolicSubtype hs ht (ih _ rfl)
  case ifThenElse =>
    intro Γ Α Λ source target v v' s b τ_i_0 τ τ' hs ht hi hb ih Γ₀ hΓ
    subst hΓ
    exact .ifThenElse hs ht (ih _ rfl) hb
  case ifThenElse => intros; trivial
  case resLoan =>
    intro Γ Α Λ source target c c' res res' vis vis' ℓ α₀ β₀ α α' β β'
      p p' f ts ts' hs ht ha hb hp hc hpre hseq hd hf hty hvis ih ihf Γ₀ hΓ
    subst hΓ
    exact .resLoan hs ht ha hb hp (ih _ rfl) hpre
      (subtypeSequence.unseal hseq) hd (fun hres => (Forgettable.of_toLftCtx_eq (Γ := Γ₀.seal) (Γ' := Γ₀) rfl (hf hres))) hty hvis
  case resBorrow =>
    intro Γ Α Λ source target res res' ℓ α₀ α α' β₀ β β' p f₀ f f' ts ts' hs ht ha hb hpre hseq hf hd
      Γ₀ hΓ
    subst hΓ
    exact .resBorrow hs ht ha hb hpre
      (subtypeSequence.unseal hseq) hf hd
  case cyclicResLoan =>
    intro Γ Α Λ source target c vis vis' ℓ Α_c β₀ β β' f ts ts' hs ht hb hpre hseq hd Γ₀ hΓ
    subst hΓ
    exact .cyclicResLoan hs ht hb hpre (subtypeSequence.unseal hseq) hd
  case cyclicResBorrow =>
    intro Γ Α Λ source target ℓ Α_c β₀ β β' f₀ f f' p ts ts' hs ht hb hpre hf hseq Γ₀ hΓ
    subst hΓ
    exact .cyclicResBorrow hs ht hb hpre hf
      (subtypeSequence.unseal hseq)
  case activatedResLoan =>
    intro Γ Α Λ source target l l' α α' β β' p p' c c' f f' hs ht hb hd hl hty ih Γ₀ hΓ
    subst hΓ
    exact .activatedResLoan hs ht hb hd (ih _ rfl) hty
  case activatedResBorrow =>
    intro Γ Α Λ source target b b' α α' β β' p p' f f' hs ht hb hl hty ih Γ₀ hΓ
    subst hΓ
    exact .activatedResBorrow hs ht hb (ih _ rfl) hty
  case activatedResLoanLeft =>
    intro Γ Α Λ source target l α β p c f hs hd hl he ih Γ₀ hΓ
    subst hΓ
    exact .activatedResLoanLeft hs hd (ih _ rfl) he
  case activatedResBorrowLeft =>
    intro Γ Α Λ source target b α β p f hs hd hl he ih Γ₀ hΓ
    subst hΓ
    exact .activatedResBorrowLeft hs hd (ih _ rfl) he
  case activatedResLoanRight =>
    intro Γ Α Λ source target α β p c f ht hd hpc hcf hs Γ₀ hΓ
    subst hΓ
    exact .activatedResLoanRight ht hd hpc hcf hs
  case activatedResBorrowRight =>
    intro Γ Α Λ source target α β p f ht hs Γ₀ hΓ
    subst hΓ
    exact .activatedResBorrowRight ht hs
  case resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoan | activatedResBorrow =>
    intros; trivial
  case refl =>
    intro Γ Α Λ source target heq Γ₀ hΓ
    subst hΓ
    exact .refl heq
  case transRule =>
    intro Γ Α Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂ Γ₀ hΓ
    subst hΓ
    exact .transRule (ih₀₁ _ rfl) (ih₁₂ _ rfl)
  case mutBorrow =>
    intro Γ Α Λ source target ℓ α₀ α β τ_p_0 τ_p τ'_p
      v_c v'_c hsource htarget hle hp hcur ih Γ₀ hΓ
    subst hΓ
    exact .mutBorrow hsource htarget hle hp
      (ih _ rfl)
  case deadMutBorrow =>
    intro Γ Α Λ source target α β τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c
      hsource htarget hle hp hc Γ₀ hΓ
    subst hΓ
    exact .deadMutBorrow hsource htarget hle hp hc
  case shrBorrow =>
    intro Γ Α Λ source target ℓ α₀ τ₀ α β τ τ'
      hsource htarget hle hshared Γ₀ hΓ
    subst hΓ
    exact .shrBorrow hsource htarget hle hshared
  case deadShrBorrow =>
    intro Γ Α Λ source target α β τ₀ τ τ'
      hsource htarget hle hshared Γ₀ hΓ
    subst hΓ
    exact .deadShrBorrow hsource htarget hle hshared
  case mutLoan =>
    intro Γ Α Λ source target vis vis' ℓ α₀ α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead Γ₀ hΓ
    subst hΓ
    exact .mutLoan hsource htarget hle hprefix
      (subtypeSequence.unseal hseq) hdead
  case virtualMutLoan =>
    intro Γ Α Λ source target inner inner' α₀ α β τ_f
      τs τs' hsource htarget hle hprefix hinner
      hseq hbase hforget ih _ Γ₀ hΓ
    subst hΓ
    exact .virtualMutLoan hsource htarget hle hprefix
      (ih _ rfl) (subtypeSequence.unseal hseq)
      hbase
      (Forgettable.of_toLftCtx_eq (Γ := Γ₀.seal) (Γ' := Γ₀) rfl hforget)
  case fakeMutLoan =>
    intro Γ Α Λ source target inner inner' α β
      hsource htarget hle hinner ih Γ₀ hΓ
    subst hΓ
    exact .fakeMutLoan hsource htarget hle (ih _ rfl)
  case virtualMutLoanDeadLeft =>
    intro Γ Α Λ source target inner α₀ α τ_f τs vl
      hsource hdead hlen hfirst hlast hsubs htos ih Γ₀ hΓ
    subst hΓ
    exact .virtualMutLoanDeadLeft vl hsource hdead hlen hfirst hlast
      (fun i hi => ih i hi _ rfl) htos
  case fakeMutLoanDeadLeft =>
    intro Γ Α Λ source target inner α hsource hdead hinner ih Γ₀ hΓ
    subst hΓ
    exact .fakeMutLoanDeadLeft hsource hdead (ih _ rfl)
  case shrLoan =>
    intro Γ Α Λ source target inner inner' vis vis' ℓ α β
      hsource htarget hle hguard hinner ih Γ₀ hΓ
    subst hΓ
    exact .shrLoan hsource htarget hle hguard (ih _ rfl)
  case shrLoanDeadLeft =>
    intro Γ Α Λ source target inner vis ℓ α
      hsource hdead hinner ih Γ₀ hΓ
    subst hΓ
    exact .shrLoanDeadLeft hsource hdead (ih _ rfl)
  case box =>
    intro Γ Α Λ source target inner inner'
      hsource htarget hinner ih Γ₀ hΓ
    subst hΓ
    exact .box hsource htarget (ih _ rfl)
  case tuple =>
    intro Γ Α Λ source target vs vs' hsource htarget hlen
      hcomponents ih Γ₀ hΓ
    subst hΓ
    exact .tuple hsource htarget hlen (fun i hi => ih i hi _ rfl)
  case adt =>
    intro Γ Α Λ source target T n cns cns' βs βs' τs_b τs_c vs vs' ηs ηs' τ_h_0? τ'_h_0?
      hsource htarget hshape hshape' hhid hlenη hlenτ hcompτ hargs hpinCons hpin hlen hcomponents
      hfields ih Γ₀ hΓ
    subst hΓ
    exact .adt hsource htarget hshape hshape' hhid.unseal hlenη hlenτ hcompτ hargs hpinCons hpin
      hlen (fun k hk => ih k hk _ rfl) hfields
  case bot =>
    intro Γ Α Λ source target inner inner' τ
      hsource htarget hinner hforget hcompat ih _ Γ₀ hΓ
    subst hΓ
    exact .bot hsource htarget (ih _ rfl) (Forgettable.of_toLftCtx_eq (Γ := Γ₀.seal) (Γ' := Γ₀) rfl hforget)
      hcompat
  case botBotEmpty =>
    intro Γ Α Λ source target τ τ'
      hsource htarget hcompat Γ₀ hΓ
    subst hΓ
    exact .botBotEmpty hsource htarget hcompat
  case botBotValue =>
    intro Γ Α Λ source target inner inner' τ τ'
      hsource htarget hcompat hinner hforget htype ih _ Γ₀ hΓ
    subst hΓ
    exact .botBotValue hsource htarget hcompat (ih _ rfl) (Forgettable.of_toLftCtx_eq (Γ := Γ₀.seal) (Γ' := Γ₀) rfl hforget)
      htype
  case virtualMutLoanRight =>
    intro Γ Α Λ source target inner inner' α τ_f τs
      hsource htarget hlive hinner hforget hbase hseq ih _ Γ₀ hΓ
    subst hΓ
    exact .virtualMutLoanRight hsource htarget hlive (ih _ rfl)
      (Forgettable.of_toLftCtx_eq (Γ := Γ₀.seal) (Γ' := Γ₀) rfl hforget)
      hbase
      (subtypeSequence.unseal hseq)
  case fakeMutLoanRight =>
    intro Γ Α Λ source target inner inner' α
      hsource htarget hinner ih Γ₀ hΓ
    subst hΓ
    exact .fakeMutLoanRight hsource htarget (ih _ rfl)
  case shrLoanRight =>
    intro Γ Α Λ source target inner inner' vis ℓ α
      hsource htarget hfresh hfreshSource hguard hinner ih Γ₀ hΓ
    subst hΓ
    exact .shrLoanRight hsource htarget hfresh hfreshSource hguard (ih _ rfl)
  case cyclicMutBorrow =>
    intro Γ Α Λ source target ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c
      hsource htarget hle hp hc Γ₀ hΓ
    subst hΓ
    exact .cyclicMutBorrow hsource htarget hle hp hc
  case cyclicMutLoan =>
    intro Γ Α Λ source target vis vis' ℓ Α_c α β τ_f τs τs'
      hsource htarget hle hprefix hseq hdead Γ₀ hΓ
    subst hΓ
    exact .cyclicMutLoan hsource htarget hle hprefix
      (subtypeSequence.unseal hseq) hdead
  case lit => intros; trivial
  case var => intros; trivial
  case tuple => intros; trivial
  case adt => intros; trivial
  case mutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case shrLoan => intros; trivial
  case shrBorrow => intros; trivial
  case deadShrBorrow => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial
  case cyclicMutLoan => intros; trivial
  case cyclicMutBorrow => intros; trivial

/-- A subtyping derivation in a sealed context is valid in the unsealed context:
    the seal only forbids folds and unfolds of constructors with existentials. -/
theorem Subtype.unseal {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (hsub : Subtype D Δ Γ.seal Α Λ v v') : Subtype D Δ Γ Α Λ v v' :=
  Subtype.unseal_aux hsub Γ rfl

/-- A sealed sequence is a sequence. -/
theorem subtypedValSequence.of_seal {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {v v_f : Value}
    {τ_seq : List BC.Value}
    (h : subtypedValSequence D Δ Γ.seal Α Λ v τ_seq v_f) :
    subtypedValSequence D Δ Γ Α Λ v τ_seq v_f := by
  cases τ_seq with
  | nil => exact h
  | cons τ τ_seq =>
      obtain ⟨v', hs, ht, hv, hrest⟩ := h
      exact ⟨v', hs.unseal, ht, hv, hrest⟩

/-- Frozen LLBCα values remain frozen when the frozen set grows. -/
theorem Value.FrozenIn.mono {Γ Γ' : BC.LftCtx} {v : Value}
    (hΓΓ' : Γ.frozen ⊆ Γ'.frozen) (h : v.FrozenIn Γ) :
    v.FrozenIn Γ' := by
  have hopt : ∀ {α : Option Lifetime},
      BC.LftFrozenOpt Γ α → BC.LftFrozenOpt Γ' α := by
    intro α hα
    cases α with
    | none => exact hα.elim
    | some α => exact hΓΓ' hα
  have key : ∀ n, ∀ {v : Value}, v.FrozenIn Γ →
      sizeOf v < n → v.FrozenIn Γ' := by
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
            change v.FrozenIn Γ at h
            apply ih h
            have hvBound :
                sizeOf v + 1 ≤ sizeOf (Value.var name v) := by
              simp only [Value.var.sizeOf_spec]
              omega
            omega
        | tuple vs =>
            have listKey : ∀ vs : List Value,
                Values.FrozenIn Γ vs →
                sizeOf (Value.tuple vs) < n + 1 →
                Values.FrozenIn Γ' vs := by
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
            change v.FrozenIn Γ at h
            apply ih h
            have hvBound : sizeOf v + 1 ≤ sizeOf (Value.box v) := by
              simp only [Value.box.sizeOf_spec]
              omega
            omega
        | bot vopt τ =>
            cases vopt with
            | none => trivial
            | some v =>
                change v.FrozenIn Γ at h
                apply ih h
                have hvBound :
                    sizeOf v + 1 ≤ sizeOf (Value.bot (some v) τ) := by
                  simp only [Value.bot.sizeOf_spec,
                    Option.some.sizeOf_spec]
                  omega
                omega
        | adt _ _ _ αs τs vs ηs =>
            have listKey : ∀ vs : List Value,
                Values.FrozenIn Γ vs →
                sizeOf vs < n + 1 →
                Values.FrozenIn Γ' vs := by
              intro vs
              induction vs with
              | nil =>
                  intro h hsize
                  trivial
              | cons v vs ihTail =>
                  intro h hsize
                  exact ⟨ih h.1 (by simp at hsize; omega),
                    ihTail h.2 (by simp at hsize ⊢; omega)⟩
            refine ⟨listKey vs h.1 ?_, fun η hη => hΓΓ' (h.2.1 η hη), ?_, ?_⟩
            · simp only [Value.adt.sizeOf_spec] at hsize
              omega
            · intro hc
              obtain ⟨αs, hsome, hlfts, htypes⟩ := h.2.2.1 hc
              exact ⟨αs, hsome, fun α hα => hopt (hlfts α hα),
                fun τ hτ => BCValueAllFrozenDeep.mono hΓΓ' (htypes τ hτ)⟩
            · intro hc hne τ hτ
              exact BCValueAllFrozenDeep.mono hΓΓ' (h.2.2.2 hc hne τ hτ)
  exact key (sizeOf v + 1) h (Nat.lt_succ_self _)

/-- `valuefrozen` is monotone in the frozen and hidden sets. -/
theorem Value.Frozen.mono {Γ Γ' : LftCtx} {v : Value}
    (hΓΓ' : Γ.frozen ⊆ Γ'.frozen) (hhidden : Γ.hidden ⊆ Γ'.hidden) (h : v.Frozen Γ) :
    v.Frozen Γ' :=
  Value.FrozenIn.mono (Finset.union_subset_union hΓΓ' hhidden) h

/-- `valuefrozen` is monotone in the frozen set (it does not read the hidden set). -/
theorem Value.FrozenValue.mono {Γ Γ' : LftCtx} {v : Value}
    (hΓΓ' : Γ.frozen ⊆ Γ'.frozen) (h : v.FrozenValue Γ) : v.FrozenValue Γ' :=
  ⟨BCValueAllFrozenDeep.mono hΓΓ' h.1, h.2.1.mono hΓΓ' (subset_refl _), h.2.2.1,
    Value.FrozenIn.mono hΓΓ' h.2.2.2⟩

/-- Value well-formedness is preserved by lifetime-context weakening.

    The shared-loan clause requires a hidden loan's justifier to be *live*, and
    that is an *anti*-monotone condition: a weakening may kill lifetimes,
    turning a legal live justifier into a dead one. At the permissive mode the
    loan then falls back on the deadness disjunct — killing the justifier kills
    the loan's own lifetime too, by `Lft-Le-Dead` — so the extra premise
    `hDeadBack`, which says the weakening kills nothing, is only needed at the
    strict mode. -/
theorem Value.WellFormed.mono_aux {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool} {v : Value} (hD : D.WellFormed)
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hFrozenSubset : Γ.frozen ⊆ Γ'.frozen)
    (hDeadBack : allowDead = false →
      ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α)
    (hF : ∀ {w : Value} {Α' : BC.LftSet} {inside : Bool}, w.hiddenLists ⊆ v.hiddenLists →
      Forgettable D Δ Γ Α' inside w → Forgettable D Δ Γ' Α' inside w)
    (hwf : v.WellFormed D Δ Γ Α allowDead) :
    v.WellFormed D Δ Γ' Α allowDead := by
  have key : ∀ n, ∀ {w : Value} {Α : BC.LftSet} {allowDead : Bool},
      w.hiddenLists ⊆ v.hiddenLists →
      (allowDead = false →
        ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α) →
      w.WellFormed D Δ Γ Α allowDead →
      sizeOf w < n → w.WellFormed D Δ Γ' Α allowDead := by
    clear hwf
    intro n
    induction n with
    | zero =>
        intro w Α allowDead hS hDeadBack hwf hsize
        omega
    | succ n ih =>
        intro w Α allowDead hS hDeadBack hwf hsize
        cases w with
        | lit q lv => trivial
        | fnPtr f τs τ_fn => exact Value.WellFormed.fnPtr_mono hD hΓΓ' hDeadBack hwf
        | ifThenElse s b v τ_i_0 τ =>
            exact ⟨ih (Value.hiddenLists_ifThenElse ▸ hS) hDeadBack hwf.1
                (by simp at hsize; omega), hwf.2.1, hwf.2.2.1,
              hwf.2.2.2.1.mono hΓΓ', hwf.2.2.2.2⟩
        | var name v =>
            obtain ⟨τ, hlookup, hwfInner, htype, hvalueFrozen, hwfτ,
              hforget, hcopy⟩ := hwf
            exact ⟨τ, hlookup,
              ih (Value.hiddenLists_var ▸ hS) (fun h => absurd h (by simp)) hwfInner
                (by simp_all; omega),
              htype.mono hΓΓ', hvalueFrozen.mono hFrozenSubset, hwfτ,
              fun hconstraint => hF (Value.hiddenLists_var ▸ hS) (hforget hconstraint), hcopy⟩
        | tuple vs =>
            have listKey : ∀ vs : List Value, (∀ u ∈ vs, u.hiddenLists ⊆ v.hiddenLists) →
                Values.WellFormed D Δ Γ Α vs allowDead →
                sizeOf (Value.tuple vs) < n + 1 →
                Values.WellFormed D Δ Γ' Α vs allowDead := by
              intro vs
              induction vs with
              | nil =>
                  intro hvs hwf hsize
                  trivial
              | cons u vs ihTail =>
                  intro hvs hwf hsize
                  exact ⟨ih (hvs u List.mem_cons_self) hDeadBack hwf.1 (by simp at hsize; omega),
                    ihTail (fun u' hu' => hvs u' (List.mem_cons_of_mem _ hu')) hwf.2
                      (by simp at hsize ⊢; omega)⟩
            exact listKey vs (fun u hu => (Value.hiddenLists_tuple_mem hu).trans hS) hwf hsize
        | mutLoan _ _ _ _ _ _ =>
            exact ⟨hΓΓ'.lftLe hwf.1,
              fun hvis => hΓΓ'.lftDead (hwf.2.1 hvis),
              hwf.2.2.1.mono hΓΓ',
              hwf.2.2.2.1, hwf.2.2.2.2⟩
        | mutBorrow _ _ _ _ _ v =>
            exact ⟨hΓΓ'.lftLe hwf.1, hwf.2.1, hwf.2.2.1.mono hΓΓ',
              (ih (Value.hiddenLists_mutBorrow ▸ hS) hDeadBack hwf.2.2.2.1
                (by simp_all; omega)).change_alpha
                (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'), hwf.2.2.2.2⟩
        | resLoan =>
            obtain ⟨ha, hb, hab, hc, hcp, hpf, hs, hh, hvis, hp, hf, hts⟩ := hwf
            exact ⟨hΓΓ'.lftLe ha, hΓΓ'.lftLe hb, hΓΓ'.lftLe hab,
              (ih (Value.hiddenLists_resLoan ▸ hS) hDeadBack hc (by simp at hsize; omega)).change_alpha
                (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'), hcp, hpf, hs.mono hΓΓ',
              fun hv => ⟨hΓΓ'.lftDead (hh hv).1, (hh hv).2.1.mono hΓΓ',
                hF (Value.hiddenLists_resLoan ▸ hS) (hh hv).2.2⟩, fun hv => hΓΓ'.lftDead (hvis hv), hp, hf, hts⟩
        | resBorrow =>
            obtain ⟨ha, hb, hab, hres, hs, hc, hpin, hp, hf, hts⟩ := hwf
            exact ⟨hΓΓ'.lftLe ha, hΓΓ'.lftLe hb, hΓΓ'.lftLe hab,
              fun hr => hΓΓ'.lftDead (hres hr),
              (hs.mono hΓΓ').retarget_alpha (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'),
              hc, hpin.mono hΓΓ', hp, hf, hts⟩
        | activatedResLoan =>
            exact ⟨hΓΓ'.lftDead hwf.1, hwf.2.1,
              ih (Value.hiddenLists_activatedResLoan ▸ hS) hDeadBack hwf.2.2.1
                (by simp at hsize; omega),
              hwf.2.2.2.mono hΓΓ'⟩
        | activatedResBorrow =>
            exact ⟨hwf.1, ih (Value.hiddenLists_activatedResBorrow ▸ hS) hDeadBack hwf.2.1
                (by simp at hsize; omega),
              hwf.2.2.mono hΓΓ'⟩
        | cyclicResLoan =>
            exact ⟨hΓΓ'.lftLe hwf.1, fun hv => hΓΓ'.lftDead (hwf.2.1 hv),
              hwf.2.2.1.mono hΓΓ',
              ih (Value.hiddenLists_cyclicResLoan ▸ hS) (fun h => absurd h (by simp)) hwf.2.2.2.1
                (by simp at hsize; omega),
              hF (Value.hiddenLists_cyclicResLoan ▸ hS) hwf.2.2.2.2.1,
              hwf.2.2.2.2.2⟩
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
              hwf.2.2.1,
              ih (Value.hiddenLists_cyclicMutBorrow ▸ hS) (fun h => absurd h (by simp)) hwf.2.2.2.1
                (by simp_all; omega),
              hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1.mono hΓΓ',
              hwf.2.2.2.2.2.2.2.1.mono hΓΓ', hwf.2.2.2.2.2.2.2.2⟩
        | virtualMutLoan _ _ v _ _ =>
            exact ⟨ih (Value.hiddenLists_virtualMutLoan ▸ hS) hDeadBack hwf.1 (by simp_all; omega),
              hΓΓ'.lftLe hwf.2.1,
              hwf.2.2.1.mono (LftCtx.ctxLe_kill hΓΓ' _),
              hwf.2.2.2.1.mono hΓΓ',
              hF (Value.hiddenLists_virtualMutLoan ▸ hS) hwf.2.2.2.2.1,
              hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2⟩
        | fakeMutLoan α u =>
            change u.WellFormed D Δ Γ Α allowDead at hwf
            apply ih (Value.hiddenLists_fakeMutLoan ▸ hS) hDeadBack hwf
            have hvBound :
                sizeOf u + 1 ≤ sizeOf (Value.fakeMutLoan α u) := by
              simp only [Value.fakeMutLoan.sizeOf_spec]
              omega
            have hvSucc := lt_of_le_of_lt hvBound hsize
            omega
        | shrLoan vis ℓ α u =>
            have hvSize : sizeOf u < n := by
              have hvBound :
                  sizeOf u + 1 ≤ sizeOf (Value.shrLoan vis ℓ α u) := by
                simp only [Value.shrLoan.sizeOf_spec]
                omega
              have hvSucc := lt_of_le_of_lt hvBound hsize
              omega
            refine ⟨fun hvis => ?_, ih (Value.hiddenLists_shrLoan ▸ hS) hDeadBack hwf.2 hvSize⟩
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
        | box u =>
            change u.WellFormed D Δ Γ Α allowDead at hwf
            apply ih (Value.hiddenLists_box ▸ hS) hDeadBack hwf
            have hvBound : sizeOf u + 1 ≤ sizeOf (Value.box u) := by
              simp only [Value.box.sizeOf_spec]
              omega
            have hvSucc := lt_of_le_of_lt hvBound hsize
            omega
        | bot vopt _ =>
            cases vopt with
            | none => exact hwf
            | some u =>
                exact ⟨hF (Value.hiddenLists_botSome ▸ hS) hwf.1, hwf.2.1,
                  ih (Value.hiddenLists_botSome ▸ hS) hDeadBack hwf.2.2.1 (by simp_all; omega),
                  hwf.2.2.2⟩
        | adt T n? cons αs τs vs ηs =>
            simp only [Value.WellFormed] at hwf ⊢
            obtain ⟨hvs, hwfa, T_d, hd, hshape, hn, hτ, hα, hηs, hfold, hlenf, hcompat,
              htype, hpin, hpinNone⟩ := hwf
            have listKey : ∀ vs : List Value, (∀ u ∈ vs, u.hiddenLists ⊆ v.hiddenLists) →
                Values.WellFormed D Δ Γ Α vs allowDead →
                sizeOf vs < n + 1 →
                Values.WellFormed D Δ Γ' Α vs allowDead := by
              intro vs
              induction vs with
              | nil =>
                  intro hvs hwf hsize
                  trivial
              | cons u vs ihTail =>
                  intro hvs hwf hsize
                  exact ⟨ih (hvs u List.mem_cons_self) hDeadBack hwf.1 (by simp at hsize; omega),
                    ihTail (fun u' hu' => hvs u' (List.mem_cons_of_mem _ hu')) hwf.2
                      (by simp at hsize ⊢; omega)⟩
            have hvsSize : sizeOf vs < n + 1 := by
              simp only [Value.adt.sizeOf_spec] at hsize
              omega
            exact ⟨listKey vs (fun u hu => (Value.hiddenLists_adt_mem hu).trans hS) hvs hvsSize,
              hwfa, T_d, hd, hshape, hn, hτ, hα, hηs, hfold, hlenf,
              hcompat, fun αs' hc k hk hk' => (htype αs' hc k hk hk').mono hΓΓ',
              fun αs' hc => by
                obtain ⟨αs_0, τs_0, hpin0, hsub, hwf0⟩ := hpin αs' hc
                exact ⟨αs_0, τs_0, hpin0, hsub.mono hΓΓ', hwf0⟩, hpinNone⟩
  exact key (sizeOf v + 1) subset_rfl hDeadBack hwf (Nat.lt_succ_self _)

/-- **`Value.WellFormed.mono_aux` without the frozen-set and hidden-set premises**
    (`reports/selfref-frozen-avoidance.md`, §5.6). The value well-formedness reads the frozen
    and hidden sets only through the payload check of its type-variable values, so the two
    premises are replaced by the transport of that check for the payloads read in `v`
    (`hP`). At a call return the frozen set shrinks (`Γ'.frozen ⊆ (Γ ◁ Γ').frozen` fails), and
    `hP` is supplied by the payloads frozen at the caller. -/
theorem Value.WellFormed.mono_aux_payload {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool} {v : Value} (hD : D.WellFormed)
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hDeadBack : allowDead = false →
      ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α)
    (hF : ∀ {w : Value} {Α' : BC.LftSet} {inside : Bool}, w.hiddenLists ⊆ v.hiddenLists →
      Forgettable D Δ Γ Α' inside w → Forgettable D Δ Γ' Α' inside w)
    (hP : ∀ (P : PathElems) (name : String) (u : Value), Read v P (.var name u) →
      u.FrozenValue Γ → u.FrozenValue Γ')
    (hwf : v.WellFormed D Δ Γ Α allowDead) :
    v.WellFormed D Δ Γ' Α allowDead := by
  have hchild : ∀ {w c : Value} (e : PathElem), (∃ P, Read v P w) → w.childAt e = some c →
      ∃ P, Read v P c := by
    rintro w c e ⟨P, hr⟩ hc
    exact ⟨P ++ [e], hr.append (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)⟩
  have hsub : ∀ {w : Value}, (∃ P, Read v P w) → w.hiddenLists ⊆ v.hiddenLists := by
    rintro w ⟨P, hr⟩
    exact hr.hiddenLists_subset
  have key : ∀ n, ∀ {w : Value} {Α : BC.LftSet} {allowDead : Bool},
      (∃ P, Read v P w) →
      (allowDead = false →
        ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α) →
      w.WellFormed D Δ Γ Α allowDead →
      sizeOf w < n → w.WellFormed D Δ Γ' Α allowDead := by
    clear hwf
    intro n
    induction n with
    | zero =>
        intro w Α allowDead hR hDeadBack hwf hsize
        omega
    | succ n ih =>
        intro w Α allowDead hR hDeadBack hwf hsize
        cases w with
        | lit q lv => trivial
        | fnPtr f τs τ_fn => exact Value.WellFormed.fnPtr_mono hD hΓΓ' hDeadBack hwf
        | ifThenElse s b v τ_i_0 τ =>
            exact ⟨ih (hchild (.ifThenElse) hR rfl) hDeadBack hwf.1
                (by simp at hsize; omega), hwf.2.1, hwf.2.2.1,
              hwf.2.2.2.1.mono hΓΓ', hwf.2.2.2.2⟩
        | var name v =>
            obtain ⟨τ, hlookup, hwfInner, htype, hvalueFrozen, hwfτ,
              hforget, hcopy⟩ := hwf
            exact ⟨τ, hlookup,
              ih (hchild (.var) hR rfl) (fun h => absurd h (by simp)) hwfInner
                (by simp_all; omega),
              htype.mono hΓΓ', (by obtain ⟨P, hr⟩ := hR; exact hP P _ _ hr hvalueFrozen), hwfτ,
              fun hconstraint => hF (hsub (hchild (.var) hR rfl)) (hforget hconstraint), hcopy⟩
        | tuple vs =>
            have listKey : ∀ vs : List Value, (∀ u ∈ vs, ∃ P, Read v P u) →
                Values.WellFormed D Δ Γ Α vs allowDead →
                sizeOf (Value.tuple vs) < n + 1 →
                Values.WellFormed D Δ Γ' Α vs allowDead := by
              intro vs
              induction vs with
              | nil =>
                  intro hvs hwf hsize
                  trivial
              | cons u vs ihTail =>
                  intro hvs hwf hsize
                  exact ⟨ih (hvs u List.mem_cons_self) hDeadBack hwf.1 (by simp at hsize; omega),
                    ihTail (fun u' hu' => hvs u' (List.mem_cons_of_mem _ hu')) hwf.2
                      (by simp at hsize ⊢; omega)⟩
            exact listKey vs (fun u hu => by
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
              exact hchild (.field i) hR (List.getElem?_eq_getElem hi)) hwf hsize
        | mutLoan _ _ _ _ _ _ =>
            exact ⟨hΓΓ'.lftLe hwf.1,
              fun hvis => hΓΓ'.lftDead (hwf.2.1 hvis),
              hwf.2.2.1.mono hΓΓ',
              hwf.2.2.2.1, hwf.2.2.2.2⟩
        | mutBorrow _ _ _ _ _ v =>
            exact ⟨hΓΓ'.lftLe hwf.1, hwf.2.1, hwf.2.2.1.mono hΓΓ',
              (ih (hchild (.deref) hR rfl) hDeadBack hwf.2.2.2.1
                (by simp_all; omega)).change_alpha
                (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'), hwf.2.2.2.2⟩
        | resLoan =>
            obtain ⟨ha, hb, hab, hc, hcp, hpf, hs, hh, hvis, hp, hf, hts⟩ := hwf
            exact ⟨hΓΓ'.lftLe ha, hΓΓ'.lftLe hb, hΓΓ'.lftLe hab,
              (ih (hchild (.loan) hR rfl) hDeadBack hc (by simp at hsize; omega)).change_alpha
                (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'), hcp, hpf, hs.mono hΓΓ',
              fun hv => ⟨hΓΓ'.lftDead (hh hv).1, (hh hv).2.1.mono hΓΓ',
                hF (hsub (hchild (.loan) hR rfl)) (hh hv).2.2⟩, fun hv => hΓΓ'.lftDead (hvis hv), hp, hf, hts⟩
        | resBorrow =>
            obtain ⟨ha, hb, hab, hres, hs, hc, hpin, hp, hf, hts⟩ := hwf
            exact ⟨hΓΓ'.lftLe ha, hΓΓ'.lftLe hb, hΓΓ'.lftLe hab,
              fun hr => hΓΓ'.lftDead (hres hr),
              (hs.mono hΓΓ').retarget_alpha (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'),
              hc, hpin.mono hΓΓ', hp, hf, hts⟩
        | activatedResLoan =>
            exact ⟨hΓΓ'.lftDead hwf.1, hwf.2.1,
              ih (hchild (.loan) hR rfl) hDeadBack hwf.2.2.1
                (by simp at hsize; omega),
              hwf.2.2.2.mono hΓΓ'⟩
        | activatedResBorrow =>
            exact ⟨hwf.1, ih (hchild (.loan) hR rfl) hDeadBack hwf.2.1
                (by simp at hsize; omega),
              hwf.2.2.mono hΓΓ'⟩
        | cyclicResLoan =>
            exact ⟨hΓΓ'.lftLe hwf.1, fun hv => hΓΓ'.lftDead (hwf.2.1 hv),
              hwf.2.2.1.mono hΓΓ',
              ih (hchild (.loan) hR rfl) (fun h => absurd h (by simp)) hwf.2.2.2.1
                (by simp at hsize; omega),
              hF (hsub (hchild (.loan) hR rfl)) hwf.2.2.2.2.1,
              hwf.2.2.2.2.2⟩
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
              hwf.2.2.1,
              ih (hchild (.cycle) hR rfl) (fun h => absurd h (by simp)) hwf.2.2.2.1
                (by simp_all; omega),
              hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1.mono hΓΓ',
              hwf.2.2.2.2.2.2.2.1.mono hΓΓ', hwf.2.2.2.2.2.2.2.2⟩
        | virtualMutLoan _ _ v _ _ =>
            exact ⟨ih (hchild (.loan) hR rfl) hDeadBack hwf.1 (by simp_all; omega),
              hΓΓ'.lftLe hwf.2.1,
              hwf.2.2.1.mono (LftCtx.ctxLe_kill hΓΓ' _),
              hwf.2.2.2.1.mono hΓΓ',
              hF (hsub (hchild (.loan) hR rfl)) hwf.2.2.2.2.1,
              hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2⟩
        | fakeMutLoan α u =>
            change u.WellFormed D Δ Γ Α allowDead at hwf
            apply ih (hchild (.loan) hR rfl) hDeadBack hwf
            have hvBound :
                sizeOf u + 1 ≤ sizeOf (Value.fakeMutLoan α u) := by
              simp only [Value.fakeMutLoan.sizeOf_spec]
              omega
            have hvSucc := lt_of_le_of_lt hvBound hsize
            omega
        | shrLoan vis ℓ α u =>
            have hvSize : sizeOf u < n := by
              have hvBound :
                  sizeOf u + 1 ≤ sizeOf (Value.shrLoan vis ℓ α u) := by
                simp only [Value.shrLoan.sizeOf_spec]
                omega
              have hvSucc := lt_of_le_of_lt hvBound hsize
              omega
            refine ⟨fun hvis => ?_, ih (hchild (.loan) hR rfl) hDeadBack hwf.2 hvSize⟩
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
        | box u =>
            change u.WellFormed D Δ Γ Α allowDead at hwf
            apply ih (hchild (.deref) hR rfl) hDeadBack hwf
            have hvBound : sizeOf u + 1 ≤ sizeOf (Value.box u) := by
              simp only [Value.box.sizeOf_spec]
              omega
            have hvSucc := lt_of_le_of_lt hvBound hsize
            omega
        | bot vopt _ =>
            cases vopt with
            | none => exact hwf
            | some u =>
                exact ⟨hF (hsub (hchild (.bot) hR rfl)) hwf.1, hwf.2.1,
                  ih (hchild (.bot) hR rfl) hDeadBack hwf.2.2.1 (by simp_all; omega),
                  hwf.2.2.2⟩
        | adt T n? cons αs τs vs ηs =>
            simp only [Value.WellFormed] at hwf ⊢
            obtain ⟨hvs, hwfa, T_d, hd, hshape, hn, hτ, hα, hηs, hfold, hlenf, hcompat,
              htype, hpin, hpinNone⟩ := hwf
            have listKey : ∀ vs : List Value, (∀ u ∈ vs, ∃ P, Read v P u) →
                Values.WellFormed D Δ Γ Α vs allowDead →
                sizeOf vs < n + 1 →
                Values.WellFormed D Δ Γ' Α vs allowDead := by
              intro vs
              induction vs with
              | nil =>
                  intro hvs hwf hsize
                  trivial
              | cons u vs ihTail =>
                  intro hvs hwf hsize
                  exact ⟨ih (hvs u List.mem_cons_self) hDeadBack hwf.1 (by simp at hsize; omega),
                    ihTail (fun u' hu' => hvs u' (List.mem_cons_of_mem _ hu')) hwf.2
                      (by simp at hsize ⊢; omega)⟩
            have hvsSize : sizeOf vs < n + 1 := by
              simp only [Value.adt.sizeOf_spec] at hsize
              omega
            exact ⟨listKey vs (fun u hu => by
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
              exact hchild (.field i) hR (List.getElem?_eq_getElem hi)) hvs hvsSize,
              hwfa, T_d, hd, hshape, hn, hτ, hα, hηs, hfold, hlenf,
              hcompat, fun αs' hc k hk hk' => (htype αs' hc k hk hk').mono hΓΓ',
              fun αs' hc => by
                obtain ⟨αs_0, τs_0, hpin0, hsub, hwf0⟩ := hpin αs' hc
                exact ⟨αs_0, τs_0, hpin0, hsub.mono hΓΓ', hwf0⟩, hpinNone⟩
  exact key (sizeOf v + 1) ⟨[], .base rfl rfl⟩ hDeadBack hwf (Nat.lt_succ_self _)

/-- LLBCα well-formedness is preserved by lifetime-context weakening. -/
theorem Value.WellFormed.mono {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool} {v : Value} (hD : D.WellFormed)
    (hΓΓ' : BC.Ctx.Le Γ Γ')
    (hFrozenSubset : Γ.frozen ⊆ Γ'.frozen)
    (hDeadBack : allowDead = false →
      ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α)
    (hH : ForgetMonoHyp Γ Γ' v)
    (hwf : v.WellFormed D Δ Γ Α allowDead) :
    v.WellFormed D Δ Γ' Α allowDead :=
  Value.WellFormed.mono_aux hD hΓΓ' hFrozenSubset hDeadBack
    (fun hs h => Forgettable.mono_aux hΓΓ' (hH.of_subset hs) h) hwf

/-- Well-formedness does not depend on the seal flag. -/
theorem Value.WellFormed.seal_iff {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {v : Value} (hD : D.WellFormed) :
    v.WellFormed D Δ Γ.seal Α allowDead ↔ v.WellFormed D Δ Γ Α allowDead :=
  ⟨fun h => Value.WellFormed.mono_aux (Γ := Γ.seal) (Γ' := Γ) hD (BC.Ctx.Le.refl _) subset_rfl
      (fun _ _ hα => hα) (fun _ => Forgettable.of_toLftCtx_eq rfl) h,
    fun h => Value.WellFormed.mono_aux (Γ := Γ) (Γ' := Γ.seal) hD (BC.Ctx.Le.refl _) subset_rfl
      (fun _ _ hα => hα) (fun _ => Forgettable.of_toLftCtx_eq rfl) h⟩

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
      exact .mutLoanRight hτ (ih (LftCtx.ctxLe_kill hΓΓ' _))
  | shrLoanRight hτ _ ih =>
      exact .shrLoanRight hτ (ih hΓΓ')
  | resLoanDeadRight hτ hdead hpc hcf hinner ih =>
      exact .resLoanDeadRight hτ (hΓΓ'.lftDead hdead) hpc hcf (ih hΓΓ')
  | resBorrowRight hτ hinner ih =>
      exact .resBorrowRight hτ (ih hΓΓ')
  | adt hv hτ hd hlenα hlenτ hcompat hm hex hfield hlen _ ih =>
      exact .adt hv hτ hd hlenα hlenτ hcompat hm hex hfield hlen
        (fun k hk hk' => ih k hk hk' hΓΓ')
  | adtExists hv hτ hd hm hex hs =>
      exact .adtExists hv hτ hd hm hex (hs.mono hΓΓ')
  | cons hv hτ hlenτ hcompat hex hlen _ ih =>
      exact .cons hv hτ hlenτ hcompat hex hlen (fun k hk => ih k hk hΓΓ')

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
private theorem Value.MutLoansLive.subtype {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (h : v.MutLoansLive Γ) (hsub : Subtype D Δ Γ Α Λ v v') :
    v'.MutLoansLive Γ := by
  revert h
  apply Subtype.rec (t := hsub)
    (motive_1 := fun Γ _ _ v v' _ =>
      v.MutLoansLive Γ → v'.MutLoansLive Γ)
    (motive_2 := fun Γ _ _ _ _ => True)
  case ghost =>
    intro Γ _ Λ v v' _ hstep h
    cases hstep
    case deadMutBorrow hv hv' _ _ _ =>
      subst hv hv'
      exact h
    case cyclicMutBorrow hv hv' _ _ _ =>
      subst hv hv'
      exact h
    case activatedResLoan hv hv' _ _ _ =>
      subst hv hv'
      exact h
    case ifThenElse hv hv' _ _ _ =>
      subst hv hv'
      exact h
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
    intro Γ _ Λ v v' hv h
    subst v'
    exact h
  case transRule =>
    intro Γ _ Λ v₀ v₁ v₂ h₀₁ h₁₂ ih₀₁ ih₁₂ h
    exact ih₁₂ (ih₀₁ h)
  case mutBorrow =>
    intro Γ _ Λ v v' ℓ α₀ α β τ_p_0 τ_p τ'_p v_c v'_c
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
    intro Γ _ Λ v v' vis vis' ℓ α₀ α β τ_f τs τs'
      hv hv' hα hprefix hseq hdead h
    subst v
    subst v'
    exact hα.live h
  case cyclicMutLoan =>
    intros
    subst_vars
    trivial
  case virtualMutLoan =>
    intro Γ _ Λ v v' v_inner v'_inner α₀ α β τ_f
      τs τs' hv hv' hα hprefix hinner hseq hbase
      hforget ih _ h
    subst v
    subst v'
    change v_inner.MutLoansLive Γ at h
    exact ih h
  case fakeMutLoan =>
    intro Γ _ Λ v v' v_inner v'_inner α β
      hv hv' hα hinner ih h
    subst v
    subst v'
    exact ih h
  case virtualMutLoanDeadLeft =>
    intro Γ _ Λ v v' v_inner α₀ α τ_f τs vl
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
    intro Γ _ Λ v v' v_inner α hv hdead hinner ih h
    subst v
    exact ih h
  case shrLoan =>
    intro Γ _ Λ v v' v_inner v'_inner _ _ ℓ α β
      hv hv' hα _ hinner ih h
    subst v
    subst v'
    exact ih h
  case shrLoanDeadLeft =>
    intro Γ _ Λ v v' v_inner _ ℓ α hv hdead hinner ih h
    subst v
    exact ih h
  case box =>
    intro Γ _ Λ v v' v_inner v'_inner hv hv' hinner ih h
    subst v
    subst v'
    exact ih h
  case tuple =>
    intro Γ _ Λ v v' vs vs' hv hv' hlen hsubs ih h
    subst v
    subst v'
    exact Values.MutLoansLive.pointwise vs vs' hlen (fun i hi => ih i hi) h
  case adt =>
    intros
    rename_i hv hv' _ _ _ _ _ _ _ _ _ hlen _ _ ih h
    subst hv
    subst hv'
    exact Values.MutLoansLive.pointwise _ _ hlen (fun i hi => ih i hi) h
  case bot =>
    intro Γ _ Λ v v' v_inner v'_inner τ hv hv' hinner
      hforget hcompat ih _ h
    subst v
    subst v'
    exact ih h
  case botBotEmpty =>
    intros
    subst_vars
    trivial
  case botBotValue =>
    intro Γ _ Λ v v' v_inner w_inner τ τ' hv hv' hcompat
      hinner hforget hinnerCompat ih _ h
    subst v
    subst v'
    exact ih h
  case virtualMutLoanRight =>
    intro Γ _ Λ v v' v_inner v'_inner α τ_f τs
      hv hv' hlive hinner hforget hbase hseq ih _ h
    subst v
    subst v'
    exact ih h
  case fakeMutLoanRight =>
    intro Γ _ Λ v v' v_inner v'_inner α hv hv' hinner ih h
    subst v
    subst v'
    exact ih h
  case shrLoanRight =>
    intro Γ _ Λ v v' v_inner v'_inner _ ℓ α hv hv' hfresh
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

/-- The latest view of a well-formed view sequence is well formed. -/
theorem latestFuture_bcWellFormed {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {b : BC.Value}
    {τs : List BC.Value} (hb : b.WellFormed D Δ) (hτs : ∀ τ ∈ τs, τ.WellFormed D Δ) :
    (latestFuture b τs).WellFormed D Δ := by
  rcases List.mem_cons.mp (latestFuture_mem b τs) with h | h
  · rw [h]; exact hb
  · exact hτs _ h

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
        | adt T n? cons αs τs vs ηs =>
            obtain ⟨hvs, hwfa, T_d, hd, hshape, hn, hlenτ, hlenα, -, -, hlenf, hcompat, -, -⟩ := hwf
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
                simp only [Option.getD_none] at hcompat
                simp only [Value.toBC]
                refine BC.Value.WellFormedL.cons_iff.mpr
                  ⟨fun τ hτ => (hwfa τ hτ).toL, ⟨T_d, hd, hlenτ.symm, hn, ?_, ?_⟩, ?_⟩
                · simpa [List.length_map] using (length_eq_fieldTypes hlenf _ _ _).symm
                · intro k hk hk'
                  simp only [List.length_map] at hk'
                  have hc := hcompat k hk' (by simpa only [BC.TypeDecl.emptyLftArgs] using hk)
                  simpa only [List.getElem_map, BC.TypeDecl.emptyLftArgs] using hc.symm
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
      v.toBC.WellFormedLayout D Δ.toBC ∧ v_c.BCWellFormed D Δ ∧
      CompatType D v_c τ_p ∧ BC.Compat D τ_p τ_f ∧
      τ_p.WellFormed D Δ.toBC ∧ τ_f.WellFormed D Δ.toBC ∧
      ∀ τ ∈ τs, τ.WellFormed D Δ.toBC
  | v@(.resBorrow _ _ _ _ τ_p τs _ _ _ τ_f) =>
      v.toBC.WellFormedLayout D Δ.toBC ∧
      τ_p.WellFormed D Δ.toBC ∧ τ_f.WellFormed D Δ.toBC ∧
      ∀ τ ∈ τs, τ.WellFormed D Δ.toBC
  | v@(.activatedResLoan _ _ _ _ _ v_l) =>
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
  | .adt T n cons αs? τs vs ηs _ =>
      (∃ T_d, D.HasTypeDecl T T_d ∧
        (cons = true ↔ αs? = none) ∧
        (∀ αs, αs? = some αs → αs.length = T_d.lifetimes.length) ∧
        τs.length = T_d.typeVars.length ∧
        n < T_d.constructors.length ∧
        ∀ τf, T_d.fieldTypes n (αs?.getD (List.replicate T_d.lifetimes.length none)) τs
            (T_d.emptyExistsArgs n) = τf →
          vs.length = τf.length ∧
          ∀ k (hk : k < vs.length) (hk' : k < τf.length),
            CompatType D vs[k] τf[k]) ∧
      (∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ) ∧
      Values.BCWellFormed D Δ vs ∧
      (cons = false → ∀ T_d, D.HasTypeDecl T T_d → T_d.ctorExists n ≠ [] → ηs ≠ [])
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
      obtain ⟨_, hargs, hvs, -⟩ := h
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
        | deadShrBorrow α τ₀ τ => simp only [Value.BCWellFormed]; exact ⟨hwf.2.1, hwf.2.2.2⟩
        | box w =>
            change w.WellFormed D Δ Γ Α allowDead at hwf
            simp only [Value.BCWellFormed]
            exact ih hwf (by
              simp only [Value.box.sizeOf_spec] at hsize; omega)
        | adt T n cns αs τs vs ηs =>
            obtain ⟨hvs, hwfa, T_d, hd, hshape, hnlt, hlenτ, hlenα, -, hfold, hlenf, hcompat, -,
              -⟩ := hwf
            simp only [Value.BCWellFormed]
            refine ⟨⟨T_d, hd, hshape, hlenα, hlenτ, hnlt, fun τf hτf => ?_⟩,
              fun τ hτ => (hwfa τ hτ), ?_, ?_⟩
            · subst hτf
              exact ⟨length_eq_fieldTypes hlenf _ _ _, hcompat⟩
            · exact listKey vs hvs (by
                simp only [Value.adt.sizeOf_spec] at hsize; omega)
            · intro hc T_d' hd' hex
              obtain rfl := hd.unique hd'
              exact hfold ⟨hc, hex⟩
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
            obtain ⟨hmatch, hwfa, hvs, -⟩ := hwf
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
theorem Value.BCWellFormed.toBC_layout {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v : Value} (hwf : v.BCWellFormed D Δ) :
    BC.Value.WellFormedLayout D Δ.toBC v.toBC :=
  BC.Value.WellFormedL.toLayout hwf.toBC hwf.toBC_closed

private theorem latestFuture_allFrozenDeep
    {Γ : BC.LftCtx} {τ_f : BC.Value} {τs : List BC.Value}
    (hbase : BCValueAllFrozenDeep Γ τ_f)
    (hrest : ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ) :
    BCValueAllFrozenDeep Γ (latestFuture τ_f τs) := by
  induction τs generalizing τ_f with
  | nil => exact hbase
  | cons τ τs ih =>
      exact ih (hrest τ (by simp))
        (fun τ' hmem => hrest τ' (by simp [hmem]))

theorem Value.FrozenIn.toBCDeep {Γ : BC.LftCtx} {v : Value}
    (hfrozen : v.FrozenIn Γ) : BCValueAllFrozenDeep Γ v.toBC := by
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
            omega) (Values.FrozenIn.get hfrozen i hi) rfl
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
      | adt T index flag αs τs vs ηs _ =>
          cases flag with
          | false =>
              obtain ⟨lfts, he, hlfts, htypes⟩ := hfrozen.2.2.1 rfl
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
                omega) (Values.FrozenIn.get hfrozen.1 i hi) rfl
      | bot inner τ => simp only [Value.toBC, BCValueAllFrozenDeep]

/-- `Value.FrozenIn.toBCDeep` for `valuefrozen`: the hidden lifetimes count as frozen. -/
theorem Value.Frozen.toBCDeep {Γ : LftCtx} {v : Value}
    (hfrozen : v.Frozen Γ) : BCValueAllFrozenDeep Γ.hiddenFrozen v.toBC :=
  Value.FrozenIn.toBCDeep hfrozen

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

/-- A lifetime that a map sends to a free lifetime is sent to a free lifetime by any
    map that never produces `∅`. -/
theorem mapFree_free_of_nonEmpty {g₁ g₂ : Option BC.Lifetime → Option BC.Lifetime}
    (hg₂ : ∀ a, g₂ a ≠ none) {α : Option BC.LftVar} {β : BC.Lifetime}
    (h : BC.LftVar.mapFree g₁ α = some (.free β)) :
    ∃ β', BC.LftVar.mapFree g₂ α = some (.free β') := by
  rcases α with _ | (x | b)
  · cases hg : g₂ none with
    | none => exact (hg₂ none hg).elim
    | some y => exact ⟨y, by simp [BC.LftVar.mapFree, BC.LftVar.ofOpt, hg]⟩
  · cases hg : g₂ (some x) with
    | none => exact (hg₂ (some x) hg).elim
    | some y => exact ⟨y, by simp [BC.LftVar.mapFree, BC.LftVar.ofOpt, hg]⟩
  · simp [BC.LftVar.mapFree] at h

/-- Copyability depends on the lifetimes of a type only through their being
    nonempty: it transfers between two maps of the lifetimes, the second of which
    never produces `∅`. -/
theorem copyable_mapOpt_of_nonEmpty {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {g₁ g₂ : Option BC.Lifetime → Option BC.Lifetime} (hg₂ : ∀ a, g₂ a ≠ none) :
    ∀ τ : BC.Value, BC.Copyable D Δ (τ.mapOptLifetimes g₁) →
      BC.Copyable D Δ (τ.mapOptLifetimes g₂) := by
  intro τ
  induction τ using BC.Value.induct with
  | lit =>
      intro _
      simp only [BC.Value.mapOptLifetimes]
      exact .lit rfl
  | var =>
      intro h
      simp only [BC.Value.mapOptLifetimes] at h ⊢
      cases h with
      | var hv hc => exact .var hv hc
      | lit hv | shrBorrow hv | tuple hv _ | shrLoan hv _ | symbolic hv | ifThenElse hv _ _
      | fnPtr hv | adt hv _ _ _ _ | cons hv _ => cases hv
  | tuple τs ih =>
      intro h
      simp only [BC.Value.mapOptLifetimes] at h ⊢
      cases h with
      | tuple hv hc =>
          injection hv with hτs
          refine .tuple rfl (fun i hi => ?_)
          have hi' : i < τs.length := by simpa using hi
          simp only [List.getElem_map]
          have := hc i (by simpa [← hτs] using hi')
          simp only [← hτs, List.getElem_map] at this
          exact ih _ (List.getElem_mem hi') this
      | lit hv | var hv _ | shrBorrow hv | shrLoan hv _ | symbolic hv | ifThenElse hv _ _
      | fnPtr hv | adt hv _ _ _ _ | cons hv _ => cases hv
  | shrBorrow α σ _ =>
      intro h
      simp only [BC.Value.mapOptLifetimes] at h ⊢
      cases h with
      | @shrBorrow _ β _ hv =>
          injection hv with hα
          obtain ⟨β', hβ'⟩ := mapFree_free_of_nonEmpty hg₂ hα
          rw [hβ']
          exact .shrBorrow (α := β') rfl
      | lit hv | var hv _ | tuple hv _ | shrLoan hv _ | symbolic hv | ifThenElse hv _ _
      | fnPtr hv | adt hv _ _ _ _ | cons hv _ => cases hv
  | shrLoan α σ ih =>
      intro h
      simp only [BC.Value.mapOptLifetimes] at h ⊢
      cases h with
      | @shrLoan _ a _ hv hc =>
          injection hv with hα hσ
          rw [← hσ] at hc
          have hcl : BC.LftVar.ClosedIn [] (BC.LftVar.mapFree g₂ α) :=
            BC.LftVar.LC_mapFree g₂ (BC.LftVar.LC_of_mapFree g₁ (by
              rw [hα]
              exact BC.LftVar.closedIn_bind_free [] a))
          obtain ⟨a, ha⟩ := BC.LftVar.closed_iff_exists_ofOpt.mp hcl
          rw [ha, ← BC.LftVar.monadLift_eq_ofOpt]
          exact .shrLoan rfl (ih hc)
      | lit hv | var hv _ | shrBorrow hv | tuple hv _ | symbolic hv | ifThenElse hv _ _
      | fnPtr hv | adt hv _ _ _ _ | cons hv _ => cases hv
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [BC.Value.mapOptLifetimes] at h ⊢
      cases h with
      | ifThenElse hv h₀ h₁ =>
          injection hv with _ he₀ he₁
          rw [← he₀] at h₀
          rw [← he₁] at h₁
          exact .ifThenElse rfl (ih₀ h₀) (ih₁ h₁)
      | lit hv | var hv _ | shrBorrow hv | tuple hv _ | shrLoan hv _ | symbolic hv
      | fnPtr hv | adt hv _ _ _ _ | cons hv _ => cases hv
  | symbolic =>
      intro _
      simp only [BC.Value.mapOptLifetimes]
      exact .symbolic rfl
  | fnPtr =>
      intro _
      simp only [BC.Value.mapOptLifetimes]
      exact .fnPtr rfl
  | adt T αs τs ih =>
      intro h
      simp only [BC.Value.mapOptLifetimes] at h ⊢
      cases h with
      | @adt _ _ T_d C βs ρs hv hd hC hlen hargs =>
          injection hv with _ hαs hτs
          have hfree : ∀ α ∈ αs, ∃ β', BC.LftVar.mapFree g₂ α = some (.free β') := by
            intro α hα
            have hmem : BC.LftVar.mapFree g₁ α ∈ (βs.map some).map BC.LftVar.ofOpt := by
              rw [← hαs]
              exact List.mem_map_of_mem hα
            obtain ⟨x, hx, he⟩ := List.mem_map.mp hmem
            obtain ⟨β, -, rfl⟩ := List.mem_map.mp hx
            exact mapFree_free_of_nonEmpty hg₂ he.symm
          refine .adt (αs := αs.map (fun α => (BC.LftVar.toFree? (BC.LftVar.mapFree g₂ α)).getD default))
            (τs := τs.map (BC.Value.mapOptLifetimes g₂)) ?_ hd hC ?_ (fun j hj hcj => ?_)
          · simp only [List.map_map]
            congr 1
            refine List.map_congr_left (fun α hα => ?_)
            obtain ⟨β', hβ'⟩ := hfree α hα
            simp [hβ', BC.LftVar.toFree?, BC.LftVar.ofOpt]
          · have := congrArg List.length hτs
            simp only [List.length_map] at this hlen ⊢
            omega
          · have hj' : j < τs.length := by simpa using hj
            have hjρ : j < ρs.length := by
              have := congrArg List.length hτs
              simp only [List.length_map] at this
              omega
            have hc := hargs j hjρ hcj
            simp only [← hτs, List.getElem_map] at hc
            simp only [List.getElem_map]
            exact ih _ (List.getElem_mem hj') hc
      | lit hv | var hv _ | shrBorrow hv | tuple hv _ | shrLoan hv _ | symbolic hv
      | ifThenElse hv _ _ | fnPtr hv | cons hv _ => cases hv
  | cons T n τs υs _ ihυ =>
      intro h
      simp only [BC.Value.mapOptLifetimes] at h ⊢
      cases h with
      | cons hv hc =>
          injection hv with _ _ _ hυs
          refine .cons rfl (fun k hk => ?_)
          have hk' : k < υs.length := by simpa using hk
          simp only [List.getElem_map]
          have := hc k (by simpa [← hυs] using hk')
          simp only [← hυs, List.getElem_map] at this
          exact ihυ _ (List.getElem_mem hk') this
      | lit hv | var hv _ | shrBorrow hv | tuple hv _ | shrLoan hv _ | symbolic hv
      | ifThenElse hv _ _ | fnPtr hv | adt hv _ _ _ _ => cases hv
  | mutBorrow =>
      intro h
      simp only [BC.Value.mapOptLifetimes] at h
      cases h with
      | lit hv | var hv _ | shrBorrow hv | tuple hv _ | shrLoan hv _ | symbolic hv
      | ifThenElse hv _ _ | fnPtr hv | adt hv _ _ _ _ | cons hv _ => cases hv
  | mutLoan =>
      intro h
      simp only [BC.Value.mapOptLifetimes] at h
      cases h with
      | lit hv | var hv _ | shrBorrow hv | tuple hv _ | shrLoan hv _ | symbolic hv
      | ifThenElse hv _ _ | fnPtr hv | adt hv _ _ _ _ | cons hv _ => cases hv
  | resLoan =>
      intro h
      simp only [BC.Value.mapOptLifetimes] at h
      cases h with
      | lit hv | var hv _ | shrBorrow hv | tuple hv _ | shrLoan hv _ | symbolic hv
      | ifThenElse hv _ _ | fnPtr hv | adt hv _ _ _ _ | cons hv _ => cases hv
  | resBorrow =>
      intro h
      simp only [BC.Value.mapOptLifetimes] at h
      cases h with
      | lit hv | var hv _ | shrBorrow hv | tuple hv _ | shrLoan hv _ | symbolic hv
      | ifThenElse hv _ _ | fnPtr hv | adt hv _ _ _ _ | cons hv _ => cases hv
  | box =>
      intro h
      simp only [BC.Value.mapOptLifetimes] at h
      cases h with
      | lit hv | var hv _ | shrBorrow hv | tuple hv _ | shrLoan hv _ | symbolic hv
      | ifThenElse hv _ _ | fnPtr hv | adt hv _ _ _ _ | cons hv _ => cases hv
  | bot =>
      intro h
      simp only [BC.Value.mapOptLifetimes] at h
      cases h with
      | lit hv | var hv _ | shrBorrow hv | tuple hv _ | shrLoan hv _ | symbolic hv
      | ifThenElse hv _ _ | fnPtr hv | adt hv _ _ _ _ | cons hv _ => cases hv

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

/-- The copy clause at `replace_dead` does not depend on the context nor on the
    fresh lifetime of the instance. -/
theorem copyable_replaceDead_transfer {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {K₁ K₂ : BC.LftCtx} {γ₁ γ₂ : BC.Lifetime} {τ : BC.Value}
    (h : BC.Copyable D Δ (BC.Value.replaceDead K₁ γ₁ τ)) :
    BC.Copyable D Δ (BC.Value.replaceDead K₂ γ₂ τ) :=
  copyable_mapOpt_of_nonEmpty (substDead_ne_none K₂ γ₂) τ h

/-- `valuefrozen` gives the former payload check `Value.Frozen` (every inspected lifetime
    frozen or hidden). -/
theorem Value.FrozenValue.frozen {Γ : LftCtx} {v : Value} (h : v.FrozenValue Γ) :
    v.Frozen Γ :=
  Value.FrozenIn.mono (Finset.subset_union_left) h.2.2.2

/-- `frozen_in` gives `inits_frozen`: every initial lifetime `inits_frozen` checks is checked
    frozen by `frozen_in`. -/
theorem Value.FrozenIn.initsFrozen {Γ : BC.LftCtx} {X : Finset Lifetime} :
    ∀ n, ∀ {v : Value}, sizeOf v < n → v.FrozenIn Γ → v.InitsFrozen Γ X := by
  intro n
  induction n with
  | zero =>
      intro v hsize _
      omega
  | succ n ih =>
      intro v hsize h
      cases v with
      | lit q l => exact .lit rfl
      | var a v₀ => exact .var rfl
      | bot v? τ => exact .bot rfl
      | fnPtr f τs τ_fn τ_fn_0 => exact .fnPtr rfl
      | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c => exact .deadMutBorrow rfl
      | deadShrBorrow α τ₀ τ => exact .deadShrBorrow rfl
      | cyclicMutLoan vis ℓ Α_c α τ_f τs => exact .cyclicMutLoan rfl
      | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c => exact .cyclicMutBorrow rfl
      | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs => exact .cyclicResBorrow rfl
      | activatedResBorrow α τ_p β τ_f v_b => exact .activatedResBorrow rfl
      | activatedResLoan α τ_p τ_c β τ_f v_l => exact .activatedResLoan rfl
      | tuple vs =>
          refine .tuple rfl (fun i hi => ih ?_ (Values.FrozenIn.get h i hi))
          have hmem : sizeOf vs[i] < sizeOf vs := List.sizeOf_lt_of_mem (List.getElem_mem hi)
          simp only [Value.tuple.sizeOf_spec] at hsize
          omega
      | adt T m cons αs? τs υs ηs τ_h_0? =>
          cases cons with
          | false => exact .adtFolded rfl
          | true =>
              refine .adt rfl (fun k hk => ih ?_ (Values.FrozenIn.get h.1 k hk))
              have hmem : sizeOf υs[k] < sizeOf υs := List.sizeOf_lt_of_mem (List.getElem_mem hk)
              simp only [Value.adt.sizeOf_spec] at hsize
              omega
      | box v₀ =>
          refine .box rfl (ih ?_ h)
          simp only [Value.box.sizeOf_spec] at hsize
          omega
      | fakeMutLoan α v₀ =>
          refine .fakeMutLoan rfl (ih ?_ h.2)
          simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
          omega
      | shrLoan vis ℓ α v₀ =>
          refine .shrLoan rfl (ih ?_ h.2)
          simp only [Value.shrLoan.sizeOf_spec] at hsize
          omega
      | ifThenElse s b v₀ τ_i_0 τ =>
          refine .ifThenElse rfl (ih ?_ h.1)
          simp only [Value.ifThenElse.sizeOf_spec] at hsize
          omega
      | mutBorrow ℓ α₀ α τ_p_0 τ_p v_c =>
          refine .mutBorrow rfl (Or.inl h.1) (ih ?_ h.2.2.2.2)
          simp only [Value.mutBorrow.sizeOf_spec] at hsize
          omega
      | shrBorrow ℓ α₀ τ₀ α τ => exact .shrBorrow rfl (Or.inr h.1)
      | mutLoan vis ℓ α₀ α τ_f τs => exact .mutLoan rfl h.1
      | virtualMutLoan α₀ α v₀ τ_f τs => exact .virtualMutLoan rfl h.1
      | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f => exact .resBorrow rfl h.1 h.2.2.1
      | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
          refine .resLoan rfl h.1 h.2.2.1 (fun _ => ih ?_ h.2.2.2.2.1)
          simp only [Value.resLoan.sizeOf_spec] at hsize
          omega
      | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c => exact .cyclicResLoan rfl h.1

/-- `valuefrozen` is `frozen_in` without hidden lists: its first two conjuncts follow from
    `frozen_in`. -/
theorem Value.FrozenValue.of_frozenIn {Γ : LftCtx} {v : Value} (hl : v.hiddenLists = ∅)
    (h : v.FrozenIn Γ.toLftCtx) : v.FrozenValue Γ :=
  ⟨h.toBCDeep, Value.FrozenIn.initsFrozen (sizeOf v + 1) (Nat.lt_succ_self _) h, hl, h⟩

/-- `valuefrozen(Γ, ·)` descends along every read. -/
theorem Value.FrozenValue.read {Γ : LftCtx} {v w : Value} {P : PathElems}
    (h : v.FrozenValue Γ) (hr : Read v P w) : w.FrozenValue Γ :=
  Value.FrozenValue.of_frozenIn (Finset.subset_empty.mp (h.2.2.1 ▸ hr.hiddenLists_subset))
    (h.2.2.2.read hr)

end BorrowCheck.LLBCA

end
