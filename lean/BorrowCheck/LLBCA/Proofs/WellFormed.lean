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
public import BorrowCheck.LLBCA.Proofs.PinFacts
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedPolarity
public import BorrowCheck.BC.Proofs.LftDrop
public import BorrowCheck.BC.Proofs.SigWellFormed
public import BorrowCheck.BC.Proofs.FreshBelowExtend
public import BorrowCheck.BC.Proofs.Ghost.LayoutBridge
public import BorrowCheck.LLBCA.Proofs.Ghost.Collapse
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedMeta
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedCore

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
    {Γ : LLBCA.LftCtx} {Α : BC.LftSet} {allowDead : Bool}
    {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value}
    (hwf : (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c).WellFormed D Δ Γ Α allowDead)
    (hal : Value.AllValidLifetimes Γ
      (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c)) :
    α = none := by
  cases α with
  | none => rfl
  | some α => exact (hwf.2.1.not_live hal.1).elim

theorem Value.WellFormed.deadShrBorrow_lifetime_eq_none {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {Α : BC.LftSet} {allowDead : Bool}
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
  | Α, .adt _ _ _ _ _ vs, .field i :: P =>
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
theorem Value.WellFormed.fnPtr_visible {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    BC.Value.WellFormedL D Δ.toBC τ_fn := by
  obtain ⟨f_d, hf, hlen, n, C₀, τs_fn, τ', heq, hpin0, hpin, hwfn, hwτ, hsym, hval, hmove,
    hforget, hcall, hγ, hw₀, hshape⟩ := h
  exact hwfn.toL

/-- The initial visible type of a well-formed function pointer is pinned, well formed and a
    function-pointer type. -/
theorem Value.WellFormed.fnPtr_pin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    Pin D Δ Γ f τs τ_fn_0 allowDead ∧ BC.Value.WellFormedL D Δ.toBC τ_fn_0 ∧
      ∃ n C τs_0 τ'_0, τ_fn_0 = .fnPtr n C τs_0 τ'_0 := by
  obtain ⟨f_d, hf, hlen, n, C₀, τs_fn, τ', heq, hpin0, hpin, hwfn, hwτ, hsym, hval, hmove,
    hforget, hcall, hγ, hw₀, hshape⟩ := h
  exact ⟨hpin0, hw₀.toL, n, C₀, τs_fn, τ', heq⟩

/-- The visible type of a well-formed function pointer is pinned. -/
theorem Value.WellFormed.fnPtr_pinVisible {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    Pin D Δ Γ f τs τ_fn allowDead := by
  obtain ⟨f_d, hf, hlen, n, C₀, τs_fn, τ', heq, hpin0, hpin, -⟩ := h
  exact hpin

/-- **The layout of a pinned type**: a type at which a function pointer to `f` is pinned is
    layout-compatible with the signature of `f` at the type arguments, at some lifetime
    arguments (the map `θ` of the pin changes lifetimes only). -/
theorem Pin.compat {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ Γ_b : LLBCA.LftCtx}
    {f : String} {f_d : BC.FunDecl} {τs : List BC.Value} {τ : BC.Value} {allowDead : Bool}
    (hf : D.HasFunDecl f f_d) (hlτ : τs.length = f_d.typeVars.length)
    (hwτs : ∀ τ_j ∈ τs, BC.Value.WellFormed D Δ.toBC τ_j)
    (hwτ : BC.Value.WellFormed D Δ.toBC τ) (hp : PinProt D Δ Γ Γ_b f τs τ allowDead) :
    ∃ (βs : List BC.Lifetime) (κs : List (Option BC.Lifetime)),
      κs.length = f_d.lifetimes.length ∧ BC.Compat D (f_d.sig βs κs τs) τ := by
  obtain ⟨f_d', n, C, τs_k, τ_o, βs, κs, τs', hf', -, -, hlκ, hlen', hre, hsub, -⟩ := hp
  obtain rfl : f_d' = f_d := Option.some.inj (hf'.symm.trans hf)
  have hθ : BC.Compat D (f_d'.sig βs κs τs) (f_d'.sig βs κs τs') :=
    BC.FunDecl.sig_compat hD hf βs βs κs κs hlτ (by rw [hlen', hlτ]) hwτs
      (ReinstDead.wellFormed_list hD hlen' hre hwτs) (ReinstDead.shape_list hlen' hre).symm
  exact ⟨βs, κs, hlκ, hθ.trans (hsub.pkill.toCompatRec_target hD hwτ.toL hwτ.closed)⟩

/-- **A pinned type is well formed** and layout-compatible with the signature at the type
    arguments, at some lifetime arguments, when the type arguments are well formed. -/
theorem Pin.wf {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ Γ_b : LLBCA.LftCtx}
    {f : String} {f_d : BC.FunDecl} {τs : List BC.Value} {τ : BC.Value} {allowDead : Bool}
    (hf : D.HasFunDecl f f_d) (hlτ : τs.length = f_d.typeVars.length)
    (hwτs : ∀ τ_j ∈ τs, BC.Value.WellFormed D Δ.toBC τ_j)
    (hp : PinProt D Δ Γ Γ_b f τs τ allowDead) :
    BC.Value.WellFormed D Δ.toBC τ ∧ ∃ (βs : List BC.Lifetime) (κs : List (Option BC.Lifetime)),
      κs.length = f_d.lifetimes.length ∧ BC.Compat D (f_d.sig βs κs τs) τ := by
  obtain ⟨f_d', n, C, τs_k, τ_o, βs, κs, τs', hf', -, -, hlκ, hlen', hre, hsub, -⟩ := hp
  obtain rfl : f_d' = f_d := Option.some.inj (hf'.symm.trans hf)
  have hwθ := ReinstDead.wellFormed_list hD hlen' hre hwτs
  have hθ : BC.Compat D (f_d'.sig βs κs τs) (f_d'.sig βs κs τs') :=
    BC.FunDecl.sig_compat hD hf βs βs κs κs hlτ (by rw [hlen', hlτ]) hwτs hwθ
      (ReinstDead.shape_list hlen' hre).symm
  have hwsig := BC.FunDecl.sig_wellFormed hD hf (Δ := Δ.toBC) βs κs (by rw [hlen', hlτ]) hwθ
  exact ⟨hsub.pkill.wf_fwd hD hwsig, βs, κs, hlκ, hθ.trans (hsub.pkill.wf_compat hD hwsig)⟩

/-- **Two pinned types have the same shape**: both are shared supertypes of instances of the
    signature of `f` at the type arguments (up to lifetimes). -/
theorem Pin.shape_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' Γ_b Γ_b' : LLBCA.LftCtx}
    {f : String} {f_d : BC.FunDecl} {τs : List BC.Value} {τ₁ τ₂ : BC.Value}
    {allowDead₁ allowDead₂ : Bool} (hf : D.HasFunDecl f f_d)
    (h₁ : PinProt D Δ Γ Γ_b f τs τ₁ allowDead₁) (h₂ : PinProt D Δ Γ' Γ_b' f τs τ₂ allowDead₂) :
    τ₁.shape = τ₂.shape := by
  obtain ⟨f₁, -, -, -, -, βs₁, κs₁, τs₁, hf₁, -, -, -, hlen₁, hre₁, hs₁, -⟩ := h₁
  obtain ⟨f₂, -, -, -, -, βs₂, κs₂, τs₂, hf₂, -, -, -, hlen₂, hre₂, hs₂, -⟩ := h₂
  obtain rfl : f₁ = f_d := Option.some.inj (hf₁.symm.trans hf)
  obtain rfl : f₂ = f₁ := Option.some.inj (hf₂.symm.trans hf)
  exact hs₁.pkill.toShape.symm.trans ((f₂.sig_shape βs₁ βs₂ κs₁ κs₂
    ((ReinstDead.shape_list hlen₁ hre₁).trans (ReinstDead.shape_list hlen₂ hre₂).symm)).trans
    hs₂.pkill.toShape)

/-- The pinned initial visible type of a well-formed function pointer is a
    well-formed (closed) BC type. -/
theorem Value.WellFormed.fnPtr_pin_wf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    BC.Value.WellFormed D Δ.toBC τ_fn_0 := by
  obtain ⟨f_d, hf, hlen, n, C₀, τs_fn, τ', heq, hpin0, hpin, hwfn, hwτ, hsym, hval, hmove,
    hforget, hcall, hγ, hw₀, hshape⟩ := h
  exact hw₀

/-- The visible type of a well-formed function pointer is a function-pointer
    type. -/
theorem Value.WellFormed.fnPtr_shape {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    ∃ n C τs' τ', τ_fn = .fnPtr n C τs' τ' := by
  obtain ⟨f_d, hf, hlen, n, C₀, τs_fn, τ', heq, hpin0, hpin, hwfn, hwτ, hsym, hval, hmove,
    hforget, hcall, hγ, hw₀, hshape⟩ := h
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
    {Γ : LLBCA.LftCtx} {Α : BC.LftSet} {allowDead : Bool} {f : String}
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

/-- The collapse of a type only depends on the deadness of its lifetimes. -/
theorem collapse_congr_lifetimes {Γ Γ' : BC.LftCtx} {γ : Lifetime} {τ : BC.Value}
    (h : ∀ x ∈ τ.lifetimes, BC.LftDead Γ (some x) ↔ BC.LftDead Γ' (some x)) :
    Value.collapse Γ γ τ = Value.collapse Γ' γ τ := by
  unfold Value.collapse
  rw [endDead_congr_lifetimes h]

/-- **Re-choosing the opened lifetimes of the `γ`-clause** of the function-pointer
    invariant: the collapse of the type argument in the extension and its forget
    clause do not depend on the choice of the opened lifetimes. -/
theorem gammaClause_rechoose {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {γ : Lifetime}
    {n : Nat} {C : List BC.LftVarConstraint} {X : Finset Lifetime} (Z : Finset Lifetime)
    {τ τ' : BC.Value} {βs : List Lifetime} {P : Prop}
    (hτΓ : ∀ x ∈ τ.lifetimes, x ∈ Γ.lifetimes)
    (hτ'X : ∀ x ∈ τ'.allLifetimes, x ∈ X)
    (hCX : ∀ x ∈ BC.LftVarConstraint.lifetimes C, x ∈ X)
    (hfr : BC.Fresh n βs (Γ.lifetimes ∪ {γ} ∪ X))
    (hinst : Value.collapse
      (Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C)) γ τ = τ')
    (hF : P → BC.Forgettable D Δ
      ((Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C)).freshBelow γ) ∅ false τ') :
    ∃ βs', BC.Fresh n βs' (Γ.lifetimes ∪ {γ} ∪ X ∪ Z) ∧
      Value.collapse
        (Γ.extend βs' (BC.LftVarConstraint.openFree (βs'.map some) C)) γ τ = τ' ∧
      (P → BC.Forgettable D Δ
        ((Γ.extend βs' (BC.LftVarConstraint.openFree (βs'.map some) C)).freshBelow γ)
          ∅ false τ') := by
  obtain ⟨βs', ρ, hfr', hmap, hfix, -, -⟩ :=
    BC.Fresh.exists_swap (Y := Γ.lifetimes ∪ {γ} ∪ X ∪ Z) hfr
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
  refine ⟨βs', hfr', ?_, fun hP => ?_⟩
  · rw [← hE, collapse_congr_lifetimes (Γ' := Γ.extend βs
      (BC.LftVarConstraint.openFree (βs.map some) C)) (fun x hx => ?_)]
    · exact hinst
    · have hx := hfixΓ x (hτΓ x hx)
      simp only [BC.LftDead.some_iff, BC.LftLive, BC.LftCtx.substLifetimes_live',
        Finset.mem_image]
      constructor
      · intro hn hl
        exact hn ⟨x, hl, hx⟩
      · rintro hn ⟨y, hy, hyx⟩
        rw [← hx] at hyx
        exact hn (ρ.injective hyx ▸ hy)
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
    the signature is callable — in the permissive mode, once the dead lifetimes of
    its arguments are replaced by `∅`. The shared subtyping is read in the typing
    context `Γg` (`Γ^ghost` for an LLBCα context `Γ`), the rest in `Γ`. -/
def FnPtrSig (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γg : BC.LftCtx) (allowDead : Bool)
    (f_d : BC.FunDecl) (τs : List BC.Value) (τ_fn : BC.Value) : Prop :=
  ∃ n C₀ τs_fn τ', τ_fn = .fnPtr n C₀ τs_fn τ' ∧
    ∃ (βs : List BC.Lifetime) (κs : List (Option BC.Lifetime)),
      BC.Fresh n βs (Γ.lifetimes ∪ BC.Values.allLifetimes τs) ∧
      κs.length = f_d.lifetimes.length ∧
      BC.SharedSubtype D Δ.toBC Γg (f_d.sig βs κs τs) τ_fn ∧
      (f_d.sig βs (if allowDead then κs.map Γ.endLft else κs)
        (if allowDead then τs.map (BC.Value.endDeadLifetimes Γ) else τs)).CallableAt
        (live := BC.LftLiveOpt) D Δ.toBC Γ

/-- In the strict mode no lifetime dies, so a lifetime live in `Γ` is live in `Γ'`. -/
theorem live_of_deadBack {Γ Γ' : BC.LftCtx}
    (hDeadBack : ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α) :
    ∀ a, BC.LftLive Γ a → BC.LftLive Γ' a := by
  intro a ha
  by_contra hn
  exact BC.LftDead.some_iff.mp (hDeadBack _ (BC.LftDead.some_iff.mpr hn)) ha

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

/-- Ending introduces no lifetime. -/
theorem not_mem_allLifetimes_endDead {Γ : BC.LftCtx} {x : Lifetime} {τ : BC.Value}
    (h : x ∉ τ.allLifetimes) : x ∉ (τ.endDeadLifetimes Γ).allLifetimes :=
  BC.Value.not_mem_allLifetimes_mapOptNoLayout (fun o ho => by
    by_cases hd : BC.LftDead Γ o
    · rw [if_pos hd] at ho; cases ho
    · rwa [if_neg hd] at ho) τ h

/-- The signature condition of the strict mode gives that of the permissive mode,
    for valid type arguments: ending the lifetime arguments drops lifetimes of the
    callable signature (`BC.Value.CallableAt.ofLftDrop`). -/
theorem FnPtrSig.toPermissive {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γg : BC.LftCtx}
    {f_d : BC.FunDecl} {τs : List BC.Value} {τ_fn : BC.Value}
    (hτs : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (h : FnPtrSig D Δ Γ Γg false f_d τs τ_fn) : FnPtrSig D Δ Γ Γg true f_d τs τ_fn := by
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
    chosen afresh for the weaker context (`FunDecl.sig_rename_fresh`). The typing
    context of the shared subtyping is weakened independently (`hg`). -/
theorem FnPtrSig.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' Γg Γg' : BC.LftCtx}
    {allowDead : Bool} {f_d : BC.FunDecl} {τs : List BC.Value} {τ_fn : BC.Value}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hg : BC.Ctx.Le Γg Γg')
    (hDeadBack : allowDead = false →
      ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α)
    (h : FnPtrSig D Δ Γ Γg allowDead f_d τs τ_fn) :
    FnPtrSig D Δ Γ' Γg' allowDead f_d τs τ_fn := by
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
    by rw [hsig]; exact hs.mono hg, ?_⟩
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
  (∀ τ_j ∈ τs, τ_j.CallableAt (live := BC.LftLiveOpt) D Δ.toBC Γ) ∧
  ∀ n C₀ τs_fn τ', τ_fn_0 = .fnPtr n C₀ τs_fn τ' →
    ∀ γ, Γ.fresh γ → ∀ j τ_j, τs[j]? = some τ_j →
      ∃ βs' : List BC.Lifetime,
        let Γ' := Γ.extend βs' (BC.LftVarConstraint.openFree (βs'.map some) C₀)
        let τ'_j := Value.collapse Γ' γ τ_j
        BC.Fresh n βs'
          (Γ.lifetimes ∪ {γ} ∪ τ_fn_0.allLifetimes ∪ τ'_j.allLifetimes) ∧
        BC.Value.WellFormed D Δ.toBC τ'_j ∧
        (f_d.moveClause j = true → τ'_j.isMoveable D Δ.toBC) ∧
        (f_d.forgetClause j = true →
          BC.Forgettable D Δ.toBC (Γ'.freshBelow γ) ∅ false τ'_j)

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

/-- A function-pointer signature comparison of `FnPtrSig` read in `Γ^ghost` is one in
    `⊢_ghost` (`SharedSubtypeMixed-FnPtr`). -/
theorem sigGhost_of_killGhosts {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {f_d : BC.FunDecl} {βs : List BC.Lifetime} {κs : List (Option BC.Lifetime)}
    {τs : List BC.Value} {τ_fn_0 : BC.Value} {n : Nat} {C₀ : List BC.LftVarConstraint}
    {τs_fn : List BC.Value} {τ' : BC.Value}
    (heq : τ_fn_0 = .fnPtr n C₀ τs_fn τ') (hlen : βs.length = n)
    (h : BC.SharedSubtype D Δ.toBC Γ.killGhosts (f_d.sig βs κs τs) τ_fn_0) :
    SharedSubtypeGhost D Δ Γ (f_d.sig βs κs τs) τ_fn_0 := by
  subst heq; subst hlen
  exact .fnPtr rfl rfl rfl h

/-- The signature witness of a well-formed function pointer (`⊢_ghost`) as a witness of
    `FnPtrSig` (read in `Γ^ghost`). -/
theorem sigWitness_toGhost {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {f_d : BC.FunDecl} {τs : List BC.Value} {τ_fn_0 : BC.Value}
    {A B C : List BC.Lifetime → List (Option BC.Lifetime) → Prop}
    (h : ∃ (βs : List BC.Lifetime) (κs : List (Option BC.Lifetime)), A βs κs ∧ B βs κs ∧
      SharedSubtypeGhost D Δ Γ (f_d.sig βs κs τs) τ_fn_0 ∧ C βs κs) :
    ∃ (βs : List BC.Lifetime) (κs : List (Option BC.Lifetime)), A βs κs ∧ B βs κs ∧
      BC.SharedSubtype D Δ.toBC Γ.killGhosts (f_d.sig βs κs τs) τ_fn_0 ∧ C βs κs := by
  obtain ⟨βs, κs, ha, hb, hs, hc⟩ := h
  exact ⟨βs, κs, ha, hb, hs.toGhost, hc⟩

/-- Conversely, a `FnPtrSig` witness at a function-pointer type gives the `⊢_ghost`
    witness of the invariant. -/
theorem sigWitness_ofGhost {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {f_d : BC.FunDecl} {τs : List BC.Value} {τ_fn_0 : BC.Value} {n : Nat}
    {C₀ : List BC.LftVarConstraint} {τs_fn : List BC.Value} {τ' : BC.Value}
    {S : Finset BC.Lifetime} {B C : List BC.Lifetime → List (Option BC.Lifetime) → Prop}
    (heq : τ_fn_0 = .fnPtr n C₀ τs_fn τ')
    (h : ∃ (βs : List BC.Lifetime) (κs : List (Option BC.Lifetime)), BC.Fresh n βs S ∧
      B βs κs ∧ BC.SharedSubtype D Δ.toBC Γ.killGhosts (f_d.sig βs κs τs) τ_fn_0 ∧ C βs κs) :
    ∃ (βs : List BC.Lifetime) (κs : List (Option BC.Lifetime)), BC.Fresh n βs S ∧
      B βs κs ∧ SharedSubtypeGhost D Δ Γ (f_d.sig βs κs τs) τ_fn_0 ∧ C βs κs := by
  obtain ⟨βs, κs, ha, hb, hs, hc⟩ := h
  exact ⟨βs, κs, ha, hb, sigGhost_of_killGhosts heq ha.1 hs, hc⟩

/-- The (*) conditions read off a well-formed function pointer, for the
    instantiation of its mode. -/
theorem Value.WellFormed.fnPtr_star {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value} {f_d : BC.FunDecl} (hf : D.HasFunDecl f f_d)
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    FnPtrStar D Δ Γ f_d τ_fn_0
      (if allowDead then τs.map (BC.Value.endDeadLifetimes Γ) else τs) := by
  obtain ⟨f_d', hf', -, n, C₀, τs_fn, τ', heq, -, -, -, -, -, hvalid, -, -, hcall, hfresh, -⟩ :=
    h
  have he : f_d' = f_d := Option.some.inj (hf'.symm.trans hf)
  subst he
  refine ⟨hvalid, hcall, fun n' C' τs' τ'' heq' => ?_⟩
  rw [heq] at heq'
  injection heq' with hn hC
  subst hn; subst hC
  exact hfresh

/-- The forget clauses read off a well-formed function pointer. -/
theorem Value.WellFormed.fnPtr_forget {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value} {f_d : BC.FunDecl} (hf : D.HasFunDecl f f_d)
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead)
    {n : Nat} {C₀ : List BC.LftVarConstraint} {τs_fn : List BC.Value} {τ' : BC.Value}
    (heq : τ_fn_0 = .fnPtr n C₀ τs_fn τ') :
    ∀ j τ_j, τs[j]? = some τ_j → f_d.forgetClause j = true →
      FnPtrForget D Δ Γ n C₀ (τ_fn_0.allLifetimes ∪ BC.Values.allLifetimes τs) τ_j := by
  obtain ⟨f_d', hf', -, n', C', τs', τ'', heq', -, -, -, -, -, -, -, hforget, -⟩ := h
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
theorem Value.WellFormed.fnPtr_of_star {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LLBCA.LftCtx}
    {Α Α' : BC.LftSet} {allowDead allowDead' : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value} {f_d : BC.FunDecl}
    (hf : D.HasFunDecl f f_d)
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead)
    (hpin0 : Pin D Δ Γ' f τs τ_fn_0 allowDead')
    (hforget : ∀ n C₀ τs_fn τ', τ_fn_0 = .fnPtr n C₀ τs_fn τ' →
      ∀ (j : Nat) (τ_j : BC.Value), τs[j]? = some τ_j →
      FnPtrForget D Δ Γ n C₀ (τ_fn_0.allLifetimes ∪ BC.Values.allLifetimes τs) τ_j →
      FnPtrForget D Δ Γ' n C₀ (τ_fn_0.allLifetimes ∪ BC.Values.allLifetimes τs) τ_j)
    (hstar : FnPtrStar D Δ Γ' f_d τ_fn_0
      (if allowDead' then τs.map (BC.Value.endDeadLifetimes Γ') else τs))
    (hpin : Pin D Δ Γ' f τs τ_fn allowDead') :
    (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ' Α' allowDead' := by
  have hforget₀ := @Value.WellFormed.fnPtr_forget _ _ _ _ _ _ _ _ _ _ hf h
  obtain ⟨f_d', hf', hlτ, n, C₀, τs_fn, τ', heq, -, -, hwτ, hwfs, hsym, -, hmove, -, -, -, hw₀,
    hshape⟩ := h
  have he : f_d' = f_d := Option.some.inj (hf'.symm.trans hf)
  subst he
  obtain ⟨hvalid, hcall, hfresh⟩ := hstar
  refine ⟨f_d', hf', hlτ, n, C₀, τs_fn, τ', heq, hpin0, hpin,
    hwτ, hwfs, hsym, hvalid, hmove,
    fun j τ_j hj hc => ?_, hcall, hfresh n C₀ τs_fn τ' heq, hw₀, hshape⟩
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
    {Γ Γg : BC.LftCtx} (hctx : BC.EndCtx Γg Γg Γ) {allowDead : Bool} {f : String}
    {f_d : BC.FunDecl} {τs : List BC.Value}
    {τ_fn_0 : BC.Value} (hf : D.HasFunDecl f f_d)
    (h : FnPtrSig D Δ Γ Γg allowDead f_d τs τ_fn_0)
    (hlτ : τs.length = f_d.typeVars.length)
    (hwfs : ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ)
    (hτs : ∀ τ ∈ τs, τ.AllValidLifetimes Γ)
    (hw₀ : BC.Value.WellFormed D Δ.toBC τ_fn_0) (hv₀ : τ_fn_0.AllValidLifetimes Γ) :
    ∃ n C₀ τs_fn τ', τ_fn_0 = .fnPtr n C₀ τs_fn τ' ∧
      ∃ (βs : List BC.Lifetime) (κs : List (Option BC.Lifetime)),
        BC.Fresh n βs (Γ.lifetimes ∪ BC.Values.allLifetimes τs) ∧
        κs.length = f_d.lifetimes.length ∧
        BC.SharedSubtype D Δ.toBC Γg (f_d.sig βs κs τs) τ_fn_0 ∧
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
  · exact BC.SharedSubtype.endLifetimesRec hD hctx hsub hwsig.toL hend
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

/-- A well-formed function pointer may be re-annotated with any well-formed
    function-pointer type at which it is pinned. -/
theorem Value.WellFormed.fnPtr_retype {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LLBCA.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ'_fn τ_fn_0 : BC.Value} {f_d : BC.FunDecl}
    (_hf : D.HasFunDecl f f_d)
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead)
    (hwτ : BC.Value.WellFormed D Δ.toBC τ'_fn)
    (hpin : Pin D Δ Γ f τs τ'_fn allowDead)
    (hshape : ∃ n C τs' τ', τ'_fn = .fnPtr n C τs' τ') :
    (Value.fnPtr f τs τ'_fn τ_fn_0).WellFormed D Δ Γ Α allowDead := by
  obtain ⟨f_d', hf', hlτ, n, C₀, τs_fn, τ', heq, hpin0, -, -, hwfs, hsym, hvalid, hmove, hforget,
    hcall, hfresh, hw₀, -⟩ := h
  exact ⟨f_d', hf', hlτ, n, C₀, τs_fn, τ', heq, hpin0, hpin, hwτ, hwfs, hsym, hvalid, hmove,
    hforget, hcall, hfresh, hw₀, hshape⟩

/-- The visible type of a well-formed function pointer is one of its shared views
    (`SharedSubtype-FnPtr`, at the pin of the visible type, held with the flag `true`). -/
theorem Value.WellFormed.fnPtr_selfView {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    SharedSubtypeVT D Δ Γ (.fnPtr f τs τ_fn τ_fn_0) τ_fn := by
  obtain ⟨n, C, τs', τ', hτ⟩ := h.fnPtr_shape
  refine .fnPtr (n := n) (C' := C) (τs' := τs') (τ'_out := τ') rfl hτ ?_
  cases allowDead with
  | true => exact h.fnPtr_pinVisible
  | false => exact h.fnPtr_pinVisible.toAllowDead

/-- A function pointer that is well formed in either mode is well formed in the
    permissive mode. -/
theorem Value.WellFormed.fnPtr_toPermissive {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LLBCA.LftCtx} {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α true := by
  cases allowDead with
  | true => exact h
  | false =>
      obtain ⟨f_d, hf, -⟩ := id h
      have hstar := Value.WellFormed.fnPtr_star hf h
      simp only [Bool.false_eq_true, if_false] at hstar
      exact Value.WellFormed.fnPtr_of_star hf h (h.fnPtr_pin.1.toAllowDead)
        (fun _ _ _ _ _ _ _ _ hF => hF) (by rw [FnPtrStar.ofValid hstar.1]; exact hstar)
        (h.fnPtr_pinVisible.toAllowDead)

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
noncomputable def Env.alphaAt (Ω : Env) (Γ : BC.LftCtx) (π : Path) : BC.LftSet :=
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
    (hO1 : TransSub Γ.toLftCtx Γ'.toLftCtx Γ.ghosts Γ'.ghosts)
    (h : subtypeSequence D Δ Γ Α τ_f τs) (hA : AnchorT Γ Γ' := by anchorT_tac)
    (hd : GhostsDropDead Γ'.toLftCtx Γ.ghosts Γ'.ghosts := by dropDead_tac) :
    subtypeSequence D Δ Γ' Α τ_f τs := by
  induction τs generalizing τ_f with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨h.1.transport_pm_le hΓΓ' (AlphaRetargetIn.refl _ _) hO1, ih h.2⟩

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
      have hwf₀ : BC.Value.WellFormedL D Δ.toBC τ₀ :=
        (hseq.1.pkill.toKill.wellFormedL_iff hD hc).mp hwf
      have hc₀ : τ₀.Closed := (hseq.1.pkill.toKill.closed_iff hD).mp hc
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
      exact ⟨SubtypeMixed.retarget_alpha_pm h.1 hΑ, ih h.2⟩

/-- **Relaxing the enclosing shared-loan set of a future-view sequence upwards.**
    The special case of `subtypeSequence.retarget_alpha` in which no lifetime is
    dropped. -/
theorem subtypeSequence.relax_alpha {Δ : TyVarCtx} {Γ : LftCtx} {Α Α' : BC.LftSet}
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : subtypeSequence D Δ Γ Α τ_f τs)
    (hΑ : ∀ β ∈ Α, ∃ γ ∈ Α', BC.LftLe Γ β γ) :
    subtypeSequence D Δ Γ Α' τ_f τs :=
  h.retarget_alpha (fun β hβ => Or.inr (hΑ β hβ))

/-- **Retargeting the enclosing shared-loan set** for LLBCα forgettability: the
    exact counterpart of `BC.Forgettable.change_alpha`, and the primitive from
    which both weakening in `Α` and collapsing to `∅` follow.

    The only LLBCα rule that reads `Α` is `Forgettable-SharedLoan`, and its side
    condition composes: a lifetime subsumed by some `β ∈ Α` is itself dead as
    soon as `β` is, and otherwise subsumed by whatever subsumes `β` in `Α'`.
    Every other rule either threads `Α` into a BC premise -- retargeted by
    `BC.Forgettable.change_alpha` under the very same hypothesis -- or resets it
    to `∅`. -/
theorem ForgettablePol.change_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ε : Polarity} {Α Α' : BC.LftSet} {inside : Bool} {v : Value}
    (h : ForgettablePol D Δ Γ ε Α inside v)
    (hΑ : ∀ β ∈ Α, inside = true ∨ BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ) :
    ForgettablePol D Δ Γ ε Α' inside v := by
  revert Α'
  apply ForgettablePol.rec (t := h)
    (motive_1 := fun _ _ _ _ _ _ => True)
    (motive_2 := fun Γ ε Α inside v _ =>
      ∀ Α' : BC.LftSet,
        (∀ β ∈ Α, inside = true ∨ BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ) →
        ForgettablePol D Δ Γ ε Α' inside v)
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
theorem ForgettablePol.of_empty_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ε : Polarity} {Α : BC.LftSet} {inside : Bool} {v : Value}
    (h : ForgettablePol D Δ Γ ε ∅ inside v) :
    ForgettablePol D Δ Γ ε Α inside v :=
  h.change_alpha (fun β hβ => absurd hβ (Finset.notMem_empty β))

/-- The `BC.AlphaRetarget`-shaped special case of `Forgettable.change_alpha`:
    every lifetime of `Α` is either dead or subsumed by one of `Α'`, whatever
    `inside` is. -/
theorem ForgettablePol.retarget_alpha {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ε : Polarity} {Α Α' : BC.LftSet} {inside : Bool} {v : Value}
    (h : ForgettablePol D Δ Γ ε Α inside v)
    (hΑ : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ) :
    ForgettablePol D Δ Γ ε Α' inside v :=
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

/-- The typing context `Γ^ghost` is a weakening of `Γ` (L6). -/
theorem LftCtx.le_killGhosts (Γ : LLBCA.LftCtx) : BC.Ctx.Le Γ.toLftCtx Γ.killGhosts :=
  BC.Ctx.Le.flat _ _

/-- Killing `α` in the machine context, then taking the typing context, is a
    weakening of killing `α` in the typing context. -/
theorem LftCtx.killGhosts_kill_le (Γ : LLBCA.LftCtx) (α : Option Lifetime) :
    BC.Ctx.Le (Γ.kill α).killGhosts (Γ.killGhosts.kill α) := by
  cases α with
  | none =>
      rw [LftCtx.kill_none]
      exact BC.Ctx.Le.refl _
  | some a =>
      change BC.Ctx.Le ((Γ.toLftCtx.killSet {a}).killSet
        (Γ.ghosts ∩ (Γ.toLftCtx.killSet {a}).live)) ((Γ.toLftCtx.killSet Γ.ghosts).killSet {a})
      exact (BC.Ctx.Le.killSet_subset _ Finset.inter_subset_left).trans
        (BC.Ctx.Le.killSet_comm _ _ _)

/-- Killing `α` in the typing context is a weakening of killing `α` in the machine
    context, then taking the typing context (the dropped ghosts are dead). -/
theorem LftCtx.kill_killGhosts_le (Γ : LLBCA.LftCtx) (α : Option Lifetime) :
    BC.Ctx.Le (Γ.killGhosts.kill α) (Γ.kill α).killGhosts := by
  cases α with
  | none =>
      rw [LftCtx.kill_none]
      exact BC.Ctx.Le.refl _
  | some a =>
      change BC.Ctx.Le ((Γ.toLftCtx.killSet Γ.ghosts).killSet {a}) ((Γ.toLftCtx.killSet {a}).killSet
        (Γ.ghosts ∩ (Γ.toLftCtx.killSet {a}).live))
      rw [← Finset.sdiff_sdiff_self_left]
      exact (BC.Ctx.Le.killSet_comm _ _ _).trans
        (BC.Ctx.Le.killSet_sdiff_dead fun x hx => (Finset.mem_sdiff.mp hx).2)

/-- Killing `α` weakens the typing context. -/
theorem LftCtx.killGhosts_le_kill (Γ : LLBCA.LftCtx) (α : Option Lifetime) :
    BC.Ctx.Le Γ.killGhosts (Γ.kill α).killGhosts :=
  (BC.Ctx.Le.kill_self Γ.killGhosts α).trans (Γ.kill_killGhosts_le α)

/-- Killing a shorter lifetime kills less of the typing context. -/
theorem LftCtx.killGhosts_kill_le_of_lftLe {Γ : LLBCA.LftCtx} {α β : Option Lifetime}
    (h : BC.LftLe Γ β α) : BC.Ctx.Le (Γ.kill β).killGhosts (Γ.kill α).killGhosts :=
  (Γ.killGhosts_kill_le β).trans
    ((BC.Ctx.Le.kill_le (Γ.le_killGhosts.lftLe h)).trans (Γ.kill_killGhosts_le α))

/-- Killing a dead lifetime does not change the typing context, up to weakening. -/
theorem LftCtx.kill_dead_killGhosts_le {Γ : LLBCA.LftCtx} {α : Lifetime}
    (hdead : BC.LftDead Γ (some α)) : BC.Ctx.Le (Γ.kill (some α)).killGhosts Γ.killGhosts :=
  (Γ.killGhosts_kill_le (some α)).trans (BC.Ctx.Le.kill_dead (Γ.le_killGhosts.lftDead hdead))

/-- An `EndCtx` triple may be strengthened on the left and weakened on the right. -/
theorem _root_.BorrowCheck.BC.EndCtx.weaken {A A' B B' Ξ : BC.LftCtx} (h₁ : BC.Ctx.Le A' A)
    (h : BC.EndCtx A B Ξ) (h₂ : BC.Ctx.Le B B') : BC.EndCtx A' B' Ξ :=
  ⟨fun hab => h₂.lftLe (h.lftLe (h₁.lftLe hab)), fun hd => h₂.lftDead (h.lftDead (h₁.lftDead hd))⟩

/-- The typing context of `kill(Γ, A)` is a weakening of `kill(Γ, A)` killed at the
    ghosts of `Γ` (the dropped ghosts are dead). -/
theorem LftCtx.killSet_killGhosts_le (Γ : LLBCA.LftCtx) (A : Finset Lifetime) :
    BC.Ctx.Le ((Γ.toLftCtx.killSet A).killSet Γ.ghosts) (Γ.killSet A).killGhosts := by
  change BC.Ctx.Le ((Γ.toLftCtx.killSet A).killSet Γ.ghosts) ((Γ.toLftCtx.killSet A).killSet
    (Γ.ghosts ∩ (Γ.toLftCtx.killSet A).live))
  rw [← Finset.sdiff_sdiff_self_left]
  exact BC.Ctx.Le.killSet_sdiff_dead fun x hx => (Finset.mem_sdiff.mp hx).2

/-- Ending a set of lifetimes in the machine context weakens the typing context:
    `Γ^ghost ≤ kill(Γ, A)^ghost`. -/
theorem LftCtx.killGhosts_le_killSet (Γ : LLBCA.LftCtx) (A : Finset Lifetime) :
    BC.Ctx.Le Γ.killGhosts (Γ.killSet A).killGhosts :=
  ((BC.Ctx.Le.killSet_self Γ.killGhosts A).trans
    (BC.Ctx.Le.killSet_comm Γ.toLftCtx Γ.ghosts A)).trans (Γ.killSet_killGhosts_le A)

/-- L6.6 for LLBCα contexts: `Reorg-EndLifetimes A` is an `EndCtx` triple of the typing
    contexts, the views being ended in the machine context `kill(Γ, A)`. -/
theorem LftCtx.endCtx_killSet (Γ : LLBCA.LftCtx) (A : Finset Lifetime) :
    BC.EndCtx Γ.killGhosts (Γ.killSet A).killGhosts (Γ.killSet A).toLftCtx :=
  (BC.EndCtx.flat Γ.toLftCtx A Γ.ghosts).weaken (BC.Ctx.Le.refl _) (Γ.killSet_killGhosts_le A)

/-- An `EndCtx` triple of the typing contexts survives killing the same lifetime. -/
theorem LftCtx.endCtx_kill {Γ Γ' : LLBCA.LftCtx} {Ξ : BC.LftCtx}
    (hg : BC.EndCtx Γ.killGhosts Γ'.killGhosts Ξ) (α : Option Lifetime) :
    BC.EndCtx (Γ.kill α).killGhosts (Γ'.kill (BC.LftCtx.endLft Ξ α)).killGhosts Ξ :=
  (hg.kill α).weaken (Γ.killGhosts_kill_le α) (Γ'.kill_killGhosts_le _)

/-- A weakening of the typing contexts survives killing the same lifetime. -/
theorem LftCtx.killGhosts_kill_mono {Γ Γ' : LLBCA.LftCtx}
    (hg : BC.Ctx.Le Γ.killGhosts Γ'.killGhosts) (α : Option Lifetime) :
    BC.Ctx.Le (Γ.kill α).killGhosts (Γ'.kill α).killGhosts :=
  (Γ.killGhosts_kill_le α).trans ((hg.kill α).trans (Γ'.kill_killGhosts_le α))

/-- A retargeting of the enclosing shared-loan set read in `Γ` is one in any typing
    context `kill(Γ, G)` (in particular `Γ^ghost`). -/
theorem retarget_flat {Γ : BC.LftCtx} {G : Finset Lifetime} {Α Α' : BC.LftSet}
    (h : ∀ β ∈ Α, BC.LftDead Γ β ∨ ∃ γ ∈ Α', BC.LftLe Γ β γ) :
    ∀ β ∈ Α, BC.LftDead (Γ.killSet G) β ∨ ∃ γ ∈ Α', BC.LftLe (Γ.killSet G) β γ := by
  intro β hβ
  rcases h β hβ with hdead | ⟨γ, hγ, hle⟩
  · exact Or.inl ((BC.Ctx.Le.flat Γ G).lftDead hdead)
  · exact Or.inr ⟨γ, hγ, (BC.Ctx.Le.flat Γ G).lftLe hle⟩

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
        cases v with
        | lit q lv => trivial
        | fnPtr _ _ _ _ => exact hwf
        | ifThenElse s b v τ_i_0 τ =>
            exact ⟨ih hwf.1 hΑ (by simp at hsize; omega), hwf.2⟩
        | var name w =>
            obtain ⟨τ, hlookup, hwfInner, htype, hfrozen, hwfτ, hforget⟩ := hwf
            exact ⟨τ, hlookup,
              ih hwfInner hΑ (by simp_all; omega),
              htype.retarget_alpha hΑ, hfrozen, hwfτ, hforget⟩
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
            exact ⟨hwf.1, hwf.2.1, hwf.2.2.1.retarget_alpha hΑ,
              hwf.2.2.2.1, hwf.2.2.2.2⟩
        | mutBorrow _ _ _ _ _ w =>
            exact ⟨hwf.1, hwf.2.1, hwf.2.2.1,
              ih hwf.2.2.2.1 (BC.LftSet.filterLe_retarget hΑ) (by simp at hsize; omega),
              hwf.2.2.2.2⟩
        | resLoan =>
            obtain ⟨ha, hb, hab, hc, hcp, hpf, hs, hh, hvis, hp, hf, hts⟩ := hwf
            exact ⟨ha, hb, hab,
              ih hc (BC.LftSet.filterLe_retarget hΑ) (by simp at hsize; omega),
              hcp, hpf, hs.retarget_alpha hΑ,
              hh, hvis, hp, hf, hts⟩
        | resBorrow =>
            obtain ⟨ha, hb, hab, hres, hs, hc, hpin, hp, hf, hts⟩ := hwf
            exact ⟨ha, hb, hab, hres,
              hs.retarget_alpha (BC.LftSet.filterLe_retarget hΑ), hc, hpin, hp,
              hf, hts⟩
        | activatedResLoan =>
            exact ⟨hwf.1, hwf.2.1,
              ih hwf.2.2.1 hΑ (by simp at hsize; omega), hwf.2.2.2.retarget_alpha_pol hΑ⟩
        | activatedResBorrow =>
            exact ⟨hwf.1, ih hwf.2.1 hΑ (by simp at hsize; omega),
              hwf.2.2.retarget_alpha_pol hΑ⟩
        | cyclicResLoan =>
            exact ⟨hwf.1, hwf.2.1, hwf.2.2.1.retarget_alpha hΑ, hwf.2.2.2⟩
        | cyclicResBorrow =>
            exact ⟨hwf.1,
              CyclicCover.retarget hwf.2.1 (BC.LftSet.filterLe_retarget hΑ), hwf.2.2.1,
              hwf.2.2.2.1,
              hwf.2.2.2.2.1.retarget_alpha (BC.LftSet.filterLe_retarget hΑ),
              hwf.2.2.2.2.2⟩
        | deadMutBorrow _ _ _ _ _ => exact hwf
        | cyclicMutLoan _ _ _ _ _ _ =>
            exact ⟨hwf.1, CyclicCover.retarget hwf.2.1 hΑ,
              hwf.2.2.1.retarget_alpha hΑ, hwf.2.2.2.1, hwf.2.2.2.2⟩
        | cyclicMutBorrow _ _ _ _ _ _ _ w => exact hwf
        | virtualMutLoan α₀ α w τ_f τs =>
            refine ⟨ih hwf.1 hΑ (by simp_all; omega), hwf.2.1,
              SubtypeMixed.retarget_alpha_pm hwf.2.2.1 ?_, hwf.2.2.2.1.retarget_alpha hΑ,
              hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2⟩
            intro β hβ
            rcases hΑ β hβ with hdead | ⟨γ, hγ, hle⟩
            · exact Or.inl ((BC.Ctx.Le.kill_self Γ.toLftCtx (some α₀)).lftDead hdead)
            · exact Or.inr ⟨γ, hγ, (BC.Ctx.Le.kill_self Γ.toLftCtx (some α₀)).lftLe hle⟩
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
                exact ⟨hwf.1.retarget_alpha hΑ, hwf.2.1,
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
              fun hc k hk hk' => (htype hc k hk hk').retarget_alpha_pol hΑ⟩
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


/-- LLBCα forgettability is preserved by lifetime-context weakening, at every polarity
    (RC-16a): the premises are transported by the mixed transports at `ε ↦ ε'`. -/
theorem ForgettablePol.transport {Δ : TyVarCtx} {Γ Γ' : LftCtx} {ε ε' : Polarity}
    {Α : BC.LftSet} {inside : Bool} {v : Value}
    (hΓΓ' : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hg : KillSubPol ε Γ.toLftCtx Γ'.toLftCtx Γ.ghosts Γ'.ghosts)
    (hε : Polarity.TransRel Γ.ghosts Γ'.ghosts ε ε')
    (h : ForgettablePol D Δ Γ ε Α inside v) :
    ForgettablePol D Δ Γ' ε' Α inside v := by
  revert hε; revert hg; revert hΓΓ'; revert ε'; revert Γ'
  apply ForgettablePol.rec (t := h)
    (motive_1 := fun _ _ _ _ _ _ => True)
    (motive_2 := fun Γ ε Α inside v _ =>
      ∀ (Γ' : LftCtx) (ε' : Polarity), BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
        KillSubPol ε Γ.toLftCtx Γ'.toLftCtx Γ.ghosts Γ'.ghosts →
        Polarity.TransRel Γ.ghosts Γ'.ghosts ε ε' →
        ForgettablePol D Δ Γ' ε' Α inside v)
  case literalValue => intros; trivial
  case symbolicElim => intros; trivial
  case symbolicSubtype => intros; trivial
  case ifThenElse => intros; trivial
  case fnPtr => intros; trivial
  case fnPtr => intros; exact .fnPtr (by assumption)
  case ifThenElse =>
      intros; rename_i he _ ht ih Γ₁ ε₁ hle hg hε
      exact .ifThenElse he (ih Γ₁ ε₁ hle hg hε) (ht.transport_pol hle hg (AlphaRetargetIn.refl _ _) hε)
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
    intros; rename_i hv hc _ _ _ _ _
    exact .var hv hc
  case tuple =>
    intros; rename_i hv _ ih Γ₁ ε₁ hle hg hε
    exact .tuple hv (fun i hi => ih i hi Γ₁ ε₁ hle hg hε)
  case mutBorrow =>
    intros; rename_i hv hsub _ ih Γ₁ ε₁ hle hg hε
    exact .mutBorrow hv (hsub.transport_pol (hle.kill _) (KillSubPol.kill_both hg _) (AlphaRetargetIn.refl _ _) hε) (ih Γ₁ ε₁ hle hg hε)
  case deadMutBorrow =>
    intros; rename_i hv hf Γ₁ ε₁ hle hg hε
    exact .deadMutBorrow hv (hf.transport_pol hle hg (AlphaRetargetIn.refl _ _) hε)
  case mutLoan =>
    intros; rename_i hv hf Γ₁ ε₁ hle hg hε
    exact .mutLoan hv (hf.transport_pol hle hg (AlphaRetargetIn.refl _ _) hε)
  case cyclicMutLoan =>
    intros; rename_i hv hf Γ₁ ε₁ hle hg hε
    exact .cyclicMutLoan hv (hf.transport_pol hle hg (AlphaRetargetIn.refl _ _) hε)
  case cyclicMutBorrow =>
    intros; rename_i hv hs hf Γ₁ ε₁ hle hg hε
    exact .cyclicMutBorrow hv (hs.transport_pol hle hg (AlphaRetargetIn.refl _ _) hε) (hf.transport_pol hle hg (AlphaRetargetIn.refl _ _) hε)
  case virtualMutLoan =>
    intros; rename_i hv hf _ ih Γ₁ ε₁ hle hg hε
    exact .virtualMutLoan hv (hf.transport_pol hle hg (AlphaRetargetIn.refl _ _) hε) (ih Γ₁ ε₁ hle hg hε)
  case fakeMutLoan =>
    intros; rename_i hv hor _ ih Γ₁ ε₁ hle hg hε
    exact .fakeMutLoan hv (hor.imp_right hle.lftDead) (ih Γ₁ ε₁ hle hg hε)
  case shrLoan =>
    intros
    rename_i he hvis _ ih Γ₁ ε₁ hle hg hε
    refine .shrLoan he (fun hv => ?_) (ih Γ₁ ε₁ hle hg hε)
    rcases hvis hv with hin | hdead | ⟨γ, hγ, hl⟩
    · exact Or.inl hin
    · exact Or.inr (Or.inl (hle.lftDead hdead))
    · exact Or.inr (Or.inr ⟨γ, hγ, hle.lftLe hl⟩)
  case shrBorrow =>
    intros
    exact .shrBorrow (by assumption)
  case deadShrBorrow =>
    intros
    exact .deadShrBorrow (by assumption)
  case box =>
    intros; rename_i hv _ ih Γ₁ ε₁ hle hg hε
    exact .box hv (ih Γ₁ ε₁ hle hg hε)
  case adt =>
    intros
    rename_i he hd hshape hlenτ' hm hlenvs hclause _ ih Γ₁ ε₁ hle hg hε
    exact .adt he hd hshape hlenτ' hm hlenvs
      (fun hc => by
        obtain ⟨αs, hsome, hlenα, hforget⟩ := hclause hc
        exact ⟨αs, hsome, hlenα, hforget.transport_pol hle hg (AlphaRetargetIn.refl _ _) hε⟩) (fun k hk => ih k hk Γ₁ ε₁ hle hg hε)
  case bot =>
    intros
    exact .bot (by assumption)
  case resLoan =>
    intros
    rename_i hv ht _ hf ih Γ₁ ε₁ hle hg hε
    exact .resLoan hv (SubtypeMixed.transport_pol ht (hle.kill _) (KillSubPol.kill_both hg _) (AlphaRetargetIn.refl _ _) hε) (ih Γ₁ ε₁ hle hg hε) (hf.transport_pol hle hg (AlphaRetargetIn.refl _ _) hε)
  case resBorrow =>
    intros
    rename_i hv hf Γ₁ ε₁ hle hg hε
    exact .resBorrow hv (hf.transport_pol hle hg (AlphaRetargetIn.refl _ _) hε)
  case activatedResLoan =>
    intros
    rename_i hv hf _ ih Γ₁ ε₁ hle hg hε
    exact .activatedResLoan hv (hf.transport_pol hle hg (AlphaRetargetIn.refl _ _) hε) (ih Γ₁ ε₁ hle hg hε)
  case activatedResBorrow =>
    intros
    rename_i hv hf _ ih Γ₁ ε₁ hle hg hε
    exact .activatedResBorrow hv (hf.transport_pol hle hg (AlphaRetargetIn.refl _ _) hε) (ih Γ₁ ε₁ hle hg hε)
  case cyclicResLoan =>
    intros
    rename_i hv hf Γ₁ ε₁ hle hg hε
    exact .cyclicResLoan hv (hf.transport_pol hle hg (AlphaRetargetIn.refl _ _) hε)
  case cyclicResBorrow =>
    intros
    rename_i hv hf Γ₁ ε₁ hle hg hε
    exact .cyclicResBorrow hv (hf.transport_pol hle hg (AlphaRetargetIn.refl _ _) hε)

/-- LLBCα forgettability is preserved by any change of the context and the polarity which
    transports its premises (RC-16a): the mixed forgettability and subtyping read at the ghosts
    of the context (`hF`, `hS`), the give-back comparisons and reserved-loan typings read in a
    killed context (`hK`), and the lifetime premises (`hdead`, `hle`). -/
theorem ForgettablePol.map {Δ : TyVarCtx} {Γ Γ' : LftCtx} {ε ε' : Polarity}
    {Α : BC.LftSet} {inside : Bool} {v : Value}
    (hF : ∀ {Α : BC.LftSet} {inside : Bool} {τ : BC.Value},
      ForgettableMixed D Δ Γ Γ.ghosts ε Α inside τ → ForgettableMixed D Δ Γ' Γ'.ghosts ε' Α inside τ)
    (hS : ∀ {Α : BC.LftSet} {τ τ' : BC.Value},
      SubtypeMixed D Δ Γ Γ.ghosts ε Α τ τ' → SubtypeMixed D Δ Γ' Γ'.ghosts ε' Α τ τ')
    (hK : ∀ {β : Option Lifetime} {Α : BC.LftSet} {τ τ' : BC.Value},
      SubtypeMixed D Δ (Γ.kill β) Γ.ghosts ε Α τ τ' →
        SubtypeMixed D Δ (Γ'.kill β) Γ'.ghosts ε' Α τ τ')
    (hdead : ∀ {β : Option Lifetime}, BC.LftDead Γ.toLftCtx β → BC.LftDead Γ'.toLftCtx β)
    (hle : ∀ {β γ : Option Lifetime}, BC.LftLe Γ.toLftCtx β γ → BC.LftLe Γ'.toLftCtx β γ)
    (h : ForgettablePol D Δ Γ ε Α inside v) :
    ForgettablePol D Δ Γ' ε' Α inside v := by
  revert hle; revert hdead; revert hK; revert hS; revert hF; revert ε'; revert Γ'
  apply ForgettablePol.rec (t := h)
    (motive_1 := fun _ _ _ _ _ _ => True)
    (motive_2 := fun Γ ε Α inside v _ =>
      ∀ (Γ' : LftCtx) (ε' : Polarity),
        (∀ {Α : BC.LftSet} {inside : Bool} {τ : BC.Value},
          ForgettableMixed D Δ Γ Γ.ghosts ε Α inside τ →
            ForgettableMixed D Δ Γ' Γ'.ghosts ε' Α inside τ) →
        (∀ {Α : BC.LftSet} {τ τ' : BC.Value},
          SubtypeMixed D Δ Γ Γ.ghosts ε Α τ τ' → SubtypeMixed D Δ Γ' Γ'.ghosts ε' Α τ τ') →
        (∀ {β : Option Lifetime} {Α : BC.LftSet} {τ τ' : BC.Value},
          SubtypeMixed D Δ (Γ.kill β) Γ.ghosts ε Α τ τ' →
            SubtypeMixed D Δ (Γ'.kill β) Γ'.ghosts ε' Α τ τ') →
        (∀ {β : Option Lifetime}, BC.LftDead Γ.toLftCtx β → BC.LftDead Γ'.toLftCtx β) →
        (∀ {β γ : Option Lifetime}, BC.LftLe Γ.toLftCtx β γ → BC.LftLe Γ'.toLftCtx β γ) →
        ForgettablePol D Δ Γ' ε' Α inside v)
  case literalValue => intros; trivial
  case symbolicElim => intros; trivial
  case symbolicSubtype => intros; trivial
  case ifThenElse => intros; trivial
  case fnPtr => intros; trivial
  case fnPtr => intros; exact .fnPtr (by assumption)
  case ifThenElse =>
      intros; rename_i he _ ht ih Γ₁ ε₁ hF hS hK hd hl
      exact .ifThenElse he (ih Γ₁ ε₁ hF hS hK hd hl) (hF ht)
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
    intros; rename_i hv hc _ _ _ _ _ _ _
    exact .var hv hc
  case tuple =>
    intros; rename_i hv _ ih Γ₁ ε₁ hF hS hK hd hl
    exact .tuple hv (fun i hi => ih i hi Γ₁ ε₁ hF hS hK hd hl)
  case mutBorrow =>
    intros; rename_i hv hsub _ ih Γ₁ ε₁ hF hS hK hd hl
    exact .mutBorrow hv (hK hsub) (ih Γ₁ ε₁ hF hS hK hd hl)
  case deadMutBorrow =>
    intros; rename_i hv hf Γ₁ ε₁ hF hS hK hd hl
    exact .deadMutBorrow hv (hF hf)
  case mutLoan =>
    intros; rename_i hv hf Γ₁ ε₁ hF hS hK hd hl
    exact .mutLoan hv (hF hf)
  case cyclicMutLoan =>
    intros; rename_i hv hf Γ₁ ε₁ hF hS hK hd hl
    exact .cyclicMutLoan hv (hF hf)
  case cyclicMutBorrow =>
    intros; rename_i hv hs hf Γ₁ ε₁ hF hS hK hd hl
    exact .cyclicMutBorrow hv (hS hs) (hF hf)
  case virtualMutLoan =>
    intros; rename_i hv hf _ ih Γ₁ ε₁ hF hS hK hd hl
    exact .virtualMutLoan hv (hF hf) (ih Γ₁ ε₁ hF hS hK hd hl)
  case fakeMutLoan =>
    intros; rename_i hv hor _ ih Γ₁ ε₁ hF hS hK hd hl
    exact .fakeMutLoan hv (hor.imp_right hd) (ih Γ₁ ε₁ hF hS hK hd hl)
  case shrLoan =>
    intros
    rename_i he hvis _ ih Γ₁ ε₁ hF hS hK hd hl
    refine .shrLoan he (fun hv => ?_) (ih Γ₁ ε₁ hF hS hK hd hl)
    rcases hvis hv with hin | hdead | ⟨γ, hγ, hl'⟩
    · exact Or.inl hin
    · exact Or.inr (Or.inl (hd hdead))
    · exact Or.inr (Or.inr ⟨γ, hγ, hl hl'⟩)
  case shrBorrow =>
    intros
    exact .shrBorrow (by assumption)
  case deadShrBorrow =>
    intros
    exact .deadShrBorrow (by assumption)
  case box =>
    intros; rename_i hv _ ih Γ₁ ε₁ hF hS hK hd hl
    exact .box hv (ih Γ₁ ε₁ hF hS hK hd hl)
  case adt =>
    intros
    rename_i he hdecl hshape hlenτ' hm hlenvs hclause _ ih Γ₁ ε₁ hF hS hK hd hl
    exact .adt he hdecl hshape hlenτ' hm hlenvs
      (fun hc => by
        obtain ⟨αs, hsome, hlenα, hforget⟩ := hclause hc
        exact ⟨αs, hsome, hlenα, hF hforget⟩) (fun k hk => ih k hk Γ₁ ε₁ hF hS hK hd hl)
  case bot =>
    intros
    exact .bot (by assumption)
  case resLoan =>
    intros
    rename_i hv ht _ hf ih Γ₁ ε₁ hF hS hK hd hl
    exact .resLoan hv (hK ht) (ih Γ₁ ε₁ hF hS hK hd hl) (hF hf)
  case resBorrow =>
    intros
    rename_i hv hf Γ₁ ε₁ hF hS hK hd hl
    exact .resBorrow hv (hF hf)
  case activatedResLoan =>
    intros
    rename_i hv hf _ ih Γ₁ ε₁ hF hS hK hd hl
    exact .activatedResLoan hv (hF hf) (ih Γ₁ ε₁ hF hS hK hd hl)
  case activatedResBorrow =>
    intros
    rename_i hv hf _ ih Γ₁ ε₁ hF hS hK hd hl
    exact .activatedResBorrow hv (hF hf) (ih Γ₁ ε₁ hF hS hK hd hl)
  case cyclicResLoan =>
    intros
    rename_i hv hf Γ₁ ε₁ hF hS hK hd hl
    exact .cyclicResLoan hv (hF hf)
  case cyclicResBorrow =>
    intros
    rename_i hv hf Γ₁ ε₁ hF hS hK hd hl
    exact .cyclicResBorrow hv (hF hf)

/-- **P-kill** for the LLBCα forgettability (RC-16a): at any polarity it gives the one at `∘`. -/
theorem ForgettablePol.pkill {Δ : TyVarCtx} {Γ : LftCtx} {ε : Polarity}
    {Α : BC.LftSet} {inside : Bool} {v : Value}
    (h : ForgettablePol D Δ Γ ε Α inside v) :
    Forgettable D Δ Γ Α inside v := by
  apply ForgettablePol.rec (t := h)
    (motive_1 := fun _ _ _ _ _ _ => True)
    (motive_2 := fun Γ _ Α inside v _ => Forgettable D Δ Γ Α inside v)
  case literalValue => intros; trivial
  case symbolicElim => intros; trivial
  case symbolicSubtype => intros; trivial
  case ifThenElse => intros; trivial
  case fnPtr => intros; trivial
  case fnPtr => intros; exact .fnPtr (by assumption)
  case ifThenElse =>
      intros; rename_i he _ ht ih
      exact .ifThenElse he ih (ht.pkill)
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
    intros; rename_i hv hc
    exact .var hv hc
  case tuple =>
    intros; rename_i hv _ ih
    exact .tuple hv (fun i hi => ih i hi)
  case mutBorrow =>
    intros; rename_i hv hsub _ ih
    exact .mutBorrow hv hsub.pkill ih
  case deadMutBorrow =>
    intros; rename_i hv hf
    exact .deadMutBorrow hv hf.pkill
  case mutLoan =>
    intros; rename_i hv hf
    exact .mutLoan hv hf.pkill
  case cyclicMutLoan =>
    intros; rename_i hv hf
    exact .cyclicMutLoan hv hf.pkill
  case cyclicMutBorrow =>
    intros; rename_i hv hs hf
    exact .cyclicMutBorrow hv (hs.pkill) hf.pkill
  case virtualMutLoan =>
    intros; rename_i hv hf _ ih
    exact .virtualMutLoan hv hf.pkill ih
  case fakeMutLoan =>
    intros; rename_i hv hor _ ih
    exact .fakeMutLoan hv hor ih
  case shrLoan =>
    intros
    rename_i he hvis _ ih
    exact .shrLoan he hvis ih
  case shrBorrow =>
    intros
    exact .shrBorrow (by assumption)
  case deadShrBorrow =>
    intros
    exact .deadShrBorrow (by assumption)
  case box =>
    intros; rename_i hv _ ih
    exact .box hv ih
  case adt =>
    intros
    rename_i he hd hshape hlenτ' hm hlenvs hclause _ ih
    exact .adt he hd hshape hlenτ' hm hlenvs
      (fun hc => by
        obtain ⟨αs, hsome, hlenα, hforget⟩ := hclause hc
        exact ⟨αs, hsome, hlenα, hforget.pkill⟩) (fun k hk => ih k hk)
  case bot =>
    intros
    exact .bot (by assumption)
  case resLoan =>
    intros
    rename_i hv ht _ hf ih
    exact .resLoan hv ht.pkill ih hf.pkill
  case resBorrow =>
    intros
    rename_i hv hf
    exact .resBorrow hv hf.pkill
  case activatedResLoan =>
    intros
    rename_i hv hf _ ih
    exact .activatedResLoan hv hf.pkill ih
  case activatedResBorrow =>
    intros
    rename_i hv hf _ ih
    exact .activatedResBorrow hv hf.pkill ih
  case cyclicResLoan =>
    intros
    rename_i hv hf
    exact .cyclicResLoan hv hf.pkill
  case cyclicResBorrow =>
    intros
    rename_i hv hf
    exact .cyclicResBorrow hv hf.pkill

/-- LLBCα forgettability (at `∘`) is preserved by lifetime-context weakening. -/
theorem Forgettable.mono {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : BC.LftSet}
    {inside : Bool} {v : Value}
    (hΓΓ' : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx) (hg : BC.Ctx.Le Γ.killGhosts Γ'.killGhosts)
    (h : Forgettable D Δ Γ Α inside v) :
    Forgettable D Δ Γ' Α inside v :=
  ForgettablePol.transport (ε := .circ) hΓΓ' hg rfl h

/-- RC-16a: the LLBCα forgettability read at `±Γ` is transported to `±Γ'` as the links are
    (`SubtypeMixed.transport_pm_le`). -/
theorem ForgettablePol.transport_pm_le {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : BC.LftSet}
    {inside : Bool} {v : Value}
    (h : ForgettablePol D Δ Γ (.pm Γ) Α inside v)
    (hΓΓ' : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hO1 : TransSub Γ.toLftCtx Γ'.toLftCtx Γ.ghosts Γ'.ghosts)
    (hA : AnchorT Γ Γ' := by anchorT_tac)
    (hd : GhostsDropDead Γ'.toLftCtx Γ.ghosts Γ'.ghosts := by dropDead_tac) :
    ForgettablePol D Δ Γ' (.pm Γ') Α inside v :=
  ForgettablePol.transport (ε := .pm Γ) hΓΓ' (KillSub.of_le_dead hΓΓ' hd)
    ⟨Γ', rfl, ProtT.of_sub hΓΓ' hO1 hA, hO1.1⟩ h

/-- A link read at `±Γ_b` gives the one at `ε ∈ {∘, ±Γ_b}` (RC-16a; `∘` by P-kill). -/
theorem SubtypeMixed.ofPm {Δ : TyVarCtx} {X Γ_b : LftCtx} {G : Finset BC.Lifetime}
    {ε : Polarity} {Α : BC.LftSet} {τ τ' : BC.Value} (hε : ε = .circ ∨ ε = .pm Γ_b)
    (h : SubtypeMixed D Δ X G (.pm Γ_b) Α τ τ') : SubtypeMixed D Δ X G ε Α τ τ' := by
  rcases hε with rfl | rfl
  · exact h.pkill
  · exact h

/-- The forgettability counterpart of `SubtypeMixed.ofPm`. -/
theorem ForgettableMixed.ofPm {Δ : TyVarCtx} {X Γ_b : LftCtx} {G : Finset BC.Lifetime}
    {ε : Polarity} {Α : BC.LftSet} {inside : Bool} {τ : BC.Value} (hε : ε = .circ ∨ ε = .pm Γ_b)
    (h : ForgettableMixed D Δ X G (.pm Γ_b) Α inside τ) : ForgettableMixed D Δ X G ε Α inside τ := by
  rcases hε with rfl | rfl
  · exact h.pkill
  · exact h

/-- The LLBCα forgettability counterpart of `SubtypeMixed.ofPm`. -/
theorem ForgettablePol.ofPm {Δ : TyVarCtx} {Γ : LftCtx} {ε : Polarity} {Α : BC.LftSet}
    {inside : Bool} {v : Value} (hε : ε = .circ ∨ ε = .pm Γ)
    (h : ForgettablePol D Δ Γ (.pm Γ) Α inside v) : ForgettablePol D Δ Γ ε Α inside v := by
  rcases hε with rfl | rfl
  · exact h.pkill
  · exact h

/-- The (*) conditions survive a change between two contexts deriving the same
    orderings (each a weakening of the other): both contexts have the same live
    lifetimes, and so do their extensions by the opened constraints `C₀`. -/
theorem FnPtrStar.mono_equiv {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {f_d : BC.FunDecl} {τ_fn_0 : BC.Value} {τs : List BC.Value}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hΓ'Γ : BC.Ctx.Le Γ' Γ)
    (h : FnPtrStar D Δ Γ f_d τ_fn_0 τs) : FnPtrStar D Δ Γ' f_d τ_fn_0 τs := by
  obtain ⟨hval, hcall, hfresh⟩ := h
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
  refine ⟨fun τ hτ => (hval τ hτ).mono hlive,
    fun τ hτ => BC.Value.CallableAt.ctxMono hlive (hcall τ hτ), ?_⟩
  intro n C₀ τs_fn τ' heq γ hγ j τ_j hj
  have hγ₀ : Γ.fresh γ := BC.LftCtx.fresh_iff.mpr
    (fun h => BC.LftCtx.fresh_iff.mp hγ (hlive γ h))
  obtain ⟨βs, hfr, hw, hmove, hforget⟩ := hfresh n C₀ τs_fn τ' heq γ hγ₀ j τ_j hj
  have hβ : ∀ {A : BC.LftCtx}, A.lifetimes = Γ.lifetimes → ∀ β ∈ βs, β ∉ A.live := by
    intro A hA β hβ hl
    refine hfr.not_mem hβ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ ?_)))
    rw [← hA, BC.LftCtx.mem_lifetimes_iff_live]
    exact hl
  have hext := hΓΓ'.extend (hβ rfl) (BC.LftVarConstraint.openFree (βs.map some) C₀)
  have hext' := hΓ'Γ.extend (hβ hlfts) (BC.LftVarConstraint.openFree (βs.map some) C₀)
  have hend := endDead_congr (fun a => ⟨hext'.lftDead, hext.lftDead⟩) τ_j
  have hcol : Value.collapse (Γ'.extend βs (BC.LftVarConstraint.openFree (βs.map some) C₀)) γ τ_j =
      Value.collapse (Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C₀)) γ τ_j := by
    unfold Value.collapse
    rw [hend]
  refine ⟨βs, ?_⟩
  dsimp only
  rw [hcol]
  exact ⟨by rwa [hlfts], hw, hmove,
    fun hc => (hforget hc).mono (BC.Ctx.Le.freshBelow hext (liveOf hext') γ)⟩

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
      fun v hv => by simp at hv⟩
  rw [← BC.Value.mapOptLifetimes_id τ] at h ha
  have hs := BC.Forgettable.substDecl (T_d := BC.lftDecl F) (αs := αs) (ρs := []) hD h Γ hok ha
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

/-- **Forgettability of a collapse instance from a forgettable instance.** If an
    instance `h₁(τ)` of a well-formed `τ` (`h₁` applied outside the layout
    annotations) is forgettable in `Ξ`, and `σ` maps the constraints of `Ξ` to
    orderings of `Θ` and sends the instance lifetimes kept live in `Ξ` to the
    collapsed ones (on `∅` and on the lifetimes of `τ`), then the collapse of `τ` is
    forgettable in `Θ`. -/
theorem _root_.BorrowCheck.BC.Forgettable.collapse_of_inst {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {Ξ Θ Φ : BC.LftCtx} {γ : Lifetime} {inside : Bool} {τ : BC.Value}
    {h₁ : Option Lifetime → Option Lifetime} (σ : Lifetime → Lifetime)
    (hσ : ∀ c ∈ Ξ.constraints, BC.LftLe Θ (some (σ c.shorter)) (some (σ c.longer)))
    (h0 : (BC.keepIn Ξ.live (h₁ none)).map σ = BC.collapseLft Φ γ none)
    (hk : ∀ x ∈ τ.lifetimes, (BC.keepIn Ξ.live (h₁ (some x))).map σ = BC.collapseLft Φ γ (some x))
    (hw : τ.WellFormed D Δ)
    (h : BC.Forgettable D Δ Ξ ∅ inside (τ.mapOptLifetimesNoLayout h₁)) :
    BC.Forgettable D Δ Θ ∅ inside (τ.collapse Φ γ) := by
  have hw₁ := BC.Value.wellFormed_mapOptLifetimesNoLayout hD h₁ hw
  have hf := LLBCA.forgettable_mapKeep hD σ hσ hw₁ h
  have hle := BC.Value.layoutEquivalent_mapNoLayout_mapOpt_noLayout hD hw.toL hw.closed
    (g := h₁) (f := fun α => (BC.keepIn Ξ.live α).map σ) (c := BC.collapseLft Φ γ) h0 hk
  have hwc := BC.Value.WellFormed.collapse hD (Φ := Φ) (γ := γ) hw
  exact BC.Value.LayoutEquivalent.forgettable hD hle (BC.Value.wellFormed_mapOptLifetimes hD _ hw₁)
    hwc.toL hwc.closed hf

open Classical in
/-- **The (*) conditions survive any context weakening** `Γ ≤ Γ'`, the type arguments
    being ended in `Γ'` (`doc/Proofs/llbca.typ`, § Function pointers;
    reports/gamma-clause-design.md § 5). The `γ`-clause at a target `γ` is obtained
    from the source clause at a lifetime `γ₀` fresh for everything, the opened
    lifetimes `β⃗` being re-chosen fresh for `Γ'` and `γ`: with `E = Γ ∪ {β⃗, C₀}` and
    `E' = Γ' ∪ {β⃗, C₀}`, the source instance is mapped along
    `σ = (γ₀ and the lifetimes live in E and dead in E') ↦ γ`, the lifetimes dead in
    `E_γ₀` being sent to `∅` (`forgettable_mapKeep`). Every constraint of `E_γ₀` is
    sent to a fact of `E'_γ`. -/
theorem FnPtrStar.mono {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {f_d : BC.FunDecl} {τ_fn_0 : BC.Value} {τs : List BC.Value}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hwτs : ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ)
    (h : FnPtrStar D Δ Γ f_d τ_fn_0 τs) :
    FnPtrStar D Δ Γ' f_d τ_fn_0 (τs.map (BC.Value.endDeadLifetimes Γ')) := by
  obtain ⟨hval, hcall, hfresh⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · -- validity
    intro τ hτ
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hτ
    exact BC.Value.AllValidLifetimes.endDead (fun _ _ h => h) (hval u hu)
  · -- callability
    intro τ hτ
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hτ
    have hself : u.endDeadLifetimes Γ = u := endDead_self_of_valid (hval u hu)
    exact BC.Value.CallableAt.ofLftDrop _ (fun _ ha => ha) (by rw [hself]; exact hcall u hu)
      (endDead_lftDrop_of_le hΓΓ' u)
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
  obtain ⟨βs₀, hfr₀, -, hmove, hforget₀⟩ :=
    hfresh n C₀ τs_fn τ' heq γ₀ (BC.LftCtx.fresh_iff.mpr hγ₀Γ) j u hu
  set v := Value.collapse (Γ.extend βs₀ (BC.LftVarConstraint.openFree (βs₀.map some) C₀)) γ₀ u
    with hv
  obtain ⟨βs, hfr, hinst, hforget⟩ := gammaClause_rechoose (D := D) (Δ := Δ.toBC) (Γ := Γ)
    (γ := γ₀) (X := τ_fn_0.allLifetimes ∪ v.allLifetimes) (Γ'.lifetimes ∪ {γ} ∪ u.allLifetimes)
    (P := f_d.forgetClause j = true)
    (fun x hx => (BC.LftCtx.mem_lifetimes_iff_live Γ).mpr (hulive x hx))
    (fun x hx => Finset.mem_union_right _ hx) (fun x hx => Finset.mem_union_left _ (hCv x hx))
    (by rwa [← Finset.union_assoc]) hv.symm hforget₀
  have hβ : ∀ β ∈ βs, β ∉ Γ.live ∧ β ≠ γ₀ ∧ β ∉ τ_fn_0.allLifetimes ∧ β ∉ v.allLifetimes ∧
      β ∉ Γ'.live ∧ β ≠ γ ∧ β ∉ u.allLifetimes := by
    intro β hβ
    have := hfr.not_mem hβ
    simp only [Finset.mem_union, Finset.mem_singleton, not_or,
      BC.LftCtx.mem_lifetimes_iff_live] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2.1, this.1.2.2, this.2.1.1, this.2.1.2, this.2.2⟩
  set E := Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C₀) with hE
  set E' := Γ'.extend βs (BC.LftVarConstraint.openFree (βs.map some) C₀) with hE'
  have hEE' : BC.Ctx.Le E E' := hΓΓ'.extend (fun β hb => (hβ β hb).1) _
  have hEsub : ∀ x ∈ E.live, x ∈ Γ.live ∨ x ∈ βs := fun x hx => BC.LftCtx.mem_extend_live hx
  have hE'sub : ∀ x ∈ E'.live, x ∈ Γ'.live ∨ x ∈ βs :=
    fun x hx => BC.LftCtx.mem_extend_live hx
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
  let F := (E.freshBelow γ₀).live
  have hγ₀F : γ₀ ∈ F := Finset.mem_insert_self _ _
  have hEF : ∀ x ∈ E.live, x ∈ F := fun x hx => Finset.mem_insert_of_mem hx
  -- the source collapse, mapped along `σ`, is the target collapse
  have hcol : ∀ o : Option Lifetime, (o = none ∨ ∃ x ∈ u.lifetimes, o = some x) →
      BC.keepIn F (BC.collapseLft E γ₀ o) = BC.collapseLft E γ₀ o ∧
      (BC.collapseLft E γ₀ o).map σ = BC.collapseLft E' γ o := by
    rintro o (rfl | ⟨x, hx, rfl⟩)
    · rw [BC.collapseLft_of_dead .empty, BC.collapseLft_of_dead .empty]
      exact ⟨by simp [BC.keepIn, hγ₀F], by simp [hσγ₀]⟩
    · by_cases hd : BC.LftDead E (some x)
      · rw [BC.collapseLft_of_dead hd, BC.collapseLft_of_dead (hEE'.lftDead hd)]
        exact ⟨by simp [BC.keepIn, hγ₀F], by simp [hσγ₀]⟩
      · have hxE : x ∈ E.live := by
          by_contra hn
          exact hd (BC.LftDead.some_iff.mpr hn)
        rw [show BC.collapseLft E γ₀ (some x) = some x from if_neg hd]
        refine ⟨by simp [BC.keepIn, hEF x hxE], ?_⟩
        rw [Option.map_some, hσ x hxE]
        unfold BC.collapseLft
        by_cases hx' : x ∈ E'.live
        · rw [if_pos hx', if_neg (fun h => BC.LftDead.some_iff.mp h hx')]
        · rw [if_neg hx', if_pos (BC.LftDead.some_iff.mpr hx')]
  have hwu : u.WellFormed D Δ.toBC := hwτs u (List.mem_of_getElem? hu)
  have hdeadE' : ∀ x ∈ u.lifetimes, BC.LftDead Γ' (some x) → BC.LftDead E' (some x) := by
    intro x hx hd
    refine BC.LftDead.some_iff.mpr (fun hl => ?_)
    rcases hE'sub x hl with h' | h'
    · exact BC.LftDead.some_iff.mp hd h'
    · exact (hβ x h').1 (hulive x hx)
  have htarget : Value.collapse E' γ (u.endDeadLifetimes Γ') = u.collapse E' γ := by
    rw [Value.collapse_eq_bc]
    unfold BC.Value.collapse BC.Value.endDeadLifetimes
    rw [BC.Value.mapOptLifetimesNoLayout_comp]
    refine mapOptNoLayout_congr_lifetimes ?_ u (fun x hx => ?_)
    · simp [Function.comp, BC.collapseLft, BC.LftDead.empty]
    · by_cases hd : BC.LftDead Γ' (some x)
      · simp only [Function.comp, if_pos hd, BC.collapseLft_of_dead BC.LftDead.empty,
          BC.collapseLft_of_dead (hdeadE' x hx hd)]
      · simp only [Function.comp, if_neg hd]
  have hvu : v = u.mapOptLifetimesNoLayout (BC.collapseLft E γ₀) := by
    rw [← hinst, Value.collapse_eq_bc]
    rfl
  have hvt : v.mapOptLifetimesNoLayout (Option.map σ) = u.collapse E' γ := by
    rw [hvu, BC.Value.mapOptLifetimesNoLayout_comp]
    exact mapOptNoLayout_congr_lifetimes (hcol none (Or.inl rfl)).2 u
      (fun x hx => (hcol (some x) (Or.inr ⟨x, hx, rfl⟩)).2)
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
  have hmove' : f_d.moveClause j = true → (u.collapse E' γ).isMoveable D Δ.toBC := fun hm => by
    rw [← hvt]
    exact BC.Value.isMoveable.mapOptNoLayout rfl _ (hmove hm)
  have hforget' : f_d.forgetClause j = true →
      BC.Forgettable D Δ.toBC (E'.freshBelow γ) ∅ false (u.collapse E' γ) := fun hc' => by
    refine BC.Forgettable.collapse_of_inst hD σ hc ?_ ?_ hwu (hvu ▸ hforget hc')
    · rw [(hcol none (Or.inl rfl)).1]
      exact (hcol none (Or.inl rfl)).2
    · intro x hx
      rw [(hcol (some x) (Or.inr ⟨x, hx, rfl⟩)).1]
      exact (hcol (some x) (Or.inr ⟨x, hx, rfl⟩)).2
  refine ⟨βs, ?_⟩
  dsimp only
  rw [htarget]
  refine ⟨⟨hfr.1, hfr.2.1, ?_⟩, BC.Value.WellFormed.collapse hD hwu, hmove', hforget'⟩
  -- freshness: the opened lifetimes do not occur in the type argument, and the
  -- collapse only produces `γ` or lifetimes of the type argument
  ext x
  simp only [Finset.mem_inter, List.mem_toFinset, Finset.notMem_empty, iff_false, not_and]
  intro hx hm
  obtain ⟨-, -, hxF, -, hxΓ', hxγ, hxu⟩ := hβ x hx
  simp only [Finset.mem_union, Finset.mem_singleton, BC.LftCtx.mem_lifetimes_iff_live] at hm
  rcases hm with ((hm | hm) | hm) | hm
  · exact hxΓ' hm
  · exact hxγ hm
  · exact hxF hm
  · refine BC.Value.not_mem_allLifetimes_mapOptNoLayout (fun o ho => ?_) u hxu hm
    unfold BC.collapseLft at ho
    split at ho
    · injection ho with ho
      exact absurd ho.symm hxγ
    · exact ho


/-- The lifetimes of a collapse are the lifetimes of the type and the collapse target. -/
theorem collapse_allLifetimes_sub {E : BC.LftCtx} {γ x : Lifetime} {u : BC.Value}
    (hx : x ∈ (Value.collapse E γ u).allLifetimes) : x ∈ u.allLifetimes ∨ x = γ := by
  by_contra hn
  simp only [not_or] at hn
  refine BC.Value.not_mem_allLifetimes_mapOptNoLayout (fun o ho => ?_) _
    (not_mem_allLifetimes_endDead hn.1) hx
  rcases o with _ | y
  · simp [BC.Lifetime.substEmpty] at ho; exact absurd ho.symm hn.2
  · simpa [BC.Lifetime.substEmpty] using ho

/-- `gammaClause_rechoose` when the lifetimes of the type argument are among the avoided
    lifetimes `X` (instead of the lifetimes of `Γ`). -/
theorem gammaClause_rechoose_gen {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {γ : Lifetime} {n : Nat} {C : List BC.LftVarConstraint} {X : Finset Lifetime}
    (Z : Finset Lifetime) {τ τ' : BC.Value} {βs : List Lifetime} {P : Prop}
    (hτX : ∀ x ∈ τ.lifetimes, x ∈ X)
    (hτ'X : ∀ x ∈ τ'.allLifetimes, x ∈ X)
    (hCX : ∀ x ∈ BC.LftVarConstraint.lifetimes C, x ∈ X)
    (hfr : BC.Fresh n βs (Γ.lifetimes ∪ {γ} ∪ X))
    (hinst : Value.collapse
      (Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C)) γ τ = τ')
    (hF : P → BC.Forgettable D Δ
      ((Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C)).freshBelow γ) ∅ false τ') :
    ∃ βs', BC.Fresh n βs' (Γ.lifetimes ∪ {γ} ∪ X ∪ Z) ∧
      Value.collapse
        (Γ.extend βs' (BC.LftVarConstraint.openFree (βs'.map some) C)) γ τ = τ' ∧
      (P → BC.Forgettable D Δ
        ((Γ.extend βs' (BC.LftVarConstraint.openFree (βs'.map some) C)).freshBelow γ)
          ∅ false τ') := by
  obtain ⟨βs', ρ, hfr', hmap, hfix, -, -⟩ :=
    BC.Fresh.exists_swap (Y := Γ.lifetimes ∪ {γ} ∪ X ∪ Z) hfr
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
  refine ⟨βs', hfr', ?_, fun hP => ?_⟩
  · rw [← hE, collapse_congr_lifetimes (Γ' := Γ.extend βs
      (BC.LftVarConstraint.openFree (βs.map some) C)) (fun x hx => ?_)]
    · exact hinst
    · have hx := hfixX x (hτX x hx)
      simp only [BC.LftDead.some_iff, BC.LftLive, BC.LftCtx.substLifetimes_live',
        Finset.mem_image]
      constructor
      · intro hn hl
        exact hn ⟨x, hl, hx⟩
      · rintro hn ⟨y, hy, hyx⟩
        rw [← hx] at hyx
        exact hn (ρ.injective hyx ▸ hy)
  · have hρ := BC.Forgettable.substLifetimesR ρ (hF hP)
    rw [BC.LftCtx.substLifetimes_freshBelow_comm, hE, hfixγ,
      BC.Value.substLifetimes_eq_self (fun x hx => hfixX x (hτ'X x hx)), Finset.image_empty] at hρ
    exact hρ

open Classical in
/-- **Weakening of the forget clause of a pin** (RC-21): the clause survives any weakening
    `Γ ≤ Γ'` of the reading context, the type arguments being unchanged (their collapse ends
    the lifetimes dead in `Γ'`). The pattern of the `γ`-clause in `FnPtrStar.mono`. -/
theorem PinForgetCl.mono {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {f_d : BC.FunDecl} {n : Nat} {sig : BC.Value} {us : List BC.Value}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (h : PinForgetCl D Δ Γ f_d n sig us) :
    PinForgetCl D Δ Γ' f_d n sig us := by
  intro γ hγ j u hu hfc
  have hγΓ' : γ ∉ Γ'.live := BC.LftCtx.fresh_iff.mp hγ
  -- the source lifetime `γ₀`
  obtain ⟨γs, hγs⟩ := BC.Fresh.exists
    (Γ.lifetimes ∪ Γ'.lifetimes ∪ {γ} ∪ u.allLifetimes ∪ sig.allLifetimes) 1
  obtain ⟨γ₀, rfl⟩ := List.length_eq_one_iff.mp hγs.1
  have hγ₀X := hγs.not_mem (List.mem_singleton_self γ₀)
  simp only [Finset.mem_union, Finset.mem_singleton, not_or,
    BC.LftCtx.mem_lifetimes_iff_live] at hγ₀X
  obtain ⟨⟨⟨⟨hγ₀Γ, hγ₀Γ'⟩, hγ₀γ⟩, hγ₀u⟩, hγ₀s⟩ := hγ₀X
  obtain ⟨C₀, τs_s, τ_s, βs₀, hsig, hwu, hfr₀, hforget₀⟩ :=
    h γ₀ (BC.LftCtx.fresh_iff.mpr hγ₀Γ) j u hu hfc
  obtain ⟨hCv, -, -⟩ := BC.Value.allLifetimes_fnPtr_components (n := n) (C := C₀)
    (τs := τs_s) (τ := τ_s)
  rw [← hsig] at hCv
  set v := Value.collapse (Γ.extend βs₀ (BC.LftVarConstraint.openFree (βs₀.map some) C₀)) γ₀ u
    with hv
  obtain ⟨βs, hfr, hinst, hforget⟩ := gammaClause_rechoose_gen (D := D) (Δ := Δ.toBC) (Γ := Γ)
    (γ := γ₀) (X := sig.allLifetimes ∪ u.allLifetimes ∪ {γ₀}) (Γ'.lifetimes ∪ {γ})
    (P := f_d.forgetClause j = true)
    (fun x hx => Finset.mem_union_left _ (Finset.mem_union_right _
      (BC.Value.lifetimes_subset_allLifetimes u hx)))
    (fun x hx => by
      rcases collapse_allLifetimes_sub hx with h' | h'
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h')
      · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr h'))
    (fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ (hCv x hx)))
    (hfr₀.mono (fun x hx => by
      simp only [Finset.mem_union, Finset.mem_singleton] at hx ⊢
      tauto)) hv.symm (fun _ => hforget₀)
  have hβ : ∀ β ∈ βs, β ∉ Γ.live ∧ β ≠ γ₀ ∧ β ∉ sig.allLifetimes ∧ β ∉ u.allLifetimes ∧
      β ∉ Γ'.live ∧ β ≠ γ := by
    intro β hβ
    have := hfr.not_mem hβ
    simp only [Finset.mem_union, Finset.mem_singleton, not_or,
      BC.LftCtx.mem_lifetimes_iff_live] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2.1.1, this.1.2.1.2, this.2.1, this.2.2⟩
  set E := Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C₀) with hE
  set E' := Γ'.extend βs (BC.LftVarConstraint.openFree (βs.map some) C₀) with hE'
  have hEE' : BC.Ctx.Le E E' := hΓΓ'.extend (fun β hb => (hβ β hb).1) _
  have hEsub : ∀ x ∈ E.live, x ∈ Γ.live ∨ x ∈ βs := fun x hx => BC.LftCtx.mem_extend_live hx
  have hE'sub : ∀ x ∈ E'.live, x ∈ Γ'.live ∨ x ∈ βs :=
    fun x hx => BC.LftCtx.mem_extend_live hx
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
  let F := (E.freshBelow γ₀).live
  have hγ₀F : γ₀ ∈ F := Finset.mem_insert_self _ _
  have hEF : ∀ x ∈ E.live, x ∈ F := fun x hx => Finset.mem_insert_of_mem hx
  -- the source collapse, mapped along `σ`, is the target collapse
  have hcol : ∀ o : Option Lifetime, (o = none ∨ ∃ x ∈ u.lifetimes, o = some x) →
      BC.keepIn F (BC.collapseLft E γ₀ o) = BC.collapseLft E γ₀ o ∧
      (BC.collapseLft E γ₀ o).map σ = BC.collapseLft E' γ o := by
    rintro o (rfl | ⟨x, hx, rfl⟩)
    · rw [BC.collapseLft_of_dead .empty, BC.collapseLft_of_dead .empty]
      exact ⟨by simp [BC.keepIn, hγ₀F], by simp [hσγ₀]⟩
    · by_cases hd : BC.LftDead E (some x)
      · rw [BC.collapseLft_of_dead hd, BC.collapseLft_of_dead (hEE'.lftDead hd)]
        exact ⟨by simp [BC.keepIn, hγ₀F], by simp [hσγ₀]⟩
      · have hxE : x ∈ E.live := by
          by_contra hn
          exact hd (BC.LftDead.some_iff.mpr hn)
        rw [show BC.collapseLft E γ₀ (some x) = some x from if_neg hd]
        refine ⟨by simp [BC.keepIn, hEF x hxE], ?_⟩
        rw [Option.map_some, hσ x hxE]
        unfold BC.collapseLft
        by_cases hx' : x ∈ E'.live
        · rw [if_pos hx', if_neg (fun h => BC.LftDead.some_iff.mp h hx')]
        · rw [if_neg hx', if_pos (BC.LftDead.some_iff.mpr hx')]
  have hvu : v = u.mapOptLifetimesNoLayout (BC.collapseLft E γ₀) := by
    rw [← hinst, Value.collapse_eq_bc]
    rfl  -- every constraint of `E_γ₀` is sent to a fact of `E'_γ`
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
  have hforget' : f_d.forgetClause j = true →
      BC.Forgettable D Δ.toBC (E'.freshBelow γ) ∅ false (u.collapse E' γ) := fun hc' => by
    refine BC.Forgettable.collapse_of_inst hD σ hc ?_ ?_ hwu (hvu ▸ hforget hc')
    · rw [(hcol none (Or.inl rfl)).1]
      exact (hcol none (Or.inl rfl)).2
    · intro x hx
      rw [(hcol (some x) (Or.inr ⟨x, hx, rfl⟩)).1]
      exact (hcol (some x) (Or.inr ⟨x, hx, rfl⟩)).2
  refine ⟨C₀, τs_s, τ_s, βs, hsig, hwu, hfr.mono (fun x hx => ?_), ?_⟩
  · simp only [Finset.mem_union, Finset.mem_singleton] at hx ⊢
    tauto
  · show BC.Forgettable D Δ.toBC (E'.freshBelow γ) ∅ false (Value.collapse E' γ u)
    rw [Value.collapse_eq_bc]
    exact hforget' hfc

/-- **Changing the signature of the forget clause of a pin** to one whose opened constraints
    extend the context `K` as the original ones do, for opened lifetimes fresh for both
    signatures; the opened lifetimes are re-chosen fresh for the new signature. -/
theorem PinForgetCl.changeSig {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx}
    {f_d : BC.FunDecl} {n : Nat} {sig sig' : BC.Value} {us : List BC.Value}
    (hC : ∀ C₀ τs_s τ_s, sig = .fnPtr n C₀ τs_s τ_s →
      ∃ C₁ τs_s' τ_s', sig' = .fnPtr n C₁ τs_s' τ_s' ∧
        ∀ βs : List Lifetime, (∀ β ∈ βs, β ∉ sig.allLifetimes ∧ β ∉ sig'.allLifetimes) →
          K.extend βs (BC.LftVarConstraint.openFree (βs.map some) C₀) =
            K.extend βs (BC.LftVarConstraint.openFree (βs.map some) C₁))
    (h : PinForgetCl D Δ K f_d n sig us) : PinForgetCl D Δ K f_d n sig' us := by
  intro γ hγ j u hu hfc
  obtain ⟨C₀, τs_s, τ_s, βs₀, hsig, hwu, hfr₀, hF₀⟩ := h γ hγ j u hu hfc
  obtain ⟨C₁, τs_s', τ_s', hsig', hext⟩ := hC _ _ _ hsig
  obtain ⟨hCv, -, -⟩ := BC.Value.allLifetimes_fnPtr_components (n := n) (C := C₀)
    (τs := τs_s) (τ := τ_s)
  rw [← hsig] at hCv
  obtain ⟨βs, hfr, hinst, hforget⟩ := gammaClause_rechoose_gen (D := D) (Δ := Δ.toBC) (Γ := K)
    (γ := γ) (X := sig.allLifetimes ∪ u.allLifetimes ∪ {γ}) sig'.allLifetimes
    (P := f_d.forgetClause j = true)
    (fun x hx => Finset.mem_union_left _ (Finset.mem_union_right _
      (BC.Value.lifetimes_subset_allLifetimes u hx)))
    (fun x hx => by
      rcases collapse_allLifetimes_sub hx with h' | h'
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h')
      · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr h'))
    (fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ (hCv x hx)))
    (hfr₀.mono (fun x hx => by
      simp only [Finset.mem_union, Finset.mem_singleton] at hx ⊢
      tauto)) rfl (fun _ => hF₀)
  have hE := hext βs (fun β hb => ⟨fun hm => hfr.not_mem hb (by simp only [Finset.mem_union]; tauto),
    fun hm => hfr.not_mem hb (by simp only [Finset.mem_union]; tauto)⟩)
  refine ⟨C₁, τs_s', τ_s', βs, hsig', hwu, hfr.mono (fun x hx => ?_), ?_⟩
  · simp only [Finset.mem_union, Finset.mem_singleton] at hx ⊢
    tauto
  · show BC.Forgettable D Δ.toBC
      ((K.extend βs (BC.LftVarConstraint.openFree (βs.map some) C₁)).freshBelow γ) ∅ false
      (Value.collapse (K.extend βs (BC.LftVarConstraint.openFree (βs.map some) C₁)) γ u)
    rw [← hE, hinst]
    exact hforget hfc

open Classical in
/-- **The forget clause of a pin when a fresh lifetime `α` is added** (`Reorg-FreshLifetime`,
    RC-21): `Γ'` is `Γ` with `α` live and constraints only above it; the constraints of the
    signature and the type arguments (outside the layout annotations) do not mention `α`. The opened lifetimes are
    re-chosen away from `α`, and the forgettability is moved along the identity
    (`Forgettable.collapse_of_inst`): the extension of `Γ'` has the orderings and the live
    lifetimes of that of `Γ`, plus `α`. -/
theorem PinForgetCl.addSink {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' : BC.LftCtx} {α : Lifetime} {f_d : BC.FunDecl} {n : Nat} {sig : BC.Value}
    {us : List BC.Value}
    (hlive : ∀ x, x ∈ Γ'.live ↔ x = α ∨ x ∈ Γ.live)
    (hsub : Γ.constraints ⊆ Γ'.constraints)
    (hsub' : ∀ c ∈ Γ'.constraints, c ∈ Γ.constraints ∨ (c.longer = α ∧ c.shorter ≠ α))
    (hαΓ : α ∉ Γ.live) (hus : ∀ u ∈ us, α ∉ u.lifetimes)
    (hαsig : ∀ C₀ τs_s τ_s, sig = .fnPtr n C₀ τs_s τ_s → α ∉ BC.LftVarConstraint.lifetimes C₀)
    (h : PinForgetCl D Δ Γ f_d n sig us) : PinForgetCl D Δ Γ' f_d n sig us := by
  intro γ hγ j u hu hfc
  have hγΓ' : γ ∉ Γ'.live := BC.LftCtx.fresh_iff.mp hγ
  have hγ₀ : Γ.fresh γ := BC.LftCtx.fresh_iff.mpr (fun h' => hγΓ' ((hlive γ).mpr (Or.inr h')))
  have huα : α ∉ u.lifetimes := hus u (List.mem_of_getElem? hu)
  obtain ⟨C₀, τs_s, τ_s, βs₀, hsig, hwu, hfr₀, hF₀⟩ := h γ hγ₀ j u hu hfc
  obtain ⟨hCv, -, -⟩ := BC.Value.allLifetimes_fnPtr_components (n := n) (C := C₀)
    (τs := τs_s) (τ := τ_s)
  rw [← hsig] at hCv
  obtain ⟨βs, hfr, hinst, hforget⟩ := gammaClause_rechoose_gen (D := D) (Δ := Δ.toBC) (Γ := Γ)
    (γ := γ) (X := sig.allLifetimes ∪ u.allLifetimes ∪ {γ}) {α}
    (P := f_d.forgetClause j = true)
    (fun x hx => Finset.mem_union_left _ (Finset.mem_union_right _
      (BC.Value.lifetimes_subset_allLifetimes u hx)))
    (fun x hx => by
      rcases collapse_allLifetimes_sub hx with h' | h'
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h')
      · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr h'))
    (fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ (hCv x hx)))
    (hfr₀.mono (fun x hx => by
      simp only [Finset.mem_union, Finset.mem_singleton] at hx ⊢
      tauto)) rfl (fun _ => hF₀)
  have hαβ : α ∉ βs := fun hm => hfr.not_mem hm (by simp)
  have hαopen : ∀ c ∈ BC.LftVarConstraint.openFree (βs.map some) C₀,
      c.shorter ≠ some α ∧ c.longer ≠ some α := by
    intro c hc
    refine ⟨fun hs => ?_, fun hl => ?_⟩
    · rcases BC.LftVarConstraint.mem_openFree hc (Or.inl hs) with h' | h'
      · exact hαsig _ _ _ hsig h'
      · exact hαβ h'
    · rcases BC.LftVarConstraint.mem_openFree hc (Or.inr hl) with h' | h'
      · exact hαsig _ _ _ hsig h'
      · exact hαβ h'
  obtain ⟨hcon, hlv, hdead⟩ := BC.LftCtx.extend_addSink_rel (Γ' := Γ') (βs := βs)
    (C := BC.LftVarConstraint.openFree (βs.map some) C₀) hlive hsub hsub' hαΓ hαβ hαopen
  set E := Γ.extend βs (BC.LftVarConstraint.openFree (βs.map some) C₀) with hE
  set E' := Γ'.extend βs (BC.LftVarConstraint.openFree (βs.map some) C₀) with hE'
  have hγE : γ ∉ E.live := fun hm => by
    rcases BC.LftCtx.mem_extend_live hm with h' | h'
    · exact (BC.LftCtx.fresh_iff.mp hγ₀) h'
    · exact hfr.not_mem h' (by simp)
  have hγF : γ ∈ (E.freshBelow γ).live := Finset.mem_insert_self _ _
  have hσ : ∀ c ∈ (E.freshBelow γ).constraints,
      BC.LftLe (E'.freshBelow γ) (some (id c.shorter)) (some (id c.longer)) := by
    intro c hc
    change c ∈ E.constraints ∪ E.live.image (fun l => (⟨γ, l⟩ : BC.LftConstraint)) at hc
    rcases Finset.mem_union.mp hc with hc | hc
    · exact BC.LftLe.assum (Finset.mem_union_left _ (hcon hc))
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
      exact BC.LftLe.freshBelow_fresh (hlv hl)
  have hcolE : ∀ o : Option Lifetime, (o = none ∨ ∃ x ∈ u.lifetimes, o = some x) →
      (BC.keepIn (E.freshBelow γ).live (BC.collapseLft E γ o)).map id =
        BC.collapseLft E' γ o := by
    rintro o (rfl | ⟨x, hx, rfl⟩)
    · rw [BC.collapseLft_of_dead .empty, BC.collapseLft_of_dead .empty]
      simp [BC.keepIn, hγF]
    · have hxα : x ≠ α := fun he => huα (he ▸ hx)
      by_cases hd : BC.LftDead E (some x)
      · have hd' : BC.LftDead E' (some x) := BC.LftDead.some_iff.mpr
          (hdead x hxα (BC.LftDead.some_iff.mp hd))
        rw [BC.collapseLft_of_dead hd, BC.collapseLft_of_dead hd']
        simp [BC.keepIn, hγF]
      · have hxE : x ∈ E.live := by
          by_contra hn
          exact hd (BC.LftDead.some_iff.mpr hn)
        have hd' : ¬ BC.LftDead E' (some x) := fun h' => BC.LftDead.some_iff.mp h' (hlv hxE)
        rw [show BC.collapseLft E γ (some x) = some x from if_neg hd,
          show BC.collapseLft E' γ (some x) = some x from if_neg hd']
        have hxF : x ∈ (E.freshBelow γ).live := Finset.mem_insert_of_mem hxE
        simp [BC.keepIn, hxF]
  have hvu : Value.collapse E γ u = u.mapOptLifetimesNoLayout (BC.collapseLft E γ) := by
    rw [Value.collapse_eq_bc]
    rfl
  refine ⟨C₀, τs_s, τ_s, βs, hsig, hwu, hfr.mono (fun x hx => ?_), ?_⟩
  · simp only [Finset.mem_union, Finset.mem_singleton] at hx ⊢
    rcases hx with ((hx | hx) | hx) | hx
    · rcases (hlive x).mp ((BC.LftCtx.mem_lifetimes_iff_live _).mp hx) with rfl | hx
      · exact Or.inr rfl
      · exact Or.inl (Or.inl (Or.inl ((BC.LftCtx.mem_lifetimes_iff_live _).mpr hx)))
    · exact Or.inl (Or.inl (Or.inr hx))
    · exact Or.inl (Or.inr (Or.inl (Or.inl hx)))
    · exact Or.inl (Or.inr (Or.inl (Or.inr hx)))
  · show BC.Forgettable D Δ.toBC (E'.freshBelow γ) ∅ false (Value.collapse E' γ u)
    rw [Value.collapse_eq_bc]
    refine BC.Forgettable.collapse_of_inst hD id hσ (hcolE none (Or.inl rfl))
      (fun x hx => hcolE (some x) (Or.inr ⟨x, hx, rfl⟩)) hwu ?_
    rw [← hvu, hinst]
    exact hforget hfc

/-- **Weakening of a pin protected in `Γ_b`** (RC-10): the reading context weakens from `Γ` to
    `Γ'` (dead lifetimes coming back from `Γ'` in the strict mode) and the protection context
    moves from `Γ_b` to `Γ_b'` within `ProtT` (for the ghosts of the reading contexts), keeping
    the ghosts of `Γ_b` and weakening `kill(Γ_b, Γ_b.ghosts)`. The opening names `β⃗` stay
    fresh (`Γ'` and `Γ_b'` have fewer lifetimes); the re-instantiation still targets ghosts of
    `Γ_b'`; the `+` derivation is moved by `SharedSubtypeMixed.transport_pol`. -/
theorem PinProt.mono (hD : D.WellFormed) {Δ : TyVarCtx} {Γ Γ' Γ_b Γ_b' : LftCtx} {f : String}
    {τs : List BC.Value} {τ : BC.Value} {allowDead : Bool}
    (hΓΓ' : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx) (hd : GhostsDropDead Γ'.toLftCtx Γ.ghosts Γ'.ghosts)
    (hprot : ProtT Γ_b Γ_b' Γ.ghosts Γ'.ghosts) (hG : Γ'.ghosts ⊆ Γ.ghosts)
    (hgb : BC.Ctx.Le Γ_b.killGhosts Γ_b'.killGhosts) (hghb : Γ_b.ghosts ⊆ Γ_b'.ghosts)
    (hDeadBack : allowDead = false →
      ∀ α : Option BC.Lifetime, BC.LftDead Γ'.toLftCtx α → BC.LftDead Γ.toLftCtx α)
    (h : PinProt D Δ Γ Γ_b f τs τ allowDead) :
    PinProt D Δ Γ' Γ_b' f τs τ allowDead := by
  obtain ⟨f_d, n, C, τs_k, τ_o, βs, κs, τs', hf, rfl, hfr, hlenκ, hlen, hre, hsub, hcall, hcl⟩ := h
  refine ⟨f_d, n, C, τs_k, τ_o, βs, κs, τs', hf, rfl, hfr.mono ?_, hlenκ, hlen, ?_, ?_, ?_,
    PinForgetCl.mono (Γ := Γ.toLftCtx) (n := n) hD hΓΓ' hcl⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · refine Finset.mem_union_left _ ?_
      rcases Finset.mem_union.mp hx with hx | hx
      · refine Finset.mem_union_left _ ?_
        have hl : BC.LftLive Γ'.toLftCtx x := Γ'.toLftCtx.lifetimes_sub_live x hx
        have hlΓ : BC.LftLive Γ.toLftCtx x := by
          by_contra hn
          exact BC.LftDead.some_iff.mp (hΓΓ'.lftDead (BC.LftDead.some_iff.mpr hn)) hl
        simp only [BC.LftCtx.lifetimes, Finset.mem_union]
        exact Or.inl (Or.inl hlΓ)
      · exact Finset.mem_union_right _ (hprot.lifetimes_sub hx)
    · exact Finset.mem_union_right _ hx
  · intro j hj
    refine BC.Value.LftRel.mono (fun x x' hx => ?_) (hre j hj)
    rcases hx with rfl | ⟨hx, hx'⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨fun hl => ?_, ?_⟩
      · rcases x with _ | a
        · exact hl
        · exact hl.not_dead (hgb.lftDead (BC.LftDead.some_iff.mpr hx))
      · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hx' ⊢
        rcases hx' with h | ⟨a, ha, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨a, hghb ha, h⟩
  · exact SharedSubtypeMixed.transport_pol hsub hΓΓ' (KillSub.of_le_dead hΓΓ' hd)
      ⟨Γ_b', rfl, hprot, hG⟩
  · cases allowDead with
    | false =>
        simp only [Bool.false_eq_true, if_false] at hcall ⊢
        exact BC.Value.CallableAt.ctxMono (live_of_deadBack (hDeadBack rfl)) hcall
    | true =>
        simp only [if_true] at hcall ⊢
        refine BC.Value.CallableAt.ofLftDrop _ (fun _ ha => ha) hcall
          (BC.FunDecl.sig_lftDrop f_d βs (by simp) (fun i hi hi' => ?_) (by simp)
            (fun i hi hi' => ?_))
        · simp only [List.getElem_map]
          exact endLft_lftOptDrop_of_le hΓΓ' _
        · simp only [List.getElem_map]
          exact endDead_lftDrop_of_le hΓΓ' _

/-- **Weakening of a pin** (the pin-level counterpart of `FnPtrSig.mono`): a pin survives a
    weakening of `Γ` and of `kill(Γ, Γ.ghosts)` keeping the ghosts, dead lifetimes coming back
    from `Γ'` in the strict mode, under O1 (`TransSub`: the frozen lifetimes of `Γ` stay frozen
    and live in `Γ'`, so the protection of the `+Γ` derivation moves to `Γ'`, `ProtT.of_sub`). -/
theorem Pin.mono (hD : D.WellFormed) {Δ : TyVarCtx} {Γ Γ' : LftCtx} {f : String}
    {τs : List BC.Value} {τ : BC.Value} {allowDead : Bool}
    (hΓΓ' : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx) (hg : BC.Ctx.Le Γ.killGhosts Γ'.killGhosts)
    (hO1 : TransSub Γ.toLftCtx Γ'.toLftCtx Γ.ghosts Γ'.ghosts) (hgh : Γ.ghosts ⊆ Γ'.ghosts)
    (hDeadBack : allowDead = false →
      ∀ α : Option BC.Lifetime, BC.LftDead Γ'.toLftCtx α → BC.LftDead Γ.toLftCtx α)
    (h : Pin D Δ Γ f τs τ allowDead) (hA : AnchorT Γ Γ' := by anchorT_tac) :
    Pin D Δ Γ' f τs τ allowDead :=
  PinProt.mono hD hΓΓ' (GhostsDropDead.of_sub hgh) (ProtT.of_sub hΓΓ' hO1 hA) hO1.1 hg hgh
    hDeadBack h

/-- Context change between two contexts deriving the same orderings preserves the
    well-formedness of a function pointer, in both modes. -/
theorem Value.WellFormed.fnPtr_mono_equiv (hD : D.WellFormed) {Δ : TyVarCtx} {Γ Γ' : LLBCA.LftCtx} {Α : BC.LftSet}
    {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hΓ'Γ : BC.Ctx.Le Γ' Γ)
    (hg : BC.Ctx.Le Γ.killGhosts Γ'.killGhosts)
    (hO1 : TransSub Γ.toLftCtx Γ'.toLftCtx Γ.ghosts Γ'.ghosts) (hgh : Γ.ghosts ⊆ Γ'.ghosts)
    (hwf : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead)
    (hA : AnchorT Γ Γ' := by anchorT_tac) :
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
    (hwf.fnPtr_pin.1.mono hD hΓΓ' hg hO1 hgh (fun _ α hd => (hdead α).mp hd))
    (fun n C₀ τs_fn τ' heq j τ_j hj hF => hF.mono hΓΓ' (fun x hx => ?_) (fun x hx => ?_)) ?_
    (hwf.fnPtr_pinVisible.mono hD hΓΓ' hg hO1 hgh (fun _ α hd => (hdead α).mp hd))
  · exact Finset.mem_union_right _ (BC.Values.mem_foldl_allLifetimes_iff.mpr
      (Or.inr ⟨τ_j, List.mem_of_getElem? hj, hx⟩))
  · subst heq
    simp only [BC.Value.allLifetimes, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl hx))
  rw [hend]
  exact hstar.mono_equiv hΓΓ' hΓ'Γ

/-- **Collapsing at another fresh lifetime.** The collapse of a well-formed type in `E`
    at `γ₀` and at `γ` (both not live in `E`) are renamings of each other (along the swap
    of `γ` and `γ₀`) outside the layout annotations: well-formedness, moveability and
    forgettability in `E_γ₀` / `E_γ` carry over. -/
theorem collapse_swap_fresh {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {E : BC.LftCtx} {γ γ₀ : Lifetime} {τ : BC.Value} {P Q : Prop}
    (hγE : γ ∉ E.live) (hγ₀E : γ₀ ∉ E.live) (hw : τ.WellFormed D Δ)
    (hmove : Q → (Value.collapse E γ₀ τ).isMoveable D Δ)
    (hF : P → BC.Forgettable D Δ (E.freshBelow γ₀) ∅ false (Value.collapse E γ₀ τ)) :
    (Value.collapse E γ τ).WellFormed D Δ ∧ (Q → (Value.collapse E γ τ).isMoveable D Δ) ∧
      (P → BC.Forgettable D Δ (E.freshBelow γ) ∅ false (Value.collapse E γ τ)) := by
  let ρ : Lifetime → Lifetime := Equiv.swap γ γ₀
  have hρ₀ : ρ γ₀ = γ := Equiv.swap_apply_right γ γ₀
  have hρE : ∀ a ∈ E.live, ρ a = a := fun a ha =>
    Equiv.swap_apply_of_ne_of_ne (fun h => hγE (h ▸ ha)) (fun h => hγ₀E (h ▸ ha))
  have hγ₀F : γ₀ ∈ (E.freshBelow γ₀).live := Finset.mem_insert_self _ _
  have hcol : ∀ o : Option Lifetime, (o = none ∨ ∃ x ∈ τ.lifetimes, o = some x) →
      BC.keepIn (E.freshBelow γ₀).live (BC.collapseLft E γ₀ o) = BC.collapseLft E γ₀ o ∧
      (BC.collapseLft E γ₀ o).map ρ = BC.collapseLft E γ o := by
    rintro o (rfl | ⟨x, -, rfl⟩)
    · rw [BC.collapseLft_of_dead .empty, BC.collapseLft_of_dead .empty]
      exact ⟨by simp [BC.keepIn, hγ₀F], by simp [hρ₀]⟩
    · by_cases hd : BC.LftDead E (some x)
      · rw [BC.collapseLft_of_dead hd, BC.collapseLft_of_dead hd]
        exact ⟨by simp [BC.keepIn, hγ₀F], by simp [hρ₀]⟩
      · have hxE : x ∈ E.live := by
          by_contra hn
          exact hd (BC.LftDead.some_iff.mpr hn)
        rw [show BC.collapseLft E γ₀ (some x) = some x from if_neg hd,
          show BC.collapseLft E γ (some x) = some x from if_neg hd]
        have hxF : x ∈ (E.freshBelow γ₀).live := Finset.mem_insert_of_mem hxE
        exact ⟨by simp [BC.keepIn, hxF], by simp [hρE x hxE]⟩
  have hc : ∀ c ∈ (E.freshBelow γ₀).constraints,
      BC.LftLe (E.freshBelow γ) (some (ρ c.shorter)) (some (ρ c.longer)) := by
    intro c hc
    change c ∈ E.constraints ∪ E.live.image (fun l => (⟨γ₀, l⟩ : BC.LftConstraint)) at hc
    rcases Finset.mem_union.mp hc with hc | hc
    · obtain ⟨hs, hl⟩ := E.liveValid c hc
      rw [hρE _ hs, hρE _ hl]
      exact BC.LftLe.freshBelow_of_live (BC.LftLe.assum hc) hs
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
      change BC.LftLe (E.freshBelow γ) (some (ρ γ₀)) (some (ρ l))
      rw [hρ₀, hρE l hl]
      exact BC.LftLe.freshBelow_fresh hl
  have hsrc : Value.collapse E γ₀ τ = τ.mapOptLifetimesNoLayout (BC.collapseLft E γ₀) := by
    rw [Value.collapse_eq_bc]
    rfl
  have htgt : Value.collapse E γ τ = τ.collapse E γ := Value.collapse_eq_bc _ _ _
  have hmap : (Value.collapse E γ₀ τ).mapOptLifetimesNoLayout (Option.map ρ) =
      Value.collapse E γ τ := by
    rw [hsrc, htgt, BC.Value.mapOptLifetimesNoLayout_comp]
    exact mapOptNoLayout_congr_lifetimes (hcol none (Or.inl rfl)).2 τ
      (fun x hx => (hcol (some x) (Or.inr ⟨x, hx, rfl⟩)).2)
  refine ⟨by rw [htgt]; exact BC.Value.WellFormed.collapse hD hw, fun hq => ?_, fun hp => ?_⟩
  · rw [← hmap]
    exact BC.Value.isMoveable.mapOptNoLayout rfl _ (hmove hq)
  · rw [htgt]
    refine BC.Forgettable.collapse_of_inst hD ρ hc ?_ ?_ hw (hsrc ▸ hF hp)
    · rw [(hcol none (Or.inl rfl)).1]
      exact (hcol none (Or.inl rfl)).2
    · intro x hx
      rw [(hcol (some x) (Or.inr ⟨x, hx, rfl⟩)).1]
      exact (hcol (some x) (Or.inr ⟨x, hx, rfl⟩)).2

/-- Context weakening preserves the well-formedness of a function pointer, in both
    modes. In the strict mode no lifetime dies (`hDeadBack`), which the signature
    condition needs; the (*) conditions survive any weakening (`FnPtrStar.mono`), the
    type arguments being ended in `Γ'` (in the strict mode they are valid in `Γ'`, so
    ending them changes nothing). -/
theorem Value.WellFormed.fnPtr_mono {Δ : TyVarCtx} {Γ Γ' : LLBCA.LftCtx} {Α : BC.LftSet}
    {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value} (hD : D.WellFormed)
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hg : BC.Ctx.Le Γ.killGhosts Γ'.killGhosts)
    (hO1 : TransSub Γ.toLftCtx Γ'.toLftCtx Γ.ghosts Γ'.ghosts) (hgh : Γ.ghosts ⊆ Γ'.ghosts)
    (hDeadBack : allowDead = false →
      ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α)
    (hwf : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead)
    (hA : AnchorT Γ Γ' := by anchorT_tac) :
    (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ' Α allowDead := by
  obtain ⟨f_d, hf, -⟩ := id hwf
  have hstar := Value.WellFormed.fnPtr_star hf hwf
  have hwτs : ∀ τ ∈ (if allowDead then τs.map (BC.Value.endDeadLifetimes Γ) else τs),
      BC.Value.WellFormed D Δ.toBC τ := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hwfs, -⟩ := id hwf
    intro τ hτ
    cases allowDead with
    | false => exact hwfs τ (by simpa using hτ)
    | true =>
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (by simpa using hτ)
        exact BC.Value.wellFormed_mapOptLifetimesNoLayout hD _ (hwfs u hu)
  refine Value.WellFormed.fnPtr_of_star hf hwf (hwf.fnPtr_pin.1.mono hD hΓΓ' hg hO1 hgh hDeadBack)
    (fun n C₀ τs_fn τ' heq j τ_j hj hF => hF.mono hΓΓ' (fun x hx => ?_) (fun x hx => ?_)) ?_
    (hwf.fnPtr_pinVisible.mono hD hΓΓ' hg hO1 hgh hDeadBack)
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
  exact hstar.mono hD hΓΓ' hwτs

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

/-- `subtypeSequence.baseToLatest` at `±Γ` (the links themselves). -/
theorem subtypeSequence.baseToLatestPm {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : subtypeSequence D Δ Γ Α τ_f τs) :
    SubtypeGhostPol D Δ Γ (.pm Γ) Α τ_f (latestFuture τ_f τs) := by
  induction τs generalizing τ_f with
  | nil => exact .refl rfl
  | cons τ τs ih => exact .transRule h.1 (ih h.2)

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
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hg : BC.Ctx.Le Γ.killGhosts Γ'.killGhosts)
    (hO1 : TransSub Γ.toLftCtx Γ'.toLftCtx Γ.ghosts Γ'.ghosts) (hgh : Γ.ghosts ⊆ Γ'.ghosts)
    (hFrozenSubset : Γ.frozen ⊆ Γ'.frozen)
    (hDeadBack : allowDead = false →
      ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α)
    (hwf : v.WellFormed D Δ Γ Α allowDead) (hA : AnchorT Γ Γ' := by anchorT_tac) :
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
        | fnPtr f τs τ_fn => exact Value.WellFormed.fnPtr_mono hD hΓΓ' hg hO1 hgh hDeadBack hwf
        | ifThenElse s b v τ_i_0 τ =>
            exact ⟨ih hDeadBack hwf.1 (by simp at hsize; omega), hwf.2.1, hwf.2.2.1,
              hwf.2.2.2.1.mono hΓΓ' hg, hwf.2.2.2.2⟩
        | var name v =>
            obtain ⟨τ, hlookup, hwfInner, htype, hvalueFrozen, hwfτ,
              hforget⟩ := hwf
            exact ⟨τ, hlookup,
              ih (fun h => absurd h (by simp)) hwfInner (by simp_all; omega),
              htype.mono hΓΓ' hg, hvalueFrozen.mono hFrozenSubset, hwfτ,
              fun hconstraint => (hforget hconstraint).mono hΓΓ' hg⟩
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
              hwf.2.2.1.mono hΓΓ' hO1,
              hwf.2.2.2.1, hwf.2.2.2.2⟩
        | mutBorrow _ _ _ _ _ v =>
            exact ⟨hΓΓ'.lftLe hwf.1, hwf.2.1, hwf.2.2.1.mono hΓΓ' hg,
              (ih hDeadBack hwf.2.2.2.1 (by simp_all; omega)).change_alpha
                (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'), hwf.2.2.2.2⟩
        | resLoan =>
            obtain ⟨ha, hb, hab, hc, hcp, hpf, hs, hh, hvis, hp, hf, hts⟩ := hwf
            exact ⟨hΓΓ'.lftLe ha, hΓΓ'.lftLe hb, hΓΓ'.lftLe hab,
              (ih hDeadBack hc (by simp at hsize; omega)).change_alpha
                (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'), hcp, hpf, hs.mono hΓΓ' hO1,
              fun hv => ⟨hΓΓ'.lftDead (hh hv).1, (hh hv).2.1.transport_pm_le hΓΓ' (AlphaRetargetIn.refl _ _) hO1,
                (hh hv).2.2.transport_pm_le hΓΓ' hO1⟩, fun hv => hΓΓ'.lftDead (hvis hv), hp, hf, hts⟩
        | resBorrow =>
            obtain ⟨ha, hb, hab, hres, hs, hc, hpin, hp, hf, hts⟩ := hwf
            exact ⟨hΓΓ'.lftLe ha, hΓΓ'.lftLe hb, hΓΓ'.lftLe hab,
              fun hr => hΓΓ'.lftDead (hres hr),
              (hs.mono hΓΓ' hO1).retarget_alpha
                (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'),
              hc, hpin.transport_pm_le hΓΓ' (AlphaRetargetIn.refl _ _) hO1, hp, hf, hts⟩
        | activatedResLoan =>
            exact ⟨hΓΓ'.lftDead hwf.1, hwf.2.1,
              ih hDeadBack hwf.2.2.1 (by simp at hsize; omega), hwf.2.2.2.transport_pm_le hΓΓ' (AlphaRetargetIn.refl _ _) hO1⟩
        | activatedResBorrow =>
            exact ⟨hwf.1, ih hDeadBack hwf.2.1 (by simp at hsize; omega),
              hwf.2.2.transport_pm_le hΓΓ' (AlphaRetargetIn.refl _ _) hO1⟩
        | cyclicResLoan =>
            exact ⟨hΓΓ'.lftLe hwf.1, fun hv => hΓΓ'.lftDead (hwf.2.1 hv),
              hwf.2.2.1.mono hΓΓ' hO1,
              ih (fun h => absurd h (by simp)) hwf.2.2.2.1 (by simp at hsize; omega),
              hwf.2.2.2.2.1.transport_pm_le hΓΓ' hO1, hwf.2.2.2.2.2⟩
        | cyclicResBorrow =>
            exact ⟨hΓΓ'.lftLe hwf.1,
              (CyclicCover.mono hΓΓ' hDeadBack hwf.2.1).retarget
                (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'),
              hwf.2.2.1, hwf.2.2.2.1.transport_pm_le hΓΓ' (AlphaRetargetIn.refl _ _) hO1,
              (hwf.2.2.2.2.1.mono hΓΓ' hO1).retarget_alpha
                (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'),
              hwf.2.2.2.2.2⟩
        | deadMutBorrow _ _ _ _ _ =>
            exact ⟨hwf.1, hΓΓ'.lftDead hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
              hwf.2.2.2.2.1.mono hΓΓ' hg, hwf.2.2.2.2.2.1.mono hΓΓ' hg, hwf.2.2.2.2.2.2⟩
        | cyclicMutLoan _ _ _ _ _ _ =>
            exact ⟨fun hvis => hΓΓ'.lftDead (hwf.1 hvis),
              CyclicCover.mono hΓΓ' hDeadBack hwf.2.1,
              hwf.2.2.1.mono hΓΓ' hO1,
              hwf.2.2.2.1, hwf.2.2.2.2⟩
        | cyclicMutBorrow _ _ _ _ _ _ _ v =>
            exact ⟨hwf.1, hΓΓ'.lftDead hwf.2.1,
              hwf.2.2.1.transport_pm_le hΓΓ' (AlphaRetargetIn.refl _ _) hO1,
              ih (fun h => absurd h (by simp)) hwf.2.2.2.1 (by simp_all; omega),
              hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1.mono hΓΓ' hg,
              hwf.2.2.2.2.2.2.2.1.mono hΓΓ' hg, hwf.2.2.2.2.2.2.2.2⟩
        | virtualMutLoan _ _ v _ _ =>
            exact ⟨ih hDeadBack hwf.1 (by simp_all; omega),
              hΓΓ'.lftLe hwf.2.1,
              SubtypeMixed.transport_pm_kill hwf.2.2.1 hΓΓ' (AlphaRetargetIn.refl _ _) hO1,
              hwf.2.2.2.1.mono hΓΓ' hO1,
              hwf.2.2.2.2.1.transport_pm_le hΓΓ' hO1,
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
            exact ⟨hΓΓ'.lftLe hwf.1, hwf.2.1.transport_pm_le hΓΓ' hO1,
              hwf.2.2.1, hwf.2.2.2⟩
        | deadShrBorrow _ _ _ =>
            exact ⟨hΓΓ'.lftDead hwf.1, hwf.2.1, hwf.2.2.1.transport_pm_le hΓΓ' hO1,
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
                exact ⟨hwf.1.transport_pm_le hΓΓ' hO1, hwf.2.1,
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
              fun hc k hk hk' => (htype hc k hk hk').transport_pm_le hΓΓ' (AlphaRetargetIn.refl _ _) hO1⟩
  exact key (sizeOf v + 1) hDeadBack hwf (Nat.lt_succ_self _)
theorem subtypeSequence.baseToLatest {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {τ_f : BC.Value} {τs : List BC.Value}
    (h : subtypeSequence D Δ Γ Α τ_f τs) :
    SubtypeGhost D Δ Γ Α τ_f (latestFuture τ_f τs) := by
  induction τs generalizing τ_f with
  | nil => exact .refl rfl
  | cons τ τs ih => exact .transRule h.1.pkill (ih h.2)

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
    SubtypeGhost D Δ Γ Α (latestFuture τ_f τs) (latestFuture τ_f τs') := by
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
      exact (ih h.2).trans (BC.Subtype.toShape h.1.pkill.toKill).symm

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

open Classical in
/-- An ordering of `kill(Γ, A)` from a live lifetime is an ordering of `Γ`. -/
theorem lftLe_of_killSet_live {Γ : BC.LftCtx} {A : Finset Lifetime}
    {a b : Option Lifetime} (h : BC.LftLe (Γ.killSet A) a b) :
    BC.LftLiveNonempty (Γ.killSet A) a → BC.LftLe Γ a b := by
  induction h with
  | refl he => intro _; exact .refl he
  | assum hc => intro _; exact .assum (Finset.mem_filter.mp hc).1
  | trans h₁ _ ih₁ ih₂ =>
      intro ha
      exact .trans (ih₁ ha) (ih₂ (BC.LftLiveNonempty.of_le ha h₁))
  | deadLe hd => intro ha; exact absurd hd ha.not_dead

open Classical in
/-- An ordering of `Γ` from a lifetime live in `kill(Γ, A)` is an ordering of `kill(Γ, A)`:
    its stored constraints relate lifetimes above the source, which `kill` keeps. -/
private theorem lftLe_killSet_of_live {Γ : BC.LftCtx} {A : Finset Lifetime}
    {a b : Option Lifetime} (h : BC.LftLe Γ a b) :
    BC.LftLiveNonempty (Γ.killSet A) a → BC.LftLe (Γ.killSet A) a b := by
  have hnext : ∀ {a c : Option Lifetime}, BC.LftLe Γ a c →
      BC.LftLiveNonempty (Γ.killSet A) a → BC.LftLiveNonempty (Γ.killSet A) c := by
    intro a c h ha
    rcases a with _ | x
    · exact ha.elim
    · have hx := Finset.mem_filter.mp ha
      have hc := BC.LftLiveNonempty.of_le (a := some x) hx.1 h
      rcases c with _ | y
      · exact hc.elim
      · exact Finset.mem_filter.mpr ⟨hc, fun ⟨γ, hγ, hle⟩ => hx.2 ⟨γ, hγ, .trans h hle⟩⟩
  induction h with
  | refl he => intro _; exact .refl he
  | assum hc =>
      intro ha
      refine .assum (Finset.mem_filter.mpr ⟨hc, ?_⟩)
      rintro ⟨γ, hγ, hle | hle⟩
      · exact (Finset.mem_filter.mp ha).2 ⟨γ, hγ, hle⟩
      · exact (Finset.mem_filter.mp ha).2 ⟨γ, hγ, .trans (.assum hc) hle⟩
  | trans h₁ _ ih₁ ih₂ =>
      intro ha
      exact .trans (ih₁ ha) (ih₂ (hnext h₁ ha))
  | deadLe hd =>
      rename_i a' _
      intro ha
      rcases a' with _ | x
      · exact ha.elim
      · exact absurd hd (BC.LftLiveNonempty.not_dead (Γ := Γ) (α := some x)
          (Finset.mem_filter.mp ha).1)

/-- Killing a lifetime only drops ghosts. -/
theorem LftCtx.ghosts_kill_sub (Γ : LftCtx) (α : Option Lifetime) :
    (Γ.kill α).ghosts ⊆ Γ.ghosts := by
  cases α with
  | none => rw [LftCtx.ghosts_kill_none]
  | some x =>
      rw [LftCtx.ghosts_kill_some]
      exact Finset.inter_subset_left

/-- Killing the same lifetime in a weaker context with fewer ghosts keeps fewer ghosts. -/
theorem LftCtx.ghosts_kill_anti {Γ Γ' : LftCtx} (hΓΓ' : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hG : Γ'.ghosts ⊆ Γ.ghosts) (α : Option Lifetime) :
    (Γ'.kill α).ghosts ⊆ (Γ.kill α).ghosts := by
  cases α with
  | none =>
      rw [LftCtx.ghosts_kill_none, LftCtx.ghosts_kill_none]
      exact hG
  | some x =>
      rw [LftCtx.ghosts_kill_some, LftCtx.ghosts_kill_some]
      intro g hg
      obtain ⟨hg₁, hg₂⟩ := Finset.mem_inter.mp hg
      have hk := hΓΓ'.killSet {x}
      have hl : BC.LftLive (Γ.toLftCtx.killSet {x}) g := by
        by_contra hn
        exact BC.LftDead.some_iff.mp (hk.lftDead (BC.LftDead.some_iff.mpr hn)) hg₂
      exact Finset.mem_inter.mpr ⟨hG hg₁, hl⟩

/-- The ghosts of `Γ'` that are ghosts of `Γ` stay ghosts of `kill(Γ, α^?)` when `Γ'` is weaker
    than `kill(Γ, α^?)`. -/
theorem LftCtx.ghosts_kill_of_le {Γ Γ' : LftCtx} {α : Option Lifetime}
    (hsub : Γ'.ghosts ⊆ Γ.ghosts) (hle : BC.Ctx.Le (Γ.kill α).toLftCtx Γ'.toLftCtx) :
    Γ'.ghosts ⊆ (Γ.kill α).ghosts := by
  intro g hg
  have hl' : BC.LftLive Γ'.toLftCtx g := Γ'.ghostsLive hg
  have hl : BC.LftLive (Γ.kill α).toLftCtx g := by
    by_contra hn
    exact BC.LftDead.some_iff.mp (hle.lftDead (BC.LftDead.some_iff.mpr hn)) hl'
  cases α with
  | none =>
      rw [LftCtx.ghosts_kill_none]
      exact hsub hg
  | some x =>
      rw [LftCtx.ghosts_kill_some]
      exact Finset.mem_inter.mpr ⟨hsub hg, hl⟩

/-- A shared view at `±Γ_b` read in `Γ` moves to `Γ'` at `±Γ_b'` (RC-18): the reading context
    weakens with fewer ghosts, the dropped ones dead in `Γ'`, and the protection context moves
    within `ProtT`. -/
theorem SharedSubtypeGhostPol.transport_pm {Δ : TyVarCtx} {Γ Γ' Γ_b Γ_b' : LftCtx}
    {τ τ' : BC.Value} (hs : SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) τ τ')
    (hle : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx) (hd : GhostsDropDead Γ'.toLftCtx Γ.ghosts Γ'.ghosts)
    (hG : Γ'.ghosts ⊆ Γ.ghosts) (hp : ProtT Γ_b Γ_b' Γ.ghosts Γ'.ghosts) :
    SharedSubtypeGhostPol D Δ Γ' (.pm Γ_b') τ τ' :=
  hs.transport_pol hle (KillSub.of_le_dead hle hd) ⟨Γ_b', rfl, hp, hG⟩

/-- LLBC^α shared subtyping is preserved by weakening the reading context, for any relation `P`
    between the reading contexts that survives killing the same lifetime in both and moves the
    pins from the protection context `Γ_b` to `Γ_b'` (RC-10). -/
theorem SharedSubtypeVTP.mono_gen {Δ : TyVarCtx} {Γ_b Γ_b' : LftCtx}
    (P : LftCtx → LftCtx → Prop)
    (hPkill : ∀ {Γ Γ' : LftCtx} (α : Option Lifetime), BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx →
      P Γ Γ' → P (Γ.kill α) (Γ'.kill α))
    (hPpin : ∀ {Γ Γ' : LftCtx} {f : String} {τs : List BC.Value} {τ : BC.Value},
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx → BC.Ctx.Le Γ.killGhosts Γ'.killGhosts → P Γ Γ' →
      PinProt D Δ Γ Γ_b f τs τ true → PinProt D Δ Γ' Γ_b' f τs τ true)
    (hPview : ∀ {Γ Γ' : LftCtx} {τ τ' : BC.Value},
      BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx → BC.Ctx.Le Γ.killGhosts Γ'.killGhosts → P Γ Γ' →
      SharedSubtypeGhostPol D Δ Γ (.pm Γ_b) τ τ' → SharedSubtypeGhostPol D Δ Γ' (.pm Γ_b') τ τ')
    {Γ Γ' : LftCtx} {v : Value} {τ : BC.Value}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hg : BC.Ctx.Le Γ.killGhosts Γ'.killGhosts) (hP : P Γ Γ')
    (h : SharedSubtypeVTP Γ_b D Δ Γ v τ) :
    SharedSubtypeVTP Γ_b' D Δ Γ' v τ := by
  induction h generalizing Γ' with
  | lit hv hτ hs => exact .lit hv hτ (hs.mono hΓΓ' hg)
  | symbolicElim hv hτ hs ih => exact .symbolicElim hv hτ (ih hΓΓ' hg hP)
  | symbolicSubtype hv hτ hs ih => exact .symbolicSubtype hv hτ (ih hΓΓ' hg hP)
  | ifThenElseTrue hv hτ hs hc ih => exact .ifThenElseTrue hv hτ (ih hΓΓ' hg hP) (hc.mono hΓΓ' hg)
  | ifThenElseFalse hv hτ hc hs ih => exact .ifThenElseFalse hv hτ (hc.mono hΓΓ' hg) (ih hΓΓ' hg hP)
  | var hv hτ hcontains => exact .var hv hτ hcontains
  | fnPtr hv hτ hs => exact .fnPtr hv hτ (hPpin hΓΓ' hg hP hs)
  | tuple hv hτ hlen _ ih =>
      exact .tuple hv hτ hlen (fun i hi => ih i hi hΓΓ' hg hP)
  | mutBorrow hv hτ hα hcompat _ ih =>
      exact .mutBorrow hv hτ (hΓΓ'.lftLe hα) (hcompat.mono hΓΓ' hg) (ih hΓΓ' hg hP)
  | cyclicMutBorrow hv hτ hα hpromise hcurrent =>
      exact .cyclicMutBorrow hv hτ (hΓΓ'.lftLe hα)
        (hpromise.mono hΓΓ' hg) (hcurrent.mono hΓΓ' hg)
  | deadMutBorrow hv hτ hα hpromise hcurrent =>
      exact .deadMutBorrow hv hτ (hΓΓ'.lftLe hα)
        (hpromise.mono hΓΓ' hg) (hcurrent.mono hΓΓ' hg)
  | shrBorrow hv hτ hα hshared =>
      exact .shrBorrow hv hτ (hΓΓ'.lftLe hα) (hPview hΓΓ' hg hP hshared)
  | deadShrBorrow hv hτ hα hshared =>
      exact .deadShrBorrow hv hτ (hΓΓ'.lftLe hα)
        (hPview hΓΓ' hg hP hshared)
  | mutLoan hv hα hmem hshared =>
      exact .mutLoan hv (hΓΓ'.lftLe hα) hmem (hPview hΓΓ' hg hP hshared)
  | cyclicMutLoan hv hmem hshared =>
      exact .cyclicMutLoan hv hmem (hPview hΓΓ' hg hP hshared)
  | resLoan hv ha hb hp hi hmem hs ih =>
      exact .resLoan hv (hΓΓ'.lftLe ha) (hΓΓ'.lftLe hb) hp
        (ih hΓΓ' hg hP) hmem (hPview hΓΓ' hg hP hs)
  | resBorrow hv ha hb hmem hf hs =>
      exact .resBorrow hv (hΓΓ'.lftLe ha) (hΓΓ'.lftLe hb) hmem (hPview hΓΓ' hg hP hf)
        (hPview hΓΓ' hg hP hs)
  | cyclicResLoan hv hb hmem hs =>
      exact .cyclicResLoan hv (hΓΓ'.lftLe hb) hmem (hPview hΓΓ' hg hP hs)
  | cyclicResBorrow hv ht hb hmem hf hc =>
      exact .cyclicResBorrow hv ht (hΓΓ'.lftLe hb) hmem (hPview hΓΓ' hg hP hf) (hPview hΓΓ' hg hP hc)
  | activatedResLoan hv ht hd hp hc hi ih =>
      exact .activatedResLoan hv ht (hΓΓ'.lftDead hd) hp (hc.mono hΓΓ' hg) (ih hΓΓ' hg hP)
  | activatedResBorrow hv ht hi ih =>
      exact .activatedResBorrow hv ht (ih hΓΓ' hg hP)
  | activatedResLoanSkip hv hi ih => exact .activatedResLoanSkip hv (ih hΓΓ' hg hP)
  | activatedResBorrowSkip hv hi ih => exact .activatedResBorrowSkip hv (ih hΓΓ' hg hP)
  | virtualMutLoan hv hα hmem hshared =>
      exact .virtualMutLoan hv (hΓΓ'.lftLe hα) hmem (hPview hΓΓ' hg hP hshared)
  | fakeMutLoan hv hτ hα _ ih =>
      exact .fakeMutLoan hv hτ (hΓΓ'.lftLe hα) (ih hΓΓ' hg hP)
  | virtualMutLoanSkip hv _ ih =>
      exact .virtualMutLoanSkip hv (ih hΓΓ' hg hP)
  | fakeMutLoanSkip hv _ ih =>
      exact .fakeMutLoanSkip hv (ih hΓΓ' hg hP)
  | shrLoan hv hτ _ ih =>
      exact .shrLoan hv hτ (ih hΓΓ' hg hP)
  | box hv hτ _ ih => exact .box hv hτ (ih hΓΓ' hg hP)
  | botBot hv hτ hcompat => exact .botBot hv hτ hcompat
  | botEnter hv _ ih => exact .botEnter hv (ih hΓΓ' hg hP)
  | bot hτ hcompat => exact .bot hτ hcompat
  | shrLoanLeft hv _ ih => exact .shrLoanLeft hv (ih hΓΓ' hg hP)
  | mutLoanRight hτ _ ih =>
      exact .mutLoanRight hτ (ih (by
        rw [LftCtx.toLftCtx_kill, LftCtx.toLftCtx_kill]
        exact hΓΓ'.kill _) (LftCtx.killGhosts_kill_mono hg _) (hPkill _ hΓΓ' hP))
  | shrLoanRight hτ _ ih =>
      exact .shrLoanRight hτ (ih hΓΓ' hg hP)
  | resLoanDeadRight hτ hdead hpc hcf hinner ih =>
      exact .resLoanDeadRight hτ (hΓΓ'.lftDead hdead) hpc hcf (ih hΓΓ' hg hP)
  | resBorrowRight hτ hinner ih =>
      exact .resBorrowRight hτ (ih hΓΓ' hg hP)
  | adt hv hτ hd hlenα hlenτ hcompat hm hfield hlen _ ih =>
      exact .adt hv hτ hd hlenα hlenτ hcompat hm hfield hlen
        (fun k hk hk' => ih k hk hk' hΓΓ' hg hP)
  | cons hv hτ hlenτ hcompat hlen _ ih =>
      exact .cons hv hτ hlenτ hcompat hlen (fun k hk => ih k hk hΓΓ' hg hP)

/-- LLBC^α shared subtyping is preserved by context weakening under O1 (`TransSub`), keeping the
    ghosts: the pins of the killed reading contexts stay protected (`ProtT.of_transSub_sub`). -/
theorem SharedSubtypeVT.mono (hD : D.WellFormed) {Δ : TyVarCtx} {Γ Γ' : LftCtx} {v : Value} {τ : BC.Value}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hg : BC.Ctx.Le Γ.killGhosts Γ'.killGhosts)
    (hO1 : TransSub Γ.toLftCtx Γ'.toLftCtx Γ.ghosts Γ'.ghosts) (hgh : Γ.ghosts ⊆ Γ'.ghosts)
    (h : SharedSubtypeVT D Δ Γ v τ) (hA : AnchorT Γ Γ' := by anchorT_tac) :
    SharedSubtypeVT D Δ Γ' v τ :=
  SharedSubtypeVTP.mono_gen (fun X X' => X'.ghosts ⊆ Γ'.ghosts ∧ X'.ghosts ⊆ X.ghosts ∧
      GhostsDropDead X'.toLftCtx X.ghosts X'.ghosts)
    (fun α hle hP => ⟨(LftCtx.ghosts_kill_sub _ α).trans hP.1,
      LftCtx.ghosts_kill_anti hle hP.2.1 α, hP.2.2.kill α⟩)
    (fun hle _ hP hpin => PinProt.mono hD hle hP.2.2 (ProtT.of_transSub_sub hΓΓ' hO1 hP.1 hA)
      hP.2.1 hg hgh (fun h => nomatch h) hpin)
    (fun hle _ hP hs => hs.transport_pm hle hP.2.2 hP.2.1 (ProtT.of_transSub_sub hΓΓ' hO1 hP.1 hA))
    hΓΓ' hg ⟨subset_rfl, hO1.1, GhostsDropDead.of_sub hgh⟩ h

/-- **Reading a shared view in a weaker context with fewer ghosts** (RC-10), the protection
    context fixed: the move of the payload of `SharedSubtype-MutableLoan-Right` into
    `kill(Γ, α^?)`. -/
theorem SharedSubtypeVTP.mono_read (hD : D.WellFormed) {Δ : TyVarCtx} {Γ_b Γ Γ' : LftCtx} {v : Value}
    {τ : BC.Value} (hΓΓ' : BC.Ctx.Le Γ Γ') (hg : BC.Ctx.Le Γ.killGhosts Γ'.killGhosts)
    (hG : Γ'.ghosts ⊆ Γ.ghosts) (h : SharedSubtypeVTP Γ_b D Δ Γ v τ)
    (hd : GhostsDropDead Γ'.toLftCtx Γ.ghosts Γ'.ghosts := by dropDead_tac) :
    SharedSubtypeVTP Γ_b D Δ Γ' v τ :=
  SharedSubtypeVTP.mono_gen (fun X X' => X'.ghosts ⊆ X.ghosts ∧
      GhostsDropDead X'.toLftCtx X.ghosts X'.ghosts)
    (fun α hle hP => ⟨LftCtx.ghosts_kill_anti hle hP.1 α, hP.2.kill α⟩)
    (fun hle _ hP hpin => PinProt.mono hD hle hP.2 ProtT.refl_sub hP.1
      (BC.Ctx.Le.refl _) subset_rfl (fun h => nomatch h) hpin)
    (fun hle _ hP hs => hs.transport_pm hle hP.2 hP.1 ProtT.refl_sub)
    hΓΓ' hg ⟨hG, hd⟩ h

/-- `SharedSubtypeVTP.mono_read` into `kill(Γ, α^?)`. -/
theorem SharedSubtypeVTP.kill (hD : D.WellFormed) {Δ : TyVarCtx} {Γ_b Γ : LftCtx} {v : Value}
    {τ : BC.Value} (α : Option Lifetime) (h : SharedSubtypeVTP Γ_b D Δ Γ v τ) :
    SharedSubtypeVTP Γ_b D Δ (Γ.kill α) v τ :=
  SharedSubtypeVTP.mono_read hD (by rw [LftCtx.toLftCtx_kill]; exact BC.Ctx.Le.kill_self _ α)
    (LftCtx.killGhosts_le_kill _ _) (LftCtx.ghosts_kill_sub _ α) h
    (GhostsDropDead.kill_self Γ α)

/-- **Moving the protection context of a shared view under O1** (RC-10): the reading context
    weakens from `Γ` to `Γ'` with fewer ghosts, and the protection context moves from `Γ_b` to
    `Γ_b'` under O1 (`TransSub` for a set `G` of ghosts covering those of `Γ'`), keeping the ghosts
    of `Γ_b`: every pin moves by `PinProt.mono` (`ProtT.of_transSub_sub`). -/
theorem SharedSubtypeVTP.mono_base (hD : D.WellFormed) {Δ : TyVarCtx} {Γ_b Γ_b' Γ Γ' : LftCtx} {v : Value}
    {τ : BC.Value} {G : Finset BC.Lifetime}
    (hΓΓ' : BC.Ctx.Le Γ Γ') (hg : BC.Ctx.Le Γ.killGhosts Γ'.killGhosts)
    (hG : Γ'.ghosts ⊆ Γ.ghosts) (hGG : Γ'.ghosts ⊆ G)
    (hb : BC.Ctx.Le Γ_b Γ_b') (hbg : BC.Ctx.Le Γ_b.killGhosts Γ_b'.killGhosts)
    (hO1 : TransSub Γ_b.toLftCtx Γ_b'.toLftCtx G G) (hgh : Γ_b.ghosts ⊆ Γ_b'.ghosts)
    (h : SharedSubtypeVTP Γ_b D Δ Γ v τ) (hA : AnchorT Γ_b Γ_b' := by anchorT_tac)
    (hd : GhostsDropDead Γ'.toLftCtx Γ.ghosts Γ'.ghosts := by dropDead_tac) :
    SharedSubtypeVTP Γ_b' D Δ Γ' v τ :=
  SharedSubtypeVTP.mono_gen (fun X X' => X'.ghosts ⊆ X.ghosts ∧ X'.ghosts ⊆ G ∧
      GhostsDropDead X'.toLftCtx X.ghosts X'.ghosts)
    (fun α hle hP => ⟨LftCtx.ghosts_kill_anti hle hP.1 α,
      (LftCtx.ghosts_kill_sub _ α).trans hP.2.1, hP.2.2.kill α⟩)
    (fun hle _ hP hpin => PinProt.mono hD hle hP.2.2 (ProtT.of_transSub_sub hb hO1 hP.2.1 hA)
      hP.1 hbg hgh (fun h => nomatch h) hpin)
    (fun hle _ hP hs => hs.transport_pm hle hP.2.2 hP.1 (ProtT.of_transSub_sub hb hO1 hP.2.1 hA))
    hΓΓ' hg ⟨hG, hGG, hd⟩ h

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
    (motive_2 := fun _ _ _ _ _ _ => True)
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
    intro Γ _ Λ v v' ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c v_c v'_c
      hv hv' hα hpromise hcur hinner htype ih h
    subst v
    subst v'
    exact ih h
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
    rename_i hv hv' _ _ _ _ _ hlen _ _ ih h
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

theorem deadMutBorrow_wf_inv {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Α : BC.LftSet}
    {allowDead : Bool}
    {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value}
    (h : (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c).WellFormed D Δ Γ Α allowDead) :
    BC.Compat D τ_p τ_c ∧ BC.Value.WellFormedL D Δ.toBC τ_p ∧
      BC.Value.WellFormedL D Δ.toBC τ_c :=
  ⟨h.1, h.2.2.1.toL, h.2.2.2.1.toL⟩

theorem deadShrBorrow_wf_inv {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Α : BC.LftSet}
    {allowDead : Bool}
    {α : Option Lifetime} {τ_b_0 τ_b : BC.Value}
    (h : (Value.deadShrBorrow α τ_b_0 τ_b).WellFormed D Δ Γ Α allowDead) :
    BC.Value.WellFormedL D Δ.toBC τ_b :=
  h.2.1.toL

theorem bot_wf_inv {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Α : BC.LftSet}
    {allowDead : Bool} {τ₀ : BC.Value} {v? : Option Value}
    (h : (Value.bot v? τ₀).WellFormed D Δ Γ Α allowDead) :
    BC.Value.WellFormedL D Δ.toBC τ₀ := by
  cases v? with
  | none => exact (show BC.Value.WellFormed D Δ.toBC τ₀ from h).toL
  | some _ => exact (h.2.2.2).toL


/-- Every stored future view of a well-formed concrete mutable loan is a well
    formed BC type. -/
theorem mutLoan_wf_view {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Α : BC.LftSet} {vis : Bool}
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
theorem cyclicMutLoan_wf_view {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Α : BC.LftSet}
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
theorem virtualMutLoan_wf_view {Δ : TyVarCtx} {Γ : LLBCA.LftCtx} {Α : BC.LftSet}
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
            obtain ⟨_, _, _, _, _, _, _, _, _, _, hvis, hwfτ, _⟩ := hwf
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
    {Γ : BC.LftCtx} {τ_f : BC.Value} {τs : List BC.Value}
    (hbase : BCValueAllFrozenDeep Γ τ_f)
    (hrest : ∀ τ ∈ τs, BCValueAllFrozenDeep Γ τ) :
    BCValueAllFrozenDeep Γ (latestFuture τ_f τs) := by
  induction τs generalizing τ_f with
  | nil => exact hbase
  | cons τ τs ih =>
      exact ih (hrest τ (by simp))
        (fun τ' hmem => hrest τ' (by simp [hmem]))

theorem Value.Frozen.toBCDeep {Γ : BC.LftCtx} {v : Value}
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
