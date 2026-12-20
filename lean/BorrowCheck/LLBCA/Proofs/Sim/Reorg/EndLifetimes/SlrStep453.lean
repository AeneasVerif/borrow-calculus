module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.WrapV

/-!
# SLR-DEMOTE: the step relation (round m453B)

`reports/bc3-wI-m448.md` (crate RLS, SLR-DEMOTE), `reports/bc3-wC-m450.md` (ADOPT CORRECTED: a
sibling of WRAP-V's field arm `Env.ExitWrapVStepFld_m350B`, with the (CF) frame clause, `ResKept`
and a `≤` measure), `reports/bc3-wB-m453.md`.

Inside the field `k` of a folded value read at a folded spine `Q` of a CURRENT-frame named binding,
the live reservation `u = RL(true, ℓ, a₀, a, τ_p, v_c, vis, b₀, b, τ_f, τ⃗)` read at a loan spine
`P` of the field is rewritten into `SL(true, ℓn, γ, RL(false, ℓ, a₀, ∅, τ_p, v'_c, vis, b₀, b, τ_f,
τ⃗))`: a FRESH VISIBLE shared loan `ℓn` of lifetime `γ` is materialized above the reservation
(LLBCα Subtype-SharedLoan-Right), which puts `γ` into the index of the current; the shared loans of
the current covered by `γ` are hidden (`Value.Hides_m453B`, one Subtype-SharedLoan with
`vis' = false` per loan, each at a loan spine of the current); the reservation is settled
(Subtype-ReservedLoan with `res' = false`). One LLBCα subtyping of the node, a Reorg-Subtype of the
binding (`Env.foldFieldRewrite_reorg_at_m109C`, in `SlrDemote453.lean`); the walk measure's
`rlTrueCount` drops by one. Like WRAP-V's field arm the step INSERTS a node (every position below
`u` moves one `.loan` down), so it is a terminal outcome of the walk, not a cascade kind
(m450C cp. 2: `Env.CascadePos` is false across it). Proof-side; no rule or invariant changes.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only (round m453B): **one hide of SLR-DEMOTE's current**: a visible shared loan at a
    loan spine `S` of the value, below no mutable borrow, is hidden (its child kept). The mutable
    borrows of the value are kept as they are (no hide inside their contents). -/
def Value.HideOne_m453B (c c' : Value) : Prop :=
  ∃ (S : PathElems) (ℓ : LoanId) (β : Option Lifetime) (w : Value),
    c.LoanSpineAlong false S ∧
    (∀ (S₁ S₂ : PathElems) (ℓ' : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (u : Value), S = S₁ ++ .deref :: S₂ →
        ¬ Read c S₁ (.mutBorrow ℓ' α₀ α τ_p_0 τ_p u)) ∧
    Read c S (.shrLoan true ℓ β w) ∧ Write c S (.shrLoan false ℓ β w) c'

/-- Proof-only (round m453B): **the hides of SLR-DEMOTE's current**: a finite sequence of
    `Value.HideOne_m453B`. -/
abbrev Value.Hides_m453B : Value → Value → Prop := Relation.ReflTransGen Value.HideOne_m453B

/-- Proof-only (round m453B): **SLR-DEMOTE** (`reports/bc3-wI-m448.md` cp. 2–3, as corrected by
    `reports/bc3-wC-m450.md` cp. 4), the sibling of WRAP-V's fold-field arm
    (`Env.ExitWrapVStepFld_m350B`, same geometry: one node inserted). In the named binding `i` of the
    CURRENT frame, inside the field `k` of the folded value read at the folded spine `Q`, the live
    reservation at the loan spine `P` of the field is rewritten into
    `SL(true, ℓn, γ, RL(false, ℓ, a₀, ∅, τ_p, v'_c, vis, b₀, b, τ_f, τ⃗))`, with `ℓn` fresh, `v'_c`
    the current with covered visible shared loans hidden (`Value.Hides_m453B`; the LLBCα subtyping
    of the current at the ENLARGED filtered index `filterLe a₀ (insert γ Α)`), `v'_c` forgettable
    inside and BC-below the promise at `∅` (the settled loan's well-formedness), the future
    sequence at the enlarged index, the new node well formed and valid at the node's index, the
    anchors kept, the new field re-checked against the fold's field type, and (CF) at the write
    position (`Env.CrossNonSubj_m230I`: no subject of the walk strictly above it). -/
def Env.ExitWrapVStepSlr_m453B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ω Ω' : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (ℓn ℓ : LoanId) (a₀ b₀ : Lifetime) (a b γ : Option Lifetime)
    (τ_p τ_f : BC.Ty) (τs_f : List BC.Ty) (v_c v'_c : Value) (vis : Bool) (f' : Value),
    Ω.bindings[i]? = some (.named x, root) ∧ i < Ω.curFrame.bindings.length ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    vs[k].LoanSpineAlong false P ∧
    Read vs[k] P (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f) ∧
    Write vs[k] P (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)) f' ∧
    ℓn ∉ Ω.loanSet ∧ ℓn ∉ (Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).loanSet ∧
    Value.Hides_m453B v_c v'_c ∧
    Subtype D Δ (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) (some a₀)
      (insert γ (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P)))
      (insert ℓ (insert ℓn Ω.loanSet)) v_c v'_c ∧
    subtypeSequence D Δ (Env.hctx Γ Ω)
      (insert γ (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P))
      τ_f τs_f ∧
    Forgettable D Δ (Env.hctx Γ Ω) ∅ true v'_c ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v'_c.toBC τ_p ∧
    (vis = false → BC.LftDead (Env.hctx Γ Ω) b) ∧
    (Value.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)).WellFormed D Δ
      (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
    (Value.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)).AllValidLifetimes
      (Env.hctx Γ Ω) ∧
    ((∀ Γa : BC.LftCtx, (Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).AnchorsDead Γa) →
      ∀ {Γa : BC.LftCtx},
      ((Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).AnchorsDead Γa →
        (Value.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)).AnchorsDead
          Γa) ∧
      ((Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).AnchorsContained Γa →
        (Value.shrLoan true ℓn γ
          (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)).AnchorsContained Γa)) ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .field k :: P⟩ ∧
    Ω' = Ω.update i out

/-! ### The hides -/

/-- One hide keeps the `RL(true)` count. -/
theorem Value.HideOne_m453B.rlTrueCount_eq {c c' : Value} (h : Value.HideOne_m453B c c') :
    c'.rlTrueCount = c.rlTrueCount := by
  obtain ⟨S, ℓ, β, w, -, -, hr, hw⟩ := h
  have := Write.rlTrueCount_add hw hr
  simp only [Value.rlTrueCount] at this
  omega

/-- **Read-back through one hide**: a node of the target is the source's node at the same path,
    with the hide inside it (or none). -/
theorem Value.HideOne_m453B.read_back {c c' : Value} (h : Value.HideOne_m453B c c')
    {R : PathElems} {y' : Value} (hr : Read c' R y') :
    ∃ y, Read c R y ∧ Value.Hides_m453B y y' := by
  obtain ⟨S, ℓ, β, w, hS, hnm, hrS, hw⟩ := h
  rcases Write.read_cases hw hr with ⟨-, hrc⟩ | ⟨S', rfl, hn⟩ | ⟨S', rfl, hne, old, hold, hwo⟩
  · exact ⟨y', hrc, .refl⟩
  · cases S' with
    | nil =>
        obtain rfl := Read.det hn (.base rfl rfl)
        simp only [List.append_nil] at hrS ⊢
        refine ⟨_, hrS, .single ⟨[], ℓ, β, w, trivial, fun S₁ S₂ _ _ _ _ _ _ he => ?_,
          .base rfl rfl, .base rfl rfl⟩⟩
        cases S₁ with
        | nil => simp at he
        | cons _ _ => simp at he
    | cons e S'' =>
        obtain ⟨d, hd, hdS⟩ := Read.cons_iff.mp hn
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hd
            subst hd
            exact ⟨y', hrS.append (Read.cons_iff.mpr ⟨_, rfl, hdS⟩), .refl⟩
        | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd
  · obtain ⟨m, hm, hmS⟩ := Read.split hrS
    obtain rfl := Read.det hm hold
    refine ⟨m, hold, .single ⟨S', ℓ, β, w, Value.LoanSpineAlong.read_suffix R hS hold,
      fun S₁ S₂ ℓ' α₀ α τ_p_0 τ_p u he hr₁ => ?_, hmS, hwo⟩⟩
    exact hnm (R ++ S₁) S₂ ℓ' α₀ α τ_p_0 τ_p u (by rw [he, List.append_assoc]) (hold.append hr₁)

/-- **Read-back through the hides.** -/
theorem Value.Hides_m453B.read_back {c c' : Value} (h : Value.Hides_m453B c c') :
    ∀ {R : PathElems} {y' : Value}, Read c' R y' → ∃ y, Read c R y ∧ Value.Hides_m453B y y' := by
  induction h with
  | refl => exact fun hr => ⟨_, hr, .refl⟩
  | tail _ h₁ ih =>
      intro R y' hr
      obtain ⟨y₁, hr₁, hh₁⟩ := h₁.read_back hr
      obtain ⟨y, hr₀, hh₀⟩ := ih hr₁
      exact ⟨y, hr₀, hh₀.trans hh₁⟩

/-- **The hides leave a node alone** when no loan spine leaves it, it is no visible shared loan,
    or it is a mutable borrow (no hide below a mutable borrow). -/
theorem Value.HideOne_m453B.eq_of_inert {c c' : Value} (h : Value.HideOne_m453B c c')
    (hin : (∀ ℓ β w, c ≠ .shrLoan true ℓ β w) ∧
      ((∀ e S, ¬ c.LoanSpineAlong false (e :: S)) ∨
        ∃ ℓ α₀ α τ_p_0 τ_p u, c = .mutBorrow ℓ α₀ α τ_p_0 τ_p u)) : c' = c := by
  exfalso
  obtain ⟨S, ℓ, β, w, hS, hnm, hrS, -⟩ := h
  cases S with
  | nil => exact hin.1 ℓ β w (Read.det (.base rfl rfl) hrS)
  | cons e S =>
      rcases hin.2 with hno | ⟨ℓ', α₀, α, τ_p_0, τ_p, u, rfl⟩
      · exact hno e S hS
      · cases e with
        | deref => exact hnm [] S ℓ' α₀ α τ_p_0 τ_p u rfl (.base rfl rfl)
        | var | loan | cycle | bot | field | ifThenElse => simp [Value.LoanSpineAlong] at hS

/-- `Value.HideOne_m453B.eq_of_inert` along the hides. -/
theorem Value.Hides_m453B.eq_of_inert {c c' : Value} (h : Value.Hides_m453B c c')
    (hin : (∀ ℓ β w, c ≠ .shrLoan true ℓ β w) ∧
      ((∀ e S, ¬ c.LoanSpineAlong false (e :: S)) ∨
        ∃ ℓ α₀ α τ_p_0 τ_p u, c = .mutBorrow ℓ α₀ α τ_p_0 τ_p u)) : c' = c := by
  induction h with
  | refl => rfl
  | tail _ h₁ ih =>
      subst ih
      exact h₁.eq_of_inert hin

/-- A mutable borrow is left alone by the hides. -/
theorem Value.Hides_m453B.mutBorrow_eq {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {u y' : Value} (h : Value.Hides_m453B (.mutBorrow ℓ α₀ α τ_p_0 τ_p u) y') :
    y' = .mutBorrow ℓ α₀ α τ_p_0 τ_p u :=
  h.eq_of_inert ⟨(fun _ _ _ he => by cases he), .inr ⟨_, _, _, _, _, _, rfl⟩⟩

/-- No hide writes a mutable borrow (the hide is below no mutable borrow). -/
theorem Value.HideOne_m453B.not_mutBorrow {c : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {u : Value}
    (h : Value.HideOne_m453B c (.mutBorrow ℓ α₀ α τ_p_0 τ_p u)) : False := by
  obtain ⟨S, ℓ', β, w, -, hnm, -, hw⟩ := h
  cases S with
  | nil => cases Read.det hw.readback (.base rfl rfl)
  | cons e S =>
      obtain ⟨w₀, rfl, -, rfl⟩ := Write.cons_inv_mutBorrow hw
      exact hnm [] S _ _ _ _ _ _ rfl (.base rfl rfl)

/-- A node the hides turn into a mutable borrow is that mutable borrow. -/
theorem Value.Hides_m453B.eq_of_mutBorrow {y : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {u : Value}
    (h : Value.Hides_m453B y (.mutBorrow ℓ α₀ α τ_p_0 τ_p u)) :
    y = .mutBorrow ℓ α₀ α τ_p_0 τ_p u := by
  rcases Relation.ReflTransGen.cases_tail h with he | ⟨b, -, hb⟩
  · exact he.symm
  · exact hb.not_mutBorrow.elim

/-- A mutable borrow of the hidden value is a mutable borrow of the source, at the same path, with
    the same content. -/
theorem Value.Hides_m453B.mutBorrow_back {c c' : Value} (h : Value.Hides_m453B c c')
    {R : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {u : Value} (hr : Read c' R (.mutBorrow ℓ α₀ α τ_p_0 τ_p u)) :
    Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p u) := by
  obtain ⟨y, hy, hh⟩ := h.read_back hr
  rwa [hh.eq_of_mutBorrow] at hy

/-- **Forward reads through one hide**: a node of the source is, at the same path, a node of the
    target with the hide inside it (or none). -/
theorem Value.HideOne_m453B.read_fwd {c c' : Value} (h : Value.HideOne_m453B c c')
    {R : PathElems} {y : Value} (hr : Read c R y) :
    ∃ y', Read c' R y' ∧ Value.Hides_m453B y y' := by
  obtain ⟨S, ℓ, β, w, hS, hnm, hrS, hw⟩ := h
  by_cases h1 : S <+: R
  · obtain ⟨R₂, rfl⟩ := h1
    obtain ⟨m, hm, hmR⟩ := Read.split hr
    obtain rfl := Read.det hm hrS
    cases R₂ with
    | nil =>
        obtain rfl := Read.det hmR (.base rfl rfl)
        refine ⟨_, by simpa using hw.readback, .single ⟨[], ℓ, β, w, trivial,
          fun S₁ S₂ _ _ _ _ _ _ he => ?_, .base rfl rfl, .base rfl rfl⟩⟩
        cases S₁ with
        | nil => simp at he
        | cons _ _ => simp at he
    | cons e R₃ =>
        obtain ⟨d, hd, hdR⟩ := Read.cons_iff.mp hmR
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hd
            subst hd
            exact ⟨y, hw.readback.append (Read.cons_iff.mpr ⟨_, rfl, hdR⟩), .refl⟩
        | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd
  · by_cases h2 : R <+: S
    · obtain ⟨S₂, rfl⟩ := h2
      obtain ⟨old, new, hold, hwo, hwR⟩ := Write.split hw
      obtain rfl := Read.det hold hr
      obtain ⟨m, hm, hmS⟩ := Read.split hrS
      obtain rfl := Read.det hm hold
      refine ⟨new, hwR.readback, .single ⟨S₂, ℓ, β, w,
        Value.LoanSpineAlong.read_suffix R hS hold,
        fun S₁ S₃ ℓ' α₀ α τ_p_0 τ_p u he hr₁ => ?_, hmS, hwo⟩⟩
      exact hnm (R ++ S₁) S₃ ℓ' α₀ α τ_p_0 τ_p u (by rw [he, List.append_assoc]) (hold.append hr₁)
    · exact ⟨y, (Write.read_disjoint_value hw ⟨h1, h2⟩).mpr hr, .refl⟩

/-- **Forward reads through the hides.** -/
theorem Value.Hides_m453B.read_fwd {c c' : Value} (h : Value.Hides_m453B c c') :
    ∀ {R : PathElems} {y : Value}, Read c R y → ∃ y', Read c' R y' ∧ Value.Hides_m453B y y' := by
  induction h with
  | refl => exact fun hr => ⟨_, hr, .refl⟩
  | tail _ h₁ ih =>
      intro R y hr
      obtain ⟨y₁, hr₁, hh₁⟩ := ih hr
      obtain ⟨y', hr', hh'⟩ := h₁.read_fwd hr₁
      exact ⟨y', hr', hh₁.trans hh'⟩

/-- A folded value is left alone by the hides (no loan spine enters it). -/
theorem Value.Hides_m453B.fold_eq {T : String} {n : Nat} {h : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {y' : Value} (hh : Value.Hides_m453B (.adt T n false h τs vs ηs ζ φ) y') :
    y' = .adt T n false h τs vs ηs ζ φ :=
  hh.eq_of_inert ⟨(fun _ _ _ he => by cases he),
    .inl fun e S hS => by simp [Value.LoanSpineAlong] at hS⟩

/-- No activated reserved loan is on a loan spine of the walk (`act = false`). -/
theorem Value.LoanSpineAlong.not_arl_m453B {a β : Option Lifetime} {τ_p₁ τ_c₁ τ_f : BC.Ty}
    {c : Value} (e : PathElem) (S : PathElems) :
    ¬ (Value.activatedResLoan a τ_p₁ τ_c₁ β τ_f c).LoanSpineAlong false (e :: S) := by
  cases e with
  | loan => simp [Value.LoanSpineAlong]
  | var | deref | cycle | bot | field | ifThenElse => simp [Value.LoanSpineAlong]

/-- A hide writes no folded value header: an ADT of the target is an ADT of the source with the
    same header. -/
theorem Value.HideOne_m453B.adt_back {c : Value} {T : String} {n : Nat} {cons : Bool}
    {hdr : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} (h : Value.HideOne_m453B c (.adt T n cons hdr τs vs ηs ζ φ)) :
    ∃ vs₀, c = .adt T n cons hdr τs vs₀ ηs ζ φ := by
  obtain ⟨S, ℓ', β, w, -, -, -, hw⟩ := h
  cases S with
  | nil => cases Read.det hw.readback (.base rfl rfl)
  | cons e S => exact hw.adt_target_inv (List.cons_ne_nil _ _)

/-- `Value.HideOne_m453B.adt_back` along the hides. -/
theorem Value.Hides_m453B.adt_back {c c' : Value} (h : Value.Hides_m453B c c') :
    ∀ {T : String} {n : Nat} {cons : Bool} {hdr : Option AdtHeader} {τs : List BC.Ty}
      {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool},
      c' = .adt T n cons hdr τs vs ηs ζ φ → ∃ vs₀, c = .adt T n cons hdr τs vs₀ ηs ζ φ := by
  induction h with
  | refl => exact fun he => ⟨_, he⟩
  | tail _ h₁ ih =>
      intro T n cons hdr τs vs ηs ζ φ he
      subst he
      obtain ⟨vs₁, rfl⟩ := h₁.adt_back
      exact ih rfl

/-- A hide writes no pinned borrow. -/
theorem Value.HideOne_m453B.not_pinned {c : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {β : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Ty} {u : Value}
    (h : Value.HideOne_m453B c (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u)) : False := by
  obtain ⟨S, ℓ', β', w, hS, -, -, hw⟩ := h
  cases S with
  | nil => cases Read.det hw.readback (.base rfl rfl)
  | cons e S =>
      obtain ⟨u₀, rfl, -, rfl⟩ := Write.cons_inv_pinnedMutBorrow hw
      simp [Value.LoanSpineAlong] at hS

/-- A hide writes no variable payload. -/
theorem Value.HideOne_m453B.not_var {c : Value} {name : String} {u : Value}
    (h : Value.HideOne_m453B c (.var name u)) : False := by
  obtain ⟨S, ℓ', β', w, hS, -, -, hw⟩ := h
  cases S with
  | nil => cases Read.det hw.readback (.base rfl rfl)
  | cons e S =>
      obtain rfl := Write.var_head hw
      simp [Value.LoanSpineAlong] at hS

/-- A hide writes no activated reserved loan. -/
theorem Value.HideOne_m453B.not_arl {c : Value} {a β : Option Lifetime} {τ_p₁ τ_c₁ τ_f : BC.Ty}
    {u : Value} (h : Value.HideOne_m453B c (.activatedResLoan a τ_p₁ τ_c₁ β τ_f u)) : False := by
  obtain ⟨S, ℓ', β', w, hS, -, -, hw⟩ := h
  cases S with
  | nil => cases Read.det hw.readback (.base rfl rfl)
  | cons e S =>
      obtain ⟨u₀, rfl⟩ := Write.cons_inv_activatedResLoan hw
      exact Value.LoanSpineAlong.not_arl_m453B e S hS

/-- A node the hides turn into a pinned borrow, a variable payload or an activated reserved loan
    is that node. -/
theorem Value.Hides_m453B.eq_of_target {y y' : Value} (h : Value.Hides_m453B y y')
    (hno : ∀ c, Value.HideOne_m453B c y' → False) : y = y' := by
  rcases Relation.ReflTransGen.cases_tail h with he | ⟨b, -, hb⟩
  · exact he.symm
  · exact (hno b hb).elim

/-- One hide keeps the settled loans. -/
theorem Value.HideOne_m453B.resKept {c c' : Value} (h : Value.HideOne_m453B c c') :
    c.ResKept c' := by
  obtain ⟨S, ℓ, β, w, -, -, hr, hw⟩ := h
  exact Write.resKept_of_kept hw hr fun r hr' => by simpa [Value.resFalseLoans] using hr'

/-- The hides keep the settled loans. -/
theorem Value.Hides_m453B.resKept {c c' : Value} (h : Value.Hides_m453B c c') :
    c.ResKept c' := by
  induction h with
  | refl => exact fun _ h => h
  | tail _ h₁ ih => exact ih.trans h₁.resKept

/-! ### The written node of SLR-DEMOTE -/

/-- **Reads in SLR-DEMOTE's written node**: the node itself, the settled loan below it, or, one
    `loan` further down, a node of the overwritten reservation's current, with hides inside it. -/
theorem Value.slr_read_back_m453B {ℓn ℓ : LoanId} {a₀ b₀ : Lifetime} {a b γ : Option Lifetime}
    {τ_p τ_f : BC.Ty} {τs_f : List BC.Ty} {v_c v'_c : Value} {vis : Bool}
    (hh : Value.Hides_m453B v_c v'_c) {R : PathElems} {y' : Value}
    (hr : Read (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)) R y') :
    (R = [] ∧ y' = .shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)) ∨
    (R = [.loan] ∧ y' = .resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f) ∨
    ∃ R', R = .loan :: .loan :: R' ∧ ∃ y,
      Read (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f) (.loan :: R') y ∧
        Value.Hides_m453B y y' := by
  cases R with
  | nil => exact .inl ⟨rfl, Read.det hr (.base rfl rfl)⟩
  | cons e R₁ =>
      obtain ⟨d, hd, hdR⟩ := Read.cons_iff.mp hr
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hd
          subst hd
          cases R₁ with
          | nil => exact .inr (.inl ⟨rfl, Read.det hdR (.base rfl rfl)⟩)
          | cons e₂ R' =>
              obtain ⟨d₂, hd₂, hd₂R⟩ := Read.cons_iff.mp hdR
              cases e₂ with
              | loan =>
                  simp only [Value.childAt, Option.some.injEq] at hd₂
                  subst hd₂
                  obtain ⟨y, hy, hhy⟩ := hh.read_back hd₂R
                  exact .inr (.inr ⟨R', rfl, y, Read.cons_iff.mpr ⟨v_c, rfl, hy⟩, hhy⟩)
              | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd₂
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd

/-- **A mutable borrow across SLR-DEMOTE's write** (the twin of `EnvWrite.insertVml_back`): below
    the written node, the source's borrow one `loan` up (same content: no hide is below a borrow),
    or at a position not strictly below `π`, where the source has a mutable borrow with the same
    signature whose content is the same or, for a borrow crossed by `π`, has the node written below
    it. -/
theorem EnvWrite.insertSlr_back_m453B {E E' : Env} {π : Path} {ℓn ℓ : LoanId} {a₀ b₀ : Lifetime}
    {a b γ : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_f : List BC.Ty} {v_c v'_c : Value}
    {vis : Bool} (hh : Value.Hides_m453B v_c v'_c)
    (hr : EnvRead E π (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f))
    (hw : EnvWrite E π (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f))
      E')
    {q : Path} {ℓ' : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p' : BC.Ty}
    {w' : Value} (hx : EnvRead E' q (.mutBorrow ℓ' α₀ α τ_p_0 τ_p' w')) :
    (∃ R', q = π ++ (PathElem.loan :: PathElem.loan :: R') ∧
      EnvRead E (π ++ (PathElem.loan :: R')) (.mutBorrow ℓ' α₀ α τ_p_0 τ_p' w')) ∨
    ((∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S)) ∧
      ∃ w, EnvRead E q (.mutBorrow ℓ' α₀ α τ_p_0 τ_p' w) ∧
      (w' = w ∨ ∃ P₂, π = q ++ (PathElem.deref :: P₂) ∧
        Write w P₂ (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f))
          w')) := by
  rcases EnvWrite.read_cases hw hx with ⟨hd, hrE⟩ | ⟨S, rfl, hS⟩ | ⟨S, hπ, hne, old, hold, hwo⟩
  · refine .inr ⟨fun e S hq => hd.1 ?_, w', hrE, .inl rfl⟩
    subst hq
    exact ⟨rfl, List.prefix_append _ _⟩
  · rcases Value.slr_read_back_m453B hh hS with ⟨-, he⟩ | ⟨-, he⟩ | ⟨R', rfl, y, hy, hhy⟩
    · cases he
    · cases he
    · obtain rfl := hhy.eq_of_mutBorrow
      refine .inl ⟨R', rfl, ?_⟩
      obtain ⟨p, P⟩ := π
      exact EnvRead.append hr hy
  · subst hπ
    refine .inr ⟨fun e S' hq => ?_, ?_⟩
    · have := congrArg (fun π : Path => π.projs.length) hq
      change q.projs.length = (q.projs ++ S ++ e :: S').length at this
      simp only [List.length_append, List.length_cons] at this
      omega
    · cases S with
      | nil => exact absurd rfl hne
      | cons e S =>
          cases hwo with
          | derefMutBorrow hv hp hout hw' =>
              cases hv
              cases hout
              simp only [List.cons.injEq] at hp
              obtain ⟨rfl, rfl⟩ := hp
              exact ⟨_, hold, .inr ⟨S, rfl, hw'⟩⟩
          | base hp _ => cases hp
          | bot hv | var hv | derefBox hv | pinnedMutBorrow hv | cyclicMutBorrow hv
          | deadMutBorrow hv | deadShrBorrow hv
          | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | activatedResBorrow hv | resLoan hv
          | activatedResLoan hv | cyclicResLoan hv | ifThenElse hv | fieldTuple hv | fieldAdt hv
          | fieldVariants hv =>
              simp_all

/-- Below SLR-DEMOTE's written node (strictly below the settled loan), no position is inside a
    folded value not hiding a lifetime: the settled loan has no child visible up to folded
    values. -/
theorem EnvWrite.not_insideFoldedNotHiding_slr_m453B {E E' : Env} {π : Path} {ℓn : LoanId}
    {γ : Option Lifetime} {N : Value}
    (hN : ∀ e, N.upToFoldedChildAt e = none)
    (hw : EnvWrite E π (.shrLoan true ℓn γ N) E') (R' : PathElems) (e : PathElem)
    (a : Lifetime) : ¬ E'.InsideFoldedNotHiding (π ++ (PathElem.loan :: e :: R')) a := by
  intro hi
  obtain ⟨x, v, hv, hvis⟩ := hi.visiblePathUpToFolded
  obtain ⟨hl, hrd⟩ := hw.read_written
  change E'.bindings[π.pos]? = _ at hv
  have hl' : E'.lookup π.pos = some v := by simp [Env.lookup, hv]
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  change v.VisibleAlongUpToFolded (π.projs ++ PathElem.loan :: e :: R') at hvis
  have h' := ((Read.visibleAlongUpToFolded_append hrd _).mp hvis).2
  obtain ⟨c, hc, hcP⟩ := Value.visibleAlongUpToFolded_cons.mp h'
  simp only [Value.upToFoldedChildAt, Option.some.injEq] at hc
  subst hc
  obtain ⟨d, hd, -⟩ := Value.visibleAlongUpToFolded_cons.mp hcP
  rw [hN e] at hd
  cases hd

/-- Strictly below SLR-DEMOTE's settled loan no position is revealable. -/
theorem Env.not_revealablePath_below_slr_m453B {E : Env} {π : Path} {ℓn : LoanId}
    {γ : Option Lifetime} {N : Value} (hN : ∀ e, N.upToFoldedChildAt e = none)
    (hNa : ∀ a b c d u, N ≠ .activatedResBorrow a b c d u)
    (hr : EnvRead E π (.shrLoan true ℓn γ N)) (e : PathElem)
    (R' : PathElems) : ¬ E.RevealablePath (π ++ (PathElem.loan :: e :: R')) := by
  rintro ⟨x, v, hv, hrv⟩
  obtain ⟨hl, hrd⟩ := hr
  change E.bindings[π.pos]? = _ at hv
  have hl' : E.lookup π.pos = some v := by simp [Env.lookup, hv]
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  have hrN : Read v (π.projs ++ [PathElem.loan]) N :=
    hrd.append (Read.cons_iff.mpr ⟨N, rfl, .base rfl rfl⟩)
  obtain ⟨c', hc'⟩ := Value.RevealableAlong.child_of_read (P₂ := R')
    (by simpa using hrv) hrN
  rw [Value.revealableChildAt_of_ne hNa, hN e] at hc'
  cases hc'

/-- The settled loan has no child visible up to folded values. -/
theorem Value.upToFoldedChildAt_resLoanFalse_m453B {ℓ : LoanId} {a₀ b₀ : Lifetime}
    {a b : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_f : List BC.Ty} {v : Value} {vis : Bool}
    (e : PathElem) :
    (Value.resLoan false ℓ a₀ a τ_p v vis b₀ b τ_f τs_f).upToFoldedChildAt e = none := by
  cases e with
  | var | deref | loan | cycle | bot | field | ifThenElse => rfl

/-- Below SLR-DEMOTE's write, the folded ancestors hiding a lifetime are the source's (the folded
    values of the current are left alone by the hides). -/
theorem EnvWrite.insideFoldedHiding_insertSlr_m453B {E E' : Env} {π : Path} {ℓn ℓ : LoanId}
    {a₀ b₀ : Lifetime} {a b γ : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_f : List BC.Ty}
    {v_c v'_c : Value} {vis : Bool} (hh : Value.Hides_m453B v_c v'_c)
    (hr : EnvRead E π (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f))
    (hw : EnvWrite E π (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f))
      E')
    {R' : PathElems} {β : Lifetime}
    (hi : E.InsideFoldedHiding (π ++ (PathElem.loan :: R')) β) :
    E'.InsideFoldedHiding (π ++ (PathElem.loan :: PathElem.loan :: R')) β := by
  rcases hi.append_cases hr with hi | ⟨a', e, S, r, hT, hra, hf⟩
  · have hne : ∀ (e : PathElem) (S : PathElems), π ≠ π ++ (e :: S) := fun e S h => by
      have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs h
      have := congrArg List.length h'
      simp at this
    exact ((hw.insideFoldedHiding_iff π hne).mpr hi).append _
  · obtain ⟨Tau, n, αs, τs, υs, ηs, ζ, φ, rfl, hη⟩ := hf
    cases a' with
    | nil =>
        obtain he := Read.det hra (.base rfl rfl)
        cases he
    | cons e₁ a'' =>
        obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hra
        cases e₁ with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hd
            subst hd
            simp only [List.cons_append, List.cons.injEq, true_and] at hT
            subst hT
            obtain ⟨y', hy', hhy⟩ := hh.read_fwd hdr
            obtain rfl := hhy.fold_eq
            have h₀ := Env.InsideFoldedHiding.of_read hw.read_written
              (a := PathElem.loan :: PathElem.loan :: a'') (e := e) (S := S)
              (Read.cons_iff.mpr ⟨_, rfl, Read.cons_iff.mpr ⟨_, rfl, hy'⟩⟩)
              ⟨Tau, n, αs, τs, υs, ηs, ζ, φ, rfl, hη⟩
            simpa using h₀
        | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd

private theorem Env.fksHasType_of_toBC_m453B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {v v₀ : Value} {τ : BC.Ty} (he : v.toBC = v₀.toBC) (ht : HasType D Δ Γ₀ ∅ v₀ τ) :
    HasType D Δ Γ₀ ∅ v τ := by
  unfold HasType at ht ⊢
  rw [he]
  exact ht

/-- **`frozen_kill_steps` v2 across SLR-DEMOTE's write** (the twin of
    `Env.FrozenKillStepsHeld2.vmlWrite`): the borrows below the written node are the source's one
    `loan` up, with the same content (`EnvWrite.insertSlr_back_m453B`; their position is invisible,
    not revealable and inside no folded value not hiding a lifetime — the settled loan has no such
    child —, and their folded ancestors hiding a lifetime are kept,
    `EnvWrite.insideFoldedHiding_insertSlr_m453B`); the others are at a kept position, with the
    same content or, for a borrow crossed by `π`, as `hcross` says. -/
theorem Env.FrozenKillStepsHeld2.slrWrite_m453B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {ℓn ℓ : LoanId} {a₀ b₀ : Lifetime} {a b γ : Option Lifetime}
    {τ_p τ_f : BC.Ty} {τs_f : List BC.Ty} {v_c v'_c : Value} {vis : Bool}
    (hf : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω) (hh : Value.Hides_m453B v_c v'_c)
    (hr : EnvRead Ω π (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f))
    (hw : EnvWrite Ω π (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f))
      Ω')
    (hhid : Ω'.hidden = Ω.hidden) (hanc : Ω'.anchors = Ω.anchors)
    (hnvπ : ¬ Ω.VisiblePath π)
    (hcross : ∀ (q : Path) (P₂ : PathElems) (ℓ' : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p' : BC.Ty) (w w' : Value), EnvRead Ω q (.mutBorrow ℓ' α₀ α τ_p_0 τ_p' w) →
      π = q ++ (PathElem.deref :: P₂) →
      Write w P₂ (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)) w' →
        w'.toBC = w.toBC ∨ (¬ Env.FksSubject Γ Ω q α₀ ∧
          (¬ Ω.OutsideCurFrame q ∨ Value.CrossTransfer D Δ (Env.hctx Γ Ω) w w' τ_p')) ∨
        (¬ Ω.OutsideCurFrame q ∧ Ω.InsideFoldedHidingChain q α₀)) :
    Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω' := by
  obtain ⟨hlen, hP', hch⟩ := Call.wrapAt_envFacts (Γ := Γ) hw hhid hanc
  have hu : Ω'.upConstraints = Ω.upConstraints := by
    obtain ⟨-, -, rfl⟩ := hw
    rfl
  have hK : Env.hctx Γ Ω' = Env.hctx Γ Ω :=
    Env.hctx_congr (fun x => by rw [hhid]) (fun q => by rw [hanc]) hu
  have hM := hf.main
  have hO := hf.outer
  have hnvb : ∀ T : PathElems, ¬ Ω.VisiblePath (π ++ T) := by
    rintro T ⟨x, v, hv, hvis⟩
    apply hnvπ
    refine ⟨x, v, hv, ?_⟩
    obtain ⟨hl, hrd⟩ := hr
    have hl' : Ω.lookup π.pos = some v := by
      change Ω.bindings[π.pos]? = _ at hv
      simp [Env.lookup, hv]
    obtain rfl := Option.some.inj (hl'.symm.trans hl)
    change v.VisibleAlong (π.projs ++ T) at hvis
    exact ((Read.visibleAlong_append hrd _).mp hvis).1
  have hout' : ∀ q, Ω'.OutsideCurFrame q → Ω.OutsideCurFrame q := fun q h => by
    unfold Env.OutsideCurFrame at h ⊢
    rw [← hlen]
    exact h
  have hN := Value.upToFoldedChildAt_resLoanFalse_m453B (ℓ := ℓ) (a₀ := a₀) (b₀ := b₀) (a := none)
    (b := b) (τ_p := τ_p) (τ_f := τ_f) (τs_f := τs_f) (v := v'_c) (vis := vis)
  have hNa : ∀ a' b' c' d' u',
      Value.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f ≠ .activatedResBorrow a' b' c' d' u' :=
    fun _ _ _ _ _ he => by cases he
  refine .of_parts (fun q ℓ' α₀ α τ0 τp w hx hnv hc hhc => ?_)
    (fun q ℓ' α₀ a' τ0 τp w ⟨hx, hnv, ho, hh', hha', hfz⟩ => ?_)
  · rcases EnvWrite.insertSlr_back_m453B hh hr hw hx with ⟨R', rfl, hx₀⟩ |
      ⟨hq, w₀, hx₀, hw₀⟩
    · have hc₀ := Env.wrapAt_subject (q' := π ++ (PathElem.loan :: R')) hhid hP' hlen rfl hc
      have hhc₀ : ¬ Ω.InsideFoldedHidingChain (π ++ (PathElem.loan :: R')) α₀ := fun hi =>
        hhc (Env.InsideFoldedHidingChain.transport (fun η hη => (hch α₀) ▸ hη)
          (fun β hβ => EnvWrite.insideFoldedHiding_insertSlr_m453B hh hr hw hβ) hi)
      obtain ⟨h₁, h₂⟩ := hM _ ℓ' α₀ α τ0 τp w hx₀ (hnvb _) hc₀ hhc₀
      rw [hK]
      refine ⟨fun hlp => h₁ (hlp.imp_right fun hl' => ?_), h₂⟩
      exfalso
      rcases hl' with hi | hi | ⟨-, hr' | hr'⟩
      · exact EnvWrite.not_insideFoldedNotHiding_slr_m453B hN hw R' .loan α₀ hi
      · exact Env.not_insideFoldedNotHidingHeld_zero hi
      · exact Env.not_revealablePath_below_slr_m453B hN hNa hw.read_written .loan R' hr'
      · exact Env.not_revealablePathHeld_zero hr'
    · obtain ⟨hpi, hph, hpn, hpr⟩ := Env.posKept_of_write hw q hq
      have hc₀ : Env.FksSubject Γ Ω q α₀ := Env.wrapAt_subject hhid hP' hlen rfl hc
      have hhc₀ : ¬ Ω.InsideFoldedHidingChain q α₀ := fun hi =>
        hhc (Env.InsideFoldedHidingChain.transport (fun η hη => (hch α₀) ▸ hη) hph hi)
      obtain ⟨h₁, h₂⟩ := hM q ℓ' α₀ α τ0 τp w₀ hx₀ (hpi hnv) hc₀ hhc₀
      have he : w.toBC = w₀.toBC := by
        rcases hw₀ with rfl | ⟨P₂, hπ, hwr⟩
        · rfl
        · rcases hcross q P₂ ℓ' α₀ α τ0 τp w₀ w hx₀ hπ hwr with he | ⟨hns, -⟩ | ⟨-, hic⟩
          · exact he
          · exact absurd hc₀ hns
          · exact absurd hic hhc₀
      rw [hK]
      refine ⟨fun hlp => Env.fksHasType_of_toBC_m453B he (h₁ (hlp.imp_right fun hl' => ?_)),
        fun hα => Env.fksHasType_of_toBC_m453B he (h₂ hα)⟩
      rcases hl' with hl' | hl' | ⟨hh'', hl' | hl'⟩
      · exact .inl (hpn α₀ hl')
      · exact absurd hl' Env.not_insideFoldedNotHidingHeld_zero
      · exact .inr (.inr ⟨by rwa [hhid] at hh'', .inl (hpr hl')⟩)
      · exact absurd hl' Env.not_revealablePathHeld_zero
  · rcases EnvWrite.insertSlr_back_m453B hh hr hw hx with ⟨R', rfl, hx₀⟩ | ⟨hq, w₀, hx₀, hw₀⟩
    · rw [hK]
      exact hO _ ℓ' α₀ a' τ0 τp w
        ⟨hx₀, hnvb _, hout' _ ho, by rwa [hhid] at hh', by rwa [hhid] at hha', hfz⟩
    · obtain ⟨hpi, -, -, -⟩ := Env.posKept_of_write hw q hq
      have hO₀ := hO q ℓ' α₀ a' τ0 τp w₀
        ⟨hx₀, hpi hnv, hout' q ho, by rwa [hhid] at hh', by rwa [hhid] at hha', hfz⟩
      rw [hK]
      rcases hw₀ with rfl | ⟨P₂, hπ, hwr⟩
      · exact hO₀
      · rcases hcross q P₂ ℓ' α₀ (some a') τ0 τp w₀ w hx₀ hπ hwr with he | ⟨-, hcur | htr⟩ |
          ⟨hcur, -⟩
        · exact Env.fksHasType_of_toBC_m453B he hO₀
        · exact absurd (hout' q ho) hcur
        · exact htr _ (BC.Ctx.Le.kill_self _ _) hO₀
        · exact absurd (hout' q ho) hcur

/-! ### Carries of the step's write -/

/-- **A current-frame update keeps every outer frame at every depth**: a position outside the
    current frame of the `k`-th outer environment of the target reads the source's binding there,
    and is outside the source's current frame. -/
theorem Env.update_cur_outer_m453B {Ω : Env} {i : Nat} {out : Value} {b : BC.Binder} {w : Value}
    (hget : Ω.bindings[i]? = some (b, w)) (hi : i < Ω.curFrame.bindings.length) :
    ∀ (k : Nat) (π : Path), (Env.outFrames^[k] (Ω.update i out)).OutsideCurFrame π →
      (Env.outFrames^[k] Ω).OutsideCurFrame π ∧
        (Env.outFrames^[k] (Ω.update i out)).bindings[π.pos]? =
          (Env.outFrames^[k] Ω).bindings[π.pos]? := by
  intro k π ho
  cases k with
  | zero =>
      simp only [Function.iterate_zero, id] at ho ⊢
      unfold Env.OutsideCurFrame at ho ⊢
      rw [Env.curFrame_bindings_length_update] at ho
      refine ⟨ho, ?_⟩
      rw [Env.bindings_update Ω i out hget, List.getElem?_set_ne (by omega)]
  | succ k =>
      have he : Env.outFrames^[k + 1] (Ω.update i out) = Env.outFrames^[k + 1] Ω := by
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
          Env.outFrames_update_of_lt Ω i out hi]
      rw [he] at ho ⊢
      exact ⟨ho, rfl⟩

/-- P3 across a current-frame update. -/
theorem Env.TrackedUncrossable.update_cur_m453B {D : BC.DeclCtx} {L Φ : Nat → Finset Lifetime}
    {Ω : Env} {i : Nat} {out : Value} {b : BC.Binder} {w : Value}
    (hget : Ω.bindings[i]? = some (b, w)) (hi : i < Ω.curFrame.bindings.length)
    (h : Env.TrackedUncrossable D L Φ Ω) : Env.TrackedUncrossable D L Φ (Ω.update i out) := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w' ho hb hr htr
  obtain ⟨ho₀, he⟩ := Env.update_cur_outer_m453B hget hi k π ho
  exact h k π x root ℓ α₀ α τ_p_0 τ_p w' ho₀ (he ▸ hb) hr htr

/-- P3-X across a current-frame update. -/
theorem Env.TrackedUncrossableX.update_cur_m453B {D : BC.DeclCtx} {L Φ : Nat → Finset Lifetime}
    {Ω : Env} {i : Nat} {out : Value} {b : BC.Binder} {w : Value}
    (hget : Ω.bindings[i]? = some (b, w)) (hi : i < Ω.curFrame.bindings.length)
    (h : Env.TrackedUncrossableX D L Φ Ω) : Env.TrackedUncrossableX D L Φ (Ω.update i out) := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w' ho hb hr htr hx
  obtain ⟨ho₀, he⟩ := Env.update_cur_outer_m453B hget hi k π ho
  exact h k π x root ℓ α₀ α τ_p_0 τ_p w' ho₀ (he ▸ hb) hr htr hx

/-- P3-N across a current-frame update. -/
theorem Env.TrackedUnexposed.update_cur_m453B {D : BC.DeclCtx} {L Φ : Nat → Finset Lifetime}
    {Ω : Env} {i : Nat} {out : Value} {b : BC.Binder} {w : Value}
    (hget : Ω.bindings[i]? = some (b, w)) (hi : i < Ω.curFrame.bindings.length)
    (h : Env.TrackedUnexposed D L Φ Ω) : Env.TrackedUnexposed D L Φ (Ω.update i out) := by
  intro k π x root ℓ α₀ α τ_p_0 τ_p w' ho hb hr htr
  obtain ⟨ho₀, he⟩ := Env.update_cur_outer_m453B hget hi k π ho
  exact h k π x root ℓ α₀ α τ_p_0 τ_p w' ho₀ (he ▸ hb) hr htr

/-- **The End-exit kit but its outer half across SLR-DEMOTE's write**: the pinned borrows and the
    ADTs of the written node are the overwritten reservation's (`Value.slr_read_back_m453B`; the
    hides write neither), and the written node's anchors are dead. -/
theorem Env.ExitKitRest.slrWrite_m453B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ExitKitRest D Δ Γ Ω) {π : Path} {ℓn ℓ : LoanId} {a₀ b₀ : Lifetime}
    {a b γ : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_f : List BC.Ty} {v_c v'_c : Value}
    {vis : Bool} (hh : Value.Hides_m453B v_c v'_c)
    (hr : EnvRead Ω π (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f))
    (hw : EnvWrite Ω π (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f))
      Ω')
    (hK : Env.hctx Γ Ω' = Env.hctx Γ Ω)
    (hAD : ∀ Γa : BC.LftCtx,
      (Value.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)).AnchorsDead
        Γa) :
    Env.ExitKitRest D Δ Γ Ω' := by
  have hpc := h.pmbAnchorsHidden.envRead hr
  obtain ⟨p, P⟩ := π
  refine ⟨h.pmbAnchorsHidden.envWrite hw hr (by rw [hK]) ?_ (fun _ _ => hAD _),
    Env.PhiFoldExists.envWrite_reads h.phiFoldExists hw ?_⟩
  · intro Q ℓ' α₀ β τ_p_0 τ_p' τ_c u hq hα
    rcases Value.slr_read_back_m453B hh hq with ⟨-, he⟩ | ⟨-, he⟩ | ⟨R', rfl, y, hy, hhy⟩
    · cases he
    · cases he
    · obtain rfl := hhy.eq_of_target fun c hc => hc.not_pinned
      exact hpc _ ℓ' α₀ β τ_p_0 τ_p' τ_c u hy hα
  · intro Q T n cons hdr τs vs ηs ζ hq
    rcases Value.slr_read_back_m453B hh hq with ⟨-, he⟩ | ⟨-, he⟩ | ⟨R', rfl, y, hy, hhy⟩
    · cases he
    · cases he
    · obtain ⟨vs₀, rfl⟩ := hhy.adt_back rfl
      exact h.phiFoldExists (EnvRead.append hr hy)

/-- **The variable payloads across SLR-DEMOTE's write**: those below the written node are those of
    the overwritten reservation (the hides write none), the others are kept, and no payload lies
    above the write position (no `var` on its path). -/
theorem EnvWrite.slr_var_back_m453B {E E' : Env} {π : Path} {ℓn ℓ : LoanId} {a₀ b₀ : Lifetime}
    {a b γ : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_f : List BC.Ty} {v_c v'_c : Value}
    {vis : Bool} (hh : Value.Hides_m453B v_c v'_c)
    (hr : EnvRead E π (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f))
    (hw : EnvWrite E π (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f))
      E')
    (hvar : PathElem.var ∉ π.projs) {ρ : Path} {name : String} {w : Value}
    (hx : EnvRead E' ρ (.var name w)) : ∃ ρ', EnvRead E ρ' (.var name w) := by
  rcases hw.read_cases hx with ⟨-, hx₀⟩ | ⟨S, rfl, hn⟩ | ⟨S, hS, hSne, u', -, hwu⟩
  · exact ⟨_, hx₀⟩
  · rcases Value.slr_read_back_m453B hh hn with ⟨-, he⟩ | ⟨-, he⟩ | ⟨R', rfl, y, hy, hhy⟩
    · cases he
    · cases he
    · obtain rfl := hhy.eq_of_target fun c hc => hc.not_var
      obtain ⟨p, P⟩ := π
      exact ⟨_, EnvRead.append hr hy⟩
  · exfalso
    cases S with
    | nil => exact hSne rfl
    | cons e S =>
        have he := Write.var_head hwu
        subst he
        apply hvar
        have hp := congrArg Path.projs hS
        simp only [Path.append_projs] at hp
        rw [hp]
        simp

/-- **`Env.ArlDeadRegionProtOn` across a write whose new node is entered by no pin path to a live
    mutable borrow** (`Env.ArlDeadRegionProtOn.of_write` with its pin-childless clause relaxed: the
    new node may have pin children, as long as every node a pin path reaches strictly below it is
    no live mutable borrow; SLR-DEMOTE's shared loan, whose pin child is the settled loan). -/
theorem Env.ArlDeadRegionProtOn.of_write2_m453B {S : String → Prop} {K : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {old nt : Value} (h : Env.ArlDeadRegionProtOn S K Ω)
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π nt Ω')
    (hpin : ∀ (e : PathElem) (U : PathElems), nt.PinAlong (e :: U) → ∀ y, Read nt (e :: U) y →
      ∀ ℓ α₀ α τ_p_0 τ_p w, y ≠ .mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w)
    (hnmb : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hnarl : ∀ a τ_p₁ τ_c₁ β τ_f c, nt ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c)
    (hK : Env.hctx K Ω' = Env.hctx K Ω) (hhid : Ω'.hidden = Ω.hidden)
    (hP : Env.prot K Ω' = Env.prot K Ω) : Env.ArlDeadRegionProtOn S K Ω' := by
  intro i x root' Q R a τ_p₁ τ_c₁ β τ_f c ℓ α₀ α τ_p_0 τ_p w b τ'_p τ'_c hi hget hSx hvis hrK hrM
    hpa hst hb hh
  rw [hP]
  rw [hK] at hb
  rw [hhid] at hh
  obtain ⟨hl, hwr, hΩ⟩ := hw
  rename_i root₀ out
  subst hΩ
  obtain ⟨⟨b₀, r₀⟩, hget₀, hr₀e⟩ := Option.map_eq_some_iff.mp hl
  change r₀ = root₀ at hr₀e
  subst hr₀e
  have hlen := Env.curFrame_bindings_length_update Ω π.pos out
  rw [hlen] at hi
  have hbind := Env.bindings_update Ω π.pos out hget₀
  rw [hbind] at hget
  by_cases hpos : i = π.pos
  · subst hpos
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget₀).1] at hget
    simp only [Option.some.injEq, Prod.mk.injEq] at hget
    obtain ⟨rfl, rfl⟩ := hget
    have hro : Read r₀ π.projs old := by
      cases hr with
      | base hl' hr' =>
          rw [hl] at hl'
          cases hl'
          exact hr'
    have hS : ∀ U, Q ++ .loan :: .loan :: R ≠ π.projs ++ U := by
      intro U hU
      cases U with
      | nil =>
          rw [hU, List.append_nil] at hrM
          exact hnmb _ _ _ _ _ _ (Read.det hwr.readback hrM)
      | cons e U =>
          rw [hU] at hpa hrM
          obtain ⟨m, hm, hmU⟩ := Read.split hrM
          obtain rfl := Read.det hm hwr.readback
          exact hpin e U (hpa.append_left hwr.readback) _ hmU _ _ _ _ _ _ rfl
    have hQ : ∀ U, Q ≠ π.projs ++ U := fun U hU =>
      hS (U ++ .loan :: .loan :: R) (by rw [hU, List.append_assoc])
    obtain ⟨rK, hrK₀, hrelK⟩ := hwr.read_back_nonext hro hQ hrK
    obtain ⟨c₀, hc₀⟩ : ∃ c₀, rK = .activatedResLoan a τ_p₁ τ_c₁ β τ_f c₀ := by
      rcases hrelK with rfl | ⟨T, -, hwT, -⟩
      · exact ⟨c, rfl⟩
      · cases T with
        | nil =>
            have he := Read.det hwT.readback (.base rfl rfl)
            exact absurd he (hnarl _ _ _ _ _ _)
        | cons e T => exact Write.cons_inv_activatedResLoan hwT
    subst hc₀
    obtain ⟨rM, hrM₀, hrelM⟩ := hwr.read_back_nonext hro hS hrM
    obtain ⟨w₀, rfl, -⟩ := Value.WrapRel.mutBorrow_back
      (show Value.WrapRel nt old rM (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) from
        hrelM.imp_right fun ⟨T, _, hwT, hrT⟩ => ⟨T, hwT, hrT⟩) hnmb rfl
    exact h π.pos x r₀ Q R a τ_p₁ τ_c₁ β τ_f c₀ ℓ α₀ α τ_p_0 τ_p w₀ b τ'_p τ'_c hi hget₀ hSx
      ((hwr.visibleAlong_nonext hQ).mp hvis) hrK₀ hrM₀ (hwr.pinAlong_back hpa hS) hst hb hh
  · rw [List.getElem?_set_ne (Ne.symm hpos)] at hget
    exact h i x root' Q R a τ_p₁ τ_c₁ β τ_f c ℓ α₀ α τ_p_0 τ_p w b τ'_p τ'_c hi hget hSx hvis hrK
      hrM hpa hst hb hh

/-- SLR-DEMOTE's written node: a pin path entering it stops at the settled loan, no live mutable
    borrow. -/
theorem Value.slr_pin_m453B {ℓn ℓ : LoanId} {a₀ b₀ : Lifetime} {b γ : Option Lifetime}
    {τ_p τ_f : BC.Ty} {τs_f : List BC.Ty} {v'_c : Value} {vis : Bool} (e : PathElem)
    (U : PathElems)
    (hp : (Value.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)).PinAlong
      (e :: U)) (y : Value)
    (hy : Read (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)) (e :: U)
      y) (ℓ' : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p' : BC.Ty) (w : Value) :
    y ≠ .mutBorrow ℓ' α₀ (some α) τ_p_0 τ_p' w := by
  rintro rfl
  obtain ⟨c, hc, hcU⟩ := Value.pinAlong_cons.mp hp
  cases e with
  | loan =>
      simp only [Value.pinChildAt, Option.some.injEq] at hc
      subst hc
      cases U with
      | nil =>
          obtain ⟨d, hd, hdU⟩ := Read.cons_iff.mp hy
          simp only [Value.childAt, Option.some.injEq] at hd
          subst hd
          cases Read.det hdU (.base rfl rfl)
      | cons e₂ U =>
          obtain ⟨c₂, hc₂, -⟩ := Value.pinAlong_cons.mp hcU
          cases e₂ with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.pinChildAt] at hc₂
  | var | deref | cycle | bot | field | ifThenElse => simp [Value.pinChildAt] at hc

/-- The hides keep the `RL(true)` count. -/
theorem Value.Hides_m453B.rlTrueCount_eq {c c' : Value} (h : Value.Hides_m453B c c') :
    c'.rlTrueCount = c.rlTrueCount := by
  induction h with
  | refl => rfl
  | tail _ h₁ ih => rw [h₁.rlTrueCount_eq, ih]

/-! ### The measure and the write -/

/-- One hide keeps the open mutable borrows. -/
theorem Value.HideOne_m453B.openMbCount_eq {c c' : Value} (h : Value.HideOne_m453B c c') :
    c'.openMbCount = c.openMbCount := by
  obtain ⟨S, ℓ, β, w, hS, -, hr, hw⟩ := h
  have hSf := Value.LoanSpineAlong.foldedSpine S hS
  have := hw.openMbCount_add hr hSf.var_bot_not_mem.2 (Value.FoldedSpineAlong.noVml hSf)
  simp only [Value.openMbCount] at this
  omega

/-- The hides keep the open mutable borrows. -/
theorem Value.Hides_m453B.openMbCount_eq {c c' : Value} (h : Value.Hides_m453B c c') :
    c'.openMbCount = c.openMbCount := by
  induction h with
  | refl => rfl
  | tail _ h₁ ih => rw [h₁.openMbCount_eq, ih]

/-- **SLR-DEMOTE keeps the open mutable borrows** (a shared loan and a settled loan count their
    child, the hides keep the current's count). -/
theorem Env.ExitWrapVStepSlr_m453B.openMbCount_eq {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : Env.ExitWrapVStepSlr_m453B D Δ Γ Ω Ω') :
    Ω'.openMbCount = Ω.openMbCount := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓn, ℓ, a₀, b₀, a, b, γ,
    τ_p, τ_f, τs_f, v_c, v'_c, vis, f', hget, -, hQ, hrK, hwK, -, hP, hrP, hwP, -, -, hhs, -, -, -,
    -, -, -, -, -, -, -, -, rfl⟩ := h
  have hcnt := hhs.openMbCount_eq
  have hPf := Value.LoanSpineAlong.foldedSpine P hP
  have h1 := hwK.openMbCount_add hrK hQ.var_bot_not_mem.2 (Value.FoldedSpineAlong.noVml hQ)
  have h2 := hwP.openMbCount_add hrP hPf.var_bot_not_mem.2 (Value.FoldedSpineAlong.noVml hPf)
  have h3 := Values.openMbCount_set (x := f') (List.getElem?_eq_getElem hk)
  simp only [Value.openMbCount] at h1 h2
  exact Env.openMbCount_update_eq hget (by omega)

/-- **SLR-DEMOTE strictly decreases the walk measure's `rlTrueCount`** (m448I's
    `Env.FoldSLRDemoteStep_m448I.rlTrueCount_lt`, the current's count kept by the hides). -/
theorem Env.ExitWrapVStepSlr_m453B.rlTrueCount_lt {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} (h : Env.ExitWrapVStepSlr_m453B D Δ Γ Ω Ω') :
    Ω'.rlTrueCount < Ω.rlTrueCount := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓn, ℓ, a₀, b₀, a, b, γ,
    τ_p, τ_f, τs_f, v_c, v'_c, vis, f', hget, -, -, hrK, hwK, -, -, hrP, hwP, -, -, hhs, -, -, -,
    -, -, -, -, -, -, -, -, rfl⟩ := h
  have hcnt := hhs.rlTrueCount_eq
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hf := Write.rlTrueCount_add hwP hrP
  have hroot := Write.rlTrueCount_add hwK hrK
  have hs := Values.rlTrueCount_set (x := f') (List.getElem?_eq_getElem hk)
  simp only [Value.rlTrueCount] at hroot hf
  have henv := EnvWrite.rlTrueCount_add (π := ⟨i, []⟩) (nv := out) (.base hl (.base rfl rfl))
    (.base hl (Write.base rfl rfl) rfl)
  change (Ω.update i out).rlTrueCount + root.rlTrueCount = Ω.rlTrueCount + out.rlTrueCount at henv
  omega

/-! ### The facts of the step -/

/-- The full write of SLR-DEMOTE, at the position `Q ++ field k :: P` of the binding. -/
theorem Env.ExitWrapVStepSlr_m453B.write {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ExitWrapVStepSlr_m453B D Δ Γ Ω Ω') :
    ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
      (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime)
      (ζ : Option Lifetime) (φ : Bool) (k : Nat) (P : PathElems) (ℓn ℓ : LoanId)
      (a₀ b₀ : Lifetime) (a b γ : Option Lifetime) (τ_p τ_f : BC.Ty) (τs_f : List BC.Ty)
      (v_c v'_c : Value) (vis : Bool),
      Ω.bindings[i]? = some (.named x, root) ∧ i < Ω.curFrame.bindings.length ∧
      root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false hd τs vs ηs ζ φ) ∧
      (∃ f, vs[k]? = some f ∧ f.LoanSpineAlong false P) ∧
      Read root (Q ++ .field k :: P) (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f) ∧
      Write root (Q ++ .field k :: P)
        (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)) out ∧
      out.toBC = root.toBC ∧ Value.Hides_m453B v_c v'_c ∧
      Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .field k :: P⟩ ∧ Ω' = Ω.update i out := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓn, ℓ, a₀, b₀, a, b, γ,
    τ_p, τ_f, τs_f, v_c, v'_c, vis, f', hget, hi, hQ, hrK, hwK, -, hP, hrN, hwP, -, -, hhs, -,
    -, -, -, -, -, -, -, -, hcf, rfl⟩ := h
  exact ⟨i, x, root, out, Q, T, n, some (αs, θ₀), τs, vs, ηs, ζ, φ, k, P, ℓn, ℓ, a₀, b₀, a, b, γ,
    τ_p, τ_f, τs_f, v_c, v'_c, vis, hget, hi, hQ, hrK, ⟨vs[k], List.getElem?_eq_getElem hk, hP⟩,
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN),
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK,
    hwK.toBC_congr hrK (Value.toBC_wrapFoldedField k _), hhs, hcf, rfl⟩

/-- **SLR-DEMOTE is a current-frame update.** -/
theorem Env.ExitWrapVStepSlr_m453B.cur {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ExitWrapVStepSlr_m453B D Δ Γ Ω Ω') :
    ∃ i out, i < Ω.curFrame.bindings.length ∧ Ω' = Ω.update i out := by
  obtain ⟨i, -, -, out, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, hi, -, -, -, -, -, -, -, -, -, rfl⟩ := h.write
  exact ⟨i, out, hi, rfl⟩

end BorrowCheck.LLBCA

end
