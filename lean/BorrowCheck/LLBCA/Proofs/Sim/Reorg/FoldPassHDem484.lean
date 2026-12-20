module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassSlr453
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldRelax
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassRetype
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassAct435

/-!
# FHIDE-X then P-DEMOTE as one move of the fold pass (round m484A)

`reports/bc3-wA-m484.md`, item (1); route (D2) of the pass residue's `demoteImg` slice
(`reports/bc3-wA-m435.md`, `reports/bc3-wI-m444.md` cp. 3 and 5). P-DEMOTE (`Env.DemoteStepAtDepthFG`)
de-reserves a live reservation `RL(true, …, v_c, …)` of a folded field with its current KEPT; its
settled-loan premises ((D2): the current LLBCα-forgettable inside and BC-below the promise at `∅`)
fail where the current holds a visible shared loan that BC would drop by SharedLoan-Subsumed. The
LLBCα rule Subtype-ReservedLoan (`res' = false`) lets the current be rewritten by an LLBCα subtyping
at the reservation's filtered index: hiding the covered visible shared loans of the current
(FHIDE-X, `Env.foldHideX_reorg_m444I` of m444I's scratch; here `Value.HidesCovG_m484A`, m453B's
covered hides without the "below no mutable borrow" clause) is such a rewrite. **HDEMOTE** is
SLR-DEMOTE (`fold_pass_slrCand_m453B`) without the new shared loan: the reservation becomes
`RL(false, …, v'_c, …)` with `v'_c` the hidden current, the cover read in the UN-enlarged index.
Its borrows are the old node's at the same positions (contents with hides below them), so F‴ₕ is `Env.FksViewHidUnprot_m112D.rewriteNV_m375B` at the reservation and no
clause on the borrows crossed above it is needed; the rider is `Value.MbFoldBackLeK_m126D` (a borrow
below a hidden loan keeps its kill-step typings, `Value.HidesG_m484A.toBC_le`). The same transport
generalizes the pass's SLR-DEMOTE (`Env.PassSlrCandG_m484A`). Both run after any number of P-RELAX
steps (`Env.PassDemRun_m484A`). They lower `rlTrueCount`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### Hides of the current at any loan spine (below mutable borrows too) -/

/-- Proof-only (round m484A): **one hide of a visible shared loan at a loan spine of the value**
    (`Value.HideOne_m453B` without its "below no mutable borrow" clause: the hidden loan may lie
    in the content of a mutable borrow of the value). -/
def Value.HideOneG_m484A (c c' : Value) : Prop :=
  ∃ (S : PathElems) (ℓ : LoanId) (β : Option Lifetime) (w : Value),
    c.LoanSpineAlong false S ∧ Read c S (.shrLoan true ℓ β w) ∧ Write c S (.shrLoan false ℓ β w) c'

/-- Proof-only (round m484A): **a finite sequence of hides** (`Value.HideOneG_m484A`). -/
abbrev Value.HidesG_m484A : Value → Value → Prop := Relation.ReflTransGen Value.HideOneG_m484A

/-- Proof-only (round m484A): **one covered hide** (`Value.HideCov_m453B` without the "below no
    mutable borrow" clause): the hidden loan's lifetime is covered by a live member of the index at
    its position. -/
def Value.HideCovG_m484A (Γh : BC.LftCtx) (ΑC : BC.LftSet) (c c' : Value) : Prop :=
  ∃ (S : PathElems) (ℓ : LoanId) (β : Option Lifetime) (w : Value),
    c.LoanSpineAlong false S ∧ Read c S (.shrLoan true ℓ β w) ∧ Write c S (.shrLoan false ℓ β w) c' ∧
    ∃ γ' ∈ Value.alphaAt Γh ΑC c S, BC.LftLe Γh β γ' ∧ ¬ BC.LftDead Γh γ'

/-- Proof-only (round m484A): **the covered hides** (a finite sequence). -/
abbrev Value.HidesCovG_m484A (Γh : BC.LftCtx) (ΑC : BC.LftSet) : Value → Value → Prop :=
  Relation.ReflTransGen (Value.HideCovG_m484A Γh ΑC)

/-- m453B's covered hides are covered hides. -/
theorem Value.HidesCov_m453B.toG_m484A {Γh : BC.LftCtx} {ΑC : BC.LftSet} {c c' : Value}
    (h : Value.HidesCov_m453B Γh ΑC c c') : Value.HidesCovG_m484A Γh ΑC c c' := by
  induction h with
  | refl => exact .refl
  | tail _ h₁ ih =>
      obtain ⟨S, ℓ, β, w, hS, -, hr, hw, hc⟩ := h₁
      exact ih.tail ⟨S, ℓ, β, w, hS, hr, hw, hc⟩

/-- The covered hides are hides. -/
theorem Value.HidesCovG_m484A.toHidesG {Γh : BC.LftCtx} {ΑC : BC.LftSet} {c c' : Value}
    (h : Value.HidesCovG_m484A Γh ΑC c c') : Value.HidesG_m484A c c' := by
  induction h with
  | refl => exact .refl
  | tail _ h₁ ih =>
      obtain ⟨S, ℓ, β, w, hS, hr, hw, -⟩ := h₁
      exact ih.tail ⟨S, ℓ, β, w, hS, hr, hw⟩

/-- **The covered hides keep well-formedness at the index, the hidden lifetimes and the loans, and
    are an LLBCα subtyping** (the proof of `Value.HidesCov_m453B.facts`, which never reads the
    "below no mutable borrow" clause: `Subtype.write_spine` follows the loan spine through mutable
    borrows). -/
theorem Value.HidesCovG_m484A.facts {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {ΑC : BC.LftSet} {ad : Bool} (hD : D.WellFormed) {c c' : Value}
    (h : Value.HidesCovG_m484A Γh ΑC c c') (hwf : c.WellFormed D Δ Γh ΑC ad)
    (hHL : c.HiddenLive Γh) :
    c'.WellFormed D Δ Γh ΑC ad ∧ c'.HiddenLive Γh ∧ c'.loans = c.loans ∧
      ∀ Λ, c.loanSet ⊆ Λ → Subtype D Δ Γh ΑC Λ c c' := by
  induction h with
  | refl => exact ⟨hwf, hHL, rfl, fun _ _ => .refl rfl⟩
  | @tail c₁ c₂ _ h₁ ih =>
      obtain ⟨hwf₁, hHL₁, hl₁, hs₁⟩ := ih
      obtain ⟨S, ℓ, β, w, hS, hr, hw, γ', hγ', hle, hlive⟩ := h₁
      have hwf₂ := Write.hideSubsumed_wellFormed hD hr hw hwf₁ ⟨γ', hγ', hle, hlive⟩ hHL₁
      have hh : _ := Write.hidden_eq hw fun r hr' => by
        obtain rfl := Read.det hr hr'
        simp only [Value.hidden]
      have hl : _ := Write.loans_eq hw fun r hr' => by
        obtain rfl := Read.det hr hr'
        simp only [Value.loans]
      refine ⟨hwf₂, fun η hη => hHL₁ η (hh ▸ hη), hl.trans hl₁, fun Λ hΛ => ?_⟩
      have hΛ₁ : c₁.loanSet ⊆ Λ := by
        unfold Value.loanSet
        rw [hl₁]
        exact hΛ
      refine Subtype.trans (hs₁ Λ hΛ) (Subtype.write_spine hD S hS (fun h => by cases h) hwf₁ hr hw
        hΛ₁ fun _ _ => .shrLoan rfl rfl BC.LftLe.refl (fun _ => .inr ⟨γ', hγ', hle⟩) (.refl rfl))
        (Finset.union_subset subset_rfl hΛ)

/-- The hides keep the validity of the lifetimes. -/
theorem Value.HidesG_m484A.allValid {Γh : BC.LftCtx} {c c' : Value}
    (h : Value.HidesG_m484A c c') (hal : c.AllValidLifetimes Γh) : c'.AllValidLifetimes Γh := by
  induction h with
  | refl => exact hal
  | tail _ h₁ ih =>
      obtain ⟨S, ℓ', β, w, -, hr', hw'⟩ := h₁
      exact ih.write hw' (by simpa only [Value.AllValidLifetimes] using ih.read hr')

/-- The hides keep the `RL(true)` count. -/
theorem Value.HidesG_m484A.rlTrueCount_eq {c c' : Value} (h : Value.HidesG_m484A c c') :
    c'.rlTrueCount = c.rlTrueCount := by
  induction h with
  | refl => rfl
  | tail _ h₁ ih =>
      obtain ⟨S, ℓ, β, w, -, hr, hw⟩ := h₁
      have := Write.rlTrueCount_add hw hr
      simp only [Value.rlTrueCount] at this
      omega

/-- The hides keep the settled loans. -/
theorem Value.HidesG_m484A.resKept {c c' : Value} (h : Value.HidesG_m484A c c') :
    c.ResKept c' := by
  induction h with
  | refl => exact fun _ h => h
  | tail _ h₁ ih =>
      obtain ⟨S, ℓ, β, w, -, hr, hw⟩ := h₁
      exact ih.trans (Write.resKept_of_kept hw hr fun r hr' => by
        simpa [Value.resFalseLoans] using hr')

/-- The hides keep the dead and the contained fold anchors. -/
theorem Value.HidesG_m484A.anchors {Γb : BC.LftCtx} {c c' : Value}
    (h : Value.HidesG_m484A c c') :
    (c.AnchorsDead Γb → c'.AnchorsDead Γb) ∧ (c.AnchorsContained Γb → c'.AnchorsContained Γb) := by
  induction h with
  | refl => exact ⟨id, id⟩
  | tail _ h₁ ih =>
      obtain ⟨S, ℓ', β, w, -, hr', hw'⟩ := h₁
      have := hw'.anchors_of_anchors (Γa := Γb) hr' fun {Γa'} => ⟨id, id⟩
      exact ⟨fun h => this.1 (ih.1 h), fun h => this.2 (ih.2 h)⟩

/-- **Read-back through one hide**: a node of the target is the source's node at the same path,
    with the hide inside it (or none). -/
theorem Value.HideOneG_m484A.read_back {c c' : Value} (h : Value.HideOneG_m484A c c')
    {R : PathElems} {y' : Value} (hr : Read c' R y') :
    ∃ y, Read c R y ∧ Value.HidesG_m484A y y' := by
  obtain ⟨S, ℓ, β, w, hS, hrS, hw⟩ := h
  rcases Write.read_cases hw hr with ⟨-, hrc⟩ | ⟨S', rfl, hn⟩ | ⟨S', rfl, hne, old, hold, hwo⟩
  · exact ⟨y', hrc, .refl⟩
  · cases S' with
    | nil =>
        obtain rfl := Read.det hn (.base rfl rfl)
        simp only [List.append_nil] at hrS ⊢
        exact ⟨_, hrS, .single ⟨[], ℓ, β, w, trivial, .base rfl rfl, .base rfl rfl⟩⟩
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
    exact ⟨m, hold, .single ⟨S', ℓ, β, w, Value.LoanSpineAlong.read_suffix R hS hold, hmS, hwo⟩⟩

/-- **Read-back through the hides.** -/
theorem Value.HidesG_m484A.read_back {c c' : Value} (h : Value.HidesG_m484A c c') :
    ∀ {R : PathElems} {y' : Value}, Read c' R y' → ∃ y, Read c R y ∧ Value.HidesG_m484A y y' := by
  induction h with
  | refl => exact fun hr => ⟨_, hr, .refl⟩
  | tail _ h₁ ih =>
      intro R y' hr
      obtain ⟨y₁, hr₁, hh₁⟩ := h₁.read_back hr
      obtain ⟨y, hr₀, hh₀⟩ := ih hr₁
      exact ⟨y, hr₀, hh₀.trans hh₁⟩

/-- **Forward reads through one hide.** -/
theorem Value.HideOneG_m484A.read_fwd {c c' : Value} (h : Value.HideOneG_m484A c c')
    {R : PathElems} {y : Value} (hr : Read c R y) :
    ∃ y', Read c' R y' ∧ Value.HidesG_m484A y y' := by
  obtain ⟨S, ℓ, β, w, hS, hrS, hw⟩ := h
  by_cases h1 : S <+: R
  · obtain ⟨R₂, rfl⟩ := h1
    obtain ⟨m, hm, hmR⟩ := Read.split hr
    obtain rfl := Read.det hm hrS
    cases R₂ with
    | nil =>
        obtain rfl := Read.det hmR (.base rfl rfl)
        exact ⟨_, by simpa using hw.readback, .single ⟨[], ℓ, β, w, trivial, .base rfl rfl,
          .base rfl rfl⟩⟩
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
      exact ⟨new, hwR.readback, .single ⟨S₂, ℓ, β, w,
        Value.LoanSpineAlong.read_suffix R hS hold, hmS, hwo⟩⟩
    · exact ⟨y, (Write.read_disjoint_value hw ⟨h1, h2⟩).mpr hr, .refl⟩

/-- **Forward reads through the hides.** -/
theorem Value.HidesG_m484A.read_fwd {c c' : Value} (h : Value.HidesG_m484A c c') :
    ∀ {R : PathElems} {y : Value}, Read c R y → ∃ y', Read c' R y' ∧ Value.HidesG_m484A y y' := by
  induction h with
  | refl => exact fun hr => ⟨_, hr, .refl⟩
  | tail _ h₁ ih =>
      intro R y hr
      obtain ⟨y₁, hr₁, hh₁⟩ := ih hr
      obtain ⟨y', hr', hh'⟩ := h₁.read_fwd hr₁
      exact ⟨y', hr', hh₁.trans hh'⟩

/-- A folded value is left alone by the hides (no loan spine enters it). -/
theorem Value.HidesG_m484A.fold_eq {T : String} {n : Nat} {h : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {y' : Value} (hh : Value.HidesG_m484A (.adt T n false h τs vs ηs ζ φ) y') :
    y' = .adt T n false h τs vs ηs ζ φ := by
  induction hh with
  | refl => rfl
  | tail _ h₁ ih =>
      subst ih
      exfalso
      obtain ⟨S, ℓ, β, w, hS, hrS, -⟩ := h₁
      cases S with
      | nil => cases Read.det (.base rfl rfl) hrS
      | cons e S => simp [Value.LoanSpineAlong] at hS

/-- A hide writes no variable payload. -/
theorem Value.HideOneG_m484A.not_var {c : Value} {name : String} {u : Value}
    (h : Value.HideOneG_m484A c (.var name u)) : False := by
  obtain ⟨S, ℓ', β', w, hS, -, hw⟩ := h
  cases S with
  | nil => cases Read.det hw.readback (.base rfl rfl)
  | cons e S =>
      obtain rfl := Write.var_head hw
      simp [Value.LoanSpineAlong] at hS

/-- A node the hides turn into a variable payload is that payload. -/
theorem Value.HidesG_m484A.eq_of_var {y : Value} {name : String} {u : Value}
    (h : Value.HidesG_m484A y (.var name u)) : y = .var name u := by
  rcases Relation.ReflTransGen.cases_tail h with he | ⟨b, -, hb⟩
  · exact he.symm
  · exact hb.not_var.elim

/-- **A mutable borrow through one hide**: a node one hide turns into a mutable borrow is a mutable
    borrow with the same signature, the hide inside its content. -/
theorem Value.HideOneG_m484A.mb_back {z : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w' : Value}
    (h : Value.HideOneG_m484A z (.mutBorrow ℓ α₀ α τ_p_0 τ_p w')) :
    ∃ w, z = .mutBorrow ℓ α₀ α τ_p_0 τ_p w ∧ Value.HideOneG_m484A w w' := by
  obtain ⟨S, ℓ', β, u, hS, hr, hw⟩ := h
  cases S with
  | nil => cases Read.det hw.readback (.base rfl rfl)
  | cons e S =>
      obtain ⟨w₀, rfl, hw', rfl⟩ := Write.cons_inv_mutBorrow hw
      obtain ⟨d, hd, hdS⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hd
      subst hd
      exact ⟨w₀, rfl, ⟨S, ℓ', β, u, hS, hdS, hw'⟩⟩

/-- **A mutable borrow through the hides.** -/
theorem Value.HidesG_m484A.mb_back {y z : Value} (h : Value.HidesG_m484A y z) :
    ∀ {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w' : Value},
      z = .mutBorrow ℓ α₀ α τ_p_0 τ_p w' →
      ∃ w, y = .mutBorrow ℓ α₀ α τ_p_0 τ_p w ∧ Value.HidesG_m484A w w' := by
  induction h with
  | refl => exact fun he => ⟨_, he, .refl⟩
  | tail _ h₁ ih =>
      intro ℓ α₀ α τ_p_0 τ_p w' he
      subst he
      obtain ⟨w₁, rfl, hw₁⟩ := h₁.mb_back
      obtain ⟨w, rfl, hw⟩ := ih rfl
      exact ⟨w, rfl, hw.tail hw₁⟩

/-- **The hides lower the BC view** (in every context, at every index): a hidden shared loan's
    view is below the visible one (`Value.toBC_hidden_subtype_visible`), lifted through the write
    (`Write.subtype_back_le`). -/
theorem Value.HidesG_m484A.variantsWf {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {w w' : Value}
    (h : Value.HidesG_m484A w w') (hvw : w.VariantsWf D Δ) : w'.VariantsWf D Δ := by
  induction h with
  | refl => exact hvw
  | tail _ h₁ ih =>
      obtain ⟨S, ℓ, β, u, -, hr, hw⟩ := h₁
      refine hw.variantsWf ih (.of_children (fun _ _ _ _ _ => nofun) fun e c hc => ?_)
      cases e with
      | deref | bot | var | cycle | field | ifThenElse => simp [Value.childAt] at hc
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact (ih.read hr).child (e := .loan) rfl

/-- **The hides lower the BC view** (in every context, at every index): a hidden shared loan's
    view is below the visible one (`Value.toBC_hidden_subtype_visible`), lifted through the write
    (`Write.subtype_back_le`). -/
theorem Value.HidesG_m484A.toBC_le {D : BC.DeclCtx} {Δ : TyVarCtx} {w w' : Value}
    (h : Value.HidesG_m484A w w') (hvw : w.VariantsWf D Δ.toBC) :
    ∀ (Γ : BC.LftCtx) (Α : BC.LftSet), BC.Subtype D Δ.toBC Γ Α w'.toBC w.toBC := by
  induction h with
  | refl => exact fun _ _ => BC.SubtypeM.refl
  | tail hp h₁ ih =>
      intro Γ Α
      obtain ⟨S, ℓ, β, u, -, hr, hw⟩ := h₁
      exact BC.Subtype.trans (Write.subtype_back_le hw hr
        (fun _ => Value.toBC_hidden_subtype_visible) (Value.HidesG_m484A.variantsWf hp hvw) Α)
        (ih Γ Α)

/-- Proof-only (round m484A): **an HDEMOTE candidate of the fold pass** (FHIDE-X then P-DEMOTE):
    in a current-frame binding `i`, inside the field `k` of a folded value read at the folded spine
    `Q`, a live reservation at the loan spine `R₁` of the field whose current `v_c` has covered
    hides `v'_c` (`Value.HidesCovG_m484A` at the reservation's filtered index
    `filterLe a₀ (alphaAt … vs[k] R₁)`; a hidden loan may lie below a mutable borrow of the
    current), `v'_c` forgettable inside and BC-below the promise at `∅`,
    and the de-reserved field re-checked against the fold's field type. With no hide it is
    P-DEMOTE's data (`Env.DemoteStepAtDepthFG` with the visibility flag kept). -/
def Env.PassHDemCand_m484A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (R₁ : PathElems) (ℓ : LoanId) (a₀ : Lifetime) (a : Option Lifetime) (τ_p : BC.Ty)
    (v_c : Value) (vis : Bool) (b₀ : Lifetime) (b : Option Lifetime) (τ_f : BC.Ty)
    (τs_f : List BC.Ty) (v'_c : Value),
    i < Ω.curFrame.bindings.length ∧ Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    vs[k].LoanSpineAlong false R₁ ∧
    Read vs[k] R₁ (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f) ∧
    Value.HidesCovG_m484A (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) (some a₀)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] R₁)) v_c v'_c ∧
    Forgettable D Δ (Env.hctx Γ Ω) ∅ true v'_c ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v'_c.toBC τ_p ∧
    ∀ f' : Value,
      Write vs[k] R₁ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f) f' →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
            f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]

/-- **The HDEMOTE leaf**: Subtype-ReservedLoan with `res' = false` (`α' = ∅`), the current rewritten
    at the reservation's filtered index. -/
theorem Subtype.hdemote_m484A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {ℓ : LoanId} {a₀ b₀ : Lifetime} {a b : Option Lifetime}
    {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c v'_c : Value} {vis : Bool}
    (hc : Subtype D Δ Γ (BC.LftSet.filterLe Γ (some a₀) Α) (insert ℓ Λ) v_c v'_c)
    (hseq : subtypeSequence D Δ Γ Α τ_f τs)
    (hfg : Forgettable D Δ Γ ∅ true v'_c) (hsub : BC.Subtype D Δ.toBC Γ ∅ v'_c.toBC τ_p)
    (hvis : vis = false → BC.LftDead Γ b) :
    Subtype D Δ Γ Α Λ (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs)
      (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs) :=
  .resLoan rfl rfl (.deadLe (.emptyDead rfl)) .refl BC.SubtypeM.refl hc (List.prefix_refl _)
    hseq (fun _ => .emptyDead rfl) (fun _ => hfg) (fun _ => hsub) hvis

/-- **The rider of HDEMOTE** (round m126D's `Value.MbFoldBackLeK_m126D`): a mutable borrow of the
    de-reserved node is the reservation's, at the same position, its content with the hides below
    it — so its kill-step typings are kept (`Value.HidesG_m484A.toBC_le`); a fold of the reservation
    hiding a chain above it is kept by the hides; a variable payload of the new node is the
    reservation's. -/
theorem Value.MbFoldBackLeK_m126D.hdemote_m484A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {ℓ : LoanId} {a₀ b₀ : Lifetime}
    {a b : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_f : List BC.Ty} {v_c v'_c : Value} {vis : Bool}
    (hh : Value.HidesG_m484A v_c v'_c)
    (hvr : (Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).VariantsWf D Δ.toBC) :
    Value.MbFoldBackLeK_m126D D Δ Γh (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f)
      (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f) := by
  refine ⟨fun R ℓ' α₀ a' τ_p_0 τ_p' w' hr => ?_, fun R name w hr => ?_⟩
  · cases R with
    | nil => cases Read.det hr (.base rfl rfl)
    | cons e R' =>
        obtain ⟨d, hd, hdR⟩ := Read.cons_iff.mp hr
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hd
            subst hd
            obtain ⟨y, hy, hhy⟩ := hh.read_back hdR
            obtain ⟨w, rfl, hww⟩ := hhy.mb_back rfl
            refine ⟨.loan :: R', w, Read.cons_iff.mpr ⟨v_c, rfl, hy⟩, fun τ ht => ?_,
              fun μ ch hi => ?_⟩
            · unfold HasType at ht ⊢
              exact BC.Subtype.trans (hww.toBC_le (D := D) (Δ := Δ)
                ((hvr.read ((Read.cons_iff (e := .loan)).mpr ⟨v_c, rfl, hy⟩)).child (e := .deref) rfl) _ _)
                ht
            · obtain ⟨Q_f, e', S', T, n, αs, τs, υs, ηs, ζ, φ, hQ, hrf, hη⟩ := hi
              cases Q_f with
              | nil => cases Read.det hrf (.base rfl rfl)
              | cons e₁ Q₁ =>
                  obtain ⟨c₁, hc₁, hcr₁⟩ := Read.cons_iff.mp hrf
                  cases e₁ with
                  | loan =>
                      simp only [Value.childAt, Option.some.injEq] at hc₁
                      subst hc₁
                      obtain ⟨y', hy', hhy'⟩ := hh.read_fwd hcr₁
                      rw [hhy'.fold_eq] at hy'
                      exact ⟨.loan :: Q₁, e', S', T, n, αs, τs, υs, ηs, ζ, φ, hQ,
                        Read.cons_iff.mpr ⟨v'_c, rfl, hy'⟩, hη⟩
                  | var | deref | cycle | bot | field | ifThenElse =>
                      simp [Value.childAt] at hc₁
        | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd
  · cases R with
    | nil => cases Read.det hr (.base rfl rfl)
    | cons e R' =>
        obtain ⟨d, hd, hdR⟩ := Read.cons_iff.mp hr
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hd
            subst hd
            obtain ⟨y, hy, hhy⟩ := hh.read_back hdR
            obtain rfl := hhy.eq_of_var
            exact ⟨.loan :: R', Read.cons_iff.mpr ⟨v_c, rfl, hy⟩⟩
        | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hd

/-- **HDEMOTE is a move of the fold pass** (round m484A; FHIDE-X then P-DEMOTE in one current-frame
    rewrite of a folded field): a Reorg-Subtype (`Env.foldFieldRewrite_reorg_at_m109C` with the
    HDEMOTE leaf) keeping full `sim_inv` (`Env.RetargetFacts.simInvariantCur_m144A`; F‴ₕ by
    `Env.FksViewHidUnprot_m112D.rewriteNV_m375B` with the rider
    `Value.MbFoldBackLeK_m126D.hdemote_m484A`), the visible dead pins (the write is invisible), the
    caller-frame facts, the carry (the outer frames are kept); it lowers `rlTrueCount`. -/
theorem fold_pass_hdemCand_m484A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) (hcand : Env.PassHDemCand_m484A D Δ Γ₀ Ω) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.rlTrueCount < Ω.rlTrueCount := by
  obtain ⟨i, x, root, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, R₁, ℓ, a₀, a, τ_p, v_c, vis, b₀,
    b, τ_f, τs_f, v'_c, hcur, hget, hQs, hrK, hP, hrN, hhs, hfg, hsub, hre⟩ := hcand
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ₀ Ω
  set ΑN := Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q) vs[k] R₁
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQs
  obtain ⟨hwff, -⟩ := hwfK.foldedField hk
  have hwfu := Value.WellFormed.read_at_spine hrN hwff (Value.LoanSpineAlong.foldedSpine R₁ hP)
  have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hrAll : Read root (Q ++ .field k :: R₁) (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f) :=
    hrK.append (.fieldAdt rfl hget' rfl hrN)
  have hEr : EnvRead Ω ⟨i, Q ++ .field k :: R₁⟩
      (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f) := .base hl hrAll
  have hrc : EnvRead Ω ⟨i, (Q ++ .field k :: R₁) ++ [.loan]⟩ v_c :=
    EnvRead.append hEr (Read.cons_iff.mpr ⟨v_c, rfl, .base rfl rfl⟩)
  have hHLc : v_c.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ₀ Ω η).mpr (.inr (hrc.hidden_subset η hη))
  obtain ⟨-, h2, h3, hvc, -, hcp, hseq, -, hvis, h10, h11, h12⟩ := hwfu
  obtain ⟨hwf'c, -, -, hsc⟩ := hhs.facts hD hvc hHLc
  have hcΛ : v_c.loanSet ⊆ insert ℓ Ω.loanSet := fun ℓ' h =>
    Finset.mem_insert_of_mem (hrc.loanSet_subset h)
  obtain ⟨f', hwP⟩ := read_write_exists hrN (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
  have hal : (Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hhs' := hhs.toHidesG
  /- the new node: well formed, valid, anchors kept -/
  have hX : (Value.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f).WellFormed D Δ Γh ΑN :=
    ⟨.deadLe (.emptyDead rfl), h2, h3, hwf'c, BC.Subtype.toCompat_target hD hsub h10, hcp, hseq,
      fun _ => ⟨.emptyDead rfl, hsub, hfg⟩, hvis, h10, h11, h12⟩
  have hXal : (Value.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f).AllValidLifetimes Γh := by
    obtain ⟨ha₀, -, hb₀, hb, halc, hτp, hτf, hτs⟩ := hal
    exact ⟨ha₀, .inl rfl, hb₀, hb, hhs'.allValid halc, hτp, hτf, hτs⟩
  have hanc : (∀ Γa : BC.LftCtx,
      (Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).AnchorsDead Γa) → ∀ {Γa : BC.LftCtx},
      ((Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).AnchorsDead Γa →
        (Value.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f).AnchorsDead Γa) ∧
      ((Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).AnchorsContained Γa →
        (Value.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f).AnchorsContained Γa) :=
    fun _ {Γa} => ⟨fun h => hhs'.anchors.1 h, fun h => ⟨hhs'.anchors.1 h.1, hhs'.anchors.2 h.2⟩⟩
  obtain ⟨hreorg, -, -, -, hto, hb, hhid, hancE⟩ := Env.foldFieldRewrite_reorg_at_m109C hwf hhw
    hinv.borrowDepAcyclic hinv.closedCycles hk hget hQs hrK hwK hwfK hP hrN hwP
    (Subtype.hdemote_m484A (hsc _ hcΛ) hseq hfg hsub hvis) hX hXal hanc (hre f' hwP)
  have hwAll : Write root (Q ++ .field k :: R₁)
      (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f) out :=
    Write.append hrK (.fieldAdt rfl hget' rfl rfl hwP) hwK
  have hto' : out.toBC = root.toBC := hwK.toBC_congr hrK (Value.toBC_wrapFoldedField k _)
  have hout : (Ω.update i out).outFrames = Ω.outFrames := Env.outFrames_update_of_lt Ω i out hcur
  have hPf := Value.LoanSpineAlong.foldedSpine R₁ hP
  have hvar : PathElem.var ∉ Q ++ .field k :: R₁ := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQs.var_bot_not_mem.1, hPf.var_bot_not_mem.1⟩
  have hres : root.ResKept out := Write.resKept_of_kept hwAll hrAll fun r hr' => by
    simp only [Value.resFalseLoans, Bool.false_eq_true, ↓reduceIte, List.nil_append,
      List.singleton_append, List.mem_cons] at hr' ⊢
    exact .inr (hhs'.resKept r hr')
  have hf := Env.RetargetFacts.updateCur hhw hinv.outerRevealedCovered hget hcur hb hhid hto' hres
  /- F‴ₕ at the target: a node rewrite on a folded spine, inside a folded field (invisible) -/
  have hKs : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).FoldedSpineAlong (.field k :: R₁) :=
    ⟨vs[k], hget', hPf⟩
  have hsp : root.FoldedSpineAlong (Q ++ .field k :: R₁) :=
    (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr ⟨hQs, hKs⟩
  have hnvAll : ∀ R' : PathElems, ¬ root.VisibleAlong ((Q ++ .field k :: R₁) ++ R') := by
    intro R' hvis'
    have hu := ((Read.visibleAlong_append hrK _).mp (by simpa using hvis')).2
    simp [Value.VisibleAlong] at hu
  have hmb := Value.MbFoldBackLeK_m126D.hdemote_m484A (D := D) (Δ := Δ) (Γh := Γh) (ℓ := ℓ)
    (a₀ := a₀) (b₀ := b₀) (a := a) (b := b) (τ_p := τ_p) (τ_f := τ_f) (τs_f := τs_f) (vis := vis) hhs'
    (hwf.toWellFormed.variantsWf _ _ hEr)
  have hfva : Env.FksViewHidUnprot_m112D D Δ Γ₀ (Ω.update i out) := by
    have hI := Env.SimInvariant.toEC_m90I hinv
    have hsrc : Env.FksViewHidUnprot_m112D D Δ Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hI.fksViewHidUnprot
    have hp2 : Env.HiddenPinned2 Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hI.hiddenPinned2
    have hp2V : Env.CurHiddenPinned2V Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V
    exact hsrc.rewriteNV_m375B hp2 hp2V (Value.WellFormed.cons_hidden hD (hwf.bindingsWf _ hmem))
      hcur hget (fun a => by rw [hhid]) (fun p => by rw [hancE]) hsp
      (fun R' _ _ _ _ _ _ _ => hnvAll R') hrAll hwAll hmb
  have hinv' : Env.SimInvariant D Δ Γ₀ [] (Ω.update i out) :=
    hf.simInvariantCur_m144A hinv (Env.update_rest hget out) hcur
      (hfvf := fun _ => by simpa [Env.consAnonList] using hfva)
      (hpin2V := (by simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V :
        Env.CurHiddenPinned2V Γ₀ Ω).writeBlocker
        (EnvWrite.base (π := ⟨i, Q ++ .field k :: R₁⟩) hl hwAll rfl)
        (fun _ => by simp [Value.PinBlocks]) (fun _ _ _ _ _ _ he => by cases he)
        (fun a => by rw [hhid]) (fun p => by rw [hancE]))
  have hew : EnvWrite Ω ⟨i, Q ++ .field k :: R₁⟩
      (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f) (Ω.update i out) :=
    .base hl hwAll rfl
  have hnvW : ¬ (Ω.update i out).VisiblePath ⟨i, Q ++ .field k :: R₁⟩ := by
    rintro ⟨x', v, hv, hvis'⟩
    change (Ω.update i out).bindings[i]? = _ at hv
    rw [Env.bindings_update Ω i out hget, List.getElem?_set_self
      (List.getElem?_eq_some_iff.mp hget).1] at hv
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv)
    change out.VisibleAlong (Q ++ .field k :: R₁) at hvis'
    have hrK' : Read out Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) :=
      hwK.readback
    have hu := ((Read.visibleAlong_append hrK' _).mp hvis').2
    simp [Value.VisibleAlong] at hu
  have hdvp' := hdvp.write_notVisible_m282B hew hnvW (fun _ _ _ _ _ he => by cases he)
  have hfrm : Call.Env.FoldPassFramed Ω (Ω.update i out) :=
    Call.Env.FoldPassFramed.of_write hget hrAll hwAll (fun hi => absurd hcur (by omega)) hvar
      hmb.2
  have hrl : (Ω.update i out).rlTrueCount < Ω.rlTrueCount := by
    have hcnt := hhs'.rlTrueCount_eq
    have h₁ := Write.rlTrueCount_add hwP hrN
    have h₂ := Write.rlTrueCount_add hwK hrK
    have h₃ := Values.rlTrueCount_set (x := f') hget'
    simp only [Value.rlTrueCount] at h₁ h₂
    have henv := EnvWrite.rlTrueCount_add (π := ⟨i, []⟩) (nv := out) (.base hl (.base rfl rfl))
      (.base hl (Write.base rfl rfl) rfl)
    change (Ω.update i out).rlTrueCount + root.rlTrueCount = Ω.rlTrueCount + out.rlTrueCount at henv
    omega
  have h0 : Env.FoldPassStep0 D Δ Γ₀ A Ω (Ω.update i out) :=
    ⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hancE], hfrm⟩
  exact ⟨_, ⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hancE], hfrm,
    fun _ _ _ hL _ _ _ =>
      (Env.FoldPassCarry.of_outFrames_eq hout hhid (fun q => by rw [hancE])).toX hL,
    .single_move h0 (.cur hout), Env.ffOrBS_m533B hinv'⟩, hrl⟩

/-! ### SLR-DEMOTE at any current-frame reservation (no crossing clause) -/

/-- **The data of SLR-DEMOTE with hides at any loan spine of the current** (round m484A; the proof of
    `Env.slrData_m453B` with `Value.HidesCovG_m484A`: a hidden loan may lie below a mutable borrow of
    the current). -/
theorem Env.slrDataG_m484A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String} {root : Value}
    {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {k : Nat} (hk : k < vs.length) {P : PathElems} {ℓ : LoanId} {a₀ b₀ : Lifetime}
    {a b γ : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_f : List BC.Ty} {v_c v'_c : Value}
    {vis : Bool}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hP : vs[k].LoanSpineAlong false P)
    (hrN : Read vs[k] P (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f))
    (hγ : BC.LftValid (Env.hctx Γ Ω) γ)
    (hhs : Value.HidesCovG_m484A (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) (some a₀)
      (insert γ (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P)))
      v_c v'_c)
    (hfg : Forgettable D Δ (Env.hctx Γ Ω) ∅ true v'_c)
    (hsub : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v'_c.toBC τ_p)
    (hre : ∀ (ℓn : LoanId) (f' : Value),
      Write vs[k] P (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)) f' →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
            f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    ∃ (ℓn : LoanId) (f' out : Value),
      Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
      (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
      Write vs[k] P (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)) f' ∧
      ℓn ∉ Ω.loanSet ∧ ℓn ∉ (Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).loanSet ∧ Value.HidesG_m484A v_c v'_c ∧
      Subtype D Δ (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) (some a₀)
        (insert γ (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P))) (insert ℓ (insert ℓn Ω.loanSet)) v_c v'_c ∧
      subtypeSequence D Δ (Env.hctx Γ Ω) (insert γ (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P)) τ_f τs_f ∧
      (vis = false → BC.LftDead (Env.hctx Γ Ω) b) ∧
      (Value.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)).WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) ∧
      (Value.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)).AllValidLifetimes (Env.hctx Γ Ω) ∧
      ((∀ Γa : BC.LftCtx, (Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).AnchorsDead Γa) → ∀ {Γa : BC.LftCtx},
        ((Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).AnchorsDead Γa → (Value.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)).AnchorsDead Γa) ∧
        ((Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).AnchorsContained Γa → (Value.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)).AnchorsContained Γa)) ∧
      (∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
            f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) := by
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω
  set ΑN := Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q) vs[k] P
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  obtain ⟨hwff, -⟩ := hwfK.foldedField hk
  have hwfu := Value.WellFormed.read_at_spine hrN hwff (Value.LoanSpineAlong.foldedSpine P hP)
  have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hrAll : Read root (Q ++ .field k :: P) (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f) :=
    hrK.append (.fieldAdt rfl hget' rfl hrN)
  have hEr : EnvRead Ω ⟨i, Q ++ .field k :: P⟩ (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f) :=
    .base hl hrAll
  have hrc : EnvRead Ω ⟨i, (Q ++ .field k :: P) ++ [.loan]⟩ v_c :=
    EnvRead.append hEr (Read.cons_iff.mpr ⟨v_c, rfl, .base rfl rfl⟩)
  have hHLc : v_c.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrc.hidden_subset η hη))
  obtain ⟨h1, h2, h3, hvc, -, hcp, hseq, -, hvis, h10, h11, h12⟩ := hwfu
  have hsubF : BC.LftSet.filterLe Γh (some a₀) ΑN ⊆
      BC.LftSet.filterLe Γh (some a₀) (insert γ ΑN) := fun β hβ => by
    rw [BC.LftSet.mem_filterLe] at hβ ⊢
    obtain ⟨h₁, h₂, γ'', hγ'', h₃⟩ := hβ
    exact ⟨h₁, h₂, γ'', Finset.mem_insert_of_mem hγ'', h₃⟩
  obtain ⟨hwf'c, -, hloans, hsc⟩ := hhs.facts hD (hvc.mono_alpha hsubF) hHLc
  obtain ⟨ℓn, hℓn⟩ := exists_freshLoanSet
    (Ω.loanSet ∪ (Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).loanSet)
  have hfr : ℓn ∉ Ω.loanSet := fun h => hℓn (Finset.mem_union_left _ h)
  have hfr' : ℓn ∉ (Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).loanSet := fun h =>
    hℓn (Finset.mem_union_right _ h)
  have hcΛ : v_c.loanSet ⊆ insert ℓ (insert ℓn Ω.loanSet) := fun ℓ' h =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hrc.loanSet_subset h))
  have hseq' : subtypeSequence D Δ Γh (insert γ ΑN) τ_f τs_f :=
    hseq.relax_alpha fun β hβ => ⟨β, Finset.mem_insert_of_mem hβ, BC.LftLe.refl⟩
  obtain ⟨f', hwP⟩ := read_write_exists hrN
    (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f))
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
  have hal : (Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hhs' := hhs.toHidesG
  have halc' : v'_c.AllValidLifetimes Γh := by
    obtain ⟨-, -, -, -, halc, -⟩ := hal
    exact hhs'.allValid halc
  refine ⟨ℓn, f', out, hwK, hwfK, hwP, hfr, hfr', hhs', hsc _ hcΛ, hseq', hvis, ?_, ?_, ?_,
    hre ℓn f' hwP⟩
  · -- the new node's well-formedness at the node's index
    refine ⟨fun h => absurd h (by decide), ?_⟩
    simp only [if_true]
    exact ⟨.deadLe (.emptyDead rfl), h2, h3, hwf'c,
      BC.Subtype.toCompat_target hD hsub h10, hcp, hseq',
      fun _ => ⟨.emptyDead rfl, hsub, hfg⟩, hvis, h10, h11, h12⟩
  · obtain ⟨ha₀, -, hb₀, hb, -, hτp, hτf, hτs⟩ := hal
    exact ⟨hγ, ha₀, .inl rfl, hb₀, hb, halc', hτp, hτf, hτs⟩
  · intro _ Γa
    exact ⟨fun h => hhs'.anchors.1 h, fun h => ⟨hhs'.anchors.1 h.1, hhs'.anchors.2 h.2⟩⟩


/-- Proof-only (round m484A): **an SLR-DEMOTE candidate anywhere in the current frame**: the data of
    `Env.slrDataG_m484A` (hides at any loan spine of the current) at a live reservation of a folded
    field of ANY current-frame binding, with
    NO clause on the mutable borrows crossed above it (the pass's `Env.PassSlrCand_m453B` asks the
    reservation on the subject's path and no mutable borrow crossed in the field above it; both are
    read only by its F‴ₕ back-transport, which `fold_pass_slrCandG_m484A` replaces by
    `Env.FksViewHidUnprot_m112D.rewriteNV_m375B`). -/
def Env.PassSlrCandG_m484A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (R₁ : PathElems) (ℓ : LoanId) (a₀ : Lifetime) (a : Option Lifetime) (τ_p : BC.Ty)
    (v_c : Value) (vis : Bool) (b₀ : Lifetime) (b : Option Lifetime) (τ_f : BC.Ty)
    (τs_f : List BC.Ty) (γ : Option Lifetime) (v'_c : Value),
    i < Ω.curFrame.bindings.length ∧ Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    vs[k].LoanSpineAlong false R₁ ∧
    Read vs[k] R₁ (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f) ∧
    BC.LftValid (Env.hctx Γ Ω) γ ∧
    Value.HidesCovG_m484A (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) (some a₀)
      (insert γ (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] R₁)))
      v_c v'_c ∧
    Forgettable D Δ (Env.hctx Γ Ω) ∅ true v'_c ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v'_c.toBC τ_p ∧
    ∀ (ℓn : LoanId) (f' : Value),
      Write vs[k] R₁ (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)) f' →
      ∀ T_d, D.HasTypeDecl T T_d →
        ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
          BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
            f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]

/-- The pass's subject-path SLR-DEMOTE candidate is one of the general candidates. -/
theorem Env.PassSlrCand_m453B.toG_m484A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {π_b : Path} {x : String} {root : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root)) (hpa : root.PinAlong π_b.projs)
    (h : Env.PassSlrCand_m453B D Δ Γ Ω root π_b) : Env.PassSlrCandG_m484A D Δ Γ Ω := by
  obtain ⟨Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, R₁, R₂, ℓ, a₀, a, τ_p, v_c, vis, b₀, b, τ_f,
    τs_f, γ, v'_c, hπ, hrK, hP, -, hrN, hγ, hhs, hfg, hsub, hre⟩ := h
  have hpa' : root.PinAlong (Q ++ .field k :: (R₁ ++ .loan :: R₂)) := hπ ▸ hpa
  exact ⟨π_b.pos, x, root, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, R₁, ℓ, a₀, a, τ_p, v_c, vis,
    b₀, b, τ_f, τs_f, γ, v'_c, hcur, hget,
    Value.PinAlong.foldedSpine Q (Value.PinAlong.prefix hpa'), hrK, hP, hrN, hγ, hhs.toG_m484A,
    hfg, hsub, hre⟩

/-- **Reads in SLR-DEMOTE's written node** (`Value.slr_read_back_m453B` with `Value.HidesG_m484A`):
    the node itself, the settled loan below it, or, one `loan` further down, a node of the
    overwritten reservation's current, with hides inside it. -/
theorem Value.slr_read_backG_m484A {ℓn ℓ : LoanId} {a₀ b₀ : Lifetime} {a b γ : Option Lifetime}
    {τ_p τ_f : BC.Ty} {τs_f : List BC.Ty} {v_c v'_c : Value} {vis : Bool}
    (hh : Value.HidesG_m484A v_c v'_c) {R : PathElems} {y' : Value}
    (hr : Read (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)) R y') :
    (R = [] ∧ y' = .shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)) ∨
    (R = [.loan] ∧ y' = .resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f) ∨
    ∃ R', R = .loan :: .loan :: R' ∧ ∃ y,
      Read (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f) (.loan :: R') y ∧
        Value.HidesG_m484A y y' := by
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

/-- **The rider of SLR-DEMOTE** (round m126D's `Value.MbFoldBackLeK_m126D`): a mutable borrow of the
    new node is the reservation's one `loan` up, its content with the hides below it (its kill-step
    typings kept); the folds hiding a chain are kept; a variable payload of the new node is the
    reservation's. -/
theorem Value.MbFoldBackLeK_m126D.slr_m484A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {ℓn ℓ : LoanId} {a₀ b₀ : Lifetime}
    {a b γ : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_f : List BC.Ty} {v_c v'_c : Value} {vis : Bool}
    (hh : Value.HidesG_m484A v_c v'_c)
    (hvr : (Value.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f).VariantsWf D Δ.toBC) :
    Value.MbFoldBackLeK_m126D D Δ Γh (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f)
      (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)) := by
  refine ⟨fun R ℓ' α₀ a' τ_p_0 τ_p' w' hr => ?_, fun R name w hr => ?_⟩
  · rcases Value.slr_read_backG_m484A (a := a) (v_c := v_c) hh hr with ⟨-, he⟩ | ⟨-, he⟩ |
      ⟨R', rfl, y, hy, hhy⟩
    · cases he
    · cases he
    · obtain ⟨w, rfl, hww⟩ := hhy.mb_back rfl
      refine ⟨.loan :: R', w, hy, fun τ ht => ?_, fun μ ch hi => ?_⟩
      · unfold HasType at ht ⊢
        exact BC.Subtype.trans (hww.toBC_le (D := D) (Δ := Δ)
          ((hvr.read hy).child (e := .deref) rfl) _ _) ht
      · obtain ⟨Q_f, e', S', T, n, αs, τs, υs, ηs, ζ, φ, hQ, hrf, hη⟩ := hi
        cases Q_f with
        | nil => cases Read.det hrf (.base rfl rfl)
        | cons e₁ Q₁ =>
            obtain ⟨c₁, hc₁, hcr₁⟩ := Read.cons_iff.mp hrf
            cases e₁ with
            | loan =>
                simp only [Value.childAt, Option.some.injEq] at hc₁
                subst hc₁
                obtain ⟨y', hy', hhy'⟩ := hh.read_fwd hcr₁
                rw [hhy'.fold_eq] at hy'
                simp only [List.cons_append, List.cons.injEq, true_and] at hQ
                refine ⟨.loan :: .loan :: Q₁, e', S', T, n, αs, τs, υs, ηs, ζ, φ, by rw [hQ]; rfl,
                  Read.cons_iff.mpr ⟨_, rfl, Read.cons_iff.mpr ⟨v'_c, rfl, hy'⟩⟩, hη⟩
            | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc₁
  · rcases Value.slr_read_backG_m484A (a := a) (v_c := v_c) hh hr with ⟨-, he⟩ | ⟨-, he⟩ |
      ⟨R', rfl, y, hy, hhy⟩
    · cases he
    · cases he
    · obtain rfl := hhy.eq_of_var
      exact ⟨_, hy⟩

/-- **SLR-DEMOTE at any current-frame reservation is a move of the fold pass** (round m484A; the
    generalization of `fold_pass_slrCand_m453B`): the same Reorg-Subtype and `sim_inv` carry, with
    F‴ₕ by `Env.FksViewHidUnprot_m112D.rewriteNV_m375B` (rider `Value.MbFoldBackLeK_m126D.slr_m484A`)
    instead of the End kit's back-transport, so no clause on the borrows crossed above the
    reservation is read; it lowers `rlTrueCount`. -/
theorem fold_pass_slrCandG_m484A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) (hcand : Env.PassSlrCandG_m484A D Δ Γ₀ Ω) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.rlTrueCount < Ω.rlTrueCount := by
  obtain ⟨i, x, root, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, R₁, ℓ, a₀, a, τ_p, v_c, vis, b₀,
    b, τ_f, τs_f, γ, v'_c, hcur, hget, hQs, hrK, hP, hrN, hγ, hhs, hfg, hsub, hre⟩ := hcand
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  obtain ⟨ℓn, f', out, hwK, hwfK, hwP, hfr, hfr', hhs', hsc, hseq', hvis, hX, hXal, hanc, hre'⟩ :=
    Env.slrDataG_m484A hwf hk hget hQs hrK hP hrN hγ hhs hfg hsub hre
  obtain ⟨hreorg, -, -, -, hto, hb, hhid, hancE⟩ := Env.foldFieldRewrite_reorg_at_m109C hwf hhw
    hinv.borrowDepAcyclic hinv.closedCycles hk hget hQs hrK hwK hwfK hP hrN hwP
    (Subtype.slrDemote_m453B hfr hfr' hsc hseq' hfg hsub hvis) hX hXal hanc hre'
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hrAll : Read root (Q ++ .field k :: R₁) (.resLoan true ℓ a₀ a τ_p v_c vis b₀ b τ_f τs_f) :=
    hrK.append (.fieldAdt rfl hget' rfl hrN)
  have hwAll : Write root (Q ++ .field k :: R₁)
      (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)) out :=
    Write.append hrK (.fieldAdt rfl hget' rfl rfl hwP) hwK
  have hew : EnvWrite Ω ⟨i, Q ++ .field k :: R₁⟩
      (.shrLoan true ℓn γ (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f)) (Ω.update i out) :=
    .base hl hwAll rfl
  have hto' : out.toBC = root.toBC := hwK.toBC_congr hrK (Value.toBC_wrapFoldedField k _)
  have hout : (Ω.update i out).outFrames = Ω.outFrames := Env.outFrames_update_of_lt Ω i out hcur
  have hPf := Value.LoanSpineAlong.foldedSpine R₁ hP
  have hvar : PathElem.var ∉ Q ++ .field k :: R₁ := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQs.var_bot_not_mem.1, hPf.var_bot_not_mem.1⟩
  have hres : root.ResKept out := Write.resKept_of_kept hwAll hrAll fun r hr' => by
    simp only [Value.resFalseLoans, Bool.false_eq_true, ↓reduceIte, List.nil_append,
      List.singleton_append, List.mem_cons] at hr' ⊢
    exact .inr (hhs'.resKept r hr')
  have hf := Env.RetargetFacts.updateCur hhw hinv.outerRevealedCovered hget hcur hb hhid hto' hres
  have hKs : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).FoldedSpineAlong (.field k :: R₁) :=
    ⟨vs[k], hget', hPf⟩
  have hsp : root.FoldedSpineAlong (Q ++ .field k :: R₁) :=
    (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr ⟨hQs, hKs⟩
  have hnvAll : ∀ R' : PathElems, ¬ root.VisibleAlong ((Q ++ .field k :: R₁) ++ R') := by
    intro R' hvis'
    have hu := ((Read.visibleAlong_append hrK _).mp (by simpa using hvis')).2
    simp [Value.VisibleAlong] at hu
  have hmb := Value.MbFoldBackLeK_m126D.slr_m484A (D := D) (Δ := Δ) (Γh := Env.hctx Γ₀ Ω) (ℓn := ℓn)
    (ℓ := ℓ) (a₀ := a₀) (b₀ := b₀) (a := a) (b := b) (γ := γ) (τ_p := τ_p) (τ_f := τ_f)
    (τs_f := τs_f) (vis := vis) hhs'
    (hwf.toWellFormed.variantsWf _ _ (EnvRead.base (π := ⟨i, Q ++ .field k :: R₁⟩) hl hrAll))
  have hfva : Env.FksViewHidUnprot_m112D D Δ Γ₀ (Ω.update i out) := by
    have hI := Env.SimInvariant.toEC_m90I hinv
    have hsrc : Env.FksViewHidUnprot_m112D D Δ Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hI.fksViewHidUnprot
    have hp2 : Env.HiddenPinned2 Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hI.hiddenPinned2
    have hp2V : Env.CurHiddenPinned2V Γ₀ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V
    exact hsrc.rewriteNV_m375B hp2 hp2V (Value.WellFormed.cons_hidden hD (hwf.bindingsWf _ hmem))
      hcur hget (fun a => by rw [hhid]) (fun p => by rw [hancE]) hsp
      (fun R' _ _ _ _ _ _ _ => hnvAll R') hrAll hwAll hmb
  have hinv' : Env.SimInvariant D Δ Γ₀ [] (Ω.update i out) :=
    hf.simInvariantCur_m144A hinv (Env.update_rest hget out) hcur
      (hfvf := fun _ => by simpa [Env.consAnonList] using hfva)
      (hpin2V := (by simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V :
        Env.CurHiddenPinned2V Γ₀ Ω).writeOfSub_m216A hget hrAll hwAll hhid
        (fun p => by rw [hancE])
        fun U ℓ' α₀' b' τ0 τp w hmU hal _ _ => by
          exfalso
          cases U with
          | nil => cases Read.det (.base rfl rfl) hmU
          | cons e U' =>
              obtain ⟨d, hd, hdU⟩ := Read.cons_iff.mp hmU
              cases e with
              | deref | bot | var | cycle | field _ | ifThenElse => simp [Value.childAt] at hd
              | loan =>
                  simp only [Value.childAt, Option.some.injEq] at hd
                  subst hd
                  cases U' with
                  | nil => cases Read.det (.base rfl rfl) hdU
                  | cons e' U'' =>
                      exact hal ((Q ++ .field k :: R₁) ++ [.loan]) e' U''
                        (.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f) (by simp)
                        (hwAll.readback.append (Read.cons_iff.mpr
                          ⟨.resLoan false ℓ a₀ none τ_p v'_c vis b₀ b τ_f τs_f, rfl,
                            .base rfl rfl⟩)) (by simp [Value.PinBlocks]))
  have hnvW : ¬ (Ω.update i out).VisiblePath ⟨i, Q ++ .field k :: R₁⟩ := by
    rintro ⟨x', v, hv, hvis'⟩
    change (Ω.update i out).bindings[i]? = _ at hv
    rw [Env.bindings_update Ω i out hget, List.getElem?_set_self
      (List.getElem?_eq_some_iff.mp hget).1] at hv
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv)
    change out.VisibleAlong (Q ++ .field k :: R₁) at hvis'
    have hrK' : Read out Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) :=
      hwK.readback
    have hu := ((Read.visibleAlong_append hrK' _).mp hvis').2
    simp [Value.VisibleAlong] at hu
  have hdvp' := hdvp.write_notVisible_m282B hew hnvW (fun _ _ _ _ _ he => by cases he)
  have hfrm : Call.Env.FoldPassFramed Ω (Ω.update i out) :=
    Call.Env.FoldPassFramed.of_write hget hrAll hwAll (fun hi => absurd hcur (by omega)) hvar
      hmb.2
  have hrl : (Ω.update i out).rlTrueCount < Ω.rlTrueCount := by
    have hcnt := hhs'.rlTrueCount_eq
    have h₁ := Write.rlTrueCount_add hwP hrN
    have h₂ := Write.rlTrueCount_add hwK hrK
    have h₃ := Values.rlTrueCount_set (x := f') hget'
    simp only [Value.rlTrueCount] at h₁ h₂
    have henv := EnvWrite.rlTrueCount_add (π := ⟨i, []⟩) (nv := out) (.base hl (.base rfl rfl))
      (.base hl (Write.base rfl rfl) rfl)
    change (Ω.update i out).rlTrueCount + root.rlTrueCount = Ω.rlTrueCount + out.rlTrueCount at henv
    omega
  have h0 : Env.FoldPassStep0 D Δ Γ₀ A Ω (Ω.update i out) :=
    ⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hancE], hfrm⟩
  exact ⟨_, ⟨hreorg, hinv', hto, hdvp', hhid, fun q => by rw [hancE], hfrm,
    fun _ _ _ hL _ _ _ =>
      (Env.FoldPassCarry.of_outFrames_eq hout hhid (fun q => by rw [hancE])).toX hL,
    .single_move h0 (.cur hout), Env.ffOrBS_m533B hinv'⟩, hrl⟩

/-! ### The de-reservations after relaxations -/

/-- Proof-only (round m484A): **one current-frame P-RELAX** (`Env.RelaxStepAtDepthF`). -/
def Env.PassRelaxOne_m484A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω₁ : Env) : Prop :=
  ∃ i, i < Ω.curFrame.bindings.length ∧ Env.RelaxStepAtDepthF D Δ Γ i Ω Ω₁

/-- Proof-only (round m484A): **a de-reservation of the pass after any number of P-RELAX steps**:
    an HDEMOTE or a (general) SLR-DEMOTE candidate at the state reached by a run of current-frame
    P-RELAX steps (the relaxed headers re-type the fields the reservation is re-checked against: the
    multi-level relaxation of `demoteImg`'s (D5); the run of length one with P-DEMOTE is the residue's
    branch `hrd`). -/
def Env.PassDemRun_m484A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∃ Ω₁, Relation.ReflTransGen (Env.PassRelaxOne_m484A D Δ Γ) Ω Ω₁ ∧
    (Env.PassHDemCand_m484A D Δ Γ Ω₁ ∨ Env.PassSlrCandG_m484A D Δ Γ Ω₁)

/-- **A run of current-frame P-RELAX steps is a run of pass steps keeping `rlTrueCount`.** -/
theorem fold_pass_relaxRun_m484A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω Ω₁ : Env}
    (hrun : Relation.ReflTransGen (Env.PassRelaxOne_m484A D Δ Γ₀) Ω Ω₁) :
    Env.SimInvariant D Δ Γ₀ [] Ω → Env.DeadVisiblePinnedP A Ω →
      Env.FoldPassStep D Δ Γ₀ A Ω Ω₁ ∧ Ω₁.rlTrueCount = Ω.rlTrueCount := by
  induction hrun with
  | refl => exact fun hinv hdvp => ⟨Env.FoldPassStep.refl_m435A hinv hdvp, rfl⟩
  | tail _ h₁ ih =>
      intro hinv hdvp
      obtain ⟨hstep, hrl⟩ := ih hinv hdvp
      obtain ⟨i, hcur, hrx⟩ := h₁
      have hD : D.WellFormed := hstep.2.1.core.wellFormedAndLive.declsWf
      obtain ⟨hstep₁, -⟩ := fold_pass_leaf (A := A) hstep.2.1 hstep.2.2.2.1 (hrx.toLeaf hD) hcur
      exact ⟨hstep.trans hstep₁, hrx.rlTrueCount_eq.trans hrl⟩

/-- **A de-reservation run is a run of pass steps lowering `rlTrueCount`** (P-RELAX keeps it,
    `Env.RelaxStepAtDepthF.rlTrueCount_eq`; HDEMOTE / SLR-DEMOTE lower it). -/
theorem fold_pass_demRun_m484A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    (hdvp : Env.DeadVisiblePinnedP A Ω) (h : Env.PassDemRun_m484A D Δ Γ₀ Ω) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.rlTrueCount < Ω.rlTrueCount := by
  obtain ⟨Ω₁, hrun, hc⟩ := h
  obtain ⟨hstep₁, hrl₁⟩ := fold_pass_relaxRun_m484A (A := A) hrun hinv hdvp
  obtain ⟨Ω₂, hstep₂, hlt⟩ : ∃ Ω₂, Env.FoldPassStep D Δ Γ₀ A Ω₁ Ω₂ ∧
      Ω₂.rlTrueCount < Ω₁.rlTrueCount := by
    rcases hc with hc | hc
    · exact fold_pass_hdemCand_m484A hstep₁.2.1 hstep₁.2.2.2.1 hc
    · exact fold_pass_slrCandG_m484A hstep₁.2.1 hstep₁.2.2.2.1 hc
  exact ⟨Ω₂, hstep₁.trans hstep₂, by omega⟩

end BorrowCheck.LLBCA

end
