module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PendingRelease

/-!
# The run-level arrival invariant (P1 of `reports/bc3-w3-m43.md` §3; round m46, w3)

Along the cleanup run of an End phase from its entry `Ω₀`, every mutable or virtual mutable loan
outside the current frame is either a loan of `Ω₀` at the same place, or lies at or below an
*arrival point* of the run: an outer place where a give-back of the run landed, itself a loan of
`Ω₀` (`Env.RunArr_m46w3`). The landed places of the run's give-backs are then below arrival
points, which are the landing slots of the post-phase walk (`Env.LandingSlot`): this is the run
half of F-a1's release (`Env.ProgressOpen.pendingRunLanded_m41w3`).

This file has the per-write lemmas: a write creating no loan keeps the invariant
(`Env.RunArr_m46w3.write_noNew`); a write landing a value at a place at or below an arrival point
keeps it (`Env.RunArr_m46w3.write_landing`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only: a mutable or virtual mutable loan of initial lifetime `α₀` at `p` in `Ω`. -/
def Env.LoanAtE_m46w3 (Ω : Env) (p : Path) (α₀ : Lifetime) : Prop :=
  ∃ (b : BC.Binder) (r : Value), Ω.bindings[p.pos]? = some (b, r) ∧ r.LoanAt p.projs α₀

/-- A loan at `Q` is a node read at `Q` with a loan head. -/
theorem Value.loanAt_iff_read_m46w3 {v : Value} {Q : PathElems} {α₀ : Lifetime} :
    v.LoanAt Q α₀ ↔ ∃ n, Read v Q n ∧ n.LoanAt [] α₀ := by
  constructor
  · rintro (⟨vis, ℓ, α, τ_f, τs, hr⟩ | ⟨α, w, τ_f, τs, hr⟩)
    · exact ⟨_, hr, .inl ⟨vis, ℓ, α, τ_f, τs, .base rfl rfl⟩⟩
    · exact ⟨_, hr, .inr ⟨α, w, τ_f, τs, .base rfl rfl⟩⟩
  · rintro ⟨n, hr, (⟨vis, ℓ, α, τ_f, τs, hn⟩ | ⟨α, w, τ_f, τs, hn⟩)⟩
    · obtain rfl := Read.det hn (.base rfl rfl)
      exact .inl ⟨vis, ℓ, α, τ_f, τs, hr⟩
    · obtain rfl := Read.det hn (.base rfl rfl)
      exact .inr ⟨α, w, τ_f, τs, hr⟩

/-- A loan head is a mutable or virtual mutable loan. -/
theorem Value.loanAt_nil_iff_m46w3 {v : Value} {α₀ : Lifetime} :
    v.LoanAt [] α₀ ↔ (∃ vis ℓ α τ_f τs, v = .mutLoan vis ℓ α₀ α τ_f τs) ∨
      ∃ α w τ_f τs, v = .virtualMutLoan α₀ α w τ_f τs := by
  constructor
  · rintro (⟨vis, ℓ, α, τ_f, τs, hr⟩ | ⟨α, w, τ_f, τs, hr⟩)
    · exact .inl ⟨vis, ℓ, α, τ_f, τs, (Read.det hr (.base rfl rfl)).symm⟩
    · exact .inr ⟨α, w, τ_f, τs, (Read.det hr (.base rfl rfl)).symm⟩
  · rintro (⟨vis, ℓ, α, τ_f, τs, rfl⟩ | ⟨α, w, τ_f, τs, rfl⟩)
    · exact .inl ⟨vis, ℓ, α, τ_f, τs, .base rfl rfl⟩
    · exact .inr ⟨α, w, τ_f, τs, .base rfl rfl⟩

/-- Writing strictly below a node keeps a loan head (only a virtual mutable loan has a child). -/
theorem Write.loanAt_nil_back_m46w3 {y₀ n y : Value} {e : PathElem} {R : PathElems}
    (hw : Write y₀ (e :: R) n y) {α₀ : Lifetime} (h : y.LoanAt [] α₀) : y₀.LoanAt [] α₀ := by
  rw [Value.loanAt_nil_iff_m46w3] at h ⊢
  cases hw with
  | base hP => cases hP
  | virtualMutLoan hv hP hout hinner =>
      subst hv hout
      rcases h with ⟨vis, ℓ, α, τ_f, τs, h⟩ | ⟨α, w, τ_f, τs, h⟩
      · cases h
      · injection h with h1 h2
        subst h1 h2
        exact .inr ⟨_, _, _, _, rfl⟩
  | _ =>
      subst_vars
      simp at h

/-- **Back through a write creating no loan**, a loan of the written root is a loan of the
    source root. -/
theorem Value.LoanAt.write_back_m46w3 {r new r' old : Value} {P Q : PathElems} {α₀ : Lifetime}
    (hw : Write r P new r') (hold : Read r P old)
    (hno : ∀ S α, new.LoanAt S α → old.LoanAt S α) (h : r'.LoanAt Q α₀) : r.LoanAt Q α₀ := by
  obtain ⟨n, hrn, hn⟩ := Value.loanAt_iff_read_m46w3.mp h
  refine Value.loanAt_iff_read_m46w3.mpr ?_
  rcases hw.read_cases hrn with ⟨-, hs⟩ | ⟨S, rfl, hs⟩ | ⟨S, hPe, hne, o, ho, hwo⟩
  · exact ⟨n, hs, hn⟩
  · obtain ⟨m, hm, hm0⟩ :=
      Value.loanAt_iff_read_m46w3.mp (hno S α₀ (Value.loanAt_iff_read_m46w3.mpr ⟨n, hs, hn⟩))
    exact ⟨m, hold.append hm, hm0⟩
  · obtain ⟨e, S', rfl⟩ := List.exists_cons_of_ne_nil hne
    exact ⟨o, ho, hwo.loanAt_nil_back_m46w3 hn⟩

/-- The source of a write read at the written place. -/
theorem EnvRead.root_read_m46w3 {Ω : Env} {π : Path} {v : Value} (hr : EnvRead Ω π v)
    {b : BC.Binder} {r : Value} (hb : Ω.bindings[π.pos]? = some (b, r)) : Read r π.projs v := by
  cases hr with
  | base hl hrd =>
      have hl' : Ω.lookup π.pos = some r := by simp [Env.lookup, hb]
      rw [hl'] at hl
      cases hl
      exact hrd

/-- **Back through a write creating no loan**, an environment loan is one of the source. -/
theorem Env.LoanAtE_m46w3.write_back {u u' : Env} {π : Path} {old new : Value}
    (hr : EnvRead u π old) (hw : EnvWrite u π new u')
    (hno : ∀ S α, new.LoanAt S α → old.LoanAt S α) {p : Path} {α₀ : Lifetime}
    (h : Env.LoanAtE_m46w3 u' p α₀) : Env.LoanAtE_m46w3 u p α₀ := by
  obtain ⟨b, r, hb, hl⟩ := h
  by_cases hp : p.pos = π.pos
  · obtain ⟨b₀, r₀, out, h0, h1, hwr⟩ := hw.binding_cases
    rw [hp, h1] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨b₀, r₀, hp ▸ h0, hl.write_back_m46w3 hwr (hr.root_read_m46w3 h0) hno⟩
  · rw [hw.bindings_getElem?_ne hp] at hb
    exact ⟨b, r, hb, hl⟩

/-- Proof-only (round m47, w3): **a loan of the phase entry `Ω₀` at the place `p`**, in `Ω₀`'s
    coordinates `P₀`, related to `p`'s by `Value.HiddenShrErase_m45w3` (the run turns `deref`
    steps of borrows made cyclic into `cycle` steps; the closing drop erases hidden shared
    loans). -/
def Env.LoanAt₀_m47w3 (Ω₀ : Env) (p : Path) (α₀ : Lifetime) : Prop :=
  ∃ (b : BC.Binder) (r₀ : Value) (P₀ : PathElems), Ω₀.bindings[p.pos]? = some (b, r₀) ∧
    r₀.LoanAt P₀ α₀ ∧ Value.HiddenShrErase_m45w3 r₀ P₀ p.projs

/-- Proof-only (round m47, w3): **`p` is at or below an arrival point** of `A` (arrival points
    are in `Ω₀`'s coordinates). -/
def Env.BelowArr_m47w3 (Ω₀ : Env) (A : Path → Prop) (p : Path) : Prop :=
  ∃ (a : Path) (b : BC.Binder) (r₀ : Value) (Q : PathElems), A a ∧ a.pos = p.pos ∧
    Ω₀.bindings[a.pos]? = some (b, r₀) ∧ Value.HiddenShrErase_m45w3 r₀ a.projs Q ∧
    Q <+: p.projs

theorem Env.BelowArr_m47w3.mono {Ω₀ : Env} {A A' : Path → Prop} {p : Path}
    (h : Env.BelowArr_m47w3 Ω₀ A p) (hA : ∀ a, A a → A' a) : Env.BelowArr_m47w3 Ω₀ A' p :=
  let ⟨a, b, r₀, Q, ha, hpos, hb, hc, hQ⟩ := h
  ⟨a, b, r₀, Q, hA a ha, hpos, hb, hc, hQ⟩

theorem Env.BelowArr_m47w3.of_prefix {Ω₀ : Env} {A : Path → Prop} {p p' : Path}
    (h : Env.BelowArr_m47w3 Ω₀ A p) (hp : Path.IsPrefix p p') : Env.BelowArr_m47w3 Ω₀ A p' :=
  let ⟨a, b, r₀, Q, ha, hpos, hb, hc, hQ⟩ := h
  ⟨a, b, r₀, Q, ha, hpos.trans hp.1, hb, hc, hQ.trans hp.2⟩

/-- A prefix of `L ++ e :: X` is a prefix of `L` or `L ++ e :: Y` with `Y` a prefix of `X`. -/
theorem List.prefix_append_cons_cases_m47w3 {α : Type} {Q L X : List α} {e : α}
    (h : Q <+: L ++ e :: X) : Q <+: L ∨ ∃ Y, Q = L ++ e :: Y ∧ Y <+: X := by
  obtain ⟨T, hT⟩ := h
  rcases List.append_eq_append_iff.mp hT with ⟨a', hL, hrest⟩ | ⟨c', hQ, hrest⟩
  · exact .inl ⟨a', hL.symm⟩
  · cases c' with
    | nil =>
        simp only [List.append_nil] at hQ
        exact .inl ⟨[], by simp [hQ]⟩
    | cons e' Y =>
        simp only [List.cons_append, List.cons.injEq] at hrest
        obtain ⟨rfl, hY⟩ := hrest
        exact .inr ⟨Y, hQ, ⟨T, hY.symm⟩⟩

/-- **Below an arrival point across a `deref` → `cycle` turn.** -/
theorem Env.BelowArr_m47w3.swap {Ω₀ : Env} {A : Path → Prop} {i : Nat} {L X : PathElems}
    (h : Env.BelowArr_m47w3 Ω₀ A ⟨i, L ++ .deref :: X⟩) :
    Env.BelowArr_m47w3 Ω₀ A ⟨i, L ++ .cycle :: X⟩ := by
  obtain ⟨a, b, r₀, Q, ha, hpos, hb, hc, hQ⟩ := h
  rcases List.prefix_append_cons_cases_m47w3 hQ with hQ | ⟨Y, rfl, hY⟩
  · exact ⟨a, b, r₀, Q, ha, hpos, hb, hc, hQ.trans (List.prefix_append _ _)⟩
  · exact ⟨a, b, r₀, L ++ .cycle :: Y, ha, hpos, hb, hc.swap_m47w3,
      (List.prefix_append_right_inj L).mpr (List.cons_prefix_cons.mpr ⟨rfl, hY⟩)⟩

/-- **A loan of `Ω₀` across a `deref` → `cycle` turn.** -/
theorem Env.LoanAt₀_m47w3.swap {Ω₀ : Env} {i : Nat} {L X : PathElems} {α₀ : Lifetime}
    (h : Env.LoanAt₀_m47w3 Ω₀ ⟨i, L ++ .deref :: X⟩ α₀) :
    Env.LoanAt₀_m47w3 Ω₀ ⟨i, L ++ .cycle :: X⟩ α₀ :=
  let ⟨b, r₀, P₀, hb, hl, hc⟩ := h
  ⟨b, r₀, P₀, hb, hl, hc.swap_m47w3⟩

/-- Proof-only (round m46–m47, w3): **the run-level arrival invariant** from the phase entry
    `Ω₀` to `u`, for the arrival points `A`: every loan outside `Ω₀`'s current frame is a loan of
    `Ω₀` at the corresponding place, or lies at or below an arrival point. -/
def Env.RunArr_m46w3 (Ω₀ u : Env) (A : Path → Prop) : Prop :=
  ∀ (p : Path) (α₀ : Lifetime), Ω₀.curFrame.bindings.length ≤ p.pos →
    Env.LoanAtE_m46w3 u p α₀ → Env.LoanAt₀_m47w3 Ω₀ p α₀ ∨ Env.BelowArr_m47w3 Ω₀ A p

theorem Env.RunArr_m46w3.mono {Ω₀ u : Env} {A A' : Path → Prop} (h : Env.RunArr_m46w3 Ω₀ u A)
    (hA : ∀ a, A a → A' a) : Env.RunArr_m46w3 Ω₀ u A' :=
  fun p α₀ hp hl => (h p α₀ hp hl).imp_right fun hb => hb.mono hA

/-- **A write creating no loan keeps the arrival invariant** (the in-place rules of the run). -/
theorem Env.RunArr_m46w3.write_noNew {Ω₀ u u' : Env} {A : Path → Prop}
    (h : Env.RunArr_m46w3 Ω₀ u A) {π : Path} {old new : Value} (hr : EnvRead u π old)
    (hw : EnvWrite u π new u') (hno : ∀ S α, new.LoanAt S α → old.LoanAt S α) :
    Env.RunArr_m46w3 Ω₀ u' A :=
  fun p α₀ hp hl => h p α₀ hp (hl.write_back hr hw hno)

/-- A value with the children of `old` and no loan head of its own creates no loan. -/
theorem Value.noNew_of_children_m46w3 {old new : Value}
    (hc : ∀ e, new.childAt e = old.childAt e) (h0 : ∀ α, ¬ new.LoanAt [] α) :
    ∀ S α, new.LoanAt S α → old.LoanAt S α := by
  intro S α h
  obtain ⟨n, hr, hn⟩ := Value.loanAt_iff_read_m46w3.mp h
  cases S with
  | nil =>
      obtain rfl := Read.det hr (.base rfl rfl)
      exact absurd hn (h0 α)
  | cons e S =>
      obtain ⟨c, hcn, hcr⟩ := Read.cons_iff.mp hr
      exact Value.loanAt_iff_read_m46w3.mpr
        ⟨n, Read.cons_iff.mpr ⟨c, (hc e) ▸ hcn, hcr⟩, hn⟩

/-- **A landing write keeps the arrival invariant** when the written place, if outside the current
    frame, is at or below an arrival point: the loans at or below it are, the ones strictly above
    it are the source's (`Write.loanAt_nil_back_m46w3`), the others are untouched. -/
theorem Env.RunArr_m46w3.write_landing {Ω₀ u u' : Env} {A : Path → Prop}
    (h : Env.RunArr_m46w3 Ω₀ u A) {π : Path} {new : Value} (hw : EnvWrite u π new u')
    (hπ : Ω₀.curFrame.bindings.length ≤ π.pos → Env.BelowArr_m47w3 Ω₀ A π) :
    Env.RunArr_m46w3 Ω₀ u' A := by
  intro p α₀ hp ⟨b, r, hb, hl⟩
  by_cases hpp : p.pos = π.pos
  · obtain ⟨b₀, r₀, out, h0, h1, hwr⟩ := hw.binding_cases
    rw [hpp, h1] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨n, hrn, hn⟩ := Value.loanAt_iff_read_m46w3.mp hl
    rcases hwr.read_cases hrn with ⟨-, hs⟩ | ⟨S, hS, -⟩ | ⟨S, hPe, hne, o, ho, hwo⟩
    · exact h p α₀ hp ⟨b₀, r₀, hpp ▸ h0, Value.loanAt_iff_read_m46w3.mpr ⟨n, hs, hn⟩⟩
    · exact .inr ((hπ (hpp ▸ hp)).of_prefix ⟨hpp.symm, hS ▸ List.prefix_append _ _⟩)
    · obtain ⟨e, S', rfl⟩ := List.exists_cons_of_ne_nil hne
      exact h p α₀ hp ⟨b₀, r₀, hpp ▸ h0,
        Value.loanAt_iff_read_m46w3.mpr ⟨o, ho, hwo.loanAt_nil_back_m46w3 hn⟩⟩
  · rw [hw.bindings_getElem?_ne hpp] at hb
    exact h p α₀ hp ⟨b, r, hb, hl⟩

/-- A loan read in an environment. -/
theorem EnvRead.loanAtE_m46w3 {Ω : Env} {π : Path} {n : Value} (hr : EnvRead Ω π n)
    {α₀ : Lifetime} (h0 : n.LoanAt [] α₀) : Env.LoanAtE_m46w3 Ω π α₀ := by
  cases hr with
  | base hl hrd =>
      obtain ⟨⟨b, r⟩, hb, hr⟩ := Option.map_eq_some_iff.mp hl
      change r = _ at hr
      subst hr
      exact ⟨b, r, hb, Value.loanAt_iff_read_m46w3.mpr ⟨n, hrd, h0⟩⟩

/-- Proof-only (round m47, w3): **the new arrival point of a give-back** landing at `π`: the
    loan of `Ω₀` at the place corresponding to `π`. -/
def Env.ArrNew_m47w3 (Ω₀ : Env) (π : Path) (α₀ : Lifetime) (a : Path) : Prop :=
  a.pos = π.pos ∧ ∃ (b : BC.Binder) (r₀ : Value), Ω₀.bindings[π.pos]? = some (b, r₀) ∧
    r₀.LoanAt a.projs α₀ ∧ Value.HiddenShrErase_m45w3 r₀ a.projs π.projs

/-- **The landing place of a give-back to a loan** is, if outside the current frame, at a loan of
    `Ω₀` (a new arrival point) or at or below an arrival point. -/
theorem Env.RunArr_m46w3.landing_point {Ω₀ u : Env} {A : Path → Prop}
    (h : Env.RunArr_m46w3 Ω₀ u A) {π : Path} {n : Value} (hl : EnvRead u π n) {α₀ : Lifetime}
    (h0 : n.LoanAt [] α₀) : Ω₀.curFrame.bindings.length ≤ π.pos →
      Env.BelowArr_m47w3 Ω₀ (fun a => A a ∨ Env.ArrNew_m47w3 Ω₀ π α₀ a) π := by
  intro hπ
  rcases h π α₀ hπ (hl.loanAtE_m46w3 h0) with ⟨b, r₀, P₀, hb, hlo, hc⟩ | hb
  · exact ⟨⟨π.pos, P₀⟩, b, r₀, π.projs, .inr ⟨rfl, b, r₀, hb, hlo, hc⟩, rfl, hb, hc,
      List.prefix_refl _⟩
  · exact hb.mono fun a ha => .inl ha

/-- A node with no children and no loan head creates no loan. -/
theorem Value.noNew_of_leaf_m46w3 {old new : Value} (hc : ∀ e, new.childAt e = none)
    (h0 : ∀ α, ¬ new.LoanAt [] α) : ∀ S α, new.LoanAt S α → old.LoanAt S α := by
  intro S α h
  obtain ⟨n, hr, hn⟩ := Value.loanAt_iff_read_m46w3.mp h
  cases S with
  | nil =>
      obtain rfl := Read.det hr (.base rfl rfl)
      exact absurd hn (h0 α)
  | cons e S =>
      obtain ⟨c, hcn, -⟩ := Read.cons_iff.mp hr
      rw [hc e] at hcn
      cases hcn

/-- **The arrival invariant across ReorgEnd-MutableBorrow-Kill and
    ReorgEnd-PinnedMutableBorrow-Kill** (P1 group 2): the borrow's place gets a dead mutable
    borrow without content (no loan), the loan's place the landed value; the loan's place, if
    outer, is a new arrival point or below one. -/
theorem Env.RunArr_m46w3.killGiveBack {Ω₀ u u₁ u' : Env} {A : Path → Prop}
    (h : Env.RunArr_m46w3 Ω₀ u A) {π_b π_l : Path} {old_b n_l : Value} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {new_l : Value}
    (hrb : EnvRead u π_b old_b) (hrl : EnvRead u π_l n_l) (h0 : n_l.LoanAt [] α₀)
    (hw₁ : EnvWrite u π_b (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c none) u₁)
    (hw₂ : EnvWrite u₁ π_l new_l u') :
    Env.RunArr_m46w3 Ω₀ u' (fun a => A a ∨ Env.ArrNew_m47w3 Ω₀ π_l α₀ a) := by
  have h₁ : Env.RunArr_m46w3 Ω₀ u₁ (fun a => A a ∨ Env.ArrNew_m47w3 Ω₀ π_l α₀ a) :=
    (h.write_noNew hrb hw₁ (Value.noNew_of_leaf_m46w3
    (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt])
    (fun α' h' => by simp [Value.loanAt_nil_iff_m46w3] at h'))).mono fun _ ha => Or.inl ha
  exact h₁.write_landing hw₂ (h.landing_point hrl h0)

/-- **The arrival invariant across ReorgEnd-VirtualMutLoan** (P1 group 2): the loan's place gets
    the landed value; it is, if outer, a new arrival point or below one. -/
theorem Env.RunArr_m46w3.vmlGiveBack {Ω₀ u u' : Env} {A : Path → Prop}
    (h : Env.RunArr_m46w3 Ω₀ u A) {π_l : Path} {n_l new_l : Value} {α₀ : Lifetime}
    (hrl : EnvRead u π_l n_l) (h0 : n_l.LoanAt [] α₀) (hw : EnvWrite u π_l new_l u') :
    Env.RunArr_m46w3 Ω₀ u' (fun a => A a ∨ Env.ArrNew_m47w3 Ω₀ π_l α₀ a) :=
  (h.mono fun _ ha => Or.inl ha).write_landing hw (h.landing_point hrl h0)

/-! ### The provenance of the cyclic loans (round m47, group 3) -/

/-- Writing strictly below a node keeps its mutable borrow identifier. -/
theorem Write.mutBorrowId_cons_m47w3 {y₀ n y : Value} {Z : PathElems} (hw : Write y₀ Z n y)
    (hZ : Z ≠ []) : y.mutBorrowId = y₀.mutBorrowId := by
  cases hw with
  | base hP => exact absurd hP hZ
  | _ =>
      subst_vars
      rfl

/-- Writing strictly below a node never yields a cyclic mutable loan (it has no child). -/
theorem Write.not_cml_m47w3 {y₀ n y : Value} {Z : PathElems} (hw : Write y₀ Z n y)
    (hZ : Z ≠ []) {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty} : y ≠ .cyclicMutLoan vis ℓ Α_c α τ_f τs := by
  cases hw with
  | base hP => exact absurd hP hZ
  | _ =>
      subst_vars
      simp

/-- An environment read from a binding. -/
theorem EnvRead.of_binding_m47w3 {Ω : Env} {p : Path} {b : BC.Binder} {r v : Value}
    (hb : Ω.bindings[p.pos]? = some (b, r)) (hr : Read r p.projs v) : EnvRead Ω p v :=
  .base (by simp [Env.lookup, hb]) hr

/-- The binding read by an environment read. -/
theorem EnvRead.binding_m47w3 {Ω : Env} {p : Path} {v : Value} (hr : EnvRead Ω p v) :
    ∃ b r, Ω.bindings[p.pos]? = some (b, r) ∧ Read r p.projs v := by
  cases hr with
  | base hl hrd =>
      obtain ⟨⟨b, r⟩, hb, hr⟩ := Option.map_eq_some_iff.mp hl
      change r = _ at hr
      subst hr
      exact ⟨b, r, hb, hrd⟩

/-- **A node not at or below a write keeps its mutable borrow identifier** after it. -/
theorem EnvWrite.mutBorrowId_not_below_m47w3 {u u' : Env} {π : Path} {new : Value}
    (hw : EnvWrite u π new u') {q : Path} {n : Value} (hr : EnvRead u q n)
    (hq : ¬ Path.IsPrefix π q) : ∃ n', EnvRead u' q n' ∧ n'.mutBorrowId = n.mutBorrowId := by
  obtain ⟨b, r, hb, hrd⟩ := hr.binding_m47w3
  by_cases hpp : q.pos = π.pos
  · obtain ⟨b₀, r₀, out, h0, h1, hwr⟩ := hw.binding_cases
    rw [hpp, h0] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨n', hr', hn'⟩ := hwr.read_not_below_tuD hrd fun hW => hq ⟨hpp.symm, hW⟩
    refine ⟨n', .of_binding_m47w3 (hpp ▸ h1) hr', ?_⟩
    rcases hn' with rfl | ⟨Z, -, hZ, hwz⟩
    · rfl
    · exact hwz.mutBorrowId_cons_m47w3 hZ
  · exact ⟨n, .of_binding_m47w3 ((hw.bindings_getElem?_ne hpp).trans hb) hrd, rfl⟩

/-- Proof-only (round m47, w3): **the provenance of the cyclic mutable loans** along the run: an
    outer cyclic mutable loan of `u` lies inside a node of its borrow identifier, through that
    node's `cycle` edge (its cycle is closed: `Env.ClosedCycles`), or at or below an arrival
    point (the give-back that broke its cycle moved it there). -/
def Env.CmlProv_m47w3 (Ω₀ u : Env) (A : Path → Prop) : Prop :=
  ∀ (p : Path) (vis : Bool) (ℓ : LoanId) (Α_c : BC.LftSet) (α : Option Lifetime) (τ_f : BC.Ty)
    (τs : List BC.Ty), Ω₀.curFrame.bindings.length ≤ p.pos →
    EnvRead u p (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
    (∃ (q : Path) (n : Value), EnvRead u q n ∧ n.mutBorrowId = some ℓ ∧
      Path.IsPrefix (q ++ [PathElem.cycle]) p) ∨ Env.BelowArr_m47w3 Ω₀ A p

theorem Env.CmlProv_m47w3.mono {Ω₀ u : Env} {A A' : Path → Prop} (h : Env.CmlProv_m47w3 Ω₀ u A)
    (hA : ∀ a, A a → A' a) : Env.CmlProv_m47w3 Ω₀ u A' :=
  fun p vis ℓ Α_c α τ_f τs hp hr => (h p vis ℓ Α_c α τ_f τs hp hr).imp_right fun hb => hb.mono hA

/-- At the phase entry, the provenance holds by `Env.ClosedCycles`. -/
theorem Env.CmlProv_m47w3.of_closedCycles {Ω₀ : Env} (A : Path → Prop)
    (hc : Env.ClosedCycles Ω₀) : Env.CmlProv_m47w3 Ω₀ Ω₀ A := by
  intro p vis ℓ Α_c α τ_f τs _ hr
  obtain ⟨q, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hq, hqp⟩ := hc.1 hr
  exact .inl ⟨q, _, hq, rfl, hqp⟩

/-- **The general write lemma**: a write keeps the provenance of the cyclic loans not at or below
    it; the ones at or below it are the write's own (`hbelow`). -/
theorem Env.CmlProv_m47w3.write_gen {Ω₀ u u' : Env} {A : Path → Prop}
    (h : Env.CmlProv_m47w3 Ω₀ u A) {π : Path} {new : Value} (hw : EnvWrite u π new u')
    (hbelow : ∀ (p : Path) (S : PathElems) (vis : Bool) (ℓ : LoanId) (Α_c : BC.LftSet)
      (α : Option Lifetime) (τ_f : BC.Ty) (τs : List BC.Ty),
      Ω₀.curFrame.bindings.length ≤ p.pos → p.pos = π.pos → p.projs = π.projs ++ S →
      Read new S (.cyclicMutLoan vis ℓ Α_c α τ_f τs) →
      (∃ (q : Path) (n : Value), EnvRead u' q n ∧ n.mutBorrowId = some ℓ ∧
        Path.IsPrefix (q ++ [PathElem.cycle]) p) ∨ Env.BelowArr_m47w3 Ω₀ A p) :
    Env.CmlProv_m47w3 Ω₀ u' A := by
  intro p vis ℓ Α_c α τ_f τs hp hr'
  obtain ⟨b, r, hb, hrd⟩ := hr'.binding_m47w3
  have hsurv : ∀ (q : Path) (n : Value), EnvRead u q n → n.mutBorrowId = some ℓ →
      Path.IsPrefix (q ++ [PathElem.cycle]) p → ¬ Path.IsPrefix π q →
      ∃ (q : Path) (n : Value), EnvRead u' q n ∧ n.mutBorrowId = some ℓ ∧
        Path.IsPrefix (q ++ [PathElem.cycle]) p := by
    intro q n hq hn hqp hnq
    obtain ⟨n', hq', hn'⟩ := hw.mutBorrowId_not_below_m47w3 hq hnq
    exact ⟨q, n', hq', hn'.trans hn, hqp⟩
  by_cases hpp : p.pos = π.pos
  · obtain ⟨b₀, r₀, out, h0, h1, hwr⟩ := hw.binding_cases
    rw [hpp, h1] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rcases hwr.read_cases hrd with ⟨hdis, hs⟩ | ⟨S, hS, hs⟩ | ⟨S, -, hne, o, -, hwo⟩
    · rcases h p vis ℓ Α_c α τ_f τs hp (.of_binding_m47w3 (hpp ▸ h0) hs) with
        ⟨q, n, hq, hn, hqp⟩ | hbl
      · refine .inl (hsurv q n hq hn hqp fun hπq => hdis.1 ?_)
        have hpre : Path.IsPrefix π p :=
          ⟨hπq.1.trans hqp.1, hπq.2.trans ((List.prefix_append _ _).trans hqp.2)⟩
        exact hpre.2
      · exact .inr hbl
    · exact hbelow p S vis ℓ Α_c α τ_f τs hp hpp hS hs
    · exact absurd rfl (hwo.not_cml_m47w3 hne)
  · have hb₀ : u.bindings[p.pos]? = some (b, r) := (hw.bindings_getElem?_ne hpp).symm.trans hb
    rcases h p vis ℓ Α_c α τ_f τs hp (.of_binding_m47w3 hb₀ hrd) with ⟨q, n, hq, hn, hqp⟩ | hbl
    · exact .inl (hsurv q n hq hn hqp fun hπq => hpp (hqp.1.symm.trans hπq.1.symm))
    · exact .inr hbl

/-- **A landing write keeps the provenance** when the written place, if outer, is at or below an
    arrival point. -/
theorem Env.CmlProv_m47w3.write_landing {Ω₀ u u' : Env} {A : Path → Prop}
    (h : Env.CmlProv_m47w3 Ω₀ u A) {π : Path} {new : Value} (hw : EnvWrite u π new u')
    (hπ : Ω₀.curFrame.bindings.length ≤ π.pos → Env.BelowArr_m47w3 Ω₀ A π) :
    Env.CmlProv_m47w3 Ω₀ u' A :=
  h.write_gen hw fun _ S _ _ _ _ _ _ hp hpos hS _ =>
    .inr ((hπ (hpos ▸ hp)).of_prefix ⟨hpos.symm, hS ▸ List.prefix_append _ _⟩)

/-- **A leaf write keeps the provenance** (no cyclic loan at or below it). -/
theorem Env.CmlProv_m47w3.write_leaf {Ω₀ u u' : Env} {A : Path → Prop}
    (h : Env.CmlProv_m47w3 Ω₀ u A) {π : Path} {new : Value} (hw : EnvWrite u π new u')
    (hc : ∀ e, new.childAt e = none)
    (hcml : ∀ vis ℓ Α_c α τ_f τs, new ≠ .cyclicMutLoan vis ℓ Α_c α τ_f τs) :
    Env.CmlProv_m47w3 Ω₀ u' A := by
  refine h.write_gen hw fun _ S vis ℓ Α_c α τ_f τs _ _ _ hs => ?_
  cases S with
  | nil => exact absurd (Read.det hs (.base rfl rfl)).symm (hcml vis ℓ Α_c α τ_f τs)
  | cons e S =>
      obtain ⟨c, hcn, -⟩ := Read.cons_iff.mp hs
      rw [hc e] at hcn
      cases hcn

/-- **An in-place write keeps the provenance**: the new node has the old one's children, its
    borrow identifier, and is a cyclic loan only if the old one is. -/
theorem Env.CmlProv_m47w3.write_inPlace {Ω₀ u u' : Env} {A : Path → Prop}
    (h : Env.CmlProv_m47w3 Ω₀ u A) {π : Path} {old new : Value} (hr : EnvRead u π old)
    (hw : EnvWrite u π new u') (hc : ∀ e, new.childAt e = old.childAt e)
    (hid : new.mutBorrowId = old.mutBorrowId)
    (hcml : ∀ vis ℓ Α_c α τ_f τs, new = .cyclicMutLoan vis ℓ Α_c α τ_f τs →
      ∃ vis' Α_c' α' τ_f' τs', old = .cyclicMutLoan vis' ℓ Α_c' α' τ_f' τs') :
    Env.CmlProv_m47w3 Ω₀ u' A := by
  have hnew : EnvRead u' π new := hw.read_written
  refine h.write_gen hw fun p S vis ℓ Α_c α τ_f τs hp hpos hS hs => ?_
  have hold : ∃ vis' Α_c' α' τ_f' τs',
      Read old S (.cyclicMutLoan vis' ℓ Α_c' α' τ_f' τs') := by
    cases S with
    | nil =>
        have he := (Read.det hs (.base rfl rfl)).symm
        obtain ⟨vis', Α_c', α', τ_f', τs', ho⟩ := hcml vis ℓ Α_c α τ_f τs he
        exact ⟨vis', Α_c', α', τ_f', τs', ho ▸ .base rfl rfl⟩
    | cons e S =>
        obtain ⟨c, hcn, hcr⟩ := Read.cons_iff.mp hs
        exact ⟨vis, Α_c, α, τ_f, τs, Read.cons_iff.mpr ⟨c, (hc e) ▸ hcn, hcr⟩⟩
  obtain ⟨vis', Α_c', α', τ_f', τs', hold⟩ := hold
  obtain ⟨b, r, hb, hrd⟩ := hr.binding_m47w3
  have hu : EnvRead u p (.cyclicMutLoan vis' ℓ Α_c' α' τ_f' τs') :=
    .of_binding_m47w3 (hpos ▸ hb) (hS ▸ hrd.append hold)
  rcases h p vis' ℓ Α_c' α' τ_f' τs' hp hu with ⟨q, n, hq, hn, hqp⟩ | hbl
  · refine .inl ?_
    by_cases hπq : Path.IsPrefix π q
    · obtain ⟨T, hT⟩ := hπq.2
      obtain ⟨b', r', hb', hrq⟩ := hq.binding_m47w3
      rw [← hπq.1, hb] at hb'
      simp only [Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨-, rfl⟩ := hb'
      rw [← hT] at hrq
      obtain ⟨m, hm, hmn⟩ := hrq.split
      obtain rfl := Read.det hm hrd
      cases T with
      | nil =>
          obtain rfl := Read.det hmn (.base rfl rfl)
          refine ⟨q, new, ?_, hid.trans hn, hqp⟩
          obtain ⟨b'', r'', hb'', hrn⟩ := hnew.binding_m47w3
          refine .of_binding_m47w3 (hπq.1 ▸ hb'') ?_
          rw [← hT, List.append_nil]
          exact hrn
      | cons e T =>
          obtain ⟨c, hcn, hcr⟩ := Read.cons_iff.mp hmn
          refine ⟨q, n, ?_, hn, hqp⟩
          obtain ⟨b'', r'', hb'', hrn⟩ := hnew.binding_m47w3
          refine .of_binding_m47w3 (hπq.1 ▸ hb'') ?_
          rw [← hT]
          exact hrn.append (Read.cons_iff.mpr ⟨c, (hc e).trans hcn, hcr⟩)
    · obtain ⟨n', hq', hn'⟩ := hw.mutBorrowId_not_below_m47w3 hq hπq
      exact ⟨q, n', hq', hn'.trans hn, hqp⟩
  · exact .inr hbl

/-! ### ReorgEnd-MutableBorrow-Cyclic and ReorgEnd-CyclicMutableBorrow (round m47, group 3) -/

/-- The pieces of a borrow made cyclic: the borrow `old` at `π_b` (content `v_c` behind `deref`)
    becomes `new` (content `v'_c` behind `cycle`), `v'_c` being `v_c` with its loan of the same
    identifier, at `π_l`, turned into a cyclic loan. -/
structure Env.MbCyclic_m47w3 (u u' : Env) (π_b : Path) (π_l : PathElems) (ℓ : LoanId)
    (old new v_c v'_c cml : Value) : Prop where
  hr : EnvRead u π_b old
  hold : old.childAt .deref = some v_c
  hnew : ∀ e c, new.childAt e = some c → e = .cycle ∧ c = v'_c
  hnewc : new.childAt .cycle = some v'_c
  hnew0 : ∀ α, ¬ new.LoanAt [] α
  hnewcml : ∀ vis ℓ' Α_c α τ_f τs, new ≠ .cyclicMutLoan vis ℓ' Α_c α τ_f τs
  hid : new.mutBorrowId = some ℓ
  hloan : ∃ vis α₀ α τ_f τs, Read v_c π_l (.mutLoan vis ℓ α₀ α τ_f τs)
  hcml : ∃ vis Α_c α τ_f τs, cml = .cyclicMutLoan vis ℓ Α_c α τ_f τs
  hwc : Write v_c π_l cml v'_c
  hw : EnvWrite u π_b new u'

/-- Inside `v'_c`, a node not at or below the cyclic loan is `v_c`'s, or written strictly above
    it (a VML or another strict ancestor of `π_l`). -/
theorem Env.MbCyclic_m47w3.content_read {u u' : Env} {π_b : Path} {π_l : PathElems}
    {ℓ : LoanId} {old new v_c v'_c cml : Value}
    (h : Env.MbCyclic_m47w3 u u' π_b π_l ℓ old new v_c v'_c cml) {S : PathElems}
    {n : Value} (hs : Read v'_c S n) :
    (S = π_l ∧ n = cml) ∨ ∃ n₀, Read v_c S n₀ ∧
      (n₀ = n ∨ ∃ Z, Z ≠ [] ∧ Write n₀ Z cml n) := by
  obtain ⟨cv, cΑ, cα, cτ, cτs, rfl⟩ := h.hcml
  obtain ⟨lv, lα₀, lα, lτ, lτs, hl⟩ := h.hloan
  rcases h.hwc.read_cases hs with ⟨-, hs₀⟩ | ⟨T, rfl, hT⟩ | ⟨T, hPe, hne, o, ho, hwo⟩
  · exact .inr ⟨n, hs₀, .inl rfl⟩
  · cases T with
    | nil =>
        obtain rfl := Read.det hT (.base rfl rfl)
        exact .inl ⟨by simp, rfl⟩
    | cons e T =>
        obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hT
        simp [Value.childAt] at hc
  · exact .inr ⟨o, ho, .inr ⟨T, hne, hwo⟩⟩

/-- **ReorgEnd-MutableBorrow-Cyclic (and its pinned twin) keeps the arrival invariant**: the
    content moves from the `deref` to the `cycle` edge (`Env.LoanAt₀_m47w3.swap`,
    `Env.BelowArr_m47w3.swap`), the loan becomes a cyclic loan (no loan), the rest is kept. -/
theorem Env.RunArr_m46w3.mbCyclic {Ω₀ u u' : Env} {A : Path → Prop}
    (h : Env.RunArr_m46w3 Ω₀ u A) {π_b : Path} {π_l : PathElems} {ℓ : LoanId}
    {old new v_c v'_c cml : Value}
    (hc : Env.MbCyclic_m47w3 u u' π_b π_l ℓ old new v_c v'_c cml) :
    Env.RunArr_m46w3 Ω₀ u' A := by
  obtain ⟨cv, cΑ, cα, cτ, cτs, hcmleq⟩ := hc.hcml
  intro p α₀ hp ⟨b, r, hb, hl⟩
  by_cases hpp : p.pos = π_b.pos
  · obtain ⟨b₀, r₀, out, h0, h1, hwr⟩ := hc.hw.binding_cases
    rw [hpp, h1] at hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hrb : Read r₀ π_b.projs old := hc.hr.root_read_m46w3 h0
    obtain ⟨n, hrn, hn⟩ := Value.loanAt_iff_read_m46w3.mp hl
    rcases hwr.read_cases hrn with ⟨-, hs⟩ | ⟨S, hS, hs⟩ | ⟨S, hPe, hne, o, ho, hwo⟩
    · exact h p α₀ hp ⟨b₀, r₀, hpp ▸ h0, Value.loanAt_iff_read_m46w3.mpr ⟨n, hs, hn⟩⟩
    · cases S with
      | nil =>
          obtain rfl := Read.det hs (.base rfl rfl)
          exact absurd hn (hc.hnew0 α₀)
      | cons e S =>
          obtain ⟨c, hcn, hcr⟩ := Read.cons_iff.mp hs
          obtain ⟨rfl, rfl⟩ := hc.hnew e c hcn
          rcases hc.content_read hcr with ⟨-, rfl⟩ | ⟨n₀, hn₀, hn₀n⟩
          · rw [hcmleq] at hn
            simp [Value.loanAt_nil_iff_m46w3] at hn
          · have hn₀l : n₀.LoanAt [] α₀ := by
              rcases hn₀n with rfl | ⟨Z, hZ, hwz⟩
              · exact hn
              · obtain ⟨e', Z', rfl⟩ := List.exists_cons_of_ne_nil hZ
                exact hwz.loanAt_nil_back_m46w3 hn
            have hu : Env.LoanAtE_m46w3 u ⟨p.pos, π_b.projs ++ .deref :: S⟩ α₀ :=
              ⟨b₀, r₀, hpp ▸ h0, Value.loanAt_iff_read_m46w3.mpr
                ⟨n₀, hrb.append (Read.cons_iff.mpr ⟨v_c, hc.hold, hn₀⟩), hn₀l⟩⟩
            have hp' : p = ⟨p.pos, π_b.projs ++ .cycle :: S⟩ := by
              cases p
              simp_all
            rw [hp']
            rcases h ⟨p.pos, π_b.projs ++ .deref :: S⟩ α₀ hp hu with h₀ | hbl
            · exact .inl h₀.swap
            · exact .inr hbl.swap
    · obtain ⟨e, S', rfl⟩ := List.exists_cons_of_ne_nil hne
      exact h p α₀ hp ⟨b₀, r₀, hpp ▸ h0,
        Value.loanAt_iff_read_m46w3.mpr ⟨o, ho, hwo.loanAt_nil_back_m46w3 hn⟩⟩
  · rw [hc.hw.bindings_getElem?_ne hpp] at hb
    exact h p α₀ hp ⟨b, r, hb, hl⟩

/-- `q ++ [cycle]` is not a prefix of `L ++ deref :: Y` unless it is one of `L`, or `L` is a
    prefix of `q`. -/
theorem List.cycle_prefix_deref_m47w3 {Q L Y : PathElems}
    (h : Q ++ [PathElem.cycle] <+: L ++ .deref :: Y) : Q ++ [PathElem.cycle] <+: L ∨ L <+: Q := by
  rcases List.prefix_append_cons_cases_m47w3 h with h | ⟨Y', hY, -⟩
  · exact .inl h
  · right
    rcases List.append_eq_append_iff.mp hY with ⟨a', hL, hrest⟩ | ⟨c', hQ, hrest⟩
    · cases a' with
      | nil => simp at hrest
      | cons x a' =>
          simp only [List.cons_append, List.cons.injEq] at hrest
          obtain ⟨rfl, hrest⟩ := hrest
          cases a' with
          | nil => simp at hrest
          | cons _ _ => simp at hrest
    · exact ⟨c', hQ.symm⟩

/-- **ReorgEnd-MutableBorrow-Cyclic (and its pinned twin) keeps the provenance of the cyclic
    loans**: the new cyclic loan is closed under the new cyclic borrow; the ones moved from the
    `deref` to the `cycle` edge keep their partners (moved too when inside the content). -/
theorem Env.CmlProv_m47w3.mbCyclic {Ω₀ u u' : Env} {A : Path → Prop}
    (h : Env.CmlProv_m47w3 Ω₀ u A) {π_b : Path} {π_l : PathElems} {ℓ : LoanId}
    {old new v_c v'_c cml : Value}
    (hc : Env.MbCyclic_m47w3 u u' π_b π_l ℓ old new v_c v'_c cml) :
    Env.CmlProv_m47w3 Ω₀ u' A := by
  obtain ⟨cv, cΑ, cα, cτ, cτs, hcmleq⟩ := hc.hcml
  obtain ⟨lv, lα₀, lα, lτ, lτs, hl⟩ := hc.hloan
  have hnewr : EnvRead u' π_b new := hc.hw.read_written
  obtain ⟨bn, rn, hbn, hrn⟩ := hnewr.binding_m47w3
  obtain ⟨bo, ro, hbo, hro⟩ := hc.hr.binding_m47w3
  refine h.write_gen hc.hw fun p S vis ℓc Α_c α τ_f τs hp hpos hS hs => ?_
  cases S with
  | nil => exact absurd (Read.det hs (.base rfl rfl)).symm (hc.hnewcml vis ℓc Α_c α τ_f τs)
  | cons e S =>
      obtain ⟨c, hcn, hcr⟩ := Read.cons_iff.mp hs
      obtain ⟨rfl, rfl⟩ := hc.hnew e c hcn
      have hpe : p = ⟨π_b.pos, π_b.projs ++ .cycle :: S⟩ := by
        cases p
        simp_all
      rcases hc.content_read hcr with ⟨rfl, hn⟩ | ⟨n₀, hn₀, hn₀n⟩
      · rw [hcmleq] at hn
        simp only [Value.cyclicMutLoan.injEq] at hn
        obtain ⟨-, rfl, -⟩ := hn
        refine .inl ⟨π_b, new, hnewr, hc.hid, ?_⟩
        rw [hpe]
        exact ⟨rfl, by simp⟩
      · have hn₀c : n₀ = .cyclicMutLoan vis ℓc Α_c α τ_f τs := by
          rcases hn₀n with rfl | ⟨Z, hZ, hwz⟩
          · rfl
          · exact absurd rfl (hwz.not_cml_m47w3 hZ)
        subst hn₀c
        have hu : EnvRead u ⟨π_b.pos, π_b.projs ++ .deref :: S⟩
            (.cyclicMutLoan vis ℓc Α_c α τ_f τs) :=
          .of_binding_m47w3 hbo (hro.append (Read.cons_iff.mpr ⟨v_c, hc.hold, hn₀⟩))
        rw [hpe]
        rcases h _ vis ℓc Α_c α τ_f τs (hpos ▸ hp) hu with ⟨q, n, hq, hn, hqp⟩ | hbl
        · obtain ⟨hqpos, hqpre⟩ := hqp
          simp only [Path.append_pos, Path.append_projs] at hqpos hqpre
          by_cases hπq : Path.IsPrefix π_b q
          · obtain ⟨T, hT⟩ := hπq.2
            obtain ⟨bq, rq, hbq, hrq⟩ := hq.binding_m47w3
            rw [← hπq.1, hbo] at hbq
            simp only [Option.some.injEq, Prod.mk.injEq] at hbq
            obtain ⟨-, rfl⟩ := hbq
            rw [← hT] at hrq hqpre
            obtain ⟨m, hm, hmn⟩ := hrq.split
            obtain rfl := Read.det hm hro
            rw [List.append_assoc] at hqpre
            have hT' := (List.prefix_append_right_inj π_b.projs).mp hqpre
            cases T with
            | nil => simp at hT'
            | cons e' T =>
                simp only [List.cons_append, List.cons_prefix_cons] at hT'
                obtain ⟨rfl, hT'⟩ := hT'
                obtain ⟨c', hc', hcr'⟩ := Read.cons_iff.mp hmn
                rw [hc.hold] at hc'
                cases hc'
                have hnl : ¬ π_l <+: T := by
                  rintro ⟨Z, rfl⟩
                  obtain ⟨m', hm', hm'n⟩ := hcr'.split
                  obtain rfl := Read.det hm' hl
                  cases Z with
                  | nil =>
                      obtain rfl := Read.det hm'n (.base rfl rfl)
                      simp [Value.mutBorrowId] at hn
                  | cons z Z =>
                      obtain ⟨_, hz, -⟩ := Read.cons_iff.mp hm'n
                      simp [Value.childAt] at hz
                obtain ⟨n', hn', hnn'⟩ := hc.hwc.read_not_below_tuD hcr' hnl
                refine .inl ⟨⟨π_b.pos, π_b.projs ++ .cycle :: T⟩, n', ?_, ?_, ?_⟩
                · exact .of_binding_m47w3 hbn
                    (hrn.append (Read.cons_iff.mpr ⟨c, hc.hnewc, hn'⟩))
                · rcases hnn' with rfl | ⟨Z, -, hZ, hwz⟩
                  · exact hn
                  · exact (hwz.mutBorrowId_cons_m47w3 hZ).trans hn
                · refine ⟨rfl, ?_⟩
                  simp only [Path.append_projs, List.append_assoc, List.cons_append]
                  exact (List.prefix_append_right_inj π_b.projs).mpr
                    (List.cons_prefix_cons.mpr ⟨rfl, hT'⟩)
          · obtain ⟨n', hq', hn'⟩ := hc.hw.mutBorrowId_not_below_m47w3 hq hπq
            refine .inl ⟨q, n', hq', hn'.trans hn, hqpos, ?_⟩
            simp only [Path.append_projs]
            rcases List.cycle_prefix_deref_m47w3 hqpre with hpre | hpre
            · exact hpre.trans (List.prefix_append _ _)
            · exact absurd ⟨hqpos.symm ▸ rfl, hpre⟩ hπq
        · exact .inr hbl.swap

/-- **ReorgEnd-CyclicMutableBorrow keeps the arrival invariant and the provenance**: its cycle is
    broken (the cyclic loan is not below its borrow, `hdis`, and the borrow identifier is unique,
    `hU`), so the loan's place is at or below an arrival point (`Env.CmlProv_m47w3`); the borrow's
    place gets a dead borrow without content, the loan's the landed value. -/
theorem Env.RunArr_m46w3.cyclicGiveBack {Ω₀ u u₁ u' : Env} {A : Path → Prop}
    (h : Env.RunArr_m46w3 Ω₀ u A) (hp : Env.CmlProv_m47w3 Ω₀ u A) {π_b π_l : Path}
    {ℓ : LoanId} {old_b new_l : Value} {vis : Bool} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
    (hrb : EnvRead u π_b old_b) (hrl : EnvRead u π_l (.cyclicMutLoan vis ℓ Α_c α τ_f τs))
    (hdis : Path.Disjoint π_b π_l)
    (hU : ∀ q n, EnvRead u q n → n.mutBorrowId = some ℓ → q = π_b)
    (hw₁ : EnvWrite u π_b (.deadMutBorrow β τ_p_0 τ_p τ_c_0 τ_c none) u₁)
    (hw₂ : EnvWrite u₁ π_l new_l u') :
    Env.RunArr_m46w3 Ω₀ u' A ∧ Env.CmlProv_m47w3 Ω₀ u' A := by
  have hπ : Ω₀.curFrame.bindings.length ≤ π_l.pos → Env.BelowArr_m47w3 Ω₀ A π_l := by
    intro hout
    rcases hp π_l vis ℓ Α_c α τ_f τs hout hrl with ⟨q, n, hq, hn, hqp⟩ | hbl
    · obtain rfl := hU q n hq hn
      exact absurd ⟨hqp.1, (List.prefix_append _ _).trans hqp.2⟩ hdis.1
    · exact hbl
  have hleaf : ∀ e, (Value.deadMutBorrow β τ_p_0 τ_p τ_c_0 τ_c none).childAt e = none := by
    intro e
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt]
  refine ⟨(h.write_noNew hrb hw₁ (Value.noNew_of_leaf_m46w3 hleaf
    (fun α' h' => by simp [Value.loanAt_nil_iff_m46w3] at h'))).write_landing hw₂ hπ, ?_⟩
  exact (hp.write_leaf hw₁ hleaf (fun _ _ _ _ _ _ => by simp)).write_landing hw₂ hπ

/-! ### The run invariant (round m47) -/

/-- **An in-place rewrite keeps the run invariant** (P1 group 1): the new node has the old one's
    children, no loan head, the old one's borrow identifier, and is a cyclic loan only where the
    old one is. -/
theorem Env.RunArr_m46w3.inPlace {Ω₀ u u' : Env} {A : Path → Prop}
    (h : Env.RunArr_m46w3 Ω₀ u A) (hp : Env.CmlProv_m47w3 Ω₀ u A) {π : Path} {old new : Value}
    (hr : EnvRead u π old) (hw : EnvWrite u π new u') (hc : ∀ e, new.childAt e = old.childAt e)
    (h0 : ∀ α, ¬ new.LoanAt [] α) (hid : new.mutBorrowId = old.mutBorrowId)
    (hcml : ∀ vis ℓ Α_c α τ_f τs, new = .cyclicMutLoan vis ℓ Α_c α τ_f τs →
      ∃ vis' Α_c' α' τ_f' τs', old = .cyclicMutLoan vis' ℓ Α_c' α' τ_f' τs') :
    Env.RunArr_m46w3 Ω₀ u' A ∧ Env.CmlProv_m47w3 Ω₀ u' A :=
  ⟨h.write_noNew hr hw (Value.noNew_of_children_m46w3 hc h0),
    hp.write_inPlace hr hw hc hid hcml⟩

/-- **A rewrite of the stored cyclic sets keeps the run invariant** (ReorgEnd-EnlargeCyclicSets):
    the nodes are the same up to the sets. -/
theorem Env.RunArr_m46w3.cyclicSetsEq {Ω₀ u u' : Env} {A : Path → Prop}
    (h : Env.RunArr_m46w3 Ω₀ u A) (hp : Env.CmlProv_m47w3 Ω₀ u A)
    (heq : Env.CyclicSetsEq u u') :
    Env.RunArr_m46w3 Ω₀ u' A ∧ Env.CmlProv_m47w3 Ω₀ u' A := by
  refine ⟨fun p α₀ hout ⟨b, r, hb, hl⟩ => ?_, fun p vis ℓ Α_c α τ_f τs hout hr => ?_⟩
  · obtain ⟨n, hrn, hn⟩ := Value.loanAt_iff_read_m46w3.mp hl
    obtain ⟨v, hv, he⟩ := (EnvRead.of_binding_m47w3 hb hrn).cyclicSetsEq heq.symm
    have hv0 : v.LoanAt [] α₀ := by
      rw [Value.loanAt_nil_iff_m46w3] at hn ⊢
      rcases hn with ⟨vis, ℓ, α, τ_f, τs, rfl⟩ | ⟨α, w, τ_f, τs, rfl⟩
      · simp only [Value.eraseCyclicSets] at he
        exact .inl ⟨vis, ℓ, α, τ_f, τs, Value.eq_mutLoan_of_eraseCyclicSets he.symm⟩
      · simp only [Value.eraseCyclicSets] at he
        obtain ⟨u₀, rfl, -⟩ := Value.eq_virtualMutLoan_of_eraseCyclicSets he.symm
        exact .inr ⟨α, u₀, τ_f, τs, rfl⟩
    exact h p α₀ hout (hv.loanAtE_m46w3 hv0)
  · obtain ⟨v, hv, he⟩ := hr.cyclicSetsEq heq.symm
    simp only [Value.eraseCyclicSets] at he
    obtain ⟨Α', rfl⟩ := Value.eq_cyclicMutLoan_of_eraseCyclicSets he.symm
    rcases hp p vis ℓ Α' α τ_f τs hout hv with ⟨q, n, hq, hn, hqp⟩ | hbl
    · obtain ⟨n', hq', hn'⟩ := hq.cyclicSetsEq heq
      refine .inl ⟨q, n', hq', ?_, hqp⟩
      rw [← Value.mutBorrowId_eraseCyclicSets n', ← hn', Value.mutBorrowId_eraseCyclicSets]
      exact hn
    · exact .inr hbl

/-- **ReorgEnd-MutableBorrow-Cyclic / -PinnedMutableBorrow-Cyclic keep the run invariant**, from
    the rule's premises: a borrow `old` of identifier `ℓ` at `π_b` with content `v_c`, its loan at
    `π_b ++ deref :: π_l`, rewritten into a cyclic borrow whose content is `v_c` with the loan made
    cyclic. -/
theorem Env.RunArrCyc_m47w3 {Ω₀ u u' : Env} {A : Path → Prop}
    (h : Env.RunArr_m46w3 Ω₀ u A) (hp : Env.CmlProv_m47w3 Ω₀ u A) {π_b : Path}
    {π_l : PathElems} {old v_c v'_c : Value} {ℓ : LoanId} {vis_l : Bool} {α₀ α_l : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty} {Α_c : BC.LftSet} {α'_l : Option Lifetime}
    {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty}
    (hrb : EnvRead u π_b old)
    (hrl : EnvRead u (π_b ++ (PathElem.deref :: π_l)) (.mutLoan vis_l ℓ α₀ α_l τ_f τs))
    (hold : old.childAt .deref = some v_c)
    (hwc : Write v_c π_l (.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs) v'_c)
    (hw : EnvWrite u π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v'_c) u') :
    Env.RunArr_m46w3 Ω₀ u' A ∧ Env.CmlProv_m47w3 Ω₀ u' A := by
  have hloan : Read v_c π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) := by
    obtain ⟨b, r, hb, hrd⟩ := hrl.binding_m47w3
    simp only [Path.append_pos, Path.append_projs] at hb hrd
    obtain ⟨m, hm, hmn⟩ := hrd.split
    obtain ⟨b', r', hb', hro⟩ := hrb.binding_m47w3
    rw [hb] at hb'
    simp only [Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨-, rfl⟩ := hb'
    obtain rfl := Read.det hm hro
    obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hmn
    rw [hold] at hc
    cases hc
    exact hcr
  have hc : Env.MbCyclic_m47w3 u u' π_b π_l ℓ old
      (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v'_c) v_c v'_c
      (.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs) :=
    { hr := hrb
      hold := hold
      hnew := fun e c hce => by
        cases e with
        | cycle =>
            simp only [Value.childAt, Option.some.injEq] at hce
            exact ⟨rfl, hce.symm⟩
        | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at hce
      hnewc := rfl
      hnew0 := fun α hα => by simp [Value.loanAt_nil_iff_m46w3] at hα
      hnewcml := fun _ _ _ _ _ _ he => by cases he
      hid := rfl
      hloan := ⟨_, _, _, _, _, hloan⟩
      hcml := ⟨_, _, _, _, _, rfl⟩
      hwc := hwc
      hw := hw }
  exact ⟨h.mbCyclic hc, hp.mbCyclic hc⟩

/-- Proof-only (round m47, w3): **the run invariant after a step**, for arrival points growing
    from `A` by give-back places at loans of `Ω₀` of lifetimes dead in the run context `K`. -/
def Env.RunInvStep_m47w3 (K : BC.LftCtx) (Ω₀ : Env) (A : Path → Prop) (u' : Env) : Prop :=
  ∃ A' : Path → Prop, (∀ a, A a → A' a) ∧
    (∀ a, A' a → A a ∨ ∃ (π : Path) (α₀ : Lifetime), BC.LftDead K (some α₀) ∧
      Env.ArrNew_m47w3 Ω₀ π α₀ a) ∧
    Env.RunArr_m46w3 Ω₀ u' A' ∧ Env.CmlProv_m47w3 Ω₀ u' A'

/-- Proof-only (round m47, w3): **a step of the reserved-borrow rules** (ReservedBorrow-Activate,
    ReservedBorrow-Cyclic, CyclicReservedBorrow, CyclicReservedBorrow-MutableReturn): it reads a
    reserved or cyclic reserved loan. Their arrival-invariant case is not done yet
    (`reports/bc3-w3-m47.md`): it needs the reserved loans tracked as loan places
    (`Value.SlotLoanAt_m47w3`) and an "inside activated content" alternative for the content an
    activation moves to the borrow's place (`res = true` when hidden,
    `Env.resBorrow_res_of_hidden_m47w3`). (N1) is dropped (atk-hrb). -/
def Env.ResStep_m47w3 (u : Env) : Prop :=
  ∃ π : Path,
    (∃ (res : Bool) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty)
      (v_c : Value) (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty)
      (τs : List BC.Ty), EnvRead u π (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs)) ∨
    (∃ (vis : Bool) (ℓ : LoanId) (Α_c : BC.LftSet) (β₀ β : Lifetime) (τ_f : BC.Ty)
      (τs : List BC.Ty) (v_c : Value),
      EnvRead u π (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c))

theorem Env.RunInvStep_m47w3.same {K : BC.LftCtx} {Ω₀ u' : Env} {A : Path → Prop}
    (h : Env.RunArr_m46w3 Ω₀ u' A ∧ Env.CmlProv_m47w3 Ω₀ u' A) :
    Env.RunInvStep_m47w3 K Ω₀ A u' :=
  ⟨A, fun _ ha => ha, fun _ ha => .inl ha, h⟩

/-- The written dead borrow without content of the give-backs. -/
private theorem Value.dmbLeaf_m47w3 {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} :
    (∀ e, (Value.deadMutBorrow β τ_p_0 τ_p τ_c_0 τ_c none).childAt e = none) ∧
      (∀ α, ¬ (Value.deadMutBorrow β τ_p_0 τ_p τ_c_0 τ_c none).LoanAt [] α) ∧
      ∀ vis ℓ Α_c α τ_f τs,
        Value.deadMutBorrow β τ_p_0 τ_p τ_c_0 τ_c none ≠ .cyclicMutLoan vis ℓ Α_c α τ_f τs := by
  refine ⟨fun e => ?_, fun α h => by simp [Value.loanAt_nil_iff_m46w3] at h,
    fun _ _ _ _ _ _ h => by cases h⟩
  cases e with
  | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt]

/-- **A give-back to a mutable loan or VML keeps the run invariant**, with its landing place's
    loan of `Ω₀`, if any, as a new arrival point (its lifetime dead in the run context). -/
theorem Env.RunInvStep_m47w3.giveBack {K : BC.LftCtx} {Ω₀ u u' : Env} {A : Path → Prop}
    (h : Env.RunArr_m46w3 Ω₀ u A) (hp : Env.CmlProv_m47w3 Ω₀ u A) {π_l : Path} {n_l : Value}
    {α₀ : Lifetime} (hrl : EnvRead u π_l n_l) (h0 : n_l.LoanAt [] α₀)
    (hdead : BC.LftDead K (some α₀))
    (hRA : Env.RunArr_m46w3 Ω₀ u' (fun a => A a ∨ Env.ArrNew_m47w3 Ω₀ π_l α₀ a))
    (hCP : Env.CmlProv_m47w3 Ω₀ u (fun a => A a ∨ Env.ArrNew_m47w3 Ω₀ π_l α₀ a) →
      Env.CmlProv_m47w3 Ω₀ u' (fun a => A a ∨ Env.ArrNew_m47w3 Ω₀ π_l α₀ a)) :
    Env.RunInvStep_m47w3 K Ω₀ A u' :=
  ⟨fun a => A a ∨ Env.ArrNew_m47w3 Ω₀ π_l α₀ a, fun _ ha => .inl ha,
    fun a ha => ha.imp_right fun hn => ⟨π_l, α₀, hdead, hn⟩, hRA,
    hCP (hp.mono fun _ ha => .inl ha)⟩

theorem Value.loanAt_nil_mutLoan_m47w3 {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Ty} {τs : List BC.Ty} : (Value.mutLoan vis ℓ α₀ α τ_f τs).LoanAt [] α₀ :=
  .inl ⟨vis, ℓ, α, τ_f, τs, .base rfl rfl⟩

theorem Value.loanAt_nil_vml_m47w3 {α₀ α : Lifetime} {w : Value} {τ_f : BC.Ty}
    {τs : List BC.Ty} : (Value.virtualMutLoan α₀ α w τ_f τs).LoanAt [] α₀ :=
  .inr ⟨α, w, τ_f, τs, .base rfl rfl⟩

theorem EnvRead.mutLoanHead_m47w3 {u : Env} {π : Path} {vis : Bool} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    (_ : EnvRead u π (.mutLoan vis ℓ α₀ α τ_f τs)) :
    (Value.mutLoan vis ℓ α₀ α τ_f τs).LoanAt [] α₀ :=
  Value.loanAt_nil_mutLoan_m47w3

theorem EnvRead.vmlHead_m47w3 {u : Env} {π : Path} {α₀ α : Lifetime} {w : Value}
    {τ_f : BC.Ty} {τs : List BC.Ty} (_ : EnvRead u π (.virtualMutLoan α₀ α w τ_f τs)) :
    (Value.virtualMutLoan α₀ α w τ_f τs).LoanAt [] α₀ :=
  Value.loanAt_nil_vml_m47w3

/-- **The run invariant across a step of the End run** (P1, round m47): every rule but the
    reserved-borrow ones (`Env.ResStep_m47w3`, not done yet) keeps it — in place (group 1), as a
    give-back to a mutable loan or VML adding its landing place (group 2), as a cyclic step
    (group 3), or up to the stored cyclic sets. `hU` is the uniqueness of the borrow identifiers
    (`Env.WellFormed.borrowUnique`). -/
theorem DirectReorgEnd.runInv_m47w3 {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx}
    {Ω₀ u u' : Env} {A : Path → Prop} (hstep : DirectReorgEnd D Δ K u u')
    (h : Env.RunArr_m46w3 Ω₀ u A) (hp : Env.CmlProv_m47w3 Ω₀ u A)
    (hU : ∀ {q q' : Path} {n n' : Value} {ℓ : LoanId}, EnvRead u q n → EnvRead u q' n' →
      n.mutBorrowId = some ℓ → n'.mutBorrowId = some ℓ → q' = q) :
    Env.RunInvStep_m47w3 K Ω₀ A u' ∨ Env.ResStep_m47w3 u := by
  have hnl : ∀ {v : Value}, (∀ vis ℓ α₀ α τ_f τs, v ≠ .mutLoan vis ℓ α₀ α τ_f τs) →
      (∀ α₀ α w τ_f τs, v ≠ .virtualMutLoan α₀ α w τ_f τs) → ∀ α, ¬ v.LoanAt [] α := by
    intro v h1 h2 α hv
    rcases Value.loanAt_nil_iff_m46w3.mp hv with ⟨vis, ℓ, α', τ_f, τs, he⟩ | ⟨α', w, τ_f, τs, he⟩
    · exact h1 _ _ _ _ _ _ he
    · exact h2 _ _ _ _ _ he
  cases hstep with
  | @deadMutBorrow _ _ _ _ _ _ v? hr hw =>
      exact .inl (.same (h.inPlace hp hr hw (fun e => by
        cases v? with
        | none =>
            cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt]
        | some w =>
            cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt])
        (hnl (fun _ _ _ _ _ _ he => by cases he) fun _ _ _ _ _ he => by cases he) rfl
        (fun _ _ _ _ _ _ he => by cases he)))
  | pinnedMutBorrowReset hr _ hw =>
      exact .inl (.same (h.inPlace hp hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt])
        (hnl (fun _ _ _ _ _ _ he => by cases he) fun _ _ _ _ _ he => by cases he) rfl
        (fun _ _ _ _ _ _ he => by cases he)))
  | @deadShrBorrow _ _ _ _ v? hr hw =>
      exact .inl (.same (h.inPlace hp hr hw (fun e => by
        cases v? with
        | none =>
            cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt]
        | some w =>
            cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt])
        (hnl (fun _ _ _ _ _ _ he => by cases he) fun _ _ _ _ _ he => by cases he) rfl
        (fun _ _ _ _ _ _ he => by cases he)))
  | shrBorrowKeep hr _ _ hw =>
      exact .inl (.same (h.inPlace hp hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt])
        (hnl (fun _ _ _ _ _ _ he => by cases he) fun _ _ _ _ _ he => by cases he) rfl
        (fun _ _ _ _ _ _ he => by cases he)))
  | shrBorrowKill hr _ hw =>
      exact .inl (.same ⟨h.write_noNew hr hw (Value.noNew_of_leaf_m46w3
        (fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt])
        (hnl (fun _ _ _ _ _ _ he => by cases he) fun _ _ _ _ _ he => by cases he)),
        hp.write_leaf hw (fun e => by cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt])
          fun _ _ _ _ _ _ he => by cases he⟩)
  | shrLoan hr _ hw =>
      exact .inl (.same (h.inPlace hp hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt])
        (hnl (fun _ _ _ _ _ _ he => by cases he) fun _ _ _ _ _ he => by cases he) rfl
        (fun _ _ _ _ _ _ he => by cases he)))
  | mutBorrowKeep hr _ _ hw =>
      exact .inl (.same (h.inPlace hp hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt])
        (hnl (fun _ _ _ _ _ _ he => by cases he) fun _ _ _ _ _ he => by cases he) rfl
        (fun _ _ _ _ _ _ he => by cases he)))
  | mutBorrowKill hrb hrl _ hdead _ hw₁ _ _ _ hw₂ =>
      have h0 := hrl.mutLoanHead_m47w3
      obtain ⟨hlf, -, hlc⟩ := Value.dmbLeaf_m47w3 (β := none) (τ_p_0 := _) (τ_p := _)
        (τ_c_0 := _) (τ_c := _)
      exact .inl (.giveBack h hp hrl h0 hdead (h.killGiveBack hrb hrl h0 hw₁ hw₂)
        fun hp' => (hp'.write_leaf hw₁ hlf hlc).write_landing hw₂ (h.landing_point hrl h0))
  | virtualMutLoan hrl hdead _ _ _ _ hw =>
      have h0 := hrl.vmlHead_m47w3
      exact .inl (.giveBack h hp hrl h0 hdead (h.vmlGiveBack hrl h0 hw)
        fun hp' => hp'.write_landing hw (h.landing_point hrl h0))
  | fakeMutLoan hr _ hw =>
      exact .inl (.same (h.inPlace hp hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt])
        (hnl (fun _ _ _ _ _ _ he => by cases he) fun _ _ _ _ _ he => by cases he) rfl
        (fun _ _ _ _ _ _ he => by cases he)))
  | cyclicMutBorrowKeep hr hw =>
      exact .inl (.same (h.inPlace hp hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt])
        (hnl (fun _ _ _ _ _ _ he => by cases he) fun _ _ _ _ _ he => by cases he) rfl
        (fun _ _ _ _ _ _ he => by cases he)))
  | cyclicMutLoan hr _ hw =>
      exact .inl (.same (h.inPlace hp hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt])
        (hnl (fun _ _ _ _ _ _ he => by cases he) fun _ _ _ _ _ he => by cases he) rfl
        fun _ _ _ _ _ _ he => by
          cases he
          exact ⟨_, _, _, _, _, rfl⟩))
  | mutBorrowCyclic hrb hrl _ _ hwc hw =>
      exact .inl (.same (Env.RunArrCyc_m47w3 h hp hrb hrl rfl hwc hw))
  | pinnedMutBorrowKill hrb hrl _ hdead _ hw₁ _ _ _ hw₂ =>
      have h0 := hrl.mutLoanHead_m47w3
      obtain ⟨hlf, -, hlc⟩ := Value.dmbLeaf_m47w3 (β := none) (τ_p_0 := _) (τ_p := _)
        (τ_c_0 := _) (τ_c := _)
      exact .inl (.giveBack h hp hrl h0 hdead (h.killGiveBack hrb hrl h0 hw₁ hw₂)
        fun hp' => (hp'.write_leaf hw₁ hlf hlc).write_landing hw₂ (h.landing_point hrl h0))
  | pinnedMutBorrowCyclic hrb hrl _ _ hwc hw =>
      exact .inl (.same (Env.RunArrCyc_m47w3 h hp hrb hrl rfl hwc hw))
  | cyclicMutBorrow hrb hrl hdis hw₁ _ _ _ hw₂ =>
      exact .inl (.same (h.cyclicGiveBack hp hrb hrl hdis
        (fun _ _ hq hn => hU hrb hq rfl hn) hw₁ hw₂))
  | resBorrowKeep hr _ _ hw =>
      exact .inl (.same (h.inPlace hp hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt])
        (hnl (fun _ _ _ _ _ _ he => by cases he) fun _ _ _ _ _ he => by cases he) rfl
        (fun _ _ _ _ _ _ he => by cases he)))
  | resBorrowActivate hrl =>
      exact .inr ⟨_, .inl ⟨_, _, _, _, _, _, _, _, _, _, _, hrl⟩⟩
  | resBorrowCyclic hrl =>
      exact .inr ⟨_, .inl ⟨_, _, _, _, _, _, _, _, _, _, _, hrl⟩⟩
  | cyclicResBorrow hrl =>
      exact .inr ⟨_, .inr ⟨_, _, _, _, _, _, _, _, hrl⟩⟩
  | cyclicResBorrowMutReturn hrl =>
      exact .inr ⟨_, .inr ⟨_, _, _, _, _, _, _, _, hrl⟩⟩
  | cyclicResBorrowKeep hr _ _ hw =>
      exact .inl (.same (h.inPlace hp hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt])
        (hnl (fun _ _ _ _ _ _ he => by cases he) fun _ _ _ _ _ he => by cases he) rfl
        (fun _ _ _ _ _ _ he => by cases he)))
  | activatedResBorrow hr _ _ hw =>
      exact .inl (.same (h.inPlace hp hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt])
        (hnl (fun _ _ _ _ _ _ he => by cases he) fun _ _ _ _ _ he => by cases he) rfl
        (fun _ _ _ _ _ _ he => by cases he)))
  | resLoanKeep hr _ _ hw =>
      exact .inl (.same (h.inPlace hp hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt])
        (hnl (fun _ _ _ _ _ _ he => by cases he) fun _ _ _ _ _ he => by cases he) rfl
        (fun _ _ _ _ _ _ he => by cases he)))
  | activatedResLoan hr _ _ hw =>
      exact .inl (.same (h.inPlace hp hr hw (fun e => by
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt])
        (hnl (fun _ _ _ _ _ _ he => by cases he) fun _ _ _ _ _ he => by cases he) rfl
        (fun _ _ _ _ _ _ he => by cases he)))
  | enlargeCyclicSets he =>
      exact .inl (.same (h.cyclicSetsEq hp he.cyclicSetsEq))

end BorrowCheck.LLBCA

end
