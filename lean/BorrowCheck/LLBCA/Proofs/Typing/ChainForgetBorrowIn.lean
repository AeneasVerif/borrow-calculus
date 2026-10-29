module

public import BorrowCheck.LLBCA.Proofs.Typing.ChainForgetBorrow

@[expose] public section

/-!
# The content half of Forgettable-MutableBorrow inside a mutable borrow (D-N3)

The content steps of a chain from a wrapped mutable borrow `&β₀ mut p σ` run at enclosing sets
`filter(Γ₀, β_i, Α ∪ W_i)`, where `W_i` are the target lifetimes of the shared loans the step
traverses (ExtSubtype-SharedLoan, ExtSubtype-SharedLoan-Right): a member may be below such a
wrapper rather than below a lifetime of the chain's index `Α`. The content is followed under a
*mirror* of these wrappers: a selection (mask) of the shared loans wrapped around the borrow is
copied onto the content, and each step of the chain is simulated by one step of the mirror, which
traverses the copied wrappers with the same rule as the chain (SharedLoan, SharedLoan-Subsumed,
SharedLoan-Right). The binders of a step under a copied wrapper `γ` are above `γ` in BC already
(the step runs in `restrict(Γ, γ)`), and the final forgettability of the content runs under the
same wrappers (ExtForgettable-SharedLoan at `inside = true`).

A wrapper is left out of the mirror only when it is *covered* (dead, or below a lifetime of `Α`):
its members below the borrow lifetime are then dead or in `filter(Γ₀, β₀, Α)`. Whether a wrapper
must be copied depends on its fate further down the chain (a covered wrapper may grow into an
uncovered one by ExtSubtype-SharedLoan), so the mask is chosen from the end of the chain
backwards: the simulation of a step maps every valid mask of its target to a valid mask of its
source (`MirResult`).

No hypothesis relates the budget to the borrow lifetime other than the one
`ExtForgettable.le_mu` needs (no budget lifetime below the borrow lifetime).

Proof-only. -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-! ### Covered wrappers, masks -/

/-- `γ^?` is covered at the index `Α`: dead, or below a lifetime of `Α`. Proof-only. -/
def Covered (Γ₀ : BC.LftCtx) (Α : BC.LftSet) (γ : Option Lifetime) : Prop :=
  BC.LftDead Γ₀ γ ∨ ∃ δ ∈ Α, BC.LftLe Γ₀ γ δ

theorem Covered.of_le {Γ₀ : BC.LftCtx} {Α : BC.LftSet} {γ γ' : Option Lifetime}
    (h : Covered Γ₀ Α γ') (hle : BC.LftLe Γ₀ γ γ') : Covered Γ₀ Α γ := by
  rcases h with hd | ⟨δ, hδ, hle'⟩
  case inl => exact Or.inl (hd.leDead hle)
  case inr => exact Or.inr ⟨δ, hδ, hle.trans hle'⟩

/-- Wrapping `c` in the shared loans of `ws` selected by the mask `ms` (outermost first).
    Proof-only. -/
def wrapM : List (Option Lifetime) → List Bool → BC.Value → BC.Value
  | γ :: ws, true :: ms, c => .shrLoan γ (wrapM ws ms c)
  | _ :: ws, false :: ms, c => wrapM ws ms c
  | _, _, c => c

@[simp] theorem wrapM_true (γ : Option Lifetime) (ws : List (Option Lifetime)) (ms : List Bool)
    (c : BC.Value) : wrapM (γ :: ws) (true :: ms) c = .shrLoan γ (wrapM ws ms c) := rfl

@[simp] theorem wrapM_false (γ : Option Lifetime) (ws : List (Option Lifetime)) (ms : List Bool)
    (c : BC.Value) : wrapM (γ :: ws) (false :: ms) c = wrapM ws ms c := rfl

@[simp] theorem wrapM_nil (ms : List Bool) (c : BC.Value) : wrapM [] ms c = c := by
  cases ms with
  | nil => rfl
  | cons b ms => rfl

/-- A mask leaving out covered wrappers only. Proof-only. -/
def MaskValid (Γ₀ : BC.LftCtx) (Α : BC.LftSet) (ws : List (Option Lifetime)) (ms : List Bool) :
    Prop :=
  List.Forall₂ (fun γ b => b = false → Covered Γ₀ Α γ) ws ms

/-- The selected wrappers are below every lifetime of `X` and none of them. Proof-only. -/
def MaskOk (Γ₀ : BC.LftCtx) (X : Finset Lifetime) (ws : List (Option Lifetime))
    (ms : List Bool) : Prop :=
  List.Forall₂ (fun γ b => b = true →
    (∀ x ∈ X, BC.LftLe Γ₀ γ (some x)) ∧ ∀ a, γ = some a → a ∉ X) ws ms

theorem MaskValid.all_true {Γ₀ : BC.LftCtx} {Α : BC.LftSet} :
    ∀ ws : List (Option Lifetime), MaskValid Γ₀ Α ws (List.replicate ws.length true)
  | [] => .nil
  | _ :: ws => .cons (fun h => absurd h (by simp)) (MaskValid.all_true ws)

theorem MaskOk.all_true {Γ₀ : BC.LftCtx} {X : Finset Lifetime} :
    ∀ ws : List (Option Lifetime),
      (∀ γ ∈ ws, (∀ x ∈ X, BC.LftLe Γ₀ γ (some x)) ∧ ∀ a, γ = some a → a ∉ X) →
      MaskOk Γ₀ X ws (List.replicate ws.length true)
  | [], _ => .nil
  | γ :: ws, h => .cons (fun _ => h γ (List.mem_cons_self ..))
      (MaskOk.all_true ws (fun γ' hγ' => h γ' (List.mem_cons_of_mem _ hγ')))

theorem MaskOk.empty {Γ₀ : BC.LftCtx} {Α : BC.LftSet} {ws : List (Option Lifetime)}
    {ms : List Bool} (h : MaskValid Γ₀ Α ws ms) : MaskOk Γ₀ ∅ ws ms :=
  h.imp (fun _ _ _ _ => ⟨fun _ hx => absurd hx (Finset.notMem_empty _),
    fun _ _ => Finset.notMem_empty _⟩)

theorem wrapM_wf {c : BC.Value} (hw : c.WellFormed D Δ.toBC) :
    ∀ (ws : List (Option Lifetime)) (ms : List Bool), (wrapM ws ms c).WellFormed D Δ.toBC
  | [], ms => by
    rw [wrapM_nil]
    exact hw
  | _ :: _, [] => hw
  | _ :: ws, true :: ms => BC.Value.WellFormed.shrLoan_iff.mpr ⟨wrapM_wf hw ws ms, by simp⟩
  | _ :: ws, false :: ms => wrapM_wf hw ws ms

/-- **Forgetting under the selected wrappers**, at `inside = true`. -/
theorem wrapM_forget {Γ₀ : BC.LftCtx} {X : Finset Lifetime} {μ : Option Lifetime}
    {ws : List (Option Lifetime)} {ms : List Bool} (hok : MaskOk Γ₀ X ws ms) :
    ∀ {c : BC.Value} {Αc : BC.LftSet}, BC.ExtForgettable D Δ.toBC ⟨Γ₀, X, ∅⟩ μ Αc true c →
      ∀ Αc' : BC.LftSet, BC.ExtForgettable D Δ.toBC ⟨Γ₀, X, ∅⟩ μ Αc' true (wrapM ws ms c) := by
  induction hok with
  | nil =>
    intro c Αc h Αc'
    rw [wrapM_nil]
    exact h.change_alpha_inside
  | @cons γ b ws ms hγ _ ih =>
    intro c Αc h Αc'
    cases b with
    | false => exact ih h Αc'
    | true =>
      obtain ⟨habove, hnf⟩ := hγ rfl
      refine .shrLoan rfl ?_ ?_ (Or.inl rfl)
      · intro a ha hmem
        simp only [BC.ExtLftCtx.forbidden, Finset.union_empty] at hmem
        exact hnf a ha hmem
      · rw [restrict_of_le habove]
        exact ih h _

/-- **The mirror's prefix**: wrapping the content in the selected wrappers is a step binding
    nothing (ExtSubtype-SharedLoan-Right with reflexive premises). -/
theorem wrapM_prefix (Γ₀ : BC.LftCtx) (c : BC.Value) :
    ∀ (ws : List (Option Lifetime)) (ms : List Bool) (Αm : BC.LftSet),
      BC.ExtSubtype D Δ.toBC (.ext Γ₀) Αm .regular c (wrapM ws ms c)
  | [], ms, Αm => by
    rw [wrapM_nil]
    exact BC.ExtSubtype.refl_ext c
  | _ :: _, [], _ => BC.ExtSubtype.refl_ext c
  | γ :: ws, true :: ms, Αm => by
    refine .shrLoanRight rfl rfl (BC.ExtLftCtx.notForbidden_ext Γ₀ γ) ?_
    rw [BC.ExtLftCtx.restrict_ext]
    exact wrapM_prefix Γ₀ c ws ms _
  | _ :: ws, false :: ms, Αm => wrapM_prefix Γ₀ c ws ms Αm

/-! ### The spine with its shared-loan wrappers -/

/-- `MutSpine` recording the lifetimes `ws` of the shared loans wrapped around the core
    (outermost first). Proof-only. -/
inductive MutSpineW : BC.Value → List (Option Lifetime) → Option Lifetime → BC.Value →
    BC.Value → Prop where
  | mutBorrow {a p c : BC.Value} {β : Option Lifetime} :
      a = .mutBorrow β p c → MutSpineW a [] β p c
  | resBorrow {a p c : BC.Value} {α β : Option Lifetime} :
      a = .resBorrow α c β p → MutSpineW a [] β p c
  | mutLoan {a a' p c : BC.Value} {ws : List (Option Lifetime)} {α : Option BC.LftVar}
      {β : Option Lifetime} :
      a = .mutLoan α a' → MutSpineW a' ws β p c → MutSpineW a ws β p c
  | resLoan {a a' τ_p τ_c p c : BC.Value} {ws : List (Option Lifetime)} {α γ : Option BC.LftVar}
      {β : Option Lifetime} :
      a = .resLoan α τ_p τ_c γ a' → MutSpineW a' ws β p c → MutSpineW a ws β p c
  | shrLoan {a a' p c : BC.Value} {ws : List (Option Lifetime)} {α : Option Lifetime}
      {β : Option Lifetime} :
      a = .shrLoan α a' → MutSpineW a' ws β p c → MutSpineW a (α :: ws) β p c
  | resLoanCore {a p c f : BC.Value} {β : Option Lifetime} {γ : Option BC.LftVar} :
      a = .resLoan β p c γ f → MutSpineW a [] β p c

theorem MutSpine.toW {a p c : BC.Value} {β : Option Lifetime} (h : MutSpine a β p c) :
    ∃ ws, MutSpineW a ws β p c := by
  induction h with
  | mutBorrow he => exact ⟨[], .mutBorrow he⟩
  | resBorrow he => exact ⟨[], .resBorrow he⟩
  | mutLoan he _ ih =>
    obtain ⟨ws, h⟩ := ih
    exact ⟨ws, .mutLoan he h⟩
  | resLoan he _ ih =>
    obtain ⟨ws, h⟩ := ih
    exact ⟨ws, .resLoan he h⟩
  | @shrLoan a a' p c α β he _ ih =>
    obtain ⟨ws, h⟩ := ih
    exact ⟨α :: ws, .shrLoan he h⟩
  | resLoanCore he => exact ⟨[], .resLoanCore he⟩

namespace MutSpineW

theorem toSpine {a p c : BC.Value} {ws : List (Option Lifetime)} {β : Option Lifetime}
    (h : MutSpineW a ws β p c) : MutSpine a β p c := by
  induction h with
  | mutBorrow he => exact .mutBorrow he
  | resBorrow he => exact .resBorrow he
  | mutLoan he _ ih => exact .mutLoan he ih
  | resLoan he _ ih => exact .resLoan he ih
  | shrLoan he _ ih => exact .shrLoan he ih
  | resLoanCore he => exact .resLoanCore he

theorem mutBorrow_inv {α β : Option Lifetime} {p c p' c' : BC.Value}
    {ws : List (Option Lifetime)} (h : MutSpineW (.mutBorrow α p c) ws β p' c') :
    ws = [] ∧ β = α ∧ p' = p ∧ c' = c := by
  cases h with
  | mutBorrow he =>
    injection he with hα hp hc
    rw [BC.LftVar.monadLift_inj] at hα
    exact ⟨rfl, hα.symm, hp.symm, hc.symm⟩
  | resBorrow he => cases he
  | mutLoan he _ => cases he
  | resLoan he _ => cases he
  | shrLoan he _ => cases he
  | resLoanCore he => cases he

theorem resBorrow_inv {α β γ : Option Lifetime} {p c p' c' : BC.Value}
    {ws : List (Option Lifetime)} (h : MutSpineW (.resBorrow α c γ p) ws β p' c') :
    ws = [] ∧ β = γ ∧ p' = p ∧ c' = c := by
  cases h with
  | resBorrow he =>
    injection he with _ hc hγ hp
    rw [BC.LftVar.monadLift_inj] at hγ
    exact ⟨rfl, hγ.symm, hp.symm, hc.symm⟩
  | mutBorrow he => cases he
  | mutLoan he _ => cases he
  | resLoan he _ => cases he
  | shrLoan he _ => cases he
  | resLoanCore he => cases he

theorem mutLoan_inv {α : Option BC.LftVar} {τ p c : BC.Value} {ws : List (Option Lifetime)}
    {β : Option Lifetime} (h : MutSpineW (.mutLoan α τ) ws β p c) : MutSpineW τ ws β p c := by
  cases h with
  | mutLoan he hi =>
    injection he with _ hτ
    subst hτ
    exact hi
  | mutBorrow he => cases he
  | resBorrow he => cases he
  | resLoan he _ => cases he
  | shrLoan he _ => cases he
  | resLoanCore he => cases he

theorem resLoan_inv {α : Option Lifetime} {γ : Option BC.LftVar} {τ_p τ_c τ_f p c : BC.Value}
    {ws : List (Option Lifetime)} {β : Option Lifetime}
    (h : MutSpineW (.resLoan α τ_p τ_c γ τ_f) ws β p c) :
    MutSpineW τ_f ws β p c ∨ (ws = [] ∧ β = α ∧ p = τ_p ∧ c = τ_c) := by
  cases h with
  | resLoan he hi =>
    injection he with _ _ _ _ hτ
    subst hτ
    exact Or.inl hi
  | resLoanCore he =>
    injection he with hα hp hc
    rw [BC.LftVar.monadLift_inj] at hα
    exact Or.inr ⟨rfl, hα.symm, hp.symm, hc.symm⟩
  | mutBorrow he => cases he
  | resBorrow he => cases he
  | mutLoan he _ => cases he
  | shrLoan he _ => cases he

theorem shrLoan_inv {α : Option Lifetime} {τ p c : BC.Value} {ws : List (Option Lifetime)}
    {β : Option Lifetime} (h : MutSpineW (.shrLoan α τ) ws β p c) :
    ∃ ws₀, ws = α :: ws₀ ∧ MutSpineW τ ws₀ β p c := by
  cases h with
  | @shrLoan _ _ _ _ ws₀ α' _ he hi =>
    injection he with hα hτ
    rw [BC.LftVar.monadLift_inj] at hα
    subst hα hτ
    exact ⟨ws₀, rfl, hi⟩
  | mutBorrow he => cases he
  | resBorrow he => cases he
  | mutLoan he _ => cases he
  | resLoan he _ => cases he
  | resLoanCore he => cases he

/-- **Forgetting a wrapped mutable borrow forgets its content** at `inside = true` and
    `μ^? = β^?`, binding lifetimes above, and distinct from, every shared loan wrapped around the
    borrow. -/
theorem xfContent :
    ∀ {a p c : BC.Value} {ws : List (Option Lifetime)} {β : Option Lifetime},
      MutSpineW a ws β p c →
      ∀ {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {inside : Bool},
      BC.ExtForgettable D Δ.toBC Γ μ Α inside a →
      ∃ X ⊆ Γ.exists, MutXf D Δ Γ.ctx X β c ∧
        ∀ γ ∈ ws, (∀ x ∈ X, BC.LftLe Γ.ctx γ (some x)) ∧ ∀ a, γ = some a → a ∉ X := by
  intro a p c ws β h
  induction h with
  | mutBorrow he =>
    intro Γ μ Α inside hf
    subst he
    obtain ⟨-, hc⟩ := hf.mutBorrow_inv'
    exact ⟨Γ.exists, subset_rfl, ⟨_, xf_dropConsumed hc⟩, fun _ hγ => absurd hγ (by simp)⟩
  | resBorrow he =>
    intro Γ μ Α inside hf
    subst he
    obtain ⟨-, hc⟩ := hf.resBorrow_inv'.mutBorrow_inv'
    exact ⟨Γ.exists, subset_rfl, ⟨_, xf_dropConsumed hc⟩, fun _ hγ => absurd hγ (by simp)⟩
  | mutLoan he _ ih =>
    intro Γ μ Α inside hf
    subst he
    obtain ⟨X, hX, hx, hws⟩ := ih (Γ := Γ.seal) hf.mutLoan_inv'
    exact ⟨X, hX.trans (by simp [BC.ExtLftCtx.seal]), hx, hws⟩
  | resLoan he _ ih =>
    intro Γ μ Α inside hf
    subst he
    obtain ⟨X, hX, hx, hws⟩ := ih (Γ := Γ.seal) hf.resLoan_inv'.mutLoan_inv'
    exact ⟨X, hX.trans (by simp [BC.ExtLftCtx.seal]), hx, hws⟩
  | @shrLoan a a' p c ws α β he _ ih =>
    intro Γ μ Α inside hf
    subst he
    obtain ⟨hnf, hin⟩ := hf.shrLoan_inv'
    obtain ⟨X, hX, hx, hws⟩ := ih (Γ := Γ.restrict α) hin
    have hX' : ∀ x ∈ X, BC.LftLe Γ.ctx α (some x) ∧ x ∈ Γ.exists := by
      intro x hx
      have h := hX hx
      simp only [BC.ExtLftCtx.restrict, Finset.mem_filter] at h
      exact ⟨h.2, h.1⟩
    refine ⟨X, fun x hx => (hX' x hx).2, hx, fun γ hγ => ?_⟩
    rcases List.mem_cons.mp hγ with rfl | hγ
    case inl =>
      refine ⟨fun x hx => (hX' x hx).1, fun a ha hmem => hnf a ha ?_⟩
      exact Finset.mem_union_left _ (hX' a hmem).2
    case inr => exact hws γ hγ
  | resLoanCore he =>
    intro Γ μ Α inside hf
    subst he
    obtain ⟨-, hc⟩ := hf.resLoan_borrow_inv'.mutBorrow_inv'
    exact ⟨Γ.exists, subset_rfl, ⟨_, xf_dropConsumed hc⟩, fun _ hγ => absurd hγ (by simp)⟩

end MutSpineW

/-! ### The mirror of one step -/

/-- The mirror's index `Αm` at a depth of a step of index `Αd`: it contains `filter(Γ, βt, Αt)`,
    and every lifetime of `Αd` is covered at the chain's index `Αt`, or in `Αm` and not
    forbidden. Proof-only. -/
def MirIdx (βt : Option Lifetime) (Αt : BC.LftSet) (Γ : BC.ExtLftCtx) (Αd Αm : BC.LftSet) :
    Prop :=
  (∀ y ∈ BC.LftSet.filterLe Γ.ctx βt Αt, y ∈ Αm) ∧
    ∀ g ∈ Αd, Covered Γ.ctx Αt g ∨ (g ∈ Αm ∧ Γ.NotForbidden g)

namespace MirIdx

variable {βt : Option Lifetime} {Αt : BC.LftSet}

theorem lower {Γ : BC.ExtLftCtx} {E C : Finset Lifetime} {Αd Αm : BC.LftSet}
    (h : MirIdx βt Αt Γ Αd Αm)
    (hF : (⟨Γ.ctx, E, C⟩ : BC.ExtLftCtx).forbidden ⊆ Γ.forbidden) :
    MirIdx βt Αt ⟨Γ.ctx, E, C⟩ Αd Αm :=
  ⟨h.1, fun g hg => (h.2 g hg).imp id (fun ⟨hm, hnf⟩ => ⟨hm, hnf.mono hF⟩)⟩

theorem toSeal {Γ : BC.ExtLftCtx} {Αd Αm : BC.LftSet} (h : MirIdx βt Αt Γ Αd Αm) :
    MirIdx βt Αt Γ.seal Αd Αm :=
  h.lower (E := ∅) (C := Γ.forbidden) (by simp [BC.ExtLftCtx.forbidden])

theorem restrict {Γ : BC.ExtLftCtx} {Αd Αm : BC.LftSet} (h : MirIdx βt Αt Γ Αd Αm)
    (α : Option Lifetime) : MirIdx βt Αt (Γ.restrict α) Αd Αm :=
  h.lower (E := (Γ.restrict α).exists) (C := (Γ.restrict α).consumed)
    (BC.ExtLftCtx.forbidden_restrict Γ α).le

theorem insertCov {Γ : BC.ExtLftCtx} {Αd Αm : BC.LftSet} {β : Option Lifetime}
    (h : MirIdx βt Αt Γ Αd Αm) (hc : Covered Γ.ctx Αt β) : MirIdx βt Αt Γ (insert β Αd) Αm := by
  refine ⟨h.1, fun g hg => ?_⟩
  rcases Finset.mem_insert.mp hg with rfl | hg
  case inl => exact Or.inl hc
  case inr => exact h.2 g hg

theorem insertMir {Γ : BC.ExtLftCtx} {Αd Αm : BC.LftSet} {β : Option Lifetime}
    (h : MirIdx βt Αt Γ Αd Αm) (hnf : Γ.NotForbidden β) :
    MirIdx βt Αt Γ (insert β Αd) (insert β Αm) := by
  refine ⟨fun y hy => Finset.mem_insert_of_mem (h.1 y hy), fun g hg => ?_⟩
  rcases Finset.mem_insert.mp hg with rfl | hg
  case inl => exact Or.inr ⟨Finset.mem_insert_self _ _, hnf⟩
  case inr =>
    rcases h.2 g hg with hc | ⟨hm, hnf'⟩
    case inl => exact Or.inl hc
    case inr => exact Or.inr ⟨Finset.mem_insert_of_mem hm, hnf'⟩

/-- **The mirror of a content step**: a step at `filter(Γ, β, Αd)` (`β^? ≤ βt`) is a step at the
    mirror's index. -/
theorem core {Γ : BC.ExtLftCtx} {Αd Αm : BC.LftSet} {β : Option Lifetime}
    {X C : Finset Lifetime} {c c' : BC.Value} (hI : MirIdx βt Αt Γ Αd Αm)
    (hβ : BC.LftLe Γ.ctx β βt) (hX : X ⊆ Γ.forbidden)
    (h : BC.ExtSubtype D Δ.toBC ⟨Γ.ctx, X, C⟩ (BC.LftSet.filterLe Γ.ctx β Αd) .regular c c') :
    BC.ExtSubtype D Δ.toBC ⟨Γ.ctx, X, ∅⟩ Αm .regular c c' := by
  refine (BC.ExtSubtype.drop_consumed (Finset.empty_subset C) h).retarget_alpha (fun y hy => ?_)
  obtain ⟨hl, hle, g, hg, hyg⟩ := BC.LftSet.mem_filterLe.mp hy
  rcases hI.2 g hg with (hd | ⟨δ, hδ, hgδ⟩) | ⟨hm, hnf⟩
  case inl.inl => exact Or.inl (hd.leDead hyg)
  case inl.inr =>
    exact Or.inr (Or.inl (hI.1 y (BC.LftSet.mem_filterLe.mpr
      ⟨hl, hle.trans hβ, δ, hδ, hyg.trans hgδ⟩)))
  case inr =>
    refine Or.inr (Or.inr ⟨g, hm, fun a ha hmem => hnf a ha ?_, hyg⟩)
    simp only [BC.ExtLftCtx.forbidden, Finset.union_empty] at hmem
    exact hX hmem

end MirIdx

/-- The bindable lifetimes of `restrict(Γ, α^?)` are above `α^?`. -/
theorem le_of_mem_restrict {Γ : BC.ExtLftCtx} {α : Option Lifetime} {X : Finset Lifetime}
    (hX : X ⊆ (Γ.restrict α).exists) : ∀ x ∈ X, BC.LftLe Γ.ctx α (some x) := by
  intro x hx
  have h := hX hx
  simp only [BC.ExtLftCtx.restrict, Finset.mem_filter] at h
  exact h.2

/-- The outcome of the mirror of one step from a wrapped mutable borrow `(ws, β, c)` (`β^? ≤ βt`):
    a wrapped mutable borrow `(ws', β', c')` with `β' ≤ β`, such that every valid mask of `ws'`
    comes from a valid mask of `ws` by one mirror step; or a stop: under a valid mask of `ws`,
    the content is forgotten, either in place or after one mirror step binding nothing.
    Proof-only. -/
def MirResult (D : BC.DeclCtx) (Δ : TyVarCtx) (βt : Option Lifetime) (Αt : BC.LftSet)
    (Γ : BC.ExtLftCtx) (Α : BC.LftSet) (b : BC.Value) (ws : List (Option Lifetime))
    (β : Option Lifetime) (c : BC.Value) : Prop :=
  (∃ (ws' : List (Option Lifetime)) (β' : Option Lifetime) (p' c' : BC.Value),
    MutSpineW b ws' β' p' c' ∧ BC.LftLe Γ.ctx β' β ∧
    ∀ Αm, MirIdx βt Αt Γ Α Αm → ∀ ms', MaskValid Γ.ctx Αt ws' ms' →
      ∃ ms, MaskValid Γ.ctx Αt ws ms ∧ ∃ X ⊆ Γ.exists,
        BC.ExtSubtype D Δ.toBC ⟨Γ.ctx, X, ∅⟩ Αm .regular (wrapM ws ms c) (wrapM ws' ms' c')) ∨
  ∀ Αm, MirIdx βt Αt Γ Α Αm → ∃ ms, MaskValid Γ.ctx Αt ws ms ∧
    ∃ (ws_m : List (Option Lifetime)) (ms_m : List Bool) (c_m : BC.Value) (X : Finset Lifetime)
      (β' : Option Lifetime),
      X ⊆ Γ.exists ∧ BC.LftLe Γ.ctx β' β ∧ MutXf D Δ Γ.ctx X β' c_m ∧
      MaskOk Γ.ctx X ws_m ms_m ∧
      (wrapM ws ms c = wrapM ws_m ms_m c_m ∨
        (X = ∅ ∧ BC.ExtSubtype D Δ.toBC ⟨Γ.ctx, ∅, ∅⟩ Αm .regular (wrapM ws ms c)
          (wrapM ws_m ms_m c_m)))

namespace MirResult

variable {βt : Option Lifetime} {Αt : BC.LftSet}

/-- A result in a context binding a part of the bindable lifetimes, with fewer forbidden
    lifetimes. -/
theorem lower {Γ : BC.ExtLftCtx} {E C : Finset Lifetime} {Α : BC.LftSet} {b c : BC.Value}
    {ws : List (Option Lifetime)} {β : Option Lifetime}
    (hE : E ⊆ Γ.exists) (hF : (⟨Γ.ctx, E, C⟩ : BC.ExtLftCtx).forbidden ⊆ Γ.forbidden)
    (h : MirResult D Δ βt Αt ⟨Γ.ctx, E, C⟩ Α b ws β c) : MirResult D Δ βt Αt Γ Α b ws β c := by
  rcases h with ⟨ws', β', p', c', hR, hβ, hm⟩ | hs
  case inl =>
    refine Or.inl ⟨ws', β', p', c', hR, hβ, fun Αm hI ms' hv' => ?_⟩
    obtain ⟨ms, hv, X, hX, e⟩ := hm Αm (hI.lower hF) ms' hv'
    exact ⟨ms, hv, X, hX.trans hE, e⟩
  case inr =>
    refine Or.inr fun Αm hI => ?_
    obtain ⟨ms, hv, ws_m, ms_m, c_m, X, β', hX, hβ', hx, hok, hseg⟩ := hs Αm (hI.lower hF)
    exact ⟨ms, hv, ws_m, ms_m, c_m, X, β', hX.trans hE, hβ', hx, hok, hseg⟩

theorem ofSeal {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {b c : BC.Value}
    {ws : List (Option Lifetime)} {β : Option Lifetime}
    (h : MirResult D Δ βt Αt Γ.seal Α b ws β c) : MirResult D Δ βt Αt Γ Α b ws β c :=
  MirResult.lower (E := ∅) (C := Γ.forbidden) (Finset.empty_subset _)
    (by simp [BC.ExtLftCtx.forbidden]) h

/-- Wrapping the target of a result in a loan that is not a shared loan. -/
theorem wrap {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {b b' c : BC.Value}
    {ws : List (Option Lifetime)} {β : Option Lifetime}
    (hw : ∀ ws' β' p' c', MutSpineW b' ws' β' p' c' → MutSpineW b ws' β' p' c')
    (h : MirResult D Δ βt Αt Γ Α b' ws β c) : MirResult D Δ βt Αt Γ Α b ws β c := by
  rcases h with ⟨ws', β', p', c', hR, hβ, hm⟩ | hs
  case inl => exact Or.inl ⟨ws', β', p', c', hw _ _ _ _ hR, hβ, hm⟩
  case inr => exact Or.inr hs

/-- A stop from a forgettability derivation of the spine. -/
theorem of_xf {Γ : BC.ExtLftCtx} {Α Αf : BC.LftSet} {a b p c : BC.Value}
    {ws : List (Option Lifetime)} {β μ : Option Lifetime} {inside : Bool}
    (hR : MutSpineW a ws β p c) (hf : BC.ExtForgettable D Δ.toBC Γ μ Αf inside a) :
    MirResult D Δ βt Αt Γ Α b ws β c := by
  refine Or.inr fun Αm _ => ?_
  obtain ⟨X, hX, hx, hws⟩ := hR.xfContent hf
  exact ⟨_, MaskValid.all_true ws, ws, _, c, X, β, hX, BC.LftLe.refl rfl, hx,
    MaskOk.all_true ws hws, Or.inl rfl⟩

/-- A result with no move of the content. -/
theorem same {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {b p c : BC.Value}
    {ws : List (Option Lifetime)} {β : Option Lifetime} (hR : MutSpineW b ws β p c) :
    MirResult D Δ βt Αt Γ Α b ws β c :=
  Or.inl ⟨ws, β, p, c, hR, BC.LftLe.refl rfl, fun _ _ ms' hv' =>
    ⟨ms', hv', ∅, Finset.empty_subset _, BC.ExtSubtype.refl_ext _⟩⟩

theorem seal_empty (Γ₀ : BC.LftCtx) :
    (⟨Γ₀, ∅, ∅⟩ : BC.ExtLftCtx).seal = ⟨Γ₀, ∅, ∅⟩ :=
  BC.ExtLftCtx.seal_ext Γ₀

/-- Composing the results of two steps in the sealed context. -/
theorem trans {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {v₁ v₂ c : BC.Value}
    {ws : List (Option Lifetime)} {β : Option Lifetime}
    (h₀ : MirResult D Δ βt Αt Γ.seal Α v₁ ws β c)
    (h₁ : ∀ ws' β' p' c', MutSpineW v₁ ws' β' p' c' → BC.LftLe Γ.ctx β' β →
      MirResult D Δ βt Αt Γ.seal Α v₂ ws' β' c') :
    MirResult D Δ βt Αt Γ Α v₂ ws β c := by
  have h0 : ∀ X : Finset Lifetime, X ⊆ Γ.seal.exists → X = ∅ := fun X hX =>
    Finset.subset_empty.mp (by simpa [BC.ExtLftCtx.seal] using hX)
  rcases h₀ with ⟨ws₁, β₁, p₁, c₁, hR₁, hβ₁, hm₀⟩ | hs₀
  case inr => exact MirResult.ofSeal (Or.inr hs₀)
  case inl =>
    rcases h₁ ws₁ β₁ p₁ c₁ hR₁ hβ₁ with ⟨ws₂, β₂, p₂, c₂, hR₂, hβ₂, hm₁⟩ | hs₁
    case inl =>
      refine Or.inl ⟨ws₂, β₂, p₂, c₂, hR₂, hβ₂.trans hβ₁, fun Αm hI ms₂ hv₂ => ?_⟩
      obtain ⟨ms₁, hv₁, X₁, hX₁, e₁⟩ := hm₁ Αm hI.toSeal ms₂ hv₂
      obtain ⟨ms, hv, X₀, hX₀, e₀⟩ := hm₀ Αm hI.toSeal ms₁ hv₁
      obtain rfl := h0 X₀ hX₀
      obtain rfl := h0 X₁ hX₁
      refine ⟨ms, hv, ∅, Finset.empty_subset _, .transRule (v₁ := wrapM ws₁ ms₁ c₁) ?_ ?_⟩
      · rw [seal_empty]
        exact e₀
      · rw [seal_empty]
        exact e₁
    case inr =>
      refine Or.inr fun Αm hI => ?_
      obtain ⟨ms₁, hv₁, ws_m, ms_m, c_m, X, β', hX, hβ', hx, hok, hseg⟩ := hs₁ Αm hI.toSeal
      obtain rfl := h0 X hX
      obtain ⟨ms, hv, X₀, hX₀, e₀⟩ := hm₀ Αm hI.toSeal ms₁ hv₁
      obtain rfl := h0 X₀ hX₀
      refine ⟨ms, hv, ws_m, ms_m, c_m, ∅, β', Finset.empty_subset _, hβ'.trans hβ₁, hx, hok,
        Or.inr ⟨rfl, ?_⟩⟩
      rcases hseg with heq | ⟨-, e₁⟩
      case inl =>
        rw [← heq]
        exact e₀
      case inr =>
        refine .transRule (v₁ := wrapM ws₁ ms₁ c₁) ?_ ?_
        · rw [seal_empty]
          exact e₀
        · rw [seal_empty]
          exact e₁

/-- **Mirroring ExtSubtype-SharedLoan**: the wrapper `α ≤ β` is copied unless `β` (hence `α`) is
    covered. -/
theorem shrLoan {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {α β β₀ : Option Lifetime} {τ' c : BC.Value}
    {ws₀ : List (Option Lifetime)} (hle : BC.LftLe Γ.ctx α β)
    (hnf : Γ.NotForbidden α ∧ Γ.NotForbidden β)
    (h : MirResult D Δ βt Αt (Γ.restrict α) (insert β Α) τ' ws₀ β₀ c) :
    MirResult D Δ βt Αt Γ Α (.shrLoan β τ') (α :: ws₀) β₀ c := by
  have hnfβ : (Γ.restrict α).NotForbidden β :=
    hnf.2.mono (BC.ExtLftCtx.forbidden_restrict Γ α).le
  rcases h with ⟨ws', β', p', c', hR', hβ', hm⟩ | hs
  case inl =>
    refine Or.inl ⟨β :: ws', β', p', c', .shrLoan rfl hR', hβ', fun Αm hI ms' hv' => ?_⟩
    cases hv' with
    | @cons _ b _ ms'₀ hb hv'₀ =>
      cases b with
      | true =>
        obtain ⟨ms₀, hv₀, X, hX, e⟩ := hm (insert β Αm) ((hI.restrict α).insertMir hnfβ) ms'₀ hv'₀
        refine ⟨true :: ms₀, .cons (fun h => absurd h (by simp)) hv₀, X,
          hX.trans (restrict_exists_subset Γ α), ?_⟩
        have hXΓ : X ⊆ Γ.exists := hX.trans (restrict_exists_subset Γ α)
        refine .shrLoan rfl rfl hle ⟨notForbidden_sub hnf.1 hXΓ, notForbidden_sub hnf.2 hXΓ⟩ ?_
        rw [restrict_of_le (le_of_mem_restrict hX)]
        exact e
      | false =>
        have hcov : Covered Γ.ctx Αt β := hb rfl
        obtain ⟨ms₀, hv₀, X, hX, e⟩ := hm Αm ((hI.restrict α).insertCov hcov) ms'₀ hv'₀
        exact ⟨false :: ms₀, .cons (fun _ => hcov.of_le hle) hv₀, X,
          hX.trans (restrict_exists_subset Γ α), e⟩
  case inr =>
    refine Or.inr fun Αm hI => ?_
    have hstop : ∀ Αi, MirIdx βt Αt (Γ.restrict α) (insert β Α) Αi →
        (∀ ms₀ ws_m ms_m c_m, MaskValid Γ.ctx Αt ws₀ ms₀ →
          BC.ExtSubtype D Δ.toBC ⟨Γ.ctx, ∅, ∅⟩ Αi .regular (wrapM ws₀ ms₀ c)
            (wrapM ws_m ms_m c_m) → MaskOk Γ.ctx ∅ ws_m ms_m →
          ∃ ms, MaskValid Γ.ctx Αt (α :: ws₀) ms ∧ ∃ ws_m' ms_m',
            MaskOk Γ.ctx ∅ ws_m' ms_m' ∧
            BC.ExtSubtype D Δ.toBC ⟨Γ.ctx, ∅, ∅⟩ Αm .regular (wrapM (α :: ws₀) ms c)
              (wrapM ws_m' ms_m' c_m)) →
        ∃ ms, MaskValid Γ.ctx Αt (α :: ws₀) ms ∧
          ∃ (ws_m : List (Option Lifetime)) (ms_m : List Bool) (c_m : BC.Value)
            (X : Finset Lifetime) (β' : Option Lifetime),
            X ⊆ Γ.exists ∧ BC.LftLe Γ.ctx β' β₀ ∧ MutXf D Δ Γ.ctx X β' c_m ∧
            MaskOk Γ.ctx X ws_m ms_m ∧
            (wrapM (α :: ws₀) ms c = wrapM ws_m ms_m c_m ∨
              (X = ∅ ∧ BC.ExtSubtype D Δ.toBC ⟨Γ.ctx, ∅, ∅⟩ Αm .regular (wrapM (α :: ws₀) ms c)
                (wrapM ws_m ms_m c_m))) := by
      intro Αi hIi hlift
      obtain ⟨ms₀, hv₀, ws_m, ms_m, c_m, X, β', hX, hβ', hx, hok, hseg⟩ := hs Αi hIi
      have hXΓ : X ⊆ Γ.exists := hX.trans (restrict_exists_subset Γ α)
      rcases hseg with heq | ⟨rfl, e⟩
      case inl =>
        refine ⟨true :: ms₀, .cons (fun h => absurd h (by simp)) hv₀, α :: ws_m, true :: ms_m,
          c_m, X, β', hXΓ, hβ', hx, .cons (fun _ => ⟨le_of_mem_restrict hX, ?_⟩) hok, ?_⟩
        · intro a ha hmem
          exact hnf.1 a ha (Finset.mem_union_left _ (hXΓ hmem))
        · left
          rw [wrapM_true, wrapM_true, heq]
      case inr =>
        obtain ⟨ms, hv, ws_m', ms_m', hok', e'⟩ := hlift ms₀ ws_m ms_m c_m hv₀ e hok
        exact ⟨ms, hv, ws_m', ms_m', c_m, ∅, β', Finset.empty_subset _, hβ', hx, hok',
          Or.inr ⟨rfl, e'⟩⟩
    by_cases hcov : Covered Γ.ctx Αt β
    case pos =>
      refine hstop Αm ((hI.restrict α).insertCov hcov) (fun ms₀ ws_m ms_m c_m hv₀ e hok => ?_)
      exact ⟨false :: ms₀, .cons (fun _ => hcov.of_le hle) hv₀, ws_m, ms_m, hok, e⟩
    case neg =>
      refine hstop (insert β Αm) ((hI.restrict α).insertMir hnfβ)
        (fun ms₀ ws_m ms_m c_m hv₀ e hok => ?_)
      refine ⟨true :: ms₀, .cons (fun h => absurd h (by simp)) hv₀, β :: ws_m, true :: ms_m,
        .cons (fun _ => ⟨fun _ hx => absurd hx (Finset.notMem_empty _),
          fun _ _ => Finset.notMem_empty _⟩) hok, ?_⟩
      have hnf0 : ∀ γ : Option Lifetime, (⟨Γ.ctx, ∅, ∅⟩ : BC.ExtLftCtx).NotForbidden γ :=
        BC.ExtLftCtx.notForbidden_ext Γ.ctx
      refine .shrLoan rfl rfl hle ⟨hnf0 _, hnf0 _⟩ ?_
      rw [restrict_of_le (fun _ hx => absurd hx (Finset.notMem_empty _))]
      exact e

/-- **Mirroring ExtSubtype-SharedLoan-Subsumed**: the wrapper `α ≤ β` (`β` in the step's index) is
    copied, and removed by SharedLoan-Subsumed through the copy of `β`, unless it is covered. -/
theorem subsumed {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {α β β₀ : Option Lifetime} {τ' c : BC.Value}
    {ws₀ : List (Option Lifetime)} (hβΑ : β ∈ Α) (hle : BC.LftLe Γ.ctx α β)
    (hnf : Γ.NotForbidden α ∧ Γ.NotForbidden β)
    (h : MirResult D Δ βt Αt (Γ.restrict α) Α τ' ws₀ β₀ c) :
    MirResult D Δ βt Αt Γ Α τ' (α :: ws₀) β₀ c := by
  have hwit : ∀ Αm, MirIdx βt Αt Γ Α Αm → ¬ Covered Γ.ctx Αt α → β ∈ Αm := by
    intro Αm hI hcov
    rcases hI.2 β hβΑ with hc | ⟨hm, -⟩
    case inl => exact absurd (hc.of_le hle) hcov
    case inr => exact hm
  have hnf0 : ∀ γ : Option Lifetime, (⟨Γ.ctx, ∅, ∅⟩ : BC.ExtLftCtx).NotForbidden γ :=
    BC.ExtLftCtx.notForbidden_ext Γ.ctx
  rcases h with ⟨ws', β', p', c', hR', hβ', hm⟩ | hs
  case inl =>
    refine Or.inl ⟨ws', β', p', c', hR', hβ', fun Αm hI ms' hv' => ?_⟩
    obtain ⟨ms₀, hv₀, X, hX, e⟩ := hm Αm (hI.restrict α) ms' hv'
    have hXΓ : X ⊆ Γ.exists := hX.trans (restrict_exists_subset Γ α)
    by_cases hcov : Covered Γ.ctx Αt α
    case pos => exact ⟨false :: ms₀, .cons (fun _ => hcov) hv₀, X, hXΓ, e⟩
    case neg =>
      refine ⟨true :: ms₀, .cons (fun h => absurd h (by simp)) hv₀, X, hXΓ, ?_⟩
      refine .shrLoanSubsumed rfl rfl (by simp) (hwit Αm hI hcov) hle
        ⟨notForbidden_sub hnf.1 hXΓ, notForbidden_sub hnf.2 hXΓ⟩ ?_
      rw [restrict_of_le (le_of_mem_restrict hX)]
      exact e
  case inr =>
    refine Or.inr fun Αm hI => ?_
    obtain ⟨ms₀, hv₀, ws_m, ms_m, c_m, X, β', hX, hβ', hx, hok, hseg⟩ := hs Αm (hI.restrict α)
    have hXΓ : X ⊆ Γ.exists := hX.trans (restrict_exists_subset Γ α)
    rcases hseg with heq | ⟨rfl, e⟩
    case inl =>
      refine ⟨true :: ms₀, .cons (fun h => absurd h (by simp)) hv₀, α :: ws_m, true :: ms_m,
        c_m, X, β', hXΓ, hβ', hx,
        .cons (fun _ => ⟨le_of_mem_restrict hX,
          fun a ha hmem => hnf.1 a ha (Finset.mem_union_left _ (hXΓ hmem))⟩) hok, Or.inl ?_⟩
      rw [wrapM_true, wrapM_true, heq]
    case inr =>
      by_cases hcov : Covered Γ.ctx Αt α
      case pos =>
        exact ⟨false :: ms₀, .cons (fun _ => hcov) hv₀, ws_m, ms_m, c_m, ∅, β',
          Finset.empty_subset _, hβ', hx, hok, Or.inr ⟨rfl, e⟩⟩
      case neg =>
        refine ⟨true :: ms₀, .cons (fun h => absurd h (by simp)) hv₀, ws_m, ms_m, c_m, ∅, β',
          Finset.empty_subset _, hβ', hx, hok, Or.inr ⟨rfl, ?_⟩⟩
        refine .shrLoanSubsumed rfl rfl (by simp) (hwit Αm hI hcov) hle ⟨hnf0 _, hnf0 _⟩ ?_
        rw [restrict_of_le (fun _ hx => absurd hx (Finset.notMem_empty _))]
        exact e

/-- **Mirroring ExtSubtype-SharedLoan-Dead-Left**: the dead wrapper is not copied. -/
theorem deadLeft {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {α β₀ : Option Lifetime} {τ' c : BC.Value}
    {ws₀ : List (Option Lifetime)} (hd : BC.LftDead Γ.ctx α)
    (h : MirResult D Δ βt Αt (Γ.restrict α) Α τ' ws₀ β₀ c) :
    MirResult D Δ βt Αt Γ Α τ' (α :: ws₀) β₀ c := by
  rcases h with ⟨ws', β', p', c', hR', hβ', hm⟩ | hs
  case inl =>
    refine Or.inl ⟨ws', β', p', c', hR', hβ', fun Αm hI ms' hv' => ?_⟩
    obtain ⟨ms₀, hv₀, X, hX, e⟩ := hm Αm (hI.restrict α) ms' hv'
    exact ⟨false :: ms₀, .cons (fun _ => Or.inl hd) hv₀, X,
      hX.trans (restrict_exists_subset Γ α), e⟩
  case inr =>
    refine Or.inr fun Αm hI => ?_
    obtain ⟨ms₀, hv₀, ws_m, ms_m, c_m, X, β', hX, hβ', hx, hok, hseg⟩ := hs Αm (hI.restrict α)
    exact ⟨false :: ms₀, .cons (fun _ => Or.inl hd) hv₀, ws_m, ms_m, c_m, X, β',
      hX.trans (restrict_exists_subset Γ α), hβ', hx, hok, hseg⟩

/-- **Mirroring ExtSubtype-SharedLoan-Right**: the new wrapper is copied unless it is covered. -/
theorem right {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {α β₀ : Option Lifetime} {τ' c : BC.Value}
    {ws : List (Option Lifetime)} (hnf : Γ.NotForbidden α)
    (h : MirResult D Δ βt Αt (Γ.restrict α) (insert α Α) τ' ws β₀ c) :
    MirResult D Δ βt Αt Γ Α (.shrLoan α τ') ws β₀ c := by
  have hnfα : (Γ.restrict α).NotForbidden α :=
    hnf.mono (BC.ExtLftCtx.forbidden_restrict Γ α).le
  rcases h with ⟨ws', β', p', c', hR', hβ', hm⟩ | hs
  case inl =>
    refine Or.inl ⟨α :: ws', β', p', c', .shrLoan rfl hR', hβ', fun Αm hI ms' hv' => ?_⟩
    cases hv' with
    | @cons _ b _ ms'₀ hb hv'₀ =>
      cases b with
      | true =>
        obtain ⟨ms, hv, X, hX, e⟩ := hm (insert α Αm) ((hI.restrict α).insertMir hnfα) ms'₀ hv'₀
        have hXΓ : X ⊆ Γ.exists := hX.trans (restrict_exists_subset Γ α)
        refine ⟨ms, hv, X, hXΓ, .shrLoanRight rfl rfl (notForbidden_sub hnf hXΓ) ?_⟩
        rw [restrict_of_le (le_of_mem_restrict hX)]
        exact e
      | false =>
        obtain ⟨ms, hv, X, hX, e⟩ := hm Αm ((hI.restrict α).insertCov (hb rfl)) ms'₀ hv'₀
        exact ⟨ms, hv, X, hX.trans (restrict_exists_subset Γ α), e⟩
  case inr =>
    refine Or.inr fun Αm hI => ?_
    by_cases hcov : Covered Γ.ctx Αt α
    case pos =>
      obtain ⟨ms, hv, ws_m, ms_m, c_m, X, β', hX, hβ', hx, hok, hseg⟩ :=
        hs Αm ((hI.restrict α).insertCov hcov)
      exact ⟨ms, hv, ws_m, ms_m, c_m, X, β', hX.trans (restrict_exists_subset Γ α), hβ', hx, hok,
        hseg⟩
    case neg =>
      obtain ⟨ms, hv, ws_m, ms_m, c_m, X, β', hX, hβ', hx, hok, hseg⟩ :=
        hs (insert α Αm) ((hI.restrict α).insertMir hnfα)
      rcases hseg with heq | ⟨rfl, e⟩
      case inl =>
        exact ⟨ms, hv, ws_m, ms_m, c_m, X, β', hX.trans (restrict_exists_subset Γ α), hβ', hx,
          hok, Or.inl heq⟩
      case inr =>
        refine ⟨ms, hv, α :: ws_m, true :: ms_m, c_m, ∅, β', Finset.empty_subset _, hβ', hx,
          .cons (fun _ => ⟨fun _ hx => absurd hx (Finset.notMem_empty _),
            fun _ _ => Finset.notMem_empty _⟩) hok, Or.inr ⟨rfl, ?_⟩⟩
        refine .shrLoanRight rfl rfl (BC.ExtLftCtx.notForbidden_ext Γ.ctx α) ?_
        rw [restrict_of_le (fun _ hx => absurd hx (Finset.notMem_empty _))]
        exact e

end MirResult

/-- **The mirror of one step from a wrapped mutable borrow** in a regular-mode chain context (the
    analogue of `MutSpine.step` for the content, under the copied wrappers). -/
theorem MutSpineW.step {βt : Option Lifetime} {Αt : BC.LftSet} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value}
    (h : BC.ExtSubtype D Δ.toBC Γ Α m a b) (hm : m = .regular)
    {ws : List (Option Lifetime)} {β : Option Lifetime} {p c : BC.Value}
    (hR : MutSpineW a ws β p c) (hβ : BC.LftLe Γ.ctx β βt) :
    MirResult D Δ βt Αt Γ Α b ws β c := by
  revert hβ
  revert hR
  revert c
  revert p
  revert β
  revert ws
  revert hm
  apply BC.ExtSubtype.recAll
    (motive_1 := fun Γ Α m a b _ => m = .regular →
      ∀ (ws : List (Option Lifetime)) (β : Option Lifetime) (p c : BC.Value),
      MutSpineW a ws β p c → BC.LftLe Γ.ctx β βt → MirResult D Δ βt Αt Γ Α b ws β c)
    (motive_2 := fun _ _ _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ _ _ => True) (t := h)
  case covariant | contravariant | invariant | fVar | fBox | fLit | fShrBorrow | fBot | fFnPtr
    | fTuple | fMutLoan | fShrLoan | fMutBorrow | fResBorrow | fResLoan | fAdt | fCons
    | fConsExists | fStruct | fSymbolic | fIfThenElse =>
    intros
    trivial
  case literalValue | shrBorrow | box | tuple | adt | cons | consAdt | adtStruct
    | symbolicElim | symbolicSubtype | ifThenElse =>
    intros
    subst_vars
    exact absurd ‹MutSpineW _ _ _ _ _›.toSpine.head_ok (by simp [MutSpineHead])
  case sharedShrLoanLeft | sharedBot | sharedMutLoanRight | sharedResLoan
    | sharedResLoanActivate =>
    intros
    subst_vars
    exact absurd ‹BC.ExtSubtypeMode.IsShared _› (by simp [BC.ExtSubtypeMode.IsShared])
  case mutBorrowExists | sharedMutLoanExists | sharedResLoanExists | sharedResBorrowExists
    | sharedAdtStructView | sharedConsAdtView =>
    intros
    subst_vars
    contradiction
  case fnPtr =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrep
    intros
    exact absurd hrep ‹MutSpineW _ _ _ _ _›.toSpine.head_ok.replaceDead_ne_fnPtr
  case refl =>
    intro Γ Α m v₀ v₁ τ he₀ he₁ _ _ ws β p c hR _
    subst he₀ he₁
    exact MirResult.same hR
  case transRule =>
    intro Γ Α m v₀ v₁ v₂ s₀ s₁ ih₀ ih₁ hm ws β p c hR hβ
    exact MirResult.trans (ih₀ hm ws β p c hR hβ)
      (fun ws' β' p' c' hR' hβ' => ih₁ hm ws' β' p' c' hR' (hβ'.trans hβ))
  case mutBorrow =>
    intro Γ Α m v₀ v₁ α β τ_p τ'_p τ_c τ'_c he₀ he₁ hge _ _ hc _ _ hm ws β₀ p₀ c₀ hR hβ
    subst he₀ he₁ hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hR.mutBorrow_inv
    refine Or.inl ⟨[], β, τ'_p, τ'_c, .mutBorrow rfl, hge, fun Αm hI ms' _ => ?_⟩
    refine ⟨[], .nil, Γ.exists, subset_rfl, ?_⟩
    rw [wrapM_nil, wrapM_nil]
    exact hI.core (X := Γ.exists) (C := Γ.consumed) hβ Finset.subset_union_left hc
  case resBorrow =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_f τ'_f he₀ he₁ _ hge _ hp _ _ _ hm ws β₀ p₀ c₀ hR hβ
    subst he₀ he₁ hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hR.resBorrow_inv
    refine Or.inl ⟨[], β', τ'_f, τ'_p, .resBorrow rfl, hge, fun Αm hI ms' _ => ?_⟩
    refine ⟨[], .nil, ∅, Finset.empty_subset _, ?_⟩
    rw [wrapM_nil, wrapM_nil]
    exact hI.toSeal.core (X := ∅) (C := Γ.forbidden) hβ (Finset.empty_subset _) hp
  case resBorrowActivate =>
    intro Γ Α m v₀ v₁ α β τ_p τ_f he₀ he₁ _ _ _ hm ws β₀ p₀ c₀ hR _
    subst he₀ he₁ hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hR.resBorrow_inv
    exact MirResult.same (.mutBorrow rfl)
  case resBorrowRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_f he₀ he₁ _ hm ws β₀ p₀ c₀ hR _
    subst he₀ he₁ hm
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hR.mutBorrow_inv
    exact MirResult.same (.resBorrow rfl)
  case bot =>
    intro Γ Α m v₀ v₁ τ τ_b he₀ _ hxf
    intros
    subst he₀
    exact MirResult.of_xf ‹MutSpineW _ _ _ _ _› hxf
  case mutLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ _ _ _ _ hxf
    intros
    subst he₀
    exact MirResult.of_xf ‹MutSpineW _ _ _ _ _› hxf
  case mutLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ _ _ ih hm ws β₀ p c hR hβ
    subst he₀ he₁ hm
    exact MirResult.ofSeal ((ih rfl ws β₀ p c hR.mutLoan_inv hβ).wrap
      (fun _ _ _ _ h => .mutLoan rfl h))
  case mutLoanSame =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ ih hm ws β₀ p c hR hβ
    subst he₀ he₁ hm
    exact MirResult.ofSeal ((ih rfl ws β₀ p c hR hβ).wrap (fun _ _ _ _ h => .mutLoan rfl h))
  case resLoan =>
    intro Γ Α m v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he₀ he₁ _ _ _ _ _ _ _ _ ihf hm
      ws β₀ p c hR hβ
    subst he₀ he₁ hm
    rcases hR.resLoan_inv with hR' | ⟨rfl, rfl, rfl, rfl⟩
    case inl =>
      exact MirResult.ofSeal ((ihf rfl ws β₀ p c hR' hβ).wrap
        (fun _ _ _ _ h => .resLoan rfl h))
    case inr =>
      refine Or.inl ⟨[], α', τ'_p, τ'_c, .resLoanCore rfl, ‹BC.LftGe Γ.ctx _ α'›,
        fun Αm hI ms' _ => ⟨[], .nil, Γ.exists, subset_rfl, ?_⟩⟩
      rw [wrapM_nil, wrapM_nil]
      exact hI.core (X := Γ.exists) (C := Γ.consumed) hβ Finset.subset_union_left
        ‹BC.ExtSubtype _ _ Γ (BC.LftSet.filterLe _ _ _) _ _ τ'_c›
  case resLoanActivate =>
    intro Γ Α m v₀ v₁ α β β' τ_p τ_c τ_f τ'_f he₀ he₁ _ _ _ _ _ hxf _ _ ihf hm ws β₀ p₀ c₀ hR hβ
    subst he₀ he₁ hm
    rcases hR.resLoan_inv with hR' | ⟨rfl, rfl, rfl, rfl⟩
    case inl =>
      exact MirResult.ofSeal ((ihf rfl ws β₀ p₀ c₀ hR' hβ).wrap
        (fun _ _ _ _ h => .mutLoan rfl h))
    case inr => exact MirResult.of_xf (.mutBorrow rfl) hxf
  case resLoanDeadRight =>
    intro Γ Α m v₀ v₁ α β τ_p τ_c τ_f he₀ he₁
    intros
    subst he₀ he₁
    exact MirResult.same (.resLoan rfl ‹MutSpineW _ _ _ _ _›.mutLoan_inv)
  case mutLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ _ _ ih hm ws β₀ p c hR hβ
    subst he₀ he₁ hm
    exact ih rfl ws β₀ p c hR.mutLoan_inv hβ
  case shrLoan =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ hle hnf _ ih hm ws β₀ p c hR hβ
    subst he₀ he₁ hm
    obtain ⟨ws₀, rfl, hR₀⟩ := hR.shrLoan_inv
    exact MirResult.shrLoan hle hnf (ih rfl ws₀ β₀ p c hR₀ hβ)
  case shrLoanSubsumed =>
    intro Γ Α m v₀ v₁ α β τ τ' he₀ he₁ _ hβΑ hle hnf _ ih hm ws β₀ p c hR hβ
    subst he₀ he₁ hm
    obtain ⟨ws₀, rfl, hR₀⟩ := hR.shrLoan_inv
    exact MirResult.subsumed hβΑ hle hnf (ih rfl ws₀ β₀ p c hR₀ hβ)
  case shrLoanDeadLeft =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ _ hd _ ih hm ws β₀ p c hR hβ
    subst he₀ he₁ hm
    obtain ⟨ws₀, rfl, hR₀⟩ := hR.shrLoan_inv
    exact MirResult.deadLeft hd (ih rfl ws₀ β₀ p c hR₀ hβ)
  case shrLoanRight =>
    intro Γ Α m v₀ v₁ α τ τ' he₀ he₁ hnf _ ih hm ws β₀ p c hR hβ
    subst he₀ he₁ hm
    exact MirResult.right hnf (ih rfl ws β₀ p c hR hβ)


/-! ### Along a chain -/

private theorem ite_le_of_subset {X X' : Finset Lifetime} (hX : X ⊆ X') (γ : Lifetime) :
    (if γ ∈ X then 1 else 0) ≤ (if γ ∈ X' then 1 else 0) := by
  by_cases hγ : γ ∈ X
  case pos => simp [hγ, hX hγ]
  case neg => simp [hγ]

private theorem card_filter_succ {n : Nat} (Xs : Fin (n + 1) → Finset Lifetime) (γ : Lifetime) :
    (Finset.univ.filter (fun i => γ ∈ Xs i)).card =
      (if γ ∈ Xs 0 then 1 else 0) +
        (Finset.univ.filter (fun i : Fin n => γ ∈ Xs i.succ)).card := by
  rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter]

/-- Forgetting the content of a wrapped mutable borrow of lifetime `β' ≤ βt` under the selected
    wrappers, at `μ^? = βt`, when no bindable lifetime is below `βt`. -/
private theorem MutXf.close_wrap (hD : D.WellFormed) {Γ₀ : BC.LftCtx} {X : Finset Lifetime}
    {β' βt : Option Lifetime} {ws : List (Option Lifetime)} {ms : List Bool} {c : BC.Value}
    (Α' : BC.LftSet) (h : MutXf D Δ Γ₀ X β' c) (hok : MaskOk Γ₀ X ws ms)
    (hw : (wrapM ws ms c).WellFormed D Δ.toBC) (hβ : BC.LftLe Γ₀ β' βt)
    (hnb : ∀ x ∈ X, ¬ BC.LftLe Γ₀ (some x) βt) :
    BC.ExtForgettable D Δ.toBC ⟨Γ₀, X, ∅⟩ βt Α' true (wrapM ws ms c) := by
  obtain ⟨Αc, hx⟩ := h
  have hnb' : BC.ExtLftCtx.NotBelow ⟨Γ₀, X, ∅⟩ βt := hnb
  exact (wrapM_forget hok hx Α').le_mu hD hw (fun _ _ hx => absurd hx (Finset.notMem_empty _))
    hnb' hβ

/-- **The mirror along a chain**, from the end: for a chain from a wrapped mutable borrow
    `(ws, β, c)` (`β^? ≤ βt`) whose last type is forgettable, some valid mask of `ws` gives a
    chain from the copied content to a value forgettable at `μ^? = βt`, `inside = true`, within
    the budget of the chain and of the final forgettability. -/
private theorem MutSpineW.content_aux (hD : D.WellFormed) {Γ₀ : BC.LftCtx} {Α Α' : BC.LftSet}
    {βt : Option Lifetime} (hΑ' : ∀ y ∈ BC.LftSet.filterLe Γ₀ βt Α, y ∈ Α')
    {μ : Option Lifetime} {inside : Bool} {Xf : Finset Lifetime}
    (hXf : ∀ x ∈ Xf, ¬ BC.LftLe Γ₀ (some x) βt) :
    ∀ (n : Nat) (τs : Fin (n + 1) → BC.Value) (Xs : Fin n → Finset Lifetime) (Y : LftMultiset),
      (τs 0).WellFormed D Δ.toBC →
      (∀ γ, (Finset.univ.filter (fun i => γ ∈ Xs i)).card ≤ Y.count γ) →
      (∀ i, ∀ γ ∈ Xs i, ¬ BC.LftLe Γ₀ (some γ) βt) →
      (∀ i, BC.ExtSubtype D Δ.toBC ⟨Γ₀, Xs i, ∅⟩ Α .regular (τs i.castSucc) (τs i.succ)) →
      BC.ExtForgettable D Δ.toBC ⟨Γ₀, Xf, ∅⟩ μ Α inside (τs (Fin.last n)) →
      ∀ (ws : List (Option Lifetime)) (β : Option Lifetime) (p c : BC.Value),
      MutSpineW (τs 0) ws β p c → BC.LftLe Γ₀ β βt →
      ∃ ms, MaskValid Γ₀ Α ws ms ∧ ∃ (Y' : LftMultiset) (X : Finset Lifetime) (ρ : BC.Value),
        (∀ γ, Y'.count γ + (if γ ∈ X then 1 else 0) ≤
          Y.count γ + (if γ ∈ Xf then 1 else 0)) ∧
        Chain D Δ (.ext Γ₀) Y' Α' .regular (wrapM ws ms c) ρ ∧
        BC.ExtForgettable D Δ.toBC ⟨Γ₀, X, ∅⟩ βt Α' true ρ := by
  intro n
  induction n with
  | zero =>
    intro τs Xs Y hw0 _ _ _ hfin ws β p c hR hβ
    have e : τs (Fin.last 0) = τs 0 := rfl
    rw [e] at hfin
    obtain ⟨X, hX, hx, hws⟩ := hR.xfContent hfin
    obtain ⟨-, hwc⟩ := hR.toSpine.wf hw0
    refine ⟨_, MaskValid.all_true ws, ⟨fun _ => 0⟩, X, _, fun γ => ?_, Chain.refl _,
      MutXf.close_wrap hD Α' hx (MaskOk.all_true ws hws) (wrapM_wf hwc _ _) hβ
        (fun x hx' => hXf x (hX hx'))⟩
    have h := ite_le_of_subset (X' := Xf) hX γ
    change 0 + _ ≤ _
    omega
  | succ n ih =>
    intro τs Xs Y hw0 hY hnb hsteps hfin ws β p c hR hβ
    let Ytl : LftMultiset :=
      ⟨fun γ => (Finset.univ.filter (fun i : Fin n => γ ∈ Xs i.succ)).card⟩
    have hYtl : ∀ γ, (if γ ∈ Xs 0 then 1 else 0) + Ytl.count γ ≤ Y.count γ := by
      intro γ
      have h := hY γ
      rw [card_filter_succ] at h
      exact h
    have hs0 : BC.ExtSubtype D Δ.toBC ⟨Γ₀, Xs 0, ∅⟩ Α .regular (τs 0) (τs 1) := hsteps 0
    have hw1 : (τs 1).WellFormed D Δ.toBC := hs0.wf_fwd hD hw0
    obtain ⟨-, hwc⟩ := hR.toSpine.wf hw0
    have hI : MirIdx βt Α ⟨Γ₀, Xs 0, ∅⟩ Α Α' :=
      ⟨hΑ', fun g hg => Or.inl (Or.inr ⟨g, hg, BC.LftLe.refl rfl⟩)⟩
    rcases MutSpineW.step (βt := βt) (Αt := Α) hs0 rfl hR hβ with
      ⟨ws', β', p', c', hR', hβ', hm⟩ | hstop
    case inl =>
      have hfin' : BC.ExtForgettable D Δ.toBC ⟨Γ₀, Xf, ∅⟩ μ Α inside
          ((fun i : Fin (n + 1) => τs i.succ) (Fin.last n)) := by
        simp only [Fin.succ_last]
        exact hfin
      obtain ⟨ms', hv', Y'', X, ρ, hb, hch, hx⟩ := ih (fun i => τs i.succ) (fun i => Xs i.succ)
        Ytl hw1 (fun _ => le_rfl) (fun i => hnb i.succ) (fun i => hsteps i.succ) hfin'
        ws' β' p' c' hR' (hβ'.trans hβ)
      obtain ⟨ms, hv, X₀, hX₀, e₀⟩ := hm Α' hI ms' hv'
      refine ⟨ms, hv, ⟨fun γ => (if γ ∈ X₀ then 1 else 0) + Y''.count γ⟩, X, ρ, fun γ => ?_, ?_, hx⟩
      · have h₁ := hb γ
        have h₂ := hYtl γ
        have h₃ := ite_le_of_subset (X' := Xs 0) hX₀ γ
        change (if γ ∈ X₀ then 1 else 0) + Y''.count γ + _ ≤ _
        omega
      · refine Chain.append (Y₁ := ⟨fun γ => if γ ∈ X₀ then 1 else 0⟩)
          (Chain.of_step (X := X₀) (fun γ hγ => by simp [hγ]) ?_) hch (fun γ => le_rfl)
        rw [Chain.ext_ctx]
        exact e₀
    case inr =>
      obtain ⟨ms, hv, ws_m, ms_m, c_m, X, β', hX, hβ', hx, hok, hseg⟩ := hstop Α' hI
      have hnbX : ∀ x ∈ X, ¬ BC.LftLe Γ₀ (some x) βt := fun x hx' => hnb 0 x (hX hx')
      have hbud : ∀ γ, 0 + (if γ ∈ X then 1 else 0) ≤ Y.count γ + (if γ ∈ Xf then 1 else 0) := by
        intro γ
        have h₁ := ite_le_of_subset (X' := Xs 0) hX γ
        have h₂ := hYtl γ
        omega
      rcases hseg with heq | ⟨rfl, e⟩
      case inl =>
        have hwm : (wrapM ws_m ms_m c_m).WellFormed D Δ.toBC := by
          rw [← heq]
          exact wrapM_wf hwc _ _
        refine ⟨ms, hv, ⟨fun _ => 0⟩, X, _, hbud, ?_,
          MutXf.close_wrap hD Α' hx hok hwm (hβ'.trans hβ) hnbX⟩
        rw [heq]
        exact Chain.refl _
      case inr =>
        have hwm : (wrapM ws_m ms_m c_m).WellFormed D Δ.toBC := e.wf_fwd hD (wrapM_wf hwc _ _)
        exact ⟨ms, hv, ⟨fun _ => 0⟩, ∅, _, hbud, Chain.of_ext e,
          MutXf.close_wrap hD Α' hx hok hwm (hβ'.trans hβ) hnbX⟩

private theorem count_finset_val'' (X : Finset Lifetime) (γ : Lifetime) :
    X.val.count γ = if γ ∈ X then 1 else 0 := by
  by_cases hγ : γ ∈ X
  case pos =>
    rw [if_pos hγ]
    exact Multiset.count_eq_one_of_mem X.nodup hγ
  case neg =>
    rw [if_neg hγ]
    exact Multiset.count_eq_zero.mpr hγ

/-- **The content half of a `chain_forget` of a wrapped mutable borrow** (`MutSpine a β p σ`): a
    `chain_forget` of `a` in `ext(Γ₀)`, at any `inside`, gives a `chain_forget` of the content `σ` at
    `μ^? = β`, `inside = true`, at any index containing `filter(Γ₀, β, Α)` (the second premise of
    Forgettable-MutableBorrow), when no budget lifetime is below `β`. The content is followed
    under a copy of the shared loans the chain wraps around the borrow (`MutSpineW.content_aux`),
    prefixed by ExtSubtype-SharedLoan-Right. -/
theorem chainForget.spine_content (hD : D.WellFormed) {Γ₀ : BC.LftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool}
    {β : Option Lifetime} {a p σ : BC.Value} (Α' : BC.LftSet)
    (hΑ' : ∀ y ∈ BC.LftSet.filterLe Γ₀ β Α, y ∈ Α') (hR0 : MutSpine a β p σ)
    (h : chainForget D Δ (.ext Γ₀) μ Α Y inside a)
    (hw : a.WellFormed D Δ.toBC) (hnb : ∀ x ∈ Y, ¬ BC.LftLe Γ₀ (some x) β) :
    chainForget D Δ (.ext Γ₀) β Α' Y true σ := by
  obtain ⟨Y₁, X, τ', hle, _, hch, hxf⟩ := h
  have hY₁ : Y₁ ≤ Y := le_trans (Multiset.le_add_right _ _) hle
  obtain ⟨ws, hR⟩ := hR0.toW
  obtain ⟨n, τs, Xs, h0, hn, hcov, hsteps⟩ := hch
  have hw0 : (τs 0).WellFormed D Δ.toBC := by
    rw [h0]
    exact hw
  have hnbXs : ∀ i, ∀ γ ∈ Xs i, ¬ BC.LftLe Γ₀ (some γ) β := fun i γ hγ => hnb γ
    (Multiset.mem_of_le hY₁ (LftMultiset.Bounds.mem_ofMultiset (LftMultiset.Covers.bounds hcov i) hγ))
  have hXY : ∀ x ∈ X, x ∈ Y := fun x hx =>
    Multiset.mem_of_le hle (Multiset.mem_add.mpr (Or.inr (Finset.mem_val.mpr hx)))
  have hsteps' : ∀ i, BC.ExtSubtype D Δ.toBC ⟨Γ₀, Xs i, ∅⟩ Α .regular (τs i.castSucc)
      (τs i.succ) := by
    intro i
    have h := hsteps i
    rw [Chain.ext_ctx] at h
    exact h
  rw [Chain.ext_ctx] at hxf
  rw [← hn] at hxf
  obtain ⟨ms, -, Y', X', ρ, hb, hc, hx⟩ := MutSpineW.content_aux hD hΑ'
    (fun x hx => hnb x (hXY x hx)) n τs Xs Y₁ hw0 hcov hnbXs hsteps' hxf ws β p σ (h0 ▸ hR)
    (BC.LftLe.refl rfl)
  refine ⟨Y₁ + X.val - X'.val, X', ρ, ?_, by simp [BC.ExtLftCtx.ext], ?_, ?_⟩
  · rw [Multiset.le_iff_count]
    intro γ
    have h₁ := hb γ
    have h₂ := Multiset.le_iff_count.mp hle γ
    rw [Multiset.count_add, Multiset.count_sub, Multiset.count_add, count_finset_val'',
      count_finset_val'']
    rw [Multiset.count_add, count_finset_val''] at h₂
    change Y'.count γ + _ ≤ Y₁.count γ + _ at h₁
    generalize (if γ ∈ X' then 1 else 0) = c at h₁ ⊢
    generalize (if γ ∈ X then 1 else 0) = d at h₁ h₂ ⊢
    omega
  · refine (Chain.cons (wrapM_prefix Γ₀ σ ws ms Α') hc).mono_budget (fun γ => ?_)
    have h₁ := hb γ
    change Y'.count γ ≤ (Y₁ + X.val - X'.val).count γ
    change Y'.count γ + _ ≤ Y₁.count γ + _ at h₁
    rw [Multiset.count_sub, Multiset.count_add, count_finset_val'', count_finset_val'']
    omega
  · rw [Chain.ext_ctx]
    exact hx

/-- `chainForget.spine_content` at a mutable borrow. -/
theorem chainForget.mutBorrow_content (hD : D.WellFormed) {Γ₀ : BC.LftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool}
    {β : Option Lifetime} {p σ : BC.Value} (Α' : BC.LftSet)
    (hΑ' : ∀ y ∈ BC.LftSet.filterLe Γ₀ β Α, y ∈ Α')
    (h : chainForget D Δ (.ext Γ₀) μ Α Y inside (.mutBorrow β p σ))
    (hw : (BC.Value.mutBorrow β p σ).WellFormed D Δ.toBC)
    (hnb : ∀ x ∈ Y, ¬ BC.LftLe Γ₀ (some x) β) :
    chainForget D Δ (.ext Γ₀) β Α' Y true σ :=
  chainForget.spine_content hD Α' hΑ' (.mutBorrow rfl) h hw hnb

/-- **The reserved-loan head, content part**: a `chain_forget` of `resLoan(α, τ_p, σ, β, τ_f)`
    gives a `chain_forget` of the content `σ` at `μ^? = α`, `inside = true`. -/
theorem chainForget.resLoan_content (hD : D.WellFormed) {Γ₀ : BC.LftCtx}
    {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool}
    {α : Option Lifetime} {β : Option BC.LftVar} {τ_p σ τ_f : BC.Value} (Α' : BC.LftSet)
    (hΑ' : ∀ y ∈ BC.LftSet.filterLe Γ₀ α Α, y ∈ Α')
    (h : chainForget D Δ (.ext Γ₀) μ Α Y inside (.resLoan α τ_p σ β τ_f))
    (hw : (BC.Value.resLoan α τ_p σ β τ_f).WellFormed D Δ.toBC)
    (hnb : ∀ x ∈ Y, ¬ BC.LftLe Γ₀ (some x) α) :
    chainForget D Δ (.ext Γ₀) α Α' Y true σ :=
  chainForget.spine_content hD Α' hΑ' (.resLoanCore rfl) h hw hnb

end BorrowCheck.LLBCA

end
