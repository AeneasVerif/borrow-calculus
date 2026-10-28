module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenInvMove

@[expose] public section

/-! # The pair conjuncts of the reorganization invariant across subtyped writes

The lifetime-ending steps that restore a value write the result of a subtyping sequence
(`subtypedValSequence`) whose steps come from BC: the views and types they introduce are BC
types valid in `toBC(Γ)`, hence free of the hidden lifetimes `Γ.hidden`. LLBCα subtyping keeps
the heads of the pairs it rewrites (loan identity, stored set, initial lifetime) and extends
their stored views; it keeps the ADT hidden lists of the contents.

`Value.HeadReadsBackFree Γ Hid` records exactly this for a written value against its source:
every head of the result comes from a head of the source whose views it extends by views free
of `Hid`, at an anchor index covering the source's, with children of no more ADT hidden
lifetimes and BC images gaining only lifetimes outside `Hid`; or it is a fresh virtual mutable
loan that already satisfies its transport clause. From it (with `Hid = Γ.hidden` and the
result's hidden lifetimes in `Hid`), the cyclic-set coverage and the transport hidden-freeness
carry over (`Env.CyclicSetsCoveredAt.of_headReadsBackFree`,
`Env.TransportHiddenFree.of_headReadsBackFree`): subtyping adds no hidden lifetime to the
stored views that could meet the ADT hidden lifetimes of a partner's content. -/

namespace BorrowCheck.LLBCA

/-- A kept anchor set is covered. -/
theorem CyclicSetCoveredBy.of_lftSetKept {Γ : LftCtx} {A A' : BC.LftSet}
    (h : LftSetKept Γ A A') : CyclicSetCoveredBy Γ A A' := by
  intro γ hγ
  rcases h γ hγ with hmem | hd
  case inl => exact Or.inr (Or.inl hmem)
  case inr => exact Or.inl hd

/-- Coverage is transitive. -/
theorem CyclicSetCoveredBy.trans {Γ : LftCtx} {Α_c A A' : BC.LftSet}
    (h₁ : CyclicSetCoveredBy Γ Α_c A) (h₂ : CyclicSetCoveredBy Γ A A') :
    CyclicSetCoveredBy Γ Α_c A' := by
  intro γ hγ
  rcases h₁ γ hγ with hd | hmem | ⟨x, hx, hle, hlive⟩
  case inl => exact Or.inl hd
  case inr.inl => exact h₂ γ hmem
  case inr.inr =>
    rcases h₂ (some x) hx with hd | hx' | ⟨y, hy, hxy, hylive⟩
    case inl => exact Or.inl (hd.leDead hle)
    case inr.inl => exact Or.inr (Or.inr ⟨x, hx', hle, hlive⟩)
    case inr.inr => exact Or.inr (Or.inr ⟨y, hy, BC.LftLe.trans hle hxy, hylive⟩)

/-- Coverage passes to the `filter_{Γ,μ}` of both anchor sets. -/
theorem CyclicSetCoveredBy.filterLe {Γ : LftCtx} {A A' : BC.LftSet}
    (h : CyclicSetCoveredBy Γ A A') (μ : Option Lifetime) :
    CyclicSetCoveredBy Γ (BC.LftSet.filterLe Γ μ A) (BC.LftSet.filterLe Γ μ A') := by
  intro β hβ
  obtain ⟨hlv, hle, γ, hγ, hβγ⟩ := BC.LftSet.mem_filterLe.mp hβ
  rcases h γ hγ with hd | hγ' | ⟨x, hx, hγx, -⟩
  case inl => exact Or.inl (hd.leDead hβγ)
  case inr.inl => exact Or.inr (Or.inl (BC.LftSet.mem_filterLe.mpr ⟨hlv, hle, γ, hγ', hβγ⟩))
  case inr.inr =>
    exact Or.inr (Or.inl
      (BC.LftSet.mem_filterLe.mpr ⟨hlv, hle, some x, hx, BC.LftLe.trans hβγ hγx⟩))

/-- The stored views of a head: none for the borrows of the mutable families, a non-empty list
    for the others. -/
theorem Value.hiddenInvHead_views {v : Value} {k : Nat} {ℓ : Option LoanId} {A : BC.LftSet}
    {b : Option Lifetime} {vs : List BC.Value} (h : v.hiddenInvHead = some (k, ℓ, A, b, vs)) :
    ((k = 0 ∨ k = 3) ∧ vs = []) ∨ (k ≠ 0 ∧ k ≠ 3 ∧ ∃ τ τs, vs = τ :: τs) := by
  cases v with
  | mutBorrow =>
      simp only [Value.hiddenInvHead, Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inl ⟨Or.inl h.1.symm, h.2.2.2.2.symm⟩
  | cyclicMutBorrow =>
      simp only [Value.hiddenInvHead, Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inl ⟨Or.inr h.1.symm, h.2.2.2.2.symm⟩
  | mutLoan _ _ _ _ τ_f τs =>
      simp only [Value.hiddenInvHead, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -, -, rfl⟩ := h
      exact Or.inr ⟨by decide, by decide, τ_f, τs, rfl⟩
  | virtualMutLoan _ _ _ τ_f τs =>
      simp only [Value.hiddenInvHead, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -, -, rfl⟩ := h
      exact Or.inr ⟨by decide, by decide, τ_f, τs, rfl⟩
  | cyclicMutLoan _ _ _ _ τ_f τs =>
      simp only [Value.hiddenInvHead, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -, -, rfl⟩ := h
      exact Or.inr ⟨by decide, by decide, τ_f, τs, rfl⟩
  | resLoan _ _ _ _ _ _ _ _ _ τ_f τs =>
      simp only [Value.hiddenInvHead, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -, -, rfl⟩ := h
      exact Or.inr ⟨by decide, by decide, τ_f, τs, rfl⟩
  | resBorrow _ _ _ _ p ts _ _ _ _ =>
      simp only [Value.hiddenInvHead, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -, -, rfl⟩ := h
      exact Or.inr ⟨by decide, by decide, p, ts, rfl⟩
  | cyclicResLoan _ _ _ _ _ τ_f τs _ =>
      simp only [Value.hiddenInvHead, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -, -, rfl⟩ := h
      exact Or.inr ⟨by decide, by decide, τ_f, τs, rfl⟩
  | cyclicResBorrow _ _ _ _ _ _ p ts =>
      simp only [Value.hiddenInvHead, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -, -, rfl⟩ := h
      exact Or.inr ⟨by decide, by decide, p, ts, rfl⟩
  | lit | var | tuple | deadMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | activatedResBorrow | activatedResLoan | box | adt | bot | fnPtr | ifThenElse | ghost =>
      simp [Value.hiddenInvHead] at h

/-- Lean-only (proof-side): the head of `w'` extends that of `w` — same kind, loan identity,
    stored set and initial lifetime — and every stored view of `w'` is one of `w` or is free of
    `Hid`. -/
def Value.HeadExtends (Hid : Finset Lifetime) (w w' : Value) : Prop :=
  ∃ k ℓ A b vs vs', w.hiddenInvHead = some (k, ℓ, A, b, vs) ∧
    w'.hiddenInvHead = some (k, ℓ, A, b, vs') ∧ ∀ σ ∈ vs', σ ∈ vs ∨ Disjoint σ.lifetimes Hid

/-- Equal heads extend each other. -/
theorem Value.HeadExtends.of_eq {Hid : Finset Lifetime} {w w' : Value}
    (h : w.hiddenInvHead = w'.hiddenInvHead) (hne : w'.hiddenInvHead ≠ none) :
    Value.HeadExtends Hid w w' := by
  obtain ⟨⟨k, ℓ, A, b, vs⟩, hw'⟩ := Option.ne_none_iff_exists'.mp hne
  exact ⟨k, ℓ, A, b, vs, vs, h.trans hw', hw', fun σ hσ => Or.inl hσ⟩

/-- The source head of an extension, at the result's head fields. -/
theorem Value.HeadExtends.of_head {Hid : Finset Lifetime} {w w' : Value} {k : Nat}
    {ℓ : Option LoanId} {A : BC.LftSet} {b : Option Lifetime} {vs' : List BC.Value}
    (h : Value.HeadExtends Hid w w') (h' : w'.hiddenInvHead = some (k, ℓ, A, b, vs')) :
    ∃ vs, w.hiddenInvHead = some (k, ℓ, A, b, vs) ∧
      ∀ σ ∈ vs', σ ∈ vs ∨ Disjoint σ.lifetimes Hid := by
  obtain ⟨k₁, ℓ₁, A₁, b₁, vs, vs₁, hw, hw', hext⟩ := h
  rw [h'] at hw'
  simp only [Option.some.injEq, Prod.mk.injEq] at hw'
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hw'
  exact ⟨vs, hw, hext⟩

/-- Lean-only (proof-side): every child of `w'` comes from the child of `w` at the same step,
    with no more ADT hidden lifetimes and a BC image gaining only lifetimes outside `Hid`. -/
def Value.HeadChildrenBackFree (Hid : Finset Lifetime) (w' w : Value) : Prop :=
  ∀ e c', w'.childAt e = some c' →
    ∃ c, w.childAt e = some c ∧ c'.hiddenAdt ⊆ c.hiddenAdt ∧
      ∀ x ∈ c'.toBC.lifetimes, x ∈ c.toBC.lifetimes ∨ x ∉ Hid

theorem Value.HeadChildrenBack.free {Hid : Finset Lifetime} {w' w : Value}
    (h : w'.HeadChildrenBack w) : w'.HeadChildrenBackFree Hid w := by
  intro e c' hc'
  obtain ⟨c, hc, hadt, hbc⟩ := h e c' hc'
  exact ⟨c, hc, hadt.le, fun x hx => Or.inl (hbc hx)⟩

/-- Lean-only (proof-side): a virtual mutable loan whose stored views and content image avoid the
    content's ADT hidden lifetimes (its transport clause): what a fresh one, introduced by
    Subtype-VirtualMutableLoan-Right with views from BC, satisfies. -/
def Value.FreshVirtualFree (w' : Value) : Prop :=
  ∃ α₀ α c τ_f τs, w' = .virtualMutLoan α₀ α c τ_f τs ∧
    ∀ σ ∈ c.toBC :: τ_f :: τs, Disjoint σ.lifetimes c.hiddenAdt

/-- **Value-level read-back of a subtyped value** (Lean-only, proof-side): every head of `v'`
    (indexed from `A'`) comes from a head of `v` (indexed from `A`) at some path, which it
    extends by views free of `Hid` (`Value.HeadExtends`), at an anchor index covering the
    source's (`CyclicSetCoveredBy`), with children read back up to lifetimes outside `Hid`
    (`Value.HeadChildrenBackFree`); or it is a fresh virtual mutable loan satisfying its
    transport clause. With `Hid = Γ.hidden`, this is what a subtyping whose steps come from BC
    (new views valid in `toBC(Γ)`) yields. -/
def Value.HeadReadsBackFree (Γ : LftCtx) (Hid : Finset Lifetime) (A' : BC.LftSet) (v' : Value)
    (A : BC.LftSet) (v : Value) : Prop :=
  ∀ (S : PathElems) (w' : Value), Read v' S w' → w'.hiddenInvHead ≠ none →
    (∃ S₀ w, Read v S₀ w ∧ Value.HeadExtends Hid w w' ∧
      CyclicSetCoveredBy Γ (Value.alphaAt Γ A v S₀) (Value.alphaAt Γ A' v' S) ∧
      w'.HeadChildrenBackFree Hid w) ∨ w'.FreshVirtualFree

/-- **Environment-level read-back up to subtyped writes** (`Value.HeadReadsBackFree` for
    environments). -/
def Env.HeadReadsBackFree (Γ : LftCtx) (Hid : Finset Lifetime) (Ω' Ω : Env) : Prop :=
  ∀ (q : Path) (w' : Value), EnvRead Ω' q w' → w'.hiddenInvHead ≠ none →
    (∃ q₀ w, EnvRead Ω q₀ w ∧ Value.HeadExtends Hid w w' ∧
      CyclicSetCoveredBy Γ (Ω.alphaAt Γ q₀) (Ω'.alphaAt Γ q) ∧
      w'.HeadChildrenBackFree Hid w) ∨ w'.FreshVirtualFree

/-- A wrapper without head whose only child is `c'` (at `e`) reads back as `c'` does. -/
theorem Value.HeadReadsBackFree.wrapNew {Γ : LftCtx} {Hid : Finset Lifetime} {A' A : BC.LftSet}
    {v' c' v : Value} {e : PathElem} (hhead : v'.hiddenInvHead = none)
    (hc' : v'.childAt e = some c')
    (hch : ∀ e₁ c₁, v'.childAt e₁ = some c₁ → e₁ = e)
    (h : Value.HeadReadsBackFree Γ Hid (Value.alphaAt Γ A' v' [e]) c' A v) :
    Value.HeadReadsBackFree Γ Hid A' v' A v := by
  intro S w' hr hne
  cases S with
  | nil =>
      have h₀ := hr.det (.base rfl rfl)
      subst h₀
      exact (hne hhead).elim
  | cons e₁ S =>
      obtain ⟨c₁, hc₁, hr'⟩ := Read.cons_iff.mp hr
      have he := hch e₁ c₁ hc₁
      subst he
      have hcc : c₁ = c' := Option.some.inj (hc₁.symm.trans hc')
      subst hcc
      rcases h _ _ hr' hne with ⟨S₀, w, hw, hhd, hk, hcb⟩ | hfresh
      case inl =>
        refine Or.inl ⟨S₀, w, hw, hhd, ?_, hcb⟩
        have hre : Read v' [e₁] c₁ := Read.cons_iff.mpr ⟨c₁, hc₁, .base rfl rfl⟩
        rw [show (e₁ :: S) = [e₁] ++ S from rfl, Value.alphaAt_append hre]
        exact hk
      case inr => exact Or.inr hfresh

/-- Reads of the child at `e` of `v` are reads of `v` below `e`. -/
theorem Value.HeadReadsBackFree.wrapOld {Γ : LftCtx} {Hid : Finset Lifetime} {A' A : BC.LftSet}
    {v' v c : Value} {e : PathElem} (hc : v.childAt e = some c)
    (h : Value.HeadReadsBackFree Γ Hid A' v' (Value.alphaAt Γ A v [e]) c) :
    Value.HeadReadsBackFree Γ Hid A' v' A v := by
  intro S w' hr hne
  rcases h _ _ hr hne with ⟨S₀, w, hw, hhd, hk, hcb⟩ | hfresh
  case inl =>
    refine Or.inl ⟨e :: S₀, w, Read.cons_iff.mpr ⟨c, hc, hw⟩, hhd, ?_, hcb⟩
    have hre : Read v [e] c := Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩
    rw [show (e :: S₀) = [e] ++ S₀ from rfl, Value.alphaAt_append hre]
    exact hk
  case inr => exact Or.inr hfresh

private theorem path_append_nil_free (π : Path) : π ++ ([] : PathElems) = π := by
  obtain ⟨pos, projs⟩ := π
  show Path.mk pos (projs ++ []) = Path.mk pos projs
  rw [List.append_nil]

/-- **Environment read-back across a subtyped write**: the replacement reads back to the
    replaced value (`Value.HeadReadsBackFree`, indexed from the written place's anchor index),
    has no more ADT hidden lifetimes, and its BC image gains only lifetimes outside `Hid`. -/
theorem EnvWrite.headReadsBackFree {Γ : LftCtx} {Hid : Finset Lifetime} {Ω Ω' : Env} {π : Path}
    {old new : Value} (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old)
    (hV : Value.HeadReadsBackFree Γ Hid (Ω.alphaAt Γ π) new (Ω.alphaAt Γ π) old)
    (hadt : new.hiddenAdt ⊆ old.hiddenAdt)
    (hbc : ∀ x ∈ new.toBC.lifetimes, x ∈ old.toBC.lifetimes ∨ x ∉ Hid) :
    Env.HeadReadsBackFree Γ Hid Ω' Ω := by
  have hself : Ω'.alphaAt Γ π = Ω.alphaAt Γ π := by
    cases hw with
    | @base root target hlook hwv hΩ =>
        subst hΩ
        simp only [Env.alphaAt, Env.lookup_update_self hlook, hlook]
        exact Value.alphaAt_write_prefix hwv (List.prefix_refl _)
  have hbcX : new.toBC.lifetimes ⊆ old.toBC.lifetimes ∪ (new.toBC.lifetimes \ Hid) := by
    intro x hx
    rcases hbc x hx with h | h
    case inl => exact Finset.mem_union_left _ h
    case inr => exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
  intro q w' hq hne
  rcases hw.read_cases hq with ⟨hd, hold⟩ | ⟨S, rfl, hnew⟩ | ⟨S, hS', hS, w, hwq, hwrite⟩
  case inl =>
    refine Or.inl ⟨q, w', hold, Value.HeadExtends.of_eq rfl hne, ?_,
      Value.HeadChildrenBack.free (Value.HeadChildrenBack.refl _)⟩
    rw [Env.alphaAt_write_disjoint hw hd]
    exact CyclicSetCoveredBy.of_lftSetKept (LftSetKept.refl _ _)
  case inr.inl =>
    rcases hV _ _ hnew hne with ⟨S₀, w, hw', hhd, hk, hcb⟩ | hfresh
    case inl =>
      refine Or.inl ⟨π ++ S₀, w, hr.append hw', hhd, ?_, hcb⟩
      rw [Env.alphaAt_append hr, Env.alphaAt_append hw.read_written, hself]
      exact hk
    case inr => exact Or.inr hfresh
  case inr.inr =>
    subst hS'
    obtain ⟨u, hu, hro⟩ := EnvRead.split (π₀ := q.projs) (π₁ := S) (pos := q.pos) hr
    have huw := hu.det hwq
    subst huw
    have heq : Ω'.alphaAt Γ q = Ω.alphaAt Γ q := by
      cases hw with
      | @base root target hlook hwv hΩ =>
          subst hΩ
          have hpos : (q ++ S).pos = q.pos := rfl
          have hprojs : (q ++ S).projs = q.projs ++ S := rfl
          rw [hpos] at hlook ⊢
          simp only [Env.alphaAt, Env.lookup_update_self hlook, hlook]
          rw [hprojs] at hwv
          exact Value.alphaAt_write_prefix hwv (List.prefix_append _ _)
    refine Or.inl ⟨q, u, hwq, Value.HeadExtends.of_eq (hwrite.hiddenInvHead_eq hS) hne, ?_, ?_⟩
    case refine_1 =>
      rw [heq]
      exact CyclicSetCoveredBy.of_lftSetKept (LftSetKept.refl _ _)
    case refine_2 =>
      intro e c' hc'
      cases S with
      | nil => exact (hS rfl).elim
      | cons e₀ S' =>
          obtain ⟨c, c'', hwc, hwc', hwcc⟩ := hwrite.cons_child
          by_cases he : e = e₀
          case pos =>
            subst he
            have hcc : c'' = c' := Option.some.inj (hwc'.symm.trans hc')
            subst hcc
            obtain ⟨c₁, hc₁, hro'⟩ := Read.cons_iff.mp hro
            have hcc₁ : c₁ = c := Option.some.inj (hc₁.symm.trans hwc)
            subst hcc₁
            refine ⟨c₁, hwc, ?_, ?_⟩
            case refine_1 =>
              intro x hx
              rcases Finset.mem_union.mp (hwcc.hiddenAdt_subset_union hro' hx) with h | h
              case inl => exact h
              case inr => exact hro'.hiddenAdt_subset (hadt h)
            case refine_2 =>
              intro x hx
              rcases Finset.mem_union.mp (hwcc.toBC_lifetimes_subset_union hro' hbcX hx) with h | h
              case inl => exact Or.inl h
              case inr => exact Or.inr (Finset.mem_sdiff.mp h).2
          case neg =>
            obtain ⟨i, j, -, -, hv⟩ := Value.childAt_ne_fields hc' hwc' he
            rcases hv with ⟨vs, hvs⟩ | ⟨T, n, cons, αs?, τs, vs, ηs, hvs⟩
            case inl =>
              subst hvs
              exact (hne rfl).elim
            case inr =>
              subst hvs
              exact (hne rfl).elim

private theorem disjoint_of_back {Hid : Finset Lifetime} {σ : BC.Value} {c c' : Value}
    {vs : List BC.Value} (hHid : c'.hiddenAdt ⊆ Hid) (hadt : c'.hiddenAdt ⊆ c.hiddenAdt)
    (hσ : σ ∈ vs ∨ Disjoint σ.lifetimes Hid)
    (hfree : ∀ σ ∈ vs, Disjoint σ.lifetimes c.hiddenAdt) :
    Disjoint σ.lifetimes c'.hiddenAdt := by
  rcases hσ with hσ | hσ
  case inl => exact (hfree σ hσ).mono_right hadt
  case inr => exact hσ.mono_right hHid

/-- The transport clause of a pair carries over to the pair read back: the content keeps or
    loses ADT hidden lifetimes, its image and the views gain only lifetimes outside `Hid`, which
    holds the content's hidden lifetimes. -/
private theorem clause_of_back {Hid : Finset Lifetime} {c c' : Value} {vs vs' : List BC.Value}
    (hHid : c'.hiddenAdt ⊆ Hid) (hadt : c'.hiddenAdt ⊆ c.hiddenAdt)
    (hbc : ∀ x ∈ c'.toBC.lifetimes, x ∈ c.toBC.lifetimes ∨ x ∉ Hid)
    (hext : ∀ σ ∈ vs', σ ∈ vs ∨ Disjoint σ.lifetimes Hid)
    (hfree : ∀ σ ∈ c.toBC :: vs, Disjoint σ.lifetimes c.hiddenAdt) :
    ∀ σ ∈ c'.toBC :: vs', Disjoint σ.lifetimes c'.hiddenAdt := by
  intro σ hσ
  rcases List.mem_cons.mp hσ with rfl | hσ
  case inl =>
    refine Finset.disjoint_left.mpr fun x hx hxh => ?_
    rcases hbc x hx with hxc | hxH
    case inl => exact Finset.disjoint_left.mp (hfree _ List.mem_cons_self) hxc (hadt hxh)
    case inr => exact hxH (hHid hxh)
  case inr =>
    exact disjoint_of_back hHid hadt (hext σ hσ) fun τ hτ => hfree τ (List.mem_cons_of_mem _ hτ)

/-- The child of a head read in an environment has its ADT hidden lifetimes in the
    environment's. -/
private theorem EnvRead.child_hiddenAdt_subset {Ω : Env} {q : Path} {w c : Value} {e : PathElem}
    (hr : EnvRead Ω q w) (hc : w.childAt e = some c) : c.hiddenAdt ⊆ Ω.hiddenAdt :=
  (hr.append (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)).hiddenAdt_subset

private theorem FreshVirtualFree.not_ne {w' : Value}
    (hne : ∀ α₀ α c τ_f τs, w' ≠ .virtualMutLoan α₀ α c τ_f τs) : ¬ w'.FreshVirtualFree := by
  rintro ⟨α₀, α, c, τ_f, τs, h, -⟩
  exact hne α₀ α c τ_f τs h

/-- **Subtyping adds no hidden lifetime to the stored views that meets a partner's content**:
    transport hidden-freeness reads back along subtyped writes, given that the result's ADT
    hidden lifetimes lie in `Hid`. -/
theorem Env.TransportHiddenFree.of_headReadsBackFree {Γ : LftCtx} {Hid : Finset Lifetime}
    {Ω Ω' : Env} (h : Ω.TransportHiddenFree) (hb : Env.HeadReadsBackFree Γ Hid Ω' Ω)
    (hHid : Ω'.hiddenAdt ⊆ Hid) : Ω'.TransportHiddenFree := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_1 =>
    intro π_b π_l ℓ α₀ α₀' α_l α τ_p_0 τ_p τ_f τs v_c vis hbr hlr
    rcases hb _ _ hbr (by simp [Value.hiddenInvHead]) with ⟨_, wb, hwb, hextb, -, hchb⟩ | hfr
    case inr => exact (FreshVirtualFree.not_ne (fun _ _ _ _ _ h => by cases h) hfr).elim
    rcases hb _ _ hlr (by simp [Value.hiddenInvHead]) with ⟨_, wl, hwl, hextl, -, -⟩ | hfr
    case inr => exact (FreshVirtualFree.not_ne (fun _ _ _ _ _ h => by cases h) hfr).elim
    obtain ⟨vsb, hwbh, -⟩ := hextb.of_head (k := 0) (ℓ := some ℓ) (A := ∅) (b := none)
      (vs' := []) rfl
    obtain ⟨vsl, hwlh, hext⟩ := hextl.of_head (k := 1) (ℓ := some ℓ) (A := ∅) (b := none)
      (vs' := τ_f :: τs) rfl
    rcases Value.hiddenInvHead_views hwbh with ⟨-, rfl⟩ | ⟨hk, -⟩
    case inr => exact (hk rfl).elim
    rcases Value.hiddenInvHead_views hwlh with ⟨hk, -⟩ | ⟨-, -, τ₁, τs₁, rfl⟩
    case inl => exact absurd hk (by decide)
    obtain ⟨α₀₁, α₁, σ₁, σ₂, c, rfl⟩ := Value.hiddenInvHead_eq_mutBorrow hwbh
    obtain ⟨vis₁, α₀₂, α₂, rfl⟩ := Value.hiddenInvHead_eq_mutLoan hwlh
    obtain ⟨c₀, hc₀, hadt, hbc⟩ := hchb .deref v_c rfl
    simp only [Value.childAt, Option.some.injEq] at hc₀
    subst hc₀
    exact clause_of_back ((hbr.child_hiddenAdt_subset (e := .deref) rfl).trans hHid) hadt hbc
      hext (h.1 hwb hwl)
  case refine_2 =>
    intro π α₀ α v τ_f τs hvr
    rcases hb _ _ hvr (by simp [Value.hiddenInvHead]) with ⟨_, wv, hwv, hextv, -, hchv⟩ | hfr
    case inr =>
      obtain ⟨α₀₁, α₁, c, τ_f₁, τs₁, heq, hfree⟩ := hfr
      cases heq
      exact hfree
    obtain ⟨vsv, hwvh, hext⟩ := hextv.of_head (k := 2) (ℓ := none) (A := ∅) (b := none)
      (vs' := τ_f :: τs) rfl
    rcases Value.hiddenInvHead_views hwvh with ⟨hk, -⟩ | ⟨-, -, τ₁, τs₁, rfl⟩
    case inl => exact absurd hk (by decide)
    obtain ⟨α₀₁, α₁, c, rfl⟩ := Value.hiddenInvHead_eq_virtualMutLoan hwvh
    obtain ⟨c₀, hc₀, hadt, hbc⟩ := hchv .loan v rfl
    simp only [Value.childAt, Option.some.injEq] at hc₀
    subst hc₀
    exact clause_of_back ((hvr.child_hiddenAdt_subset (e := .loan) rfl).trans hHid) hadt hbc
      hext (h.2.1 hwv)
  case refine_3 =>
    intro π_b π_l ℓ Α_c Α_c' β α τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c vis hbr hlr
    rcases hb _ _ hbr (by simp [Value.hiddenInvHead]) with ⟨_, wb, hwb, hextb, -, hchb⟩ | hfr
    case inr => exact (FreshVirtualFree.not_ne (fun _ _ _ _ _ h => by cases h) hfr).elim
    rcases hb _ _ hlr (by simp [Value.hiddenInvHead]) with ⟨_, wl, hwl, hextl, -, -⟩ | hfr
    case inr => exact (FreshVirtualFree.not_ne (fun _ _ _ _ _ h => by cases h) hfr).elim
    obtain ⟨vsb, hwbh, -⟩ := hextb.of_head (k := 3) (ℓ := some ℓ) (A := Α_c) (b := none)
      (vs' := []) rfl
    obtain ⟨vsl, hwlh, hext⟩ := hextl.of_head (k := 4) (ℓ := some ℓ) (A := Α_c') (b := none)
      (vs' := τ_f :: τs) rfl
    rcases Value.hiddenInvHead_views hwbh with ⟨-, rfl⟩ | ⟨-, hk, -⟩
    case inr => exact (hk rfl).elim
    rcases Value.hiddenInvHead_views hwlh with ⟨hk, -⟩ | ⟨-, -, τ₁, τs₁, rfl⟩
    case inl => exact absurd hk (by decide)
    obtain ⟨β₁, σ₁, σ₂, σ₃, σ₄, c, rfl⟩ := Value.hiddenInvHead_eq_cyclicMutBorrow hwbh
    obtain ⟨vis₁, α₁, rfl⟩ := Value.hiddenInvHead_eq_cyclicMutLoan hwlh
    obtain ⟨c₀, hc₀, hadt, hbc⟩ := hchb .cycle v_c rfl
    simp only [Value.childAt, Option.some.injEq] at hc₀
    subst hc₀
    exact clause_of_back ((hbr.child_hiddenAdt_subset (e := .cycle) rfl).trans hHid) hadt hbc
      hext (h.2.2.1 hwb hwl)
  case refine_4 =>
    intro π_l π_b res res_b vis ℓ α₀ α₀' β₀ β₀' α_b α β β_b τ_p τ_f p f_0 f τs ts current
      hlr hbr
    rcases hb _ _ hlr (by simp [Value.hiddenInvHead]) with ⟨_, wl, hwl, hextl, -, hchl⟩ | hfr
    case inr => exact (FreshVirtualFree.not_ne (fun _ _ _ _ _ h => by cases h) hfr).elim
    rcases hb _ _ hbr (by simp [Value.hiddenInvHead]) with ⟨_, wb, hwb, hextb, -, -⟩ | hfr
    case inr => exact (FreshVirtualFree.not_ne (fun _ _ _ _ _ h => by cases h) hfr).elim
    obtain ⟨vsl, hwlh, -⟩ := hextl.of_head (k := 5) (ℓ := some ℓ) (A := ∅) (b := none)
      (vs' := τ_f :: τs) rfl
    obtain ⟨vsb, hwbh, hext⟩ := hextb.of_head (k := 6) (ℓ := some ℓ) (A := ∅) (b := none)
      (vs' := p :: ts) rfl
    rcases Value.hiddenInvHead_views hwlh with ⟨hk, -⟩ | ⟨-, -, τ₁, τs₁, rfl⟩
    case inl => exact absurd hk (by decide)
    rcases Value.hiddenInvHead_views hwbh with ⟨hk, -⟩ | ⟨-, -, p₁, ts₁, rfl⟩
    case inl => exact absurd hk (by decide)
    obtain ⟨res₁, α₀₁, α₁, σ₁, c, vis₁, β₀₁, β₁, rfl⟩ := Value.hiddenInvHead_eq_resLoan hwlh
    obtain ⟨res₂, α₀₂, α₂, β₀₂, β₂, f₀₂, f₂, rfl⟩ := Value.hiddenInvHead_eq_resBorrow hwbh
    obtain ⟨c₀, hc₀, hadt, hbc⟩ := hchl .loan current rfl
    simp only [Value.childAt, Option.some.injEq] at hc₀
    subst hc₀
    exact clause_of_back ((hlr.child_hiddenAdt_subset (e := .loan) rfl).trans hHid) hadt hbc
      hext (h.2.2.2.1 hwl hwb)
  case refine_5 =>
    intro π_l π_b vis ℓ Α_c Α_c' β₀ β₀' β β_b τ_f f_0 f p τs ts current hlr hbr
    rcases hb _ _ hlr (by simp [Value.hiddenInvHead]) with ⟨_, wl, hwl, hextl, -, hchl⟩ | hfr
    case inr => exact (FreshVirtualFree.not_ne (fun _ _ _ _ _ h => by cases h) hfr).elim
    rcases hb _ _ hbr (by simp [Value.hiddenInvHead]) with ⟨_, wb, hwb, hextb, -, -⟩ | hfr
    case inr => exact (FreshVirtualFree.not_ne (fun _ _ _ _ _ h => by cases h) hfr).elim
    obtain ⟨vsl, hwlh, -⟩ := hextl.of_head (k := 7) (ℓ := some ℓ) (A := Α_c) (b := some β₀)
      (vs' := τ_f :: τs) rfl
    obtain ⟨vsb, hwbh, hext⟩ := hextb.of_head (k := 8) (ℓ := some ℓ) (A := Α_c')
      (b := some β₀') (vs' := p :: ts) rfl
    rcases Value.hiddenInvHead_views hwlh with ⟨hk, -⟩ | ⟨-, -, τ₁, τs₁, rfl⟩
    case inl => exact absurd hk (by decide)
    rcases Value.hiddenInvHead_views hwbh with ⟨hk, -⟩ | ⟨-, -, p₁, ts₁, rfl⟩
    case inl => exact absurd hk (by decide)
    obtain ⟨vis₁, β₁, c, rfl⟩ := Value.hiddenInvHead_eq_cyclicResLoan hwlh
    obtain ⟨β₂, f₀₂, f₂, rfl⟩ := Value.hiddenInvHead_eq_cyclicResBorrow hwbh
    obtain ⟨c₀, hc₀, hadt, hbc⟩ := hchl .loan current rfl
    simp only [Value.childAt, Option.some.injEq] at hc₀
    subst hc₀
    exact clause_of_back ((hlr.child_hiddenAdt_subset (e := .loan) rfl).trans hHid) hadt hbc
      hext (h.2.2.2.2.1 hwl hwb)
  case refine_6 =>
    intro π vis ℓ Α_c β₀ β τ_f τs current hlr σ hσ
    rcases hb _ _ hlr (by simp [Value.hiddenInvHead]) with ⟨_, wl, hwl, hextl, -, hchl⟩ | hfr
    case inr => exact (FreshVirtualFree.not_ne (fun _ _ _ _ _ h => by cases h) hfr).elim
    obtain ⟨vsl, hwlh, hext⟩ := hextl.of_head (k := 7) (ℓ := some ℓ) (A := Α_c) (b := some β₀)
      (vs' := τ_f :: τs) rfl
    rcases Value.hiddenInvHead_views hwlh with ⟨hk, -⟩ | ⟨-, -, τ₁, τs₁, rfl⟩
    case inl => exact absurd hk (by decide)
    obtain ⟨vis₁, β₁, c, rfl⟩ := Value.hiddenInvHead_eq_cyclicResLoan hwlh
    obtain ⟨c₀, hc₀, hadt, -⟩ := hchl .loan current rfl
    simp only [Value.childAt, Option.some.injEq] at hc₀
    subst hc₀
    exact disjoint_of_back ((hlr.child_hiddenAdt_subset (e := .loan) rfl).trans hHid) hadt
      (hext σ hσ) (h.2.2.2.2.2.1 hwl)
  case refine_7 =>
    intro π res vis ℓ α₀ β₀ α β τ_p τ_f τs current hlr σ hσ
    rcases hb _ _ hlr (by simp [Value.hiddenInvHead]) with ⟨_, wl, hwl, hextl, -, hchl⟩ | hfr
    case inr => exact (FreshVirtualFree.not_ne (fun _ _ _ _ _ h => by cases h) hfr).elim
    obtain ⟨vsl, hwlh, hext⟩ := hextl.of_head (k := 5) (ℓ := some ℓ) (A := ∅) (b := none)
      (vs' := τ_f :: τs) rfl
    rcases Value.hiddenInvHead_views hwlh with ⟨hk, -⟩ | ⟨-, -, τ₁, τs₁, rfl⟩
    case inl => exact absurd hk (by decide)
    obtain ⟨res₁, α₀₁, α₁, σ₁, c, vis₁, β₀₁, β₁, rfl⟩ := Value.hiddenInvHead_eq_resLoan hwlh
    obtain ⟨c₀, hc₀, hadt, -⟩ := hchl .loan current rfl
    simp only [Value.childAt, Option.some.injEq] at hc₀
    subst hc₀
    exact disjoint_of_back ((hlr.child_hiddenAdt_subset (e := .loan) rfl).trans hHid) hadt
      (hext σ hσ) (h.2.2.2.2.2.2 hwl)

/-- **Cyclic-set coverage reads back along subtyped writes.** -/
theorem Env.CyclicSetsCoveredAt.of_headReadsBackFree {Γ : LftCtx} {Hid : Finset Lifetime}
    {Ω Ω' : Env} (h : Env.CyclicSetsCoveredAt Γ Ω) (hb : Env.HeadReadsBackFree Γ Hid Ω' Ω) :
    Env.CyclicSetsCoveredAt Γ Ω' := by
  constructor
  case left =>
    intro π_b π_l ℓ Α_c β α τ_p_0 τ_p τ_c_0 τ_c τ_f τs v_c vis hbr hlr
    rcases hb _ _ hbr (by simp [Value.hiddenInvHead]) with ⟨_, wb, hwb, hextb, -, -⟩ | hfr
    case inr => exact (FreshVirtualFree.not_ne (fun _ _ _ _ _ h => by cases h) hfr).elim
    rcases hb _ _ hlr (by simp [Value.hiddenInvHead]) with ⟨_, wl, hwl, hextl, hkl, -⟩ | hfr
    case inr => exact (FreshVirtualFree.not_ne (fun _ _ _ _ _ h => by cases h) hfr).elim
    obtain ⟨vsb, hwbh, -⟩ := hextb.of_head (k := 3) (ℓ := some ℓ) (A := Α_c) (b := none)
      (vs' := []) rfl
    obtain ⟨vsl, hwlh, -⟩ := hextl.of_head (k := 4) (ℓ := some ℓ) (A := Α_c) (b := none)
      (vs' := τ_f :: τs) rfl
    rcases Value.hiddenInvHead_views hwbh with ⟨-, rfl⟩ | ⟨-, hk, -⟩
    case inr => exact (hk rfl).elim
    rcases Value.hiddenInvHead_views hwlh with ⟨hk, -⟩ | ⟨-, -, τ₁, τs₁, rfl⟩
    case inl => exact absurd hk (by decide)
    obtain ⟨β₁, σ₁, σ₂, σ₃, σ₄, c, rfl⟩ := Value.hiddenInvHead_eq_cyclicMutBorrow hwbh
    obtain ⟨vis₁, α₁, rfl⟩ := Value.hiddenInvHead_eq_cyclicMutLoan hwlh
    exact (h.1 hwb hwl).trans hkl
  case right =>
    intro π_l π_b vis ℓ Α_c β₀ β β_b τ_f τ_b_0 τ_b τ_p τs τs' v_c hlr hbr
    rcases hb _ _ hlr (by simp [Value.hiddenInvHead]) with ⟨_, wl, hwl, hextl, -, -⟩ | hfr
    case inr => exact (FreshVirtualFree.not_ne (fun _ _ _ _ _ h => by cases h) hfr).elim
    rcases hb _ _ hbr (by simp [Value.hiddenInvHead]) with ⟨_, wb, hwb, hextb, hkb, -⟩ | hfr
    case inr => exact (FreshVirtualFree.not_ne (fun _ _ _ _ _ h => by cases h) hfr).elim
    obtain ⟨vsl, hwlh, -⟩ := hextl.of_head (k := 7) (ℓ := some ℓ) (A := Α_c) (b := some β₀)
      (vs' := τ_f :: τs) rfl
    obtain ⟨vsb, hwbh, -⟩ := hextb.of_head (k := 8) (ℓ := some ℓ) (A := Α_c) (b := some β₀)
      (vs' := τ_p :: τs') rfl
    rcases Value.hiddenInvHead_views hwlh with ⟨hk, -⟩ | ⟨-, -, τ₁, τs₁, rfl⟩
    case inl => exact absurd hk (by decide)
    rcases Value.hiddenInvHead_views hwbh with ⟨hk, -⟩ | ⟨-, -, p₁, ts₁, rfl⟩
    case inl => exact absurd hk (by decide)
    obtain ⟨vis₁, β₁, c, rfl⟩ := Value.hiddenInvHead_eq_cyclicResLoan hwlh
    obtain ⟨β₂, f₀, f, rfl⟩ := Value.hiddenInvHead_eq_cyclicResBorrow hwbh
    exact (h.2 hwl hwb).trans (hkb.filterLe _)

end BorrowCheck.LLBCA

end
