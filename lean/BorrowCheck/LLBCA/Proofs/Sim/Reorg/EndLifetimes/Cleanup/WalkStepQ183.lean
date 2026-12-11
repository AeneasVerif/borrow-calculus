module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkAL

/-!
# The pending carry of the write and DEAD-RIGHT-F walk steps (round m183A)

The row `Env.ProgressOpen.walkStepQ_m41w3` owed, at a write (`Env.PostWalkStepW`) or gated
DEAD-RIGHT-F (`Env.PostWalkStepDRG`) step of the post-phase walk, the pending carry
`Call.Env.KillStepsCarryQ` and the landing invariant `Env.PendingLandedInv_m41w3`. Both steps rewrite a
fold anchor `K ↦ K'` of a named binding (same header and type arguments at the anchor) along a path
`Pf`: a leaf node (`⊥`, VML, `RL(false)`, ARL, or the dead borrow `DMB(…, some C)`) written over a
node, below a chain of raised folded values (`Value.RaiseWrap`). The pending positions are kept
(`Pd' = Pd`, as in the ARL-LIFT case `Env.PostWalkStepAL_m140D.walkStepQ_m163B`):

* the mutable borrows of `K'` correspond to those of `K` (`Value.MbCorr`, `Value.RaiseWrap.mbCorr`);
* a borrow of `K'` at a path visible in its field, or inside a folded value not hiding a lifetime,
  sits at the same path as its source, not at or below the leaf, with the same visibility, folds
  and content up to the crossing (`Value.VisBack_m183A`): every leaf node stops the visible paths;
* no slot node appears off the leaf (`Value.LoanBack_m183A`; round m359B: slot nodes, not only
  mutable loans), so a landing slot stays one.

Then the crossed borrows are retyped by the step's crossing fact (`Value.WalkCrossTracked`, selected
by the walk gate through the tie `hTr`), as for every step of the walk.

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### Folded ancestors, from the root of a value -/

/-- Proof-only (round m183A): **`S` lies inside a folded value of `v` not hiding `a`** (the value
    form of `Env.InsideFoldedNotHiding`, from the root of `v`). -/
def Value.IfnhAt_m183A (v : Value) (S : PathElems) (a : Lifetime) : Prop :=
  ∃ (A : PathElems) (k : Nat) (B : PathElems) (Tau : String) (n : Nat) (h : Option AdtHeader)
    (τs : List BC.Ty) (υs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool)
    (υ : Value),
    S = A ++ .field k :: B ∧ v.VisibleAlongUpToFolded A ∧
      Read v A (.adt Tau n false h τs υs ηs ζ φ) ∧ a ∉ ηs ∧ υs[k]? = some υ ∧ υ.VisibleAlong B

/-- Proof-only (round m183A): **`S` lies inside a folded value of `v` hiding `a`** (the value form
    of `Env.InsideFoldedHiding`). -/
def Value.IfhAt_m183A (v : Value) (S : PathElems) (a : Lifetime) : Prop :=
  ∃ (A : PathElems) (e : PathElem) (B : PathElems) (Tau : String) (n : Nat)
    (h : Option AdtHeader) (τs : List BC.Ty) (υs : List Value) (ηs : List Lifetime)
    (ζ : Option Lifetime) (φ : Bool),
    S = A ++ e :: B ∧ Read v A (.adt Tau n false h τs υs ηs ζ φ) ∧ a ∈ ηs

/-- A position inside a folded value not hiding `a` below a node read at a visible path. -/
theorem Value.IfnhAt_m183A.lift {v Z : Value} {X S : PathElems} {a : Lifetime}
    (hr : Read v X Z) (hv : v.VisibleAlongUpToFolded X) (h : Z.IfnhAt_m183A S a) :
    v.IfnhAt_m183A (X ++ S) a := by
  obtain ⟨A, k, B, Tau, n, h', τs, υs, ηs, ζ, φ, υ, rfl, hvA, hrA, hη, hυ, hvB⟩ := h
  exact ⟨X ++ A, k, B, Tau, n, h', τs, υs, ηs, ζ, φ, υ, by simp,
    (Read.visibleAlongUpToFolded_append hr A).mpr ⟨hv, hvA⟩, hr.append hrA, hη, hυ, hvB⟩

/-- **Below a node no visible path enters**, a position inside a folded value not hiding `a` has
    that folded value at or below the node, which is read at a path visible up to folded values. -/
theorem Value.IfnhAt_m183A.of_below {v Y : Value} {X : PathElems} {e : PathElem}
    {S : PathElems} {a : Lifetime} (hr : Read v X Y)
    (hop : ∀ e' T, ¬ Y.VisibleAlong (e' :: T)) (h : v.IfnhAt_m183A (X ++ e :: S) a) :
    v.VisibleAlongUpToFolded X ∧ Y.IfnhAt_m183A (e :: S) a := by
  obtain ⟨A, k, B, Tau, n, h', τs, υs, ηs, ζ, φ, υ, hS, hvA, hrA, hη, hυ, hvB⟩ := h
  rcases List.append_eq_append_iff.mp hS with ⟨a', rfl, ha'⟩ | ⟨c', rfl, hc'⟩
  · obtain ⟨m, hm, hma⟩ := Read.split hrA
    obtain rfl := Read.det hm hr
    have hv := (Read.visibleAlongUpToFolded_append hr a').mp hvA
    exact ⟨hv.1, a', k, B, Tau, n, h', τs, υs, ηs, ζ, φ, υ, ha', hv.2, hma, hη, hυ, hvB⟩
  · cases c' with
    | nil =>
        simp only [List.append_nil] at hr ⊢
        simp only [List.nil_append, List.cons.injEq] at hc'
        obtain ⟨rfl, rfl⟩ := hc'
        obtain rfl := Read.det hr hrA
        exact ⟨hvA, [], k, B, Tau, n, h', τs, υs, ηs, ζ, φ, υ, rfl,
          Value.visibleAlongUpToFolded_nil _, .base rfl rfl, hη, hυ, hvB⟩
    | cons c₀ c'' =>
        simp only [List.cons_append, List.cons.injEq] at hc'
        obtain ⟨rfl, rfl⟩ := hc'
        obtain ⟨m, hm, hmY⟩ := Read.split hr
        obtain rfl := Read.det hm hrA
        obtain ⟨u, hu, huY⟩ := Read.cons_iff.mp hmY
        simp only [Value.childAt] at hu
        rw [hυ] at hu
        cases hu
        exact absurd ((Read.visibleAlong_append huY (e :: S)).mp hvB).2 (hop e S)

/-- **A write keeps the positions inside a folded value not hiding `a`** at the paths that do not
    strictly extend the written one (the value form of `EnvWrite.insideFoldedNotHiding_iff`, one
    direction). -/
theorem Write.ifnhAt_back_m183A {v nv v' : Value} {X : PathElems} (hw : Write v X nv v')
    {S : PathElems} (hS : ∀ e T, S ≠ X ++ e :: T) {a : Lifetime}
    (h : v'.IfnhAt_m183A S a) : v.IfnhAt_m183A S a := by
  obtain ⟨A, k, B, Tau, n, h', τs, υs, ηs, ζ, φ, υ, rfl, hvA, hrA, hη, hυ, hvB⟩ := h
  have hA : ∀ e T, A ≠ X ++ e :: T := fun e T he =>
    hS e (T ++ .field k :: B) (by rw [he]; simp)
  have hvA₀ := (hw.visibleAlongUpToFolded_iff A hA).mp hvA
  rcases write_read_cases hw hrA with ⟨-, hr₀⟩ | ⟨suf, hsuf, -⟩ |
    ⟨suf, hX, hne, mid, hmid, hwm⟩
  · exact ⟨A, k, B, Tau, n, h', τs, υs, ηs, ζ, φ, υ, rfl, hvA₀, hr₀, hη, hυ, hvB⟩
  · cases suf with
    | nil => exact absurd (by rw [hsuf]; simp) (hS (.field k) B)
    | cons e T => exact absurd hsuf (hA e T)
  · cases suf with
    | nil => exact absurd rfl hne
    | cons s₀ S₀ =>
        obtain ⟨T', n', αs', τs', υs', ηs', ζ', φ', υ', rfl, hη', hυ', hvυ'⟩ :=
          (Write.foldedNotHiding_iff hwm (fun hs e T hB => hS e T (by
            subst hX hs hB
            simp))).mp ⟨Tau, n, h', τs, υs, ηs, ζ, φ, υ, rfl, hη, hυ, hvB⟩
        exact ⟨A, k, B, T', n', αs', τs', υs', ηs', ζ', φ', υ', rfl, hvA₀, hmid, hη', hυ', hvυ'⟩

/-- A position inside a folded value not hiding `a`, one field of a folded value down. -/
theorem Value.ifnhAt_adt_field_m183A {T : String} {n : Nat} {h : Option AdtHeader}
    {τs : List BC.Ty} {us : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {j : Nat} {S : PathElems} {a : Lifetime} :
    (Value.adt T n false h τs us ηs ζ φ).IfnhAt_m183A (.field j :: S) a ↔
      (a ∉ ηs ∧ ∃ u, us[j]? = some u ∧ u.VisibleAlong S) ∨
        ∃ u, us[j]? = some u ∧ u.IfnhAt_m183A S a := by
  constructor
  · rintro ⟨A, k, B, Tau, n', h', τs', υs, ηs', ζ', φ', υ, hS, hvA, hrA, hη, hυ, hvB⟩
    cases A with
    | nil =>
        simp only [List.nil_append, List.cons.injEq, PathElem.field.injEq] at hS
        obtain ⟨rfl, rfl⟩ := hS
        cases Read.det (.base rfl rfl) hrA
        exact .inl ⟨hη, υ, hυ, hvB⟩
    | cons e A' =>
        simp only [List.cons_append, List.cons.injEq] at hS
        obtain ⟨rfl, hS'⟩ := hS
        obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hrA
        simp only [Value.childAt] at hc
        obtain ⟨c', hc', hv'⟩ := Value.visibleAlongUpToFolded_cons.mp hvA
        simp only [Value.upToFoldedChildAt] at hc'
        rw [hc] at hc'
        cases hc'
        exact .inr ⟨c, hc, A', k, B, Tau, n', h', τs', υs, ηs', ζ', φ', υ, hS', hv', hcr, hη, hυ,
          hvB⟩
  · rintro (⟨hη, u, hu, hv⟩ | ⟨u, hu, A, k, B, Tau, n', h', τs', υs, ηs', ζ', φ', υ, rfl, hvA,
      hrA, hη, hυ, hvB⟩)
    · exact ⟨[], j, S, T, n, h, τs, us, ηs, ζ, φ, u, rfl, Value.visibleAlongUpToFolded_nil _,
        .base rfl rfl, hη, hu, hv⟩
    · exact ⟨.field j :: A, k, B, Tau, n', h', τs', υs, ηs', ζ', φ', υ, rfl,
        Value.visibleAlongUpToFolded_cons.mpr ⟨u, by simpa [Value.upToFoldedChildAt] using hu, hvA⟩,
        Read.cons_iff.mpr ⟨u, by simpa [Value.childAt] using hu, hrA⟩, hη, hυ, hvB⟩

/-- A position inside a folded value hiding `a`, one field of a folded value down. -/
theorem Value.ifhAt_adt_field_m183A {T : String} {n : Nat} {h : Option AdtHeader}
    {τs : List BC.Ty} {us : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {j : Nat} {S : PathElems} {a : Lifetime} :
    (Value.adt T n false h τs us ηs ζ φ).IfhAt_m183A (.field j :: S) a ↔
      a ∈ ηs ∨ ∃ u, us[j]? = some u ∧ u.IfhAt_m183A S a := by
  constructor
  · rintro ⟨A, e, B, Tau, n', h', τs', υs, ηs', ζ', φ', hS, hrA, hη⟩
    cases A with
    | nil =>
        cases Read.det (.base rfl rfl) hrA
        exact .inl hη
    | cons e₀ A' =>
        simp only [List.cons_append, List.cons.injEq] at hS
        obtain ⟨rfl, hS'⟩ := hS
        obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hrA
        simp only [Value.childAt] at hc
        exact .inr ⟨c, hc, A', e, B, Tau, n', h', τs', υs, ηs', ζ', φ', hS', hcr, hη⟩
  · rintro (hη | ⟨u, hu, A, e, B, Tau, n', h', τs', υs, ηs', ζ', φ', rfl, hrA, hη⟩)
    · exact ⟨[], .field j, S, T, n, h, τs, us, ηs, ζ, φ, rfl, .base rfl rfl, hη⟩
    · exact ⟨.field j :: A, e, B, Tau, n', h', τs', υs, ηs', ζ', φ', rfl,
        Read.cons_iff.mpr ⟨u, by simpa [Value.childAt] using hu, hrA⟩, hη⟩

/-! ### The visible borrows of a rewrite -/

/-- Proof-only (round m183A): **the visible borrows of `v'` across a rewrite along `P`**: a mutable
    borrow of `v'` at a path visible in `v'` or inside a folded value of `v'` not hiding a lifetime
    is not at or below the end of `P`, and is a borrow of `v` at the same path (same loan,
    lifetimes and promises), with the same visibility, the same folded ancestors (not hiding, and
    hiding), and the same content unless `P` crosses it. -/
def Value.VisBack_m183A (v v' : Value) (P : PathElems) : Prop :=
  ∀ (S' : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w' : Value), Read v' S' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') →
    (v'.VisibleAlong S' ∨ ∃ a, v'.IfnhAt_m183A S' a) →
    ¬ P <+: S' ∧ ∃ w, Read v S' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      (v'.VisibleAlong S' → v.VisibleAlong S') ∧
      (∀ a, v'.IfnhAt_m183A S' a → v.IfnhAt_m183A S' a) ∧
      (∀ a, v.IfhAt_m183A S' a → v'.IfhAt_m183A S' a) ∧
      (w' = w ∨ ∃ P₂, P = S' ++ .deref :: P₂)

/-- **The leaf**: a node that is no mutable borrow, no folded value, and stops every visible path
    (a `⊥`, a VML, an `RL(false)`, an ARL, a dead borrow) has no visible borrow. -/
theorem Value.VisBack_m183A.leaf {c nd : Value}
    (hmb : ∀ ℓ α₀ α τ_p_0 τ_p w, nd ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hop : ∀ e T, ¬ nd.VisibleAlong (e :: T))
    (hopu : ∀ e T, ¬ nd.VisibleAlongUpToFolded (e :: T))
    (hnf : ∀ Tau n h τs υs ηs ζ φ, nd ≠ .adt Tau n false h τs υs ηs ζ φ) :
    Value.VisBack_m183A c nd [] := by
  intro S' ℓ α₀ α τ_p_0 τ_p w' hx hs
  exfalso
  cases S' with
  | nil => exact hmb _ _ _ _ _ _ (Read.det (.base rfl rfl) hx)
  | cons e T =>
      rcases hs with hv | ⟨a, A, k, B, Tau, n, h, τs, υs, ηs, ζ, φ, υ, -, hvA, hrA, -, -, -⟩
      · exact hop e T hv
      · cases A with
        | nil => exact hnf _ _ _ _ _ _ _ _ (Read.det (.base rfl rfl) hrA)
        | cons e' A' => exact hopu e' A' hvA

/-- **The visible borrows across a write along `R` of a node in correspondence**, the written node
    being no mutable borrow and stopping every visible path. -/
theorem Value.VisBack_m183A.write {v v' old nv : Value} {R P₁ Pr : PathElems}
    (hw : Write v R nv v') (hr : Read v R old) (hc : Value.VisBack_m183A old nv P₁)
    (hmb : ∀ ℓ α₀ α τ_p_0 τ_p w, nv ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hop : ∀ e T, ¬ nv.VisibleAlong (e :: T)) (hPr : Pr = R ++ P₁) :
    Value.VisBack_m183A v v' Pr := by
  subst hPr
  have hRne : ∀ e T, R ≠ R ++ e :: T := fun e T h => by
    have := congrArg List.length h
    simp at this
  intro S' ℓ α₀ α τ_p_0 τ_p w' hx hs
  rcases write_read_cases hw hx with ⟨hd, hrS⟩ | ⟨suf, rfl, hsuf⟩ |
    ⟨suf, hRS, hne, mid, hmid, hwm⟩
  · have hne' : ∀ e T, S' ≠ R ++ e :: T := fun e T he => hd.1 ⟨e :: T, he.symm⟩
    refine ⟨fun hp => hd.1 ((List.prefix_append R P₁).trans hp), w', hrS,
      fun hv => (hw.visibleAlong_iff S' hne').mp hv,
      fun a ha => Write.ifnhAt_back_m183A hw hne' ha, fun a ha => ?_, .inl rfl⟩
    obtain ⟨A, e, B, Tau, n, h, τs, υs, ηs, ζ, φ, hS, hrA, hη⟩ := ha
    have hnR : ¬ R <+: A := fun h' => hd.1 (h'.trans ⟨e :: B, hS.symm⟩)
    obtain ⟨υs', h'⟩ := Write.fold_kept hw hnR hrA
    exact ⟨A, e, B, Tau, n, h, τs, υs', ηs, ζ, φ, hS, h', hη⟩
  · cases suf with
    | nil => exact absurd (Read.det (.base rfl rfl) hsuf) (hmb _ _ _ _ _ _)
    | cons e₁ T₁ =>
        have hrv' : Read v' R nv := hw.readback
        have hnvis : ¬ v'.VisibleAlong (R ++ e₁ :: T₁) := fun hv =>
          hop e₁ T₁ ((Read.visibleAlong_append hrv' _).mp hv).2
        have hY : ∀ a, v'.IfnhAt_m183A (R ++ e₁ :: T₁) a →
            v'.VisibleAlongUpToFolded R ∧ nv.IfnhAt_m183A (e₁ :: T₁) a :=
          fun a ha => Value.IfnhAt_m183A.of_below hrv' hop ha
        have hs' : nv.VisibleAlong (e₁ :: T₁) ∨ ∃ a, nv.IfnhAt_m183A (e₁ :: T₁) a := by
          rcases hs with hv | ⟨a, ha⟩
          · exact absurd hv hnvis
          · exact .inr ⟨a, (hY a ha).2⟩
        obtain ⟨hnP, w, hr₀, -, hI, hH, hcase⟩ := hc _ ℓ α₀ α τ_p_0 τ_p w' hsuf hs'
        refine ⟨fun hp => hnP ((List.prefix_append_right_inj R).mp hp), w, hr.append hr₀,
          fun hv => absurd hv hnvis, fun a ha => ?_, fun a ha => ?_, ?_⟩
        · obtain ⟨hvR, hI'⟩ := hY a ha
          exact Value.IfnhAt_m183A.lift hr ((hw.visibleAlongUpToFolded_iff R hRne).mp hvR)
            (hI a hI')
        · obtain ⟨A, e, B, Tau, n, h, τs, υs, ηs, ζ, φ, hS, hrA, hη⟩ := ha
          rcases List.append_eq_append_iff.mp hS with ⟨a', rfl, ha'⟩ | ⟨c', hR, hc'⟩
          · obtain ⟨m, hm, hma⟩ := Read.split hrA
            obtain rfl := Read.det hm hr
            obtain ⟨A₁, e₂, B₁, Tau₁, n₁, h₁, τs₁, υs₁, ηs₁, ζ₁, φ₁, hS₁, hr₁, hη₁⟩ :=
              hH a ⟨a', e, B, Tau, n, h, τs, υs, ηs, ζ, φ, ha', hma, hη⟩
            exact ⟨R ++ A₁, e₂, B₁, Tau₁, n₁, h₁, τs₁, υs₁, ηs₁, ζ₁, φ₁, by rw [hS₁]; simp,
              hrv'.append hr₁, hη₁⟩
          · cases c' with
            | nil =>
                simp only [List.append_nil] at hR
                subst hR
                obtain rfl := Read.det hrA hr
                obtain ⟨A₁, e₂, B₁, Tau₁, n₁, h₁, τs₁, υs₁, ηs₁, ζ₁, φ₁, hS₁, hr₁, hη₁⟩ :=
                  hH a ⟨[], e, B, Tau, n, h, τs, υs, ηs, ζ, φ, by simpa using hc'.symm,
                    .base rfl rfl, hη⟩
                exact ⟨R ++ A₁, e₂, B₁, Tau₁, n₁, h₁, τs₁, υs₁, ηs₁, ζ₁, φ₁, by rw [hS₁]; simp,
                  hrv'.append hr₁, hη₁⟩
            | cons c₀ c'' =>
                subst hR
                obtain ⟨υs', h'⟩ := Write.adt_prefix hw hrA
                exact ⟨A, c₀, c'' ++ e₁ :: T₁, Tau, n, h, τs, υs', ηs, ζ, φ, by simp, h', hη⟩
        · rcases hcase with rfl | ⟨P₂, hP⟩
          · exact .inl rfl
          · exact .inr ⟨P₂, by rw [hP]; simp⟩
  · subst hRS
    cases suf with
    | nil => exact absurd rfl hne
    | cons e₁ rest =>
        cases hwm with
        | derefMutBorrow hv hp ho hw' =>
            subst hv
            simp only [List.cons.injEq] at hp
            obtain ⟨rfl, rfl⟩ := hp
            injection ho with h1 h2 h3 h4 h5 h6
            subst h1 h2 h3 h4 h5 h6
            have hne' : ∀ e T, S' ≠ (S' ++ .deref :: rest) ++ e :: T := fun e T h => by
              have := congrArg List.length h
              simp at this
            refine ⟨fun hp' => ?_, _, hmid, fun hv => (hw.visibleAlong_iff S' hne').mp hv,
              fun a ha => Write.ifnhAt_back_m183A hw hne' ha, fun a ha => ?_,
              .inr ⟨rest ++ P₁, by simp⟩⟩
            · have := hp'.length_le
              simp at this
              omega
            · obtain ⟨A, e, B, Tau, n, h, τs, υs, ηs, ζ, φ, hS, hrA, hη⟩ := ha
              subst hS
              obtain ⟨υs', h'⟩ := Write.adt_prefix (S := B ++ .deref :: rest)
                (by simpa using hw) hrA
              exact ⟨A, e, B, Tau, n, h, τs, υs', ηs, ζ, φ, rfl, h', hη⟩
        | base hp _ => cases hp
        | var hv | derefBox hv | cyclicMutBorrow hv | pinnedMutBorrow hv | virtualMutLoan hv
        | deadMutBorrow hv | deadShrBorrow hv
        | fakeMutLoan hv | bot hv | shrLoan hv | activatedResBorrow hv | resLoan hv
        | activatedResLoan hv | cyclicResLoan hv | fieldTuple hv | fieldAdt hv | fieldVariants hv
        | ifThenElse hv =>
            simp_all

/-- **The visible borrows of a raised folded value with a rewritten field.** -/
theorem Value.VisBack_m183A.raiseField {T : String} {n : Nat} {h : Option AdtHeader}
    {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {k : Nat} {f' : Value} {Pf : PathElems} (hk : k < vs.length)
    (hc : Value.VisBack_m183A vs[k] f' Pf) :
    Value.VisBack_m183A (.adt T n false h τs vs ηs ζ φ)
      (.adt T n false h τs' (vs.set k f') ηs ζ φ) (.field k :: Pf) := by
  intro S' ℓ α₀ α τ_p_0 τ_p w' hx hs
  cases S' with
  | nil => cases Read.det (.base rfl rfl) hx
  | cons e T' =>
      obtain ⟨d, hd, hdT⟩ := Read.cons_iff.mp hx
      cases e with
      | field j =>
          simp only [Value.childAt] at hd
          have hnv : ¬ (Value.adt T n false h τs' (vs.set k f') ηs ζ φ).VisibleAlong
              (.field j :: T') := by
            simp [Value.VisibleAlong]
          by_cases hjk : j = k
          · subst hjk
            rw [List.getElem?_set_self hk, Option.some.injEq] at hd
            subst hd
            have hs' : f'.VisibleAlong T' ∨ ∃ a, f'.IfnhAt_m183A T' a := by
              rcases hs with hv | ⟨a, ha⟩
              · exact absurd hv hnv
              · rcases Value.ifnhAt_adt_field_m183A.mp ha with ⟨-, u, hu, hv⟩ | ⟨u, hu, hI⟩
                · rw [List.getElem?_set_self hk] at hu
                  cases hu
                  exact .inl hv
                · rw [List.getElem?_set_self hk] at hu
                  cases hu
                  exact .inr ⟨a, hI⟩
            obtain ⟨hnP, w, hr₀, hV, hI, hH, hcase⟩ := hc T' ℓ α₀ α τ_p_0 τ_p w' hdT hs'
            refine ⟨fun hp => hnP (List.cons_prefix_cons.mp hp).2, w,
              (Read.adtField_pwc hk).append hr₀, fun hv => absurd hv hnv, fun a ha => ?_,
              fun a ha => ?_, ?_⟩
            · rcases Value.ifnhAt_adt_field_m183A.mp ha with ⟨hη, u, hu, hv⟩ | ⟨u, hu, hI'⟩
              · rw [List.getElem?_set_self hk] at hu
                cases hu
                exact Value.ifnhAt_adt_field_m183A.mpr
                  (.inl ⟨hη, vs[j], List.getElem?_eq_getElem hk, hV hv⟩)
              · rw [List.getElem?_set_self hk] at hu
                cases hu
                exact Value.ifnhAt_adt_field_m183A.mpr
                  (.inr ⟨vs[j], List.getElem?_eq_getElem hk, hI a hI'⟩)
            · rcases Value.ifhAt_adt_field_m183A.mp ha with hη | ⟨u, hu, hH'⟩
              · exact Value.ifhAt_adt_field_m183A.mpr (.inl hη)
              · rw [List.getElem?_eq_getElem hk] at hu
                cases hu
                exact Value.ifhAt_adt_field_m183A.mpr
                  (.inr ⟨f', List.getElem?_set_self hk, hH a hH'⟩)
            · rcases hcase with rfl | ⟨P₂, hP⟩
              · exact .inl rfl
              · exact .inr ⟨P₂, by rw [hP]; rfl⟩
          · rw [List.getElem?_set_ne (Ne.symm hjk)] at hd
            refine ⟨fun hp => hjk ?_, w', Read.cons_iff.mpr ⟨d, by simpa [Value.childAt] using hd,
              hdT⟩, fun hv => absurd hv hnv, fun a ha => ?_, fun a ha => ?_, .inl rfl⟩
            · have := (List.cons_prefix_cons.mp hp).1
              simp only [PathElem.field.injEq] at this
              exact this.symm
            · rcases Value.ifnhAt_adt_field_m183A.mp ha with ⟨hη, u, hu, hv⟩ | ⟨u, hu, hI'⟩
              · rw [List.getElem?_set_ne (Ne.symm hjk)] at hu
                exact Value.ifnhAt_adt_field_m183A.mpr (.inl ⟨hη, u, hu, hv⟩)
              · rw [List.getElem?_set_ne (Ne.symm hjk)] at hu
                exact Value.ifnhAt_adt_field_m183A.mpr (.inr ⟨u, hu, hI'⟩)
            · rcases Value.ifhAt_adt_field_m183A.mp ha with hη | ⟨u, hu, hH'⟩
              · exact Value.ifhAt_adt_field_m183A.mpr (.inl hη)
              · exact Value.ifhAt_adt_field_m183A.mpr
                  (.inr ⟨u, by rw [List.getElem?_set_ne (Ne.symm hjk)]; exact hu, hH'⟩)
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hd

/-! ### The mutable loans of a rewrite -/

/-- Proof-only (round m183A): **no slot node appears off the end of `P`** across a rewrite
    `v ↦ v'` along `P`: a slot node (`Value.SlotLoanAt_m47w3`) of `v'` at a path not at or below
    the end of `P` is one of `v`. Round m359B: slot nodes (ML / VML / RL / CRL / RB) instead of
    mutable loans (ML / VML), for the tightened "gone" of `Env.LandingSlot` (correction C2). Round
    m374A (correction C3): and **the skeleton off the end of `P` is kept** (second conjunct: every
    node of `v` at a path not at or below the end of `P` has a node of `v'` at the same place with
    the same hidden-shared-loan identifier), so C3's coordinates of a landing slot off the leaf
    are kept (`EnvWrite.skelAgree_anchor_m374A`). -/
def Value.LoanBack_m183A (v v' : Value) (P : PathElems) : Prop :=
  (∀ (Pl : PathElems) (α₁ : Lifetime), ¬ P <+: Pl → v'.SlotLoanAt_m47w3 Pl α₁ →
    v.SlotLoanAt_m47w3 Pl α₁) ∧
  ∀ (Z : PathElems) (n : Value), ¬ P <+: Z → Read v Z n →
    ∃ n', Read v' Z n' ∧ Value.hidShrId_m374A n' = Value.hidShrId_m374A n

/-- A mutable loan below a node read at `R`. -/
theorem Value.loanAt_append_m183A {v c : Value} {R T : PathElems} {α : Lifetime}
    (hr : Read v R c) : v.LoanAt (R ++ T) α ↔ c.LoanAt T α := by
  constructor
  · rintro (⟨vis, ℓ, a, τ_f, τs, hy⟩ | ⟨a, u, τ_f, τs, hy⟩)
    · obtain ⟨m, hm, hmy⟩ := Read.split hy
      obtain rfl := Read.det hm hr
      exact .inl ⟨vis, ℓ, a, τ_f, τs, hmy⟩
    · obtain ⟨m, hm, hmy⟩ := Read.split hy
      obtain rfl := Read.det hm hr
      exact .inr ⟨a, u, τ_f, τs, hmy⟩
  · rintro (⟨vis, ℓ, a, τ_f, τs, hy⟩ | ⟨a, u, τ_f, τs, hy⟩)
    · exact .inl ⟨vis, ℓ, a, τ_f, τs, hr.append hy⟩
    · exact .inr ⟨a, u, τ_f, τs, hr.append hy⟩

/-- The leaf: nothing is off the end of the empty path. -/
theorem Value.LoanBack_m183A.leaf (c nd : Value) : Value.LoanBack_m183A c nd [] :=
  ⟨fun _ _ hP _ => absurd (List.nil_prefix) hP, fun _ _ hP _ => absurd (List.nil_prefix) hP⟩

/-- **No slot node appears off the end of a write along `R` of a node in correspondence.** -/
theorem Value.LoanBack_m183A.write {v v' old nv : Value} {R P₁ Pr : PathElems}
    (hw : Write v R nv v') (hr : Read v R old) (hc : Value.LoanBack_m183A old nv P₁)
    (hPr : Pr = R ++ P₁) : Value.LoanBack_m183A v v' Pr := by
  subst hPr
  refine ⟨fun Pl α₁ hP hL => ?_, fun Z n hP hrn => ?_⟩
  · by_cases hRP : R <+: Pl
    · obtain ⟨suf, rfl⟩ := hRP
      exact (Value.slotAt_append_m359B hr).mpr (hc.1 suf α₁
        (fun hp => hP ((List.prefix_append_right_inj R).mpr hp))
        ((Value.slotAt_append_m359B hw.readback).mp hL))
    · obtain ⟨y, hy, hy0⟩ := hL
      rcases write_read_cases hw hy with ⟨-, h⟩ | ⟨suf, hsuf, -⟩ |
          ⟨suf, hRS, hne, mid, hmid, hwm⟩
      · exact ⟨y, h, hy0⟩
      · exact absurd ⟨suf, hsuf.symm⟩ hRP
      · obtain ⟨e, S', rfl⟩ := List.exists_cons_of_ne_nil hne
        exact ⟨mid, hmid, hwm.slotHead_back_m48w3 hy0⟩
  · by_cases hRZ : R <+: Z
    · obtain ⟨suf, rfl⟩ := hRZ
      obtain ⟨m, hm, hmn⟩ := Read.split hrn
      obtain rfl := Read.det hm hr
      obtain ⟨n', hn', he⟩ := hc.2 suf n
        (fun hp => hP ((List.prefix_append_right_inj R).mpr hp)) hmn
      exact ⟨n', hw.readback.append hn', he⟩
    · obtain ⟨n', hn', hk⟩ := Write.read_not_below_tuD hw hrn hRZ
      refine ⟨n', hn', ?_⟩
      rcases hk with rfl | ⟨Zs, -, hZs, hwZ⟩
      · rfl
      · exact Write.hidShrId_cons_m374A hwZ hZs

/-- **No slot node appears off the end of the path of a raised folded value with a rewritten
    field.** -/
theorem Value.LoanBack_m183A.raiseField {T : String} {n : Nat} {h : Option AdtHeader}
    {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {k : Nat} {f' : Value} {Pf : PathElems} (hk : k < vs.length)
    (hc : Value.LoanBack_m183A vs[k] f' Pf) :
    Value.LoanBack_m183A (.adt T n false h τs vs ηs ζ φ)
      (.adt T n false h τs' (vs.set k f') ηs ζ φ) (.field k :: Pf) := by
  refine ⟨fun Pl α₁ hP hL => ?_, fun Z m hP hrm => ?_⟩
  · obtain ⟨y, hy, hy0⟩ := hL
    cases Pl with
    | nil =>
        obtain rfl := Read.det hy (.base rfl rfl)
        exact absurd hy0 Value.adt_not_slotHead_m359B
    | cons e T' =>
        obtain ⟨d, hd, hdy⟩ := Read.cons_iff.mp hy
        cases e with
        | field j =>
            simp only [Value.childAt] at hd
            by_cases hjk : j = k
            · subst hjk
              rw [List.getElem?_set_self hk, Option.some.injEq] at hd
              subst hd
              exact (Value.slotAt_append_m359B (T := T') (Read.adtField_pwc hk)).mpr
                (hc.1 T' α₁ (fun hp => hP (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)) ⟨y, hdy, hy0⟩)
            · rw [List.getElem?_set_ne (Ne.symm hjk)] at hd
              exact ⟨y, Read.cons_iff.mpr ⟨d, by simpa [Value.childAt] using hd, hdy⟩, hy0⟩
        | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hd
  · cases Z with
    | nil =>
        obtain rfl := Read.det hrm (.base rfl rfl)
        exact ⟨_, .base rfl rfl, rfl⟩
    | cons e T' =>
        obtain ⟨d, hd, hdy⟩ := Read.cons_iff.mp hrm
        cases e with
        | field j =>
            simp only [Value.childAt] at hd
            by_cases hjk : j = k
            · subst hjk
              rw [List.getElem?_eq_getElem hk, Option.some.injEq] at hd
              subst hd
              obtain ⟨n', hn', he⟩ := hc.2 T' m
                (fun hp => hP (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)) hdy
              exact ⟨n', Read.cons_iff.mpr ⟨f', by simp [Value.childAt, List.getElem?_set_self hk], hn'⟩, he⟩
            · exact ⟨m, Read.cons_iff.mpr ⟨d, by
                simpa [Value.childAt, List.getElem?_set_ne (Ne.symm hjk)] using hd, hdy⟩, rfl⟩
        | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hd

/-! ### The raise of the walk -/

/-- The raise of a walk step writes a folded value. -/
theorem Value.RaiseWrap.out_fold_m183A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {K K' : Value} {P : PathElems} {c : Value} {lf : Value.WrapLeaf}
    (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) :
    ∃ T n hd τs vs ηs ζ φ, K' = .adt T n false hd τs vs ηs ζ φ := by
  cases h with
  | leafBot | leafVml | leafRes | leafArl | step => exact ⟨_, _, _, _, _, _, _, _, rfl⟩

/-- **The visible borrows of a raise** (`Value.VisBack_m183A`): each leaf node (`⊥`, VML,
    `RL(false)`, ARL) stops every visible path, and so does each raised folded value. -/
theorem Value.RaiseWrap.visBack_m183A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {K K' : Value} {P : PathElems} {c : Value} {lf : Value.WrapLeaf}
    (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) : Value.VisBack_m183A K K' P := by
  induction h with
  | leafBot hk _ _ _ _ _ hrc hwP =>
      exact Value.VisBack_m183A.raiseField hk (Value.VisBack_m183A.write hwP hrc
        (Value.VisBack_m183A.leaf (fun _ _ _ _ _ _ h => by cases h)
          (fun _ _ h => by simp [Value.VisibleAlong] at h)
          (fun _ _ h => by simp [Value.VisibleAlongUpToFolded] at h)
          (fun _ _ _ _ _ _ _ _ h => by cases h))
        (fun _ _ _ _ _ _ h => by cases h) (fun _ _ h => by simp [Value.VisibleAlong] at h)
        (List.append_nil _).symm)
  | leafVml hk _ _ _ _ _ hrc hwP =>
      exact Value.VisBack_m183A.raiseField hk (Value.VisBack_m183A.write hwP hrc
        (Value.VisBack_m183A.leaf (fun _ _ _ _ _ _ h => by cases h)
          (fun _ _ h => by simp [Value.VisibleAlong] at h)
          (fun _ _ h => by simp [Value.VisibleAlongUpToFolded] at h)
          (fun _ _ _ _ _ _ _ _ h => by cases h))
        (fun _ _ _ _ _ _ h => by cases h) (fun _ _ h => by simp [Value.VisibleAlong] at h)
        (List.append_nil _).symm)
  | leafRes hk _ _ _ _ _ hrc hwP =>
      exact Value.VisBack_m183A.raiseField hk (Value.VisBack_m183A.write hwP hrc
        (Value.VisBack_m183A.leaf (fun _ _ _ _ _ _ h => by cases h)
          (fun _ _ h => by simp [Value.VisibleAlong] at h)
          (fun _ _ h => by simp [Value.VisibleAlongUpToFolded] at h)
          (fun _ _ _ _ _ _ _ _ h => by cases h))
        (fun _ _ _ _ _ _ h => by cases h) (fun _ _ h => by simp [Value.VisibleAlong] at h)
        (List.append_nil _).symm)
  | leafArl hk _ _ _ _ _ hrc hwP =>
      exact Value.VisBack_m183A.raiseField hk (Value.VisBack_m183A.write hwP hrc
        (Value.VisBack_m183A.leaf (fun _ _ _ _ _ _ h => by cases h)
          (fun _ _ h => by simp [Value.VisibleAlong] at h)
          (fun _ _ h => by simp [Value.VisibleAlongUpToFolded] at h)
          (fun _ _ _ _ _ _ _ _ h => by cases h))
        (fun _ _ _ _ _ _ h => by cases h) (fun _ _ h => by simp [Value.VisibleAlong] at h)
        (List.append_nil _).symm)
  | step hk _ _ _ _ _ hrK hin hwR _ _ _ ih =>
      obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hin.out_fold_m183A
      exact Value.VisBack_m183A.raiseField hk (Value.VisBack_m183A.write hwR hrK ih
        (fun _ _ _ _ _ _ h => by cases h) (fun _ _ h => by simp [Value.VisibleAlong] at h) rfl)

/-- **No slot node of a raise appears off its leaf** (`Value.LoanBack_m183A`). -/
theorem Value.RaiseWrap.loanBack_m183A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {K K' : Value} {P : PathElems} {c : Value} {lf : Value.WrapLeaf}
    (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) : Value.LoanBack_m183A K K' P := by
  induction h with
  | leafBot hk _ _ _ _ _ hrc hwP | leafVml hk _ _ _ _ _ hrc hwP | leafRes hk _ _ _ _ _ hrc hwP
  | leafArl hk _ _ _ _ _ hrc hwP =>
      exact Value.LoanBack_m183A.raiseField hk
        (Value.LoanBack_m183A.write hwP hrc (Value.LoanBack_m183A.leaf _ _) (List.append_nil _).symm)
  | step hk _ _ _ _ _ hrK _ hwR _ _ _ ih =>
      exact Value.LoanBack_m183A.raiseField hk (Value.LoanBack_m183A.write hwR hrK ih rfl)

/-! ### From the environment to the anchor's value -/

/-- **A position inside a folded value not hiding `a`, below a node read at `⟨p, Q⟩` that no visible
    path enters**: the node is visible up to folded values and the position is one of the node. -/
theorem Env.InsideFoldedNotHiding.below_m183A {E : Env} {p : Nat} {Q : PathElems} {Y : Value}
    {e : PathElem} {S : PathElems} {a : Lifetime} (hr : EnvRead E ⟨p, Q⟩ Y)
    (hop : ∀ e' T, ¬ Y.VisibleAlong (e' :: T))
    (h : E.InsideFoldedNotHiding ⟨p, Q ++ e :: S⟩ a) :
    E.VisiblePathUpToFolded ⟨p, Q⟩ ∧ Y.IfnhAt_m183A (e :: S) a := by
  obtain ⟨⟨fp, A⟩, k, B, Tau, n, h', τs, υs, ηs, ζ, φ, υ, hpos, hS, hvf, hrA, hη, hυ, hvB⟩ := h
  change fp = p at hpos
  subst hpos
  change Q ++ e :: S = A ++ .field k :: B at hS
  obtain ⟨x, v, hb, hvA⟩ := hvf
  change E.bindings[fp]? = _ at hb
  change v.VisibleAlongUpToFolded A at hvA
  have hl : E.lookup fp = some v := by simp [Env.lookup, hb]
  obtain ⟨hl₁, hrd⟩ := hr
  obtain rfl := Option.some.inj (hl.symm.trans hl₁)
  obtain ⟨hl₂, hrA'⟩ := hrA
  obtain rfl := Option.some.inj (hl.symm.trans hl₂)
  obtain ⟨hvQ, hY⟩ := Value.IfnhAt_m183A.of_below hrd hop
    ⟨A, k, B, Tau, n, h', τs, υs, ηs, ζ, φ, υ, hS, hvA, hrA', hη, hυ, hvB⟩
  exact ⟨⟨x, v, hb, hvQ⟩, hY⟩

/-- **A position inside a folded value not hiding `a` of the value read at a path visible up to
    folded values** is one of the environment. -/
theorem Env.InsideFoldedNotHiding.of_value_m183A {E : Env} {p : Nat} {Q : PathElems} {Y : Value}
    {S : PathElems} {a : Lifetime} (hr : EnvRead E ⟨p, Q⟩ Y)
    (hv : E.VisiblePathUpToFolded ⟨p, Q⟩) (h : Y.IfnhAt_m183A S a) :
    E.InsideFoldedNotHiding ⟨p, Q ++ S⟩ a := by
  obtain ⟨x, v, hb, hvQ⟩ := hv
  change E.bindings[p]? = _ at hb
  change v.VisibleAlongUpToFolded Q at hvQ
  have hl : E.lookup p = some v := by simp [Env.lookup, hb]
  obtain ⟨hl₁, hrd⟩ := hr
  obtain rfl := Option.some.inj (hl.symm.trans hl₁)
  obtain ⟨A, k, B, Tau, n, h', τs, υs, ηs, ζ, φ, υ, rfl, hvA, hrA, hη, hυ, hvB⟩ := h
  refine ⟨⟨p, Q ++ A⟩, k, B, Tau, n, h', τs, υs, ηs, ζ, φ, υ, rfl, ?_,
    ⟨x, v, hb, (Read.visibleAlongUpToFolded_append hrd A).mpr ⟨hvQ, hvA⟩⟩,
    .base hl (hrd.append hrA), hη, hυ, hvB⟩
  change Q ++ (A ++ .field k :: B) = (Q ++ A) ++ .field k :: B
  simp

namespace Call

variable {Δ : TyVarCtx}

private theorem Path.ne_append_cons_self_m183A (π : Path) (e : PathElem) (S : PathElems) :
    π ≠ π ++ (e :: S) := by
  intro h
  have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs h
  have := congrArg List.length h'
  simp at this

variable {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty} {vs vs' : List Value}
  {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}

/-- A node of a folded value other than itself lies in one of its fields. -/
theorem Read.adt_field_m183A {S : PathElems} {x : Value}
    (hx : Read (.adt T n false h τs vs ηs ζ φ) S x) (hnx : x ≠ .adt T n false h τs vs ηs ζ φ) :
    ∃ j S₁, S = .field j :: S₁ := by
  cases S with
  | nil => exact absurd (Read.det hx (.base rfl rfl)) hnx
  | cons e S₁ =>
      obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hx
      cases e with
      | field j => exact ⟨j, S₁, rfl⟩
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hd

/-- **The positions of a mutable borrow across the rewrite of a fold anchor** `K ↦ K'` along `Pf`
    (same header and type arguments; the twin of `EnvWrite.fieldInsert_back_m163B` for any rewrite
    whose borrows correspond, `Value.MbCorr`, and whose visible borrows stay in place,
    `Value.VisBack_m183A`): a mutable borrow below the anchor is one of the source, at a position BC
    does not see, as far out of the current frame, whose folded ancestors hiding a lifetime remain;
    inside a folded value not hiding its initial lifetime only at the same position, off the leaf,
    and when the source is; its content is the source's, or, if `Pf` crosses it, the target's at
    the same path. -/
theorem EnvWrite.anchorBack_m183A {E E' : Env} {p : Nat} {Q Pf : PathElems}
    (hr : EnvRead E ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite E ⟨p, Q⟩ (.adt T n false h τs vs' ηs ζ φ) E')
    (hmc : LLBCA.Value.MbCorr (.adt T n false h τs vs ηs ζ φ) (.adt T n false h τs vs' ηs ζ φ) Pf)
    (hvb : LLBCA.Value.VisBack_m183A (.adt T n false h τs vs ηs ζ φ)
      (.adt T n false h τs vs' ηs ζ φ) Pf)
    {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hx : EnvRead E' ((⟨p, Q⟩ : Path) ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    ∃ (S₀ : PathElems) (w₀ : Value),
      EnvRead E ((⟨p, Q⟩ : Path) ++ S₀) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) ∧
      ¬ E.VisiblePath ((⟨p, Q⟩ : Path) ++ S₀) ∧
      (E'.OutsideCurFrame ((⟨p, Q⟩ : Path) ++ S) → E.OutsideCurFrame ((⟨p, Q⟩ : Path) ++ S₀)) ∧
      (∀ a, E.InsideFoldedHiding ((⟨p, Q⟩ : Path) ++ S₀) a →
        E'.InsideFoldedHiding ((⟨p, Q⟩ : Path) ++ S) a) ∧
      (E'.InsideFoldedNotHiding ((⟨p, Q⟩ : Path) ++ S) α₀ →
        S₀ = S ∧ ¬ Pf <+: S ∧ E.InsideFoldedNotHiding ((⟨p, Q⟩ : Path) ++ S₀) α₀) ∧
      (w = w₀ ∨ ∃ P₂, Pf = S ++ .deref :: P₂ ∧
        Read (.adt T n false h τs vs ηs ζ φ) S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) ∧
        Read (.adt T n false h τs vs' ηs ζ φ) S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) := by
  have hrW := hw.read_written
  obtain ⟨y, hy, hyS⟩ := EnvRead.split (π₀ := Q) (π₁ := S) (pos := p) hx
  obtain rfl := EnvRead.det hy hrW
  have hlen : E'.curFrame.bindings.length = E.curFrame.bindings.length :=
    EnvWrite.curFrame_length_eq hw
  have hout : ∀ R R' : PathElems, E'.OutsideCurFrame ⟨p, R⟩ → E.OutsideCurFrame ⟨p, R'⟩ := by
    intro R R' ho
    unfold Env.OutsideCurFrame at ho ⊢
    rw [hlen] at ho
    exact ho
  have hmbne : ∀ {u : Value},
      LLBCA.Value.mutBorrow ℓ α₀ α τ_p_0 τ_p u ≠ .adt T n false h τs vs ηs ζ φ :=
    fun h' => by cases h'
  have hnvis : ∀ {S₀ : PathElems} {u : Value},
      Read (.adt T n false h τs vs ηs ζ φ) S₀ (.mutBorrow ℓ α₀ α τ_p_0 τ_p u) →
      ¬ E.VisiblePath ((⟨p, Q⟩ : Path) ++ S₀) := by
    intro S₀ u hx₀
    obtain ⟨j, S₁, rfl⟩ := Read.adt_field_m183A hx₀ hmbne
    exact Env.not_visiblePath_field hr j S₁
  have hIFH : ∀ S₀, (∀ a, LLBCA.Value.IfhAt_m183A (.adt T n false h τs vs ηs ζ φ) S₀ a →
      LLBCA.Value.IfhAt_m183A (.adt T n false h τs vs' ηs ζ φ) S a) →
      ∀ a, E.InsideFoldedHiding ((⟨p, Q⟩ : Path) ++ S₀) a →
        E'.InsideFoldedHiding ((⟨p, Q⟩ : Path) ++ S) a := by
    intro S₀ hv a hi
    rcases hi.append_cases hr with hi | ⟨a', e, S_, r, rfl, hra, hf⟩
    · exact ((hw.insideFoldedHiding_iff ⟨p, Q⟩ (Path.ne_append_cons_self_m183A _)).mpr hi).append _
    · obtain ⟨Tau, n', h', τs', υs, ηs', ζ', φ', rfl, hη⟩ := hf
      obtain ⟨A, e₂, B, Tau₂, n₂, h₂, τs₂, υs₂, ηs₂, ζ₂, φ₂, hS, hrA, hη₂⟩ :=
        hv a ⟨a', e, S_, Tau, n', h', τs', υs, ηs', ζ', φ', rfl, hra, hη⟩
      subst hS
      exact Env.InsideFoldedHiding.of_read hrW hrA ⟨_, _, _, _, _, _, _, _, rfl, hη₂⟩
  by_cases hI : E'.InsideFoldedNotHiding ((⟨p, Q⟩ : Path) ++ S) α₀
  · obtain ⟨j, S₁, rfl⟩ := Read.adt_field_m183A hyS (fun h' => by cases h')
    obtain ⟨hvQ', hY⟩ := LLBCA.Env.InsideFoldedNotHiding.below_m183A hrW
      (fun _ _ h' => by simp [Value.VisibleAlong] at h') hI
    obtain ⟨hnP, w₀, hr₀, -, hIb, hHb, hcase⟩ := hvb _ ℓ α₀ α τ_p_0 τ_p w hyS (.inr ⟨α₀, hY⟩)
    have hvQ : E.VisiblePathUpToFolded ⟨p, Q⟩ :=
      (EnvWrite.visiblePathUpToFolded_iff hw ⟨p, Q⟩ (Path.ne_append_cons_self_m183A _)).mp hvQ'
    refine ⟨.field j :: S₁, w₀, EnvRead.append hr hr₀, hnvis hr₀, hout _ _, hIFH _ hHb,
      fun _ => ⟨rfl, hnP, LLBCA.Env.InsideFoldedNotHiding.of_value_m183A hr hvQ (hIb α₀ hY)⟩, ?_⟩
    rcases hcase with rfl | ⟨P₂, hP⟩
    · exact .inl rfl
    · exact .inr ⟨P₂, hP, hr₀, hyS⟩
  · obtain ⟨S₀, w₀, hr₀, hf₀, hcase⟩ := hmc S ℓ α₀ α τ_p_0 τ_p w hyS
    refine ⟨S₀, w₀, EnvRead.append hr hr₀, hnvis hr₀, hout _ _, hIFH S₀ ?_,
      fun h' => absurd h' hI, ?_⟩
    · rintro a ⟨A, e, B, Tau, n', h', τs', υs, ηs', ζ', φ', hS, hrA, hη⟩
      obtain ⟨A', e', B', αs', τs₂, υs', ζ'', φ'', hS', hr'⟩ :=
        hf₀ A e B Tau n' h' τs' υs ηs' ζ' φ' hS hrA
      exact ⟨A', e', B', Tau, n', αs', τs₂, υs', ηs', ζ'', φ'', hS', hr', hη⟩
    · rcases hcase with rfl | ⟨rfl, P₂, hP⟩
      · exact .inl rfl
      · exact .inr ⟨P₂, hP, hr₀, hyS⟩

/-- **The pending clauses below a rewritten fold anchor**, from the source's
    (`EnvWrite.anchorBack_m183A`), the pending positions kept: a borrow inside a folded value not
    hiding its initial lifetime keeps its position, so its pending position; a crossed borrow is
    retyped by the crossing fact at `Θ`. -/
theorem Env.CallerKillStepsBelowQ.of_anchor_m183A {Γ : BC.LftCtx} {F : Finset Lifetime}
    {X : List Lifetime} {Pd : Path → Prop} {E E' : Env} {p : Nat} {Q Pf : PathElems}
    {Θ : BC.LftCtx} {Sel : Lifetime → Option Lifetime → Prop}
    (hpre : LLBCA.Env.KillStepsOutsideQ D Δ Γ F X Pd E)
    (hr : EnvRead E ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite E ⟨p, Q⟩ (.adt T n false h τs vs' ηs ζ φ) E')
    (hmc : LLBCA.Value.MbCorr (.adt T n false h τs vs ηs ζ φ) (.adt T n false h τs vs' ηs ζ φ) Pf)
    (hvb : LLBCA.Value.VisBack_m183A (.adt T n false h τs vs ηs ζ φ)
      (.adt T n false h τs vs' ηs ζ φ) Pf)
    (hcross : LLBCA.Value.WalkCrossTracked D Δ Θ Sel (.adt T n false h τs vs ηs ζ φ)
      (.adt T n false h τs vs' ηs ζ φ) Pf)
    (hsel : ∀ α₀ α, α₀ ∈ F → Sel α₀ α) (hΘ : BC.Ctx.Le Θ (Γ.extend X [])) :
    Env.CallerKillStepsBelowQ D Δ Γ F X Pd E' ⟨p, Q⟩ := by
  intro S ℓ α₀ α τ_p_0 τ_p w hx hnvis hout hF hfr hfold
  obtain ⟨S₀, w₀, hx₀, hnv₀, hout₀, hIFH, hIFNH, hcase⟩ :=
    EnvWrite.anchorBack_m183A hr hw hmc hvb hx
  obtain ⟨hlive, hkill⟩ := hpre _ ℓ α₀ α τ_p_0 τ_p w₀ hx₀ hnv₀ (hout₀ hout) hF hfr
    (hfold.imp_right fun hn hi => hn (hIFH α₀ hi))
  have htr : ∀ G : BC.LftCtx, BC.Ctx.Le Θ G → HasType D Δ G ∅ w₀ τ_p →
      HasType D Δ G ∅ w τ_p := by
    rcases hcase with rfl | ⟨P₂, hP, hr₁, hr₂⟩
    · exact fun _ _ h => h
    · exact hcross S P₂ ℓ α₀ α τ_p_0 τ_p w₀ w hP hr₁ hr₂ (hsel α₀ α hF)
  refine ⟨fun hc => ?_, fun ha => htr _ (hΘ.trans (BC.Ctx.Le.kill_self _ _)) (hkill ha)⟩
  rcases hc with rfl | hi
  · rcases hlive (.inl rfl) with ht | ⟨hα, -⟩
    · exact .inl (htr _ hΘ ht)
    · exact absurd rfl hα
  · obtain ⟨rfl, -, hi₀⟩ := hIFNH hi
    rcases hlive (.inr hi₀) with ht | ⟨hα, hpd⟩
    · exact .inl (htr _ hΘ ht)
    · exact .inr ⟨hα, hpd⟩

/-- **The pending carry across the rewrite of a fold anchor**, the pending positions kept, the
    crossed borrows tracked at a depth whose frames below the current one contain the written
    binding selected by the step's crossing fact (`hL`; the twin of
    `Env.KillStepsCarryQ.fieldInsert_m163B`). -/
theorem Env.KillStepsCarryQ.anchor_m183A {L Φ : Nat → Finset Lifetime} {Ξ Θ : BC.LftCtx}
    {Ω Ω' : Env} {p : Nat} {Q Pf : PathElems} {Sel : Lifetime → Option Lifetime → Prop}
    {Pd : Nat → Path → Prop}
    (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs vs' ηs ζ φ) Ω')
    (hmc : LLBCA.Value.MbCorr (.adt T n false h τs vs ηs ζ φ) (.adt T n false h τs vs' ηs ζ φ) Pf)
    (hvb : LLBCA.Value.VisBack_m183A (.adt T n false h τs vs ηs ζ φ)
      (.adt T n false h τs vs' ηs ζ φ) Pf)
    (hK : Env.hctx Ξ Ω = Env.hctx Ξ Ω')
    (hcross : LLBCA.Value.WalkCrossTracked D Δ Θ Sel (.adt T n false h τs vs ηs ζ φ)
      (.adt T n false h τs vs' ηs ζ φ) Pf)
    (hΘ : BC.Ctx.Le Θ (Env.hctx Ξ.thaw Ω))
    (hL : ∀ k' a α, a ∈ L k' → a ∉ Φ k' → Env.outOffset (k' + 1) Ω ≤ p → Sel a α) :
    Env.KillStepsCarryQ D Δ L Φ Ξ Ω Ξ Ω' Pd Pd :=
  Env.KillStepsCarryQ.one_write (hvw := .inr (by rw [Value.toBC_fold_content h vs])) hr hw
    (fun _ => by rw [Value.toBC_fold_content h vs]; exact BC.Subtype.refl' _) hK (fun _ _ h => h)
    fun k' F hF hk' π' hp hq => by
      obtain ⟨hr', hw'⟩ := EnvWrite.iterate_outFrames_at hr hw k' hp hq
      obtain ⟨p', Q'⟩ := π'
      change Q' = Q at hq
      subst hq
      change p' + Env.outOffset k' Ω = p at hp
      by_cases hlt : p' < (Env.outFrames^[k'] Ω).curFrame.bindings.length
      · have hlt' : p' < (Env.outFrames^[k'] Ω').curFrame.bindings.length := by
          rw [EnvWrite.curFrame_length_eq hw']
          exact hlt
        intro S _ _ _ _ _ _ _ _ hout
        exact absurd hout (by unfold Env.OutsideCurFrame; exact Nat.not_le.mpr hlt')
      · have hoff : Env.outOffset (k' + 1) Ω ≤ p := by
          rw [Env.outOffset_succ_iterate]
          omega
        exact Env.CallerKillStepsBelowQ.of_anchor_m183A hk'.toRun hr' hw' hmc hvb hcross
          (fun α₀ α hF₀ => hL k' α₀ α (Finset.mem_sdiff.mp (hF hF₀)).1
            (Finset.mem_sdiff.mp (hF hF₀)).2 hoff)
          (hΘ.trans (Env.hctx_thaw_le_run Ξ Ω))

end Call

/-! ### The landing invariant of the pending positions across the rewrite -/

/-- **A landing slot survives the rewrite of a fold anchor off its leaf**: at a place not below
    the anchor by `EnvWrite.notLoanAt_m163B` (the anchor is no slot head), below it by
    `Value.LoanBack_m183A` (round m359B: slot nodes, the tightened "gone" of `Env.LandingSlot`). -/
theorem EnvWrite.notLoanAt_anchor_m183A {E E' : Env} {p : Nat} {Q Pf : PathElems}
    {K K' : Value} (hr : EnvRead E ⟨p, Q⟩ K) (hw : EnvWrite E ⟨p, Q⟩ K' E')
    (hK' : ∀ α₀, ¬ K'.SlotHead_m48w3 α₀) (hlb : Value.LoanBack_m183A K K' Pf) {j : Nat}
    {x : String} {r : Value} (hb : E.bindings[j]? = some (.named x, r)) {P : PathElems}
    (hP : j = p → ∀ a', P = Q ++ a' → ¬ Pf <+: a') {α₁ : Lifetime}
    (hn : ¬ r.SlotLoanAt_m47w3 P α₁) :
    ∃ r', E'.bindings[j]? = some (.named x, r') ∧ ¬ r'.SlotLoanAt_m47w3 P α₁ := by
  by_cases hbelow : j = p ∧ ∃ a', P = Q ++ a'
  · obtain ⟨rfl, a', rfl⟩ := hbelow
    have hl : E.lookup j = some r := by simp [Env.lookup, hb]
    obtain ⟨hl₁, hrd⟩ := hr
    obtain rfl := Option.some.inj (hl.symm.trans hl₁)
    cases hw with
    | @base v v' hl₂ hwr hE =>
        obtain rfl := Option.some.inj (hl.symm.trans hl₂)
        subst hE
        refine ⟨v', by
          rw [Env.bindings_update E j v' hb, List.getElem?_set_self
            (List.getElem?_eq_some_iff.mp hb).1], fun hL => hn ?_⟩
        exact (Value.slotAt_append_m359B hrd).mpr (hlb.1 a' α₁ (hP rfl a' rfl)
          ((Value.slotAt_append_m359B hwr.readback).mp hL))
  · exact EnvWrite.notLoanAt_m163B hw hK' hb (fun e S he => hbelow ⟨congrArg Path.pos he,
      e :: S, congrArg Path.projs he⟩) hn

/-- **C3's coordinates of a landing slot survive the rewrite of a fold anchor off its leaf**
    (round m374A): the skeleton of the slot's path is kept — off the anchor by the write, below
    it by `Value.LoanBack_m183A`'s second conjunct. -/
theorem EnvWrite.skelAgree_anchor_m374A {E E' : Env} {p : Nat} {Q Pf : PathElems}
    {K K' : Value} (hr : EnvRead E ⟨p, Q⟩ K) (hw : EnvWrite E ⟨p, Q⟩ K' E')
    (hlb : Value.LoanBack_m183A K K' Pf) {j : Nat} {b : BC.Binder} {r r' : Value}
    (hb : E.bindings[j]? = some (b, r)) (hb' : E'.bindings[j]? = some (b, r')) {P : PathElems}
    (hP : j = p → ∀ a', P = Q ++ a' → ¬ Pf <+: a') : Value.SkelAgree_m374A r r' P := by
  obtain ⟨b₀, r₀, out, h0, h1, hwr⟩ := hw.binding_cases
  by_cases hj : j = p
  · subst hj
    change E.bindings[j]? = some (b₀, r₀) at h0
    change E'.bindings[j]? = some (b₀, out) at h1
    rw [hb] at h0
    rw [hb'] at h1
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h0)
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
    have hrK : Read r Q K := hr.root_read_m46w3 hb
    refine .ofFull fun Z n hZ hrn => ?_
    by_cases hQZ : Q <+: Z
    · obtain ⟨a'', rfl⟩ := hQZ
      obtain ⟨T, hT⟩ := hZ
      obtain ⟨m, hm, hmn⟩ := Read.split hrn
      obtain rfl := Read.det hm hrK
      obtain ⟨n', hn', he⟩ := hlb.2 a'' n
        (fun hp => hP rfl (a'' ++ T) (by rw [← hT, List.append_assoc])
          (hp.trans (List.prefix_append _ _))) hmn
      exact ⟨n', hwr.readback.append hn', he⟩
    · obtain ⟨n', hn', hk⟩ := Write.read_not_below_tuD hwr hrn hQZ
      refine ⟨n', hn', ?_⟩
      rcases hk with rfl | ⟨Zs, -, hZs, hwZ⟩
      · rfl
      · exact Write.hidShrId_cons_m374A hwZ hZs
  · rw [hw.bindings_getElem?_ne hj, hb] at hb'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    exact .refl r P

/-- **The landing invariant of the pending positions across the rewrite of a fold anchor**, the
    pending positions kept: a pending borrow inside a folded value not hiding its initial lifetime
    after the step is at the same position before, off the leaf, and inside such a folded value
    (`Call.EnvWrite.anchorBack_m183A`), so it was below a landing slot, which stays one
    (`EnvWrite.notLoanAt_anchor_m183A`). -/
theorem Env.PendingLandedInv_m41w3.anchor_m183A {Ω₀ Ω Ω' : Env} {p : Nat} {Q Pf : PathElems}
    {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty} {vs vs' : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {Pd : Nat → Path → Prop}
    (hr : EnvRead Ω ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite Ω ⟨p, Q⟩ (.adt T n false h τs vs' ηs ζ φ) Ω')
    (hmc : Value.MbCorr (.adt T n false h τs vs ηs ζ φ) (.adt T n false h τs vs' ηs ζ φ) Pf)
    (hvb : Value.VisBack_m183A (.adt T n false h τs vs ηs ζ φ)
      (.adt T n false h τs vs' ηs ζ φ) Pf)
    (hlb : Value.LoanBack_m183A (.adt T n false h τs vs ηs ζ φ)
      (.adt T n false h τs vs' ηs ζ φ) Pf)
    (hinv : Env.PendingLandedInv_m41w3 Ω₀ Ω Pd) : Env.PendingLandedInv_m41w3 Ω₀ Ω' Pd := by
  have hK' : ∀ α₀, ¬ (Value.adt T n false h τs vs' ηs ζ φ).SlotHead_m48w3 α₀ :=
    fun _ => Value.adt_not_slotHead_m359B
  intro k q ℓ α₀ a τ_p_0 τ_p w hPd hout hx
  have hoff : Call.Env.outOffset k Ω' = Call.Env.outOffset k Ω := Call.EnvWrite.outOffset_eq hw k
  rcases Call.EnvWrite.iterate_outFrames_offset hr hw k with heq | ⟨π', hp, hq, hr', hw'⟩
  · rw [heq] at hout hx
    rcases hinv k q ℓ α₀ a τ_p_0 τ_p w hPd hout hx with hn | ⟨P, S, α₁, hqe, hslot⟩
    · left
      rw [heq]
      exact hn
    · refine .inr ⟨P, S, α₁, hqe, ?_⟩
      have hbj : Ω'.bindings[Call.Env.outOffset k Ω' + q.pos]? =
          Ω.bindings[Call.Env.outOffset k Ω + q.pos]? := by
        rw [← Env.iterate_outFrames_getElem?, ← Env.iterate_outFrames_getElem?, heq]
      obtain ⟨h₀, x, r₀, r, P₀, hb₀, hb₁, hs, he, hn⟩ := hslot
      refine ⟨by rw [hoff]; exact h₀, x, r₀, r, P₀, by rw [hoff]; exact hb₀, ?_, hs, he, hn⟩
      rw [hbj]
      exact hb₁
  · obtain ⟨p', Q'⟩ := π'
    change Q' = Q at hq
    subst hq
    have hslotT : ∀ (P S : PathElems) (α₁ : Lifetime),
        (q.pos = p' → ∀ a', P = Q' ++ a' → ¬ Pf <+: a') →
        Env.LandingSlot Ω₀ Ω (Call.Env.outOffset k Ω + q.pos) P α₁ →
        Env.LandingSlot Ω₀ Ω' (Call.Env.outOffset k Ω' + q.pos) P α₁ := by
      intro P S α₁ hP hslot
      obtain ⟨h₀, x, r₀, r, P₀, hb₀, hb₁, hs, he, hn⟩ := hslot
      have hb₁' : (Env.outFrames^[k] Ω).bindings[q.pos]? = some (.named x, r) := by
        rw [Env.iterate_outFrames_getElem?]
        exact hb₁
      obtain ⟨r', hb', hn'⟩ := EnvWrite.notLoanAt_anchor_m183A hr' hw' hK' hlb hb₁' hP hn
      have hsk := EnvWrite.skelAgree_anchor_m374A hr' hw' hlb hb₁' hb' hP
      refine ⟨by rw [hoff]; exact h₀, x, r₀, r', P₀, by rw [hoff]; exact hb₀, ?_, hs,
        he.congr hsk, hn'⟩
      rw [← Env.iterate_outFrames_getElem?]
      exact hb'
    by_cases hbelow : ∃ S : PathElems, q = (⟨p', Q'⟩ : Path) ++ S
    · obtain ⟨S, rfl⟩ := hbelow
      by_cases hI : (Env.outFrames^[k] Ω').InsideFoldedNotHiding ((⟨p', Q'⟩ : Path) ++ S) α₀
      · obtain ⟨S₀, w₀, hx₀, -, hout₀, -, hIFNH, -⟩ :=
          Call.EnvWrite.anchorBack_m183A hr' hw' hmc hvb hx
        obtain ⟨rfl, hnP, hI₀⟩ := hIFNH hI
        rcases hinv k _ ℓ α₀ a τ_p_0 τ_p w₀ hPd (hout₀ hout) hx₀ with hn | ⟨P, S', α₁, hqe, hslot⟩
        · exact absurd hI₀ hn
        · refine .inr ⟨P, S', α₁, hqe, hslotT P S' α₁ (fun _ a' hPa hpf => hnP ?_) hslot⟩
          change Q' ++ S₀ = P ++ S' at hqe
          subst hPa
          rw [List.append_assoc] at hqe
          exact hpf.trans ⟨S', (List.append_cancel_left hqe).symm⟩
      · exact .inl hI
    · have hne : ∀ (e : PathElem) (S : PathElems), q ≠ (⟨p', Q'⟩ : Path) ++ (e :: S) :=
        fun e S he => hbelow ⟨e :: S, he⟩
      have hout₀ : (Env.outFrames^[k] Ω).OutsideCurFrame q := by
        unfold Env.OutsideCurFrame at hout ⊢
        rw [← Call.EnvWrite.curFrame_length_eq hw']
        exact hout
      obtain ⟨w₀, hx₀⟩ : ∃ w₀, EnvRead (Env.outFrames^[k] Ω) q
          (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w₀) := by
        rcases EnvWrite.read_cases hw' hx with ⟨-, hrE⟩ | ⟨S, hqS, -⟩ |
          ⟨S, -, hne', old, hold, hwo⟩
        · exact ⟨w, hrE⟩
        · exact absurd ⟨S, hqS⟩ hbelow
        · cases S with
          | nil => exact absurd rfl hne'
          | cons e S =>
              cases hwo with
              | derefMutBorrow hv _ hout' _ =>
                  cases hv
                  cases hout'
                  exact ⟨_, hold⟩
              | base hp _ => cases hp
              | var | derefBox | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
              | fakeMutLoan | bot | deadMutBorrow | deadShrBorrow | shrLoan | activatedResBorrow
              | resLoan | activatedResLoan | cyclicResLoan | fieldTuple | fieldAdt | fieldVariants
              | ifThenElse => simp_all
      rcases hinv k q ℓ α₀ a τ_p_0 τ_p w₀ hPd hout₀ hx₀ with hn | ⟨P, S, α₁, hqe, hslot⟩
      · exact .inl fun hi => hn ((EnvWrite.insideFoldedNotHiding_iff hw' q hne).mp hi)
      · refine .inr ⟨P, S, α₁, hqe, hslotT P S α₁ (fun hj a' hPa _ => hbelow ⟨a' ++ S, ?_⟩) hslot⟩
        obtain ⟨qp, qP⟩ := q
        change qP = P ++ S at hqe
        change qp = p' at hj
        subst hj hqe hPa
        change (⟨qp, (Q' ++ a') ++ S⟩ : Path) = ⟨qp, Q' ++ (a' ++ S)⟩
        rw [List.append_assoc]

/-! ### The pending carry of the write and DEAD-RIGHT-F steps -/

/-- **The pending carry of a step rewriting a fold anchor** (`K ↦ K'` along `Pf`, same header and
    type arguments): the pending positions kept, the kill-steps by
    `Call.Env.KillStepsCarryQ.anchor_m183A` (a crossed borrow tracked by the family is selected by
    the walk's gate through the tie `hTr`), the landing invariant by
    `Env.PendingLandedInv_m41w3.anchor_m183A`. -/
theorem Env.walkStepQ_anchor_m183A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω : Env} {i : Nat} {x : String} {root out : Value} {Q Pf : PathElems} {T : String} {n : Nat}
    {h : Option AdtHeader} {τs : List BC.Ty} {vs vs' : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hrK : Read root Q (.adt T n false h τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false h τs vs' ηs ζ φ) out)
    (hmc : Value.MbCorr (.adt T n false h τs vs ηs ζ φ) (.adt T n false h τs vs' ηs ζ φ) Pf)
    (hvb : Value.VisBack_m183A (.adt T n false h τs vs ηs ζ φ)
      (.adt T n false h τs vs' ηs ζ φ) Pf)
    (hlb : Value.LoanBack_m183A (.adt T n false h τs vs ηs ζ φ)
      (.adt T n false h τs vs' ηs ζ φ) Pf)
    (hcr : Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q)
      (.adt T n false h τs vs ηs ζ φ) (.adt T n false h τs vs' ηs ζ φ) Pf)
    (hK : Env.hctx Γ Ω = Env.hctx Γ (Ω.update i out))
    {L Φ : Nat → Finset Lifetime} (hTr : ∀ d a, a ∈ L d → a ∉ Φ d → Tr d a) {Ω₀ : Env}
    {Pd : Nat → Path → Prop} (hLI : Env.PendingLandedInv_m41w3 Ω₀ Ω Pd) :
    ∃ Pd' : Nat → Path → Prop,
      Call.Env.KillStepsCarryQ D Δ L Φ Γ Ω Γ (Ω.update i out) Pd Pd' ∧
        Env.PendingLandedInv_m41w3 Ω₀ (Ω.update i out) Pd' := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrE : EnvRead Ω ⟨i, Q⟩ (.adt T n false h τs vs ηs ζ φ) := .base hl hrK
  have hwE : EnvWrite Ω ⟨i, Q⟩ (.adt T n false h τs vs' ηs ζ φ) (Ω.update i out) :=
    .base hl hwK rfl
  exact ⟨Pd, Call.Env.KillStepsCarryQ.anchor_m183A hrE hwE hmc hvb hK hcr (Env.hctx_le_thaw Γ Ω)
      (fun k' a _ ha hn hoff => .inr (.inl ⟨k', hoff, .inl (hTr k' a ha hn)⟩)),
    hLI.anchor_m183A hrE hwE hmc hvb hlb⟩

/-- **The pending carry of a write step** (the write case of the former row
    `Env.ProgressOpen.walkStepQ_m41w3`): the step's raise (`Value.RaiseWrap`, any leaf, any chain)
    rewrites the fold anchor with the same header and type arguments; its borrows correspond
    (`Value.RaiseWrap.mbCorr`), its visible borrows stay in place (`Value.RaiseWrap.visBack_m183A`),
    no mutable loan appears off its leaf (`Value.RaiseWrap.loanBack_m183A`). -/
theorem Env.PostWalkStepW.walkStepQ_m183A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω) (h : Env.PostWalkStepW D Δ Γ Tr Ω Ω')
    {L Φ : Nat → Finset Lifetime} (hTr : ∀ d a, a ∈ L d → a ∉ Φ d → Tr d a) {Ω₀ : Env}
    {Pd : Nat → Path → Prop} (hLI : Env.PendingLandedInv_m41w3 Ω₀ Ω Pd) :
    ∃ Pd' : Nat → Path → Prop,
      Call.Env.KillStepsCarryQ D Δ L Φ Γ Ω Γ Ω' Pd Pd' ∧ Env.PendingLandedInv_m41w3 Ω₀ Ω' Pd' := by
  obtain ⟨-, -, -, -, hh, ha, -⟩ := Env.PostWalkStep.carry hinv hfks (.inl h)
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', ηs, ζ, φ, P, c, lf, hget, -, hrK, hrw,
    hcr, -, -, -, -, -, -, hwK, rfl, -⟩ := h
  exact Env.walkStepQ_anchor_m183A hget hrK hwK hrw.mbCorr hrw.visBack_m183A hrw.loanBack_m183A
    hcr (Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha])).symm hTr hLI

/-- **The anchor rewrite of a gated DEAD-RIGHT-F step** (round m191A, factored out of
    `Env.PostWalkStepDRG.walkStepQ_m183A`): the dead borrow `DMB(…, some C)` is written over the
    borrow `C` (its only child, at `bot`), so the rewrite's borrows correspond and stay in place
    off the leaf as for a raise, and no mutable loan appears off the leaf; the crossing fact is
    the gate's (`Env.DrStepGated_m20w3`; round m391A, R-G: the gate's conclusion IS the crossing
    fact, as in `Env.FoldDeadRightAt.carry_m17w3`). Round m294A: at the widened selection of the gate
    (`Env.WalkGate ∨ Env.DrMemberSel_m294A`); `Env.PostWalkStepDRG.anchor_m191A` is its
    restriction to `Env.WalkGate`. -/
theorem Env.PostWalkStepDRG.anchorM_m294A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (h : Env.PostWalkStepDRG D Δ Γ Tr Ω Ω') :
    ∃ (i : Nat) (x : String) (root out : Value) (Q Pf : PathElems) (T : String) (n : Nat)
      (hd : Option AdtHeader) (τs : List BC.Ty) (vs vs' : List Value) (ηs : List Lifetime)
      (ζ : Option Lifetime) (φ : Bool),
      Ω.bindings[i]? = some (.named x, root) ∧
      Read root Q (.adt T n false hd τs vs ηs ζ φ) ∧
      Write root Q (.adt T n false hd τs vs' ηs ζ φ) out ∧
      Value.MbCorr (.adt T n false hd τs vs ηs ζ φ) (.adt T n false hd τs vs' ηs ζ φ) Pf ∧
      Value.VisBack_m183A (.adt T n false hd τs vs ηs ζ φ) (.adt T n false hd τs vs' ηs ζ φ) Pf ∧
      Value.LoanBack_m183A (.adt T n false hd τs vs ηs ζ φ) (.adt T n false hd τs vs' ηs ζ φ) Pf ∧
      Value.WalkCrossTracked D Δ (Env.hctx Γ Ω)
        (fun α₀ α => Env.WalkGate D Γ Tr Ω i root Q α₀ α ∨ Env.DrMemberSel_m294A Γ Ω i α₀ α)
        (.adt T n false hd τs vs ηs ζ φ) (.adt T n false hd τs vs' ηs ζ φ) Pf ∧
      Ω' = Ω.update i out := by
  obtain ⟨i, hfd, hG⟩ := h
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w,
    β, τ'_p, τ'_c, hget, -, hrK, hwK, hP, hrN, hwP, -, -, -, -, -, rfl⟩ := hfd
  have hcr : Value.WalkCrossTracked D Δ (Env.hctx Γ Ω)
      (fun α₀ α => Env.WalkGate D Γ Tr Ω i root Q α₀ α ∨ Env.DrMemberSel_m294A Γ Ω i α₀ α)
      (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) (.field k :: P) := by
    intro P₁f P₂ ℓ' α₀' α' τ₀' τ' w₁ w₂ hPf hr₁ hr₂ hsel G hle hold
    cases P₁f with
    | nil => simp at hPf
    | cons e P₁ =>
        simp only [List.cons_append, List.cons.injEq] at hPf
        obtain ⟨rfl, hPf⟩ := hPf
        obtain ⟨c₁, hc₁, hr₁'⟩ := Read.cons_iff.mp hr₁
        obtain ⟨c₂, hc₂, hr₂'⟩ := Read.cons_iff.mp hr₂
        have hk₂ : k < (vs.set k f').length := by simpa using hk
        simp only [Value.childAt, List.getElem?_eq_getElem hk, Option.some.injEq] at hc₁
        simp only [Value.childAt, List.getElem?_eq_getElem hk₂, List.getElem_set_self,
          Option.some.injEq] at hc₂
        subst hc₁ hc₂
        exact hG x root out Q T n αs θ₀ τs vs ηs φ k hk P f' _ _ hget hrK hwK rfl hrN hwP hP P₁
          P₂ ℓ' α₀' α' τ₀' τ' w₁ w₂ hPf hr₁' hr₂' hsel G hle hold
  have hch : ∀ e' d, (Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).childAt e' = some d → e' = .bot := by
    intro e' d hd
    cases e' with
    | bot => rfl
    | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hd
  have hmb : ∀ ℓ₁ α₁ α₂ τ₁ τ₂ w₁, Value.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c
      (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) ≠ .mutBorrow ℓ₁ α₁ α₂ τ₁ τ₂ w₁ :=
    fun _ _ _ _ _ _ h => by cases h
  exact ⟨i, x, root, out, Q, .field k :: P, T, n, some (αs, θ₀), τs, vs, vs.set k f', ηs, none, φ,
    hget, hrK, hwK,
    Value.MbCorr.raiseField hk (Value.MbCorr.write hwP hrN
      (Value.MbCorr.leaf (by simp [Value.childAt]) hch hmb) (List.append_nil _).symm),
    Value.VisBack_m183A.raiseField hk (Value.VisBack_m183A.write hwP hrN
      (Value.VisBack_m183A.leaf hmb (fun _ _ h => by simp [Value.VisibleAlong] at h)
        (fun _ _ h => by simp [Value.VisibleAlongUpToFolded] at h)
        (fun _ _ _ _ _ _ _ _ h => by cases h))
      hmb (fun _ _ h => by simp [Value.VisibleAlong] at h) (List.append_nil _).symm),
    Value.LoanBack_m183A.raiseField hk (Value.LoanBack_m183A.write hwP hrN
      (Value.LoanBack_m183A.leaf _ _) (List.append_nil _).symm),
    hcr, rfl⟩

/-- **The anchor rewrite of a gated DEAD-RIGHT-F step** (round m191A), the crossing fact at
    `Env.WalkGate` (the restriction of `Env.PostWalkStepDRG.anchorM_m294A`). -/
theorem Env.PostWalkStepDRG.anchor_m191A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (h : Env.PostWalkStepDRG D Δ Γ Tr Ω Ω') :
    ∃ (i : Nat) (x : String) (root out : Value) (Q Pf : PathElems) (T : String) (n : Nat)
      (hd : Option AdtHeader) (τs : List BC.Ty) (vs vs' : List Value) (ηs : List Lifetime)
      (ζ : Option Lifetime) (φ : Bool),
      Ω.bindings[i]? = some (.named x, root) ∧
      Read root Q (.adt T n false hd τs vs ηs ζ φ) ∧
      Write root Q (.adt T n false hd τs vs' ηs ζ φ) out ∧
      Value.MbCorr (.adt T n false hd τs vs ηs ζ φ) (.adt T n false hd τs vs' ηs ζ φ) Pf ∧
      Value.VisBack_m183A (.adt T n false hd τs vs ηs ζ φ) (.adt T n false hd τs vs' ηs ζ φ) Pf ∧
      Value.LoanBack_m183A (.adt T n false hd τs vs ηs ζ φ) (.adt T n false hd τs vs' ηs ζ φ) Pf ∧
      Value.WalkCrossTracked D Δ (Env.hctx Γ Ω) (Env.WalkGate D Γ Tr Ω i root Q)
        (.adt T n false hd τs vs ηs ζ φ) (.adt T n false hd τs vs' ηs ζ φ) Pf ∧
      Ω' = Ω.update i out := by
  obtain ⟨i, x, root, out, Q, Pf, T, n, hd, τs, vs, vs', ηs, ζ, φ, hget, hrK, hwK, hmc, hvb, hlb,
    hcr, hΩ⟩ := h.anchorM_m294A
  exact ⟨i, x, root, out, Q, Pf, T, n, hd, τs, vs, vs', ηs, ζ, φ, hget, hrK, hwK, hmc, hvb, hlb,
    hcr.mono_sel fun _ _ h => .inl h, hΩ⟩

/-- **The pending carry of a gated DEAD-RIGHT-F step** (the DEAD-RIGHT-F case of the former row
    `Env.ProgressOpen.walkStepQ_m41w3`): the step's anchor rewrite
    (`Env.PostWalkStepDRG.anchor_m191A`) through `Env.walkStepQ_anchor_m183A`. -/
theorem Env.PostWalkStepDRG.walkStepQ_m183A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω) (h : Env.PostWalkStepDRG D Δ Γ Tr Ω Ω')
    {L Φ : Nat → Finset Lifetime} (hTr : ∀ d a, a ∈ L d → a ∉ Φ d → Tr d a) {Ω₀ : Env}
    {Pd : Nat → Path → Prop} (hLI : Env.PendingLandedInv_m41w3 Ω₀ Ω Pd) :
    ∃ Pd' : Nat → Path → Prop,
      Call.Env.KillStepsCarryQ D Δ L Φ Γ Ω Γ Ω' Pd Pd' ∧ Env.PendingLandedInv_m41w3 Ω₀ Ω' Pd' := by
  obtain ⟨-, -, -, -, hh, ha, -⟩ := Env.PostWalkStep.carry hinv hfks (.inr (.inl h))
  obtain ⟨i, x, root, out, Q, Pf, T, n, hd, τs, vs, vs', ηs, ζ, φ, hget, hrK, hwK, hmc, hvb, hlb,
    hcr, rfl⟩ := h.anchor_m191A
  exact Env.walkStepQ_anchor_m183A hget hrK hwK hmc hvb hlb hcr
    (Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha])).symm hTr hLI

/-- **The pending carry of a current-frame root rewrite** (round m332A for AW; factored out in
    round m391A for RAISE-DR): the pending positions are kept; the step rewrites a current-frame
    root keeping its BC view, so the kill-steps (outside the current frame at every depth) by
    `Call.Env.KillStepsCarryQ.one_write` at the root (no pending subject below a current-frame
    root), and the landing invariant at the outer positions, which the step does not touch
    (`houtside`; deeper frames unchanged). -/
theorem Env.walkStepQ_curRoot_m391A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hof : Ω'.outFrames = Ω.outFrames)
    (hroot : ∃ (i : Nat) (x : String) (root out : Value), Ω.bindings[i]? = some (.named x, root) ∧
      i < Ω.curFrame.bindings.length ∧ out.toBC = root.toBC ∧ Ω' = Ω.update i out)
    (houtside : ∀ {q : Path}, Ω'.OutsideCurFrame q →
      Ω.OutsideCurFrame q ∧ (∀ v, EnvRead Ω' q v ↔ EnvRead Ω q v) ∧
        (Ω'.VisiblePath q ↔ Ω.VisiblePath q) ∧
        (∀ a, Ω'.InsideFoldedHiding q a ↔ Ω.InsideFoldedHiding q a) ∧
        (∀ a, Ω'.InsideFoldedNotHiding q a ↔ Ω.InsideFoldedNotHiding q a) ∧
        Ω'.bindings[q.pos]? = Ω.bindings[q.pos]?)
    (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors) {L Φ : Nat → Finset Lifetime} {Ω₀ : Env}
    {Pd : Nat → Path → Prop} (hLI : Env.PendingLandedInv_m41w3 Ω₀ Ω Pd) :
    Call.Env.KillStepsCarryQ D Δ L Φ Γ Ω Γ Ω' Pd Pd ∧ Env.PendingLandedInv_m41w3 Ω₀ Ω' Pd := by
  have hit : ∀ k, Env.outFrames^[k + 1] Ω' = Env.outFrames^[k + 1] Ω := fun k => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hof]
  obtain ⟨i, x, root, out, hget, hi, hto, rfl⟩ := hroot
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hr : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hw : EnvWrite Ω ⟨i, []⟩ out (Ω.update i out) := .base hl (.base rfl rfl) rfl
  have hoff : ∀ k, Call.Env.outOffset k (Ω.update i out) = Call.Env.outOffset k Ω :=
    Call.EnvWrite.outOffset_eq hw
  refine ⟨Call.Env.KillStepsCarryQ.one_write (hvw := .inr hto) hr hw
    (fun _ => by rw [hto]; exact BC.Subtype.refl' _)
    (Env.hctx_congr (fun a => by rw [hh]) (fun q => by rw [ha])).symm (fun _ _ h => h) ?_, ?_⟩
  · intro k F _ _ π' hp _
    cases k with
    | zero =>
        intro S ℓ α₀ α τ_p_0 τ_p w _ _ hout
        exfalso
        simp only [Function.iterate_zero, id] at hout
        unfold Env.OutsideCurFrame at hout
        rw [Env.curFrame_bindings_length_update] at hout
        have hp' : π'.pos = i := by simpa [Call.Env.outOffset] using hp
        simp only [Path.append_pos] at hout
        omega
    | succ k =>
        exfalso
        have hle : Ω.curFrame.bindings.length ≤ Call.Env.outOffset (k + 1) Ω :=
          show _ ≤ Ω.curFrame.bindings.length + _ from Nat.le_add_right _ _
        simp only at hp
        omega
  · intro k q ℓ α₀ a τ_p_0 τ_p w hPd hout hx
    cases k with
    | zero =>
        simp only [Function.iterate_zero, id] at hout hx ⊢
        obtain ⟨hout₀, hrd, -, -, hifnh, hb⟩ := houtside hout
        rcases hLI 0 q ℓ α₀ a τ_p_0 τ_p w hPd hout₀ ((hrd _).mp hx) with hn |
          ⟨P, S, α₁, hqe, hslot⟩
        · exact .inl fun hi => hn ((hifnh α₀).mp hi)
        · refine .inr ⟨P, S, α₁, hqe, ?_⟩
          rw [hoff]
          obtain ⟨h₀, x', r₀, r, P₀, hb₀, hb₁, hs, he, hn⟩ := hslot
          refine ⟨h₀, x', r₀, r, P₀, hb₀, ?_, hs, he, hn⟩
          simp only [Call.Env.outOffset, Nat.zero_add] at hb₁ ⊢
          rw [hb]
          exact hb₁
    | succ k =>
        rw [hit k] at hout hx
        rcases hLI (k + 1) q ℓ α₀ a τ_p_0 τ_p w hPd hout hx with hn | ⟨P, S, α₁, hqe, hslot⟩
        · left
          rw [hit k]
          exact hn
        · refine .inr ⟨P, S, α₁, hqe, ?_⟩
          have hbj : (Ω.update i out).bindings[Call.Env.outOffset (k + 1) (Ω.update i out) +
              q.pos]? = Ω.bindings[Call.Env.outOffset (k + 1) Ω + q.pos]? := by
            rw [← Env.iterate_outFrames_getElem?, ← Env.iterate_outFrames_getElem?, hit k]
          obtain ⟨h₀, x', r₀, r, P₀, hb₀, hb₁, hs, he, hn⟩ := hslot
          refine ⟨by rw [hoff]; exact h₀, x', r₀, r, P₀, by rw [hoff]; exact hb₀, ?_, hs, he, hn⟩
          rw [hbj]
          exact hb₁

/-- **The pending carry of an AWc step** (round m332A; round m423B: AWc): `Env.walkStepQ_curRoot_m391A` with
    `Env.PostWalkStepAWc_m419I.rootData` and `.outside_m332A`. -/
theorem Env.PostWalkStepAWc_m419I.walkStepQ_m332A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.PostWalkStepAWc_m419I D Δ Γ Ω Ω') (hh : Ω'.hidden = Ω.hidden)
    (ha : Ω'.anchors = Ω.anchors) {L Φ : Nat → Finset Lifetime} {Ω₀ : Env}
    {Pd : Nat → Path → Prop} (hLI : Env.PendingLandedInv_m41w3 Ω₀ Ω Pd) :
    Call.Env.KillStepsCarryQ D Δ L Φ Γ Ω Γ Ω' Pd Pd ∧ Env.PendingLandedInv_m41w3 Ω₀ Ω' Pd :=
  Env.walkStepQ_curRoot_m391A h.outFrames_eq h.rootData h.outside_m332A hh ha hLI

/-- **The pending carry of a RAISE-DR step** (round m391A): `Env.walkStepQ_curRoot_m391A` with
    `Env.PostWalkStepRD_m385I.rootData` and `.outside`. -/
theorem Env.PostWalkStepRD_m385I.walkStepQ_m391A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (h : Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω')
    (hh : Ω'.hidden = Ω.hidden) (ha : Ω'.anchors = Ω.anchors) {L Φ : Nat → Finset Lifetime}
    {Ω₀ : Env} {Pd : Nat → Path → Prop} (hLI : Env.PendingLandedInv_m41w3 Ω₀ Ω Pd) :
    Call.Env.KillStepsCarryQ D Δ L Φ Γ Ω Γ Ω' Pd Pd ∧ Env.PendingLandedInv_m41w3 Ω₀ Ω' Pd :=
  Env.walkStepQ_curRoot_m391A h.outFrames_eq h.rootData h.outside hh ha hLI

/-- **The pending carry of a walk step** (round m183A: the row `Env.ProgressOpen.walkStepQ_m41w3`
    is deleted): the write step by `Env.PostWalkStepW.walkStepQ_m183A`, the gated DEAD-RIGHT-F step
    by `Env.PostWalkStepDRG.walkStepQ_m183A`, the ARL-LIFT step by
    `Env.PostWalkStepAL_m140D.walkStepQ_m163B`, the AWc step (round m332A; m423B) by
    `Env.PostWalkStepAWc_m419I.walkStepQ_m332A`, the RAISE-DR step (round m391A) by
    `Env.PostWalkStepRD_m385I.walkStepQ_m391A`. -/
theorem Env.PostWalkStep.walkStepQ_m163B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω) (h : Env.PostWalkStep D Δ Γ Tr Ω Ω')
    {L Φ : Nat → Finset Lifetime} (hTr : ∀ d a, a ∈ L d → a ∉ Φ d → Tr d a) {Ω₀ : Env}
    {Pd : Nat → Path → Prop} (hLI : Env.PendingLandedInv_m41w3 Ω₀ Ω Pd) :
    ∃ Pd' : Nat → Path → Prop,
      Call.Env.KillStepsCarryQ D Δ L Φ Γ Ω Γ Ω' Pd Pd' ∧ Env.PendingLandedInv_m41w3 Ω₀ Ω' Pd' := by
  rcases h with h | h | h | h | h | h | h
  · exact h.walkStepQ_m183A hinv hfks hTr hLI
  · exact h.walkStepQ_m183A hinv hfks hTr hLI
  · exact h.walkStepQ_m163B hinv hfks hTr hLI
  · obtain ⟨-, -, -, -, hh, ha, -⟩ := h.carry hinv hfks
    exact ⟨Pd, h.walkStepQ_m332A hh ha hLI⟩
  · obtain ⟨-, -, -, -, hh, ha, -⟩ := h.carry hinv hfks
    exact ⟨Pd, h.walkStepQ_m391A hh ha hLI⟩
  · /- round m605B: FF-NORM, a current-frame root update keeping its BC view -/
    obtain ⟨-, -, -, -, hh, ha, -⟩ := h.carry hinv hfks
    exact ⟨Pd, Env.walkStepQ_curRoot_m391A h.outFrames_eq h.rootData h.outside hh ha hLI⟩
  · /- round m620A: RC-W, a current-frame root update keeping its BC view -/
    obtain ⟨-, -, -, -, hh, ha, -⟩ := h.carry
    exact ⟨Pd, Env.walkStepQ_curRoot_m391A h.outFrames_eq h.rootData h.outside hh ha hLI⟩

end BorrowCheck.LLBCA

end
