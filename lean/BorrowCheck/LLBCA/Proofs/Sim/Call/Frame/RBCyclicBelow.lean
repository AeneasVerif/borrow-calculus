module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.ContainerCover
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerKillStepsH
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.InsideFolded
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDWrite

@[expose] public section

/-! # The subjects below a ReservedBorrow-Cyclic write (proof layer)

Round 54 (`reports/bc3-w1-r54.md`, slice (b) of `Env.ResidualLiveOpen.belowWrite`,
`reports/bc3-inv-mbkeep.md` §2.3): ReservedBorrow-Cyclic rewrites a reserved loan `RL` at `π_l`
into a cyclic reserved loan (under an activated reserved loan or a fake loan), whose content is
the loan's content with one reserved borrow converted. Below the cyclic loan no position is visible
(up to folded values), so no subject is in a folded value not hiding its initial lifetime: the
live-viewed subjects owe nothing. A dead-viewed subject is the source's subject with a BC-equal
content; when the source loan is `RL(false)`, nothing is visible below it either, so the subject
was invisible and header-less at the source, and its form is the source's stored clause. -/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- Proof-only: **no position is visible through `x`** (up to folded values or not), and `x` is
    no folded ADT value. -/
def Value.OpaqueRB (x : Value) : Prop :=
  (∀ e Y, ¬ x.VisibleAlong (e :: Y)) ∧ (∀ e Y, ¬ x.VisibleAlongUpToFolded (e :: Y)) ∧
    ∀ T n αs τs vs ηs ζ φ, x ≠ .adt T n false αs τs vs ηs ζ φ

theorem Value.opaqueRB_cyclicResLoan {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β₀ β : Lifetime} {τ_f : BC.Value} {τs : List BC.Value} {v : Value} :
    (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v).OpaqueRB :=
  ⟨fun _ _ h => by simp [Value.VisibleAlong] at h,
    fun _ _ h => by simp [Value.VisibleAlongUpToFolded] at h, fun _ _ _ _ _ _ _ _ h => by cases h⟩

theorem Value.opaqueRB_activatedResLoan {α : Option Lifetime} {τ_p τ_c : BC.Value}
    {β : Option Lifetime} {τ_f : BC.Value} {v : Value} :
    (Value.activatedResLoan α τ_p τ_c β τ_f v).OpaqueRB :=
  ⟨fun _ _ h => by simp [Value.VisibleAlong] at h,
    fun _ _ h => by simp [Value.VisibleAlongUpToFolded] at h, fun _ _ _ _ _ _ _ _ h => by cases h⟩

theorem Value.opaqueRB_resLoan_false {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {v : Value} {vis : Bool} {β₀ : Lifetime} {β : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value} :
    (Value.resLoan false ℓ α₀ α τ_p v vis β₀ β τ_f τs).OpaqueRB :=
  ⟨fun _ _ h => by simp [Value.VisibleAlong] at h,
    fun _ _ h => by simp [Value.VisibleAlongUpToFolded] at h, fun _ _ _ _ _ _ _ _ h => by cases h⟩

/-- Nothing below an opaque node is visible along a path through it. -/
theorem Value.OpaqueRB.not_visibleAlong {root x : Value} {A : PathElems} (hr : Read root A x)
    (hx : x.OpaqueRB) (e : PathElem) (Y : PathElems) : ¬ root.VisibleAlong (A ++ e :: Y) :=
  fun h => hx.1 e Y (Value.visibleAlong_append_read h hr)

theorem Value.OpaqueRB.not_visibleAlongUpToFolded {root x : Value} {A : PathElems}
    (hr : Read root A x) (hx : x.OpaqueRB) (e : PathElem) (Y : PathElems) :
    ¬ root.VisibleAlongUpToFolded (A ++ e :: Y) :=
  fun h => hx.2.1 e Y ((Read.visibleAlongUpToFolded_append hr _).mp h).2

/-- **No folded value, visible up to folded values, sees a position through an opaque node**: the
    shape of `Env.InsideFoldedNotHiding` and of the folded BC headers. -/
theorem Value.OpaqueRB.not_foldedSees {root x : Value} {A : PathElems} (hr : Read root A x)
    (hx : x.OpaqueRB) {e : PathElem} {Y Pf S : PathElems} {k : Nat} {T : String} {n : Nat}
    {αs : Option AdtHeader} {τs : List BC.Value} {υs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {υ : Value} (hP : A ++ e :: Y = Pf ++ .field k :: S)
    (hvf : root.VisibleAlongUpToFolded Pf) (hrf : Read root Pf (.adt T n false αs τs υs ηs ζ φ))
    (hυ : υs[k]? = some υ) (hvs : υ.VisibleAlong S) : False := by
  rcases List.append_eq_append_iff.mp hP with ⟨a', hPf, he⟩ | ⟨c', hA, hd⟩
  · cases a' with
    | nil =>
        rw [List.append_nil] at hPf
        subst hPf
        exact hx.2.2 _ _ _ _ _ _ _ _ (Read.det hr hrf)
    | cons e' a'' =>
        subst hPf
        exact hx.not_visibleAlongUpToFolded hr e' a'' hvf
  · cases c' with
    | nil =>
        rw [List.append_nil] at hA
        subst hA
        exact hx.2.2 _ _ _ _ _ _ _ _ (Read.det hr hrf)
    | cons e₁ c'' =>
        simp only [List.cons_append, List.cons.injEq] at hd
        obtain ⟨rfl, rfl⟩ := hd
        subst hA
        obtain ⟨m, hm, hmc⟩ := Read.split hr
        obtain rfl := Read.det hm hrf
        obtain ⟨u, hu, hux⟩ := Read.cons_iff.mp hmc
        simp only [Value.childAt, hυ, Option.some.injEq] at hu
        subst hu
        exact hx.not_visibleAlong hux e Y hvs

/-- **No subject below an opaque node is in a folded value not hiding its initial lifetime.** -/
theorem Env.OpaqueRB.not_insideFoldedNotHiding {E : Env} {p : Nat} {A : PathElems} {x : Value}
    (hr : EnvRead E ⟨p, A⟩ x) (hx : x.OpaqueRB) (e : PathElem) (Y : PathElems) (β : Lifetime) :
    ¬ E.InsideFoldedNotHiding ⟨p, A ++ e :: Y⟩ β := by
  rintro ⟨π_f, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hproj, ⟨y, v, hb, hvf⟩, hrf, -, hυ, hvs⟩
  obtain ⟨b₀, root, hb₀, hrr⟩ := EnvRead.iff_bindings.mp hr
  obtain ⟨b₁, v₁, hb₁, hrf'⟩ := EnvRead.iff_bindings.mp hrf
  simp only at hpos hproj hb₀ hrr
  rw [hpos] at hb hb₁
  rw [hb₀, Option.some.injEq] at hb hb₁
  obtain ⟨-, rfl⟩ := Prod.mk.inj hb
  obtain ⟨-, rfl⟩ := Prod.mk.inj hb₁
  exact hx.not_foldedSees hrr hproj hvf hrf' hυ hvs

/-- **No position below an opaque node has a BC header.** -/
theorem Env.OpaqueRB.bcHeaderless {E : Env} {p : Nat} {A : PathElems} {x : Value}
    (hr : EnvRead E ⟨p, A⟩ x) (hx : x.OpaqueRB) (e : PathElem) (Y : PathElems) :
    E.BCHeaderless D ⟨p, A ++ e :: Y⟩ := by
  intro β P C h
  obtain ⟨b₀, root, hb₀, hrr⟩ := EnvRead.iff_bindings.mp hr
  simp only at hb₀ hrr
  cases h with
  | visible hvis _ _ =>
      obtain ⟨b, v, hb, hv⟩ := hvis
      simp only at hb hv
      rw [hb₀, Option.some.injEq] at hb
      obtain ⟨-, rfl⟩ := Prod.mk.inj hb
      exact hx.not_visibleAlong hrr e Y hv
  | @folded π_f k R T n αs θ₀ τs vs ηs φ v T_d τf hpos hproj hvf hrf hv hvR _ _ _ =>
      obtain ⟨b, v', hb, hvf'⟩ := hvf
      obtain ⟨b₁, v₁, hb₁, hrf'⟩ := EnvRead.iff_bindings.mp hrf
      simp only at hpos hproj
      rw [← hpos] at hb hb₁
      rw [hb₀, Option.some.injEq] at hb hb₁
      obtain ⟨-, rfl⟩ := Prod.mk.inj hb
      obtain ⟨-, rfl⟩ := Prod.mk.inj hb₁
      exact hx.not_foldedSees hrr hproj hvf' hrf' hv hvR

/-! ### The nodes ReservedBorrow-Cyclic writes -/

/-- A mutable borrow read in a node with a single `loan` child is read in that child. -/
theorem Value.mb_below_loanChild {u c : Value} (hc : u.childAt .loan = some c)
    (hno : ∀ e, e ≠ .loan → u.childAt e = none)
    (hu : ∀ ℓ α₀ α τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) {S : PathElems} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {w : Value}
    (h : Read u S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    ∃ T, S = .loan :: T ∧ Read c T (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
  cases S with
  | nil => exact absurd (Read.det h (.base rfl rfl)).symm (hu ℓ α₀ α τ_p_0 τ_p w)
  | cons e T =>
      obtain ⟨c', hc', hcT⟩ := Read.cons_iff.mp h
      by_cases he : e = .loan
      · subst he
        rw [hc, Option.some.injEq] at hc'
        subst hc'
        exact ⟨T, rfl, hcT⟩
      · rw [hno e he] at hc'
        cases hc'

/-- The cyclic loan of ReservedBorrow-Cyclic, possibly under a fake loan: its mutable borrows
    lie below it. -/
theorem Value.cycInner_subjects {b : Bool} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β₀ β : Lifetime} {τ_f : BC.Value} {τs : List BC.Value} {v : Value} {S : PathElems}
    {ℓ' : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {w : Value}
    (h : Read (if b = true then Value.fakeMutLoan none (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v)
      else .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v) S (.mutBorrow ℓ' α₀ α τ_p_0 τ_p w)) :
    ∃ T, S = (if b = true then [.loan] else []) ++ .loan :: T := by
  have hcrl : ∀ {S'}, Read (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v) S'
      (.mutBorrow ℓ' α₀ α τ_p_0 τ_p w) → ∃ T, S' = .loan :: T := fun h' => by
    obtain ⟨T, rfl, -⟩ := Value.mb_below_loanChild (u := .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v)
      rfl (fun e he => by cases e with
        | loan => exact absurd rfl he
        | var | deref | cycle | bot | field | ifThenElse => rfl)
      (fun _ _ _ _ _ _ h => by cases h) h'
    exact ⟨T, rfl⟩
  cases b with
  | true =>
      simp only [if_true] at h ⊢
      obtain ⟨S', rfl, hS'⟩ := Value.mb_below_loanChild
        (u := .fakeMutLoan none (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v)) rfl
        (fun e he => by cases e with
          | loan => exact absurd rfl he
          | var | deref | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ h => by cases h) h
      obtain ⟨T, rfl⟩ := hcrl hS'
      exact ⟨T, rfl⟩
  | false =>
      simp only [Bool.false_eq_true, if_false, List.nil_append] at h ⊢
      exact hcrl h

theorem Value.cycInner_read {b : Bool} {c : Value} :
    Read (if b = true then Value.fakeMutLoan none c else c)
      (if b = true then [.loan] else []) c := by
  cases b with
  | true => exact Read.cons_iff.mpr ⟨c, rfl, .base rfl rfl⟩
  | false => exact .base rfl rfl

/-- The converted reserved borrow holds no mutable borrow. -/
theorem Value.rbConv_noMB {res_b : Bool} {α_b : Lifetime} {τ_p_b : BC.Value}
    {τ_s_b : List BC.Value} {β_b : Option Lifetime} {τ_f_b_0 τ_f_b : BC.Value} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ : Lifetime} (U : PathElems) (ℓ' : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Value) (w : Value) :
    ¬ Read (if res_b = true then
        .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b)
      else .cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b) U
      (.mutBorrow ℓ' α₀ α τ_p_0 τ_p w) := by
  have hcrb : ∀ U', ¬ Read (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b) U'
      (.mutBorrow ℓ' α₀ α τ_p_0 τ_p w) := fun U' h => by
    cases U' with
    | nil => cases Read.det h (.base rfl rfl)
    | cons e U'' =>
        obtain ⟨c, hc, -⟩ := Read.cons_iff.mp h
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  cases res_b with
  | true =>
      simp only [if_true]
      intro h
      cases U with
      | nil => cases Read.det h (.base rfl rfl)
      | cons e U' =>
          obtain ⟨c, hc, hcU⟩ := Read.cons_iff.mp h
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact hcrb U' hcU
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | false =>
      simp only [Bool.false_eq_true, if_false]
      exact hcrb U

/-- The converted reserved borrow has the reserved borrow's BC view. -/
theorem Value.rbConv_toBC {res_b : Bool} {α₀ α_b : Lifetime} {τ_p_b : BC.Value}
    {τ_s_b : List BC.Value} {β₀ : Lifetime} {β_b : Option Lifetime} {τ_f_b_0 τ_f_b : BC.Value}
    {ℓ : LoanId} {Α_c : BC.LftSet} :
    (if res_b = true then
        Value.activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b)
      else .cyclicResBorrow ℓ Α_c β₀ β_b τ_f_b_0 τ_f_b τ_p_b τ_s_b).toBC =
      (Value.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b).toBC := by
  cases res_b with
  | true =>
      simp only [if_true, Value.toBC]
      rfl
  | false => simp only [Bool.false_eq_true, if_false, Value.toBC]

/-- Proof-only: **the shape of a ReservedBorrow-Cyclic write** at `π'`, frame by frame: the source
    reserved loan `rl` at `π'` with content `v_c`; the written node `nv`, whose only mutable borrows
    lie below the cyclic loan `c` at `Lc`, with content `v'_c`; `v'_c` is `v_c` with the reserved
    borrow `y` at `Pi_b` replaced by a BC-equal node `x` holding no mutable borrow. -/
structure Env.RBCyclicShape (E E' : Env) (π' : Path) (rl nv c v_c v'_c x y : Value)
    (Lc Pi_b : PathElems) : Prop where
  src : EnvRead E π' rl
  srcChild : rl.childAt .loan = some v_c
  write : EnvWrite E π' nv E'
  cyc : Read nv Lc c
  cycOpaque : c.OpaqueRB
  cycChild : c.childAt .loan = some v'_c
  subjects : ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p_0 τ_p : BC.Value) (w : Value), Read nv S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    ∃ T, S = Lc ++ .loan :: T
  conv : Write v_c Pi_b x v'_c
  convRead : Read v_c Pi_b y
  convBC : x.toBC = y.toBC
  convNoMB : ∀ (U : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p_0 τ_p : BC.Value) (w : Value), ¬ Read x U (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)

/-- **A subject below a ReservedBorrow-Cyclic write is the source's**, below the reserved loan,
    with a BC-equal content. -/
theorem Env.RBCyclicShape.back {E E' : Env} {π' : Path} {rl nv c v_c v'_c x y : Value}
    {Lc Pi_b : PathElems} (h : Env.RBCyclicShape E E' π' rl nv c v_c v'_c x y Lc Pi_b)
    {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value}
    {w : Value} (hS : EnvRead E' (π' ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    ∃ T w₀, S = Lc ++ .loan :: T ∧
      EnvRead E ⟨π'.pos, π'.projs ++ .loan :: T⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) ∧
      w.toBC = w₀.toBC := by
  obtain ⟨v₁, hv₁, hSr⟩ := EnvRead.split (π₀ := π'.projs) (π₁ := S) hS
  obtain rfl := EnvRead.det hv₁ h.write.read_written
  obtain ⟨T, rfl⟩ := h.subjects S ℓ α₀ α τ_p_0 τ_p w hSr
  obtain ⟨c', hc', hcT⟩ := Read.split hSr
  obtain rfl := Read.det hc' h.cyc
  obtain ⟨u, hu, huT⟩ := Read.cons_iff.mp hcT
  rw [h.cycChild, Option.some.injEq] at hu
  subst hu
  have hsrc : ∀ {w₀ : Value}, Read v_c T (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) →
      EnvRead E ⟨π'.pos, π'.projs ++ .loan :: T⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) :=
    fun hr => EnvRead.append h.src (Read.cons_iff.mpr ⟨v_c, h.srcChild, hr⟩)
  rcases Write.read_cases h.conv huT with ⟨-, hr₀⟩ | ⟨U, rfl, hU⟩ |
      ⟨U, hPU, hne, old, hold, hwo⟩
  · exact ⟨T, w, rfl, hsrc hr₀, rfl⟩
  · exact absurd hU (h.convNoMB U ℓ α₀ α τ_p_0 τ_p w)
  · have hy : Read old U y := by
      have h' := h.convRead
      rw [hPU] at h'
      obtain ⟨o, ho, hoU⟩ := Read.split h'
      obtain rfl := Read.det ho hold
      exact hoU
    obtain ⟨w₀, rfl⟩ := Write.mutBorrow_fwd_tuD (Write.reverse_tuD hwo hy) hne
    have hbc := Write.toBC_congr hwo hy h.convBC
    simp only [Value.toBC, BC.Value.mutBorrow.injEq] at hbc
    exact ⟨T, w₀, rfl, hsrc hold, hbc.2.2⟩

namespace Call

/-- **The live forms below a ReservedBorrow-Cyclic write**, the dead-viewed subjects given
    (`hdead`): a live-viewed subject is in no folded value not hiding its initial lifetime. -/
theorem Env.ContainerLive.rbCyclicDead_tuD {Ξ : BC.LftCtx} {F : Finset Lifetime} {X : List Lifetime}
    {E E' : Env} {π' : Path} {rl nv c v_c v'_c x y : Value} {Lc Pi_b : PathElems}
    (h : Env.RBCyclicShape E E' π' rl nv c v_c v'_c x y Lc Pi_b)
    (hdead : ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Value) (w : Value),
      EnvRead E' (π' ++ S) (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) → ¬ E'.VisiblePath (π' ++ S) →
      E'.OutsideCurFrame (π' ++ S) → α₀ ∈ F → HasType D Δ (Ξ.thaw.extend X []) ∅ w τ_p) :
    Env.ContainerLive D Δ Ξ F X (fun _ => False) E' π' := by
  intro S ℓ α₀ α τ_p_0 τ_p w hx hnv hout hF _ _ hIF
  cases α with
  | some a =>
      obtain ⟨T, w₀, rfl, -, -⟩ := h.back hx
      rcases hIF with hIF | hIF
      · cases hIF
      · have hc : EnvRead E' ⟨π'.pos, π'.projs ++ Lc⟩ c :=
          EnvRead.append h.write.read_written h.cyc
        have hp : π' ++ (Lc ++ .loan :: T) = ⟨π'.pos, (π'.projs ++ Lc) ++ .loan :: T⟩ := by
          show (⟨π'.pos, π'.projs ++ (Lc ++ .loan :: T)⟩ : Path) = _
          rw [List.append_assoc]
        rw [hp] at hIF
        exact absurd hIF (Env.OpaqueRB.not_insideFoldedNotHiding hc h.cycOpaque .loan T α₀)
  | none => exact .inl (hdead S ℓ α₀ τ_p_0 τ_p w hx hnv hout hF)

/-- **The live forms below a ReservedBorrow-Cyclic write of an `RL(false)`**: a live-viewed
    subject is in no folded value not hiding its initial lifetime (the cyclic loan is opaque); a
    dead-viewed one is the source's subject, invisible and header-less there (the source loan is
    opaque), whose stored clause (`hsrc`) gives the form. -/
theorem Env.ContainerLive.rbCyclic_tuD {Ξ : BC.LftCtx} {F : Finset Lifetime} {Ω E E' : Env}
    {π' : Path} {rl nv c v_c v'_c x y : Value} {Lc Pi_b : PathElems}
    (h : Env.RBCyclicShape E E' π' rl nv c v_c v'_c x y Lc Pi_b) (hrl : rl.OpaqueRB)
    (hsrc : Env.CallerKillStepsN D Δ Ξ.thaw F (Env.hctx Ξ.thaw Ω) E) :
    Env.ContainerLive D Δ (Env.hctx Ξ Ω) F Ω.hidden (fun _ => False) E' π' := by
  intro S ℓ α₀ α τ_p_0 τ_p w hx hnv hout hF _ _ hIF
  obtain ⟨T, w₀, rfl, hr₀, hbc⟩ := h.back hx
  cases α with
  | some a =>
      rcases hIF with hIF | hIF
      · cases hIF
      · have hc : EnvRead E' ⟨π'.pos, π'.projs ++ Lc⟩ c :=
          EnvRead.append h.write.read_written h.cyc
        have hp : π' ++ (Lc ++ .loan :: T) = ⟨π'.pos, (π'.projs ++ Lc) ++ .loan :: T⟩ := by
          show (⟨π'.pos, π'.projs ++ (Lc ++ .loan :: T)⟩ : Path) = _
          rw [List.append_assoc]
        rw [hp] at hIF
        exact absurd hIF (Env.OpaqueRB.not_insideFoldedNotHiding hc h.cycOpaque .loan T α₀)
  | none =>
      have hrl' : EnvRead E ⟨π'.pos, π'.projs⟩ rl := h.src
      have hnv₀ : ¬ E.VisiblePath ⟨π'.pos, π'.projs ++ .loan :: T⟩ := by
        rintro ⟨y', v, hb, hv⟩
        obtain ⟨b₀, root, hb₀, hrr⟩ := EnvRead.iff_bindings.mp hrl'
        simp only at hb hb₀ hv hrr
        rw [hb₀, Option.some.injEq] at hb
        obtain ⟨-, rfl⟩ := Prod.mk.inj hb
        exact hrl.not_visibleAlong hrr .loan T hv
      have hout₀ : E.OutsideCurFrame ⟨π'.pos, π'.projs ++ .loan :: T⟩ := by
        have hw := h.write
        cases hw with
        | base _ _ hΩ =>
            subst hΩ
            unfold Env.OutsideCurFrame at hout ⊢
            rw [Env.curFrame_bindings_length_update] at hout
            exact hout
      have ht := ((hsrc _ ℓ α₀ none τ_p_0 τ_p w₀ hr₀ hnv₀ hout₀ hF (Finset.notMem_empty _)
        (.inl rfl)).1 (.inl rfl) ⟨fun _ => Env.OpaqueRB.bcHeaderless hrl' hrl .loan T,
          fun hn => absurd rfl hn⟩)
      have ht' := HasType.mono (Env.hctx_thaw_le_run Ξ Ω) ht
      refine .inl ?_
      unfold HasType at ht' ⊢
      rw [hbc]
      exact ht'

end Call

end BorrowCheck.LLBCA

end
